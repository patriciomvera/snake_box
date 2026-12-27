import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2539506 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 133055269191766) (lf 155659) (lf 155659)) (lf 32438747488267) (lf 62128917192781) (lf 134706483716307)) (node (lf 113809185431687) (lf 63225475784723) (lf 423386749323591702) (lf 3293461)) (node (lf 118209782145171) (lf 102816351084699) (lf 15101304989) (lf 133050571571216)) (node (lf 10537345169) (lf 1646665) (lf 132506789404841) (lf 16107044899))) (node (node (node (lf 11208302727) (lf 16107044965) (lf 11208302727) (lf 11208302727)) (lf 11879686315) (lf 132506252353741) (lf 1990871)) (node (lf 1187857) (lf 3825639475) (lf 66526426882073) (lf 3277107)) (node (lf 32437673631771) (lf 1548469) (lf 4722803383716721393744) (lf 133051108442136)) (node (lf 1400995) (lf 8560262142083443769480) (lf 1941613) (lf 131953073193006))) (node (node (lf 900812294652559497) (lf 96768768688294) (lf 63228026216531) (lf 8255135803)) (node (lf 14161207443) (lf 31339772796967) (lf 4501428942933745877066) (lf 3162467)) (node (lf 120407194820755) (lf 614467) (lf 958565) (lf 131951865233436)) (node (lf 30239724199943) (lf 5167996941) (lf 1974385) (lf 113262180548666))) (node (node (lf 918828892453707914) (lf 97318524493969) (lf 1744981) (lf 909407)) (node (lf 30238650343447) (lf 66524279136281) (lf 53332555817037) (lf 3187075)) (node (lf 12684861595) (lf 56630151012359) (lf 128108608643239) (lf 10604183582)) (node (lf 1384489) (lf 4058707078566841466894) (lf 132506990739632) (lf 983107)))) (node (node (node (node (lf 1335431) (lf 15369715802) (lf 1335431) (lf 1335431)) (lf 11745468587) (lf 53331750363153) (lf 16309313715)) (node (lf 96217938911371) (lf 92487031319405306755432466) (lf 14564384979) (lf 3260709)) (node (lf 118209782145159) (lf 103366643761306) (lf 6510338139) (lf 10939990040)) (node (lf 15100780689) (lf 5973352521) (lf 1049465172316979368) (lf 983075))) (node (node (node (lf 11208417415) (lf 983141) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 123709085524113) (lf 1761463)) (node (lf 14026940559) (lf 7852204085) (lf 66526963769369) (lf 3227973)) (node (lf 32437673615379) (lf 12684992669) (lf 576514084792107088) (lf 10940022812)) (node (lf 1384611) (lf 50033081278475) (lf 16175177901) (lf 12214362166))) (node (node (lf 5033517067) (lf 96218677297294) (lf 102158438002440724053245970) (lf 15906611389)) (node (lf 7748434236364146507923) (lf 279253416822489110) (lf 4501428942383386017818) (lf 3309929)) (node (lf 120409073868947) (lf 1679561) (lf 2007269) (lf 95668115193886)) (node (lf 88859811120682653817520134) (lf 14832738507) (lf 70926083956785) (lf 12483076154))) (node (node (lf 25840603766799) (lf 132503030849681) (lf 5704933397) (lf 8658034801)) (node (lf 47830836371463) (lf 12416639129) (lf 53332555767837) (lf 86871082516496)) (node (lf 10671579287) (lf 118211393167559) (lf 15504007367) (lf 12215148598)) (node (lf 12416524455) (lf 113813078204559) (lf 67627817787475) (lf 13825253454)))) (node (node (node (node (lf 89070240874630) (lf 14630715482) (lf 89070240874630) (lf 89070240874630)) (lf 11745452171) (lf 132505178595533) (lf 13724904574675183108148)) (node (lf 113810124955783) (lf 133603213615283) (lf 14430036119) (lf 3211559)) (node (lf 7896026205551489900678) (lf 33539064438813) (lf 6376087639) (lf 10201096216)) (node (lf 1843353) (lf 14564270279) (lf 15906463915) (lf 11677491246))) (node (node (node (lf 13745036271623) (lf 15436021862) (lf 13745036271623) (lf 13745036271623)) (lf 61026049810471) (lf 8855378520966094717072) (lf 66527500640313)) (node (lf 1204243) (lf 12148170901) (lf 119311441666201) (lf 3342663)) (node (lf 87421711769739) (lf 4228309039) (lf 123709823844560) (lf 10469531676)) (node (lf 1876137) (lf 13893214411) (lf 16175177901) (lf 123157516910646))) (node (node (lf 13624270987) (lf 26941189333009) (lf 120410819158163) (lf 15839494332)) (node (lf 46731190542357) (lf 12416639143) (lf 120410684874907) (lf 3211631)) (node (lf 8043618172539944263826) (lf 1876173) (lf 57731273252903) (lf 113260301500446)) (node (lf 100616656707719) (lf 15906611405) (lf 4722875450107926020144) (lf 133053390143546))) (node (node (lf 43432789794827) (lf 11879653521) (lf 16443416787) (lf 3187075)) (node (lf 118207768879251) (lf 1531963) (lf 15101305051) (lf 102264245534736)) (node (lf 1302685) (lf 127007083520135) (lf 1044962122311188646) (lf 13825761358)) (node (lf 11879653513) (lf 114363102445710) (lf 67627683307571) (lf 133054732320846)))) (node (node (node (node (lf 4764917767) (lf 131956428636256) (lf 4764917767) (lf 4764917767)) (lf 4094009387) (lf 114912858284177) (lf 134706483601589)) (node (lf 7600770206283894702214) (lf 6863008549520194945170) (lf 53332287348809) (lf 3244331)) (node (lf 396347555212083208) (lf 1548475) (lf 6376054815) (lf 123155503644696)) (node (lf 352291) (lf 15638077641) (lf 129757540335786) (lf 123156980039726))) (node (node (lf 110510650499207) (lf 4058562945234340462606) (lf 1728595) (lf 544999333566283832)) (node (lf 10403094675) (lf 16443187381) (lf 1008925627905540248) (lf 3162451)) (node (lf 102814874558603) (lf 1548465) (lf 16309346531) (lf 123155772080156)) (node (lf 1026919682631073954) (lf 13893197963) (lf 7449927759) (lf 131953610063926))) (node (node (lf 15944059559947) (lf 11216124826914795126824) (lf 1089990970954121427) (lf 1056831)) (node (lf 954862087519248530) (lf 828762948696850582) (lf 990912328639266970) (lf 3309941)) (node (lf 51129237020685) (lf 47834058006599) (lf 495453140528185382) (lf 15369224222)) (node (lf 6715398561535624495238) (lf 61028331806791) (lf 132507057856689) (lf 15033172035))) (node (node (lf 96216999387275) (lf 8855234388183685070992) (lf 16443416725) (lf 3326211)) (node (lf 100615582834823) (lf 4501284810151336165402) (lf 121510733389981) (lf 123154966773776)) (node (lf 15100797081) (lf 1035945575865450695) (lf 66528037642281) (lf 14631067738)) (node (lf 8560118009301034123400) (lf 53331750412361) (lf 549502383035138098) (lf 14362124374))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362280022) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10994466657705893576714) (lf 53331750395921) (lf 134706483716275)) (node (lf 96217938927759) (lf 32439284424723) (lf 423386749323493398) (lf 3178789)) (node (lf 100615985488007) (lf 846779546229620890) (lf 14832803997) (lf 9664659472)) (node (lf 1286297) (lf 5436416071) (lf 132506789159081) (lf 16107462768))) (node (node (node (lf 10134610055) (lf 16108003440) (lf 10134610055) (lf 10134610055)) (lf 12684992683) (lf 123709085556881) (lf 1990839)) (node (lf 360314359609671692) (lf 3557187605) (lf 66526963769429) (lf 3350935)) (node (lf 50029859676187) (lf 1548461) (lf 576514084926357592) (lf 10201530392)) (node (lf 1466531) (lf 1663051) (lf 1639370194458083372) (lf 133052584837166))) (node (node (lf 2885787659) (lf 792729753094504590) (lf 50033618214931) (lf 1702428286762303546)) (node (lf 12013756563) (lf 279253966913945638) (lf 3468402267056396386330) (lf 3260771)) (node (lf 102815008776331) (lf 680003) (lf 1876195) (lf 133051376877596)) (node (lf 56628540203047) (lf 6241787981) (lf 62129856913489) (lf 117660227125306))) (node (node (lf 1171471) (lf 132503030849705) (lf 5973385299) (lf 909375)) (node (lf 47830836387863) (lf 66524279021593) (lf 53332555816989) (lf 3219847)) (node (lf 14832345243) (lf 56630687883271) (lf 15638257863) (lf 11677319203)) (node (lf 3825541159) (lf 4058707078016750108686) (lf 132506990543024) (lf 117661569302606)))) (node (node (node (node (lf 1204363) (lf 126458467762266) (lf 1204363) (lf 1204363)) (lf 12550774955) (lf 62127843385361) (lf 16309182643)) (node (lf 113810124955787) (lf 102816619602099) (lf 14564384967) (lf 3309861)) (node (lf 6715326495144419672198) (lf 102816283967642) (lf 6510338135) (lf 95667712540696)) (node (lf 1843357) (lf 7047094345) (lf 1080992018976014504) (lf 1335416))) (node (node (node (lf 13355901063) (lf 1876088) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 132505178546321) (lf 133056343752886)) (node (lf 11879456905) (lf 7852236853) (lf 123709622509781) (lf 3293509)) (node (lf 32437673615371) (lf 4228341815) (lf 15101305049) (lf 95667980976156)) (node (lf 1482915) (lf 12175202411205714526218) (lf 1941709) (lf 113261912113206))) (node (node (lf 2730307288387953983499) (lf 1450033) (lf 102158438020455122562727954) (lf 16376496348)) (node (lf 1220629) (lf 101717107957927) (lf 121510733439179) (lf 3342697)) (node (lf 120409073868939) (lf 1745097) (lf 1892455) (lf 100066161770526)) (node (lf 100617059377319) (lf 15906480331) (lf 4722875450107926216784) (lf 15369453626))) (node (node (lf 43432789811215) (lf 11879686289) (lf 6241853525) (lf 8658034785)) (node (lf 47832447049751) (lf 12416622745) (lf 53332555702301) (lf 10939924496)) (node (lf 10671579279) (lf 127007486189767) (lf 15504007335) (lf 12482723875)) (node (lf 11342766217) (lf 114363102478534) (lf 67627817787443) (lf 15369617486)))) (node (node (node (node (lf 1105927) (lf 15033213024) (lf 1105927) (lf 1105927)) (lf 12550758539) (lf 114912858316945) (lf 13724918087123332661300)) (node (lf 113811198697607) (lf 102816619585683) (lf 972895731106496662) (lf 3309863)) (node (lf 7896026205551422750854) (lf 12685107381) (lf 6376087631) (lf 113259898847256)) (node (lf 1843345) (lf 15638012103) (lf 15235375275) (lf 113261375242286))) (node (node (node (lf 22541666230281) (lf 133057014022256) (lf 22541666230281) (lf 22541666230281)) (lf 4058562945784431853606) (lf 8855446076609906966672) (lf 576527280542384216)) (node (lf 5570453523) (lf 16443154611) (lf 123709622493337) (lf 3162443)) (node (lf 120407194837147) (lf 4228309023) (lf 1859683) (lf 113260167282716)) (node (lf 1482925) (lf 14698520779) (lf 7584211047) (lf 12214640694))) (node (node (lf 11476885643) (lf 62125695688745) (lf 133605361377491) (lf 1056891)) (node (lf 10182981059645553156114) (lf 100617327796375) (lf 120960977617098) (lf 3285391)) (node (lf 8043618172539944263818) (lf 1876181) (lf 61029808136231) (lf 117658348077086)) (node (lf 100617059360903) (lf 1695823) (lf 4722875450107657584688) (lf 12483231802))) (node (node (lf 25840603750407) (lf 16174686377) (lf 14832836821) (lf 3195139)) (node (lf 87421443301511) (lf 67623924949035) (lf 14832853205) (lf 113259361976336)) (node (lf 15100797085) (lf 127008023109831) (lf 1908841) (lf 14362001443)) (node (lf 15637815465) (lf 113813011087502) (lf 549502933931933778) (lf 13825409102)))) (node (node (node (node (lf 4765048839) (lf 133055940280416) (lf 4765048839) (lf 4765048839)) (lf 3020251149) (lf 132506252353743) (lf 16443416757)) (node (lf 7600842263877932630150) (lf 8929043885775664726162) (lf 66526963769431) (lf 3326251)) (node (lf 7969822186296669536392) (lf 12685107381) (lf 6375989279) (lf 15369175064)) (node (lf 417827) (lf 14027399305) (lf 15839346858) (lf 11677769774))) (node (node (lf 110511187370119) (lf 97318524510375) (lf 50033618231379) (lf 576527279736946744)) (node (lf 12013707411) (lf 16443220149) (lf 1794139) (lf 3293523)) (node (lf 120407060603019) (lf 1515697) (lf 1089997568963535010) (lf 10469810204)) (node (lf 1368103) (lf 14698504331) (lf 7449927727) (lf 133053121708086))) (node (node (lf 24740957921293) (lf 11879702701) (lf 981902380739747986) (lf 1007727)) (node (lf 954862087519273109) (lf 1515577) (lf 120410617757850) (lf 3342709)) (node (lf 414347110381682700) (lf 56630151028807) (lf 495452590436827174) (lf 126454441230366)) (node (lf 8486322024707362447522) (lf 61028197556295) (lf 132507057660081) (lf 15435874371))) (node (node (lf 113809185431691) (lf 1466419) (lf 9003002018649834406036) (lf 3350935)) (node (lf 118207768879239) (lf 4501284809600976371738) (lf 14832853149) (lf 15369109520)) (node (lf 1302673) (lf 963883583378350214) (lf 108807456308923179341512744) (lf 15033720928)) (node (lf 1400875) (lf 62128917192783) (lf 16443662563) (lf 15369683030))))) (node (node (node (node (node (lf 1138823) (lf 123159932829786) (lf 1138823) (lf 1138823)) (lf 10994520700901422022666) (lf 62127843418129) (lf 134706483585203)) (node (lf 113810124972175) (lf 63225878470707) (lf 423386199232135190) (lf 3195173)) (node (lf 118208171532423) (lf 103366643826858) (lf 14832738461) (lf 85772107743256)) (node (lf 15100780697) (lf 5973286983) (lf 1080992019110461640) (lf 16241279011))) (node (node (node (lf 11208351879) (lf 16241279077) (lf 11208351879) (lf 11208351879)) (lf 15906218155) (lf 132505178579089) (lf 1892567)) (node (lf 360314359609671688) (lf 7852171315) (lf 66526963769417) (lf 3178821)) (node (lf 50029725442067) (lf 1548445) (lf 576514084926357584) (lf 86871887822876)) (node (lf 1859747) (lf 50033081294923) (lf 1974509) (lf 11677925422))) (node (node (lf 5033287691) (lf 96768768688270) (lf 63227757748243) (lf 16443613405)) (node (lf 14161240211) (lf 279253966913945622) (lf 4501428942933745877018) (lf 3309923)) (node (lf 120407194820747) (lf 811075) (lf 1908965) (lf 10469965852)) (node (lf 56628540137479) (lf 7315628109) (lf 70926084153425) (lf 119859250413626))) (node (node (lf 25839664226315) (lf 11879702673) (lf 6241820755) (lf 778303)) (node (lf 47832447000599) (lf 12416639157) (lf 51133398294557) (lf 83572547584016)) (node (lf 8117414155484147122316) (lf 98530627489893313900199942) (lf 15638257831) (lf 11678277678)) (node (lf 7046766601) (lf 114912858300615) (lf 132506722107568) (lf 119860592590926)))) (node (node (node (node (lf 1335435) (lf 131956025983066) (lf 1335435) (lf 1335435)) (lf 102816082649227) (lf 62128917192721) (lf 1099011914909499570)) (node (lf 113811198697611) (lf 100617462112403) (lf 14430134471) (lf 3326245)) (node (lf 7896026205551489900690) (lf 1548349) (lf 6510338127) (lf 100065759117336)) (node (lf 1253521) (lf 7047028745) (lf 15906660555) (lf 100067235512366))) (node (node (node (lf 13356032135) (lf 131956831289446) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 132506252353681) (lf 66528306077785)) (node (lf 14027202705) (lf 12416622771) (lf 119311441764505) (lf 3342661)) (node (lf 50031738740763) (lf 4228341807) (lf 15101305041) (lf 100066027552796)) (node (lf 1417385) (lf 12175256454401242972170) (lf 1941677) (lf 117659958689846))) (node (node (lf 10403045515) (lf 26941189365777) (lf 120410953392339) (lf 16376496316)) (node (lf 15944596496403) (lf 12416639155) (lf 121510733439131) (lf 3244397)) (node (lf 6862900449933387776138) (lf 1876169) (lf 57731273482279) (lf 102265185058846)) (node (lf 96218610196615) (lf 14832771277) (lf 4722875450107926216752) (lf 126456320278586))) (node (node (lf 43433863553039) (lf 16174686381) (lf 14564368595) (lf 8657969249)) (node (lf 87421443301523) (lf 12416524441) (lf 123709890978005) (lf 95667175669776)) (node (lf 87421510402190) (lf 113812943986823) (lf 127008828350631) (lf 12483584058)) (node (lf 15637749927) (lf 936862535504150670) (lf 64329148555315) (lf 126457662455886)))) (node (node (node (node (lf 4764803079) (lf 15369764960) (lf 4764803079) (lf 4764803079)) (lf 6862972516324592599178) (lf 123709085573321) (lf 16443662549)) (node (lf 113811198828687) (lf 133603213631667) (lf 1777753) (lf 3326247)) (node (lf 1253401) (lf 12685107373) (lf 6376087583) (lf 117657945423896)) (node (lf 1008893188419813520) (lf 13490512009) (lf 15839543498) (lf 117659421818926))) (node (node (node (lf 40133852274697) (lf 16107110512) (lf 40133852274697) (lf 40133852274697)) (lf 4058562945784431853582) (lf 8855446076609906933904) (lf 576527280542384184)) (node (lf 3025491222364862709779) (lf 12685090997) (lf 123709622395033) (lf 3244363)) (node (lf 102814874558611) (lf 4228243487) (lf 13060754226330580041762) (lf 117658213859356)) (node (lf 1876141) (lf 14698537163) (lf 7584211023) (lf 15369420854))) (node (node (lf 13624369291) (lf 62125695688721) (lf 120410953375891) (lf 1056879)) (node (lf 810733705035423890) (lf 12282388631) (lf 120960977617050) (lf 3178869)) (node (lf 8043618171440365453450) (lf 125358554317000) (lf 495453140528414790) (lf 119857371365406)) (node (lf 127005875364007) (lf 44535523139655) (lf 4722875449008145956912) (lf 13825065027))) (node (node (lf 43432789794823) (lf 132503030800529) (lf 16443449557) (lf 3285391)) (node (lf 100615985504407) (lf 4501284810151336230954) (lf 121510733455517) (lf 117657408552976)) (node (lf 10671562897) (lf 118211393151111) (lf 66528037642343) (lf 14362632278)) (node (lf 12416524425) (lf 1712209) (lf 549502933931933746) (lf 119861129461846)))) (node (node (node (node (lf 9597689991) (lf 15033368672) (lf 9597689991) (lf 9597689991)) (lf 7315234859) (lf 123709085573265) (lf 1103514964915290292)) (node (lf 7600842271574581174410) (lf 8929061900174174208146) (lf 53332287348761) (lf 3211569)) (node (lf 1269787) (lf 12685107373) (lf 1843297) (lf 126454038577176)) (node (lf 811043) (lf 15638143177) (lf 129757540335786) (lf 15369355310))) (node (node (lf 756688309946753158) (lf 97318524510351) (lf 63227757764691) (lf 8255332443)) (node (lf 10403111059) (lf 9002857885867424759956) (lf 67626206978131) (lf 3342675)) (node (lf 120409073885339) (lf 12617973936) (lf 827491) (lf 15369207836)) (node (lf 30239724216359) (lf 981897982156300426) (lf 7449731119) (lf 12214796342))) (node (node (lf 42333143965709) (lf 132503030849709) (lf 1089988771796639890) (lf 1007711)) (node (lf 1237015) (lf 66524279136309) (lf 1810525) (lf 3252619)) (node (lf 414364153013288980) (lf 56630687948871) (lf 15638257891) (lf 131951999451166)) (node (lf 8486285992611741450374) (lf 4058707078566841499718) (lf 132506789224625) (lf 16107044931))) (node (node (lf 87420906365063) (lf 32439284441139) (lf 1761367) (lf 3178773)) (node (lf 100615985488019) (lf 103916399648939) (lf 15101305045) (lf 126453501706256)) (node (lf 15100797073) (lf 1035941177416278150) (lf 108807751456828358694338600) (lf 1876131)) (node (lf 32438747504683) (lf 53331750412305) (lf 16443662547) (lf 126458199326806))))) (node (node (node (node (node (lf 1204359) (lf 14630559834) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 62128917192777) (lf 16309313747)) (node (lf 113811198713999) (lf 63225610002451) (lf 119311441748167) (lf 3227941)) (node (lf 118209782210711) (lf 103366643826842) (lf 8265136760400524181660) (lf 86871619387416)) (node (lf 1286289) (lf 7047028807) (lf 1080992019110461608) (lf 16241680498))) (node (node (node (lf 13355835527) (lf 16242221170) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 132506252353737) (lf 1892535)) (node (lf 11879456911) (lf 4094107701) (lf 53332287234073) (lf 3195205)) (node (lf 50031738724379) (lf 12685058205) (lf 576514084926324816) (lf 10469269532)) (node (lf 10773348927599370633250) (lf 43435877294091) (lf 16175177933) (lf 102266795671606))) (node (node (lf 2885902347) (lf 96768768655502) (lf 63228026183699) (lf 16443613373)) (node (lf 14161436819) (lf 279253966913847318) (lf 4501428942933745811482) (lf 3342691)) (node (lf 120409073901723) (lf 11953940565911115726914) (lf 1941733) (lf 10940039198)) (node (lf 88859811084653856798556166) (lf 14027432139) (lf 70926084153393) (lf 123157785346106))) (node (node (lf 43431850270727) (lf 16174686383) (lf 7852433491) (lf 576527829895462974)) (node (lf 47830836371475) (lf 12416639145) (lf 51133398229021) (lf 85771570872336)) (node (lf 1302559) (lf 98531217785703672605851654) (lf 128108608413863) (lf 12214255651)) (node (lf 11879653543) (lf 114912858300559) (lf 1990771) (lf 123159127523406)))) (node (node (node (node (lf 1335443) (lf 133055537627226) (lf 1335443) (lf 1335443)) (lf 12550791339) (lf 123709085573325) (lf 2007157)) (node (lf 96217938911367) (lf 102816485367955) (lf 14430134423) (lf 3162407)) (node (lf 7896026202252887867526) (lf 33539064504349) (lf 6510338079) (lf 102264782405656)) (node (lf 15100747921) (lf 14027399367) (lf 15906660523) (lf 102266258800686))) (node (node (node (lf 7305658333200028598407) (lf 133056342933606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189349415) (lf 8265082710607389065360) (lf 66528305946681)) (node (lf 7674638247921714299016) (lf 12685058227) (lf 123709622509769) (lf 3162439)) (node (lf 87421711769747) (lf 4228341791) (lf 15101272273) (lf 102265050841116)) (node (lf 1482921) (lf 120410416455883) (lf 16175177933) (lf 119858981978166))) (node (node (lf 11476787339) (lf 62125695688749) (lf 133605361361107) (lf 16376365244)) (node (lf 29139004497941) (lf 101717107859607) (lf 121510733373595) (lf 3162479)) (node (lf 8043492070650799079562) (lf 1745101) (lf 61029942616135) (lf 10603749406)) (node (lf 127005338443943) (lf 15906513101) (lf 4169459615997977296944) (lf 131953878499386))) (node (node (lf 25840603750411) (lf 132503030833297) (lf 14832804051) (lf 3162371)) (node (lf 100615582834835) (lf 833265998702641304) (lf 123709890977997) (lf 100065222246416)) (node (lf 10671595665) (lf 118210990497927) (lf 15503777959) (lf 13825064995)) (node (lf 12416589993) (lf 114363102478478) (lf 64329148424243) (lf 131955220676686)))) (node (node (node (node (lf 1543626759) (lf 126458870415456) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 132505178595529) (lf 16443662517)) (node (lf 6420178585566483398790) (lf 133603213598867) (lf 53332287348821) (lf 3162411)) (node (lf 396347555212083220) (lf 12685107357) (lf 6376054863) (lf 119856968712216)) (node (lf 319523) (lf 14564335817) (lf 15839543466) (lf 119858445107246))) (node (node (node (lf 92918464454791) (lf 16241328242) (lf 92918464454791) (lf 92918464454791)) (lf 4058562945784431820814) (lf 8855446076609772716176) (lf 576527280542253112)) (node (lf 10134659219) (lf 12416622741) (lf 977398781112287384) (lf 3342667)) (node (lf 120407060603027) (lf 1548473) (lf 13060808269526108487714) (lf 119857237147676)) (node (lf 1876149) (lf 120410416439435) (lf 7584210991) (lf 126456051843126))) (node (node (lf 13624500363) (lf 62125695639569) (lf 133605361344659) (lf 1056863)) (node (lf 954848893111279762) (lf 12282290327) (lf 120960977551514) (lf 3277173)) (node (lf 1286173) (lf 1630279) (lf 495453140528414758) (lf 123155906297886)) (node (lf 127005338427527) (lf 61028331806795) (lf 132507057856721) (lf 14362001475))) (node (node (lf 43433863667727) (lf 16174686353) (lf 16443482325) (lf 3293443)) (node (lf 118208171548823) (lf 4501284810151336230938) (lf 14832853197) (lf 119856431841296)) (node (lf 1302681) (lf 127007486173319) (lf 62129454243913) (lf 14630469667)) (node (lf 15637881001) (lf 44535523155985) (lf 549502933931802674) (lf 123159664394326)))) (node (node (node (node (lf 10134560903) (lf 15436914790) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 132505178595473) (lf 1990887)) (node (lf 7600842271574581174406) (lf 1482805) (lf 66526426882121) (lf 3162419)) (node (lf 17044376608779) (lf 12685107357) (lf 53332555800657) (lf 131951596797976)) (node (lf 1368227) (lf 14564270217) (lf 15168258218) (lf 126455514972206))) (node (node (lf 900803498022609030) (lf 97318524477583) (lf 63228026200147) (lf 8255332411)) (node (lf 12013723795) (lf 1499191) (lf 67626206978123) (lf 3318163)) (node (lf 102815008776339) (lf 581699) (lf 860261) (lf 126454307012636)) (node (lf 56628540153895) (lf 6241755211) (lf 13503521126143398363182) (lf 12482797626))) (node (node (lf 918828891648401546) (lf 11879702697) (lf 1089990970819895442) (lf 1007679)) (node (lf 17044108140563) (lf 66524279136297) (lf 53332555817045) (lf 3162491)) (node (lf 414364153013288972) (lf 47834057990151) (lf 128108608643271) (lf 133051511095326)) (node (lf 8486322021408760414342) (lf 4058707078566841499662) (lf 132506990739664) (lf 16241279043))) (node (node (lf 96216999387271) (lf 63225878454323) (lf 423386749323591750) (lf 3277077)) (node (lf 118208171532435) (lf 103916399583387) (lf 15101305037) (lf 131951059927056)) (node (lf 1843359) (lf 1035945575462789254) (lf 132506789404873) (lf 15436374118)) (node (lf 25841543503883) (lf 62127843434513) (lf 16443662515) (lf 131955757547606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e637c82550f31 0xfec2da850d07b9 0x16cc2da87ec9077 0x20fe1cb8354907b) (w 0x21061f9838f07dd 0x210e41685b70f3d 0x210c2d985bb0f41 0x211603482349087)) (q (w 0x2072423c1c30ab5 0x1c72424c8170aea 0x12a438f484b8952 0x25a426c8351032) (w 0x104c1f7484f809e 0x205a429c08710a3 0x1f1a425c8311096 0x12c41aa4855825a))) (q (q (w 0x215e2ba86328963 0x1f3242cc50f0a4d 0x1bf242dc80b025a 0x1ba242ec82d081a) (w 0x199a42fc75d081a 0xed426948618b66 0x104c20c835490c7 0x1aa436e86cc8827)) (q (w 0x92220cc3470b46 0x70c11945a3841e 0x134c30085948d9b 0x219e14a830490cb) (w 0x21a640684e30e81 0x1fd2435c40d0a4d 0x2012436c5090a16 0x21b643687f70a22)))) (q (q (q (w 0x21be284850f0ea9 0x21bc40285150ead 0x68c14b801090df 0x1fd41b9880a852f) (w 0x1a7e370869e90e3 0x1622439c10702d9 0x156243ac3930ace 0x15d431d48778aea)) (q (w 0x914028859a90f3 0x88c112864c90f7 0x21fe2d285de90fb 0x6e2440c5a50b29) (w 0x1dd4008488385d6 0x1e3404a87aa910b 0x22262878524910f 0x1d32445c5110ea9))) (q (q (w 0x4ec008488d8656 0x1de4008488f826e 0x224e3bd80109123 0x1ab23b6c76d0021) (w 0x225634683470cf6 0x13f444bc41506a9 0x13bc44b489989fe 0x226e22a8010912f)) (q (w 0x13fc44ec4fd06a9 0x220e1768882913f 0x228627b83af09ad 0x902256c4ad0961) (w 0x2543f244b183aa 0x22c3f348a38f2e 0x22c00848a59126 0x229428587750fc6))))) (q (q (q (q (w 0x143428b87f6914f 0x1e62453c8a71153 0x136a455c7e7012a 0x2543ca489b9136) (w 0x22b6455850b0fc6 0x5460a9800b02a1 0x1f8a0a9c40f06a9 0x1d4a457c7510a32)) (q (w 0x22be457851b0a2e 0xd543bec77d0021 0x5040a280109163 0x205428488089167) (w 0x151c2a4864a916b 0x18741e7864a916f 0x2f408948b986aa 0x22ee3b480108227))) (q (q (w 0x1ef245ec4f706a9 0x22fe3d887ad0936 0x6e2460c09502d9 0x25412248c384b6) (w 0xa2433a86a0918b 0x1dd40dc46758d12 0x1a941a346a18ff6 0x6840d18304918f)) (q (w 0x151c2a4864c9193 0x232646488831197 0x23363ae85b50ea1 0x1a32467c2d70491) (w 0x135233dc1a70cf6 0x142c3ab468d8182 0x97c46148d18a32 0xcf411083049187)))) (q (q (q (w 0xc6418348d3862a 0x235e0a3816c91ab 0x51c0a1813f1121 0x236e107824091b3) (w 0x50c46ec08902d9 0x50c09f801091bf 0x238e107859a91c3 0x227a472c2670679)) (q (w 0x110426248e7884e 0x1ed447387b891d3 0x1d5c335876091cf 0x19a4336881c91d7) (w 0x1ec433587bc91db 0x23c61f0879291df 0x23ce3a485190f29 0xfc41f58051012d))) (q (q (w 0x1d6428c87fa91eb 0x1d24197878e91ef 0xcd4196874c91f3 0x146c3a448f991f2) (w 0x222c3a948fb8f26 0x146428a87f49117 0x16e43a8488b9116 0x110440548fd8eb6)) (q (w 0x145440848ff905e 0x21dc3ae49018ec2 0x146c3f949038eb6 0x16cc48149058ec2) (w 0x42481c75b0eba 0x16e43fe49078eca 0x1dc400849098fc6 0x1fdc28787529217)))))) (q (q (q (q (q (w 0x143c3ad48d191a2 0x143c40a490d902e 0x143c3a3490f8eb2 0x240c3b049118ef6) (w 0x205c33588309207 0x23410682449227 0x245e19a8236922b 0x179248cc19f03b9)) (q (w 0xe642c4491b83da 0x91a48ec5e30bc2 0x1cfa48fc1cb04be 0x24863e6875b0242) (w 0x23b440c866b1069 0x248e145830491db 0x126c3d249258626 0x8ac2cd49278f2a))) (q (q (w 0xd3c21b49298446 0x21242e5492b8696 0x24be07282c6925b 0xbba498c37707e1) (w 0x18da499c1ad0366 0xa1417b49358942 0x24e62ba85ca926f 0xba49dc1e903b5)) (q (w 0x70c405493d86ea 0x12a431b493f8f5e 0x7ec13d83049283 0x25161ba83f29287) (w 0x92c11a49478022 0x252e12a85d09293 0x253608280ff0021 0x253e26d816d076e)))) (q (q (q (w 0x20ca4a8c3f507e1 0x20ba4a9c7ff0c42 0x20024aac6250c42 0x25564aa87fd0c3e) (w 0x255e15682b5060d 0x253e0b6848f129d 0xb0a4acc1fb0471 0x144c402495b8cca)) (q (w 0x1b84337495d8fce 0x69c001868312bf 0x258e1f385e492c3 0x20740bb82e10e31) (w 0x259e0bb871292cb 0x25a641886251005 0x25ae41b86211005 0x25b63d686231001))) (q (q (w 0x25b431486210f75 0x19c4337800292db 0x19c61c7837e8cdf 0x43c1f983ef0c4e) (w 0x25be002800b076e 0xb22294c4a90a51 0x10342e8497184f6 0x25d6170894092e7)) (q (w 0xfc24b7c96f02d9 0x1a340b649778056 0x5144b7468d8282 0x25e617082c692df) (w 0x19c61f9867107dd 0x25ee0cf81a10491 0x1020edc19f03b5 0x1060ed893d0736))))) (q (q (q (q (w 0x25f640d850d0fe1 0x25fe3d8850d0f55 0x260640e850d0fe5 0x2574284850d0fc9) (w 0x260e0e182c692bb 0x8524c2c2e10c6d 0x13c09e888f0126 0x261e20b8354911f)) (q (w 0x199432e828505f5 0x262e0e182389313 0x199433088a31016 0x24444d498d80c6) (w 0x262c3c9489b876a 0x1eba4c8c08f131f 0x203a4c9c86d0c52 0x14ea4cac86d0c42))) (q (q (w 0x165a4cbc1a50a86 0xc2c3e3495992b2 0xfca4ccc27b050a 0x3fc4a688a50772) (w 0xf4c3bd8491020a 0x266e02a859e914b 0xed41f9499d80a6 0x18a44cc87b0933f)) (q (w 0x266616186211036 0x17842f18399085d 0x13c028859e9343 0x1f9c28587e29347) (w 0x22a443683b5134b 0x95420685d4934f 0x1f404786f30f26 0x26a2eac50d0cae)))) (q (q (q (w 0x10342e549a982f6 0x26a404186f31357 0x16943f785750baa 0x198432b85970b42) (w 0x1756312850d0fda 0x10340bb85290e25 0x8f437989a10fde 0x263c28686570106)) (q (w 0x242c22a84d509ba 0x18a44bf86650cc2 0x189428687ed1302 0x16444c881fb00c6) (w 0x5b403185d503f6 0x14343b887ed129a 0x18944cb86650cc2 0x18a44bf83b30776))) (q (q (w 0x269c31083b51302 0xa1446a87c68a53 0x16942cb45d584f6 0x1e640e182c2931f) (w 0x24b24d4c6651323 0x16842d2881907fe 0x6e2496c6610cae 0xe54190833703f2)) (q (w 0x183c249864d0726 0x212431d8635092a 0x8f410489a11032 0x1dec4c086570b22) (w 0x26a44ad81bb102a 0x18a44bf8625102e 0x24b42cb495b934e 0x1354279835512b6))))))) (q (q (q (q (q (q (w 0x26a4047889308aa 0x25f41d989970baa 0x205c3f388150c42 0x25344b2816d0c4a) (w 0xed44bf83bb0ef6 0x14a437c89a70c52 0x1994330895892b7 0x25642c8899892b3)) (q (w 0x256c04187990386 0x25340b6806312ca 0x25fc294877b102e 0x18a433283bb076a) (w 0x269c3128621132e 0x17562ea89a88a53 0x22940b6809512ca 0x18a43d888171036))) (q (q (w 0x25744d386250c42 0x23543e248a58a52 0x70c161827b050a 0x1c5c0b682e11146) (w 0x20444058177129a 0x14244c989950ef2 0x25741e983b9114a 0x269c31286650a52)) (q (w 0x143428787508a53 0x1f9c28d87569147 0x21bc1da88a39146 0xb842568718914b) (w 0x23c01389a90926 0x189440b881d102a 0x13441d9877b129a 0xa1402a81411126)))) (q (q (q (w 0x229429481470f8e 0x188440d86290f62 0x183c3254959934e 0x189432b892d0c6e) (w 0xb4123495b903a 0x194424983391333 0x26a44ad892d092a 0x253431288170df2)) (q (w 0xed43f384cf09a2 0xa1402a81411126 0x206c29481470f8e 0x1dec4ac89650c42) (w 0x22944d386290f62 0x141a4acc8a502f6 0x164415e865108ee 0x92419c833b1186))) (q (q (w 0x6ec16148c3848e 0x20543bd86651186 0xec44d386290f62 0x2e4061816b12ba) (w 0x256402a817102aa 0x2644452852905e2 0x205c31487b10cca 0x912461c9a70c4a)) (q (w 0x7d449e495b841e 0xcf44ad80411276 0xdd41f886250c52 0x79c0f8893c83eb) (w 0x168442485cc83e3 0x99c2cb8819127b 0x92c0f88041041e 0x265c31486610cae))))) (q (q (q (q (w 0x1544a686250c42 0x1dec470837507e2 0x25744d388a50a52 0xc640fa499192b2) (w 0x25340bb899103eb 0x25644ae89a700aa 0x14a43bd88e102d6 0x2386452817b114a)) (q (w 0x23843e382851185 0x188440d86290f62 0x18a43d88965134e 0x1de2461c8a5134e) (w 0xb0a3b8c771076a 0x23863e28779850a 0x2566307830d0c9d 0xce44c8c5910ca1))) (q (q (w 0x70c3c982470492 0x1f0414282c30376 0x25f43f684cf028e 0x18a4332895d12fe) (w 0x14344d386210c4a 0x2294294816b1186 0x26a620685d292fb 0x1bdc4d6c80d0aea)) (q (w 0x91c125817b04ce 0x195c0dd81c30f2e 0x26b24d7c5090cc2 0x198432b824b04ce) (w 0x7ec4c449ad8a12 0x26b44ad82450f8a 0x19943bc49898a12 0x1f140fa88d8935b)))) (q (q (q (w 0xfc20fac509135a 0x18a41ba81f10082 0x236447041f18c4a 0x1bdc4c481f503e2) (w 0x26bc332817702f6 0x142440886251016 0x192a0f8c11d02d6 0x7c44ca41f58b4a)) (q (w 0x25344be83b51326 0x230c284850d0ee2 0x229429489a700aa 0xb840bb871683e3) (w 0x259a294c9931022 0xed44bf898105c2 0x142428681f10a52 0x269c31488a51186))) (q (q (w 0x253c045889a83e3 0x226e2ba89aa8ee3 0x16542d085a50e3e 0xb8438e86e5132e) (w 0x188431286610cae 0x5040b58946914b 0x265c3b8899d1187 0x1434452878b0fe6)) (q (w 0x7c4312862112ca 0x25942858802914b 0x142c170871491c3 0x5ec452896511c2) (w 0x143c38c48a582ee 0x226c3ae48e18e0e 0x265c2ca85a10b4a 0x198432b850f0dd2)))))) (q (q (q (q (q (w 0x1894486862103e2 0x1924269494791a2 0x92c1f5833d091a 0x195c2e585cd07ea) (w 0x206442485a10cc2 0x146c2ca87e70b4a 0x7c44a38757132e 0x63446886250c42)) (q (w 0x229416d82e111c2 0x1d84287881c91c3 0x230a452c8a511c2 0x8d2461c771028a) (w 0x230c3d548e180c6 0x7723b4c7ad0ed2 0x5b416c809503ce 0xcf400380c1018e))) (q (q (w 0x135c279864908ba 0x18a4313862309b6 0xfbc1b6843683bb 0x5ac00888c387e6) (w 0x16ac0ee81450282 0x22a42ca87e70b4a 0x188c31386290a76 0x7c43bd88150f62)) (q (w 0x230c442477b82f6 0x7740a2814102d6 0x14ec2ca85a50b56 0x18a43fd87750fc6) (w 0x179c3b4817b0c4e 0x1dec286850b12da 0x77645282db03e2 0x18a43d8850f0e95)))) (q (q (q (w 0x77645281dd11a2 0x17e23b4c6490b29 0x16842e84775850a 0x188c313853a8ef7) (w 0x18a44b287b0914b 0x230c28485289187 0x7760ee886d10de 0x10da294c1a50a75)) (q (w 0x230e1f983ef06d2 0x230c0b580950ba9 0x1ec440b881b02f6 0x18a44ae886f03ba) (w 0x14a42ca85ab0b4a 0x22d443686250c42 0x263446141dd83e2 0x774284899302f6))) (q (q (w 0x16540fd85a50b56 0x18841e985290b3e 0x21bc45a895d0c4a 0x167a0eec1f110da) (w 0x18843b889970342 0x252c3ff45d58c4a 0x1dc633086570dea 0x142c40c88390ba1)) (q (w 0x15a41f583f50ee2 0x166c4cb85a10b4a 0x7c433086570b3e 0x21b641c82348ee3) (w 0x21be33286611032 0x1ffc45ac2550469 0x105c437850b0dea 0x265c1aa856907d6))))) (q (q (q (q (w 0x228433286610a86 0x7740f884d709e6 0x1924183821490df 0x7ec43785950b5a) (w 0x3c22b80c70ee2 0x135c2ea88ad114e 0x24404a808509b6 0x7c4031816b0116)) (q (w 0x8523b8c3d303ba 0x25bc0a380111332 0x5d405684d70d1a 0x16ac1aa843709e6) (w 0x6842a385ad0b4a 0xfbc1c7859f0b2a 0x13cc45e417587e6 0x181c437c4d30d1b))) (q (q (w 0x150c45285690c56 0xfbc1c78175034a 0x13dc458417587e6 0x134c0a2814109e6) (w 0x5d424685d506ea 0x1dc41f983ef071e 0x1bca0bac1dd03e2 0x1f9c3f687ef1136)) (q (w 0x1be22eac6610cae 0x1654286817b125a 0x7c43108625132e 0x1dc40bd85d48ee3) (w 0x265c2ca85a10b4a 0x7c431286211302 0x22a44d245d582ea 0x1e620bac1750baa)))) (q (q (q (w 0x1756332866110da 0x19240ca88830679 0x115426d84d3111e 0x1754049823d0022) (w 0x16b40fd891103ba 0x167c02780631146 0x14a42ca85a51032 0x18940f88621121e)) (q (w 0x136a2eac17511a2 0x443b8c14908aa 0x21b60438081042a 0x16b448881dd0baa) (w 0x167c02788a30b2a 0x1894310890f0a52 0x17560f8817511a2 0x1ba2436c04f10d9))) (q (q (w 0x1d742ba886d1356 0x195c2ea850f0ec2 0x243448881dd0cc2 0x16942d685a10b3e) (w 0x188448785290b2a 0x228c0f888d10c4a 0x13cc1aa45d582ea 0xfcc246836909a6)) (q (w 0x16542d588a30baa 0x243c31286210a52 0x7740f8817511a2 0x77623a861c82eb) (w 0xc220f8c1c3046d 0x38416245298632 0x124a436c2e10bab 0xb12441c4ad01e2)))))))) (q (q (q (q (q (q (q (w 0x99c3ae489b850a 0x228e159864e9143 0x229e3cc850f0e91 0x1352454c60f0c9d) (w 0xda434648ad8292 0x192a458c3f309a6 0x91245ec6510576 0x912461c223044e)) (q (w 0xa40ef48d183ce 0x2436122824903ce 0x1c52487c48f09b5 0x134a488c2e102ee) (w 0xa62496c4f3089e 0x188c327860d055e 0x253618c864e928f 0x11724a7c45d08e2))) (q (q (w 0xb9c19e495d88e2 0x25f618c864c92cf 0x25fe18685a10ca1 0x19424c0c57f0bbd) (w 0x1b8435c498988ee 0x183c31b46b98d4a 0x1ace37086b2931b 0x225a4c9c0e50589)) (q (w 0x106c298489789da 0x24404a8906932b 0x269e1da84da934b 0x17424d5c5730c75) (w 0xe4c0fc49ad8496 0x183c31a49af872a 0x26ce04883f29363 0x5b24dac4f109a9)))) (q (q (q (w 0x136a4dbc0910052 0xdcc1f949b988a6 0x26f627783549377 0x18d24dfc4ef09a5) (w 0x2541f749c18aea 0x27161b483ea9387 0x177c2f181f30b11 0x11d41cf8354938f)) (q (w 0x12ac25783549393 0x273620d85e29397 0xd524e7c9cb0925 0x13b44de49d188de) (w 0x274e14285f6937b 0x17324eac2db0589 0x84412449d78aea 0x54e20a815293b3))) (q (q (w 0xfaa4edc09507e5 0x1c2400849dd8836 0xc4af86a48e13 0xa0c4b046a5868e) (w 0x6a4008495f84fa 0x277e21383548353 0x8da4f0c5750ba5 0x279637a89e384aa)) (q (w 0x69a4f3c3150611 0x11d43254895912a 0x1e4c28b879493d3 0x1fd4093873493d7) (w 0x1e54288879693db 0x26be4d7837e93df 0x27c627b83b309ad 0x148a4f9c3b507d5))))) (q (q (q (q (w 0x27d632e8653093a 0x1bba4fbc4f10c9d 0x69a4fcc78d00d2 0x197424046758cea) (w 0x27f626e852293f7 0x4622b6c56d132d 0x14ea4ffc03305c6 0x1a9229dc6210c4a)) (q (w 0xbe2500c3a50752 0x181430e4a038242 0x51c18346058566 0x281e13985e0940b) (w 0x28262da83fb07bd 0x1a92505c12d098d 0x277a506c4430876 0xaec18249df8842))) (q (q (w 0xff42934a0f8566 0x284e254863a9423 0x12742414a158aea 0x11341de4a1781c6) (w 0x23441244a1986aa 0x15402683ee91a3 0x28762de86669437 0xeac33c86a30d6d)) (q (w 0x210c3334a1f8006 0x288e2d585949443 0x101c2e54a258762 0xfec2e545778aee) (w 0x28a60728482944f 0x1e82515c3fd07bd 0x28be3348a2d8b4a 0x289a518c0eb0905)))) (q (q (q (w 0x138c2914a338aea 0x15542ba8a2c946b 0xfe61fc8526945b 0x120a51bc4a90a45) (w 0x89410a4a3986ba 0x16e43334a3b852e 0x1caa51fc79f147b 0xd1a520c4e3063e)) (q (w 0xccc3c646ad8d5a 0x291642b87a09487 0x210c523c5750aa9 0x1752524c79f0f42) (w 0x22c0b645d58666 0x29361fa85249497 0x1e7c3d088431271 0x1e942d085a507ea))) (q (q (w 0x167c0278a3a949f 0x293c1f54a3b8c12 0x28ca527c62106fe 0x28ce2d087a10b72) (w 0x28ca14bc213052d 0x7e2519c7a50b4a 0x2c10a403f807e 0x193c15782fd0532)) (q (w 0x18342cf8225113e 0x7e42998a4883f3 0x43a0fcc79d0eca 0x2c4ce816d02f2) (w 0x167c51d8297042a 0x28b214bc6230c1a 0xa5c29985b906ba 0x7e42d48a310e92)))))) (q (q (q (q (q (w 0x1e941ae85130c2a 0x18843ca8a330f32 0x1e7c3cb8a4f0f26 0xa5e3b286230f1a) (w 0x1bb43a4806b11e1 0x14c40c7817907ea 0x1c2c27e88f18f26 0x1e6414b84950942)) (q (w 0x1e541ae87a51466 0x1e4c2dc85130c42 0xa5e3cf8797149e 0x229c310892713f9) (w 0x22cc26984ed0f32 0xa5e3b2829709b6 0xf72453ca450f3d 0x106c3c985b906ba))) (q (q (w 0x10340c686ec9167 0x1e3a519c5cb145b 0x199c1958a3b8632 0x15d45194a458f1a) (w 0x12e42d287a11086 0x1e94310879f0b42 0x27f423d44b98f32 0x2ee3b280110176)) (q (w 0x1e4c519c3fb0a4d 0x1e8430680bb0772 0x27bc3cc84b90b4a 0xa5c2c686150c42) (w 0x12e617082c48177 0x28ea527c3f50b95 0x210c51dca450c82 0x2ec44f85a50c9e)))) (q (q (q (w 0x27bc3cb86230f3a 0x1c2a05dc6150c42 0x12843cc8a458322 0x18843ca80bb124e) (w 0x23c438540bb8f4a 0x249c250879911e3 0x30c3064a51892a 0x44279861509aa)) (q (w 0xa5c2c680bb0776 0x9c1f540bb8eca 0xfd4290429787de 0x295614b879294a7) (w 0x295252bc4a11309 0x15d42e583f507f6 0x1e7c2d087a11086 0x2ec3d285a50f32))) (q (q (w 0x1b1429b8a4894ab 0x1aac1f886bf06ae 0x100437683470102 0x1e441fa8407081a) (w 0x24e43d0879b0ec6 0x1e7c2d087a11086 0x1e6452a83bd0b4a 0x14230834f0bce)) (q (w 0xa5a524c0bb0f4a 0x15d41ae8793149e 0x16843d0884303f2 0x1e943ca86230f3e) (w 0x292431080bb0c2a 0x295620d829683f3 0x25320fcc5a503f1 0x193a52cc79d113e))))) (q (q (q (q (w 0x296414c82af113e 0x188c003879d0eca 0x29240fc858d0c1a 0x24b40fcc0bb0c2a) (w 0x125425088f08533 0x1d240a3894691e3 0x13b426a88f11462 0x1d943d0883b0f32)) (q (w 0x27ac3d286230f1a 0x1e543c9835d0b72 0x16341da85a50c42 0x18540fc82990746) (w 0x187c3cf80bb000e 0x2ec51787a48177 0xfac14b837e8177 0xa660bf88f883f3))) (q (q (w 0xd52478c0e30905 0x2ee3ce80bb0b56 0x289a496c12d0989 0xd7423f49478cda) (w 0x215e3078856944f 0xccc524c17f0e91 0x296e1d184c094b3 0x184435586bf0db1)) (q (w 0x10041548a5d868e 0x15dc2e586330c76 0x23e22bbc5750cda 0x249c2914a5f8632) (w 0x298e1fd852094c3 0x289a354c6a9068d 0x1e4c4f5835d14a2 0xf2c1e883cf03f2)))) (q (q (q (w 0x210c3d287950f3e 0x1e444938576879f 0x1e8442185a10f36 0x29122bbc79f0f4a) (w 0x14c2528c78d05c2 0x11bc2bb8799149e 0xf3c1aa846108da 0x1e743d088430aea)) (q (w 0x2ec21c85a10bce 0x28bc310861f0f3e 0x148205dc5a50f4a 0x7e21e7c3fb0a16) (w 0xd540a985778762 0x26fe1d989be949f 0x7e2355c6ab068d 0x29963c983b114a6))) (q (q (w 0x299e2ba86690c65 0xf7a10fc21f0831 0x19ac290441980d6 0x29ae03583e094d3) (w 0x1bb235cc6b9068d 0x19045054a6d84ee 0x293652685e29417 0x29be3208127098d)) (q (w 0x192a538c32b0f1d 0x15c1de4a7389e6 0x1d2253ac5970b2a 0x13b43cc4a439486) (w 0x1e544f7850b10c6 0x29de27e864a93df 0x19ac3cc8a798c2a 0x29f626e864a94f7))))))) (q (q (q (q (q (q (w 0x9b40dc4a7f94d2 0x1492540ca070bc2 0xc3419e4a8389ba 0x29de05d8a76950b) (w 0x2a1e26983a307b9 0x1932544c4ed10c5 0x188c05d88431476 0x2a2e18b83069477)) (q (w 0x249c53fc3f514fd 0x18843d28a770f32 0x28ec3ce80bb138e 0x28ec53987969477) (w 0x227c3254a3b8176 0x2a364ef89c694ef 0x2a3e3ce80bb14ed 0x1e5453e83cf14c9))) (q (q (w 0x29fc4e343cf8f42 0x2a3c3cc8927079e 0x2ec3ce8a3b06aa 0x293a1e7c7a50c42) (w 0x1e740ba89eb13de 0x183c528863493d7 0x188c3cf87a10aea 0x18844f583cf0f4a)) (q (w 0x271c1fa88b293df 0x1e543cf879d13de 0xf3c2fd85950746 0x22ce05d862113d6) (w 0x186431985731501 0x1e844e383c706aa 0x22cc3cc892710ae 0xf3c30785fb0b2a)))) (q (q (q (w 0x1e7c05d879d0eca 0xf3e31089eb0f4a 0x29ec3d08a8d0f31 0x1e941e786690cd6) (w 0xf3e30f80bb0f3a 0x1bb230cc6690f49 0x68c14e476580d6 0x7660cf81d8853b)) (q (w 0xa6a30ec5490c39 0x68410a429b8346 0x77e0cf81de842b 0x161a42bc54510e9) (w 0x15142c245878a8a 0x162e2a2858a8b0b 0x26922c4c5450b11 0x67c49d48758116))) (q (q (w 0x24ee2a489c89167 0x22920eec54903b9 0x152430248a5834a 0x14ee0d2853a8c0b) (w 0x15ea101c1990405 0x1504308457b8a7e 0xeb61a083ac8c23 0x8121d5c3410755)) (q (w 0x14fc2be42058332 0x184e2a086128afb 0x112a144c19b0511 0xd0c224444b8686) (w 0x7260cb81c88893 0xd9a0e3c197038d 0xcfc1b24367867e 0x14d60ce853486cb))))) (q (q (q (q (w 0x25d229bc19d0a6d 0x2244ec49a58cd6 0x21ae336886a9393 0x200a464c3191191) (w 0x25ec48649119222 0x25be045896e921b 0x287a447c1a1111d 0xcac164497b8682)) (q (w 0x27be199886c93d7 0x120a50fc3330589 0xd045004a3b8a16 0x280e1978a029403) (w 0x2842527c50d0a4d 0x143c50b4a658a36 0x28361a18a0c8a1f 0x29aa50bc5090989))) (q (q (w 0x19ac50a4a6b8a36 0x28a624e8a28942b 0x29a245cc8b71171 0x19dc0014a698936) (w 0x19e633c80028cef 0x69a001c6730005 0x1a140d346738d06 0x1a1634381a68d07)) (q (w 0x69a343c689034d 0x1a9c1a341a78d16 0x1a2636885be868f 0x190a2dfc6cf0b7d) (w 0x1b8436046438dbe 0x1a9e37086ae8d17 0x1a5a347c6e10d1d 0x1b842df46978dc2)))) (q (q (q (w 0x190e37086428b7f 0x1a0a001c6e30005 0x1b8c1a346838dc6 0x1a1636e8684868f) (w 0x1b0a354c6dd0d51 0x1b4c34346af8da6 0x1a0635f86808d0f 0x19da35dc6bf0d75)) (q (w 0x1afc35546778d7e 0x1a5635186948d57 0x19e234dc6a30d35 0x67c00846798d46) (w 0x6ae0d58010833f 0x420d2c1a50021 0x68c00841a18342 0x1a8e3a380108347))) (q (q (w 0x4235fc77f0021 0x1e0c00846c18f0e 0x1b3e39480108d87 0x42368c78b0021) (w 0x240dc40118dd6 0x3600681b88013 0x14d2007c00f0371 0xd1429b41b9868a)) (q (w 0x6e629e81b88a6b 0x215a29ac53d0a69 0x11c4302453783da 0x1b4e2868a088c0b) (w 0x28c236ec5151415 0x145c53446df8a32 0x1b8e52c878c8dc3 0x29da375c35707d5)))))) (q (q (q (q (q (w 0xf3c05d879d0bfa 0x3400481a28e53 0x1dfe1e885e28e8f 0x1e823c1c31913ed) (w 0xebc0fc47878c32 0x215e3ce889c8f17 0x287a44ec5af138d 0xd5c1ee4a0981d6)) (q (w 0x10b43b283de9417 0xffc20c476587ea 0x3c00489068833 0x1c0aa4a31801a) (w 0x29a61d183de94b3 0x2a1253bc3190ca1 0x27ec3334a7b85b6 0x111c5004a7f81c6))) (q (q (w 0x2a0609384c4888f 0x172a542c5b50b95 0x38c2404a8d8b42 0x26b2548c4a1151f) (w 0x11c43274a938b42 0x2a5e18f864e952b 0x12840bf8a8f0e91 0x110454cc1910e16)) (q (w 0x18a454ec7951537 0x18945104a9f8dc6 0x18f454d87951543 0x1ca43d18a9f1547) (w 0x2a343254a9f8f4a 0x2a9e012819e954b 0x199a554c63d0ccd 0x12ac54e4aab8b6a)))) (q (q (q (w 0x14cc30785f2953b 0x2abe513879e955b 0x189c3cf4ab18c4e 0x12845584ab38f1a) (w 0x1e4c37181910e16 0x2802558c441132a 0xf6c24280e901ce 0x1cac09186670992)) (q (w 0x1c2c0bc81850e92 0x1d8c3cd84a1093e 0x13241ed847e81d3 0x1d2439581230cce) (w 0x6160748179030a 0x11fc072835d1565 0x3a40c2870b0902 0x1e4c31e84411562))) (q (q (w 0x18a437140e9932a 0x16e4312879e830b 0x1e4c24fc66707b7 0x1e540c2863d132a) (w 0x1e741aa846101d2 0x3a639487a310ae 0x3a20c2c441144d 0x1e741aa8a9f153a)) (q (w 0x3a639487a30f4a 0x297c4fb860f114d 0x1d8e26a81470c4e 0x229e0a383b509ad) (w 0x1d8c23889f714be 0x10c431487950942 0x64438581930a62 0x1e741aa82990dc6))))) (q (q (q (q (w 0x1e0c14c476390ae 0x1e741aa876308ea 0x1d8e07487970f4a 0x2a1c3c1c43908fd) (w 0x18a43ca84a106ba 0x1e4c0c883f50e16 0x1e7c33189950a62 0x1e4a513c6e30c4e)) (q (w 0x1d240718a3910c6 0x12cc3ca870b02fe 0x289c24a84ab08da 0x1d8c37186270f3e) (w 0x1e9442b879d06aa 0x2912259c0e90f2e 0x17ac31a47638942 0x1e340708667058a))) (q (q (w 0x16d43cf86290aea 0x63c3a4870b0f26 0x1ca43d1843102fa 0x218c42b85310f42) (w 0x1134312862914a2 0x5f642b879d06aa 0x215c29881930861 0x29161ab899e944f)) (q (w 0x2a3c3a4887508fe 0x10e422881910e16 0x1e543b18a2710c6 0x215c3ce835502fa) (w 0x1d8e55587a082fb 0x134450d8297120d 0x1e5c0be87a490eb 0x18da0bec4b301d2)))) (q (q (q (w 0x1e3452882c50bde 0x28e4548879f0c4e 0x1c2c3a484a101c6 0x1ca43d1819102fe) (w 0x289e42b89950f26 0x1e7c2dc87651491 0x113426986250746 0x14c43c98a270f2a)) (q (w 0x1e741aa817d132a 0x3a43cb87a510ae 0x18fc333417d8966 0x27dc18c878f0ecb) (w 0x218c3c987a10b6a 0x5f4236847503ea 0xd5407487970966 0x1ca43d188570f3a))) (q (q (w 0x1e5c28a8a4881d3 0x12ce0bf88fa82fb 0xc4c47dc2790679 0x3540d781b3056e) (w 0x3544d8847a81ab 0x1e7c528814d0aea 0x273c3128629017a 0x6440c5817f11e6)) (q (w 0x134c1f280550f3a 0x14c420e89950f42 0x3560be84d50966 0xade44180fb120d) (w 0x1134259c17f11e5 0x12ca06ac17d01aa 0xd5407480d50956 0x3563d288570f3a))))))))) (q (q (q (q (q (q (q (q (w 0x3a621c83a309a5 0x17820bec2ff0429 0x18f455544b38b52 0x23ce15d865090af) (w 0x192c32882bb0c39 0x289e1e48594939f 0x1e745184a4994ea 0x1122543c2271463)) (q (w 0x290432846b98d72 0x298c3d04a4189ba 0x2a3e30b8a3094c7 0x17f43038a490c95) (w 0x29263d180bb079e 0x17842ef8275085d 0x16e43cf8a9d8b02 0xd3c1948a310cce))) (q (q (w 0x273c328872b0c36 0x179c26e84e314fa 0x1e643c9863d0b4a 0x13041eb852094fb) (w 0x2a745184a9f8cce 0x2a7630d834f0652 0x2aa42da8a7d0f41 0x110454f4a7d8f26)) (q (w 0x16e43cf86250f2a 0x292431e8a7d1552 0x29263cb87930f32 0x1416281850506a9) (w 0x2aa253ec5330bf1 0x249c3cb879307b6 0x130621c84c0953f 0x1e8c558c621124d)))) (q (q (q (w 0x29263cc8a49153e 0x27a254fc8570f41 0x9bc51849e988e6 0x27a44e74ab384ea) (w 0xd2429d8a74956b 0x14743ce8a490b4a 0x18944e34ab7924e 0x12ec1e98ab69573)) (q (w 0x177c2bf8a48956f 0x2adc3d04a4987ea 0x29242904ab790ae 0x12ec1e985a50a3a) (w 0x16e43cf88570f42 0x2a72524cab71552 0x273c32586510696 0x2aa42dc879f0b4a))) (q (q (w 0x292426e84e30e56 0xf4c2f388570f42 0xe3c2ef48578a3a 0xe642f04a498726) (w 0x187c51f4a9d8bc6 0x165242bc8570f46 0xaa43084a3f8a72 0xf7255bc6330c76)) (q (w 0x10ba55dc3c3077e 0xd3c2ef85e11566 0x18cc2b989cf0696 0x1944325860f0576) (w 0x5c33c4ab38f4a 0x5e1f083dd008a 0x14741e985a51565 0x187c49384dd1567))))) (q (q (q (q (w 0x28f63b18a3d0f3e 0x2af62d383b30b29 0xeb21edc3db1479 0xf761f083dd008a) (w 0x87a1edc3db0ccd 0x15d42e585d3078a 0xeec0be84d4843f 0x16542cb84710446)) (q (w 0x16940fa89cf0ca2 0x1e443cd821f0f42 0x152c4cb84dd0f4a 0x179c55987a082fb) (w 0x294c43f43c59556 0x16e43cf868d0afe 0x1e8442b87970f3a 0x199c1e283db1556))) (q (q (w 0xf6e33d86ca878b 0x1e7a365c5a51491 0x1e8c2dc88578c3e 0x1a321e2c667078a) (w 0x28f60fa887f0afe 0xf161e2849f124d 0x194417f82230429 0xadc249449f89aa)) (q (w 0x1e7424f868d1492 0x113426589ce856f 0x165c1d983bb056e 0x169431289970b2a) (w 0x294e1dd84d6856f 0x17a45334aab8296 0x28c430d89ce9567 0x15fc2c0826f0d1a)))) (q (q (q (w 0x2b06159861c957f 0x28f443f8abf0bc5 0xff43d086ed0b4a 0x28f63ce83f507f6) (w 0x149a349c693038d 0xc1a51ec927147a 0x2b0e18d8abf899e 0xd2c51889cf0516)) (q (w 0x178c13a826f0b2a 0x1e8437685a5138e 0x1e741fa83fb07fa 0x11c424f426f932e) (w 0x16940fa8597139e 0x9bc4938526958b 0x18fc3c78a3d0c56 0x187c137c3c50f46))) (q (q (w 0x2b1e41d87a0947b 0x127c564c5fb0b2d 0x134c1dd85a503ea 0x127e26983a3158e) (w 0x2a7430b8583150d 0x16940fa887f0ca2 0x2a1e1fa83fb0f42 0x28f43cf835d093d)) (q (w 0x249c4fe879504de 0x28f43cf835d0f06 0x1b82137c9270f2a 0x1e5c2d28a41150e) (w 0x11fc25e8520893f 0xfec30f879f06ba 0x1e3c1e7849f0f42 0x1e5c31e87a30c82)))))) (q (q (q (q (q (w 0x18f430f87a2893f 0x1b861e2826f0f2e 0x11fc370835d0f3d 0xf143d2849f0872) (w 0x127e13789270f2a 0x169453a85fb0c99 0x141c18f8a6307a6 0x14741e783490696)) (q (w 0x1e8c320878f124e 0xf1413787970c7a 0x29d2370c49f09ba 0x2abc29c8a3f0792) (w 0x18f43d183d30b4a 0x1b8421c8a630f2e 0xf1413789270f2a 0x2b12137c49f09ba))) (q (q (w 0x293a24fc79d0a76 0x127c3d0853987f6 0x1e8c31f878f1556 0x124a370c3c504de) (w 0xe8c48380fb1416 0xfec26a84d30292 0x1e0e555849f0f42 0xc24505c2af0535)) (q (w 0x2a3251fc30b147b 0x15d44e783fb0cb6 0x1e0c22686250f3e 0x1b8424a84a90e16) (w 0x1e3c555849f0f42 0x196c3d287a30c7e 0x9bc310826f078a 0x1b8631087a2893f)))) (q (q (q (w 0x169454e83fd14d9 0xe5c1ce887e8f07 0x29b62f582c494c7 0x1a3426e87830a41) (w 0x1c2c254879d093e 0x9bc3d28a63056e 0x14863ce849f0d1a 0x1e843c1c3fb0a49)) (q (w 0x127e24f84dd0a42 0x127a290c2e11429 0x1b8224fc26f0c42 0xf1424f87970c7a) (w 0x3c4483426f84de 0x31422e43c581f6 0x1174269449f89ae 0x2a1e2c7860c8dc3))) (q (q (w 0x2abe18a820b0611 0x35242bc35d10ad 0x2b1e29884270842 0xd3c565c5ab139d) (w 0x2b3e2d789ce959b 0x9bc3cc8acd01a9 0x18742c88a0e959b 0xc6421c89f709a6)) (q (w 0x199c31f878f1532 0x273c2d287a10b6a 0x1e943d1826f0f32 0x2b463ca8acd0696) (w 0x9bc3cc8a63158d 0x2b443cb863d0ec6 0x23ea3b1cacd0f46 0x27dc30e81af0572))))) (q (q (q (q (w 0x18fc3c783190b5a 0xd2c3d189cf0cce 0x10a456387a10b6a 0x2b343b184af0a62) (w 0x1e5a47dc26f0f32 0x12bc56388fb1546 0x9bc3cc8acd0ec6 0x265a3b1c7a50f46)) (q (w 0x169443f8a750afe 0x14b43cb8a9f11f7 0x1d8c44f84ff09e2 0x9bc3cc83d30f3a) (w 0x2a3c32647638f46 0x2a7e3108794951f 0x2a8e137817f0f31 0x9be13781910f31))) (q (q (w 0x128407188570905 0x1d8c3d2826f0e16 0x1d8c54f8aa30e92 0x13e427a835484df) (w 0x1a1434c820289eb 0xf7435988c689f3 0x1a1613b85e287bb 0x20fa34cc5a70b29)) (q (w 0x177a3b1c473079a 0x127c269483f8b4e 0x16b44948650893f 0x24a61d98a2290af) (w 0x2a7e2d6831d0ca1 0xa6a551c31b0c9d 0x2b1e18283090186 0x2b362d683290ca1)))) (q (q (q (w 0x3561a5834f01a9 0x28c2568c9df10fd 0x111a193c3270652 0x2b34395443f887e) (w 0x20fa223c4dd09c6 0x1684326483f93be 0x2b561e6835495a7 0xcf256bc5b10c99)) (q (w 0xe8c3754ad9862a 0x218c236849e8dd7 0x2b76220847e95b7 0x127a56fc46d10c5) (w 0xec41aa4ae1875e 0x2b96112821495c7 0x1ace46386b30755 0x218a573c5ad0c99))) (q (q (w 0x2aa2574c47708e2 0x13d426b4aeb9086 0x11fc00c836689eb 0x2b2c1aa40198902) (w 0x167c02783ee9597 0x2a342ca4aed8772 0x11ce2398ade95df 0x1a6256fc36b07d5)) (q (w 0x31443a46998762 0x21d61da886309ae 0x2bc619183211461 0x1e62579c34b0a0d) (w 0x28b42924af58a46 0x28b63d084a90e16 0x2ae2546c3f51519 0x124a55cc36907ca))))))) (q (q (q (q (q (q (w 0xee41e28ab90982 0xadc2ca87970746 0x12a438584950b4a 0x1e643d28af5145a) (w 0x9bc3c9879d0a76 0x18f415b8796878b 0x12a43858a2d078a 0x1e8c3cc8af5092a)) (q (w 0xc6418242b78f4a 0x1306192864e878b 0xade3cc82b714c1 0x2142516c3b907dd) (w 0x6c1b248518762 0xec41f543658aae 0x261e20889869573 0x15da4e2c4171389))) (q (q (w 0x27a41aa45778692 0x281a57ac5a514c6 0x18845304af78b02 0x16541e489d094c3) (w 0x2ec2fe86070c96 0xada05dc79d079e 0x254215bc79914c2 0xddc1f9495186ae)) (q (w 0xfd4293879893a3 0x1e4c15b84dd10ea 0x18943ca4a6184de 0x165c1dc821495f3) (w 0x16942238a410b2a 0x2be44cb8aeb088f 0xadc3cc87970f46 0x62520c26f0f26)))) (q (q (q (w 0x1e443cd88c70d4e 0x149a00cc44104de 0x137c2708019080e 0x1e5c52087a10a96) (w 0x663cc82b70f46 0x642238aad03e9 0x1e6415b863d09ba 0x1e5c3d18a410882)) (q (w 0x288200cc26f0f26 0x1e4c00c8997088e 0x1e6415b863d04de 0x2b3a00cc7970f46) (w 0x249c00c4aad869e 0x663cc8a4108fa 0x643cc892714c1 0x79c0ec4a418c4a))) (q (q (w 0x2b3e26e886283b3 0x5f2575ca610031 0x193c57483550702 0x169410a884305fe) (w 0x135c2cf8595133a 0x1e741da892910ae 0x64137879309ba 0x147c52089970f3e)) (q (w 0xadc575846b0f32 0x160c20b887e8033 0x19443008327079e 0x137422385a503ea) (w 0x2ada0bec4e30e56 0x15d4193c6ab0db2 0x2ec3cf87a50702 0x1e6c0be87a10c3e))))) (q (q (q (q (w 0x179c13787930f22 0x1e5c26f84e10032 0x155205dc799056e 0x2ac405d417d86ca) (w 0x6205dc0190f32 0x298405d40198c42 0x663cc8019124e 0x2a9205dc4410901)) (q (w 0x296c1f542b78c1e 0xf3e07180ba86cb 0x1c011845f0925 0x147e1b4844791ea) (w 0x2b2a2aac4ef15c1 0x2a6c3d2479b913e 0x1e6c00c84af0f2a 0x1e8c00c879d01aa))) (q (q (w 0x18f455048578f2e 0xd92520c7a30f2e 0x1104333884306d6 0x1e5c31e8a410f2a) (w 0x14c43d1889f09ba 0x1e7406a815310ae 0xd9600c826f0f26 0x2a6c0bf851f0f29)) (q (w 0xe4c2f183f1014e 0x1e8c3cb8ad10b4a 0x54c42b8531113e 0xd9400c879d01aa) (w 0xd963d2826f0f26 0x1e9417086230f19 0x18ec39484b50e16 0x1e8430f879f0aea)))) (q (q (q (w 0x641b287a5092a 0x288430f8364896b 0x53c0628a8690af 0xc14183864d0426) (w 0x18d418c827b0c1e 0x1e343a480eb058a 0x1e7c2ba817f1443 0x188c3d28a510c3e)) (q (w 0x1e5442b86410f1e 0x1e841b287970c42 0x54c25a85310a02 0x9bc3c9879d01aa) (w 0xd2457a44b58032 0x288436e878e90af 0x29440bf87970e92 0x14c428084dd0c46))) (q (q (w 0x215c31087950ae6 0x27741d187a502a6 0x1e7406a8ad10726 0x1e4c1b284b50e52) (w 0x21d21b2c01904de 0x3540a9836509e2 0x9bc3c980190f3a 0x19445038af08033)) (q (w 0xd9633587a484df 0x138c26344b58f32 0x1e8430c801890af 0x1e54255879a8c33) (w 0xe7439487a31536 0x193a43ac7a50f3a 0x14ac54d87a30c2e 0x272c5788a310f2a)))))) (q (q (q (q (q (w 0x17942d785b104e6 0x1e943ce88750bbe 0x21d630b864c8b5f 0x160c1108339151d) (w 0x2b442cd88fb0bc6 0x48c26383a3145e 0x227c27f87490e56 0x5fc0c584dd09fa)) (q (w 0x1e743d285af0a62 0x6425a87970ca6 0x16044cb45af8c32 0x194453a826f15e2) (w 0x13f439487a5145e 0x16bc4ef8421084e 0x6425a879d0c32 0x12d61b2801884df))) (q (q (w 0x2a6c3ca8aad1395 0x1e5c3ce87290f46 0x643d286690f42 0x298c44f84b50f32) (w 0x1e743d286690f42 0x16be25a87990032 0x1e541b4851f07e1 0x13f43cb87a31536)) (q (w 0x64c0bf8531113e 0x12d43cc879d0b5e 0x120a28fc26f0f4a 0x128407184c70dd6) (w 0x48c28f86210f2a 0x6440bf870b0e92 0x1374280872b0f4a 0x1e5c00c86530a62)))) (q (q (q (w 0x12d43cc826f0b5e 0x16be14289ea8a3f 0x6428f841b0f0d 0x9be25a879904de) (w 0x2ad228fc0c708b9 0x298c27887290b4a 0x1e643d286690f42 0x12d61378019096a)) (q (w 0x1e6430cc4f10a61 0x12d4137801906ca 0x10e453484d286cb 0x1ac1fa86551532) (w 0x9bc278817f0e92 0x1e8421686ed0f26 0x19ac3cc83650cd2 0x2b12375c0190f4a))) (q (q (w 0x113429d84d30776 0x109c39486eb0f2a 0x1e643d084f113be 0xd943d2866b0cd2) (w 0xd9613780190f3a 0x1e84375c4f11329 0x1e9433586690f32 0x6413784b506ca)) (q (w 0x9be32c85268033 0x14921b2c5330aad 0x196429144b5881a 0x1676301859c8e53) (w 0x180e0bb82e91485 0x135a3c3c2130611 0x834184479d93fa 0x4be09788ba93d7))))) (q (q (q (q (w 0x14924fec1fb0469 0x83c1854a2189c6 0x290629387b0945f 0x149a097c131025d) (w 0xc2a098c49d0a16 0x4ac33c4a518426 0xec442941298252 0x296e0a384da90a7)) (q (w 0x1ed4007800d1175 0x29a627e865094c3 0xc22547c3fd0ddd 0x8fc0ec4a99827a) (w 0x138c50b41d9804a 0x29860048a609537 0x91a550c5b90f55 0x122424f4ab180fe))) (q (q (w 0x83c1844ab789a6 0x176e2ed8244958b 0x22ea565c25d0489 0xfca570c10501fe) (w 0x77c1244aeb811a 0x15bc1244af191a2 0x135c06284d295f3 0x2bf604a83f095f7)) (q (w 0x22ea57fc3fd149d 0x2982580c143027e 0x12a43de4a618f6a 0x2c1604382469607) (w 0x2c1e2b183930b11 0x43a584c56f03bd 0x77a248c02b0922 0x1ec45d4b0b83da)))) (q (q (q (w 0x73c120407b8102 0xc541898a60961b 0xc240618304961f 0x1bbc1fe87b09623) (w 0x221c0418a8e9627 0x187c3dd48878f1a 0x17f4238861c951f 0x1b6636c8610962b)) (q (w 0x25c1f74b17854a 0x2c6e34684d49633 0xa6a58ec41707d5 0x97448e4b1f8566) (w 0x21242e94b21835a 0x2c961e3842e9647 0x2b52593c0bf0345 0x2ca626d84d708de))) (q (q (w 0x83451f4b2b871e 0x6840cf8248965b 0x41407f8890965f 0x2cce1ab85589663) (w 0x2b962cf8ae50b29 0xfba59ac40d0de9 0x167a595c3f31656 0xf442834b37876a)) (q (w 0x1bc259cc64f0c9a 0x15cc2ab4b3b84aa 0x2cfe1e68436967b 0x15625a0c24b0465) (w 0x9b456c4b438386 0x504060816c968b 0x14005810e968f 0x2d26237845c821f)))))))) (q (q (q (q (q (q (q (w 0x2c6a5a5c1c3102d 0x2c6a5a6c355089e 0x2a561a584f3152a 0x5d25a7c06302d9) (w 0x2444984b5182fe 0x2d561c9837e96a7 0x222a5abc2af0539 0x16c4b04b5996a2)) (q (w 0x3340ae496180b2 0xf2c2cf40cd824a 0xffc53541258b2e 0x1b403b86e896b7) (w 0x1d4403486f296bb 0xfec3794b5d96ba 0x2d861ff85d296bf 0x2d8e19a83310e95))) (q (q (w 0x28ca5a5cb4b0f61 0x3ac2404b658cda 0x1d44090873296cf 0x16d44a34b698f82) (w 0x1d740908740928f 0x16a42cb4b6b8f9e 0x199432f885696db 0x2dbe132870090af)) (q (w 0x209c00680090d81 0x168426e8a7696e3 0x97c12d800896e7 0x97c12d8b7096eb) (w 0x97c12d874696ef 0x34004876c96f3 0xcac3d74b7b8f96 0x22343a54b7d8f8a)))) (q (q (q (w 0x29c61988a70911b 0x240d0819f0481 0x2243ac4b7f801a 0x2e06106800d048a) (w 0x245c1c1770eb1 0x2e043be8b7e970b 0x1df65308333170a 0xccc3be8b83001d)) (q (w 0x2c44351477d94c2 0x9141208025009a 0x1345534b818612 0x81c553c2450482) (w 0x2e162208a169707 0xc241038b111705 0x1df418a8b83840e 0x1df617682eb05d2))) (q (q (w 0xba40bb8b630c05 0xcbc3d346038efa 0x3c5bd477d8666 0x1df40bb888c96f7) (w 0x290a301c2e90c06 0x13743284a4396c6 0x180e19d860296c7 0x2a9a3bec77d1119)) (q (w 0x3c5bf4b879622 0x2e1e5c3830896ff 0x117a5c4c4410bed 0x1a8a22fc4cd08de) (w 0x3c3ac8009001a 0x11dc30e4b8b8eb2 0x2e3e3288b8d8c9a 0xc0a5c8c2cd0609))))) (q (q (q (q (w 0x124a181c2410596 0x23c0d54b9388aa 0x11042f94b958112 0x2e5e1fe85248be7) (w 0xc125ccc0c709b5 0x229416685970456 0xad41824b9b8416 0x7bc0f48240973b)) (q (w 0x16b45c68a9e973f 0x8945c84b8d863a 0x2e8e32f8b849743 0x116a5d2c31d158d) (w 0x262430e445b88de 0x21f643e82251313 0x165a5d3c5b11641 0x2eae1048ba98b5a))) (q (q (w 0x2e725d6c08f02d9 0x10343f74b9d855a 0x74c1244baf87fa 0x50c09f88929763) (w 0x2d7c2934bb38f8e 0x2d7e332865910d6 0x13125dac66510d5 0x1c5a5dbc6650cbe)) (q (w 0x28d25dcc8110952 0x277c2f24bbb8952 0x2efe1ff83e0977b 0x2f0633286591421) (w 0x2f0e3cc86ed0f26 0x1f3a5e2ca150f41 0x28443e04bc790d6 0x1e7c5e287989423)))) (q (q (q (w 0x1cba5e2c7a50e16 0x1cb25e4c7c709c6 0x12a44354bcb89c6 0x2f3e2d285e0979b) (w 0x2f463db8a150f71 0x91c3d5853715f9 0xfd444383fd0bca 0x28543dc85270f1a)) (q (w 0x1ec425486250f6e 0xcec0bd817f0dde 0xcac196870d0f7a 0x180c16d86650cb2) (w 0x7a40ef4bd38c52 0x2f561228241011e 0x199432c80951421 0x2472508c4a914e2))) (q (q (w 0x284412381e90b4a 0x18943e68a150f9e 0x1e9c53887cb05b6 0x2f4c38787d30c52) (w 0x99c5e34a118c06 0x1e9c53886651422 0x1c3c3e984a90c52 0x1f1a508c60317a6)) (q (w 0x2f4c5088a7182fe 0x2f5e0bd86f09423 0x28d2508cbd31422 0x2eb25e9c6650cb2) (w 0xcdc1834bad820a 0x2f6e1078a1097b3 0x1894177825f17a9 0x18a43018bdb173a)))))) (q (q (q (q (q (w 0x51c1844bd59422 0x2f7614d830697b7 0x2f7e593809b02d9 0x1eba5eec95717b9) (w 0x22ea5f0c7970662 0x1ec25f1c9070662 0x2f725f2c7990662 0x2f8c0a18be78c42)) (q (w 0xcdc5ea8a110c52 0x1c345e887bc97c7 0x7dc5e78bc50662 0xa4c5f282ef0c4a) (w 0x180c16d8957060e 0x2f545088be3027e 0x2f160bf83370676 0x1e925e8c6590c6d))) (q (q (w 0x1964385872b1776 0x28d25ddc6030cca 0xcc4386872d1606 0x18a45f28be11776) (w 0x2f5430186650cb2 0x2f9a51ac17f02e2 0x1c51a81470c52 0x28465088337178a)) (q (w 0x28d63dc83310f41 0x2eee3d683310f29 0xd741ff806d07c1 0x1ca25e2c6650cc6) (w 0xcc437747298cca 0xe945064bd58dda 0xc6c18243a58752 0x22ec19986a28753)))) (q (q (q (w 0x2e2c1998a60941b 0x1ca626e872897c7 0x28ea5f3c20f0b3d 0xccc3d84be981ca) (w 0xccc3ae4beb8eae 0xa5c3a84bed8f72 0x116a5f7c3f507fe 0x116e3068621099a)) (q (w 0x2ac2266c1d7048d 0x10a41aa4bf1839a 0xa412344238846 0x9745c54bf38046) (w 0x11dc56a4bf584c6 0x2db61048b6c95ab 0x4ee1dd813b09ad 0x10d25fbc5b70ba5))) (q (q (w 0x10ba219c4330692 0xc7c54c4435869e 0x2fe618c833c9533 0x2fee32e86530a4d) (w 0x2ff63af863d0ea9 0x23ce2d288f303e9 0x2b563268ad50ca1 0x2a725ffc4410ea5)) (q (w 0x902600c5b104da 0x1540a64c038ac2 0x2a063208a80980b 0x2fe2603c9df0a61) (w 0x16943264c0984e6 0x30365ae82349817 0xa2c15688e51485 0x30462158354981f))))) (q (q (q (q (w 0x162a609c13d09a9 0xd5260ac1f7073a 0x225260bc5a70afe 0xfba44ac0350066) (w 0x2bec3514c19876a 0x54c046809309da 0xed43ac89f307e6 0x249e49387989837)) (q (w 0x30763e984a10e1d 0x18a43d284a10f29 0x1c5260fc78d0e16 0x1fda610c70d0c52) (w 0x1d4c40184a902fe 0x5fc3d84c238c52 0x308c3be8b03184b 0x12843864c239842))) (q (q (w 0x5fc3b04c278f7a 0x308c24e84a1103a 0x30a619582f1065e 0x1c8c24d817f0e31) (w 0xbc46118c290e0e 0x162a611c32b065e 0x128438c43998732 0x127440e4c298936)) (q (w 0x1c52615cc290e46 0x1562616c7f70952 0xd3c218455986ba 0x30b44014c2f8696) (w 0x138c5404c319856 0x1c8424e881a9867 0x96c191833c986b 0x9944d486e8986f)))) (q (q (q (w 0x239419e875d0496 0x30e602782409353 0x308a61dc3f50a61 0x126c3a94c3d82ee) (w 0x1d5c61fc6290ec2 0xcbc4468c230322 0x21ea446c2f1187a 0x30e4123487b8422)) (q (w 0x9cc1368b8a9847 0x30f630f875e9873 0x31060f981ed048d 0xc0a621c0ff02d9) (w 0xb9c1728b7f040e 0xd7451d4303867a 0xc241068b26988b 0x1a6c35b4c47860e))) (q (q (w 0x31261078a0e8d37 0x312e139826d14c1 0x31363dc83fb0f55 0x2c62627c0770f55) (w 0x3cc45d4b19852e 0x150c45240f381da 0x14ee2a1853a914b 0x2c2222fc0c508bd)) (q (w 0x30a46164b09805a 0x3ce07a80f29853 0x1d1a07ac61514e5 0x17ac58b4747801e) (w 0x2c5e28c8b6694e7 0x2e9a5b3c5110175 0x8245654ba7836a 0x61628981849597))))))) (q (q (q (q (q (q (w 0x1e0a5cdc1b51735 0x6cc5c647838cda 0x305e2a38c16971b 0x28a25b0c5b516c1) (w 0xd0c35c4a298a16 0xd061a086b28d73 0x1e2a359c3531529 0x146c20c478b8692)) (q (w 0x2a4628c8a908833 0xf3a54ac5110991 0x146447843cf8a2a 0x30b6335852691e3) (w 0x29fa51cc5171471 0x16cc10f4a7f8a32 0x31462848522843f 0x27604e8005013d))) (q (q (w 0x27e08680070221 0x1e0a086c51115b9 0x14345b241118a1a 0x1e0e0da8b208a23) (w 0x303a56ec00b1659 0x16d420c42af855e 0x23ee1a488fa8833 0x27a10fc669043d)) (q (w 0x265a590c17b031a 0x2b02596c56b0c12 0x1f2c5bd4ac18bfe 0x14003814c96cb) (w 0x291e2d98a4696f7 0x1eda607c4f115f5 0x5fc5204a8f951e 0xcac44686650cb2)))) (q (q (q (w 0x2bc2520c2f10efa 0xf3445c4c5386e6 0x2a742f181af069e 0x2e1245cc91d1342) (w 0x296262ac65f024e 0xed45954a59800a 0x3166499833c98af 0x1bbc3dc840d1849)) (q (w 0x91c62dc26504ce 0x317e0bd86ee98bb 0x1df41968c5d0f19 0x3176520832b05e2) (w 0x1df40bd817f1625 0x2c4e520832b05e2 0x159e01685671615 0x5fc377840d0f61))) (q (q (w 0x159c2f287b902f6 0x1eac52083f507e2 0xbc43be832b1626 0xbc43be8c5b18ba) (w 0x2904195832d0f1a 0x2c4c4438c249627 0xcb4178877d1482 0x16942f1432b8656)) (q (w 0xcf2520c3f5110f 0x2dfc589c2e50642 0x3176172833c98b7 0xb945bf4c6196fe) (w 0x151c53a4c6385ce 0x2472632c54306a2 0x247c12281b5044a 0x28c2633c24703aa))))) (q (q (q (q (w 0x9ba634c2e705ca 0x1e64520888d0cca 0x1782137c17f065a 0x316c635c5450a8e) (w 0xcac137891f18ce 0x189c31188b898db 0x254041817f0b4a 0x9bc6358c6d0656)) (q (w 0x318c4528b6c84df 0x23e419787591173 0x31b6178832b04de 0x8ac11184b10f05) (w 0x7540e5891c8457 0x1e0e45285948963 0x308c123809907ce 0xb643118b5698df))) (q (q (w 0x31bc5abc0070046 0x178c25882470152 0x31b419e85a50eb2 0xcbc195826f11f2) (w 0xd745df426f85e2 0x2efe2718c548963 0x149c5af8baf0dfd 0x1e625afc6650cb2)) (q (w 0xcaa62ac6ed10d6 0x21e43ad4c6d8c4e 0xcbc32c875d0ec2 0x1fda637c26f111a) (w 0x198c37c88ab0962 0x12c6031832d0cca 0x22ae137888d16be 0x22ac3f68511102d)))) (q (q (q (w 0x2f0440c48ab911a 0x5fc45586ff0fde 0x2234455c083012a 0x18a41238c6d04de) (w 0x22345da4b5f8656 0x31c6197826f0eba 0xfac20a8585007d 0x110409384c90746)) (q (w 0x197c4d78c1b0eaa 0x62c39281910cca 0x2d5c04c8c710eae 0x31b413786e9048e) (w 0x188c3af86290ea6 0xcac19e8c2305e2 0x2e2a01fcb5f065e 0x88c01f85858642))) (q (q (w 0xcbc5af8241067a 0x1d445198756807f 0x1d7401f8b050326 0xcbc332865916be) (w 0x31ba01fc26f111a 0x18a401f82db1156 0x9bc195888d048e 0x22345e0403f98da)) (q (w 0x26be5998afc9157 0x205c37c83ff0fce 0x7540dd86631092 0x5ec0bf832b007e) (w 0x15d44d74b5f87ea 0xfec20687030de6 0x9bc3318b5f10ba 0xcac01f81d50376)))))) (q (q (q (q (q (w 0x20ca4d7c3f502f6 0x1ffc4068bbf0c46 0x3f446086290282 0x270c12280570d86) (w 0x206437f8baf012a 0x9bc1fa89af0e82 0x5fc195803f03a6 0x20624d7c17b02e2)) (q (w 0x2234137817f0a4e 0x2d7e4d786650cb2 0xfcc420887306fd 0x206a60dc05700a6) (w 0x149c3fb8805021a 0x199432c83570c46 0x5044d7817f111a 0x67c07e816d0c52))) (q (q (w 0x75404a82451836 0x31be195803f03a6 0x16442838623139d 0x31bc57e83c71256) (w 0x5b431481410ce2 0x91460d819f01fa 0x7540e9826f012a 0x5c40bf832b007e)) (q (w 0x15643fb4c1b82f6 0x198c42488170fce 0x199432c86290a4e 0xfc0ea81bb111a) (w 0x2d7c4d7817f0656 0x161419e45599836 0x10c42984585986e 0x11be1a5834f08de)))) (q (q (q (w 0x1612481c35d1205 0xcac01f81cb05b6 0x196431d8559065e 0x1d6c3b08575111a) (w 0x1d74195803f03aa 0xfe197826f0ab2 0x199414c817b18a9 0x1e8417888f9111a)) (q (w 0xcb401f826f0ab3 0x165402b8214807f 0x19c052426f8b2e 0xf6e1ed857c80cf) (w 0xa622bec98d0c99 0x2234394429985e2 0xa6619682990f32 0x9b413988f31461))) (q (q (w 0x156414c832d007e 0x40c5974299865a 0x233c46040fd81fa 0x270c04a8a1b00ae) (w 0x2efc1da86f6865b 0x1c0437a81710dce 0x270c19586230c52 0xcbc01f82650dd2)) (q (w 0xfec13286f30532 0xfd414c803f081a 0x1be41ff87e68ab3 0xcb4132817f0b0b) (w 0xfd414c803f0656 0x110454a432d8ab2 0x2012467c65f0e53 0x230408e88cf076a))))) (q (q (q (w 0x16144e180fd0746 0x205c40d84b10fee 0xa6401f826502fe 0x188c313855907ea) (w 0xcb6196832b0c52 0x6ec11f8b3307e1 0xfd4331828d05b2 0x97c12d8b8b05ca)) (q (w 0x99437483ff0ea2 0x1d842ba8299007e 0xcb419586270eb6 0x234351423f865e) (w 0x1404327428d8126 0x49c30787250642 0xe8c3aa88cf14ce 0x223414683ef1832))) (q (w 0x97c12d8b8b07ea 0x99437483ff0ea2 0x15643ab8299007e 0x188c3af86270eb6) (w 0xcac31487530ec2 0x258c32f065a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,67959012582317134502898406325194252306),(12,95663820357678),(31,11811676219),(32,2564878375396853967686837950728964239877324935),(51,2951834862553510510599),(61,7637771781922016583734),(78,927837191354318991),(79,963870386419859607),(93,4243174525351855054870),(102,3394610770115943407635),(106,1013427025824710702),(116,120960976576587),(121,716156463526002742),(122,133606502260949),(126,6752296548333794738314),(134,517963990832963654),(135,963870386017198219),(136,62128917282895),(137,7896026205551691227270),(146,15168282794),(148,123615100291544634567647238),(151,6715331001493094449206),(152,576514084456497177),(157,120960977182859),(168,981886983952629915),(169,1026944424327389391),(186,1835103),(190,807170154911494033511581073480),(194,4243215057748501389391),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,14905419600110310195234),(212,92918531571846),(213,99515601338502),(220,23757373539),(227,10847144907794660253702),(228,10847144912192706764806),(236,100067437764751),(237,1035927981531660455),(238,134706416525492),(239,1035927981128999046),(248,33249260347934903160397838),(250,16376537308),(252,8486466158589753508040),(257,1342097980676988938),(258,1342104577746755594),(266,837765199746654346),(271,2454451367624260240012137969811522),(277,8892181924474703437997),(287,5534685313385932251195),(311,1062973769357050028),(324,11289920815357093109778),(326,7637740263321761865758),(331,114363102478471),(332,11677458491),(333,1089971177462849682),(334,1089973376486105234),(343,8892172916176138256447),(347,66495642972270760446197840),(385,68915708536079325194477722),(403,21270102386402460536704071311141961794),(405,12214329403),(406,716134468595212347),(416,30226244894692669982834698),(419,14499591248083033849922),(434,1022377595532795942),(435,12027736546106405347334),(460,131957033410728),(466,2028466291749516073564784185065478),(468,102816485359786),(469,1486230763086635018),(470,1486237360156401674),(482,12550815914),(487,4243161012903637934105),(493,2434149150677748454006948261855266),(494,149740858701929592713018559943918014218306),(508,4722803383716452884553),(521,1026937277300465809),(524,508950193568473105),(529,1026944424327389329),(537,1080987069898670224),(538,8265100726655300206736),(543,2332724719933924086383570313297926),(547,2698686931139677587672924088657123715102933135),(548,12470512451469814947858),(549,12470512453668838203410),(557,73753441132047226266411154),(559,133055739748507),(567,72543851184605551442641040),(569,120411087610063),(584,896316391606640786),(591,8929215044004330766538),(598,1026940026482163865),(600,657587673439395899),(601,132506721845421),(602,4722875442960161013777),(604,4464391319254533873686),(608,16376365213),(614,1040428282691043463),(634,8412701696994047139994),(636,247603725590029681966163705866),(642,125359158263965),(647,436896997308620825),(648,62128917250127),(655,1089988771796639923),(656,4464621029226963197977),(660,12550750362),(666,23757471843),(667,15637995687),(668,576522881220673615),(669,1859799),(682,73148314107924214735036621),(684,508960089643147323),(691,128106460790951),(694,133056142303399),(699,1035945575999725773),(701,13282160193960348811304),(702,8707709949897719087160),(706,8265069165717538734161),(707,131957033582760),(708,128108541313192),(709,131957033337000),(718,9039999100583060857002),(721,102816082608270),(727,517946396431925270),(735,14352071353534037737518),(746,252231819058208793),(749,8892398111550401233038),(761,4501528034770401583191),(769,12416393279),(770,16443400371),(776,1675403390463148084),(777,1675405039931916340),(780,123709756735696),(782,134706416484532),(801,1751967882663379002),(823,14351864145614343323654),(824,8486466158039661658246),(825,14315123789751604543522),(826,2312442300355490579888528234397714),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(832,3318037),(833,14499591230488700059682),(834,132506990542993),(835,14794739135668052885538),(836,14462751817976295047214),(837,3187043),(838,125359158419656),(839,3186983),(841,14905428604010761609222),(842,3350823),(843,3186987),(844,132506319446221),(845,2711851),(847,3186995),(848,963869287847886934),(849,711649014735487006),(850,2028448957264014187361744988487686),(851,3187015),(852,14647165200672710262850),(853,14942313105852063088706),(854,15052993570294320398402),(855,3285347),(857,120410818969754),(860,282280555275775397087943393298),(861,3318099),(863,1035908187906162790),(864,1089951383434608754),(865,1080944184179867760),(869,16174883015),(870,33249260347934903160397866),(871,702641815480746012),(872,80273610948728),(873,508960089509019662),(876,1819518578539003956),(878,414381198463688735),(879,396364600662482975),(880,73148129640483477639479442),(881,1013409983393947694),(885,1085491219953025231),(900,684627416971264024),(916,4501523517975896342554),(931,1026919683100868776),(945,125359158403281),(946,4722884457306241089595),(948,124259646652605),(950,837749804301860922),(952,986406529451647123),(954,4501523521823851372599),(956,4243030392569445408806),(957,8744333213820420489264),(958,102266796490815),(959,1085489020191482032),(961,15839346871),(963,103366643630219),(965,8486488679886492393677),(973,1089996469250457800),(974,66196141802131443843579992),(1052,8264925050529462878257),(1053,508960089509019718),(1054,126457662546031),(1055,8892375604000980631757),(1056,113813011112078),(1057,131956831797359),(1058,33247747651866065744683025),(1059,4058747620858488348719),(1060,1035951067181686880),(1061,1035951069798907993),(1062,1080987066072694873),(1063,6420237140058287759494),(1064,113813211979918),(1065,113813212225681),(1066,8264979067335235330075),(1067,3579078218551902052378),(1068,576514084523606047),(1069,8486484160886587252763),(1070,8855473062466563088465),(1071,8855148803293056737310),(1072,4722915984153504366654),(1073,120960977617103),(1074,9039999100584269144266),(1075,1094478076094898346),(1076,8855419025868775497821),(1077,508960090515767313),(1078,4464391319254533922841),(1079,1026941125658230984),(1080,8043712770668483002454),(1081,968374535870169230),(1082,133606502006965),(1083,4464621033075656671270),(1084,4722911480553876947000),(1085,129754184671371),(1086,1089974475997683883),(1087,16175136976),(1088,16175087818),(1089,68916704763853643288092819),(1090,963850593868234838),(1091,16174940336),(1092,576514084792041503),(1093,119861130018911),(1094,5973205051),(1095,66196326350660617758793871),(1096,981864992377716826),(1097,1008886590141939808),(1098,16617053857904990317674203731435069449),(1099,8412728729038447321295),(1100,1026944424931369167),(1101,4243030392569445408790),(1102,8892366596800584982728),(1103,125359426871496),(1104,797233351916126238),(1105,120958897004723),(1106,1859767),(1107,990912328437817503),(1108,14765490293),(1109,436892598792577041),(1110,990912328639144083),(1111,117661569892447),(1112,68916852360327530240622734),(1113,1035929631336022183),(1114,34156212967058508525740046),(1115,1876188),(1116,8892357565960152285359),(1117,819735405792378934),(1118,15839494325),(1119,1008923976489705526),(1120,932341340804694166),(1121,103915594293390),(1122,932341891634380959),(1123,14315123807345938333762),(1124,102816753746073),(1125,1876156),(1126,1080977170870689822),(1128,96218677321870),(1129,102816686686381),(1130,12550815898),(1131,986391133402873998),(1132,842260551895662682),(1133,102816149790886),(1134,788217356300238987),(1135,842269348257251467),(1136,5276264235128024588330),(1137,129755929600175),(1138,132503769120943),(1139,8302030243598126940214),(1140,36876480672772091640733722),(1141,123155906568222),(1142,16107962497),(1143,123157517180982),(1144,396364600662286361),(1145,16175038645),(1146,62871780463815627174445190),(1147,125908443971679),(1148,102266259619903),(1149,8929309619046347030729),(1150,1035941174596984862),(1151,8929260079443331440723),(1152,119857371611231),(1153,594280737921245419017020424222),(1154,113260301844575),(1155,783706608773414958),(1156,1035945575864721494),(1157,927821796849270862),(1158,8486322025257252348046),(1159,986406529451376791),(1160,963857737203523639),(1161,126458870636646),(1162,932347939015483531),(1163,4058499894839288782862),(1164,1035923583082487942),(1165,1085481871218122919),(1166,8892393619499202773160),(1167,100617059377294),(1168,8486340030308973068315),(1169,846779546565255338),(1170,102816619602090),(1171,1008923975952834606),(1172,15168397517),(1173,1080987070167130256),(1174,36875705900513246224801823),(1175,3210012722792375828505),(1176,1040445877024571527),(1177,101717040799896),(1178,4722911482202070384665),(1179,36876480528639309231087642),(1180,38690090848701209583083600),(1181,134704738697353),(1182,586853100120615959383702765616),(1183,8486484158686758821927),(1184,4722911482202741473305),(1185,103366642786347),(1186,968387732895285383),(1187,508966138500882511),(1188,6530642832140206948366),(1189,38689795687284129957011473),(1190,16376365243),(1191,8929215041255350165650),(1192,113808983597127),(1193,131949046661206),(1194,7651246166),(1195,102816753819802),(1196,14764908605),(1197,102816149790862),(1198,1103514963975757970),(1199,16616688732438838669006218255830958086),(1200,16616688715103144019930474951534026758),(1201,8892375592454631850127),(1202,1008893734148317239),(1203,103366375375017),(1204,8053899350),(1205,8053997654),(1206,7651115062),(1207,8080637788415165923467),(1208,806178421851078678),(1209,38689795687284131097870353),(1210,4722911482202741465113),(1211,936862532081139847),(1212,4464391319253728567318),(1213,23576857725373137717116934),(1214,16376496315),(1215,14764843069),(1216,1085497268072218825),(1217,3800308533151081553942),(1218,4722911482202137485337),(1219,1085492868750647503),(1220,1103514965451964596),(1221,33249260347934903093248014),(1222,1103452285570842680),(1223,16175087786),(1224,120959903695019),(1225,3210012722792375926809),(1226,1085491220020134095),(1227,16242229475),(1228,896313094615187591),(1229,124256223715467),(1230,15167873163),(1231,120410416398478),(1232,72846488503903778604712080),(1233,15167774859),(1234,544999333096251417),(1235,120410617798810),(1236,3813548620317305415431797154258974),(1237,1049409090042396728),(1238,6530723924975274524752),(1240,1103452285570973752),(1241,932356186828955783),(1242,123709756686490),(1243,932336942758183047),(1244,1094495120404332698),(1245,1040449725315760270),(1246,1026944424931451080),(1247,123709756686541),(1248,4722911482203815600184),(1249,936862535503962271),(1250,1085485721589465289),(1251,8892393619499203035336),(1252,96218408804491),(1253,1026944424662982860),(1254,1085497267669557424),(1255,133056746455252),(1256,1040445326933213319),(1257,4501528034769327579191),(1258,833200019615399958),(1259,38690090848701209583083568),(1260,96218408665227),(1261,932356186829086879),(1262,1085491219147604166),(1263,1085492869623087313),(1264,38690090848701209247350832),(1265,34156212967058508257304590),(1266,4340792216068984735397028978540558),(1267,102815948423322),(1268,15839469781),(1269,846779546028163211),(1270,8043744272225300602907),(1271,544965794837291033),(1272,14698520730),(1273,120410483581126),(1274,553996086655246361),(1275,134155519877308),(1276,6715398548333900587023),(1277,553991138517336086),(1278,6309281903255759478798),(1279,4464508405146586365969),(1280,2028466290842674116885172300431366),(1281,4501275802401184669725),(1282,986391685037965471),(1283,132506990739625),(1284,391843957598208031),(1285,1089975025887764626),(1286,6715326491845012275263),(1287,134702725243050),(1288,118209916428351),(1289,4722911475605671706649),(1290,4464621029226963206169),(1291,4501442453732627988506),(1292,564565645462391544464620978314),(1293,114363102093451),(1294,4722915973706533027887),(1295,252231819058208790),(1296,4722803383716654219293),(1297,15168282826),(1298,15168299213),(1299,129757540491469),(1300,436896997308817433),(1301,33249039131134402605752334),(1302,114363101986955),(1303,102816284008602),(1304,810743601982406702),(1305,4722875442960160981071),(1306,1080963977804906559),(1307,4722911471757179977753),(1308,463919145969901590),(1309,436897548205604886),(1310,73146911988722182323912850),(1311,8929066404872709161106),(1312,16174678097),(1313,100067236364351),(1314,120410415939655),(1315,544997684231815238),(1316,132506990485703),(1317,932332544376094859),(1318,72846488287688108356124764),(1319,576514084523606095),(1320,102816283836555),(1321,120960977158283),(1322,1085491219147604103),(1323,4722911482202070376473),(1324,981886983818403975),(1325,986403780672577695),(1326,289712427268365160154757873716),(1327,103915527061567),(1328,819754099772031030),(1329,16175014089),(1330,4722803380417313628177),(1331,544999334170386520),(1332,129757473317052),(1333,4058644027621698166801),(1334,37178786009211140923908118),(1335,3468402267055859392541),(1336,102265252479034),(1337,1819521877275213875),(1338,1062973771504795852),(1339,15839494331),(1340,133606502310101),(1341,11811659833),(1342,1022384193340588082),(1343,316945898764115567901080281113),(1344,3468402267056396263453),(1345,995365892903387216),(1346,4722875449008145956943),(1347,9003105612985934430379),(1348,1013430326977511631),(1349,102816283861146),(1350,8744698013636776280168),(1351,100063209373750),(1352,544983389170819097),(1353,8744553898448700424272),(1355,134155184070813),(1356,120409073991837),(1357,4501442453182267760666),(1358,132506990485680),(1359,14765482157),(1360,927841586246377526),(1361,134155184070837),(1362,73752592140407693953007696),(1363,792729753094414482),(1364,4722884457306241327166),(1365,120960977428619),(1366,133057081999565),(1367,12550774938),(1368,792729752825897095),(1369,37178933583191771301216339),(1370,133056746455257),(1371,8929215044004532093130),(1372,114363102503110),(1373,4058707085713667104838),(1374,132506319544525),(1375,8154447280511064170674),(1376,16443408563),(1377,8154447280510997012658),(1378,103366643802266),(1379,8929070911221921120426),(1380,134706483789994),(1381,132502896615566),(1382,14765367453),(1383,120410617798749),(1384,1085495068847775956),(1385,16376103021),(1386,1062974870412394684),(1387,134156593365165),(1388,102816686669997),(1389,73148129640485127041179850),(1390,8929066404873044705419),(1391,1040445877025063113),(1392,7932919694248597602358),(1393,1026937277166215368),(1394,1017924578943811722),(1395,16376103085),(1396,134704872988879),(1397,932356186829086859),(1398,124258774278283),(1399,68311761869355209122971728),(1400,8486322025257252274310),(1401,8265136760399987286172),(1402,132506453745868),(1403,132506990731433),(1404,1040440927074992270),(1405,120960977551507),(1406,936862535235526815),(1407,576514084523597841),(1408,6899902026121131114550),(1409,819708464468508697),(1410,932341891634348177),(1411,15637995688),(1412,109413622153383),(1413,1049465169229701254),(1414,1040428282691272873),(1415,851283146125410358),(1416,103366643761299),(1417,12282405040),(1418,16443400372),(1419,396364601467789343),(1420,62871780481830025683927178),(1421,1026941125658214554),(1422,1085481323207401670),(1423,1103514961828012178),(1424,117659959222417),(1425,569520122640048795794501402672),(1426,8265082710607321956496),(1427,98416425255046),(1428,8412701700842472407194),(1429,8412701699742960402574),(1430,15235178663),(1431,788210208669253766),(1432,8043748777478558138458),(1434,7895855044022946676817),(1435,124259512475818),(1436,9003020034147788226716),(1437,6862837375892594237487),(1438,1049399193229869094),(1439,8855446083207178027152),(1440,6530642832140206948390),(1441,4058752127206894788655),(1442,132503702012077),(1443,986404327542382734),(1444,1089992620221554834),(1445,8486511180284925698087),(1446,8966144560948097646746),(1447,87421510402063),(1448,1302623),(1449,1040445877024710791),(1450,1049465171377447046),(1451,57128607994349596349423751),(1452,14631485535),(1453,4169459600052776591377),(1454,927828394320977935),(1456,4722875446807444717585),(1457,15839232093),(1458,837768498281513018),(1459,517963990832963606),(1460,7600896314770914394139),(1461,8855274911783164182555),(1462,132506319184045),(1463,1089968428347703312),(1464,8929034874177625145458),(1465,12550250589),(1466,1026919682966675591),(1467,8929034876926873976946),(1468,8412526043962652614802),(1469,837756402579759239),(1470,981886985562701887),(1471,8412526042313250930856),(1472,56826413396900891677933598),(1473,846779546095444141),(1474,36876480686282890522845210),(1475,846779546095444138),(1476,4501528034769931788338),(1477,810742502202261534),(1478,16241877165),(1479,133056746193076),(1480,846779546699489450),(1481,8080646800015084404883),(1482,815247750492995727),(1483,4722803383716721319953),(1484,986399381082292371),(1485,102816753836205),(1486,102816753819818),(1487,101716571013289),(1488,8744603470485026955437),(1489,34760196396652087761952794),(1490,8929066404873380405418),(1491,132506587619501),(1492,15168020650),(1493,15168037037),(1494,968370137823658119),(1495,1080977166776803345),(1496,824254950485901447),(1497,8264857502583775559738),(1498,508960090112909329),(1499,414381199000592410),(1500,981868288160776281),(1501,963870387493060671),(1502,8892375604000980631728),(1504,436897547668676625),(1505,67707446740683108024573998),(1506,34155954825249060871856145),(1507,72542411802574017243070481),(1508,8264979100320718872634),(1509,6715317457704702402614),(1510,4464621025928226742289),(1511,16175136944),(1512,544999332492337208),(1513,436899197540098077),(1514,819750799357239312),(1515,102265252167696),(1516,102816753795226),(1517,986391685037899935),(1518,73146948904731627220058258),(1519,510085402036187522577743298694),(1520,981884786002575423),(1521,6715425585332479049791),(1522,1008906383766847551),(1523,124258371461295),(1524,3579064714900315496473),(1525,1008906382693105727),(1526,1080963976731164735),(1527,61056583669714143079022609),(1528,792729753027223687),(1529,96768768532615),(1530,8892141388779454971934),(1531,4722875446807511826479),(1532,12550865072),(1533,67626475389008),(1534,1089990967195295774),(1535,7895918095516838813726),(1536,16174882989),(1537,8597223194668955984042),(1538,7490215850328657715346),(1539,8892357587952868196564),(1540,132503702012073),(1541,16376537276),(1542,510079054068609174386283765802),(1543,123709756620947),(1544,8892357580805304320145),(1545,990912328639144093),(1546,131957033476281),(1547,1085497817962438868),(1548,120410483581070),(1550,837753099548024890),(1551,783709904019308590),(1552,83568655515672),(1553,96768768655499),(1554,100066229223478),(1555,819738701038542902),(1556,1008923974476701785),(1557,123155503587415),(1558,544988887534731344),(1559,1080981022584717456),(1560,123159664853081),(1561,3579091738697908314141),(1562,8929233021562488823895),(1563,12349464749),(1564,1085466478122352670),(1565,123709823844433),(1566,127004197142558),(1567,824245599737683998),(1568,128104850071694),(1569,968361341395034254),(1570,3800466176732373311510),(1571,6936818041062713122950),(1572,134702725243055),(1573,1085467577835462710),(1574,8855364996965891448886),(1575,7600878243190485016591),(1576,576514084792131672),(1577,532376786146502467953674535046),(1579,1026941125456511118),(1580,846776797316358296),(1581,8412539553112133042344),(1582,103366375415984),(1583,100066228879376),(1584,68915708518061078327165096),(1585,8412548564159745613996),(1586,15369715918),(1587,8892154899028581392526),(1588,833266548055834670),(1589,16175112368),(1590,15502663739)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539506,get4 s2539506 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539506 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3045b389b50ea9 0x12c411f80dd017a 0x188c314875f0ea6 0xcb43ab832b111a) (w 0x25da11fc32f0ab2 0x27843b0432d8126 0x198c32c86270eb6 0xfc125832b065e)) (q (w 0xed442044b1847e 0x141c467c4370ab3 0x24ac219864f079a 0x198c32c8b22935f) (w 0x189c11f803f0496 0x199432c85270656 0x20da11fc23f111a 0x2cba4f0c82f0aea))) (q (q (w 0x2dd40068a95801e 0x8fa591c25b04be 0xb6211fc4b102fe 0x205a258c1d30206) (w 0xacc2584b3390d6 0x1b42258c54916ea 0x20ac004800d001e 0x7bc12d82e516bf)) (q (w 0x141dc8670977f 0x2cce59986fc9837 0x31564028b670fed 0xd5c51d4c6f9036) (w 0x1694267859498e3 0x31d60b188f298e7 0xce41da89af052d 0x5040bf86c30962)))) (q (q (q (w 0x2c8c1728265028a 0x12c61338823012a 0x138c4198ba30ffd 0x5fc40c86230c52) (w 0xfc14c823f04ce 0x1d04258880d0656 0xfc14c823f04ce 0x12c60b8811d0656)) (q (w 0x1d041db8bd31019 0x5fc0b886711032 0x21cc0b6810301fa 0xcac44680950962) (w 0xa641338c6d047e 0x5fc40c4103807e 0x1fbc13286ff1156 0xfc14c82670206))) (q (q (w 0xa6411f88a1047e 0xc2a01fc32f007e 0x40e4d1804d165a 0x1d3411fc26717f1) (w 0x83c5c04299807e 0xcbe2548bd08657 0x99c195c3370655 0xa6614c803f0e9a)) (q (w 0x99c63583190605 0xb3c10482408607 0x12c61338c6b18c6 0x12c6258832511c9) (w 0x1f040ea8c450f99 0xfc054841f048e 0x12742588195110e 0x1c3c3e182670f8e))))) (q (q (q (q (w 0x37405e81010606 0x221a077c03f01de 0xaec472410184ce 0x319c48f8c6316ca) (w 0x14bc4ef809908f6 0x31ac01f841b0a5a 0x3bc080819304ce 0x2c1338bf30606)) (q (w 0x2de05b80c1017a 0x2f43be8bd9047d 0x2fe205bc0b7017e 0xaee13380ef8c06) (w 0x90461182070ed9 0x31ac01f8c63059e 0x308a167c26717e6 0x2fcc01f876d05ae))) (q (q (w 0xb3c5fc80b704ce 0x42a167c0b704ce 0x2dc167877d01de 0x1df205bc26717e6) (w 0x73446d40ef8576 0x652085c77d04ce 0x193c4ab852d02c6 0x284a15dc2b90bca)) (q (w 0x27dc0a742cf8cb2 0xae4003800512ae 0xb3c5f5818b05de 0x91c03f82bb0ae6) (w 0xbbc3de82db0e1a 0x2c3c47280ef04ce 0xa64199877d0216 0x42c012895a8217)))) (q (q (q (w 0x652085c77d04ce 0xc2215dc41f0836 0x2832167c77d009a 0x1df418b82cf1622) (w 0xb3e13382450216 0x179458881ed161d 0xccc03c80a9141a 0x914120810b0532)) (q (w 0x1e6133877d041e 0x99c12281030481 0x2c3a081c77d041e 0x26458882bb1236) (w 0xb3c03c8103141a 0x42c1078241048a 0xccc133877d01de 0x13404c40798532))) (q (q (w 0x2394165830481df 0x40e13380790482 0x42e18a831316fd 0x31ac12081cb0206) (w 0xb62081c07904ce 0x239417e810b0396 0x31ac081820718c6 0x2de03c80b704ce)) (q (w 0x1e40e5832116c9 0x239411580b7007e 0x1e4168807904ce 0x99c63588b88207) (w 0x178c1f385948457 0x2294165c5a50533 0x221a167c267048e 0x23945ab80990152)))))) (q (q (q (q (q (w 0xb3c1338c23048e 0x2de03c80b70206 0x894167c6271239 0x31ac05b8c6305ce) (w 0x99c081824100f2 0x30e419a8a30816f 0xb4605e83068207 0xb5e48383350d45)) (q (w 0x1c05e891905b1 0x30fc5e087508607 0x11ee19a86e90eae 0x267c23d89271785) (w 0x3e416c8025005a 0x9dc0c88183029e 0xc0c16b8629067a 0x14c0d782e50c4e))) (q (q (w 0x24941578313060e 0xb5e05b8a4311f2 0x169423dc4f114ed 0x9dc09e81950963) (w 0xabc1898307067a 0x2dc52182e511f2 0x31d40a742d785ae 0xc1c029830305ae)) (q (w 0xb941578627124a 0x290c47c81af0626 0x169453b42af816e 0x14be139896685af) (w 0x2dc13682730205 0xcd45c54103855e 0x2dc5218c690c07 0xb3c5214873855e)))) (q (q (q (w 0x21cc08185b1036a 0x16c432842cf816e 0x2b643018a3090e7 0xabc05b88f9059e) (w 0xb9c5fc42af8206 0x2dc52188f9055e 0x64449340b78206 0x262456b4103983e)) (q (w 0x2efc63142af8b62 0x3400781a4859f 0x1d1a301c5430012 0xffc3f8488d8516) (w 0x8ec19e48a18e02 0x1cb2455c313124a 0x1eba47cc7250666 0xfca483c7550666))) (q (q (w 0xc1a48dc0931332 0x1540a74967818e 0xc1a4cccb110612 0x27424d7c1491732) (w 0x83c5c349d18126 0x7460e882d8941b 0x223203fc07f0491 0x148a509c26b04e2)) (q (w 0x2d843744a319862 0x2c8e02686a2961f 0x21f24d5c6591355 0xb9c1728b8b0446) (w 0xcec1954b818c46 0xcae01f874d1486 0xb9c5ccc3151715 0xb345c08305173a))))) (q (q (q (q (w 0xcae01f874d0656 0xc5410588671719 0x2e8e2508b669703 0x290c01f820f0e99) (w 0x2f062678998977f 0x27dc483862517fd 0x9ec32f85f9132e 0x58c5e0859f0a66)) (q (w 0x1d7c50783090c9e 0x2f8c18c83050522 0x1d345fc825f186e 0x241e521832b007e) (w 0x2fac435862d1351 0x167c29985f5120e 0xa440b1875f1782 0xc24182864f04f6))) (q (q (w 0x19643b08bbf141e 0x2fb433286630cbe 0x30dc5f1831900f2 0x2fe413286e904be) (w 0x290c195803f0e9a 0x1d744a3875680f3 0x241e5fa82408c5b 0x2e624a3c0bd0615)) (q (w 0xb644d4c1cb0636 0xcac588830b017a 0xfc3a680790526 0x2e6452f8b109733) (w 0x297a5ccc03f0e9a 0x1e401f874d1352 0xa3401180ee9353 0x2a9c1248b8b04c2)))) (q (q (q (w 0x1d3452f831b063a 0x2c8a077cb99007e 0x3bc16c4aa78046 0xc2c03c832b1352) (w 0x1732077c03f0e9a 0x2c3c3a849a98b42 0xa3412582610aea 0x189c12482410eb6)) (q (w 0x22340e589070eba 0x1d8432c8759063a 0x3bc03c828b1732 0x3be52f803f0e9a) (w 0x1e401f89230e99 0x2dc3ae428d81de 0x2e3a483c7610aea 0x19645fc824b1352))) (q (q (w 0x3bc433832b0cc6 0xa3401f874d00f2 0x3be48380b70eba 0xcf2146c2550dd1) (w 0x189c3ad49078656 0x167a077c07901de 0x188c03c4923914a 0x267c48187509353)) (q (w 0x24643a9814f005a 0x189c314875b0606 0x9e40538187060e 0xcf4110823b03ce) (w 0x1e4195803f0e9a 0xc640dd80b701de 0x1d32481c03f0e9a 0x2e3a52fc03f0632))))))) (q (q (q (q (q (q (w 0x1d441f98b0f8b22 0x9c43a486e9178a 0x1d7407781af04be 0x189c3ad89a9016e) (w 0x1a8c0158aa7067a 0x1d3452f8307017a 0x18a43a982d9007e 0x26a603c832b1206)) (q (w 0x1d5c1f88c450ea1 0x2dc13c8193015a 0x1c1c25089a9041e 0x2a9c351802b01f2) (w 0x297c183833d017a 0x234c3ad87610ea6 0xb64313862901ba 0xcac01f874d1206))) (q (q (w 0x241a07cc0ef00f2 0xfc3a680f905fa 0x2c3c5f7432b81de 0x1d6c3b085750ba6) (w 0x92c50986e90c4e 0xa4c17e86a30656 0x1d6407c82950516 0xfc3a686630cb2)) (q (w 0x2dc3ae80ef00f2 0x13c02b83ee80f3 0x3bc1098078809f 0x273203cc03f0e9a) (w 0x16cc3ad40ef84e6 0xa56170892e81f3 0xc1a195c0a90131 0x13c40ba49038636)))) (q (q (q (w 0x340078708920f 0x24be38d80090e36 0x26a600780090341 0x3c00680091215) (w 0x70c3d549cd8fd6 0xfc17c4a5f8fda 0x6401f878e85f3 0x1cde0908736954f)) (q (w 0x1e9a587c069122d 0x24da591c03f0662 0x10941aa49378c7e 0x1cde09687369733) (w 0x1de619881c30ef1 0x1c525dfc06d0fe1 0x199a5e1c0eb01c2 0x19ac51b4bc58cd6))) (q (q (w 0x28de0ba881b0e42 0x3400780091125 0x49c096872497a3 0x144c28a875097a7) (w 0x1d3407187c297b3 0x38c3d64be38e1e 0x2f425f5cbc30e1a 0x2435f4bd1902a)) (q (w 0x2fb640f800d001e 0x245a5b8c00f16e1 0x12841e74bef8386 0x1ef40e1883097eb) (w 0x307e20f85e497ff 0x188c3e180eb0f4d 0x3ac1634c398c42 0xbde01f82f698db))))) (q (q (q (q (w 0xa525d4c20b1751 0x1dc3f34c758386 0x16f403b891698ef 0x31ee2dd866698f3) (w 0x1e24e9c44113a5 0x261c43f4c7d866a 0x1a642af8ab898ff 0x31fc2d2898106aa)) (q (w 0x13ec327455f930e 0xd742dc83e09573 0x1a162d286849903 0x226a641c0150231) (w 0x321601f87ad17d6 0x1d4a643c1cd048d 0xed43f14c8980d2 0x32361dd859e9917))) (q (q (w 0x19ea1fcc4a507f1 0x2212252c2df05ba 0x21c60c4c8f95f6 0xfec20687e30dea) (w 0x2044984c9187ea 0x325634781c69927 0x2bea64bc1d71109 0xed414b4c99876a)) (q (w 0x327643087fc9937 0x178a52ac3b514a9 0x9743504c9f885a 0xfc3334ca184c6) (w 0x169c1d8859a9947 0x22bc1da888a994b 0x32a64b080a2994f 0x1552207c40f0f15)))) (q (q (q (w 0x7ec17c4555869e 0x200c6188c2c8f17 0x18da655c7f702ea 0x16cc4aa4cad9862) (w 0x32c62c08bce995f 0x185432389df0bc5 0x32d664885249967 0x2c2a65bca9d0d19)) (q (w 0x19046514cb9804a 0x16cc5e787fe9977 0x32f60e781ed0ffa 0x1ae265fc1530a61) (w 0x33454083c101a2 0x184a066c15f02ba 0x18fc651415d88ce 0x5d4278888a8c27))) (q (q (w 0x24de01f89368d73 0x60c660cc3110d5 0x99437a82670ffe 0x322a661c7f702ea) (w 0x1fd424f83a30832 0x193c30b861b1442 0x10340ba88030cd2 0x330c39a87ff0fee)) (q (w 0x96c12f86a10642 0x322e13382650dea 0x2cfe4208b3f07dd 0x1fdc2068a831915) (w 0x19a413286f502ea 0x322e40182670ffe 0x185c40081911909 0x1c52661c3210c9e)))))) (q (q (q (q (q (w 0x330c662c2e10322 0x97c35087531916 0x330e3d6880304b6 0xfc6428caf0ccd) (w 0x13c43fa86410322 0x322c6628cc30d72 0x1ffc33487ad0ea6 0x32b2645c80304ce)) (q (w 0x193c30781771222 0x2a0c19088030cd2 0x1a840ba87f7081a 0x99437a825b04be) (w 0x200c13387ff0cd2 0x32be2da85d09507 0x1f0c645817f1505 0x7dc5e74a838f5a))) (q (q (w 0xb6c4548cac9917 0x19ac1928183067a 0x193a454c7f71006 0xc8419e8cc38572) (w 0x138c2d28a4c998f 0xf9c05489a09993 0x178c2698c41078e 0x7d43238b15140e)) (q (w 0x19ac0ba8cc90fea 0xc8c35087f71006 0x2c1459a85249997 0x328c2da8cbd0fc6) (w 0x19ac0ba864109c6 0x24c6474b358fee 0x1f8c6118247076a 0x1bd2647c5b5197a)))) (q (q (q (w 0xe8c3f1818d0832 0x30b426988631862 0x172c2d0864b162a 0x18fc4aa8c910aea) (w 0x1fd43358c8f1946 0x331c19186a1166a 0x1ffc40187f702ea 0x22a439a8cc71996)) (q (w 0x1a82454c7c31506 0xbb46564c8f8b5a 0x193c328860f191e 0x1fdc66388030cd6) (w 0x2a0c454833d05b6 0x30c44c681f49153 0x1fdc33581771222 0x1bd24c6c7ad1006))) (q (q (w 0x5d40bd81771982 0x26343ff8c8f8fee 0x7d2454c8a90ea6 0x2a34325498d9966) (w 0x18d424a860f0a62 0x19a42d985750c76 0x187c3fe898d0ffe 0x1f0c3fd8c851002)) (q (w 0x2a0c0c8871505c2 0x1d4c3d688031152 0x183c33489c0931b 0x322c32787fd0ffe) (w 0x331c40082ef0c3e 0x200c662833d190a 0x2a0c4c681910f5a 0x5fc3e187531152))))) (q (q (q (q (w 0x1a343fa48a99152 0x26363fd8a9d1992 0x1fd433581751969 0x1ffc40187f7166a) (w 0x19243508735131a 0x1f0c1908323064a 0x5d445484dd1506 0x26363fb88030cd6)) (q (w 0x19ac0ba84dd1461 0x29324e0c8030fee 0x1ffa518c4dd0b62 0x1a8437a8a31096a) (w 0x270417582ed031a 0x1374541898d067a 0x1fdc33581751152 0x18fc40044b59006))) (q (q (w 0x1b7464280cc931b 0x13743fc87530d72 0x34422440cd8e2a 0x25840d3815b0d76) (w 0x1ff414181c5037e 0x187c54082c5058e 0x321418783111002 0x33438a86f517d6)) (q (w 0x6440c987530d72 0x1fd44f68cc502fe 0x227c27887350702 0x22a426e84b50a02) (w 0x1dcc3fd87f90fae 0x200c3d687c3007e 0x112619186a0819b 0xb1a25ac03f18f5)))) (q (q (q (w 0xfc16148a997d6 0xbd601f82f49383 0x155a4f6c277183d 0x6f44af4a318a6a) (w 0x8060fe82010382 0x6e2526c1c312a9 0x5742fc4a838d16 0x1a2c36d81b90bea)) (q (w 0x11220aec6730cf6 0x11dc2af44498642 0x2bdc22486510c9a 0x16f43ff87e30b4a) (w 0x3343ca87fb0b6e 0xfc25a87fd0cce 0x5d406687950f86 0x12d63fb88030cd6))) (q (q (w 0x178c54e80f51731 0x9343ff86f50b4a 0x157e12587fb049e 0x1943a9817b0de9) (w 0x9cc5e7406580de 0x1b6e2b985750ffe 0x112435085a510e9 0x11262ba86db0ffe)) (q (w 0x128c35786d70c21 0x155c31a863b0a6a 0x9b45e746af8cd6 0x15cc2ba84490ffe) (w 0x70c35788028893 0x24443a946af84fa 0x1942af895f00e6 0x1fe43eb82390466)))))))) (q (q (q (q (q (q (q (w 0x200c16f803f0ee6 0x112417986af0386 0x18fc32087f51002 0x3343ca87f70cb6) (w 0x1963d688030f86 0x1e543d681c31381 0x12d403287c3019a 0x12943638a3080cb)) (q (w 0x1fe4119855f094b 0x70c400803f0ee6 0x8cc0fe84a48467 0x1fe40e1844900ca) (w 0x3343ca87ad0ee6 0x19043fa865b1006 0x1f0c25a863f1002 0x1f0c25a863f12aa))) (q (q (w 0x7f6324833c80cb 0x1d4a119c6150c9d 0x64c37a444997d6 0x12960bf875300d2) (w 0x116e30680c508b5 0x12d63d6803f1151 0x64425a817f0ea5 0x33143d68285149a)) (q (w 0x3343ca87ad0f86 0x1c52066c80300ca 0x1eb43a9819113de 0x106c2f244b59006) (w 0x3340bf84b48abf 0x1a445a406580ca 0x268c0298b2a819b 0x8a42cd44b58b3e)))) (q (q (q (w 0x109460846af8442 0x1b5e15a864c884b 0x1b5a36dc2631915 0x10ac2f246d78572) (w 0x160c1aa48a98afe 0x270655488009223 0x1212518c093048d 0x1332526c33f0686)) (q (w 0x187c07c44cd8126 0x12f44fd40f98eba 0x9846434a8d8a46 0x1fe107807e966b) (w 0x2e661ac84991475 0x1bfa608c0930491 0x1bce5d786f307f6 0x16f45d7c5bb0fd9))) (q (q (w 0x103424d8834983f 0x2eba63dc5250a46 0x1d2a5d7c667143a 0x3943834c4f989e) (w 0x91a642c47d17d6 0x26a2648c2610396 0x18f45c449a9801a 0x3c006814e9713)) (q (w 0x2b8e5718594995b 0x7c2659c0eb16cd 0x169441a41f18b76 0x32f62d286fe996b) (w 0x432628c4e318a1 0x126c4354cc186ae 0x331e4358832998b 0x149a5b8c82716e1))))) (q (q (q (q (w 0x16dc3f74cc98de6 0x164426c4ccb8b7a 0x193c18386510c0a 0x2a6427d831f027a) (w 0x2a661dd859a89b3 0x2032666c04d029d 0xc2a667c7410246 0x1ab2656c9a9195a)) (q (w 0xbea668c4eb09d2 0x3ac14282c90462 0x19ee33d8cd099a7 0x18ca194c32910e5) (w 0x1eba439c5410a7e 0x194266ac7f501d6 0x27043fa4cd78b4a 0x14003814e9383))) (q (q (w 0x32b63a38cac99b3 0x1e9a66dc2b30e8d 0x18fc3f84cdd825a 0x338630f87ec99bf) (w 0x338e263843f0989 0x34004800f0d9d 0x33963b2875e8d9f 0x34004800f0d85)) (q (w 0x33a630b88fa99cf 0x1a924b8c9710609 0x8844d446a5887a 0xc8c1574ceb83e6) (w 0xd7424d8a3a99db 0xc8c190860299df 0xc8c1908b5e99e3 0xa36146875c99e7)))) (q (q (q (w 0x33d60d781b304f1 0x33de3e080770e99 0x290a59dcb3b0f9d 0x18fc3af4cf982ee) (w 0x1d34320875499f7 0x1ba4662875299fb 0x6a2662c75d0ec2 0x9ec1e24cff8776)) (q (w 0x21ac37b4d018f9e 0x9b419e4d03901a 0x18f432087d09a0b 0x1f1431f880e9a0f) (w 0x19043874d079a0e 0x18f43904d098e2e 0x19043d34d0b8e2e 0x12745464d0d8f5e))) (q (q (w 0x2242546c0e30cce 0x343e007800d0012 0x652688c5a515ed 0x339a689c33d04ee) (w 0x16942be4ce79046 0xc9c2ba8ce08afb 0x18fc3f889f509d2 0x216433384070802)) (q (w 0x1fa43ea87330fe6 0x1f5663e8a330f82 0x338638f8a330e25 0x34563f18a330ffd) (w 0x1f3c419863f1439 0x31f467087d50fde 0x33861ae882c8fab 0x1fca68bca3311e2)))))) (q (q (q (q (q (w 0xc1268cc7130952 0x4b43e94d1b9352 0x20246874d1d9022 0x347e25487d29a1f) (w 0x1b92690c1630ca1 0x34641fe87030952 0xf12691c5230a4a 0x232c4468d259352)) (q (w 0x347e68f870e9a4f 0x199a694c3b515c9 0x189c4214d2b98fa 0x1fc451988329a5b) (w 0x183c49a4d2f893a 0x345e24e8d169a63 0x33b2698cd310c9d 0x16941374ced8366))) (q (q (w 0x34d667689971a67 0x61c3ea4d378c4e 0x8b469b8ccb1992 0x1f56311849d022a) (w 0x306a69cc22d1a6d 0xed45728d3b9346 0x11f41168627114a 0x34e469686669a7b)) (q (w 0x188c3ea8d3d1a0e 0x344a3eacc7d045a 0xc1c4d4813d05ca 0x232c676888d060a) (w 0x2acc53f4d2d8632 0x345c3f687ef0fe6 0x188c697849d0c4e 0x34b466586671996)))) (q (q (q (w 0x4543ea8c7d0c46 0x2b460c4d178a3a 0x26a462e8279014e 0xed44528b8d0b3e) (w 0x345c697c3191196 0x45428e822d1a5a 0x344a68bc7d50c46 0x26a417288f302c6)) (q (w 0x33b44468305060e 0x53a689c3191196 0x84c1818279030e 0xc1418382e518ba) (w 0x232c5c6888d1a1e 0x210c54686270632 0x188c68b8d130c4e 0x31f428e822d0faa))) (q (q (w 0x1acc28f4d17822a 0x4f427d8c13060e 0x210c5468d030a3f 0x9c413981950c4e) (w 0x1f5418c862317f2 0x11f424e8d1705ce 0x45463e851d045a 0x1fc41fe87008fab)) (q (w 0x345e31488029a07 0x284c56c4d2d8952 0x4444194ad9911a 0x339c51989cc9a7b) (w 0x3506109859e9a7f 0x228a682c3231a09 0xb9c60448a38642 0x33b46998c099a26))))) (q (q (q (q (w 0x14741168623114a 0xc8c5734d13822a 0x1f0432087e495cf 0x21a450b880c9a87) (w 0x228c14e4a1796d6 0x16b44c48ae69a8b 0x18a468a49898646 0x351e68987d51a5a)) (q (w 0x27026a4cbc90f89 0xfd45768ae5076a 0x210c4cb86290a4e 0x20da6a5cd2d045a) (w 0x352c6a34d4d8eca 0x1f5463e86230c4e 0x34bc4e04d4b9a26 0x2fe443586f504e2))) (q (q (w 0x1ffc11686271086 0xb9417386a09a9f 0x2fe26a7cb8d1a9e 0x18a46a74d5185b6) (w 0x188c6a38d2d18fa 0x1f563ea8d131a96 0x3392689ca330ea1 0x31f42dd874d0c46)) (q (w 0x1f54672c6270eb6 0x53c6978d129a5b 0xf1418382130606 0x1ba40c3827115b2) (w 0xc645fc875910d6 0x34b43118c090eba 0x189c116851d022a 0x2b663ea8c3f0faa)))) (q (q (q (w 0x188c60488790eb9 0x1d8425486270eb6 0x1f546968ad905b6 0x9e23eac51d022a) (w 0x9545fb4ad98452 0x24ba61fc575081a 0x306c5724d138642 0x34b631383b50c52)) (q (w 0x3202519c49b1465 0x1fc403b8d4787f6 0x351a6a5c833105e 0x1f3c3e687c119ee) (w 0x1f0a6a3cd4b0c7e 0x35343e94d4b931a 0x189c63e8d391086 0x34aa69cc22d0c46))) (q (q (w 0x28cc3f84d4d9086 0x28ce31f88331002 0x28ce5198d470f85 0x2b926a3c22d1a99) (w 0x28cc69683b51346 0x34dc3148d471a0e 0x189c4cb8d39045a 0x167a4d1cce50c46)) (q (w 0x1cf43674a338342 0x29dc0b185288d9f 0x302413c8ad90442 0x30260ca8bf90c46) (w 0x189c38e8c3f0e45 0x1b9460482730e3e 0x2fe43ea851d045a 0x31cc0a74c099346))))))) (q (q (q (q (q (q (w 0x26a4181805311e6 0x2d1444683c5060e 0x2e3a639c3191196 0x265c6398cf515b2) (w 0x2fe411686230c4e 0x268c60481830632 0x1c0c4b9883499cb 0x1ffa4b9cbf90496)) (q (w 0x1bcc29385d10936 0x92c2cf8999076a 0x303269cc31917f2 0x211437f4c0d98fa) (w 0x17441fa8b189a8f 0x16441098c0d1a8e 0x16844b98d3903f6 0x265c4218629171e))) (q (q (w 0x6bc13986230c4e 0x8b4604818319ca 0xc645fc824b18fa 0x34bc38949739346) (w 0x8d41818077029e 0x16dc0fd82130c4e 0x1c7c31183c5060e 0x63413b82711426)) (q (w 0x2fe41258973030e 0x232c3ea8c7d045a 0x24ba4b9c9a30632 0xb9417482e71702) (w 0x24be4d187d512e6 0x189c139899718e5 0x18a4662497397f2 0x188c0c6818312e6)))) (q (q (q (w 0x268c497870705d2 0x1ffa3eac22d0faa 0x1bca497c71f093a 0x1f0a4d1c3f507e2) (w 0x1cd258cc70f093a 0x1fca604c705093a 0x1c02606c70300da 0xafc6424bbf977e)) (q (w 0xbee01f82fa990b 0x30ca28bc5171901 0x6cc4c44c338a12 0x20fe1a8883e9313) (w 0xb425abc02516ad 0x14341fc42d1817e 0x143633489d687f3 0x24724ebc669187d))) (q (q (w 0x14fc1ed491d98d6 0xabe0d982ae87b7 0xc0a237c46d08dd 0x18f44e943038186) (w 0x8060cd820093a7 0x18da0f8c33103e1 0x16f411a4c3f8cd6 0x31fe2a48c7e9903)) (q (w 0x28724afc19b12bd 0x142c63d4a1d8a36 0x2ee28480ba8a17 0x288263dc3310591) (w 0xc7c28f4a218a12 0x2f065e083088a3f 0xc9a662c63d19c5 0x1424554432790e6))))) (q (q (q (q (w 0x2aa61998c6c8a13 0xfe244dc03f1135 0x16cc28643f98cd6 0x22ae17288aa8a1b) (w 0x331250ec3351439 0x151c3a345138a26 0x31b64928597060a 0x346a21ac34b0869)) (q (w 0x2e6e63582cd1736 0x443688bcd0d85 0x24466440118e12 0x9cc16a816d0022) (w 0x884149888d0426 0xc644658529060e 0x1f540bb8c3102f6 0x143440640118a3a))) (q (q (w 0x1bdc27186e685ab 0x148c434886b0e13 0x338e28e8c31198b 0x19341e4861b0a0d) (w 0x169416b89a90b2a 0x265c671898f04e6 0x440a38b810c4e 0x5c418c88cb0a3a)) (q (w 0x2fe43ea817702f6 0x89611289a88023 0x2f6c44685b11989 0x2e3c6188225060a) (w 0x5dc00882e705ca 0x1f5428e817102f6 0x3492008c3191196 0x49c54d4b818e8e)))) (q (q (q (w 0xd241e689c69537 0x194432684770a0e 0xed46644ce3836e 0x331429184dd09ae) (w 0x5c4008822d1a6e 0x1f540bb8c3102f6 0x7440d44ce58a3a 0x33140a28141053a)) (q (w 0xb44d141d1835e 0x351431382d91232 0x148c293814109ba 0x4411681d1198a) (w 0x5dc618817b02e2 0x33940b581690a3a 0x34b469f41d18faa 0xb944c48603198a))) (q (q (w 0x4411681d105ce 0x5dc618817b02e2 0x1f54672816b0a3a 0x46008822d1a6e) (w 0x7461908cf518b9 0x4631486230021 0x143214ec6130f8d 0x1f565c786138b42)) (q (w 0x74440b881d0632 0x5fc40c817b1072 0xc8c13749198c4e 0x183c28685a10c9a) (w 0x206441c891914ce 0x5dc615881d02f6 0x189c40b88a50fee 0x2814671483982fe)))))) (q (q (q (q (q (w 0xc642d28b8f0516 0x205c2dd8839053a 0x5c4116881b0c4e 0xa76311801102fe) (w 0x1d7241cc4a10dc9 0x8b40e8828d0faa 0x2e6a3eac3190ec2 0x25cc17382e50676)) (q (w 0x1d6c3ea89198632 0x64c0c5822d0c4e 0x9ba3eac0110eae 0x22943ad850d0b42) (w 0x34dc146875d0c4e 0x64c11689890faa 0xa743b080110eae 0x147c402428d8c46))) (q (q (w 0x30c438c8195079e 0x2e3a28fc81b0fee 0x92c67a8819127a 0xba40c18bf912e6) (w 0xa74008822d0a3e 0x2a44cf451f8632 0xd5c1ae87e713e6 0x199c31e880511e2)) (q (w 0x147c0c68c310e32 0xa7463e8627102e 0x4440d87f7051a 0x147c3b287c68a3f) (w 0xa7463e80111036 0x1bf455986fe8a3f 0x2fe23eac7010e06 0x8d4173893d8496)))) (q (q (q (w 0xc6446581fb044a 0x20cc2f4863292e7 0x1ab22f4c5cd106a 0x10f42e88695080a) (w 0x1544417882d0392 0x6c2f4853f070e 0x293447884810faa 0xfd430c41c981c6)) (q (w 0x32d431e85d11022 0x72424a84a1106e 0xb9c5fc824b046e 0x25cc1e2888d03c2) (w 0x2e3c2d088cb057e 0x72618c822d03a2 0x18742988ae9185d 0x77627889f703ba))) (q (q (w 0x1a4380863d0ded 0x31f46958d0b0392 0x24640e881dd1382 0x31f411683190c4e) (w 0x62c4c4828d053a 0x72628f81910326 0x1c041c3c63f0de1 0x1f3455984808a7f)) (q (w 0x18fc60e87d30f9e 0x10e443187f08bd3 0x2a4412a8b610c33 0x17a441b883313c2) (w 0x1c3a3eacd0701c6 0x268e39089738c7e 0x341c278853f0faa 0x1d943e147d59a56))))) (q (q (q (q (w 0x34dc31387d51002 0x147c0c981910392 0xa3414e8c7d045a 0xa3631388168393) (w 0x8b431389191085 0x189c69b88428a3f 0x16ec146818b0a3e 0xa74008822d0392)) (q (w 0x1bc432086f68393 0x72631181c8851b 0x8da14ecc1d0f85 0xc4c5b8451f8b6e) (w 0xffc28b47d5862a 0x270652687d69233 0x31b2526c1cb11b5 0x21ac3e34ab3841e))) (q (q (w 0x2d8601f87cf0de2 0x2e6e3e1849b0f8d 0x1fba5b0c03f16c2 0x20f641e882d0b72) (w 0xb6262ec49b16cd 0x1c7a65ac14f017a 0x1c72671c7ff0942 0x2184672c7fd0942)) (q (w 0x218643088309a37 0x349640b85b90fcd 0x299a695cafb0d81 0x23460d4a678936) (w 0x102e20586aa9a5b 0x1bf269cc49b102d 0x143269fc82d04aa 0x10142054d458496)))) (q (q (q (w 0x166c11e83ee880b 0x351e18682f88817 0x1e544938c450f31 0x53c6978792924f) (w 0x38c1098303124e 0x1e43858c6d060e 0x5ec0c682711426 0x1e6443586ed030e)) (q (w 0x643ca89970632 0x262463487a10f3e 0x11040918bb68f3f 0x774327879709ba) (w 0x1cac03c81d10c3a 0x62c0bf819301aa 0x31a419e81030f3e 0x1e5400c87a31312))) (q (q (w 0xc6446582bf0392 0x40e16a881081ab 0x356311862901a9 0x133c1e4817f0a0d) (w 0x19342ca8c730c36 0xb9416b85a502c6 0xabc693888d1206 0xc6429788cb132e)) (q (w 0x293206ac0d50c46 0xc644c48ab304be 0x318206ac0d5132e 0xb562978267174e) (w 0x206a06ac62301a9 0x7223b2c7c70eca 0x72606a8aa70c52 0x202a3cfc89f0ca1))))))))) (q (q (q (q (q (q (q (q (w 0x1f4a493c7cd0c82 0x127a526c03f16c2 0xed460c8b3f1256 0x18fc6634ab3812a) (w 0x2acc6644b61978e 0x5dc6188171198a 0x2ede0e4817f02f6 0x92c19c8ad30a19)) (q (w 0x29345db87648a1b 0x1d9606a817f02f6 0x2b4e3e785b30f99 0x20cc43488e91019) (w 0x23a632d85b30ffe 0x23fc39f8a9b1015 0x2b4c32d88e90ffa 0x20642d9881691d3))) (q (q (w 0x5b408e88e91537 0x34ec04a8ab301fa 0x5fc0bd8765107a 0x7244cb817101aa) (w 0x126c5e840fd8c46 0x2d923b2c6a116be 0x1f0419080871922 0x2f8c1328c45067a)) (q (w 0x29343e187cd0f8e 0x1fda474cc31007e 0x33ec3a64ab39a2a 0xd742f487f0976f) (w 0x9940e58b0511e2 0x2dc22f4c9a301c6 0x1f325b2cb650c7e 0x17a44178bc78c7e)))) (q (q (q (w 0x2d940e58b051566 0x199c1328c31176e 0x654132833d0642 0x72407e898911d2) (w 0x18fc40d45e981aa 0x14fc5b08ab38f8e 0x17a40c386670a7f 0x3f44c488e91862)) (q (w 0x1b3a2f4c0d50392 0xc840fd8b8b1406 0xcf46488245061a 0x1b3e0ca8265010e) (w 0x2b3a474c5b31665 0x148c4068a038872 0x1c7c0718ba30902 0x1ffc41988190eba))) (q (q (w 0x1b3c0c388e9106a 0x17a432d883d15a6 0x7244c480fd01aa 0x21e45f645e99862) (w 0xb941738ce716be 0x262461885e905b6 0x63452686668bd3 0x1f3a367c0d50bd2)) (q (w 0x2cce4198acf8c7e 0x17a40c6853f0d9d 0x210421b453f81aa 0x285a367c3b51832) (w 0x2bea50bc80d0882 0x24c19e86c30c92 0x167c2ca86cf047a 0x206450b8929076a))))) (q (q (q (q (w 0x34ec47487ff1066 0x3f429f865b107a 0x60c17481c9132e 0xba606a85e9031a) (w 0x20d43ff849b1031 0x1b3e31f87d28a7f 0x26345cd48e9906e 0x263655988e90936)) (q (w 0x16cc3fe8d391061 0xba429f898d0cce 0x3542f4818d149a 0x13c4309865085d3) (w 0x92c19c8ba30f8a 0x32622f4c1910e1e 0x6a45d187c509e2 0x247c6118b570132))) (q (q (w 0xcf41908b7f0396 0x17a463186138f96 0x1f3c3e6870f17c6 0x1f4c3e587c30fa2) (w 0x64c0c88989007e 0x29362788862942f 0x12044058b618872 0x1d6c38e80e31746)) (q (w 0x20f42d98831105e 0x2f8e64e81910cce 0x120441e8b611019 0x1c7c07186671746) (w 0x20d43ff88330eba 0x34c25b0c19117c6 0x184a5f1c2db066e 0x64c31f87cd0bd2)))) (q (q (q (w 0x28e430c45e981c6 0x2f8c2f4882f13f6 0x2edc0c889a301c6 0x352c5998d0709e2) (w 0x35450b8b6111d2 0xba44c480fd0392 0xfc68d886081fb 0x12846a545e9853a)) (q (w 0x20d2309c9a311d2 0x3f430985e919c6 0x3f606a82e90322 0x3f2174cb9b0fa5) (w 0x1cdc3aa40fd8c46 0x18a407e45e997a6 0x10bc0bf809881fb 0x165454e80a9078e))) (q (q (w 0x2d5c2d288870532 0xb9c0e5891f1846 0x188c5bf82d5132e 0x99c5d38c6b1626) (w 0x35606a80fd0392 0x35207ec4f109a5 0x16cc41840d58c4e 0xa4c0d041c9906a)) (q (w 0x1f9216ac309060e 0x1f02309c7f10c7a 0x1904448461999be 0x84464648618eda) (w 0x285e4cb859e9123 0x135251cc63f0f81 0x19044064b3389f6 0x84c4c74b618f9e)))))) (q (q (q (q (q (w 0x20bc1ae87f097c7 0x1662630cb670906 0xee404683ef0bb6 0x22741aa45998422) (w 0x263c11182ae8bb7 0x88c699489d9a66 0x27ac16a4c63931e 0x31a63248cb693d7)) (q (w 0x31b63e685b90f81 0x31ce0fa88f31629 0x32361c883950235 0x19c2648c98707d5) (w 0xef264ec055009a 0x11143524cb787ce 0x113e22781528d4b 0x33161da8b2913e5))) (q (q (w 0x2f643aa851b0fc9 0x2b941bb899697b3 0x331e00283b5133e 0x34a2664c32516f5) (w 0x22945a888af000a 0x2ba40b089f699bf 0x315c0a98b7b19c7 0x5d466f80931832)) (q (w 0x337e5a888af11ee 0xed42cf82ff13ed 0x54c5948ae9114a 0x337c1da8297082a) (w 0x5d45a888f7115e 0x1d6428d87ea9653 0x1d6c28d87ec8fd7 0x1d7428d87ee99bf)))) (q (q (q (w 0x2d643148b2899f7 0x202c28a875a9653 0x1d6428a880896b3 0x2ca63148b288eb3) (w 0x242a525c1451495 0x1d7228dc6a30a36 0x1d2268ac80d0a2a 0x1c1a3a4c7970a2a)) (q (w 0x1a8a3cbc7170a2a 0x2bea68dc8850a32 0x2ca468d83b50d72 0x117235cc8af1116) (w 0x5d426d84d709da 0x222c00583b7193a 0x22bc59486b90c46 0x161c01e83a08d73))) (q (q (w 0x203c28a875e807b 0x5fc31486b89653 0x151c2ef46b982ea 0x286c26b45458a8a) (w 0x22c5164c9d876e 0x22b622a88ac8117 0x1d32516c3bb09a5 0x1ae23e1c7c30a32)) (q (w 0x12244df46b98c4e 0x2f42494d279396 0x146e457837d0a36 0x146c32882ff1991) (w 0x5d421385a5131e 0x273c0c98c2e8a37 0x198432b85cb0b42 0x30be0ba853107ea))))) (q (q (q (q (w 0x33262cb82ff0ca1 0x146c67d8575185d 0x14c466f84d5145a 0x24140ba87eb1a4e) (w 0x146e457853b0c4a 0x273c67d85a11271 0xfd428d844d13be 0x241466f8d270a62)) (q (w 0x195c45787eb0c4a 0x272a28dc1750cc2 0x121c1f543af875e 0x5d445b83af09a6) (w 0xebe0ba85310a36 0x1ae43a585190f59 0x146c6538ada890f 0xebe0ba8531075e))) (q (q (w 0x54c3f5c44d1511 0x146c0ba83af116e 0xb840c88706920b 0x146449b875e9273) (w 0x121c35c80650f86 0x193c1868319023a 0x54c6538ae909ae 0x146c1d7890511ee)) (q (w 0x14543d743af82ea 0x1d32243c6b90e96 0x222a28ac7c50a2a 0x1e5a28cc3af0c4a) (w 0x121c0ba82e10322 0x12ac257879a8a37 0x2a9235cc1750a62 0x2d642ba86610cae)))) (q (q (q (w 0x106c68a89010a32 0x1d6435c83f502ea 0x26c41d7888b17b2 0x146c28c8b590aea) (w 0x106c68a86571202 0x5d43ac888b0d72 0x18841d7c3af17b2 0x2bec14b8d1a8a33)) (q (w 0x112235cc8af193a 0x1e5e1638449990a 0x329c431844f0d71 0x5d428c88af11ee) (w 0x1884445444f875e 0xe821d7c3af089e 0x241c1d7444f8b0e 0x1ae611e80968a33))) (q (q (w 0x167a3e1c26d1351 0x167a35ccaed0d72 0x227c1d748af9332 0x23de28c81750eb2) (w 0x263c11e80a7088d 0xd2c1b483f1110e 0x106c34c89cb11ee 0x14ec3ac8bd902ea)) (q (w 0x2662223c5191116 0x241610785970c92 0x195e2ba86570c69 0x1de628c8779090d) (w 0x7f62cb8b9f03f9 0x1644326830d05e9 0x143401e81fd03f6 0x183c1d7865d0322))))))) (q (q (q (q (q (q (w 0x121c14283eb0cae 0x1de43a480870126 0x34545ec836907e2 0x111c47b84af0a36) (w 0x24040ba8b290a76 0x1464445862516b2 0xb0a01ec5190a2a 0x19940e185570bda)) (q (w 0x7f628c84870cc2 0xf40fe89050e91 0xfac28d85010cae 0xebc0ba88f706d2) (w 0x15d429d8b2917b2 0x18945ac84471a2a 0x226428c89011116 0x1d645ec83af02ea))) (q (q (w 0x146444586210a32 0x272c22989be807b 0x5d625588b70f36 0xf20fec4a10e25) (w 0xc744d4403d96a2 0x263c2c183071206 0xebe1a6887f113a 0x2252223c14514a5)) (q (w 0x33e08b8119019e 0x226a243c82306a9 0x297c14a450d81ca 0x1466048816c8a2b) (w 0x151c2ca451b820a 0x169453a45838a86 0x195e4a281a08bdb 0x24b232ec03d0ccd)))) (q (q (q (w 0xf42924661807a 0x199e01e8a6e8ccb 0x2e5a291c03d0a45 0xf46514749807a) (w 0x1de61e6877e8eb3 0xf361e683d1138d 0x1dfe3f283fb1019 0x22a2262c03d0989)) (q (w 0xf465d488b84d2 0x22662d28a9c912b 0x1d72454c34915e5 0x198247bc75107f6) (w 0x19a43f749018c82 0x19a440649058fe6 0x19ac3f949079022 0x19ac5af492d8fce))) (q (q (w 0x9cc13689b197a2 0x1d84334875c937f 0x294e3348702945b 0x29be408866b1009) (w 0x2a2641886691059 0x2a9633483ff0e05 0x2b6e37e81c30ddd 0x321a558c1d71561)) (q (w 0x7ec6404af384c6 0x2d460c182ee9653 0xf461e883c911c5 0x2f12471c03d175d) (w 0x2ee461f4b59807a 0x99c5c188c8972f 0x1f0a5c1c31911ca 0x2b544e347c384e6))))) (q (q (q (q (w 0x1d1a5d7c8cb0b4a 0xf145c3829104be 0x2f1618c88cb041e 0x131c01e83d70a49) (w 0xf423f43d7807a 0x149601e852688ff 0x131a293c03d10d5 0xf426144c7807a)) (q (w 0x120e01e84828987 0x1202242c03d0909 0xf42644481807a 0xf7e01e83de8993) (w 0xf8a1f0c03d07c1 0xf400b43e3807a 0x21ae01e8aba802f 0x621eec03d07b9))) (q (q (w 0xf45404019807a 0x2aee01e8c2c9503 0x2a9a5e6c03d1799 0xf46914aa7807a) (w 0x2a3601e8a8c97b3 0x28aa008c03d0021 0xf44e04a2b807a 0x35601e80d49383)) (q (w 0x1e72616c03d18c1 0x8c124403d807a 0x1e7614982d30346 0x13225d8c0231761) (w 0x48c2634c2f823a 0x2fac224874a98c3 0x321613380188893 0x150c4ef4c8798d6)))) (q (q (q (w 0x329e21c847e9947 0x120a65dc0e50905 0x70c63d4cdf86ae 0x16a435785e298f7) (w 0x9c00e83a08b53 0x33ee1d183de8d5f 0x940ef4d1589a6 0x175c53a4d1b848a)) (q (w 0x1cdc17c45d78842 0x90465c82449a47 0x34be2ea87ae9973 0x1d4c3d68bef0ff9) (w 0x322664486f497df 0x20bc450806b0a2d 0x1c0440088330fe2 0x83c4574d318ebe))) (q (q (w 0x352e26e86649a73 0x19926a6c6270f75 0xfd42924d4f87ea 0x355629c88329aa7) (w 0x25fa6abcd030a49 0x1254292497f89ba 0x356e2db865c9ab3 0x357617682eb16e1)) (q (w 0x1fc46afc5bd0cb9 0x358e10082369ac3 0x35963f885b50cb9 0x27da528c14314a1) (w 0x206a6b3c475064a 0x20cc3f88d670a22 0x209c43781f5076a 0x11b423a834b092a)))))) (q (q (q (q (q (w 0xc9c64989e088db 0xfec20384010fe2 0x149c292870107ea 0x341a649c8370fbe) (w 0x11b623a846d152e 0x11d60b2816f00bd 0xecc3f88af51aa9 0x12544138d07076a)) (q (w 0x26441844d558ca6 0x10ec26f84c29323 0x47409a86c11926 0x203c57a88331322) (w 0xc7c1d18653092a 0x117209ac8271aaa 0xc7c609813d12ce 0x259e2d586508987))) (q (q (w 0x355418f84c3026a 0x62c40d880108da 0x1eec3078984826b 0x1c8419280d50c9e) (w 0x20dc55a83cb095a 0x4d43298495104e 0x61c1078cf4826b 0x187415c8a0f067a)) (q (w 0x11b418f82d70c9e 0xf2c55b8d068797 0x1e1a09ac46d026a 0x4ec6838139063e) (w 0xd5209ac1350273 0x1a34269844d1446 0x14c440d413b904e 0x11b60e188768797)))) (q (q (q (w 0xf2e1fa83fb0795 0x231a256c4971001 0xf1c65b44c38c86 0x200424d88368c87) (w 0x189440047878c4a 0x341a511c49b1323 0xe444f94ab7971a 0x31f45464397872e)) (q (w 0x332609c66d0b6e 0x3360b38c7d0b6e 0x10341f880810e01 0x206c336866507ea) (w 0x16ec11a408186da 0x26041f8882f00c6 0x2a744c38a490496 0x59c63e88270b4a))) (q (q (w 0x1e1c4c5882e953b 0x20cc2db816718fa 0x231a63ec7a3153a 0xfc43378369095a) (w 0x31f4031806f00e6 0xfd420080b10f76 0x148c33281a105aa 0x2a74419866d0102)) (q (w 0x1e143ef882502c6 0x206c28181fb09ba 0x209c28283810a02 0x83c3d18213063e) (w 0x12b633588368103 0x2f042cd450390b2 0x31f60358918953b 0x324e608808d0345))))) (q (q (q (q (w 0x2bc24a3c293128d 0xfd455d4cb7841e 0x359e29683f09aab 0x1e7e2d288990f3d) (w 0x108441f85810bb5 0x2b4241fc349069e 0x19545ad49119222 0x35ae5a3845c9ad3)) (q (w 0xe821dec3c90779 0x35b60ef80211612 0x2a5600680091529 0x19545354acb9596) (w 0x2c4450d814e9adf 0x35ce5ce8ac69ae3 0x1ca268dcd1b0481 0x13fc55647298746))) (q (q (w 0x35de07184809aeb 0xd6424083a507bd 0x1ac32a8d6f06be 0x35ee03583de9af3) (w 0x227a6bec28505f5 0x35fe29886451302 0x13c444f852d11f5 0x35be1ae8d6e9b03)) (q (w 0x3ac24280e907c5 0x360e1fa83de87c7 0x263a6c2c12d0991 0x169456a4d8783f6) (w 0x16541e38a749b13 0xade15b863494eb 0x80a2c3c1f30b0d 0x1312101c3ab0d36)))) (q (q (q (w 0x2e2441943ab89ba 0x308c04c469b8ffe 0x178a6c5c91f0396 0x17746014d8d883e) (w 0x158425986a09807 0x83c6508241161a 0xc5e18b83088967 0x148a2b0cd5f0fc5)) (q (w 0x16042f24ca189ba 0x364620686649b1f 0x81c18a825b170d 0xc4c18a86a09b27) (w 0x36563078c3e862b 0x10343328b730ba1 0x5ec37a825516e7 0x1e54032866d0b6e))) (q (q (w 0x1cd46188c509b2f 0x366628e8187031a 0x63438a82e11005 0x32240c68449058e) (w 0x1eb40e18bbb1b2e 0x12943ca4d978f2a 0x2fba252cd970fee 0x16dc032817b127a)) (q (w 0x279425287950a96 0x2eec3d681c3094a 0x200a252c7950b6e 0x5fc647493d979a) (w 0x33d44fe8ac693cb 0x322412a8bf90632 0x16dc5dd85c10dea 0x19430f89e50f2a)))))))) (q (q (q (q (q (q (q (w 0xf6a5e6c4a50ffa 0x6f461484a7043a 0x14e411a85d117ee 0x1f8c03b83fb18f2) (w 0x29c350829f1832 0x92c138826b015a 0x1c542db877317f2 0x64c3fb866d031a)) (q (w 0x1fdc3368d990fea 0x1eb40328bcd0326 0x1d4c25287951776 0x31c14d41bd93ca) (w 0x187c0fd8d72843b 0x16dc5dd8bef046a 0x32240328319037a 0x1e5437a825502ce))) (q (q (w 0x129643e8d7287b7 0x63437a8c8913c5 0x1ff40e187970b6e 0x1e545dd87ad0c3e) (w 0x14e60b381bd05b6 0x17ac4d281930fed 0x200c33485d50cba 0x1e542db8bbb0f5a)) (q (w 0x6f429c880105b6 0x23221edc3db0e2a 0x14e41ed82eb094a 0x6f60328319037a) (w 0xf6e0de81770ea5 0x1bd40bf893d0fed 0x1d4c1ed871502f6 0x16cc32e41bd837a)))) (q (q (q (w 0x12960eb8c1087b7 0x2f1229cc6691005 0x1940de87159b26 0x5ac64b82488ee7) (w 0x15ac2d147978286 0x13c46c887f68f5b 0x21f626e804d029e 0x21f45e087ad0b3d)) (q (w 0x99437a8b110f2e 0x83c5628163170e 0xb421b8afc8f2f 0x5fc0b582491152) (w 0x22142678bc1077a 0x1e5c4cb899d0b3e 0x994451816307a2 0xc145888b87158e))) (q (q (w 0x1dcc29c8319158a 0x1940de85c1041e 0xf462d0897c837b 0x14e618d8a0f0c99) (w 0x2e3a3b9c20f131d 0xae458a47978dae 0x6f43b987fe8f5b 0x32844a6487d80ca)) (q (w 0x83c2d28538927b 0x19443e89970966 0x1d22259c1bd0ffe 0x261c3fb87e30cd6) (w 0x21f626e87fb0a5a 0x1bd443e855d0bbd 0x1e5c23b8bf904ee 0xc6453b897d1006))))) (q (q (q (q (w 0x6f43ff80650b4a 0xb8461f487d932e 0x1e545dd856093c7 0x1fec6c445618966) (w 0x6f43ff8561082e 0x288418f873493cb 0xfd403283b50fea 0x1ffc2b0841b0fee)) (q (w 0x1ffc44089e5037a 0x1922b0c87d037a 0x1cd60de87ff05ae 0x10943fb87490de9) (w 0x1cd426e84f309e2 0x16942ca83b50fc6 0x1fec2b0863d0fea 0x21f440081bd0ffe))) (q (q (w 0x133c15983ae89e7 0x1a8445e897d0d1a 0x21fc105859503e6 0x1fd44c785a5110e) (w 0x6f43ff87fb0c7a 0x19443e84b31002 0x13cc5dd85618cba 0x1e543f185bd0e6b)) (q (w 0x7641f847e38966 0x12cc39a41d98ae2 0x4fc35c83ee8e6b 0xa3c58883070b22) (w 0x2bb40ec8377110a 0x27b413986a1062a 0x17942ef822910fa 0x1ff403281bd0ffe)))) (q (q (q (w 0x12cc3ca87350b76 0x1ffa0ecc7e309e6 0xc5627981bd110e 0x1a8435cc61b12f9) (w 0x19418a826d0bb2 0x6f43ff81d90b02 0xc542ec8ae28e6b 0x15fc3f1887d0ff6)) (q (w 0x1cd40de87ff03b2 0x1ff42dd856083b3 0x1e545dd84f303b2 0x169436b41d98966) (w 0x1d4c6c38844862b 0x64c125817f0dea 0x1e545dd831517f2 0x1fdc32a887d0966))) (q (q (w 0x1ffc03288030cd6 0x2e3a0ecc1d9037a 0x19418c81d90b4a 0x8ca0ecc1bd0ffe) (w 0xfd46558bbd0a5a 0x7dc17687fb0bca 0x1a8418c8273067a 0x6f43ff806503b2)) (q (w 0x9b430f891c8467 0x1ffc0ec81ad0b62 0x16944be44b3837a 0x1ffc25982330c2e) (w 0x19603281d9037a 0x1b320dec5bb0cb9 0x33a462541d98b76 0x1e7c44f84f111ce)))))) (q (q (q (q (q (w 0x1ed42d2864d0ca2 0x292444f42338f72 0x265c66c83ae8967 0x185c1d7c17f11ea) (w 0x312c1338a491302 0x227c2788ac10d0a 0x1944534841b0f3e 0x1ed42d282330c9a)) (q (w 0x1ef433487b90316 0x1ac68a423391de 0x5fc4cb874b0bda 0x1bbc0fa861508e2) (w 0x108447383550f56 0x32c407783f5085a 0x1ed42d288871132 0xc8c6258a610f72))) (q (q (w 0x19a43dc82330642 0x8ce3de865511de 0xa6a210cb0713b9 0x148a229c45508a6) (w 0xa459344f38466 0x13ca2b0c5a3145e 0x5dc38684f39606 0x13d22ecc17f0f62)) (q (w 0x1ebc39683b5138a 0x13d63da812d0242 0x226420b823d07e1 0xc343128baf06d2) (w 0x18fc03281fb05f2 0x14ec4c746cd92da 0x1e32366c6cd00ca 0x1edc11986cd037a)))) (q (q (q (w 0x25b431f803f0c4a 0x2b8446046cd80ca 0x1b3408e84f50e96 0x13d6032853b0b32) (w 0x83456e861f1219 0x25458088c10ac2 0xce45b185d88b33 0x2fcc60883f30b22)) (q (w 0x25446089b70056 0x177462083988d9b 0x10dc4e145dd8ae2 0x16ac2c885a51082) (w 0x58c0b781610ca2 0x1c002815502e6 0x2542d18c110d9a 0x17f430582bc8deb))) (q (q (w 0x24ac2698d6b01ae 0x5dc5ba833b167e 0x2b4133833902fe 0x4cc4cf8c1906ea) (w 0x1ed412386f5076a 0x182e04a86cd000e 0x24ac50785071299 0x83c4ad826716ea)) (q (w 0x5c40bf817b02aa 0x1bd600380050f6a 0x1bd239ac92b1671 0xfcc57e899f0762) (w 0x254366860b005a 0x25457c8af08c17 0x1c340988c248d9b 0x19411988c101e6))))) (q (q (q (q (w 0x2bf457883f50c4a 0x25436683f30772 0x34342208c2f0c16 0x1eec03283a30f5e) (w 0x187c31283f3133e 0x166404a8af10d9a 0x187c33840f38c16 0x131c22083a30f76)) (q (w 0x1ebc271847d098a 0x1edc2d98b588deb 0x13d431287bd0f72 0x1e9c01f86f500ca) (w 0x16640a08d0d023a 0x84445d812f0e5a 0x309404a860b01e6 0x5c45e585d881e7))) (q (q (w 0x5fc3d88c570f5e 0x3ce04a87b501e6 0x199a097c56316a9 0x185c31544f589c6) (w 0x227c29583a08ac7 0x16e432e43a18a5a 0x2c0c0bb870c8b33 0x273a2ecc17f0f62)) (q (w 0x2bfc3d5460b8b4a 0x5fc3d8823301e6 0x2aea079cc5f0bb2 0x109c4de45d987fa) (w 0x100c20488c68deb 0x203466784c68807 0x1832204c4dd09e2 0x1024307864b0b1a)))) (q (q (q (w 0xfac2a883a30c72 0xd7413d87ef058e 0x10e447885d506ae 0x20b454884a105c2) (w 0x187c3ff87b90892 0x1c7c3ae86210c46 0x83c3d0458d906a 0x1f3c1e282c70386)) (q (w 0x3842ea827b050a 0xed43f7479585c2 0x23c4278835d09a6 0x2a44250880d0872) (w 0x20d431487ff1746 0x20cc3ca87b91066 0x1f8e32c875d106a 0x38c3fdc6290ffd))) (q (q (w 0x1d743ca87b90fc6 0x163441988350e3e 0x19640bf818b0322 0x34023cac3f50ca6) (w 0xb844f785911136 0x14c455a86270f72 0x203421c84f109a6 0x1ffc0718ba31522)) (q (w 0x20cc3ca882d0c4a 0x196432983f50b1a 0x1c7c0c5817f0eba 0x5d22c6c8350322) (w 0x163440c4175895e 0x135430283068b1b 0x18162788319129a 0x1e562698c0509a9))))))) (q (q (q (q (w 0x16762d6859d15cd 0x346068846502b5 0x219c36189971335 0x74c4f581d51622) (w 0x8ec58989a883ab 0x72c41181d5040e 0xc6c18e8ce683ab 0x3520eac1cb03aa)) (q (w 0x89c673431d8cb2 0xad615a8241173e 0x2fe23f1cb9105b1 0xa2c1498b79059a) (w 0xad43f142cd9046 0x83c0ea82cd05b2 0x2ec402686c283ab 0x2a5215ac1d50492))) (q (q (w 0x13441188c30636 0xad40e581d30d86 0x74e0ea89470616 0xa2c1698b790481) (w 0x7544a3882303a6 0x924026879c83a7 0x74c182830905a6 0x1d520e9c20f03aa)) (q (w 0x436086848319aa 0x7563af86df0f75 0xad652882131479 0x1d5a166c5ff0c99) (w 0x16c448e42d39412 0x12a44b4430b835a 0xb1c0e189f50a46 0xc6e32f865301c2)))) (q (q (q (w 0x1c0a1b8c3710ae1 0x32ea3cec6e505c2 0x163c1e247e38942 0x18262fd860912fa) (w 0x208e3e381310e1d 0x219e2d98a23105d 0x288c41789e102f9 0x1a9c345849b0a6a)) (q (w 0x20943ef84a3118e 0xfec43384010712 0x3064683417d906e 0x1214231844a8713) (w 0x13ec30544638906 0x1a2e24d85228c17 0x2642433c4f11a0d 0x8442cf487d81d6))) (q (w 0x3ac24248858772 0x239e4138d809187 0x261c3468ae903e9 0xccc03c490d882e) (w 0x9c57d81a8928f 0x27cc60c83b5193a 0x4f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,100613904670767),(11,8295777898883607280199393268129810),(12,11677450286),(19,990912328505090217),(30,8080583716080498516056),(31,516155),(32,2564878375396853967686837950728964239877324935),(39,114363102224523),(50,14362787926),(51,2951834862553510510599),(60,10603716638),(61,7637771781922016583734),(63,842269348726972551),(64,599229779803452074977932492831),(69,114363102126219),(78,927837191354318991),(79,963870386419859607),(91,16174530623),(93,4243188036150737166358),(102,508932599234945041),(103,1115157053278122909712430984547846095248736273),(104,3136320307244359163916),(106,1499264),(116,120960976576587),(119,1085497267669557417),(121,100067303481398),(122,133606502260949),(124,1094506661450473502),(126,123709756686538),(128,16174940335),(129,8855418999479892394032),(133,8412566580757278351528),(134,539806541375101657316091158598),(135,963870386017198219),(136,62128917282895),(137,7896026205551691227270),(146,15168282794),(148,123615100291544634567647238),(151,128107467563142),(152,576514084456497177),(154,8929215042900993204338),(156,1089992066639945851),(157,73148351001412911238807666),(168,981886983952629915),(169,1026944424327389391),(174,20273161109629445595854597023460556834),(186,1013430877136036055),(190,8928737604161860477009),(194,4243215057748501389391),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,14905419600110310195234),(212,92918531571846),(213,99515601338502),(220,23757373539),(222,576527829425438767),(227,10847144907794660253702),(228,131956831354991),(232,1080964528030990480),(233,1080966727188471920),(234,73146727413159314540126278),(236,3800308532600855978026),(237,1035927981531660455),(238,73148867537270770954043536),(239,1035927981128999046),(248,463901001410535438),(250,16376537308),(252,8486466158589753508040),(254,7600743172038122463310),(256,247607957310063223079140941863),(257,23576857725379736531984394),(258,1342104577746755594),(266,837765199746654346),(270,1089987120515678387),(271,2454451367624260240012137969811522),(274,1067478468093370536),(277,132503567786159),(281,12214870070),(287,132503702012079),(311,1062973769357050028),(324,11289920815357093109778),(326,981886983012835344),(330,4464503913093844484121),(331,114363102478471),(332,8892393617298770231439),(333,1089971177462849682),(334,963872585039945786),(343,133057081737389),(346,73146911988711186133827723),(347,544732307376416022164929118264),(349,8892272009660182266008),(357,1085491768903205007),(358,133606502006963),(359,8412548564159678480504),(360,103366643605651),(361,67705675501939922743779378),(362,6936818045460759527558),(363,16175038651),(372,1008923976758140986),(378,549472143847866410),(379,549472143847866394),(380,549472143847800858),(381,549471593488007194),(385,69520023853914703256576147),(389,132506587627693),(394,16174751925),(395,102815746990234),(397,304562569509782343764085563417),(398,1499199),(403,2596448045215144054438988616368194),(404,132505916514461),(405,7711666851204847190150),(406,936862533691826311),(407,4464634536725028732953),(416,30226244894692669982834698),(419,14499591248083033849922),(434,1022377595532795942),(435,12027736546106405347334),(440,8560329705973458714759),(451,837748703783444496),(452,8929160994209852932219),(459,120411087560905),(460,131957033410728),(464,8560316194626163228808),(466,2028466291749516073564784185065478),(468,102816485359786),(469,995362593965752346),(470,1486237360156401674),(471,22107899817523496104644464515850211810798868856976),(478,995415378242396298),(482,12550815914),(485,73148129626917696531210319),(486,8892366596801457397960),(487,4243161012903637934105),(488,16376094829),(491,316949526390169680675022168090),(493,576527830096863294),(494,18278913405857555884884976448859324482),(495,495439944778072078),(496,495439944778039310),(497,4462672363789244618522786026217486),(508,66526963687497),(513,117269494288329120636485649),(514,122407908650548009959440401),(516,594279229088499364041874554911),(517,8707800065326412341423),(519,8486515704233438339277),(521,1026937277300465809),(524,508950193568473105),(528,8892380105950132519080),(529,1026944424327389329),(530,1085492868750647441),(537,1080987069898670224),(538,1008923428546789520),(543,2332724719933924086383570313297926),(547,120960977199243),(548,963870386419859479),(549,12470512453668838203410),(551,594280740061540672208352116872),(553,8080642294215360282803),(557,9003105606939358675099),(559,133055739748507),(561,102158438020456770957393938),(566,36574175502955779451183151),(567,8855450582408893153424),(569,120411087610063),(570,4462635249165255846428144173219978),(573,129757473366203),(575,48384350765126),(576,48384350765078),(577,48384350666774),(578,47834259308566),(579,1080980472493310064),(584,896316391606640786),(591,8929215044004330766538),(594,1040445325121503367),(598,133049564938337),(600,132506252435643),(601,8892393618399490187463),(602,8412733231537757700235),(604,4464391319254533873686),(608,16376365213),(609,2495018661804578811491340968804410),(610,549489738181656602),(611,549489738181591066),(612,549489187821797402),(614,1040445325188653191),(620,14698373277),(633,819708464669835289),(634,436899196600541213),(636,247603725590029681966163705866),(641,8928737595365163401247),(642,125359158263965),(644,4722884457306442653758),(645,8855013669465376874513),(646,4243142982560129671193),(647,436896997308620825),(648,62128917250127),(649,2332724720236450689190755142156294),(650,38219483505841431106098332397589618713),(651,463918595744325646),(652,932332544376094855),(653,968387730009702535),(655,4169243410226689130510),(656,4464621029226963197977),(657,70375254491224),(658,70375254458448),(659,62128917250065),(660,12550750362),(663,132503769112745),(666,23757471843),(667,15637995687),(668,129754922918058),(669,1859799),(671,1080987070233444441),(674,16175112400),(682,8929237562002467578061),(684,120410416423054),(687,1085495068646301872),(688,6899870498174692081802),(689,1103508366905753781),(691,128106460790951),(694,133056142303399),(699,1035945575999725773),(701,13282160193960348811304),(702,8892177390634814603320),(705,1876170),(706,8265069165717538734161),(707,131957033582769),(708,128108541313192),(709,131957033337000),(710,1080934836585889873),(716,576527829425578046),(718,1094485772139339946),(721,102816082608270),(724,132505111445677),(727,517946396431925270),(735,14352071353534037737518),(746,252231819058208793),(747,72846377832456981902401742),(748,544988887132004369),(749,8892366596800853442760),(750,571996610170284746407102693518),(756,981871590654828571),(758,1085491769641648332),(761,4501528034770401583191),(769,124806650757288),(770,123709756498074),(772,16309313723),(773,1090003615673385117),(776,1675403390463148084),(777,1089990970416521294),(780,1089984372004577358),(782,134706416484532),(790,72543814029850894093901854),(801,981899631356141706),(811,64987400666153976666898570),(814,70376932360254),(816,4501419935184131153951),(818,70375254491216),(819,414381198463688733),(823,14351864145614343323654),(824,8486466158039661658246),(825,14315123789751604543522),(826,2312442300355490579888528234397714),(827,14942159955973048975366),(828,15089733908562725388294),(829,16617317571321613030366934695485390877),(832,3318037),(833,14499591230488700059682),(834,16174940305),(835,14794739135668052885538),(836,14462751817976295047214),(837,576527279267217495),(838,125359158419656),(839,3186983),(841,14905428604010761609222),(842,3350823),(843,3186987),(844,132506319446221),(845,73148867487674545103134770),(847,3186995),(848,963869287847886934),(849,711649014735487006),(850,19109680895795185690677187267669344262),(851,3187015),(852,14647165200672710262850),(853,14942313105852063088706),(854,15052993570294320398402),(855,8560262142083443318919),(857,120410818969754),(860,129756667797685),(861,3318099),(863,1035908187906162790),(864,1089951383434608754),(865,1080944184179867760),(869,16174883015),(870,62569253788949747051257990),(871,102262836756595),(872,80273610948728),(873,508960089509019662),(875,15839207605),(876,1819518578539003956),(877,132503567720617),(878,414381198463688735),(879,396364600662482975),(880,73148129640483477639479442),(881,1013409983393947694),(885,1085491219953025231),(889,1080977169931051089),(890,8892357587952935330001),(900,8043483056850581823504),(906,16308986031),(916,7489927596308643373082),(922,604187282985565696553483731088),(923,981870484633411611),(931,1026919683100868776),(932,576514084792033297),(940,70376932360251),(945,125359158403281),(946,8265105214309727010905),(948,124259646652605),(950,837749804301860922),(952,986406529451647123),(953,132506319282351),(954,4501523521823851372599),(956,132505983885488),(957,8744333213820420489264),(958,102266796490815),(959,8855419053355559501905),(961,15839346871),(963,1089998111067873369),(965,770182610516664346),(970,66499000698567076326113426),(971,133056746193081),(973,1089996469250457800),(974,684626312023171088),(975,1085492869622890672),(982,16443400377),(993,1085492866602901675),(1002,1089975026223218802),(1009,544983388365709337),(1013,1013430327111753935),(1021,131953677172822),(1041,67706708771832171680366650),(1052,5608458783280471924752),(1053,508960089509019718),(1054,131956832059503),(1055,1085492869623029929),(1056,113813011112078),(1057,131956831797359),(1058,33247747651866065744683025),(1059,4058747620858488348719),(1060,1035951067181686880),(1061,1035951069798907993),(1062,1080987066072694873),(1063,6420237140058287759494),(1064,113813211979918),(1065,113813212225681),(1066,8264979067335235330075),(1067,3579078218551902052378),(1068,576514084523606047),(1069,8486484160886587252763),(1070,8855473062466563088465),(1071,8855148803293056737310),(1072,8043618165941666365563),(1073,120960977617103),(1074,9039999100584269144266),(1075,1089994819714367611),(1076,8855419025868775497821),(1077,495447091603677254),(1078,4464391319254533922841),(1079,1026941125658230984),(1080,8043712770668483002454),(1081,70376865177688),(1082,133606502006965),(1083,4464621033075656671270),(1084,4722911480553876947000),(1085,129754184671371),(1086,8929264525865199591447),(1087,16175136976),(1088,16175087818),(1089,68916704763853643288092819),(1090,124258706907275),(1091,16174940336),(1092,576514084792041503),(1093,1085494517279613073),(1094,8412557571359201657000),(1095,66196326350660617758793871),(1096,124259512213643),(1097,1008886590141939808),(1098,70376126898235),(1099,8412728729038447321295),(1100,16174882992),(1101,517946396499173398),(1102,1090003616142934190),(1103,125359426871496),(1104,8929151952371149840465),(1105,14765433011),(1106,1859767),(1107,990912328437817503),(1108,1008927827197239452),(1109,842273747780362407),(1110,990912328974688403),(1111,68312352435422231428055196),(1112,68916852360327530240622734),(1113,1035929631336022183),(1114,34156212967058508525740046),(1115,1876188),(1116,8892357565960152285359),(1117,819735405792378934),(1118,15839494325),(1119,1008923976489705526),(1120,932341340804694166),(1121,391858252256043039),(1122,932341891634380959),(1123,14315123807345938333762),(1124,102816753746073),(1125,1876156),(1126,1080977170870689822),(1127,594278926783496221605412077710),(1128,96218677321870),(1129,102816686686381),(1130,12550815898),(1131,986391133402873998),(1132,842260551895662682),(1133,102816149790886),(1134,788217356300238987),(1135,842269348257251467),(1136,5276264235128024588330),(1137,8486430085806564032559),(1138,132503769120943),(1139,8929309622895510143090),(1140,133053390217336),(1141,123155906568222),(1142,16107962497),(1143,123157517180982),(1144,396364600662286361),(1145,16175038645),(1146,62871780463815627174445190),(1147,8855364983771751915550),(1148,819742004069523484),(1149,8929309619046347030729),(1150,1035941174596984862),(1151,8929260079443331440723),(1152,414381199000559647),(1153,102816485359770),(1154,131955220815950),(1155,131956026122330),(1156,1035945575864721494),(1157,927821796849270862),(1158,1085492869220409551),(1159,986406529451376791),(1160,8892357587952331227305),(1161,126458870636646),(1162,932347939015483531),(1163,4058499894839288782862),(1164,4169428079254035374094),(1165,932356185352691847),(1166,1085497268004847784),(1167,100617059377294),(1168,8486340030308973068315),(1169,13557489834),(1170,102816619602090),(1171,1035947773545898086),(1172,15168397517),(1173,1080987070167130256),(1174,123159127793742),(1175,8855401009271242760281),(1176,1040445877024571527),(1177,101717040799896),(1178,4722911482202070384665),(1179,517946946456313882),(1180,8301746468434701901854),(1181,134704738697353),(1182,1098981122006327384),(1183,8486484158686758821927),(1184,4722911482202741473305),(1185,103366642786347),(1186,968387732895285383),(1187,10603716663),(1188,6530642832140206948366),(1189,38689795687284129957011473),(1190,16376365243),(1191,8929215041255350165650),(1192,113808983597127),(1193,131949046661206),(1194,7651246166),(1195,102816753819802),(1196,14764908605),(1197,102816149790862),(1198,1103514963975757970),(1199,2028404386284037923462673126735878),(1200,16616688715103144019930474951534026758),(1201,8892375592454631850127),(1202,1008893734148317239),(1203,14765629628),(1204,8053899350),(1205,8053997654),(1206,7651115062),(1207,8080637788415165923467),(1208,56826413369817163788238870),(1209,837753101829955608),(1210,4722911482202741465113),(1211,936862532081139847),(1212,4464391319253728567318),(1213,23576857725373137717116934),(1214,16376496315),(1215,7315628093),(1217,3800308533151081553942),(1218,4722911482202137485337),(1219,1085492868750647503),(1220,1982637),(1221,33249260347934903093248014),(1222,8929233055652181401689),(1223,16175087786),(1224,133056410042454),(1225,3210012722792375926809),(1226,1085491220020134095),(1227,16242229475),(1228,65893947393870761792094364),(1230,15167873163),(1231,120410416398478),(1232,72846488503903778604712080),(1233,1089973374606598168),(1234,544999333096251417),(1235,120410617798810),(1236,1026919682631098536),(1237,1049405239536902200),(1238,6530723924975274524752),(1239,986399381686542483),(1240,1008905284121591937),(1241,932356186828955783),(1242,123709756686490),(1243,932336942758183047),(1244,1094495120404332698),(1245,1040449725315760270),(1246,1026944424931451080),(1247,1085490667579646081),(1248,14361845782),(1249,936862535503962271),(1250,1085485721589465289),(1251,8892393619499203035336),(1252,96218408804491),(1253,1026944424662982860),(1254,927840490828922958),(1255,133056746455252),(1256,1040445326933483655),(1257,4280162589091381600311),(1258,833200019615399958),(1259,4464621029226963132433),(1260,96218408665227),(1261,932356186829086879),(1262,1085491219147604166),(1263,1085492869623087313),(1264,1089997561312190569),(1265,4464634536726706446361),(1267,102815948423322),(1268,15839469781),(1270,132506722099345),(1271,544965794837291033),(1272,14698520730),(1273,120410483581126),(1275,134155519877308),(1276,6715398548333900587023),(1277,553991138517336086),(1278,6309281903255759478798),(1279,4464508405146586365969),(1280,2028466290842674116885172300431366),(1281,120410415538259),(1282,986391685037965471),(1283,132506990739625),(1284,391843957598208031),(1285,1089975025887764626),(1286,103366643810479),(1287,134702725243050),(1288,118209916428351),(1289,8412557571359201697937),(1290,4464621029226963206169),(1291,133056343654570),(1292,564565645462391544464620978314),(1293,114363102093451),(1294,576527827814703135),(1295,252231819058208790),(1296,576514084724932637),(1297,8929264529717450252377),(1298,15168299213),(1299,129757540491469),(1300,436896997308817433),(1301,4058720588815631785998),(1302,131951999590430),(1303,102816284008602),(1304,932341891634348167),(1305,1017924576259162246),(1306,1080963977804906559),(1307,8929233021562958790748),(1308,927843786075037774),(1309,436897548205604886),(1311,8929066404872709161106),(1312,16174678097),(1313,100067236364351),(1314,120410415939655),(1315,544997684231815238),(1316,132506990485703),(1317,986402128519151755),(1318,123709756686543),(1319,576514084523606095),(1320,102816283877515),(1321,79173495169040),(1322,1085491219952951431),(1323,4722911482202070376473),(1324,981886983818403975),(1325,986403780672577695),(1326,289712427268365160154757873716),(1327,8486430115490425069607),(1328,819754099772031030),(1329,16175014089),(1330,4722803380417313628177),(1331,4464634545523806445655),(1332,129757473317052),(1333,4058644027621698166801),(1334,37178786009211140923908118),(1335,123159933100122),(1336,102265252479034),(1337,1819521877275213875),(1338,1062973771504820430),(1339,15839494331),(1340,133606502310101),(1341,11811659833),(1342,1022384193340588082),(1343,316945898764115567901080281113),(1344,414381199000559645),(1345,26106183779),(1346,4722875449008145956943),(1347,9003105612985934430379),(1348,131956831428710),(1349,102816283861146),(1350,316945899096174978375140761625),(1351,100063209373750),(1352,544983389170819097),(1353,8744553898448700424272),(1354,8412526041763293757582),(1355,134155184070813),(1356,129757070311563),(1357,1080990369439408224),(1358,71334777664923246622130332),(1359,14765482157),(1360,927841586246377526),(1361,134155184070837),(1362,648589272425308239),(1363,12483674158),(1364,391843957598109727),(1365,120960977428619),(1366,133057081999565),(1367,12550774938),(1368,1040428282691068039),(1369,1089994267609227360),(1370,133056746455257),(1371,133055538110587),(1372,134155116970141),(1373,66526963761232),(1374,132506319544525),(1375,8154447280511064170674),(1376,16443408563),(1377,8154447280510997012658),(1378,103366643802266),(1379,8929070911221921120426),(1380,134706483789994),(1381,8892357563210836279438),(1382,14765367453),(1383,1080966173405634672),(1384,1085495068847775956),(1385,1080990366889271354),(1386,1062974870412394684),(1387,134156593365165),(1388,8855504605810728960144),(1389,8486322008206566809616),(1391,1040445877025063113),(1394,1017924578943811722),(1397,932356186829086859),(1399,68311761869355209122971728),(1400,8486322025257252274310),(1401,1085463728806281351),(1402,132506453745868),(1403,132506990731433),(1405,120960977551507),(1406,936862535235526815),(1407,576514084523597841),(1409,819708464468508697),(1410,932341891634348177),(1412,109413622153383),(1413,1049465169229701254),(1414,1040428282691272873),(1415,4058499894839288782865),(1416,103366643761299),(1417,12282405040),(1418,16443400372),(1419,396364601467789343),(1420,7896044216647773003834),(1421,1026941125658214554),(1422,1085481323207401670),(1423,1103514961828012178),(1424,117659959222417),(1425,102266795712559),(1426,8265082710607321956496),(1427,98416425255046),(1428,6309142291667310993422),(1429,8412701699742960402574),(1430,15235178663),(1431,788210208669253766),(1432,8043748777478558138458),(1433,120410617389210),(1434,788222853254332551),(1435,124259512475818),(1436,9003020034147788226716),(1437,8855274904080005603375),(1438,1049399193229869094),(1439,72543814313632103021019278),(1440,6530642832140206948390),(1441,4058752127206894788655),(1442,132503702012077),(1443,986404327542382734),(1444,1089992620221554834),(1445,8486511180284925698087),(1446,8966144560948097646746),(1447,87421510402063),(1448,833265998702641309),(1449,1040445877024710791),(1451,6973707030560253272199),(1453,4169459600052776591377),(1454,927828394320977935),(1455,98967590600824),(1456,1080983769819603056),(1458,8929061900173704495227),(1459,517963990832963606),(1460,7600896314770914394139),(1461,8855274911783164182555),(1462,132506319184045),(1463,1089968428347703312),(1464,1089970077414260850),(1465,56522004942434021105074193),(1467,8929034876926873976946),(1468,8412526043962652614802),(1469,837756402579759239),(1470,981886985562701887),(1471,8412526042313250930856),(1472,1026923531458674856),(1473,132503701938329),(1474,36876480686282890522845210),(1475,846779546095444138),(1476,522480784801194034),(1477,810742502202261534),(1478,16241877165),(1479,133056746193076),(1480,846779546699489450),(1481,8080646800015084404883),(1482,815247750492995727),(1483,65892065524195030821716024),(1484,436896997912944662),(1485,8265105217604838694970),(1486,102816753819818),(1487,101716571013289),(1488,8744603470485026955437),(1489,4464630029828476837910),(1490,8929066404873380405418),(1491,132506587619501),(1492,15168135341),(1493,15168037037),(1494,968370137823658119),(1495,132506587824316),(1497,8264857502583775559738),(1498,508960090112909329),(1499,1089973375009251358),(1500,981868288160776281),(1503,8929151952371149299727),(1504,66800641758581733673123996),(1505,963853886832238615),(1507,1035930177131929702),(1508,8264979100320718872634),(1511,16175136944),(1512,1008905284121591904),(1513,711654509138894875),(1514,819750799357239312),(1515,102265252167696),(1516,7600743184685123510364),(1517,986391685037899935),(1518,73146948904731627220058258),(1519,510085402036187522577743298694),(1520,981884786002575423),(1521,132506319282315),(1522,1008906383766847551),(1523,124258371461295),(1524,3579064714900315496473),(1525,963870386016215063),(1526,1035926881885814886),(1528,792729753027223687),(1529,96768768532615),(1530,4464630029828476887065),(1532,12550865072),(1533,67626475389008),(1534,1089990967195295774),(1535,1035927977906790439),(1536,16174882989),(1537,72846377854976078946623658),(1539,8892357587952868196564),(1540,7895909108658951888924),(1541,16376537276),(1542,927820696128970767),(1543,123709756620947),(1544,932341341542989959),(1545,391223208147662505839962611737),(1546,131957033476281),(1547,1085497817962438868),(1548,120410483581070),(1549,1035945575932084363),(1550,837753099548024890),(1551,126457662529583),(1552,83568655515672),(1553,96768768655499),(1555,819738701038542902),(1556,1008923974476701785),(1557,123155503587415),(1558,73148498516750528387145750),(1560,123159664853081),(1561,436899197137412125),(1562,8929233021562488823895),(1563,12349464749),(1564,1094476967924981783),(1565,123709823844433),(1566,127004197142558),(1567,544999333096521784),(1568,128104850071694),(1569,968361341395034254),(1570,3800466176732373311510),(1571,6936818041062713122950),(1572,134702725243055),(1574,8855364996965891448886),(1575,7600878300365559554063),(1576,576514084724998173),(1577,532376786146502467953674535046),(1578,67707889642668919767105558),(1579,1026941125456511118),(1580,846776797316358296),(1581,8412539553112133042344),(1582,4464630033127280664598),(1584,4501419935183594053661),(1585,1085491767695327406),(1586,15369715918),(1587,8892154899028581392526),(1588,8892357585753777610928),(1589,16175112368),(1590,1035941176476033082),(1591,73148277209932459902959638),(1592,896269658066968598),(1593,16175038675),(1594,36573806464468972835561497),(1595,8265069139324829949967),(1596,355810761995763743),(1597,463901001544753174),(1598,4169428079254035488785),(1599,1103514415427911887),(1600,2914864813214439653390),(1601,3246946743334427869191),(1602,132503029923886),(1603,132506519584814),(1605,132503567728809),(1606,7416487435122425118868),(1608,8892357580805170086086),(1609,62568515887658852229988495),(1610,14352026281799475060742),(1612,120960977592467),(1613,120410483581063),(1615,1085497267669303441),(1616,121504625598552),(1617,1085492319867273425),(1618,132505044361386),(1619,116004383023174),(1620,1115146161251131626764374315927113725758259206),(1622,564566551271195428713596698780),(1623,4722875449006535335984),(1624,132506654736553),(1625,4243161012903638130719),(1626,4422020910845445208305599033598090),(1627,8486344547104015368326),(1628,8597218666330316988586),(1630,130301792485392),(1631,8412728728488490205391),(1632,896279553872953431),(1633,120958897037493),(1634,8412701699742826545306),(1635,73148092692936738978513031),(1636,1062973771638857883),(1637,131955220668463),(1638,8043492070650799079567),(1639,8855419025868774957083),(1640,123314123386407213708361757),(1641,20273059687673372149474858573051977754),(1642,8043744286519219970071),(1643,16175038652),(1644,981871590655615111),(1645,1103507265045233832),(1646,6863008500583537827867),(1647,109407313256470),(1648,8855473044873370263623),(1649,8302021238599573545115),(1650,8486466127797655748697),(1651,1080962878159519856),(1653,1049464069583937707),(1654,16242319533),(1655,4464575989931483717654),(1656,15235260584),(1657,12684951672),(1658,1080963428250927248),(1659,7600896314764337471503),(1660,100067236323391),(1661,914291202865094670),(1662,981886983952359454),(1663,986399930166952070),(1665,8929151952371149709393),(1666,16174743725),(1667,133055538217083),(1668,981886983549706264),(1669,1089990966792642584),(1670,981886985562972214),(1671,981883686357368922),(1672,16175128745),(1673,851274898848546840),(1674,66499000698525289649135630),(1675,12281905238),(1676,927825092632322126),(1677,8486322025807343861928),(1678,981886981401468955),(1679,837753100084912186),(1680,129754989830299),(1681,65892213102620431249391647),(1682,1035951073422860384),(1683,1026944424797216983),(1684,8338914723447048618122),(1685,73148129640476875603099762),(1686,1035945575932354699),(1687,65893172189194876442894361),(1688,599235523049767088288611565682),(1689,1085491767493902508),(1690,1090003616411369646),(1691,1090003613458555054),(1692,68312352435422231763599516),(1693,1035952173472145547),(1694,8929305058264664997967),(1695,8855473062466562695215),(1696,124258371461259),(1697,981897980947685454),(1698,797203662082244711),(1699,851247403742085146),(1700,8265123232005697019962),(1701,121504625598544),(1702,133056410042422),(1703,114907555831900),(1704,12550799417),(1705,114907555831896),(1706,114907086069848),(1707,73147612793832156141723736),(1708,119305602342992),(1709,576527830096527407),(1710,1089972826193207410),(1711,576527827814826031),(1712,73147612721771263568625711),(1713,149740858133952791611862970866698400653326),(1714,73147612721771263569043518),(1715,1013431426086387854),(1716,4759768921210364354577),(1717,73148092724476232504434830),(1718,574473699432974587808892387495),(1719,38991658103708128400105489),(1720,4422080339221254853710232809603227),(1721,8929070911222122463402),(1722,133057082040525),(1723,396364601467592729),(1724,175602318527068736271817242003670432923665),(1725,4058644027621966602257),(1726,4501523500381562552346),(1727,74055598822496438304047312),(1728,8929309624545046143182),(1729,941312800562167822),(1730,4501415426636164587551),(1732,1085492868549247164),(1733,510086611035866179343070920838),(1734,1085497266461343889),(1735,1085494517749383337),(1736,576522881220706321),(1737,12550791341),(1738,1103448435669532728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539506 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16524c0c65b07bd 0xed425a477b8ef6 0x1ac0c38700896b 0x16cc4c788329337) (w 0x2dc24f2c82f132e 0xd524f5c26d04e6 0x35da4fac82713e2 0x149251ec721186a)) (q (w 0x27d422c4add986a 0x27d624d851088b3 0x209c28284710981 0x304c390445988b2) (w 0x6240c088331036 0x11d402f85a50ebe 0x11e40b28acd0ca2 0x2b143d1834f152e))) (q (q (w 0x259c1aa405f863e 0x341c18f813900be 0x209c28284d5101e 0x285a02fc80108b2) (w 0x134c57d895d0c4a 0x193a0b2cd0709f6 0x13ec26b816502c2 0x257426041659a0e)) (q (w 0x341c27d8afb09a6 0x116644783f2863f 0x172a23ac03b0235 0x278422c87f10796) (w 0xdbc2d085a51066 0x194c4cb813b0b2a 0x1b0426b81350cb6 0x13ec18f8acd15f6)))) (q (q (q (w 0xc7c31281651a0e 0xc7e515870082cb 0x62c4cd81871036 0xe8c099875f0cb6) (w 0xf2c4f085ca88b3 0x273c30585a11066 0x4d432d86530c4a 0x11341da87f109f6)) (q (w 0x1fc422c8d071666 0x11666838165076a 0xc7a23cc98d0a49 0x5cc031881b02de) (w 0xd2c3f8865b1ad6 0x28f20b7cb3300be 0x26020b9c1890302 0x1fc40b9870100d6))) (q (q (w 0x1d7c59984391002 0xe8c1da845902de 0x20ca0b7cd0702ca 0x5bc0b9c3cb0c16) (w 0x13ec09a805f0696 0x341c0b283b50fe2 0x13ec0b9405f88b2 0x2634527416f8696)) (q (w 0x35ec38081891036 0x4d432d865302de 0xed43f883a309f6 0x2cd45b2416f9a0e) (w 0x1dc30d87010f46 0x34542608d7b00c6 0xed43f883a30cb6 0x13ec4138355159a))))) (q (q (q (q (w 0x2d920b9cd070766 0x23cc4438d0304ea 0xf2c29888331036 0x5bc566817307ea) (w 0x4dc268875f0d82 0x1fc422c805f0266 0x13ec09a8165076a 0x14ec24f405f9a0e)) (q (w 0x4ce1a783b31252 0x4d644381f310fd 0x347c06a89e30f4d 0x183c02f863f0ca6) (w 0x17e0c189a311d2 0x17e02f818b1565 0xc9402f8ab91a0d 0x2dc431e8d0e80bf))) (q (q (w 0x5be0088b1e82cb 0x92c4fe417392fa 0x1e5c5c78bf90a72 0x196c32f85a50632) (w 0x34f430980771a0e 0x1c020c0c6130c7a 0x166c0fd80cd0326 0x196c32f82348313)) (q (w 0x5fc66c88f484eb 0x9dc4ef8a49060e 0x227c473897d1582 0x16943cf850109fa) (w 0xc7e18c882705ae 0x8d40fd89990311 0x196c32f8bfd00d2 0x341c53b85010632)))) (q (q (q (w 0x5fc0c9870104aa 0x7ec6b885288313 0xc6432d865f046a 0x1a40c583cb9a0e) (w 0x1c0412a817f17fa 0x8b418f88330326 0x22842e844599a0e 0x64c380825508b2)) (q (w 0x20cc32d86530b42 0x624683822d063e 0x341c116831f1066 0x341c2968a768313) (w 0x252c38044598312 0xfd422c85a10326 0x8b418f88330312 0x626683865b0ca6))) (q (q (w 0x265c2b5804d13b1 0x62c0bf8d39029e 0x83c18c85291622 0x11662b48aea863f) (w 0x13062d1856b132d 0x83c12281e70b45 0x62418f87a28c17 0x5f429141899a0e)) (q (w 0x1c040c3874309c6 0x196c32985d1081a 0x16840c4881b101e 0x341c16b883314ee) (w 0x342c4a0883682fb 0x92c19e82db1aba 0x253454f860f02fa 0x206c68386530632)))))) (q (q (q (q (q (w 0xc6c3dd417d8312 0x2ff400c8d0b0022 0x5ec50682db1aba 0x197c3298319067a) (w 0x2adc0be84dd1a0e 0x221c419840d0e02 0xc6e0c4881b07ea 0x206c32986650496)) (q (w 0xc7e0be84dd0312 0x206c329831b0cc9 0xc6e0be84dd0312 0x62440d86530cc9) (w 0xfba447c17d09ba 0x141c56a83c911c2 0x196c0c080811152 0x206c40788271a0e))) (q (q (w 0x6418f84dd0312 0x193423b81fb0cbe 0x22646c4418182fa 0xfba473c88711c3) (w 0x184c0bd80a71782 0xfd420683fb0e02 0x169444781631066 0x62440d8ac70a72)) (q (w 0x14a418c831b02fa 0x2ddc3d145399a0e 0x2c4429c8011124a 0xc6c0c4881b0ca6) (w 0x1c0229ccd070632 0x26a441982711b22 0x5f426e882713d6 0x341c29c820b0636)))) (q (q (q (w 0x23a60c4881b0ca6 0x6344a0c9751a15 0x1eec4be860f106e 0x14e410780190022) (w 0x206c329865f1a0e 0x2045fe495d8312 0xfbc03180850796 0x223c1fa83fb0c26)) (q (w 0x170413c895d0b22 0xc7c0be81891036 0x83c00c820b0636 0x6bc32f8d070a72) (w 0x5dc4a0408191d2 0x25f441b875f0c1e 0x20441985a50302 0x83c00c80110f76))) (q (q (w 0x197c32983190a72 0x2060c4881b1a0e 0x64426e8d911009 0x9945bc86f71146) (w 0x2e0c5068b11101a 0x20243298319078a 0x2cb469c417d841e 0x20431e817c8303)) (q (w 0x2ee4293417d9a0e 0x604406817f100a 0x228c0b182650dee 0x2c445bc82670a52) (w 0xc6450683c51012 0x2e540a74181841e 0x58c0c08249009a 0x28345888b791146))))) (q (q (q (q (w 0x5f418c8529078a 0x18f44048d07041e 0x30c666417d8102 0x169467a829a8303) (w 0x620b9c1730022 0x18c32f817d04ea 0x341c0c0852903f6 0xc5c0fd82748313)) (q (w 0x341c32f817d0032 0xc645c88d7284eb 0x5bc32743179a0e 0x30c0c58163100a) (w 0x18f4329818904ea 0x197c0be80190102 0x5be683831900c6 0x196c0b589fd0a51))) (q (q (w 0x18c32f817d0032 0x20320b7c16f1a0e 0x2abc12a81651916 0x18f40bd816b0dee) (w 0x197c0be80190102 0x341c18c824b067a 0x342c1738d2e8313 0x18f468388c902ca)) (q (w 0x60213ac2db0102 0x9d45578a9f02c6 0xcf4156818917fa 0xc6413d816f0496) (w 0x1894405416f9a0e 0x204449a81c30fea 0x9d417385eb0f5e 0x18f440486531352)))) (q (q (q (w 0x197c0be80190102 0x82c4648d0b05b6 0x64c40241819a0e 0x9542f586f7134a) (w 0x1ebc40688110baa 0x8e40c08b13062a 0x18f432d833b046a 0x197c0be80190102)) (q (w 0x232468582db03f6 0x60668383c50416 0x5ac3aa418980c6 0xc1c040863d0312) (w 0x2fe20c4cd070632 0xf140fd81891292 0x197c0be80190cb6 0x5be0b78d0700c6))) (q (q (w 0x341a0c4c0510c85 0x194c06a431b8632 0x2fe40bd8278863f 0x2c7c0d781b31816) (w 0x5f41828b11158e 0xf2e18f831b1a0e 0x295a29cc6530af9 0xb142bec6530bd6)) (q (w 0x189417087f501ca 0x5dc685865f1022 0x20431e831f0f5e 0x70c5a08bf88c87) (w 0x6432d86431016 0xc7c3d7865f02fa 0x20431e83cb03f6 0xb440b6431f9a0e))))))) (q (q (q (q (q (q (w 0x193c2c88b3e8797 0x2042321cc0b0c9a 0x190c3fac60f172e 0x20140088d7302f6) (w 0x64329861302fe 0xc6c0b7865f02fa 0x341c18f82db02ee 0x1fd2008c0810c7a)) (q (w 0x201418f82db02ee 0xc7e040863d02fe 0x193440685a11295 0x1bdc1fe831f1816) (w 0x194c0bf817b100a 0x64040863d0cb6 0x4418d865f02fa 0x194c5dc85228023))) (q (q (w 0xb9c1728d0e8637 0x1894250810c863f 0xd5c236880b10e2 0x5f400c865b07e6) (w 0x443d7816f0cbe 0x20431e880d1022 0x60413d8274821b 0x1644086861300ee)) (q (w 0x7dc0f78bcf0f2e 0x197c0be801902ca 0x342c18c801117fa 0x341c105831f1192) (w 0x6020b2c0810c7a 0x1644086861300ee 0x59415683150dae 0x18f44648d0b063e)))) (q (q (q (w 0x197c0be80190102 0x341c105801117fa 0x194435c8506821b 0xc641f788510b22) (w 0x64c05686131a1e 0x1bdc03b818704e2 0x18f432d8845046a 0x197c0be80190102)) (q (w 0x7ec0088bfd02de 0x4345fc824b0416 0x286c309410d9a0e 0x20342e883f507fe) (w 0x53c2cd85a10b4a 0x18f432d86531332 0x2c4418480110102 0x62c6838319021a))) (q (q (w 0x194c1258173100a 0xc1432f817d0032 0x341c18c810d1622 0x46040863d0dee) (w 0xc6a0b2c10d062d 0x201456388a309ba 0x440c9818d1426 0x434182816517f2)) (q (w 0x18f44048d070632 0x2a3438e40118102 0x202c3ad87fd102e 0x436008865c8103) (w 0x2a720b2c92f1031 0x161440c416f8426 0x2ec406417d8de6 0x20141e7881a8303))))) (q (q (q (q (w 0x7be38c87f70eae 0x15c213ac6411009 0x73c2c08b0d0b1e 0x1a7412c41cf95ee) (w 0x251c32e42598d06 0x2cc4460431782ce 0xdd457888d9041a 0x19218dc09506e6)) (q (w 0x201438b831b1452 0xfc3e2817f02ee 0xc6e4ed8357057e 0x91c0bd8267167d) (w 0x1f2c4de876d005a 0x296c26981450282 0x21044ed803f09b6 0x2c645f4431f812a))) (q (q (w 0x5fc0bb87c70e1e 0x5143b6837500ca 0xafc01f87cb1656 0x1244460446d86ae) (w 0x2d1c236814702ee 0x2544ed82bf063e 0x352433287c6863f 0x196401f817102fe)) (q (w 0x1e418f89c307ea 0x834629810e88db 0x288460444918056 0x2cbc07f80651476) (w 0x196406e802b0922 0x5dc0b88357012a 0x168a2c2c079057e 0x4fc5978613805a)))) (q (q (q (w 0x16140b688df0c87 0x270c1fa89db012a 0xc6e03c831f0636 0x25401f86131765) (w 0x158218fc17f13b6 0xc6c18f88c10922 0xafc4ed846d02ee 0x158218dc079012a)) (q (w 0x5a404a8c47000a 0x24545f9819e82d3 0x5a218fc095048e 0xb420b4c31f0672) (w 0x5a60b4831f8632 0x83c18288a316f1 0xce421b834d1152 0xf1c10788c504ce))) (q (q (w 0x4fc597861315fa 0x5a40b688df028e 0x2540bd817102fe 0x26dc0b88a5882d3) (w 0xfc1da83b90eda 0x414411806488db 0x29643e388c1081a 0xed40b8817f02ee)) (q (w 0x11b412480570eda 0x1f3c04a82bf0cb2 0xfc13286f104ce 0x50442b87c480af) (w 0x1492248c03f023a 0x124446080ff1632 0x1cbc20681770923 0x15c0bf81710f8e)))))) (q (q (q (q (q (w 0x99c3e783a30cb2 0x15e01f82650de2 0x25402b846d048d 0x1f3c2b385e488db) (w 0x12441fa840d07e2 0x5c40bb86f10e5e 0x11b40bf87c702f6 0xe8c0b48057048e)) (q (w 0x196401f80950636 0x283202bc2bf00f2 0x346429241698632 0x1f9c0bd86590de6) (w 0x1f0218dc17702fe 0xf2236c03f0632 0x30fc3078b39028e 0x17942f084350b22))) (q (q (w 0xb842368b871356 0x5ec32c87f31a32 0x1c4c0bf87e702e2 0xfc3e0826702ee) (w 0x15e03c80570636 0x1e9430782e1065d 0x33e438583191816 0x1e3c15f817f0f32)) (q (w 0x2f8218dc03f0662 0xcbe26e84e3114e 0x196418d87a11b22 0x5c4395817b0dda) (w 0xfc3c7817f0f32 0x1e9218dc331057e 0x1e6467c870b0952 0xc6c3c9446d82fe)))) (q (q (q (w 0x15e03c833100ae 0xc6e32c80d519f1 0x5c4396832f09e5 0x5fc3d8831b0e1a) (w 0xc743d5803f0f4e 0x13ca18dc07900ae 0x1e2197c7af09c6 0xc7418d805701e6)) (q (w 0x1e604688ba80af 0x14a445181631781 0x167c079c319078a 0x2c445c38b79165a) (w 0xc6e18c820f078a 0x30441248b1100f1 0xc643da831b041e 0x1e9c19a878d02ce))) (q (q (w 0xccc3d58333007e 0x15e32c80d500ae 0x1e61f983c707e1 0xc6e673866916bd) (w 0x35418ec19311d9 0x2b943948102878f 0x95469d85a11a52 0x351a081c01904de)) (q (w 0x97c120833d03f6 0x20dc54481030396 0x188c31388a51a2e 0x1d143b081210c52) (w 0x1f4c381818b02fe 0xb9c0d686530cd2 0x2934483410391da 0x2a441e7826f8872))))) (q (q (q (q (w 0x1ffc25086231066 0x23b40c8871f0c52 0x5fc5164491906a 0x241447681030922) (w 0x40e1e380d500ae 0x241a1e3c6231311 0x12dc5b3839113e6 0x186c0a98531092a)) (q (w 0x20dc41588ed0c9e 0x241c22086608723 0x38c1c884dd09e2 0xf1c5af817f0ec2) (w 0x345c41b81910e46 0x194c33487d319e6 0xe4647686230c52 0x38c5d1826f1521))) (q (q (w 0x1ffc41a817f145a 0x20cc47681910e3e 0x241431486230722 0x1c0a081c10301aa) (w 0x34da137c6f90cd6 0x189c2c443918c46 0x23d21e3c3f10726 0x10841f4819302fe)) (q (w 0x178c2d88009078e 0xb9420d85450abe 0x40a1e3c33b05ce 0x188c15744218722) (w 0x124649680d4855f 0x2dfc48f8b571b15 0x64c0bf8c371626 0x10841338c6b11ca)))) (q (q (q (w 0x31ac45c84910206 0x1246081842104ce 0xfc2279cc3718b5 0x31ac2794561810e) (w 0xb2a279c2670456 0x13cc48f8623132e 0x108424882670c4e 0x23b406a41038206)) (q (w 0x22ac11e85a28843 0x97c4468b5f078a 0x19a46c9882b17f2 0x364c16780d503a6) (w 0x74c06a86691056 0x2e845c741d38206 0x200a167c3190c46 0xc6a248c8371712))) (q (q (w 0xc740e882e7059e 0x19a434d42cf81aa 0xa5c0d144918922 0x1244307894d0a5a) (w 0x18a469d827b0526 0x7744578591120e 0x2e3c0c5817f132e 0x74448286270c46)) (q (w 0x35418c81d3063a 0xc1a149c1030842 0x2b640f38293196a 0x265c31481dd1a76) (w 0x62c0bf8623171e 0x74431382cf17f2 0x354482831d0632 0x7460e984210206)))))))) (q (q (q (q (q (q (q (w 0x58c23b84cf0a0d 0x1a6460585a50b2a 0x265c446830705ae 0x189c676852f1196) (w 0x744081892d0632 0xc0c0a741d381aa 0x32b40b7888d1206 0xb5c2d2852f1196)) (q (w 0x62c5a283190962 0x189c08181d302fe 0x744081823f03a2 0x53e11581d08207) (w 0x74467683c71399 0x53c17382e503a6 0x1492081c6230206 0x1154441414f8936))) (q (q (w 0x7460d98ba482df 0x1b020e9c9cb180d 0x13c40e9422b8296 0x8ae0a4822a83a7) (w 0x8fe1a5844d1635 0xa4e32d835d07c5 0x30fa112c5470449 0x1b8c00c42978936)) (q (w 0xc7627b8aac859f 0x36420ecc33103b1 0x16ec5a143c78cda 0x12462d9887687c7) (w 0x3612279c66b01a9 0x11b452145858c82 0x8fe1a9823e88db 0x2b52309c545138d)))) (q (q (q (w 0xcd411a46619196 0x1a7619a82388d37 0xb1a371c5bb1315 0xd241e646f38666) (w 0xf360d889108693 0x2112394c351107d 0x66427c472b866a 0x13e60b38c128333)) (q (w 0xad2352c3430d49 0x19541eb42b58016 0x1e3e2a48d7e87af 0x345219ac3350a11) (w 0x11b400c45098d1a 0x1e4e334887888db 0xd22371c3310dc5 0x106c2eb434986a2))) (q (q (w 0x175e12f8d8a86a3 0x2219ac66b0669 0x623d0c2ed05d6 0x194c4c247b580ee) (w 0x1fde18c8a048feb 0xc1c4a6860908b5 0x14443d8445b8632 0x15441b3483f8f72)) (q (w 0x215e22681d290a3 0x10d2438c52f17a1 0x188c30e891f0152 0x2f440fa8391110e) (w 0xc8418c83230672 0xf4c476866b19ae 0x2c9221ac0d50206 0x4d444c85950152))))) (q (q (q (q (w 0x2c4c5bf891f0b4a 0xf4c1338ba7114a 0xe4443bc6270206 0xc6415748799056) (w 0x58c26788a8855f 0x23cc2d28baf0b2a 0x22343118903132e 0xc6429782af16be)) (q (w 0x1084415862710f2 0x21dc17883908a5f 0x354297866b102a 0x133c2f648798842) (w 0x16941a489970b2a 0x1f1c14589030c46 0x10d408183d310f2 0x14bc06a866b0c4e))) (q (q (w 0xabc43843498842 0x108406a866b0632 0x21dc1c883490a5e 0x108406a866b102a) (w 0xd2627882af8a5e 0x18a4370442185ae 0x186c49286170b22 0x77221aca77129a)) (q (w 0x52421084350c46 0xd2415783190c0a 0x11bc314845c8843 0x10840c581670f2a) (w 0x64c08183d30692 0x163221ac623055e 0x1dc48b83df0b92 0x175c0dd845d8032)))) (q (q (q (w 0xf4c06080c705b2 0x196432a851d0206 0xb9c0c9816701aa 0x10d457d83a3000e) (w 0x1172237c2af0692 0x30c16c81bb0396 0xe8c23784d5017a 0x40c173843515f6)) (q (w 0x35432c86550a3a 0x16320e5c2af0692 0x294c65e42d9954a 0x2a5445e84359af6) (w 0x13543138303186e 0xb640e588b70caa 0x1c04c851d01aa 0x40c1e9800b02ce))) (q (q (w 0xd2457d83a30326 0x10d44e74303855e 0x1954181845708a2 0x147406a819305b2) (w 0xd2457d83a30206 0x16b43284303855e 0xc0c1728337001e 0x72e0e58349116e)) (q (w 0x19a43a281210fa5 0x1bfa181c16716d6 0x1fea19bc7030cd2 0x10e438f88351522) (w 0x2a241ae8d170cd2 0x1e5419b8a6b0c4e 0x147408182d90396 0x59c1a480d50caa)))))) (q (q (q (q (q (w 0x64c210818b0322 0x1c2eb41cb855e 0x31cc1338795123a 0x40c1e985a50722) (w 0xd2631384210692 0x59c0c581930396 0xd2451641cb855e 0x5fc0c581930396)) (q (w 0x6120e5c2af01aa 0x1d7c31487530942 0x1d6c3b081030c46 0x1c1c31381cb0eaa) (w 0x616157817f0322 0xd2627384e50d55 0x128407186271859 0xf4c31188010e42))) (q (q (w 0x188c40743918206 0x6140e581910722 0x38c6bc4391855e 0x1c7c41087810942) (w 0x1e0a071c669066e 0xf7c1d180e30b4a 0xabc0c981910206 0x3602071c655030a)) (q (w 0x169419c86510c46 0xfd416c8545110e 0x64c28e810307a6 0xe42071c0e3055e) (w 0x38c3fd43918c52 0x38e33481cb120e 0x10866ba88a50bd9 0xabc08183d301c6)))) (q (q (q (w 0x38e1c885e70396 0x20d420c83a31245 0x7ec0c987030206 0xc3418c87d305f2) (w 0x62c3a281230ca6 0x38c4088185055e 0xb9c5af43918396 0xa0405a42e585ca)) (q (w 0xd2450081a701be 0x10fc28984e502b2 0x5401a803300b6 0xcf412580a50146) (w 0x188c41b898905ca 0xb6420c8d690722 0x1f8428e8103106a 0x64439188290f12))) (q (q (w 0x1d1409181930e06 0x38c40882af0316 0x1082019c1850396 0x72c157810307a6) (w 0xce06a80330c46 0x247c5898c6716fd 0x1bec06a833704ce 0x18c03b806b0dda)) (q (w 0x40c0c981850066 0x232c5c04033855e 0x19a43a0405b8632 0x19a43e940a38e8a) (w 0x228c3a340a58f9e 0x178c67585de816b 0x35609285a714ea 0x346a06fc2550e55))))) (q (q (q (q (w 0x38437940e38412 0x1c00580988207 0x1944549833c824b 0x61606a85ec82b3) (w 0x1d8438385210eb9 0x1d5c3ad874b0397 0xabe019877c8503 0x1d5a172c1fb0d35)) (q (w 0x14943f342e798ee 0x1d7403b87ee8693 0x1fcc2dc88308723 0x10d631080108843) (w 0x136a21fcc930491 0x90a22ec4d71692 0x16244e381f30b22 0x167a121c5370726))) (q (q (w 0xfc2112c595044a 0x8ec2ee446f9982 0x33843f7423b8b26 0x1e9c31f87ba89cb) (w 0x13ec09c805e89cf 0x13dc099405f8022 0xcc03241398022 0x14be32d8b5a8a27)) (q (w 0x149229bc3fb0f9d 0x1904408458982fa 0x3c430458d8fa6 0x1d2a006c00d0012) (w 0x207a007c7611272 0x227c24385ad8b66 0x1cfa2e4c4ff09fa 0x196c3ad880b18c2)))) (q (q (q (w 0x16cc204875c8baf 0x140420446e18bae 0x128423744098cb6 0x11be31188351066) (w 0x227a1bcc6cb06f1 0x1b2e38f871b0d96 0x151444f839310fd 0xde61bc85458836)) (q (w 0x83c3e746ed88fa 0x11bc26386cd024e 0x1d741f283e906da 0x17243a0880d0812) (w 0x1374376883d1086 0xe8c32d84f10a02 0x10240bc875c86db 0x11f41b686cb06f2))) (q (q (w 0x18844cb436d8746 0x151448483798bda 0x13c427f85c106da 0x16cc0bf85d687cb) (w 0x10241b687fe8813 0xf9441e85c906d2 0x13c428084dd0746 0x12840c886ca86db)) (q (w 0x188c41a87b90dbe 0x333c26284411066 0x137440687ff0eba 0xd5c32d84f10a02) (w 0xdb4420809506d2 0xf962e4883d1086 0x1edc36f819119c9 0x131447f86231062))))))) (q (q (q (q (q (q (w 0x1cfc3fe875b0246 0x2541f285b31016 0x210c2e4884106d2 0x13c428084dd107a) (w 0xdb61b683570cb6 0x319425943e58a8a 0x13c41b683e50b4a 0xf962dc871286db)) (q (w 0x642f68ca30201 0x13c427f84fd183e 0x16ec64241018cc6 0x221c1d1817f0bae) (w 0x1374080841b13ba 0xdb433184f10a02 0x140426e86e08203 0x210c57e865b09e2))) (q (q (w 0x172420a83eb0746 0x406080883d06da 0x1cba028c0510779 0x227a1b6c12317a6) (w 0x1f12204c5010e7a 0x2a421b6c73706da 0xb84504446f8872 0x2d8416c865c8967)) (q (w 0xb6603589190a2e 0x145e4938a890cb9 0xcdc37888950ded 0xabc41e851705b2) (w 0x145e1398d8e85b3 0x151644d8a7b126d 0x170649b895913a5 0xf322e4c669106d)))) (q (q (q (w 0x1eba2ebc5a514f2 0x336451f462399ba 0x64c13c46cb800e 0x1b860bf89468d9b) (w 0x71c0ff824d1901 0x19fc347866f0d0e 0x11a415180d30cfa 0x2cc08b89ff058e)) (q (w 0x1754548835d06be 0x1cec398806b11e2 0x64c37388f90e4e 0x12840bf872501c2) (w 0x19be019872d05c2 0x34c1b386a70cf9 0x46423482a3006a 0x128454880b3022e))) (q (q (w 0xd9e436872c806b 0x18e434085ef0db1 0x11a4151855101a6 0x2a440598117058e) (w 0x1c9407088f906ce 0x1cb417084a102fe 0x320c01a40d38066 0xb8425080e10baa)) (q (w 0x64c37380d3006b 0xcc396817f0e4a 0x38425084830cde 0xcc396817f0e4a) (w 0xd8c0e2855a81a7 0x349c29841c58caa 0x2af406a42a389e2 0xb4e16987b081ab))))) (q (q (q (q (w 0x2bd21b1c4dd078d 0xe5c1aa4367863a 0x14ec2cf447388e6 0xa6411e80188c73) (w 0x18c0fd85910dc6 0x19f62dd88468cdf 0x81233fc1c30a3d 0x19cc33a86970002)) (q (w 0x169451385ec8ceb 0x1a1e6c4887e8d03 0x2aea347c49b1aa9 0x126c55d46a78952) (w 0x1b9e26e88f28db3 0x2d2376c77b0eb9 0x17cc3fc40b5916e 0x150429e8807104a))) (q (q (w 0x126c23f45f38022 0x1bfc034875c8df7 0x20c40a788168e4f 0x140c40d414f8ffa) (w 0x6f60de882e8e63 0x1f1a39bc02312ed 0x2a343b0427584ea 0x200c40e87231022)) (q (w 0x22943b4473b8cb6 0xee4027859a8e7b 0x30405e89a6809f 0x1e0e1ab86de8e8f) (w 0x10fa3fcc3571185 0x7ec17d47fb965a 0x178c20582148ffb 0x32941d885a70b52)))) (q (q (q (w 0x2c8c553440b8822 0xc601880668b53 0x1ec438c82951039 0x29cc35d844a80cf) (w 0x1aee17081028897 0xb5c5c782b31585 0x1694008831912fa 0x24740548c409007)) (q (w 0x99c4d08887179e 0xeec1da8803042a 0x26242d2898f0b2a 0x4429d8abd0c4a) (w 0xfd40358508842b 0x74c15187f10696 0x1d7c38086eb10ae 0x8540bf81931a4e))) (q (q (w 0x196c413853b157a 0xb8415b41d38022 0x13c4151872107ea 0x196c32988270322) (w 0x25ac01987bb0022 0x74c41989e108fa 0x103457742158c4a 0xed436987f0856f)) (q (w 0x196c32982b70746 0x148439042b78022 0x278415b8701031a 0x25544b681d31066) (w 0x14ec23e896b0c4a 0x33c23481168dd7 0x11a609f86c0819f 0x1eec10783310f45)))))) (q (q (q (q (q (w 0x200e01f87d10066 0x207e04780890d81 0xfc3e888030a51 0x203c27183c69007) (w 0x51c40d87430e02 0x251c370817102f6 0xfc3e880330f76 0x5ac4ad48039006)) (q (w 0x99c05b803f0fa2 0xcc3dd83310f46 0x1f42401c8031066 0x1f44294803f041e) (w 0x1eea401c803007e 0x1e8c19888218066 0x4fc29448039006 0x25aa420c0330536))) (q (q (w 0x12b42918a37186a 0x206c27188479036 0x1d0c407817f02ee 0x2104189817117b6) (w 0x215e401865c9083 0x2552430c9a70021 0x5b403186e31326 0x200c16d8bdd017e)) (q (w 0x9ec01987bb0f46 0x5dc390830103f6 0x1e8a05fc84105fa 0x5fc40d84ad02e6) (w 0xcf44f5828f02f6 0x2fe42082fd017e 0x200c3808bbf1169 0x1e8c05f88330b6e)))) (q (q (q (w 0x1c0fd8a3e85fb 0x51c15a8bdf05fa 0xbf60bd80330022 0x315c06380910d81) (w 0x51c15a82fd10c2 0xbf601988270022 0x5fc40d84ad0cb9 0x2fc41985b705fa)) (q (w 0x1caa05fc7a31006 0x16dc29482fd83f6 0x30c3af87a304aa 0x287a371c0bf0e02) (w 0x27ac01987bb1aa2 0x21c60e9865c9083 0x12b442080eb1002 0x1d7c01987bb1006))) (q (q (w 0x20da420c7f10b7a 0x21e62ea887785c2 0x22360c888838e42 0x1eec420888f9036) (w 0xa3c3af827b0066 0xcc44687ba9083 0x22963458954911b 0x229e14789eb1aa1)) (q (w 0x229c50f887d0379 0x2184446881b095a 0x200c37188331082 0x30c13d80330f76) (w 0x1e8c05f875f018e 0xcc43c87ba837b 0x38440182c48dc7 0x6f40c688829083))))) (q (q (q (q (w 0x1d7c13d80330f76 0x21043dd41bd817e 0x302c41948418066 0x12b4401865d0b6e) (w 0x21e62dd895490c3 0x2c7c50588610f45 0x1eec4478033037a 0xcc05f875f04f6)) (q (w 0x6340b9881a90c3 0x1e8c37187210322 0x6f405f875f04f6 0xab419e88610ca6) (w 0xcc0de8a0b0536 0x3340c68700817f 0x1e8c05f83c503f6 0x76425688a482e7))) (q (q (w 0x64412584dd1036 0x23240fd833d05ae 0x1e8c1e2831919da 0x6f605f80330f76) (w 0x200c400887910e1 0x5cc0de883290c3 0x5dc3af4173906e 0xa8433a417382e6)) (q (w 0xb24163824f04a6 0x20943c289170d3a 0x14420dec8030b6e 0x119c22542a1986a) (w 0x200454889350166 0x20dc17085d50c4a 0x12ec0de81c3105e 0x200c070865d0022)))) (q (q (q (w 0x1c8417880330f76 0x1fdc00840b38b6e 0x1d7c05f88031ab6 0x20cc3d181730166) (w 0x1d7c06f87008167 0xf140fd817f0326 0x2fc05984ad1036 0x2ce3d188330b6e)) (q (w 0x6f627187f7101d 0x51c62b817b177d 0x215c03188270022 0x206a225c5b7095a) (w 0x20cc225867582fe 0x18aa225c0b30f46 0x8ac4cf837706ea 0x12b4086803311aa))) (q (q (w 0x1c043f881931036 0x112c3af806900ee 0x20cc2db80b300c6 0x2ce05f87a31006) (w 0x112e13b85a51b19 0x33642508cdf11e9 0x197443c8307106e 0x200c0b380e10576)) (q (w 0x4439080330f76 0x2fc0b980b30896 0x11a418347f78f46 0x16ec4178a5116a6) (w 0x6f46a788030cba 0x1fdc3af817f1036 0x1d0c3d180bf0022 0x58c16b41bd8632))))))))) (q (q (q (q (q (q (q (q (w 0x2fc05981bd1516 0x1e8c40180111ac2 0x20040e98d5e837b 0xb5a3fbc803186a) (w 0x1fdc291887189ba 0x1e8c0b980b31036 0x20ba43cc1930fef 0x70c2f185e5182e)) (q (w 0x7ec395869d0496 0x1f5450283050ebe 0xcc3dd87a31222 0x13bc05986f5017e) (w 0x2cc16b84ed104e 0x2efc38085bd037a 0x13b63d187f110f2 0x13b2277c0bf11a9))) (q (q (w 0x6f411580b314aa 0xfd456e44ed89de 0x1fdc3f88c9b10c2 0x13bc11584ed1036) (w 0x2cc0b987a3037a 0x292447a8d8082e7 0x336413b852d113e 0x1e7c16b85a50316)) (q (w 0xc6446a817f0962 0x2cc0b984ad1036 0x1e7a059c827017e 0x8d4691824b061a) (w 0x1a407086f30402 0xb84380875f1082 0x1c840c9817f0316 0x209c41287df0322)))) (q (q (q (w 0x1f4401987bb1006 0x206c41b86550022 0x2fe05987a3095a 0x2fc0b9c5c91065) (w 0x105c6788660817f 0x16942ae85df15ee 0x16ec419882f113a 0x197405987a30b6e)) (q (w 0x2fc00881bd9006 0x189441744b18fe2 0x1e8c6af84b089db 0x2fe4018011017e) (w 0x340a258c4a90a21 0x149441983f50d0a 0xf4c41b84a90a22 0x26346ab44ef895a))) (q (q (w 0x12b428e81d3031a 0x128c10f84ec8bbf 0xfec2888111131a 0x20dc1fc85df1066) (w 0x14741e988250fbe 0x12b427787210cba 0x1e8c2de80b31006 0xfe66b18844843f)) (q (w 0xe9c25080cf1521 0x257c4b0804b106e 0x70411782c112aa 0x38409087850386) (w 0x934128827d0506 0x209440185bd07f2 0x1aec41b40cf8fbe 0xcc3dd86e3019e))))) (q (q (q (q (w 0x1c045df875f0e86 0x1c840c9817f0316 0xf4c10f881b0322 0x33e05987d10f46) (w 0x213c59b8569132d 0x106c52a89dd1832 0x21dc50f421f876a 0x95406682370402)) (q (w 0x1a441287df0b6e 0x27ca100c0e11006 0x20dc614822f9aa6 0x12b44cb853b0ad2) (w 0x12d4694424d9036 0x20cc10f824d04a3 0x1e8c41381670402 0x2cc3e880330f76))) (q (q (w 0x45405f80cf0fe2 0x23b401e42018142 0x33140bf84171036 0x24436081410942) (w 0x20044b7899f13e6 0x265c29d8569106e 0x2cc41383b504a2 0x45405f80cf0fe2)) (q (w 0xb062568856843f 0x806100821f0ebd 0x265c20e856913e5 0x8043808251049a) (w 0x2fc0598827022a 0x1fc208ac0cf0fe2 0x8ba0dec0cf037a 0x14ec2b4881b131a)))) (q (q (q (w 0x6f41288191132e 0x33c3f880b3104e 0x2ce08a8721017e 0x12b405fc1911035) (w 0x2ce08a87210166 0x33e1da8c9b1a55 0x221c4c7824b05c9 0x6f667d84da822b)) (q (w 0xf7c1d18d4b09a5 0x1f7c27484c28403 0x87e00884bb104a 0x2372117c97f0ba1) (w 0x18942b5810f133a 0x2724002803315e2 0x5dc05980890422 0x75c4f2865c800b))) (q (q (w 0x5ac00886c10b46 0x200c5628147027e 0x2ce2044c4ad0166 0x24ac1708c3f0c1e) (w 0x2bf44cf8c35106e 0x16d42d987f112aa 0x20cc40d87210166 0x12b41178846821f)) (q (w 0x12c441b422f9036 0x92c087822e849b 0x92446882451612 0xcc3dd80b302ee) (w 0x5ec3808833081a 0xc340b8817f1036 0x11541508800821f 0x16d444a880f037a)))))) (q (q (q (q (q (w 0x25440f816b0fe2 0x2243e8810f00c6 0x140bb830d0166 0x5fc40d840d095a) (w 0x160bd87011066 0x1fc441b84a915fd 0x22625680b3012a 0x211c12b84a70cf5)) (q (w 0x1f7c3c2822f15fe 0xc441878721104a 0x206c256840d0fa2 0x2cfc0998436821f) (w 0x1fc41da8c190ab2 0x12b444a880f021e 0x1410787d10112 0x5c43a1817f1036))) (q (q (w 0x5dc390817b0e02 0x2bf2002c0b31066 0xd5c307899f0e6a 0x20dc51d82e1187e) (w 0x1fc44aa80e5186a 0x22400285b50b66 0x5fc3dd87011036 0x1c84019817b02e2)) (q (w 0x20cc18680b302ee 0xfcc2c985dc800b 0xddc0eb84a51262 0x1492044c093099a) (w 0x20bc41b86551446 0xc9a087c8330b66 0xd5440084610936 0x214c1f8836b06e6)))) (q (q (q (w 0x10042e18701010e 0x43c1fa840d080e 0x1fc432a88270fbe 0x16cc41788370b6a) (w 0x3252087c0b31066 0x46416386d5002a 0x15e415584670c22 0x2c5c241863b0c6e)) (q (w 0x8b440184a105c2 0x1d7c3dd80eb0166 0x4ce0c88720802b 0x206c3138955002a) (w 0x16cc4178837021e 0x8be00288330caa 0x1c04043878307e1 0x288c39883f5081a))) (q (q (w 0x2cc41b81911036 0x1fc44fa80be84af 0x20cc6a6883704ae 0x2fe4c880050ebe) (w 0x255212bc66910ad 0x1c843348033002a 0x20cc2a58837017e 0x3cc5634005800a)) (q (w 0x56019820f17ce 0x28fa05fc521106d 0x2cc106800b0066 0xa861348832841b) (w 0xa601480230b45 0x1b0459380bd145d 0x834155c0b30052 0x134260899c841b))))) (q (q (q (q (w 0x83605982ab041a 0x203a155c56b16d9 0x209c08e812718ae 0x10c02e820286d7) (w 0x57c17c84c70436 0x57e63481f480bb 0x1c469386eb1035 0xd8440086770926)) (q (w 0x267c36287f106ba 0x12442ab83570a6a 0x16cc41387df0f0a 0x3143af8011105e) (w 0x440588141017a 0x73433487590d82 0x91c41b89e10376 0x26743e88b710672))) (q (q (w 0x16cc05989971756 0x2f3a0e6c82f1066 0x2dc40e68c410672 0x2cc4cb8bab0642) (w 0x221c14c832a839b 0x263c0b5823d16f6 0x359a101c99d0b4a 0x31fc28389870486)) (q (w 0x133c1de83c908ee 0x80c0e686511816 0x16942ca899d104e 0x34820e6c9970166) (w 0x5862d281cd02c2 0x23820e6c2670165 0xc34101c887104e 0x86e05982f904ce)))) (q (q (q (w 0x2dc42c0816109a9 0x1a344798bcf19da 0x221c470815f08e2 0x586413889906aa) (w 0x18c4cb8cfb0b29 0x196c0598c410b02 0x2eac1118c028487 0x23cc121891d16e2)) (q (w 0x2384486868d0fe2 0x2f3c443889907ea 0x442d280b3104e 0x2cc10d82670447) (w 0xcae04383888487 0x20cc20684ad1359 0x22f42d08b6f0486 0x2cc12f825b16e2))) (q (q (w 0x20bc511852686c3 0x20cc41b83610b66 0xd860598b6f0486 0x20bc4f085b30ba5) (w 0x206c1b1836086e7 0x2cc5b782431066 0x11cc30d8cbe86c3 0x4409c886713ee)) (q (w 0xc84178882705f2 0x219c19d815886c7 0x1fc445085b50eb2 0x1441b866906c6) (w 0x994121883305e2 0x97c12d8b710642 0x20ca002c3610166 0x20cc45085c906e6))))))) (q (q (q (q (q (q (w 0x2cc132824b0486 0xfd40674159800a 0x2214008886706e6 0x5cc3ac80b3132e) (w 0x1441785b302b2 0x20cc178824b06c2 0xae40ee40058486 0x64c44a880f13ee)) (q (w 0x33e0028243067a 0xed431584150275 0x2dc40088867004e 0x33c19083230eb2) (w 0x16cc4cb82f10066 0x9e1218833105e 0x246c19e86491a55 0x22141da8d5d0b2a))) (q (q (w 0x143ac80111756 0x20cc41785b3132e 0x20ba067c0b30486 0x1c8405fc7bb017e) (w 0x90c4198033019e 0x20cc2e480271036 0x124441740278486 0xfc40dd83570ade)) (q (w 0x1fc43808087160a 0xfd405983fb081a 0x91c2b383f0819f 0x27cc09785e482b3) (w 0x209c0e9891b121a 0x4be00883b50166 0x11e20b4c1690165 0x5ba0b9c4ad0a3a)))) (q (q (q (w 0x4ec39086c1071e 0x189429d80bf1122 0x246c41383f502e6 0x4e40598011076a) (w 0x10343758172817f 0xcac1c4870100c6 0x4bc4198169017e 0x2fea05fc0330166)) (q (w 0x20cc0b483fb131a 0x4be05f87f10a3a 0xada09dc2230581 0x5dc380875f00d6) (w 0x14ec2ba8721031a 0x11f441b8955049a 0x1fc409d8833025e 0xa8205fc2c1017e))) (q (q (w 0xf4c0598d0307f6 0xc4c12f8b70825f 0x4ee05f82270166 0x2fa0b4c1cd1065) (w 0x83c09d8b1116ee 0xefc10f416f8166 0x340c1ef87491732 0x10fc03187010fe2)) (q (w 0xb240dd85a300fe 0x5bc14587bb01d6 0x2c4417884ad1006 0x1d7c182827b0456) (w 0x4f43a1820f17b6 0x44059813b158a 0xe1410f407f8582 0x1d245358a6509d6))))) (q (q (q (q (w 0x2f6c3af82f1095a 0x2b1409e8743041e 0xb0400880b30276 0x2ca0b7c0bf025e) (w 0x24c1f9417396de 0x5ca10fc3b506ea 0x200410f87f102de 0x4ec562822b00fe)) (q (w 0x2fc16080110166 0x2dbc03586ea80ff 0x4ee16080bf0166 0x126c05f812f0a05) (w 0x5dc390416f906e 0x2fc0e68833049a 0x5bc09d880082e7 0x2dba09dc1730ebe))) (q (q (w 0x169451188330a4e 0x7ec2cf859b132e 0x2fc0598121000a 0x20dc02f87430fa2) (w 0x1fc400883b500fe 0x30420b7c2c10276 0x1436081fb005a 0x315c1b581450282)) (q (w 0x5bc3af809513b6 0x1d0c09d87f1076a 0x2fc03f87d100be 0x2cc41382c10022) (w 0x276c2b6859e80ff 0xed427a880e817f 0x25412480bf0746 0x99c41940bf8166)))) (q (q (q (w 0x2fc3f8813b8b6a 0x1d0a05fc07f0166 0x7ec05f816f82e2 0x16d40b44005800a) (w 0x312460540bf8fe2 0x9745b887d50166 0x11a20b4c0b304c6 0x1fc441788c1094a)) (q (w 0x5a441985b50b66 0x83446f807f041e 0xdac0b741698166 0x14059809502df) (w 0x14920b9c1690fa2 0x30d40b987f1025e 0x147407680ff1002 0x230405f40ed895a))) (q (q (w 0x47403f80b301da 0x2fe0b487d1000a 0x3b6059813b00fd 0x207c076816f0fe1) (w 0x5a43e88005017e 0x8bc17c40058166 0x5c43a1836b0436 0x7ec32d820f0fa2)) (q (w 0x2cc03f8095118a 0x5642f240bf800a 0x4be2b28bce81db 0xf41d985911341) (w 0x49c40786251862 0x91c0fd80830486 0x12b428e80b30482 0x1d0c2dc882f000a)))))) (q (q (q (q (q (w 0x1fc42da883302e2 0x14097807f017e 0x16e441785b51066 0x20e05f807f0fe2) (w 0x86c0fd812f0481 0x196c0598083023a 0x20bc2da8833000a 0x1fc05f87f10b72)) (q (w 0x83c586810a8107 0x20bc04187d1141a 0x209c05f87f10b72 0x16002807f0166) (w 0x12041c2ab0481 0xd1c344400582ee 0xf6406783c308ca 0x1204292868b0706))) (q (q (w 0x8b441287df0906 0x255403f84ad0166 0x20dc3dd80eb017f 0x1d7c313878712aa) (w 0x9a067c54b000a 0x315c0fd880f025a 0x1d7c0598827048a 0x20bc2dc87f1000a)) (q (w 0x258a013c07f019e 0x256c5f380251616 0x32e42f2402591b6 0x9a085c66f07ce) (w 0x2cc01287d10596 0x20cc2dc87f1132e 0x1fc067882f0b66 0x33e2798836804f)))) (q (q (q (w 0x42c2cf4027804e 0x1f4410d81fb048a 0x200c06787bb004a 0x9c08e865b0166) (w 0x1fc42d98833132e 0x9603f882f0b72 0x152c3c380bf106d 0x200431387bb01d6)) (q (w 0x143af80250c4a 0x1603f810f039a 0x9624189510a49 0x91a013c54b12a9) (w 0xfcc1f882490476 0x75437983570376 0x1c84072817f0ebe 0x189c3dd80270322))) (q (q (w 0x1fe05980051036 0x10e40a880cb0191 0x2a440ab811704f6 0x75436080351412) (w 0x234380875f013e 0xb8403f8087012a 0x64439084a101ca 0x1eec013847d0a96)) (q (w 0x2cc002881b0c4e 0x2cc04483d30976 0x200c3208d65106e 0x20cc41b86690fa2) (w 0x2fe002867480ff 0x1c0420c80e914fd 0x206c40184a10326 0x4cc2da8669000a))))) (q (q (q (q (w 0x1d7c002881b09e2 0x2fe41b87f1017e 0x303c36084590969 0x203c05f8089076a) (w 0x206c059882700fe 0x9e4198027000a 0x1fe36083191621 0x83c5f3856915d6)) (q (w 0xee403f40bf8166 0x9c1078089017e 0xc64013407f8166 0x228c4fb83bc8113) (w 0xc1456380550566 0x2cc1078089158a 0x9c002881b0c4e 0x1404365405580fe))) (q (q (w 0x228c40f86c113ee 0x2b1c588804d0566 0x2cc1078ac5060a 0x168c18c80051036) (w 0x189c02a8be70ad6 0x20a013c0270166 0x32c45b8405584ba 0x1fe01380b304ce)) (q (w 0xc8403f820900a9 0x9a02ac0270166 0x2cc13380550406 0xb6c5544027804e) (w 0x1fe35e846280ab 0x5fc3af8d6f12d5 0x1fc41fa8027105e 0x19a42148701082a)))) (q (q (q (w 0x1440d84271066 0xc5c10a8d308107 0x1440d817f0ebe 0xc6400a4089804e) (w 0x20c04440bf82fe 0x206c21384150852 0x2fc0594083800a 0x1440d8027132e)) (q (w 0x203c151862a8113 0xafc0138827112a 0x17243e880051036 0x22604188330112) (w 0xe4c60383f11b01 0x263c43f8a63047a 0x224067c34b110e 0x265c002881b104e))) (q (q (w 0x20e04180b3004e 0x2f3c6ba816106a1 0x1440d8773110e 0x2cc1338027132e) (w 0x10c2044c2571066 0x64c3cd89290fd6 0x18ac69381d30a62 0x444de8027132e)) (q (w 0x224002881b104e 0x20e41b8083057e 0x2eac479813516e1 0x20cc3f8841b0202) (w 0x2cc04185b30b72 0x265c41780051036 0x1e3a002c821004e 0x188400240278836)))))))) (q (q (q (q (q (w 0x188438d879a8107 0x3082044c4ab095e 0x1c12059c47d0dc2 0x5fc383410b8316) (w 0x227c4ef88fa821f 0x224603862109e2 0x1a6c38341178e36 0x5fc0fd824b0e16)) (q (w 0x165c44c80cf00c6 0x45c1b483f10b4a 0x277c603889f0202 0x18844cb80890e36) (w 0x26541a78378819f 0x45e04480cf09fa 0x1ac08b844d0a11 0xfd41a5871b0e0e))) (q (q (w 0x1c744ca87130b72 0x13f4298842d0dca 0x18940bf8089019e 0x33e4d1865c8113) (w 0x1c2c03482550cfd 0x1c340598319002a 0x188429d81670066 0x22438f86250e3a)) (q (w 0x43e0c986e5021e 0x1c742d98621019d 0x19a408780b30c4a 0x22639180890e3e) (w 0x169453189e9096d 0x33e30f80048167 0x43e26f84e1118d 0x1c7208bc66b0e45)))) (q (q (q (w 0x19a4391412f87ca 0x1ac3d541338e3e 0x1ac3f941358dde 0x190c1f8413b8e06) (w 0xef40b58b391256 0x2fc5f38015099e 0xc645628163133a 0x83c3fd40bf929a)) (q (w 0x13459689d882b3 0xc641078305158a 0x3564657881882c3 0x46c47684950692) (w 0x1b2c278819502fa 0x75c2d1816b003a 0x5640b081a30052 0x2c4415880bf132e))) (q (q (w 0x2b141078163060a 0xcc4be894d0b42 0x99412587150632 0x99c12f805b0676) (w 0x1d8455d8756803b 0x16c624801c82b3 0x83c6b9401d84be 0x1c5400e833d0066)) (q (w 0x81c0e8401d8632 0x760198715003a 0x1d5440680df0ded 0xcc1108c5881bf) (w 0x2b6462c41618632 0x6b418c803314ee 0x58c5e0859c82d3 0x279c182819302d2))))) (q (q (q (w 0x2e3400e831902c2 0x58c4998b4482c7 0x58e0bf80330322 0xa5c3de8a090ec1) (w 0x82c182416985a6 0xc64032816904f6 0xcc16d817702c6 0x9ec34582d282d3)) (q (w 0x2b5c22d84dd11da 0x1940b4860f129a 0xcc0b18b8d0632 0x2ffa0b1c2db02ee) (w 0x1ef43b08aa90c3e 0x2e3403282db02c6 0x740198cf90032 0x142c40e416382ee))) (q (q (w 0xb320b4c8ed0e06 0x234c0b7cbf90452 0x58e5c6831902c6 0x58c0b0816f0609) (w 0x58c1778319171a 0x58601981b3035a 0xcc45da8b030e19 0x58e5f28a3517aa)) (q (w 0x35cc0b7ccf517f1 0x5ce18c8033158e 0x73634d8943143d 0x1b943818adb0529) (w 0xb8438e41d180d2 0x245c0e68bff0386 0x1cd83a2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14499438098204019736582),(2,1982578),(4,1026919682631073927),(6,68916815336218498604269691),(7,1013409982320156702),(8,16242131067),(10,8929242048557852516510),(11,8295777898883607280199393268129810),(12,11677450286),(14,1532079),(18,62567150616888077827366934),(19,9039990090636570853583),(20,102816082485383),(24,2951834862554047455239),(25,183),(26,20106642457451568556877350998296961041),(30,8080583716080498516056),(31,516155),(32,2564878375396853967686837950728964239877324935),(39,129756332417163),(40,995415378242396303),(42,833213763510648863),(43,639039),(45,102816418201768),(46,20272593142732166432758782630815809553),(47,133053390495867),(50,14362787926),(51,67706561197861989817761830),(60,113813212414094),(61,7637771781922016583734),(63,123314639863712781514752018),(64,38219848678374089809790344495918530622),(65,1761394),(68,123709487775768),(69,114363102126219),(78,927837191354318991),(79,963870386419859607),(81,131951865372700),(82,131953878638650),(89,132505715523736),(90,120958292951208),(91,16174530623),(93,4243188036150737166358),(95,73753404301612223013707920),(102,508932599234945041),(103,1892466),(104,3136320307244359163916),(105,8301737461237460205593),(106,8892357588501684396212),(111,594277111143971235359340486698),(113,8486322025807343886504),(116,120960976576587),(118,72845455409661261185933454),(119,1085497267669557417),(121,914333540841504926),(122,133606502260949),(124,1094506661450473502),(126,123709756686538),(128,126458938499183),(129,252231818252902425),(133,123705258901528),(134,1089990965181923390),(135,117269494288334069109948482),(136,62128917282895),(137,7896026205551691227270),(138,72846119496911923280338958),(139,83571541549080),(146,927828394523099279),(148,123615100291544634567647238),(151,1035941174194331672),(152,576514084456497177),(153,131951596937240),(154,7600878292668978028559),(156,16242024571),(157,927820696128839695),(167,8486511197879259676752),(168,981886983952629915),(169,1026944424327389391),(172,1008893183855820830),(174,20273161109629445595854597023460556834),(175,9003096600839481434288),(176,14362828973),(177,594278925418279503923350331439),(178,8855446079355061403737),(180,8855446040870006784087),(183,8855279429678120943760),(185,8929305098402007433360),(186,1013430877136036055),(190,1080987069696835665),(192,594277109557407122685283721238),(194,8892357588502489710772),(196,119860794843279),(204,30225064158939170161885194),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,14905419600110310195234),(212,92918531571846),(213,99515601338502),(220,23757373539),(222,66196436950026726450782222),(226,4759723895660592160775),(227,10847144907794660253702),(228,131956831354991),(229,72541379032608817419837470),(230,172123607541693192640939385401877392644646424327479318),(231,8892371083905390207145),(236,463901001410535466),(237,1035927981531660455),(238,73148867537270770954043536),(239,1035927981128999046),(247,599230686903766745614201389144),(248,463901001410535438),(250,16376537308),(252,8486466158589753508040),(254,7600743172038122463310),(256,542281210535388260597827756046),(258,1342104577746755594),(270,1089987120515678387),(271,986406529787093127),(274,124258371403944),(281,12214870070),(287,120410953392282),(296,8412733231537757569198),(300,277328793864097632646026559522),(311,123154967044112),(314,1008926175781675104),(320,72544035688058039569678366),(324,11289920815357093109778),(326,981886983012835344),(329,4462672367718843864114434370953230),(330,4464503913093844484121),(332,8892393617298770231439),(333,1089971177462849682),(334,963872585039945786),(343,12483543103),(346,8929066404871970963595),(349,8892272009660182266008),(359,123707273363502),(360,103366643605651),(362,6936818045460759527558),(363,16175038651),(364,326709291971055122369315768459917343186975),(370,6309281895559110844430),(371,8265069173412978876431),(372,1008923976758140986),(378,549472143847866410),(379,549472143847866394),(380,549472143847800858),(381,549471593488007194),(382,6309281895559110844433),(385,8855274910681839951899),(389,132506587627693),(394,16174751925),(397,1080962878159519873),(398,133057081991373),(399,12550594707),(403,2596448045215144054438988616368194),(404,132505916514461),(406,936862533691826311),(407,8043600124599483998233),(410,36574249289928777163726879),(411,131951060066320),(416,30226244894692669982834698),(434,1022377595532795942),(435,1090003616277422297),(438,8043618172539943247899),(440,8560329705973458714759),(451,837748703783444496),(456,8855364983772758269967),(459,120411087560905),(460,131957033410728),(464,8560316194626163228808),(466,2028466291749516073564784185065478),(468,102816485359786),(469,995362593965752346),(470,1486237360156401674),(471,22107899817523496104644464515850211810798868856976),(478,995415378242396298),(482,12550815914),(483,62128917282833),(485,6936818032266620067982),(486,1085491219483164841),(487,4243161012903637934105),(488,16376094829),(491,36876333112330300846366746),(493,576527830096863294),(494,18278913405857555884884976448859324482),(495,495439944778072078),(496,495439944778039310),(497,468430990793433135),(513,117269494288329120636485649),(514,122407908650548009959440401),(516,123709890822172),(517,1085481323408605322),(519,8486515704233438339277),(521,1026937277300465809),(524,508950193568473105),(528,126457662603375),(529,1026944424327389329),(530,1085492868750647441),(537,1080987069898670224),(538,14631493755),(547,120960977199243),(548,963870386419859479),(549,16174932113),(551,594280740061540672208352116872),(553,8080642294215360282803),(557,134156727574706),(558,8929210537655118545042),(559,133055739748507),(566,100067235799086),(567,950326047667380249),(569,1026941126128033996),(570,65289410679054060817121415),(573,129757473366203),(575,48384350765126),(576,48384350765078),(577,48384350666774),(578,47834259308566),(579,1080980472493310064),(584,544997684231585830),(591,8929215044004330766538),(601,4464503909245218185241),(602,1026944974552948875),(604,4464391319254533873686),(610,549489738181656602),(611,549489738181591066),(612,549489187821797402),(620,14698373277),(626,8855473096552094556231),(627,1089973376619864118),(634,436899196600541213),(636,34155733482338971839356953),(642,125359158263965),(644,564566854351290597663310471182),(645,8855013669465376874513),(646,4243142982560129671193),(647,436896997308620825),(648,62128917250127),(649,1753174),(650,38219483505841431106098332397589618713),(651,132506654998697),(652,932332544376094855),(653,968387730009702535),(655,4169243410226689130510),(656,4464621029226963197977),(657,70375254491224),(658,70375254458448),(659,62128917250065),(660,12550750362),(663,4538407992325849735185),(666,23757471843),(667,8855274878243026100282),(668,8892177387886035533880),(669,1859799),(671,1080987070233444441),(674,6493771860342193995798),(682,8929237562002467578061),(684,120410416423054),(687,1085495068646301872),(688,936862535235526801),(689,1103508366905753781),(699,1035945575999725773),(701,13282160193960348811304),(702,37178933583177474428526617),(705,1876170),(706,409872651033993247),(707,131957033582769),(708,72543814246043469027745880),(709,131957033337000),(710,119859250684024),(716,576527829425578046),(721,102816082608270),(724,102266796621887),(726,126459206049903),(727,517946396431925270),(735,14352071353534037737518),(736,66495163239816956612108314),(746,252231819058208793),(747,1094507215703343273),(748,544988887132004369),(749,8892366596800853442760),(756,981871590654828571),(758,1085491769641648332),(761,133055538446437),(769,124806650757288),(770,123709756498074),(772,16309313723),(773,102816082632846),(777,1085497268005109960),(780,1089984372004577358),(782,134706416484532),(785,8043618185727237677083),(790,72543814029850894093901854),(796,14430060714),(811,64987400666153976666898570),(814,70376932360254),(816,129756399468732),(818,70375254491216),(819,414381198463688733),(824,8486466158039661658246),(825,14315123789751604543522),(828,15089733908562725388294),(830,463924642386993199),(832,1085491769843073230),(833,14499591230488700059682),(835,1085495068847571132),(837,576527279267217495),(838,125359158419656),(839,114907086069847),(841,14905428604010761609222),(842,3350823),(843,3186987),(844,132506319446221),(845,4058499894839557218318),(846,4058495388490882342926),(847,3186995),(848,963869287847886934),(849,711649014735487006),(850,2332724718724998253256490438705158),(851,66526963695641),(852,14647165200672710262850),(853,14942313105852063088706),(854,15052993570294320398402),(855,8560262142083443318919),(857,120410818969754),(860,129756667797685),(863,1035908187906162790),(865,1080944184179867760),(870,8855450562615200546984),(871,102262836756595),(872,80273610948728),(873,508960089509019662),(875,15839207605),(876,66526963753040),(877,132503567720617),(878,414381198463688735),(879,396364600662482975),(880,15100010551),(883,16174719069),(886,4868337914830741531818891065819166),(889,252231818252902422),(893,544988887064920134),(900,8043483056850581823504),(915,8855148803294063091727),(916,132506252320937),(917,4058499894839557218321),(923,114363102060679),(925,4543799557758463805891513731186750),(926,121509592408247),(931,120410416013459),(932,576514084792033297),(940,70376932360251),(945,125359158403281),(946,8265105214309727010905),(948,124259646652605),(950,837749804301860922),(952,986406529451647123),(953,132506319282351),(954,4501523521823851372599),(956,132505983885488),(957,68311761869355209122775088),(958,102266796490815),(959,8855419053355559501905),(965,770182610516664346),(969,544997684231733304),(970,66499000698567076326113426),(971,133056746193081),(974,684626312023171088),(975,1085492869622890672),(976,1026922431410020487),(982,16443400377),(986,783669770032766991),(993,1085492866602901675),(1009,544983388365709337),(1018,4538444041465041969177),(1020,896264160105914399),(1022,770182610449481754),(1041,67706708771832171680366650),(1052,5608458783280471924752),(1053,508960089509019718),(1054,131956832059503),(1055,8855446061758580121654),(1057,131956831797359),(1060,1035951067181686880),(1061,1035951069798907993),(1062,1080987066072694873),(1063,6420237140058287759494),(1064,98531328466168114862940166),(1066,8264979067335235330075),(1068,576514084523606047),(1069,8486484160886587252763),(1070,8855473062466563088465),(1071,8855148803293056737310),(1073,120960977617103),(1074,9039999100584269144266),(1075,1089994819714367611),(1076,8855419025868775497821),(1077,495447091603677254),(1078,4464391319254533922841),(1079,1026941125658230984),(1080,16174768221),(1081,70376865177688),(1082,133606502006965),(1085,129754184671371),(1087,16175136976),(1088,16175087818),(1090,124258706907275),(1091,16174940336),(1092,576514084792041503),(1093,1085494517279613073),(1096,124259512213643),(1097,1008886590141939808),(1098,70376126898235),(1099,8412728729038447321295),(1100,16174882992),(1101,517946396499173398),(1102,1090003616142934190),(1103,125359426871496),(1105,14765433011),(1108,1008927827197239452),(1110,990912328974688403),(1111,68312352435422231428055196),(1112,68916852360327530240622734),(1113,1035929631336022183),(1115,1876188),(1118,15839494325),(1119,1008923976489705526),(1120,932341340804694166),(1121,391858252256043039),(1124,102816753746073),(1125,1876156),(1126,1080977170870689822),(1127,594278926783496221605412077710),(1130,12550815898),(1131,986391133402873998),(1132,842260551895662682),(1133,102816149790886),(1137,8486430085806564032559),(1139,132506453508272),(1141,123155906568222),(1142,16107962497),(1143,123157517180982),(1144,396364600662286361),(1145,16175038645),(1147,8855364983771751915550),(1149,8929309619046347030729),(1150,1035941174596984862),(1152,414381199000559647),(1154,131955220815950),(1155,131956026122330),(1157,927821796849270862),(1158,1085492869220409551),(1159,986406529451376791),(1161,126458870636646),(1164,4169428079254035374094),(1166,1085497268004847784),(1168,8486340030308973068315),(1171,1035947773545898086),(1172,15168397517),(1174,123159127793742),(1178,4722911482202070384665),(1179,517946946456313882),(1181,134704738697353),(1182,1098981122006327384),(1183,8486484158686758821927),(1186,968387732895285383),(1190,16376365243),(1191,8929215041255350165650),(1193,131949046661206),(1195,102816753819802),(1197,102816149790862),(1199,2028404386284037923462673126735878),(1202,1008893734148317239),(1204,8053899350),(1208,56826413369817163788238870),(1209,837753101829955608),(1212,4464391319253728567318),(1213,23576857725373137717116934),(1214,16376496315),(1217,3800308533151081553942),(1219,1085492868750647503),(1220,1982637),(1223,16175087786),(1226,1085491220020134095),(1227,16242229475),(1230,15167873163),(1231,120410416398478),(1232,72846488503903778604712080),(1235,120410617798810),(1239,986399381686542483),(1240,1008905284121591937),(1241,932356186828955783),(1242,123709756686490),(1244,1094495120404332698),(1245,1040449725315760270),(1246,1026944424931451080),(1247,1085490667579646081),(1248,14361845782),(1249,936862535503962271),(1250,1085485721589465289),(1255,133056746455252),(1256,1040445326933483655),(1257,4280162589091381600311),(1258,833200019615399958),(1259,4464621029226963132433),(1263,1085492869623087313),(1270,132506722099345),(1271,544965794837291033),(1272,14698520730),(1273,120410483581126),(1275,134155519877308),(1276,6715398548333900587023),(1277,553991138517336086),(1279,4464508405146586365969),(1281,120410415538259),(1282,986391685037965471),(1283,132506990739625),(1284,391843957598208031),(1285,1089975025887764626),(1287,134702725243050),(1288,118209916428351),(1290,4464621029226963206169),(1292,564565645462391544464620978314),(1294,576527827814703135),(1295,252231819058208790),(1298,15168299213),(1300,436896997308817433),(1301,4058720588815631785998),(1302,131951999590430),(1304,932341891634348167),(1305,1017924576259162246),(1306,1080963977804906559),(1308,927843786075037774),(1311,8929066404872709161106),(1312,16174678097),(1313,100067236364351),(1314,120410415939655),(1315,544997684231815238),(1316,132506990485703),(1317,986402128519151755),(1318,123709756686543),(1322,1085491219952951431),(1326,289712427268365160154757873716),(1327,8486430115490425069607),(1328,819754099772031030),(1329,16175014089),(1331,4464634545523806445655),(1332,129757473317052),(1334,37178786009211140923908118),(1335,123159933100122),(1336,102265252479034),(1339,15839494331),(1340,133606502310101),(1342,1022384193340588082),(1344,414381199000559645),(1345,26106183779),(1346,4722875449008145956943),(1347,9003105612985934430379),(1348,131956831428710),(1350,316945899096174978375140761625),(1351,100063209373750),(1352,544983389170819097),(1354,8412526041763293757582),(1356,129757070311563),(1357,1080990369439408224),(1360,927841586246377526),(1361,134155184070837),(1365,120960977428619),(1366,133057081999565),(1368,1040428282691068039),(1369,1089994267609227360),(1370,133056746455257),(1373,66526963761232),(1374,132506319544525),(1375,8154447280511064170674),(1376,16443408563),(1379,8929070911221921120426),(1380,134706483789994),(1381,8892357563210836279438),(1383,1080966173405634672),(1384,1085495068847775956),(1385,1080990366889271354),(1389,8486322008206566809616),(1391,1040445877025063113),(1401,1085463728806281351),(1402,132506453745868),(1405,120960977551507),(1407,576514084523597841),(1409,819708464468508697),(1415,4058499894839288782865),(1416,103366643761299),(1418,16443400372),(1419,396364601467789343),(1421,1026941125658214554),(1422,1085481323207401670),(1423,1103514961828012178),(1424,117659959222417),(1426,8265082710607321956496),(1428,6309142291667310993422),(1431,788210208669253766),(1435,124259512475818),(1436,9003020034147788226716),(1437,8855274904080005603375),(1438,1049399193229869094),(1445,8486511180284925698087),(1446,8966144560948097646746),(1447,87421510402063),(1448,833265998702641309),(1454,927828394320977935),(1456,1080983769819603056),(1458,8929061900173704495227),(1459,517963990832963606),(1460,7600896314770914394139),(1465,56522004942434021105074193),(1469,837756402579759239),(1470,981886985562701887),(1471,8412526042313250930856),(1474,36876480686282890522845210),(1477,810742502202261534),(1479,133056746193076),(1481,8080646800015084404883),(1484,436896997912944662),(1485,8265105217604838694970),(1486,102816753819818),(1487,101716571013289),(1491,132506587619501),(1492,15168135341),(1493,15168037037),(1494,968370137823658119),(1499,1089973375009251358),(1504,66800641758581733673123996),(1505,963853886832238615),(1507,1035930177131929702),(1508,8264979100320718872634),(1511,16175136944),(1512,1008905284121591904),(1514,819750799357239312),(1515,102265252167696),(1516,7600743184685123510364),(1517,986391685037899935),(1518,73146948904731627220058258),(1521,132506319282315),(1522,1008906383766847551),(1523,124258371461295),(1525,963870386016215063),(1526,1035926881885814886),(1528,792729753027223687),(1530,4464630029828476887065),(1532,12550865072),(1535,1035927977906790439),(1536,16174882989),(1539,8892357587952868196564),(1541,16376537276),(1542,927820696128970767),(1543,123709756620947),(1546,131957033476281),(1548,120410483581070),(1549,1035945575932084363),(1550,837753099548024890),(1551,126457662529583),(1553,96768768655499),(1555,819738701038542902),(1556,1008923974476701785),(1557,123155503587415),(1560,123159664853081),(1561,436899197137412125),(1564,1094476967924981783),(1565,123709823844433),(1566,127004197142558),(1567,544999333096521784),(1568,128104850071694),(1569,968361341395034254),(1570,3800466176732373311510),(1574,8855364996965891448886),(1575,7600878300365559554063),(1576,576514084724998173),(1578,67707889642668919767105558),(1579,1026941125456511118),(1582,4464630033127280664598),(1585,1085491767695327406),(1588,8892357585753777610928),(1589,16175112368),(1590,1035941176476033082),(1591,73148277209932459902959638),(1592,896269658066968598),(1594,36573806464468972835561497),(1596,355810761995763743),(1597,463901001544753174),(1598,4169428079254035488785),(1599,1103514415427911887),(1603,132506519584814),(1606,7416487435122425118868),(1608,8892357580805170086086),(1612,120960977592467),(1613,120410483581063),(1615,1085497267669303441),(1616,121504625598552),(1619,116004383023174),(1620,1115146161251131626764374315927113725758259206),(1624,132506654736553),(1625,4243161012903638130719),(1627,8486344547104015368326),(1628,8597218666330316988586),(1631,8412728728488490205391),(1632,896279553872953431),(1633,120958897037493),(1635,73148092692936738978513031),(1636,1062973771638857883),(1637,131955220668463),(1640,123314123386407213708361757),(1641,20273059687673372149474858573051977754),(1642,8043744286519219970071),(1643,16175038652),(1644,981871590655615111),(1645,1103507265045233832),(1647,109407313256470),(1649,8302021238599573545115),(1650,8486466127797655748697),(1654,16242319533),(1655,4464575989931483717654),(1656,15235260584),(1658,1080963428250927248),(1659,7600896314764337471503),(1660,100067236323391),(1662,981886983952359454),(1663,986399930166952070),(1666,16174743725),(1668,981886983549706264),(1670,981886985562972214),(1672,16175128745),(1673,851274898848546840),(1676,927825092632322126),(1678,981886981401468955),(1679,837753100084912186),(1681,65892213102620431249391647),(1682,1035951073422860384),(1683,1026944424797216983),(1684,8338914723447048618122),(1686,1035945575932354699),(1689,1085491767493902508),(1690,1090003616411369646),(1695,8855473062466562695215),(1696,124258371461259),(1697,981897980947685454),(1698,797203662082244711),(1700,8265123232005697019962),(1705,114907555831896),(1709,576527830096527407),(1718,574473699432974587808892387495),(1721,8929070911222122463402),(1726,4501523500381562552346),(1728,8929309624545046143182),(1729,941312800562167822),(1730,4501415426636164587551),(1738,1103448435669532728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539506 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2c3b08c750eb5 0x70c02a41d18e0e 0x7341258d3f067a 0xf4202ac03303a2) (w 0x95431985cd0c1e 0x1ee43db85750cd2 0x15461387bd0dde 0x5fc1678a430892)) (q (w 0x7418c80651086 0x182408a40558066 0xd743d582bb0c56 0x1c343db88f10b76) (w 0x1540328c2713f2 0x5fc00e82cf0316 0x7ec4b841158066 0x7360e185bb0d3a))) (q (q (w 0x734034879d058d 0x158c3e140698386 0x9ec182879f1816 0x20c438e82e10baa) (w 0xc64465811500d2 0x7452182cf00aa 0x156019817f0892 0x1d2c3ad800f1305)) (q (w 0xb3c521844900aa 0x64c019801d02fe 0x1fcc28a8712801f 0xa4422d40558f56) (w 0x2d2c03340698c2e 0x25342ff862a80cf 0x139208acca10066 0x203202ac0550a22)))) (q (q (q (w 0x218c040873b14ce 0x12f44a6860f00aa 0x27ec21c852309ba 0x30c4224865d0906) (w 0x64033884311da 0xcc032800f003a 0x16444548a7680ab 0xfc41f98079086e)) (q (w 0x5c4183830502d6 0x30c408a817b0632 0x7400c806711da 0x1540198065001e) (w 0x640338c3118e2 0xcc032800f003a 0x51c1da803c80f3 0x23b461880790103))) (q (q (w 0x3c00e801900ce 0x1e602a803300ca 0x14640d180c7134d 0x4560a38a051496) (w 0x5ae38f80e50f71 0x1c8c37289d70e39 0x1edc4eb86ee839b 0x5ac0e680e50f7a)) (q (w 0x7400c806700f2 0x5ec0198065001e 0x1540bd858900aa 0xcc032801900ce) (w 0x7400788ed1862 0x2f942888a3480ab 0x74019805500ae 0x16a007c00f1862))))) (q (q (q (q (w 0x27b419e81f7062a 0x23c202ac31904ee 0x9cc4734035806a 0xcc315806900b6) (w 0x3c0b083191196 0x2ec04087ae801f 0x194613861f000a 0xcc3de866b001e)) (q (w 0x148c43887b880cf 0x19461386ef0a4e 0x1e601987bd0cd6 0xed44d7807b0049) (w 0x19c3a584f90f5e 0x1e340328c270632 0x1ee43de866b0e1a 0x5843d5807900aa))) (q (q (w 0x1d2a02ac033003a 0x16dc12a817305fa 0x1bbc3c687b902fe 0x27cc3d740678066) (w 0x1d2c47883cf06ae 0x74033841b02fe 0x143868065184e 0x1543d8800f0c3e)) (q (w 0x1ec40c980330f56 0x1ec202ac03300aa 0x1cb4119817f18a2 0x112408a81710f5e) (w 0xc643d5805501ba 0x1560198065184e 0x19e0a389af08b9 0x5fc3d888ef15fd)))) (q (q (q (w 0x1540198065184e 0x2aec07e87b080f3 0xe8c1ea83a50f5e 0xd7c1ac87b30ece) (w 0x7fc0d3407b8872 0x1aac08f80590096 0x16c21e86a5053e 0x1ee430f8517000a)) (q (w 0xfdc1ff818b01a6 0x28ac1ef87b107ea 0xd641af89ff00f6 0x11243a588f11522) (w 0x1d9c007816100f2 0x19461387b30f52 0x1b42de870d0f7a 0x15400e80330f1a))) (q (q (w 0x16a025c0330dde 0xcf41fa83150a2e 0x14443dc82770a4a 0x12c0c987b111de) (w 0xcc0328c2700aa 0x12e00781610632 0x1e5c2c78cdf0ae1 0x7a40fb861f1ae6)) (q (w 0xcc18c8271067a 0x1e6316875080ab 0x1e450f85f113f5 0xe641f58ccb0cba) (w 0xb1c0dd85710ae6 0x163c2d0848306ae 0xb6c5ce86d70b22 0x64c476805b02f6)))))) (q (q (q (q (q (w 0x1f94628873280f3 0x1a6c4d7807705ce 0x167c6a081fb0342 0x2062c880f280f7) (w 0x1574665802f00f6 0x61c18c83f10aca 0x29c12588ed1642 0x1e45fc80ab015a)) (q (w 0x6402d8069000a 0x1542c583931486 0x64c0bd8c310892 0x740b0800f0096) (w 0x165203dc03300ca 0xacc18384cf0aba 0x1ec53b864d1152 0x15402d81870b16))) (q (q (w 0x64c0bd8c310892 0xc640b0803300ca 0xfb4665407b801e 0x44241865d06ae) (w 0x2354147845c81a7 0x3f60b0805b00d2 0x6ec01781a50ae1 0xd5c4fd85f10592)) (q (w 0x52c0a484830cba 0x34c60c8ccb01fa 0x30c4025803300ca 0x1a447680050032) (w 0x3c00e816100b6 0xacc55f850681a7 0x29dc32686b90792 0x34a040c3190102)))) (q (q (q (w 0x2b40538b2100f6 0x1403c8bf90156 0x1a40408a430032 0x30c4224805500b6) (w 0x19400e800f0096 0x61c0bd81610066 0x23dc292407b8326 0x1d5c05d87551832)) (q (w 0x2fe405380ad00f6 0x290c00c88ed00f2 0x15402d8069000a 0x64c0bd8c310892) (w 0x19400e800f0096 0xcf203cc1610066 0x16c03c8277062a 0x5ec618844900aa))) (q (q (w 0x58418c80650326 0x1d5202ac00f0066 0x1bda03cc7570176 0x204201ac3cf006a) (w 0xd601a807b879e 0xd2053cb670e2d 0x19ac03d4035943a 0xd60f780a7006a)) (q (w 0x55c26c801100f2 0x19452181950032 0x3c2a58033003a 0x1461880550096) (w 0x30fc307893c80f3 0x1ee05d881105c2 0x1ec3358b671021 0x1ec05d871680f7))))) (q (q (q (q (w 0x12c019806518de 0x1ee03480051862 0xacc053c59112f9 0x1ec5028bdb00ce) (w 0x1e618c806900f2 0x58403c8d1100b5 0x354c28b4079801e 0x2e1438b407b822e)) (q (w 0xc1c502811d0022 0xb5c60584dd0566 0x1ec02d8069000a 0x1e422480e50e32) (w 0x58418c80651862 0x1a6025800f0066 0xb5c60580271b01 0x187c18c88cb0166))) (q (q (w 0x2042013c00f00d2 0x121422087170942 0x15c41ab80698906 0x79c0f98b8f0b1e) (w 0x1e60028cf504f2 0xc6403c89d50679 0x5cc180860502e6 0x584032827b0c3e)) (q (w 0x1b840138055001e 0x5fc224801d0096 0x11041d5407b8066 0x332c1cc80df0a62) (w 0x15c41f98c1503ee 0xb1c2c785910376 0x1e419e82db0f2e 0x3364034809706ae)))) (q (q (q (w 0x62c01380550022 0x5fc22482cf0dc2 0x14182821303f6 0x3c00e81610c3e) (w 0xc6403d8307023a 0x1a6025803300ca 0x77430d8591093d 0xc6427889f708f6)) (q (w 0x1ec182861f00d2 0x9c02a800f0632 0x1d5c42f8aba80d3 0x1c2429140798ec2) (w 0x5ac0c0407b8a4e 0x15403d40ab9032 0x30c447680050156 0xcc032802700d2))) (q (q (w 0x1e645f28d5a815b 0x1e40b880ab015a 0xcc00e80650022 0x1a44768c3100aa) (w 0x193203cc005004e 0x19c35985911582 0x13640ca8147140a 0x7418c817300f2)) (q (w 0x187c034802700aa 0x4401a4027801e 0x152c032861f000a 0xcc5f58c31001e) (w 0x7402583330032 0x9c0b3819502ae 0x65426c805500d2 0x154034802702ce))))))) (q (q (q (q (q (q (w 0x16940408594801f 0x76c13c856b004f 0xcc0c181e700b6 0x5dc0c6819117f2) (w 0x3c00e81611192 0x9cc013805a806b 0x5dc0c88bf90306 0x9e00781611192)) (q (w 0x213c1bd843707dd 0x2b1c2b885ab0b22 0x1a6c376404b8c56 0x22ba02ac1fb0b22) (w 0x154588859f19fe 0x10dc1f8817d16ba 0x644ce85ab012e 0x12c30f884306fe))) (q (q (w 0x2d7402a404b91da 0x187430f8c1f02fa 0x164459c8c8d07e6 0x6a458881490172) (w 0x12c1a5899d012e 0x44c67c801911da 0x9e40f98cf50496 0x1a344a7886e8097)) (q (w 0x232c019862b06e2 0x134a02ac0070632 0x15422d8b150c8a 0x7cc67a83010b22) (w 0xd40258cd904f2 0x2fe40c8818d02ee 0x232401380330306 0x3c00e831902c2)))) (q (q (q (w 0x17fc5e0894c806b 0xd41828ac70b3e 0x33d40bb81830066 0x6345fc801d004e) (w 0x3c18c81611192 0x30c2ff8b1e804f 0xf244548354806b 0x193423b8595099e)) (q (w 0x60c465802714ee 0x9e00783190322 0x1d5c3f385bd0e55 0x1a6c475404b8df2) (w 0xfd402586650caa 0x32440fd887f16ba 0x11dc5078cf50102 0x29dc3268b8f09ba))) (q (q (w 0x33e400c81831196 0x6445fc824b0066 0x5844648177031a 0x12e007801d0632) (w 0x12c2d2858f02e5 0x18244cb855d0ad2 0x3c00e818d004e 0x12e56d82c8804f)) (q (w 0x1d5c2db866d16e5 0x37a02ac6e90eba 0x87438189a7066a 0x2d74025861f000a) (w 0x33437780eb0d36 0x7ec00c80330b6e 0x12e46a827b0a52 0x142c10e89a710d1))))) (q (q (q (q (w 0x20b432a8ccb0c3e 0x1c9c0758c7b0d36 0xcc02587b90dfe 0x9ec29481fb0032) (w 0x16dc395404b91aa 0x15402588190df2 0x7ec125801919ea 0xacc605404b8a52)) (q (w 0x235402587c300ab 0x6340bb80270a52 0x60c4648bf90322 0x740b0800f19f2) (w 0xcc03283191196 0x1ee433487bc804f 0x152466d404b8066 0x1a6070808880cf))) (q (q (w 0x178a03cc19319e9 0x48417d40818cc2 0x28b469180a48157 0x19ac3e940ad8ca6) (w 0x92c0ec40d38f8e 0x6b45a88d0481bf 0x26c207ec0330366 0x18aa089c3230642)) (q (w 0x179c5c741178bce 0x23ac0bd826e823f 0xbba0abc07700da 0x586019833d0322) (w 0xc6c15c86cd0679 0x194c055417391da 0x6060bf874a8157 0x6dc0d881b50635)))) (q (q (q (w 0x2941818d7c832b 0xc6a0d4c04b0ca6 0x192a0e6c3230642 0x7462a4854709e2) (w 0x194c2a0853d0be9 0x9fc17b41d3850a 0xab419e41d5861e 0x302c081804a83df)) (q (w 0xc8419e82db0572 0x5fc3cf8a2c8207 0x1e7c334871e83e7 0x6dc0f981030e46) (w 0x29241d741038642 0x277c56888fb0afe 0x13c4280889f00ce 0x9dc43a8a6900cf))) (q (q (w 0x8b42d288f31816 0x40c19081b70366 0x1e6081822d00f2 0x21d4534819300cd) (w 0xc842d288f31816 0x19e0db81b3045a 0x165a081c277193d 0x189401341ff9652)) (q (w 0x110454080a28407 0x19448384dd0a02 0x18944fb864f000a 0x8b401981730c3e) (w 0x80c05281cd0366 0x1e402581c31512 0x2c3c516406780ce 0x9ac0bf81c3066e)))))) (q (q (q (q (q (w 0x187c19e8a890496 0x12c0e6831b1312 0xcc03382ef0caa 0x180c02d8d3280f3) (w 0xc8c4734173845a 0x1e40b981b504da 0x13742e0406780ce 0x4b403cc441098a)) (q (w 0x194c00281dd120e 0x1894032861f02e7 0x344405281af0066 0x6c40f980a10406) (w 0x64c19b40a180ce 0x19c688804b0142 0x1940b98a2c8143 0x9c430f862502fe))) (q (q (w 0x2940d780330142 0x19c688804b0406 0x15120b9c3390143 0x3940bf8a2d0606) (w 0x189430f8065000a 0x4cc10180a50066 0x5cc05083250096 0x20d2050c0671a22)) (q (w 0x2c3c070825512f2 0x64c0bf8337145a 0x19540258a890386 0x34d20b9c0a10cb2) (w 0x1ca447385d70632 0x4ca0e6c1b104e6 0x19c05081cd02e6 0x1e2033c191045a)))) (q (q (q (w 0x220203cc12d0ca6 0x1a1c1aa83c90aba 0x232c3288c0b08ee 0x23b468881130b4a) (w 0x80c06940a180ce 0x23bc32985f5050a 0x14605860f0066 0x239c13689b110ea)) (q (w 0x169468881131196 0x7fa0b9c06711da 0x24b40ab81730a66 0x11dc050857f18fe) (w 0x19444738c0b0496 0x196468881131196 0x28603388ed0b4a 0x23bc46580df11cd))) (q (q (w 0x7ec05089130066 0x37e03388ed131e 0x8b406f831918c5 0x281a06fc06711da) (w 0x169432a8cf1167a 0x23bc48981c311da 0x37c299803300ce 0x21d44df41138142)) (q (w 0x150c4cb811311ce 0x23b42d280a101be 0x31ac473406780ce 0x23b406fc2670143) (w 0x44e32c80670032 0xae40b081e911b5 0x6419e8113129a 0x24120abc65900ce))))) (q (q (q (q (w 0x3240d08a3105b2 0x544032809f01b6 0x134c30f86210c2a 0x164458a800504f6) (w 0x194432781a90156 0x28b40518c2303f6 0x1b6c0f48b9f014a 0x5fc28e803302c2)) (q (w 0x62c0c98191067a 0x44c32c80670032 0x2ae19e8cc302ae 0x55e15c8a8710e9) (w 0x7dc06486af0341 0x227c0ab816101b6 0x308c1208621013e 0x13f42958033048e))) (q (q (w 0x131421c81950a5a 0x1bcc0dd865309ba 0x140a8827b0246 0x241c16280a5050a) (w 0x62c05180ab09e2 0x4cc070833d05b6 0x196403380190322 0x12c089817f145a)) (q (w 0x19c00c801d0142 0x7400c409f8cb2 0x101200ec65900ce 0x153402185cf01a2) (w 0x165c0ae81990b42 0x86429981e3034e 0x17dc16482c503f6 0x20d417d89370bea)))) (q (q (q (w 0xc0c43687e10f12 0x28c51681d301c2 0x140c5817f050a 0x1954329860f0c2e) (w 0x99419b804b0496 0xc6c0c88133053e 0x294089825b04be 0x6404f8267003a)) (q (w 0x18e2021c65900ce 0x1e417d806503f6 0x1e60198653050a 0x86402481bf0331) (w 0xbec17b82c91052 0x19c32c865310da 0xf4c4bd40ab81c2 0x9241e080590132))) (q (q (w 0x56c003800b038a 0x32c06b85330b1e 0x66c13d82bd0c1a 0x1946b684430156) (w 0x187c31085871512 0x10e41d18079000a 0x14b451689010dba 0xcc0bf833b0a56)) (q (w 0x1374326829f0096 0x4cc0ca889f09fa 0x96c12f831b0322 0x28c0938265066e) (w 0x74052864f0a02 0x44c02189f7120e 0x19c00c809f04ce 0x1a45e1401d8cb2)))))))) (q (q (q (q (q (q (q (w 0x13fc3bc88ec8087 0x34c69188ea8097 0x268404a88ea80b3 0x194c06988ed1a46) (w 0xc3432c80670032 0x1a600e8319064a 0x5fc27e83cd0159 0xc64192830d00d2)) (q (w 0x160c190832316fe 0x19c00c86490096 0x23b2034c01d0cb2 0x1a403ccc6909e2) (w 0x72034c01d0b06 0x254056407980f2 0x640c48051110e 0xc94186865900ce))) (q (q (w 0x23b204fc01d0632 0x27c27883b51342 0x12c034801d0c92 0x6c44d8404b83f6) (w 0xc8419184f100f2 0x31045e74069803a 0xc8419189b111da 0x19640338019003a)) (q (w 0x14b444380ac80f3 0x12c034807902fe 0xc64192830d03f6 0xfa41d0404b803a) (w 0x1a42f0805111da 0x150c30181ed03d6 0x904122859b0b2e 0x6432483210646)))) (q (q (q (w 0x14600e865900ce 0xc34329806900b1 0x64c0fd8319064a 0x74028804b02f6) (w 0x1462fd80048097 0x29bc0c489d30b2a 0x23bc00e831901a6 0x183c47685a50066)) (q (w 0x2c94432831c80b3 0x22dc02c890d085e 0x2a447685a503ea 0x265c14c842e80b3) (w 0x22642d28887155a 0x188402c806480d3 0x226468880a900d2 0xcc03c88ed110e))) (q (q (w 0xc8c02588b716fe 0xc8432c80670032 0x4943ca4059803a 0x31044cb817f0bda) (w 0x3bc2eb8103162a 0x7d42d28bcf1a22 0x2dfc18c83250e52 0xc84191804b116e)) (q (w 0x19c00c8059003a 0x2b2432540698cb2 0x171c2e28ca880f3 0x27e32a8557038a) (w 0xe8c21c84c9120d 0x14cc2cf860d166e 0x241403c8647013e 0xb8441488351232))))) (q (q (q (q (w 0x9140dd80630de6 0x2a2403289c10482 0x9ec141827d03f6 0xbe430f86210336) (w 0x4842a2800505ee 0x64c516833701c2 0x784186865302fe 0xc9405180330466)) (q (w 0x1a40998319014a 0x22dc5bf80590322 0x7419083230096 0xce432c80670032) (w 0x4843a2401d803a 0x16600e865c8097 0x1d62033c01d1439 0x1b45eb4069803a))) (q (q (w 0x238a03cc7c119ee 0x14e402c409f803a 0x1be43ce86e50952 0x16f40368bd50dde) (w 0x302a036c033045a 0x346438982e11b2a 0x5fc03687ab0fce 0x33d4606833902ee)) (q (w 0x1b6019822d16ba 0x9c3128a5f058d 0x38417080590c32 0x332c3a887f30e26) (w 0x28e11680331486 0x1c1c47b84a902b1 0x313c05180770ec2 0x64c0c682e70066)))) (q (q (q (w 0x1b6036827702f6 0x12051c6070009 0x179c14d40a58c02 0x2ae00e85248153) (w 0x18da056c01d0a45 0x7431d40c9803a 0x34600e86348197 0x172a069c4570009)) (q (w 0x7433240d7803a 0x3be2fe800481b7 0x12081c01d1111 0x179c4cb41139372) (w 0x49600e88588247 0x273a093ca790009 0x7454241338bce 0x3d607a800482a3))) (q (q (w 0x2ad20abc5e7093d 0x2d3400241598bce 0x57600e832682b7 0x2f720b0c5e708bd) (w 0x7449a41738bce 0x65661c80048313 0x22520ccc5e70aa9 0x3e4002419b803a)) (q (w 0x69e00e8c5081f3 0x2f620d4c01d10e5 0x7454641bf803a 0x7362f38ac6838b) (w 0x33b20e9c5e71311 0x179c55941dd8bce 0x7a62f38b6483c3 0xf20f6c5e71139)))))) (q (q (q (q (q (w 0x179c5db403d803a 0x7de2f38cc683e7 0x282a0ffc01d0e91 0x179c58f42078bce) (w 0x8362f388668413 0x4c210ac01d1045 0x742cc4131803a 0x8762f382b48437)) (q (w 0x28fa111c01d0d15 0x179c00842298bce 0x8ae2f3845c8023 0x1209cc5e70271) (w 0x179c273422f8bae 0x17e2f3805e8467 0x43600e85e70219 0x53a00ac5e70029))) (q (q (w 0x741ed414f803a 0x8f62f385f28477 0xd9a121c01d0ef5 0x7410042498bce) (w 0x9600e80248403 0x1ea05fc5e7017d 0x21d4002401d803a 0x1b62f3806c800b)) (q (w 0xec424385ad06a9 0x2fa03dc83d044a 0xc14041853b006a 0x83c4ad833904ce) (w 0x2eb4047862902f6 0x23e04a842e806b 0x16205fc20f0a51 0x6840e6424d907a)))) (q (q (q (w 0x50c0d583190066 0x20c05f813f006a 0x2fe1fa80da806b 0x6ae402849b1021) (w 0x2b212ac1910085 0x14443d5425789ba 0x124c0b0808284bb 0x97e1fe80aa82c3)) (q (w 0x1a63d3823300d1 0xd3c1d984f702ad 0x98e01382ae82af 0x1122135c3a309e9) (w 0xd74547426f8c4a 0x6d4600868c84f3 0x89c067830a84fb 0x89e2d8827d0ca2))) (q (q (w 0x89a13ec11d126d 0x15cc065427f83ba 0x64445480808517 0x6cc3288d0505de) (w 0xc8c13685b1035a 0x1f1c5cd81a68103 0x2020d3c72f0f8a 0x20607e827f057e)) (q (w 0x9a07ecd1f0159 0xbac5e841b3806a 0xefc088427f85da 0x5c02286b7075a) (w 0x1ea43b3883b07c2 0x5e1fd85b50976 0xff444382770ddd 0x1ee445f80ab07ea))))) (q (q (q (q (w 0x194073851d002e 0x64422440178106 0x1ec40418167008b 0x20c0328279002e) (w 0x39e1fa80aa802f 0x2a5213cc4730021 0x20fc3d542919882 0x1ec428687c6852f)) (q (w 0xa7e2da87b88537 0x85214bc8bf052d 0x8563e386f107fa 0x5ec3e385d90de1) (w 0x5dc10a42a182fe 0x15c289817f02f6 0x1db210ac027007e 0x1f2a0a2c141028a))) (q (q (w 0x8941d1866700b6 0x6d40d88543036e 0x22dc26e834d0812 0x321a0e8c1d11012) (w 0xd342a1807b0b76 0x6c40da8bed06a6 0x1d94056407b836e 0x6d40d881b70106)) (q (w 0x1a82112c1d1102a 0x1ec312882b0446 0x6dc11281e900b2 0x74440a81b50362) (w 0x6c402d88b709ba 0x16a03dc1b5036e 0x1f2c0d881b7036a 0x1afa03dc07b007e)))) (q (q (q (w 0x202a0d8c5bb0772 0x1620dac80d0b66 0x6942cf41b79086 0x8ec3e741d18342) (w 0x226c3e241e98f9a 0x1d6c0928816844b 0x1ec06a423b9096 0x1ec1aa40d58d32)) (q (w 0xaae03d868c8547 0x54a156c07b1161 0x1ec50c415380f6 0xac603d89de855f) (w 0x2bd2004c07b0011 0x1ec56842b380f6 0xade03d8762856b 0x56a15cc07b0a09))) (q (q (w 0x1ec437415b80f6 0xaf603d8b1a8577 0x301a15fc07b0845 0x1ec44b42c180f6) (w 0xb3603d89868597 0x349a167c07b0bb5 0x1ec4de42d380f6 0xbae03d87c285b3)) (q (w 0x1092177c07b1595 0x1ec54a42f180f6 0xc0603d850885fb 0x2432181c07b0825) (w 0x1ec25a430580f6 0xc3e03d87a08617 0x315a006c07b0019 0x1ec0c2431580f6))))))) (q (q (q (q (q (q (w 0xc5e03d8686830b 0x94218dc07b197d 0x1ec0af425180f6 0xc7603d847282bf) (w 0x9e2124c07b0491 0x1ec148427980f6 0x1c1c098875280f7 0x3ac4e0429190be)) (q (w 0x230c31287d68647 0x1dd2193c343067e 0xcae1a183450c7e 0x126c38881790fb1) (w 0xd0c19f847f0942 0x1d3c31287d70fc2 0xcfc37d4327864e 0x1f8c38843338686))) (q (q (w 0x1f8419987d902f2 0xc8c3a74179867e 0x20c0bcc7d702f2 0x1efa199c32b0647) (w 0xc8c09183330ee6 0x4743fe4323864e 0x19f43c843338b3e 0x1f6c1a2833f0646)) (q (w 0x291c3f04323864e 0xd1419f82030fb6 0x20a191c3230fba 0x5e419187bf0656) (w 0x13c453182c082f3 0xcc3d443238696 0x19e403f417982f2 0xc9e041851280ff)))) (q (q (q (w 0x342178c2f10bc5 0x346170865f14da 0x5b2195c20f0451 0x1e203ec10500fa) (w 0x51432f801903ee 0x4431f88d7169e 0x14844b9407980c6 0x1b3c3128177178e)) (q (w 0x18fc53886290466 0x22f20fbc01111ae 0x2bcc44082ef099e 0x7dc3e785a50a76) (w 0x235c5a7814500f2 0x1e6031863f0022 0x9a45e78c411239 0xed451c806b0de2))) (q (q (w 0x1694312853b1102 0x516031863f0022 0x5641a5837d0925 0xe3c24941f78266) (w 0x2bc0fb82ab056e 0x91c3b681eb08aa 0x189431f826117e2 0x4e402f8bab00c2)) (q (w 0x4429d8595076a 0x7de08881e083d7 0xbf445e84dd041a 0x28e403586f103d6) (w 0x18c0088595076a 0x514567853b1756 0x7ae31f80790e9a 0xafc0fbc4dd03ed))))) (q (q (q (q (w 0x28e411f84d7015e 0x77c4a28b7b0042 0x4412282470b22 0x2f1c3678d4500be) (w 0x123415641df8b42 0x7da123c3b507e6 0x1db42c88afb181e 0x77c1308bf1048a)) (q (w 0x91c51c806b0de2 0x14ec5d5806103d6 0x4431486250272 0x514567805f00c6) (w 0x51631f80790e9a 0x53626b8afb0299 0xed412889bb0245 0x4432f801919ee))) (q (q (w 0x5140efc0630c7e 0x2cbc3da414580f2 0x7ae031890b0d46 0x124c2c884d10451) (w 0x22b41a5836f0266 0x297c24841338022 0x7de3f987ed0fde 0x20ec0a88c3b0ead)) (q (w 0x1d6c3ae87610aea 0x16842d281f700ee 0xb42d180191992 0xabc15e849306ae) (w 0xecc1d180630266 0x7ac31281230c52 0x441da8145115a 0x2fe2099c65f00f2)))) (q (q (q (w 0xbc45981db03ce 0x24ec551800882a3 0x645ae8151006e 0xea2004c0630cbe) (w 0x2430582fd016a 0x4cc24581590b22 0x18c32f88ad03d6 0x441da83b300f2)) (q (w 0x18940918ba90c52 0xcac0a84009828a 0x16a01bc063000e 0x2d74057827100da) (w 0x6202dc06100c6 0xdc030c05b196e 0x197c24982b7073e 0x18a41da807900c6))) (q (q (w 0x13ec26582ab099e 0x18940918ba90012 0xde00883b3028a 0xdbc1ca838f00c1) (w 0x2427d82ab006e 0x189409186291752 0x51403c80630cbe 0x2600883b50766)) (q (w 0x2cbc5f381d70245 0x18a40a840378b46 0x240088771006e 0x840168063028a) (w 0xdbc15d40218c4a 0x113415d402d891a 0xbc01c80618546 0x18940918929005a)))))) (q (q (q (q (q (w 0x1e44a28b5d0042 0x443b880370032 0x197c03181450012 0x514004877103a2) (w 0x1dc40e840098022 0x242c2d187b48043 0xc7c03186a3033e 0x4432f8021076a)) (q (w 0x68411440218012 0x8408380ff11b2 0x2b2010c0090c7a 0x13740f0802d8952) (w 0x3c426a89b512e6 0x1b3c3b68455017a 0x84017c63f0022 0x228c05440218012))) (q (q (w 0x42400383c5006f 0x18e201cc0210012 0xe60088039099e 0x10ac08181cb0475) (w 0xb9c101805b07ea 0x137427884f70556 0x42462780fb003e 0x197c014801916ba)) (q (w 0x84015899f020a 0x4409e80630012 0x134a00fc0390416 0x7c328848f0b22) (w 0x44004803905fe 0xa615f8530803f 0x1c1148591121d 0x8400f80090212)))) (q (q (q (w 0x2b0418340398022 0x7c11f83190c9a 0x21b200fc0390022 0x5e432f8679050e) (w 0x5e4668802c8073 0x13c40ba8028805b 0xe0401c802d0f8e 0x1ac03882a30de2)) (q (w 0x28e4397823f13e2 0x2dec119874d12e6 0x1b3c3b587c900be 0xac07d899f003e) (w 0x840098109020a 0x18c31f80110012 0x77c10886388013 0x4e00880090776))) (q (q (w 0x137410680fd03c1 0x4c03c80f7088e 0x4e004863f0022 0x2aac2cd86490611) (w 0xeec00982130296 0x1f3a004c0110012 0x1c3c3e987cd0a42 0x4e01f87c70f4e)) (q (w 0x297200fc1ad01c5 0x860bc84e109be 0x15a014c22d036d 0x5dc68f87d30542) (w 0xfc3e3803f016e 0x2dc0d980b702fe 0x1c2c198870c8057 0x97c5ea402d99f2))))) (q (q (q (q (w 0x15c0bf8be502f6 0xe605b80330056 0x12a458183310f49 0x2dc0bf8be50072) (w 0xae019802b005a 0x2a40de80630795 0x198c18c88d508a6 0x5ec0be85a9028e)) (q (w 0x5fc015805707a6 0x5ec0b780331486 0xcc52185a91422 0x48c00a402d8056) (w 0xd418c8625002b 0x5dc009402d805a 0x1df4015862502fe 0x442016c02d0066))) (q (q (w 0x5c40bf87c71792 0xfc3e7877d16fa 0xb4015803300ae 0x149c0b1846c805b) (w 0x5ec0bf8bd517ca 0xac5218a3519f2 0x5201fc0330073 0xb401f80350632)) (q (w 0x85413140158c4a 0x20c1314015802a 0xcc01c80150366 0xac0678012805b) (w 0x1df40bf8177002a 0x23ca009c033005a 0x4c10d40158d02 0xb600980588057)))) (q (q (q (w 0x61201ac49b0249 0x4c0864015802a 0x11f40b2803c8073 0x4c162403d9032) (w 0x13c41118818807f 0xb84065405789ba 0x1d74436883480b7 0x1b600987cf050a)) (q (w 0x9941fa89f302f9 0x120c2a2812506ae 0x18943ff853f01d6 0x1f3c3ae81911032) (w 0x52408e806d0e3e 0xb203cc7b90282 0x2b3c02c40af8b76 0x167a05bc013016b))) (q (q (w 0x20f41da80bd8ffa 0x1f3c1428acf023a 0x48c01987b90292 0x4c0a48acf00b2) (w 0x1c403a807e81c7 0x15c43187ef09ca 0x20c3ff80eb106a 0x31425d87810162)) (q (w 0xcc3dc81410eba 0x1fba038c17901c6 0x254c02b88630526 0x3140388059106a) (w 0x1ee441681410eba 0x15e00980e30066 0x15c0628a4d1079 0x2b4041853e80e3))))))))) (q (q (q (q (q (q (q (q (w 0x218c26e80711032 0x3140718057107a 0x1e2038c0cf00af 0x1ffa03ac0570c4e) (w 0xcc31287b919a6 0x1d7408e80750032 0x15c0a487cf0282 0x15e03880130cb6)) (q (w 0x15c0a480b500e1 0x88c41a40578026 0x135426e822280e3 0x20d43ff80d300ae) (w 0x15c4da80831032 0x86c416407581a6 0x1fe009824c80f3 0x7fa058c6271079))) (q (q (w 0x26d426a881909ba 0x2d602b86ff0fde 0x135440c84dd00e1 0x31c02b80b5031e) (w 0x12e441a40718ffe 0x1ee40b580130e3e 0x1c603887ff04f6 0x2b3c058c0b100b1)) (q (w 0x1c6009807100ea 0x16405ac6251079 0x4c03a8acf00e2 0x1660638057134e) (w 0x31c26d80a70a51 0x14fa02cc05900ae 0x132c58b84950636 0x1c63ff843908a2)))) (q (q (q (w 0x2b3c0058a7d1a51 0x15c4d3843900ea 0x29e03a87cf050a 0x1c41f581530a7d) (w 0x3ac461848106ae 0x23043ae80330f72 0x1144060843900ae 0xc52038c4550ffe)) (q (w 0x15c0058007012e 0x5fc01e40c580e2 0x15c06283b502ee 0x27ca01ec4550ffe) (w 0x31e21c80c58ff2 0x3262042c08511ad 0x1c16a83b50e7a 0x1d72071c0570016))) (q (q (w 0x3041818085018e 0x1ee422a87ff08a2 0x29a01ec03d01c6 0xcc3dc803d00e2) (w 0x2b0201ec057134e 0x16401388ad08ee 0x15e18c8057060e 0x1fba02cc075016e)) (q (w 0x15c567803d00f2 0x1c6313801300ea 0x1ee40c8806d0e3d 0x1b603a805700e2) (w 0x3ac05583d90905 0x1d743f7853f00f3 0x16403688190ffe 0x2c43dc406d807a))))) (q (q (q (q (w 0x15c567803d00da 0x162036c01300ea 0x1b601e806d016a 0xc60bc80311951) (w 0x20f40b586250ffd 0x226a02cc03d00b2 0x1d438f805905c2 0x20d43dc80570f9e)) (q (w 0x15e036817700e2 0x21a440c884d0159 0x5fc0b8881900b3 0x6da036c17700ae) (w 0x64438f40718026 0x7e12d801e80eb 0x3e5b08435001d 0x2b4152838b0041))) (q (q (w 0x49401f80c90196 0xfe00982368043 0x8e2042c0130469 0x4c16340a78026) (w 0x2d600982c28163 0x19e205bc0130591 0x5e435440c182f2 0x3260bc86aa818f)) (q (w 0xa071c1790d59 0x5e41ee400382f2 0x66009801881e3 0x57207bc1790251) (w 0x4c14a40fb82f2 0x3fe0bc895e81fb 0x147a081c0130389 0x5e420141078026)))) (q (q (q (w 0x4360bc810e8213 0x7a204fc013013d 0x4c014410f8026 0xa604686c28027) (w 0x210a046c16706d9 0x3ac2d741299a5a 0x28e051830a8267 0x44c31281230615)) (q (w 0x28c26d4113876e 0xedc089800b0456 0x28e05f80c48017 0x14c1db86391835) (w 0xc2a029c00b009a 0x13402983f30ad2 0x28ca005c3b70016 0x2c0d2800b1932))) (q (q (w 0x13c205404d95f6 0x7e2027c4110b4e 0x31b40164053963a 0x24842dc8b68817f) (w 0x44e27888f2818b 0x11e17a804705ed 0x1c4a09ec6250a25 0x1320a0c7f305c2)) (q (w 0x8020a2cc9b076a 0x3ac62e415187f6 0x5661088a9882a7 0x27ba0aec8cd0059) (w 0x39c4434163850a 0xb6c0dd80b482cb 0xc340fd833d0482 0x2d6142893705f6)))))) (q (q (q (q (q (w 0x5ae22a8137134d 0xb20b7c625102d 0x16cc0b741758c7e 0x5e60e1803e82df) (w 0x620c2c0af0031 0x23c20c7c06303e2 0xbe2098c13107b2 0x324362419f842e)) (q (w 0x6b62be84b2834b 0x1eba0dbc23303e6 0x1eba0ddc74b17ea 0x29820dec0bb044a) (w 0x7160ee80a10642 0x1b242e1854f0af5 0x10ec27080c901f6 0x4941c18481015a))) (q (q (w 0x1ecc3d7874b0a1e 0x32a0e5c2e105c6 0x33c28787b70a9e 0x820e8c1cb0e96) (w 0x154c07e40218352 0x1d6c0edc7e303af 0x7440e58021187a 0x154440b402180ca)) (q (w 0x33c06580fd0fc6 0xcc0dd406585c2 0x344468980de8377 0x1444033871f0032) (w 0x1f12033c1d312e6 0x72e3e380bb8176 0x201200fc033003d 0x3ac0e541d190aa)))) (q (q (q (w 0x20a408684c48397 0x126c24c8441025a 0x1eda086c5130356 0x7cc01641d39542) (w 0x20c42d9819a83bb 0x20b20cdc49b0a7e 0x16cc3db41df8a22 0x69c3e941e78f72)) (q (w 0x7a613482f0834f 0x5e07580170f55 0x7ae08882230fe5 0x1bbc0f8c3fd0db1) (w 0x30436341f78f7a 0x6a441440c18a6a 0xca445e86028353 0x7e665885a5002a))) (q (q (w 0xe8c1fa8cc107d5 0x7fe22085850156 0x432100c62505d1 0x110465985f91506) (w 0xa1440e80110a26 0x1b64289410d8f7a 0x8460a9813c8417 0x512014c0930051)) (q (w 0xaac0a240e781ce 0x13740734213860a 0xa7c3d540e78936 0x135c671814c842b) (w 0x2c1da84f10636 0xb641658ade8437 0x1f4c11187c6844b 0x88c0f588348457))))) (q (q (q (q (w 0x8ce37380ac83d7 0x1f140468d49098d 0x1864e28060846b 0xd5c289853f194d) (w 0x15644cf89450576 0x2c01e80290d86 0x784016403d876a 0x8e62d080d6846f)) (q (w 0x8ba11dc31d0435 0x22640ad422f8e52 0x294631415b93e2 0x2962d281f50ca2) (w 0x169443f83930c25 0x2c9405284d2847f 0x221c17882ab0562 0x2962d280f51132))) (q (q (w 0x144c00b83051831 0x33bc0ef42418106 0x18c52241df8936 0x39e0738222848b) (w 0xc9a126c40f0475 0x39c289425b81d6 0xb02130c08304bf 0x9a60808263824e)) (q (w 0xb3a02ec4e300b9 0x9a415882b5073a 0x14a093c5a5024e 0x169410983051492) (w 0x1b42029c3b50106 0x269c18a80d30126 0x14dc3e042698016 0x38e07b80e284e3)))) (q (q (q (w 0x1ad41f0835b018d 0x282063c6d3075a 0x318c4c78d330442 0x169449489a081ef) (w 0x6440d6870e8443 0x144c0ba87d3005a 0x33c01980690c4a 0xe1a0d6c23700d3)) (q (w 0x7c40db8067031a 0xcc312851305d2 0x5d401687d302ce 0xb2033c069035a) (w 0x2da033c0671472 0x33a034c0a705e6 0x66411d406780ce 0x6660b3802d03c2))) (q (q (w 0x66401680e70d9d 0xe4312851300ce 0x97c3de4067819e 0x32434941998066) (w 0x10f41c1801b0786 0x6a424180ab015a 0x280c05640c98902 0x10e44d340ad8902)) (q (w 0x14cc17d85f9023a 0x196c00c82510462 0xf1c2df8108835b 0x634381410981b6) (w 0x274402684dd0212 0x30ac24b81ad045a 0xed40738829015a 0xf4c033854b0266))))))) (q (q (q (q (q (q (w 0xa1428980eb0a3a 0x89443140ad8332 0x309c2408439076a 0xcc3d8819104de) (w 0xc44341410982ce 0x4dc34889370e72 0x6c26d81c7023a 0x3ac24084830872)) (q (w 0x282409981e3032e 0x136a09bc813050a 0x17d421c85330666 0x6661da865b0bee) (w 0x2074449862f026d 0xa1450482a90016 0x27440268199044a 0x152c09981ad045a))) (q (q (w 0x2b408483b5050a 0x136067851300ce 0x1f1c112818b0299 0x2c0b383b501ce) (w 0x189402687d30a26 0xb840c8810a809b 0xf0c07182fa815b 0x88c11881c10706)) (q (w 0x10f409984831576 0xa14075865b0902 0x1eac3f980e38936 0xcc2de87e90ede) (w 0xdec0e781c48213 0x99c0fb888b1562 0x147401987ab052e 0x4cc0f180c88217)))) (q (q (q (w 0x32614280eb143e 0x19c02681090a96 0x60c0258544826f 0x1fcc2da883504ce) (w 0x3ac09b8c2b0936 0x19c08480190216 0x12e28e8513009a 0x1f043d382e900f1)) (q (w 0x19c019851d0096 0x67a025c513009a 0xf6401882590622 0x120424189ff088a) (w 0x4842de85b50cb6 0x644224870d184e 0x1bbc396812103aa 0x1ec40c9818b026a))) (q (q (w 0x1eac3d987670f7a 0x144c32d81670066 0x6440b187128063 0x1e62de87f30fce) (w 0x4263f385b51031 0xbec15382190d05 0x1a44001812b008e 0x65c00d81e3038e)) (q (w 0x11140d481330906 0xa140758481143e 0x1d2001c0790cb6 0x1c4a023c8350942) (w 0x16d43f984a10322 0x1ce2023c109008e 0x1fca03acc2b0306 0x62c3a2410b83fa))))) (q (q (q (q (w 0x1ac41c40ad815a 0x2b4504406b8276 0x99c2a2812100ea 0x1e400c8003008e) (w 0x144c01880eb050a 0x287c2f781888007 0x1c3c17080eb0902 0x1e9c3e38191183a)) (q (w 0xcc02580030fa6 0x144c02680670a96 0x1cb2001c0cf0c4a 0x2d9c61984490306) (w 0xcc45f87af0882 0x20d2018c51d02ce 0x92023c80d02a6 0x126c086404b80c6))) (q (q (w 0x11c2db80c90356 0x147401985130062 0xc033854b0c4a 0x14740e585128063) (w 0x80431280330f4e 0xc628e80030062 0x7fc3d74047819e 0x147401987a7117e)) (q (w 0xb840de404d8a26 0x4b424d81830e2e 0x99c2a28d1d011a 0x204203ac0eb0066) (w 0x32cc3bb880701c6 0x3444373860280f3 0x1104480808103da 0x1d400c80790356)))) (q (q (q (w 0xc023804d0a3a 0x2ea023c51300ce 0x13407580470402 0x189428e80030a26) (w 0x8443f24047819e 0x642de87ab0fe6 0x11c00180670066 0x138c0fc872c809b)) (q (w 0x188c1eb826709ba 0xcc3d582150f5e 0x4f203cc0670cb6 0xc023807900ea) (w 0x7e203ac04d0062 0x14740d388990572 0xc413380750c4a 0x33c0238003009a))) (q (q (w 0x6ec0c8870c8063 0x1ef43d886250a26 0x58c38b40478066 0x13640888050322) (w 0x6e41df846b0349 0x361448083850a7a 0x110465988c30bf2 0x152c09e8285009a)) (q (w 0x59c01880470cb6 0x1c3a023c0670006 0x1894289819117ea 0x11c3e987c50f8e) (w 0xe06780030062 0x2d2018c18b0119 0x93c07f404784ce 0x28c289404d84a6)))))) (q (q (q (q (q (w 0x10e435f84dd02d6 0xed44d3809309ae 0xb441e800b062a 0x205c3db892110b6) (w 0x47400181670066 0x15c014831480cf 0xb42d9883d036a 0xc08e812d00ce)) (q (w 0x48c14280bc8053 0x9840e44057876a 0xc0f3883d00ae 0x217406d40578066) (w 0x1cfc27180b504ca 0x16cc38e8a9b0306 0xcc0f381c902c6 0x167c135874080cf))) (q (q (w 0xa1417d81fb0306 0x7240b180670e3e 0x79c09181b51536 0xa454d80570066) (w 0x2172033c003005a 0xe0c04380fb0a9e 0x49401284e109be 0x66c07582230dbe)) (q (w 0x19c0e480830a26 0x2a6c0f38057036a 0xcc014802d107a 0x3bc32740258006) (w 0x21ac23580f08053 0xfec1ae8b990a22 0x15e41487f303d6 0x13ec192802910c5)))) (q (q (q (w 0x137404381688053 0xa45bd814d0ce2 0x15c00583b504d2 0x144c00181671062) (w 0x11942ba80fa80af 0x27ec20084070fda 0x39c36c81df0446 0x144c32d80570936)) (q (w 0x33bc3f740578006 0x15c4168835007a 0xc041851301d6 0x10342b0828c807b) (w 0x4941ab83f50efe 0x20c28981ab0dbe 0x30a201ec03d16c2 0xd7437c8483031a))) (q (q (w 0xe6c08d405798fa 0xd5c38c82db13e6 0xe5c36f80650196 0xbb4301859480cb) (w 0x35c08d85a10dae 0x3232033c3f50736 0x30a403389f304fe 0x34c4d380b900ca)) (q (w 0x156404988930e8e 0xa40a682ab072e 0x15c3f3800b076a 0x2124041851301d6) (w 0x205c40c8805103a 0xc00f8167007a 0x313401a40298cb6 0x20c3de851301ce))))) (q (q (q (q (w 0x190401487b10f5e 0x9601980250c7e 0x302014c04d03b1 0x940384035833a) (w 0x18fc12d403d8006 0x1fa4014404d807a 0x1bc1c882f30fda 0x1a405b807700e6)) (q (w 0x15e31f80828053 0xa45ff81df14bd 0x914034402982ce 0x14cc4188bff0ab6) (w 0x144c014825101ce 0xa6421801900ae 0x1cc03782830069 0xd603480b70aae))) (q (q (w 0x205c40c8b4b1092 0x15d401a40658c7e 0x249c5b0858d127e 0xcc02680650052) (w 0xc01288430032 0x9601e86410c7e 0x144c45f80e704b9 0x1ee468687bd0106)) (q (w 0xf431f80250f62 0x21c07640258066 0x60c0974029883e 0xd60018167018a) (w 0xf655e83b500c1 0xc09182670441 0xf408b404d804a 0x94019804d007b)))) (q (q (q (w 0x37a026c0030246 0x1960468061864a 0x13401480610189 0x99c0b3803300ca) (w 0xa60168003004a 0x1fb4026c1d71451 0xd4210849d0262 0x39c13440358006)) (q (w 0x60c026871680cb 0x194046885b1022 0xa40418513006a 0xc08e812d005a) (w 0xc343c58cb88053 0xa401ac0df179e 0x9413380030066 0x13601587aa8053))) (q (q (w 0x134032c3b51101 0x48c00a40678066 0xa64620406f8006 0xcc2d281c5179e) (w 0x94033806f04ce 0xcc09180290f6e 0xcc08b40678006 0x22fc133816480e7)) (q (w 0xcc01480670106 0x48c07b4029804a 0x20c0018029004a 0x1d6073883080cf) (w 0x138c39f832519ad 0x202c418822309ba 0x16ec033851300ea 0x94001802d183e)))))))) (q (q (q (q (q (q (w 0x3492014c0290032 0x48c019802d007a 0x94014800303a2 0xcc02387b0807b) (w 0x61401e80250052 0xf60018029102e 0xac3f3846f134d 0x20c38c881d0a26)) (q (w 0x1ce400188170306 0xa408e812103a2 0x99c01a402b807a 0x9401580030066) (w 0xc0148817030a 0x1ef407380168053 0x144c01980eb19aa 0x29040a740178106))) (q (q (w 0x56c5bd80988057 0x3d443d807b03d2 0x37c0308bcf0642 0x2e9c13381670b4a) (w 0x33bc6a140358006 0x20c28980350b1a 0x169434785e2806b 0xac01a80530b1a)) (q (w 0x99c0418513002e 0xa4320863f0006 0x18fc00b402b804a 0x1dc03440178c82) (w 0x196c6868d43127e 0x14301403d8c82 0x294139826d19e2 0xcc01e85a501ee)))) (q (q (q (w 0x6400b863f0006 0xf601280290056 0x24fc0d5804b00d1 0x20c28980531a1a) (w 0xac00c8017007a 0x18fc32d80030066 0x5e01280290c82 0x7a40af80510441)) (q (w 0x169407a826701be 0x1a404e82408057 0x2945a582e704ee 0x9d4029802b0032) (w 0xc0b380330f62 0x94014863f0cb6 0xc0878017802e 0xa600b8194804b))) (q (q (w 0x8401ec1830e1d 0xba407387c5034e 0x31b404187d30a26 0xcc0b38029005a) (w 0x8600b87c70006 0x18444083a30469 0xc0108123002e 0x840918065004a)) (q (w 0x16ec00c802518da 0xc00b87cd005a 0x9e41b48b928043 0x87c51282ab0eda) (w 0x17c44283b5029a 0xba012c1230022 0x39c2898025043e 0x59c0918011110a))))) (q (q (q (q (w 0x40c01e40258fa6 0x1f140418513034e 0x196c3e3802504c2 0xc00b80210fa6) (w 0x6bc219844e804b 0xc3c23a80d9031a 0x1234151876d0076 0x24a42448455089a)) (q (w 0x17c004889102a2 0x7c32d81230022 0x943e085210e1e 0x1f3401087d30f9e) (w 0x144c06e87c70006 0xcc00b87a701d6 0x165200fc017032a 0x2436983a30472))) (q (q (w 0x1f1c0198123022e 0x15d401287c10cb6 0x843e980030f9a 0xba4622402f802e) (w 0x7c01780830a26 0x1f1c01287c104e2 0x5c00187cd0f9e 0x41c0c68b3a803f)) (q (w 0x70c01087cf0012 0xc3e6801f0032 0x38438780eb0a26 0x65400b80330f4e) (w 0x944008402f802e 0xd94128403b8246 0x120425e822a807b 0x1f14041851305d2)))) (q (q (q (w 0x70c32d803b007a 0x31a01ec7cd0032 0x11ac1df8049097e 0x444288869d0da6) (w 0xf43e0827119ee 0x1f1c3e48167005e 0x1f4c3e785750cb6 0x7c00c81c30042)) (q (w 0x5c3e680330f4e 0xec014401f8006 0xa60018021004a 0xfd405886311575) (w 0x1bc4587824b0bca 0xa401e857313da 0x1f3401280190386 0x1f1c01987a70006))) (q (q (w 0x5c01087d30cb6 0x6341104025803e 0x48c00881ed04ce 0xc070870f032a) (w 0x7c01080330f4e 0x221a014c017004a 0x99c00483a31b06 0x48c0f680731102)) (q (w 0x1f32017c7c10cb6 0xbc01487c7006a 0x5c010801f004a 0x414440358006) (w 0x1a5c34f80b7040a 0x85c16e82df0ce6 0x33dc63c86f30d3a 0xbc01a80190386)))))) (q (q (q (w 0x59c01287c10052 0xc3e6876b0f92 0x1f4c32d80330f4e 0x600f80170042) (w 0x5e01987a704aa 0x7e00881390475 0x16a010c0830499 0x20c0c8870f053a)) (q (w 0x1f4c2ba80330f4e 0x1f3c016801f0f9a 0x59c000800315a6 0x6440688972803f) (w 0x1f4c01987a70002 0x1f8c3874017802e 0xd740c885130fa6 0x1f3400080830a26))) (w 0x5c01987a70006 0x1f4c2ba801f0f82 0x1f3456987cf005a 0x178006)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033909279),(1,15503671327),(2,129754990026866),(4,118205755318287),(5,14698537099),(6,8043618184635646017659),(7,1080983767537901680),(8,14630740083),(9,131956831371311),(10,132506319536334),(11,131953878056991),(12,1425454),(14,8043483056851655598168),(16,69521536649076477174988914),(19,1753275),(21,8892339570254883971186),(22,999534),(24,1013429775408291867),(25,183),(27,990891985593319539),(28,14630674542),(31,495422350444249102),(32,2564878375396853967686837950728964239877324935),(33,1013393482733314071),(34,1013427576117641239),(38,927841586984575030),(39,132505044361402),(40,16443531378),(41,1085493968732020850),(42,132503769096371),(43,14429413435),(44,72543814300093263236694113),(45,544992735422504985),(46,20272694554780184691110902367072239633),(48,16174669981),(53,510077240679785190596322517007),(54,131952066846832),(55,8892312541508951498783),(56,131956831797370),(57,15436791923),(61,1049437680969285774),(62,968361341395017863),(63,131956832059514),(64,16174653495),(65,1761394),(66,495422350444281870),(68,123709487775768),(69,114363102126219),(71,554660311501097625746096128143),(79,126457662619695),(80,16174776496),(82,72845861233529482191945842),(83,495421800352890894),(84,819754100241612915),(85,6510280784),(87,8188125231),(89,132505715523736),(95,1035941176476123194),(98,69520835524155948460269595),(101,66527433523256),(102,508932599234945041),(103,1892466),(106,132506319429812),(111,16174776495),(116,120960976576587),(121,914333540841504926),(123,132506319274158),(124,1080950779638833182),(126,544983387358937113),(128,126458938499183),(132,1080987069696565344),(133,927825092095434830),(137,132506252435637),(138,8080606252774292971670),(139,126458199982195),(143,129754990018675),(145,15436898419),(147,1085493969133912175),(148,8855473100956516835439),(156,13758324851),(160,927825091356991543),(162,120960977600719),(167,1035951073959657552),(171,120410886217843),(172,129757070352523),(174,1080977170870779934),(176,8154433776309922652310),(183,1008924521615188064),(185,56826413437437135541125235),(186,7718420539),(188,4058747597217511890958),(190,1080987069696835665),(192,123707272380446),(199,783704957156515888),(208,94018043199622),(209,98416089710726),(216,69520872494198690998509615),(217,12550791327),(218,1080990369036755034),(223,927825095786504284),(227,10847144907794660253702),(228,131956831354991),(230,6936818044912748806259),(233,1035941176207597622),(237,4464612022027037368345),(238,837756399827927070),(240,1008908579367706720),(243,1080990366620835894),(246,1085491767493902451),(247,103366241181872),(249,837756400364838942),(250,16376537308),(257,1892539),(259,851280397144834163),(260,1103481976277581939),(261,117655865139280),(262,1013431424676487283),(265,132505849684168),(269,8302021240248841224350),(270,6899902026121064046707),(275,132505849405554),(276,6899902032168378056819),(279,132506252025970),(281,132503298646104),(283,1008908578830794848),(285,8302021235300837572766),(286,119861129666661),(287,132506587889863),(289,8338838110571235770416),(291,120410953343118),(292,132505849766003),(296,1017933926202032302),(299,14831853656),(303,986405980030836833),(305,8892393616749887160434),(318,698121168188039223),(320,72544035688058039569678366),(325,128101225529400),(326,981886983012835344),(328,72543445094993611843182622),(329,4462672367718843864114434370953230),(333,554653359365595252981252947993),(337,14228750536),(343,64987548258139110620332170),(345,16175014092),(358,132505379938511),(360,103366643605651),(361,123709756743895),(363,16175038651),(364,123709890977992),(370,6309281895559110844430),(373,132503232192683),(381,549471593488007194),(384,66196437157192309309825038),(386,132505849700559),(394,120410416038030),(395,132506722042044),(398,120411087560908),(401,132506252435657),(403,933974),(406,936862533691826311),(407,8043600124599483998233),(416,30226244894692669982834698),(478,995415378242396298),(482,12550815914),(497,468430990793433135),(524,508950193568473105),(548,963870386419859479),(549,16174932113),(577,48384350666774),(649,1753174),(653,968387730009702535),(659,62128917250065),(660,12550750362),(663,4538407992325849735185),(669,1859799),(674,6493771860342193995798),(687,1085495068646301872),(699,1035945575999725773),(710,119859250684024),(756,981871590654828571),(769,124806650757288),(796,14430060714),(811,64987400666153976666898570),(842,3350823),(845,4058499894839557218318),(851,66526963695641),(865,1080944184179867760),(923,114363102060679),(931,120410416013459),(948,124259646652605),(969,544997684231733304),(982,16443400377),(1009,544983388365709337),(1018,4538444041465041969177),(1054,131956832059503),(1057,131956831797359),(1061,1035951069798907993),(1064,98531328466168114862940166),(1070,8855473062466563088465),(1071,8855148803293056737310),(1088,16175087818),(1091,16174940336),(1100,16174882992),(1101,517946396499173398),(1108,1008927827197239452),(1121,391858252256043039),(1127,594278926783496221605412077710),(1130,12550815898),(1145,16175038645),(1147,8855364983771751915550),(1150,1035941174596984862),(1152,414381199000559647),(1171,1035947773545898086),(1186,968387732895285383),(1190,16376365243),(1195,102816753819802),(1202,1008893734148317239),(1204,8053899350),(1214,16376496315),(1223,16175087786),(1226,1085491220020134095),(1230,15167873163),(1239,986399381686542483),(1241,932356186828955783),(1242,123709756686490),(1249,936862535503962271),(1271,544965794837291033),(1273,120410483581126),(1290,4464621029226963206169),(1298,15168299213),(1308,927843786075037774),(1316,132506990485703),(1322,1085491219952951431),(1352,544983389170819097),(1409,819708464468508697),(1418,16443400372),(1435,124259512475818),(1456,1080983769819603056),(1477,810742502202261534),(1511,16175136944),(1521,132506319282315),(1532,12550865072),(1541,16376537276),(1548,120410483581070),(1551,126457662529583),(1556,1008923974476701785),(1560,123159664853081),(1561,436899197137412125),(1566,127004197142558),(1569,968361341395034254),(1578,67707889642668919767105558),(1612,120960977592467),(1613,120410483581063),(1625,4243161012903638130719),(1650,8486466127797655748697),(1656,15235260584),(1658,1080963428250927248),(1662,981886983952359454),(1668,981886983549706264),(1670,981886985562972214),(1672,16175128745),(1679,837753100084912186),(1689,1085491767493902508),(1695,8855473062466562695215),(1730,4501415426636164587551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539506 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xcc10d82d3022d 0x7e001800102ce 0x2012c1e70059 0x27bc0e440298322) (w 0xa140008089005a 0xbe00b80030052 0x12423583850681 0x230c17d823d077e)) (q (w 0x32cc2208d851202 0x144c018802d036a 0x5c0008285005e 0x9400f800307a6) (w 0x11200fc0030066 0xbe00081670066 0xc62d981db0e3d 0x21440e386950d61))) (q (q (w 0x32c00d838d03ca 0x3f417087e30232 0x724018871d19ca 0xa40128513005a) (w 0xcc1168083005e 0x6e00f83d30006 0x401980830089 0x6c038401f82ce)) (q (w 0x6e001807f0006 0x5c31f80030041 0x860b380010036 0x9600d8057002d) (w 0x1fcc0a0810b0f25 0x1062017c7ef0fda 0x1c7437e8a9101d2 0x120a018c82d1062)))) (q (q (q (w 0xc41ae829300d6 0xa401784f10326 0x7c00180250a26 0x400d80170c7e) (w 0x64c377401f8042 0x20c289835d0a5e 0x7c3db87b90f56 0x400180330042)) (q (w 0x7e00d80170c7e 0x342402d84a1064d 0x343431f80010322 0x16342ba80170066) (w 0x7c5b08003124e 0x99c2af40178036 0xb640c98393012e 0x295460c89f3028a))) (q (q (w 0x2fc00dc41b0016 0x5c00181670002 0x10c02687b6803f 0x312010c1910066) (w 0x59c00080030316 0x942a281d2804b 0xb460f801904ce 0xc019801f0042)) (q (w 0x59c00080170036 0x86093802c803f 0x5c0008003003e 0x4041598994803f) (w 0x4001804f005a 0x7c0374025802e 0x8200fc017004a 0x7c00b80010006))))) (q (q (q (q (w 0x28e40048300803f 0x56403982af07ea 0x92444085310476 0x4e42d281ed0646) (w 0x59c0918011041a 0x196c00b80010006 0xce40024003803e 0x2041178887001a)) (q (w 0x106c00d8d0d0b4a 0x5c00081670066 0x98a00dc003003e 0x20c27885a50166) (w 0xc00b80010322 0x33c4002800c8043 0x16940408015045e 0xcc00d80211a1a))) (q (q (w 0xc00f80170002 0x189412f87608003 0x169452489f28007 0x772006c3050426) (w 0x7cc0ae40178002 0x42411b401b8002 0x86041820a803f 0x302a012c00111ee)) (q (w 0x294028827319e2 0xa6113802b1a66 0x16cc3ad80010005 0x1d740008757002e) (w 0x61c14840038002 0x110461987250306 0x43a686250a26 0x1d5400b85b30eb6)))) (q (q (q (w 0x43ab875d0006 0x103468f80aa8007 0x91a00bc7cf0de2 0x48c08b8251012a) (w 0x25446789c28057 0x5dc0ba8016805f 0xc6001801782f6 0x1b0a017c3b5005d)) (q (w 0x16dc2b4806d1366 0x55c017801904a2 0x2c019802b0c4a 0x5ec018800b876a) (w 0x212c00e402b8006 0x30c400e40318c4a 0x5ec0bb85b30062 0x5dc02c803902e2))) (q (q (w 0x76001802b02e2 0x5ec0f0800b0059 0x30c40728c548017 0x206411b816f0a26) (w 0x7400581770e32 0x2e00d80038006 0x30c40554017802e 0x5c41e86250037)) (q (w 0x2c0bd817d02ee 0xe001801f0006 0x5dc42f80210ec1 0x2e0018001031a) (w 0x40198c3d0501 0x6e041801a802f 0x6200ec00b0006 0xbc2ba835707c6)))))) (q (q (q (q (q (w 0x1034146870313e6 0x326c361401f87ea 0x15dc00f806d001e 0x741fa885d0116) (w 0x5c0bd80cf0106 0x2e001802d0016 0x3e2d9885d029d 0xcb460c815502d9)) (q (w 0x1b436180ab07ea 0x210c6188095001e 0x5c406780830252 0x2c07c817702f6) (w 0x1d82005c0030002 0xc0058001004a 0x5f40bb801a801f 0xc005800f02f6))) (q (q (w 0x20c61887928017 0x1d5c4b2881d02ee 0x33c40c88170002 0xa2001c0030016) (w 0xb431f8cfd00a6 0x2e00180010e9a 0x144c5c5849b0465 0x2c007c6251a22)) (q (w 0x400180810ec2 0x17a4186805c8017 0x6403080df0e4a 0x112c2dd87550dd2) (w 0x23f43ad83d3001a 0x2043b0800f0cb6 0x2c000874d0006 0x1ec06a808e8017)))) (q (q (q (w 0xc844438899179e 0x3e07b80df04ce 0x14ec0fa8c3104ad 0x204007812300a2) (w 0x2c0bd81770006 0x19444548316802f 0x3c678855d001a 0x5c04085a51a22)) (q (w 0xc005817b02e2 0x23cc26e81be8037 0x204688800f0c06 0xc00b817b02ee) (w 0x2f3a005c01b0016 0x30a460583390516 0x259409180510a76 0x5dc040800f103a))) (q (q (w 0x3e000875702f6 0x2594312829b0a25 0x5dc38c800f019e 0xcc001800b0eae) (w 0x16cc0ee40038002 0x32a005c75d0eb6 0x15d404185130942 0x2c17080010eb6)) (q (w 0x1d843ae81910e0e 0x2e001817f0002 0xfc41258267031d 0x1d6c20d823f110e) (w 0x9f44da400f8002 0x2e2c58a830d045e 0x13c408981f50ca2 0x1200bc5a50102))))) (q (q (q (q (w 0x48c1178b8b19e2 0x1d340078017002a 0x5fc2d280810002 0x226a002c0030016) (w 0xb843a680330892 0x189400087610e0e 0x140018c3d0322 0x83c00c40058002)) (q (w 0x3e116809a8017 0x33d200ac22d0081 0x6cc00c4017845a 0x1ee458185268033) (w 0x5ec37787b1001a 0x43a581770e1a 0x1c32006c0030066 0x1eac1fe81770d4e))) (q (q (w 0x1d2c0bd86ef001a 0xcc00187b10002 0xcbc00180330f7a 0x1cb43d881770e1a) (w 0xcc000874b02e2 0x5fc00240038006 0x40c040058006 0x601980050006)) (q (w 0xf1406184cf006d 0x9a001c0010a52 0x2002c0010106 0xc4c000400d851e) (w 0x2e00580008037 0x200ec14b0001 0x51c000401f8292 0x960a180008043)))) (q (q (q (w 0x2014c13f0001 0xc64000402b860e 0xbe17f8000805b 0x2018c5290001) (w 0x5cc000403597f2 0xe64ab8000806f 0x201dc2d70001 0x26bc000403d85a2)) (q (w 0x10e4be80008083 0x2022c3c50001 0x25340004047839a 0x12e10e80008093) (w 0x2026c2290001 0x2354000404f81e6 0x9e013800080a3 0x2029c1150001))) (q (q (w 0x80c00040198032 0x65f1800080af 0x167c016804f008d 0xcc002800b0246) (w 0x7bc054400b8032 0x15c0054019840e 0x44023c0130017 0x47c2c8802d0082)) (q (w 0xc402880a9005a 0xb417580a08083 0x2bc3ad404f8062 0x106027804080b3) (w 0x10400d80550055 0xb94018401b808e 0xc543f6402b8016 0xac005806300ee))))))) (q (q (q (q (q (w 0xe401a40318eb6 0xc4023c24b0073 0x15600480268063 0xc402a81790015) (w 0x10400d865b0022 0x92c01c80408063 0x2401540318062 0x1d2c023865b004e)) (q (w 0x6e020801b0062 0xf439b81b10109 0x29241f8816100c6 0xacc15182cd022e) (w 0xf241de84770496 0x194432680a1099e 0x444081fb005e 0x48c005898f0b4a))) (q (q (w 0xed432b8b368003 0x4a015c99d003e 0xbe00d800b0002 0x92c02487ad0069) (w 0x1a6c01181610926 0x9c004802b06ea 0x2cdc0d081fb0cb6 0xc74008801d003e)) (q (w 0x44091800b144a 0x2204267803a803b 0x1fd40c9884a8047 0x63438e89ef0bd6) (w 0x10641d182428057 0xac69f86fd07fe 0x2c41687ed12d2 0x9c23e865b0246)))) (q (q (q (w 0x7ec00c80448057 0x6601f80a70496 0x8c00c81c30055 0x48c00580270012) (w 0x74008801f0cb6 0x16400ec01b005e 0x7c00c40238016 0x9c01180110012)) (q (w 0x1d6c0e185bb0036 0x18e200cc00b003a 0x1ef2001c0270006 0xb6c38687b1142a) (w 0x1bbc01a818d0326 0x7ec04280cd0496 0x16ec01380090006 0x1ee401780110016))) (q (q (w 0x643db874b0002 0x601980570036 0x310c001c1a10099 0x4025800b001e) (w 0x32643b480528013 0x3e0088747076a 0xe000804b0005 0xcc000817b0011)) (q (w 0x5c0544009804e 0xb40288037067a 0x2c003807d0066 0x10a00bc0010012) (w 0xcc2d280510412 0x9c0048007002e 0x68c0d08044800f 0x2c312809e8013))))) (q (q (w 0x400380210022 0x13c0094007804e 0x144091800d001e 0xcc005800300ae) (w 0xe00080070a36 0x401480250011 0x1142c8811e8013 0x540d780a9005a)) (q (w 0x5ec0bb894507e2 0x244312810506ea 0x1c019800b0012 0x9c00080030052) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h80 h95 h96 h97 h117 h123 h124 h125 h126 h128 h143
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2539506 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4121,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1037,Z2025,Z2946⟩,⟨Z333,Z1245,(R (R Z2193 u59 59) u171 171),Z3418⟩,⟨Z554,Z1490,(R u126 Z2371 126),Z3915⟩,⟨(R u80 Z814 80),Z1799,Z2680,Z4009⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4145,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1103 82),Z2051,(R u127 (R u123 Z3056 123) 127)⟩,⟨Z353,(R u18 Z1290 18),Z2233,Z3559⟩,⟨Z621,(R u126 (R u96 Z1539 96) 126),(R Z2456 u176 176),Z3937⟩,⟨(R u82 (R u65 Z862 65) 82),Z1850,Z2753,Z4030⟩⟩,⟨⟨(R Z193 u66 66),(R (R Z1177 u95 95) u119 119),Z2076,(R u63 Z3140 63)⟩,⟨(R u65 Z447 65),Z1343,(R Z2297 u173 173),Z3765⟩,⟨Z657,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3957⟩,⟨Z934,(R u34 Z1912 34),Z2859,Z4053⟩⟩,⟨⟨(R Z298 u66 66),Z1214,Z2117,(R u63 Z3244 63)⟩,⟨Z518,Z1404,Z2331,Z3866⟩,⟨(R u80 Z700 80),Z1765,Z2624,(R Z3979 u124 124)⟩,⟨Z970,(R Z1983 u167 167),(R (R Z2907 u119 119) u128 128),(R Z4099 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4126,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u117 Z1053 117),Z2029,(R u123 Z2953 123)⟩,⟨Z340,Z1260,(R u123 Z2199 123),Z3493⟩,⟨Z558,(R (R Z1497 u95 95) u125 125),(R u63 Z2385 63),Z3921⟩,⟨(R u80 Z818 80),(R u34 Z1810 34),(R Z2697 u124 124),(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4149 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),Z2055,(R u127 (R u123 Z3063 123) 127)⟩,⟨(R u80 Z388 80),(R u18 Z1303 18),Z2242,Z3635⟩,⟨Z630,(R u126 Z1546 126),(R (R Z2461 u16 16) u176 176),Z3942⟩,⟨(R u82 Z901 82),Z1867,(R u117 Z2783 117),Z4036⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1181 u95 95) u119 119),Z2088,(R u126 Z3223 126)⟩,⟨Z455,(R (R Z1367 u59 59) u155 155),(R Z2302 u173 173),Z3799⟩,⟨Z663,(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),Z3963⟩,⟨Z941,(R u98 Z1936 98),Z2879,Z4057⟩⟩,⟨⟨Z308,Z1218,(R u34 Z2126 34),(R u63 Z3269 63)⟩,⟨Z530,(R u96 Z1426 96),Z2342,Z3897⟩,⟨(R u80 Z751 80),Z1777,(R u123 Z2634 123),Z3984⟩,⟨(R u82 Z998 82),Z1997,Z2918,Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4131 u124 124),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u117 Z1065 117),Z2040,(R Z2990 u62 62)⟩,⟨Z344,Z1268,(R u123 Z2216 123),Z3500⟩,⟨Z563,Z1508,(R u63 Z2394 63),Z3926⟩,⟨(R u96 (R u80 Z822 80) 96),(R u98 Z1827 98),(R u117 Z2736 117),Z4020⟩⟩,⟨⟨⟨Z146,(R Z4156 u124 124),Z146,Z146⟩,Z1142,Z2060,Z3091⟩,⟨Z406,(R u82 Z1322 82),Z2258,Z3651⟩,⟨Z646,(R u63 Z1571 63),(R (R Z2482 u111 111) u128 128),Z3947⟩,⟨(R u82 Z909 82),(R u117 Z1881 117),(R u126 Z2794 126),Z4041⟩⟩,⟨⟨(R u65 Z233 65),Z1188,Z2097,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z472,(R u123 Z1376 123),Z2320,Z3820⟩,⟨Z667,(R u98 Z1740 98),Z2604,Z3969⟩,⟨Z951,(R u98 Z1948 98),(R Z2883 u184 184),Z4062⟩⟩,⟨⟨Z315,(R u96 Z1225 96),(R u98 Z2151 98),Z3318⟩,⟨Z542,Z1447,(R u126 Z2358 126),Z3902⟩,⟨(R u96 (R u80 Z806 80) 96),Z1782,(R Z2643 u119 119),Z3994⟩,⟨(R u82 Z1008 82),(R (R Z2009 u111 111) u119 119),Z2931,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4137,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1081 18),Z2044,Z3001⟩,⟨Z348,Z1282,Z2228,Z3521⟩,⟨(R (R Z590 u16 16) u140 140),(R u126 (R u96 Z1530 96) 126),(R u63 Z2401 63),Z3931⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),(R (R u117 Z2749 117) u119 119),Z4025⟩⟩,⟨⟨Z174,(R Z1155 u151 151),Z2064,(R (R Z3095 u59 59) u188 188)⟩,⟨(R u65 Z437 65),(R u82 Z1329 82),(R Z2274 u124 124),Z3697⟩,⟨Z652,(R u96 (R u80 Z1646 80) 96),(R u117 Z2525 117),Z3952⟩,⟨(R u82 (R Z916 u66 66) 82),(R u117 Z1894 117),(R u63 Z2823 63),Z4046⟩⟩,⟨⟨Z249,(R Z1204 u32 32),(R Z2111 u97 97),(R u63 Z3236 63)⟩,⟨(R Z510 u66 66),(R Z1388 u95 95),(R Z2327 u125 125),Z3848⟩,⟨Z689,Z1751,(R (R Z2619 u59 59) u179 179),Z3974⟩,⟨Z964,Z1964,Z2898,Z4085⟩⟩,⟨⟨Z329,Z1231,(R u98 Z2163 98),Z3327⟩,⟨Z546,(R Z1471 u157 157),Z2364,Z3909⟩,⟨(R u80 Z810 80),(R Z1793 u97 97),Z2665,Z3998⟩,⟨Z1021,Z2016,(R (R Z2938 u59 59) u185 185),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4122 u124 124),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1046 u53 53),Z2026,Z2947⟩,⟨Z334,Z1247,(R (R Z2195 u59 59) u171 171),Z3488⟩,⟨Z555,(R Z1494 u95 95),(R u126 Z2374 126),(R Z3916 u124 124)⟩,⟨(R u96 (R u80 Z815 80) 96),(R u34 Z1800 34),Z2692,Z4010⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4146,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1107 82),Z2052,(R u127 (R u123 Z3057 123) 127)⟩,⟨(R (R Z377 u16 16) u136 136),(R u18 Z1296 18),Z2235,Z3613⟩,⟨Z622,(R u126 (R u96 Z1541 96) 126),(R (R Z2458 u16 16) u176 176),(R Z3938 u124 124)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,(R (R Z2778 u53 53) u62 62),Z4031⟩⟩,⟨⟨(R u1 Z200 1),(R Z1178 u119 119),Z2077,(R (R Z3149 u53 53) u62 62)⟩,⟨(R u65 Z449 65),(R (R Z1363 u59 59) u155 155),(R Z2298 u173 173),Z3771⟩,⟨Z658,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3958⟩,⟨Z935,(R u34 Z1916 34),Z2865,Z4054⟩⟩,⟨⟨Z300,Z1215,(R u34 Z2119 34),(R u63 Z3245 63)⟩,⟨Z519,Z1414,Z2333,Z3868⟩,⟨(R u80 Z701 80),Z1766,(R u123 Z2628 123),Z3981⟩,⟨(R u18 Z972 18),(R Z1984 u167 167),(R (R Z2909 u119 119) u128 128),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4127,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u117 Z1058 117),Z2030,(R u123 Z2954 123)⟩,⟨Z341,Z1262,(R u123 Z2204 123),Z3495⟩,⟨Z559,(R (R Z1499 u95 95) u125 125),(R u63 Z2388 63),Z3922⟩,⟨(R u96 (R u80 Z819 80) 96),(R u34 Z1811 34),(R Z2699 u124 124),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4150 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1120 82),Z2056,(R (R u123 Z3068 123) u124 124)⟩,⟨(R u80 Z396 80),(R u18 Z1306 18),Z2250,Z3639⟩,⟨Z632,(R u63 Z1566 63),(R u80 Z2474 80),Z3943⟩,⟨(R u82 Z903 82),(R Z1875 u53 53),(R u126 (R u117 Z2787 117) 126),Z4038⟩⟩,⟨⟨(R Z218 u133 133),Z1182,Z2089,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z459,Z1369,Z2307,Z3800⟩,⟨Z664,(R u98 Z1736 98),Z2594,Z3964⟩,⟨Z948,(R u98 Z1937 98),(R Z2880 u184 184),Z4058⟩⟩,⟨⟨Z309,(R u96 Z1222 96),(R u34 Z2128 34),(R u63 Z3270 63)⟩,⟨Z531,(R u96 Z1432 96),Z2344,Z3899⟩,⟨(R u80 Z752 80),Z1778,(R u123 Z2635 123),Z3985⟩,⟨(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),Z2919,Z4107⟩⟩⟩,⟨⟨⟨⟨Z88,Z4133,Z88,Z88⟩,(R u117 Z1069 117),Z2041,(R Z2991 u62 62)⟩,⟨Z345,Z1273,(R Z2218 u111 111),Z3505⟩,⟨Z564,(R u96 Z1527 96),(R u63 Z2396 63),Z3928⟩,⟨(R u96 (R u80 Z823 80) 96),(R u98 Z1828 98),(R u117 Z2745 117),Z4022⟩⟩,⟨⟨⟨Z158,Z4162,Z158,Z158⟩,(R Z1151 u151 151),Z2061,(R (R Z3092 u59 59) u188 188)⟩,⟨(R u1 Z426 1),(R u82 Z1323 82),Z2262,Z3661⟩,⟨Z648,(R u63 Z1572 63),Z2488,Z3949⟩,⟨(R u82 Z910 82),(R u117 Z1886 117),(R u63 Z2811 63),Z4042⟩⟩,⟨⟨(R u65 Z237 65),Z1189,Z2102,(R u63 Z3232 63)⟩,⟨(R Z484 u2 2),Z1381,(R (R Z2323 u111 111) u125 125),Z3823⟩,⟨Z668,(R u98 Z1742 98),Z2613,Z3970⟩,⟨Z960,Z1958,(R Z2884 u184 184),(R Z4063 u124 124)⟩⟩,⟨⟨Z317,(R u96 Z1226 96),(R u98 Z2154 98),Z3319⟩,⟨Z543,Z1465,(R u126 Z2361 126),Z3906⟩,⟨(R u80 Z807 80),Z1789,Z2647,Z3995⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),(R (R Z2933 u59 59) u185 185),(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4138,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1082 18),Z2045,(R u126 Z3010 126)⟩,⟨Z349,Z1285,Z2229,Z3525⟩,⟨Z615,(R u126 Z1533 126),(R u63 Z2402 63),Z3933⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4026⟩⟩,⟨⟨Z176,Z1156,Z2065,(R (R Z3096 u59 59) u188 188)⟩,⟨(R u65 Z440 65),(R u82 Z1332 82),Z2276,Z3704⟩,⟨Z653,(R u96 (R u80 Z1649 80) 96),(R Z2538 u97 97),Z3953⟩,⟨Z917,(R u117 Z1898 117),(R u63 Z2824 63),Z4047⟩⟩,⟨⟨Z261,(R u96 Z1210 96),(R Z2112 u97 97),(R u63 Z3238 63)⟩,⟨(R Z511 u66 66),Z1394,(R (R Z2328 u111 111) u125 125),Z3849⟩,⟨(R (R Z693 u16 16) u142 142),Z1752,(R (R Z2620 u59 59) u179 179),Z3975⟩,⟨Z965,Z1970,Z2901,Z4091⟩⟩,⟨⟨Z330,Z1235,Z2166,Z3328⟩,⟨Z547,(R Z1473 u157 157),(R u126 Z2365 126),Z3911⟩,⟨(R u96 (R u80 Z811 80) 96),(R Z1794 u97 97),Z2670,Z4000⟩,⟨Z1023,Z2019,(R u123 Z2940 123),Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1048 u53 53),Z2027,Z2948⟩,⟨Z335,Z1248,(R (R Z2196 u59 59) u171 171),Z3489⟩,⟨Z556,(R (R Z1495 u95 95) u125 125),(R u126 Z2375 126),Z3918⟩,⟨(R u80 Z816 80),(R u34 Z1801 34),(R Z2694 u124 124),Z4011⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1109 82),Z2053,(R u127 (R u123 Z3061 123) 127)⟩,⟨(R (R Z378 u16 16) u136 136),(R u18 Z1297 18),Z2240,Z3632⟩,⟨Z625,(R u126 (R u96 Z1542 96) 126),(R (R Z2459 u16 16) u176 176),Z3940⟩,⟨(R u82 (R u65 Z866 65) 82),Z1854,(R u126 (R u117 Z2781 117) 126),(R Z4032 u124 124)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1179 u95 95) u119 119),Z2080,(R u126 Z3220 126)⟩,⟨(R u65 Z450 65),(R (R Z1364 u59 59) u155 155),(R Z2299 u173 173),Z3773⟩,⟨Z659,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),(R Z3959 u124 124)⟩,⟨Z937,(R u34 Z1922 34),Z2876,Z4055⟩⟩,⟨⟨Z303,(R u96 Z1216 96),(R u34 Z2122 34),(R u63 Z3246 63)⟩,⟨Z522,(R u96 Z1421 96),Z2336,Z3895⟩,⟨Z722,Z1768,(R u123 Z2629 123),Z3982⟩,⟨(R u18 Z986 18),Z1985,(R (R Z2910 u119 119) u128 128),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4129,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1063,Z2031,(R Z2963 u125 125)⟩,⟨Z342,Z1264,(R u123 Z2210 123),Z3496⟩,⟨Z561,Z1500,(R u63 Z2390 63),Z3923⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 Z1815 34),(R u117 Z2732 117),Z4017⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4154,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2057,Z3085⟩,⟨(R u80 Z399 80),(R u82 Z1316 82),Z2253,Z3641⟩,⟨Z634,(R u63 Z1568 63),(R u80 Z2476 80),Z3944⟩,⟨(R u82 Z906 82),(R Z1877 u53 53),(R u126 (R u117 Z2788 117) 126),Z4039⟩⟩,⟨⟨(R u65 Z231 65),Z1185,Z2091,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z460,(R u123 Z1371 123),Z2309,Z3813⟩,⟨Z665,(R u98 Z1737 98),Z2598,Z3965⟩,⟨Z949,(R u98 Z1942 98),(R Z2881 u184 184),Z4059⟩⟩,⟨⟨Z310,(R u96 Z1223 96),(R u98 Z2145 98),(R u63 Z3272 63)⟩,⟨Z539,(R u96 Z1437 96),Z2356,Z3900⟩,⟨(R (R Z776 u95 95) u111 111),Z1779,Z2636,Z3986⟩,⟨(R u82 Z1000 82),(R Z2006 u111 111),Z2921,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4134,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1070,Z2042,(R u126 Z2997 126)⟩,⟨Z346,Z1274,Z2223,Z3506⟩,⟨Z565,(R u96 Z1528 96),(R u63 Z2398 63),Z3929⟩,⟨(R u80 Z825 80),(R u98 Z1829 98),(R (R (R u117 Z2747 117) u119 119) u125 125),Z4023⟩⟩,⟨⟨⟨Z159,(R Z4163 u124 124),Z159,Z159⟩,(R Z1153 u151 151),Z2062,(R (R Z3093 u59 59) u188 188)⟩,⟨(R Z429 u137 137),(R u82 Z1325 82),Z2267,Z3665⟩,⟨Z650,(R u63 Z1573 63),(R Z2511 u53 53),Z3950⟩,⟨(R u82 Z912 82),(R u117 Z1892 117),(R u63 Z2814 63),Z4043⟩⟩,⟨⟨(R u65 Z238 65),Z1192,Z2103,(R u63 Z3234 63)⟩,⟨(R Z506 u66 66),(R u123 Z1383 123),(R (R Z2325 u111 111) u125 125),Z3842⟩,⟨Z669,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2615 u59 59) u179 179),Z3971⟩,⟨Z961,Z1959,(R Z2885 u184 184),Z4079⟩⟩,⟨⟨Z318,Z1227,(R u98 Z2157 98),Z3324⟩,⟨Z544,(R Z1469 u157 157),Z2362,Z3907⟩,⟨(R u80 Z808 80),Z1790,Z2652,Z3996⟩,⟨(R u82 Z1010 82),Z2011,(R (R Z2934 u59 59) u185 185),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4139 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1083 18),Z2046,(R Z3015 u124 124)⟩,⟨Z350,Z1286,Z2230,Z3546⟩,⟨Z618,(R u126 Z1535 126),Z2435,Z3934⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),(R (R u117 Z2751 117) u125 125),Z4027⟩⟩,⟨⟨(R Z188 u66 66),Z1158,Z2067,(R u63 Z3136 63)⟩,⟨(R u65 Z443 65),Z1337,Z2282,Z3706⟩,⟨Z654,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u34 (R u18 Z2551 18) 34),Z3954⟩,⟨Z922,(R Z1900 u97 97),(R u63 Z2826 63),(R Z4048 u124 124)⟩⟩,⟨⟨Z262,Z1212,(R Z2114 u97 97),(R u63 Z3239 63)⟩,⟨Z512,Z1398,Z2329,Z3854⟩,⟨(R (R Z694 u16 16) u142 142),Z1763,(R u123 Z2622 123),Z3977⟩,⟨Z966,(R Z1979 u167 167),Z2904,Z4095⟩⟩,⟨⟨Z331,Z1236,Z2170,Z3412⟩,⟨Z550,Z1478,(R u126 Z2367 126),Z3912⟩,⟨(R u80 Z812 80),(R Z1795 u97 97),Z2671,Z4004⟩,⟨Z1025,Z2020,(R u123 Z2941 123),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,Z2028,(R u123 Z2952 123)⟩,⟨Z336,Z1251,Z2198,Z3491⟩,⟨Z557,(R (R Z1496 u95 95) u125 125),Z2377,Z3919⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z1802 34),(R Z2695 u124 124),Z4012⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1113 82),Z2054,(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u80 Z387 80),(R u18 Z1299 18),Z2241,Z3633⟩,⟨Z628,(R u126 Z1545 126),(R (R Z2460 u16 16) u176 176),Z3941⟩,⟨(R u18 (R Z900 u2 2) 18),Z1856,(R u117 Z2782 117),Z4034⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1180 u95 95) u119 119),Z2083,(R u126 Z3221 126)⟩,⟨(R u65 Z452 65),(R (R Z1366 u59 59) u155 155),(R Z2300 u173 173),Z3774⟩,⟨Z660,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3962⟩,⟨Z940,(R u98 Z1932 98),Z2877,Z4056⟩⟩,⟨⟨Z307,(R u96 Z1217 96),(R u34 Z2125 34),(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z525,(R u96 Z1425 96),Z2338,Z3896⟩,⟨Z724,Z1769,Z2630,Z3983⟩,⟨(R u82 Z997 82),Z1988,Z2912,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u117 Z1064 117),Z2039,Z2965⟩,⟨Z343,Z1267,(R u123 Z2212 123),Z3498⟩,⟨Z562,Z1506,(R u63 Z2392 63),Z3924⟩,⟨(R u80 Z821 80),(R u98 Z1826 98),(R u117 Z2733 117),Z4018⟩⟩,⟨⟨⟨Z139,Z4155,Z139,Z139⟩,Z1130,Z2059,Z3087⟩,⟨Z402,(R u82 Z1319 82),Z2254,Z3642⟩,⟨Z645,(R u63 Z1569 63),(R u80 Z2479 80),Z3945⟩,⟨(R u82 Z907 82),Z1880,(R u126 Z2793 126),Z4040⟩⟩,⟨⟨(R u65 Z232 65),Z1186,Z2096,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z471,Z1375,Z2311,Z3818⟩,⟨Z666,(R u98 Z1739 98),Z2600,Z3967⟩,⟨Z950,(R u98 Z1943 98),(R Z2882 u184 184),Z4061⟩⟩,⟨⟨Z314,Z1224,(R u98 Z2148 98),Z3317⟩,⟨Z541,(R Z1444 u124 124),Z2357,Z3901⟩,⟨(R u80 Z805 80),Z1781,(R u123 Z2640 123),Z3993⟩,⟨(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),Z2922,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4135,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),Z2043,(R u126 Z2998 126)⟩,⟨Z347,Z1280,Z2224,Z3517⟩,⟨(R (R Z588 u16 16) u140 140),(R u96 Z1529 96),(R u63 Z2399 63),Z3930⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),(R (R (R u117 Z2748 117) u119 119) u125 125),Z4024⟩⟩,⟨⟨⟨Z173,(R Z4165 u124 124),Z173,Z173⟩,(R Z1154 u151 151),Z2063,(R (R Z3094 u59 59) u188 188)⟩,⟨(R u65 Z434 65),(R u82 Z1328 82),(R Z2273 u124 124),Z3670⟩,⟨Z651,(R u96 (R u80 Z1644 80) 96),(R Z2513 u53 53),Z3951⟩,⟨(R u82 Z914 82),Z1893,(R u63 Z2815 63),Z4044⟩⟩,⟨⟨(R u65 Z239 65),Z1201,Z2109,(R u63 Z3235 63)⟩,⟨(R Z507 u66 66),(R u123 Z1387 123),(R (R Z2326 u111 111) u125 125),Z3847⟩,⟨Z671,Z1746,(R (R Z2616 u59 59) u179 179),Z3972⟩,⟨Z962,Z1961,Z2897,Z4081⟩⟩,⟨⟨Z320,(R u96 Z1228 96),(R u98 Z2160 98),Z3325⟩,⟨Z545,(R Z1470 u157 157),(R u126 Z2363 126),Z3908⟩,⟨(R u96 (R u80 Z809 80) 96),Z1791,Z2653,Z3997⟩,⟨(R u82 Z1011 82),Z2015,(R (R Z2935 u59 59) u185 185),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1089 18),Z2047,(R u127 (R u123 Z3055 123) 127)⟩,⟨Z351,Z1288,Z2231,Z3553⟩,⟨Z620,(R u126 Z1536 126),Z2446,Z3936⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4028⟩⟩,⟨⟨(R Z189 u66 66),Z1161,Z2070,(R u63 Z3137 63)⟩,⟨(R u65 Z446 65),Z1341,Z2284,Z3756⟩,⟨Z656,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3955⟩,⟨Z926,(R u34 Z1910 34),(R Z2829 u53 53),Z4051⟩⟩,⟨⟨(R Z296 u66 66),(R u96 Z1213 96),(R Z2115 u97 97),(R u63 Z3240 63)⟩,⟨Z513,Z1403,Z2330,Z3865⟩,⟨(R (R Z695 u16 16) u142 142),Z1764,Z2623,Z3978⟩,⟨Z967,(R Z1982 u167 167),(R (R Z2906 u119 119) u128 128),Z4097⟩⟩,⟨⟨Z332,Z1242,(R (R Z2191 u59 59) u171 171),Z3417⟩,⟨Z551,Z1481,(R u126 Z2369 126),Z3914⟩,⟨(R u96 (R u80 Z813 80) 96),(R Z1796 u97 97),Z2679,Z4006⟩,⟨Z1026,Z2021,(R u123 Z2942 123),Z4120⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
