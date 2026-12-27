import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2577890 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279062) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094042157) (lf 50033618231379) (lf 3195139)) (node (lf 1171591) (lf 16443187381) (lf 999919527894007962) (lf 3195205)) (node (lf 12416393353) (lf 1548349) (lf 57731273252903) (lf 123154966773776)) (node (lf 15101075609) (lf 12027736542807803314182) (lf 68727597867123) (lf 917539))) (node (node (node (lf 4764917767) (lf 133055940280416) (lf 4764917767) (lf 4764917767)) (lf 11409866894) (lf 7852466261) (lf 3277077)) (node (lf 5570256915) (lf 100617260679318) (lf 123709890978005) (lf 3490135)) (node (lf 120407060603027) (lf 106115557187741) (lf 108807456308923179341512744) (lf 15369175064)) (node (lf 1384611) (lf 13490512009) (lf 9150688575524852891828) (lf 12214730806))) (node (node (node (lf 1006739467) (lf 138553901154406) (lf 1006739467) (lf 1006739467)) (lf 32439284424723) (lf 1777753) (lf 3195173)) (node (lf 99516339626131) (lf 106115288719529) (lf 8265136760400524181660) (lf 3342691)) (node (lf 12684861589) (lf 35738222010417) (lf 68727060930637) (lf 138548935098396)) (node (lf 15503646887) (lf 7315529805) (lf 1153058410180968632) (lf 13087801408))) (node (node (lf 918828892453707914) (lf 8929061901273753084066) (lf 1117012018828214424) (lf 3424567)) (node (lf 87421443301511) (lf 9150449853405433495704) (lf 1859683) (lf 3539321)) (node (lf 12953313437) (lf 1630403) (lf 7584161841) (lf 12214255651)) (node (lf 15637815465) (lf 122059750981774) (lf 139104664395965) (lf 15436636262)))) (node (node (node (node (lf 1597575) (lf 14630559834) (lf 1597575) (lf 1597575)) (lf 11879686315) (lf 133605361361107) (lf 3293443)) (node (lf 10035389090457605750796) (lf 1499191) (lf 68725987057755) (lf 3342661)) (node (lf 50029859676187) (lf 68723839311931) (lf 128108608643239) (lf 9664593936)) (node (lf 1008911880251703440) (lf 1035937878814244998) (lf 112434528969722038816768052) (lf 16644333688))) (node (node (node (lf 10134610055) (lf 868453) (lf 10134610055) (lf 10134610055)) (lf 62126769446953) (lf 14564368595) (lf 3490073)) (node (lf 14161191059) (lf 35737953558553) (lf 139103053766869) (lf 3490139)) (node (lf 102815008776339) (lf 103916399599773) (lf 1049465172316979368) (lf 138548666662936)) (node (lf 1482921) (lf 8560262142083443769480) (lf 66528305946681) (lf 13087752250))) (node (node (node (lf 5033385995) (lf 16912449642) (lf 5033385995) (lf 5033385995)) (lf 92487031319405306755432466) (lf 66526963769431) (lf 3326245)) (node (lf 1237015) (lf 136901614297257) (lf 15101321375) (lf 3309935)) (node (lf 1288046537603203086) (lf 106115557171377) (lf 139104127393965) (lf 105563719991326)) (node (lf 1384489) (lf 15906480331) (lf 2072701) (lf 12885729344))) (node (node (lf 1215980696489771014) (lf 4094074931) (lf 1558296054712647754) (lf 3359035)) (node (lf 100615985488007) (lf 1414163272303001642) (lf 1089996469384528034) (lf 3391869)) (node (lf 15100797081) (lf 630857) (lf 1666395641519816786) (lf 12885426211)) (node (lf 58827831877675) (lf 62128917192781) (lf 1153060608667254972) (lf 1597552)))) (node (node (node (node (lf 1335443) (lf 14630649946) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 1089990970819895490) (lf 3449251)) (node (lf 7674638247921714299016) (lf 101717107957927) (lf 51133398229021) (lf 3342667)) (node (lf 32437673615371) (lf 68723570860077) (lf 127558852821158) (lf 10939990040)) (node (lf 417827) (lf 7047028807) (lf 136905641320661) (lf 105565330604086))) (node (node (node (lf 13355901063) (lf 16242221170) (lf 13355901063) (lf 13355901063)) (lf 11879686289) (lf 16443449557) (lf 3490077)) (node (lf 12013756563) (lf 66524816023605) (lf 139103053766813) (lf 3375457)) (node (lf 120409073901723) (lf 139101174472885) (lf 59930564976683) (lf 105563585773596)) (node (lf 1026919682631073954) (lf 14698520779) (lf 13872496542763149099064) (lf 12483076154))) (node (node (node (lf 11476787339) (lf 136355683172466) (lf 11476787339) (lf 11476787339)) (lf 102816485367955) (lf 66526426882073) (lf 3326251)) (node (lf 47830433718279) (lf 136901614280857) (lf 1843297) (lf 3539315)) (node (lf 10671579279) (lf 12953526449) (lf 925803) (lf 123155906297886)) (node (lf 3825606697) (lf 15906480269) (lf 1711436585662906428) (lf 12885819456))) (node (node (lf 10671497359) (lf 7852204085) (lf 122610379350227) (lf 3350935)) (node (lf 819742003801809030) (lf 103916399648939) (lf 958565) (lf 3383707)) (node (lf 10537345169) (lf 1679561) (lf 134706483716307) (lf 1335382)) (node (lf 11611234443) (lf 12396716473473078755400) (lf 17249050849) (lf 16913031292)))) (node (node (node (node (lf 2617319431) (lf 15369764960) (lf 2617319431) (lf 2617319431)) (lf 11476983951) (lf 1744981) (lf 3383707)) (node (lf 3422724115) (lf 101167352135846) (lf 68725987057741) (lf 3342675)) (node (lf 87421711769747) (lf 68723839311901) (lf 127008761233574) (lf 13087473688)) (node (lf 1466531) (lf 7047028745) (lf 139104933028053) (lf 123157516910646))) (node (node (node (lf 756688309946753158) (lf 16913309820) (lf 756688309946753158) (lf 756688309946753158)) (lf 864788446778294416) (lf 1540279456911474758) (lf 3440927)) (node (lf 1220629) (lf 94300641436780481642561560) (lf 123709890863261) (lf 3490145)) (node (lf 8043492070650799079562) (lf 139100905906333) (lf 1941613) (lf 10469851164)) (node (lf 11342766215) (lf 1679437) (lf 136905641107641) (lf 12483166266))) (node (node (lf 13624500363) (lf 133603213631667) (lf 136904298930377) (lf 3309875)) (node (lf 30238650327047) (lf 136901614182553) (lf 193520556769360) (lf 3375481)) (node (lf 87421577519247) (lf 581699) (lf 7584194665) (lf 10604118046)) (node (lf 11879653543) (lf 13624729743) (lf 141304224719037) (lf 1597526))) (node (node (lf 10671480971) (lf 12685058227) (lf 120410684874907) (lf 3506497)) (node (lf 10330573028832560988180) (lf 103366643826858) (lf 2007269) (lf 102264245534736)) (node (lf 15100780689) (lf 1876173) (lf 134156727894194) (lf 15033720928)) (node (lf 1417261) (lf 14027399313) (lf 17248821441) (lf 1876054))))) (node (node (node (node (node (lf 1138823) (lf 16643981398) (lf 1138823) (lf 1138823)) (lf 3288702989) (lf 63228026216531) (lf 3227907)) (node (lf 1302671) (lf 12685058197) (lf 1810525) (lf 3227973)) (node (lf 7969822186296669536392) (lf 35738222026805) (lf 6913024071) (lf 15369109520)) (node (lf 864778000343957648) (lf 15503794375) (lf 66528306159701) (lf 1335408))) (node (node (node (lf 4765048839) (lf 136354475212896) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 5973385237) (lf 3293461)) (node (lf 5570453523) (lf 1515577) (lf 123709890977997) (lf 3539287)) (node (lf 102814874558603) (lf 139101174472891) (lf 136904835915977) (lf 10201415704)) (node (lf 1417379) (lf 15638077641) (lf 9298262528114529304756) (lf 136351656640566))) (node (node (node (lf 2885787659) (lf 917610) (lf 2885787659) (lf 2885787659)) (lf 63225878470707) (lf 53332287348821) (lf 3227941)) (node (lf 117108525703317) (lf 106115288719513) (lf 9298167940976408625308) (lf 3309929)) (node (lf 14832607389) (lf 175926223011896) (lf 68727060930605) (lf 10940039198)) (node (lf 15503515783) (lf 5436448781) (lf 1153058410180837560) (lf 12885606464))) (node (node (lf 1171471) (lf 8929043885775664726162) (lf 1794139) (lf 3506487)) (node (lf 100615985504407) (lf 9150449853405299277976) (lf 63229100089443) (lf 3187075)) (node (lf 15100797085) (lf 1663171) (lf 7583965233) (lf 12215148598)) (node (lf 15637881001) (lf 122059750949006) (lf 1153060609204256988) (lf 868419)))) (node (node (node (node (lf 1204363) (lf 15369715802) (lf 1204363) (lf 1204363)) (lf 12684992683) (lf 120410819158163) (lf 3318163)) (node (lf 9731956873) (lf 1396146674501828630) (lf 53332555816989) (lf 3211591)) (node (lf 50031738724379) (lf 33539064504349) (lf 128108608413863) (lf 136349106503696)) (node (lf 1008911880117485712) (lf 1646665) (lf 112434676543674628493180980) (lf 16912449571))) (node (node (node (lf 11208351879) (lf 1876074) (lf 11208351879) (lf 11208351879)) (lf 62126769446929) (lf 14832804051) (lf 3522841)) (node (lf 10403111059) (lf 66524816023607) (lf 121510733455517) (lf 3539291)) (node (lf 120407194820755) (lf 139100906021037) (lf 1117020815994978472) (lf 86871887822876)) (node (lf 1482925) (lf 1663051) (lf 1693419988130267224) (lf 12482953274))) (node (node (node (lf 5033517067) (lf 16241279088) (lf 5033517067) (lf 5033517067)) (lf 102816619602099) (lf 53332287348761) (lf 3162407)) (node (lf 17044108140563) (lf 136901614297241) (lf 1827035) (lf 3359091)) (node (lf 157232243359766) (lf 12953559217) (lf 138554371768524) (lf 13087522846)) (node (lf 3288670247) (lf 14832771277) (lf 68727329235005) (lf 15369502784))) (node (node (lf 9731956875) (lf 7852171315) (lf 1558296054712647706) (lf 3391803)) (node (lf 711652314142883974) (lf 1414163272303001626) (lf 827491) (lf 3416479)) (node (lf 12953313425) (lf 11953940565911115726914) (lf 1666395641519816754) (lf 12886237248)) (node (lf 58827831861259) (lf 53331750395921) (lf 2105567) (lf 16241942642)))) (node (node (node (node (lf 1597587) (lf 136354072559706) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 981901281160872082) (lf 3482023)) (node (lf 1204243) (lf 101717107957911) (lf 68725718605853) (lf 3211601)) (node (lf 50029859659787) (lf 68723570860061) (lf 1044962122311188646) (lf 100065759117336)) (node (lf 811043) (lf 5973352521) (lf 136905641320629) (lf 13087719478))) (node (node (node (lf 13356032135) (lf 16643981413) (lf 13356032135) (lf 13356032135)) (lf 12953460905) (lf 14564368533) (lf 3522845)) (node (lf 14161240211) (lf 35737953443865) (lf 139103322218709) (lf 3408225)) (node (lf 120409073868947) (lf 106115557073053) (lf 7181459531) (lf 10469687324)) (node (lf 1368103) (lf 13758980235) (lf 1693419987324829752) (lf 15369453626))) (node (node (node (lf 13624270987) (lf 138554706460786) (lf 13624270987) (lf 13624270987)) (lf 133603213615283) (lf 66526963769369) (lf 3211569)) (node (lf 47832447000599) (lf 106115288604825) (lf 1585320401323098192) (lf 3309941)) (node (lf 10671546511) (lf 17248559289) (lf 925799) (lf 15369224222)) (node (lf 3288670217) (lf 8707854109071898132620) (lf 1711436585126035516) (lf 136352327729216))) (node (node (lf 10671497359) (lf 4094074901) (lf 121510733439179) (lf 3375425)) (node (lf 819742003734659206) (lf 103916399648923) (lf 1876195) (lf 86871082516496)) (node (lf 12953297049) (lf 1745097) (lf 134706483716275) (lf 14630469667)) (node (lf 102815948431499) (lf 15101206733) (lf 17249050817) (lf 14630469718)))) (node (node (node (node (lf 1543626759) (lf 126458870415456) (lf 1543626759) (lf 1543626759)) (lf 11812552870) (lf 5973385299) (lf 3244303)) (node (lf 5570207763) (lf 101167352135830) (lf 53332555702301) (lf 3359063)) (node (lf 87421711769739) (lf 68723570745373) (lf 1908841) (lf 10201251864)) (node (lf 1859747) (lf 14027399367) (lf 139104933028021) (lf 12214640694))) (node (node (node (lf 900812294115631238) (lf 15435907174) (lf 900812294115631238) (lf 900812294115631238)) (lf 1466419) (lf 1540279456911474710) (lf 3490079)) (node (lf 10182981059645284720658) (lf 106115288719541) (lf 139103322218653) (lf 3514795)) (node (lf 1286173) (lf 9298023808194401697964) (lf 68727060930667) (lf 10469900316)) (node (lf 15503532199) (lf 5436448843) (lf 141303956185273) (lf 133053390143546))) (node (node (lf 1155085) (lf 133602945163411) (lf 136904298930329) (lf 3326259)) (node (lf 47832447049751) (lf 7084382990303170461848) (lf 17248821469) (lf 3424633)) (node (lf 999886538786652302) (lf 614467) (lf 7584194641) (lf 133051511095326)) (node (lf 12416524455) (lf 14966907023) (lf 141304224522429) (lf 14631329882))) (node (node (lf 1171595) (lf 12148170901) (lf 999920078253867210) (lf 3522881)) (node (lf 10330573028832560988168) (lf 103366643826842) (lf 1892455) (lf 105562780467216)) (node (lf 15101075613) (lf 1876181) (lf 134156727763122) (lf 15436374118)) (node (lf 3288703019) (lf 15101206673) (lf 1157563659344150720) (lf 15435874390))))) (node (node (node (node (node (lf 1204359) (lf 16912449622) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 50033618214931) (lf 3260675)) (node (lf 1187857) (lf 16443220149) (lf 53332555817045) (lf 3260741)) (node (lf 1269787) (lf 35738222026797) (lf 6912794663) (lf 126453501706256)) (node (lf 1008893188419813520) (lf 13490512007) (lf 68727597867093) (lf 16241680498))) (node (node (node (lf 9597689991) (lf 138553498501216) (lf 9597689991) (lf 9597689991)) (lf 62126769446957) (lf 6241820693) (lf 3375385)) (node (lf 10134659219) (lf 35737953558581) (lf 139103322218715) (lf 3359067)) (node (lf 120407060603019) (lf 103916399665309) (lf 136904835915945) (lf 10201464856)) (node (lf 1482915) (lf 15638143177) (lf 9298276040562678857908) (lf 138550679928886))) (node (node (node (lf 1812062219) (lf 16241279082) (lf 1812062219) (lf 1812062219)) (lf 63225610002451) (lf 48934106603545) (lf 3260709)) (node (lf 954862087250813074) (lf 136902151184567) (lf 15101321435) (lf 3309933)) (node (lf 8117414155484147122316) (lf 175926223011888) (lf 68726792233005) (lf 100066161770526)) (node (lf 127005875298439) (lf 14027432139) (lf 1121530463204868280) (lf 119859653066816))) (node (node (lf 17043571204107) (lf 8929061900174174208146) (lf 51133398278171) (lf 3522871)) (node (lf 100615582834823) (lf 1531963) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 10671562897) (lf 1728707) (lf 1990771) (lf 12482723875)) (node (lf 15637749897) (lf 122059348295822) (lf 1153060609204256956) (lf 1597546)))) (node (node (node (node (lf 1335435) (lf 126458467762266) (lf 1335435) (lf 1335435)) (lf 15906218155) (lf 133604958691475) (lf 3326211)) (node (lf 114910844559497) (lf 1396146674501730326) (lf 51133398294557) (lf 3342663)) (node (lf 32437673615379) (lf 68723570860085) (lf 127008828350631) (lf 138548129792016)) (node (lf 319523) (lf 5436416071) (lf 112434676557187076642734132) (lf 16912769148))) (node (node (node (lf 13355835527) (lf 917605) (lf 13355835527) (lf 13355835527)) (lf 11216124826914660876304) (lf 16443416787) (lf 3244315)) (node (lf 12013723795) (lf 66524279136281) (lf 139103053766861) (lf 3244381)) (node (lf 102815008776331) (lf 139100906021021) (lf 7315742795) (lf 100066027552796)) (node (lf 1876141) (lf 58829979623499) (lf 1693419988130267192) (lf 119859250413626))) (node (node (node (lf 11476770955) (lf 16643981424) (lf 11476770955) (lf 11476770955)) (lf 100617462112403) (lf 66526426882121) (lf 3309863)) (node (lf 30238650343447) (lf 106115288703129) (lf 14967070879) (lf 3391859)) (node (lf 157232243359758) (lf 141300197728433) (lf 130307430383788) (lf 10603905054)) (node (lf 3825541159) (lf 15906513101) (lf 1711436585663037532) (lf 126456722931776))) (node (node (lf 9731956871) (lf 4094107701) (lf 1558296054712582170) (lf 3506491)) (node (lf 819742003801809042) (lf 1414163272302936090) (lf 860261) (lf 3506557)) (node (lf 15100797073) (lf 1646787) (lf 1666395641519685682) (lf 1597603)) (node (lf 10994736873683535806474) (lf 53331750363153) (lf 2097374) (lf 16643981379)))) (node (node (node (node (lf 873787397950750854) (lf 138553095848026) (lf 873787397950750854) (lf 873787397950750854)) (lf 15906218125) (lf 1089987672217763986) (lf 3514795)) (node (lf 1543675923) (lf 101717107859607) (lf 68725987057749) (lf 3277139)) (node (lf 50031738740763) (lf 68723839311925) (lf 1044962122311188646) (lf 102264782405656)) (node (lf 1368227) (lf 7047094345) (lf 139104664576213) (lf 12214517814))) (node (node (node (lf 7305658333200028598407) (lf 16644874360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653521) (lf 16443482325) (lf 3359007)) (node (lf 14161436819) (lf 66524816023577) (lf 123709890928797) (lf 3440993)) (node (lf 120409073868939) (lf 139101174472877) (lf 7181459499) (lf 119857237147676)) (node (lf 10847144904496058220550) (lf 14698504331) (lf 141303956283577) (lf 126456320278586))) (node (node (node (lf 11476885643) (lf 138555109113976) (lf 11476885643) (lf 11476885643)) (lf 133602810945683) (lf 136904298930389) (lf 3162419)) (node (lf 30238650327059) (lf 136902151184553) (lf 193520556802136) (lf 3342709)) (node (lf 14966579351) (lf 17248559281) (lf 876647) (lf 126454441230366)) (node (lf 7046897705) (lf 14027415751) (lf 141304224719085) (lf 138551351017536))) (node (node (lf 1187983) (lf 7852236853) (lf 121510733439131) (lf 3408193)) (node (lf 1253401) (lf 103916399583387) (lf 1908965) (lf 10939924496)) (node (lf 15100780697) (lf 1876169) (lf 133605898215603) (lf 14631067738)) (node (lf 12550758539) (lf 14027432081) (lf 17249018081) (lf 15033172054)))) (node (node (node (node (lf 2617368583) (lf 15033253984) (lf 2617368583) (lf 2617368583)) (lf 11812552846) (lf 6241820755) (lf 3457297)) (node (lf 1812127763) (lf 828762948696850582) (lf 68725987057693) (lf 3408215)) (node (lf 102815008792731) (lf 106115557187765) (lf 66528037642343) (lf 119856968712216)) (node (lf 434221) (lf 14564270279) (lf 139104664330421) (lf 15369420854))) (node (node (node (lf 900812294652502150) (lf 15435956326) (lf 900812294652502150) (lf 900812294652502150)) (lf 32439284441139) (lf 1540279456911376406) (lf 3522847)) (node (lf 10182981059645553156114) (lf 101717107974297) (lf 139103053717661) (lf 3539297)) (node (lf 10478164998020038606868) (lf 9298023808193998979228) (lf 68726792478797) (lf 133051376877596)) (node (lf 127005875314855) (lf 6241755211) (lf 136904835801273) (lf 136351925076026))) (node (node (lf 42333143965709) (lf 133603213598867) (lf 136903761928345) (lf 3359031)) (node (lf 87421443301523) (lf 9150449853405433594008) (lf 17248821457) (lf 3449251)) (node (lf 10671595673) (lf 680003) (lf 7584194609) (lf 136350046027806)) (node (lf 15637749927) (lf 122059750981830) (lf 139104664527069) (lf 15033983072))) (node (node (lf 10671480967) (lf 16443154611) (lf 999920078253867162) (lf 3547567)) (node (lf 12416393367) (lf 103366643761306) (lf 7047274567) (lf 13087408144)) (node (lf 12953264273) (lf 1026937276964864194) (lf 133605831098546) (lf 868387)) (node (lf 4094009387) (lf 1008921229187940496) (lf 3162371) (lf 868438))))) (node (node (node (node (node (lf 1335431) (lf 123159932829786) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 102158438020455122562727954) (lf 3285391)) (node (lf 44533509398537) (lf 9002857885867424759956) (lf 53332555817037) (lf 3293509)) (node (lf 32437673631771) (lf 35738222026781) (lf 128108608643271) (lf 9664544784)) (node (lf 1008911880251736208) (lf 15503777927) (lf 68727597867061) (lf 16643981347))) (node (node (node (lf 13355786375) (lf 15436914790) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 7852433429) (lf 3424537)) (node (lf 12013707411) (lf 35737953558569) (lf 123709890977949) (lf 3391835)) (node (lf 120409073885339) (lf 139100906021045) (lf 136904835670185) (lf 136349643374616)) (node (lf 1417385) (lf 15638012041) (lf 2039929) (lf 105565599039546))) (node (node (node (lf 2885902347) (lf 16643981418) (lf 2885902347) (lf 2885902347)) (lf 92487031301390908245950482) (lf 53332287348809) (lf 3309861)) (node (lf 954862087519248530) (lf 101717107875993) (lf 1843423) (lf 3285391)) (node (lf 1302559) (lf 175926222979120) (lf 110016382146554406048989228) (lf 102265185058846)) (node (lf 8486322021408760414342) (lf 14832738507) (lf 1153058409375531192) (lf 123158187999296))) (node (node (lf 17043571204103) (lf 1482805) (lf 51133398212635) (lf 3211577)) (node (lf 100615985488019) (lf 33539064487963) (lf 1035953273856082082) (lf 3375485)) (node (lf 12953313433) (lf 1859779) (lf 64329148424243) (lf 12483584058)) (node (lf 1400875) (lf 1712209) (lf 1153060609204125884) (lf 917571)))) (node (node (node (node (lf 1597579) (lf 14630600794) (lf 1597579) (lf 1597579)) (lf 12685025453) (lf 133605361344659) (lf 3350935)) (node (lf 14027202705) (lf 1396146124410372118) (lf 68725718605901) (lf 3162443)) (node (lf 50029859659795) (lf 33539064438813) (lf 127558852821190) (lf 86871619387416)) (node (lf 352291) (lf 5973286983) (lf 139104933028083) (lf 102266795671606))) (node (node (node (lf 11208417415) (lf 1876080) (lf 11208417415) (lf 11208417415)) (lf 12953460909) (lf 14832836821) (lf 3391773)) (node (lf 14161207443) (lf 35737953542169) (lf 121510733389981) (lf 3318163)) (node (lf 120407194820747) (lf 106115557138589) (lf 7315742763) (lf 102265050841116)) (node (lf 1876149) (lf 12175328511995280900106) (lf 1693419988130136120) (lf 123157785346106))) (node (node (node (lf 10403045515) (lf 16912449648) (lf 10403045515) (lf 10403045515)) (lf 133602945179827) (lf 48934106505241) (lf 3244331)) (node (lf 47830836387863) (lf 136902151184565) (lf 1826975) (lf 3506547)) (node (lf 157232243326990) (lf 17248559293) (lf 1135037413527748780) (lf 119857371365406)) (node (lf 7046766631) (lf 15906611405) (lf 1711436585663037500) (lf 12885770304))) (node (node (lf 9731956871) (lf 3825639445) (lf 1558295504352788506) (lf 3522875)) (node (lf 819738705199775878) (lf 1414162721943142426) (lf 893029) (lf 3539325)) (node (lf 15101075615) (lf 1745091) (lf 1666395090623021106) (lf 704547)) (node (lf 12550774955) (lf 62128917192721) (lf 17249050873) (lf 16644595832)))) (node (node (node (node (lf 1006706695) (lf 15033213024) (lf 1006706695) (lf 1006706695)) (lf 11879669927) (lf 1089990970752647314) (lf 3547567)) (node (lf 1812111379) (lf 100617327796375) (lf 53332555767837) (lf 3293523)) (node (lf 85232590957988797898440714) (lf 68723839311917) (lf 127558852591782) (lf 105563317338136)) (node (lf 1400995) (lf 5436416009) (lf 139104664576181) (lf 119858981978166))) (node (node (node (lf 22541666230281) (lf 16912449637) (lf 22541666230281) (lf 22541666230281)) (lf 12953460881) (lf 9003002018649834406036) (lf 3408159)) (node (lf 7748434236364146507923) (lf 66524279021593) (lf 139103322218701) (lf 3473761)) (node (lf 6862900449933387776138) (lf 139101174472861) (lf 7181262891) (lf 123155772080156)) (node (lf 12282306727) (lf 981896882577490058) (lf 136905641238713) (lf 12483117114))) (node (node (lf 13624369291) (lf 102816619585683) (lf 136903762026649) (lf 3277107)) (node (lf 47830836371475) (lf 136902151184537) (lf 193520556802128) (lf 3252619)) (node (lf 14966579343) (lf 1153027620096901296) (lf 201218144944230) (lf 10604068894)) (node (lf 7046766601) (lf 14027382927) (lf 141304224719069) (lf 704579))) (node (node (lf 10671480971) (lf 12416622771) (lf 122610245066907) (lf 3440961)) (node (lf 48932092846101) (lf 102816351084699) (lf 1941733) (lf 100065222246416)) (node (lf 12953297041) (lf 1745101) (lf 134156727894226) (lf 15033172003)) (node (lf 837764100167843978) (lf 15101206729) (lf 17249018049) (lf 827478)))) (node (node (node (node (lf 4764852231) (lf 15033303136) (lf 4764852231) (lf 4764852231)) (lf 11812520078) (lf 7852433491) (lf 3178773)) (node (lf 3422773267) (lf 101167352037526) (lf 105181121531399715324264476) (lf 3424599)) (node (lf 102814874558611) (lf 106115557187757) (lf 66528037642313) (lf 123155503644696)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 9298276040563618513108) (lf 12214681654))) (node (node (node (lf 1138699) (lf 136354877866086) (lf 1138699) (lf 1138699)) (lf 63225878454323) (lf 1540278906820018198) (lf 3178789)) (node (lf 86321931657363) (lf 136901614297269) (lf 139103053652125) (lf 3162467)) (node (lf 10478164998020038606860) (lf 1581121) (lf 68726792478765) (lf 136349911810076)) (node (lf 12282290311) (lf 6241787981) (lf 1153058410180968664) (lf 138550948364346))) (node (node (lf 918828891648401546) (lf 6863008549520194945170) (lf 1008925627771322520) (lf 3408183)) (node (lf 100615582834835) (lf 9150418326558640242840) (lf 9445746397716005191888) (lf 3506553)) (node (lf 10671595665) (lf 811075) (lf 7584161873) (lf 138549069316126)) (node (lf 12416589993) (lf 114362766901390) (lf 139104664527037) (lf 1876163))) (node (node (lf 10671480967) (lf 12685090997) (lf 999920078253801626) (lf 3178821)) (node (lf 14563877015) (lf 102816283967642) (lf 7047274535) (lf 119856431841296)) (node (lf 15100747921) (lf 1630279) (lf 2007157) (lf 1335402)) (node (lf 3020251149) (lf 1728595) (lf 3187075) (lf 917590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215e1f2839b07c1 0x19cc31ac6f10c69 0x19ca42dc14b10b3 0x21641a2485d8de2) (w 0x114c392485f8296 0x52a430c84d103e 0x1d743de8863822a 0x2ac17d48659026)) (q (w 0x19ee30b867a90cf 0x18ec1a386150cf1 0x21ae36e86da90d3 0x154c40d486d8cee) (w 0x21be36e86b49037 0x16bc26c88718db6 0x147628e85aa90e7 0x1b6243ac6350d61))) (q (q (w 0x21d426c48778de2 0x19a6378866890f3 0xfbc382487b8d62 0xfbc3794705907a) (w 0x1abc323487d8eb2 0xdac43fc19f0d0e 0x220e43c814a9103 0x1972442c81b103d)) (q (w 0xa8c14d487790ee 0xdf41d98014910f 0x222e0e085169113 0xaac28d888d8f3e) (w 0x14742d785ab1076 0x136435a86110db6 0xfd41fc837c911f 0xf741f3888e87eb)))) (q (q (q (w 0x67a1fcc57f0bd6 0x6f432381b103f2 0x1e7c343829f0c16 0xaac158851f06d6) (w 0x32441d81d50546 0x14742d785ab0802 0x1a6c36d8439087a 0x1ac435a86190c22)) (q (w 0xe6c1be83b909b2 0x1df42bf84f907ce 0x20a43f287e30efe 0xdf2158c37f0892) (w 0x20ec02d838307a6 0x1b6c30e851d0112 0x1ad435b86110c26 0x15fc27c822b09b2))) (q (q (w 0x1d4383405b8fca 0x18c224805b0113 0xf4e12d829a80b7 0xfbc044451f81be) (w 0xac41f0805b0113 0x17ac23d880f07f2 0x165c2ca85d70baa 0x17bc42384491086)) (q (w 0x16e3fe85f1103a 0x1c1c39c81710e45 0x16bc1f7848b056a 0x1ac436c84d909aa) (w 0xf4c3cf42b18afe 0xd1a1e9c2a30556 0x1b6c30886770ac6 0xecc00a83d30b5e))))) (q (q (q (q (w 0x20ec1c1838706fa 0x1dfc2bf84f90aa6 0xe1c44445d58fca 0x16bc41d83d30706) (w 0x1ad430886db0a3a 0x10f406485d509b2 0x13e415886190d36 0x1f943bf85950afe)) (q (w 0x17bc42384491086 0x16c3fe85f1103a 0x2c42be42b186fe 0xe0c1c284e7002a) (w 0x11f41da83b106fa 0xac440745d58bd6 0x16542eb84f90baa 0xac602d87e50efe))) (q (q (w 0x1bc38383ef111d 0x145c0e2879e8bab 0x14742d7883b0556 0x136435a86110db6) (w 0xf9c1e2837d0746 0x13e42f585d507c6 0x22322eac7e50afe 0x14742d7883b0556)) (q (w 0x136435a86110db6 0xf8c1be83e70746 0x13e42f580530766 0x21ca1d9c7e50afe) (w 0xedc23e80ab07a6 0x1f942f583e7078a 0x1c8c06f879e8c17 0xf4e15a82ab07a6)))) (q (q (q (w 0x182c1f18089111d 0xac42ea83b3002a 0x175c2bf85eb00b6 0x210c3f2877f0b2a) (w 0x20742f788470892 0x14aa02dc7fd0be2 0x143c28c81bb06e2 0x154c1fc883b076e)) (q (w 0x186434d843906fe 0x103c1e985af0db2 0x1f942bf84f90016 0x17bc42384491086) (w 0xffc3fe85f1103a 0xfe2044c05b0ae2 0x185436f42b18baa 0x10e441d86a10a3a))) (q (q (w 0x15fc158837f070e 0x1ac426c42b18892 0xf8434d83e70c32 0x11fc1bf804f0872) (w 0xac400a83b507f2 0x16c1ff80890826 0x210c423881d0892 0x17bc2f5877f0fca)) (q (w 0x1ff42ca85d70be2 0x2262a9883e80b7 0xa7a158c6170c79 0x20321d9c0e5037e) (w 0xbe21e9c8110aa6 0x122c39d43f984b2 0x36c431451d9022 0x1756183873a8ae3)))))) (q (q (q (q (q (w 0x175e3da85530f71 0x1362305c0c90535 0x154c3e6461387de 0x16c3e7461d8fa2) (w 0x155441e405b8be6 0x11f235bc5510c7b 0x53236dc5eb0256 0x78c14c47cd822a)) (q (w 0x145a444c1bd0a2e 0x97400a488d8386 0xfec1f1488f8332 0x195637186549123) (w 0x53a449c2810b49 0x9dc12f4895819a 0x82c10685e4912f 0x226e33486729133))) (q (q (w 0x1a0a44ec639029d 0x1a0e1b586ad0dae 0x15ea356c1c10a21 0x21640a7489f8b1e) (w 0xb340d848a1868a 0x1ba437586b29147 0xbea453c4d7114b 0x1dc400a48a9865a)) (q (w 0x186437347d98fb2 0x1ae635d86b89157 0x22be26b88ad8cf2 0x135a308c6110cc1) (w 0x1bac33a48b190ea 0x22d61a288b38dd2 0x1ac445bc6f10d49 0x22ee30a866c9173)))) (q (q (q (w 0x18dc335c6eb0cd5 0x22ee45d86a8917b 0x1dd63ed87750029 0xd123edc8b70dcd) (w 0x1fc400a48bf915e 0x1dac00a48c18f1a 0x1f7400a476b8f82 0x1d9c00a47798ef2)) (q (w 0x1b1c32247678f52 0x2ee05d819f0c42 0x1f0625183f706f9 0x230e25b84b306f9) (w 0xd12451c2d31145 0xfcc1be48c5915a 0x3c0098136918f 0xd8c1b2847a9193))) (q (q (w 0x2336378865c9197 0x19ca467c86d0b5d 0x234e14688d1919a 0x198a46ac23b05d5) (w 0x18ec14688d78c2a 0x13dc27c85e291b3 0x237636e869e91b7 0x238621e88df8c72)) (q (w 0x1b6434dc6f10d35 0x2396308863891c7 0x1d8e3c987630029 0xdf2473c1c10541) (w 0x11243d144ad895a 0x1ac2474c7990f2a 0x1bac37448eb8d36 0x185630a863a91db))))) (q (q (q (q (w 0x1e643e382ab1045 0x199c37286408c77 0x1e344514667833e 0x23be18f83231072) (w 0x195a478c0830439 0x181e32282490c0e 0x19163fc87710361 0xbe232bc67f06d5)) (q (w 0x17923b8c1970332 0x228c3fcc4f709f2 0x1e340d847718ee2 0xb4c3b8878d9072) (w 0x183c32442cd859a 0x9bc43f42d3833e 0x1ec110460f86d6 0x13c110464983ea))) (q (q (w 0x21fe2c785c28ee3 0xbea451c4f90af1 0x15417c48f38646 0x1dc0ad48f585f6) (w 0x56a47cc12d11ef 0x23f604188fb899e 0x17b247fc58f0af1 0x131c2f649018be6)) (q (w 0x241637586a69207 0x100c23549078d3a 0x242e2c785be9213 0x198633086dd1139) (w 0xe2244ec085030d 0x23840a7490d86c2 0x1f842a987e8921f 0x244e2a887569223)))) (q (q (q (w 0x70411049158eb2 0xf841c48059122f 0x1d021c4c07b07c6 0x88248cc309060e) (w 0xc64424491b83ea 0xd9c28c491d8e72 0x21a40a7491f86c2 0x7d43b882fc9243)) (q (w 0x31e13d80c69247 0x9ee39b8109100d 0x249627984f90aed 0x1ec493c1f50439) (w 0x15542a988429253 0x13d427c85c09257 0x20942498806925b 0xddc1fe492f8e6e))) (q (q (w 0xe1c1f1493186e6 0xb840d482dc9267 0x69c0d582de85bb 0xb8637886ca85bf) (w 0x1b2a378c8b30685 0xf9c1f146cb9156 0x9dc13f82fa9157 0xd0c44d82ea926b)) (q (w 0x24e637185fc926f 0x24ee0cf80010c7e 0x16ba2c1c5830b5d 0x16043ae493d88a6) (w 0x1b3637586cc927f 0x249fc93f0ebd 0x24322fec5ff0bfa 0x197414545ff8736))))))) (q (q (q (q (q (q (w 0xc41f146198c32 0xa3443b85b28cbb 0xf942ff83e090ef 0x87c10481f68bff) (w 0x65c11049418442 0x1c9a4a0c941032a 0xbb24a1c2a90556 0x185c33749459136)) (q (w 0x19be156893c8c2f 0x24f62bf83010bcd 0x12b24a3c2ab0e91 0x9f42f344a98952) (w 0x2526099847c895b 0x252e105820f0439 0x8824a6c1d90439 0xbaa4a7c94100aa))) (q (q (w 0x4c417f49518486 0xd8c1b2848092a7 0x1a3e371868e92ab 0x179a3e0c4a10f81) (w 0xab43e949578646 0x256e14082e292b3 0x1cc24aec4a306f9 0x10bc1be495f8626)) (q (w 0x258e04183e092c3 0x11f24b2c4dd0bd9 0x6ac11c4967878e 0x25ae22c837c92d3) (w 0x16ba4aec4a112b9 0x25be2c0896d88a2 0xf92463c3f7118d 0x1c4400a49718106)))) (q (q (q (w 0x24e433f47118e32 0x24ea33fc36b0002 0x169249cc23d0482 0x524b9c5e1050a) (w 0x96415041a18342 0x25de12c82fe92eb 0x25e63f9810b0e65 0x1352273c4f309cd)) (q (w 0x10d42bb48c5918a 0x16fc0f185c292f7 0x181e303819e92fb 0x8724bfc8df0875) (w 0x21d426a49818446 0x12024c2c14b1307 0x33c0a5496792ce 0x262612c857c930f))) (q (q (w 0x18da4c5c24d0535 0xadc07d498d8dd6 0xe6c28b4037806e 0x22f4176498f8746) (w 0x1986330828a9323 0xd0a4c9c3190685 0x4c417d48cf919e 0x9c1d0803c8263)) (q (w 0xf647584d8804f 0x263435343a1887a 0x45423688630d4f 0x115622a896a931b) (w 0x25ae13e828505f1 0x52a43cc8790299 0x112c4704995820e 0x11b24cbc987019e))))) (q (q (q (q (w 0x16c2bd49998912 0x25364a682209337 0x26762fc85f10679 0x267e02b804f07c1) (w 0x11ac45cc8b909a9 0x183433886909343 0x15e24d1c001075e 0x235c35049a584b2)) (q (w 0x269e11d828a91af 0x52c472c8e50515 0x1a7c43784d49353 0x21be15889868d3f) (w 0x10ec4d5c8df029d 0x2386470814a935b 0x1acc26a49af81b6 0xdaa374c6e90dd6))) (q (q (w 0x22cc2e946898d12 0x26ce45285cc9363 0x17b24dac5f90bd9 0x1aec35049b78bee) (w 0x26e60b480ee8d43 0x26ee35e867b1325 0x1352332c67d0cc9 0xc4c17549bb9376)) (q (w 0x26fe1f784d6937b 0x52a453c8a70ba5 0xf3426f49c181b6 0x1abc36943cd879e) (w 0x270e1b5858b0d0e 0xa6a4e2c8dd0875 0x6f428849c7815e 0x272e2fa85ec9393)))) (q (q (q (w 0x146245cc8b908d1 0xa1417d49cd870e 0x27462f885ec939f 0x274e2f7858f0bc5) (w 0x17424eac1dd0a51 0x93c2bd49d78afe 0x1a1c1b549d98b26 0x15f413e85a48d0f)) (q (w 0x132c2f649db8aee 0x277e22b85c293bb 0x1202354c6bb0d51 0x217435249e1826a) (w 0x217606d828a8d4b 0xd0a061c0c3086d 0x12cc2f1443790da 0x279619082fa93c7))) (q (q (w 0x279e14d802f0531 0x139a063c0a7018d 0x66413244e78336 0x167e27c859e84cb) (w 0x1682209c3650825 0x13e42d145a189f2 0x13a60cd84e88b47 0x7da131c19904c5)) (q (w 0xd9420841f7832e 0x10561b284148823 0x71a20bc365082d 0x66413041c7832a) (w 0x97e0cc825e84c3 0x1692449c4f91125 0xd8c1db45a589f2 0x153627b854c876f)))))) (q (q (q (q (q (w 0x14aa294c4f50a51 0x13dc2a7452b89ea 0x152e27b854a8a9f 0x258a44bc199112d) (w 0x133c4b84963899e 0x25ce21a897292e3 0x14820f6c18f03d9 0x13c42c5452189da)) (q (w 0xebe1ad83ae8b17 0x16222c6c4f10b19 0x644124458989e2 0x91e0c882468493) (w 0x101a2a3c4ef0a8d 0x6340da440786ba 0xd661ac8380836b 0xb321c0c19309c9))) (q (q (w 0xd6c4d142cd91de 0xe26007838889cb 0x2304c6090001 0x1804000460d8c1a) (w 0x180e30180008c03 0x67a000c6050001 0x19040cf46058c7e 0x1906321819e8c7f)) (q (w 0xdaa0cfc647033d 0x1a141b546438d02 0x155e364855686d7 0x189a317c6eb0c5d) (w 0x1aec31446278dba 0x18c635d86308c53 0x18ca315c67d0c55 0x1b8c35f46338cfa)))) (q (q (q (w 0x192e371864a8c8f 0x18fa300c6e50c01 0x1b94321463f8dca 0x180e36b86028c87) (w 0x2320c6d70c81 0x1b1c1b540018d8e 0x188e357862286d7 0x182233ec6af0d2d)) (q (w 0x1abc34346098d5e 0x194633886508d03 0x183232dc6710cb5 0x65400a460d8ce2) (w 0x6960d28014832b 0x520cdc19b0029 0x66400a4197832e 0x68e0d180148333))) (q (q (w 0x52338c7430029 0x1e1400a46858ef6 0x1a5e3c180148d0f 0x52357c7890029) (w 0x1bd400a46bb8efe 0x1e00381b0802b 0x6c2006c00d0361 0x1db40d840118022)) (q (w 0x13ac1af83808363 0x1afe1b384e68703 0x25ca274c4f309d1 0xd9c0cd46c789f2) (w 0x6c63ef81b08337 0x1a12338c74b0ce1 0x1fac34346858fc2 0x1a5e3f486968d0f))))) (q (q (q (q (w 0x1aea357c7ef0d5d 0x1bf400a46bb8fca 0xe260018388802b 0x225a364c10b1379) (w 0x1c0cc46d78526 0x4544c346dd801a 0x1b9618383428dc7 0x1bae20980b50af1)) (q (w 0x10ea32cc6090cb1 0x270237ac5af11c6 0x10ac4bd46fd8212 0x15e4216857c8e87) (w 0xf7402983b68edb 0x1a9c237477b87c6 0x179c109854c8eff 0xb4a3c2c9e30f07))) (q (q (w 0x2bc2094317862e 0xd1c43685b28f13 0x1fae1ff857a8fbf 0xdfc28d81b30a2d) (w 0x225e084898690db 0x2712443c23b110d 0x1bd2477c63908a2 0x131c4e546f581a6)) (q (w 0x25ee353846a92e7 0x26a24d1c8590685 0x22d42e849bd8486 0x271619685e6916b) (w 0x10ea477c0cf11dd 0xac0ca49e381a6 0x182e11d860a93d3 0x26b237ac2ad0de9)))) (q (q (q (w 0x10ea4f5c451019e 0x24f42d749ed819e 0x1a6c33d86d90686 0x1a04362493d8d46) (w 0x16ba103c2070a8e 0x22024f7c28b0ace 0xd622a0c5430a82 0x1e0c2f145438d1a)) (q (w 0x11aa2ccc5990f07 0x16824f8c1090926 0x178e2f185e9050a 0x27ce28d81b30a21) (w 0x27d625e84bf06f9 0x15aa4fbc8ed0b99 0x9c42c549f98702 0xa7a2c5c5ab0b66))) (q (q (w 0x1ba42e849fb837a 0xd0c45684d48dd3 0x27fe32681b493fb 0x280628c839f0a21) (w 0x280e2bd85e105f5 0x1352502c2850b49 0x9e41314a07893a 0x52a504c2ff05fa)) (q (w 0x48c17e48b19162 0x11fc05984149417 0x283e12c8298941b 0xdf2508c4cd0bd9) (w 0x7b2257c4af0956 0x17b2320c6410c9e 0x17dc1ab464f8bde 0x9dc1324a13858a)))))))) (q (q (q (q (q (q (q (w 0x170a50ac2a1053e 0x148c2874a178882 0x117422b837c9433 0xf601e843a9437) (w 0x171a506ca0d08f5 0xd0a50ec5f705ae 0x48423e4a1f8612 0x288e18483449443)) (q (w 0xbe417e80b104c5 0x289e12b82a0944b 0x168a514c2bf0b85 0xb242e34a2b850a) (w 0x164c5144a2d8a4a 0x28be37885d09453 0x11ea518c0cd0295 0xdf2519c3cf0792))) (q (q (w 0xb2c2e14a358796 0x28e612c82fa946f 0x28ee2c982530af5 0xd5a375c6eb0aed) (w 0xec45064a3d863e 0x1a341b48358941b 0x12404e860d09ca 0x10e4234846b0042)) (q (w 0x18fc32940498876 0x1a3c1d7422d845a 0x112c4f143698cae 0x16662cc837c8ca7) (w 0xd62347c27d139d 0x8621d84390042 0x16042d585590b99 0x126201804893c7)))) (q (q (q (w 0x278a51fc05107c1 0x1acc35a88ed10d6 0x15841a344d389a6 0x156c4d945618b66) (w 0x134e2c084d309aa 0x1742452c8a50ba1 0x21c426a49b38b02 0x89411482d290e3)) (q (w 0x8a62b3828a844b 0x16224f1c0db029d 0x2582520c6810da6 0x146c28b43c7878e) (w 0x9d42108a4092c3 0xbfa13ac5d30b9a 0x22dc024442184ba 0x12626a86b10d36))) (q (q (w 0x1b4a521c55b0ba5 0x112426c4a458d02 0x29261bf88aa948f 0x2732525c38707c9) (w 0x103c5104a4d838a 0x29461c38516949f 0xc041a241c5838a 0x29560ec851694a7)) (q (w 0x171a52bc6a10d9d 0x286252cc52505b2 0xddc2a64a198706 0x2976201843a94b7) (w 0x233a21cc4030871 0x223c17d48cf8b02 0x33c20189ac94bf 0x11a4483843e94c3))))) (q (q (q (q (w 0x298e45d82ec920f 0x53a251c4a31419 0x17c44814a0d819e 0x299e2cd85c294cb) (w 0x171a534c0cd0cc1 0x8442f24a6b85aa 0x29be21885a294db 0x652538c10b08d5)) (q (w 0x139a539c02f015e 0x135a273c21f0386 0x15443cf4a439486 0x15443d04a758f42) (w 0x29e60fa82fc94ef 0x108c137809b0175 0x11ac0e8820301ee 0xd0c1a2813f027a))) (q (q (w 0x1ac433d8633116e 0x183a04dc3070d7a 0x74410183c30846 0x26ea05dc13f027a) (w 0x127446240f7893a 0xad43d142038632 0x12244578a2284df 0xbb40f3821c8847)) (q (w 0x183e35e82230c2e 0x87a457c9b11445 0x44430649b1805e 0x9c42e849bb821a) (w 0x288a138c3150686 0x87253dc309128a 0x44c3044a7d80ea 0x12d41be4a7f821e)))) (q (q (q (w 0x12e626f84b58972 0x2a0618182af0685 0xbf4541c27905fd 0x440068762950b) (w 0x122c4d047638f3a 0x1d8e0038762950f 0x2a2621884290aed 0x11ba545c06d043d)) (q (w 0x218a272c40309ca 0xf924bfc40312fe 0x10a42094a8d80f6 0x25340e38220951f) (w 0x2a4e24484d49523 0x11ea452c5811149 0x243a23dc47f0166 0x6ec288490f819e))) (q (q (w 0x233e18488ce952b 0x1e2254bc08307c5 0xf141db47898852 0x2a6e12982f89533) (w 0x1d8a2c5ca450b15 0x97417d47638f3a 0x291603a821e8f3b 0x15e254ec1dd038d)) (q (w 0x86a54fc2530b26 0x2c417c4aa18376 0xe0c1be4aa385fa 0x12a6254847c954b) (w 0x146428d81b310ed 0x25141a2451b8a1e 0x234e469834690ef 0x28d24a2c0ad0331)))))) (q (q (q (q (q (w 0xe6c240847f0856 0x15dc13e825e8737 0x2a641f1425f8afa 0x282254cc971146b) (w 0x70414f4aa783ea 0x65c0ca82209553 0xd841b189709557 0x234e15488d2955b)) (q (w 0xf82557c3a50a2d 0x13021cdc3e50736 0x2ac62f385e5079e 0x20d2559c2430ad9) (w 0xf2c1fe4ab5925a 0xd7c275893a8797 0x13ae2f08a2a86bf 0x1786015802d0a31))) (q (q (w 0x28ae09580af02b5 0x278420a842b08fd 0xc00580ee882b 0x2ade4c783fc93c3) (w 0xa7c14c80e91289 0x2aee057857a9573 0x2af611e830d05d1 0xfc2557c383155d)) (q (w 0x230a1f8c6430d26 0xe7c48646938706 0x230e06d843a873f 0x1ee43ac81070e75) (w 0x2b0606d8660957f 0x20c400680070d0d 0x8cc11780068d0f 0x8cc11786dc9587)))) (q (q (q (w 0x340038766958b 0x65410d47678f66 0x6c40068007032e 0x86c02789e8958f) (w 0x443b349e9843a 0x2b2655189e88ecf 0xbf2563c011158d 0x2b2e0f78ac99592)) (q (w 0x1d4c003800d0ce1 0x16823a9c7530022 0x2b362f485e5086a 0x1c00680110ed5) (w 0x394150476b8f96 0x1db444947cb837e 0x4a40ad48938af2 0x21c42d74acf81ba))) (q (q (w 0xbfc10582fa90e3 0x2b4e13f82f895a3 0x2b560ef81db0435 0x289256bc37f0a31) (w 0x252c17e4ad98656 0x9dc5694adb83de 0x1224245874095a7 0x2b7e0df82a095bb)) (q (w 0x20520f9c1f305f9 0x2b7656e8735093a 0x153234fc69f14b9 0x2b862f385e5079e) (w 0x24ba3f5c57f0fd5 0x2cc2bd492f95ba 0x70c10f4ae38f3a 0x2a2e0dc8a8a95cb))))) (q (q (q (q (w 0x25144d8c0291361 0x2ba614f829915cf 0x17042e183a513a9 0xdcc4ea85c695d7) (w 0x168e57585a30862 0x275610682110435 0x2bb610f805103ed 0x77c0ed81a715aa)) (q (w 0x2bc6191835695df 0x49c23e4af385aa 0x2bde244874e95eb 0x1bd254ac5251529) (w 0x1d41f046f588a2 0x241a57cc4c707f6 0xe8c2954afb8806 0x1c4422886ae95fb))) (q (q (w 0x2c0616285c695ff 0x2c0e22484510e3d 0x2c0c393844b1045 0x1fd4229871a960b) (w 0x2c165828803160f 0x173a584c27d0531 0x112c39146cb8d96 0xcd41ab4b0b903a)) (q (w 0x14410d4b0d845e 0xa640568264961f 0x2c3c10f4265853e 0x17e1e8805e961f) (w 0x100c52e8a570add 0x7840ee821e94af 0x2c4603b892683bb 0x2b1a589c25105f5)))) (q (q (q (w 0x2c5627986bf0376 0xdec27a845f0b7d 0x25121bac37509f2 0x2c5e17d82fd03ea) (w 0x2c66241847d125d 0xa1a328c6510d21 0x174405c823b0afe 0x19ac476813d05d6)) (q (w 0x22fa348c3130c5e 0xddc22f4b1b860e 0xd9c2744b1d86e2 0x29ce1b28a7289d3) (w 0x2c02275c43509d5 0x2c0c5834b018bee 0x2bc62f98af09607 0x1b721e3c363078d))) (q (q (w 0x133451546dd8022 0x28ae2f98b0c899b 0x276a0c9c19306bd 0x13c4520435f924a) (w 0xd6e1ad8368924b 0x15021b4c92d15d5 0x133c54c44ef89de 0xe6e265839a8a83)) (q (w 0x3c22ccc5ef0b31 0x1b72076c0ed000a 0x97457140f18362 0x276e0058aa68dbb) (w 0x1502273c00909cd 0x17c43c245418106 0x26e085809a8f0b 0x1a2106c20d0a99))))))) (q (q (q (q (q (q (w 0x1d9a520c6030c36 0x16942bc47678f66 0xc6451745a58eda 0x2a66241847c8f67) (w 0x2a76019850b1539 0x2b1c553c2bb06ad 0x2bae073898a95c7 0xda2583c029053d)) (q (w 0x96c1504b0d8382 0x1642ff4b1f81ce 0x2c8e02a89e89643 0x2c962888a010a55) (w 0xf8a593caeb0021 0x6fc0ca4b298996 0x3a45554ab99572 0x1ec3384b2b81ce))) (q (q (w 0x20432e4b2d8102 0x2cbe0088aaa8cbb 0x8cc0d88ac3001a 0x443574ac3845e) (w 0x2cc641a8007001a 0x1fd2599c3b50735 0x208459ac80714ba 0x27c43ed85d09043)) (q (w 0x2cde262847e8fb7 0x2ce618f831d158d 0x20e259dc2591125 0x20d641a88310b02) (w 0x1abc46085810d0d 0x20d4003800d0022 0x34008819a8d5f 0x3c241ac4f3000e)))) (q (q (q (w 0x440ca48398496 0x2cfe0d8800d167b 0x212a51ec22f1479 0xd5a5a0c84f0b02) (w 0x2d1616a8b438466 0x292a5a3c0cf14b9 0x2ac17f4a4b8102 0x283c017829a9693)) (q (w 0x17dc5a24b4b84b2 0x2d360278670968b 0x16825a7c45114b9 0x296e5708acd14b6) (w 0xac5834acd8502 0xe161c283de960f 0x252a5a8c45b01d5 0x8825a9c2ff009e))) (q (q (w 0x2d4c17c4b55837e 0x2d5e1078b0e96a7 0x2c925a6c0291699 0x70414c4b5983c2) (w 0x2a661ff8a9896b7 0xa6c14f81bd1071 0x11ac3f585d096bb 0x229645284d48fd7)) (q (w 0x171a5afc2331541 0x1494537c5c114de 0x90c1454b6185aa 0x1b2e365856a96c7) (w 0x2d965698ad51069 0x2d9e15f82c91069 0x26925b4c32705f5 0x4438849cf939e))))) (q (q (q (q (w 0x1c840038721001a 0x3400386ba8e23 0xa7a390c82b0022 0x7bc5514b6b836e) (w 0x44003819696db 0x2dc6126829896df 0x1f345b9c1070e69 0x163c2e04b75829a)) (q (w 0x2dce08a8b7296ef 0x1c6a5bcc32305f1 0x1de238dc0db019a 0x2dee0068011000e) (w 0x2df608581150e55 0x1eaa5bfc1090e5d 0x2e0638a8747019e 0x1c6c38980cf0f29))) (q (q (w 0x206640c8b7a8f2b 0x3400880070d09 0x443434b7b904e 0x17c42fa859e8d0f) (w 0x2e0e06d828c8b3f 0x269659d85b51349 0xd0a59dc2b113c5 0x2aec14d4b858552)) (q (w 0x251455d4b8784b6 0xf461e8854e9577 0x29ae2fb852514d5 0x207a559c4031565) (w 0x1b525c4c81d0aa2 0x9ac12385890cb6 0x13542bf8a168cb7 0x13d42df4a178ba2)))) (q (q (q (w 0xa4410d45bf89f2 0xdbc1af4b8b85f2 0x1f6a1afc36706ca 0x15ea1b7c3190926) (w 0x10c423047db84b2 0x1186531846c8863 0x52a531c063043d 0x15443ff4b8d8c6a)) (q (w 0x7044ea4b8f8ffa 0x6e60dc821e93ab 0xc5a2a2c5450ba5 0x19cc5114315862a) (w 0x126424a8688862f 0x2e4e2b282649723 0x2c4a4e6c1c31399 0x7745924b95823e))) (q (q (w 0x7d45a94b978a22 0xa64016894496a7 0x78c0ee8b0f1552 0x70428c8b2503c2) (w 0x103c4a44b998d5a 0x1bc637885ce9737 0x135a325c64b0369 0x1ec10e4b9d8912)) (q (w 0x2e860408940973f 0x6fc10f4ba38386 0xed41f04ba5960e 0x2ea608885fc974f) (w 0x170a5d5c4cb0fe5 0x1db42094bad88b6 0x6cc1474baf8afa 0x174c298846c9763)))))) (q (q (q (q (q (w 0x23b448287ea8a63 0x13141bb84a28fd7 0x2ece1f78b9c8947 0x17f25dac2a90515) (w 0xe4c33f40d981b2 0x10421380950036 0x135426b85d10786 0x4fc09e814d0296)) (q (w 0x18c430a86b90dce 0x1274175866d0cd2 0x22c2020c313020e 0x146204ac1150912) (w 0x2e1209ec21f07b6 0x18c651886350ce6 0x29c2373c8c709bd 0x107c2c64a318916))) (q (q (w 0x12b613c84ac8b1b 0x179a538c4c508f9 0x1644a04bb78b1e 0x19cc33489509773) (w 0x215c1e583e09777 0x215e26789b68797 0x3625d4c10d1751 0x12242e840d581aa)) (q (w 0x2ef6323838081b3 0xe042b5858d0add 0x181416986470daa 0x16362ca85e68703) (w 0x1faa323c7950e99 0x28ba36ac489022a 0x235436a4bbf8612 0x32443146d5822a)))) (q (q (q (w 0xa645878ae691ab 0x168a573c1c11552 0xbaa5e0c36904fa 0x18d433488630c16) (w 0x182e08a83450ce6 0x2f0e140827f0bc9 0x27d2574cb0f15d1 0x21fc5bb8bb7074a)) (q (w 0x27260f189c8978b 0x2b825e3c3ab07bd 0x9fc14c4bc98b36 0x6dc1324bcb84f2) (w 0x20ee495883a979b 0xaac1a146b78d6e 0x2f46155872c979f 0x204a32cc6590491))) (q (q (w 0x16ba5e9c8550912 0x172e36c83430b96 0x2f5619283290ec5 0x260a5ebc4cb1025) (w 0x17c0a24bd98912 0x15b6201856c80bf 0x1a145edc5550d75 0x2f7e309884e97bb)) (q (w 0x2282505c1f51415 0x27744084be180c6 0x6541504be38bd6 0x6c40088007001a) (w 0x2041104be59072 0x1ce42a8873a97cf 0xbfc105833c97d3 0x132c40a4beb85f6))))) (q (q (q (q (w 0x180c316811697db 0x18b6040821e822f 0x285a5f7c4cb100d 0x1ac431b88ed0bd6) (w 0x6cc10f4a178c6a 0x19625f8c22300c6 0x2b9204fc191013e 0x154440846598102)) (q (w 0xa9c113834695cb 0x36c47289c0844f 0x19cc06d861891cb 0x2f7e3588bde8c33) (w 0x230a5f9c07b1299 0x133c3af4bf58d36 0x1f3c2a887d097ef 0x2ec63088bb097f3))) (q (q (w 0x29425fdc5511039 0x18c4f14a518386 0x2ffe22484d497fb 0x203a1d3c3a70075) (w 0x4244c24ae595ca 0xfbc224884c930b 0x145a600c4d709aa 0xe9422f4c038a4a)) (q (w 0xe962e185c1085e 0x1a7a0c4c4cf0311 0x8c410e4c058912 0x15443924c0783de) (w 0x9bc3894c098e46 0x256438b426f9286 0x34c38747139286 0x6dc10f49438f2a)))) (q (q (q (w 0x345b74959846a 0xb442e14b6f8362 0x30362f58c0b8b36 0x260a607c58f0dd5) (w 0x4e237ec6fd0916 0x2062608c011001a 0x2132609c32b064e 0x1a2c1ac4c158556)) (q (w 0x30661bf8438982f 0x26124b0c37f12c1 0x237c4f149858916 0x1a1e41886869837) (w 0x20c638582ab0ded 0x3460ec1950531 0x130446d4c1f800e 0xde62f5837906f6))) (q (q (w 0xdee38684890dfd 0x213a260caf70ebd 0x204246dc73b0632 0xbfa57bc73b0212) (w 0x27f2608cb6f1822 0x9924fec4490556 0x13b42d54c21837a 0x184c3e844f189e2)) (q (w 0x1fcc06d87969847 0x17441e08206984b 0xd8428742078b9a 0x3c460845cd86ce) (w 0x7ce19481f29823 0x17a2613c27d01e1 0xce42f584bf0a92 0x12fe0788c1e8673))))))))) (q (q (q (q (q (q (q (q (w 0x27ea2a4c1991839 0x37c5d749fb858e 0x133c3a74c1d8536 0x164c2e14c1f8996) (w 0x94c17d4c2985a2 0x3c00986849857 0xca419287528d0b 0x2f465e8873e985b)) (q (w 0x1d8e3b182ab1661 0x3400380110d2d 0x20b43f38880985f 0x122440748818f02) (w 0x24bc2e94c319092 0xae633382b89867 0x662333c1b315ad 0x8245b74c3584b6))) (q (q (w 0x30e60b98738986f 0xbec17f831f16dd 0x30f6083814c9877 0x30fe19a83311661) (w 0x31060d5833115c1 0x15e2621c0f1175d 0x1d7a622c279050a 0x12fa623c7bf0f9a)) (q (w 0x65225fc1b10022 0xa6c14c89e701be 0x312e2cb8ae09893 0x4e2626c5eb0356) (w 0x179a47ac2fb11ea 0x20d46214c4f874a 0x1c3ba4c438022 0x992628c011001a)))) (q (q (q (w 0x17ac0de852516ee 0x314e067898484cb 0x3142617c82f185d 0xafc533480b9016) (w 0x2de65b78b7894cf 0x3146394845310a9 0x1cea62ac0cf1329 0xe1262bc84f093a)) (q (w 0x55414d4385876e 0x2cc42fb8ab498b3 0x3c447f4c5b81e2 0x2a24293845e98bb) (w 0x218a293cb7710fe 0x311c40a4c5f91be 0x224e35f8892988f 0x1cfa630c551108d))) (q (q (w 0x1e1c41988550082 0xf8a3f6c7bd0fda 0x6a46104c6395fa 0x6c40038b3c9843) (w 0x29b45704b3d801a 0x31962c7836894db 0x319e39781090f59 0x1cd24c5c0df1315)) (q (w 0x1442634c99510c6 0x31b60de8c6b83c2 0x31be392844b0ffd 0x117a585cb0b0ff9) (w 0x8541e84c718a46 0xf460418b2c842b 0x2d32596c5ef16ed 0xc945ca4b4d82b2))))) (q (q (q (q (w 0x2e562f78bb696ef 0x250a43fc5ef10fd 0x48c0f949438512 0x2bce2f78af283e7) (w 0x2eb254bc4cf152d 0x2b44334bad8bea 0x2d860d48b6090cf 0x2aea4e7c24b139d)) (q (w 0x12cc3c24abb800a 0x1e162f78bc48967 0x24e2132c2c904c9 0x24b42d149398322) (w 0x2ede4968bc08b47 0x2d322c5c4f10b15 0x17dc5b04b4d8156 0x2aee0098aba96c3))) (q (q (w 0x992259c5950965 0x17bc63242658352 0x3a407381968b2b 0xd4e1a985ec9783) (w 0x2a1a5bcc0f116f1 0xd942bb4a878216 0x1ff42288722978b 0x31ce0e08b2498cb)) (q (w 0x31d63d584490f5d 0x31de41187ed0eb9 0x2b9a63cc0ad01d5 0x210263dc1c1123e) (w 0x201263ec8490aaa 0x1b2a63fc8250892 0xdea365c58109c6 0x154c4204c8187de)))) (q (q (q (w 0x2f360d48bcc9907 0xccc642c22f06ad 0x321e08382ea8667 0xcc45534c898626) (w 0x322e2a987b4954f 0x6dc576caed0435 0x2cc42248818991b 0x154c5bd4c8f8c8a)) (q (w 0x1ffc224881e96f7 0x31d43de4c91909a 0x32560d989409927 0x325e5be8b730e9d) (w 0x3ac00980ab162d 0xa6410b82f89933 0x32664d88c989937 0x326a64ec1ef16dd))) (q (q (w 0x21d43e64c9b9072 0xd545734c9f9766 0x17b435b81c1123e 0x1f8c277435386a6) (w 0x122c34f44ef8efa 0x328e5568aaa9943 0x65a039c07302b5 0x329617e82fb04ae)) (q (w 0x329e09681230e55 0x1582654c449171d 0x1af435a867b10d6 0x158c2af87de8ac3) (w 0x11f22b0c56109b2 0xcb465247df8962 0x32b607388fc9957 0x1f3251fc059147d)))))) (q (q (q (q (q (w 0x6dc10d4caf8efe 0x29e653c8ca49963 0x15f24e3c0b5138d 0xbaa652c0b10166) (w 0x19e43368343110e 0x32ce1d88454910f 0x327265ac1bf1741 0x32de10f822103be)) (q (w 0xbfa651c0831945 0x4d420a4cb983ea 0xd8c1ee44158016 0x38c1714cbb86c2) (w 0x6540cc85490542 0x32ca171c1a50342 0x2724610436386c6 0x308626e89029393))) (q (q (w 0x1052659c10512a1 0x250c3234415876a 0xfcc25988c68c8f 0x13be29d84ee8967) (w 0x250e0ca81a11649 0x32f618c8581145d 0x32fe094812d0d2d 0x97a660c1f51521)) (q (w 0x97e1b383650026 0x1c8a389c7130f21 0x4542354cc3855a 0x1a9e43186a708d7) (w 0x1be2662c1770e0d 0xab428d4cc782ee 0x332618487d08a37 0x1b5236bc0ad0dad)))) (q (q (q (w 0x23640a546d58cd6 0xc1c4d1899491b3 0x31062f98c409347 0x1ee22eac5d50fa1) (w 0x3c2665c7b70aa2 0x297a666c25303de 0x333417d4a5f9416 0x47c0cb4ccd85fa)) (q (w 0x333e1fc8a3900aa 0x300a668c11f0335 0x65c17c4c038376 0x282c52f888f023e) (w 0x33460918cd094bf 0x65a0f9c1f30019 0xc045644cd383ea 0x1c1a66ac3430446))) (q (q (w 0x33541a34cd782da 0x317641a8c5c99ab 0x336651c805507f1 0xa84151823b126d) (w 0x88249bc1c11552 0x95c14b81990052 0x2d560148b5499b7 0x2f1266ecb571245)) (q (w 0x191c3a24bc586ce 0x42c23046478f2a 0x337e46f843e88c3 0x71a464c8c912a9) (w 0xb3c563402b8056 0x218c5bf41c785aa 0xb3c51242d58296 0x32724aacaf10646))))) (q (q (q (q (w 0x2bcc4aa82cf0ff2 0x302a4aacaf10646 0x88c5734af18bde 0x2bce1a283430546) (w 0x170a5bfc2b305a5 0x2f32584c2bf1612 0x2c0754c0b83be 0x28433f4c9d8006)) (q (w 0x25c33f441d883a 0x25c0a54425884a 0x2c8a04bc0cb01f2 0x17cc4ab40cb8016) (w 0x255e1ed821e8cff 0x662591ca5d0f89 0x2d22670cbe700f6 0x2d540754b4984ae))) (q (q (w 0x28d651a83e499c7 0x2d3c2c088e312d9 0x2b6c4a6800c969f 0x70428c4ce583ea) (w 0xff604783fc99cf 0x10fa674c2bd0535 0x184446e828f0cce 0x90c08388e48ccf)) (q (w 0x33b612188e499d7 0x2cba677c40308dd 0x2c82597c00d000e 0x2c860fb800300f6) (w 0x1a4e65d86930ef5 0x32ee16c82d116dd 0x23c2569cad31449 0x1a0c24f4cf18446)))) (q (q (q (w 0x8ec177449f889e 0x1c4e13787128d07 0x41421d88df0295 0xf24519847f07fe) (w 0x237e08a8cae8793 0x1eb2519c079174d 0x18c216acc6905aa 0x1f1c3cc871f04f6)) (q (w 0x299e2f78a66974f 0x32be16481b715d1 0x23924f6c45113d9 0x19440f64cf38476) (w 0x12c1de81ed875e 0xbac235846f03fa 0x1b3c30b86a905de 0xebe08a856f0da2))) (q (q (w 0x87a235c4930fd5 0x9e42bd446f9586 0xb045a14651850a 0x326c1ab46a98bd6) (w 0x1b3e2f58a3d0d52 0x2d0e51d80b30349 0x7bc18f822f1591 0x2cc23b84129937)) (q (w 0x311417d857d0eda 0x31ac550447784a6 0xac10d4aa18376 0x286c43f402b843a) (w 0xf8c1d88aa4988b 0x98a552c3f507c2 0x70c5f34263816a 0x2f260d58bc898d7))))))) (q (q (q (q (q (q (w 0x6e2522ca45030d 0x2cc20941b98102 0x11b267ac42b08ea 0x2b1a67bc5d30a5a) (w 0x1a2267cc329064a 0x297267dc443088e 0x23ae22584d911d6 0x5c10082731275)) (q (w 0xd1c04b80f903a6 0x195a49dc14f01f6 0xf1a67ec3eb07da 0x33fe1f083e3073a) (w 0x22c01281010071 0xea428b83e303b6 0x116429183830b8e 0x1ada012c4c70bea))) (q (q (w 0xcac61740398382 0x48c34b408b864e 0x2aa435b4101823e 0x2b541078c2e8753) (w 0xe422cc27f0436 0x29e2680c3a903ea 0xc3f48221009e 0x29e601c81f51a02)) (q (w 0x92c4178081196d 0xea453c82570d2e 0x29e601c82a10072 0x340615e82c7185d) (w 0x32e249dc93b0685 0x39c0748697197e 0x13c17f4cb994f2 0x1ffc228890e9a07)))) (q (q (q (w 0x32dc28b806306fe 0x78c65c87590d6e 0xa4c14a882f185e 0x2134680872514f2) (w 0x16cc4b086b6921f 0x19dc34d886b087a 0x326411183470ce6 0x213406487ff08a2)) (q (w 0x1ac11c49618e4a 0x1ae0fa8b0f0442 0xa8c3f48b2b12c1 0x2582595ca79052a) (w 0x2cac014869701ce 0x29e414a82a300d6 0x1f4413f81a91a02 0x30ba035c90f0576))) (q (q (w 0x1ae03582bf0592 0xbe2487c85b0685 0xa4c03581ef08b2 0x1a5a035ca79052a) (w 0x29e41108b55009e 0xc7442f87d08527 0x252c4f48b2f0446 0x1d64180882f0fd2)) (q (w 0x6fc34b804f020a 0x32e417f8293036e 0xa4e53c8b490192 0x1dc3e888a10eb1) (w 0x336c0318223158a 0x92c14b82210436 0x20bc3f483010526 0xa4e53c8b490192))))) (q (q (q (q (w 0xa5c110804f19b5 0x1fa414982f905fa 0x2e6435b429394f2 0x262222cc7e909d2) (w 0x283c0e08a730d7e 0x1ac22c885f83ea 0x1a5a149c29314f2 0x29e45a5885f1692)) (q (w 0xe1c4a2445980d6 0x1adc0e085190532 0x116403587e909d2 0xa5c65c445994f2) (w 0x7d403b822114f2 0x7d45f9496188b2 0x2d5c41c49e988b2 0xa6422c882f13d2))) (q (q (w 0x20e622c892300d6 0xa5c22c81f51a05 0x1162491c83914f2 0x216a491c923124e) (w 0x88c17f8345020a 0x7d406483011246 0x29e414b875908b2 0xbe44b087d11072)) (q (w 0x29e414b845903ea 0x25ac617485b9072 0x216c2fb8a3d161a 0x11640fa8839036e) (w 0x23ba035c06b0526 0x30943a744598806 0x1e9a21cc439087a 0x1ce241cc7bd0556)))) (q (q (q (w 0x4543dc485b8212 0x22f464448ef9022 0x17ac59c8ae29247 0x7bc18f8b8a924f) (w 0x25862f58a3d045e 0x10f44f4c8d716c5 0x2d8c4688a1e94f3 0x10fc20d840691a3)) (q (w 0x337c0a54ac5887a 0x2cae1548a6895c7 0x278a329c69b0ca5 0x320a5abc0db19be) (w 0xb0c42787f115ce 0x247c34247f1841e 0x95c0cc829717b6 0x2b9e2a886968d0b))) (q (q (w 0x3661a288b301b1 0x96427485190d6d 0x1a163428031052e 0x246a459cb230f85) (w 0x31bc40f491b80f2 0x1f4446d83449647 0x1a1414b86489717 0xa7c5ae8bb68c93)) (q (w 0x92c12c80f10592 0xb2c1ba46858c92 0x1aa40784375925a 0x92c2f583230ff2) (w 0x154c413492d92c2 0x8cc14984f318e6 0x1b3e2f583570d9e 0x209c390853b0d95)))))) (q (q (q (q (q (w 0x1a1c41a8c5b18e6 0x14ee11d80f10f1a 0xa4c29d82331961 0xc04178824b04b2) (w 0xa4e49689610d9e 0xb842b584e31055 0x114c41385af0db2 0x1abc38884f50a22)) (q (w 0x1a1c41a88191662 0xa4416182c101e2 0x96411d82930546 0x92e49689610496) (w 0x169c1628ab50d09 0x17ac4b0892d0496 0xa4e5ad86b68497 0x154c41744e38496))) (q (q (w 0x13cc27a86ad104e 0x2dbc1a482f88a77 0xb0415d8961124e 0x92e12584e30a76) (w 0x17945e1827d0525 0x28ac25f44e38bd6 0xa8c2bf88708a77 0x14ec1618b050a76)) (q (w 0x17942f4848309c6 0x138e2f587f90d52 0x1d0c2bb84710dd5 0x6dc1608ae888e3) (w 0x8cc646453b8466 0x2b1c1a484be8d0b 0xd2426583788693 0xcd419b83310d0a)))) (q (q (q (w 0x2ba219bc24b09c6 0x6dc1608bcd178a 0x177c19883490466 0x2f72198c4f7066a) (w 0x20d40ca8349964a 0x1c008800d0362 0x3634f8810800f 0xaec14c827d1881)) (q (w 0xa1c2ee805e86f3 0xa6c0c280ab014a 0x15241268aeb1316 0x1c01c837880bf) (w 0x92c19884f70d52 0x275435b4007866e 0x1e19b8007049b 0x132c3ae86e31025))) (q (q (w 0x135435e82b1099e 0x1c9c12587bd0663 0x2c1400388030906 0x17ac19a824d0bd2) (w 0x1d72126ca2b0586 0xcd606481550296 0xac419a8aa90111 0x213438589bf0d7a)) (q (w 0x2cc415d8aa7046e 0x93400385eb0d52 0xcde3428c3e866b 0x120c2568b5b0111) (w 0xaec42685eb066a 0x93419b86a91662 0x1cfa044c0070496 0x454085875d02c2))))) (q (q (q (q (w 0x1c12587bd0112 0xcc2003c00717ae 0x5cc3938803160a 0x92c3de8bd70912) (w 0xd6a044c00710aa 0x15541c983eb0802 0x22c44c686a7130a 0xfc40180c9107e)) (q (w 0xb0c624829b16b6 0x51c3f681850476 0x42c24487ef1066 0x21545eb80890e7e) (w 0x1c2c12587bd000e 0x934267875c849b 0x107c2b3865a849b 0x122454386e90146))) (q (q (w 0x5f463b8b050626 0x1cfc144824d02d6 0x1c42a8bd70112 0x1912044c24b0f7a) (w 0x45426a86bd10de 0x28e388875308a6 0xb045e6835f15d1 0x28a0b5c233036e)) (q (w 0x1ab45bd40a3899e 0xb0c25f84f5105e 0x1e3441a84890146 0xd6a051c16b0ece) (w 0x15541c983bb0836 0x22c44c686a7130a 0xa6c5ad80c90ff6 0x1ccc01f80410476)))) (q (q (q (w 0x1d343fb87d70ede 0x5f65be82bb0fb2 0x8ec12786c90e79 0x1d6c18987ea849b) (w 0xa6c064814b0e56 0x100c1588617049a 0x13544d086bd0d66 0x2df415d817d0892)) (q (w 0x214c1278ce882fb 0x26844c284030192 0x31fc3af8741100a 0x262c0b38b7d02fa) (w 0x1c04481730766 0x31545fb417d8576 0x584371875e8583 0x1af415882c10e82))) (q (q (w 0x1ca4628880509aa 0x218c06483a88583 0x135435e82b10576 0x224581874d0663) (w 0x1944400433582fa 0x1acc1ff88a50d22 0x1ccc26a89a10626 0xcd40b08b0312f2)) (q (w 0x5f415d84630112 0x9342c0856c866b 0xaec0b08c590476 0x1ac430b82e1122a) (w 0x112426a83310d7a 0x28c0be82c1066a 0x5f612580070112 0x320444180cf1009)))))))) (q (q (q (q (q (q (q (w 0x31443af884f022a 0x5cc0b081770e52 0x118c0be8489125e 0x2d6c645417d800e) (w 0x27b420187bb049e 0x5cc38a87b90f56 0x1ac434d80a30576 0x5f43df848909aa)) (q (w 0x93612580070112 0x93c14d80c905a9 0x1eaa160c2bb0496 0x27c416087bb0806) (w 0x28c231824d0e5e 0x1ac445b86bd0562 0x5f43df848909aa 0x93612580070112))) (q (q (w 0x27406881d50325 0x16ac18d89a10ad2 0x22942018a5d12de 0x1ac4170869b0b02) (w 0x122426a86b510d6 0x1eec1278c58813b 0x1cbc38a803f013a 0x2c9c0b38ab90f56)) (q (w 0x5ac126874702c2 0x28c15d8267035e 0x5f43df87a90112 0x5f4649824b000e) (w 0x11243d5403f8496 0x2f204ec24b0112 0x161c202819f0c46 0x27b401b80f90b0a)))) (q (q (q (w 0x1be438a8b8112da 0xccc0bb81730546 0x1ec40fc85eb0276 0x1a6c35e862b0eca) (w 0x1ac43d586b510d6 0x51c3df848909aa 0x28e44b8714806f 0x252c3f5807b1869)) (q (w 0xb0c1d983570602 0x27c420187bb0146 0x17ac01b872f0212 0xac435987a9045e) (w 0x1ac445b87ab0d7a 0x1efc244809d09aa 0x92c0038089007e 0xd5c0ab894a806f))) (q (q (w 0x224a051c22f0bd6 0x6ac23781c10522 0x25bc3dd8157035a 0x59c38a80a30546) (w 0x21ac3d580370e8e 0x122404e84d50d6a 0xfc00380890f7e 0xe423740378496)) (q (w 0x6b40d58157013b 0x6b40d5809c81a3 0x1f345818982813b 0x82c1ab89150586) (w 0x8bc2f580390436 0x274068808900c6 0xdec6288bde8073 0x311c0bb81730c6a))))) (q (q (q (q (w 0x92c01c8489125e 0x18c23180d1000e 0xde01f8037013a 0xe601b84cb15c9) (w 0x24bc0c28a170fe1 0x17ac19984cb00ea 0x28ac4a583010146 0xe41178a13058a)) (q (w 0x1d0461e875e807f 0xe9c580409d8f7e 0x31c14b84410206 0x15fc2c88c1d0dd2) (w 0x61458685a30d7e 0x2742658075125e 0x252c10d80630382 0x2e9405183010416))) (q (q (w 0xb145098a2b0666 0x69c0d5824b0bd6 0x1c7201fc03f045e 0x132c60f87f3141a) (w 0x2e2401f8038813b 0x9e45ad88848073 0x92c34288190576 0x218c5f7403f8072)) (q (w 0xbbc0f38ce28147 0x5cc2658807022a 0x18dc3358c890e6e 0x17943a888250146) (w 0x8ec13e80c902aa 0x7045ad8aa916e2 0x206415d803f110a 0x1ebc01c85eb0d0a)))) (q (q (q (w 0xcbc619403f8496 0x2a9c1ab88250602 0x31ca063c2bb0bd6 0x2d6c584824f09d2) (w 0x34615d85eb0382 0x14ec40c80ff1036 0x55e40f80390fba 0x153c10a83cf0289)) (q (w 0x3ac02f80c10156 0x17e0aa8c9d030a 0x2f9c4f381e70d05 0x55c02f417d837e) (w 0xfc29c80c70696 0x201c08a817d11da 0x32405186370cd6 0x206415d81550ea2))) (q (q (w 0x1ebc01c87dd0a76 0x29f201fc4cb0496 0x18dc33582ed03ce 0x1cdc1808107132a) (w 0xfc11b817706ae 0x1ebc2f581550ea2 0x14ec40c82bb0496 0xfe06480390fba)) (q (w 0xaec01f8aa91109 0xe43ee853b1032 0x17e15d83a8807f 0x2032051c55317c5) (w 0xdc05180c78996 0x27c439740a3807e 0x1ac438a88b702e6 0x100c1f78bb311d6)))))) (q (q (q (q (q (w 0x1eb437c87470f56 0x55e3dc87bb0f7e 0x5f620184890d4d 0x20443ac884b0ffe) (w 0x55e0ab8553109e 0x55c4ec87891451 0x32401f824b0bd6 0x132c02f823702aa)) (q (w 0x3fc62741578146 0x6162f58a670b36 0x1c143aa8095018d 0x6140ab87b51082) (w 0x92c1a582370146 0x55406482bb007e 0x132c63440a380be 0x281c2658734818f))) (q (q (w 0x307c06386350d62 0x31e5d58bed0892 0xdc06384cb0f59 0xcbc01f824b0112) (w 0x17ac0518aa706ae 0xda415d805f0192 0x28c1ab82851796 0x342044c5eb0576)) (q (w 0x22402f81a901fe 0x327458389408147 0x28c5b8824b01d6 0x2240e0805f02aa) (w 0xdd425f405f8576 0x17c01c85eb058a 0x5ac265880a8113 0xe41258007006e)))) (q (q (q (w 0x222003c05f007e 0x92c01c80070d0a 0x76c49a8b6e800f 0xe603d8944806f) (w 0xb2c2fa845b0b8d 0x17e069843c807f 0x10d426140898896 0x31e48b86b68147)) (q (w 0x23c4cf40d180aa 0xf141f141558196 0x5bc3ac415787ca 0x1cec40f87b9132a) (w 0x6162c78a6c82d7 0xeda0c9c9231329 0x131c00341ad86e2 0x192414f400786a6))) (q (q (w 0x28fc4cf82fe835f 0x2e1c01b82a083ab 0x25dc10582591576 0x8563ed80b31472) (w 0x8de019803112e9 0x145c4c785bb0a55 0x176451c424b9112 0x26242bc89a508f2)) (q (w 0xc12c83b70d7e 0x55c1f2824b1696 0x964017802907c6 0x96456f82371696) (w 0x2d241058866846f 0x1f1c24588b08497 0x18dc23587d50be2 0x1d243e287310296))))) (q (q (q (q (w 0x9643b882fe849b 0x26041a2426783ea 0x156339804f00aa 0x17c43a8848b09ad) (w 0x19e423586b90ebe 0x88c06542918cea 0x329c3a78291068a 0x96402a86350296)) (q (w 0xf9c66c8301001e 0x93409a812d020a 0x414091812d026a 0x7541f38cd90602) (w 0x2cfa02ac0c904b2 0x14342bc89cf09f2 0x1641f285ff037a 0x1544bb820b00a2))) (q (q (w 0x14666c825904ce 0xdc02ac8351145 0x76c12c89770416 0x17644d2413584fe) (w 0x20d20eac2590af2 0x76c13f81d516a6 0x336402882a10536 0x252c41a405184b2)) (q (w 0x85415081db0502 0x96414d84f30336 0x1cac235875e849b 0x19d431a814d0e9e) (w 0x11ac31b42678ce6 0x1cc43e287d5029a 0x18c13383430e92 0x4140998129049a)))) (q (q (q (w 0xc0409a85d90652 0x85414088350546 0x76c27980510336 0x2db412c82a10536) (w 0x66c10a8281106a 0xa6c0ed805109e6 0x652126c2590542 0x7541b28a39194a)) (q (w 0xa8414d824d1312 0x2622126c05104b2 0x99e0cb819b06ca 0x283a148c3f910ce) (w 0x7564c481d514e6 0x7540cd885f1691 0xa7e028824d0522 0xd0c3e9896d0e2d))) (q (q (w 0x18e431a886b0ce6 0xaec0a789148577 0xa542da8cb700c6 0x15fc142829f0546) (w 0x2e3c06f821501ce 0xc040ea84f30336 0x14412680c90522 0x28e2028c007046e)) (q (w 0x96414d82a1026a 0x4d602885ec81cf 0x15340eac1ab15b1 0x6bc14c4215841a) (w 0x2b3c07081a0835f 0x219c0ad423782b6 0x15602a8b6e849b 0x2aea148c3ff17e9))))))) (q (q (q (q (q (q (w 0x163c2bb42958016 0xa862f7890a853f 0x142012c3f70049 0x3c06540518bd6) (w 0xaee2658a328197 0x2f22160c4cb0829 0x17bc0c242c38bde 0x6c60d88b2e830b)) (q (w 0x3420c7c18f0c81 0x3c0aa40d1809e 0x85610a854a82ab 0x3392162c35d0839) (w 0x17dc4aa42e1825a 0xcbe1e783c88637 0x149a03bc07705c1 0x132c23e42e18bde))) (q (q (w 0xcd617d86c70663 0x3da19bc4c51369 0x149435f43538552 0xda649e843a86bb) (w 0xbec33f8cf50af5 0x112443843758646 0xcac193883486f3 0x7840408c6286f7)) (q (w 0x17ac1c3888d0cb2 0xece4a387448753 0x298a1e2cbf11705 0x42c39b43c98446) (w 0xc8c3fc8b7887ef 0x105636b857a87f3 0x1d2220dc32d14bd 0x1d3c3a3875f0846)))) (q (q (q (w 0x2dd4633814c883b 0x25040f88220883f 0x11be2f58c848847 0x1e3a1d9c3b30eb9) (w 0x30543e844799072 0x5cc39244bf8f42 0x2e5410989d289c7 0x13ce1558a1e8427)) (q (w 0x1bca27bc3090c61 0x10743a487590456 0x149e11a8a8a883b 0x94c18e86dd11e9) (w 0x1cbc18c87be8a73 0x3384110453b9232 0x153e18488ae8a97 0x154e14788d7087d))) (q (q (w 0x227a2d1ca1b1439 0x18122d5c0b30162 0x7442e98271040a 0x63a138c3450686) (w 0xbac174804703f6 0x1c3c15a875c808f 0x2ee1c980ba8bbb 0x1bd22efc8bb12a1)) (q (w 0xb2c5d645ff8806 0x19061938c4c8c47 0x1eb40848b7d0e5d 0x25ec0a5464596e6) (w 0x19462c7897c8c93 0x196e38e82a90f89 0x13520dec1bd035d 0xd141a184d70176))))) (q (q (q (q (w 0x18d431786730d62 0x10ea33fc3070c6e 0x8a634d88cd0452 0x19442df827f18b9) (w 0x9fe2f78b9510fe 0x1d4225ec4bd0b19 0x10922c6c79911ca 0x84c13f45bf872e)) (q (w 0x1a0e18e8c2a84ff 0xe92342c31d1535 0x17bc622887f08aa 0x7941d344558b1e) (w 0x102c2578a2083cb 0x1c5fc43a78bd6 0x1f2c48181888d0f 0x1c09a805104b2))) (q (q (w 0x62652686b680a3 0x1a46265813509d2 0xe12354c5bb035d 0xdc600183710746) (w 0x1adc526805109d1 0x1c9c5a3875c80a3 0xe1640188511026 0x1ada1b8c3710a55)) (q (w 0x1a444ac8371038a 0x6220e2c05100de 0x6fc60381af16ce 0x146028806f038a) (w 0x2040df80031282 0x23bc4c3872480df 0x216443141898eb2 0x11044bf41bf943e)))) (q (q (q (w 0x1f1c61186fa838b 0x1a460018cb486e3 0x2ebc05980af01cd 0x3302357c2591312) (w 0x290a364c00300f6 0x19d433c88ed0d72 0x1b3e0d489688d97 0x1b5e2f081c3172d)) (q (w 0x1b8e28881e31649 0x278a379c4490ac1 0xac43328347078a 0x19ec2e543c58cf6) (w 0x229a2e5c6a30d36 0x287a2aec55d0ac6 0x7d45414705915a 0x17ea387cb1700ee))) (q (q (w 0x8ac3e7471182c6 0x33443147158e0e 0x105620a85c48e2f 0x213238ec1f5122d) (w 0x19c5d447278aa2 0x212a395c14f0296 0x21c07d47318aa2 0x1cce2298560810f)) (q (w 0xa32398c7311089 0x1740f6473d855a 0xbb423681ff0086 0x18bc3358905027e) (w 0x176228805e8087 0x239a02fc2cb0535 0x38c55441ed84ee 0xf9402c8a3483ff)))))) (q (q (q (q (q (w 0x11460e08a268537 0x1d3610f8a9d07c5 0x1a9651186a51331 0x1ae424a8cfd09b1) (w 0x288c1848679118a 0x1d4e0f08a54892b 0x2d6c17c820f16c9 0x256a3aac1c10436)) (q (w 0x16d64ee857b0b6a 0x1c3a3adc23b16b5 0x121c32b4767825a 0x1b54398476f890a) (w 0x1dc65668ae08dab 0x54403e888f11e5 0x1c2c309884c8f13 0x21ac582896d1046))) (q (q (w 0x240c31a86b10c72 0x2e3c570857f0546 0xd5c3fc8c9b038e 0x4142f983230292) (w 0x1d4003864700c6 0x223a0e3cc09122a 0x8640e388f30c5a 0x71e1918ac903ea)) (q (w 0xbdc1fc859706e9 0xc8c3fc803703b6 0x1e240e340378be6 0x2b240fa8037043e) (w 0x17cc19183571936 0xd5c2e48c9b059a 0x16c20e3c3230be6 0x236431c850110d6)))) (q (q (q (w 0x15fc3a58149135e 0xdd403181510fc2 0xdc17b821f0a32 0x2bfc3f783610546) (w 0xd9414f8009001e 0x1c64069801306ce 0x17cc1ab85c9059a 0x71c3c98b8f0646)) (q (w 0x3c2004c105000e 0x52617c8ad50d0a 0x18c11d8a6907a1 0xdc004821f11e6) (w 0x172416687190292 0xc8c1ab82a30ff2 0x1c3c980130be6 0x23943a54009838e))) (q (q (w 0xbe40b381050476 0x69c0f782df199a 0x2400387930546 0x71c1b38365053e) (w 0xc8c3fc8b8f06ae 0x312c1fc40098be6 0x17cc0048233045e 0xc8c57040098646)) (q (w 0x2c9435b40378be6 0x25ac2cd84e9042e 0x17cc11983f9006e 0xc6c3b840378012) (w 0x2401b8357000e 0x75201bc5f30646 0x1c004803703de 0x1c9406987a08013))))) (q (q (q (q (w 0x12942638692806f 0x1c7c06988208293 0xdc28e800c82a3 0x2334312400d903e) (w 0x8be27c8c26838f 0x12a214fc4a514e1 0x15f439842cd8996 0x6160c2873085bf)) (q (w 0x310218dc5cd0fc1 0x8fc17543238b2e 0x227c398423f8616 0xd5e39388468617) (w 0x2a1417e832b1661 0xdd6210873086c3 0x1db43ce85d91409 0x97612e8ca50af2))) (q (q (w 0x5221e8c3d90a31 0x23b467b4149896e 0x84456543f9920a 0x17ac41a837b0bca) (w 0x8c40d8421186ce 0xc241754231846a 0xc9441a437b822a 0x90c15280468843)) (q (w 0x93c398404783a2 0x93e129873083a3 0x1cc2129c2550e61 0x15e439842558b26) (w 0x12de2bb87308953 0x168227cc57b0e61 0x223c39845018aca 0x13a62b284e88aef)))) (q (q (q (w 0x1cc22b9c5730e61 0x163c39845758aea 0x16e02d87308af3 0x1cc2204c4090e61) (w 0x1594208440d881a 0x105e2b284168823 0x1cc2207c40f0e61 0x1594130425984b2)) (q (w 0x15ee2c8873084c3 0x1cc212dc25b0e61 0x2764398457d92ea 0x16464cd87308b1f) (w 0x1cc22c9c5650bc5 0x1bac39845978e86 0x16c651487308b43 0x1cc22e6ca030e61))) (q (q (w 0x293c39845e39512 0x1bae2b28a148d27 0x276a38cca9f0e61 0x1594275471f8aca) (w 0x1c9e3ce873089d7 0x1cc236ec6dd0e61 0x1694398474391fe 0x1d2e2b28b408b4b)) (q (w 0x1cc23b6ca0f0e61 0x159452d435f86be 0x1e262b28b608ee3 0x1cc22cfc5650b3d) (w 0x2e1c398478d8fb6 0x1e7659687308f27 0x1cc23d4ca3b0e61 0x2e543984295852a)))))))))) (q (q (q (q (q (q (w 0x1ed643f87308f57 0x1cc23c2c7850e61 0x1fac39847bb975e 0x128e2b284a28f97) (w 0x1cc23ebcb9b0e61 0x1594512451f8a3e 0x1f7662687308fb7 0x1cc2170c2e10e61)) (q (w 0x15945e645958b2a 0x1fae2b289c88fc3 0x1cc2160c5650581 0x297c39847ed994a) (w 0x1fce66787308fe3 0x1cc23fbcccd0e61 0x25dc398425f84be 0x1fee2b28c0a8ff3))) (q (q (w 0x2b4a400cc430e61 0x303c398480d8aca 0x206e5e287309033 0x1cc2150c2a10e61) (w 0x11dc39848219686 0x8562b2821488ef 0x1cc209ac1350e61 0x1594537447188e2)) (q (w 0x11ae2358730904f 0x1cc202ac0550e61 0x39c398426784ce 0x20e62b28a0881cf) (w 0x1cc20eac56503a9 0x16ac39842138426 0x190632087308b57 0x1cc220dc41b0e61)))) (q (q (q (w 0x194439845398a72 0x12f625e87308ca3 0x1cc222ac4550e61 0x1a1439846838d06) (w 0xe162b283848d0b 0x1cc220ac4150e61 0x1594131427f84fe 0x12ce259873084c7)) (q (w 0x1cc2357c6af0e61 0x16d4398483f963e 0x5462b281508b6b 0x1cc2191c3230e61) (w 0x30a4398425d84ba 0x1bee41886fa8acb 0x14420fdc1fb0689 0x1cc6078883509ea))) (q (q (w 0xbf2418c5d50f71 0x32f2393c72719a6 0x14c417648418556 0x14c608584930626) (w 0x135208dc11b11ed 0x2d8a307c8c50c1e 0xbea422c673119a 0x7de0d581f7095a)) (q (w 0x12b640384491025 0x212e06488e71849 0x122c543809b09ad 0x1e1c41187d30e7e) (w 0x1cfa428c7bd1066 0x22aa429c8231462 0x184c663485f80c6 0x116622c898690cf))))) (q (q (q (q (w 0x87a437c0090f49 0x1c60dd823500e2 0x159219dc20f0675 0x1bf43a3487f88b6) (w 0x1cbc3d687af18ea 0x214c4094889971e 0x22360f88b9e90a7 0x204a1fbc3f7100d)) (q (w 0x10dc2d6488f8216 0x223c39f44378556 0x18fc18885448b5b 0x8c1ac868b0c86) (w 0xa820e7c1cf0722 0x7740d842a18a46 0x104621484108623 0x1bd213cc27904c1))) (q (q (w 0x14ac18d45458b02 0x4b438f431b86da 0x1ee4543873a86db 0x1f40e182208c7f) (w 0x20c42ef8a308c87 0x223e3dc873b0f42 0x224e34f848306d1 0x1a8435c84d502a1)) (q (w 0x228e5e98822913f 0x247c2f784e91731 0x229626781c10bda 0x229e2748083172d) (w 0x22ae26785ed0bde 0x1dac3b18561185d 0x2a141b08c13191e 0x242f785f11546)))) (q (q (q (w 0x158459843618252 0xc9c609876b185e 0x2b3c1268b050e26 0x17c409483610432) (w 0x6521b0c0090bde 0x6ec0e183610636 0x13ec2f685ef1156 0xd86452836d099e)) (q (w 0x4a455182190499 0x22961c385408ec7 0x22ae58585511645 0xd14339869b087a) (w 0x24742a888da915b 0x5b40af8bf9115a 0x56c06482230472 0x7841bf8129159e))) (q (q (w 0x87c28885191556 0x20c55684cf1236 0x62a457c4e9139a 0x1841ea82170122) (w 0x254c09884db0286 0x277436d89670902 0x6ec56780270016 0x20c094815b015e)) (q (w 0x1544650881c804f 0x1714220800d15ca 0x2fac5f48935050a 0x8ac61740618bea) (w 0x57c1928cf90e06 0x17b42fa88ad00c2 0xaa460440618602 0x85c03087628123)))))) (q (q (q (q (q (w 0x2fe409481bb099e 0x3244a2802705fe 0x2c0948acf02b6 0x27340418aad099e) (w 0x9e285837f09d2 0x9c030c36d1945 0x22bc27489cd06ae 0x2c4404786ce804f)) (q (w 0x157440e4217952e 0x207a1b6c5511092 0x2c8c427872506a6 0x1544469872286a7) (w 0x2fa4064835306da 0x56c53a84830602 0x252409884a1074e 0x9444ee8bf9099a))) (q (q (w 0x2aac51a8129159e 0xc441d1837d042e 0x143c54b815709ea 0x273445781b3004e) (w 0x20c55684cf09d2 0x2f042288cd2804f 0x70402889171236 0x2fe2098c083155a)) (q (w 0x23343398217979e 0x29d4126828d0602 0x2b3c38988a70366 0x4a40ad80c90b4e) (w 0x2e3c0138083099e 0x13a44e640278262 0x4c4013806102b7 0x23e40b389e0804f)))) (q (q (q (w 0x17b41a7824c80c3 0x1840ad8ca30252 0x20c01384cf0262 0x1f52030c361004f) (w 0x2422098c53b12be 0x1544417424d8926 0xd4e11d84a8869f 0x2bd21a7c34f1055)) (q (w 0x1bca1b0c4c5094e 0x17e448143a78556 0x4d41608416898b 0x133622483a08583) (w 0x136e21d88e30b65 0x13d6057806f01d5 0x17763ae85dd0e65 0x1b6e43181150efd))) (q (q (w 0x2f72063c059018d 0x39605784f501ca 0x13d628c806f0335 0x13a44c7840906f9) (w 0xd94265865d02ae 0x1bce1a780290a32 0x29cc05784f501c9 0xa5c35f87ba81cb)) (q (w 0x23c5878c7b052f 0x104c1ef80fd1262 0x327403d80af082e 0x88207ec0e5098e) (w 0x3f402c8917052e 0x2bc20b80e500f6 0x39402980c681fb 0x14e07280fd151a))))) (q (q (w 0x14c26583b51519 0x18c4d5405381ca 0xffc1b2839b087e 0x11d45c783b506fe) (w 0x41457140c7869e 0xdfc1ff80c708fe 0x3245c783b50996 0x1fe2063c053122a)) (w 0x4140b882d519a6 0x10fc35182b10296 0x105c5c783ff06fe 0xe586ca)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1581239),(4,16980123835),(6,4543799548086983461991037931290711),(8,1026919682631073939),(10,657604719695413264),(16,103375185313602399407587400),(18,136904701649097),(19,9298199447479417823347),(21,1035927981665894568),(27,819738702582046743),(28,873796744135172230),(30,3579064714901121007638),(31,1121523865665069209),(32,2535548817783202240660741470543901),(33,8458027275819726496210583738859537),(35,52174531574135881825911143057186021425),(36,19109802627395240610011181250073083938),(40,12550856839),(41,950368385308541079),(42,6641629601838587510898),(45,1157564208897736810),(46,12618117929805699014681),(47,1121496924475826326),(48,1040434329803808883),(53,12550856816),(55,1499271),(56,127004935708817),(57,999886538786652305),(59,1026923531458568331),(67,693273021356469244245145993233),(68,12618009843414642122777),(69,1139514622124294256),(72,83567246254135),(74,37782510941179011878084630),(75,86448526675474818955157523),(77,7159938205905548295122350609023005),(78,1288152099175743502),(79,282270278373146871828672757766),(81,9298262518218454827164),(93,3166841946426044148030950735741819418986127386),(97,73752592536779443454320793),(99,8080624264422077161611),(101,11812429963),(104,12282192011),(106,117570471175457090184601610),(108,37783211944481458322112560),(114,36225742966320777676278205781559730198),(115,842273745968218226),(118,100066162573463),(120,1026919683100868776),(123,4612122915974116999197),(128,842259452384034928),(139,1825580289944514897476308764278790),(141,999886538987978891),(152,9298023806543120015419),(154,122058341539954),(158,1040455773703241894),(164,9335092958170382573776),(168,6937138747478536632515552084680759),(170,122056193745035),(171,122059549622414),(173,15503253619),(181,86445317383413737993273366),(190,309519770017737215012013072406),(194,1139547607540310130),(196,86446239720618525666967639),(199,32040223802813787805122570),(201,4611951758295274070038),(202,873790146729820294),(203,873792345753075846),(204,873796743799586950),(205,124804368777350),(207,14905419600110310195234),(208,873791246241448070),(209,873793445264703622),(210,873797843311214726),(214,119860392173706),(215,102816686727334),(216,1026919682631073934),(218,1324114368224616454),(220,11812544647),(222,1040434330609311913),(223,37782289463144991978414102),(226,65588468875105984730882070),(227,2547993),(231,34712057826119396263493039813858120101784226947106),(232,100617462112370),(234,9334894774494520754291),(238,15637749902),(242,128102769434758),(246,1040433231030558870),(249,8412557569709195894923),(251,633901772789619494723079323786),(253,1441187618913361963),(255,1040432681274564761),(257,4612122915974116933661),(259,517249969260297448407461202620828797698114),(262,15906472107),(264,76473561124172989071786152),(265,1139547609687761010),(266,1067465274423689331),(267,1441257441995489335),(274,123616834470152191827386402),(275,1441187618577784849),(276,1022573837773095336522956595222),(278,277328793864097631546246447120),(279,134702188298408),(280,1026919682966429838),(283,4503175309269431344300791807721610),(287,11585073224685896048666),(291,11289920813158069854226),(292,11289920815357093109778),(293,842273747243294867),(294,104576695600647841765367834),(295,102816485367922),(297,99517816004722),(298,136905640812658),(300,102816619585650),(301,100617327632498),(302,9482743470851661914226),(303,107214867447922),(304,837769598330101875),(305,950359589014364275),(306,76473745609628124609700009),(307,56524034345510701504708722),(311,1116992773347090489),(312,7870515857365382719099762832277538),(314,517249969341432039186687935647780430217282),(316,851282596369686643),(317,8265123215508995563547),(319,1139547609688113266),(328,15237960912789815353375),(329,12349530290),(330,134150553231474),(333,999918977332633742),(335,1139534415481421978),(336,9335174024612338540658),(344,3547423),(348,2434136759790973803798492227059736),(349,120410483187851),(352,8191304731065035407499),(353,139104932561077),(354,2028471242300489109506482273075206),(358,76472970792326687394119834),(361,15089887040847405711394),(362,10552519497145680912406),(366,1116998273120780440),(367,124258908258418),(368,626472923849610658564743037042),(369,614076899472173896322188918918),(389,1139547609016713330),(392,1049464069583896718),(394,123617277192009961460531234),(395,1855551770315939888),(397,136352529449062),(401,139101174407282),(407,586850682084856052814125981718),(408,120960977617050),(409,1153027619828375709),(410,74962440707106906177945754),(411,15101288641),(412,1139533315029967005),(413,9298023808194401697969),(420,74961739501124332211486854),(423,229),(425,134155586125875),(427,2031736),(428,1468229558448218118),(429,32040223946946570214768650),(430,136904835883177),(431,138555109695602),(432,1013430326775996573),(433,9187505493132153921739),(436,42540427859477222344168563296497500182),(437,14794739153262386675778),(438,9298167881594726481969),(439,37783211917454912755327005),(440,12987516739770835992640),(442,842266599142613106),(444,4464634536726975143992),(445,94905288935630121780789279),(448,4125806661722910743014263376384913609589063714),(450,846825948315508283489259511896),(452,999913479908810891),(461,8412701696993644462222),(463,128108541304966),(464,3579064714900986707990),(466,77380440032886443751178392),(467,4464621025927757307959),(468,141303889059975),(471,284758249185828961997027688479),(473,9150449851754554531870),(475,119860459298954),(482,15975272216737939382303),(483,1026942225639629000),(484,11140472847),(485,8265141265648747413646),(486,9445800442560935297229),(488,1040455772360982671),(489,15436824666),(504,277328795487568756363026300994),(506,1026937277300359313),(507,8265123215508995792923),(508,126035128862779262621941786),(510,1008921229187940529),(515,12470512453668838203410),(516,120410819158130),(518,117112149532786),(519,120410684416114),(520,119861331779699),(521,119860996235410),(522,616567892599378012461369319538),(523,119860928594035),(525,9334926302439617380466),(526,5111707020012651614580096153288734),(527,10552519497145680912398),(528,8375673092609590755485),(529,102266192576654),(530,16617236399593237087901235419493253126),(536,1117027412326547608),(539,4464634540573453680695),(540,846816880043695580120248672326),(552,1040434330541932691),(554,626472923923384135057493393522),(556,36574249204354882658844697),(560,27808651491857247890653213),(565,1032495794575179479080858001434),(567,1004408832393674925),(568,1099002568859426930),(571,1017936123883069554),(572,9150449853955188408377),(573,999920078253801619),(586,64470093344386203849763575853694189585),(591,168796671290074395025922142542957067337753),(593,123709756645491),(596,134155586650226),(598,9150593986729276547159),(599,8412710713539151020189),(601,9335079445721159057522),(602,8412728729037172129949),(603,134155586912370),(604,5192861427203010442519350592684189),(606,9445872493555621273714),(607,1116998272918880313),(608,9298140884736309698590),(610,1843393),(614,4464548962835691520022),(617,37783396492999085485949016),(621,36573843362474465589395478),(625,106113409089560),(626,470969905621178990970151087914569603039238),(627,124806382076039),(628,1859699),(629,134705007009907),(631,37783101318056363772248104),(632,206716307021912),(633,11806479223652350386231),(635,37781330205429360616488985),(636,134154512908402),(640,1117027411990839411),(653,571996609764109550677863374870),(654,981870488190722141),(655,828762947018973298),(656,13282160193960348811304),(659,11342585991),(660,128108541313192),(661,136355079848104),(664,940939013525403961419945697309),(668,604180632749720056539406106738),(669,1135009371148263485),(672,119860056285322),(673,1837524727892598790),(674,37783396492984790827851801),(675,13429734148749316948012),(676,7158165463545855164550),(677,873796745410429074),(678,15906472108),(679,4612172457769041354800),(681,26297162157928486757777430),(683,222108865871974),(686,4612194978517769224241),(688,4464621025927824416824),(690,9445854480805909438578),(694,13651113095329869389874),(696,10551947485560669921311),(697,134705409581170),(698,124808731189362),(699,7158178972145177116786),(700,139104933027954),(701,136905641074802),(702,842273746773524594),(705,13872496542212319518776),(708,13724918087124272185396),(709,62476231120297846563851675032787419202),(710,554652149554246349471216975898),(711,1121511768218574962),(712,9482765980053101494378),(713,77380587624860028939960435),(714,9335174024060434964594),(715,124259646742642),(716,76473745596115677668245698),(719,1157559809509851251),(720,1099002568523808882),(721,75264192587193745604616345),(722,9298276030114096889970),(725,1139547605325471858),(726,9150566931048664883227),(728,9445854480806043885682),(730,542281212896909316540830253170),(735,136128400686889749762659555718424179056646),(741,103670001262959567227592760),(742,76472712497364612953620594),(746,864776897878794299),(747,15436562490),(750,614066017663742552698639335449),(751,12802558334100885135386),(752,127008760782983),(753,124259378307186),(766,14351864145614343323654),(767,36574286205931623916429337),(768,14499438098204019736582),(769,14647012050793696149510),(770,14315123789751604543522),(771,2312442300355490579888528234397714),(772,14942159955973048975366),(773,455617246170867498827846647839),(774,15089733908562725388294),(775,351604291002770914896758923290),(776,3449143),(777,1585329197751664657),(778,3514655),(779,3547451),(780,11843201539279130345503),(782,15436611648),(785,1121530462734835865),(787,3449113),(788,3514649),(789,3547417),(790,11812520071),(791,3416349),(792,2398346975798534291481),(793,3547421),(794,3383583),(797,9150593972441799458873),(798,15435956331),(799,56220806500687744691011666),(800,1139533313822072946),(801,127005002817671),(802,8043618172539943247899),(803,100066162573335),(804,3394610782210705539094),(805,1751956332824813574),(807,16980582622),(808,9445872513348709720178),(809,15237447501882203758617),(810,3186995),(811,14315123807345938333762),(812,15503589511),(813,8043645190834743615543),(814,122059750563975),(816,2066283061724846407694),(818,3547447),(819,1042415336882693115867868577814),(820,3383611),(821,3416379),(823,13872496542762679066649),(824,711649014735487006),(829,3547457),(830,3318099),(831,47688082829932397457944366957449158682),(832,14942313105852063088706),(833,869297544567668850),(834,869297544567799922),(835,1499200),(836,15052993570294320398402),(839,134702725243034),(840,12483747975),(841,8191345281052122964082),(843,80273610948720),(845,3383639),(847,34760196396652087829258262),(848,3514711),(850,309514329630111447007919210522),(851,3394610782212584628246),(852,9482747978299580276902),(854,127558852821175),(855,1017933375104016498),(859,230),(860,3514721),(861,80273610948714),(863,1884387),(867,136355885326525),(868,126456388042891),(869,11843372707403870732348),(870,3416435),(871,105565264421008),(874,1032479775902164654429017956383),(875,136354945843335),(877,3357676757270472679446),(878,1098981675721973874),(881,1117019716349010086),(882,1441187618846343197),(883,633894217187867487858660638914),(884,4612208489316651565116),(885,6863013045421294633075),(888,4612208495362153349176),(889,69823546707017503790522503),(890,4464634531228745654297),(893,9150449851753615007760),(894,29319808829440772280672285),(898,1589839392301080632),(903,564559297716183155449628024966),(904,9482761497345134944413),(905,1116998272919207993),(906,864770300876505137),(907,10551947470167238500377),(908,1121520564580032626),(909,83566574952471),(910,1040434330541867147),(911,842273196212314227),(912,98967590600810),(915,7158183480143924740210),(917,963203791195364248658964037649),(920,8523206508404574322854),(926,11437526291493953937430),(929,1139547610090455154),(933,1134973634403524720),(934,8597182651827351847054),(937,127006882013353),(938,8523418181985845526698),(941,127005942538291),(947,68915929896995013891547270),(949,864790096045736000),(950,842274297670320242),(951,117269494288334069109948482),(952,77380587624833637976211571),(954,981864992377716826),(956,1008886590141939808),(957,999918978003992774),(961,1153060609204125900),(962,626472923923262529070790058098),(964,9298280536463375671411),(966,1098993770350174322),(969,1098979476430282866),(970,100065758928919),(974,1139547610493157490),(980,1121511768487010418),(981,1139547609687883890),(985,4612208486566060294173),(986,1139547609419415666),(989,1017933374499733618),(992,8412728729038447321282),(997,1032495794575179479632694444058),(998,1288079525166702606),(1003,8191345281054136230002),(1004,80273610948694),(1005,6936818044912748806259),(1006,1139533313889181810),(1007,9335052420824926757018),(1008,837770698042974323),(1013,8523413677836462268531),(1014,124255217016946),(1016,7158183480144126066802),(1017,58639839069354975934070898),(1019,8412562077157113938034),(1020,842273747041992818),(1021,837770147884507251),(1024,8412697181297912905842),(1029,981883686357368922),(1030,6936818046562150465651),(1036,9335174021863693779058),(1037,16376160370),(1040,616552779366268206736076750962),(1043,77380550735873279708790899),(1048,864793393506418749),(1050,124806650757288),(1052,6899902032168378056819),(1053,1884266),(1055,824250001945419890),(1056,37783396492987538466070557),(1058,11843327641718031310870),(1061,8523377644635154538519),(1064,5030592236878516348427212140724304),(1065,856729468851422472749632340027),(1067,16711688351),(1068,2629919),(1069,702619822093230107),(1070,11437373169657520209951),(1071,122059078901775),(1072,1117015863091658841),(1073,1288079525166702614),(1074,86447346669393529881427990),(1075,871568125190600042077030645818),(1076,157784281120816),(1077,3449209),(1078,127000640020519),(1079,869297544634531894),(1080,4464634536726975152184),(1081,4464634536726706651192),(1082,2892063),(1083,2398346977998698528794),(1084,3579064711049407315982),(1085,2892091),(1086,711647912471961630),(1087,9445854485753711763570),(1088,33853022344527157685223464),(1089,3579064711049407315990),(1090,15436873824),(1091,129361814882671981649944602),(1092,554663030919919810375934492727),(1093,127558852591799),(1094,11812577419),(1095,31905244877681586810489207680446119962),(1096,1013431975237787790),(1097,2854839771274149905380743324549368311789846550),(1098,1288059732078305294),(1099,10551947485558790660121),(1100,1153060609203740843),(1101,2629947),(1102,1008911880251736081),(1103,8701708382996231959396763923308599),(1104,2398346971950243561486),(1105,9298276029017134923869),(1106,1040451371361452167),(1108,1139513522008596634),(1109,15033630809),(1112,3579082725447916797974),(1113,103371201222221288081719318),(1114,4612208486566060326960),(1115,3383643),(1116,3579082731499056414794),(1118,2580767),(1119,3579082725450198777904),(1120,1134987379708313724),(1121,12617969311018801094687),(1122,3579082729848245289008),(1123,1026944424327389378),(1124,8191340764260302307484),(1125,122060556427459),(1126,3383607),(1127,37783396492985339442847800),(1128,37783174906860530037088278),(1129,2398324453952576495638),(1130,1288112512663248927),(1132,2066283055127776673814),(1133,1134992875521056829),(1134,3449175),(1135,3357676757270472679438),(1136,3247018808625449877526),(1138,3209985700644520189978),(1139,127005875388566),(1140,1117015865104736310),(1141,34760196392146288641253398),(1142,3416445),(1143,981886980864598043),(1144,11812552863),(1145,1139516821147631770),(1147,999886538786652299),(1148,999901932284985483),(1149,87421510402190),(1150,10671571094),(1152,16980361409),(1153,2097377),(1154,3416411),(1155,27808651550416138681237526),(1156,12765664863547799822362),(1158,126457260597382),(1159,2398346976348290105366),(1160,1884355),(1161,10604126238),(1162,1294366),(1163,127005875323022),(1167,15503745190),(1168,2398328957551734079502),(1170,297140974714950986839901093940),(1172,12550799499),(1173,103),(1175,1135030266030686301),(1176,123159598211216),(1177,1040453573673074823),(1178,102816753819802),(1179,69822218266651494795665434),(1180,2028404386284037923462673126735878),(1181,29233222134314316329596799643072931737703702249482),(1183,9298275992726473170974),(1184,102265722617994),(1185,74961924229789240857280646),(1186,873796744135131270),(1188,8191345281055680061587),(1189,12684992654),(1190,11409891470),(1191,102265722724494),(1192,11585073225236054728730),(1195,122608902602918),(1198,8412728729038447247554),(1201,13960298655),(1202,15101313233),(1203,999919527894032538),(1205,134702725243050),(1206,13872496542762007986201),(1207,113643639274792352479641625),(1208,13557612703),(1209,2040033),(1215,34759975017706603835285526),(1218,3579078226246335963158),(1219,1288077324264357913),(1222,3394610777814538117142),(1224,1292566082363932698),(1225,1441220604597829661),(1226,1288061931101593622),(1227,3579060201952221806617),(1228,12765709902292852490266),(1230,9482639867718797721756),(1231,122059750596747),(1232,3579082731499056414746),(1233,2398342472748662759446),(1235,1396214294534086678),(1236,2066283061724846440470),(1238,3247018815222519611406),(1239,3247018808627060531226),(1240,11812397191),(1241,14020088512500852293692),(1243,16711925953),(1244,8301854575722788700294),(1245,123615100291544634567647238),(1246,34758794281953104282992662),(1247,1585329197751697425),(1248,1288077325875011610),(1249,2515308503280075497729613917339700),(1250,9445872510600199233693),(1251,116010826260627),(1253,16711950558),(1254,15503999111),(1256,16980386014),(1259,1711502556964552764),(1262,2097371),(1263,9445854496201219965081),(1264,100065759912075),(1265,1288077325875011598),(1266,869297544366366874),(1268,12654984380961251581974),(1269,4464503924087350042638),(1271,7626953570371634206016490371997718),(1273,127008760471591),(1274,9335079443521531822237),(1275,1878069771875745884),(1276,111838699131638170830815282),(1277,1040432130579177622),(1278,36573585126071831024336951),(1279,1819510327235371014),(1280,127008761258150),(1282,1135043461982617789),(1285,103366643654795),(1288,17181663391),(1291,710652846410155876390106005564),(1292,136904701657289),(1293,9187505488733100589209),(1295,1441220604597854264),(1297,1441220604597854256),(1301,139101174431917),(1302,9445854489054595702953),(1303,4612208486566060326968),(1304,12765583798204147130397),(1306,999918977332396170),(1307,9445854496201421283481),(1310,1153027620029792429),(1311,122059750727819),(1312,19948530483311984024567814),(1314,8265006132918498869404),(1315,1585333595798167632),(1316,122055320805447),(1317,127008492830855),(1320,15571148935),(1321,175934544551984),(1323,34760233285634986286137366),(1324,9445854489054595588249),(1326,12618090910408166268950),(1328,34759975017706601956188174),(1330,2072801),(1331,1139547609419407541),(1332,2066283061724846432270),(1333,1121523315305357481),(1334,1153060609203863729),(1336,1013430877135978650),(1337,116009685147786),(1338,1490998),(1339,12214689846),(1340,284752808613717738307371589654),(1341,4611978784841981575194),(1343,122407096840658888262115334),(1344,1441187618846318617),(1346,102816485294234),(1347,3579078226249758760989),(1351,119861331779730),(1352,1035927981263011974),(1353,1585335794821455960),(1354,136904701657257),(1355,13960265887),(1356,999919524135018579),(1360,127008761004201),(1361,103366643761299),(1362,571997215112904494473041551502),(1364,127005942538390),(1365,873778601589293190),(1367,127008157278374),(1368,633901773675225360191439995036),(1369,111829918476942290041921591),(1371,8523404683283000508560),(1374,11585118260682304167978),(1375,837756402579406875),(1376,3209985700644520189966),(1377,1026926829993599118),(1378,846853145309220564801958363154),(1380,873801694353686698),(1384,102816283992218),(1387,127008760971335),(1389,102815948292238),(1390,1135026963334570077),(1392,1153060609203863724),(1394,1785946),(1395,80273610948715),(1398,102266393952422),(1399,12483764393),(1400,1139547609419391129),(1401,11806956645352944967740),(1403,981870488190181403),(1404,15101149329),(1405,34760011924705551143452694),(1406,136355079921832),(1410,136354475475033),(1412,9445854480806043885734),(1413,123155503726681),(1417,846779546430816403),(1418,1022416083272171687),(1419,7158183480143924879494),(1420,76170591776981236353024093),(1421,29319845686888028321480733),(1422,123159866613912),(1424,1035949972569555115),(1425,123155503775833),(1428,120410483507342),(1429,2398324455051618361358),(1433,8412701692592913498251),(1434,103371422700243763445039126),(1435,1013430877135913114),(1436,8412584596256037666984),(1437,1950106471098474510),(1438,1026919682631073959),(1442,136902151209129),(1446,85222285762590),(1447,309521584070549423609117614102),(1448,75263934283211826116313222),(1450,100616723685511),(1451,3210102802481504575502),(1452,9150634526281875988646),(1453,127005942538418),(1455,127006546411689),(1457,11437499272096421175318),(1459,1121521114201645228),(1460,1139513522210095258),(1461,101167352062102),(1462,103366643785875),(1463,1026919682631098536),(1464,828762948898177171),(1467,102816485187731),(1471,1012665177679264893948108488729),(1473,11437373169657520111647),(1474,1441187618913443865),(1476,1835104),(1477,11807051219843796566064),(1478,227051231723542),(1479,86),(1480,123315045737123898500644930),(1481,6863017558368784269427),(1483,1117019716348854414),(1484,1117019716349083831),(1486,1585335794821455952),(1488,102265722585223),(1489,127006076387463),(1491,4543799551110257259754182165364767),(1496,1896107256035295254),(1498,11437274089915626496022),(1500,914332990414569614),(1501,11843327642267988451354),(1502,213862125977699),(1503,4612208486566060318776),(1507,114362498007115),(1511,1441218405574606903),(1512,9150404801458388541468),(1513,9298276025712023183453),(1514,6973711533059362496566),(1516,1292601819042373720),(1520,5276061572045281157142),(1522,68915671624575129729958038),(1524,1277980),(1525,76169411027718040785748122),(1532,1572928),(1533,15033311328),(1534,1288108114348269599),(1535,1585333595798208599),(1536,12987624773931600896017),(1537,136904701427881),(1538,37783175050993312446734358),(1539,102815948218510),(1540,1245208),(1542,9335174020214291865753),(1544,564566551271195428713596698780),(1547,1765467133854670854),(1548,12618469225971206258775),(1549,1544782504635129870),(1552,1843409),(1554,981884780364947479),(1558,6973711525362110013470),(1559,98967590600816),(1560,1135026959979126877),(1563,1026919682966642856),(1564,106113140604956),(1565,68915893003518413156712602),(1566,1288061931101593614),(1568,139104597057717),(1575,633901773859782876218007158936),(1577,29319808829440770670043161),(1579,1134992875521319005),(1583,1544784703926820886),(1584,16643981425),(1586,83571004751961),(1589,15503540359),(1590,1040455771018895529),(1591,83570400698457),(1592,75264229494203688565768344),(1593,1117019716348993704),(1596,806231204919697542),(1597,127005942538416),(1598,16913318012),(1599,1135030259722166361),(1603,11584825526706189361181),(1604,11585118260681968443421),(1607,9150593965844059193433),(1608,136354475147353),(1609,1117015865373171770),(1610,102264111972391),(1611,981871590654828571),(1613,106665581437101),(1614,86871620378763),(1615,309519165554827392302383767566),(1616,34760196392146838866862102),(1617,87420973432966),(1620,8120967257),(1621,626456299680560257235109888134),(1622,100615985512595),(1623,1121502972125511849),(1625,11585253399457786454071),(1629,9187505471138766872729),(1631,842260551895662704),(1633,684613670927802423),(1634,106113409040400),(1636,864759855448563771),(1637,1523770),(1640,1022419930287661190),(1641,873801143523885190),(1642,11806790008317569146936),(1643,123705729302544),(1646,102815948390539),(1647,1292580927314640918),(1651,127008761233591),(1653,34759827313132582266462237),(1654,34759827313132582266462234),(1655,12765664862997775466522),(1656,11409809457),(1657,6604326222345617530906),(1660,8412566580757278294173),(1661,123314123386405015691821122),(1663,8412715218239430983822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577890,get4 s2577890 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577890 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e3c66f817505a9 0x3f61ff84c70582 0x8e42ba8aef16b5 0x70410f81f1172e) (w 0xe2400383db122e 0x1c7214bc3731262 0xe2223ac13507b6 0xa5c51b89310bd6)) (q (w 0x243407280fd08ea 0x104c20b8373085a 0x245406480c7151e 0x2bc01880eb06fe) (w 0x105c40040c780a6 0x31c0d281a30342 0x2bc029803106ca 0x18c48b40e5869e))) (q (q (w 0x65c64786b7135a 0x6940d187d90342 0x3f4165854881fb 0x1b9a07ec3ff06ca) (w 0xe7c291842d12ba 0x2d4401f86230bea 0x39407e84cb06ca 0x14c01880eb018e)) (q (w 0xd3c06480af122a 0x29cc0d0819b0692 0xd940298031018e 0x1bcc35b403f815e) (w 0x2bc0798031005e 0x31fc42a4053807e 0x4c429d87a6818f 0x2074224803c81cb)))) (q (q (q (w 0x131c498403d908e 0xa41db83df07ca 0x14c001841306ee 0xfc05780f30062) (w 0x4c635f847681fb 0xc400183b707c9 0x14c20983770052 0x68601f80af01e6)) (q (w 0x145c00181311741 0x149c11885650a56 0x3f40d085eb1362 0x2a3c209841706e6) (w 0xbc018802900a6 0xfc05780f301da 0x1b6c3c74029869e 0x133c4b2403f8f2e))) (q (q (w 0x26e2079c02900a7 0xa4267865d015e 0xdcc1c440f381e6 0x17d417182bb0826) (w 0x133c05783651206 0xa407980e9000e 0x22340e08b2081e7 0x14c07940fd843e)) (q (w 0x3f447840538052 0x104a079c083099e 0x3f61a783651666 0xdcc1bb83fd0711) (w 0xb0406880f301fa 0x2bc1b280831556 0xa40748053099e 0x3a6529837081a3))))) (q (q (q (q (w 0x133c0ab86f3076d 0xc4014807f005e 0x2bc06880ef13c2 0xec4209402f8d6e) (w 0x214c3de407f86ee 0x16403c8a9081e7 0xd4c2a940fd876e 0x6860d9837f0a1a)) (q (w 0x29d40d089310ef5 0x10b426783ff0442 0x3f41db805900f2 0x38402980c902ca) (w 0x104c20b80d1171e 0x2bc014802f00fe 0x1641da8ca280b3 0xa401780af01c2))) (q (q (w 0xbc1b2839a805f 0x1660148083069e 0x3241bf843f171d 0x133c1f2407987fe) (w 0x1640148159005e 0x1fc0188ca280ff 0xa40578059025e 0x135c3278c3080b3)) (q (w 0x207a01ec81d007a 0x193c4278ae5173a 0x3cc266881e80ff 0x154403f815d0ece) (w 0x258c65183e7007a 0x133c1ff83650192 0xdfc01780530052 0x2bc02c80ef171e)))) (q (q (q (w 0x1ac434e89050062 0xd3c06880790d36 0xf40a983e4807b 0xa601484cf005e) (w 0x122017ca0509f1 0x203c3f1877d1862 0x14e1a7837c807b 0x4202cc34f118d)) (q (w 0xd3c2cc4011869e 0x1fe1a784ae80f3 0x12e2068c34f1435 0xd3c4fa40e1869e) (w 0x3ce1a7839a81df 0x1f02078c34f01e1 0xd3c1e340fd869e 0x5661a78ac282a7))) (q (q (w 0x1e120b2c34f1671 0xd3c5f241a1869e 0xa5e1a78c108463 0x30ea15dc34f16dd) (w 0xd3c1b142c1869e 0xd261a787f685c7 0x25720f9c34f03e5 0xd3c25a4353869e)) (q (w 0xd961a78cba86c7 0x20020d8c34f0361 0xd3c03b4371869e 0xdce1a78cf880ef) (w 0x30da1bbc34f19fd 0xd3c1fa437d869e 0xe6e1a78b3c8713 0x2a921cfc34f0b45)))))) (q (q (q (q (q (w 0xd3c22a43c7869e 0xff61a786e687eb 0x12ca209c34f0e1d 0xd3c1664417869e) (w 0x5261a78148859b 0x1cf2188c34f0621 0x15fc27c434f81a6 0x115606d89a2885b)) (q (w 0x3ea23ac3ff0615 0x12be1df80f90b7e 0x14c464b83130085 0xc045e744b38926) (w 0x12e636384f8896b 0x2e144c382e710b9 0x15443f142e78552 0x52426f44cd8fce))) (q (q (w 0x178c2d04149898e 0x149e1838c8689eb 0xac41a383c9029d 0x243e343c98cf6) (w 0xc94589453b904a 0xc4419283488aeb 0x10841a4459983ba 0x149416488268843)) (q (w 0x168e434814c8b43 0x4da2dfc06b0f71 0x52a09bc47f08f6 0x3a4393447b9322) (w 0x1a6c665867b0d62 0x10f408281150d46 0x245453a80db135e 0xe1c5ad8b8f0882)))) (q (q (q (w 0x300c48f857306fe 0x171c2e086b7152a 0x764119823503c2 0x3a657285eb0446) (w 0x1adc0dd89571805 0x3a626782d901d2 0x3a20ecc87d0839 0x45423d40e9898e)) (q (w 0x107654a86b685b3 0xb86170835d0f39 0x2abc22f842f00f1 0x206c2f58651163a) (w 0x131c17081db0af2 0x178c40c407981d2 0xb8403c86be85c3 0x191a03cc5eb0ca2))) (q (q (w 0x1a6c5c7843d099e 0x3a435f851706fe 0x13d40ed81e30882 0x154442741db8b72) (w 0x2e2426a8a931862 0x1e422081db0d62 0x1ada0edcae5098e 0x117c1ce81e39806)) (q (w 0xd742e042e18af6 0x76c2f582e109ea 0x2daa0edc0e9098e 0x3a4164825b01d6) (w 0xa62170c1db00de 0x76c16482e1036e 0x244465741db899e 0xb2451685c703c2))))) (q (q (q (q (w 0x21220edc5eb03b6 0x1e40f0c84f0aa2 0x2241bf81e285c3 0x2a4c358869b14ea) (w 0x76c6048b8f0896 0x2e2457282e101d2 0x15843ea40e9898e 0xaac4278825018e)) (q (w 0xdfc0ee8516818f 0x1a6c4f1843d00c6 0x6ec35e86b10562 0x31c3ea41db81b6) (w 0x133c48a81db1526 0x3a45c7844914ea 0x76e65484d2818f 0x133424384851385))) (q (q (w 0x213427987b883bb 0xb8642787d10f42 0xe4c2218589040d 0x23b435884d71526) (w 0x133424486370c6a 0xd760d0884e840f 0x22c423683e7178d 0x213c31b8489120a)) (q (w 0x41440f87dd1382 0x145c2cc84c70622 0x31ac0e18209146a 0x1fc40408659070e) (w 0x1ffc3f480db1416 0x1fca1cec30108c6 0x1fa41ce87a100a2 0x1afc238439d8602)))) (q (q (q (w 0x30c2236c5790426 0x1e32238c48304fe 0x1362269c57f0052 0x2dc45c9444b8896) (w 0x12945ff881e8b13 0x132c48045998906 0x1ffa2e3c84f0b73 0x178e33686151382)) (q (w 0x1d642dc884f1912 0x4843dc82430e76 0x16e6082812b0266 0x178e3e885e30a4d) (w 0x4ac3ac81050b72 0x1ee412181210e76 0x2f3a2dcc7a10266 0x240442687d11062))) (q (q (w 0x1e8409081330b56 0x2c405586b711ce 0x173c29782ec8cb3 0x19cc32c884f0626) (w 0x18dc31a866b11da 0x1ffc2bf87a11382 0x41442184f911ce 0x1d6405980b10156)) (q (w 0x1cec09987b90256 0x16e2090c6b70242 0x1adc05880ab11ce 0x2ac26581208157) (w 0x215c66485d08157 0x3b4056830b109e 0xb9c4db87d08243 0x1af433282b10cf6))))))) (q (q (q (q (q (q (w 0x2b421681208257 0x23b4095875911fa 0x1c9463784d50d66 0x103c055847d0906) (w 0x4863d087ff0f72 0x484095c0dd11f9 0x1ada216c0ab103e 0x18c03f83e30706)) (q (w 0x1d644e089e3157e 0x28c2e145b987ce 0x1f4416b85f707ea 0x1e0439d8abf0cfe) (w 0x207c3dc8483105a 0x5c4051c4cd01a2 0x2ac4b3801308fa 0x5c455f43f5881e))) (q (q (w 0x1ffc3ac83f51382 0x1f44184827087eb 0x1cac4278523073e 0xac447687df00fe) (w 0x1af43598abf0cf6 0x20b43c084d71162 0x13343ac87b90906 0x2af4113819e8b9f)) (q (w 0x1a04297853f0fa2 0x148c2218275073e 0x1f7c03f84d5109e 0x19ac47686730d62) (w 0xfac31b86350146 0x1adc2e783ed0b72 0x36c1fa87091086 0x207c090842d0eb2)))) (q (q (q (w 0x259c41687810026 0x103c055847d0906 0x169c3d087ff0f72 0x275c27c40a3899a) (w 0x18dc11d88ed0243 0xc4c06d89950326 0x28e4e580a2844f 0x10f42d98505039d)) (q (w 0x1a6c476886b069e 0x1ad42c285870cca 0xde435e86b10d66 0x20b43c082ad17fe) (w 0x13343ac80db0906 0x19c4dd8542839f 0x24ac4e089e3087a 0x1af435882b10d36))) (q (q (w 0xe2c0bb87091802 0x120c3c0801300fe 0x1ee420780ab08fa 0x207c3ff875901b6) (w 0x2ffa0bbc4cd1922 0x5dc39d899510ea 0x2ac23e8483103e 0x36c42687b9081e)) (q (w 0x213a0bbc7ff0eb2 0x129c14f873b044e 0x89e3ac87b90906 0x20c418487df109d) (w 0x207c0bb87d113fa 0x2ac23e8483044e 0x21343ff87b9081e 0x27f43ef883082ef))))) (q (q (q (q (w 0x19ec3d087d105c2 0x89e4268bff0d7a 0x10d414ac29511f9 0x2ac23e89670986) (w 0x28442f98161081e 0x2ac23e8483044e 0x207c0bb87ff081e 0x1294170c0a30f42)) (q (w 0xe7e20780ab08fa 0x15fc47e80ad09f1 0xe7c4278309145e 0x11f424187d1097e) (w 0xa243dc840f0156 0x5bc170439f82ee 0x5de1448177073e 0x5da149c25b0525))) (q (q (w 0x2efa051c7a10146 0x1ee442782930546 0x13e42bf80070fa2 0x2d6a0bbc40f04b6) (w 0x1adc1bc82938546 0xc2c252884d103e 0x1ffc23e848302ee 0x96c27c857f0156)) (q (w 0x152051c40f0146 0x1ea41ba8c0303de 0x13e421a80530706 0xb7c35f896708fa) (w 0x2c0518577081e 0x1560558013000a 0x11f402a86c70fe1 0x28c2bb80ab09f2)))) (q (q (q (w 0x103c00980050016 0x1542e684c280ab 0x15dc27c843512ce 0x4c002800b0146) (w 0x15620780ab08fa 0x5de27c89b70669 0x1cec42784bf0f65 0x1541b0829f004a)) (q (w 0x14c2bf806b0906 0xb7c35f84f9086a 0x5dc3e8896708fa 0x28c00980050aee) (w 0x132c00580ab081e 0x28e0b9873a80ab 0x17b20bbc1930e75 0x1ab40e086e30b76))) (q (q (w 0x310441842e19552 0x73c27143358fbe 0x286440f8c91109a 0x73e3ff807f094e) (w 0x207a0bbc1770eb1 0x129c0e78a19044e 0x120c3dc817700fe 0x1e843ac80db08fa)) (q (w 0x243a0bbc7ff05c2 0xcd455f87d1097e 0x213c3ef82c31882 0x23f43ac80db02ee) (w 0xb843d0827904c2 0x4c4a2823b0d6e 0x13a426580050016 0x1ffc02a80b50156)))))) (q (q (q (q (q (w 0x6ec1e8821e82ef 0x30bc0e7c6b70466 0x132c24080131936 0x2ac274817704a2) (w 0x61a113c055016a 0x1d40a1833d053e 0x30bc47e87db129a 0x16641e286bc8287)) (q (w 0x17bc42684bf0ffe 0x1d643e887a10bca 0x207c648887084f3 0x154420873b06c2) (w 0xaac2d389490906 0xb0e42780550e96 0x9e4161841d1099 0x2524617814305e2))) (q (q (w 0x85427482510f42 0x154265896704ae 0x2c4a280ab11fa 0x5dc11387d1000a) (w 0x40a0a1c013016a 0x143c0a9803b0b76 0x2cac50c872513ba 0x1d41ec802b109a)) (q (w 0x2b6c10782c300c6 0x69c5b681ef03aa 0x8ec47e87590286 0x2c0098945014e) (w 0x132c2408949000a 0x13a40bb82570f42 0x1f4402a80b50156 0x2ff4079403b844e)))) (q (q (q (w 0x155442140a78eb2 0x4c0534143907a 0x2802053c6150156 0x324402c83e30432) (w 0x10fc029837f1432 0x4c1ff840b1186 0xec43ff80db0996 0x3f45fe83e2844f)) (q (w 0x278a12bc7590996 0x95c40f84d710be 0x1d6435c86150996 0x159c14742798906) (w 0x2334476801d0ba2 0x21433986751482 0x1d341118239068a 0x17dc2e280450fa2))) (q (q (w 0x2a541b289c113c6 0x3244591884f13ba 0x10f4166835302a6 0xe0c1ec83d5087e) (w 0x2524241827906fe 0x1d6406d80a7044e 0x13a40f7830100c2 0x24c00982ff05f6)) (q (w 0x1ffc02a80ab0f02 0x1a8430a87a10996 0x10d4042c4cd0076 0x25241d8801300a6) (w 0x95c64841538996 0x10f40a98a190706 0x36c35086150026 0x13a43ff87a10eb2))))) (q (q (q (q (w 0x54e265894900aa 0x25240a9837f04f1 0x1e8426587ff0026 0xff42cf808482a7) (w 0x14c2208a191922 0xffc20584731186 0x4c1d884e902a6 0x1d6435084cb00aa)) (q (w 0x1ffc05387ff0f42 0x135c40f40a78f42 0x23f20a9c3e700b2 0x13ac58b4257815e) (w 0x4c002808511fa 0x29c12b894900aa 0x2502042c4cb0156 0x1adc67381c107b2))) (q (q (w 0x132c240800b00d6 0x29e02a80ab09d2 0x140c0d985131079 0x15bc14781e509c2) (w 0x110436686110206 0x26b431b863906fe 0x1406d89e316ae 0x1ffc05483ff00aa)) (q (w 0x2bc05588fd0eb2 0x2c8c2fa83fc8153 0x27ac4d6884d0882 0x2b02081c7ff0e4a) (w 0x4c08180a90546 0x36c20583ff0996 0x2bc05588fd0eb2 0xf1c35b40a98ffe)))) (q (q (q (w 0xf72081c4cb00ea 0x18d41bf86b102a6 0x120c23989e316ae 0x1ffc1ff84cb0152) (w 0x40c05788fd0eb2 0x2a600980ab0816 0x11fa0a9c47301e5 0x6cc28a41e58996)) (q (w 0xd641f185530746 0xec4029838b0706 0x24ac345815303ca 0x19430084e90d6e) (w 0x1c24054806300ce 0x1e0404980130206 0x102c1ff84cb00aa 0x2ac47e875901b6))) (q (q (w 0x2a626687ff015e 0x1e84081c2e10d6d 0x13a405784cb0152 0x132c08141e580aa) (w 0x40e02a84e9015e 0x1ac440f8c9109b1 0xf8c34d83e700b2 0x20f450c8383044e)) (q (w 0x90c3dc82ff0aaa 0x14c0f281030f42 0x2d420584cb0762 0x210c05788fd0eb2) (w 0x2ac009806309d2 0x18c0a9847f00aa 0x40e05584cb0026 0x155441e8c1b044d)))))))) (q (q (q (q (q (q (q (w 0x90c3dc847f05fe 0x1d643ff80b50996 0x54c08180af11fa 0x2ac00984e91086) (w 0x1ada0a9c1e500aa 0x54c3d081e591ce 0x50a0a9c0af016a 0x89e05780b511ce)) (q (w 0x1543dc82430151 0x2d5a054c2270f42 0xbfc274821915ae 0x89c3d080a90d6e) (w 0x23f43ac810302a6 0x2bc1ff80550156 0x29c054c7ff016a 0x5641a88286814f))) (q (q (w 0x15fc1a287d10696 0x14d410e856b0446 0x112a081c2e903ce 0x20c40b580891492) (w 0x213a0a9c7ff0192 0x54c3ef81611992 0x19ac36686730206 0x233430a86a10d72)) (q (w 0x6cc14786630cbe 0x37405689410e4a 0x23f404180c9014a 0x2a442184cb0016) (w 0x1543dc82430156 0x286403f847c814b 0xa2425f84cb0d6e 0x213c3e884e911a2)))) (q (q (q (w 0x3243dc84cb0fbe 0x2ac05480550026 0x54e06688d08207 0x1540bb827d04c1) (w 0x54e154815282b3 0x40c05b80bf0e4a 0x1d643dc80550fa2 0x213c1448159014a)) (q (w 0x132c05580a90fbe 0x5ec59180f88207 0x1545b186630c52 0x33405c81030f72) (w 0x56405b80bf0e4a 0x1d6405580a90512 0x5045a240b9814a 0x21342fb8333185e))) (q (q (w 0x1c9405c82a3055a 0x2ac05b80c1017e 0x40c14481590152 0x2e40b980ec8173) (w 0x2e605282890206 0x1ffc06d81930b8d 0x178c39d87b90486 0x1d6405c873b157e)) (q (w 0x1ee402a8243014a 0x29405387a0814b 0xec0e7822e814b 0x132c240805509d2) (w 0x4c64d80ab0152 0x26cc42640a7814a 0x20f40428a950dda 0x15427488430aaa))))) (q (q (q (q (w 0x132c4a4848300d6 0x23cc42783010152 0x29c17d831d185e 0x2940098c9b0156) (w 0x1adc0428678814f 0x1f44052806b0686 0x227411640b9814e 0x1bb45c585d3040a)) (q (w 0x9c042807f0cf2 0x176c42781431432 0xa9c15289dd0bea 0xc0410580b9097e) (w 0x1e0400982fb05fe 0x120c02a84e9105a 0x1ac3d084cb1292 0x1f4405280ab0152))) (q (q (w 0x286431e4027814e 0x94421a850100a6 0x210c00980270076 0x259c4a4805509d2) (w 0x2ac05484cb014a 0x265445e8526804f 0x15642286e48077 0x221a042c169103d)) (q (w 0x147465484d50d72 0x1c41887d10f72 0x37402f8085109a 0x1465f80b1020a) (w 0x2960958119004e 0x464013851d0109 0x100c44740858256 0x2a60f38cf0814f)))) (q (q (q (w 0x258c1d584610d4a 0x183c04d84d707ce 0x29c2d5884f0106 0x1f4441889fd109a) (w 0x414408882d0f02 0x9c0028cbf0f72 0x4643ff87a10e76 0x2940428169103e)) (q (w 0x20fa042c1670256 0x31bc1d040a58382 0x14f449240a78ffe 0x174c135844f088a) (w 0x23b4145843d00ba 0x19cc33a88cd0d36 0x236c15489930f66 0x1cec42787d10926))) (q (q (w 0x207c0b18a6502de 0xdfc3ff8037014e 0x204400588430a82 0x1e840428725004e) (w 0xd3a053c4cd014a 0x106c327884d192a 0x2a4c26a884f0a3a 0x1a8c34d86650d62)) (q (w 0xdfc3ff8c6f0112 0x142678083152e 0x9c408800b0026 0x2943d080850e4a) (w 0x10f2055c0a707ce 0x19cc1f8869b089e 0xaa448389930802 0x1f441dc80370926)))))) (q (q (q (q (q (w 0xeac1db87ff0e76 0x258c1bf816302de 0x207c532884f0a82 0x1e8405383e70156) (w 0x2044416800b014a 0x13340428725004e 0x213c2358674814f 0x17c4418810b0dca)) (q (w 0x17b403585bf04b6 0x1f4439d80271022 0x29e05386b68157 0x19ec3158087068d) (w 0x23ac3e886a30552 0x3243d0816114ba 0x9c40888fd195a 0x1c2408c80850e4a))) (q (q (w 0x21405387ff18de 0x1d2c37a408782be 0x2c62fa85f1109a 0x21e0438163103d) (w 0x18fc064812900e5 0x2c8c28e84cf0d3e 0x100c042816d103e 0x9c40880a70ffe)) (q (w 0x1c0c54073810e 0x9c3ff8b23001a 0xaa402a400d810a 0x1540b787d080ab) (w 0x2c42f640b98f42 0x132465687a10806 0x1ffc0398087001a 0x20440428725014e)))) (q (q (q (w 0x34c05c40bf804e 0x2a417640b98512 0x2a633d8617068a 0x934060c9d1109d) (w 0x1f4441880a90d56 0x1ee405c87a1000e 0x132405f8105197e 0x21c39d8073001a)) (q (w 0x9c40880050ffe 0x3605380850e4a 0x278a039c2a90dc9 0x1ffa042cbcf10b2) (w 0x343ac8087819e 0x23bc27b40a78e4a 0x21c48740a98f72 0x30400687590612))) (q (q (w 0x1ac3dc88ef010f 0x9c151897305ba 0x5d4392800d0eb2 0x21a05cc17b0fa2) (w 0x1ee4392884d056a 0x9c006875911de 0xc04184835c810f 0x5d44e58086817f)) (q (w 0x21e09a817b0fa2 0x1934146892b0369 0x23340a7806714fe 0x30bc33981c90c6a) (w 0xc041948631170a 0x1408f87270aea 0x9c40887810026 0x5ec3e887250552))))) (q (q (q (q (w 0x1e8438d81790e12 0x343ac8175010e 0x11041fe40c1899a 0x21342f3857f0b5e) (w 0x12ec2f884bd10d6 0x213c31c8301017e 0x23bc05487170c62 0x1e8415480c10f72)) (q (w 0x1c943e880b9010e 0x2044009817502f6 0x131c0068759004e 0x18540ba8188810f) (w 0x343ac88ef110e 0x1f443dc8309004e 0x63a05cc7ff000e 0xacc157867303f6))) (q (q (w 0x1c9431a804b0a6e 0x52c16c890f0db6 0x100c05c80c901be 0xc24043882d0ffe) (w 0x1ee4006875911de 0x9c40880070fa2 0x47c65540b980d6 0x160058013000a)) (q (w 0xef421d8445093d 0x18e435386db11ba 0x20b42018189019e 0x1c943dc87591022) (w 0x3401387ff099a 0x14043813b09a2 0x4e0ba80b9109e 0x85205cc6cd1565)))) (q (q (q (w 0x12ec19685e9079a 0x1ee447789bc817f 0xac4315893a8183 0x298435180650cf6) (w 0x2bea06ec4cd14ba 0xdfc32b848f075a 0x18c0338a350bfa 0x261c4f181131086)) (q (w 0x20b43c080930016 0x343ac80271022 0x13a428c400b899a 0x10fc35b81b306fe) (w 0x18e430888dd1706 0x40c263800a8207 0x37422784450806 0x1f440bc87090552))) (q (q (w 0x4c3d0871b02f6 0x20440068759010e 0x1c943c0882d004e 0x2fa005c7ff02ea) (w 0x2c220884f098e 0x1ffc20180b101ba 0x1f4438482a90182 0x1c9438d817b02f2)) (q (w 0x21c00987a102ea 0x9c408882d0f02 0x155a005c00d0eb2 0x1e0a009c5330a06) (w 0xfcc00985690afe 0x17c426384df0d02 0x12342488441071e 0x297421f884f0906))))))) (q (q (q (q (q (q (w 0x100c126890919de 0x241439d8811105a 0x18e446e86370d9a 0x9c0058af70296) (w 0x1ffc266800d0eb2 0x4c06d87fe8027 0x2132009c00d0eb2 0x15fc3a587250c46)) (q (w 0x100c324836f019e 0x204442784930ffe 0x9c3ac8af70e76 0x4c3d080070fa2) (w 0x21e532800d0016 0x243a058c3f90c6d 0x29c48740bf81b6 0x1d6457b80f5056a))) (q (q (w 0x17d4426800d004e 0x1f4400585f111b6 0x239a053c9030bf2 0x2fa060c25b01be) (w 0x2fe3e887a1097e 0x2fc28f82a30155 0x236c05387250ffe 0x17e42fa85f10fa2)) (q (w 0x2bdc04389030bd6 0x343ac80270016 0x1d0c284879c8017 0x96c02f40878b2a) (w 0x96c0f2405f81be 0x2c8c62940a781be 0x1cec392881f0ffe 0x343ac80271022)))) (q (q (q (w 0x772055c0a70016 0x25b44cb85b30722 0x21ac416884d056a 0x1ac454984d50c72) (w 0x3763ff89870c6a 0x2bc5b380870539 0x37418582130e86 0x213c00287b91502)) (q (w 0x1ac426a8a930906 0x2c8c4c386350ce6 0x29c39280ab0ffe 0x2044003825b0fa2) (w 0x207c0068759004e 0x8ec23a40058016 0x11043dc82eb1186 0x1eac13f89c50602))) (q (q (w 0x122442785ef0af2 0x19ac40884830a3a 0x21e31c88dd0c6e 0x72c1ff86a70c0d) (w 0xd0c1a3830b04d2 0x23943e881f90476 0xa8c16b8c2f1706 0x17bc32887b515e2)) (q (w 0x184406d882d0f02 0x270431a86730c72 0x151c0ce8206814f 0x1a0429686c50da6) (w 0x213c4cc83bb04ea 0x2c8c2238443014e 0x21c26a88b10882 0x18d448288ed0d62))))) (q (q (q (q (w 0x204441689c10c6e 0x169c3ff80db103e 0x9c0498087899a 0x1d6400287a10016) (w 0x9ac0ee40a7801a 0x1ac42d784d51526 0x18e431a838d10d6 0x27044d7888311ca)) (q (w 0x1bf405140ab81b6 0x2c40f80a71922 0x143d080271022 0x28e00687590ffe) (w 0x1e8441684bf0155 0xab405540af909a 0x324405780a30e4a 0x20b43ff80a7109a))) (q (q (w 0x343ac80271022 0x143d0800b103e 0x9ac1ca81dc800b 0x16bc2d984d51526) (w 0x18e431a886b0d62 0x28e0a588831352 0x2053c4cd0c05 0x13343044001899a)) (q (w 0x40e266860c81bb 0x1a0208cc4cd06d5 0x133432b412b899a 0x50e26686888283) (w 0x18020acc4cd0bf9 0x1334492416b899a 0x126266804882db 0x162a0b7c4cd1375)))) (q (q (q (w 0x13345c84177899a 0x10626680408313 0x24e206ac4cd01a9 0x133408b418f899a) (w 0x27e266809e822f 0x24ea0cec4cd0849 0x133467d41b5899a 0x2ee26680ba8397)) (q (w 0x1caa0e7c4cd0cfd 0x133424a41dd899a 0x7ee266876e83cb 0x17b2102c4cd095d) (w 0x1e62f7808b00f2 0x19443d482110bd9 0x2ac4217842b0b2e 0x1eac2bc85ef09a2))) (q (q (w 0x83466a408b80f2 0xf3c3f480090fa2 0x19ec04581a10546 0x1eac24184d50d7a) (w 0x17bc2bc80790bca 0x1e623187e9109e 0xe7400f815904e1 0x1cec21e8113021e)) (q (w 0x1bf406d89c113c6 0x19ec2448781105a 0x1ac434d86bd0562 0x1ffc54986b311da) (w 0x68645286968117 0xc47c812d0825 0x22c3ac800d0342 0x118c3f489b70fa2)))))) (q (q (q (q (q (w 0xe03c806b0f42 0x1f440d0c3210691 0x2704045873b020a 0x133c07489150dfa) (w 0xac423187ff0006 0x1e8403c8a930d7a 0x269a001c6b700d6 0x15fc35e84f90cca)) (q (w 0x1e603d869680d7 0x21fa045c1470c89 0xe6c39842078bea 0x83626383fc8417) (w 0x313a0a8c1510fe9 0x1fec11c42118bde 0xd540c34227800e 0x4941f0800f0712))) (q (q (w 0x1ec06585ed025e 0x24c2065c4cb076a 0x1ec1f080cb02aa 0x17b426e84cb076a) (w 0x132c1da807b07c2 0x36c66f89c08197 0x245406d8a74824b 0x1ec06580f2825f)) (q (w 0x502007c3b5001e 0xa2c2c1824502b2 0xafc4e38a8e8283 0x19220aac5b10b1e) (w 0x205449781090806 0xaac4f742458e82 0x98606488a084af 0x2e3a134cbbb0689)))) (q (q (q (w 0x1ee4121827191ca 0x19406a427591de 0x10ec54c84d481ab 0x19cc33c869b0d72) (w 0x25c00b811684f3 0x67204bc04501f6 0x13641cb8017090e 0x1ae407d80f909aa)) (q (w 0x26a402286630c52 0x45e0668a690516 0x136400b81130409 0x3ec0a5889509aa) (w 0x33431486150d72 0x121c2b389a0802f 0x56408c82490226 0x2f430f86210caa))) (q (q (w 0xe6400c8099084e 0x26613580fb01f2 0x121c1ca8141013d 0x135426c8113003a) (w 0x18d435e814b112a 0x9ac04c86250c56 0x198c33785b3051a 0x33408b80170dbe)) (q (w 0x218c2df409988a6 0x16fa04fc6250c6a 0x2202066c759022a 0x8040e98487090a) (w 0x19cc358834709aa 0x243c1cb863504e6 0x3e406688830296 0x114c3ac809f01f6))))) (q (q (q (q (w 0x1fa204fc0070fa2 0x1aec0cb80cd8aa2 0x56657386ba8283 0x65e46584b11191) (w 0x1b641a789f30b65 0x10f4351869b0cca 0x34c274851b06fe 0x83c17e419d855a)) (q (w 0x7b455441d38412 0x254444d8bce83db 0x99416481bc8403 0x1e9a0dec5eb0b42) (w 0x13e2102c7c5022a 0x13e2124c25304aa 0x1692129c28104ee 0xdf2132c19b0332))) (q (q (w 0x77e10f822103be 0xae2135c38907c1 0x6941324273839a 0x9de0208c3884cb) (w 0x36c40789851871 0x1d5c003879f0ffa 0x156c4fb427d82ce 0x36c2b880950c6e)) (q (w 0x9fc51e87b684ff 0x15fc39088431092 0x11c453585650f6a 0x211c16b85f70b86) (w 0x1e7c13e84410892 0x1ff40b38757000e 0x30e213ec6b7101e 0x2461886490212)))) (q (q (q (w 0x1d5c003879f01b6 0x203c13e840302ce 0x122c61c42818ffa 0x100c14087b70d4e) (w 0x1ff406d880f04fa 0x59c3ab80070f3e 0x1534265832e84fb 0x17a415c8a2b0892)) (q (w 0xc0413681fd039a 0x18444a882ef051e 0x18dc31c82a30cd6 0x20a43be89c111ca) (w 0x1ff406d80f5067e 0x1edc12181670eae 0x9f42f980070f3e 0x7340838c38839b))) (q (q (w 0x7363db81670eae 0xa3c5ff830f04e5 0x18443588951047e 0x18dc31c86350cd6) (w 0x1ce4083899519d6 0x1df40e684830962 0x36c07a833f1052 0x9f40b387570ffa)) (q (w 0x1c3cf87b70486 0xe3400f82c481eb 0x36c53c88c309b2 0x1a844728ac1008a) (w 0x90c42e86630d72 0xdfc1f38b28839b 0x2374358843d09b2 0x7f603186390c6a))))))))) (q (q (q (q (q (q (q (q (w 0x1df40b382770ead 0x1e7c3db82431052 0x3d607a8849000e 0x72c21e838d09b1) (w 0xa3a11fc4990312 0x18d446689e3003a 0x76c421426d81b6 0x76e07a80091092)) (q (w 0x17dc139c9dd04f9 0x30e20edc1db108e 0x21240ed8277893a 0x9ca07ac0f50012) (w 0x76e13b88490be6 0x112442385f713b9 0x9de13e87fd04e7 0x10ec08283ff0661))) (q (q (w 0x1ac4158869b1382 0x36c13b84d50d7a 0x1d5c003879f0ffa 0x9de0ed827d02ce) (w 0x130a140c4cb04f9 0xa044b3890102e6 0xffc082827709a2 0x434a84070832)) (q (w 0x278c00f877d008a 0x270405080f5087a 0x9f423186bd0562 0x1354358869b0876) (w 0x1c3cf80db03b6 0x9cc3fe81670eae 0x211a000c7fd04fa 0x43918453136e)))) (q (q (q (w 0x13540358378803f 0x1274349873880d7 0x1aec207806b0906 0x17cc0ce88490752) (w 0x211c156800f003e 0x1c8c3fe80d3136e 0x17b4003879f0002 0x23da00fc4cb1076)) (q (w 0x133c4b889e100ae 0x4140d040a18a82 0x225c4e087b70e72 0x78c05087570e2e) (w 0xac434d808906fe 0x2a4c01e86bd0d62 0x1c8c003879f0b92 0x211c00f880f0002))) (q (q (w 0x331201ec7fd1256 0x45439c888307de 0x34c00f880f0dfa 0x1c3cf80010e46) (w 0x22442b87568113 0xf442480090f6e 0xf63fe88471086 0x75c0fd84ff0c95)) (q (w 0x2ffc2d983970032 0x1ac436c80fb069e 0x1a8c34d862b0cca 0xab4069805d0742) (w 0x2d8c08a80aa8033 0x1bf400b80990cc6 0x641bf80a10eae 0x20a43be803d055a))))) (q (q (q (q (w 0x1ff4069801f101e 0x1c3cf80010e46 0x600084d11616 0x15fc33d84b50bcd) (w 0x5e26c88730d7a 0x43e785611085 0x7e121828e8033 0x1f1440a8203100d)) (q (w 0x33c122403d8e6a 0x2263af8729100a 0xc04194831f174d 0x133c3a881ef0fb6) (w 0x24d434785c28143 0x131c45540ab8bd6 0x67652e881281f7 0x1f0c15a85610ffd))) (q (q (w 0x68640187f5000e 0x271411d857f0ad9 0x120c451873f1152 0x1a7c6508865020a) (w 0x33c15889870d9a 0xe143ae86a30d3a 0x17ac4118813099e 0x224a0ebc0fb0342)) (q (w 0x6d20edc5eb0806 0x78e33d82b10c56 0x1584101c1db1021 0x9ce3438245856a) (w 0x9de15a8b4f109d 0x9dc3d688cf1029 0x9f607d82b50ac2 0x9ce07d82730d0e)))) (q (q (q (w 0xa063a485dd0eb1 0x75c13980cf000e 0x9ce26780fb0342 0x68434380fb0489) (w 0x261a122c1d701f6 0xac4315809d012e 0x20544b780f70dc2 0x158413b87730e9e)) (q (w 0x1f5204ec0fb056a 0x91404e87c5180a 0x75c07d81a1000e 0xa0207bc27305ca) (w 0x68400380f7019e 0x1a8a07bc4cf01f6 0xad421d811303c6 0x1f1c20180cf08b2))) (q (q (w 0x205c40384cf0ea2 0x1c0eb80f70eee 0x3de26580fb0342 0x2411d8713022d) (w 0x218c08287bd1152 0xac439f88a31382 0x34c35186fd0d3e 0x1e8c26783850eba)) (q (w 0x3ec40988330f0e 0x2e3a08bc0f7171e 0x2720d0c5610406 0x9bc0d0827d05ca) (w 0x2763238b8f01f6 0x454244886f0f1d 0x1d143cb84590d3e 0x191c5c782ad0e26)))))) (q (q (q (q (q (w 0xfc3b280988343 0x136c233811509da 0x100c34f8ca108b2 0x112c1df81cc807f) (w 0x2d8c33186b9113e 0x1dcc40487970f5a 0x27a452e403f807e 0xfc3a2874f0e8e)) (q (w 0x1f246508098807f 0x1d243e287690f22 0x1e2c41b8098839b 0x32845a787a503af) (w 0x270404b89e283c7 0x21c4158862b093a 0x20544b785810dc2 0x25e0f187730f2e))) (q (q (w 0x1d143a7893f0bfd 0xb940e68009012e 0x191c04e81a1007e 0x45c07b8b8f01f6) (w 0x6d429d403f899e 0x1ebc33986250562 0x45408982290d46 0x191c15681510a8a)) (q (w 0x1e6420184590bfe 0x201c26787511046 0x3ec01f8777102e 0xfe26580f7171e) (w 0x2a4a04bc32d0fe5 0x2dfc07c409d8e0a 0x188417580bd060a 0x195408c8143048e)))) (q (q (q (w 0x7ec2008405077e 0xe3421d8a8109aa 0x189c46e86730d62 0x18d44cb88830cd6) (w 0x219408a86370c72 0x1e1c41982890f7a 0x33c4c280070fa6 0x1ba205ec75d1026)) (q (w 0x2f4c073830109a6 0x25c66887f310aa 0x1cfc05e86af00a2 0x200c3ae80cf130a) (w 0x25e26788130fde 0x2e3c3ac80cf013d 0x25c34382b50ac2 0x158440880fb007e))) (q (q (w 0x3ec04b8687056a 0x2e2426584cf007e 0x1d1c09d8098812f 0x1e3c3b287b11112) (w 0x1d6447780ae8133 0x1ac41ff8652813f 0x148205ec4d500d6 0x5dc361855f09fa)) (q (w 0x2a4c20084870256 0x1ac41c6843b09aa 0x265c441886b11ba 0x218c08a86390c6a) (w 0x1e6c3cb878f0e8a 0x13c2073c2ad056e 0x45431c80a310d6 0x26448a80a390c6))))) (q (q (q (q (w 0x2b945c780e714ea 0xfc07d864706ae 0x29d204cc4cf012e 0x2bc48a40e7812e) (w 0xcfc2f5836908ca 0x3de5c784830ac2 0x3dc07cc1d70ebd 0x2f417284890916)) (q (w 0xd5c0738ae5171e 0x26401f80fb0c8e 0x39e267809704de 0x2fe400484cf01f1) (w 0xab405e84890916 0x3ec53a80d306ae 0xb9404b8b8f007e 0x2e2457280e70132))) (q (q (w 0x10841948348807f 0x131c265803e812f 0x237412b843a807f 0x302204cc86b0c22) (w 0x18c10e403f807e 0xac41a3814f0446 0x2f62f588990cf6 0x2f435e84d51711)) (q (w 0x84c24183a50546 0xfc07d85eb0af2 0x3ac1048b54817b 0x2aa463d8b5b015a) (w 0x39e2f58154815b 0xfc2bc832b0421 0x4407586ea81ef 0x30143df40f98736)))) (q (q (q (w 0x31e45ad41178f5a 0x2c743c1411983da 0x17ac2cd8a67074a 0x31f2095c03f057e) (w 0x45c08c83d302fa 0x3ec07c82bf0256 0x51c0378b8f019e 0xb243f040f9807e)) (q (w 0x201c62f87ae8257 0x33c07d80f9166a 0x131c01f812b171e 0x4ae0a380ac81f3) (w 0x4ee1e9897f0bad 0x2e3c06780fb0256 0x158c408412b81f2 0x297459a84d91242))) (q (q (w 0x77c35186bd00c6 0x6ac07d81c10792 0x33c0a1c6870546 0x3ec095813b171e) (w 0x131c07c8b8f019e 0x96c2db84f881f3 0x26b40d1851707fe 0x77c031807b07b6)) (q (w 0x3ec05681c1123e 0x2e3c01f806f028e 0xfc07480e706e2 0x120c1098c7c8257) (w 0xfc07d8a9309aa 0xf4c067886310ea 0x39c1b885d7110a 0x33c095803f01d2))))))) (q (q (q (q (q (q (w 0x3e607c84c7171e 0xaa44c381130369 0x1ec433d82b10c56 0x1a8c3c787a70eca) (w 0x4ae0678a5d12fe 0x18a430a86730369 0x26a433188cd0222 0x1eb4154824316c6)) (q (w 0x1dcc40487c50f2e 0x152a095c0cf0256 0x8ec28482ef03ce 0x92425b84f90b82) (w 0x237421d83ff04a6 0x218c31b86390cd6 0x3ec2f58ccb022a 0x95412f8b8f019e))) (q (q (w 0x3e40958ae5007e 0x29d209dc0fb171e 0xffc27c823b176a 0x3ec30888dd0876) (w 0x175a0a8c03f04aa 0x5565c780cf10c6 0x196c17381c70369 0x1dcc40487970f5a)) (q (w 0x33c0a78987008a 0x54433b863902aa 0x4ac067813b0c3a 0x11607d8b8f01f2) (w 0x207405e8a931091 0x101404385510f9e 0x18d446e86b10876 0x29d443181150c72)))) (q (q (q (w 0x2e3c01f80fb15ca 0xfc07483711996 0x3e40958045019e 0x11626380fb171e) (w 0xfc03782bf0231 0x440758230817b 0xfc03780bd037a 0x3ae12580ea817b)) (q (w 0x33c0a381430159 0x1adc0a380bd171e 0x2da056c4c7008a 0x104422f843304a2) (w 0x2a14055871f0282 0x297457240bd807e 0x4144c3863911ba 0x3ec2748a19017a))) (q (q (w 0x3b43ca8b8f007e 0x51c022815b015a 0x6c40318a60819f 0x33c2748a951016) (w 0x1adc5c7803f01f6 0x18c50b814e819f 0xca44a5892f0112 0x7bc0ea87db0602)) (q (w 0x6ac3ca8147007e 0x6ac0d380a105b6 0x131c0568045019e 0x239c07583708113) (w 0x3a412c80e700de 0x31c42e040a1807e 0x41405589350852 0x10ec35182b1130e))))) (q (q (q (q (w 0x17ac12a87a907fe 0x1e545c7803f01f6 0x15dc10782f8815b 0x33e0f78cdd0436) (w 0x414180863117f1 0x17042b98ad105f2 0x17ac1b380cf0a12 0x2ec428c40cf83de)) (q (w 0x23844c3837f0c72 0xd2417c81050476 0xc2ae88c481cf 0xca45d38bf9125e) (w 0x78406780e70602 0x3dc53a8ae518d6 0x2b41b882db03de 0x3ec0508b8f0f2a))) (q (q (w 0xfc04480e9008a 0x1afc35740a1828e 0x33e35f8718815b 0x41417c82a919e5) (w 0x74c107861d14ea 0x33c1b881ef0056 0x3a402280ad171e 0x131c050803f0112)) (q (w 0x133c48a40458996 0x219c3dc4045808a 0xac44bf82d50f5e 0x297434d86b10d46) (w 0x191c07d8915171e 0x2265728009000e 0x2f2050c1170f5d 0x6cc2918519070e)))) (q (q (q (w 0x295c14785c109c2 0xc7417d823b045e 0xfc2f582cf14ea 0x2974351866501da) (w 0x1c5c7864701f6 0x2f410582c0817b 0x25fc4c381050142 0xac401f80890f12)) (q (w 0x191c07d8a5d0d46 0x2f60228007171e 0x33e3a884c10d3d 0x18c050810515b5) (w 0x29844bf8987017a 0x297435182b1019e 0x1c3238b8f01f6 0x22657280450112))) (q (q (w 0x2e240008551010d 0x237421d840514ea 0x332c08a88630c72 0x191c5c7803f01f6) (w 0x154400140bd800e 0xfc07d8b890002 0xc05e89148007 0x133c5728089008a)) (q (w 0x302426386b70996 0xfe0b8872c8007 0x2ac022cadb0361 0x11e1a080468113) (w 0x9b40b740bd96c6 0x89451182690ce6 0x4f2067c3090486 0x70427486ad16b2)))))) (q (q (q (q (q (w 0x36c0ed80a081cf 0x1ef43d384790f1e 0x2865c787ad1926 0x3ae5c7844906ad) (w 0x3b646e80990339 0x120c38f81f71509 0x1ad40a584d5020a 0x3de19385eb0c72)) (q (w 0x3b646e80ed1165 0x24bc54285750281 0x1c7c35a84d501ee 0x3de31c814b020a) (w 0x11246304045808a 0x2b6c1cd40f99922 0x52c5cb81050376 0x26b431c80f700c6))) (q (q (w 0x4bc20180f901da 0x27340508ae514ea 0x133c0738b8f09d2 0x1fac63940a18996) (w 0xb9407bc4e901cf 0x20cc0fd864881f7 0x111c06d8403022a 0x2e3c47484ad0892)) (q (w 0x15c43338638822f 0x204208cc2430806 0x25fc572412b874e 0x2e3c07d80f9025e) (w 0x2e2426584cf0142 0x2b940e28cca8143 0x2e4c0648b8f1612 0xb2c0e08aa9035e)))) (q (q (q (w 0x3ee26580030bd6 0x199430b80bd1445 0x30c432440bd8cf6 0xc0558c0d020a) (w 0xca442d86488277 0x7bc0ea87db1862 0x2e3c201813b0e42 0x40428e86488277)) (q (w 0xca40c34141820a 0x1a5c617807516da 0x50438f80ab0112 0x133c665813b0aa2) (w 0x13a454a89cd0996 0x2e3c2018a7501b6 0x332a044c0a101f6 0xac40a58105008a))) (q (q (w 0x26b435188dd00c6 0x100c044844114ba 0x13a454a89cd0996 0x3ec5c78a7501b6) (w 0x2e242658ae50142 0x4bc08c8ae4808b 0x13a45c784cf14ea 0x28407d80450113)) (q (w 0x15843ac40458996 0x133c02289148143 0x7e06d801e808b 0x28207dc0270d2d) (w 0x2863a4875d0766 0x1eda08cc0db12fd 0x4ee407879f0ae2 0x305a022c0450d6d))))) (q (q (q (q (w 0x131c022414182d6 0x50e0b98002808b 0x11400380891995 0x3ac37e8a748113) (w 0x1140038b8f17d2 0x52e0038a7681d7 0x1a7c08284410155 0x3ac0a580db0c92)) (q (w 0xc07a8b8f0806 0x244978ae5008a 0x7bc40640ab808a 0x1c2f58a3d063e) (w 0x2ac14b40eb808a 0x1140018173028e 0x6ec119813c8157 0x13a404480eb0156))) (q (q (w 0x60426580451712 0x245435b80450006 0x1140b380028113 0x74414c40458112) (w 0x11400181c1057a 0x1bf422085648113 0x1e3c444872f0f7a 0xc2f587af0f5a)) (q (w 0x107a055cb8f008a 0x122c30781cf00c6 0x1d8439688e9060e 0x28a075c08b0f36) (w 0x36c5e8873f0892 0x64441980ba8147 0xec15583451162 0x1154183848b0dfa)))) (q (q (q (w 0x18d431786730146 0x3ac06d89c10c6e 0x28e0458b8f008a 0x1cd440982ab08a9) (w 0x115439b40eb8f2e 0x3ac05187990c76 0x61407240a3971e 0x19cc11183450602)) (q (w 0x2704284863515da 0x95453a84f50b82 0x2ac05182d10aca 0xc2f581ab0112) (w 0x1140458bf9171e 0xfa4419835a8157 0x111c648804b0a6e 0x263445884490886))) (q (q (w 0x24dc064898508f6 0x2e3c5f483070916 0x12e665808b17f2 0x24dc33980c91719) (w 0x3d639b830715e6 0x332c07a804b15c9 0x2fe404581c1123e 0xdf412d854a8097)) (q (w 0xb2c0748b5b18f6 0xc0e0891f0096 0x1ef2025c0ab008a 0x2fe4051878f1112) (w 0x158c44040a38096 0x22c422184470786 0x18bc24586fd027e 0xd145c489c10c6e)))))))) (q (q (q (q (w 0x115418382a5054e 0x270431a867317d2 0x332c53a8ae5025e 0x28c074837103f2) (w 0x2fe45c780ab0096 0x1702025c08b008a 0x159412a845d0a52 0x12c35b40a385a2)) (q (w 0x2ae0ef8aa88097 0x108c03d80c10345 0x22402283710d22 0x30600181c1123e) (w 0xc0407c8a6d1049 0xdfc08a88e114f6 0x2b940f3860b0ae6 0x152c1118c6d0ea6))) (q (q (w 0x32406f8b5b18f6 0x332c06089fb058e 0x1a1c5c780450bd6 0x30600181c1123e) (w 0x2aa41b880390845 0xb2c03780e916b6 0x704044891f0182 0xe635b8003008a)) (q (w 0x1ae03582910d61 0x1ef464983a7013d 0x2e3c3d7878f0f4e 0x1f3a04fc0450072) (w 0x2bc2a88847074e 0x1145c78a7501f2 0xe404f8b89022a 0xe3401182c4813f)))) (q (q (q (w 0x10f4461828d09b2 0x126408888cd0d72 0x243c33986790b96 0xaac18484f313fa) (w 0x3d609588128183 0x27c3e288070f2e 0x1b3a04fc039171e 0x17042848aed02e2)) (q (w 0x159412a82d109ea 0xc02285eb0356 0x3bc06882a0827b 0x11400182130672) (w 0x5b413f87d081a3 0x110c1dd8309061a 0x2a4c4cc86d50726 0x1ac40f08489012a))) (q (w 0x15c431b8635120a 0x169c0228a7501b6 0x2e245728095822a 0x2e3c09e837101a2) (w 0x27c66580e904be 0x12e022804b0072 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12952879201),(1,1826968),(2,80821755969562),(3,1581239),(4,16980123835),(5,15100698736),(6,10671513712),(7,1794187),(8,98967590600851),(9,1013390737981440055),(10,657604719695413264),(11,42540427859477222676214459123385172023),(12,544993835538382904),(15,93695994163116321102151711),(16,103375185313602399407587400),(18,136904701649097),(19,14698045552),(20,1728663),(21,1035927981665894568),(23,76171477175660780352585842),(27,819738702582046743),(28,8265145767598033920031),(29,2398342469450127876118),(30,623989487689375270816709279792),(31,819739254552182812),(32,309515236545769524621889232925),(33,8458027275819726496210583738859537),(34,1826931),(35,6368961373795884011951493940174897),(36,2332739578539458082276755523690530),(37,571996006223973853396005535775),(40,12550856839),(41,116561924391106),(42,34759015656392787545497622),(44,123709286916290),(45,1157564208897736810),(46,12618117929805699014681),(47,1121496922798055538),(48,1040434329803808883),(53,480498808978236240255315277816162028871702),(55,1499271),(56,127004935708817),(57,11806208973589176360985),(59,102816418095243),(60,80273946493040),(63,995415927595483293),(66,36573216069578322816000014),(67,5050874654337529317005513092972562),(68,127008559784117),(69,981886983817388059),(72,83567246254135),(74,41875732739395451938078332097546117151),(75,8375664074963968802930),(76,1042382087327481035551121268758),(77,7159938205905548295122350609023005),(78,37782510941183410327478328),(79,614085967559676782742575759391),(80,74960485185573313409908766),(81,77380439969812405910970482),(82,1040432129908039794),(83,1787947744971800582),(84,539798076791228337436114542617),(85,8523220019752809447566),(86,1035947773613498482),(87,337592013149150625783680413238704514261018),(88,86745039725303814443991066),(92,126034796857414182844719159),(93,386577386038335467288713041540026365878298),(94,8782592878151523112697800610471958),(95,614076294640009412371676389402),(96,1393961288191071239509044737825249472721182742),(97,73752592536779443454320793),(99,2810208353144800862092891707445418180278493275),(101,14698111115),(102,1597547),(103,4560672553392917500983468777805583707694972959),(106,117570065252510226595323919),(108,37783211944481458322112560),(110,1823976541990764550),(112,633893310382795284248614420637),(114,1135012671697158205),(115,9150625516331157872755),(116,1121518917392867442),(117,5030577378574623272927198748041247),(118,8539508527290380033782078744485910),(120,98968060395688),(121,986399382088925326),(122,74961444033421793913479223),(123,1117019713664639091),(124,1117015859400482903),(125,120405785362544),(126,1013431426891784386),(128,842259452384034928),(129,1841990940500246534),(139,64472588387813156222251951906456297503),(140,34759975017706603835482143),(141,999886538987978891),(144,114855701297610190408613948),(146,3210102802481504575514),(149,65890921717961775450169399),(151,100066162040855),(152,1035950522392551538),(154,122058341539954),(155,549711876443371380334518304906),(157,86446239720631716719288351),(160,30830265051093924579459078),(161,14966857885),(164,9445872503453709435088),(169,37783174906860529969782809),(171,122059549622414),(172,9799024774),(173,15503253619),(178,869298644482130088),(183,15089702383366206349318),(196,15053106169082507141192),(199,247605841542286926641138581510),(201,4611951758295274070038),(202,873790146729820294),(203,9335052420823920361630),(204,873796743799586950),(205,124804368777350),(207,14905419600110310195234),(209,873793445264703622),(210,873797843311214726),(214,119860392173706),(215,102816686727334),(216,98967590600846),(220,11812544647),(223,37782289463144991978414102),(229,15052993577442018517068),(231,5821299173575732107058574642094106),(232,100617462112370),(233,102816216883354),(234,9334894774494520754291),(236,623987673341388136545421893662),(238,117578587760863920896786449),(239,101716906524814),(240,2064508),(242,7869884441453394024628792597020689),(246,127005875413142),(249,842272097640358027),(254,86748507668151476273987599),(255,1040432681274564761),(256,36574249087246450819522586),(258,8043645209524696244251),(259,1121520014421336178),(262,9445746396616225095874),(266,1067465274423689331),(267,1441257441995489335),(275,6863013051470084964467),(278,277328793864097631546246447120),(283,4503175309269431344300791807721610),(287,8276094731445308154166524626264086),(294,104576695600647841765367834),(295,102816485367922),(298,136905640812658),(300,102816619585650),(301,100617327632498),(302,9482743470851661914226),(304,5571209477224633982990),(305,950359589014364275),(306,76171477094560799264915570),(307,56524034345510701504708722),(308,34759015660898587941142554),(309,8191309242911738175630),(310,15237402448291596328967),(311,1116992773347090489),(312,252231819058208794),(314,65893319875768243531997215),(316,794824608684570260364052848662),(317,8265123215508995563547),(329,127005875388473),(330,1098965730588778610),(333,999918977332633742),(335,1139534415481421978),(344,3547423),(349,98967590625448),(358,9335038905077571535002),(361,15089887040847405711394),(367,124258908258418),(369,1121520016971997387),(392,128105185640590),(394,123617277192009961460531234),(395,1855551770315939888),(397,136352529449062),(401,139101174407282),(408,120960977617050),(411,15101288641),(413,9298023808194401697969),(420,846779545558401138),(423,11437526309087280939033),(425,1013431426891710658),(427,2031736),(428,1468229558448218118),(431,138555109695602),(433,1013431425616593053),(438,9298167881594726481969),(439,37783211917454912755327005),(440,981883686357368946),(441,851283145722757277),(442,842266599142613106),(443,999920627875446926),(445,94905288935630121780789279),(448,4125806661722910743014263376384913609589063714),(461,98967590600871),(467,4464621025927757307959),(468,141303889059975),(471,284758249185828961997027688479),(473,9150449851754554531870),(482,15975272216737939382303),(483,69823657423518441527189646),(484,15975628001108501454870),(485,8265141265648747413646),(489,15436824666),(507,8265123215508995792923),(508,126035128862779262621941786),(515,12470512453668838203410),(516,120410819158130),(518,117112149532786),(519,120410684416114),(520,119861331779699),(522,616567892599378012461369319538),(523,1139534414810202226),(525,9334926302439617380466),(536,1117027412326547608),(539,4464634540573453680695),(540,846816880043695580120248672326),(552,1040434330541932691),(554,26296534919090934823247901),(565,1032495794575179479080858001434),(566,9335174024063052259442),(567,1004408832393674925),(571,1017936123883069554),(572,9150449853955188408377),(573,2213875024314985824278),(593,123709756645491),(596,134155586650226),(601,4650222660586834785577435171100983146666237969),(604,9150580471538992431218),(607,1116998272918880313),(610,1843393),(626,470969905621178990970151087914569603039238),(627,124806382076039),(628,1859699),(631,37783101318056363772248104),(633,11806479223652350386231),(636,134154512908402),(654,981870488190722141),(661,136355079848104),(664,940939013525403961419945697309),(668,604180632749720056539406106738),(676,7158165463545855164550),(677,873796745410429074),(679,4612172457769041354800),(686,4612194978517769224241),(688,4464621025927824416824),(690,9445854480805909438578),(696,10551947485560669921311),(697,134705409581170),(699,7158178972145177116786),(701,136905641074802),(702,842273746773524594),(708,6863017558367844589683),(710,554652149554246349471216975898),(712,9482765980053101494378),(713,77380587624860028939960435),(721,2398328957551734112270),(722,9298276030114096889970),(726,9150566931048664883227),(730,542281212896909316540830253170),(746,864776897878794299),(751,12802558334100885135386),(752,127008760782983),(770,14315123789751604543522),(775,351604291002770914896758923290),(777,1585329197751664657),(778,3514655),(780,11843201539279130345503),(790,11812520071),(792,2398346975798534291481),(793,3547421),(794,3383583),(797,9150593972441799458873),(799,56220806500687744691011666),(800,1139533313822072946),(801,127005002817671),(807,16980582622),(816,2066283061724846407694),(820,3383611),(821,3416379),(824,711649014735487006),(829,3547457),(830,3318099),(833,869297544567668850),(834,869297544567799922),(835,1499200),(840,12483747975),(841,8191345281052122964082),(843,80273610948720),(845,3383639),(847,34760196396652087829258262),(848,3514711),(852,9482747978299580276902),(854,127558852821175),(855,1017933375104016498),(859,230),(860,3514721),(861,80273610948714),(863,1884387),(868,126456388042891),(869,11843372707403870732348),(871,105565264421008),(875,136354945843335),(878,1098981675721973874),(881,1117019716349010086),(888,4612208495362153349176),(893,9150449851753615007760),(894,29319808829440772280672285),(904,9482761497345134944413),(905,1116998272919207993),(906,864770300876505137),(908,1121520564580032626),(909,83566574952471),(915,7158183480143924740210),(937,127006882013353),(938,8523418181985845526698),(941,127005942538291),(949,864790096045736000),(950,842274297670320242),(952,77380587624833637976211571),(954,981864992377716826),(956,1008886590141939808),(969,1098979476430282866),(980,1121511768487010418),(985,4612208486566060294173),(989,1017933374499733618),(997,1032495794575179479632694444058),(998,1288079525166702606),(1003,8191345281054136230002),(1005,6936818044912748806259),(1014,124255217016946),(1016,7158183480144126066802),(1020,842273747041992818),(1040,616552779366268206736076750962),(1048,864793393506418749),(1050,124806650757288),(1052,6899902032168378056819),(1061,8523377644635154538519),(1064,5030592236878516348427212140724304),(1068,2629919),(1072,1117015863091658841),(1073,1288079525166702614),(1077,3449209),(1078,127000640020519),(1083,2398346977998698528794),(1084,3579064711049407315982),(1085,2892091),(1090,15436873824),(1093,127558852591799),(1096,1013431975237787790),(1104,2398346971950243561486),(1108,1139513522008596634),(1114,4612208486566060326960),(1115,3383643),(1116,3579082731499056414794),(1118,2580767),(1119,3579082725450198777904),(1120,1134987379708313724),(1121,12617969311018801094687),(1122,3579082729848245289008),(1126,3383607),(1128,37783174906860530037088278),(1129,2398324453952576495638),(1130,1288112512663248927),(1132,2066283055127776673814),(1134,3449175),(1135,3357676757270472679438),(1136,3247018808625449877526),(1138,3209985700644520189978),(1139,127005875388566),(1140,1117015865104736310),(1142,3416445),(1143,981886980864598043),(1149,87421510402190),(1150,10671571094),(1152,16980361409),(1154,3416411),(1159,2398346976348290105366),(1161,10604126238),(1162,1294366),(1163,127005875323022),(1167,15503745190),(1172,12550799499),(1173,103),(1175,1135030266030686301),(1176,123159598211216),(1177,1040453573673074823),(1178,102816753819802),(1179,69822218266651494795665434),(1184,102265722617994),(1185,74961924229789240857280646),(1186,873796744135131270),(1189,12684992654),(1190,11409891470),(1191,102265722724494),(1192,11585073225236054728730),(1205,134702725243050),(1206,13872496542762007986201),(1209,2040033),(1215,34759975017706603835285526),(1222,3394610777814538117142),(1226,1288061931101593622),(1230,9482639867718797721756),(1231,122059750596747),(1236,2066283061724846440470),(1238,3247018815222519611406),(1243,16711925953),(1247,1585329197751697425),(1248,1288077325875011610),(1254,15503999111),(1263,9445854496201219965081),(1264,100065759912075),(1265,1288077325875011598),(1266,869297544366366874),(1276,111838699131638170830815282),(1278,36573585126071831024336951),(1279,1819510327235371014),(1280,127008761258150),(1285,103366643654795),(1288,17181663391),(1291,710652846410155876390106005564),(1292,136904701657289),(1295,1441220604597854264),(1297,1441220604597854256),(1301,139101174431917),(1304,12765583798204147130397),(1306,999918977332396170),(1310,1153027620029792429),(1311,122059750727819),(1314,8265006132918498869404),(1315,1585333595798167632),(1317,127008492830855),(1320,15571148935),(1324,9445854489054595588249),(1330,2072801),(1336,1013430877135978650),(1338,1490998),(1346,102816485294234),(1347,3579078226249758760989),(1351,119861331779730),(1354,136904701657257),(1360,127008761004201),(1361,103366643761299),(1364,127005942538390),(1365,873778601589293190),(1367,127008157278374),(1371,8523404683283000508560),(1378,846853145309220564801958363154),(1380,873801694353686698),(1389,102815948292238),(1390,1135026963334570077),(1392,1153060609203863724),(1394,1785946),(1399,12483764393),(1401,11806956645352944967740),(1404,15101149329),(1406,136355079921832),(1410,136354475475033),(1413,123155503726681),(1418,1022416083272171687),(1419,7158183480143924879494),(1420,76170591776981236353024093),(1421,29319845686888028321480733),(1425,123155503775833),(1435,1013430877135913114),(1437,1950106471098474510),(1446,85222285762590),(1447,309521584070549423609117614102),(1451,3210102802481504575502),(1453,127005942538418),(1455,127006546411689),(1457,11437499272096421175318),(1460,1139513522210095258),(1462,103366643785875),(1467,102816485187731),(1473,11437373169657520111647),(1474,1441187618913443865),(1476,1835104),(1479,86),(1483,1117019716348854414),(1484,1117019716349083831),(1489,127006076387463),(1500,914332990414569614),(1502,213862125977699),(1511,1441218405574606903),(1514,6973711533059362496566),(1516,1292601819042373720),(1520,5276061572045281157142),(1524,1277980),(1525,76169411027718040785748122),(1532,1572928),(1533,15033311328),(1535,1585333595798208599),(1537,136904701427881),(1538,37783175050993312446734358),(1539,102815948218510),(1548,12618469225971206258775),(1552,1843409),(1554,981884780364947479),(1558,6973711525362110013470),(1560,1135026959979126877),(1566,1288061931101593614),(1579,1134992875521319005),(1584,16643981425),(1586,83571004751961),(1589,15503540359),(1590,1040455771018895529),(1593,1117019716348993704),(1597,127005942538416),(1608,136354475147353),(1609,1117015865373171770),(1613,106665581437101),(1614,86871620378763),(1615,309519165554827392302383767566),(1617,87420973432966),(1620,8120967257),(1625,11585253399457786454071),(1633,684613670927802423),(1637,1523770),(1640,1022419930287661190),(1641,873801143523885190),(1643,123705729302544),(1651,127008761233591),(1654,34759827313132582266462234)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577890 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3a400185eb0145 0x11423640a3808a 0x221404a83d281a3 0x12c051837101a2) (w 0xe404f80e91996 0xe648a8045171e 0x1bf2025c0450645 0x29d45728b8901f2)) (q (w 0x2e3c001817317d2 0x2b9204ac039000e 0x29d45f480f90dfa 0x25604a8914813f) (w 0x1140258a2b06e1 0x2e2437e8be88097 0x1594572844114ea 0x1c00180450bd6))) (q (q (w 0x27041808a168147 0x29d45c4846f03c2 0x22c49780a306e2 0x3a40258007171e) (w 0xe404a82d7008a 0x245401c81430006 0x12e16581fe8073 0x99a01cc4cf0071)) (q (w 0x77c3aa80df00f6 0x964028876d0afa 0xc0e080890d5e 0x27c48a4051808a) (w 0x22601c8051171e 0x2bf429581ad07bd 0xe1c04081c30a2e 0xc9418d8a0b0fe2)))) (q (q (q (w 0x25602284fb0352 0x7bc1948c6b0fe1 0x13ec022831b06e2 0x1d4c0dc4095812a) (w 0x4ac3cb409f870e 0x106c1ab80c70f8a 0x2540dd891f013e 0x1140288b8f0112)) (q (w 0x2912028c4cf0072 0x142418088c50446 0x2a3c2e0892f0dba 0x95416886410882) (w 0x17ac3d484770aca 0x1440228bf90072 0x1d460340958006 0xe404a8371030e))) (q (q (w 0x133c022805101d2 0x2ddc5478564812b 0x11400185eb0f52 0x28e2a886ba813f) (w 0x7bc0f98c6b0202 0xdc41948b6d0692 0x3a401c8095013e 0x4c2028c04500a2)) (q (w 0x1140564095808a 0x83c5b68138813f 0x27c364802b03a6 0x254022837103de) (w 0x14602886b68057 0x2e22015c02b0071 0x954044405180a2 0x14401c80450a72))))) (q (q (q (q (w 0x326c16b835e813f 0x11400185eb147a 0x3a404440ad8012 0x114056809f06e2) (w 0x50c5c4803900a2 0x1afc2d2408980a2 0x8cc1af81b90aee 0x1b24015809501d2)) (q (w 0x2400380450112 0x59c01c80510286 0x302001c00300a2 0x132c00140098892) (w 0x7b40554003898e 0xc1c100402b8382 0x215418489508073 0x24da022c7d30f46))) (q (q (w 0xc2f640518192 0xdec151875a8113 0x218c31b866b037e 0x14608a830900a2) (w 0xf7204ac1750e45 0xeac1f388dd1832 0x1f3446f88790c72 0x27e0018403022a)) (q (w 0x112412182ab0b19 0x15c45c740ab91d2 0x1e8c022866d0c2a 0xa6c48b4045822a) (w 0x1a44673819b00f6 0x216457940ad8006 0x18d446a802a8183 0xd1c2d1867300c6)))) (q (q (q (w 0x32a42b040c7822a 0x1e8425f827481a3 0x15843d740df81ee 0x3a664987bd08f2) (w 0xac43e680d510c5 0x90c30283810da2 0x354153827081ab 0x8ac13483050606)) (q (w 0x356121811509f6 0x4641d78bbd022d 0x90c4118b8f0806 0x3a42a884fb0f46) (w 0x1392077c0f701be 0x19406b8487116e 0x25fc02486b100ce 0x2e3c4748a47013e))) (q (q (w 0x18ec37d876107de 0x3a408a84fb0556 0x1961d38b8e8093 0x1e6204fc6f70e02) (w 0x2e3c05580db0c26 0x19e431a86b910c6 0x27c11583470ce6 0x3a408a81470092)) (q (w 0x100c543803e8093 0x9bc31d8b8f11d2 0x15843cc403f8556 0xfc5c780ab0232) (w 0x3a408a80ef0092 0x3dc0a380df0aa2 0x201c0328796807f 0x3dc01f88131022)))))) (q (q (q (q (q (w 0x20cc2a880d4807f 0x1263d187bd0f0e 0x5fc389871b1351 0x90c2e480490e16) (w 0x1ef43d18045022a 0x8c2268140808b 0x230c089810f087e 0x100c4e080db1706)) (q (w 0x18d4466869b171e 0x13ec11583470ce6 0x5e404540238eca 0xdfc5c78403024a) (w 0x1be41fd807507c6 0x1143c784790046 0xc07b803f01be 0x1261558a748047))) (q (q (w 0x33b453a4045808a 0x8c08a8045171e 0x8e01f80f701be 0x19cc4668c2516c5) (w 0x1e5c408822b068e 0x2e3c0bc80ea808b 0x1e5c15580450dfe 0xfc01187ad1026)) (q (w 0x16a405c402381ee 0x4642b888e50c6e 0x1a1c3c88243171e 0x1f4c3d382050f8a) (w 0x32401540238046 0x32441bf807b11c2 0x1a440568697171e 0x238201fc8ef000a)))) (q (q (q (w 0x1e4c06480ad06fe 0x3e42b082a31552 0x17b45c7881d00b6 0x3184001855103c2) (w 0xfc665811500a2 0x29940f0403f8046 0x2b9401f8ccb00a2 0x11616981ca807f)) (q (w 0x1963cc88e90ac1 0x207c5c78c91015d 0x332c08a803f0046 0x27e1d38bfa8117) (w 0x31845c7804900ca 0x1e2032c03f0116 0x2abc21840798102 0x12ec0a481750bce))) (q (q (w 0x213c0d985f1082e 0xc042ea830911b2 0x12fc5c780bf01b6 0xfc01187e90f42) (w 0x8e0328ccb022a 0x19cc0bc8715068d 0x11542a8863517d2 0x2e3c0248a750ae2)) (q (w 0x332c032802318c2 0x8e5fc8ae5007e 0x26201fc0031495 0x2ee448b404981b6) (w 0x7042c4854880cb 0x3744ff801e8117 0x19cc08888cd04da 0x7e121834504d2))))) (q (q (q (q (w 0x174c1e0853f0089 0x11637786bd09ae 0x3744ca801b1879 0x7a40f58635033e) (w 0x41c1a288770ce6 0x207422480188037 0x642a880fa8033 0x2e3c5d183570556)) (q (w 0x8c00780f714ea 0x101c4d6401997f2 0xb4c033867d0396 0x125c116818f033e) (w 0x7a40f5801b0936 0x90411e81cf054e 0xec4ca845508f6 0x6e06d8107060e))) (q (q (w 0xd7a01dc3591589 0x1e4a04cc003032e 0x15840cd805b0546 0x3ec2fd8b990aa2) (w 0x3c22486910112 0x640a38099171e 0x16e5c483570046 0x36c224806b17fd)) (q (w 0x16e02d8a7480d7 0xf9c004801703c1 0x1a5c03c83a91266 0xe9c3c0882d004e) (w 0x36c03584831996 0x2e3c224805b0556 0x8c00c8357001e 0x265fc8b890006)))) (q (q (q (w 0x30461e401794ca 0xf8c0318ccb17d2 0x3f41a980e50706 0x51c04c8009094e) (w 0xc00b802301ee 0x154438a82608033 0x41c07d8063126e 0x1a440e0806500ea)) (q (w 0x39409b8ccb17d2 0x5c011800f028e 0x99202dc0030032 0x6402d86930d22) (w 0x8c07b8099001e 0x2fe40018017028e 0xc03a83c68033 0x1ae00c8a7480b7))) (q (q (w 0x26625f82ab18c1 0x243c665810717d1 0x11341ac40ab81ca 0x5bc461843f0d1a) (w 0x29c40c6801d07fe 0x233434d81051706 0xc24339890f010a 0x332c1ab81e109e6)) (q (w 0x36c04c80ab094e 0x13ec00b806b171e 0x2fe400c80090046 0x2be200bc6b70013) (w 0xc32740198756 0x8e2a8877c803b 0x1024010838b00a5 0x11f434683b107fe))))))) (q (q (q (q (q (q (w 0xc082816f08fe 0x1ae2bd89de8043 0x211a056c00714e9 0xea407d40af9986) (w 0xc00785510bda 0x419b881c8173 0x21ac4b640bf8172 0x26b433086390ace)) (q (w 0x30615680db13c6 0x78407c8bd90ae1 0xb7a06ac4d115ca 0x35206bc029128a) (w 0x2fc5c780ad1202 0x2b65c48ccb0006 0x14c44c680190e0d 0x51c5f484b30926))) (q (q (w 0x23b4482866b15ca 0x15c40bd86370033 0x2b406d8ae503c2 0x2fc53a8901171e) (w 0x26dc6658003000e 0x440e40078006 0x1e00386b68003 0x186c0c489bf00d1)) (q (w 0x2402034c0a70206 0xc4c1fc40a78006 0xc4db40ad8d66 0x3565d18696817f) (w 0x78408580ad09a9 0x2b74572886117d2 0x2e40b381611202 0x1adc2a889151996)))) (q (q (q (w 0x26dc0018001000e 0xf8a003cb890006 0xc1f240ad8006 0x376001899e8173) (w 0x1a4a06fc00301c1 0xc49940e18006 0x3a60018b1881cb 0x1f5a075c0030795)) (q (w 0xc51f40ef8006 0x3ee0018a3481ef 0x4d207ec00306ed 0xc0ab41038006) (w 0x43e0018236820f 0xa6a089c003078d 0xc08d41158006 0x4660018890822f))) (q (q (w 0x9e208dc00304d5 0x17439140038006 0x66c4a1405d908e 0x4ae37085ae824b) (w 0x1a098c86d069d 0x32cc47e4007898a 0x234433980c90cd2 0x27209ac309143e)) (q (w 0x27659187250552 0x4de2b888bd06f5 0xa09cc6190685 0x36c0c94003820a) (w 0x1d4422480a0827b 0x278408b40a18eba 0x3d607a8806822f 0x2144183856304d1))))) (q (q (q (q (w 0x32a4648873f0b5a 0x2e3c07a8403000e 0x2a1c1d3873e827f 0x3d4201813f0c7e) (w 0xfdc01c40f5971e 0xe607a88230e6e 0x2c6c26b887b008d 0x1c0ec8750808f)) (q (w 0x4fe2018b5681eb 0x50639180730e71 0x45a0a1c00717f1 0x3c01c814782ba) (w 0x332c04f800d01aa 0x1c004891506ae 0xe614486b7171e 0x34c02a816317d1))) (q (q (w 0x2fa20a5cb8f0e46 0xdc06a8055022e 0x52c2a880130e4a 0x24545c7803902d2) (w 0x1adc14480070012 0x177a004cccb0286 0x2fa44188a310216 0x22009cccb000e)) (q (w 0x8fc1b64009803a 0x24c35186bd003e 0x207435d80bd019e 0xa9401185511052) (w 0x90c1848139054e 0x3c01380d4803f 0x154404a801e806f 0x2fa4572800f006e)))) (q (q (q (w 0x2e3c097813d026e 0xa2448a89cd02a6 0x78435b84fb09d2 0x2fe466582430012) (w 0x156c2a7401f800e 0x2fa424e855d008e 0x20a440e872302ba 0x4d415483090aa2)) (q (w 0x2b9420180128073 0x207c392803702ba 0x4d45c782a90072 0x2fe400481e1003e) (w 0x25cc35b8ccb000e 0x2fe400f81350132 0xa2400381e11996 0x34440e40098012))) (q (q (w 0x50c1ab85510556 0x20c428e89fc8027 0x328c0078b8f028e 0x1f4414480890752) (w 0x1d64006884d103e 0x1adc0098007002e 0x30a00fc01d0027 0x15ec25584570812)) (q (w 0x7c0f0403980b6 0x278c0338068808f 0xe431a86b90e0e 0x19cc33c810d0222) (w 0x1c50f890f0156 0x20a400f80230612 0x15445c780db0fca 0x4c0a186b7008e)))))) (q (q (q (q (q (w 0x10202ac0091996 0x10245f484f90476 0x1d408980390af6 0x18d40b789c08083) (w 0x153c33980670312 0x1c543838a231142 0x15415384ef0082 0xc2400384470886)) (q (w 0x36c3f288290046 0x1adc0238551171e 0x2466580130286 0x287c001890e80d3) (w 0x7f40ee40038612 0x1c5438388a103ca 0x1f9441483090082 0x1a415280548083))) (q (q (w 0x8c0038041088e 0x11c2a88b8f01b6 0x332c00981430d6e 0x157418b40418012) (w 0xa2409d8c310c6a 0xa02ac5510612 0x10458587230552 0x2e3c00f80db00aa)) (q (w 0x332c0a180470aa2 0x153c2ad8b1a8007 0x106184849d0aba 0x6cc0af871511a5) (w 0x51c391894101a6 0x20c0208be902ba 0x15445c780030eae 0x50c6658289000e)))) (q (q (q (w 0xec455b4003808e 0xfc0e180e50072 0x6c03c869717d2 0x1e042318027001e) (w 0x2e3c42187e9105a 0x15c424480b08037 0x2e3c00d8ae511de 0xc2435b80130012)) (q (w 0x210c0a18ccb008e 0xdc05440138006 0x1adc0a180130e4a 0x112009c003008e) (w 0xa9415380bb0c66 0x19d426b8a1f1446 0x42c30783f90136 0x1e04184873b18ae))) (q (q (w 0x57404e401b905a 0x2e3c01b8ae50036 0x210c00987590106 0x7c66580470006) (w 0xe5c486b70286 0x4e20482e30419 0x16ca00dca650005 0x3194391805d0262)) (q (w 0xdc572401f971e 0x5a400f85510a62 0x23b4435816317d2 0x2334334869b116e) (w 0x13cc33986750cee 0x26448a81e106ae 0xa2400380170d6e 0x6c0a180031996))))) (q (q (q (q (w 0xe606687e4806f 0x1ac00c83530419 0x2ac4ca82a30c6e 0x1c22d817517d2) (w 0x1adc01281e10bea 0x113c01d40198072 0x5bc010868d0d32 0x4340338ae50d36)) (q (w 0x18c445081bf0ce6 0x1c5438382a9170a 0x24ac2a880230e46 0x29c2010c1e10612) (w 0x18c40828b370026 0xd8c01087250152 0x942fa800702f2 0x6401c81e10612))) (q (q (w 0xa2435b8b8f025e 0x50c00d8037122a 0x4e0048ccb0006 0x6400980910155) (w 0x1c48a8b8f025e 0xc66580090512 0x2601b801b0286 0x50433a804319ad)) (q (w 0x19d403940138216 0x4c2a883f90e4a 0x2fa4085849302d2 0x28440b1830915ca) (w 0x50c665800903c2 0xc01b85f50036 0x2603f80e08007 0x29d2009c00314e9)))) (q (q (q (w 0x1adc00184e901ce 0x1c00b89148007 0xba426c87ae802f 0x19cc33c86690d72) (w 0x51411d8301068a 0x24c40ef80c516b6 0x23c0c580eb0d9e 0x3dc1118b0507ce)) (q (w 0x87c07181e7009a 0x245c4a0894f00ca 0x70434380a50056 0xc00b80830026) (w 0x52001c0070d6e 0x1dd44608779193e 0x1ec03a806300f2 0x3dc0478226802b))) (q (q (w 0x245c4a0821f03e2 0x16ec04440198382 0x144400c807b0116 0x1bc0e0891f09d2) (w 0x6e00186b70026 0x17c5ad8aef0b69 0x86003825b081e 0x66c0cc80d711cd)) (q (w 0x247c037800f0042 0x3fc20a400f8382 0x3c41888a950ae6 0x32741658b5b03a2) (w 0x245c4a0802903e2 0x1adc00981c10056 0x782010c0030036 0x53c31a8673143e)))))))) (q (q (q (q (q (q (q (w 0x2d6c47382a30192 0x1d407a801504b6 0x1bc665802100c6 0x6c00e800f0d0e) (w 0x5635b80130006 0x62c062833b0289 0x23c49886cf01d6 0x250403280f7009a)) (q (w 0x2944a78221043e 0x7400a80830096 0x1adc00d80130382 0x60a001c0070006) (w 0x22c16585bd01be 0x1ab403a807b07ae 0x1c274801919ce 0x4c34881c1123e))) (q (q (w 0xc00b80250bea 0x29640d840078d6e 0x32740f8820708b6 0x70401589171282) (w 0xa4c06340158bea 0x1c34460822b04b6 0x66343884f102a 0x96c115884b1141)) (q (w 0xc2440887750dfe 0x2454343801900a2 0x54031807500f6 0x1c0078a651996) (w 0x1a4435b8003002e 0x308407b40078026 0x1c04182211282 0x1adc00180130382)))) (q (q (q (w 0xa003c2510007 0xc74001400f849e 0x5619380028027 0xa00bc3250005) (w 0x4cc00140198aee 0x8609380028037 0xa011c12d0005 0xbcc001402585ee)) (q (w 0xde09180028057 0xa01dc11d0005 0xc84001403f8252 0x10e08f80028083) (w 0xa022c2f90005 0xbec001404785fa 0x13617f80028097 0xa028c1ef0005))) (q (q (w 0xbc4001405583ea 0x17e194800280bb 0xa032c2f50005 0x25ac00140679252) (w 0x1ae1ba800280d3 0xa037caa30005 0x2b2400140738e32 0x1fe36e800280f3)) (q (w 0xa045cadb0005 0x2c5c001408f926a 0x2660b280028123 0xa04dc7a90005) (w 0x2ddc001409d96d2 0x2a60778002814b 0xa055cc070005 0x1fc400140b1985a))))) (q (q (q (q (w 0x2f666880028177 0xa061c3490005 0x1fe400140c597d6 0x3363ed8002818f) (w 0xa03bc0770005 0xdcc00140cf9042 0x34e4f2800281a3 0xa06acbd50005)) (q (w 0x326c00140d78202 0x38610a800281bf 0xa071c1030005 0x20e400140e7835e) (w 0x3be087800281d7 0xa07ac1d50005 0x1a1400140f78d06 0x406354800281ff))) (q (q (w 0xa081c4510005 0x2a14001410b84ba 0x43e20d8002821b 0xa088ccd30005) (w 0x18400141138e4e 0x25e04b800280c3 0x6c2001c8a90005 0x22e0458117929a)) (q (w 0x6dc073411d821a 0x27043a4411f8592 0x19ec15883450f22 0xce01980fa8247) (w 0x1340cc80810115 0xca045c06b021a 0x1bc00c854b0102 0xac3dd4033808a)))) (q (q (q (w 0xae04580330fda 0x1be01b80430349 0x39a045c0750155 0x14410c82bb057e) (w 0x102453840ab823e 0x2f3c53a40fb8942 0x164a08fc04b0602 0x17c4252829f0816)) (q (w 0x15440008bf8824f 0x2e3c53a8357013e 0x3e46024129804e 0x2e240978ae503c2) (w 0x782096cb8f014e 0x1a7c5f484890006 0x27c40f8c910dfa 0xd5c0978ae517f2))) (q (q (w 0x2e3c09680a114ea 0x30439141298252 0xd5c489855118ca 0x6ec119821f00c6) (w 0x4c0c08a750576 0x2c5c780510096 0x10da009c1290d6e 0xaac2c086f10ab2)) (q (w 0x29d45fc835703c2 0x128c18080e1024e 0x243a060c00b0096 0x2fa418080e18212) (w 0x2fa2001c0030096 0x16041b78b4f012a 0xaac201800303c2 0x4bc5728bf90aa2)))))) (q (q (q (q (q (w 0x30453a8357122a 0x4a40058b8f0026 0x4c36b81108027 0x12e2009c6b709d2) (w 0x29d204ac0a9081e 0x2e3c5ff86bd1676 0x18c1ab8095125e 0xd3448a8b15043e)) (q (w 0x29c5c480f701a6 0x256044810b0096 0x2b945fc82ab0005 0x28453a8357025e) (w 0x17ec2ed80a9171e 0xe044804b012a 0xbe07d840f005d 0x1b844668175003d))) (q (q (w 0x47c1e286730d46 0xd5c5fc85510556 0x17e40058a75122a 0x38200fcb8f0112) (w 0x4bc5728bf90556 0x2fa453a891506ae 0x2242fc8301003e 0x2994017804b171e)) (q (w 0x12c1d481110006 0x14435b80130112 0x17c00b839a8007 0xe001804c8027) (w 0x1adc00fc9cd0221 0x3014408402f89d2 0x407c8551004e 0x2bc33040959712)))) (q (q (q (w 0x60410f855100c6 0x6ec11980950016 0x78401780070576 0x2e3c53a8915025e) (w 0x29c02880030476 0xea400c40958d6e 0x1adc04a80a98112 0x29d204ac00300aa)) (q (w 0xdfc1668ae5027e 0x146450080a100c6 0x1743b885f1172e 0x2d42748b8f012a) (w 0xbc00382bb0376 0x17635b80510006 0x160464883c90255 0x2fe40f0809f0556))) (q (q (w 0x28453a8357025e 0x1b044fc40af971e 0x4e41e483150da2 0xaac2c0877d1052) (w 0x4bc5fc81e10aa2 0x2c53a8357122a 0x7240dd805d015e 0xbc5c780070576)) (q (w 0x14411d86b709f6 0x15405480950006 0x42005c0030d6e 0x2d7c08680eb01be) (w 0xbe00580118d6e 0x1eca02ec0ed0c71 0x2145fc40958926 0x216031891514ea))))) (q (q (q (q (w 0xd5c023811d0602 0xbe017800b171e 0x86c0e180670329 0x11c107806b0d6e) (w 0x152a033c02f0016 0x1ac03380f10376 0x2c0178003001e 0xd3404c40038d6e)) (q (w 0x142c08a400b96be 0x2f843b5402f843e 0x5c06d82230442 0x17c06880130162) (w 0x3242009c30101aa 0x18e45fc8049013e 0x5e5c78a751382 0x29d406d805d1381))) (q (q (w 0x167402c81490882 0x2e3c00b85f115c2 0x1440828049922a 0x1b5c088801b00ca) (w 0x1adc053800309d2 0x2b94482824c80b3 0x1764e0863703c2 0x2fa4033c91514ea)) (q (w 0x10c00d80590133 0x2e3c1ab86d70222 0xc08284e90d6e 0x17c400b80a080b3) (w 0x2e3c1ab80a70ee2 0x10c02c8099002f 0x2e3c36b81110036 0x19402881050d6e)))) (q (q (q (w 0x7a02cc4e90006 0x15442c8401f8036 0x1544000409f8112 0x11ac31b40018bf2) (w 0x78457289c10632 0x1d7a050ca7517f2 0x1d241d9874f012a 0x15fc04f80010142)) (q (w 0x1403f8be9171e 0x44405d801b0166 0x9403281050752 0x1adc02c80890006) (w 0x1603a81868003 0x32c00d81250d6d 0x1666358158804b 0xc35b801b0196))) (q (q (w 0x21408b407f8002 0xd5c05380f5002a 0x162042c301171e 0x26202cc043006e) (w 0x5a042cb8f010a 0xd5c05380f50092 0x403f8059010a 0x26435b8003020a)) (q (w 0x41435b8b8f00b2 0x5e03f80010006 0x1adc02180370249 0x2c07880448093) (w 0x2245af80ff01be 0x4642fd400b8d6e 0x11425480150a1a 0x88408b800f00d2))))))) (q (q (q (q (q (q (w 0x56044808b00ea 0x540248a65030d 0x5c0008c6b0016 0x29d202cc0030d6e) (w 0x53431a8673042e 0x87403c80630602 0xc082891506ae 0x1a600080170016)) (q (w 0x1e62fd84dd01b9 0x1e4019820f1339 0x1642fd80690d9e 0x31ac0248015004a) (w 0x400580890006 0x31ea000c6b7002e 0x70463986e318da 0x38c35b800109d2))) (q (q (w 0xdb445040018002 0x22fc40e400397f2 0x3a45fc855106da 0x9c1f380530816) (w 0x86401780ad020e 0x17dc04e850f0a32 0x12c18080a50bea 0x14454a82bb000e)) (q (w 0x13a435b80011432 0x3f42058330802b 0xf541d885c500a6 0x1adc10f80f30a16) (w 0x2942fa85f7000a 0x1c0258285011e 0x14454a82bb0222 0x5e35b80011432)))) (q (q (q (w 0x135448a827b11c1 0x2dc34d80c90d62 0x2e3c22084110872 0x1714002802e804b) (w 0xdfc00b892f004a 0x17d42fb809d002a 0xa1414180a5011e 0x44400380890096)) (q (w 0x42748a950576 0x172002c0510d6e 0x1b2c1a240158212 0x7842a88bf9103a) (w 0x9c02d840b01d2 0x1c0258301013a 0x42748a950576 0x2b9200bc0510d6e))) (q (q (w 0x2fa400b8a75002a 0x17d405286cf122a 0x2745c780890bee 0x2a5415d8111000e) (w 0x4002822300a2 0x1ada002c6b709d2 0x1600284e9139a 0x1adc00284e9003d)) (q (w 0x2fa40338b8e800f 0x1c0ad806f002f 0x13a454a82bb003a 0x1adc002810500a2) (w 0x4bc00140058002 0xcc42418063122a 0x9c1808b8f04c6 0x134023811d0bea))))) (q (q (q (q (w 0x224008810d01d6 0xe0028001003a 0x2fa2003c0410025 0x1c0234013802a) (w 0x1adc5c784e91542 0x4c5724007800a 0x4e5c7891514ea 0xc0038001003a)) (q (w 0x68c2fb833c8007 0x6c0658089019a 0x35a003c01d0042 0xc02180370146) (w 0x400e80070026 0x692003c003000a 0x1bc00b801b0196 0x414000801d000e))) (q (q (w 0x83c06640038006 0x300c05f82390d9e 0x88410d806d005a 0x1d408b40078386) (w 0x1c00140138116 0xe35b8001000a 0x1603a8235043d 0x13e4111857f1169)) (q (w 0x18c1ff8465043e 0x185435089e3087e 0xffc2328120800f 0x88c10f806316ae) (w 0x1c33c86ed068a 0x207461887ca800f 0x21c4e085510c6e 0x2b940978bf9000e)))) (q (q (q (w 0x25cc48a8a7503c2 0x245c78301017e 0xdfc0dd801d0706 0xc04980011806) (w 0x44c00c833d0d6e 0xc05f801d0222 0x402882bb00aa 0x14415d8c03070e)) (q (w 0x62003c6b70002 0x1c08e804d00f6 0x83c41a40158006 0xb42f0821b1806) (w 0x11c08e80150386 0x1e35b8001000e 0x294400280bb030d 0x6ec03280bf12e6))) (q (q (w 0x1adc00080030a4a 0x1600380510576 0xcf401080bd0055 0x45c0278019008a) (w 0x31ac00080bf003a 0x17c05d40158d6e 0x31ac0098015030e 0xc00080bf12e6)) (q (w 0x1600280070d6e 0x3c402781bb0441 0x1adc19e80450032 0x1d4413d8122800f) (w 0xf423488b90d56 0x87c2e282230882 0x46c28685070756 0x95405f8075022a)))))) (q (q (q (q (q (w 0xc04047810d07fe 0x24bc5c7840d0186 0x25c4b9809b081e 0xc00280730352) (w 0x61c35b8001003a 0x15405f89730336 0x1cc0d48097021a 0x4e0018001000a)) (q (w 0xa401a808d0d9d 0xe1c040862d01ca 0x2fc00980158386 0x4002809b0d6e) (w 0x143405c40138006 0x44402b804f0442 0x2cc03986b7019e 0x2fc00980150136))) (q (q (w 0xc00080050136 0x40404440038d6e 0x2ac06384e90d5a 0x70407382bf03be) (w 0x1600186b70002 0x22401681011115 0x168c5a681030ce2 0x1a1c0028105009e)) (q (w 0x86c11180630546 0x39c15f81df0156 0x1adc00181c10002 0x8cc041821e8003) (w 0x1adc02882bb0376 0x4400540038002 0x18407b40038006 0x435b80030356)))) (q (q (q (w 0xc08787108007 0x1adc02880610112 0xc43a940058002 0x1f436b88fb09ce) (w 0x3142ec82948017 0x44400c8113000a 0x18415d80890016 0x435b805100aa)) (q (w 0x252c02340038006 0xc03080058106 0x492005c6b70002 0x190c005806b00ee) (w 0xe00086b70006 0x13e4005c02911f9 0x18400780c3050a 0x1adc00181a90356))) (q (q (w 0x190c0d140038002 0xfc01186b700a2 0xea4092400f8002 0xc011803f0112) (w 0x12001c0010d6e 0x40308051001e 0x36440e40058d6e 0x7845fc855115ca)) (q (w 0x3400483010afe 0x24427c818b0446 0x3bc10f8aab128a 0x23f4528800b0706) (w 0x403880550106 0x300c29286b70376 0x2fc4b9801d0576 0x14435b80050006))))) (q (q (q (w 0x24005809a8013 0x2600080050006 0x1ac02680770331 0x1adc0048643021a) (w 0x2942004c0050002 0x1f435b800f0622 0x4004803f0222 0x2c00a809a8017)) (q (w 0x1401f80bf0222 0x1adc00180010012 0x190c0d280068017 0x8c01f800f0016) (w 0x1405f80090076 0x435b8003003a 0x400280e28003 0x72))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h55 h59 h80 h87 h95 h103 h107 h117 h120 h123 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577890 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4121 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1087 18),Z2065,Z3319⟩,⟨(R u103 (R u87 Z345 87) 103),(R u82 Z1329 82),(R Z2328 u125 125),Z3633⟩,⟨(R u80 Z608 80),Z1500,Z2604,Z3909⟩,⟨(R u80 Z822 80),(R Z1769 u39 39),Z2966,(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4138,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R u34 Z2131 34),Z3417⟩,⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),Z2356,Z3722⟩,⟨Z651,Z1529,Z2670,Z3933⟩,⟨(R u82 Z901 82),(R u98 Z1829 98),Z3015,(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4157,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1247,Z2223,Z3489⟩,⟨Z491,Z1425,Z2377,Z3774⟩,⟨(R u80 Z709 80),Z1617,Z2767,Z3960⟩,⟨(R u87 Z961 87),(R u34 Z1917 34),(R Z3119 u123 123),Z4066⟩⟩,⟨⟨(R Z298 u66 66),Z1283,(R Z2273 u107 107),Z3575⟩,⟨Z543,Z1445,Z2488,Z3864⟩,⟨(R u80 Z806 80),(R u98 (R u65 Z1689 65) 98),(R u55 Z2866 55),Z3983⟩,⟨(R u82 Z1009 82),(R (R u103 Z2008 103) u119 119),Z3222,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4125,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1103 82),Z2096,Z3325⟩,⟨(R Z377 u16 16),Z1341,Z2332,Z3641⟩,⟨Z622,Z1504,Z2624,(R Z3914 u120 120)⟩,⟨(R u80 Z828 80),(R Z1796 u107 107),Z2989,Z4014⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4143 u117 117),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1200,(R u98 Z2145 98),Z3437⟩,⟨(R u65 Z441 65),Z1400,Z2361,Z3739⟩,⟨Z656,Z1534,(R Z2696 u120 120),Z3939⟩,⟨(R u82 Z907 82),Z1850,Z3087,Z4052⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4161 u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1260,Z2229,Z3496⟩,⟨Z512,Z1429,(R u127 Z2418 127),Z3824⟩,⟨(R (R Z746 u16 16) u47 47),Z1643,Z2799,Z3966⟩,⟨Z970,(R u98 Z1937 98),Z3177,Z4071⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R u18 Z1293 18),(R (R Z2297 u47 47) u61 61),Z3589⟩,⟨Z555,(R (R Z1469 u31 31) u61 61),(R Z2539 u117 117),Z3874⟩,⟨(R u80 Z810 80),(R u34 Z1719 34),(R (R Z2933 u59 59) u61 61),Z3987⟩,⟨Z1032,Z2025,(R Z3227 u125 125),(R Z4096 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4129 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1115 82),(R Z2111 u107 107),Z3333⟩,⟨Z402,Z1369,Z2338,Z3670⟩,⟨Z632,Z1509,(R (R Z2642 u119 119) u123 123),Z3921⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z2994,Z4035⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u87 Z1211 87),(R u98 Z2157 98),Z3456⟩,⟨(R u65 Z449 65),Z1407,Z2365,Z3758⟩,⟨Z660,Z1539,Z2710,Z3946⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 Z1880 103),(R Z3095 u59 59),Z4057⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4165,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1267,Z2233,Z3525⟩,⟨Z521,Z1436,Z2435,Z3841⟩,⟨(R u80 Z752 80),(R u80 Z1649 80),(R u63 (R u55 Z2808 55) 63),Z3972⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),(R (R Z3200 u61 61) u64 64),(R Z4075 u120 120)⟩⟩,⟨⟨(R u87 Z334 87),(R u18 Z1303 18),Z2303,Z3613⟩,⟨(R Z563 u107 107),Z1478,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨(R u80 Z814 80),(R u98 Z1735 98),Z2946,(R Z3996 u107 107)⟩,⟨(R u87 Z1052 87),(R Z2032 u39 39),(R u127 Z3293 127),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4134,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u87 Z1167 87),Z2117,Z3341⟩,⟨(R u1 Z414 1),(R (R Z1389 u95 95) u123 123),Z2343,Z3706⟩,⟨Z645,Z1516,(R (R Z2646 u119 119) u123 123),Z3927⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1815 34),Z3003,Z4041⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4152,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1234 u120 120),(R (R Z2191 u47 47) u59 59),Z3463⟩,⟨Z459,Z1420,Z2370,Z3762⟩,⟨Z666,Z1546,Z2753,(R Z3956 u117 117)⟩,⟨(R u87 Z949 87),Z1905,Z3113,(R Z4061 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z1274,Z2266,Z3560⟩,⟨Z529,Z1440,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3858⟩,⟨Z761,(R u34 (R u1 Z1663 1) 34),(R u55 Z2860 55),(R Z3977 u120 120)⟩,⟨(R u82 Z997 82),(R u103 Z1997 103),Z3216,(R Z4082 u107 107)⟩⟩,⟨⟨(R u103 Z341 103),(R u82 Z1319 82),Z2320,Z3618⟩,⟨(R Z588 u16 16),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3902⟩,⟨(R u80 Z818 80),(R u98 Z1740 98),(R (R Z2960 u123 123) u125 125),Z4000⟩,⟨Z1076,(R u103 Z2044 103),(R u127 Z3300 127),(R Z4117 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4122 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1088 18),Z2076,Z3321⟩,⟨(R u103 (R u87 Z346 87) 103),(R u82 Z1331 82),Z2329,Z3635⟩,⟨Z615,Z1501,(R u55 Z2606 55),Z3911⟩,⟨(R u80 Z824 80),(R u103 Z1778 103),Z2968,(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4139,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R u34 Z2132 34),Z3418⟩,⟨(R u1 Z426 1),Z1394,Z2357,Z3724⟩,⟨Z652,Z1530,Z2681,(R Z3935 u117 117)⟩,⟨(R u82 Z902 82),(R u98 Z1837 98),Z3016,Z4048⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4158 u117 117) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1248,Z2224,Z3491⟩,⟨Z498,Z1426,Z2381,Z3799⟩,⟨(R u80 Z713 80),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2768,Z3962⟩,⟨(R u87 Z962 87),(R u34 Z1918 34),(R Z3120 u123 123),(R Z4068 u107 107)⟩⟩,⟨⟨Z300,Z1285,Z2276,Z3578⟩,⟨Z544,Z1446,Z2499,Z3866⟩,⟨(R u80 Z807 80),(R u98 (R u65 Z1692 65) 98),(R u55 Z2869 55),Z3984⟩,⟨(R u82 Z1011 82),(R (R u103 Z2009 103) u119 119),(R Z3224 u125 125),(R Z4093 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4126,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1107 82),Z2097,Z3326⟩,⟨(R u80 Z384 80),(R (R Z1364 u31 31) u59 59),Z2333,Z3644⟩,⟨Z628,Z1506,Z2630,Z3916⟩,⟨(R u80 Z829 80),Z1799,Z2990,Z4015⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4144 u117 117),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1202,(R u98 Z2148 98),Z3439⟩,⟨(R u65 Z443 65),Z1401,Z2362,Z3741⟩,⟨Z657,Z1535,(R Z2699 u120 120),Z3940⟩,⟨(R u82 Z910 82),Z1852,(R (R Z3092 u59 59) u64 64),(R Z4054 u107 107)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4162 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1262,Z2230,Z3498⟩,⟨Z513,Z1430,(R u127 (R u103 Z2422 103) 127),Z3833⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u80 Z1646 80),(R (R Z2800 u117 117) u120 120),Z3968⟩,⟨(R u18 Z971 18),(R u98 Z1942 98),Z3196,Z4072⟩⟩,⟨⟨(R u87 Z329 87),(R u18 Z1297 18),(R (R Z2299 u47 47) u61 61),Z3591⟩,⟨(R Z560 u107 107),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3875⟩,⟨(R u80 Z811 80),(R u34 (R Z1729 u2 2) 34),(R (R Z2934 u59 59) u61 61),Z3988⟩,⟨Z1043,Z2026,(R u127 Z3251 127),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4131,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1120 82),(R Z2112 u107 107),Z3335⟩,⟨Z406,Z1370,Z2339,Z3690⟩,⟨Z633,Z1510,(R Z2643 u119 119),Z3923⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z2995,Z4037⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4149,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u87 Z1213 87),(R u98 Z2158 98),Z3458⟩,⟨(R u65 Z450 65),Z1411,Z2367,Z3759⟩,⟨Z663,Z1540,(R u55 Z2712 55),(R Z3950 u107 107)⟩,⟨Z917,(R u103 Z1882 103),(R (R Z3096 u59 59) u64 64),Z4058⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4166,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1268,Z2242,Z3546⟩,⟨Z522,Z1437,(R (R Z2456 u47 47) u64 64),Z3848⟩,⟨(R u80 Z755 80),(R u80 Z1651 80),(R u63 (R u55 Z2811 55) 63),Z3974⟩,⟨(R u18 Z982 18),Z1955,(R (R Z3201 u61 61) u64 64),Z4077⟩⟩,⟨⟨(R u103 Z335 103),(R u18 Z1305 18),Z2307,Z3614⟩,⟨(R Z564 u107 107),Z1479,(R u98 (R u82 Z2577 82) 98),Z3897⟩,⟨(R u80 Z815 80),(R u98 Z1736 98),Z2947,Z3997⟩,⟨Z1057,(R u103 Z2039 103),(R u127 Z3294 127),(R Z4114 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4135,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),(R u34 Z2119 34),Z3385⟩,⟨(R u1 Z415 1),(R (R Z1390 u95 95) u123 123),Z2344,Z3716⟩,⟨Z646,Z1520,Z2647,(R Z3929 u107 107)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),Z3004,Z4042⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4153 u117 117),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1235,(R (R Z2193 u47 47) u59 59),Z3465⟩,⟨(R Z483 u2 2),Z1421,Z2371,Z3763⟩,⟨Z671,Z1548,Z2755,(R Z3957 u120 120)⟩,⟨(R u87 Z950 87),(R u34 Z1906 34),Z3115,Z4062⟩⟩,⟨⟨Z247,Z1277,Z2268,Z3561⟩,⟨Z531,Z1441,(R u80 Z2477 80),Z3860⟩,⟨(R Z776 u95 95),(R u34 (R u1 Z1666 1) 34),(R u55 Z2862 55),Z3978⟩,⟨(R u82 Z998 82),(R u103 Z2002 103),Z3219,Z4084⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),(R u82 Z1322 82),(R Z2323 u125 125),Z3619⟩,⟨(R Z590 u16 16),(R (R Z1496 u95 95) u125 125),Z2594,Z3903⟩,⟨(R u80 Z819 80),(R u98 Z1742 98),(R (R Z2961 u123 123) u125 125),Z4006⟩,⟨(R u18 Z1077 18),(R u103 Z2046 103),(R Z3316 u120 120),(R Z4118 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4123 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),Z2077,Z3323⟩,⟨Z353,(R u82 Z1332 82),Z2330,Z3637⟩,⟨Z618,Z1502,(R u55 Z2613 55),Z3912⟩,⟨(R u80 Z825 80),(R u103 Z1779 103),Z2977,Z4012⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4140,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1197,(R u34 Z2135 34),Z3432⟩,⟨(R u65 Z434 65),Z1395,Z2358,Z3733⟩,⟨Z653,Z1532,Z2682,(R Z3936 u120 120)⟩,⟨(R u82 Z903 82),(R u98 Z1839 98),Z3017,Z4049⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4159 u117 117),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1251,Z2227,Z3493⟩,⟨(R Z509 u66 66),Z1427,(R u127 Z2411 127),Z3816⟩,⟨Z722,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2773,Z3964⟩,⟨Z963,(R u98 Z1932 98),(R Z3121 u123 123),Z4069⟩⟩,⟨⟨Z302,Z1286,Z2283,Z3579⟩,⟨Z546,Z1447,Z2511,Z3868⟩,⟨(R u80 Z808 80),(R u98 (R u65 Z1694 65) 98),Z2912,Z3985⟩,⟨(R u82 Z1012 82),(R (R u103 Z2010 103) u119 119),(R Z3225 u125 125),(R Z4094 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4127,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1109 82),Z2100,Z3327⟩,⟨Z398,(R (R Z1366 u31 31) u59 59),Z2336,Z3651⟩,⟨Z630,Z1507,Z2636,Z3917⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),Z2991,Z4016⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4145 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1205 u23 23),(R u98 Z2151 98),Z3445⟩,⟨(R u65 Z446 65),Z1404,Z2363,Z3745⟩,⟨Z658,Z1536,(R u55 Z2703 55),Z3944⟩,⟨(R u82 Z912 82),Z1860,(R (R Z3093 u59 59) u64 64),Z4055⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4163 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1264,Z2231,Z3505⟩,⟨Z518,Z1432,(R u127 Z2424 127),Z3835⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1647,(R (R Z2802 u117 117) u120 120),(R Z3970 u107 107)⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),(R (R Z3198 u61 61) u64 64),Z4073⟩⟩,⟨⟨(R u87 Z332 87),(R u18 Z1299 18),(R (R Z2300 u47 47) u61 61),Z3595⟩,⟨(R Z561 u107 107),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3878⟩,⟨(R u80 Z812 80),(R u98 Z1730 98),(R (R Z2935 u59 59) u61 61),Z3992⟩,⟨(R Z1046 u23 23),Z2029,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4132,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1121 82),(R Z2114 u107 107),Z3337⟩,⟨(R u1 Z408 1),Z1375,Z2341,Z3703⟩,⟨Z634,Z1513,(R Z2644 u123 123),Z3924⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),Z2997,(R Z4039 u107 107)⟩⟩,⟨⟨⟨Z139,Z4150,Z139,Z139⟩,(R u87 Z1214 87),(R u98 Z2160 98),Z3460⟩,⟨(R u65 Z452 65),Z1413,Z2368,Z3760⟩,⟨Z664,Z1541,(R u55 Z2713 55),Z3951⟩,⟨(R Z940 u23 23),(R u103 Z1893 103),Z3110,Z4059⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4167,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1271,Z2261,Z3553⟩,⟨Z524,Z1438,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3849⟩,⟨(R u80 Z757 80),(R u80 Z1652 80),(R u63 (R u55 Z2817 55) 63),Z3975⟩,⟨(R u18 Z985 18),(R u103 Z1985 103),Z3214,Z4078⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),(R u18 Z1306 18),Z2309,Z3615⟩,⟨Z565,Z1481,(R u98 (R u82 Z2583 82) 98),Z3899⟩,⟨(R u80 Z816 80),(R u98 Z1737 98),Z2958,Z3998⟩,⟨(R u87 Z1063 87),(R u103 Z2041 103),(R u127 Z3296 127),(R Z4115 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4136 u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),(R u34 Z2122 34),Z3395⟩,⟨(R u1 Z417 1),(R Z1391 u123 123),Z2345,Z3718⟩,⟨Z647,Z1527,Z2652,Z3930⟩,⟨(R u18 Z894 18),(R u98 Z1827 98),Z3010,Z4043⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4154 u120 120),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1236,(R (R Z2195 u47 47) u59 59),Z3467⟩,⟨(R Z484 u2 2),Z1423,Z2374,Z3764⟩,⟨(R Z694 u16 16),Z1552,Z2761,Z3958⟩,⟨Z952,(R u34 Z1910 34),Z3117,Z4063⟩⟩,⟨⟨Z262,Z1280,Z2269,Z3572⟩,⟨Z539,Z1443,(R u80 Z2481 80),Z3861⟩,⟨(R u80 Z804 80),(R u34 (R u1 Z1668 1) 34),(R u55 Z2863 55),Z3979⟩,⟨(R u82 Z1000 82),(R (R u103 Z2005 103) u119 119),Z3220,Z4086⟩⟩,⟨⟨(R u87 Z343 87),(R u82 Z1323 82),(R Z2325 u125 125),Z3620⟩,⟨(R u80 Z597 80),(R (R Z1497 u95 95) u125 125),(R u55 Z2600 55),Z3905⟩,⟨(R u80 Z820 80),(R u98 (R Z1745 u66 66) 98),(R (R Z2964 u123 123) u125 125),(R Z4007 u117 117)⟩,⟨(R u18 Z1081 18),(R Z2063 u120 120),Z3317,(R (R Z4119 u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4124,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1094 18),Z2089,Z3324⟩,⟨Z372,Z1337,Z2331,Z3639⟩,⟨Z621,Z1503,Z2623,(R Z3913 u117 117)⟩,⟨(R u80 Z827 80),(R u103 Z1791 103),Z2978,Z4013⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4142,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1199,(R u34 Z2137 34),Z3434⟩,⟨(R u65 Z440 65),Z1399,Z2359,Z3735⟩,⟨Z654,Z1533,Z2693,Z3938⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z3071,Z4050⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4160 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1259,Z2228,Z3495⟩,⟨(R Z510 u66 66),Z1428,(R u127 (R u103 Z2416 103) 127),Z3823⟩,⟨Z724,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2776,Z3965⟩,⟨Z967,(R u98 Z1936 98),(R Z3122 u123 123),Z4070⟩⟩,⟨⟨Z305,Z1288,Z2285,Z3582⟩,⟨Z550,Z1453,(R Z2537 u117 117),Z3873⟩,⟨(R u80 Z809 80),(R u98 (R u65 Z1695 65) 98),Z2922,Z3986⟩,⟨Z1023,Z2011,(R Z3226 u125 125),(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4128 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1113 82),Z2109,Z3328⟩,⟨(R u80 Z399 80),(R (R Z1367 u31 31) u59 59),Z2337,Z3661⟩,⟨Z631,Z1508,(R (R Z2641 u119 119) u123 123),Z3919⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),Z2992,Z4034⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4146 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u87 Z1210 87),(R u98 Z2154 98),Z3452⟩,⟨(R u65 Z447 65),Z1406,Z2364,Z3756⟩,⟨Z659,Z1538,(R u55 Z2704 55),Z3945⟩,⟨(R u82 Z914 82),(R Z1875 u39 39),(R (R Z3094 u59 59) u64 64),Z4056⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4164 u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1265,Z2232,Z3521⟩,⟨Z519,Z1433,(R u127 (R u103 Z2428 103) 127),Z3840⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u80 Z1648 80),(R Z2805 u120 120),Z3971⟩,⟨(R u18 Z974 18),(R u98 Z1948 98),(R (R Z3199 u61 61) u64 64),(R Z4074 u117 117)⟩⟩,⟨⟨(R u103 Z333 103),(R u18 Z1302 18),(R (R Z2302 u47 47) u61 61),Z3596⟩,⟨(R Z562 u107 107),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3879⟩,⟨(R u80 Z813 80),(R u98 Z1732 98),(R (R Z2938 u59 59) u61 61),(R Z3995 u107 107)⟩,⟨(R u87 Z1051 87),Z2031,(R u127 Z3291 127),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4133,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u87 Z1156 87),(R Z2116 u107 107),Z3339⟩,⟨(R u1 Z411 1),Z1381,Z2342,Z3704⟩,⟨Z643,Z1515,(R (R Z2645 u119 119) u123 123),Z3925⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1812 34),Z2998,Z4040⟩⟩,⟨⟨⟨Z158,Z4151,Z158,Z158⟩,(R u87 Z1216 87),Z2166,Z3462⟩,⟨Z455,Z1414,Z2369,Z3761⟩,⟨Z665,Z1542,(R u55 Z2716 55),Z3952⟩,⟨(R u87 Z948 87),(R Z1903 u117 117),Z3112,(R Z4060 u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1273,Z2265,Z3559⟩,⟨Z525,Z1439,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3854⟩,⟨(R u80 Z759 80),(R Z1654 u95 95),(R u55 (R (R Z2829 u23 23) u39 39) 55),(R Z3976 u117 117)⟩,⟨(R u18 Z986 18),(R u103 Z1991 103),Z3215,(R Z4081 u107 107)⟩⟩,⟨⟨(R u87 Z340 87),(R u82 Z1316 82),Z2315,Z3616⟩,⟨Z581,Z1490,(R u98 (R u82 Z2586 82) 98),Z3901⟩,⟨(R u80 Z817 80),(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),Z3999⟩,⟨(R Z1074 u117 117),(R u103 Z2042 103),(R u127 Z3297 127),(R Z4116 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4137 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),(R u34 Z2125 34),Z3412⟩,⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),Z2355,Z3719⟩,⟨Z650,Z1528,Z2664,Z3931⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),Z3012,(R Z4045 u117 117)⟩⟩,⟨⟨⟨Z194,Z4156,Z194,Z194⟩,Z1242,(R (R Z2196 u47 47) u59 59),Z3488⟩,⟨Z486,Z1424,Z2375,Z3765⟩,⟨(R Z695 u16 16),Z1606,Z2762,Z3959⟩,⟨(R u87 Z960 87),(R u34 Z1916 34),(R Z3118 u123 123),Z4064⟩⟩,⟨⟨(R Z296 u66 66),Z1282,(R Z2271 u107 107),Z3574⟩,⟨Z541,Z1444,Z2482,Z3863⟩,⟨(R u80 Z805 80),(R u34 (R u1 Z1669 1) 34),(R u55 Z2865 55),Z3980⟩,⟨(R u82 Z1007 82),(R (R u103 Z2007 103) u119 119),Z3221,Z4090⟩⟩,⟨⟨(R u103 Z344 103),(R u82 Z1325 82),(R Z2326 u125 125),Z3632⟩,⟨(R u80 Z598 80),(R (R Z1499 u95 95) u125 125),(R u55 Z2601 55),Z3908⟩,⟨(R u80 Z821 80),Z1746,Z2965,(R Z4008 u117 117)⟩,⟨(R u18 Z1082 18),Z2064,Z3318,(R (R Z4120 u107 107) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
