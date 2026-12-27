import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2082668 : Store4 := (node (node (node (node (node (lf 155655) (lf 62126769446959) (lf 48384350666774) (lf 3178821)) (node (lf 88520417992841) (lf 12953526455) (lf 893029) (lf 131951596797976)) (node (lf 7969822186296669536392) (lf 292768064666468384) (lf 7449927759) (lf 136351119769646)) (node (lf 56628540203047) (lf 6241787981) (lf 136905641107641) (lf 15704342606))) (node (node (lf 10134610055) (lf 131954281685136) (lf 136903762026649) (lf 3162467)) (node (lf 3422773267) (lf 2287666513556575436826) (lf 127008761233574) (lf 128653330300956)) (node (lf 2213753419977885646860) (lf 1663171) (lf 132507057856689) (lf 105565599039546)) (node (lf 3825541129) (lf 44535523139655) (lf 68727732084797) (lf 16107044960))) (node (node (lf 5033385995) (lf 133603213598867) (lf 120960373571738) (lf 85771570872336)) (node (lf 86321931657363) (lf 68723839311931) (lf 67627280850987) (lf 15435874334)) (node (lf 18144022470673) (lf 56630687948871) (lf 549502383035138098) (lf 12885606464)) (node (lf 3288703019) (lf 53331750395921) (lf 139104597278908) (lf 133056611369066))) (node (node (lf 25840603766799) (lf 100617327796375) (lf 1135028616360984732) (lf 133050571571216)) (node (lf 100615582834823) (lf 16980091037) (lf 110016382146554406048989228) (lf 16241279011)) (node (lf 53330676293657) (lf 14564270279) (lf 139104664576213) (lf 15435874371)) (node (lf 97318524510375) (lf 1744981) (lf 3227941) (lf 97318524510375)))) (node (node (node (lf 1597575) (lf 35737416572945) (lf 66526426882133) (lf 3293509)) (node (lf 97317584773257) (lf 136902151184567) (lf 61029808136231) (lf 10469228572)) (node (lf 32437673631771) (lf 106115557105825) (lf 62129856946225) (lf 12214362166)) (node (lf 127005875364007) (lf 6241755149) (lf 136905573990584) (lf 16912449614))) (node (node (lf 13355901063) (lf 63225610002451) (lf 136354006204568) (lf 3309929)) (node (lf 12013707411) (lf 4501284809600976371738) (lf 66528037642281) (lf 138548935098396)) (node (lf 121506840682651) (lf 11953940565911115726914) (lf 132506990739632) (lf 12482953274)) (node (lf 58827831877675) (lf 495439944778039310) (lf 68727329235005) (lf 15435874405))) (node (node (lf 10403045515) (lf 2007219) (lf 68725987057741) (lf 100065222246416)) (node (lf 14295441557) (lf 35738221912093) (lf 130307900334251) (lf 16643981342)) (node (lf 35736342749209) (lf 98531217785703672605851654) (lf 134156727894226) (lf 128655746220096)) (node (lf 3288702989) (lf 132505178579089) (lf 909375) (lf 136355548954736))) (node (node (lf 25840603750407) (lf 100617260679318) (lf 53332488618016) (lf 10200793112)) (node (lf 100065759912070) (lf 4362592287) (lf 139104396091597) (lf 102266258800686)) (node (lf 106113677893777) (lf 15638077641) (lf 16980582645) (lf 16107044931)) (node (lf 96768768688294) (lf 7852499029) (lf 3162407) (lf 96768768688294)))) (node (node (node (lf 106662426919046) (lf 91882494582086001678942224) (lf 66526426882121) (lf 3162443)) (node (lf 6493974569610265067656) (lf 16711622809) (lf 495452590436827174) (lf 102265050841116)) (node (lf 10537361555) (lf 106115489988768) (lf 62129454063665) (lf 12214599734)) (node (lf 126456052433063) (lf 13758980237) (lf 8389615723) (lf 15704342614))) (node (node (lf 84122371432583) (lf 12282388627) (lf 1810587) (lf 3277173)) (node (lf 12013756563) (lf 102816351084699) (lf 136905372803303) (lf 12482723870)) (node (lf 6936696433977169445004) (lf 1679561) (lf 67627817787475) (lf 128655343566906)) (node (lf 102816082649227) (lf 62127843434573) (lf 563017031415988284) (lf 16643981413))) (node (node (lf 13624500363) (lf 2007229) (lf 12839492372788570325020) (lf 13087408144)) (node (lf 47830836387863) (lf 106115557187741) (lf 129758144512170) (lf 12885426211)) (node (lf 53330676293663) (lf 1646665) (lf 2007157) (lf 138551351017536)) (node (lf 61026184060971) (lf 63227757764691) (lf 3285391) (lf 138555109113976))) (node (node (lf 79174434898054) (lf 66524816023607) (lf 106993846205060452603936802) (lf 105563317338136)) (node (lf 88520954929301) (lf 4228309039) (lf 138554573168844) (lf 11677581358)) (node (lf 319523) (lf 1663051) (lf 66528306077785) (lf 16643981379)) (node (lf 1450033) (lf 16443449557) (lf 3309873) (lf 1450033)))) (node (node (node (lf 9597689991) (lf 132504104607889) (lf 66526963769417) (lf 3211609)) (node (lf 7674638256168252850312) (lf 67624059232299) (lf 127558852821190) (lf 10469687324)) (node (lf 12550627475) (lf 614467) (lf 508967238280806448) (lf 131953610063926)) (node (lf 3825541159) (lf 15906611405) (lf 8255266875) (lf 16912449622))) (node (node (lf 1138699) (lf 16308920467) (lf 1728715) (lf 3187075)) (node (lf 1220629) (lf 102816283967642) (lf 131957033582792) (lf 639006)) (node (lf 8117414155484147122316) (lf 1630279) (lf 67627683438675) (lf 138550948364346)) (node (lf 102266259726474) (lf 62128917192783) (lf 139104664527037) (lf 133056342933606))) (node (node (lf 112710479126669) (lf 279253966913945622) (lf 14832738461) (lf 9664503824)) (node (lf 30238650327047) (lf 139100906021021) (lf 68727060930667) (lf 786467)) (node (lf 35736342732817) (lf 7047094345) (lf 13724936101522781798484) (lf 1597526)) (node (lf 4058562945784431853606) (lf 16309199059) (lf 3277077) (lf 4058562945784431853606))) (node (node (lf 2951695242168969052172) (lf 66524816023593) (lf 133056343859394) (lf 10201251864)) (node (lf 119307817394313) (lf 35738222010417) (lf 7584210991) (lf 126455514972206)) (node (lf 1315106069726691362) (lf 15772246155) (lf 66528238960696) (lf 704590)) (node (lf 35737416622121) (lf 9003002018649834406036) (lf 3277113) (lf 35737416622121))))) (node (node (node (node (lf 9518817198302440800262) (lf 62125695688721) (lf 47834259308566) (lf 3195205)) (node (lf 97317584773263) (lf 12416639129) (lf 958565) (lf 133051108442136)) (node (lf 7969822190145161576584) (lf 292768064398032928) (lf 7449927727) (lf 138550143057966)) (node (lf 88858040197222780681601030) (lf 7315529805) (lf 136904835801273) (lf 16107044942))) (node (node (lf 11208351879) (lf 1466419) (lf 136903761928345) (lf 3260771)) (node (lf 5570453523) (lf 4501284810151336230954) (lf 1908841) (lf 131951865233436)) (node (lf 3394345040695296950284) (lf 1728707) (lf 132507057660081) (lf 12482797626)) (node (lf 7046897705) (lf 61028331806791) (lf 68727732019293) (lf 16241279072))) (node (node (lf 10403029131) (lf 1515699) (lf 1810525) (lf 9663922192)) (node (lf 10268876947) (lf 33539064438813) (lf 67627146371115) (lf 15704342558)) (node (lf 35736342749213) (lf 47834057990151) (lf 134706483716307) (lf 12885688384)) (node (lf 4094009387) (lf 62128917192777) (lf 139104060407996) (lf 136355146301546))) (node (node (lf 43432789811215) (lf 101167352135846) (lf 53332555800657) (lf 136349106503696)) (node (lf 819738705199775878) (lf 4362592315) (lf 139104396091627) (lf 16643981347)) (node (lf 53330676293649) (lf 15638012103) (lf 16980549875) (lf 15436636262)) (node (lf 97318524510351) (lf 6241820755) (lf 3260709) (lf 97318524510351)))) (node (node (node (lf 1204363) (lf 62126769446953) (lf 53332287348809) (lf 3342661)) (node (lf 114909770817673) (lf 136901614297241) (lf 495453140528414790) (lf 10469269532)) (node (lf 32437673615379) (lf 106115288670369) (lf 62129856913457) (lf 13087719478)) (node (lf 127005338427527) (lf 14027432139) (lf 136904768684216) (lf 786518))) (node (node (lf 13356032135) (lf 11289920813158002606098) (lf 136354006106264) (lf 3342697)) (node (lf 10403111059) (lf 103916399648939) (lf 108807456308923179341512744) (lf 286750)) (node (lf 86322065875085) (lf 1646787) (lf 132506990543024) (lf 12483035194)) (node (lf 32438747488267) (lf 495439394686681102) (lf 68726792364093) (lf 15704342629))) (node (node (lf 11476787339) (lf 1548473) (lf 53332555702301) (lf 102264245534736)) (node (lf 954848893111279762) (lf 68723839311917) (lf 130307900137643) (lf 16912449566)) (node (lf 53328528793625) (lf 127007083520135) (lf 134156727894194) (lf 131954281152576)) (node (lf 7315267629) (lf 132505178546321) (lf 8188182590) (lf 138554572243056))) (node (node (lf 43433863667727) (lf 1515577) (lf 53332220182560) (lf 95667712540696)) (node (lf 100065692762246) (lf 4228341815) (lf 138554573168874) (lf 105564793733166)) (node (lf 106113677861009) (lf 15638143177) (lf 16712114389) (lf 16107724912)) (node (lf 96768768688270) (lf 14564368595) (lf 3211559) (lf 96768768688270)))) (node (node (node (lf 1105927) (lf 106114751783057) (lf 66526426882073) (lf 3342667)) (node (lf 7674566190327676371080) (lf 136902151184537) (lf 128108608643271) (lf 105563585773596)) (node (lf 102814874558603) (lf 106115221553312) (lf 508967238281003088) (lf 12214640694)) (node (lf 126455515504774) (lf 14832771277) (lf 8389615675) (lf 16107044950))) (node (node (lf 110511187370119) (lf 16308953267) (lf 14832787659) (lf 3309941)) (node (lf 14161240211) (lf 103366643826858) (lf 132506789404873) (lf 12885426206)) (node (lf 8117288054694580748428) (lf 1745097) (lf 67627817787443) (lf 131953878499386)) (node (lf 129205167055019) (lf 44535523155985) (lf 563017030879117372) (lf 16912449637))) (node (node (lf 7453250302387237781643) (lf 1098981675520901268) (lf 16980353237) (lf 9664315408)) (node (lf 47832447000599) (lf 139101174472891) (lf 129758144315562) (lf 1597475)) (node (lf 18143888220177) (lf 5436416071) (lf 68727597867123) (lf 639043)) (node (lf 61026184060967) (lf 47834460741651) (lf 3293443) (lf 61026184060967))) (node (node (lf 95667109314694) (lf 66524279136297) (lf 106994141370980030466244642) (lf 10201096216)) (node (lf 88520954929289) (lf 4228309023) (lf 7584211051) (lf 11677646894)) (node (lf 352291) (lf 12175328511995280900106) (lf 66528305946681) (lf 16644595832)) (node (lf 35737416622125) (lf 14564368533) (lf 3162419) (lf 35737416622125)))) (node (node (node (lf 10134560903) (lf 105564995960976) (lf 53332287234073) (lf 3244381)) (node (lf 7674638256168252833928) (lf 67624059232283) (lf 127558852821158) (lf 10469769244)) (node (lf 12550627467) (lf 680003) (lf 508967238012370992) (lf 133053121708086)) (node (lf 7046766631) (lf 14832738445) (lf 13946297033705831350330) (lf 827488))) (node (node (lf 1812045835) (lf 102816619585683) (lf 1728667) (lf 3219847)) (node (lf 46731190542357) (lf 1548349) (lf 136355080093896) (lf 704542)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 67627683307571) (lf 12885450816)) (node (lf 128654538793098) (lf 53331750412305) (lf 139104127525053) (lf 136354877866086))) (node (node (lf 112159850864778) (lf 279253966913847318) (lf 16980353181) (lf 126453501706256)) (node (lf 47830836371463) (lf 12953559197) (lf 68727060930637) (lf 15435874339)) (node (lf 53328528777233) (lf 7047159881) (lf 139104933028083) (lf 786499)) (node (lf 4058562945784431853582) (lf 14295916691) (lf 3326229) (lf 4058562945784431853582))) (node (node (lf 2951695242168969052168) (lf 66524816023577) (lf 133056612294850) (lf 10201333784)) (node (lf 6789122479188201341064) (lf 35737953509409) (lf 7449960551) (lf 128654538260526)) (node (lf 1368103) (lf 1053954476615417994) (lf 66528238829624) (lf 786510)) (node (lf 26941189333009) (lf 48934106488855) (lf 3309881) (lf 26941189333009))))) (node (node (node (node (lf 1138823) (lf 35737416605713) (lf 1777753) (lf 3227973)) (node (lf 114909770817679) (lf 16711622839) (lf 1892455) (lf 136349643374616)) (node (lf 7969822190145161560200) (lf 106115557171377) (lf 7449731119) (lf 102266795671606)) (node (lf 88859811084653856798556166) (lf 5436448781) (lf 136905574121688) (lf 16241279054))) (node (node (lf 13355835527) (lf 32439284424723) (lf 136354006204616) (lf 3342691)) (node (lf 10134659219) (lf 4501284810151336230938) (lf 66528037642343) (lf 133051376877596)) (node (lf 3394471143134332141588) (lf 1859779) (lf 132506789224625) (lf 13087752250)) (node (lf 1400875) (lf 495439944778072134) (lf 68727731888189) (lf 16643981408))) (node (node (lf 11476770955) (lf 1548467) (lf 68725987057749) (lf 9663963152)) (node (lf 10537345173) (lf 68723570860077) (lf 4501501009324950700074) (lf 16107044894)) (node (lf 53328528793629) (lf 56630151012359) (lf 134706483716275) (lf 12885729344)) (node (lf 7315234859) (lf 53331750363153) (lf 1007727) (lf 138554169589866))) (node (node (lf 43433863553039) (lf 101167352135830) (lf 53332488683600) (lf 138548129792016)) (node (lf 83573018345606) (lf 4362592311) (lf 132507057873101) (lf 16912449571)) (node (lf 88521223381137) (lf 13490512009) (lf 16443662549) (lf 15704342595)) (node (lf 97318524477583) (lf 6241853525) (lf 3309861) (lf 97318524477583)))) (node (node (node (lf 1597579) (lf 62125695639569) (lf 66526963769431) (lf 3162439)) (node (lf 114910844559497) (lf 12953526425) (lf 495453140528414758) (lf 95667980976156)) (node (lf 32437673615371) (lf 106115490054320) (lf 62129856716849) (lf 12214452278)) (node (lf 127005875298439) (lf 14832738507) (lf 1121530463204868280) (lf 827478))) (node (node (lf 7305658333200028598407) (lf 11289920815357025861650) (lf 1810643) (lf 3309933)) (node (lf 12013723795) (lf 103916399648923) (lf 108807751456828358694338600) (lf 11677319198)) (node (lf 121506840682645) (lf 1679555) (lf 132506722107568) (lf 12483076154)) (node (lf 58827831894059) (lf 1712209) (lf 563017031416119388) (lf 16107044965))) (node (node (lf 13624270987) (lf 2007225) (lf 68725987057693) (lf 105562780467216)) (node (lf 1237015) (lf 68723839311901) (lf 129207851638955) (lf 12214255651)) (node (lf 35736342749201) (lf 126457260597442) (lf 134156727763122) (lf 133053792796736)) (node (lf 4094009357) (lf 114912656949392) (lf 3162371) (lf 136355683172466))) (node (node (lf 96216999387275) (lf 35737953558569) (lf 1859683) (lf 100065759117336)) (node (lf 1253401) (lf 4228341807) (lf 131957302051020) (lf 11677491246)) (node (lf 88521156264080) (lf 15638012041) (lf 16980549845) (lf 16241279043)) (node (lf 96768768655502) (lf 16443416787) (lf 3326247) (lf 96768768655502)))) (node (node (node (lf 1543626759) (lf 132504104607919) (lf 66526963769429) (lf 3162451)) (node (lf 7674638247921714299016) (lf 1531963) (lf 128108608643239) (lf 13087506460)) (node (lf 10537361547) (lf 1597507) (lf 508967238281003056) (lf 126456051843126)) (node (lf 126456052375686) (lf 15906513101) (lf 8255332459) (lf 16241279062))) (node (node (lf 110511187435657) (lf 12550824083) (lf 14832787611) (lf 3342709)) (node (lf 14161436819) (lf 103366643826842) (lf 136904835915977) (lf 548894)) (node (lf 8117414157133615939732) (lf 1745101) (lf 64329148555315) (lf 133053390143546)) (node (lf 129204361715851) (lf 53331750412361) (lf 563013732344234044) (lf 128658296356966))) (node (node (lf 15944059559947) (lf 1499191) (lf 14832803997) (lf 9664380944)) (node (lf 30238650327059) (lf 12685107357) (lf 129207784521898) (lf 639011)) (node (lf 35736342732825) (lf 5973286983) (lf 66528306159701) (lf 1597518)) (node (lf 61026049810471) (lf 63227757748243) (lf 3326211) (lf 61026049810471))) (node (node (lf 1187857) (lf 66524279136281) (lf 133606435250403) (lf 13087473688)) (node (lf 119307817394327) (lf 4228243487) (lf 7584211047) (lf 11677728814)) (node (lf 417827) (lf 15772262603) (lf 66527500640313) (lf 16912449603)) (node (lf 26941189365777) (lf 16443482325) (lf 3277107) (lf 26941189365777)))) (node (node (node (lf 11208302727) (lf 131954281685166) (lf 66526963769369) (lf 3293533)) (node (lf 1204243) (lf 67623924949035) (lf 1044962122311188646) (lf 10469810204)) (node (lf 837755303000948874) (lf 811075) (lf 508966138500743216) (lf 136351656640566)) (node (lf 3825606697) (lf 15906480269) (lf 2072701) (lf 15435874400))) (node (node (lf 5033287691) (lf 133603213631667) (lf 1663131) (lf 3309947)) (node (lf 1243039678253408274) (lf 35738222026797) (lf 136355549880520) (lf 786462)) (node (lf 1318945) (lf 56630687899719) (lf 549502933931933778) (lf 13087801408)) (node (lf 128655344099466) (lf 62127843434513) (lf 139104597410012) (lf 138553901154406))) (node (node (lf 112160656171146) (lf 279253416822489110) (lf 139103053717661) (lf 128652524994576)) (node (lf 47832447049751) (lf 16980123837) (lf 68727060930605) (lf 15704342563)) (node (lf 53330676293661) (lf 5973286921) (lf 136905641320661) (lf 1597536)) (node (lf 4058562945784431820814) (lf 16309182611) (lf 3178789) (lf 4058562945784431820814))) (node (node (lf 79724190736521) (lf 11511308765289750265880) (lf 827491) (lf 126454038577176)) (node (lf 7969714099905612644488) (lf 292768064666533936) (lf 7449960527) (lf 131953073193006)) (node (lf 30239724216359) (lf 1679437) (lf 66527433523256) (lf 827470)) (node (lf 62125695688745) (lf 48384350765126) (lf 3326265) (lf 62125695688745))))) (node (node (node (node (lf 1204359) (lf 62126769446957) (lf 53332287348821) (lf 3260741)) (node (lf 97316510998665) (lf 106115288719513) (lf 57731273252903) (lf 138548666662936)) (node (lf 1269787) (lf 106115557171361) (lf 1974385) (lf 105565330604086)) (node (lf 100617059360903) (lf 7315628109) (lf 136905574121656) (lf 16643981390))) (node (node (lf 11208417415) (lf 63225878470707) (lf 119311240331416) (lf 3211625)) (node (lf 10403094675) (lf 4501284810151336165402) (lf 66528037642313) (lf 136349911810076)) (node (lf 3394471143134332141580) (lf 696393) (lf 132506990739664) (lf 12482887738)) (node (lf 32438747504683) (lf 495439944778072078) (lf 68727329366109) (lf 16912449632))) (node (node (lf 13624254603) (lf 1466517) (lf 53332555767837) (lf 95667175669776)) (node (lf 117108525703317) (lf 68723570860061) (lf 130307900334283) (lf 16241279006)) (node (lf 18144022437905) (lf 56630687883271) (lf 133605898215603) (lf 126456722931776)) (node (lf 4094042157) (lf 62128917192721) (lf 1007679) (lf 133057014022256))) (node (node (lf 25840603750411) (lf 101167352037526) (lf 53332488683552) (lf 85772107743256)) (node (lf 100065759912082) (lf 4362592303) (lf 139104127639757) (lf 100067235512366)) (node (lf 106113677893785) (lf 14564335817) (lf 139104933028053) (lf 15705071722)) (node (lf 96218744414351) (lf 7852466261) (lf 3326245) (lf 96218744414351)))) (node (node (node (lf 1597587) (lf 62126769446929) (lf 53332287348761) (lf 3211591)) (node (lf 114910844690577) (lf 16711688377) (lf 495453140528185382) (lf 100066027552796)) (node (lf 102814874558611) (lf 106115490054304) (lf 62129722499121) (lf 12214517814)) (node (lf 100067236438150) (lf 15906480331) (lf 8389615731) (lf 15435874390))) (node (node (lf 13745036271623) (lf 12550856883) (lf 1810635) (lf 3285391)) (node (lf 14161207443) (lf 103916399583387) (lf 108807751488355205353373736) (lf 12214255646)) (node (lf 121508719763613) (lf 1745091) (lf 1990771) (lf 126456320278586)) (node (lf 90068884478223274941366282) (lf 53331750412365) (lf 563017031416119356) (lf 16241279077))) (node (node (lf 11476885643) (lf 1548437) (lf 68725718556701) (lf 9664225296)) (node (lf 30238650343447) (lf 12953559227) (lf 129758144512202) (lf 12482723875)) (node (lf 53328528793617) (lf 109964519030918) (lf 133605831098546) (lf 136352327729216)) (node (lf 1433647) (lf 1728595) (lf 3187075) (lf 138554706460786))) (node (node (lf 96216999387271) (lf 35737953558553) (lf 63229100089443) (lf 102264782405656)) (node (lf 3246771085906328846344) (lf 4228341791) (lf 138554371817676) (lf 13087653934)) (node (lf 105563922071696) (lf 8560262142083443769480) (lf 2039929) (lf 16241942642)) (node (lf 96218677297294) (lf 14832836821) (lf 3244331) (lf 96218677297294)))) (node (node (node (lf 4765048839) (lf 132503030849681) (lf 53332287332377) (lf 3277139)) (node (lf 7674638256168252850316) (lf 67624059232307) (lf 128108608413863) (lf 10469621788)) (node (lf 12550643867) (lf 581699) (lf 4169459615997977296944) (lf 128655075131446)) (node (lf 3288670247) (lf 14027432077) (lf 8255332411) (lf 16643981398))) (node (node (lf 109960827576454) (lf 16308986035) (lf 14832722075) (lf 3252619)) (node (lf 7748434236364146507923) (lf 103366643761306) (lf 136905372803273) (lf 1597470)) (node (lf 8117414157133615939724) (lf 116561924391106) (lf 64329148424243) (lf 136351925076026)) (node (lf 129205167022219) (lf 44535523123217) (lf 139104664527069) (lf 131956831289446))) (node (node (lf 86321394720907) (lf 279253966913945638) (lf 16980353229) (lf 9664462864)) (node (lf 47830836371475) (lf 16980091067) (lf 1941613) (lf 704547)) (node (lf 53328528777241) (lf 7047028807) (lf 13724918087124272316500) (lf 704579)) (node (lf 2287612463763440320526) (lf 12470512450370236071954) (lf 3350935) (lf 2287612463763440320526))) (node (node (lf 44533509398541) (lf 35737953443865) (lf 128658297348290) (lf 10201186328)) (node (lf 119307280507017) (lf 1581121) (lf 7584211023) (lf 11677769774)) (node (lf 811043) (lf 13758980235) (lf 66528238960728) (lf 16913031292)) (node (lf 62125695688749) (lf 14832803989) (lf 3211577) (lf 62125695688749)))) (node (node (node (lf 13355786375) (lf 131953275027600) (lf 103972048106303450790821912) (lf 3318163)) (node (lf 5570224147) (lf 67623924949019) (lf 127558852591782) (lf 126454307012636)) (node (lf 1286173) (lf 1630403) (lf 132507057856721) (lf 138550679928886)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 68727732084829) (lf 15704342624))) (node (node (lf 2885902347) (lf 133602945163411) (lf 14161633435) (lf 83572547584016)) (node (lf 1243039678521843730) (lf 35738222026781) (lf 1925227) (lf 827422)) (node (lf 18144022470681) (lf 47833655336967) (lf 549502933931933746) (lf 12885540928)) (node (lf 1053944579064422538) (lf 62128917192781) (lf 139104597409980) (lf 131957099724906))) (node (node (lf 1171471) (lf 101717107859607) (lf 139103053652125) (lf 131951059927056)) (node (lf 100615582834835) (lf 139101174472861) (lf 68726792233005) (lf 16107044899)) (node (lf 53328528744465) (lf 14027399367) (lf 16712114419) (lf 1597541)) (node (lf 4058562945234340462606) (lf 1089987672217763986) (lf 3195173) (lf 4058562945234340462606))) (node (node (lf 88520417992845) (lf 11511308769138242289688) (lf 860261) (lf 128653061865496)) (node (lf 7969822190145161576596) (lf 292768064666533920) (lf 7449960495) (lf 133052584837166)) (node (lf 30239724199943) (lf 6241755211) (lf 136905641238745) (lf 15435874382)) (node (lf 35737416622097) (lf 48384350765078) (lf 3350935) (lf 35737416622097))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f4e32b82030de9 0x1f56101820f0dd5 0x1f5432382010c99 0xee427b83a48fab) (w 0x13d427b877e8faf 0x1f6e1b383368fb3 0x1f763db84f90df1 0x1f7427a85030df9)) (q (w 0x1f7e03081da8fbb 0x12423f0c1ff0605 0x12943d247e38302 0x11d424c47e58f3a) (w 0x1fa625285768fcf 0x1fae17382e50dcd 0x11aa3f6c2710af5 0xf1c32d47ef82a2))) (q (q (w 0xf1c32147f18f6e 0x9c412b47f38d8a 0xc9426747f585ca 0x9ac13247f78642) (w 0x1fee0b1846a8ff3 0x7ba3f6c7ed0e31 0x6040ec47fd8366 0x20060d282b68fff)) (q (w 0x200e070818704cd 0xaca402c3ad08d5 0x8041814807847a 0x202e15f86a29013) (w 0x203635681b30d61 0x15da407c26b0af5 0x57c23548118946 0xbb43754813878e)))) (q (q (q (w 0x1c1c17986b2902b 0x13cc27d87b6902f 0x206e0d681da9033 0x20760a8814d0cad) (w 0x207e17382e30dd1 0x146a410c40d08d5 0x15d6181846b0aea 0x17ca411c2410021)) (q (w 0x5e411585dd0c72 0x17ce16082fc8457 0x15f2412c4a5091d 0x1342694827894a) (w 0x138c293482983d6 0x4de16f81369057 0x1532416c1890935 0x138c267482f8ab6))) (q (q (w 0x20ce17483009063 0x4241ac4b70b09 0xb8c18048378eb2 0x20ee17586b09073) (w 0x20f608881150021 0x20fe39582d90f4d 0x210608b87251079 0x42421c7770021)) (q (w 0x1d7400848458e7a 0x21263928010908f 0xca4425c5d70c15 0x3c08e484d8bce) (w 0xbbc359411d801a 0x2ac075484f85c6 0x214e385801090a3 0x1d0438782710f2d))))) (q (q (q (q (w 0x215e0c4826890ab 0x1c7242cc457066d 0x216e388870f081a 0x1c443a182710f49) (w 0x17dc31d85de90bb 0xb3c38245f782f2 0x21862c785b090bf 0x178c11685d10be9)) (q (w 0x218e30083288ba3 0x219636284f70d71 0x175e0bc85d70bcd 0x1aba2f3c04903dd) (w 0x156c2c4486785ca 0x21ae2af858890d3 0xaca436c2d30569 0x1baa437c2b5009e))) (q (q (w 0x6cc269487185e2 0x1d0c172871090e7 0x21de10a830c90eb 0x1a0243cc55b0a95) (w 0x11d4268487b8a36 0x1ef425887ca90fb 0x22062ad858490ff 0x220e3c984b10f1d)) (q (w 0x221637c84b10df9 0x1bca443c24504c5 0xbbc37448898802 0xbb4358488b8d5a) (w 0x221a176c88b05ea 0x13cc36148878312 0x62424f488d8d8a 0x22460c481ee911f)))) (q (q (q (w 0x224e36085010d71 0x225635c84fd0d85 0x164c363823d0d61 0x1aa244bc6cb0b1e) (w 0x172a44cc2c1057e 0xafc39a489b8b1e 0x141439f489d8d4a 0xb9c356489f8dd6)) (q (w 0xbd437548a18d66 0x1282450c8a105d2 0x1b12451c31f064a 0xc0a412c6c1104a) (w 0x13d441248a585d2 0x1de2412c6c10d8a 0x2192453c4010752 0x9f2454c8930962))) (q (q (w 0x22ae3d8827d8bee 0x179e0d885e7056d 0x1e3a456c6ef0021 0x42457c7790a02) (w 0x11bc36148b18eaa 0x116409948b38d8e 0x209641286c8916b 0x77245bc1b103d5)) (q (w 0xda425d48b985ea 0x1efa45dc52b0a52 0xaca45ec4fb09ea 0x99245fc2cf045e) (w 0x14b2460c0df0476 0x1c02461c36706d6 0x1e7a462c6f3081a 0x15ea463c6f509fe)))))) (q (q (q (q (q (w 0x34c12d48c98aa6 0x233616682fe9197 0xa92467c4130af5 0x12c04848d1844e) (w 0x136426248d3808a 0x235e11d82b491ab 0x16b246cc41d0af5 0x89c29f48db89b2)) (q (w 0x90c12582b491bb 0x238616385b291bf 0xae2471c1a503bd 0x18e42e648e58376) (w 0x239e0bc80030bba 0x1b22474c4a30af1 0xaec15a48eb8aa6 0x23be0f8852a91db))) (q (q (w 0x1b2a478c1f103b9 0x173400148eb91d6 0x88c12e45cd8b9e 0x23ce1e385188b9f) (w 0x16ca46cc27511b1 0x15442d748f589b2 0x23e611382a291ef 0xc0247dc26f04b5)) (q (w 0x88c12c48fd83e2 0x240615d82fe91ff 0x5ec12d4903856a 0x241e0f88302920b) (w 0x242613782710d09 0x242e39b81ad0e01 0x243637382710dd5 0x15ea400c2bb1001)))) (q (q (q (w 0x13426a490f84ea 0x9c418149118096 0x245627184d09227 0x170248bc2bf05fd) (w 0x146a48cc5510576 0x138c2de491b878e 0x247e13886b2923b 0x248639e82710ee5)) (q (w 0x77242cc45310b1 0x33c12c49238302 0x1b12493c275124b 0x9442de4929842a) (w 0xfb41ef492b8b86 0x24be26b85c2925b 0xc02498c4b30a4d 0x18e430a49338576))) (q (q (w 0x15ea300c6010c2b 0x18e430849358aa2 0x24de2a987888c23 0x170249cc4a30af9) (w 0x159c2e0493b85a6 0x24fe0f88518927b 0x250637e81ff0cbd 0x25024a1c4130af9)) (q (w 0x25024a2c1cf0402 0x6b40ec49418faa 0x252613a874e928f 0x1a4a4a5c4d90a31) (w 0x12ec293494d858e 0x25461118268929f 0x254e2c2824d0b15 0x12324aac06503b5))))) (q (q (q (q (w 0x14524abc4a30302 0x12e42c24959894a 0x25760da81ee92b7 0xc424afc6750021) (w 0x1e124b0c3130496 0x89447349638a9a 0x239e11e8268844b 0x7724b2c4a50a35)) (q (w 0xae24b3c6550406 0x21340bc4969847a 0x25ae2a885b0909b 0x16f24b6c2bb0b85) (w 0x156c2de496f87e2 0x25ce1b0834e92e3 0x20e24bac3c708d5 0x171c17f4977857e))) (q (q (w 0x25ee207846692f3 0x1b9c380890d04b1 0x14cc2e8817892fb 0xe3c26384ec8ba3) (w 0x119a4bfc5bd0a92 0x8f42a749818886 0x261611882649307 0x261e1b4835f093d)) (q (w 0xa9a4c4c4750a91 0x92c2c4498b8212 0x13dc1dc83a6931b 0x2646258852c931f) (w 0x14b24c9c167061d 0xc0c2be81f10946 0x944159499584f6 0xeec23549978492)))) (q (q (q (w 0x266e20e857c9333 0x103c200499d894a 0x504333499f81a2 0x14142e549a18c7e) (w 0x269627384ce9347 0x144a4d3c23d0a95 0xde426a49a98772 0x26b62b285489357)) (q (w 0x34c20049af88ea 0x26ce1dd83a69363 0x16224dac2bb056d 0x37420049b78486) (w 0x26ee25289a89373 0x14a4dec9b90d59 0x6dc4b449bf80ae 0x270e1da846a9383))) (q (q (w 0x122a4e2c41d08cd 0x51434649c78946 0x272e4cf86ac9393 0x10024e6c14b0cd5) (w 0x113423349cf8682 0x274e28085ca93a3 0x1bc41a089cb0de9 0x26dc210866b0de6)) (q (w 0x272e37c855d0a9a 0x15324eac2d11325 0xca24ebc23d0aca 0x27661d7860b8c16) (w 0x1c0c4edc5930b95 0x8cc2a649dd8ac2 0x1ba417689dd13bf 0x1bc428086e713ae))))))) (q (q (q (q (q (q (w 0x27764e4846693af 0xd0446289bd13ad 0x272c37a86f10de6 0xbcc37349bd8df2) (w 0x27864dc86e693af 0x26f24f1c02b0935 0x11b426a49af935e 0x24961798924937b)) (q (w 0x11a24f2c16105fd 0x14044dd49e7875a 0x27a6252848a9377 0x119a4f5c28d0625) (w 0xeb423249ed82c2 0x27c6145858893df 0x1ba24f9c26b0af1 0x104c48749f593b6))) (q (q (w 0x27e615881b893ef 0x16b24fdc4050b15 0xa413345ad8aa2 0xee428c49fd8056) (w 0x2806251851293ff 0x64a501c40508cd 0x28161318265004e 0x27e2503c0d10801)) (q (w 0x27e62a784d5009e 0x8f437482ed13b5 0x256c20289b90dce 0x1bcc35687dd0a8a) (w 0x282e2af854c9413 0x27e44dd87011412 0x1bcc37a86f10682 0xe641c784d70882)))) (q (q (q (w 0x1be427387030dfa 0x1bbc4d7833709ca 0x1524124854e935f 0x26bc504c47513f3) (w 0x28361a083fc935f 0x11a2507c55f12b5 0x10141fe4a11828a 0x101450788c49427)) (q (w 0xf3c378834107fa 0x285637986f9135e 0x1bd250bc3d9066d 0x8644f54a15942a) (w 0x52c37586470cd6 0x286609e8151029e 0x285a50dc8a10b95 0x1bbc50a8a1789ca))) (q (q (w 0xee42324a15935e 0x12840148268943b 0x157c119854a943f 0x288e4c685c09443) (w 0x1262302c6050651 0x135c1fe83391402 0x26bc50a8475079e 0x19aa500c3b909ee)) (q (w 0x103c4358a258522 0x1bd43788a01080a 0xd3a500c6fd0de6 0x289e24c849b0056) (w 0xff2514c4bd0931 0x26bc1e786f3118a 0x11d45008a290672 0x1612500c6f5142a))))) (q (q (q (q (w 0x285c5004a158962 0x119a4d7c9af0dde 0x21644b84a01828a 0x282e11e8a0a942f) (w 0x157c4ef4a2b85da 0x10042028a0e93bf 0x283e37c834101ba 0x1b9c5158a0b13e9)) (q (w 0x1f7437886ad141e 0x287437849f58de6 0x256c22184050dea 0x27d4381855b12e2) (w 0xca24adc6fd135e 0x212c2f646098c12 0xd0424545ed8652 0x133c378846d1097))) (q (q (w 0x1c0425286f306ea 0x26bc37e87dd12b6 0x1f7637783370df2 0x12ba4adc3c90a55) (w 0x66e24584910336 0x149a257c063074d 0x18c1d449c7938e 0xeb41e4864713eb)) (q (w 0x1ab41a08501138e 0x133c23686f30de2 0x180419449c786ea 0xcdc4e387dc8c03) (w 0x1f7637c89af0dde 0x1f5a4e3c0dd04b1 0x14044254a0b8682 0x272e4e587dc9097)))) (q (q (q (w 0x16f2507c4db0a25 0x694151445388a6 0x275e4eb86ac9457 0x28744dd85a70fd1) (w 0x8cc06e86e68b4f 0x1bd446286ad0802 0x1bcc37c86f10682 0x11aa3f4c9cb0a9a)) (q (w 0x28be3568a2d9432 0x169c37e894f075a 0x1bd446286f90de2 0x1c043f485610e06) (w 0x169e4e589af0fba 0x11a23eeca110d19 0xaec18647e98886 0x272e16882b4929f))) (q (q (w 0xcda508c4a30a51 0x23144084a3186ea 0x157438086ef144e 0x11d42a485510dea) (w 0x133c3778a310b4e 0x169e2d389af08ea 0xbfa519c4b10a4d 0x9bc1814a3584f6)) (q (w 0x9940138262946f 0x28ee14485889473 0xd3223cc32508f1 0xc7c1a7434d863e) (w 0xf7e19183de869f 0x25021bdc32106f5 0xc8c496494185ee 0x25ce18f8972925b)))))) (q (q (q (q (q (w 0x12aa0d7c173035d 0x120c2ac44ab88fe 0xdce18c83728ab3 0x155a256c47f0959) (w 0x5d411645578906 0x60e0b88182845b 0xf5a270c48109c1 0x5c40c243d78636)) (q (w 0x61618b834882e3 0x11ca1a4c17708e1 0xb8c2f9417782ee 0x8ae0ba822a88e3) (w 0x22aa182c305110d 0x120c2e844738dc6 0xbae175825c8ba3 0x262a2f9c2f304b1))) (q (q (w 0x103c4d8488785de 0x174e2e980029157 0x5e2001c5d50005 0x177c0bc45d58bba) (w 0x177e2f081788bbb 0x5e22f0c5e302f1 0x180c19441798bca 0xca630383288bc7)) (q (w 0x18822cdc63d0b35 0x18e430645e58c72 0x17a631c85e88c07 0x178a2eec63b0bb9) (w 0x18dc2ef45e38c76 0x181631b86048bbf 0x1782303c62f0c45 0x18bc19445e18c5e)))) (q (q (q (w 0x183630f861c8653 0x18222e9c61f0ba5 0x17fc2ed46098c3e 0x17f62ff85fc8bb7) (w 0xd22001c5ff0005 0xc740bb4349863a 0xd2623e834882ef 0x11da0bbc47d02ed)) (q (w 0xc94008447d864a 0x187636980108bff 0x4218ac3150021 0x1adc008461f8ebe) (w 0x188e3b180108c43 0x42317c76f0021 0x1a5400846378ed6 0x18ee3b980108c73))) (q (q (w 0x4231ec7670021 0x5d42e846958ca2 0x1d7e0a789988ba3 0x102620884090c11) (w 0x20e24c5c04f0375 0x3741ff4a3d8582 0x10262048178947f 0xfb62a583ed0a9d)) (q (w 0x172a520c0dd0be5 0x13bc2934a4389fa 0x291e2c885ca948b 0x2852524c2cb0bad) (w 0xef4257455d8aba 0x292e0c68266895f 0x14aa526c2cd0601 0x6944cb4a4f920e))))) (q (q (q (q (w 0x294e24a826294a3 0x88c3fc4a558b0e 0x12c447e852c8ff3 0x98c0c688ac94af) (w 0x170a52cc23d0236 0x9ac4a74a5b85a6 0x29762cc85ca929f 0xffa52fc3cf07fd)) (q (w 0x135c2954a6181a2 0x299626b851294c7 0x24fa533c41314c1 0x135c267493f89ae) (w 0x29ae53285bc94d3 0x172a536c0230021 0x18243144a6f89ee 0x29ce50686f894e3))) (q (q (w 0x246617f89190af5 0x138627086090c59 0x18b62ee86270955 0x172a53ac3cf07f9) (w 0x29bc37e4a778b2a 0x29ee2cb85ca94f3 0x136e26e84db1099 0x233226ec21f0625)) (q (w 0x159c2de4a7d84d6 0x2a062588a2694ff 0xc3a541c2230569 0x1bac33582df050e) (w 0x133a542c1510296 0x5742334a87871a 0x2a2e0d184aa9513 0x117622e845f066d)))) (q (q (q (w 0x1bac16f8a8d8b86 0x1bbc0a281510d1a 0xfbc4b74a8f88d6 0x2a46259849892df) (w 0x1ab2549c2490569 0x8641884a199432 0x191c34682df152b 0x5840af81570dd6)) (q (w 0x2a143464647827a 0x149a542c13d028a 0x14a254bc36306be 0x99254cc52b06d2) (w 0x8642964a9b8506 0x2a7e23a84ce953b 0x152a550c5590aed 0x2a961198aa38ac6))) (q (q (w 0xe92553c13d08d5 0xa554c38106fe 0xea41d2803d002a 0x100404f83d6802b) (w 0x12cc3f3409f87fa 0xe3c1bd4aab935e 0x2abe271892a955b 0x2aac19c8a7513f1)) (q (w 0x1bec23a88c50de6 0x180404f4ab189fa 0xcdc1ec85a68c03 0xd2c4564ab38dde) (w 0x27e43f383dd156b 0x1441ba8ab30966 0x11d4558887d153e 0x1c0a558c4fd0df6)))))))) (q (q (q (q (q (q (q (w 0x2ae62218ab7955e 0x2a2e2bb8a8b0af5 0x1bdc55dc5e30c4e 0x154c22485070dda) (w 0x2afe2638440957b 0x2af41da88c5145d 0x2ae438086ff118a 0x172c27e86fb1562)) (q (w 0x2ada517c9d30df2 0x13f437d8a2f088a 0x1142517c4430b96 0x29e2302c6050c36) (w 0x154c55d461b945e 0x13941ba84ce945f 0xe9401e83729563 0xf441fe4abd8752))) (q (q (w 0xe8c1da83af145e 0x2adc517c4650a02 0x1bb437b84fd0df6 0x1bcc2e586fd0e02) (w 0x20aa55bc61b14de 0x1c0c42c84b313de 0x13f451786f90df6 0x1bb437b86ef0a02)) (q (w 0x29bc37e86f30e02 0x27be2e58ab70c36 0x2822315c5d70c55 0x1bec37983a314ea) (w 0x1be44f786ff09fa 0xdd455949ef8a02 0x2aac2598a9f145f 0x27bc2324ab78fce)))) (q (q (q (w 0xce453a461b8c36 0x186e30d85ca93df 0x236a560c15105fd 0x231430d48db8aa6) (w 0x12cc42c892a8c37 0x138c37783ad1056 0x1bec2c78ab89587 0x119430d86ff0b2a)) (q (w 0x163c38188c51586 0x186c37f85950df6 0xb4c14689929573 0x1fbc0a286eb0d1a) (w 0xde42204ac388d6 0x2b0c3814ac58236 0xee42cb86e90b1e 0x2b262648498958f))) (q (q (w 0x186c37f88c5158d 0x2b1e55c86fd0d5a 0x2b2e1dc814b08d5 0x1bf45658ac70cd5) (w 0x2ae635688c51572 0x138c267842f1255 0x2b1e23c83b90dfa 0x1bf45658ac30cd5)) (q (w 0x1ab455c8ac7145a 0x1ba42c78703118a 0x1bfc2ca86fb0b2e 0x14c41ff4ab98c36) (w 0x2b3621b82b4958f 0x13544d781b71569 0x2aca567c475153e 0x2b3c1ba8379156a))))) (q (q (q (q (w 0x28242c983dd0dd2 0x2ad655b8aaf0e06 0x2a7c4d7833109e1 0x2ad45048439159f) (w 0x1a32568c61b1572 0x4f40a286eb026e 0x6e4022846b0fde 0x282421c843b09aa)) (q (w 0x4de1dc84750d5a 0x1ab42358ac31399 0x1bf456883b9026e 0x2ae4462861b156a) (w 0x2a7c5558ace826f 0x1bcc504843313de 0xd8c24d49cd918a 0x10bc54f43638942))) (q (q (w 0x2aae23a85490b6e 0x135c25189a90df9 0x27bc54f87e7156e 0x4dc4e68aab0866) (w 0x2314379861b0b8a 0xee423541379572 0x273621e88e48867 0x110408c880f14b1)) (q (w 0x8f42a68551139a 0x88c169897c901f 0xdec1c789cd0b86 0x153415685c092fb) (w 0xebc1f18abb0aa2 0xffc2358467076a 0x110408b868d028a 0x203c37380dd12fa)))) (q (q (q (w 0x1c0c24286ed0dee 0x1bec2cc86e90b22 0x231455c81370d5a 0x141c380861b0de6) (w 0x1bac4868978901f 0x8f415d82d31432 0x110402882b9056e 0x1644381880f0236)) (q (w 0x4dc37d85990dd2 0x1c06380861b1572 0xdec198838f151d 0x1bf41dc86ad118a) (w 0x45c4e4846a901f 0x1644381880f0882 0x1ab437d85990dd2 0xee430d88c5026e))) (q (q (w 0x25fa407c7010dfa 0x203c08d84410ac6 0x16443818ab90e02 0x4dc37d85990dd2) (w 0xb4c15b47018c36 0x243616b82b4901f 0x28fc373497d847a 0xf3c21d86ad12fa)) (q (w 0x2ae446286f30e02 0x166437485910e06 0x1c0630d81370df6 0x110c4628a010d59) (w 0x1c0c380845b0d1a 0x186c09b86fb0b22 0x1c0613582fe826f 0xee437e85631239)))))) (q (q (q (q (q (w 0x11ac54289e092fb 0x1c0c37d86ad12fa 0xd0437485930b32 0x934502497d8df2) (w 0x4dc4be823d0a9a 0x186c37988c51572 0xd0446286ad13c2 0x25f637981370df2)) (q (w 0x9444bfc1170569 0xcc4199854d08c2 0x1bec37485a7047a 0x278438185910b26) (w 0x2772230c8c50de6 0x110c356846108b6 0x2ae4462861b12fa 0x1bcc09b86f90682))) (q (q (w 0x4dc37c834114ea 0xada09bc8c50de6 0x20aa230c2b9048a 0x152a30dc36706d6) (w 0xada4bec563046e 0x15cc2d849c98226 0x273627884ce8ae7 0x29121d8c3b1141d)) (q (w 0x24aa4eec3310966 0x8f413149e189d2 0x283e259882a93df 0x11a209bc1370de9) (w 0x115419b4a19889a 0x8641894a4588b2 0x279e4f38a5694b3 0x6be2ef85ef035d)))) (q (q (q (w 0x218a2efc3b908d1 0x184655e85ef8c22 0x20aa52bc9d30df1 0xeb41dc86fd096e) (w 0x29c653884ac950b 0x14aa547c2890619 0xac0c74aab8432 0x99a55ac49b0932)) (q (w 0x11aa55bc2690486 0x10142c44ab9880a 0xf5406b8402957b 0x2b0e20287ee87ab) (w 0x29e4568c4b112a5 0xd845134ad3826e 0x108419b4ad58932 0x3443358ad78846))) (q (q (w 0xe8c29384e51112 0x101437986ef075a 0x101451648898962 0x28b444485ca945b) (w 0x2b4c53c81370dea 0xa4c18948898d5a 0x22264448a56945b 0x1f6e1f783930fb5)) (q (w 0x162a52bc4b712a5 0x2a143ee4a798526 0x1f76221885908b6 0x1bea569c4b115a9) (w 0x29aa444c8891486 0x161a535c4a30afe 0x66a56cc569050a 0x26920cdc6090c52))))) (q (q (q (q (w 0xb5c2e049a586ea 0x25256ec56915b7 0x2b7409b405d80ba 0x163c2cb87030dd2) (w 0x1bd437787dd0dfe 0x1c0c2ca86fb0d5a 0x4dc37f88890b1e 0x2b7e1b489528fbb)) (q (w 0x9a2534c37114d1 0xeb44c84ae18476 0x2b96142858895c7 0xb54573c22f0569) (w 0x2bae251882a95d3 0x221628084f71109 0x3ba249c493099d 0xa44b940bf817e))) (q (q (w 0x1bbc23a8ad481df 0x2bbe2af8ae495db 0x28be25a8a2f159d 0x285a567c3dd0a9d) (w 0x144a578c6ef135e 0x279a579c3b909b2 0xd9c4ee4af58582 0x2bde26b85be93bb)) (q (w 0xee41258a650b7d 0x2bee2af858695f3 0x1bf44b883b914c9 0x128c1b584b110b2) (w 0x3845254a658dde 0x1bf41dc8a6a9497 0x8f415a4a6b8962 0x1bec2c88a4295fb)))) (q (q (q (w 0xdd454f8a7295ff 0x169c4d78ab3079e 0x26bc52386fa935f 0x101409b836b110a) (w 0x1ab2539c6f30fba 0x169c211866b140e 0xd042028a75080a 0x4dc5398aed0df2)) (q (w 0x1532539c6f30fba 0x2bfa576c55f046e 0x1702539c70314e6 0x11942218aff8496) (w 0x2bc41b58a850b0e 0x4dc2ad84050dea 0x2892542c7dd14e6 0x119c1dc86fd0c8e))) (q (q (w 0x1bd4532858708ca 0x1f74539855b080a 0x2a1437d84fd026e 0x289612585868c8f) (w 0x191c22185c114d6 0x1bec27e855b0dea 0x4dc3ee8a73150a 0xd0453a85488c8f)) (q (w 0x1bcc32386f908ee 0x1014539855b150a 0x191e09b87dd0dde 0x1bec23a8aef1569) (w 0x140427e88850df2 0x101c1d8861094cb 0x1be41a08a1d0816 0x1bdc28383b9145e))))))) (q (q (q (q (q (q (w 0x128c53287030dda 0x16221d8c6fb0de6 0x150c33586118522 0x26bc2d38ab1081e) (w 0x150e37984b71566 0xee41d885a30a25 0x299425185430dfa 0xec638185910df6)) (q (w 0xec42a1c55f0b09 0x1f7437a86471112 0x2be437a43b1826e 0x161444284a30b12) (w 0xec43ee86470ab6 0x92c2df45a7826e 0x25c237bc4e30cd7 0xf6442c833709d2))) (q (q (w 0x1bdc23b85490df3 0x169c37e84b1096e 0x156c2c485850dde 0x4dc3ee86470762) (w 0xec62728336826f 0x64a2d3c56b0b11 0xa2c55a46478962 0x29fc19b46ef8b16)) (q (w 0x25bc21246f790b2 0x204237dc4e30c36 0x154c43047dd8aa6 0x81c10585d690c3) (w 0x222616982b2910b 0xc3425181f10a29 0x18cc2ab49af8b0e 0x46c4e04a1d8c12)))) (q (q (q (w 0x29961ec8548945f 0x138c30d896f066d 0x29ae19c840092df 0x15da539c4b10ddd) (w 0xdac5144a758aa6 0x18cc5504a7f8932 0x88c1314a858c12 0x4de09b86f09543)) (q (w 0x161a559c5690b11 0x15a42df4af1851e 0x2c06147830c95f3 0x16f4581c7db0b09) (w 0x2c1e2b185c0960b 0x149a584c5630b7d 0xbaa585c3370732 0x15fc29342eb844e))) (q (q (w 0x2862586c4e90b7a 0x7c41864b0f878e 0x2c4e16882ec9623 0xc4a58ac2cf05d9) (w 0x9442c34aa7954e 0x2c6658a8136962f 0x123258dc3b90de1 0xa043734b1d88da)) (q (w 0x2c7e356813705e6 0x11a21c8c39100b5 0x2c541874b21878e 0x2c6c2344b15826e) (w 0x128c28d4b1b827a 0x2c5458d86fc9647 0x87c1864b1b8dea 0x1a340b48b13164b))))) (q (q (q (q (w 0x4dc58a8b1b089a 0x1a3658f86f50e06 0x2c4e01380af0021 0x2c5638b84fd0e19) (w 0xada58dc1b509a5 0x27443474b1f8362 0x2ca6207846a964f 0x15d2595c27b0e39)) (q (w 0x6cc15c4b2d8772 0x2cc620e846a965f 0x25d2599c47509a9 0x12a426d4b35883a) (w 0x13cc4a544a7894e 0x252e2c987048953 0x1c5a47ac59111e9 0x23f40f54b378b22))) (q (q (w 0x2cee10083009673 0x2cf6085810d0005 0x2cfe0f981f90ba9 0x2d060f981f902f1) (w 0x19225a1c9990e19 0x230c10b84650776 0x1c4428286e7080a 0x175a5a2c4f70e32)) (q (w 0x45c15b4b4784f2 0x19240b089989693 0x230c10a82170e0e 0x1c2c56b866d0e22) (w 0x13dc38c8331080a 0x2aea5a5c5050dce 0x13dc2808449088a 0x101438987090e22)))) (q (q (q (w 0x1c742a98b4506a2 0x1c64415871f1696 0x1f9c38d836709ee 0x140438a84fd0e2e) (w 0xd46386836b06c2 0x85c55dc75f0c91 0x1c442028991168b 0x1b9c28087150d5e)) (q (w 0x14b25a5c70d0a0a 0x1b9c3578711168a 0x154c408870d0a0a 0x1c6c2028b4b0e3a) (w 0x11e4543891c9023 0x25bc37d84b10afe 0x204438f882b09c6 0x1c32408cb150e16))) (q (q (w 0xfac2a44a878a02 0x2ac419b8b4b87e2 0x2a1c38a4b4d88ea 0xd443858b4d150f) (w 0x1c32408c811162a 0x2046408871909ee 0x14a5a6c06f03d9 0x7842944053836a)) (q (w 0x12c42124b4f893e 0xe541c584d3169e 0x1c544088351066a 0x1b9c27b87190a02) (w 0x1f7438d4b4f8a0a 0x140438a8a9f0a52 0x1c6428286e7042e 0x147c56447dd89ee)))))) (q (q (q (q (q (w 0x1c6428087150fba 0x44422047dd89ee 0x1194564c44d0d1e 0x7ac036806f10a6) (w 0x1b9c10b83ad0fba 0x1f7627b87190a0a 0x5443828ac915e9 0x1c1c15988530d5e)) (q (w 0xa3c125824300da 0x14a40c584c903d6 0x12c42c38499093e 0x1c7c10b87dd0e3a) (w 0x101448e8711079a 0x1c5440887db0b92 0x1b9c27b87190a02 0xcdc1f583f10a0a))) (q (q (w 0x1f763858351169e 0xeb4564c46b0e21 0x4d25a8c4051022 0x544347870705b6) (w 0x1abc5a8813d028a 0x1f741f98711087a 0x1f6c1a88b4f066e 0x7aa1f9c70b1022)) (q (w 0x6cc15b47dd842e 0x2d3e3fd87069023 0x2d2a5a8c1ff1479 0xfcc3864b5388ea) (w 0x9142e043f3962a 0x2d5e0de81ee96ab 0x19225acc2e10b81 0xeb41e48215169e)))) (q (q (q (w 0x10142728a330a52 0x12c438885050dce 0x13dc38c85010e2a 0x2d3e38684fd0e2e) (w 0xf345adc21703d9 0x28cc26481ee96bb 0x289c012802b16ba 0x1c2c2588b4f069e)) (q (w 0x13f438b83f306a2 0x13dc38c85010e2a 0xae38685050dce 0x1c1c32483bb0ff5) (w 0x14b43fdc215042e 0x1b9c27b8719080a 0x2b0a5a7c70d0a0a 0x9ac5534ac3875a))) (q (q (w 0x154c56187070af6 0x1c542028b530e36 0x1c7c015871d0a02 0xcdc1f783f1123a) (w 0xeb427e87170e16 0xd445a783cd042e 0x13dc38c85050dce 0x25ca015c6af0e1a)) (q (w 0x125c0f68351804a 0xfcc202802b0ff6 0x13dc38c85010e2a 0xae38685050dce) (w 0x13dc38c84e50a55 0x1b9c3fd84fd0e2e 0x125e27b87190a0a 0xe2c3fd84930a51))))) (q (q (q (q (w 0xac27283f3092e 0x13dc38c85050dce 0x13f438b85010e2a 0xae38884050e1a) (w 0xaca1f9c13d1301 0xccc2154493846e 0xa3418744298852 0xad224bc2db0857)) (q (w 0xb6c18742418482 0x2a9e17485ca8ff7 0xcda561c4f1153d 0x2d4c56a8b4f86d6) (w 0x208c5674b5d88ea 0x152a5afc70b10a6 0x2d8e11b8b618abe 0x2d9615b80b10565))) (q (q (w 0x163c395823d0f45 0x56c3444b678b26 0x2dae0d684c496d3 0x12825b6c17b0941) (w 0x2b40084905920a 0x2dc6237849096df 0x1ca25b9c18904cd 0x2dd615d82c1056a)) (q (w 0x12825bbc17b04b9 0x5644bb4b79831e 0x2dee0dc84d482b3 0xc0a5bec45b0d2d) (w 0x116c34c4b7f90aa 0x2e0e0c086229703 0x2e162c584a30a29 0x12325c3c201146d)))) (q (q (q (w 0x1940ee4b898946 0x8c01284a09717 0x2a860bd8aa0971b 0x21325c7c1810f39) (w 0x7fc1804b918596 0xec646183b09727 0x14fa4a8c17b12a1 0x2d3c2c34b9588de)) (q (w 0x9142df4b978486 0x90c2c34b9989ce 0x2e641918b969737 0x2d2c2ad854b0a92) (w 0x2e662ad854b136e 0x2e76268838f09a9 0x2e7e032806b0c85 0x2e7c35c80610ca5))) (q (q (w 0x2e861de851a973f 0x1fae3f588710e0d 0x1aba438c36b0971 0x1c425d1c2f505e2) (w 0x8044524b8f971e 0x1acc0a7864c974b 0x21c45cd4ba78e86 0x25cc5bc4ba98a96)) (q (w 0x1a5a4b9c1b9000a 0x2eae39386b90212 0x1a8a4d4c4f71351 0x2eb639986c50212) (w 0x2ebe3c589b90d79 0x1e245d8c9d10d2d 0x28fc3624bb39352 0x128c5d78bb31106))))))))) (q (q (q (q (q (q (q (q (w 0x1c644d48710975f 0x3ec09e8baf0e1a 0x128419c8029003e 0x25cc0da80110316) (w 0x91411b82470272 0xcc42518583084e 0x135456a84d7073a 0x10ec2168a9f1586)) (q (w 0xc8c5cc84850872 0x152c2a480b5079e 0x7e5d48b4b080a 0x2d2c00f8ab1172d) (w 0x7e2a585490646 0x1b0435c8a0b0d79 0x26da4b9c6bb0d8a 0xeaa00fc54b003e))) (q (q (w 0x5743444b978682 0x2e7427884d09753 0x1cfc03586b2975f 0x1984109874c9767) (w 0x135c2218a5a976b 0x2ee61798710976f 0x188241dc83b0d5d 0x7a4011804916ca)) (q (w 0x29b25ddc2b703d6 0x29b60f581e90092 0x2ef617982ef0e09 0x2e8c4eb4bbf9076) (w 0xadc5b28a6c93af 0x205c17488669747 0x61c0708268902f 0x2f06126854a90cf)))) (q (q (q (w 0xae45e1c11914d9 0xa341418816978b 0x2f261ca84ee978f 0x11a25e5c5290a5a) (w 0x2f3e2268bcd8776 0xd3a40ac8150e41 0x11d42504bd186c6 0x1d1c1a0874097a7)) (q (w 0x2f5e23a849a97ab 0x12825ecc24b0565 0xeec4104bdb8672 0x2f661218bd897bb) (w 0x2f7e1dd83c70f05 0x266240ac81f1029 0x138c294481f883a 0x2f8e2be87a497c3))) (q (q (w 0x2f9637a82f10e21 0x1bf249bc9370f09 0x1bca37ec71905e2 0x16fa5f3c70f05e2) (w 0x1941d44be98ab6 0x2fb61a0871497d7 0xc3a5f7c4e30375 0xe642764bf1859e)) (q (w 0x17042df81b317e7 0xaca5fac24d17b2 0x217c1874bf785ae 0x2fe63368bc710bf) (w 0x205c3348bc717e1 0x2fec1798bf897f7 0x18825fcc295102e 0xc3a5fdc85305e6))))) (q (q (q (q (w 0x13525fec2cf17b2 0xb9438f4bff8366 0xb943264c018ea2 0x2ee435e4c038c92) (w 0x1c6417986c49773 0x301e23684c4980b 0x1702604c3dd0a99 0x9345f9c5bf17e6)) (q (w 0x205c14a885e9817 0x2cd4388485f85e6 0x1924147871d17f2 0x205c10a8c050426) (w 0x84c324814713ae 0x217c1798bf913ae 0x205c1678311102e 0x7a40d98bca90bf))) (q (q (w 0xb3c5fa830e966b 0x171c6038bc097eb 0x2fe636584d90b92 0x2ee4603c44d0d11) (w 0x2fe436388db022e 0x237c36486cb0b8e 0x2fd40d2828f0486 0x3014167830f0d86)) (q (w 0x217c4eb8817042a 0xb3c18782430566 0x203415948db902e 0xa54187824311b6) (w 0x275c167885f039e 0x62c0f648db902e 0xb3c1884bf9971a 0x7b246dc81711b6)))) (q (q (q (w 0x2dbc606c021004e 0x30461338263181f 0x1622609c8590b85 0x146a438c58710e2) (w 0xcd41e64c1589f2 0x265c02782b4982f 0x6f260cc24904a2 0x256260dc1ed0096)) (q (w 0x2d2260ec5030402 0xb4c1864c1f85b2 0x308e25885289843 0x30962b482d70b7d) (w 0x14b4613c4b710b1 0x2c0a614cadd0d6e 0x1aca581c6b70a3e 0x2b5c147866913da))) (q (q (w 0x1adc2c28587080a 0x148435e84430ad2 0x30941cc8b031852 0x1612581c56915ba) (w 0x245c3444c298ad2 0x1af40b085c108ba 0xa44359884f0cd2 0x1adc135824b051e)) (q (w 0x16fa615c4b70ad2 0x30ac2c44c2d89c6 0x2c0c35885691852 0x9dc19e884c9857) (w 0x131417f848b0352 0x55423584670702 0xb7445986890d66 0x17045a582bb05c2)))))) (q (q (q (q (q (w 0xcdc35d866907c2 0x16f426b84e915ae 0x101435f86b50d56 0x11dc25b86bd0946) (w 0x1b0c27d85990d6e 0x12c4360857f123a 0x213c16e887682ab 0x21640aa41a985da)) (q (w 0x1adc25b85830352 0x5566158b030d62 0x101423bc9ed0d79 0x19a414786b30886) (w 0x30ac2b485870522 0x28942e0458382aa 0x5542c18a258ad2 0x1acc0ae8a3482ab))) (q (q (w 0xb8416e81a90d12 0x17042c1c2bb0496 0x160c3584b038d62 0x110c20989ec8b07) (w 0x57c54a86429697 0x110c3348467027a 0x20ec14081a89857 0x2d2c61586b28353)) (q (w 0x19a42098b030b06 0x6a60d486b08b07 0x1aec36485830d79 0x1aec20984768b07) (w 0x25ea23bc5c10886 0x11dc3594b0382c2 0x1af223bc2d70d92 0x1aec20984771856)))) (q (q (q (w 0xb5c2e086c90cd2 0x275a23bc1550b06 0x160e117824310ee 0x1f9a5a5c3cb066d) (w 0x268a615c36b06c2 0xf644d64c2f85da 0xdd4618c337135b 0x1adc11c86210696)) (q (w 0x1882619c05108ea 0xfb4518834b07ba 0x1adc0288c330a9e 0xde43104a3188ea) (w 0xd2c4fc8c3387ba 0x28c45ce8c3108ea 0x12f2518c4750d6e 0x289c4d683371562))) (q (q (w 0x252618c4750d6e 0x77c0ec8b9f03e2 0x11435682ed0a0a 0x1ae448881b5036e) (w 0xd7c51884d5034a 0x30c41b1817b06ca 0xf744fc436588ea 0x30c41a583650c42)) (q (w 0xd962af834b88ea 0x7a518c4751731 0xd2c23a823306ca 0xd2e23a834b16c2) (w 0xd9627284b3066d 0xd9425e83311585 0xfb42af8ac38ac6 0x2a7c5bc82330a96))))) (q (q (q (q (w 0x1adc0028051036a 0x2d861a587e708ea 0x6e405a818b0c41 0x157c5b185490a96) (w 0x18840c581b89863 0x15242a580b5046e 0x2d42b28ac2816b 0x128435b84cb1862)) (q (w 0x2d841a587e708ea 0x6e421f82b49587 0x27e41288ac3153e 0x12845b080b50492) (w 0x30ca05ac4750696 0x12844fc80b50316 0x2b0c54f834b08ea 0x19a413a8256816b))) (q (q (w 0x73c5bc80270202 0x10fe35784a102f6 0x7c41de80950c85 0x1ae443285150a26) (w 0x62c3108911008e 0x91c41d843f0d5a 0x88c11982370486 0xda41b685630a96)) (q (w 0x1b2436284bd14fe 0x12842518a3109c6 0x135c26a834b0fce 0xda623a80b509a2) (w 0x13441b48b9d09e1 0xd921b4c475016a 0x1f9c35b8369135a 0x11d405a84d10696)))) (q (q (q (w 0xd9411c83ec86d3 0x13441a587e70d6e 0xd2e1b48475016a 0x13c21b2c23906d1) (w 0xd2c1b2854b0ac6 0x11d405a84d1173a 0x1ac42c986ca816b 0xd9616782dd0697)) (q (w 0x1014206858b0d91 0x10fe144826286d3 0x1bd24d6c161146d 0x104c33748c5918a) (w 0x104c3364a7f8e6e 0xa545df4ac38e3a 0x30c6144858a96c3 0x30ce20684130cf5))) (q (q (w 0x30cc342840f0f49 0x1e2c20e8678986b 0x123e1a0848e986f 0x30d661a8c370f2d) (w 0x30e633b840f0ef1 0x1aea61dc24904c5 0xbbc33486bd081e 0x1a0c20787a2987b)) (q (w 0x310623e854e987f 0x7c4109891b0c85 0x310e43b830d0d8a 0x310a622c04b03d1) (w 0x1b242518a3b04a2 0x1af435d840d06d2 0x30f45e385c9080a 0xb8c17786b31076))))))) (q (q (q (q (q (q (w 0x1a221b4c29505da 0x5ac0b38643161e 0x6d4414483b827a 0x2c3e62281ec9053) (w 0x10c61ec39d00b5 0x311609a813b0b86 0x1b04623c0b50d8d 0x161c1f883b09893)) (q (w 0xc321d8c58b1796 0x8d415a4c4b8502 0x10142c58c34989b 0xadc0d88b6e989f) (w 0xb943a04c51856a 0xcec5384c538e1e 0xc3a538c47f062e 0x1af262ac29305a2))) (q (q (w 0x58e40e864302c6 0x146240ec1b3132d 0xcda497c443125e 0x4241524c578ad6) (w 0x164c62dc2c718b3 0x317e062810498bb 0x94a630c4ff0b95 0x16c405c82230aa2)) (q (w 0x164c1638125054a 0xcda631c44d0173 0x13fc40d4c658ada 0x319e0ae83009037) (w 0xa4462f4c69857e 0xcd42134c6b95ae 0xc9423d4c6d8662 0x2c4e1918b1288f7)))) (q (q (q (w 0xe4242fc85f1779 0x58c5d34047808e 0xe460b3849682c7 0x315224bcc33186d) (w 0x15842294ba782ce 0x2e8627b8ba088a7 0x28725b5c59916d5 0xc8c37c4a1d8906)) (q (w 0x2e1e1728b868df3 0x29c25dec15d13a1 0x120426d4a718682 0x129e23f84a689b7) (w 0x28da619c2e703b5 0xb8c4ed4a3785ca 0x2dc627d8b70986f 0x20224d6c2e51359))) (q (q (w 0xb8c57a4c5585ce 0x39c00380e885c7 0x3a627f8b6a81cf 0x160a579c4fd15e5) (w 0x13dc2574583848a 0x2bd60b08a34895f 0x2faa5b5c16b01cd 0x1aa25f5c3410776)) (q (w 0x2ada637c7a7028a 0xb342d84c71830e 0xf4e1e9860898e7 0x1f9c23a89e3069d) (w 0x60e00b818293c7 0xa0463ac2dd0619 0x1e241dd866498ef 0x19041dd869698f3))))) (q (q (q (q (w 0x31f61b489d098f7 0x312a60dcc1b03d1 0x3c6084c7f85b6 0xeec35c4c818c42) (w 0x1a240b48c838c86 0x1b2c4b0813d18fa 0x6a417786bd05de 0x218263ec2ef052a)) (q (w 0x31f44274c85858e 0xc34122826498fb 0xd043de4c878502 0xa044274c898f12) (w 0x62445d4c8b96c2 0x32040108266991b 0x1af2640c1ed161e 0x1a240d486cb1432))) (q (q (w 0x322c189813d18fe 0xbbc4278c7d16c2 0x266432641a9852a 0x31fe0c4887098fb) (w 0x1002059c0b30a9d 0xbb2645c369019a 0x94463f4c8f852a 0xa245478c8f1902)) (q (w 0x2d840d482ef109e 0x324663f8266951f 0x123a649c04f14d9 0xd8c25e448f894a) (w 0xa041334c958936 0x98a64bcb61109e 0x845b78c998502 0x228c0f68b0f192e)))) (q (q (q (w 0x1b0264bc84f16c2 0xbbc36286c9104e 0x9ac54781a906d2 0x2d8464b82ef1902) (w 0x32061dc86bc86d3 0x1ae435d83411049 0x6243608a8f02f6 0xbbc0d48b6106d2)) (q (w 0xda602881b88353 0x325e2688a8f899e 0x6a614a81a905d9 0xda643e8369153d) (w 0x12b205dc0bb1099 0xa04187462b8c56 0x327649a85be9937 0x190a64fc4b10b0d))) (q (q (w 0xbbc1e3884f0426 0x1dea650cc8f0352 0x1af2651c657077a 0x98a650c2ef1942) (w 0x9241324ca58462 0x21c44124ca78b0e 0x99c132817b0492 0xbbc1408b730a0e)) (q (w 0x20965b08c8f109e 0xce41a0888f0d81 0x1b041a088249953 0xbbc647828116e6) (w 0x32a2412c84f16c2 0x17244128c8b1646 0x6a46478ca103e2 0xbbc35d8b6105de)))))) (q (q (q (q (q (w 0x98a412c2ef0d72 0x12943e64b618466 0x2f442504c8b8f72 0x32861bc84d297a3) (w 0x32a63ca85530f31 0x323c4128929109d 0x2eea0d4c2ef0352 0x128c4cd42ef8366)) (q (w 0x9ac1478bcb0d92 0xc1c1778bc70cd2 0x2ee410a81a90d62 0x2f1c126847685df) (w 0x213e22d85c0904b 0xc4a177c82505dd 0x209610a88db0502 0x1ac4412828105dd))) (q (q (w 0xb3c43b42ef8352 0x6a435882ef104b 0x24a61678c4a85df 0xb6c43b4bbb842a) (w 0x274439c4c8f8502 0x1cba655c1a909c6 0x7b43938189139e 0x1ce2656c1a9010a)) (q (w 0x97c43b89d105ba 0x32ac60d4caf8352 0x5b4656852b195e 0x1cac2078c8f0d22) (w 0x19bc394813d042a 0x6a406f80cd1776 0x39c5e388249777 0x217a5ddcbbb177e)))) (q (q (q (w 0x217e10a83130502 0x323e10a8c0d01c9 0x1cdc655c40d13a1 0x323c07a87290b12) (w 0xb7434887390e56 0x4f40d4825105b6 0x217c5dd828110ee 0xa0443b82cf05de)) (q (w 0xeec50c871e991f 0x308432487110d1e 0x2f1c0b581670e1a 0x323c5df80e31433) (w 0xbcc10a8c0d1776 0x38e177885f027a 0x217c09e8a19177d 0x286610a82ef05e6))) (q (q (w 0x170446f812902d9 0x2ee259ac24d166a 0x1bc59a84a31336 0x9ac336885f03da) (w 0x286410a828f0e3a 0xbcc5df82cf10ee 0x21642e04b3585de 0x14b45e583cb1777)) (q (w 0x147c198805c991f 0x22ec0b68c8f0976 0x5a440f864880bb 0x7ac0d9871100ba) (w 0x2cd40c58023003a 0x14336885f027a 0xa3c126871d0012 0xb3c43b8a19042a))))) (q (q (q (q (w 0x1c3417782f3177e 0x1c7202ec2ef05e6 0xbcc135828f1336 0x2efc38888250946) (w 0xbbc1798a190cda 0x4641ed84408977 0x323c1e585b7066e 0x14b41ca800f02da)) (q (w 0xdec5df8bcb0a52 0x14b45e5839505a6 0x217c10a84bb0a52 0x2efc0d88bfb1432) (w 0x21da28fc2ef00ba 0x147c168810f11be 0x1745df81b117f6 0x2efc02482b68a3f))) (q (q (w 0x207c5b28bfa903f 0x7ac02e8bbf05a2 0xb3c40f499b842a 0x85428f81eb177e) (w 0x21425d852c903f 0x147c0f5881f00e2 0x174177885f042a 0x2fec1678b648977)) (q (w 0x6cc0f5805d00da 0x5b410a8bbf0976 0x2efc25d81b31336 0x17650c82ef10be) (w 0x1740718215190d 0xbbe007884881c7 0xad225dc8c3084d 0xbd4310451f8156)))) (q (q (q (w 0x217e4c582b4903f 0x22b24cdc2cf117e 0x9c072481f903e 0x99428f8a1984c6) (w 0x160c16789d70502 0x94a59ac0e305da 0x207c59a80f11832 0x994131851f004e)) (q (w 0xbb4167830f0b06 0x38e07189d70502 0x14b22c1c4e314b5 0x8f45e0481f9272) (w 0x2fee26c8514966b 0x321e3e585530f8d 0x22fc647c1e10619 0xbcc34748bf859e))) (q (q (w 0x23cc3214cad8d12 0x5a40718c050b92 0x2efc46d88171772 0x204c207870e91e7) (w 0x38c60286490cda 0x32b45dc816702d2 0x204e5df88db102e 0x190c1e3813d08d1)) (q (w 0x2ee40b4881305e6 0x30145df88db195a 0x1b22657c81701c6 0xc3435d89f7051e) (w 0x16a42d588f303e2 0x204c1798669195e 0x236c40b8cad02ce 0x2ee2409c2bb177e)))))))) (q (q (q (q (q (q (q (w 0x204e4098caf889a 0x1ae2658c5530e39 0x1c52659c70d05e6 0x2e8a65ac6c105e6) (w 0x4f42ef4cb78366 0x38c6028bbf11b6 0x204e5dc8813102e 0x32e636182f30e2d)) (q (w 0x205a409c8131965 0xada65dcbbf059e 0x6cc4398cbb087a 0x275c26b84d91972) (w 0x205c0718c05177e 0x10145c2871c9977 0x19243368975083a 0x59c4798bb905e6))) (q (q (w 0x38c602813d0b92 0xc2c10981f11976 0x205c5df88db13ae 0x2efc1688b4891e7) (w 0x23d46024b49902e 0x32e4409881701c6 0x32fe22685de997b 0x32cc5a48cad1772)) (q (w 0x30145df88db027a 0x32f25a4c81701c6 0x275c5df8b490366 0x10744db871c9967) (w 0x16bc2a8846b080a 0x192433682b5078e 0xb440b48167022e 0x171c659844d195a)))) (q (q (q (w 0x38c60288db027a 0x2efc65d8813102e 0x20ec5dc49b79772 0x38c6028bbf11b6) (w 0x20ee4db82f3102e 0x25d420e8b010d91 0x5a447986431772 0x301446d813d05a2)) (q (w 0xbcc5df881701c6 0x32bc47a48f3936e 0x38c60288f3195a 0x6cc65c8813102e) (w 0x204e4eb8bbf1692 0xbcc409883b0cd1 0x8bc4cd4813936e 0x23ce08d82b89077))) (q (q (w 0x26de46088030c41 0x44c5a4c22f0571 0x1bc0f74cad8362 0x32ce0b48310995f) (w 0x8f44f7802704c9 0x32ee11782649973 0x30d42334cbd804e 0x8bc14282629983)) (q (w 0x331605588de9987 0x239c663cc0d0c42 0x1ac445081b1102e 0x331c1344cc98352) (w 0x1ac440b81b1045e 0x1b12663c8a10352 0x15f447584a508ee 0x1b245e3826b0af6))))) (q (q (q (q (w 0x11f45e04477849a 0x205c11e8cc90312 0x6a435888a10366 0x6a466186b09993) (w 0x1b2420984769987 0x331c0c486c1050a 0x2f1c33488a1102e 0x78466486c70d76)) (q (w 0xa0445082b304d2 0x1ac2663c1a90d62 0x16fa664c1a9045e 0x11dc3604ccb8a42) (w 0x104c363847b0942 0x11de5e386690d92 0x104c23b8a5f0a99 0x93401486c90d76))) (q (q (w 0x33412f86211986 0x331c0d881b30156 0x92c66482b3056a 0x6a435882811142) (w 0x302a23bcbc70cd2 0xc1c4eb805d0366 0x204c365881711b6 0x2f640d486b108ee)) (q (w 0x1aea23bc1a90d62 0x78464a4c0b9042 0xb4c5f9856308f6 0x204c3658c210366) (w 0x17423b81a90d62 0x32d2661c81713ae 0x2ee41e38cc312ca 0x7c402e8c050b92)))) (q (q (q (w 0x1b2c61082130c86 0x11dc0d486b11026 0x259636489d7102e 0x2ee44ba85711885) (w 0x10dc26a846d0a7e 0x2fcc11182370d8e 0x265c15b82b30b82 0x17242e386c912ca)) (q (w 0x236c09e805d180a 0x3084109864305a6 0x6a435888130d96 0x15c64eb881708ee) (w 0x2b742218b211771 0x308410986430ae2 0x174602813d0d96 0x205c4eb88db1026))) (q (q (w 0x15c623b81a90d62 0x135427648db845e 0x310e117826292cb 0x7ba65ac9970b0d) (w 0x32f41314cc3830e 0x46c3104cc7845e 0x6a416786b09993 0x333e05582b8999b)) (q (w 0x15c411d847704ca 0xaca668c1a90d62 0x9c6644cd38476 0x11dc2b8826304ca) (w 0x6a435882b919a2 0x236e0d486b111b6 0x99401380ab0c41 0x1ac402782b104c6)))))) (q (q (q (q (q (w 0x236c2b884770352 0x33460c38c429993 0x11dc66888d70c41 0x1ac445081b10ae2) (w 0x235e66488db0352 0x11dc2e48b890b0d 0x232620988c899a3 0x1b2c66886c904f6)) (q (w 0x19a40bd82d704a2 0x15c423b89b704c6 0xaac36381b10d66 0x22840d988b311ae) (w 0x22ce46d81a90d62 0x1b044dbc18904c5 0x235c15586bb1166 0x236c450857108ee))) (q (q (w 0x3102459c1a90d62 0x27bc13281891626 0x6c40d988b3047a 0x11dc0d486b11142) (w 0xad466688db0ae2 0x8bc0d486b11992 0x11de0d486b10ae2 0x1b02459c44d0d79)) (q (w 0xd0435c48d789ea 0x3106206846691b7 0x164436380b50d85 0x280c2c54cc98b1e) (w 0x129c2088576999b 0x9d446544a789b6 0x232e2c7853e89b7 0xe240e681a11099)))) (q (q (q (w 0x1ec180830308d2 0x1d7c205840700f2 0x2132668c0630776 0x7340d0835d080e) (w 0xc0c3f784690712 0x1ee03c807b0602 0xf320d0c24b04c9 0x736294852d09d2)) (q (w 0xd763bf81810e19 0x161a66ac1a9054d 0x4da66bc5bf0a42 0x3840b6488b9116) (w 0x119c3d14cd984ce 0x335c1864cdb8b2a 0x22e266bc2dd0ad2 0x156c2c34cdd80c2))) (q (q (w 0x33862cc82a699bf 0xcda468c59711a1 0xd044cf4ce38792 0x339e16985be99cb) (w 0x7a266bc28f19ad 0x1cc2674c17b034a 0x19e2675c5970b2a 0x962676c0dd019e)) (q (w 0x6f40f54cef844e 0x1ca2678c0050046 0x33ce33786b101a2 0x33b433680d10e1d) (w 0x51c0a5865699db 0x33de16e830e99eb 0x1eea67cc1811171 0x47267dc71d0302))))) (q (q (q (q (w 0x1ba208ec0091082 0x58c5c946e9985e 0x1af43a182e90cae 0x2e4e03583aa9083) (w 0x96a617c5030682 0x6a41524cfd81ba 0x34060d281d899ff 0x1a6c35e81431199)) (q (w 0x60426d4d03822e 0x341e0f888329a0b 0x3426137814905fd 0x1af265eccbd04cd) (w 0x1dea685c74305d2 0x343e37a8d0d8a0a 0x165c3d385630f45 0x343c688c5cb0b26))) (q (q (w 0x42685cd0b0e56 0x9c1288c190a3e 0x924126826304ca 0x342e3ae8d0b1a27) (w 0x3456282806b1171 0x7c468bc6bd0ef6 0x1bd41288d0b061a 0x934124826302f6)) (q (w 0x158c53d87a29a17 0x172a68ccd0b17ca 0x268c3bd4d1b8a06 0x342c5f286f51a3b) (w 0x164c68c87a69a3f 0x76c0d282b30e56 0x171435e877b00d6 0x342c5f286f50492)))) (q (q (q (w 0x944126830d03e2 0x12c41d84d199a3e 0x2f942e54d1f9846 0x2f946884d219a16) (w 0x340c3d34d119a16 0xad43a18be50ac6 0x3444395824904a2 0x340e6858d1910ba)) (q (w 0x1a6c3d081431749 0x10c408b86bd155e 0x1d0c37a858f0f4e 0x92412882b51a32) (w 0x172c60c89970376 0x2f9442e8d030f46 0x34443958d191a16 0x1e8c2c78d20974b))) (q (q (w 0x2e942b4855f0f4e 0x340e0ff88a4974b 0x1e2a5d2cd0f1749 0x11da685c6bd01ba) (w 0xbd423b4d0f85d2 0x1e6442786989a23 0x34862a88abc9a33 0x33fa691c5b108ce)) (q (w 0x349e35d8d258212 0x1f564a287d50e95 0x251628284ff0f01 0x25a074c4d901d1) (w 0x84c1884d29843a 0xc9419189f89a57 0x34be11e854c9a5b 0x34c61a085010751))))))) (q (q (q (q (q (q (w 0x33ba555c4e31555 0x34ce0d4870f19da 0x1a6269ac0610d75 0x11143044d37919a) (w 0x34ee45785ca9a73 0x307a69ec5a10af1 0x11143054d3f8366 0x10644e14d418892)) (q (w 0x34e62248d389387 0x15da6a1c85505fd 0xd6620c846b06b2 0x20da20cc1891929) (w 0xaf45a34d458236 0x2d1e10083011012 0x172a6a3c2730bad 0x43c41b4d4989e6))) (q (q (w 0x35361dc87789a97 0x3fa6a7c4750f1d 0x60c2464d5181c2 0x17542f484a513d2) (w 0x17a60da81ea8307 0x82c10082070305 0x1b402b80528307 0x22da029c11506f2)) (q (w 0x2e345e8420780da 0x26a4534898e8417 0x27a62518c14916f 0x1382534c44d0d31) (w 0x15cc2334d53878a 0xbfc4e185d71a82 0x355e654853e9aab 0x152c23a88af186d)))) (q (q (q (w 0x28f26acc7410f22 0x6a44ed4d5b83e2 0x350e0d48d429abb 0x11aa47cc8f90f29) (w 0xb046a14d5f9a9a 0xbfa6b0c74102a2 0x35826b1c2c10352 0x23e46ac8d658abe)) (q (w 0xb042c9870f0352 0x1aec3c581a50e82 0x164c27988d49ab3 0xfac148842691ab) (w 0x1e4c64f8a1513ba 0x6942ce8d6111aa 0x11b435d878b097e 0x152c2a684bf08fa))) (q (q (w 0x1e2a46ac7291ab2 0x235439486bb1aca 0x27760d485ca91ab 0x6a40d288d511f1) (w 0x1d0416085930e1e 0x6a456048d58e52 0x3566560878a91f3 0x35860d482c10d76)) (q (w 0x35626b2c74110aa 0x134a6acc2c10352 0x2b5c6b3c4e506ea 0x19e443587591ad3) (w 0x35ae6b0826b04de 0x10143c581511abd 0x5dc1aa848a9abf 0x143c3128d410fde))))) (q (q (q (q (w 0x28f42d785b1110a 0x1e343ab878b02a2 0x128c16085930dae 0x357c2c4858b0aa2) (w 0x35ac3c98d6104d6 0x1e4435d878f115e 0x23dc00f4d5f8a5e 0x357c43e847509ae)) (q (w 0xb042c9870f1aca 0x138243ec7910e82 0xf941ad83870a12 0x15e443085af0396) (w 0x215465484710af6 0x16743c687570f2e 0x1e543a082c10b26 0x11c627b877887cb))) (q (q (w 0x35a42c548f78f26 0x16ba6afc7590962 0x143428487ef1a42 0x5446af87930602) (w 0x1e2c16085930352 0x3564135826f0cf2 0x1e443a088af07ca 0x1d0461b83e58e1e)) (q (w 0x2852284c87d0d76 0x164c553487d8abe 0x357e08384409a43 0x1de26b0c55f193d) (w 0x142461b8d6589fa 0x1426394874111aa 0x135246ac2711ac5 0x35a621c8837036a)))) (q (q (q (w 0x8542a78bf907ba 0x13dc3c8879308ea 0x14243bc88af09fa 0x23da6b5c7291aba) (w 0x316434c48f7842a 0x35b62c981a90722 0x33b41518ce904b9 0x89c2c981a91ada)) (q (w 0x1e5439488f70e1e 0x35b661a890e99d3 0xc341c8826b1a65 0x1a6447b87290f2a) (w 0x1ca467482bb058e 0x35ac39486bb1aba 0xe4433c45098a12 0x5140a58ce98d32))) (q (q (w 0x51c0a08ce89a67 0x1622674c2130caa 0x1e2a6b5c55f051e 0x7c41808d6f82a2) (w 0x1ca43a082c10352 0x35a44fc4d718d76 0x1e4423a8bf90472 0x14243bc88af09fa)) (q (w 0x35ce0bd87f49ad3 0xf926b4cd711ad1 0x6a46b48d651456 0xb0428482230b26) (w 0xf9635d87290e82 0xcda06cc0d90b99 0xf241e58ad70aba 0x30dc394455d9322)))))) (q (q (q (q (q (w 0x316a1f2c74107ca 0xc322e6c5930352 0x23dc2f9826b05b6 0x1a641c88ced0e1e) (w 0x84c65948f78b9a 0x277447b86ba9457 0x164c284822307ca 0x90c43b43e58e52)) (q (w 0x35943c84509848a 0x117262dc4e311ef 0x6a44994cb39532 0xf9417087989acb) (w 0x350e6a187409ad3 0x116c1f28b070f31 0x35d620a860a9ae3 0xf943cc8d691ae1))) (q (q (w 0x7c44bb87289ad3 0x35c63a08d690d32 0x11d46bbc4951835 0x337c2c4836b0972) (w 0x1e646a188790522 0x1ca434c82bf07ca 0x21545604d798e82 0xf943cc81a90ab6)) (q (w 0x1d043948699057e 0x35342344d7b8f16 0x35fe55e84669afb 0x15326bccd7b1af1) (w 0x8c0ca4d7b885a 0x24741c9852a9b03 0x162423e8ad709c6 0x337c2ad88790962)))) (q (q (q (w 0xbfc3ac826b10aa 0xafc1f287990352 0x35e43a087290d32 0xe4e6b886bb1ad2) (w 0x1d0439481a91201 0x156c46c87969ad3 0x1e2c33c870f0aa2 0xf943cc8d69109e)) (q (w 0x1c3c3a0867904de 0x172c14b8258909f 0xe4c4274d698352 0xafc0d48d08909f) (w 0xe4c33c884f0d32 0x1aec3a0870f0e52 0x13d46a787908727 0x10144ba44f589e6))) (q (q (w 0x353e2cb89dc909f 0x13ec3c74d718f2a 0x21542b48b589af3 0x1e6439481a905fe) (w 0x308a6c1c74107ca 0x3141294d8589c6 0xc0c28585789b0f 0x15a43a0879710aa)) (q (w 0x1e640d48c5b0f26 0x170c2a8872907ca 0xaec1f287990b82 0x35c4394450b9b06) (w 0x362656b858a98b7 0x142e1c9850b18b5 0x349a62dc5970549 0x1c3c3ca82270b2e))))) (q (q (q (q (w 0x3162693c741057e 0x6a42858699057e 0x89c2cb86bb0e82 0x1ca438783930f2a) (w 0x350c2ad8b548a17 0x1e646c186991a4e 0x316639483e50a16 0xaec693c2490b81)) (q (w 0xf943cc850b18b2 0x89c1c987948a17 0xe4e38787290446 0x162420284670f15) (w 0x1e5262cc4430ab6 0x9ac42a8c5918b6 0x4243a081a905fe 0x316635d845b0d32))) (q (q (w 0x1d0462c82bf1701 0x1e6439483930a16 0x1d0435d8d6f07ca 0x142e06081348727) (w 0x234262cc5511239 0x16643c848d18352 0x350e2ad85c098b7 0x17026b7c4f70a31)) (q (w 0xb741868d83849a 0x362e1c983e50f32 0x33063c584431981 0x1de26c6c5970f29) (w 0x1e4c0d48d8f94de 0x158c3ca8597042a 0xe4c6c582dd0b82 0x362e39483e50f32)))) (q (q (q (w 0xf1c2218ce908d1 0x195410a87930f16 0xc32674c6bb0426 0x34cc66082dd051a) (w 0x1e641c98d8b19d2 0x330635d878b07ca 0x1e4c3c58d331af9 0x110c1c98cc119ae)) (q (w 0xf943cc8d8b0d76 0xf9628287788727 0x308a660cd5b0f31 0x1d643c988830762) (w 0xf943794ce98f1e 0x23762a888dc9a67 0x34ca6c5c1a904ad 0x5f412b4d338726))) (q (q (w 0xda42908ab49b23 0x6a41514d9388ea 0x36461398d909b2b 0x1ca40d489db0f31) (w 0x1ac3bc4d979a66 0xb1c08488d09b33 0x36762c98cd49b37 0x123206ac0d501b1)) (q (w 0x5f411240d982ee 0x5fe0d381ab02fe 0x31826cfc28f061d 0x5dc2484da18352) (w 0x215447c86ba9b47 0x277247cc7410f16 0x12dc50b4da58a06 0x8043c984e317c2)))))))))) (q (q (q (w 0x285a6d3c75903e2 0x36a62118ad709ce 0x9ac13788690cf2 0x1e443ca8da705fa) (w 0x23e46d285990b2e 0x1c3c39481a90eb2 0x1d046cb83930de6 0x6a469985ca85fb)) (q (w 0x54435d4d338e52 0x23e647c87289b4b 0xd8c19b856114c9 0xf942e54a6582f6) (w 0x1e526d3c1a907cb 0x16642cb87911462 0xbf43c788f91a66 0xd8a17ecd970e52))) (q (w 0x30743c784751ae6 0x138c2738793066e 0x17042e1856109ae 0xa5c3c8879508b6) (w 0x1e5c69985990b2e 0xe4c379870f0eb2 0xafc34c82bb1b2e 0x15863a0872905fa))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(10,8295777898883607280199393268129810),(15,9187577560622870315190),(21,119309226336310),(35,13624279181),(41,1058442130236776587),(46,1085473625283616831),(61,9135466937891829281239813917034985789306152558606),(79,12470512452569527910470),(89,1094498966211616915),(90,133606435250206),(92,3813548605203297402765585024262170),(93,16616891588724640494861850376637980693),(95,5598162953443398193580288619200520),(106,117570471175457090184601610),(108,106994141388997727846457382),(113,16174817343),(115,12215058583),(116,4612194984015730008111),(119,14564253847),(142,107214867226682),(155,11677450286),(170,139104932995102),(172,292766414593564689),(177,12886081569),(184,10847144907794660253702),(187,194621209395299),(188,1819509227992186914),(191,2028404386284037923464322595741730),(193,20106865620910007388856928248336359458),(194,12027736546106405347334),(205,163354147545311553561178430385250940534850),(208,103916131205270),(212,516155),(215,262473513171289620815049670666),(230,9335137996364001443984),(259,842269899086766219),(261,127008760971407),(274,16616688732438838669006218255830958086),(277,34458075451054093767082002),(278,1378164162030886930),(288,1094478076094660755),(318,297135834677153674679864803352),(369,5050916748228279694518374927654944),(373,517946396431925270),(374,12483674175),(375,878304191180750906),(382,864793395251036220),(386,8523265060698026549423),(394,80273610948675),(404,14794739153262386675778),(420,194620672491619),(421,138550948356126),(422,15436677319),(423,13423403142),(424,14564253839),(428,544999333096398880),(430,1035927975088218151),(433,127008761258150),(434,106115556663326),(436,8966180598543021457582),(441,1486246156249423882),(445,128656552321162),(456,12953297049),(457,102266796630102),(472,623997044324500793411344203952),(489,1002761658176755697778466242579),(490,517961790601289747),(491,1522279351851835410),(495,133055135768722),(498,67075981164591),(502,133605831123122),(505,121506840191064),(516,2454419176951518759556780346638370),(524,9150666051479267631279),(532,16644776088),(533,106115489857689),(537,508960090113040416),(543,1121502422369714342),(553,139104530301141),(558,1139532215182966941),(560,12550750362),(568,7584211030),(569,74957828291419567651356696),(571,516126),(572,16242229475),(573,16242262243),(574,15705358563),(583,36574175502955780592230438),(585,133603280773290),(587,10201538649),(595,20771641892937597656637687405249626146),(596,563012083009585200),(597,13282160193960348811304),(598,13282196222757367775272),(599,508950193568473105),(605,1085486821436424344),(621,4464503913093844484121),(622,8855306451275415290000),(624,2271899778577775247328590166507564),(634,1094499511604994134),(644,132504104624303),(645,66497856775238581778325651),(655,846779546229465235),(673,136905507012824),(683,1675405039932162132),(684,1675407238955417684),(686,616567590700032047328494035089),(688,1116998273187889238),(696,12214329374),(697,37783433413497285260050489),(698,2454451369739769685316055043801120),(705,9335137998014611202235),(717,14905527725538728034362),(723,136903694917816),(726,1103450636370673756),(742,562982392370028573),(743,806178421851078678),(744,37178785752499914044407826),(745,14942159955973048975366),(746,1747451633954258978),(747,1842027226129039394),(749,3350805),(750,1769969632091111458),(751,508960090381475872),(752,1805998429110075426),(753,14499591248083033849922),(754,3187043),(755,846779546028261515),(756,1058442681200525451),(758,10884029409635961733186),(759,12212194982943049449538),(761,252231819058208790),(763,1409681661901471778),(766,3350841),(767,124804368777350),(768,2312442309423725647719788750356546),(769,3187015),(770,307039356319737415769300418588),(771,3285347),(772,14942313105852063088706),(773,15052993570294320398402),(774,3318109),(776,136905573990553),(778,3187027),(781,1139543212648243401),(782,80273610948643),(783,80273610948709),(784,80273610948638),(785,1035908187906162790),(789,297137347494842340576483147810),(790,277330306866276256178097160226),(791,1089951383434608754),(795,1080944184179867760),(796,702641815480746012),(797,1116972981198831736),(798,1053922586415644778),(803,9187564044322335940742),(821,139104597409977),(838,1135039060446134318),(842,657604719695413264),(884,837765196390457402),(887,75264192600716640590872729),(891,9335174027360312295618),(892,9335174031211086110920),(893,1139547061341741273),(894,1080963977804906559),(896,833201669352685600),(943,436897547668414481),(1001,783705507583754289),(1002,8855301942176215605295),(1003,508960089509019718),(1004,15435964527),(1005,121510599205058),(1006,1085463728873414798),(1007,33247747651866065744683025),(1008,2398355983548618637329),(1009,4058747620858488348719),(1010,1117019159009239136),(1011,1094503917638443206),(1012,121502545084448),(1013,105565331505215),(1014,72542264336719914862313537),(1015,436897547735801887),(1016,8855473062466563088465),(1017,1080943081916342302),(1018,544971292731129894),(1019,15839617219),(1020,100615380738099),(1021,106115221422237),(1022,1058448728514674830),(1023,33249260347934903160397866),(1024,102814672461867),(1025,828762948495417479),(1026,114905475383328),(1027,1094478076094898346),(1028,4169256928722756689952),(1029,8855139778499468304443),(1030,1058439924568932382),(1031,1139516821147566234),(1032,1058449279075868826),(1033,12214837311),(1034,105565599940671),(1035,12886392895),(1036,131956831281259),(1037,3947882487389555646478),(1038,134705946517679),(1039,8892267489015641079864),(1040,544988887064903712),(1041,8965991420966902775942),(1042,1085473625619234991),(1043,544997684231733304),(1044,1062978716488294539),(1045,1139543212648366288),(1046,1044962122311065775),(1047,1139547611231568050),(1048,1139543212648317130),(1049,292766964349403167),(1050,1121530463808848073),(1051,80273610948694),(1052,292766965087731744),(1053,1053948428227633326),(1054,106663165255814),(1055,851266649558089786),(1056,864770299735277615),(1057,1134987379708313724),(1058,864771402066083904),(1059,80273610948704),(1060,837749804301860922),(1061,468430992672743503),(1062,247613398103517356856353030178),(1063,977343248056188945),(1064,100065961238662),(1065,819735405792378934),(1066,1116998272918667321),(1067,1040432131183337622),(1068,139103053611202),(1069,136351656386614),(1070,1116998272918749241),(1071,8633923006042299809963),(1072,563016481593065532),(1073,14315123807345938333762),(1074,16107036702),(1075,824256600088977543),(1076,1139547611231617208),(1077,136905506881720),(1078,1139516821147631770),(1079,103366643826827),(1080,1121530463741853880),(1081,1062978718233223343),(1082,105565330866239),(1083,1085473625686343855),(1084,1139547611231699122),(1085,72541157482529297170563096),(1086,1121529914053157080),(1087,9298280537558256320614),(1088,1139547611231748312),(1089,1121524407836917846),(1090,15089945614032249954338),(1091,4501275802401184669725),(1092,1139516821147631786),(1093,12483674158),(1094,131957099716638),(1095,1044962120432017583),(1096,1040432130981970062),(1097,15435948062),(1098,15704383518),(1099,1135007723424800798),(1100,1134992872366907451),(1101,68727195156542),(1102,8929061886975671803965),(1103,105564794118208),(1104,12886327359),(1105,15503745190),(1106,292764765326147615),(1107,4058680056968472870926),(1108,136904834932766),(1109,436896997308817433),(1110,783706608773414958),(1111,15435948118),(1112,80273610948686),(1113,68725718106141),(1114,7563885732483294199948),(1115,71032730339644719739035662),(1116,4058499894839288782862),(1117,1117025214578606256),(1118,131957099716711),(1119,7121285486749557317799),(1120,842274297670213779),(1121,132505715417264),(1122,136351119515694),(1123,128654538301536),(1124,4612231017210057261081),(1125,563013732814045234),(1126,4611978786491785805853),(1127,544999332425170969),(1128,517946946456313882),(1129,6494024117452704669832),(1130,4612230989720387510304),(1131,126451421405214),(1132,544999333096251417),(1133,56630687883294),(1134,9039454098500715241527),(1135,12550873242),(1136,4612235516961729503261),(1137,6309281903255692296206),(1138,8633918497494601515146),(1139,1094477526070509718),(1140,128101225758776),(1141,1135043453391888414),(1142,102816283836477),(1143,132506990542897),(1144,6530642832140206915598),(1145,102816283967627),(1146,563012083009683516),(1147,15704383574),(1149,2398355982998258786326),(1150,797172872333721632),(1151,806178421918326806),(1152,851216067862134816),(1153,56523849801464235422056480),(1154,69823804902812966394978326),(1155,797172872333688864),(1156,1116976274834137143),(1157,9150422825756194070571),(1158,139100771729562),(1159,544999332492271641),(1160,129207784038539),(1161,4464404833902042415136),(1162,1139543212648317098),(1163,2398355985198490058781),(1164,626464155262989642046774902816),(1165,4169459613798484017169),(1166,1139544862318485724),(1167,864757652734271518),(1168,1116999922856960055),(1169,33249260347934903160397838),(1170,252231819058208793),(1171,4464391319254533922841),(1172,106115422937264),(1173,16980476124),(1174,134706416476306),(1175,76471494575364247365746736),(1176,1085497268072218825),(1177,851216067862069280),(1178,134698295296056),(1179,1135040155125456974),(1180,128101225529400),(1181,1139544860908855483),(1182,1139547609688088764),(1183,1067450426050068560),(1184,1080959577744744497),(1185,544992735355404313),(1186,15704383535),(1187,33249407921889691860066342),(1188,9150449786876590481433),(1189,837769594638655542),(1190,7084252354570109820987),(1191,106114683740217),(1192,100615380688935),(1193,16712007896),(1194,33248374904215516744073233),(1195,8596678190939087757359),(1196,4464621033075992485936),(1197,1085497266327126161),(1198,1058442130840731787),(1199,684627416971264024),(1200,12953452704),(1201,1098993769745629262),(1202,8855504632750777385130),(1203,356560887527264672317203333134),(1204,1094477526070542490),(1205,1103450636370542652),(1206,139104060407869),(1207,9335137998014409965762),(1208,1139547611231781084),(1209,131956830978078),(1210,508960090112655377),(1211,292766414593589277),(1212,553978492321464352),(1213,436899747228549145),(1214,139104530219195),(1215,103366643826845),(1216,121502545149984),(1217,1094498968359362743),(1218,101167351906451),(1219,127007620407462),(1220,1099011915513651410),(1221,128654538793115),(1222,136905573990589),(1223,508960089509019662),(1224,1121528813870252208),(1225,869298094524833945),(1226,596749967542681671561671606297),(1227,16443203754),(1228,436897547668422673),(1229,8633945524040772239534),(1230,4464621029226963206169),(1231,436896997308620825),(1232,5756068777307792465944),(1233,67075511402543),(1234,139103993348301),(1235,1099011914909311159),(1236,508966138500882511),(1237,129207784259723),(1238,436884901674221593),(1239,616567891160405859623907475564),(1240,396364600662482969),(1241,4058720588815631785998),(1242,102815746965565),(1243,1040432681274720431),(1244,396364600662482975),(1245,4464621031976145264719),(1246,129206173646947),(1247,61057026490673648194666635),(1248,8966176068551893532811),(1249,544988886527975456),(1250,544988887400054809),(1251,3210012722792375926815),(1252,846779545692643467),(1253,869297544366366874),(1254,9298240006267967471818),(1255,463919145969901590),(1256,563003285641101341),(1257,67077122154558),(1258,869297544769020057),(1259,12215238719),(1260,1010189298781407367250928271426),(1261,68726859219003),(1262,8188182587),(1263,136905506832567),(1264,139104395952333),(1265,1094503917638443208),(1266,3578961118364319547417),(1267,5050916748227246654317405447618592),(1268,1049400840953397295),(1269,106114684551321),(1270,436899747295928345),(1271,1094477526137757862),(1272,1121530462130856089),(1273,101712946692200),(1274,4058644027621698166801),(1275,544999332425162777),(1276,16309305554),(1277,136904768421977),(1278,109413756493959),(1279,4169459615997507526704),(1280,436899747295649821),(1281,119303521927200),(1282,1035929081647349934),(1283,396364600662286361),(1284,133606435250386),(1285,4169428084752130891850),(1286,463919145969926223),(1287,9335137998015349522633),(1288,132506990280809),(1289,119302850756678),(1290,1121530463808970968),(1291,9335174031210750476482),(1292,6789226075723660451986),(1293,105564794208366),(1294,36272091640008665385730114),(1295,8523413676186859257991),(1296,136905506963639),(1297,1139547611298758872),(1298,139104932921564),(1299,1044962122311205058),(1300,9150666051479267770566),(1301,869298093920854161),(1302,1121502421899804825),(1303,1094503914618151051),(1304,1139547611231772903),(1305,1121528814205984976),(1306,4464404833902377828377),(1307,292764215570333721),(1308,101167352135815),(1309,1121530462130938039),(1310,562985691509030944),(1311,396364601467789343),(1312,391843957598208031),(1313,67077390590014),(1314,121509458231453),(1315,68726859587646),(1316,123617277192009961460531234),(1317,1040432681274515591),(1318,4611978786491248934941),(1319,72846488431768659466584096),(1320,16443203627),(1321,8597223194669492920498),(1322,75264635322574957228515506),(1323,136905372664009),(1324,1085473625417711761),(1325,1139540462862344379),(1326,60480320684091),(1327,116004383023126),(1328,396364601467592729),(1329,132505111232621),(1330,76473524248700890570571815),(1331,544983389170819097),(1332,702630267856855126),(1333,109407313256470),(1334,7158129430352400441490),(1335,67077793243198),(1336,297137346941367964621597106216),(1337,75264524642109967362801817),(1338,563016481593163864),(1339,63229301448766),(1340,1121523865061171353),(1341,63229301080123),(1342,6825858292964244324381),(1343,9150422813659485626426),(1344,9187564043226314244290),(1345,103366643630131),(1346,20605488388510002600252167781001789506),(1347,126456051916854),(1348,436899747295928349),(1349,108807788399861599707005000),(1350,9335115460773275992221),(1351,8707921672960638042283),(1352,1085494518957547718),(1353,134702792401050),(1354,1085473625686147217),(1355,132506990485703),(1356,132506990485680),(1357,100617260572822),(1358,1085495067505336465),(1359,1094504467595583690),(1360,101167351095335),(1361,139104530219186),(1362,139104530219191),(1363,67077591801887),(1364,495447091603677254),(1365,9335137998013805895825),(1366,130307833028746),(1367,139104396075228),(1368,132506923581645),(1369,139104932790456),(1370,1044962122311057582),(1371,12282282134),(1372,119303521828896),(1373,55011437891656403468599327),(1374,136905573728345),(1375,8744815161660094955674),(1376,3578961118364319547423),(1377,9150404799260976144438),(1378,1058466872805515403),(1379,4538426026516776935446),(1380,819703516062203936),(1381,4169401058206027079705),(1382,995407130697097394),(1383,133605830836371),(1384,136905372786904),(1385,9187564043226314383554),(1386,1044962122311344322),(1387,1121515617918664857),(1388,139104932921527),(1389,139104597278907),(1390,139104932823227),(1391,136903694885065),(1392,842273746773524627),(1393,1121528813869989969),(1394,136905573990583),(1395,103366643867802),(1396,102816619405466),(1397,1139543212648169577),(1398,136905506832571),(1399,136905506881719),(1400,136905574121665),(1401,4612194984016132972623),(1402,4464548950739855573017),(1403,139104597016685),(1404,139104932954300),(1405,136905507012792),(1406,1094478076094898330),(1407,139104597278905),(1408,136902151209136),(1409,436899747228819481),(1410,76473745668182069678317762),(1411,139104530170044),(1412,139104530301116),(1413,72846340916443688849703106),(1414,76473745654662473696542925),(1415,96768768655499),(1416,106115490054193),(1417,116009685147786),(1418,128655075172406),(1419,136904768463032),(1420,106115557081134),(1421,1062978718233125003),(1422,1022377595532795942),(1423,846779546028163211),(1424,508960090381090833),(1425,1049400842966925360),(1426,8855306453475109748880),(1427,55011880739619910470516768),(1428,436896997979717657),(1429,9150404751430072582169),(1430,2454451369739769680812455416430624),(1431,1058448728716075162),(1432,544988886594748441),(1433,1094503917571096746),(1434,1094498966815842487),(1435,1053942376752439350),(1436,52896777140671973016698912),(1437,4169256928723025125408),(1438,123615100291544634567647238),(1439,14315123796898765725730),(1440,14905419607257471377442),(1441,6715051740376267489297),(1442,4888511378155776765862037833564191),(1443,67959235735870540276670726628694048800),(1444,102816619511962),(1445,8892285521561663324305),(1446,792729752825897095),(1447,1049458024417689794),(1448,4611978784841914384401),(1449,1094503917571219669),(1450,139104597278899),(1451,8633913992245169733770),(1452,139104597278877),(1453,1085463728604979342),(1454,8966176092743431454914),(1455,73450582312183234219262006),(1456,133603012305062),(1457,136905506963643),(1458,103366643761299),(1459,824257146489102432),(1460,702614870398582801),(1461,869294794446397585),(1462,127008761233447),(1463,873796744135131270),(1464,517972787932479526),(1465,1040432681274695830),(1466,6567734513308464062525),(1467,752135226322731030),(1468,8523413684433464967302),(1469,8670987639222433071242),(1470,139103052611612),(1471,614076294639892306686871207968),(1472,139103052677148),(1473,69518621698681120282239015),(1474,75263602093174969877758000),(1475,4169256924873861890073),(1476,1049399193229869094),(1477,33248374904215516744040465),(1478,127008760782983),(1479,1035927976296177703),(1480,20771215883096574528309364107185029154),(1481,4058639521273291857951),(1482,4501528034771005661234),(1483,4058747614811778531342),(1484,1139547611231772898),(1485,136905574121651),(1486,129207784546474),(1487,9664061455),(1488,508963937799503889),(1489,7158183480145401471146),(1490,16443097184),(1491,1121502422637977753),(1492,702614872546091038),(1493,102265051004955),(1494,1080966175620202523),(1495,1135039063265132714),(1496,5755947154283021582368),(1497,105557411618831),(1498,8929021365024385925136),(1499,1139516821147066461),(1500,12214599743),(1501,1139544859566686396),(1502,563003285641371677),(1503,12483739711),(1504,133605830893746),(1505,7158178970498392998043),(1506,7158178971597971775658),(1507,12416393279),(1508,138554371817681),(1509,1135039612953886896),(1510,436899746691678225),(1511,4612122911024099860497),(1512,127008760971398),(1513,1094503917571063974),(1514,1035933472713662528),(1515,1094503917638443174),(1516,12550873258),(1517,127008760971335),(1518,4464548962835624099857),(1519,131947905556497),(1520,1139543212648366256),(1521,1116949888635699256),(1522,100067235856447),(1523,100067235774527),(1524,1139547611231781052),(1525,33249260505578484384784401),(1526,8486321976872633163830),(1527,9335137999111035641994),(1528,106115422945440),(1529,1139544862251368636),(1530,9335133471323024908448),(1531,139100771729578),(1532,1040455770549117063),(1533,4612194985665601798192),(1534,106115422830752),(1535,1058470170803527855),(1536,1135012671428460607),(1537,864791193677455376),(1538,131953610063935),(1539,702630267856855070),(1540,134156727500947),(1541,544988886594748446),(1542,96768768532615),(1543,7158142941701373878410),(1544,58639691477384140665700490),(1545,1139540461520175292),(1546,508963937866612783),(1547,117112015749264),(1548,16443203723),(1549,1053944579198673062),(1550,4464621031976145002543),(1551,139100771664029),(1552,1139516821147680944),(1553,1121528814205984944),(1554,139104932954299),(1555,9335174030111037694146),(1556,139104932921560),(1557,1094503917571219657),(1558,1139544862318485692),(1559,3800421135787424604191),(1560,1121523865061171383),(1561,4058576456583313965070),(1562,16644243545),(1563,68726859243579),(1564,83569393999950),(1565,134702523932838),(1566,130301792723082),(1567,1089954680358510679),(1568,544988887400505376),(1569,102816686727334),(1570,76472675504782428916056208),(1571,129208119345182),(1572,129200267509790),(1573,106115490046128),(1574,103366643630227),(1575,127555698098265),(1576,58639839069350577686372486),(1577,105565330784319),(1578,508942495779250208),(1579,1121531011081502914),(1580,1139543212648267893),(1581,128651115544635),(1582,4611965274043233591325),(1583,7969822190145430036616),(1584,67077390450735),(1585,3813548605203481870206322119778330),(1586,1139545409590984898),(1587,3578961118364319481885),(1588,3578961118364252373021),(1589,75263159416379038799962248),(1590,14564303000),(1591,1134992876326101023),(1592,100617059221639),(1593,4612235521359776063517),(1594,139101174431920),(1595,139101174423728),(1596,1134986279256858705),(1597,702640713217220636),(1598,58033752440692976405446688),(1599,75264635363083714307678375),(1600,62127843434526),(1601,79171347423262),(1602,4612231017210392829981),(1603,9298249016208954138736),(1604,1135033558256771143),(1605,9150675058121249792105),(1606,74962293209700666021634215),(1607,7121289990348647784615),(1608,75264635363083714307678358),(1609,7158129430351393734795),(1610,1117024664487215270),(1611,1062978719843827886),(1612,106115154460838),(1613,106115490046112),(1614,9335115454171306459192),(1615,1121530463808970936),(1616,129758144053387),(1617,79172421288017),(1618,101167352037523),(1619,1121523862913605782),(1620,1135040155125456982),(1621,4612231007314452414493),(1622,842273747377561739),(1623,788223404419457159),(1624,9150404784419448447030),(1625,76473450484239844418912413),(1626,1121523863114940586),(1627,8670843516337842946223),(1628,1094477526137757831),(1629,102816686727318),(1630,842274297670189191),(1631,4612194978516896579613),(1632,9297956197567021146144),(1633,824254950485901447),(1634,102816753574035),(1635,102816686727303),(1636,127001982623774),(1637,9335151512112900571313),(1638,9187523484982486728736),(1639,842270998262898835),(1640,1115169303941853409147990820623885841482375185),(1641,846779546565165203),(1642,549472143847800858),(1643,139104932995265),(1644,55617339958289979032076423),(1645,8928778133259636375584),(1646,4058499894839288782865),(1647,1139547611231748280),(1648,3947882487940049616922),(1649,8892285521561394888849),(1650,3800466176182080233497),(1651,1139544861982597307),(1652,76171513943029441339637846),(1653,128655343706227),(1654,100065758928919),(1655,4243030392569445408790),(1656,8633913992795529732231),(1657,102264782405655),(1658,79167052046361),(1659,139101174431904),(1660,33249260316405857410867214),(1661,9150620988537844391975),(1662,3210012722792375828511),(1663,549472143847866394),(1664,6309281903255759478822),(1665,2398328957002045448209),(1666,36573806464468972835561497),(1667,797172872199274527),(1668,2398355985748178755609),(1669,6442901527),(1670,7449870383),(1671,532543),(1672,516143),(1673,134703195054263),(1674,355810761995763743),(1675,52779779743782),(1676,1098981671493615644),(1677,67077122015279),(1678,67076652253231),(1679,76171514199764862173118640),(1680,563010430923399199),(1681,616549754764057160756215906336),(1682,4501275802401721540637),(1683,139102986404019),(1684,594274090083935931278956806284),(1685,869298093920878737),(1686,1990851),(1687,1099011913835569335),(1688,463918595744325646),(1689,102266796195926),(1690,47282154250255),(1691,47152719038334271444418592),(1692,122408351372412926619615298),(1693,126452025180222),(1694,4612240027708987777080),(1695,1139539910891790493),(1696,123315045737123898500644930),(1697,1139547611231649980),(1698,842258352268427350),(1699,123617129618052973334986786),(1700,67077793472574),(1701,6899789433930282745942),(1702,62128917233745),(1703,7718420539),(1704,65288783485255803557019783),(1705,152464613262206036424844822986513319297041),(1706,93547250088493648476150130517513839081794896723722272),(1707,623994924313468896382766727218),(1708,4612073363733429551135),(1709,797205857883873312),(1710,8389509179),(1711,120960373571611),(1712,1121529914053157048),(1713,562985691509096480),(1714,851216067660742688),(1715,132506923409578),(1716,4058558448232722522134),(1717,136905506881729),(1718,9150269674231536476185),(1719,508966136890122288),(1720,133048289640507),(1722,1010195645752699359689353789506),(1723,70730757670650476347392175),(1724,126451287154774),(1725,134156727853234),(1726,508960090381533216),(1727,9187577528178015174688),(1728,126456052375695),(1729,139102986404025),(1730,9335174030111171993776),(1731,9002857885867223261337),(1732,9187523495984113320089),(1733,265743168031834150),(1734,133049162055739),(1735,67077793300542),(1736,4464391319254534053929),(1737,601711705544336743432958910638),(1738,549472143847866410),(1739,138550948839510),(1740,47282154364943),(1741,4612203964823819771933),(1742,562982942729912346),(1743,136902151209120),(1744,67077390426159),(1745,106994141388997727779078182),(1746,53332085841953),(1747,67075981140015),(1748,76473745663677919288377497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082668,get4 s2082668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165c68c855b0f29 0xaec15f85611b4e 0x1bcc394874105fa 0xbf66cb859d0726) (w 0x338a2b0c9871261 0x346654c88f988a6 0x19546b9c4e30a56 0x1d640fb81f50f26)) (q (w 0x19c35d41f583e2 0xb742718b089b4f 0x15626d5c4a50f26 0x5dc20a86070c62) (w 0x167424685790afa 0x1aea246c1810f2e 0x369c0fa822500d2 0x1e343ab81df03b2))) (q (q (w 0x1e5c13981a90dae 0x36ac14e848d0302 0x16642cb87910f2a 0x365c3c582fd0b8a) (w 0x1e5c39483930de6 0x6046c542738e1e 0x1ca41c986f30e1e 0x362139cd3304e6)) (q (w 0x7d406ccd470c4a 0x6a436b878d03b2 0x7d60c087950f22 0x9cc0fa81a701b1) (w 0x1b5c3c681811b56 0x365c1c986f30e1e 0x1e442e2879705fa 0x34cc2cb87950b32)))) (q (q (q (w 0x366437940d98e52 0x1e4c4c7877883eb 0x694599891506e2 0x17143c581a903be) (w 0x1e542cc879108ea 0x7d46cb86f30b2e 0x1ca406c878f0d76 0x269453283931a66)) (q (w 0x1e5406c878f08ea 0x34cc2cc85970f22 0x3666cb87290eb2 0x19e03480670ba5) (w 0x6041478b8919bd 0x2e64518846d0f1e 0x16642cb87910f2a 0x335c3c984f91a66))) (q (q (w 0x1bcc387872901b2 0x1a617e8d970726 0x1aea06cc4e30a55 0xaec67f41f599da) (w 0x1e646ac872884e7 0x11d45e8429d8d76 0x6245b9879101c2 0x1a43bc88af09fa)) (q (w 0x19e413587291aba 0x355217ec79704f6 0x164c0d48a3d03e6 0x1bcc3bc83938582) (w 0x1d5c35d815105fa 0x1e643c586d70f1a 0x1e5c14e82790e52 0x175c1ac8d4085fb))))) (q (q (q (q (w 0x218451e85af0396 0x1d5c0a882c10b26 0x1ca43c586d70f1a 0x32a435d87950f2e) (w 0x1e5c14e827905fa 0x186420f429d8f32 0x54451e42fd8bc6 0x107e1e48b4a86b3)) (q (w 0x2812246c47d1441 0x28411546078466 0x2860d482a70546 0x34ea30cccc10e51) (w 0xbfc1358ce9090a 0xb042c981a90c32 0x141c14e87290f32 0x1e642388d5c853b))) (q (q (w 0xa7614e87930e52 0x2dcc1318b0f181d 0xa743a046198312 0x29961248870853b) (w 0x1e2c3a08da50539 0x170c6598698853b 0xc0c15d82bf03e2 0x6a43ac84e305fe)) (q (w 0x2d2e47b826b0e52 0x2e2627182bb1611 0x20a664688291821 0x2e263948b891071) (w 0x2452607c8390e51 0x26dc131847903c2 0x303c15d85bf0492 0x138c41481f11712)))) (q (q (q (w 0x20b2414c0690eb2 0x924122847b1996 0x62430c82630466 0x20a43c884fb0f1e) (w 0x20a603487591696 0x35ea335c24d0cd5 0x1e52416c2330ac6 0x2abc4168b4b94f6)) (q (w 0x2e2603487290352 0x2972607cb0f1821 0x2e243c88c118352 0x20a63c988290e52) (w 0x11aa5c4ca991825 0x20a43a04c8d8742 0xa140344829853a 0x101454486989967))) (q (q (w 0x12dc2c4844308ba 0x1d6456c8569155e 0x2ac437b4cc180d2 0x33066598cc09997) (w 0x2b6444184fb0b95 0x1e442cc80690352 0x5ec60d4ce98e52 0x1e4c6608ce89a67)) (q (w 0xa743a0878b1052 0x330606f88369053 0x1ca40d48d4d0ae9 0x5dc442862499d3) (w 0x33a44ee85970306 0x1ca436b878d0f1e 0x12fc3cb806904aa 0x106423a8d708307)))))) (q (q (q (q (q (w 0x1e2c39484710306 0x60e28380690de6 0x1e442798c110e51 0x1bcc41487410306) (w 0x350c1b5845c8307 0x21c2238c86919be 0x304665985070ad2 0x15a412284b51775)) (q (w 0x32cc60889b715b2 0x20a40c180690eb2 0x16fa0c1c29d0de6 0x1ca40d485631266) (w 0x11e454789149053 0x73c45d81f11052 0x60c14e84e30e82 0x2a3e6b287289053))) (q (q (w 0x2e062e18c691701 0x24c2608c4751549 0x138c1b44cb38796 0x33a615d883286d3) (w 0xda43ca859707c9 0x73c39481a91052 0x2a3a1f2c29d0306 0x60c3a088298402)) (q (w 0x1e2c0d48b80951f 0x2e0426b8c1c9703 0x1e3c3948201151e 0x1d0414e87930f2e) (w 0x1a2547c3e50306 0xf8c2334b819822 0xd242aa84150a7a 0xefc1e186250c16)))) (q (q (q (w 0x1e542cb8575168e 0x80454784851702 0x12fc1f2879309f2 0x6a436b878d0eae) (w 0xa743a0878b0e52 0x15621f2c7970306 0x10562bc857d07ce 0x1e4439485991b41)) (q (w 0x12cc1e5852c8a7b 0x15d64c085c28aab 0xf960c183e50a79 0x138c3948d6517d1) (w 0x2a3e39481a91696 0x2a6432a83c90ded 0x2a3c0f881ff01b2 0x1e3c281875909c6))) (q (q (w 0x12c456c453d8a7a 0x1e4a29ec0690a7a 0x1d041f2853d1052 0x146237bc29d0306) (w 0x11e464b84d71a9a 0x20e415f869908e2 0x1e2c3948759050a 0x80427c81cf00d2)) (q (w 0x127a547c53d0f26 0x117449e4b4786c2 0x139c56c84b5066e 0xc0415f869915f2) (w 0x1a439481a90eb2 0x1e4c10086f7151e 0x1d0414e83e50a7a 0x15a45f946f78306))))) (q (q (q (q (w 0x14f43c98829127b 0x1d040c183e50dee 0x129460a4183853a 0xf966598a8c853b) (w 0xa2c25a84230b15 0x1e2c6d281828a7b 0x80459641838e82 0x20a620288688def)) (q (w 0x2a36122824b04c5 0x2b3a547c2c11b39 0x1946194acf847e 0xec61d8852895f3) (w 0x1fec03482810305 0x8545024b2d8306 0x25525a5c2890962 0x25563a8878903fe))) (q (q (w 0x206640c88bd0f69 0x30045c0c27105fd 0x1e1260ec7510e3e 0x1e1a6a3c7c109fa) (w 0x3536233840d179a 0x9c448182230fe9 0x1cfa3fac1ed02f6 0x2d0c3fa8d599332)) (q (w 0x26643c347f5902e 0x1eea3fac7f51acb 0x1fd26b8c4fb0316 0x173a3fac13d022e) (w 0x35c431d4d8b82f6 0x362c15a810f0b96 0x1f0c06e859105aa 0x103442d87d10d92)))) (q (q (q (w 0x7ac0d981b10fea 0x43e0b7881703da 0x1c3429682711271 0xeb41dd8bdf0e7e) (w 0xeec3c347f588d6 0x1fd63fa8d649ae3 0x5e261ecc3d0271 0xbfc180826d040a)) (q (w 0x175c104807a9b43 0x350469c8da10596 0x35c66b88da188d2 0x1b8c3a787d10d92) (w 0x102c42d87710f62 0x43c02f87f5081a 0x244a6d3c817027a 0x20040ed4dab83fe))) (q (q (w 0x36ac6ac48018602 0x22926d6c8171686 0x36b46b24daf84e2 0xf041368b909b5b) (w 0x2e466d088a51066 0x1f4436481ff00c2 0x1dc43d886e30e9e 0x1034205840710b6)) (q (w 0x4f46d381371b5a 0x244c6ac4da7902e 0x35940f888171686 0x36c603187869687) (w 0x1d3c3e886c91722 0x216c3b887b10dc6 0x2d0c206840b080e 0x4f440b8da703e2))))))) (q (q (q (q (q (q (w 0x75e0bd81d69723 0x128c2bb85a91065 0x6c44584da78a5a 0x1d5460781871692) (w 0x45c460846b0776 0xeb46d38bde9b67 0x4dc0ff846708d6 0x266435c4da79b66)) (q (w 0x369e6b28d591b4e 0x36ce0048187181d 0x343c6d98cad1089 0x31e42354db59142) (w 0x23046da8da71b6f 0x27260d889c89b4f 0x11ac1dd8cad1161 0x27226dac8031182))) (q (q (w 0x36d410d4db999d2 0x32b431d4da79b4e 0x16944194cad9b66 0xeec28284690b96) (w 0x32b409b81ff0f0e 0x32b6687840d0d92 0x23044018db90c75 0x1b24656821b03e2)) (q (w 0x369c206874f0fa2 0x4f40b78b911182 0xbfc2d484669723 0x32b613885a98af6) (w 0x199409e86491806 0xad2601c40d0c9a 0x45c5744da785aa 0x198c601816f1b6b)))) (q (q (q (w 0x2d0c3fa4b919722 0x7b40bd8cfc9b73 0x1dc46b84dbb84d6 0x241a6b8c6e30f62) (w 0x36ec4624dbd84d6 0x35c402f8dbd00c2 0x1034205885b0d92 0x1fd2462cbc71b72)) (q (w 0x23143e8840d1b7a 0x10346dc47f5978e 0x2e4409e87f50e9e 0x231660186628feb) (w 0x45c5a447f58fea 0x2e4414187f49693 0x10346568b268feb 0x9c45de868e964f))) (q (q (w 0x103440b85a9081a 0x7c429687ca9723 0x15f418184a30a22 0x9c4601c46b075a) (w 0x205c2068b910e3e 0x36e65de87d09723 0x6cc277838f0881 0x40415c852b015e)) (q (w 0x177c06182350f92 0x1b404087870c76 0x1a9c226813d00de 0x1f22061c7d102ca) (w 0x164447a85b314c6 0x30c0f581b30f86 0x113409e8469075a 0xb343e881650d4e))))) (q (q (q (q (w 0x1a9c6dc84050fa2 0x4f43fa81651722 0x7241c2884c8187 0x11a40618107024e) (w 0x1dc413688fd0602 0x113438e86e30f62 0x101c20587d1059a 0x5945c886a71b72)) (q (w 0x233409e87f5102e 0x4f45c887d10d4e 0x30e3fa881702ca 0x1d443a78cab0d25) (w 0x16d42c785568393 0x182431a83830b66 0x7cc1368b410bae 0xc0423488cd071f))) (q (q (w 0xb345de840b080e 0x1f44353871d089a 0x2e443b887b10dc6 0x205c0e480c3026e) (w 0x30e3fa8165027a 0x13be0d8822f11e5 0x200c4608bbd0c72 0x23d4277884291eb)) (q (w 0x23d640188c1081a 0xb340d8806d1671 0x23d43e886a70c76 0x23d668788c11006) (w 0x98c15c817b11c5 0x2ce644d86a494c7 0x1ac2828a63047a 0x2ce26dcc1370d2e)))) (q (q (q (w 0x1a5c31c85051972 0x23043448db90236 0x2ef468788f5026e 0x8bc5314b39881a) (w 0x1e246dcc06b0a0a 0x1b2c68788f5026e 0x13543e24dbb9672 0x6342e584790b2a)) (q (w 0x1f3c13282670562 0x210c2828cb901c2 0x36ec08d843d0f12 0x23d409b88c11672) (w 0x13fc5234b399a1e 0x444e087c31b77 0x1f443b981371972 0x1f0c27f889a9b7b))) (q (q (w 0xae40708011036e 0x1dcc68788c104ca 0x23046de87cd045e 0x1f4468788f5026e) (w 0x23d609e81651672 0x1dcc65c811b0021 0x10c47e80949b7b 0x11a431d83ad0092)) (q (w 0x343c09e80f301c2 0xd045b887c28087 0x11e43c384d5012b 0x18ec0c6843d0f76) (w 0xac408d817b0f9a 0x36f4021826504ce 0x1a9c22682cd11ea 0x59409e8b390fa2)))))) (q (q (q (q (q (w 0x30c021c1c91182 0x30e3fa8165027a 0x10345e3826b0b51 0x300c3a840f38392) (w 0x2f1c135840d01e6 0x1f4446686a681e7 0x2f1c079874f0b53 0x1fd40b280c304d6)) (q (w 0x343c48140c3827a 0x1af406e8d0f11fe 0x1d0c388885d022e 0xe1c0e584088feb) (w 0x1fd21c3c5af0602 0x1026061813d1b6a 0x5ba47ac85d1199 0x343c47a44098812))) (q (q (w 0x23d63d387430d36 0x6dc4638a470f3d 0x99407080110362 0x23043d3875d0572) (w 0x1e845088576918f 0x113c26b84a7070e 0x16c42d7827903e2 0x1e8c2a988cd0602)) (q (w 0x231c1c3c23d16ce 0xb343ad86d90f36 0x29f43d387430d36 0x113e3d387430d36) (w 0x129e070811b108d 0x1e6c1c388c104ca 0x1a6c166875b0db2 0x113c53e83878f4e)))) (q (q (q (w 0x59434d8d0f11ea 0x1d0c3d287a70812 0x1c32061c13d0186 0x100a204c6490776) (w 0x138247fc3170636 0x11a40e5850f0706 0x7fc419450f8b6a 0x300e1ef84409423)) (q (w 0x4e42c480470842 0x31411b8249046a 0x1024234404785aa 0x5940238da69b7b) (w 0x102423540478186 0x9242c44dbf880a 0xf043054dbf9b7e 0x3706234840b080e))) (q (q (w 0x119c23583c51a81 0x74c0f481369b87 0x11a6e2c17b03e2 0x2d446b4047822e) (w 0x172a46bc88d0d8a 0xa440234dc79a1e 0x371418040478186 0xe8c34b4dc584ba)) (q (w 0x37141668dc98802 0x101401580dd08d6 0x13944d487c69b8b 0x1f043c284d309ae) (w 0x172a6e5c5910b1e 0x2456b4dc59b8a 0x372e2c78dcb0c5e 0x16242c384a31b8a))))) (q (q (q (q (w 0x343c21e82370492 0x371605882b10446 0x1a3c6e6c2cd1a45 0x4f408d8dc49b9f) (w 0x1f026e2c0c3008e 0x143a6e8c5910b1e 0x1f8a240c5b50902 0x11346e445b58682)) (q (w 0xac06e846b1a46 0x128c6e584050b96 0x265c15d85890b0e 0x13842d647e38566) (w 0x13dc27e83af0b12 0x1a5c202840b080e 0xb2c47f84670d3a 0x172c2348d23059a))) (q (q (w 0x13866e782cb81ba 0x1a8c09b82171a3d 0x140427b85050d3e 0x18e434b80090b96) (w 0xe3a270c4e1089a 0x2ef44668301080e 0x6cc2348137076a 0x1e143e0844d059a)) (q (w 0x1c6c3b686e10f5e 0x13842c8858f0d4a 0x10ec08c8aed0fc6 0x4f46e2811b087a) (w 0x11c0b780c30ade 0x21fc2c5438f9a1e 0x138623385df080a 0x101c28083410335)))) (q (q (q (w 0x177c27083b5075e 0x1dd42b7846908ce 0xd0443f419b8f66 0x16b623584010772) (w 0x11ac0c083b910fd 0x161c6578405026e 0x974124817b0b12 0x1f8e38f82230562)) (q (w 0xd042e585390805 0x66e270819b0a02 0x16242c384050b59 0x1f140d9870289c3) (w 0xec229cc4fd0a0a 0x6040f887cb10fe 0x1ac0ef81db0402 0x16543e281b3026e))) (q (q (w 0x265c0d285390b96 0x2457687cf09c2 0x10ec08c87891086 0xe3c38f80dd0236) (w 0xa4468780c3027a 0x2d4449438f8186 0x22a42e545ad912a 0x163c4b58d0f0b0e)) (q (w 0x22cc21d8aed0d8e 0x29f43658689059a 0x343c1c786cb0d12 0xe3e02380c3027a) (w 0x35fa454c2bb1a45 0x9246bf48b38abe 0xb2e17482ca92d7 0x1ac2f982f903b5)))))))) (q (q (q (q (q (q (q (w 0x6940d981371b8b 0x372617482bb056e 0xebc2038a1d0a1d 0xc042348467076a) (w 0x101c50e84808a1f 0xc0423383850816 0xba4234812711fe 0x1202093c2cd01ba)) (q (w 0x102c20385890aa2 0x23fc1808467080a 0x1182240c2cd070b 0x12043524a1d8366) (w 0x22cc16585910b1e 0xffa165c0dd05d2 0x327a6e5c3cf080a 0x1a8c3508137103a))) (q (q (w 0x13dc27e85050d3e 0x1a5c2e58dcf8a02 0x32be0d98cae9ba7 0xf24016807f073d) (w 0x6441a684b90c72 0x3d421180f915ae 0x11d40d984c9036e 0x16242c383230872)) (q (w 0x2bb45b182b91812 0x1a8435282370abe 0x11346e985910b1e 0xba41c7813d0596) (w 0x1fe061804702de 0x3e6347844d1b99 0x1c6a0c8c2e90709 0x113407c858f1166)))) (q (q (q (w 0x30c09e807f0d1e 0x88c520407f808e 0x30c148807e869b 0x1dfc4f3878280ff) (w 0x224a6e6c50309f2 0xb342e5886513ce 0x279e09e82e50d12 0x1ed26e6c5051b99)) (q (w 0x161c0d987bf0962 0x37561228249056e 0x2bb42c483cf1425 0x1b0435c83410abe) (w 0x279c2c78cc90d8e 0x284e03f80470186 0x284c13588cd0d11 0xb9403f8047027a))) (q (q (w 0x11c03f8c070d5e 0xae46ea870280ff 0x140427b84fd0a0a 0xa443c485cb0a72) (w 0x284e06e8dc48e07 0x371615d8a831b91 0x25ac15a82511afd 0xcec20584009aff)) (q (w 0x37565a088329b93 0x9b44e34dd7826e 0xb2415a81790446 0xdd456b49c78576) (w 0x1f141ef84410642 0x1f3c2c485950842 0xf7e11b8249046a 0x16543e78a5f15d9))))) (q (q (q (q (w 0x10146eb81b30f8a 0xae415a82510b12 0x372430489c707be 0x35fc223844b0f12) (w 0x1aa437287b30eea 0x4f414883df81ba 0x1fc600871f0e06 0x1b2c0618047071e)) (q (w 0x1f74532407f80fe 0x268c09b438f8312 0x1a5c31c88030e07 0xa2c69149c79182) (w 0x46c4e382cd089a 0x271e09e8d0f0516 0x8f413280f515dd 0x3d42c44a658516))) (q (q (w 0xa2c15a826504a2 0x6c41c781ee9803 0x8bc600438f80da 0x18e24e3c9c71baf) (w 0xe126ecc6a51972 0x8bc13280cd089a 0x4f408d8dd9059a 0x16442e3828b1182)) (q (w 0x271e6eb89c70b1e 0x994070811b1085 0x8bc4e3828b1182 0x30c023807f1bae) (w 0x1c1c1358a4080ff 0x11ac25889fa938f 0x140427b87470e96 0x271c39f83bb0b96)))) (q (q (q (w 0x205c359864d0446 0x227c0d98748938f 0xae439f85cb09fa 0x271e40b8117138e) (w 0x1d1c4fdc47516c5 0x1cfc1dd80631a62 0x16442c787490e9a 0x594359864d138e)) (q (w 0x5bc4e3c751027a 0x376644f85ca9baf 0x376e3a582171321 0x140427b83ad0e8e) (w 0x1cfc6ec85cb08d2 0x1d44349844d027a 0x377e21d8aec9bbb 0x163c3a682911165))) (q (q (w 0x11346eb88171bba 0x30c09e89c70d26 0x2112459c07f0ea2 0x375e2c489c79832) (w 0x230413280f501c2 0x22cc061822f0516 0xd440f7407f80fe 0x6cc0bd858b093e)) (q (w 0x1e843cf825d0962 0x13dc27e81370f3a 0x172c13585050a02 0x374111877b0be6) (w 0x369a1a8c7110d7a 0x30c0b78351022e 0x7a21a8c07f10ea 0x22ce0d982b91b16)))))) (q (q (q (q (q (w 0x20cc50881f1026e 0x5bc3bd81171b8a 0x16443cf8d0b0d7a 0x4f432b83510b8a) (w 0x1c4443a87a70e86 0x2143ee435180fe 0x12c410b81b30a5a 0x13f43ce87a10f3e)) (q (w 0x1dec2e5850109ee 0x368a042cd1d026e 0x2cfc0c083410bca 0x8043d0855d0f3a) (w 0x1b643cd883303e2 0x362e3d182cd0eba 0x1e9c2c782370f45 0x368c6ef82b89b47))) (q (q (w 0x1dec6c581370366 0x16442c7879f0f46 0x1a6c35e80850b8a 0x1c4443a835102ca) (w 0x1e9c3a180c3027a 0x11c0b7435180fe 0x200c1c78846808f 0xa2c4608d1d026e)) (q (w 0x9942538c00871f 0xe3e14588c1071e 0x1e8c08d8cb9108d 0xe3c2c78b67118e) (w 0x230403f87a7008e 0x343c1a880c30516 0x29e2023c07f0e86 0x1e0c22684b11406)))) (q (q (q (w 0x140c27c86970efe 0x1e2203fc5cb0a0a 0x1fe09b807f1346 0x2f7c32985df0cbd) (w 0x30e156846910ee 0x1624250840514d5 0x206411b824908f6 0xadc43b81e10366)) (q (w 0x4f406188a9061a 0x373c34b40c381ba 0x11340618dbe86a3 0xa4c1a8816b027a) (w 0x20943e540c382ce 0xa4c061878909ee 0x59c09e807f0b96 0x327c2a2849a8187))) (q (q (w 0xe3e43f849e86a3 0x21942828877026d 0x30c16786b90b96 0x216c23340c38526) (w 0x119c2068662894f 0x13cc3c145459a9a 0x31ec410487589fa 0x31e441048a98d4e)) (q (w 0x1514454844d0fa2 0x59c535c13d0a8b 0x1972061c0c302d6 0x21dc0d9887517be) (w 0x172c15d84690566 0x31e42344d1d9a46 0xa4c0b5813d1a3a 0x14e416782b29a3b))))) (q (q (q (q (w 0x374c22687890b96 0x59c09e807f1a3a 0xda03fc0c30526 0x268c35c40c386da) (w 0x59c03f8a6a8a73 0xee432f407f82d6 0x196a5efcbdf0ca6 0x2f7c258877f0776)) (q (w 0x11a4233840514f2 0x162452881de9a3b 0x119c68e84050302 0x29465cf8dbd0526) (w 0xa4c234882517bd 0x29462e28a51026e 0x1a94235840510d5 0x34762c7844d18f6))) (q (q (w 0x146c0e5820d0bad 0x29e4251887f1352 0x182c698846b080a 0x112c06e80631b92) (w 0x19943c48c79088e 0x1ecc37286a90e3e 0x4f45288d1d0eea 0x1fc2e2816b02ce)) (q (w 0x2f3435c407f8526 0x1fc3658c070c86 0x29ac0b58167027a 0x1c7a03fc16b02ce) (w 0x72e409857105e6 0x22fc09b407f80fe 0x28ec60c88b11346 0x99413180f501c2)))) (q (q (q (w 0x1fc14388c1045e 0x15c6117807e841b 0x163c3174813808e 0x28ec4358c191086) (w 0x204c13280f501c2 0x1fc14388c1041a 0x140c3bf420d808e 0x8342a248138a0a)) (q (w 0x11c0b58167027a 0x8bc45f8262841b 0x3444071868d14a3 0x11c03f8287041a) (w 0xd462588350841b 0x13dc09b85090f41 0x1e8c2c785cb1346 0x2ee43d3877b046e))) (q (q (w 0x34762c8879e94d7 0x1e840d982151789 0x13f427b81370f3e 0x1dec3ae85cb1346) (w 0xdc40d289bc978b 0xd0461781df0922 0x2f0c22049bd8302 0xdc41e781b3042a)) (q (w 0xeac20181370f42 0x34c41a089bd1946 0x1dec03180dd0eba 0xb3c15a4d4d8cae) (w 0x11d42a7843b1b4f 0x16443cf8d4d0f3a 0x35363d38bc50b8a 0x35343d1858f1789))))))) (q (q (q (q (q (q (w 0x2ee435e87110f4e 0x11c0b5820d14d6 0x211c167886e978b 0x2304117826501c2) (w 0x11c1068bc5050e 0x836221896a808f 0x1e1a5e2c047027a 0x17c0878b43081a)) (q (w 0x4f40238443179a 0x35942058d70821f 0x4f40878a4104e2 0x29246e0410f902e) (w 0x1dc43d886e31aca 0x2844520827104da 0x2f3439f810f026e 0x205c0238443027a))) (q (q (w 0x88c221813d094e 0x962087cbc5008e 0x1c7c3e880dd04e2 0x2f1408784a78ea2) (w 0x2f144628223102e 0x110c09e8d7e821f 0x1f0a462c0470862 0x91415b81b31486)) (q (w 0x7242188b910f0e 0x205c462810f02ca 0x1e1a5a1c13d008e 0x2d0c09b8b271346) (w 0x129c08781650392 0x4f41118817118a 0x2d0e5c881c8964f 0x2c9c2c8858f0a1d)))) (q (q (q (w 0x1ec43538787059a 0x7242538b430ee2 0x4f40878165118a 0x205c11180470886) (w 0x129e1248c9e821f 0x1b0c44684fb0d82 0x141435c488d901a 0x223614a888d118b)) (q (w 0x2c9e2c782370d8d 0x4a415b888d1b8e 0x1acc365816f025e 0x2f162028bbc911b) (w 0x22340b28b2713cd 0x1acc36580470886 0x1b22446c10f0d5e 0x4f4087888d1882))) (q (q (w 0xad2087c0470886 0xfca446c12f0252 0xad41288589080a 0xfce023810f0862) (w 0x6cc3e184fd154d 0x1f342c789a3026e 0x72440b8b430f0e 0x2c9c5c887d0964f)) (q (w 0xae409e83f30392 0x10c415a82510a9a 0x11c087888d085a 0x279c47585b087e7) (w 0x1b2c35986af0b1e 0x9442a683f30d8e 0x10b421882b50576 0x11c221810f111a))))) (q (q (q (q (w 0xfce2c8871e821f 0x43c4f3c43111bd 0x2c9e117810f808e 0x5bc2188c010085) (w 0x4f4593888d13ce 0x15c4021c10f008e 0x15c61288588821f 0x99415a80f50a8a)) (q (w 0x1fc1438431021e 0x4f4021816702d6 0x129c3d04043808e 0x60427c807f8f3a) (w 0x1840ff825d03b6 0x18606e82230dea 0x172c27984fb00fd 0x1840d9879f0b22))) (q (q (w 0x4a415b8657034a 0x343c3d3812f02ca 0x11c02186bd0e86 0x5bc6d1808480c3) (w 0x1fe02187431a1e 0x1fc09488df00c1 0x8bc3884061808e 0x23d2030c04300c2)) (q (w 0x8bc021813d0fea 0x21447a406180c2 0x15343d1858f118e 0x10b421882b504a2) (w 0x18444689e702de 0x1e9c09e87431a1e 0x29aa030c0470086 0x1842188da7045e)))) (q (q (q (w 0x25e2021c0470086 0xdac213404784de 0x16242c383ef00c3 0x2165c387c680ff) (w 0x1c34087c4330e31 0x141427c8782825f 0x2424595866c894f 0x24244a486708deb)) (q (w 0x33b406986688feb 0x22364a285ca81a7 0x12c42c548c7826e 0x18462b486109213) (w 0x170a4a4c4e709a5 0x117622e833709d2 0x2902491c5031245 0x36ac321497984e2))) (q (q (w 0x138c3e14a6b8d92 0x138c3614b278f92 0x2cae27c84ff0d8a 0x16fa5a1c40d12e9) (w 0x1e825c3c2d71a26 0x116c56e4c018402 0x23c5f04d4d82de 0x1dfc25884e30a4e)) (q (w 0x14144a28503094e 0x35c616b893c9acb 0x6046d1c34116e1 0x18bc42986231b7b) (w 0x3c3aa876716f2 0x2b5c004831f001a 0x11ec6b884e90c22 0x36fe0218137046e)))))) (q (q (q (q (q (w 0x188c06e8341114d 0x214c31b806b0772 0x34007875516f2 0x2b5c1928009063e) (w 0x138c2738611080a 0x10c09b8d651b7e 0x36fe1928ad6914f 0x16543c24dc18a92)) (q (w 0x229c6124dc58f02 0xaca453c0431a9a 0x29dc3e3485f90be 0x371e16b885e9a9b) (w 0xb5c15a843115b9 0x229e45380431b9f 0x374e2e184310569 0x139c6eecad70c21))) (q (q (w 0x1e8c2ca879f1bc3 0x373c612875d046e 0x229c3bd89a30086 0x10cc36248a7826e) (w 0x18440aa84051bc7 0x27fa6f2c6b9027a 0x2cec3624de78402 0x37ae15d8de982aa)) (q (w 0x10c4538de50d79 0x13e42718782914f 0x11aa6f2c505128a 0x2f7c2344ded97be) (w 0x37c62ca89a29bdf 0x2be26f9c4431405 0x216257cc1a503fe 0x37d656e86110846)))) (q (q (q (w 0x1d746fa4df78e7a 0x45c54985c09bf3 0x258a6fdc45b05b2 0x15ec1e7853b0aa2) (w 0x9642e58223147e 0x1e1c06e8271081a 0x1f224b1c6b90e1a 0x10cc3f64dfd9bce)) (q (w 0x2e0408747ed881a 0x15442e08dff8576 0x1fb620684310fda 0x2024700ca410d89) (w 0x1bdc38c4e0384e2 0x37fc15a82231c06 0x37f437bc40d0fda 0x155419b4dfd89ae))) (q (q (w 0x152c0f883d908fa 0xaec2dc88330a9a 0x16543e6823710be 0x1dcc36487c31346) (w 0x16e627484e3026e 0x217c20689811a4d 0x37fe4cb85c09a4f 0x349a701c3ad0fdd)) (q (w 0x37f427185b905ae 0x16e609b8de512c6 0x177c419844312d9 0x1bdc36487c90402) (w 0x33ea37bc4a712c6 0x88c42c825d1966 0x1c743b98dd30b86 0x1c7436480dd05ae))))) (q (q (q (q (w 0x327415d8b8092db 0x14aa702c40d04e2 0xb5c2ba4e039c06 0x16e437b896d081a) (w 0x15622bac137027a 0x18c43138a8b0a62 0xee41d783290bc6 0x11ac23383e30682)) (q (w 0x10344d18a3f0802 0x1d3c38380dd1386 0x1d1439d86b30e7e 0x4dc2ce813d0aea) (w 0xacc4378bee8ab3 0xbfc15d85759ba6 0x229411182010f42 0x1c4442e80dd0be6))) (q (q (w 0x5bc2ac86bd0e86 0x10c09e88a71bf6 0x132c5564559826e 0x170c496844100a2) (w 0xb6408b85c11a86 0x217a028cc1f08b6 0x16543a448a7845e 0x8f415b874d036e)) (q (w 0x32f2556c86f0236 0x26a43a54bef81c2 0x381e2ca863c997b 0x18dc31785cb09c6) (w 0x22c42ff8de71306 0x135c6f28cbb01c2 0x10c421d811b0b86 0x382609b8ae71182)))) (q (q (q (w 0x13542e58e070c5d 0x22c42ff85051306 0x10f415782ad1472 0x298a703c43b0236) (w 0x297c5624a6380d6 0x368c31e45bb8b76 0x1eea562c62f0c46 0x2c9a04ac7cd012a)) (q (w 0x273a6d1c7cd0b2a 0xb5c7044e0b881a 0x2112707c0431c1b 0xb5c4608aad17de) (w 0x10c707889f0b96 0x3c41294bef8ab2 0xb5c1178ba504ca 0xa0c021855917de))) (q (q (w 0x1f2a2acc8a10ab2 0x2a4a5f7c6a3059a 0xaec5084a9385aa 0xbf61aa82fc9c1f) (w 0x11a4235837f088a 0x14141dd83a70752 0x1e343bc87990caa 0x156409e80ed0eae)) (q (w 0x1fac09b8b9f0ade 0x1e521aac5590f16 0x172c2af8e118b1e 0x2742709c5050b12) (w 0xa443cc8e13080a 0x1e2c709c7790d32 0x156409e835502ca 0x2d021aac7eb026e))))))))) (q (q (q (q (q (q (q (q (w 0x21546814e158c12 0x4f43a086bb0caa 0x1e6442a8d369c2f 0x9c44664d378e82) (w 0x1a743458e149c33 0x385c0b28d368d17 0x4dc2ac813d06aa 0x36ac3cb43558fd6)) (q (w 0x37d234ec70f0caa 0x24bc2ef4e178eb2 0x35d2497c2010772 0x6ec15b4d75875e) (w 0x170406a84310072 0x217c11182490be6 0x7e45c485d509c6 0x1e4c18181f303e2))) (q (q (w 0x1b5c3c68757125e 0x4dc282870f0eb2 0x112c223860a81ab 0x11a46ba84668bab) (w 0x1aec48080d49aeb 0x1e2c3a0877910aa 0xd5470b80d58fd6 0x298a1aac559027a)) (q (w 0x226c3ca4e1b845e 0x351665c8d449c3b 0x14143cc8a651c39 0x1de470b88a1026e) (w 0xada532c3550ab2 0x45c499850515f2 0x5bc0ff8779027a 0x228409b86550e82)))) (q (q (q (w 0x35145314af98ab2 0x8f4466826b1182 0xb3422688610f2a 0x4dc28287970f32) (w 0x175c4e18d749a8b 0xc04164830304f2 0x8f453b87949aeb 0x2e24271879110be)) (q (w 0x1e4c0f885050eb2 0x35d416b81370402 0x1b5c3c68757027a 0x17526bac1650d32) (w 0xc0c13c85d71386 0x182270ec3010592 0x111c2258b411386 0x8f46f887949c3f))) (q (q (w 0x170c271879110be 0x8043c982d7026e 0x35146ba84431c3a 0x2be40b286990d76) (w 0x1e2c3a087790f2e 0x4f43ab878d0dae 0x1564450813706aa 0x8bc54d435594ca)) (q (w 0x29961608a108ab3 0x2be63d386570e56 0x28446a2c29903b5 0x37c60aa86c49aeb) (w 0x74441c4e2189f2 0x255a711c5c5054e 0x29943c4495788da 0x3682532c7270ca6))))) (q (q (q (q (w 0x368606e83bb1b92 0x1c8c396864b0e72 0x2842712c7050d9e 0x164c33289550532) (w 0x299471285051346 0x25560c18af9173e 0x1b2a532c5931345 0x1ac457cc8c5186e)) (q (w 0x1ea712c13d12aa 0x192c1dd8e2783fe 0x1c9c36787230e5a 0x170a714cb9f0e56) (w 0x14146f286531c1e 0x35d60ff8d749c1f 0x19844de8a310cb5 0x165c6ba86530cba))) (q (q (w 0x38ae5cf85cb0b32 0x247415d8b3b0e31 0x1c5c38d855b1a86 0x38ac2e585990b2e) (w 0x38a4716c45b1c1e 0x60c09e816f1c5f 0x37ac6a14e319c4a 0x116c2e585970d8e)) (q (w 0x1ac409e8e2102de 0x222c40a8e251c62 0x29f41c24deb86aa 0x113416685cb0b22) (w 0x1ce434880dd0a0a 0x388638287270d62 0x1e2434b844d1b99 0x276c3c44e258a0a)))) (q (q (q (w 0x1ef42aa89e29c63 0x1f3c3e589bd10fe 0x165c0f882010f8a 0x268c41985930b32) (w 0x276c3654e3380d6 0x38947188e331c6b 0x29f407c4e379132 0x38dc38f868f0b26)) (q (w 0x12c46664a7d9c42 0x9ac2eb872f0baa 0x22e4452817d0302 0x333639687230d9e) (w 0x6042348ae30e5d 0xbe42eb8cfd0baa 0x1ccc66681f103f2 0x1b3c15d82c9125e))) (q (q (w 0x3746e4872d0e46 0x101c4ec492f80d6 0x175c2ea846708d2 0x24bc41981f303f2) (w 0x1cb434880dd1b92 0x1c9c35886cf0e46 0x255c3bf492f8e0a 0x28c45cc826b0b0e)) (q (w 0x1e043c282ff0ab6 0xafc2e585990b2e 0xa5c50949578d2e 0x20a43e042978532) (w 0x1ac1a089bd1372 0x1f042ae87b49053 0x36fa4ecc7670f7e 0x3645cc88690792)))))) (q (q (q (q (q (w 0x1f1a571c7b70f72 0x2b8e5718a311b0a 0x804135882913b2 0xa5c41982ff03e2) (w 0x255c4d185990b2e 0x255e1008df09053 0x20a434482bf1072 0x3641d68d309053)) (q (w 0x16642cb871715c6 0x9ac55389d98e32 0x20e417f81f10402 0x1abc347806b057e) (w 0x359449788290e1a 0x594445813d14fa 0x20a415f8e3295c7 0x1af4395869b0a0a))) (q (q (w 0x4f4571877b0e22 0x20546f581651116 0x33f2571c3550306 0x2e02666c30303a6) (w 0x35d43298663052e 0x1d7a6b2cb9f0b96 0x1c346bac64910b6 0x116c7078d650e22)) (q (w 0x4f44aa8e2902de 0x4f45354dbf8306 0x20544458dbf0d5e 0x2e02535cae306aa) (w 0x1b2435786b1057e 0x28c2e84dbf8d12 0x7cc0fc857b147e 0x103413888a51482)))) (q (q (q (w 0x174639387371346 0x37ae4b18bab1c45 0x268c2c98c1d0fa1 0x37c62e888991bd6) (w 0x37ae34b82bf1bd5 0x2c9c3e68d1901b1 0x2484593c7c90f86 0x7c410082ff04e2)) (q (w 0x165c14b85991066 0x37c46f585051346 0x35a417f4d198ba2 0x217439585051ad3) (w 0x346606e8d190ef6 0x9e40f985d70ba9 0x270c17f883908ce 0x1c7442d868f057e))) (q (q (w 0x1c24388870d0e0a 0x60c68c87130d9a 0x29ac0b28dbf1a33 0x2054445813d15c6) (w 0x26f43a34a6b86aa 0x1d443a687491462 0x26f62c985970b32 0x19435987070b96)) (q (w 0x3562571c73f113e 0x4f4571874f081a 0x193439088151116 0xd5453587430306) (w 0x2ecc4de8dd895c7 0x1acc383873f113e 0x1d2c62c8748937b 0xd041dc85991516))))) (q (q (q (q (w 0x1824314873f1bb2 0xe041a98443088e 0x10344dc846b08ce 0x1d144de874f0392) (w 0x1acc38386930e76 0x1d0c3908ae302ca 0x2054445813d14d6 0x1cd20e4c3550306)) (q (w 0x1ac24dec58f15de 0x1c9c1dd806500f6 0x222c09e864b03fe 0x1c8c3678183102a) (w 0x26f2535c3550e5a 0x222c28285cb178a 0xb240cc827c937b 0x2b8e180830303ba))) (q (q (w 0x128c2a48b1d0e5d 0x156c66f86f9193e 0x245425884788df3 0x1cd42ca873117c2) (w 0x5ec0ef81a50df2 0x184407a842304ce 0x2b8c0f882010e66 0x3b44de87390dd2)) (q (w 0xa2c2b78255027a 0x594348872d0d9e 0x222c358806b0a0a 0xd5440a8a6b0e4e) (w 0x164c69146e98392 0x162c07a8ca68df3 0x140c253877f0962 0x19924dec28b0a0a)))) (q (q (q (w 0x1ecc372878919a2 0x4f441c82c10eea 0x2f164ed866494d7 0x20e2535ca6b03fe) (w 0x12143034c599132 0x21fc29e89e29ab3 0x1f3c3e28d590f7a 0x172c2c985970b32)) (q (w 0x29ac0b28c590402 0x222c4de828b027a 0x1db43d78cd094d7 0x350c3c286610dc2) (w 0x334641c8a7b0576 0x108c0e6857f16b1 0x33440f889410c22 0x26f409e816f08b6))) (q (q (w 0x7243748a6b1116 0x7361aa88150306 0x156c21684571b81 0x22746a1857f90d2) (w 0xa2c41c8a7b0576 0x138c2118a169ab3 0x36fe3c2878110d2 0x1e0c2e585970b32)) (q (w 0x3706100806b0eaa 0x3d46f5c23304c9 0xa2c3e38df190d2 0x36fe3aa8dbe9c1f) (w 0x1ee26f8c28b1be1 0x36461183ad1a62 0x36fc6f887c109c6 0x2a9c2cb85991c1e))))))) (q (q (q (q (q (q (w 0x35640f882011b82 0x26f453581cd02ca 0x60c40a888b027a 0x1ba40e4828b06aa) (w 0x213e4278868839b 0x14e2535c8c51c69 0xd544458815039a 0x213c48e86c49b83)) (q (w 0x1b1c361845b0ab6 0x166409e816f0c86 0xa2c5358dc10b2e 0x20540e486e9039a) (w 0x37a2427c3551116 0x213c0b28689057e 0x4f437481cd14d6 0x7361aa88151116))) (q (q (w 0x7cc0fc827d05fd 0x4f407682c11072 0x9f636c879b04aa 0x29ec15d84710f45) (w 0x195c0b781ff1072 0x2b5a238c75d027a 0x1e7c43480d90792 0x172c2cb85990f46)) (q (w 0x20e40f882010f42 0x11c40b2869b057e 0x1dec282827d0f4e 0x15bc40a888b027a) (w 0x1cac3ae81c90516 0x1fba0e6c355039a 0x119a13ec64b0776 0x9e4238c5d70baa)))) (q (q (q (w 0x1ba618083030592 0x213e2068e1f08cd 0x1ba40f981f908e1 0x270c13e81650d22) (w 0x1c8c3968727081a 0x60c09e87370d9e 0x1e2422d8aae84fb 0x4f40b7865316a2)) (q (w 0x129c4a2881504fa 0xd540e6888b0a0a 0x2d4615f8e2294d7 0x5946e0c6971756) (w 0x9f409e850514d6 0xd544458815039a 0x37a66a28aa694d7 0x37c609e8839173e))) (q (q (w 0x1974402c80501b1 0xe4c33289a30b32 0x19643318653081a 0x7e44a0864f0c8a) (w 0x4f46f881f103fe 0x20540e6827d0306 0x250653583551116 0xafc34b806b1bd1)) (q (w 0x383e51e87889be3 0x2f826f8cdf10601 0x172c2cc86a11272 0xbe435386a3081a) (w 0x8040f88899057e 0x2f8623982fe9273 0x1aa4238c9c308e1 0x1dd43d986e50f12))))) (q (q (q (q (w 0x3643c04e1f881a 0x3643504e218f06 0xc5c04f4e298d46 0x2cfc5a086150c12) (w 0x120c23f8576967f 0x5d408482a08907 0x111c2418b3f02e6 0xe0471089c31c52)) (q (w 0x7c423387ef075a 0x166470f840d0402 0x2f842e585930b2e 0x37c40f981f91272) (w 0x9f4535894102ca 0x2054445813d01da 0x72412a83550306 0x35142e54175839a))) (q (q (w 0x4f4180806b0a0a 0x1e8c6b9879e84fb 0x164c2cb85990f4e 0x7fc3d086570b96) (w 0x141413e81f10402 0x5d43ae872b0ef6 0x5d61aa88151116 0x4f43648bdd0c85)) (q (w 0x60c0e681750d72 0x25dc344427d86aa 0x1ac409e827d02ca 0x23e213ec35502ea) (w 0x11c2150c4e30796 0x1aac35a86bf081a 0x190c0b286890d92 0x9f40f981ff03f2)))) (q (q (q (w 0x60c445813d0d72 0x1af40ba81cd06aa 0x191c2c5417582ea 0x9941318a3901ea) (w 0x36a443441cd8516 0x1d443a6874904fb 0x172c2c985970b32 0x72440a828b113e)) (q (w 0xd540ba87210e7a 0x11c6206875e8393 0x2a14323caeb0e95 0x112c22383ad0772) (w 0x1d443a4846708d6 0x172c2c985970b32 0x11c432681650d26 0x103439f889f1386))) (q (q (w 0x205409e81c90e9e 0x1d0c39d87450306 0x1acc1aa81750e42 0x88c476417582ea) (w 0x33a20e4c25d0602 0x544419435582a2 0x126a47cc1ff11db 0x28cc25889450992)) (q (w 0x6941d68bdf03b6 0xadc03d87870efe 0xaec138817b0302 0x3745088d030392) (w 0x1d4c0a882e90e1a 0x7fc5cf877d0daa 0x1de408b8db50ca6 0x119a0e4c2e9026e)))))) (q (q (q (q (q (w 0xf142ea8609080e 0x1ec2eb81790782 0x284468182c904da 0x194c34b870d03fe) (w 0x1d4c36a877d173e 0x1ee0a882e90ef2 0x24e60e482e9026e 0x10343f783c50dd1)) (q (w 0x25066898c9e8dd3 0x1d5428184a70efe 0x3b42b78ae30516 0x7fc3be86d504aa) (w 0x29ae0a882e9026e 0x7fc53586e90f0d 0x1df45cf86530d2e 0x24e43bc87530daa))) (q (q (w 0x54417481370392 0xc9418f84988393 0x5441748ccc8dd3 0x118c4f4858a9273) (w 0x132423d49e9880a 0x2bae11b885e94d7 0x4c42c4839b15ad 0xa4416a8a93026a)) (q (w 0x164049439b818a 0x2a4e2d282fe8127 0xe6a0e9c1d304b5 0x1e225eec755022e) (w 0x2f8634b8e25059a 0x33363aa8bdd1bea 0x24e63c382711271 0x1de40a882e9199a)))) (q (q (q (w 0x116c2858050999b 0x54413582ca80a3 0x1e2416682ff089a 0x1a5c386815105d2) (w 0x5d45ee87551bea 0x1c3466689630ef2 0xba409b81750ef2 0x44e0898d4a8597)) (q (w 0x2432285c24701f5 0x3842ac4963845e 0x46c08c88b097bb 0x3dc10e8090999b) (w 0x16242ac8a05193e 0x344c15c80450096 0x22c46668755045e 0x7241658bdd1182))) (q (q (w 0x383459c404582ea 0x1de46da80450f0e 0xba40a881c90596 0xe6a022c2cb0506) (w 0x210a025c1170012 0x187430f88371b42 0xba434a8853062a 0x5d4025409182a2)) (q (w 0xea417e87ee8097 0x244007839a81ef 0xba409b811700d6 0x244006839a8123) (w 0x11408b81750096 0x54450886628097 0x192465686648123 0x544174840d1b5a))))) (q (q (q (q (w 0x2f342d289a28393 0x72433187d10122 0x12c34e815105d2 0x114174813702a2) (w 0x72608b88de8097 0x4d2025cdfb0095 0xb5406282b5041a 0x30ca10ec11702a2)) (q (w 0x872165c06b0a0a 0x317a10ec11711be 0x3ac07f42fd9406 0xbf401a8031084a) (w 0x4d411a844308aa 0x45c16a80c5056a 0x2d0469c846681d7 0x34e428742fd82a2))) (q (q (w 0x1f445a0858f0b22 0xbfc13887b10dc6 0x268c6e4883311fe 0xc560a882e901ba) (w 0x12c10e815101d5 0x2ba408b88df02ea 0x2f34320404b822e 0xba418082cd0b4a)) (q (w 0x113424040eb82a2 0xba4324864101ba 0x7fc075421d82a2 0x14145538591043a) (w 0x1b943d98e2681d7 0xba43328c790eea 0x2b7410ec06b02a2 0x2b721cdc43101d6)))) (q (q (q (w 0x7fc332820d841a 0xad415b81a50596 0xb2e174813702a2 0xd540ff82d70cc9) (w 0x4dc075839b0596 0xb3410e40eb85d2 0xbfc3f0864115ba 0xb2e0a882e90862)) (q (w 0x88c0ff8a410c91 0x54417482b50606 0x3ac13582cb1202 0x3ae174813702a2) (w 0x2f34225844701ed 0x1e3432a86990776 0x54407680eb0eae 0xba409b806b0a0a))) (q (q (w 0x3ae2b7804b008a 0x1a9438d844d024d 0x2bb42e5858f0b22 0x41c2b7815105d2) (w 0x111c70a81da81ef 0xacc0cd81a50896 0x2bb43f18dc90f9e 0x1b943d9884301ba)) (q (w 0x2b7438f86a90eea 0x46c21d84310a0a 0x544174806b0232 0x3744cb84e0824f) (w 0xb5c15781510e3e 0x3dc1748137024e 0xba409b85050876 0x3de075804b008a)))))))) (q (q (q (q (q (w 0x49e0a88b3701f1 0x25ac2c7844d0d49 0x8dc0a882e91346 0x1114345419b856a) (w 0xe1447f844d0892 0x268c6e488330b22 0xabe0a882e901ba 0x3ec0db80310021)) (q (w 0x93c15c8c09064a 0x3341228b6304a2 0x1644226871b0322 0x3e434781270b1e) (w 0x5440cd82bb055e 0xf7c2218d7e81f3 0xba44d1820d024f 0x214a0c8c2b502a2))) (q (q (w 0x37d411a8009001a 0x64615a81910e3e 0xba438f81270b95 0x3e40c882d702a2) (w 0x4dc282817501ee 0x3ac025804505d2 0x385c70940eb8522 0xba409b815101d6)) (q (w 0x92442f40eb8096 0x170c2e08dfd09c6 0x24207bc1370a0a 0x2460a882e91702) (w 0x10c404882bb01ed 0x54417481370a8a 0xb343e840919aea 0x5445c883150d4e)))) (q (q (q (w 0x1bdc702896c81ef 0xba409b80f70b72 0x16e447740f782a2 0x2e443f68e1d075a) (w 0x216c38e84670fde 0x1c4c36687090d1e 0xba40a8809101ee 0x246075804b008a)) (q (w 0x191432c884f0cc5 0x23fc40088a903fe 0x1ac282815101ba 0x119a07cc2e9026e) (w 0x216c38e81ff1c3a 0x1b34384868f0c92 0xba409b80f90e26 0x7c470140f982a2))) (q (q (w 0x2e442dc88010dee 0x3e407b885b0e3a 0x1ac28281510122 0x12c02282e9026e) (w 0x35469b409181d6 0xba40a880eb0122 0x7428540918096 0x3560708a3904ce)) (q (w 0x18f2075c2cd11f1 0x163c2ca88431062 0x8043178637154e 0x187c2ff8ae31306) (w 0x46c21e86390c3a 0x54417480ed0876 0x386c07bc8c104aa 0x5d42b7828b01aa))))) (q (q (q (q (w 0xba409b806b0a0a 0x3e6048804b008a 0x54459c80d501ed 0x9ac07985a881ef) (w 0x544174854501ee 0x4dc7038e0881e7 0x3cc141811905d2 0x4dc035850502ea)) (q (w 0x36e409b40f385d2 0x3e4079828305d2 0x12e048804b008a 0x46c08c8bdd106d) (w 0x3cc1748e1a81e7 0x24402582830a0a 0x1161748137008a 0x1c9c3c482c11c45))) (q (q (w 0xba409b815105d2 0x1cca025c107008a 0x1e22048c7cb0b26 0x11402587271aba) (w 0xc40498c6a8097 0x315c2c440938022 0x3ce6358ad7006a 0x327c06282510269)) (q (w 0xb046e684430522 0x129c39387890efe 0xba409b81750a06 0x12e025804502a2) (w 0x12c07bce310e4d 0x1702025c04505d2 0x15a417080f308be 0x165c3c240f98522)))) (q (q (q (w 0x1d5407c8e2c824f 0x4dc0ba804b0e4e 0x1140c1815105d2 0x214c1608e328323) (w 0xba4004811d1086 0x1ce208ec50502a2 0xc0423382990b4a 0x40c0f8840503b6)) (q (w 0x1cc01880210136 0x1ac28281511a52 0x2142039c2e9026e 0x2b5c07f81050036) (w 0x4ea00dc0590256 0x10142c480c504a2 0x2a9c03983ad0fde 0x10c44aa850502ea))) (q (q (w 0x1140a882e9026e 0x162a039c191022a 0x26e56b8337096e 0x44018802101f5) (w 0x3ca049c0c50126 0x6c03980930792 0x255408a8111023a 0x1140c1819102a2)) (w 0xa440ba82e9026e 0x37 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725388294),(10,8295777898883607280199393268129810),(13,343046001972348083347112464121484401975327),(15,9187577560622870315190),(21,119309226336310),(33,1135009921240342615),(34,58035339207496222070284319),(35,4538191809097368862745),(37,41875732662637728414111490414100357151),(40,626472922447491462581659582617),(41,1058442130236776587),(46,1085473625283616831),(48,128107668996248),(51,122406174417886809864421391),(52,12483739734),(61,450657327719942575878616506399),(63,1121530462466408600),(66,599235518769451343822939488281),(72,1135039059975954544),(74,614091408131747421801937494054),(77,75264524556529478338543769),(79,12470512452569527910470),(80,2474736252199820223820883953008680),(89,1094498966211616915),(90,133606435250206),(92,3813548605203297402765585024262170),(93,16616891588724640494861850376637980693),(95,5598162953443398193580288619200520),(97,128102769434758),(105,819738700904062999),(106,828762947488784519),(108,1139543212648169648),(113,16174817343),(115,12215058583),(116,4612194984015730008111),(117,37782510824067277745528849),(119,14564253847),(121,616555801939085173889883644049),(123,1135009368061362238),(124,76473745442960301834313873),(135,72542264228618128427761696),(137,842259452384034902),(147,133049161990203),(151,8855256863844986175520),(155,11677450286),(170,139104932995102),(172,292766414593564689),(177,12886081569),(184,10847144907794660253702),(186,105564794527897),(187,194621209395299),(188,1819509227992186914),(191,2028404386284037923464322595741730),(193,12886425686),(194,12027736546106405347334),(200,41376116042112176030850792275189440543),(208,103916131205270),(212,516155),(215,262473513171289620815049670666),(228,12550873245),(229,16912924735),(230,75264524425910794151272601),(233,33549979142802918573727766),(235,6161491770187320737806),(250,100065759379479),(259,842269899086766219),(261,127008760971407),(270,5111523784331814604614284993749023),(274,16616688732438838669006218255830958086),(277,34458075451054093767082002),(278,1378164162030886930),(288,1094478076094660755),(313,851247403742150682),(318,76473745663677917744791705),(331,167437203174809016308467390925234365653023),(334,4464621029225822289967),(336,76473524293741834982146193),(369,5050916748228279694518374927654944),(373,517946396431925270),(374,12483674175),(375,878304191180750906),(382,170157800778028173944324875397375004524575),(386,8523265060698026549423),(404,14794739153262386675778),(420,194620672491619),(421,138550948356126),(422,806192165813674015),(423,13423403142),(424,75264598474125005106340006),(428,4612122903329330561055),(430,1035927975088218151),(433,127008761258150),(434,106115556663326),(436,76473524293741836458475694),(441,1486246156249423882),(445,128656552321162),(451,23020736158116014883625764592292534577457982324768),(455,623997043955390235263103795302),(456,12953297049),(457,1393961288191071217219777170135423323725905952),(472,76171514199765411928932528),(489,1002761658176755697778466242579),(490,517961790601289747),(491,1522279351851835410),(498,626470506366937841476809498769),(502,133605831123122),(505,1135007169910759478),(516,819734303528853558),(522,13724936103721805086776),(524,9150666051479267631279),(527,1085484072456175761),(532,16644776088),(533,106115489857689),(537,508960090113040416),(543,1121502422369714342),(551,2810155262947070265287158705208757412963008544),(553,139104530301141),(558,76473450376141908490027165),(560,12550750362),(568,4464548962835624091665),(569,74957828291419567651356696),(571,516126),(572,16242229475),(573,16242262243),(574,15705358563),(577,8121000024),(582,1121529913583386807),(583,36574175502955780592230438),(585,133603280773290),(587,10201538649),(595,16107036719),(596,563012083009585200),(597,13282160193960348811304),(598,13282196222757367775272),(599,508950193568473105),(605,1085486821436424344),(621,4464503913093844484121),(622,8855306451275415290000),(631,102816619552907),(634,1094499511604994134),(644,132504104624303),(655,846779546229465235),(668,67074370428958),(670,1121523314298642585),(673,136905507012824),(674,76171476923422911161360416),(682,1085494517279621265),(683,1675405039932162132),(684,102816619372694),(686,616567590700032047328494035089),(688,1085497268072161446),(696,136903694721208),(697,37783433413497285260050489),(698,9335137972173873234094),(703,9335174031209743712409),(705,9335137998014611202235),(717,14905527725538728034362),(723,136903694917816),(726,16308363294),(730,33249260510082084012220463),(733,5132036484333859501377835267448854),(742,562982392370028573),(743,806178421851078678),(744,337591014504082107818092537619063591141407),(745,14942159955973048975366),(746,123314123386407213708361757),(747,1842027226129039394),(749,3350805),(750,1769969632091111458),(751,508960090381475872),(752,1805998429110075426),(753,14499591248083033849922),(754,3187043),(755,846779546028261515),(756,1058442681200525451),(758,10884029409635961733186),(759,12212194982943049449538),(761,252231819058208790),(763,1409681661901471778),(766,3350841),(767,124804368777350),(768,2312442309423725647719788750356546),(769,3187015),(770,307039356319737415769300418588),(771,1094501165637755054),(772,14942313105852063088706),(773,15052993570294320398402),(774,3318109),(776,139104932790425),(778,3187027),(780,8523269561548874842287),(781,1139543212648243401),(784,80273610948638),(785,1035908187906162790),(789,297137347494842340576483147810),(790,277330306866276256178097160226),(791,1089951383434608754),(795,1080944184179867760),(797,1116972981198831736),(798,1053922586415644778),(803,76473228997194221915807808),(821,16980476089),(838,1135039060446134318),(884,15571148995),(887,75264192600716640590872729),(890,1116992773347090489),(892,616549754763944568014605082656),(893,1139547061341741273),(894,1080963977804906559),(896,833201669352685600),(897,95665699545150),(943,436897547668414481),(1001,783705507583754289),(1002,8855301942176215605295),(1003,508960089509019718),(1004,15435964527),(1005,121510599205058),(1006,1085463728873414798),(1007,33247747651866065744683025),(1010,1117019159009239136),(1011,1094503917638443206),(1012,121502545084448),(1013,105565331505215),(1015,436897547735801887),(1016,8855473062466563088465),(1017,1080943081916342302),(1018,1116998270905163831),(1019,15839617219),(1020,100615380738099),(1021,106115221422237),(1022,1058448728514674830),(1023,33249260347934903160397866),(1025,828762948495417479),(1026,76473450479711499269636128),(1027,1094478076094898346),(1028,4169256928722756689952),(1029,8855139778499468304443),(1030,1058439924568932382),(1031,1139516821147566234),(1032,1058449279075868826),(1033,15435948079),(1034,105565599940671),(1035,12886392895),(1036,131957100691567),(1037,3947882487389555646478),(1038,134705946517679),(1039,8892267489015641079864),(1040,544988887064903712),(1041,8965991420966902775942),(1042,1085473625619234991),(1043,544997684231733304),(1044,23112771295433740841983640966136138052980370169888),(1045,1139543212648366288),(1046,139104530178231),(1047,1139547611231568050),(1048,1139543212648317130),(1049,292766964349403167),(1050,1121530463808848073),(1051,80273610948694),(1052,292766965087731744),(1053,1053948428227633326),(1054,106663165255814),(1055,851266649558089786),(1056,864770299735277615),(1057,1134987379708313724),(1058,864771402066083904),(1059,80273610948704),(1060,837749804301860922),(1061,468430992672743503),(1062,247613398103517356856353030178),(1065,819735405792378934),(1066,1116998272918667321),(1067,1040432131183337622),(1068,139103053611202),(1069,136351656386614),(1070,1116998272918749241),(1071,1053945679448522926),(1072,563016481593065532),(1073,14315123807345938333762),(1074,16107036702),(1075,824256600088977543),(1076,1139547611231617208),(1077,136905506881720),(1078,1139516821147631770),(1079,103366643826827),(1080,1121530463741853880),(1081,1062978718233223343),(1082,16107036779),(1083,1085473625686343855),(1084,1139547611231699122),(1085,72541157482529297170563096),(1086,1121529914053157080),(1087,9298280537558256320614),(1088,1139547611231748312),(1089,1121524407836917846),(1090,15089945614032249954338),(1091,4501275802401184669725),(1092,1139516821147631786),(1093,12483674158),(1094,128651048239151),(1095,1044962120432017583),(1096,1040432130981970062),(1097,15435948062),(1098,15704383518),(1099,1135007723424800798),(1100,1134992872366907451),(1101,68727195156542),(1102,8929061886975671803965),(1103,105564794118208),(1104,12886327359),(1105,15503745190),(1106,292764765326147615),(1107,1053945679448563886),(1108,74959156848829684705919004),(1109,436896997308817433),(1110,783706608773414958),(1111,15435948118),(1112,80273610948686),(1113,581888342240237841663614443542),(1114,7563885732483294199948),(1115,71032730339644719739035662),(1116,4058499894839288782862),(1117,1117025214578606256),(1118,131957099716711),(1119,7121285486749557317799),(1120,842274297670213779),(1121,132505715417264),(1122,7449468958),(1123,128654538391614),(1124,4612231017210057261081),(1125,563013732814045234),(1126,4611978786491785805853),(1127,544999332425170969),(1128,517946946456313882),(1129,6494024117452704669832),(1130,4612230989720387510304),(1131,133606769811486),(1132,544999333096251417),(1133,56630687883294),(1134,9039454098500715241527),(1135,12550873242),(1136,4612235516961729503261),(1137,6309281903255692296206),(1138,8633918497494601515146),(1139,1094477526070509718),(1140,128101225758776),(1141,1135043453391888414),(1142,436884902009765919),(1144,6530642832140206915598),(1145,102816283967627),(1146,76171477085573392427122720),(1147,15704383574),(1148,3578961117263935299601),(1149,2398355982998258786326),(1150,797172872333721632),(1151,5839020054),(1152,851216067862134816),(1153,56523849801464235422056480),(1154,69823804902812966394978326),(1155,797172872333688864),(1156,1121528813870317752),(1157,9150422825756194070571),(1158,139100771729562),(1159,544999332492271641),(1160,129207784038539),(1161,4464404833902042415136),(1162,1139543212648317098),(1163,2398355985198490058781),(1164,626464155262989642046774902816),(1165,4169459613798484017169),(1166,1139544862318485724),(1167,864757652734271518),(1168,1116999922856960055),(1169,3800308532600855977998),(1170,252231819058208793),(1171,4464391319254533922841),(1172,106115422937264),(1173,16980476124),(1174,134706416476306),(1175,23112771336272443547087485565074961197070343856160),(1176,1085497268072218825),(1177,851216067862069280),(1178,134698295296056),(1179,1135040155125456974),(1180,5030312433713996830000037627289631),(1181,1139544860908855483),(1182,1139547611030438076),(1183,1067450426050068560),(1184,75264524642092373230682295),(1185,544992735355404313),(1186,15704383535),(1187,33249407921889691860066342),(1188,1139539912099971242),(1189,837769594638655542),(1190,7084252354570109820987),(1191,106114683740217),(1192,100615380688935),(1193,16712007896),(1194,41874576550437457169100309453145899039),(1195,9335173933341664993310),(1196,4464621033075992485936),(1197,1085497266327126161),(1198,1058442130840731787),(1199,684627416971264024),(1200,12953452704),(1201,139100771770522),(1202,8855504632750777385130),(1203,356560887527264672317203333134),(1204,1094477526070542490),(1207,9335137998014409965762),(1208,1139547611231781084),(1209,131956830978078),(1210,508960090112655377),(1211,292766414593589277),(1212,4464503914743112024095),(1213,436899747228549145),(1214,139104530219195),(1215,103366643826845),(1216,121502545149984),(1217,1094498968359362743),(1218,101167351906451),(1219,127007620407462),(1220,1099011915513651410),(1221,128654538793115),(1222,136905573990589),(1223,508960089509019662),(1224,1121528813870252208),(1225,869298094524833945),(1226,596749967542681671561671606297),(1227,16443203754),(1228,436897547668422673),(1229,8633945524040772239534),(1230,4464621029226963206169),(1231,436896997308620825),(1232,5756068777307792465944),(1233,67075511402543),(1234,139103993348301),(1235,1099011914909311159),(1236,508966138500882511),(1237,129207784259723),(1238,436884901674221593),(1239,616567891160405859623907475564),(1240,396364600662482969),(1241,4058720588815631785998),(1242,102815746965565),(1243,1040432681274720431),(1244,396364600662482975),(1245,4464621031976145264719),(1246,9187302795960120107055),(1247,61057026490673648194666635),(1248,8966176068551893532811),(1249,544988886527975456),(1250,544988887400054809),(1251,9039769390060271616064),(1252,846779546028187787),(1253,869297544366366874),(1254,9298240006267967471818),(1255,463919145969901590),(1256,563003285641101341),(1257,67077122154558),(1258,869297544769020057),(1259,12215238719),(1260,189339822764443115663152310535930905821081795817816078),(1261,68726859219003),(1262,8188182587),(1263,136905506832567),(1264,139104395952333),(1265,1094503917638443208),(1266,3578961118364319547417),(1267,14832591033),(1268,616549754321222710797277724719),(1269,106114684551321),(1270,436899747295928345),(1271,1094477526137757862),(1272,1121530462130856089),(1273,101712946692200),(1274,4058644027621698166801),(1275,544999332425162777),(1276,16309305554),(1277,1121529913650503867),(1278,109413756493959),(1279,4169459615997507526704),(1280,436899747295649821),(1281,119303521927200),(1282,1035929081647349934),(1283,396364600662286361),(1284,133606435250386),(1285,4169428084752130891850),(1286,463919145969926223),(1287,9335137998015349522633),(1288,2398346971400554930193),(1289,149738698402138394518192673628543523307551),(1290,1121530463808970968),(1291,9335174031210750476482),(1292,6789226075723660451986),(1293,105564794208366),(1294,129205167055002),(1295,8523413676186859257991),(1296,136905506963639),(1297,1139547611298758872),(1298,139104932921564),(1299,1044962122311205058),(1300,9150666051479267770566),(1301,869298093920854161),(1302,1121502421899804825),(1303,1094503914618151051),(1304,1139547611231772903),(1305,1121528814205984976),(1306,4464404833902377828377),(1307,292764215570333721),(1308,101167352135815),(1309,1121530462130938039),(1310,562985691509030944),(1311,396364601467789343),(1312,391843957598208031),(1313,67077390590014),(1314,121509458231453),(1315,68726859587646),(1316,123617277192009961460531234),(1317,1040432681274515591),(1318,4611978786491248934941),(1319,72846488431768659466584096),(1320,869297544769233071),(1321,8597223194669492920498),(1322,75264635322574957228515506),(1323,136905372664009),(1324,1085473625417711761),(1325,1139540462862344379),(1326,60480320684091),(1327,116004383023126),(1328,396364601467592729),(1329,31074436817979337695999142036066656287),(1330,562993388291842095),(1331,544983389170819097),(1332,702630267856855126),(1333,133056813621419),(1334,7158129430352400441490),(1335,67077793243198),(1336,297137346941367964621597106216),(1337,75264524642109967362801817),(1338,563016481593163864),(1339,63229301448766),(1340,1121523865061171353),(1341,63229301080123),(1342,2810232847160554457371388069553243423777349664),(1343,9150422813659485626426),(1344,9187564043226314244290),(1345,103366643630131),(1346,20605488388510002600252167781001789506),(1347,126456051916854),(1348,436899747295928349),(1349,108807788399861599707005000),(1350,12685074598),(1351,562985691508981786),(1352,1085494518957547718),(1353,37783470180869797893832736),(1354,1085473625686147217),(1355,132506990485703),(1356,132506990485680),(1357,100617260572822),(1358,1085495067505336465),(1359,1094504467595583690),(1360,101167351095335),(1361,139104530219186),(1362,139104530219191),(1363,67077591801887),(1364,495447091603677254),(1365,9335137998013805895825),(1366,58035376159547660138668096),(1367,139104396075228),(1368,132506923581645),(1369,139104932790456),(1370,1044962122311057582),(1371,12282282134),(1372,119303521828896),(1373,55011437891656403468599327),(1374,136905573728345),(1375,8744815161660094955674),(1376,3578961118364319547423),(1377,9150404799260976144438),(1378,4908922549540711499245010031337510),(1379,4538426026516776935446),(1380,819703516062203936),(1381,4169401058206027079705),(1382,995407130697097394),(1383,133605830877331),(1384,136905372786904),(1385,9187564043226314383554),(1386,1044962122311344322),(1387,1121515617918664857),(1388,139104932921527),(1389,139104597278907),(1390,139104932823227),(1391,136903694885065),(1392,842273746773524627),(1393,10962488957091439074284665996184674525253327847438),(1394,136905573990583),(1395,103366643867802),(1397,1094503364929478830),(1398,136905506832571),(1399,136905506881719),(1400,136905574121665),(1401,4612194984016132972623),(1402,4464548950739855573017),(1403,139104597016685),(1404,1134942844185075742),(1405,136905507012792),(1406,1094478076094898330),(1407,139104597278905),(1408,136902151209136),(1409,436899747228819481),(1410,76473745668182069678317762),(1411,139104530170044),(1412,139104530301116),(1413,72846340916443688849703106),(1414,76473745654662473696542925),(1415,96768768655499),(1416,106115490054193),(1417,116009685147786),(1418,128655075172406),(1419,136904768463032),(1420,106115557081134),(1421,1062978718233125003),(1422,1022377595532795942),(1423,846779546028163211),(1424,508960090381090833),(1425,1049400842966925360),(1426,8855306453475109748880),(1427,5132063706622754324186389594112106),(1428,436896997979717657),(1429,1139541005302095902),(1430,102265320087638),(1431,1058448728716075162),(1432,544988886594748441),(1433,1094503917571096746),(1434,1094498966815842487),(1437,4169256928723025125408),(1438,123615100291544634567647238),(1439,155185376450962722866139213353657477488674),(1440,14905419607257471377442),(1441,4464621025927757037585),(1442,4888511378155776765862037833564191),(1443,1044962121707233446),(1444,102816619511965),(1445,75264524651099022461124785),(1446,792729752825897095),(1447,1049458024417689794),(1448,274842336053585162110364786714),(1449,1094503917571219669),(1450,139104597278899),(1451,8633913992245169733770),(1452,139104597278877),(1453,1085463728604979342),(1454,8966176092743431454914),(1455,73450582312183234219262006),(1456,133603012305062),(1457,136905506963643),(1458,103366643761299),(1459,824257146489102432),(1460,702614870398582801),(1461,869294794446397585),(1462,127008761233447),(1463,873796744135131270),(1464,517972787932479526),(1465,1040432681274695830),(1466,6567734513308464062525),(1467,752135226322731030),(1468,8523413684433464967302),(1469,8670987639222433071242),(1470,139103052611612),(1471,614076294639892306686871207968),(1472,4464404833902378016800),(1473,69518621698681120282239015),(1474,75263602093174969877758000),(1475,1139540461117464759),(1476,9335137998562622144688),(1477,33248374904215516744040465),(1478,127008760782983),(1479,1035927976296177703),(1481,4058639521273291857951),(1482,4501528034771005661234),(1483,4058747614811778531342),(1484,1139547611231772898),(1485,136905574121651),(1486,129207784546474),(1487,9664061455),(1488,508963937799503889),(1489,7158183480145401471146),(1490,16443097184),(1491,1121502422637977753),(1492,702614872546091038),(1493,102265051004955),(1494,1080966175620202523),(1495,1135039063265132714),(1496,5755947154283021582368),(1497,105557411618831),(1498,8929021365024385925136),(1499,1139516821147066461),(1500,12214599743),(1501,1139544859566686396),(1502,563003285641371677),(1503,12483739711),(1504,133605830893746),(1505,7158178970498392998043),(1506,9297807591973256126480),(1507,12416393279),(1508,138554371817681),(1509,1135039612953886896),(1510,436899746691678225),(1511,4612122911024099860497),(1512,127008760971398),(1513,1094503917571063974),(1514,1035933472713662528),(1515,1094503917638443174),(1516,12550873258),(1517,127008760971335),(1519,131951059804241),(1520,41875732573487002789958103801402875936),(1521,1116949888635699256),(1522,100067235856447),(1523,100067235774527),(1524,1139547611231781052),(1525,33249260505578484384784401),(1526,8486321976872633163830),(1527,9298239962829606625341),(1528,106115422945440),(1529,1139544862251368636),(1530,9335133471323024908448),(1531,139100771729578),(1532,1040455770549117063),(1533,4612194985665601798192),(1534,106115422830752),(1535,1058470170803527855),(1536,1080916691489529903),(1537,8929215040155234287762),(1538,131953610063935),(1539,702630267856855070),(1541,544988886594748446),(1542,96768768532615),(1543,7158165463547868733606),(1544,1139544312159985847),(1545,1139540461520175292),(1546,508963937866612783),(1547,117112015749264),(1548,16443203723),(1549,1053944579198673062),(1550,76169411005169252497326112),(1551,139100771664029),(1552,1139516821147680944),(1553,1121528814205984944),(1554,139104932954299),(1555,9335174030111037694146),(1556,139104932921560),(1557,1094503917571219657),(1558,1139544862318485692),(1559,3800421135787424604191),(1560,1121523865061171383),(1562,16644243545),(1563,68726859243579),(1564,83569393999950),(1565,134702523932838),(1566,586850076478031976435410927754),(1567,1089954680358510679),(1568,544988887400505376),(1569,102816686727334),(1570,76472675504782428916056208),(1571,129208119345182),(1572,129200267509790),(1573,106115490046128),(1574,103366643630227),(1575,127555698098265),(1576,58639839069350577686372486),(1577,105565330784319),(1578,508942495779250208),(1579,1121531011081502914),(1580,9297861610429571530784),(1581,128651115544635),(1582,4611965274043233591325),(1583,7969822190145430036616),(1584,67077390450735),(1585,3813548605203481870206322119778330),(1586,1139545409590984898),(1587,3578961118364319481885),(1588,3578961118364252373021),(1590,14564303000),(1591,1134992876326101023),(1592,100617059221639),(1593,4612235521359776063517),(1594,139101174431920),(1595,139101174423728),(1596,1134986279256858705),(1597,702640713217220636),(1598,58033752440692976405446688),(1599,75264635363083714307678375),(1600,62127843434526),(1601,79171347423262),(1602,4612231017210392829981),(1603,9298249016208954138736),(1604,1135033558256771143),(1605,9150675058121249792105),(1606,3579064710502604660768),(1607,7121289990348647784615),(1608,75264635363083714307678358),(1609,7158129430351393734795),(1610,1117024664487215270),(1611,1062978719843827886),(1612,106115154460838),(1613,106115490046112),(1614,9335115454171306459192),(1615,1121530463808970936),(1616,129758144053387),(1617,79172421288017),(1618,101167352037523),(1619,1121523862913605782),(1620,1135040155125456982),(1621,4612231007314452414493),(1623,8670811983992216232071),(1624,9150404784419448447030),(1625,1085497268072161425),(1626,1121523863114940586),(1627,8670843516337842946223),(1628,1094477526137757831),(1629,102816686727318),(1630,72542633213047995821056064),(1631,4612194978516896579613),(1632,6752197464743073595478),(1633,824254950485901447),(1634,102816753574035),(1635,102816686727303),(1636,127001982623774),(1637,626472924403067052012930138306),(1638,102814740168782),(1639,842270998262898835),(1640,23112771382544530682332107013573136047268574789663),(1641,846779546565165203),(1642,549472143847800858),(1643,139104932995265),(1644,55617339958289979032076423),(1645,8928778133259636375584),(1646,4058499894839288782865),(1647,1139547611231748280),(1648,3947882487940049616922),(1649,8892285521561394888849),(1650,3800466176182080233497),(1651,1139544861982597307),(1652,851216066922414111),(1653,128655343706227),(1654,100065758928919),(1655,4243030392569445408790),(1656,8633913992795529732231),(1657,102264782405655),(1658,79167052046361),(1659,139101174431904),(1660,33249260316405857410867214),(1661,9150620988537844391975),(1662,3210012722792375828511),(1663,549472143847866394),(1664,6309281903255759478822),(1665,2398328957002045448209),(1666,36573806464468972835561497),(1667,797172872199274527),(1668,2398355985748178755609),(1669,6442901527),(1670,7449870383),(1671,532543),(1672,516143),(1673,134703195054263),(1674,355810761995763743),(1675,52779779743782),(1676,337592013230448637343584692735990191882271),(1677,67077122015279),(1678,128651250065504),(1679,76171514199764862173118640),(1680,563010430923399199),(1681,616549754764057160756215906336),(1682,4501275802401721540637),(1683,5132029042488671563091308075212832),(1685,869298093920878737),(1686,1990851),(1687,1099011913835569335),(1688,463918595744325646),(1689,1053944579198672935),(1690,47282154250255),(1692,122408351372412926619615298),(1693,126452025180222),(1694,4612240027708987777080),(1695,1139539910891790493),(1696,123315045737123898500644930),(1697,1139547611231649980),(1699,133056611369071),(1700,67077793472574),(1702,8929305057166025908286),(1703,7718420539),(1704,65288783485255803557019783),(1705,152464613262206036424844822986513319297041),(1706,93547250088493648476150130517513839081794896723722272),(1707,623994924313468896382766727218),(1708,2821383219759840051354177911515485885308469280),(1709,797205857883873312),(1710,8389509179),(1711,120960373571611),(1712,1121529914053157048),(1713,562985691509096480),(1714,337584036320775561857231512646911013421087),(1715,132506923409578),(1716,272366455975014406509912391702),(1717,136905506881729),(1718,9150269674231536476185),(1719,508966136890122288),(1720,1139547611030438075),(1721,76473524293741833975365777),(1723,70730757670650476347392175),(1724,126451287154774),(1725,134156727853234),(1726,508960090381533216),(1728,126456052375695),(1729,139102986404025),(1730,9335174030111171993776),(1731,9002857885867223261337),(1732,9187523495984113320089),(1733,12504924652674578813822306337809318647699935676441856835837981),(1734,133049162055739),(1735,67077793300542),(1736,4464391319254534053929),(1737,601711705544336743432958910638),(1738,549472143847866410),(1739,138550948839510),(1740,47282154364943),(1741,4612203964823819771933),(1742,562982942729912346),(1743,136902151209120),(1745,76473708765687265444692080),(1746,53332085841953),(1747,106115422896282),(1749,36572404399325531397685265),(1751,4464404830053281824799),(1752,1116958680366063631),(1753,828762948562706567),(1754,12550856861),(1755,9297807599672186568736),(1757,68726657892399),(1758,34760565381070958293868591),(1759,626472924402832819744813170766),(1760,3772914457122037216649480153456672),(1761,1010196854678518973768101265425),(1762,133056611442766),(1763,1139539361136001198),(1764,436896997912944662),(1765,119311172296726),(1767,139104932552882),(1768,133056611459195),(1769,1139540460714811570),(1770,1000285777286424599248549183519),(1771,616559428642770565474852847680),(1772,864786794154557502),(1773,616563962704912443743230885952),(1774,1139547608614191257),(1775,136905506644123),(1776,9335174027912148435097),(1777,8854874052928253198366),(1778,139104126623791),(1779,34156213174251581658898479),(1780,2231226007347391818612448749150222),(1781,133603012305046),(1782,1080943081916399648),(1783,1080943081916432416),(1784,3164328264625635600537882529628191),(1785,121510598287392),(1786,1139547607943045273),(1787,9335174003169915248704),(1788,1139547607473004640),(1789,16980074653),(1791,1139531664621789354),(1792,8854941606371364626482),(1797,4464575989931483717654),(1799,9297510329658636632096),(1800,133049296576598),(1804,37783396267791063751852061),(1808,9334989346784066486350),(1809,274842336053589672308068581402),(1813,2821383212779912286719979446501094368592789535),(1815,2821383219759819771417733406771462180767531039),(1816,1134967584471892027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba43e589db0e65 0x214c5c18ac480e7 0xc845bd89f916f2 0xc8c18f800d001e) (w 0x24e09b83250012 0x3ca08ec0c50265 0x1ca095c11d00b2 0x116422a809b0bbe)) (q (w 0x14140a8812b0886 0x5d44aa801b0522 0x644049813702a2 0x6e17480450306) (w 0x3e40a882e91c5d 0x5d40c880930036 0x1140c182e9026e 0x31c01b81048037))) (q (q (w 0xde56b809b0666 0x26c01b80c71aa1 0x14aa01bc28b15ae 0xa2c07940738436) (w 0x1154063813281e7 0x41606280fa818f 0xdb450282610205 0x16242b383370a7a)) (q (w 0x40e1458ad70b16 0x4ae06282e11889 0x64606282e10269 0x66e2538aaf1289) (w 0xba432981ff19a1 0x116c0cd80f902a2 0x5d402587270eaa 0x1140c182e9026e)))) (q (q (q (w 0x21244ed88428097 0x1414004800d001e 0x412106c2e9026e 0x4160708267003a) (w 0x172c6f785a50439 0x54401b87d511da 0x83417481370a0a 0xaec0628134806f)) (q (w 0xe5c03987d511da 0xdc22c811d073a 0x41441e82e9026e 0x47201bc28b041a) (w 0xdc079805908b2 0xa2c1068105107a 0x116c07c812a806f 0x18f42cc8aa680e7))) (q (q (w 0x3c1908b7b1092 0x1cc1928009001a 0x6c0258505006e 0x60c174813702ea) (w 0x29f44aa401b808a 0x60c0a882e9026e 0x1a5c5a88828806f 0x1c9c5d5870d00f6)) (q (w 0x2842025c15105d2 0x38ac3478649057e 0x3ce282815105d2 0x80413589d90b95) (w 0xafc57182ff03e2 0x20a438986cd0d1e 0x1414035892f01e6 0x4dc07680370096))))) (q (q (q (q (w 0x1140c1815105d2 0x1a4201bc01b0ade 0x12e39c864b01d6 0x1994075c44d0df1) (w 0x12c44c88f90c82 0x12e0a882e9026e 0xba43938be11c61 0x226c39a40f382a2)) (q (w 0xec42588a050466 0x2cec476873303e2 0x54439c8691059a 0x83417481370a0a) (w 0x157430340f98516 0x165c2c987cb0f9e 0x31642e58b3b03e2 0x141410680f91132))) (q (q (w 0xba409b804b01e6 0x1c9a025c28b02a2 0x54417485051b82 0x3e622b89e081e7) (w 0x15a464f41059bba 0x141428184a70efe 0x41400682ee823b 0x1ac57182010e66)) (q (w 0x1b3c39687270d22 0x9542b7815101da 0xba409b828b023a 0x8366df87828257) (w 0xebc1da8447167d 0x21a420287ef08ce 0x1a8c3e387ad0dbe 0x1d9a10ec20102a2)))) (q (q (q (w 0xc94006832116f6 0x1664106821d020a 0x35641008aa70b2e 0x354025811d0256) (w 0x5d400d80370516 0x60c0a882e9026e 0x1744382401b808a 0x1c3201bc15105d2)) (q (w 0x1c7a025c5051272 0x54451e87d11b5e 0x1e2414b8c1c820b 0xba42e585930fa2) (w 0x1c32025c04b02a2 0x1c2438e871f0726 0x7e402587130d9a 0xba409b8037020a))) (q (q (w 0x1e1a025c18302a2 0xba44d181059226 0xa5c419411d82a2 0x474082815105d2) (w 0x2c9a082c15105d2 0x9c46b4411d8ee6 0x2a9c2cb8599023a 0x37408281f10402)) (q (w 0x4160a882e91aca 0x1c642718ce90b85 0x2a9c2cc84330e2e 0x268a095c85b02a2) (w 0x35cc38b420d85d2 0x8342cb85990e36 0x8040ff87190c92 0x1c34049812b03e2)))))) (q (q (q (q (q (w 0xdc22d819b020a 0x12c0c182e9026e 0x35940ff86488097 0xdc03d85051be2) (w 0xba409b804b1a32 0xa8a01bc18302a2 0xffc17c80a10a6e 0xba4241857d0aee)) (q (w 0x388a025c40d0b8a 0x1f0a03dc15105d2 0xf4c03340939216 0x11ac6f483bf0786) (w 0x2860a882e907fe 0x12c255833f0801 0x17742e9862701b6 0x103428184f91682))) (q (q (w 0x42c0e881f903e6 0xb041ac807b021a 0x2df42e1404b84aa 0x3ca03dc2bb057e) (w 0x23b40f88b8905c2 0x12c3c48de500f6 0x1b543be87550f0e 0x141425387270ea6)) (q (w 0x12e0c182e9026e 0x23b44d185a508cd 0x103417e815105d2 0x1cd2079c1511386) (w 0x138c39885950ac6 0xee42e185c10e66 0x172c23387ef0886 0x1ce40a882e90576)))) (q (q (q (w 0x1cb4079840d11da 0x15da079c6cf0e46 0x14b430484a307d2 0x119c3f783ad075e) (w 0x5444e1840d1682 0x804399810583e2 0x1cb4393873701e6 0x37a2079c6cf0e46)) (q (w 0xaf4239410b85d2 0x345441988a50332 0x1e1c12a80ed02a2 0x2992086c2e9026e) (w 0x166408e412b85d2 0x4ac3e889a30b2e 0x7fc331820103e2 0x1e1c08682e9026e))) (q (q (w 0x436174813701e6 0x16643c184e30f01 0x19c06b85cb0142 0x1df436a875305d2) (w 0xc0c13c81790216 0x54417482bd00f6 0x19e3be86d5081a 0xc0203dc7e70efd)) (q (w 0xba409b8e0f00ce 0x42c180406782a2 0xba409b806700d6 0xa84710406782a2) (w 0x165c2cc87850f02 0x194c6908789154e 0x8040f887550f06 0x4143e540a183fe))))) (q (q (q (q (w 0x80437287b30eea 0xff41a08a8a820b 0x175422883e307d2 0x189c3f78467075e) (w 0x2d042ee85d70c1a 0x7e40f98201081a 0x1b82085c1511386 0x191436e86df1ae6)) (q (w 0x20143b2411d8da6 0x20143d5412b8ed2 0x474095810b0f5a 0x165c2cc8593020a) (w 0x8040ff80a1041a 0x434206806703e2 0x6c01b804b01e6 0xba409b80450306))) (q (q (w 0xba4381401b82a2 0x4201bc01b0ef6 0x2812022c86f1472 0x19e117804b8506) (w 0x126c611835114d5 0x5ec0c0879d0962 0x7c4100825d0f42 0x29043d2883304d6)) (q (w 0xba406e89791426 0x2860d282230b8a 0x3ce5b38dfb0f4d 0xad415b80a10e22) (w 0x1dec3c582e9026e 0x6c01b82d5022e 0x88c2ba87a08143 0x1e9442e89791012)))) (q (q (q (w 0x1c4417481371bf2 0x362c42041058036 0x1e9c2c78591059a 0x1714388810511ea) (w 0x6c34d82e9026e 0x23041178044820b 0x211c0708a9a8217 0x8bc15a886f0232)) (q (w 0x362a082c01b020a 0x4362e2858f0b22 0x217408682d70f4d 0x1c44508865705fe) (w 0x2522086c2bb05d2 0x16546ee879f06ee 0x2d9c11e87a70f46 0x211c08d8a630556))) (q (q (w 0x4dc14588c101aa 0xe1a06ac5c50eba 0xb5c174844f0506 0x41408680d50f4a) (w 0x5d43bd80a10d36 0x6c3c582e9026e 0x27ec3cf40a1806e 0x3562c785910f46)) (q (w 0x45c06a80510f4d 0x14442e825880a3 0x88c12e81810f3a 0x45c09b8175056a) (w 0x1c4406e82d50e22 0x2840a1869b0f16 0x146174801b006e 0x38406f89c1108d))))))) (q (q (q (q (q (q (w 0x164454d87a30f3e 0x3cc15a883f0b1e 0x50c34d811700a2 0x6c14a80370142) (w 0xa8c55081de80a3 0x76c2718c008143 0xafc34d845b0b86 0x171417482bb0532)) (q (w 0x164c3d385990f3e 0x195a06ac77b00d6 0x8040ff87a11ae6 0x20ca079c75d03e2) (w 0x164c3d380f301aa 0x16643cf85970f46 0x116c5d285c081ab 0x3540a1869b05c2))) (q (q (w 0x1cac01b85930f4e 0x6c174813700a2 0xde17385ca8037 0x29ca028c15d1499) (w 0xb9c4d140d595aa 0x340415b40f38d72 0xb9c0288689022e 0x60436586b90a0a)) (q (w 0x1b2c0798cc90d82 0x6c35686b10d5e 0x1a240ae8302820b 0x4363648dfb04e2) (w 0x43208ec5950d8d 0x1ab417386b71bea 0x3784612410d8036 0x6c08686ae8257)))) (q (q (q (w 0x41600d81050d62 0x114086c8970a71 0xa2c46082e70d6e 0x1a2408b8ae682f3) (w 0x1b2c364840d177a 0x217a0bcc1790d76 0x29dc363419b847a 0xb9c36184ff0336)) (q (w 0x38406f862083a3 0x201c11e81b71536 0x1b146f386b8841b 0x2e1c26b8b2b09c6) (w 0x1ab40bc86b703a2 0x6c08286b10036 0xb9c52386ca820b 0x2ea20bcc6c309fe))) (q (q (w 0x255c3648d271bf6 0x1ab20e8c6bb02f2 0x2d8a10ec01b118a 0x6041a0849108da) (w 0x9e635c80b50d82 0x256a14bc29110d5 0xa5c36342a189ca 0x87456b80370b1e)) (q (w 0x1b2c15086b70d5a 0x167c2bd42a38036 0x128c29683ad08ca 0x9c420680f30afa) (w 0x1b2c15182af8d92 0x190c0e886af0d76 0x1ab410086c503fe 0x304a151c1f10036))))) (q (q (q (q (w 0xa8c06c84e30796 0x1adc362864303a2 0x7fc10081f10d62 0x74600d86ad020a) (w 0xa8e3e585910f7d 0xaf6138840d0af9 0x42e35b828b0215 0xb2e17d82f91aa9)) (q (w 0xb2c2be84a31795 0x1ae408586c9081a 0x7c417386c30b22 0x1aac35d81f903e6) (w 0x80436286bf0d6a 0x163c079410b8d96 0x1b2c085820d0d8e 0x6c35681050d62))) (q (q (w 0x138c5c340f383a2 0x1adc36288a70217 0x74407982010d62 0x3ce082801b0d5a) (w 0x144082c2d50d11 0x14635686cb05ce 0x190c5cf83bb1a61 0x163c13c86c683a3)) (q (w 0x2ef4082420d8b96 0x14600d8050820b 0x1b2c173821d0419 0x1ab40bc86bb0d5e) (w 0x80436282af0036 0x1abc365805103e2 0x6c35686bb0d62 0x9c43c3405181e6)))) (q (q (q (w 0x319c34441798e1a 0x83616c82bb05ce 0x1a24364815d1701 0x1ab210ec2e70d5e) (w 0x872106c01b041a 0x8344ab82bb05b2 0x6c358801b0d5a 0x3ca028c05101e6)) (q (w 0x344c55e420d85aa 0x1adc1068689177a 0x6c028828b0d96 0x23ac11188ca80a3) (w 0x414365420d88da 0x14435d86c9081a 0x3cc16b80f30036 0xc02028c01b0d62))) (q (q (w 0x138c5c440f385ce 0x8760d68ce0820b 0x1b7c3d687691099 0x6c57c86ac84f3) (w 0x1adc03942af80a2 0x2fa427186c480e7 0x165c36186c71676 0x57415f85cb14ba)) (q (w 0x1ce17380730d12 0x1a2214ec3b90539 0x170c221845b1512 0x103414e86c509c6) (w 0x1b1c05a86c10d72 0x41436242cb8d86 0x1b0c16581f10402 0x1b2401b85990b2e)))))) (q (q (q (q (q (w 0x1ab435b88c500e6 0xa540c181750036 0x16d2039c2af00a2 0x2e64360810588da) (w 0x1b0c35c86c7016a 0x1abc01b85990b2e 0x14414a8183118a 0xb2e00d86ad055e)) (q (w 0x165c361827d0d8d 0xb2c14580370b32 0x14415788c50d6e 0x2aba13ec01b0d5a) (w 0x1a2454482cb8886 0x103414e86c505c2 0x1b1c05a86c10d72 0x35cc32140b58d86))) (q (q (w 0x7c410081ff0d8a 0x165c36186c7016a 0x9f436480370b32 0x6c35686b7118a) (w 0x1cc02882950306 0x90c2a54037855e 0x341908b7a80a3 0x12c406a4073864a)) (q (w 0x6c01b86bc816b 0xde1488cde8037 0x12c42718b051055 0x9f63f585ca81ab) (w 0x21e214ecd1b0dd5 0x103420042af8b9e 0x3745ea82af0e9e 0x1d443a687410e7e)))) (q (q (q (w 0x11f414e85910b2a 0x1d1c0c086b30e92 0x346c3a3429d8dd6 0x269439e8ddc855f) (w 0x1004206874f020a 0x140c3a1873f17aa 0x1c1c35980dd0e8e 0x60412e42ef8e82)) (q (w 0x4142a742fb81ba 0x100c1e782fb0446 0x1d0439f80dd17aa 0xbbc3a8858f0e9a) (w 0x1fac3a1829d055e 0x1d1c37585030d66 0x9fa082c01b0e0e 0x37dc390429d8bee))) (q (q (w 0x1d243f58dd90b32 0x23c404c42af8036 0x12845c6801d02f6 0xeb41dd864d16f2) (w 0x1004235801d8672 0x1c846fd8693028a 0x13fc3f5827d0b32 0x3743758bb30e7e)) (q (w 0x1d0420687070d66 0x1baa04cc7430e9e 0x28c6c842ef98c2 0x185c31383d70956) (w 0xbee19485e3150a 0x119c1dc83af088e 0x5146e483ff08d6 0x16643908dfb0d26))))) (q (q (q (q (w 0x26423d852f05de 0x1d3c3a080dd081a 0x1d140ba859d055e 0x1c1c3f587430e76) (w 0x1d2408284850d66 0x26600d86eb0e7e 0x6c37584ff04f9 0x741d342af8b22)) (q (w 0x763f586eb0756 0xbf61b884430881 0x1d4218ac3a708ca 0x6c3a48099055e) (w 0xabe2e782b28133 0x1bba13ec89f04f9 0x4ac3a8433f95aa 0x4ae2cb858f0e42))) (q (q (w 0x157c00f43518e7a 0x26413e83510e9a 0x6c13e43518036 0xd4423a874d0256) (w 0x6c04c81050e7a 0xee432385768257 0xffc2358531075a 0x1a4c06e840d028a)) (q (w 0x165c3908dfb0e82 0xdfc30243518e9e 0x119419d814507c6 0xffc200801d08d6) (w 0xa541b4874b0772 0x167444f873b0e8a 0x1d0420680dd08ea 0x1bac5d983510e9a)))) (q (q (q (w 0x9f438386b30e7e 0x7219dc7430e9e 0x1a4c0a28401191a 0x103419d87211bf6) (w 0x1d3423a874101ba 0x1acc383874306a2 0x1bac5d9889f0e7e 0xc5219dc27d0e9e)) (q (w 0xe842a784d50562 0x100400e83cf06e2 0x763a0847507fe 0x7218ac17b17b5) (w 0x1c843a080dd081a 0x1d442c785930e9a 0x4ac3a7827d0676 0x5d439f889f1766))) (q (q (w 0x1acc38386eb0e86 0x7604c81050036 0x1baa01bc4b1006d 0x19c39040999766) (w 0x1d2400e8d1b0b32 0x228400d87470dd6 0x2b5c2d3809a80cf 0x133c3a584e50137)) (q (w 0x30bc1d483710772 0x1d0c1a085030e7a 0x1bac39f86b30516 0x2643a0801b003a) (w 0x11e400d80670e8e 0x156401c8b7a8133 0x36c1e8860b0006 0xdc41d783b5019a)))))))) (q (q (q (q (q (q (q (w 0xea41ea840107fa 0x1cec3688745185e 0x1acc1a086eb0a06 0x1d1c375840d1766) (w 0x1d3c23c874d0e7e 0x743a180990e82 0x12a01cc01b00ce 0xe600e80390466)) (q (w 0x1d32025c1450d25 0x19e3a4889f14ee 0xdc25184d71979 0x1cf43a18cdf142e) (w 0x2660f88d14806f 0x741458d610071 0xcfc2518af281b7 0x161a082c73f0e7a))) (q (q (w 0x27bc42284951832 0x11b407487211182 0x1d4406d874b020a 0x1d0c4508067006e) (w 0xa2c525853d0dd6 0x1d2439f801d0072 0x40c5e840378036 0x19e1458a4b134a)) (q (w 0x377427382450b85 0x14f442c828b04c6 0x125456c40db8e7a 0x19e39e806701b6) (w 0xcfc3a584a3116d 0x2d639f873d016a 0x228444f889b0e99 0x11d405a40db8ea2)))) (q (q (q (w 0x1d0c5d9806701b6 0x5d400d80370dd6 0x286a01bc01d0072 0x1d2427f874d0b2a) (w 0x2ab2033c01b0dd6 0x21142cc872105ae 0x228452580df05de 0xe400e80671bd6)) (q (w 0x74141801b0e92 0x1d442c882ee80cf 0x228400d874900ce 0x2d600d8dd880cf) (w 0x6dc06685bb09a5 0x211465d8379155a 0x163c39087511182 0x7452580b50b2e))) (q (q (w 0x10343a680670072 0x1d0c01b874f0e82 0x165c39040378036 0x74141803681b7) (w 0x23044e389a6806f 0x30443a885930e42 0x7400d8a4b016a 0x19c01c803708ea)) (q (w 0x2cd42c98720816b 0x2d42e58c110ea2 0x11d400d889f003a 0x22840338039006e) (w 0x33ec04a87868037 0x1cd42cc87c0803b 0x231c6b8803799d6 0x1e4201cc01b19ae))))) (q (q (q (q (w 0x72033c7950b2a 0xc3c09e80671a4e 0xe4446803705a6 0x1e2a00ec1370036) (w 0x1c443d1879d1b7a 0x4dc00e877b0f3e 0xe601b85ca803b 0x7600d828d0039)) (q (w 0x163c04ac5950f89 0x26e205ac01d118e 0x1f3a074c40d0682 0x251405a87c1148e) (w 0x231a00ec01d026e 0xb4c21540b5806e 0x41656e87c28207 0x2f34221846b081a))) (q (q (w 0x1e0432e83bb0f22 0x1b241dd8c0a8257 0x29dc09541758c86 0x6c081813d02d6) (w 0x4ae05a8137128a 0x29dc4a2889b0f89 0x4ae09b89450256 0x130c19c8b6d03bd)) (q (w 0x19841dd83a70752 0x16443e7810302d6 0x4dc363806b1346 0x1e1405a847b0f82) (w 0x4dc4a2801b0256 0x29dc3d1401d803a 0x4dc4a2801d0f3e 0x1efc66b87c2803b)))) (q (q (q (w 0xa3467b40b58f8a 0x1ed45f5865c8207 0x1cbc5f5864a8257 0x1e02095c12b0b32) (w 0x4ac0dbc7270b32 0x40c0b585cb00d2 0x4ae00d8137128a 0x9f639b85990f85)) (q (w 0x103413e829310d1 0x166435842ef880a 0x53c320433b8d86 0x2f7c235833f828a) (w 0xd4c17d43518676 0x37451f88ff0802 0x22a42048381088e 0x9f4241846b08ce))) (q (q (w 0x5ac1a8850719ae 0xbbc19d8103027a 0x6c463839100d2 0x167400e852f026e) (w 0x2fca095c12b090a 0x335c2ad82ef85ba 0xd461698aea85f7 0x4ae00d801d0256)) (q (w 0xd562af82450a95 0xc3c1aa8d6108f9 0x9442a543558526 0xcfc2a24359848a) (w 0xe4403488c70676 0xd5409583130432 0x6c146801b003a 0xda6258847c86ab)))))) (q (q (q (q (q (w 0x31ea1b6c5930e61 0xdde2358c7913a2 0x4f42af8589080a 0x74149816b02ce) (w 0xe1600d83550256 0xe141c3c54500d1 0xd5409e816702d6 0xe7a1aac12b0036)) (q (w 0x1ce2043c08d010e 0xffa046c5990b22 0x10b404380fb019a 0x10141e78ad70872) (w 0x16242a6832500d2 0x914127835909ba 0x28b4275801d0abe 0xd5400d8293061e))) (q (q (w 0x31bc36540878256 0x1c142cc8716870b 0xe4c2068a3e8727 0xf3c463827d0676) (w 0x10ac12282510a9a 0x21c00e801b00d2 0x80c2d18664810f 0xa8c60a851308d2)) (q (w 0x128c2e58bdf128a 0x25146f6840514f2 0x4f40b3816b070e 0x4dc00d8355010e) (w 0xb3c57540878256 0x291c3c8412b8036 0x21c095801c86ab 0x4ae167842a810f)))) (q (q (q (w 0xe1e36185910d95 0x25141cbca5d0e55 0x21c1cdc79f026e 0xe74095801a873b) (w 0xf4e10f8c208793 0x6c1ce83510039 0xd46021878a803b 0x21c1ce83c9003a)) (q (w 0x19742388790803b 0x21e3c087c30d86 0x6c00e828718e9 0x158c41685c0873b) (w 0xc242e580370793 0x740818945073a 0x29621cec01b026e 0x3ac04343d582d6))) (q (q (w 0x21e39887c50d42 0xe74043808d118d 0xc3415d8167027a 0x7414383d50626) (w 0x2da432140eb8036 0x5d435c433f867e 0x2e7c64f833f1172 0x944122817b140a)) (q (w 0x7c409b8945151a 0xa1c07583d50722 0x21a075c01b003a 0x1cc43e286a1058e) (w 0x21c04685ca810f 0x4dc09e8087928a 0xf541c880eb061e 0xe7400d801d050e))))) (q (q (q (q (w 0x1e0468a86c281d7 0x1c9c03586b082eb 0x5d40ee894707bf 0xc4c0f88a8d02f6) (w 0x4dc4a2816b061e 0x5d600d801d050e 0x1026143816709b9 0x21a050c1ad0141)) (q (w 0x741438409067e 0xe7407581750036 0xb4c4534087826e 0x6c41d801c81d7) (w 0x5ac10f4087810e 0x4ae0b5812a82eb 0x1e6434c8cbf0ef1 0x4ac10f41ad8f26))) (q (q (w 0xaec588881a873b 0x194050c5990142 0x102614383d50cae 0x1caa1a8c3510625) (w 0x6c09b84091076 0xe5c3cf44098f3e 0xe6e043839a872f 0xe7400d8c2106a1)) (q (w 0x21c3bd84090736 0x4dc4a2801d050e 0x38c346401d8036 0x2f1c61080879a22) (w 0xc3c169808686a3 0x87a043c2ed178e 0xd44043816b01c6 0x7600d801d05da)))) (q (q (q (w 0x1f3c6988d930f79 0xeec2e585930b2e 0x2f3c39c4087978a 0x21c1a8c64b0d22) (w 0x365c189833f010f 0x4dc1ea8b9f0722 0x6c00e810313ae 0x1e146c9877e8737)) (q (w 0x1a5c2e682271246 0x1c9c38687890d72 0xe6a1cec1f1026e 0xc4c1c8839d0a0a) (w 0x275c09b83d5173e 0xe6e00d801d0206 0xa9c152817f03b9 0x164c1c8869b0212))) (q (q (w 0x1cac3d386bd0a0a 0x1b643ad877b0e22 0x2e7c081839b0f36 0xaec4eb813707aa) (w 0x6c18981f1061e 0xe6e2cb86c68207 0x1ef2204ccf70035 0x1f3c698835908ea)) (q (w 0xd942c9859700d6 0x276c3e5442b8b96 0x177a215c42b0772 0x1ac4399844d028a) (w 0xe4421586910e72 0x129c187801d00d2 0x40c00d89d7026e 0x40c25380f70812))))))) (q (q (q (q (q (q (w 0x3de20489d7026e 0x164c215c4a70b95 0x102407b87a70e56 0x3de4eb81370206) (w 0x2a6442c89e10799 0x40e271807301b2 0x24c4002818f130d 0x158c26984790372)) (q (w 0x170c2df842f10b2 0x325c03981030612 0x11d4644410389c6 0x31e43e7835913ea) (w 0x164c2cb87890cca 0xd461a887268373 0x172c1b281b98372 0x5ac0b3813d00d2))) (q (q (w 0xe74043806886cb 0x744eb8137173e 0x4f400d816702d6 0x5ac0818365061a) (w 0x6c00e89d701ee 0x7442cb8c48810f 0x6a0e8c6b90d62 0x5d400d436598ea)) (q (w 0xd9607b808706ca 0x172c03481b903a1 0x1034538851a8373 0x345423589f502fa) (w 0x1aa45e684470896 0x2f1438f87890f96 0x7441a88bdf0b26 0xc340f885cb00d2)))) (q (q (q (w 0x7404383650372 0x3dc0b58167027a 0x21e00d89d7026e 0xb743c288dd0b7d) (w 0x138c64b846d08ea 0x7146a941b98e4e 0x11a423383e70706 0x11342d885b3054e)) (q (w 0x1dfc0dc8789058e 0x1c3434b8bab0ca6 0x129c39387530efa 0x171428284f90a06) (w 0x4f400e84bf010e 0x4dc07b816b02ce 0x1242043c01b13ae 0x5dc23a879d068a))) (q (q (w 0x8942eb862506b2 0x7740f881fb061a 0x6ac0d3817f0f46 0xb1c15382a511a2) (w 0x12fc08187a70b26 0x1c443ad86d90f36 0x141432b869b0e56 0x128c28b41038ef6)) (q (w 0x1e7426b849f02ef 0x5ec0c0833909a6 0x7744fa8371034a 0x1f4c65184af03b6) (w 0x141408481030f42 0x1cac34d86570d7a 0x2e7c043877b0e22 0x7407b816702d6))))) (q (q (q (q (w 0x21e00d89d7026e 0x3de2cb85930f9d 0x3dc39c858f0e69 0x6c14680868207) (w 0xb440b38310810f 0x19545e7878a82ff 0x10c34c87990ef2 0x10e167830f027a)) (q (w 0x69e2df82491ba5 0x7404382d309c6 0x4ac4ea80430036 0x6c146801b010e) (w 0xc3c0ba830c8087 0x10c043801b059e 0x1de2021c01b051a 0x238c26a40878a8a))) (q (q (w 0x3dc2a2872882eb 0x5d423a81ab8b96 0x14140434175973e 0x29943d3417582ea) (w 0x7340ba877b0e56 0xbb4189813d02ce 0x5ec50282dd1116 0x98c51c801106f2)) (q (w 0x914039826501be 0x74021828707aa 0xe4419f41b98036 0x94464f8174839b) (w 0xa1c1ea81cd0722 0x5060a0869a82eb 0x6e40f881751a2d 0x37c0bd801106f2)))) (q (q (q (w 0x9941318a051472 0xa1c03982dd048a 0x7402182ed1116 0x33242e541758036) (w 0x73603581dc8373 0x38c20dcc1b90d95 0x7741ef81b91a2a 0x7c444584a705da)) (q (w 0x7360e686bc8373 0x9140bd81b91409 0x10c14382dd151a 0x15120dcc1750036) (w 0x99407a81ad1476 0x4f41438251048a 0x420d6c16b02ce 0x7461328a3901be))) (q (q (w 0x7ee1338cd916dd 0x6e418981750359 0x6c021828705ba 0x1cac4ed87a6835b) (w 0x129c17682dd035a 0x5d6445801b02ea 0x6b63c485cd0d2d 0x134c13181a503ad)) (q (w 0x170c2df842f0492 0xc340f8888b09c6 0x1a5c5d58c628373 0x77428287270f12) (w 0x264c131817b1a2e 0x6e418681f1027a 0x222c187816b173e 0x10c14382ed02ea)))))) (q (q (q (q (q (w 0x6aa0ebc01b003a 0x328429082331862 0x6ae0f881db034a 0x6ac28289bd010d) (w 0x21e0b58b9f027a 0x1af43d38c5d0d35 0x7ec07a80870e56 0x88c0b5828704ce)) (q (w 0x14140d68726810f 0x88c5cf810d03ba 0x6e40eb808702f6 0x7c44c982ed00e6) (w 0xc3c0b58b9f061a 0x74021828702ea 0x5ac10f888b0036 0xa1c0ba830f061a))) (q (q (w 0x188200ec01b0086 0x5ec66688ad1a2a 0x98c51c82b510de 0xc340f8822f00e7) (w 0xa1c00e88c1059e 0x2fca00dc01b0086 0x1fc2e0401d8ac6 0x19c2043c5690087)) (q (w 0x19a2086c1510296 0x21a0bac15102c2 0x51433341ab85ba 0x55c34441ad8296) (w 0x5b20d6c1ad0cd2 0x6e6187830d0432 0x1c9a0ebc4e31939 0x129403d41fb94ba)))) (q (q (q (w 0x25ec2238a850946 0xefc2cb83390f0a 0x11ac2e5899f0786 0x1d4c34b87870f02) (w 0x344421987270efa 0x1a04219867680f7 0x5ec68a81fa844b 0x2fcc124899b04c6)) (q (w 0x7c468881cf097e 0x165c4d141fb861a 0x1ec3c187330f8e 0x1ca03dcd11044a) (w 0x7c411782650a3e 0x165c5374073861a 0x1de43c987290f2a 0x7ec1e4807300f6))) (q (q (w 0x6c61a82dd0372 0x1ee688859d039e 0x1ea0fdc3410f6d 0xa040e7801b0356) (w 0x19dc20e878680f7 0xa0416e81b8844b 0x47436142a5894e 0x6c5988668823b)) (q (w 0xa9c04386c8854f 0x6c0dc86c51902 0xa9e6f186b8810f 0x1ae414082dd010d) (w 0x73c00d82a500f6 0x1ee0e7801b035a 0xeec331841d0c7d 0x21e2338469044a))))) (q (q (q (q (w 0x158c2e580eb006d 0x21c22185c1155e 0x73c00d821f19ae 0xb7c186830f02d2) (w 0x3ae03d8d110502 0x335c1f28443010d 0x37943bf8755155e 0x140c2828945094e)) (q (w 0xb7c0e7801b01d6 0x4f464d40eb80f6 0x1ee03d82df01d6 0x17043a784431389) (w 0x19c4125824d050a 0x6c03d86b3021a 0x344c01c40eb839e 0x1d2c2e08aaf0ac6))) (q (q (w 0x11ac23383b90886 0x2acc3a742258e7a 0xb841128405083a 0x227c338873f1a22) (w 0x6c03d86b3021a 0x872075c0eb039e 0x2abc39087490212 0x110c15d82d70e96)) (q (w 0x11ac23382250772 0x4340758693113e 0x1acc39f81cf0036 0x2aca075cd1100f6) (w 0x10743a7821d850a 0x1ec33880eb080a 0x1ca203dc1cf0036 0x1e62075c7990b26)))) (q (q (q (w 0x1134353422594d2 0x1a5c2268788854b 0x30c41248b4a868b 0xeec32a43519476) (w 0x299432543658ef2 0x41eb439d8776 0x2a2c0c28553079b 0x183c2e586170a06)) (q (w 0xca42c984010c52 0xf1469c85e301a2 0x19dc3a9872714ce 0xe7432987870efa) (w 0xe040e7801b186a 0xd942228bdf0a0e 0x31e4641830f02d2 0x6c61a808708d6))) (q (q (w 0xc3c0b4813d039e 0x10141a8879287bf 0xd94235846913d2 0x5ec5b0436583e2) (w 0xf9653d88b90f0a 0x614000802f017d 0x180c1f285030802 0xf1443180d10bb6)) (q (w 0x19dc3a987271b86 0x11141ce86530efa 0x11ac233838118f2 0xbe0e7801b03e2) (w 0x14142518bdf10f5 0x103c61c8c4f06a2 0x73c00d802f080a 0x103c4cc402f83e2))))))))) (q (q (q (q (q (q (q (q (w 0x19a432186b9017f 0x2e7c1ef8365005e 0x5a408f81cf0036 0xa04186830f027a) (w 0x1f2c22686a2805f 0x119c1a28433023f 0x19bc53d868286a3 0xd44202840f15de)) (q (w 0xd4461a81cf0036 0x1a8a1a8c1cf0036 0x1f2c5d687330172 0xd4411287790bbe) (w 0x4f401781b9094e 0x73c00d8281061e 0xbc0e78072805f 0x1a1c2078798805f))) (q (q (w 0x6e615287d08173 0x992017c281005d 0x325c1bd42259432 0x2c05584f10882) (w 0x39403f833507d6 0x125464f84b5084e 0x281451c8a3b0b0e 0x9141288a8d04ca)) (q (w 0xa9601781cf0036 0x3dc39c844d0d21 0x1414057854d0b96 0x30d4233834501ca) (w 0x99451c81cf0036 0xbc16d824504a2 0xa0401782cf054a 0x3dc16d81ac81ef)))) (q (q (q (w 0xbe01781cf0036 0x3de0a7815f0cd1 0x3dc321814b0c7d 0x57e207867c81ef) (w 0x3762017cd11005d 0x1d443908593102a 0xa960e7807b005e 0xd462268db50d25)) (q (w 0x101420e8ae50e9d 0x1d44689835108ce 0x1acc086873d0ce2 0x73c00d807b005e) (w 0x15ac213402f854a 0xa96046836c80f7 0x350a1a8c1691529 0x1664399436585ba))) (q (q (w 0xd04503436d8f7e 0xe762718c9686f7 0x2566e880950f9d 0x23604682a50f89) (w 0xa9639785990f69 0x1fea1efc1691659 0xeec33043e582d2 0x316c39443e78f0a)) (q (w 0x113e1ea865c8813 0x2562228c0df1309 0x199432e865f09b2 0x1efc6438b9488ab) (w 0x3634394445f8f8e 0x11c62c7879888cb 0xba239c7f10951 0x113463d448185ee))))) (q (q (q (q (w 0x103c3c9448398f2 0x103c39444af8d02 0x113443044c38cde 0x13861d6881e89bb) (w 0x34a02ec05d13ad 0xf7c0c140d384aa 0xaa60d482a887bf 0x329a275c1a919c1)) (q (w 0x2b428f450b850a 0x144e1728d088a1f 0x18aa28bc59311c1 0xb9c6d5451f88fe) (w 0x14c6178892285cf 0x244a29cc14d1a05 0x10dc15b455d85ca 0x28627f80a08acf))) (q (q (w 0x205a22ac8bd08a9 0xbcc67e405d80ba 0x15d60d48cee89ff 0x22fa1b3c36715bd) (w 0x6a4634459f8502 0xba61748ac08b47 0x2822d3c2f51345 0xa8c22f40a18352)) (q (w 0xcce1998c1688bf 0x117e3e4845f0f6d 0x1f243c98c87119d 0xa0467b45a98d02) (w 0x16e626c879e8b6b 0x16ee3438c89140d 0x45c4e545cf8d96 0x174e46d86c08ba3)))) (q (q (q (w 0x17de39783410e4d 0x19ba302c5970c95 0x183634186078b2e 0x187633f85990cdd) (w 0x152230fc3cf14c1 0x29fc39446258646 0x51e0a386408c57 0x51a31cc9a10cd1)) (q (w 0x34c20a3c639027e 0x23fc3ab43bd877a 0x1e44209867e8c8b 0x1a2e11d80108c8f) (w 0x1ccc32589750e55 0x103439546958352 0x14043c1469d8e52 0x392355c7d90f6e))) (q (q (w 0x228c30c40ad815a 0x35e43c846ad8312 0x1e74280877a8d9f 0x1b4e28087888da3) (w 0x1af22e7c5cf0f31 0x50619f86570282 0x2582377cb191935 0x1bbe37786f7842a)) (q (w 0x1be63d3840d0f31 0x1f42381c58f0f95 0x1a6a394c7cd0b1e 0x163c2d3473b827e) (w 0x14fe2a9853e8e8b 0x4fe341813f0d49 0xc4a3eac2810ff5 0x13f43bf47e1850e)))))) (q (q (q (q (q (w 0x1b4e36987bc8fc7 0x18e434481530c85 0x84c1864147828e 0xe6e1cd86b082a7) (w 0x1ee431cc5970e5d 0x1cac2cb87a28fd7 0x1fc62cb87328fdb 0x1f243c9840d0f41)) (q (w 0x20062cb87368ff7 0x363434e48098f9a 0x20263f68809081a 0x191a40ac69d0e6d) (w 0x18ae315827d0b32 0x1e7a323c2130d29 0x206e39586958b32 0x3142248c9510921))) (q (q (w 0x207e072800f0156 0x207a414c1e10565 0x246c22a482b981a 0x11cc3da4455894a) (w 0x17a222ac4550f7a 0x5d4359447380da 0x58433745e9821a 0x9ec4ce482d8e42)) (q (w 0x20fe0d888f29077 0x18da345c68b0569 0x49c39348418232 0x2136219877e824f) (w 0x213e060816501f5 0x26aa025c04b0d65 0x5940984851836a 0x218611d82b88263)))) (q (q (q (w 0x1434181486f8366 0x16543a6450d88d6 0x165c393487b8e92 0x143628685ca911b) (w 0x12c0ae81510d11 0x1cfc0a886b88097 0x1d1c0a886c0912f 0x21140a88620913f)) (q (w 0x1f7603687dc914f 0x6cc26a83210021 0x2c7c345486f90de 0x1cbc28087268d17) (w 0x22b61248b549153 0x1ed245bcbd50e7d 0x38443cc47e38fc6 0x19fc2ca8682917b))) (q (q (w 0x1ee42ca87b4917f 0x32242c985f6918b 0x1d442268692918f 0x13ec28087808d27) (w 0x13ec36147e38fc6 0x2c405948db8d82 0x18f42cc88488167 0x23862c9878891bb)) (q (w 0x31c04b803519c5 0x1f7402b806d11a6 0x33fa01ac217001a 0x1c9a02bc2ff0ff2) (w 0xaec0794097947a 0x3ce0678574818f 0x96c069c0d303e9 0xe76486839c83eb))))) (q (q (q (q (w 0x16223fcc6f50605 0xd7426d48d380a2 0x23b62ba872691c7 0x1efa3fac7f50e0d) (w 0x1902477c87509ee 0x18c33248f180c6 0x229613788a491e7 0x3dc33d8cf50d79)) (q (w 0x225e44b877a81ef 0x23d63cf81510e91 0xb6c6cf48f98d86 0x242e13a890491ff) (w 0x244e39f84fd0e91 0xba6233857305d1 0x15ce39f85010e8d 0x249248dc21912c1))) (q (q (w 0x23bc3c049238446 0x52c2ef487590ea 0x16e62dc87a0925f 0x1d0c34d81430d79) (w 0x13f43cf49398096 0x1c045b949478ef6 0x252610b85548e03 0x1b124a8c4e31531)) (q (w 0xb24aac6b90772 0x202c3a5495782f6 0x256611b82b49017 0x1e9a4adc18b1699) (w 0x6c400845b98b72 0x7c415d8ba292d7 0xe34439496d85fe 0x177c399438d8732)))) (q (q (q (w 0x26160a78bcc92f3 0x1aba4b6c96d0605 0x21da4c3c71102a2 0x2686169899b851a) (w 0x269657e804f100d 0x1f0a49bc9370f0d 0x9924d5c78709fa 0x7ba4dec22f17b2)) (q (w 0x8ec13080110042 0x27160108cc29383 0x18924e3c1eb026d 0x281c3594625864a) (w 0x33b406986ae9397 0x272e45b89ca81a7 0x1de43868a410d71 0x1b04520871493b3))) (q (q (w 0x1cbc11389db8f1e 0x36040f549e18e2a 0x33e43c749e983d2 0x19524fac6bb0e1e) (w 0x18c69849f99a6a 0x105c20d860a93f7 0x80c30c8136882f 0x30ec2c4420383e2)) (q (w 0x5ec68a4a05850a 0x315437f4a1183e2 0x286621987849427 0x1a9250dc3b90fdd) (w 0x30ec64f45a38b46 0x1ac3c24a39850a 0x1400580e4949b 0x296600d8682800b))))))) (q (q (q (q (q (q (w 0x31ca52ec5c30f9d 0x16ac52e4a63889a 0x16ae22182bb09ae 0x324a52ec39509a5) (w 0x10cc3d14a658016 0x29ae57a87cc94d3 0x175a48cc5c71231 0x15b42de4a718382)) (q (w 0x103430887cc94e7 0x29de3d18405187e 0x1a9253cc46b0f2a 0x30fc53ec9d11692) (w 0x29f253fc1b30f46 0x37442ce81030366 0x2a164cb858894fb 0x101420687cd0516))) (q (q (w 0x29fc53e87950366 0x16746e881030f2a 0x29fe0d98bd894fb 0x186415d8d070e99) (w 0x46c23c82b7101e 0x200c460862f10a2 0x1b1c0d9876f14fe 0x112c22386089533)) (q (w 0x1a0c0688dc912f6 0x1e5436386a51532 0x1db43d78c1f0b36 0x12fc14a8a7d0f9e) (w 0x8bc5fb459b8366 0x360a54cc1b314fb 0x2a3413182b50862 0x2a8653e81e1045e)))) (q (q (q (w 0x2a9e3418c3f06f5 0x2a9a556cc3f140d 0x82c31787b901be 0x1e140f682690042) (w 0x2432553c6c70f2a 0x2a9c0c3862f0232 0x11ec0d88aa1045e 0x5fa53eca9914fa)) (q (w 0x1a0c352874d176a 0x52c0a28151029e 0x1e1436387a30b36 0x322a0bfca7d012a) (w 0x9342b489a90c32 0x170c2e087c709ae 0x1e8c3b782e1155e 0x40c3c2803708b6))) (q (q (w 0x29ac341459b82fe 0x26a62e38283050a 0x11441a0899f0d05 0x36cc30c862f0f72) (w 0x1d7c33084731352 0x31dc3a6889d14ee 0x1e543c280370ede 0x1b1c2cd81030f46)) (q (w 0x1d7c5da459b82fe 0x110c22d86a51512 0x1f1c26b89fe9353 0x29dc4d48aaf1256) (w 0x1b1c3d1859b03e2 0xdc08187850f2a 0x10ca0bfc5c502fe 0x6c2408c3f021a))))) (q (q (q (q (w 0x1e143ca86c70f46 0x1bfc01b84e30f8e 0x8bc6e3459b82fe 0x43421987c709c6) (w 0x1e8c00d8481187e 0x1bfc3c287950d8e 0x34ba2cdc59b02fe 0x273a4d4ccb9049a)) (q (w 0xa42508747186a 0x205c3a08285178e 0x11ea4ffc81704d2 0x207c21d89ff1352) (w 0x98c5e38a8d11be 0x22843fe873f102e 0x8bc06681a90e42 0x27fe0d48721102e))) (q (q (w 0x27fc134c22f04d1 0x27fe40b81a90e42 0x6c4008806f18f9 0x1cfc0d487210e7a) (w 0x19c42f4840f137a 0x1c841338ae1178e 0x1d0c40b88a10352 0x333a535c9ff0e82)) (q (w 0x2a342f3423b8476 0x6a4390823b108a 0x27fc01088171142 0x331460745e794d6) (w 0x179c0d881e30022 0x1cf44ff8a6b0042 0x205c45081a90e42 0x3442ac86708bcf)))) (q (q (q (w 0x1acc0d48721019a 0x1d0420088170e82 0x22842f38189116e 0x23046eb49ff902e) (w 0x1034338874f178e 0x6a43908405081e 0x179c0c387410e86 0x179e4ff88171142)) (q (w 0x1d0a40bc40f0865 0x63450f48a1805e 0x287e00d842693ff 0xce41a0849f0f39) (w 0x29f61138a4094d7 0x2a2635988b7133d 0x60a511c5691445 0xce45034a9995ba))) (q (q (w 0x2a9e1b585869543 0x1fd255ec4b10dd1 0x9bc2ba47f58dea 0x2b163fb87669583) (w 0x2b7e25886e9144d 0x2852570c4e31995 0xf6c1fc4ae38ad2 0x179a127c24f0022)) (q (w 0x245c34d4ae59a1e 0x304a573c7430e56 0x16f2574c4e30fee 0x37122dec585184e) (w 0x172a575c75515c2 0x87439f870d05ca 0x2c162ad88d295f3 0x16f623c855b0b79)))))) (q (q (q (q (q (w 0x2be43f184e30eaa 0x12dc2c64b1195c6 0x138c3aa8ae10cd6 0x2be43f18b110ad2) (w 0xd740ec4ae195c6 0x7c439381b30de2 0x1e140d289510b2e 0xb945cc891515d6)) (q (w 0x16f42e2873f0e1a 0x2b8c10e875509c6 0x2c146e241d995c2 0x2b8c57081d908fa) (w 0x16f65ec858885cb 0x25b251bc149146d 0xd7c24c496d8366 0x5e439f435f944e))) (q (q (w 0x289e113870c82f3 0x2b8643a84750d55 0x172a571c7d90b95 0x9142a64aeb95ca) (w 0xb445154af984a2 0x99c077858a960b 0x149424a81e89623 0x20dc0898c4c8a4b)) (q (w 0x1d046d2878a9633 0x1a640a2878a963f 0x1aea1efc3df0d76 0xa3433c878b0296) (w 0xf7c09e82cf061e 0x53c35d43df963e 0xf7e1ef86550f16 0x11aa58fcb7f0e81)))) (q (q (q (w 0x14462be83030a22 0x237c09a8df318bd 0x31403482d507be 0x5943c58031022e) (w 0x44c6284b2780d2 0x1a416a8759164e 0xc40e480fa8227 0x272406281131632)) (q (w 0x6c03482d502ca 0x3ee1258b168063 0x1e62089c0310cf1 0x72626b84d9184a) (w 0x1e2a4e4c28f15f5 0xb3c5804afb8866 0x1e642c884c4962f 0x141c1598bf3034a))) (q (q (w 0x13d423682370abe 0x2d8c23a87910392 0x291c3cc41c980d2 0x72416782d718a6) (w 0x2d8c27a84750f22 0x13cc52341c980d2 0x2c660d98bae89eb 0x1e640e584f50f21)) (q (w 0x2cae17986ba964f 0xb4c00e4b2d8e1e 0x88c42f4b3180d2 0x141c5988b26966b) (w 0x2404283801c9663 0x1d045938b2d07be 0x7260e48b3110aa 0xad4480c43b0a9d))))) (q (q (q (q (w 0x11d4593c23706b2 0x72603481c91663 0x1d0462983df16fd 0x2ce65938068966f) (w 0x265c597843b0a99 0x11f403481b3046e 0x2cba59cc1c91672 0x366435d4b3b9786)) (q (w 0x19c2e54b3f8de6 0x1d0410085309683 0x1de25a4c6f30e1e 0x30843cc844d125e) (w 0x1a6433c89f503e2 0x1e2c0b4816b0d76 0x13e40348b4917e2 0x259c59f86f3090a))) (q (q (w 0x2f9c3878181167e 0x172a497c6f309f2 0x2f9c44d4967917a 0x1e3c0e4879509f2) (w 0x1e624fac6f3125e 0x1a428389f507a6 0x106c0e2851e87a7 0x146460a817d092e)) (q (w 0xee468a843303b6 0x30840f8877900d6 0x19e427c83df0dae 0x259c3c58bf102d6) (w 0x1c3c03481c907a6 0x1e3c37984f917ce 0x44a0bec6bb125e 0x3152089c69904de)))) (q (q (q (w 0x229433c41c587be 0x6c35d870f07be 0x1bcc0be87410402 0xf4e173879682fb) (w 0x5f413581c50de5 0x60414681f4838b 0x2f9c38781c90f1e 0x1d040be826b0de6)) (q (w 0x23643c541c9838a 0x1e5c49285cb0a66 0x1bcc27c8be70e1e 0x5f40e4879504d6) (w 0x1d040be828f0cf2 0x1d040be828d038a 0x2bea0bec6bb038a 0x1e520e2c3df080a))) (q (q (w 0x21ca0e4c17d1672 0x2a120fac4e706ea 0x1a40be841b8366 0x2e1228fc85504d6) (w 0x16242a885af05f2 0x147c3c884f309b2 0x1e643a0885504d6 0x13660e4852f117a)) (q (w 0x71626c81c50ef1 0x21540e284431531 0x7161ef878b1afa 0x25b43c880671a91) (w 0x14bc0e283df0eb2 0x5f462987410392 0x2edc28c41c580d2 0x35221e3c3c71642)))))))) (q (q (q (q (q (q (w 0x1c3c59587910b2a 0x2ce40be41c98392 0x22f40e58d8e89b3 0x2c843c544d989b2) (w 0x84c32a844307be 0x22b40d987591746 0x6cc16782b309b2 0x1a40be81c50392)) (q (w 0x7161248bf282fb 0x24520e4c3df0ab9 0x138423544d98366 0xf7c3c5849709c3) (w 0x854186826b1342 0x260449d451f85a6 0x5f428f8792914b 0x67c316451f80d2))) (q (q (w 0x18b65218778833f 0x1e4c26c80670f22 0x147c629806902fa 0x131426b8c248a3f) (w 0x2b5c2c644c5834a 0x13144f448d98cf2 0x148446c44c580d2 0x3094135826f09d2)) (q (w 0x13140f883030ad2 0x1a43c786cf08de 0x1e4438783df0eb2 0x1e4c66b874118a6) (w 0xfbc213446f82fa 0x161c50a829106c2 0x12c424c8a990ad2 0x147c3cb8cd708de)))) (q (q (q (w 0x1a43ca84d900ce 0x28521b0c17d0f26 0x1e5c258875915aa 0x160452b8a8088df) (w 0xec224cc7970eb2 0x126412882491052 0xd843ac806908de 0x1e4c3cb84b10936)) (q (w 0x314c58f446f82fa 0xf7c29681f1042a 0x15e224cc17d0f26 0x2e8c167849b90aa) (w 0x1d6403484a30a42 0x13162b7817d0f26 0x13143ac835f0931 0x15bc03481b309a2))) (q (q (w 0x8542ae87408933 0x1e4c38783df03e2 0x15bc24d44c582fa 0xb3c4f988768937) (w 0x1d0442a88cc8a3f 0x126a2c0c56f07be 0x13145e584a30a3e 0x1a42378ca90932)) (q (w 0x11be1b0817d0f26 0x8540d988e91795 0x147e10a89e88933 0xb4434c84dd0f15) (w 0x1264135830d0576 0x1e4c03482150a3e 0x126a24cc79902fa 0x1a40d98bcb0946))))) (q (q (q (q (w 0x126e4f4817d0f26 0x1d0424d81f10391 0xd843ca870f0932 0x26b433c41c988de) (w 0x14842c6878b15ae 0x2e742688bd9132e 0x172a24cc1f10eb2 0x6cc24c449b8d9e)) (q (w 0x1e5c3c984998936 0x27a40d9849a89bb 0x314c3a084dd0937 0x22f40be80690e1e) (w 0x13760e4846f06c2 0x137428fc215162d 0x1e4c03481c90f2e 0x147c03441c982fa))) (q (q (w 0x1a226ec17d0f26 0x1e5c26e8c530936 0x1d0424c87990aa6 0x154c3cb84dd18a6) (w 0x1e6445e846f0392 0x1e4c034870f06c2 0x1e5a0e4c79502fa 0x91459d4361898a)) (q (w 0x1d641b0846f9746 0x11e45ec8997193e 0x11ec0d9817d0f26 0x25420e4c0690392) (w 0x293c609841f0436 0xf7c3ac856910aa 0x170c1fa874117ce 0x5f43c984e30b7e)))) (q (q (q (w 0x7241b0c06905ae 0x6c0b643f588f6 0x92410c890d0252 0x339c335830f1842) (w 0x138c1fa82d314b6 0x1e4c23d81c900d2 0x35b433c43f582fa 0x32a43cb801b0933)) (q (w 0x7243878a330f2e 0xfd423c817d0f26 0x88c6ab87968937 0x2f641598997193e) (w 0x1e540be87930992 0x22f423d847908da 0x1262262c06907ea 0x1e2c22686990722))) (q (q (w 0x32a43c584690ade 0x12661d6879907be 0x2bc4484856b143d 0x1e5c2588367051e) (w 0x1c3c262849b0932 0x11e40be87930392 0x126603482cf07ea 0x195224dc1170881)) (q (w 0x125c173c03105ce 0x72437983df0af6 0x12643a0870f04e2 0x298c34c83f51952) (w 0x1d0445e87990f16 0x125e1fa8ca90932 0x308c1d884c917b1 0x5f43c987590962)))))) (q (q (q (q (q (w 0xfd4034847b08f2 0xf4c24c81c90436 0x1bcc38783df0caa 0xf4e24c87410392) (w 0x44a24bc4970f2d 0xf7c1808303059a 0x7245f381138e1e 0x12643a083f50f32)) (q (w 0x2ae450a43d387a6 0xec41d6824d0f16 0x12c41e981f10a5a 0x1d6423c83f5092e) (w 0xf4e0be879307be 0x9bc20b8a4913c9 0x113434c80310cf2 0x1d5c36b878d0892))) (q (q (w 0x9241ce40318e1e 0xd844958ce7086e 0x1e4c45e84e3099e 0x1a41e981c902fa) (w 0x1de42828be70b96 0x14145a081c90de6 0x7243798be70ef2 0x237c271898a8393)) (q (w 0x15321b0c66b17b2 0x243449d839d886a 0xfd611b83d38ac6 0xe7611b839d12b1) (w 0x1a40e485630b82 0x233220bc06905ae 0x1a643a0879907be 0x27443c5443785aa)))) (q (q (q (w 0x9ac42a8589080a 0xf7c16a8699086e 0xb3c03484170f32 0x5f43c9805d00d2) (w 0x30d42be405d84a2 0x128c186826b051a 0x1e6221bc79700ba 0x125e59684170b02)) (q (w 0xf7c24b82e70d31 0x172a173c7410e1e 0xbfc3fc8d3d03a6 0x1e6438783df19da) (w 0x1e5c59684a3082e 0xb9c35d88550e82 0x164431641d38f2e 0x4dc5d181b30f22))) (q (q (w 0x1e643ac843703a6 0x2cb402e8069082e 0x157c58e801e83a7 0x60428184a30392) (w 0x5f40e988830e1e 0x105c3cc850306aa 0x5f40e98883165a 0xd5623e8b6285cf)) (q (w 0x12c41738137196e 0x5f43c9875903a6 0x2cb402e80690392 0xacc0d9847c83a7) (w 0x2d8a173c23716c6 0x1bcc0c08503163a 0x1c3c258888305ce 0x17425180690392))))) (q (q (w 0x1ffa173c17d0f26 0x2cc43c744378a06 0xacc42f81a5086e 0x72438781cf046e) (w 0x7c4596805d00d2 0x85458f405d83a6 0x7c4173805d026e 0x1e4c1ef8b2d03a6)) (w 0x5d82fa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089733908562725388294),(2,10201784459),(10,8295777898883607280199393268129810),(13,1425561),(14,1139544312495554748),(15,9187577560622870315190),(21,119309226336310),(23,100611824025647),(24,30242878163013695304739071815257145384),(26,596739995343826685928989139083),(27,133056611958907),(28,1089999765167259710),(33,9335174031757284933784),(34,58639839069355527435075730),(35,4538191809097368862745),(37,105563586043937),(40,134156727894201),(41,1058442130236776587),(43,3712052376354677155896754998345754),(46,15637856342),(48,128107668996248),(51,133056611442774),(52,12483739734),(57,7121289991998519304366),(61,1121531011953918104),(63,1121530462466408600),(66,599235518769451343822939488281),(67,9150269686874645430304),(70,138554170097787),(72,1135039059975954544),(73,9150639005139001606187),(74,138554707361915),(75,6862751788258690465824),(76,797180567908302879),(77,9187564028380759654553),(79,12470512452569527910470),(80,58337460022442542435262478),(86,98416492470406),(89,133605830647955),(90,8633945489401927565418),(92,1134990677303369817),(93,16616891588724640494861850376637980693),(95,3579060206900091232273),(97,128102769434758),(99,851216066922536992),(105,12215058455),(106,76473745668184818658894018),(108,1139543212648169648),(109,864793391291850816),(113,16174817343),(115,12215058583),(116,36573806509518714615291935),(117,138550948356182),(119,14564253847),(121,4243016880121228550169),(123,10201727009),(124,16980517069),(125,16712007869),(129,138554706968699),(130,9335106464568667209834),(133,9335137998012866322615),(134,864774697848676383),(135,72542264228618128427761696),(137,55011474911244240002990128),(142,133056611442718),(143,9298239962829606887517),(147,133053390217294),(149,106115422691473),(151,8855256863844986175520),(152,56825306493165181198278796),(155,11677450286),(159,8928926776787827171359),(160,10470162465),(163,85772108693537),(169,869298094524981393),(170,139104932995102),(172,292766414593564689),(175,8486186877131357364311),(177,12886081569),(184,10847144907794660253702),(186,83569393803297),(187,8596691705586931859504),(188,1116998272918601785),(190,12214739030),(191,1089971726882660466),(193,12886425686),(194,12027736546106405347334),(200,9335043381186522202265),(205,8966171565502290649262),(207,277330306866276256178432737314),(208,103916131205270),(211,139104060145851),(212,516155),(213,1139547607875911832),(214,85772108308513),(215,262473513171289620815049670666),(219,128655343706190),(220,9298275991627162722397),(226,1139542662825083059),(228,16241836118),(229,16912924735),(230,33249002170082913182670886),(232,7158165463548002771082),(235,76473450479718097950015544),(236,76473745654670719966511182),(250,1139539912099848367),(253,8855473044873370263623),(257,571986937841323036501860556817),(259,842269899086766219),(261,127008760971407),(262,76171477243197728037429278),(270,139104932790455),(274,828762948696735890),(277,34458075451054093767082002),(278,1378164162030886930),(285,842273747041968275),(288,1094478076094660755),(295,604181238061297191983850274950),(308,102816619479190),(313,851247403742150682),(316,72539681625894416395108392),(318,1117021362931589240),(331,136905506881689),(334,297135834935421602510680637464),(336,1085496716571312273),(337,1135039063197180016),(338,1053968769125146726),(339,1080917242788708382),(340,549471593488007194),(343,56826413369817163788238870),(350,4464580493531110973495),(357,139104396075101),(369,5050916748228279694518374927654944),(370,9335174030109896605774),(372,2535603294399629561840217857720351),(373,517946396431925270),(374,12483674175),(375,1139544862251368641),(381,1139547611231764673),(382,115459056443467),(386,8523265060698026549423),(394,127008760193063),(404,14794739153262386675778),(409,14295900304),(413,128655343706142),(415,85771571437601),(418,1134992874514653262),(420,194620672491619),(421,138550948356126),(422,806192165813674015),(423,13423403142),(424,1085473625686122641),(426,1121529913583386811),(428,16309305533),(430,1035927975088218151),(431,1044962122311278786),(432,1139543209426755758),(433,127008761258150),(434,1139547611231649985),(435,16711819465),(436,1121528814071783651),(438,1080992565912625264),(441,1486246156249423882),(443,9297861653862831292448),(445,3800425643785433899033),(450,138548935098401),(451,138554169581598),(454,1058467422225785007),(455,623997043955390235263103795302),(456,12953297049),(457,1053944579600900150),(459,1053944574768840766),(461,133053390217246),(462,1099011914573775035),(472,76171514199765411928932528),(478,4169428079254035374094),(483,5131927531100488300638626459680785),(484,139104529907895),(486,1522279351851835399),(489,1139544309341053106),(490,1085473625417654417),(491,1522279351851835410),(495,704545),(498,106115221397649),(499,1089950282312065105),(502,133605831123122),(505,1135007169910759478),(506,139104529948859),(516,128655343706198),(522,13724936103721805086776),(523,16980033622),(524,9150666051479267631279),(525,9187537013379595436207),(527,1085484072456175761),(532,16644776088),(533,131949583122479),(537,508960090113040416),(539,3800308532600855978026),(543,1121502422369714342),(551,72846414577303797266989072),(552,101167351931027),(553,139104530301141),(554,41875550224955183330764770482527674416),(558,76473450376141908490027165),(559,623996742129952889802278699058),(560,12550750362),(562,133053390217302),(567,8670843515787348926634),(568,138546720432214),(569,1058442681200550027),(571,516126),(572,16242229475),(573,16242262243),(574,15705358563),(576,106115153797167),(577,9297861653862831333457),(582,1121529913583386807),(583,36574175502955780592230438),(584,55313890766043988045119539),(585,133603280773290),(589,990907380299948189),(595,16107036719),(596,563012083009585200),(597,13282160193960348811304),(598,13282196222757367775272),(599,1080947480969617497),(605,1085486821436424344),(609,837753100084912186),(620,9335137998015013806255),(621,4464503913093844484121),(624,72844274430684240670031904),(629,481918149437243418),(631,102816619552907),(634,68727060914238),(639,391843957598109727),(644,132504104624303),(645,136904768413846),(646,302091525319101603154722488352),(647,103366643605651),(648,299615645240530842604924239904),(649,292766964819157017),(651,563009333223710749),(658,72846377854976078946623658),(664,463901001410535438),(668,292764765259030545),(670,1121523314298642585),(671,4612235524110098907186),(673,136905507012824),(674,76171476923422911161360416),(682,1085494517279621265),(683,1675405039932162132),(684,102816619372694),(686,544971292731113504),(688,1085497268072161446),(691,995407130697097386),(696,136903694721208),(697,126456723005504),(698,517946396499173398),(703,9335174031209743712409),(705,9335137998014611202235),(717,9335142502711266599026),(719,869297544702058663),(721,73145767984299750646571056),(723,67075511279647),(724,76171477310785259364548664),(725,1089933789302071357),(726,16308363294),(730,139101174423712),(732,1135039063197065312),(733,76170812822610863387762719),(734,1121530462130888874),(742,562982392370028573),(743,1135033560136122456),(744,106115422896285),(745,126449676247070),(746,123314123386407213708361757),(747,1842027226129039394),(749,3350805),(750,1769969632091111458),(751,508960090381475872),(752,1805998429110075426),(753,14499591248083033849922),(754,3187043),(755,12885426239),(756,105563317608481),(758,10884029409635961733186),(759,12212194982943049449538),(761,252231819058208790),(763,1035930174715650106),(766,3350841),(767,124804368777350),(768,2312442309423725647719788750356546),(769,3187015),(770,837748703783444496),(771,837753101829955608),(772,14942313105852063088706),(773,15052993570294320398402),(774,1089973374606598168),(776,139104932790425),(778,3187027),(780,8523269561548874842287),(781,1139543212648243401),(782,1053944577587634200),(783,950307905725521945),(784,80273610948638),(785,1035908187906162790),(786,16376553667),(789,9150639005137525235801),(791,1089951383434608754),(795,1080944184179867760),(796,1035930177131929702),(797,1116972981198831736),(798,1053922586415644778),(802,548886),(803,594269556390764966576430506016),(821,16980476089),(837,58639839069354977142194310),(838,1135039060446134318),(841,9298023790046486437952),(842,128651115626555),(846,102262702284858),(853,16108011631),(854,1040432681274704047),(872,15435948128),(873,138553901154415),(884,15571148995),(887,1085473625350602798),(890,1116992773347090489),(891,132504104591520),(892,138546787590233),(893,1139547061341741273),(894,1080963977804906559),(896,571983612963129057768875982880),(897,1135039055748030576),(916,1135043461780562040),(925,702614320642777113),(930,563013180641894431),(943,436897547668414481),(1001,783705507583754289),(1002,106115154313373),(1003,508960089509019718),(1004,15435964527),(1005,121510599205058),(1006,1085463728873414795),(1007,33247747651866065744683025),(1008,869295345208918169),(1009,15705358447),(1010,1117019159009239136),(1011,1094503917638443206),(1012,121502545084448),(1013,1089997566144110694),(1014,133053390217312),(1015,436897547735801887),(1016,1080966173405634672),(1017,1080943081916342302),(1018,1116998272919207993),(1019,15839617219),(1021,136355548889177),(1022,1058448728514674830),(1024,1116994970424639603),(1025,828762948495417479),(1026,76473450479711499269636128),(1027,1094478076094898346),(1028,1117025760978100313),(1029,8855301932278463569979),(1030,1058439924568932382),(1031,1139516821147566234),(1032,1058449279075868826),(1033,15435948079),(1034,136351924822074),(1035,4169401057656271274009),(1036,131957100691567),(1037,128655343706208),(1038,134705946517679),(1039,6936818041062578905222),(1040,544988887064903712),(1041,8965991420966902775942),(1042,1085473625619234991),(1043,544997684231733304),(1045,6936818041613878231191),(1046,7084387477404552478753),(1047,1139547611231568050),(1048,1139543212648317130),(1049,292766964349403167),(1050,1121530463808848073),(1051,80273610948694),(1052,292766965087731744),(1053,4464621029226963279897),(1054,106663165255814),(1055,102816284008587),(1056,8855279413732316332144),(1057,1134987379708313724),(1058,864771402066083904),(1059,80273610948704),(1060,837749804301860922),(1061,468430992672743503),(1062,8486011236745889906720),(1063,55616380669045303061651592),(1064,129207784300683),(1065,819735405792378934),(1067,1040432131183337622),(1068,139103053611202),(1069,136351656386614),(1070,1116998272918749241),(1071,1053945679448522926),(1072,842273747041992851),(1073,14315123807345938333762),(1074,16107036702),(1075,824256600088977543),(1076,1139547611231617208),(1077,136905506881720),(1078,1139516821147631770),(1079,581900129672843494267743715462),(1080,1121530463741853880),(1081,1062978718233223343),(1082,16108044399),(1083,1085473625686343855),(1084,1139547611231699122),(1085,1089999765570019392),(1086,1121529914053157080),(1087,9298280537558256320614),(1088,1139547611231748312),(1090,15089945614032249954338),(1091,4501275802401184669725),(1092,1139516821147631786),(1093,12483674158),(1094,102262836715598),(1095,1044962120432017583),(1096,1040432130981970062),(1097,15435948062),(1098,15704383518),(1099,12885540897),(1100,1134992872366907451),(1101,68727195156542),(1102,8929061886975671803965),(1103,1035933474257379361),(1104,105565397712943),(1105,15503745190),(1106,76473560971030804491337760),(1107,7084207325725359611937),(1108,126456320352314),(1109,436896997308817433),(1110,16980345011),(1111,15435948118),(1112,80273610948686),(1113,581888342240237841663614443542),(1114,7563885732483294199948),(1115,126456722677824),(1116,4058499894839288782862),(1117,1117025214578606256),(1119,1089999762885664792),(1120,842274297670213779),(1121,132505715417264),(1122,1089999768120156262),(1123,9298194943326745714759),(1124,4612231017210057261081),(1125,563013732814045234),(1127,544999332425170969),(1128,517946946456313882),(1129,1121530463943147736),(1130,4612230989720387510304),(1131,133606769811486),(1133,128658296397854),(1134,8633913976300372017275),(1135,12550873242),(1136,138546720129083),(1137,4665404855587400204054148560576537),(1138,8633918497494601515146),(1139,1094477526070509718),(1141,1135043453391888414),(1142,6862706752261812838422),(1143,131957099716687),(1144,5756032712776511356943),(1145,9297807599670978142223),(1146,1053947873034772511),(1147,15704383574),(1148,128655746220065),(1149,2398355982998258786326),(1150,797172872333721632),(1151,136902150979741),(1152,133605830836379),(1153,56523849801464235422056480),(1154,69823804902812966394978326),(1155,797172872333688864),(1156,1121528813870317752),(1157,571996609764109536384212213782),(1158,139100771729562),(1159,544999332492271641),(1160,129207784038539),(1161,128655746261056),(1162,1139543212648317098),(1163,2398355985198490058781),(1164,626464155336925249773901381664),(1165,132504104468625),(1166,1139544862318485724),(1167,864757652734271518),(1168,1116999922856960055),(1169,806175123316138009),(1170,252231819058208793),(1171,4464391319254533922841),(1172,106115422937264),(1173,16980476124),(1174,134706416476306),(1176,1085497268072218825),(1177,851216067862069280),(1178,134698295296056),(1179,1135043461780512846),(1180,12886179873),(1181,1139544860908855483),(1182,1139547611030438076),(1183,1067450426050068560),(1184,75264524642092373230682295),(1185,544992735355404313),(1186,15704383535),(1187,15704383584),(1188,1085494517279613073),(1189,837769594638655542),(1190,7084252354570109820987),(1191,106114683740217),(1192,1139543212648112304),(1193,16712007896),(1194,131947905556510),(1195,7305586271207541497895),(1196,133603280773274),(1197,1040428282691068039),(1198,1058442130840731787),(1199,684627416971264024),(1200,12953452704),(1201,139100771770522),(1202,8855504632750777385130),(1204,1094477526070542490),(1205,7158178969948368552070),(1206,581890458266250487958012887072),(1207,9335137998014409965762),(1208,1139547611231781084),(1209,131956830978078),(1210,508960090112655377),(1211,292766414593589277),(1212,72542411802572917127462944),(1213,436899747228549145),(1214,139104530219195),(1215,103366643826845),(1216,121502545149984),(1217,1094498968359362743),(1218,436899746691670033),(1219,100059920646177),(1220,1099011915513651410),(1221,128654538793115),(1222,136905573990589),(1223,508960089509019662),(1224,1121528813870252208),(1225,869298094524833945),(1226,596749967542681671561671606297),(1227,16443203754),(1228,436897547668422673),(1229,1085473625686270105),(1230,4464621029226963206169),(1231,436896997308620825),(1232,9335137974922652278937),(1233,67075511402543),(1234,1094478076094898315),(1235,1099011914909311159),(1236,1094490170722803847),(1237,136355146301551),(1238,436884901674221593),(1239,616567891160405859623907475564),(1240,396364600662482969),(1241,4058720588815631785998),(1242,102815746965565),(1243,1040432681274720431),(1244,396364600662482975),(1245,4464621031976145264719),(1246,102816619511958),(1247,61057026490673648194666635),(1248,480377259277109102104450097290),(1249,544988886527975456),(1250,824254950485975175),(1251,792727002435534894),(1252,136905507012801),(1253,8486367013419199496217),(1254,9298240006267967471818),(1255,463919145969901590),(1256,563003285641101341),(1257,67077122154558),(1258,869297544769020057),(1259,12215238719),(1260,100060793077810),(1261,1035927976698904626),(1262,8188182587),(1263,136905506832567),(1264,8486340043500361138232),(1265,1094503917638443208),(1267,14832591033),(1268,1035927981665935530),(1269,106114684551321),(1270,436899747295928345),(1271,1094477526137757862),(1272,1121530462130856089),(1275,544999332425162777),(1276,79170608947215),(1277,3800421136337515831313),(1278,109413756493959),(1279,1040455771018903687),(1280,436899747295649821),(1281,119303521927200),(1282,136903694672038),(1283,396364600662286361),(1284,133606435250386),(1285,4169428084752130891850),(1286,463919145969926223),(1287,9335137998015349522633),(1288,797228948567482399),(1289,73146432067095200283426848),(1290,1121530463808970968),(1291,9335174031210750476482),(1292,8928737604161860468768),(1293,4169401058206027358239),(1294,129205167055002),(1295,119311240331438),(1296,136905506963639),(1297,139104932823256),(1298,139104932921564),(1299,819718359335002163),(1300,9150666051479267770566),(1301,869298093920854161),(1302,1121502421899804825),(1303,1094503914618151051),(1304,1139547611231772903),(1305,1121528814205984976),(1306,4464404833902377828377),(1307,292764215570325529),(1308,1121528813870047398),(1309,1121530462130938039),(1310,562985691509030944),(1311,396364601467789343),(1312,391843957598208031),(1313,67077390590014),(1314,121509458231453),(1315,68726859587646),(1317,1040432681274515591),(1318,1089933785140813839),(1319,72846488431768659466584096),(1320,869297544769233071),(1321,8597223194669492920498),(1322,75264635322574957228515506),(1323,136905372664009),(1324,133052584837144),(1325,1139540462862344379),(1326,1058460825156141226),(1327,116004383023126),(1328,396364601467592729),(1330,873795096478441611),(1331,544983389170819097),(1332,8928737604161256415264),(1333,8560036900521772703815),(1334,7158129430352400441490),(1335,67077793243198),(1336,15089887039198071160866),(1337,139104060408021),(1338,563016481593163864),(1339,1139543754282836055),(1340,9335142435085529776160),(1341,63229301080123),(1342,4243142982560129671199),(1343,129205167136943),(1345,103366643630131),(1346,1121515067021918378),(1347,126456051916854),(1348,8486367018367001821209),(1349,108807788399861599707005000),(1350,12685074598),(1351,562985691508981786),(1352,1085494518957547718),(1353,37783470180869797893832736),(1354,1085473625686147217),(1355,132506990485703),(1357,100617260572822),(1358,1085495067505336465),(1359,1094504467595583690),(1360,896264710197075993),(1361,139104530219186),(1362,139104530219191),(1363,1121530462198112440),(1364,495447091603677254),(1365,9335137998013805895825),(1366,73145620410341663747334169),(1367,139104396075228),(1368,132506923581645),(1369,139104932790456),(1370,1044962122311057582),(1371,12282282134),(1372,119303521828896),(1373,55011437891656403468599327),(1374,136905372786883),(1375,8744815161660094955674),(1376,4243043903368260165654),(1377,9150404799260976144438),(1378,15839289450),(1379,4538426026516776935446),(1380,819703516062203936),(1381,4169401058206027079705),(1382,995407130697097394),(1383,133605830877331),(1384,136905372786904),(1385,9187564043226314383554),(1387,1121515617918664857),(1388,139104932921527),(1389,139104597278907),(1390,139104932823227),(1391,1121528813870399688),(1392,133606770761839),(1393,126452025401406),(1394,1572927),(1395,58035302232911942928236576),(1396,1139543212648104124),(1397,12885901422),(1398,136905506832571),(1399,136905506881719),(1401,4612194984016132972623),(1402,4464548950739855573017),(1403,139104597016685),(1404,16309174461),(1406,1094478076094898330),(1407,139104597278905),(1408,136902151209136),(1409,436899747228819481),(1410,869297544165040273),(1411,139104530170044),(1412,139104530301116),(1413,72846340916443688849703106),(1414,76473745654662473696542925),(1415,96768768655499),(1416,9187523493234663153830),(1417,116009685147786),(1418,128655075172406),(1420,9298240006267967332527),(1421,1062978718233125003),(1425,1049400842966925360),(1426,8855306453475109748880),(1427,16309305531),(1428,436896997979717657),(1431,1058448728716075162),(1433,1094503917571096746),(1434,1053945679448490035),(1435,1116998272918667312),(1438,123615100291544634567647238),(1441,4464621025927757037585),(1442,4888511378155776765862037833564191),(1443,1044962121707233446),(1447,1049458024417689794),(1449,1094503917571219669),(1451,8633913992245169733770),(1452,139104597278877),(1453,1085463728604979342),(1454,8966176092743431454914),(1455,73450582312183234219262006),(1457,136905506963643),(1458,103366643761299),(1461,869294794446397585),(1463,873796744135131270),(1464,517972787932479526),(1465,1040432681274695830),(1466,6567734513308464062525),(1467,752135226322731030),(1468,8523413684433464967302),(1469,8670987639222433071242),(1472,4464404833902378016800),(1475,1139540461117464759),(1477,33248374904215516744040465),(1479,1035927976296177703),(1481,4058639521273291857951),(1483,4058747614811778531342),(1485,136905574121651),(1488,508963937799503889),(1490,16443097184),(1491,1121502422637977753),(1493,102265051004955),(1495,1135039063265132714),(1496,5755947154283021582368),(1497,105557411618831),(1498,8929021365024385925136),(1500,12214599743),(1501,1139544859566686396),(1502,563003285641371677),(1503,12483739711),(1504,133605830893746),(1505,7158178970498392998043),(1508,138554371817681),(1509,1135039612953886896),(1510,436899746691678225),(1512,127008760971398),(1513,1094503917571063974),(1515,1094503917638443174),(1516,12550873258),(1519,131951059804241),(1521,1116949888635699256),(1522,100067235856447),(1523,100067235774527),(1526,8486321976872633163830),(1527,9298239962829606625341),(1528,106115422945440),(1529,1139544862251368636),(1530,9335133471323024908448),(1532,1040455770549117063),(1533,4612194985665601798192),(1534,106115422830752),(1535,1058470170803527855),(1537,8929215040155234287762),(1538,131953610063935),(1539,702630267856855070),(1543,7158165463547868733606),(1544,1139544312159985847),(1545,1139540461520175292),(1549,1053944579198673062),(1552,1139516821147680944),(1553,1121528814205984944),(1554,139104932954299),(1556,139104932921560),(1557,1094503917571219657),(1558,1139544862318485692),(1562,16644243545),(1563,68726859243579),(1564,83569393999950),(1565,134702523932838),(1566,586850076478031976435410927754),(1567,1089954680358510679),(1568,544988887400505376),(1569,102816686727334),(1571,129208119345182),(1573,106115490046128),(1575,127555698098265),(1577,105565330784319),(1578,508942495779250208),(1579,1121531011081502914),(1586,1139545409590984898),(1590,14564303000),(1591,1134992876326101023),(1592,100617059221639),(1595,139101174423728),(1596,1134986279256858705),(1597,702640713217220636),(1599,75264635363083714307678375),(1602,4612231017210392829981),(1604,1135033558256771143),(1607,7121289990348647784615),(1608,75264635363083714307678358),(1610,1117024664487215270),(1612,106115154460838),(1615,1121530463808970936),(1617,79172421288017),(1618,101167352037523),(1621,4612231007314452414493),(1623,8670811983992216232071),(1624,9150404784419448447030),(1625,1085497268072161425),(1626,1121523863114940586),(1627,8670843516337842946223),(1628,1094477526137757831),(1629,102816686727318),(1631,4612194978516896579613),(1632,6752197464743073595478),(1635,102816686727303),(1638,102814740168782),(1641,846779546565165203),(1642,549472143847800858),(1643,139104932995265),(1645,8928778133259636375584),(1646,4058499894839288782865),(1647,1139547611231748280),(1650,3800466176182080233497),(1656,8633913992795529732231),(1657,102264782405655),(1659,139101174431904),(1663,549472143847866394),(1666,36573806464468972835561497),(1667,797172872199274527),(1669,6442901527),(1670,7449870383),(1671,532543),(1672,516143),(1673,134703195054263),(1674,355810761995763743),(1678,128651250065504),(1679,76171514199764862173118640),(1681,616549754764057160756215906336),(1682,4501275802401721540637),(1685,869298093920878737),(1686,1990851),(1687,1099011913835569335),(1688,463918595744325646),(1689,1053944579198672935),(1692,122408351372412926619615298),(1693,126452025180222),(1695,1139539910891790493),(1696,123315045737123898500644930),(1697,1139547611231649980),(1699,133056611369071),(1702,8929305057166025908286),(1703,7718420539),(1709,797205857883873312),(1710,8389509179),(1711,120960373571611),(1712,1121529914053157048),(1713,562985691509096480),(1715,132506923409578),(1717,136905506881729),(1719,508966136890122288),(1723,70730757670650476347392175),(1725,134156727853234),(1729,139102986404025),(1730,9335174030111171993776),(1731,9002857885867223261337),(1732,9187523495984113320089),(1738,549472143847866410),(1741,4612203964823819771933),(1742,562982942729912346),(1743,136902151209120),(1745,76473708765687265444692080),(1747,106115422896282),(1752,1116958680366063631),(1753,828762948562706567),(1755,9297807599672186568736),(1757,68726657892399),(1762,133056611442766),(1764,436896997912944662),(1765,119311172296726),(1767,139104932552882),(1768,133056611459195),(1770,1000285777286424599248549183519),(1772,864786794154557502),(1773,616563962704912443743230885952),(1775,136905506644123),(1777,8854874052928253198366),(1782,1080943081916399648),(1783,1080943081916432416),(1785,121510598287392),(1789,16980074653),(1791,1139531664621789354),(1792,8854941606371364626482),(1797,4464575989931483717654),(1804,37783396267791063751852061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082668 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c44ac8ddf166d 0x7240be8793042a 0x7c41ef893300d2 0x1e4c10a874118a6) (w 0x36ec37941d382fa 0x105c3cc81d317ce 0x11d455a42e78f22 0x69421b84978f1e)) (q (w 0x1c3c16782370566 0x7c402e80690392 0xb9c0e986f317ce 0x17424b81c88933) (w 0x10da173c2e703a6 0x24cc0f882b3034a 0x1a43a081f107be 0x1c3c173849917ce))) (q (q (w 0x72411b81d30de6 0x44c4fc41d380d2 0xbc420b87990a62 0xc423441138e1e) (w 0x105c3cc83df0fde 0x14b41d686bb0f16 0x44c0ff81f90caa 0x74c02e817d0f26)) (q (w 0x30d2018c70f05e2 0xb441c8830d051e 0x11a4235844d0d32 0x1d043c5852d075a) (w 0x105c3cc83df0062 0x174034817d0f26 0x11d41af403183a6 0x1e3c29687591796)))) (q (q (q (w 0x105c02e81d30062 0xc60be87930392 0x14b41e589e313d1 0x105c02e8bcb0366) (w 0x5f43c981d30392 0x44e03480310de6 0xb9e0f58a6500e1 0x151c3c587e90881)) (q (w 0x2cbc4118911009a 0x14b41d683df05ce 0x7a40f580230226 0x105c02e8bcb0366) (w 0x5f43c987590392 0x1a401886f303a6 0x101c205860a8047 0xb042c985b28063))) (q (q (w 0xf041e2886280bb 0x1d2c582801a80d3 0x54432f86a30d02 0x1e840a781450296) (w 0x343c0a189168227 0x5f608d86368287 0x61c3b5868b16ca 0x7240d888408393)) (q (w 0x68611781a08393 0x6840c3876b0d15 0x74c0d081c883a7 0x323c66941a1830e) (w 0x5360a683008393 0x20aa0d0c1a104d1 0x1b140a485c9120e 0x1b411041d38d02))))) (q (q (q (q (w 0x74a134cb0f03de 0x92c14181a104d6 0x207a0e9c2810e96 0xb9e12581a10042) (w 0x207c3e3861f1351 0x1b142098aeb0b2a 0xb9c3fe87bf0f26 0x1f24125828103a6)) (q (w 0xa0c34081a104be 0x97e13181d3850a 0xae412f818702f9 0x5f611781a10476) (w 0x9840f780491381 0x9ec16b85a884bf 0x1f240e981d10d02 0x5f40d8874b0556))) (q (q (w 0x11f44c141d18ed6 0x6cc4f781891626 0xb3c0e842ab8362 0x5f40d081d30556) (w 0xb9e0e98c4283a3 0x206431b81c915d5 0x7441738189030e 0xaac3e385950362)) (q (w 0x6cc3df81a103a6 0x8ec31b417d82fa 0x74c0d08cb90556 0x74643a87bf1a9a) (w 0x6cc11d89c50c6d 0x2b940e8423b8342 0x9440e441d18476 0x2dbc31b826318fe)))) (q (q (q (w 0x74c0be81a10ed6 0x7240138c428393 0x6860e881d30342 0x6c4173899718fd) (w 0x5f60e9817d0342 0xffa0d0c10d0e85 0x33c520857b0a6e 0xa0452841c98826)) (q (w 0x74e20989b083a3 0x87e4b08bf5043d 0x155a0ecc96f03b1 0xb0402e85af07d2) (w 0x116c2d187a280bb 0x1f3456b89088477 0x9ac13782710d06 0x1f32173c3030ede))) (q (q (w 0x37420142f19702 0xf2e08486a486bf 0x20e21f4c5c503b5 0xfa603583e90532) (w 0x23ea20bc2f308ed 0x30fc5344437819e 0x1266126830e892f 0x1cca019c0330201)) (q (w 0x128c15e44c58866 0x133e0708cc0857b 0x249226ec95115d1 0x20407f451f84de) (w 0x14cc4fb40818202 0x10de2e384368a63 0x682299c01b01c9 0x17a433d86bd0292)))))) (q (q (q (q (q (w 0x2e42dd87988293 0x1e9a0d0c7a70d96 0x1af43d1877b0e8a 0x1636207863e8b03) (w 0x168e343858f0d05 0x1e821c5c38b14b9 0x2fbc18045a9895e 0x1d422d7c5150e96)) (q (w 0x1e822ddc7cb0402 0x5b22f4cbdf1946 0x6cc268461f9bf6 0x74416780728c5b) (w 0x205432340738502 0x21dc0d4807303a3 0x16d43358c77027a 0xdc40c85ca8c8f))) (q (q (w 0x21dc0f0847909a2 0x31dc1248263136e 0x191c2df85630cd6 0x10b42a4464780e6) (w 0x191e16e86468cab 0x31dc109813d1bdd 0x110c16e88770b6a 0x197e1408263115a)) (q (w 0xc94190832d12c9 0x94c2db8c3c8d17 0x9940b680ab014a 0x296008823108a2) (w 0x139c40c8bdf0a31 0x197c0c4821303e2 0x135c140887718ee 0x2142367c64705ba)))) (q (q (q (w 0x1b5e2e0856308f2 0x94c09680f102d9 0x3c613286d70b6e 0x3c445684431bdd) (w 0x62409e86cf09da 0x21dc0f0868b014a 0x31dc109865f030e 0x191c16e85b50502)) (q (w 0x1f1c3558a7a825b 0x3c60d480f10466 0x3c440c801d0071 0x29409687330352) (w 0x61c0c481e10d16 0x31dc43b82130cbe 0x191c16e85b50502 0x30d44e8403980e6))) (q (q (w 0x1f82052c6c9028a 0x198c10980a502d6 0x1b242268145179a 0x30d44cc40a58f0e) (w 0x4f40b481670cc6 0x1e1c05286a70faa 0xcfa052c0390fa2 0x4f414383130426)) (q (w 0x8cc54d40f1835a 0xa1e0a58466825b 0x164c3d383c90fd9 0x1e9c16e80730e56) (w 0xcfe039872b0b26 0x11f421c8b1b1625 0x1e7a1e4c35915f2 0x221a2dac79d16e2))))) (q (q (q (q (w 0x11e42da84d1034a 0x1e2c1a083c90f46 0xcfc39586bd0ef6 0x5ec16d869b0576) (w 0x9944db879d151a 0xf260398281048a 0x21dc3d08a6f0ef5 0x1cac0d482810792)) (q (w 0x10621e4c33f00e6 0x28144ae823308f6 0x16d61408189136e 0x1864323c6d10b95) (w 0xa043ae82150cbf 0x80c0bb888e8d17 0xef41d4879d0672 0x1a2c3d08ca309ee))) (q (q (w 0x195c3bd878b00c6 0xcfc039872b0352 0x1d7414083c909ae 0x84c32f41778d7a) (w 0x1cc39581a902ee 0x5de3ae8281067e 0x80e40c845508bd 0x80a0e8c1a903a1)) (q (w 0x7c410981e1175e 0x312c23c8039014a 0x92412282331922 0x9945b982230a12) (w 0x80e140817704ce 0x172a0e8c21503a1 0x164c3de433f8d56 0x25d433243c98e5e)))) (q (q (q (w 0x25d222ac6f90f96 0x164c399864b102a 0x2940e8833f08aa 0x8540bb80730072) (w 0x3d403041d18426 0x277c57789c907b2 0x313a030c0730206 0x1a4222ac5a91646)) (q (w 0x1ccc39c8727197e 0x11541c8833f0352 0x1cc3558bdf08d6 0x84c0f8828102ee) (w 0x80c0e88061042a 0x3d4021433f827a 0x74419f821d0ad2 0x4f410182810612))) (q (q (w 0x348c65580a4843b 0xf2434f878f089a 0xcfe0bb80730f7a 0x6a420689d31761) (w 0x11544e9878888ab 0x1a4222ac1a91a76 0x115439c881513a2 0x15140754455827a)) (q (w 0x23457c8b1308e6 0x1cc05284550206 0xb6c19f8a8d02ee 0x87463b830d0576) (w 0x296140813d0406 0x274c3c483451a45 0x294030887101c6 0x4f41018177067e))))))) (q (q (q (q (q (q (w 0x94416d82bb18ee 0x186140821d061a 0x13c419a83991805 0x78c026847b09a6) (w 0x16d402480390832 0x200c07a8011140a 0x854652820302ee 0x8cc0c488a30c32)) (q (w 0xe61408061136e 0x1360bb8c351bd9 0x13451d84051bd9 0x26dc124821502ee) (w 0x1864109813d0072 0xa0403081891146 0xc1443881d08073 0xc4c18780f104a2))) (q (q (w 0xa0401c87d50dde 0x337201cc177039e 0x13627c86570fa6 0x2e92030c4810d79) (w 0xb7461680a58902 0x3ae03980391116 0x1cc01c80a51115 0x4f448d80f6814b)) (q (w 0x1e9c2c985a681e3 0x1ac050879f01d6 0x120439586bd0ef6 0xe414080731116) (w 0x3ae1428d608143 0x12ea07acabd0ed5 0x5de64f890907e2 0x1bc20e8c8150801)))) (q (q (q (w 0x11dc57282f50b3e 0x78c64c8ae483c7 0xe417641e3845e 0xbcc3868ae503c6) (w 0x159c45641e388ee 0x2c92101c2d31112 0xa0416d87d502d2 0x4dc240877a843b)) (q (w 0x10fa176c1e30072 0xc8c4c14305845e 0x143c19fc0110bfe 0x9941258afc8733) (w 0x2ab445f43f1847a 0x371400d8341023a 0x9ac610874c8833 0x22e40f8825b086e))) (q (q (w 0x265a21bc5c50b8e 0xb4c10c8bf30376 0x216425b8c2888ab 0x336a22fc76f012a) (w 0x110c3e0845f080a 0x1e8c22d86a502ba 0x2b7404a8cd710f6 0x24620aec095006e)) (q (w 0x21ec22fc40d04e2 0x19c3d189390e36 0x45c126817f10ee 0x22b416b890d0b82) (w 0x5743e68037012a 0x4742068a0088ef 0x110c0ae87cd00ce 0x11dc22d86a50f46))))) (q (q (q (q (w 0x166c5c3415d812a 0x11de04a876f006e 0x10dc4628315140d 0x22fc069841900d6) (w 0x6c033811d187e 0x11ec23b871b1b8a 0x57409b8037012a 0x46c317415d8b8e)) (q (w 0x4f453c43158232 0x1e8c1dc8bf30932 0xb4c0ae87c71b8a 0x25220cc037012a) (w 0x106443d87ef14ee 0x4740ae87c70772 0x5763d180671b8a 0x1e7c20cc4431881))) (q (q (w 0x5742ca80950b82 0x11de10b852c886f 0x1efc32e867f0036 0xee41dd827b0946) (w 0x11ac2bd8577075a 0x5742ca87c3081a 0x1f0c21b879f0aa2 0x25225dc15d0b2a)) (q (w 0xb5c04a450f927a 0x171c5c04567806e 0xdc0d380948b37 0x10343e1459f8ace) (w 0x1a840a2850f08d6 0x115c45682b5022e 0x2543df84ed0772 0x1e7c6e28567006e)))) (q (q (q (w 0x19c08e815d0b2a 0x9ac0e488be89db 0xdc42f88771342 0x25408e80670ace) (w 0x16546e88507016a 0x51421b41c982ba 0x22b422d85b70d42 0x13b428380b50392)) (q (w 0x159c6e880950b3e 0x5742ca87170f3e 0x12ea05ac067023a 0x19c6e285670ade) (w 0x165405a88f510f6 0x2e6a0e4c11d02ba 0x16dc0e487c3096e 0x16543b388ad10b2))) (q (q (w 0x72604a84ed02ba 0xad4218845f0209 0x159c01b80950392 0x21ec38b879f00ce) (w 0x5742ca80b511ea 0xdc04a81a7023a 0x360c02240678ace 0x8bc15a81190862)) (q (w 0x16543b3856700ce 0xde04a803702ba 0x2bf4126843b1a5d 0xaac1324045806e) (w 0xdc403885f008a 0xf740c48532808b 0x34bc65c826508fa 0x9441258a8d134e)))))) (q (q (q (q (q (w 0xe62022c037008a 0xf740724067934a 0x2d6206857a812b 0x41639085990e91) (w 0x60c20686951029 0x15ec13e411d8ade 0xf3c2a685510ab6 0xcec046803714c2)) (q (w 0x18740c1815d808a 0x21620e4c26b008a 0xa1431542ab896a 0x72602282810392) (w 0x337c43c8a5308f9 0x724022808d006e 0x57613d815c8733 0x10de01b82dd0039))) (q (q (w 0x1874204862b02b9 0xe6421b810504fa 0x60a1ccc045011a 0x11430e82f702ba) (w 0x10de022862a82bb 0x10dc0ae80a10209 0x5761cc804504fa 0x57466f836910f1)) (q (w 0x23401b81c90732 0x26dc00d415d808a 0xda623e815d0393 0x23d40a885990e55) (w 0x166432e4399820a 0xa0c1b444378c96 0x2a94046415d82ba 0x116022803702ba)))) (q (q (q (w 0x57634885990d41 0x10dc00d82df1a55 0x5140a7861d02ba 0x206c19d83990296) (w 0x25fa1b4c08d027a 0x115418842d985b2 0x46c0a089391a56 0x24e4169813d056a)) (q (w 0x51a1ccc36905b2 0x45c146885f1a56 0x51e09e830f056a 0xda40a382cf06d1) (w 0xe1c0a887a6828f 0x11560a383990ea2 0x16441cc88f5070d 0x210a0a3c14708aa))) (q (q (w 0x2b921ccc63d0b22 0x115660280e381c6 0xb9222fc55b0a91 0x368c39442e599ae) (w 0x114614184508977 0x352276c5051725 0xbd40ed40d5957a 0x77e17a81de83b7)) (q (w 0x1f7a287c2f304b5 0x5cc0d742f585ea 0x67e23f819e82e7 0xfa20d7c1e315c5) (w 0xac412f43e98352 0x76666b81d884bf 0x3762127c251049d 0x59401a447f8bce))))) (q (q (q (q (w 0x15e0d48056806b 0x7aa2b3c1a90e01 0x2af4569459f8366 0x93e197824e8b6b) (w 0x1e7a01ac1150069 0x16de202811593a2 0x83c09b895b0cb9 0x171c48482a30402)) (q (w 0x11f4480461983e2 0x1f0c2db86190c57 0xc0417f826b04e2 0x1f143508717059a) (w 0x11401b85c70e92 0x4641cc8117028e 0xda2dbc08d0236 0x941c746198c56))) (q (q (w 0x256c33281ed041e 0xe3e24281f10316 0x8042dd887f1795 0x1864242838f026e) (w 0x4641cc85c703e2 0x16443a8808d0236 0x1ac3c4438f8b6e 0x171c2d784c103b6)) (q (w 0x27a260c5910b8a 0x12b4193835706b6 0x28fc01887a6864f 0x5c412e822d0146) (w 0x146c2d784c10706 0x121448482a3064e 0xa5401b852f0b8a 0x46c08c83990026)))) (q (q (q (w 0x9ac06e856f0eea 0x178430b85f50bae 0xb242ee86270bd6 0x23408b86a90602) (w 0xc0c13686e50f66 0xc9e2c887510b8e 0x153c1e78c890805 0x1c7c06e803708fa)) (q (w 0xd4c2ea435b808a 0x10043d3846708d6 0x175c1ad8327080a 0xc0418182c904da) (w 0x171c01180dd071e 0x1aa43ba8751028e 0x1c7c3d986e5022e 0x23402285b70b22))) (q (q (w 0x67c10081708593 0x28fc2018411090e 0x17ac11684150146 0x17842ee85f50c62) (w 0x37427f8a41032e 0xc0c17f81c70046 0x1ecc16487d104e2 0x16443a8871f0dca)) (q (w 0x14bc02285c70b6e 0x4c14a8147006e 0x23408d81190732 0x67e37c87d0832f) (w 0x121c25584330309 0x180c1eb80a304ba 0xca443186290c2e 0x119c22583e30c12)))))))) (q (q (q (q (q (q (q (w 0x68c3d380a386ae 0x15342a885770af6 0x67c1ff8401079e 0xdc29785c70fa2) (w 0xe643228013028e 0x1aa406e811b0232 0x71e3d9808d022e 0x8b601b8aed0119)) (q (w 0xf3c51f84051ad5 0x71c164c037045a 0xb240cb41c7832e 0x1f0c206879e832f) (w 0x16443508197022a 0x23408b8147038e 0x65e1f98716822b 0x369c3a882711205))) (q (q (w 0x65c04681470b8e 0x65c08a87d1008a 0x256c1cc41c7808a 0x2632164c08d11ca) (w 0xf3c51f84050abe 0xad40e38037045a 0x2340228197022a 0x7fe0ff82f4838f)) (q (w 0x2340a380c70569 0x31e0228197022a 0x9ac1388d1f0f85 0x77c0c082ff0f6a) (w 0xaec0d2878100d6 0x17142e382b50572 0x65c08a808d028e 0x71c2c88767008a)))) (q (q (q (w 0x31c10082a303e2 0x308c5e48990818f 0x16440638748845b 0x4540468da7038e) (w 0xd52063c045032e 0x9c43e183b10962 0x83c15182ff04d6 0xdc2e3883303e2)) (q (w 0x1a82151c08d0ece 0x2d8c16a87c31c32 0xbd62c880370b8e 0xad415d82a30e91) (w 0x1140cb808d022a 0xa8e0e38591028e 0x15341ee8d070591 0xad415d814704a2))) (q (q (w 0x65c08a82b90362 0x31c09b808d008a 0xa8c32e87490b8e 0x31e01b81c70b22) (w 0x1d24063847d05e9 0xad40e38591028e 0x2340228197022a 0x23408a82b5059e)) (q (w 0x1140118045032e 0x45668e87a6818f 0x6c63e185910fa1 0x1cb2063c0c7070d) (w 0xffa0e3c7ab0b32 0x166439142a3881a 0xd9401b42b98eca 0x9d449a42c9818e))))) (q (q (q (q (w 0xe4c01b827d0a9a 0xbd61e7840f008a 0xdc149857f0591 0xbd451f4327818e) (w 0x15bc19d80450726 0xbd4146861c85eb 0xbec01b43559036 0x9f4206835485f7)) (q (w 0xbee40d80c705f6 0x156c164832700fd 0x33da193c0c7006e 0xbba17dc0c705f6) (w 0xc4442f8563042a 0x31c01b82fb05a6 0xbee1b7885885df 0xd5606383d3006d))) (q (q (w 0x9f405a85511af5 0x9ac1aa881b006e 0xd5c2ad8d7a86af 0x9f21abc0c7006e) (w 0x206c1ab83271882 0xc9e1aa81470886 0x15ec0d183cd0145 0x11ac22380690c2a)) (q (w 0x15dc51f840108ce 0x5ac0b3843702ba 0x71c01b852f0b8e 0x1a620680dd0572) (w 0xb2413e840d05e9 0x1a2051c355064e 0x28fc1e7854d0aa2 0xdc20680a30c3a)))) (q (q (q (w 0x1141c982ef028e 0xc9c164827d0676 0x1a61aa881b06aa 0x3741e782a31035) (w 0x28e02283930676 0x15442bd80690239 0xdc13880a30a9a 0x1141c98069020a)) (q (w 0x12d41258bba80d3 0x28fc20288691102 0x34b42a6847d079e 0x1a413e88790ab6) (w 0x11401b83930676 0x10d415a4069818e 0x31c16b80c70b82 0x31c01b856300d2))) (q (q (w 0x31c2b1854c80d3 0x1aba034c03700d2 0x10cc38840a3923e 0x121c0c240c78e32) (w 0x51e219836c823b 0x11602280690045 0x3294133802901c9 0x128c3f2817b093e)) (q (w 0x1af4035851503ba 0x31dc2df81f109ae 0x129c00d828105ba 0x6a45d287a105da) (w 0xe444584810e56 0x169c030406980e6 0x1cac03487a70b26 0x1cc01c888b0902)))))) (q (q (q (q (q (w 0x2c1a030c0a105da 0x23cc365406985ba 0x195c3e98b8a81cb 0xb7457b89ae82bb) (w 0x141403082890ad2 0x222c24087a105da 0x21c2039c0730072 0x2960308289014a)) (q (w 0x1af42e6821d0d35 0x10fc18282230e56 0x1a3424087a700c2 0x8ac2e641a380e6) (w 0x24a40b4872b0d36 0x7dc0fe852f0626 0x13468a858103e2 0x634423809d0d7a))) (q (q (w 0x1e9c05281a302f6 0x1a3424087a10f36 0x18414482ed04aa 0x1caa026c03900e6) (w 0x68a04ec7a70b26 0x5ec0ae40398072 0x6a43d082ed0a0a 0x62434684810e56)) (q (w 0x57603980a50072 0x1cac0d485050399 0x2940c4868d0902 0xbb401c817b00e6) (w 0x88c00282648347 0xc4c35e816b0b9a 0x1cac3d381a303e2 0x1340ae83e50d36)))) (q (q (q (w 0x1a3424080610512 0x1cc05280390312 0x7c468881cc809b 0x1204282804d1252) (w 0xe40bd81890d1a 0x2841768073014a 0x13655e8d1e8073 0x19ea030c82d0e55)) (q (w 0x1282039c1ad0e76 0x2c03840a18312 0x44c36240a5800e 0x57603581da8227) (w 0x1f22051c0a30d91 0x68e38c874b04e2 0x71e2e1893f0619 0x1e940e6c4330f91))) (q (q (w 0xe40e541f78f0e 0xe45df41fd95ca 0x25c39f421d95ca 0xe9c4c78ca2812f) (w 0xa060d281da8457 0x1ce2144c85d15cd 0xa8e44c8691059a 0xba215cc56316b1)) (q (w 0x14043dd42c98582 0xe440a042cd8f0e 0xaac51142e981ee 0x42155c5690b0a) (w 0xbb614184511006 0x1b020fdc1fb0f05 0x1c6a177c71501ba 0x24aa17ac7050b2e))))) (q (q (q (q (w 0xc9e273830588ae 0x18321aac0370206 0xd5456b83579596 0x1dbc202839b0fda) (w 0x25bc271830486ab 0xc1601b81030ede 0xc1618283550f8d 0x25bc56b83570e65)) (q (w 0x1c942028103006e 0x1fb418285970d62 0x49c0818037064e 0x1c942cb876e860b) (w 0x183467287ea864f 0x11943f686110556 0xc1408181270736 0x14ec1ff4127864e))) (q (q (w 0x1c842cb874c860b 0x18745818408864f 0x25bc21181051036 0x110c0938cd71102) (w 0xd5625b83310656 0x2c2a1abc94b0e3d 0x49a1adc3ef0fb6 0x231c1fe43658abe)) (q (w 0x60c01c802286df 0x156c31288588307 0x3ec51884b88707 0xe3e121882e870f) (w 0x19ba1e6c4230c21 0xf221e9c6870b26 0x171423684750916 0xee439f43e3811a)))) (q (q (q (w 0x238439343e58e96 0x1ddc2c9872487df 0x100e4bd83d287e7 0x102609384b70a85) (w 0x11a2208cd6b024d 0xee4208872102a2 0xd2c04e84090e66 0x25ea204c44307de)) (q (w 0x102421183d30296 0x2741a581830886 0x1a440a28df28813 0x2743928409148a) (w 0xd942c444118696 0x100c0c143658822 0x51422183650522 0x1c942048a450d22))) (q (q (w 0x6da1b2c34b013a 0xe0c395835512f2 0x1954221847506d2 0x17dc09383650ab6) (w 0xf3433743558306 0xe0c39586b1133e 0x49c1b2818306aa 0xd961c7886886ab)) (q (w 0xd9456b838f00fd 0x10b422b855b0c4a 0x267c1e94365824e 0x231c04e834b06d3) (w 0x60c216808d1312 0x119a1c1c365024e 0xe0c56b8459070a 0x164c1f98443080a))))))) (q (q (q (q (q (q (w 0xe0e1b2809d06aa 0xa441e980b9050d 0x164c22183830b12 0xd9404e834b06aa) (w 0xf8a143c1270abe 0x49c00f8475118e 0x11d41b74355811a 0xd544ef8a21079e)) (q (w 0x157c04685870946 0x10140c18291024e 0x157c510801e86ab 0xf241bd834a803f) (w 0x10142138b5306cb 0x2341aa83ef07a6 0x30ac1b2436f824e 0x49c04683ef06de))) (q (q (w 0xd56202835507a6 0xd9632585930cc9 0x60a1aac3550305 0xda604e834b06d2) (w 0x231c1b7c475003d 0x49c046818306d2 0xd560938355052e 0x1141b584e3070d)) (q (w 0x25c451188ad01f6 0xa1c09383551a86 0x9a60da8268824f 0x119c23583b51a81) (w 0xfc0e08172850f 0x172a01fccff1b2a 0xf3c5334173806e 0xda613a8a4086ab)))) (q (q (q (w 0xe0e52082230089 0xe1e34b82bf0e7d 0x271a1c7ca6f0e95 0x26521e6c05f00d6) (w 0x253c46843e38826 0x49c2e544038aea 0x5e60bc89d88813 0x2bfa208c28b1495)) (q (w 0xe8c3f74413849a 0x149426844158802 0x135221ac5290a56 0x10fe0d983250642) (w 0xa3c5f8444b92da 0xdc11b804488af 0x34e42d28dd488b3 0x308c1ca899088cb))) (q (q (w 0x12064e887ca872b 0x1a6c3a181590e55 0x8fc05588568917 0x2ce23a80b28957) (w 0x172a256c3bb13f5 0xb3c24944b99226 0x13062cf84588927 0x1e72292c40d07f9)) (q (w 0x14a63c787bb1042 0x13542ff811910c1 0x15de19c88aa8a87 0x31c22bfc18b1929) (w 0x57c3ce458181c2 0x1666167899a82bf 0x1c4433d84db0f49 0x221431a805c8b3f))))) (q (q (q (q (w 0x169627989dc80bb 0x1f1a2d7c2751245 0xb4c57245b794de 0x105c38d45bb83fa) (w 0x172c2e3cae50072 0x178606e87948bbb 0x17ae06785c704b1 0x172a2fac5a70f09)) (q (w 0x1ee464f87c709f2 0x1bfc2e3825d0302 0x1c6a2fbc0390e36 0x76a2f5c0390bd6) (w 0x171423081a5149a 0x1f3418681f10bee 0x1bfc06785eb04ea 0x91436382230e36))) (q (q (w 0x296401c82430492 0x22419c89568bd7 0x1a0c4cf8d150106 0x1e143d1816d03e2) (w 0xc3400d879501ce 0x91436386ff17fa 0x45c15880390486 0x1e52073c5eb062a)) (q (w 0x6c3e38785092e 0x1b1c2e8813e8563 0x6c07382b1027f 0xc5661f87948563) (w 0x222443685831315 0x119c221844d0f9e 0x4fc15887a3062a 0x174435280e70036)))) (q (q (q (w 0x12642e040e781ce 0xeb455583e6827f 0x1074219846b0f8e 0xdc08181270f9a) (w 0x14142e3814b0b96 0x1bfc07386c714b2 0x5a409f40e78f46 0x1e1209fc45b05be)) (q (w 0x58450940e781ce 0x5a6073874d04f6 0xaec2d08c2d0f9d 0xdc2bd8af50aa2) (w 0x1f1c3c285050bba 0x171c13d841d02d2 0x39c3a686830dfe 0x39c4f6874c82d3))) (q (q (w 0x1b1a158c683062a 0x1d3216fc6ff0bea 0xc5637f80e718aa 0x310c0bd8d150d8d) (w 0x1bfc100831504d6 0x49c073874d02c2 0x2644c842018f0a 0x11ac24f83ad02f6)) (q (w 0x281c3dc83390962 0x1e54363840f06f6 0x1bfc3c282010f8e 0x266073874d02c2) (w 0x1f3c0f88d850f71 0x37242328a370302 0x1e143ca80d30a1e 0x1ebc3b686e10d8e)))))) (q (q (q (q (q (w 0x9bc01b81610dfe 0x1d3434180990e36 0x1f3415882df01ce 0x26438d808502d2) (w 0x1bfc0b487cd05be 0x39c3a6868302c2 0x7c414040858f46 0x21204cc0d9122a)) (q (w 0x16ac28c40858036 0x586408873481cf 0x1d320b4cb6f165d 0x843fe42018602) (w 0x7841c54281804e 0x78627283951466 0x32d2158c2911b11 0x80216fc1b317b2))) (q (q (w 0x1e52100c1f1042a 0x1b1c341875f081e 0x19843c2831102ce 0x16da18ac0851456) (w 0xb1c3528315042a 0x2a3c3a68d9d0576 0x164c04285c70f0a 0x171c10043158f46)) (q (w 0x13746a34201810a 0xb9c38d438b8576 0x19ac1248331136e 0x14046168ae90f72) (w 0x171c29187851a8e 0x21410a874d03e2 0x24c42b6845c85cf 0x14042718c2d0f72)))) (q (q (q (w 0xb9c3b787851a8e 0xe2c10a874d113a 0xa540428cd50576 0xb9e4ee83150f9e) (w 0xe2e0678d330a1d 0x1dbc4a88859155d 0x8ec557441d806e 0x10740f882150e9a)) (q (w 0x1f3c04282e7006e 0xdc2ee423b862a 0xc5627b89dc85cf 0x2140bf85e10e35) (w 0x11962b583f888bb 0x172c09388091431 0x8ec3e387a30b8e 0x6cc0b9423b8e6a))) (q (q (w 0x2142e381a50476 0x1dbc100846e892f 0x1f3224cc2bb010a 0x10cc202840d0836) (w 0x327c2a2441b810a 0x85c08b8431115a 0x32dc15b82b3103a 0x1dbc20d87c70932)) (q (w 0x1f1a20dc785010a 0x282c2c583cd0a42 0x26e41b884050756 0xd0426a862d0f9a) (w 0x106c3dc84791c16 0x117438d878517b2 0x171c17385dd02fe 0x1e5424b87a3010a))))) (q (q (q (q (w 0x103420487cc85cf 0x10721e6c5c70866 0x172c08182990402 0x1f1a100c7350b8e) (w 0x1e543c28201079a 0x8063d182e70476 0x1a0c3a68bb513d5 0x4f40a58151029e)) (q (w 0x2604099423b810a 0x213c040807d080a 0x8ec1008107019a 0x18bc06081650f46) (w 0x1f6042806f00da 0x88c14f8b2f0e69 0xdc0bf871b04ba 0x7a40bd807d0b96))) (q (q (w 0x41c04285c703d6 0x1f63d1823b0402 0x1cd4093829b05e1 0x303c01b871b0366) (w 0x171c3b781e70b96 0x1e8c11d8201010a 0xa6c2cd87cc8103 0x130438d8735024e)) (q (w 0x2042e5808502fe 0x5944f5874d00fa 0x171c3d1823b0402 0x1f3c08182c880fb) (w 0x4d439a844308b6 0xa4406288df0f9a 0x1d3403e81070496 0x8ec100816513d6)))) (q (q (q (w 0xda03ec6610f46 0x1c6c06e85cb1166 0x1cd4103879505da 0x198403e86a50212) (w 0x41c04285c70ede 0x1f63d1823b0402 0x2061b984070bdd 0x11a4235804106fe)) (q (w 0xf9c6e48063074e 0x117425f87950f0a 0x1f403a85dd006e 0x8ec10087af0eda) (w 0xe2404040418f46 0xe9c234846b0076 0xee1dd806300f2 0x171c18080e708d1))) (q (q (w 0x2ed410b87c70772 0x1e146e4803b0cc2 0xdc22e84bf0f2a 0x80404287af0eda) (w 0xee0f887a30476 0x1062e380410b96 0x58201dc03b0bb9 0x41c04280370536)) (q (w 0x8ec10085dd0576 0x91465b40798f46 0x177401b8103165e 0x80408380850ede) (w 0xee01d87a30476 0xb5c17083cb0e69 0xf9c09f874c80fb 0x42423586a5008e))))))))) (q (q (q (q (q (q (q (q (w 0x1e5461f88110e6a 0x21401b817f0e36 0x1e8c11d8201020e 0xec03e85dd0d06) (w 0x1e8c11d820100f2 0xa0c5b9403b8082 0x34406e86830e36 0x1e12020c085019a)) (q (w 0x11e01d87b90a02 0x1f3403cc2911211 0x1f62028c3f081a 0x20620083a308d5) (w 0x1f1c023804100fa 0x8ec01d878509ee 0xee36387a30f2a 0x26da020c2cf0441))) (q (q (w 0x6cc117804797b2 0x216141800480fb 0xe442289b710ae 0x1c410b838e81cf) (w 0x9342a683270e7e 0x7a4073800b015e 0x1f40c485e71122 0x39e42b89b70072)) (q (w 0x110c3a181491881 0xa14266874f0882 0x6243a089b717a2 0x211406f80ab015e) (w 0xe442b80e7036a 0xa144a1874e81cf 0x127c33887410946 0x9ac073802901c2)))) (q (q (q (w 0x62401c8857136e 0x30b453a875081cf 0x127c1c784a30072 0x211412280290e7e) (w 0x6242f38249156e 0x1f4193803b01ce 0x8c407340298072 0x2adc00280288267)) (q (w 0xa607681890266 0x28e43a583150e7d 0x1c840c480290e9e 0xa601c807d064e) (w 0x1d04014840f0e85 0x4cc37540298072 0x11b429f41338072 0x30b45e8874f0ea2))) (q (q (w 0x4412282691472 0x62439e81330492 0xc9c01d80e70446 0x1f401486710b02) (w 0x39a014c0390dd6 0xe437580290466 0xdc2f384b88053 0x1c2073c0390052)) (q (w 0x2772099c021010a 0x4cc4738721020a 0x62407380291226 0x26da099c0390dd6) (w 0x1bac09981618466 0x7b2099c03901ce 0x1bac0c481330442 0x2140b0417f8072))))) (q (q (q (q (w 0x1bac073823310ae 0xd543a040858072 0x2145ab8d2f0d66 0x934141874f0ce2) (w 0x4cc0bf816101d6 0x39c01486eb0312 0x1142e540858072 0x1d2c279823301d7)) (q (w 0x1d2437585e7042e 0x21407380390052 0x1ab446f81bc8267 0x39c42280290956) (w 0x256c0c481e9161e 0xe437580850266 0x39e10a8bca810b 0x4ce23a8ab116b9))) (q (q (w 0x198a0bac1750cf5 0x25d4324417f9b62 0x2fcc218881083cf 0x80610a82d31276) (w 0x78c22a85df1771 0x110c09e80390b96 0x105c0f38bb88477 0x1fea0f3c5cb08aa)) (q (w 0x17a411d81e7038e 0xc2c09e82130072 0x924022856917ea 0x207410a887505a6) (w 0x10c420941c78402 0xb4c0e3830d11be 0x198c0a787a4838f 0x90c03f41e78d92)))) (q (q (q (w 0x29c06542018ad2 0xa3c12940a787ee 0xad46cf8129014e 0x2b7416985690402) (w 0x77c0d282ae814f 0x24ea065c1810a06 0xc3c12688df0862 0x238c33b412985a6)) (q (w 0x167a0c0c70d0f0e 0x10cc0fd4201971e 0x30d406984010302 0x4dc1008129027a) (w 0xe401180a7038e 0x2f9421986fc8303 0x71c01c818103c6 0x4a409e80a7186a))) (q (q (w 0x60601c80d28253 0xd740f1c4db0f0d 0x29c09480e3026e 0x8060e380390046) (w 0x9d40eb8b350be5 0x273c16986c10f76 0x29c61a81290402 0x6040e380390046)) (q (w 0x32c035867683af 0xb4c0eb867d0cd2 0x71c09480e3026e 0xdec38640cb8302) (w 0x29c0118c350d5e 0xe406587150cda 0x4a60e2885e8197 0x87a0c0c0390e19)))))) (q (q (q (q (q (w 0x2b220e2c30f06c2 0x26cc38841d78742 0x4f43578a0703ae 0x19b405380231586) (w 0xe437380650a0a 0x19240e28181038e 0x1960e382d30072 0x2f640d2815d0d5d)) (q (w 0xb4c187831103e2 0xe437381810a0a 0xd84186415d838e 0x10cc38c81c58432) (w 0x1940ae813d0e22 0xe40118ac30302 0x19605381c705a6 0x132412d817b1929))) (q (q (w 0x5761358bd90cd6 0x19da0c0c4cb0405 0xd8c035817b03c6 0x75e0d284c903b6) (w 0x75c15b84311bfd 0x57461081f1094e 0x275c09b82d30252 0x32c03280d3097a)) (q (w 0xe401181c7014e 0xbea0d3c2d3034e 0x296c3fb84010672 0x2ad20ebc0390046) (w 0x71c01c880f0992 0xb42ff849c83c7 0xffc29d825d02f6 0x46420085cb0672)))) (q (q (q (w 0x75c25381e30236 0x30d403280390046 0x4a401d81370852 0xb4c0e380a707ea) (w 0x924566402d8196 0xb4c0c08a5b0b7e 0x2dac0d3802c8303 0x3084044808f0106)) (q (w 0xb4c09489d702ba 0x29c065806501a6 0x1af2016c039038e 0x4f461a802d054e) (w 0x71c16981c5014e 0x1544452402d8c3e 0x119c5f140838af6 0xce40bd849d0946))) (q (q (w 0x22603989b90a1e 0x1af434481570105 0x34c04486690d92 0x19406580231bf6) (w 0x13c0dd84c904d6 0x110c3358bd911be 0xe461a824d1276 0xb4c016830f014e)) (q (w 0xb60e3801b038e 0xea027cbc10075 0x89c2f940658a9e 0x22637487628107) (w 0xea047c4b5168d 0xfb401d40a78a96 0x128c5d087c88197 0x30b439485ca8253))))) (q (q (q (q (w 0x574094849e82bb 0x1dcc65b81f10f0e 0x2f4c38e82f30cc6 0x10143af87a48253) (w 0x1d3c28f86850202 0x4a427b87c90a12 0x1c741248bd9048e 0x88c0d98787045e)) (q (w 0x4a633186c90502 0xab440e823702b9 0x604110415d943a 0x8dc23c8bff1632) (w 0x32dc38e82f302ba 0x1b243b98a1d055a 0x64094822f059a 0x18ec0f2806f004a))) (q (q (w 0x1dcc15680b1196e 0x1d3a094ca1d0092 0x104536414d829a 0xacc50e8773014a) (w 0x18ea020c1b30252 0x124020806f0232 0x85c5e14041943a 0x10450e81b30ee6)) (q (w 0x7c410a814c82bb 0x57433180a514da 0xacc15d87730082 0x287436481b30252) (w 0x6cc09482b30b76 0x2b9401c871c8083 0x208c01b40a5882e 0x4a60058007008a)))) (q (q (q (w 0x4a405289ab0b95 0x18ea094c7730082 0x290a0a6c06f00da 0x2943e1802d0362) (w 0x5ca0aec0410f0e 0x60602089ab014a 0x26cc234854705f9 0x9743dd817b0416)) (q (w 0x8f438e80dd095a 0x17c52180450446 0xeec3cb89ab0f86 0x3f20d3c7870f4a) (w 0x30d40108019048e 0x11ac31d816f080a 0x69c0228049022e 0x1f0c3d283bb1486))) (q (q (w 0x79c33187870d92 0x4a40a6815d0302 0x412010c0a50082 0x1064898aeb08b2) (w 0x1d04206801f0e9d 0x2abc349401f88ea 0x13dc233874b0886 0x7c2b940498e7e)) (q (w 0x19c200fc7430092 0x1d0406680d1025a 0x1acc3a088b70802 0xa645080410052) (w 0x10142068aef0e9d 0xa63a187410052 0x103c3a782970ce1 0x1d0c024c405081a))))))) (q (q (q (q (q (q (w 0x159419b40a58e82 0xf941e789491312 0x11ac1ff864d116e 0x1cfc39e875f0802) (w 0xeb404c40fd8e82 0x119c23584750d26 0x19c43a5837b0e8e 0x4dc00d8bb30866)) (q (w 0x374052873f01fa 0x10400f80290e0e 0x1acc49c8ae50e86 0x2a7c3a3401f8e82) (w 0x19c43a5837b09ca 0x1d04359801b0866 0xa82014c73f0e86 0x11ac32683e5042e))) (q (q (w 0xdd439f80290ebe 0x1acc0208743003e 0x1d043a180491272 0x19fc2c88686803f) (w 0x10622c81268053 0x361a024c1750ce1 0xa442af804b05aa 0x84c0a0404b846e)) (q (w 0x4f40258a2d174e 0x6b458280f68097 0x522025c04b0292 0xb4442f40998036) (w 0x12c00d8099035a 0x23fc0d6404b846e 0x52400d8099827a 0x2640a440a58036)))) (q (q (q (w 0xe461b86b281fb 0x1b2c358816111b6 0x3f414580a50096 0x544042848c820b) (w 0x41605281cf020a 0x28b2094c2e902c5 0x13cc5fd414d8426 0x54447a87510e96)) (q (w 0x1ac42d286c482bb 0x161c251815d0d86 0x7c410b82910abe 0x4a40a6804b0082) (w 0x57609e80a501fa 0x7f402088d70b95 0x8b446d8c3682df 0x1acc36586b102de))) (q (q (w 0x3f4094814d0096 0x12e0ae813d014a 0x157c2a48dcb11a5 0x1d2a0b7c22d08fa) (w 0x1d4406e816f09ea 0x12c0a888f50e0e 0x4141ef81fd02ba 0x29407e8129029a)) (q (w 0x366c34b404b827a 0x1ae43c4870d0e4e 0x3f627b851a814b 0xfe0ce8227007d) (w 0x416068840f0829 0x41433e876305d9 0x4dc28088af0da2 0x14a20aec5c90a0a))))) (q (q (q (q (w 0x33420a840510d6 0xa0c4288479025a 0xeec45781050cfa 0x1ed40da87dd0cb6) (w 0x141409b86ab09fa 0x1b44280815d0b92 0x1b603689be82bb 0xea0b7c9370af5)) (q (w 0x8dc01d41818466 0x69e11c803a833b 0xea0e2c55f0075 0x152401d41d78ac6) (w 0x7962a6803a83c7 0xea0f3c4750075 0x14bc23d42019046 0x82e2ad803a8407))) (q (q (w 0xea10fc3d90075 0x8f401d422d87ba 0x8de11f803a8467 0x11e211cc52f1259) (w 0x277c01d423b8a5e 0x8fe3f3803a847b 0xea129c4530075 0x2bbc01d4299953e)) (q (w 0xa7e5af803a8537 0xea120c2410075 0x2a8c01d42a79972 0xabe696803a855b) (w 0xea15bcd2f0075 0x285c01d42c995da 0xb9e4be803a85a7 0xea174c8690075)))) (q (q (q (w 0x2a9401d42f19822 0xbee510803a85e7 0xea17ecb330075 0x14bc25d430b8b5a) (w 0x146028803a8623 0xea18ac3590075 0x262401d401d803a 0x40e2978102864f)) (q (w 0xea1aac52f0fd9 0x14bc1cd4359959e 0xd8e297880886bb 0xea1c4c9590075) (w 0x25a401d438f90fa 0xe8622f803a8737 0xea1e5c6250075 0x2c9c01d43cd9ad6))) (q (q (w 0xf765eb803a87b3 0xea1f3c9c90075 0x2bf401d439d873a 0xfd657c803a87db) (w 0xea1fbc6550075 0xfc401d433f867e 0x19e033803a87e3 0x168a01bc52f006d)) (q (w 0x25401d441b8a5e 0x1a6034803a812b 0xea15cc2b90075 0x14bc17a419b8336) (w 0x1076249803a85eb 0xea059c0b30075 0x58401d4429945e 0x5ce297817282c3)))))) (q (q (q (q (q (w 0xea099c1330075 0xa5c01d44539612 0x4b6096803a852f 0xea00fc01f0075) (w 0x2b8401d404b8096 0x1176504803a88ab 0x5ba01dc36f0075 0x93461d416f8a5e)) (q (w 0x117e405873286df 0x13223ac1651169 0x1f8a026ccd7042a 0x1cc223cc8750962) (w 0x3f223dc72709fa 0x13a463240fd8772 0x1c9a246c5c30b82 0x124e399872b0866))) (q (q (w 0x1b0a24bc4330e19 0x2b9224cc6a1028a 0x6a438284ab805a 0x12ac0e541fd83fa) (w 0xa3c0a9816c8397 0x25bc09744ab88ae 0x12e62268c84825f 0x7f401586fb02e5)) (q (w 0x12ee586896e82e7 0x16d438689d30e29 0x5cc25d80370406 0x110c0fe870b0e32) (w 0x125c202846b075a 0x5143574173880a 0x5ce3478173092f 0x1a3c202849708cd)))) (q (q (q (w 0x1c7a0b9c71102e6 0xac0fe81731136 0x7f601585ca82e7 0x1c7a0e5c1cb0439) (w 0x2fb44cf421d805a 0x1abc0a28710892f 0x52c38844bb8d1e 0x172a260c66d0d5e)) (q (w 0xe4425d44cb86ae 0x12ec4c387068977 0x13a60f383f68977 0x2c6225dc4bb0981) (w 0xb441c444c183ce 0x140e2a8857889eb 0x26aa287ca971521 0x137228dc5cb0afa))) (q (q (w 0x137c2d94523842a 0x14be16e8c2c89bf 0x1d7229fc3ad1651 0x151e004800d114e) (w 0x1af22a4c45b00e5 0x152422d81ad835a 0x152e16e8d2a8a93 0x184c1b9837f0bbd)) (q (w 0x1f5c1d48015007a 0x12fc25d87090d9a 0x1c7a00ac3b909ee 0xf842228337141e) (w 0x11ac1c083ad0c02 0x1c243898c411386 0x2ac4011870b0976 0x143c19b403d83ce))))) (q (q (q (q (w 0x79c55884e304a6 0x1c7442d803c86e7 0xf63858133071e 0x132a1bfc1a913a5) (w 0x1c5428081a98352 0x35c00a8719007a 0x20d21d4c7050046 0x138c169820b0c36)) (q (w 0x1c1c1f486e687c3 0x19240f88219042e 0x11ac1d683bb01b2 0xea41f0885b06fe) (w 0x5438c803d0e2a 0x35c382870b0976 0x1c1200ac7110046 0x12ec063403d8352))) (q (q (w 0x35e00a802307f6 0x87c0658249064d 0x35c55884b3066e 0xd0438a81e7047e) (w 0x8c38580150672 0x32e0e581fc802b 0xdc2c7812f0e3d 0x1c2c25d84050196)) (q (w 0x34fc50f40d78e22 0xbd401b858f0e3e 0x35c19a833102e6 0x4be10b839481af) (w 0x1c32065c0d70195 0x91c09a40d79576 0x5bc3c34173856a 0x31e40ad846882df)))) (q (q (q (w 0x1c320adc7a70cca 0x216c063c4bb018e 0xcac25e80888353 0x7f621986808113) (w 0x31e443f84770f95 0xb7c101423f875a 0x251c20689aa8663 0x2af41ca833686ff)) (q (w 0x130c2494395884a 0x31ec59443a98e56 0x30e43bd43e18cce 0xfee450808487d3) (w 0x17a2212c58d0cad 0xe5223bc3ad1322 0xcce46189910666 0xea2259c4330f25))) (q (q (w 0x10fc65b406180c2 0x2b7c2da8a568753 0x12d625a89528987 0x132e151894d0ea1) (w 0x72e57280390395 0x1c82287c1510e95 0x172a151c4cb0546 0x52c33744cb822a)) (q (w 0x105c265454d8d62 0x13cc2a7c0390e22 0x3aa2adc79f0f42 0x13cc38884170486) (w 0x3ae01c879f0f42 0x13cc0758cf70995 0x1c4420b879f0f42 0x153a075c6f70072)))))))) (q (q (q (q (q (q (w 0x132e3cf879d09f6 0x13ec2658c21072d 0x1c4420b879f0f3a 0x29a1cbc039042a) (w 0x7a424a85cd044e 0x132c0d284ea8997 0xb6c128869b0212 0x2f2c167872b048a)) (q (w 0x1af4388879f0f4e 0x21dc15d8039042a 0xe5e43b82dd072e 0x1af44cd838b0cf5) (w 0xe5c183826b042a 0x71c01c871101d6 0x1e7c521877a81d7 0x1c4420b80eb022a))) (q (q (w 0x71c2ad80eb8072 0x1c4420b85ca822b 0x1e7c3d084f30072 0x3ae07581151036) (w 0x4d208ac55103c9 0x71e088822d07ea 0x12aa0b6c16d08ad 0x2042183c2cf1456)) (q (w 0x1b2c25486c3022e 0xb40f886c50fe6 0x5b4147830d10ee 0x5b618382cf0d7a) (w 0x1b140168cbf0d95 0xb3c1878877027a 0xa4c1c886890d72 0x5b635e86b102da)))) (q (q (q (w 0x2c6420e820d0565 0x1b2c25486c3101a 0x1ac416786c5039e 0x83409483c6841b) (w 0x1b143f988650c86 0x1ac40f882150426 0x331a0b6c16d0d7a 0x290c3a9420d850a)) (q (w 0xd7e1af8756860f 0x4d652281110269 0xd7e18d831706bd 0x1321c5c4ed0dd9) (w 0xaec26e4397851e 0x9c41818b8103e2 0x105e16783a8878f 0x14921afc35f0d69))) (q (q (w 0x140a20ec31b062e 0xc5c3eb44578946 0xb9c26044a98632 0x12a43a942e783ce) (w 0xe2a254c7690eb6 0x12ae3a98319062e 0xec2028a0d0ec1 0xd7c384831b0536)) (q (w 0xc1a265c7530eae 0x1043b284a901c6 0x10743ab40e38996 0x38c3b843078eb6) (w 0xc742a040e3860e 0x1da2183c0e30636 0x2dcc48486ed09f2 0x103c3b886730516))))) (q (q (q (q (w 0xff420e80cd080a 0xc6c18b87570c8a 0x349218dc35f0e12 0x14043a943fd857e) (w 0x6cc4de441d8ec2 0x1c242cb80370e46 0xc1a071c0e306be 0x191406680e30922)) (q (w 0xd7c384831d062e 0x1ad4255841d0ec2 0x1c2401c8aea81c7 0xc6c3ad430786be) (w 0x2d6c327431b81c6 0xc1a18ec05f0ed2 0xeec18e43078636 0xc5c1d283ab0fae))) (q (q (w 0x17143ad81890632 0x1c2418380e30ea6 0x1ad43a9838b06be 0x42071c319062e) (w 0x214421f886f0232 0x123c0c14187830e 0x61c093888d1002 0x121411d85c502f6)) (q (w 0xd8c50d835c860f 0x165c01c872106aa 0x21ba18bc88d024e 0x26f218cc851199a) (w 0xc660d983190502 0x35bc1dc8b970f15 0xdc402f81f10632 0x2ffc3fe81e909ae)))) (q (q (q (w 0xc1c18b81b30c5a 0xc1e242823b0b8a 0xc5e3d3802d0e85 0xc666ca83010e41) (w 0x79c027824900a1 0x140427e87150e2e 0xe22028c0390e1a 0x107c29542d585aa)) (q (w 0x5f60be87328637 0x99c180825f1369 0x7c4181826b04c6 0x73c04281b303d2) (w 0x5f212fc1891146 0x18e42cb8037060e 0xcdc42c8a7284cf 0x228c27180f90ac2))) (q (q (w 0x304a07cc0370312 0xc040bd82bb0ac2 0xb5c26e41dd83ba 0x14ac1f183108607) (w 0x1e9c59483ad1322 0x163c18187990836 0xc0e0e7801b006e 0xda183c14b0f4d)) (q (w 0x62c11d431d943a 0x10fc3fe801117fe 0xe2602085ca86bf 0x10221c5c00f0a8d) (w 0xc1c36543a58d56 0xf7422b80a6860f 0x88c0bd804503ce 0x274a053c25904b6)))))) (q (q (q (q (q (w 0x72c1c4425b8396 0xeae0e585ca8713 0xeaa1eec4550b95 0x101414b4409824e) (w 0x11561248064883b 0x162a0afc15f0f1d 0x2b9c0f8826b0666 0x1e841cb84b10916)) (q (w 0x49c2e58a6f0da2 0x72c3bd86570036 0x100c0f3831488af 0x1c4414480dd10ee) (w 0x1cac08481830d5a 0x13dc3d086bd0d36 0x72c4a386d10ef6 0x9ac1468ae68513))) (q (q (w 0x854245448f8396 0x1e84247828903e2 0xa263bd801b09ee 0x146418481d715ed) (w 0xa343d085e919ee 0x6c0f8848b042a 0xa242e58355013a 0x72c0a084570cae)) (q (w 0x138c1b988ba851b 0xab40d380108613 0x14a40f3857f10a2 0xc243d085e9077a) (w 0x27440d8355051a 0x115c03182890b96 0x1dec3ae86bd0cae 0x72c00d81410306)))) (q (q (q (w 0x8b422a81e28513 0x15fc04488510022 0x1eea044c48503ce 0x5fa146cd311042) (w 0x1e1a156c28d1042 0x60c15683099042 0x1b22156c5e90282 0x5040c182ad1042)) (q (w 0xa2400d80890bd2 0x1fec1b18a6e855b 0x72c0a085e908d6 0x1e1c5a18782877b) (w 0x5040c183bd0ca6 0x17a441043bd8512 0x11560c181410512 0x11543e4827d14dd))) (q (q (w 0x17a41de82ad0612 0x72c14481410306 0xc26557837e855b 0x9f440084e30531) (w 0xc241d383ab06e2 0x1d7c22181b9051a 0x198c0bf83bb130a 0xa240a081830d92)) (q (w 0xafc2b3417f855a 0x11aa042c085019a 0x5fc144840d0282 0x214324428d8306) (w 0xe8c32d89b90802 0x10da042c1cf0a02 0x172c302836506e6 0x4b214cc1cb0ca2))))) (q (q (q (w 0x192406685cb0c0a 0x196c1a089b90802 0x192c32180850532 0x10341468c7b0776) (w 0x6c0a0818302fe 0x5fe0e582ad0512 0xe1c02b888d0259 0x37438680390e7e)) (q (w 0x1c9c35c8183019a 0x6dc2e540579756 0xa360e58aaf0fc6 0x17042cb853704e5) (w 0x2a2c000855107ae 0x183c1468485030a 0xca42f186290c2e 0x310422184470c12))) (q (q (w 0x15c20083ff0a8a 0x141c0a083c1078a 0x1a5c393877d055a 0x1e1c20686531756) (w 0x38c0c1828902fe 0x5fc3c3840d08d6 0x15e14481410306 0x11a420282e50689)) (q (w 0x289c2ab417f88d6 0x16c42e6855113e2 0x18240ad8633058e 0x1014203846305ca) (w 0xf141e0877d0ade 0xc2c0e30ca6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,15089733908562725388294),(2,10201784459),(10,581888040229869106081342677015),(13,1425561),(14,1139542662825082994),(15,105563586183232),(16,1116995523670302840),(17,1491030),(20,1135035759159369752),(21,119309226336310),(22,16980123835),(23,100611824025647),(24,123314123386405015691821122),(25,65289410679054060817121415),(26,8892118859784725340299),(27,15704481907),(28,1581239),(29,136904970133618),(30,1135009372893462582),(31,20273059675297900691747828174088970286),(32,16712024187),(33,9335174031757284933784),(34,15704932475),(35,8523238035801391882410),(36,105563317084184),(37,9298280538107340922913),(38,9187564043224099520687),(39,124257230536818),(40,869296440559394870),(41,1058442130236776587),(43,1116994972639502480),(46,170161456621576388622045955578796809003042),(48,1080969476168679482),(50,124258908258418),(51,6936818045460558168178),(52,139102986444914),(54,61057211016662830317445259),(57,85772107784223),(60,1121528813870317721),(61,1121531011953918104),(62,1058472918575931567),(63,1121530462466408600),(64,33551270559020860517384214),(65,4243016880121228550166),(66,1951511225959599494426209834522900341392121872),(67,9150269686874645430304),(68,9150666053678626365554),(70,138554170097787),(71,1121523315372531878),(72,1135039059975954544),(73,9150639005139001606187),(74,950343094393421938),(75,7084387462559870353440),(76,1121502420288675873),(77,9187564028380759654553),(78,138550948356192),(79,12470512452569527910470),(80,1040455772025577647),(81,1116998272918429726),(82,9297996782746332979278),(83,571965477083424347134368342038),(86,98416492470406),(89,1058472916428152946),(90,544999333096513592),(92,1134990677303369817),(93,16616891588724640494861850376637980693),(95,3579060206900091232273),(97,128102769434758),(99,131953609867318),(101,119309226369078),(105,12215058455),(106,9335174031760842121447),(107,6715263414508838109215),(108,1139543212648169648),(109,864793391291850816),(113,67),(114,1134986279256711183),(115,9298244509318241591471),(116,36573806509518714615291935),(117,128655813894240),(119,14564253847),(120,132504104402977),(121,4243016880121228550169),(122,136904701403248),(123,10201727009),(124,76473450461700954285629555),(125,16712007869),(126,508963939007717424),(129,138550948356211),(130,33551270554512861903970329),(133,9335137998012866322615),(134,864774697848676383),(135,72542264228618128427761696),(137,131953945608225),(138,115460667252850),(142,98531328466168114862940166),(143,9298239962829606887517),(147,16711630971),(148,1179681),(149,106115422691473),(150,100615582826610),(151,9187564043224904753297),(152,56825306493165181198278796),(153,8892389116448593166450),(154,60453449164196759454515347),(155,11677450286),(159,139101174210705),(160,10470162465),(161,292766415130451997),(163,594281947880172779264639885344),(164,12886147105),(166,9187347839653445312657),(169,869298094524981393),(170,139104932995102),(172,292766414593564689),(173,1134986279256817693),(174,69519986636115148951257119),(175,126454038577241),(176,1040432681274695794),(177,12886081569),(180,581890458266250536892253683846),(182,869292046606090270),(183,9298275969085026713656),(184,10847144907794660253702),(185,8117414171977224265882),(186,83567246057496),(187,9187564043223495475352),(188,1116998272918601778),(190,1080964527627829306),(191,75264524304269067682431008),(192,12282388594),(193,1523798),(194,22747306679035336738866027303431277119958528811037),(195,8670987630975894544551),(200,9335043381186522202265),(203,1135035761172635702),(205,8633923006042635354226),(206,12550824050),(207,138555109113945),(208,138553901383804),(209,9150666030035837517881),(211,12013690994),(212,136355549462582),(213,1139547607875911832),(214,85772107784222),(215,126452025401422),(216,1135043461243691128),(219,128655343706190),(220,9298275991627162722397),(226,16712114290),(227,8117288054694178087026),(228,1040432681274720409),(229,63),(230,74962255793747676921192480),(232,9150422777924082417686),(233,544983388365709337),(235,16980549746),(236,76473745654670719161221198),(237,4058499894839557218318),(238,2821372339032747204710491942264750162116345870),(239,4058495388490882342926),(240,75264524660127113913163943),(241,134155586912370),(242,134154512908402),(243,129208120270962),(250,1139539912099848367),(251,1117024657037000736),(253,1080990361923018823),(254,72541157423973705854484504),(255,4058576456033222516753),(256,7158178972145177116786),(257,15705333875),(259,842269899086766219),(261,139104933027954),(262,136901748514951),(270,869297544634531894),(271,14295916658),(274,828762948696735890),(277,5313171260464685465614),(278,14161174642),(281,102816619585650),(283,100617327632498),(284,134704335569011),(285,15436898419),(286,136903292018802),(287,623997041889021602946918129745),(288,846779544618819698),(295,8117540287062387802246),(297,139104060350578),(301,8188125263),(303,71032915140395265203617824),(307,72544035516921804626026611),(308,8855495606857878519947),(316,72539681625894416395108392),(318,1117021362931589240),(320,1058448728514551943),(323,1010196854678518973768973959200),(324,837755302866714720),(331,136903694426226),(333,136903694671986),(334,297135834935421602510680637464),(335,68311208710241123220471862),(336,1085496716571312273),(337,1135012671697158205),(338,1053968769125146726),(339,842274297670066290),(340,549471593488007194),(341,1139547610426310850),(342,9150666026735558140048),(343,1597554),(344,1121523864255873177),(347,1098993770350174322),(348,139102986150002),(350,8596727727235715833911),(356,136903292051570),(357,139104396075101),(358,136354877866095),(361,9335174027360043810930),(362,102814874550386),(364,139100771729565),(367,1121525515402305711),(369,5050916748228279694518374927654944),(370,1139547611097399374),(371,8855495628299160641650),(372,1139547609419415666),(373,517946396431925270),(374,873798944769122442),(375,1035927976699158551),(376,1139539913844646002),(377,139103389016178),(378,837769594504372278),(381,136904365760626),(382,1058472919582457970),(385,328070586963409356179926250853687506624544),(386,4538417004474047815702),(387,138546786869273),(388,76473708761174319162925143),(389,7651319838),(392,9150652481299643523184),(394,15168151666),(395,102812659482688),(396,3894683194470260047614933188558880),(397,8892393609601316421777),(398,842269347921485939),(403,1099007517198532722),(404,14794739153262386675778),(408,9187523508628027203699),(409,9187564043225710067856),(413,128655343706142),(415,6899906522572792053874),(418,1134992874514653262),(420,194620672491619),(421,138550948356126),(422,806192165813674015),(423,13423403142),(424,1085473625686122641),(426,102262836715616),(427,1135009372893569078),(428,124257096065138),(429,8892375600152152965314),(430,102262836715550),(431,581892876117889761751952605299),(432,1139543209426755758),(433,1116994970424598617),(434,1135009370343432208),(435,16711819465),(436,4464503909245218185241),(438,1080992565912625264),(439,16443170982),(441,9335137998015349407858),(443,9297861653862831292448),(445,3800425643785433899033),(447,1117021357898145879),(449,8633630217082751082527),(450,138548935098401),(452,16712024174),(453,13087801377),(454,1058467422225785007),(455,1121528813870317682),(456,12953297049),(457,1053944579600900150),(458,8892371094353166794928),(459,1121528813870129327),(460,9298212935736029659259),(461,842273747041992818),(462,1098999817731268722),(464,1139547610090717298),(466,1121528264047149118),(468,1058449279075877039),(469,999534),(472,76171514199765411928932528),(483,626470506329548886443423096864),(484,1135033562417815654),(485,16376160370),(486,136903694753906),(489,1135009370880303128),(490,1085473625417654417),(492,15168135282),(494,1080988713326886974),(495,704545),(496,47153715423740624011264028),(497,596749967542677167962044235801),(498,1080969470195408960),(499,136904768495730),(500,10201276494),(502,846779546565034098),(503,138550948356174),(504,842273745968218226),(505,138551552852091),(506,14094409842),(507,134155587002482),(509,127006479409216),(510,4501298320399858393117),(513,58337164568266199873568790),(516,16711630958),(520,1121523313090437255),(521,16980345017),(522,274852008419498889360626147350),(523,1058452027854946479),(524,995362044612632608),(525,1134990677236408344),(526,136899466248281),(527,1085484072456175761),(530,684626314170916880),(532,1058448729051324530),(533,131949583122479),(537,508960090113040416),(538,72846488553457116522078378),(539,1053944577050763280),(543,129205704024239),(549,71031291772808704465240096),(551,72846414577303797266989072),(552,12282175635),(553,139104060145778),(556,15705006203),(558,129208120131698),(559,8855301948774091194429),(560,12550750362),(562,9187469459386929922196),(567,8670843515787348926634),(568,138546720432214),(569,1058442681200550027),(570,61963241226527355190780044),(571,1121523312620601425),(572,136904903041135),(573,128655343607866),(574,15705358563),(575,105564794208320),(576,76171181577333509076549661),(577,9297861653862831333457),(581,7084387479603508543505),(582,9335137989766931824828),(585,1080966171056357408),(587,569507427775127598982613950489),(588,1053928081825996833),(589,990907380299948189),(595,16107036719),(598,3800466176182080233489),(599,1080947480969617497),(601,8854874052928723345440),(602,136904701575369),(604,4612231017210728374301),(605,12214255649),(608,76171182131349937167130738),(609,136905372786914),(610,72542411802570718104207392),(615,824242854582894678),(620,9335137998015013806255),(621,4464503913093844484121),(622,1139543212648005808),(623,4612235508164629856301),(624,72844274430684240670031904),(628,1099007517198622834),(631,102816619552907),(634,869297542957056114),(639,391843957598109727),(644,132504104624303),(645,136904768413846),(646,302091525319101603154722488352),(647,8855301908088200896543),(648,299615645240530842604924239904),(649,292766964819157017),(651,563009333223710749),(653,74962034441829839951872056),(655,292764215704543257),(657,9335137998012799221935),(663,1139544862318485697),(664,37178933583177474428526617),(665,95667646251142),(668,292764765259030545),(670,1121523314298642585),(671,941305654273114137),(673,71031845229238989714702470),(674,76171476923422911161360416),(676,139103053217825),(677,1139516820342177937),(678,837753100084658209),(682,1085494517279621265),(683,1675405039932162132),(684,102816619372694),(686,544971292731113504),(696,136903694721208),(697,126456723005504),(698,517946396499173398),(699,896269657999597593),(703,9150666051479267565703),(704,100617059246215),(716,1085473625619161241),(723,67075511279647),(724,131951596798041),(727,806210857444040729),(730,1121528813870399705),(732,1135039063197065312),(734,1121530462130888874),(742,562982392370028573),(743,1135033560136122456),(744,106115422896285),(745,126449676247070),(746,123314123386407213708361757),(747,1842027226129039394),(749,3350805),(751,508960090381475872),(754,3187043),(756,16107307089),(758,10884029409635961733186),(761,252231819058208790),(766,3350841),(767,124804368777350),(769,3187015),(771,837753101829955608),(772,14942313105852063088706),(773,15052993570294320398402),(776,139104932790425),(778,3187027),(781,1139543212648243401),(782,1053944577587634200),(784,80273610948638),(785,1035908187906162790),(795,1080944184179867760),(798,1053922586415644778),(803,126452025262142),(821,16980476089),(846,102262702284858),(853,16108011631),(854,1040432681274704047),(872,15435948128),(873,138553901154415),(884,15571148995),(890,1116992773347090489),(892,138546787590233),(897,1135039055748030576),(1004,15435964527),(1009,15705358447),(1015,436897547735801887),(1016,1080966173405634672),(1018,1116998272919207993),(1019,15839617219),(1021,136355548889177),(1022,1058448728514674830),(1024,1116994970424639603),(1025,828762948495417479),(1026,76473450479711499269636128),(1033,15435948079),(1034,136351924822074),(1035,4169401057656271274009),(1037,128655343706208),(1038,134705946517679),(1040,544988887064903712),(1042,1085473625619234991),(1043,544997684231733304),(1048,1139543212648317130),(1049,292766964349403167),(1051,80273610948694),(1052,292766965087731744),(1053,4464621029226963279897),(1054,106663165255814),(1055,102816284008587),(1057,1134987379708313724),(1058,864771402066083904),(1059,80273610948704),(1060,837749804301860922),(1061,468430992672743503),(1062,8486011236745889906720),(1064,129207784300683),(1065,819735405792378934),(1067,1040432131183337622),(1068,139103053611202),(1069,136351656386614),(1070,1116998272918749241),(1071,1053945679448522926),(1073,14315123807345938333762),(1074,16107036702),(1075,824256600088977543),(1081,1062978718233223343),(1082,16108044399),(1083,1085473625686343855),(1087,9298280537558256320614),(1090,15089945614032249954338),(1091,4501275802401184669725),(1094,102262836715598),(1095,1044962120432017583),(1097,15435948062),(1098,15704383518),(1099,12885540897),(1101,68727195156542),(1103,1035933474257379361),(1104,105565397712943),(1105,15503745190),(1108,126456320352314),(1109,436896997308817433),(1110,16980345011),(1111,15435948118),(1112,80273610948686),(1115,126456722677824),(1120,842274297670213779),(1121,132505715417264),(1123,9298194943326745714759),(1124,4612231017210057261081),(1125,563013732814045234),(1127,544999332425170969),(1128,517946946456313882),(1130,4612230989720387510304),(1134,8633913976300372017275),(1135,12550873242),(1141,1135043453391888414),(1142,6862706752261812838422),(1143,131957099716687),(1144,5756032712776511356943),(1147,15704383574),(1148,128655746220065),(1150,797172872333721632),(1151,136902150979741),(1154,69823804902812966394978326),(1156,1121528813870317752),(1157,571996609764109536384212213782),(1158,139100771729562),(1159,544999332492271641),(1161,128655746261056),(1164,626464155336925249773901381664),(1166,1139544862318485724),(1168,1116999922856960055),(1171,4464391319254533922841),(1173,16980476124),(1176,1085497268072218825),(1178,134698295296056),(1180,12886179873),(1182,1139547611030438076),(1183,1067450426050068560),(1184,75264524642092373230682295),(1186,15704383535),(1187,15704383584),(1188,1085494517279613073),(1193,16712007896),(1194,131947905556510),(1197,1040428282691068039),(1199,684627416971264024),(1200,12953452704),(1201,139100771770522),(1205,7158178969948368552070),(1206,581890458266250487958012887072),(1209,131956830978078),(1211,292766414593589277),(1213,436899747228549145),(1216,121502545149984),(1218,436899746691670033),(1224,1121528813870252208),(1225,869298094524833945),(1226,596749967542681671561671606297),(1228,436897547668422673),(1230,4464621029226963206169),(1231,436896997308620825),(1233,67075511402543),(1237,136355146301551),(1238,436884901674221593),(1243,1040432681274720431),(1244,396364600662482975),(1245,4464621031976145264719),(1250,824254950485975175),(1253,8486367013419199496217),(1254,9298240006267967471818),(1255,463919145969901590),(1256,563003285641101341),(1257,67077122154558),(1258,869297544769020057),(1261,1035927976698904626),(1264,8486340043500361138232),(1267,14832591033),(1268,1035927981665935530),(1278,109413756493959),(1279,1040455771018903687),(1281,119303521927200),(1282,136903694672038),(1283,396364600662286361),(1288,797228948567482399),(1290,1121530463808970968),(1294,129205167055002),(1297,139104932823256),(1298,139104932921564),(1300,9150666051479267770566),(1301,869298093920854161),(1305,1121528814205984976),(1306,4464404833902377828377),(1308,1121528813870047398),(1310,562985691509030944),(1311,396364601467789343),(1312,391843957598208031),(1313,67077390590014),(1314,121509458231453),(1315,68726859587646),(1319,72846488431768659466584096),(1322,75264635322574957228515506),(1327,116004383023126),(1331,544983389170819097),(1333,8560036900521772703815),(1334,7158129430352400441490),(1335,67077793243198),(1336,15089887039198071160866),(1342,4243142982560129671199),(1343,129205167136943),(1345,103366643630131),(1346,1121515067021918378),(1347,126456051916854),(1348,8486367018367001821209),(1349,108807788399861599707005000),(1350,12685074598),(1353,37783470180869797893832736),(1354,1085473625686147217),(1358,1085495067505336465),(1360,896264710197075993),(1363,1121530462198112440),(1364,495447091603677254),(1367,139104396075228),(1368,132506923581645),(1369,139104932790456),(1372,119303521828896),(1374,136905372786883),(1375,8744815161660094955674),(1376,4243043903368260165654),(1378,15839289450),(1379,4538426026516776935446),(1384,136905372786904),(1387,1121515617918664857),(1388,139104932921527),(1389,139104597278907),(1390,139104932823227),(1391,1121528813870399688),(1395,58035302232911942928236576),(1396,1139543212648104124),(1401,4612194984016132972623),(1402,4464548950739855573017),(1408,136902151209136),(1414,76473745654662473696542925),(1415,96768768655499),(1416,9187523493234663153830),(1417,116009685147786),(1418,128655075172406),(1420,9298240006267967332527),(1428,436896997979717657),(1438,123615100291544634567647238),(1442,4888511378155776765862037833564191),(1447,1049458024417689794),(1458,103366643761299),(1463,873796744135131270),(1465,1040432681274695830),(1466,6567734513308464062525),(1467,752135226322731030),(1468,8523413684433464967302),(1469,8670987639222433071242),(1491,1121502422637977753),(1493,102265051004955),(1501,1139544859566686396),(1502,563003285641371677),(1505,7158178970498392998043),(1509,1135039612953886896),(1512,127008760971398),(1516,12550873258),(1519,131951059804241),(1532,1040455770549117063),(1535,1058470170803527855),(1539,702630267856855070),(1549,1053944579198673062),(1554,139104932954299),(1558,1139544862318485692),(1562,16644243545),(1564,83569393999950),(1568,544988887400505376),(1569,102816686727334),(1571,129208119345182),(1578,508942495779250208),(1579,1121531011081502914),(1590,14564303000),(1591,1134992876326101023),(1596,1134986279256858705),(1597,702640713217220636),(1604,1135033558256771143),(1615,1121530463808970936),(1621,4612231007314452414493),(1623,8670811983992216232071),(1624,9150404784419448447030),(1625,1085497268072161425),(1627,8670843516337842946223),(1629,102816686727318),(1642,549472143847800858),(1643,139104932995265),(1650,3800466176182080233497),(1656,8633913992795529732231),(1657,102264782405655),(1666,36573806464468972835561497),(1667,797172872199274527),(1669,6442901527),(1670,7449870383),(1673,134703195054263),(1681,616549754764057160756215906336),(1688,463918595744325646),(1692,122408351372412926619615298),(1695,1139539910891790493),(1696,123315045737123898500644930),(1703,7718420539),(1709,797205857883873312),(1710,8389509179),(1711,120960373571611),(1713,562985691509096480),(1715,132506923409578),(1723,70730757670650476347392175),(1747,106115422896282),(1753,828762948562706567),(1755,9297807599672186568736),(1764,436896997912944662),(1767,139104932552882),(1770,1000285777286424599248549183519),(1773,616563962704912443743230885952),(1777,8854874052928253198366),(1782,1080943081916399648),(1792,8854941606371364626482),(1797,4464575989931483717654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082668 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110c1728b0d15ad 0x6144e884670f12 0x1d5434b817f075a 0x1014155834482ff) (w 0x1e0c2358469035e 0x1c9c3aa817f0bd2 0xa240a081830d72 0x301a0bfc057024e)) (q (w 0x616072844d11e2 0x10143088a6f023d 0x5042f4846b08d2 0x1e4369411f8396) (w 0x113403c869e835f 0x11ac1d58405035e 0x1e60c284831a62 0xeec32580850c85))) (q (q (w 0x1844202846b18f6 0xa2400d81410306 0x1e42e5817f00ae 0x49c0bf811f0282) (w 0x72c0c1828900ae 0x128c29a884a80f3 0x28cc29385570cb6 0xb1c2e684d70b62)) (q (w 0x18cc308815b0a2e 0x192c32186590c12 0xeb463d83bb075e 0x11a4202840b080e) (w 0x60c08f807908ce 0x49c2b782890282 0x15e071817f00ae 0x1af435c80bf0cd1)))) (q (q (q (w 0x4dc1cb87a080f3 0x2160e585a714de 0x83c13581770f41 0x1d0c2458ae703e2) (w 0x34c4594879d010a 0x72c0c18063024e 0x82405d8120817f 0xafc0ac8077040a)) (q (w 0x214323407781c6 0x1cac08480770e86 0xedc1d986d90f36 0x72c09380bf0776) (w 0x28542b48686810b 0x10140af844d095e 0x11ac2348d3109ee 0x21433d83bb0756))) (q (q (w 0x15c03c812700c6 0x1cfa042c1830282 0xf143c4807719ae 0x2ca45ef89d10782) (w 0x1df436a87271756 0x2143bd8c390cee 0x21602b81410306 0x60c04283e10d35)) (q (w 0x2b9a042c0570282 0x2ee0e5874304f6 0x88c1138115119d 0xe4388892704ea) (w 0x1e941ff83cf0176 0x21461a8b290e56 0x50402b807901a2 0xdca05dc1cb0306))))) (q (q (q (q (w 0x172c04e881b06aa 0x10044e783a30f3a 0x60c068877b0eba 0x47205fc1cb0bd2) (w 0x9d40db851b002e 0xe43868aaf09b6 0x1004431873f0c06 0x1e1c221844700ee)) (q (w 0x1df436a87271756 0x151463d83c1078a 0x17a405f83bb010e 0x60c03c80d10176) (w 0x15c0428c350282 0x19da03bc0e30396 0x30d403b867b1332 0x1de02b8141010a))) (q (q (w 0x172c2a8891d086d 0x100470583a31516 0xed41dc81830cc6 0x11da03cc1cb08d6) (w 0x193432d82bf11fa 0x1e40938cd713a6 0x120c22386090c52 0xed41d784670886)) (q (w 0x1904068846b0bd2 0x18fc32586430cb2 0x1dc32b8653084a 0x72c0c1814100ae) (w 0x12c4512407781c6 0xc0413b8a7080f3 0xafc0a18887010b 0x1b6c3d487470baa)))) (q (q (q (w 0x72c2218cd700f2 0x20e43a8408781c6 0x264454e81f10546 0x49c04387bd10fe) (w 0x72c0428142810f 0x22ac1d185ca810b 0x21444340bb8396 0x1c6401c83fb08be)) (q (w 0x1edc36f87ad0baa 0xeb403b89d3010e 0x274423383b50772 0x38c0c181270176) (w 0x55436540858396 0x1e439c408792aa 0x2144e9872f0e66 0x119c4e88443010e))) (q (q (w 0x1e60e583b9024e 0x264410b85a7026d 0x1a2435189d30d3e 0xeb4093807700f2) (w 0x19c203cc1cb0772 0x2160f8821912ee 0x2144c889d30cf9 0x1e433786670d02)) (q (w 0x49c03b83ad0772 0x53203cc46b0396 0x5741d5408582d6 0xa7c1ac8836817f) (w 0x4760e58a46822b 0x1d2a08fc1cb04b1 0x7ec4cf41218426 0x53642b81368283)))))) (q (q (q (q (q (w 0x5663a5845f0a25 0x564201821300ed 0x33e39986c5019e 0x25820acc08500ad) (w 0x1dc0b5815b8426 0x41c067868102bb 0x1d2a067c1190222 0x1a8c36280cf07fa)) (q (w 0x1ccc11387f10222 0x50a067c7190232 0xe43a5826504d6 0x1ccc36280b10156) (w 0x5fe08886a30232 0x3743c18e0b0f41 0x172c09387c90f26 0x1c643db86c50232))) (q (q (w 0x1e820bfc1cb02fe 0x51635186c5028a 0x33a0bfc6ab02fd 0x5fc05880ab10ae) (w 0x33c2538136819f 0x2cc43a40cf8396 0x112067c17f019e 0xeac05887f10166)) (q (w 0x2c608c817f019e 0x804120825103c9 0x2c4005800f000e 0xf74032400b845a) (w 0xf72032c1cb045a 0x2ddc5e840b38396 0x3744e987b70166 0x19411182370e32)))) (q (q (q (w 0x1b143c98783000e 0x75c04840658396 0x1f22048c00b00ca 0x8dc3db871901d2) (w 0xdb404881e5064e 0x1b140058065024e 0x8b43c187930f42 0x9140a980768017)) (q (w 0xb424086a280cb 0x2463d0811313aa 0x244122899300c9 0x68c13a86810036) (w 0x1fec3e4825504d6 0x1e4c36282231482 0x246700879280cb 0xf441c085ed02e1))) (q (q (w 0x11ac0cc83430682 0x9742008a3f08ce 0x37411187ad1b92 0x2ce0e580e3039e) (w 0x4f40a282450269 0x1c0a067c0a9001e 0x4dc2d387f1005a 0x2ce0e587930166)) (q (w 0x173435180590261 0x11ac5dd85e90f96 0x2b5c11a8733048a 0x2cc3a5826f0d02) (w 0x161c202836b019e 0x194048826b0b12 0x88c00580b1001e 0x1b143d087830152))))) (q (q (q (q (w 0x1a0408285ca80cb 0x2a60e587a10f26 0x19603282310e31 0x192059c1cb0855) (w 0x9bc07940658492 0x2c403282b4819f 0x44e16b870281e7 0x4dc2e58a1d10e9)) (q (w 0x3cc08981cb0166 0x532059c00b0162 0x11aa079c6ab094e 0x1d2c01c87190176) (w 0x1a0405485a90296 0x1e843c986c50f06 0x44e06e84148153 0x202098c3a30801))) (q (q (w 0x72c079408181ba 0x44c1c8874a81e7 0x1e843c986c50f06 0x2c05987f10152) (w 0xdd423283368227 0x53625a8a450882 0x40407f81650185 0x9ac2c5814d015e)) (q (w 0x44c20287fb0122 0x2c400780070182 0x21d435587f10152 0x2c0598733044e) (w 0x1d2c0ac87fa800f 0x1a8c0a283fd0102 0x1ccc3c18227000e 0x6c3d087930d8a)))) (q (q (q (w 0x2c05987f10152 0x1c6406f80f2800f 0x1fc40548065000e 0x1fc42e5800b0166) (w 0x1e0e5800b0166 0x1282005c1cb1a09 0x72c18040658406 0x2be0e582fe8123)) (q (w 0x972058c1cb04ad 0x72c44d40b38396 0x3ce0e58a4e8187 0xca2001c0e30005) (w 0x38c304411381c6 0x54e0718862828b 0x26520acc0e30c15 0x72c57a41718396))) (q (q (w 0x4de0e5813682ff 0x24120c2c0e31679 0x72c26d42018396 0x8260718d38840b) (w 0x290a107c0e31a81 0x72c28642318396 0x8de0e5890a846b 0x25b2018c0e30061)) (q (w 0x72c28842418396 0x9660e5844a84af 0x28d2071c0e3050d 0x72c549425d8396) (w 0xa1e0e589a284e7 0xf1a144c1cb07c5 0x72c18c428d8396 0x97e0e5825e8533))))))) (q (q (q (q (q (q (w 0xc0a0eec1cb03b9 0x72c1d2429f8396 0x29e0e580a68547 0xe6a0e5c2bb07d9) (w 0x88c08f42bf822e 0xb9605383aa858f 0xbfe35582e710e9 0x2282180c2950305)) (q (w 0xe41fd43038072 0x1ce03981ac8633 0x306a0d6c14b1651 0x7c4048432999e2) (w 0xd6601b83aa8687 0x10041b5c0cd0259 0xa540c183ab0b2e 0x1d4413d86f90d0e))) (q (q (w 0xa54204436d8072 0xeb40b887d08703 0xe6e2d38136870f 0xe1c093825b047e) (w 0x5443c483b90f96 0x1a1c05c80390ea2 0x1d4414a80b90fde 0x1b4c1c043a58072)) (q (w 0xe9e23587a68703 0x200c46084ef0021 0x21fa1d9c01b0516 0x7c444784a301fa) (w 0x121429e86ad069e 0x200c1d987390702 0x1e9c3c487770516 0x10141d340fd8036)))) (q (q (q (w 0x1d440828687035e 0x13dc3e5823f072e 0x1e2436587990812 0x1d421c0c4850f4e) (w 0x5443328687010a 0x1ef20a7c14f0296 0x1e240a7838104b6 0xe6c09386cb0f4e)) (q (w 0xe063658789024e 0x21fc4c88a11093d 0xeb419c83410f96 0x6b450384330342) (w 0x6c34380b90296 0x1e6436587a7026e 0x53c11f8b28872f 0x53c3c48433090a))) (q (q (w 0x1e6434380b90b9e 0x85c4f4439b8d96 0x8ec1ac8b190366 0x12b433289b9083a) (w 0x1e243de86d31912 0x6bc3e543598e3e 0x2a120d7c78909ee 0x2143a8824104d6)) (q (w 0x21ca1d3c1b30eee 0xdc408c8a6d127e 0xe9c072822b063a 0xeac3bb84c10366) (w 0xe5c0a7839b035e 0x1e9c3e583b90d96 0x12c416f40e58f12 0x6bc1d5804101ca))))) (q (q (q (q (w 0x1e9c3c483970736 0x6be21987ca81cb 0x1014219823f08d5 0xe6c1ac848501ca) (w 0x1e641c08397029e 0x3963d387890d96 0x1f2c0d082851281 0x2e41d287390866)) (q (w 0x39401c80fd021a 0x1e9c3c486cb0eee 0x10cc1c387ca81cb 0x1e6400d8687035a) (w 0x3f63d38151033e 0xe43a881511651 0xee41c3817c821b 0x1e6434383a5021a))) (q (q (w 0xe43a881510f12 0x67c2198788821b 0xe43a8815101ca 0x1ce20a7c7a70d96) (w 0x9ac1b68265045e 0x1e6464486d30fa2 0x81c00841a181ca 0x684401873901be)) (q (w 0x128c2be826b06da 0xeb463c82170a5a 0x5443e8877708d6 0xe43a880fd021a) (w 0x1e9c072819f0f12 0x1b4c0a787cb0d96 0x2dca0d0c7991912 0x36da103c8570486)))) (q (q (q (w 0x3844218b0f042e 0xe43a8815101be 0x1f2c0d08189040e 0x1d4407e810d029e) (w 0x1e9c3c486cb0072 0xeaa070c0e5033e 0xaf429640fd882a 0x1e641d68c79042e)) (q (w 0x1f44070871f0f4e 0x1e9c0a8846b01ca 0x43636580e5033e 0xf540b5824b1529) (w 0x31bc2358c79029f 0x13820d0c7a70722 0x684343814b04ea 0x1b2c0868751042a))) (q (q (w 0x3940cf87d10f4e 0x29a086c0e10e3e 0x2ec1ff8a410a76 0x6c3438275035a) (w 0x1d4205dc0dd0f4e 0x5441c286870722 0x6863d386cb0296 0x1e6405d810d035d)) (q (w 0x1f443d387890d96 0x38438f80e5033e 0x382c3de40bb8342 0x38438f80dd0176) (w 0x1e243d380e50fa2 0x28e205dc7990d96 0x19c13240e18312 0x47a033c233054e)))))) (q (q (q (q (q (w 0x396138857b0a6e 0xa442c484b518ad 0xa04032410d95ae 0x1960c68b7313fa) (w 0x8820cfc2c11065 0x13a036c1b500da 0x85c090404f83ce 0x219416d83508243)) (q (w 0x3b40a480f700e6 0x143c36241a18296 0x1c840a886b0835f 0x2b5c2b58a14836b) (w 0x2de2110c335065e 0xabc008422b8366 0x2cc06e86b6847f 0xaf6008822702f6))) (q (q (w 0x17fc15e831f0941 0x2124429823f0022 0x2dec0df423f84aa 0x8fe11f8182837f) (w 0x8fc38580a1037d 0x44190831f0bfe 0x27346e78a28837f 0x163c14388b0847f)) (q (w 0xcac11f88311086 0xc8409b833f065a 0x2840dd81bf045e 0x6ee00885ff063e) (w 0xc7c55e822b1279 0x12f424e423f85ae 0x63e0d98831031e 0x116431e82311161)))) (q (q (q (w 0xc840dd823f031e 0x17fc008832b063e 0x2484520418f837e 0x2094490423f906e) (w 0x13fc3b580f504d6 0x18f4251817b15e6 0x128441b88471162 0x18841158b790dd2)) (q (w 0x6fc008831f0bfe 0x63c42181bb10a6 0x257c6728836831f 0x22c431088470036) (w 0x22c20ddc18f0c46 0x8ae0c7862304b6 0xe84111823f10a5 0x16541cc8045067e))) (q (q (w 0x10fc31e83230bfe 0x18841d581bb0022 0x63c45886230a02 0x154449080b4847f) (w 0x84c0ca81ec857b 0x194402f823f0072 0x6ec458862100c6 0x18da02fc011031e)) (q (w 0x1dcc42384d71376 0xfcc09387f71062 0x17fc02f822b11ba 0x188c45880110642) (w 0x20c40de405f831e 0x20dc69883b90ed6 0x63c31183210bfe 0x44423805f1162))))) (q (q (q (q (w 0x17e008822b07e6 0x78c41b802d0579 0xe844298773108e 0x8ac2ca8399067e) (w 0x17fc02f843f0c7a 0x17e0dd80110646 0x18e34081fb03a5 0x25520c7c28d1129)) (q (w 0x5c20ddc3ad1322 0x5ec0584171875a 0x69418681e904d6 0x89c46882a90576) (w 0x6f610b86628163 0xae20f1c4f70185 0x45c27a41ed88b6 0x79211fc34b0457))) (q (q (w 0xeaa15ec24d0486 0x12643cf42d78fc6 0xc760bd80b2861b 0x1e7218fc81b0755) (w 0x6d43954323913e 0xcae0d08d0c836b 0xa72143c287026d 0xe4433f432d8332)) (q (w 0x23e4361830d0296 0xcbe2b8830e861b 0x15bc4c982130559 0x4dc14e80b110ee) (w 0xaec0e181d50332 0x9ac46882a90166 0x1eac36e83ab1482 0x1e4406e80ed05ee)))) (q (q (q (w 0x1cc411380370d86 0x642058c0390e2e 0x41c08486a102ce 0x2c639886c30162) (w 0x2cc62082c30659 0x1a840848a7d11a2 0x1b74058844308b6 0x3b417b830d0f56)) (q (w 0x89c361879101ba 0x2c601c87170e62 0x17e416284df0225 0x101c205827f053a) (w 0x2cc62084670332 0xffa084c2270aea 0x4220c8c3d1080e 0xbdc18687ab0dba))) (q (q (w 0x1cc405887c501da 0xe438b80dd006e 0x1cc2084c7910d86 0x1b0c01c871714fa) (w 0xd4c23541c38f22 0x112410780310802 0x103419787c283ab 0x37400b8401080a)) (q (w 0x1b0c01c87170f22 0xb142eb401782ce 0x75400b818511a2 0x70c13580b30332) (w 0x1f142e686a10212 0x1b7439882270162 0x1e4406e830d0f56 0x5e36180390e2e)))))))) (q (q (q (q (q (q (q (w 0x45c3e1841902e5 0xc340b38ba705a2 0x9fa058c0170f22 0x37452080b30332) (w 0xc3c0b5865c8167 0x49409182bb00aa 0x2cc1148003017a 0xbdc36e85db0bfa)) (q (w 0xa4c01c871701da 0x113c3df40038f86 0x25aa02ac3bf0782 0xad4159885f0232) (w 0x88c05e81250576 0xc05980130002 0x44c01885fb0bb2 0x101c1498055028a))) (q (q (w 0x113420587c308d2 0x2c435089d11956 0xbdc18687670f56 0xe438b879101da) (w 0x5c01687c50d86 0x2cc1118da68003 0xe438b82f7081a 0x5c3c886c301da)) (q (w 0x119c2fe8001020e 0x154c05a4003861a 0x1e4413582930f86 0x4e00b802d0f8a) (w 0x11a2058c30d08cd 0x4c058803100aa 0x1e4418687ab0006 0x59c16881728007)))) (q (q (q (w 0xc221844d0d42 0xb43e28001020e 0xe443504001802e 0x40344003889a) (w 0x622180030f8a 0x21432e89850f01 0x1e4420687c30036 0xc3423380010d86)) (q (w 0xb1c02240018002 0x4e0bd82048007 0x5e59483a3140d 0xb8c4988443157d) (w 0x2ac3938337083e 0x2c4c6368d130ad6 0x161c0c680050a66 0xa1451c850b1212))) (q (q (w 0x129c4098755005e 0x1dec0e7801b128a 0x290408b8a82805f 0x15d45de87270d2e) (w 0x1de4068877b04de 0x11fc10c8b008063 0x130c017870d0062 0x204c2e2803b01f6)) (q (w 0xfa43c484a7128a 0x6c33b877b0296 0xbac393402f839e 0x5ec01c82b30e1a) (w 0x130c047821b0992 0x3ec09b8813005e 0x1561b3852712a6 0x15410a82df012d))))) (q (q (q (q (w 0x19dc0d086b901a2 0x7c43bc877b0f12 0xa146898588812f 0x2c601181830eb2) (w 0x19ec05c85691869 0x12dc2ef85a88167 0x19d42a488590cee 0x2cc51184430b0a)) (q (w 0x101461a867b0172 0x2e620d83aa8167 0x57a059c0b30b3a 0x13dc28085a915a2) (w 0x19dc61a8405017b 0x102461a40b38166 0x10ec46f858881db 0x3b4084c2c9038a))) (q (q (w 0x2cc61a840501db 0x16a41c7815e8227 0x2cc08984f70a02 0x2ce61a84050cee) (w 0x2c2089c11b12c5 0x101461a80b3081e 0x2ce06180ba8163 0x1e9c51189e71565)) (q (w 0x30d420480c3080a 0x101461a80ed0162 0x101405e83e88163 0x11a058c0b1186a) (w 0x22bc28281370366 0x11e117877911ee 0x2f641c81c119a9 0x3b60d9881d0b79)))) (q (q (q (w 0x4dc25384b11025 0x48e4a9847901da 0xeac13d89811231 0x1d040618799024b) (w 0x30e01c87970f16 0x24aa0afc44312f5 0x1e1c0af84330622 0x163c05d80b10f4a)) (q (w 0x59e56388ce82bf 0xc640af817384f6 0x273c3dd415f8162 0x2c40b9818d8f0e) (w 0x5cc544874282e7 0x1b120afc03902be 0x1af435c84330216 0x57c0688cf30d6e))) (q (q (w 0xdc2c785970176 0x30e05880c30756 0x1fd4085c305023d 0x8c39b871d005a) (w 0xda20afc59701a6 0x5ce17a835d0a62 0x5cc01687f502cd 0xeac2c780bb02be)) (q (w 0x2c4061802301a6 0xb42a683548187 0xeac2c78597060e 0x60a061c0c30292) (w 0xeb40794047808e 0x1b220afcb2909c6 0x59e3a78787020a 0xe40b3853f0511)))))) (q (q (q (q (q (w 0x171413d82350152 0xe4058804702ce 0xc642b941738186 0x128c53541998072) (w 0x4dc0c484010afa 0x1b44068827b0a0a 0x5cc35e87a50ef6 0x30c05880470332)) (q (w 0x1b2400b8786808f 0x1c3400b86ae82e7 0x11c011817304ea 0x1c320e1c0b10186) (w 0x34c011810511da 0x86600b8726841f 0x15ea114c2dd09b9 0x85411480bb1962))) (q (q (w 0x141427e81370e2e 0x15d438680c70e0e 0x5cc069820f0432 0x2c406180470046) (w 0x8dc3f1420f8386 0x86614682030aee 0x2ec05782bb0061 0x414054870d0432)) (q (w 0x5cc06985c5046a 0x2c406180470046 0xb40b742198386 0x83c10c80170e7e) (w 0x11c01180c30162 0x85465b416f8386 0x1ac412086b3059e 0x225428281370aea)))) (q (q (q (w 0x1abc35b86b910ca 0x34c06181c302de 0x96418b416f808e 0x4dc041872b1192) (w 0x251c3bd82750a0a 0x5bc35e87a50e22 0x30c023802301a6 0xcac0ad8136808f)) (q (w 0x11c09e814901ee 0x5c459440478186 0x15441e782b68107 0x30e13d8a67119e) (w 0x1dcc0b7c3730399 0x33943dd41c38f0e 0x1b243c381c3041f 0xeec0de41c38f2e))) (q (q (w 0x1eec0c48b291836 0x6f63cb827d04b6 0x155442c8a8d0919 0x76c331817b03e2) (w 0x24c03581ff03be 0x1d3c3b981bd026e 0x9f412d87bb0072 0x2c436487870386)) (q (w 0x24e02380b103ee 0x13e0b08181009d 0x7cc0fc85d701c5 0x732071c2c11066) (w 0x38c09b804f037a 0x2ec2c9825b0f76 0x11c05887370126 0xe43a786e30f62))))) (q (q (q (q (w 0xe72049c6c90f0e 0x26dc125841306de 0x66a071c2330312 0x111c0a28dd50576) (w 0x6b41d783b508ce 0x96c3dd80e3026e 0x70c16c80450d4e 0xe43a786e30f62)) (q (w 0x8cc3cb86c90f0e 0x4dc15d8dd481c7 0xafc08b81b307da 0x119c1da81b90412) (w 0x1d3c37187b11652 0x1e5c36487870072 0x10ec15e41458176 0x58611989b711be))) (q (q (w 0x82408b81cb1ba9 0x6b41da84670372 0x96c3dd8161026e 0x38c05d81450362) (w 0x1d3c3c386c90126 0x2c43cb87b10dc6 0x452049c039008e 0x8cc12a81e713fe)) (q (w 0x972071c1830852 0x2ef434c811716ea 0x8cc05881250176 0xe43a080470306) (w 0x1141d541158126 0xf3c49a8326824b 0x311c0a2c27b14ce 0x24720b0c0b10632)))) (q (q (q (w 0x15ec03b855108b6 0x2b1412980f3083e 0x502079c4bf09c6 0x9ec079816104ae) (w 0x2c40238093022a 0x1b1441d86c082f7 0x2c413d80f302f6 0x11c049811502c2)) (q (w 0x58401c80b11396 0x5ee0238093022a 0x9ec0bf85a10169 0x164c12d417f8756) (w 0x1c8439f87470337 0x5840bd80bb02fe 0x4540498039008e 0x26740af86c482c3))) (q (q (w 0x30c05d8c470d82 0x28720afc27b02fe 0xc0c00f8137022e 0xe4023816102be) (w 0x6b20afc1150126 0x51c058816182e2 0x6dc02282330162 0xeac02282330676)) (q (w 0x51c18c89ca828f 0x2c4049811502be 0x1e5a049c039008e 0x38c457411582ce) (w 0x20c3c140e391ee 0x9ec11a80e3020a 0x17140cc830b022a 0xe402380b10126))))))) (q (q (q (q (q (q (w 0x38e200878a8127 0x206c1a082f10f39 0x30c1d5809d01c6 0x2c43bd86bd01a2) (w 0x1d0c3d2878b008e 0x4da061c0390126 0x1dec3688505009e 0x11c04980c3128e)) (q (w 0x802049c0390292 0x122410240c383ce 0x45610e870681c7 0x43a0a3c5770185) (w 0x1c5438682af06e6 0x1c34357804719ca 0x2c40498023007a 0xf41c983aa807b))) (q (q (w 0x7b405d403d8126 0xeac0a185930d4e 0x1dfa087c7370d92 0x5140a08817104e) (w 0x2c40bf80bb051a 0x311c2e984008283 0x2c437a810f0282 0x24c0698023008e)) (q (w 0x5bc3c3410f807a 0x83c1d585930176 0x50639b87870d92 0x22aa0a1c275028d) (w 0x7ec4554145916e 0x51c252884c828f 0x243c2be85510a5e 0x50e13a8143028a)))) (q (q (q (w 0x22aa0a3c275014d 0xeac0a18147118e 0x8c058810f0282 0x24c02382af01a6) (w 0x9f41d5410f807a 0xeac1c1833a8283 0xf4087814104ea 0xf6201ec0930046)) (q (w 0x11c24b810f83ce 0x8c357870d007a 0x58401141418126 0x95c38c859d022a) (w 0x167401681150fea 0x1abc1d58141032e 0xf404980b10e3a 0xa3412b80628283))) (q (q (w 0x43c0c6817f0176 0x8c02380b10dea 0x50401e809301a6 0xf4023810e80c7) (w 0x51601681448287 0x7a20a3c37b0e8d 0x4e0d982150026 0x88c2e88cab0d3d)) (q (w 0x51c0118ce513b6 0x8c0a280bb04ea 0x2e005877e828b 0x4dc00988270f05) (w 0x51439f877f0016 0x18c0a1818d04ea 0x24c06980230162 0x22aa005c141007a))))) (q (q (q (q (w 0x11c0058c470ba6 0x2e0a080930046 0x88c009c7f51481 0xeac0d88045005a) (w 0x16bc02240638046 0xf404980630756 0xeaa01ec00b0282 0xf436482750006)) (q (w 0x24c06981410016 0x14418a88768007 0x1c1c09b871503ce 0x31c08285050a02) (w 0xc2c0118b150e1a 0x30c071877e8017 0x39a01ec2750672 0x244c10a80691aee))) (q (q (w 0x1f8c10088750106 0x110c4a281370672 0x5c455803d08ce 0x2c0b982750616) (w 0x24c01180d30006 0x2b6a005c0b1008e 0x45c16a403d83ae 0x110c005803d068a)) (q (w 0xc185801708ce 0x24c01180470162 0x74c243879c8007 0x9d4053857d040a) (w 0x30a005c7a50756 0x2c4a386d11542 0x1e9438886bd04ea 0x11c05880d30006)))) (q (q (q (w 0x8fa001c0930046 0x52407b83ab027e 0x52c0d080470d12 0x1e82005c00302ae) (w 0x2741d584f701e2 0x52403981ed0456 0xc00580470ef6 0x2e5b982868007)) (q (w 0x19ec33c80b101f9 0x1945b7403d8006 0x7c40ee4047936e 0x1ac340829f09c6) (w 0x1402381370866 0x19a433a80b11976 0x17140ba867b0cee 0x273c33e40058c0e))) (q (q (w 0x11e00186790162 0x18fc2718cb310b1 0x315429c86811232 0x141358a7f026e) (w 0x2c401e8607008e 0x19dc33486850cea 0xffa002c00302ea 0x1420d404781ca)) (q (w 0x2c4023866d007a 0x19dc33486850cf2 0xdcc0fe40058006 0x2c4705867d00a3) (w 0x19dc34286790cea 0xada031c0030cf6 0x19c132809504a2 0x119a032c233054e)))))) (q (q (q (q (q (w 0xf4c032826b04e6 0x2c401e80630176 0x5d433d86770cd2 0x19f201ec0050006) (w 0x10541d58e0b014e 0x1401e866d0fea 0x19a433c86850162 0xc338867b0cee)) (q (w 0x20c421788ac800b 0x334132800b0476 0x2c4219868101a6 0xc33b867b02ea) (w 0x10cc34084e30cd6 0x5d433d86770162 0xf600280030ce2 0x18e06980cd1975))) (q (q (w 0x4dc62a83610d01 0x9ac338817514fe 0x1401e860700c6 0x604132403d8006) (w 0x1406980cd04d6 0x19ac0324063807a 0x1a1405884e301e6 0x34c001867102ea)) (q (w 0x7f4031803d000a 0x5d433d86770162 0x2a01ec0030ce2 0x154c2bd80bf04d6) (w 0x5d434280b10836 0x13c143400b8006 0x45c1f8404f817e 0x2ef4333804f07a6)))) (q (q (q (w 0x34c01e80bb0016 0x19ec0ba8005019a 0x19c405886690cee 0x96c33e40058006) (w 0x4dc16e85228017 0x181c21985a70d02 0x34c705867d00a2 0x1a1433a80b10cd2)) (q (w 0xb433d80390cf2 0xc33b8003000a 0x1cc09f80f6807b 0xeaa01ec005007a) (w 0x19a401c866d0102 0x19ec20d80f1009f 0x2c40018679007a 0x78c3404051800a))) (q (q (w 0xc01e868700a2 0x32ac115866680a3 0x1a1c342804f07a6 0x1a0427b83aa809f) (w 0x1cc11583d301e2 0x2c433d8051009e 0xc01e80050cf2 0x19fa002c0030cee)) (q (w 0x1401b803d8462 0x13e00186770006 0x14600180050079 0x88c11980130cd9) (w 0x19a4028861d008a 0xc02780050cf2 0x1872009c0030cee 0x4c1d58029005a))))) (q (q (q (q (w 0x19da009c003000a 0x1433f801309fa 0x15a406a40038006 0x1de400180b10966) (w 0x1600183890f16 0x310c1c484d90325 0x8c0018285041a 0x14259823b0306)) (q (w 0x163c580b10ef2 0x1600284710755 0x2432009c4090005 0x8bc65d80110156) (w 0xc089820d050a 0xc8402f85428053 0x834014800d001e 0x4c00183ab0082))) (q (q (w 0x110c56e40298166 0x1fa022c00312f6 0x2b742b4843111be 0x9bc085404f8006) (w 0xeac02283170e22 0x34401480130b3a 0x1605980b1000a 0x71417d818114a9)) (q (w 0x87c5a74013850a 0x8f41428c6d0b0e 0x4c3b1829b038a 0x237c55340138006) (w 0xb241f5843b084e 0xa600181c50212 0x160018409000a 0x11610380ad136d)))) (q (q (q (w 0x10040ea83470309 0x14600180b11a46 0x2ba2031c1a519aa 0x9bc08f40658c36) (w 0x7942c482230056 0x2c41ff83cf057a 0x2422015c003038a 0x3352033cc9f00f6)) (q (w 0x69426682c11abe 0x13dc4e283eb0e4e 0x2ec04784270142 0x21d4022807f0086) (w 0x2a3450280ef0152 0x81c070828506de 0x171400183190312 0xc6018873e8087))) (q (q (w 0x5c3a18ac10e55 0x19406580bb0062 0x2c425880fb12a6 0x60c06880050006) (w 0x89c28f873e802f 0x2a4063806109ee 0x80c2da40318b8a 0xc4258801712a6)) (q (w 0x1400180b10086 0xec413080548063 0xa1456c850b00ce 0x60c06880171472) (w 0x12c42828755128a 0x140188137094e 0xcc426140178006 0x10f423040318962))))))))) (q (q (q (q (q (q (q (q (w 0x21d427881b310e6 0x86c19940318062 0x141425384b1005e 0x48c6368031026e) (w 0x1400b8003009e 0x3442e28062802f 0xb043bf86d50efa 0x8ec55881d90176)) (q (w 0x1b4408287550fc6 0x5c2b986ab115e 0xbe0018285000a 0x17c40e082770421) (w 0x348c1048cd5015e 0x20cc03a833d00a2 0x36cc0f58071140e 0x2c401784d10a42))) (q (q (w 0x1df406887d90b8a 0x4dc428877f0daa 0x76405d82c11026 0x1d543f1823b1562) (w 0x1aac45786d1020a 0xa1400280170ae6 0x25c213402f8006 0xec42c382490ad6)) (q (w 0x764142802f12a6 0x1f8c001823b1562 0x22bc36881050eaa 0x1400b86ab0ae6) (w 0x41445480cf0e1a 0x5c2b988af0da2 0x10f45ff402f800a 0x4dc0178043943a)))) (q (q (q (w 0x5c11d87e31026 0xac4894017800a 0x14001803b0026 0x60c0688485002e) (w 0x892017c0170052 0x8f40c08285045a 0x22bc068802b0006 0x1400b802f0ae6)) (q (w 0x26446ad8086800b 0x1ac423583ad12aa 0x5e35e80030162 0x28cc23084c90405) (w 0xeb44aa81170986 0x1b2c4e8846b0d12 0x2c435e8017009e 0x5e00286b30006))) (q (q (w 0x49c2c7804f0175 0x1b0412d802b8006 0x5e00b80050d72 0x6ea009c4850025) (w 0x1abc4d6846b03e2 0x2c435e86b30026 0x4e00b80050006 0xed404f861502a5)) (q (w 0x119c2358aa9088a 0x2c40aa8de2805f 0x11635e86b90006 0x2c4022802f0d95) (w 0x174c35f86bd0d72 0x4c00b80050d76 0x52400280131126 0xc0168408800b))))) (q (q (q (q (w 0x5e00280b30027 0x5c1d58029024d 0xa3c0d540178006 0xec23c40458006) (w 0x141404b404f87ce 0x5dc1018249026e 0x130c64f804d00ce 0x114001828f0962)) (q (w 0x28ac5ef8b2880a3 0x4dc01c80a505b6 0x31b409140558ef6 0x4dc27b80550062) (w 0x11402884a70152 0x5c2e280230006 0xc02780050072 0x292018c017000a))) (q (q (w 0x6cc43b82db00f2 0x4dc10a89e9051e 0x1aac40986d119ae 0xe400180b10fc6) (w 0x1160188017000a 0x109c027c21f03c9 0xf340e285091186 0x1aac4098137042a)) (q (w 0x140018031008a 0x23fc0394017802e 0x5c09e80050006 0x33428580d2800b) (w 0x1a0425880fd0006 0xc058802b0866 0x19dc33486790ce2 0x14024867b000a)))) (q (q (q (w 0x1042718c24802f 0x1420d8003024e 0x19f433b825b03fa 0x12433d80b1002e) (w 0xec01e4017800a 0x2c00286770006 0x19dc0018029024e 0x5e00b800b800a)) (q (w 0x1400b80130171 0x19dc33c866d0102 0x19a400180990072 0x14058867b002e) (w 0x97c01140038016 0x6c1d58363006e 0x97c00d40058006 0x42005c0370006))) (q (q (w 0x1ff408c811b0316 0x4e21f8021143a 0x6c005885d04b1 0x1d0c1b180370006) (w 0xd8c0028013081a 0xc00d83ab006e 0x8c0058182800b 0xd54219888c802f)) (q (w 0x6c07c800b02fa 0x163c05d85970006 0x200402380da8017 0xb2c0d1402185ea) (w 0xa612c84331882 0x11ac62082cb07c9 0xdc01080130052 0x1c32010c58f0176)))))) (q (q (q (q (q (w 0x843c3873f008e 0x1c74014870c8043 0x8406e82f5022a 0x862c780bb006e) (w 0x1d0c42e82590e55 0x6c00580210053 0x165c01b80050006 0xd72002c3ab002e)) (q (w 0x962005c03700fa 0xd7400580178146 0xeac01b80050d66 0xfa002c0030036) (w 0x85c321400b85f2 0xeb44aa83bb1322 0x2b5c07640218d72 0x163c21f80bb03ea))) (q (q (w 0x141d58041024e 0x80a002c0030036 0x16045e882ed00a6 0xc00d802b8312) (w 0xae01580028063 0x165c05d8d3f0369 0x24e41d580370b1e 0x16001801b000a)) (q (w 0x1c9c10380cd0829 0x6c18c8183102a 0x1034009403d8006 0xa0c0e4401386fe) (w 0xf401fc003045e 0x7c40cf80ba807b 0x2a345878269185a 0x228c00182ed06de)))) (q (q (q (w 0x16045e882030312 0x1caa022c1890006 0x11401e894700fa 0x14001801b0632) (w 0x1c2c5a28bc2807b 0x12638681b3143a 0x90c1fc8431016d 0xf6c00180c9049a)) (q (w 0x36425c80ba80a3 0x4040b2808b0d1e 0x214c064805101fe 0x256c23982a1066e) (w 0xc06b82171292 0x1054066870b0196 0x1c3406380490e0a 0x1c4442d8b150e0e))) (q (q (w 0x14001801b0e3a 0x1c82024c03d0046 0x37440a8727082a 0x1054023878680a3) (w 0x2082029c02301ba 0x1563a7873f0262 0xc00d801300a6 0x8c02480dd000a)) (q (w 0x28f405d4053807a 0x110c184800b00c3 0x73c33185f3130a 0x1ec411380dd0b8a) (w 0x10343c384f70f92 0x4412781348017 0x59419b8a45018a 0x25244ad82a1006a))))) (q (q (q (q (w 0x1a9c3e4800b042e 0x1d3c3c383fd09ee 0xdfc20684bf0ee6 0x1714001801b080a) (w 0x8c0298051044e 0x2e0248005007a 0x8c06e841502f1 0x2c02a8063844e)) (q (w 0x374002805300a2 0x2e01e80230092 0x251c12c85750e55 0x374005874310ba) (w 0x6c01e80230092 0x9a2005c0050006 0x228c5b7847b01c2 0x10445b989b71886))) (q (q (w 0xf6001828b0312 0x1054399840515a1 0x1c9c39080dd09ee 0x1c62024c0230e0a) (w 0x2b44477405195a2 0x21d202ac0ed00a7 0x19e076806595a2 0xffc34b83cf0935)) (q (w 0xe341ba80bb13a2 0x2b7c43a406983ea 0x2b5c034806b8406 0x101421184150eaa) (w 0x1a6011800300ce 0x15606580550e19 0x1a420280810e7d 0x12402a80dd00ce)))) (q (q (q (w 0xc6201ec03d0046 0x116001801b008a 0xdf408380bd04f1 0xb04062810d029a) (w 0x9ac2c4823904da 0x3d415580bb0aea 0x1d2c18080dd0006 0x1d2c1fe86a3000e)) (q (w 0x89c27b85c515a2 0x102c0288053007a 0xf41808405080e 0x32c028400789ee) (w 0xeec6ed864c8093 0x37420a846b075a 0xc0427b80070092 0xd244654007807a))) (q (q (w 0xdf42a881530bca 0x184408685890176 0x89c24280030522 0x1943aa877d097e) (w 0x1014203840b0093 0xf0c23540518602 0xc0406e81910092 0x126568878300a2)) (q (w 0x13940f8892b00c1 0x2b5c2108423072a 0x28f2029c0030eaa 0x2ec0c88159110a) (w 0xf0c02c839f09ce 0x1e0c23583ad0bd2 0x1b543be837500a6 0x1a5c2118a4500a2))))))) (q (q (q (q (q (q (w 0xc0406e822707fa 0x12456b837d0b8a 0x108c03580030eaa 0x1c39f870d0092) (w 0xc00d803d008a 0xa62003c00b000a 0x2ec38882c1044e 0x24ac1488b110e56)) (q (w 0x7c424f81a50366 0xe540f08d6709ca 0x108c2108ad706b6 0x13dc3d084b115a2) (w 0x1d0c3ae877b128e 0xc00d800b000e 0x5a003c0050b8a 0x2ea005c6b3007e))) (q (q (w 0x30b411188eb1196 0xa0c1b78a8d136e 0x6242c08bd108da 0x63c43240178006) (w 0xf46b180ba807b 0x1ac400b80a30d5e 0x225435986c90016 0x2ae4568400b90ca)) (q (w 0x219435e800b0042 0x14001801b000e 0x60c2678558800f 0x374023400b8006) (w 0x24e408b8460802f 0xc00d81b3000e 0x131c26684348043 0xf418e8bd0807b)))) (q (q (q (w 0xcdc08883db0882 0x256c1508a45108a 0x6bc0908949006a 0x13dc001801b02a2) (w 0xf7c06e8005112e 0x24e401884bb044e 0x840da838b02c6 0xf41004021800e)) (q (w 0xcdc08883db0882 0xa841a78a45108e 0x85c4a4803512b6 0x374010885d0f42) (w 0x225c01884f70976 0xf7c00280030036 0x1c1c581631272 0x23e427e88968043))) (q (q (w 0x8600380050042 0xc6258812f0561 0x1e8201fc003035e 0x225c27b803f0062) (w 0xe2c0b180030036 0x860108007000a 0x2dc05180cd0401 0x1104122803d0442)) (q (w 0x30408883db026a 0xd3c5228621066e 0xd425d895b0542 0x219401582171292) (w 0x58c49c813d000a 0x6c01080070716 0x1401088950006 0x1e0058022800b))))) (q (q (q (q (w 0x192a005c2ed0005 0x10c393872f095a 0x8ec42880070476 0xc8402f84d48043) (w 0x1604005800f801e 0x2a1a015c8510006 0x15cc166840d00c6 0x842cb802b0756)) (q (w 0x1411d8851000e 0x1caa010c0030036 0x353c001801b0086 0x1401086d10476) (w 0x96c40281028043 0x1cbc39b87270d3a 0x6cc21f846e8063 0xc4395403d842e))) (q (q (w 0x103417784148063 0x353c2b982cd0a02 0x103400b403f800a 0xfc39f87870e1a) (w 0xac0188851000e 0x8ec0108217007a 0x1e001801b000a 0x1c00bc6d10755)) (q (w 0x85c01e80310b2e 0x84001801b000a 0x1c9c133825a800f 0x32bc0b440318e5e) (w 0x2ffc0c38559087a 0xc44288003087e 0xc611d80030036 0x1cdc393869d0989)))) (q (q (q (w 0x8ec001801b0086 0xc40148005000e 0x8400280030036 0x1c3558d4f000e) (w 0x8ec0214007800a 0x1d8c135809a8043 0xc1d5850113c2 0xa4404d4029824e)) (q (w 0xf600187550063 0x3a018c0310005 0xa401e40098012 0x1c55880210056) (w 0x1411d80030036 0x1400382a3001f 0x2c642178adc8043 0x1c007802117fe))) (q (q (w 0x1411d80030036 0xc015801a800f 0x1382007c0050476 0x28c206855d03e2) (w 0x1abc35986bd0d92 0x3e0c18007001e 0x3c55886b70061 0x10c002823b000e)) (q (w 0x1411d80030036 0x1c1ae83aa801f 0x86002800f0d56 0x845ff837112e5) (w 0xc00d8007001e 0xb5a003c0050476 0x1e0038037000a 0x2ec0da8d3f1271)))))) (q (q (q (q (q (w 0x6c01b858f0b2e 0x3e1d580070006 0x3c44f8501112d 0x3a003c007000a) (w 0x1600280070da2 0x15a003c14f0005 0xe4410a8007082e 0x124a003c0050006)) (q (w 0x9ac0d48a7d102a 0x84c0b580850626 0xe4011800300ae 0xe44001400f800a) (w 0x11ac28e87a08043 0x127c08084a3080a 0xa0426b8019004a 0x91c269835f0316))) (q (q (w 0x10f408d85e90022 0x7c41098b650566 0x2f6420b82cf08c2 0x84007843f0366) (w 0x1e0028003000e 0x6609e815b0251 0x15a003c005000e 0x140108003029e)) (q (w 0x140018599004b 0xae43a83aa8053 0x6c00380370052 0xe4400740078006) (w 0x94001801b000a 0xc00c801a801f 0x8ec02182d68033 0x2ec2c780030036)))) (q (q (q (w 0x1c00c800f005a 0x9ac05a4007800a 0xc4c2a586c911d6 0x15c109816b010a) (w 0xe401186bd0722 0xc00d8007000a 0xea444a83aa801f 0x2ec167816d0b1e)) (q (w 0x6c0078295005a 0x1600380050006 0x624141818104c5 0x327a003c0050006) (w 0x140018291038a 0x75c274801c801f 0x9600282b905c2 0xc540eb83f70b81))) (q (q (w 0x85c18d4029800a 0xde00282d48063 0x6fc2bf821717f1 0x214421c822d05fa) (w 0x6c00281e708ba 0x22b4027403d8006 0x14b442c81d7083e 0x80201fc0051796)) (q (w 0x26ac58a80dd04e2 0xa404683ab0616 0xca41a7803f092a 0x60c4a482171836) (w 0x6c00382af003e 0xc02b803d000a 0x10e1228124807f 0x10c00e808d0755))))) (q (q (q (q (w 0x1401e803f10ea 0x102200ec00300ae 0x7401d800f10ea 0x94c018401d800a) (w 0x4e4558805a8063 0x214421d842d0112 0x79c22e803d062a 0xc062801b000a)) (q (w 0x10e00281ec807f 0x26ac58a88d508f5 0x23405d83ab1226 0xc00d800702c6) (w 0x42003c01d0086 0x85c5228329038e 0x1c0b280351292 0x6c157801d018a))) (q (q (w 0xaa003c0050006 0xfc0038025011a 0x10ec1fa4007803a 0x59402c84750276) (w 0x94522804b1bda 0x3c202842315ae 0x314003803b052e 0x1400182af003a)) (q (w 0x2ec02e85148023 0x943d085b90946 0x3c14889470b0e 0x15bc093803b038a) (w 0x1b643cd872b000e 0xc00280110e86 0xaec0484007803a 0x11cc21681f10b82)))) (q (q (q (w 0x75c40185ff03ca 0xa0c228818105e6 0x7c001801b000a 0xc00280571272) (w 0x2a008c00503da 0x742005c21708e6 0x7c41d58a3d118e 0x4b417680cd08e6)) (q (w 0x2c35580bb0306 0xc00d8005055e 0xc02b8939003e 0x760028011000e) (w 0x31042218a5f0881 0x60c1d582cd081a 0xae18583aa804b 0x960b180070049))) (q (q (w 0xf241f784ad06c9 0x1c0c180250696 0xd604e8016804b 0x20f40668379004a) (w 0xa0c09682ed1006 0xabc00380030036 0x4600e80050022 0x20f41bc806d08e5)) (q (w 0x6c14182ed1006 0x74008800b0006 0x1415780030036 0x140f680768017) (w 0x37400a870c8023 0x142718030802b 0x79200ec0030036 0x9a42ff822d034e)))))))) (q (q (q (q (q (w 0x6c00281d70052 0xca012c1950006 0x13240f780271406 0xaf40f28453048e) (w 0x110c216885907ea 0x94037802903ae 0x7449c80030036 0x1400582af0022)) (q (w 0xd0c4f44011800e 0x24ac2e084c90576 0x140eb80030036 0x21741a6401d8052) (w 0x440f286bd0e22 0x24e400f801d085a 0x2c00281d70306 0x4600281ed000e))) (q (q (w 0x7639388d50f0d 0x1c3438a835704b5 0x1cdc1668d5c804b 0xeac70583c8804f) (w 0x60c013840d082a 0x7605d801d0176 0x22dc3a7840d1371 0x1400a8025003a)) (q (w 0x4400580070306 0x1ae4206802e8017 0xc2c35f86c90ba6 0x1c0c180050016) (w 0xc8a005c0110176 0x2c0da88970336 0xd400880bb000e 0xb4a005c0070022)))) (q (q (q (w 0xf2c2118ad709ce 0x14001820b05d2 0xc9400680088023 0xc14880108013) (w 0xeb4683852a801b 0x22a4272846b0582 0x2b5c1d582a30ae6 0x240938003080a)) (q (w 0x1c005800d0176 0xc00282968013 0x260058009001b 0x2444b825b0645) (w 0xac0058127000e 0x5c0058127000a 0x26003800b024e 0xa92005c00705ae))) (q (q (w 0xeac13e81b71c16 0x141b587e30306 0xc7c00380090006 0x4600380090fc6) (w 0x6dc15280e90725 0x240c1800b04fa 0xeaa008c011000e 0x243f180110676)) (q (w 0x243f1831f000e 0x49c0054007800e 0x1419f4007800e 0x37c08c83f08013) (w 0x8cc41f88670012 0x26001801b000a 0x1400f8117006d 0x14087400b800e))))) (q (q (w 0x15440ce81e48023 0x9c41ff857b079e 0x2c58a89ab01ba 0x6c00283ab0026) (w 0x4400480230006 0x1c0088459000e 0x1164002802a8017 0x2e00380110016)) (w 0x1c4442e8d0b05c9 0x4400587a5128e 0x260038009000a 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1053948425945301089),(1,152),(2,115),(3,1573050),(4,16644890816),(6,2040024),(7,16712081639),(8,15772475579),(12,1581089),(13,1425561),(16,1581213),(17,1491030),(22,16980123835),(28,1581239),(30,1117021915707818129),(32,16712024187),(38,9187564043224099520687),(43,102265051619472),(59,12483526800),(66,1121502421832638609),(93,2064508),(117,128655813894240),(142,8389509227),(149,106115422691473),(153,8892389116448593166450),(174,869296994409218201),(206,12550824050),(242,134154512908402),(371,8855495628299160641650),(383,1080966726651101295),(443,9297861653862831292448),(469,999534),(492,15168135282),(543,129205704024239),(560,12550750362),(574,15705358563),(674,76171476923422911161360416),(1009,15705358447),(1038,134705946517679),(1384,136905372786904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2082668 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x10fc173813315a1 0x2e001801b000a 0x6c002800f05fd 0x2c02083ab0006) (w 0x792004c0070012 0x67440e84610876 0xc00d81b3000a 0x2c23e83d88017)) (q (w 0x1e0048007000a 0x1c001815d0035 0x1c09580028013 0x84004802d0a8a) (w 0x3e00380390046 0x3ac008803d00ad 0xc00d8021001e 0x1014006400f800e))) (q (q (w 0xb417380eb06ee 0xa4c042804d00ee 0x6c0028021001e 0x1a002c0070006) (w 0x2c004c0090042 0x43f1811c8017 0x6c002800b01d6 0x2401680bb0006)) (w 0x38019000e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h59 h64 h86 h90 h95 h109 h111 h123 h125 h128 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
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
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2082668 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1191,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3632⟩,⟨Z384,(R u90 Z1421 90),(R u34 (R u18 Z2560 18) 34),Z3936⟩,⟨Z615,(R (R Z1630 u64 64) u160 160),(R u63 Z2823 63),Z4032⟩,⟨Z935,(R u34 Z1916 34),Z3113,(R Z4109 u103 103)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1234 u84 84) u86 86),Z2265,Z3765⟩,⟨(R u1 Z423 1),(R Z1468 u157 157),(R (R Z2646 u119 119) u123 123),Z3956⟩,⟨(R Z692 u142 142),(R u98 (R u65 Z1692 65) 98),Z2898,Z4050⟩,⟨(R u18 Z984 18),Z1959,Z3184,(R Z4137 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),Z1280,(R (R u109 Z2327 109) u125 125),Z3896⟩,⟨Z486,Z1504,Z2709,(R Z3975 u79 79)⟩,⟨Z779,Z1763,(R (R Z2938 u59 59) u185 185),(R Z4068 u107 107)⟩,⟨(R u18 Z1077 18),Z2026,(R (R Z3226 u125 125) u128 128),Z4159⟩⟩,⟨⟨Z308,Z1381,(R Z2381 u112 112),Z3915⟩,⟨Z546,(R u90 Z1545 90),Z2776,Z4011⟩,⟨Z796,(R u98 Z1827 98),Z2997,Z4091⟩,⟨Z1156,Z2117,Z3491,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1199,Z2226,Z3639⟩,⟨Z396,Z1427,Z2613,(R Z3940 u79 79)⟩,⟨Z621,Z1646,Z2863,Z4036⟩,⟨Z961,(R u34 Z1923 34),(R (R Z3120 u123 123) u128 128),(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),Z1251,(R (R Z2272 u107 107) u112 112),Z3799⟩,⟨(R u65 Z440 65),(R Z1473 u157 157),Z2665,Z3960⟩,⟨Z701,(R u34 (R Z1729 u2 2) 34),(R (R Z2907 u119 119) u128 128),(R Z4054 u107 107)⟩,⟨Z1032,(R (R Z1983 u47 47) u167 167),Z3196,Z4141⟩⟩,⟨⟨(R u65 Z231 65),(R u90 (R u82 Z1323 82) 90),Z2343,Z3901⟩,⟨(R u90 Z501 90),Z1514,Z2733,(R Z3979 u79 79)⟩,⟨Z783,Z1769,(R (R Z2959 u123 123) u125 125),Z4074⟩,⟨(R u18 Z1088 18),Z2053,(R u63 Z3245 63),Z4163⟩⟩,⟨⟨Z317,(R (R Z1393 u95 95) u123 123),(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z3919 u79 79)⟩,⟨(R (R Z563 u79 79) u107 107),(R u63 Z1563 63),Z2793,Z4018⟩,⟨Z817,(R u98 Z1837 98),(R u90 Z3004 90),Z4095⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2134 34),Z3498,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1205,Z2231,Z3661⟩,⟨Z400,(R u90 Z1436 90),(R (R Z2620 u59 59) u179 179),Z3945⟩,⟨(R u109 Z651 109),(R (R Z1656 u95 95) u128 128),Z2878,(R Z4041 u112 112)⟩,⟨(R (R Z965 u81 81) u84 84),(R u98 Z1938 98),(R u63 Z3126 63),(R Z4119 u107 107)⟩⟩,⟨⟨Z172,(R u90 Z1264 90),(R u111 (R u109 Z2306 109) 111),Z3847⟩,⟨(R u65 Z449 65),Z1490,Z2678,(R Z3965 u79 79)⟩,⟨Z718,(R u98 Z1735 98),Z2918,Z4060⟩,⟨Z1063,Z2014,(R (R Z3200 u64 64) u190 190),Z4149⟩⟩,⟨⟨(R u65 Z239 65),(R u90 (R u82 Z1332 82) 90),(R Z2354 u45 45),Z3905⟩,⟨Z519,Z1529,(R (R Z2748 u119 119) u125 125),Z3987⟩,⟨Z787,Z1799,Z2965,Z4078⟩,⟨Z1133,Z2067,Z3324,Z4167⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1401,Z2511,Z3925⟩,⟨Z592,(R u63 Z1571 63),(R (R Z2805 u86 86) u114 114),(R Z4022 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z3085,Z4099⟩,⟨Z1182,(R u98 Z2157 98),Z3550,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1228,Z2240,Z3726⟩,⟨Z404,Z1456,(R (R Z2641 u119 119) u123 123),(R Z3950 u107 107)⟩,⟨(R u109 Z663 109),(R u34 (R u1 Z1666 1) 34),(R (R Z2883 u64 64) u184 184),Z4046⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),(R u63 Z3139 63),(R Z4123 u107 107)⟩⟩,⟨⟨Z194,(R u90 Z1271 90),(R u111 (R u109 Z2313 109) 111),Z3866⟩,⟨Z459,(R (R Z1499 u95 95) u125 125),(R (R Z2696 u84 84) u114 114),(R (R Z3969 u79 79) u103 103)⟩,⟨Z722,Z1746,Z2929,Z4064⟩,⟨(R (R Z1070 u81 81) u86 86),Z2019,Z3221,Z4155⟩⟩,⟨⟨Z288,(R (R Z1364 u59 59) u155 155),(R u109 Z2364 109),Z3910⟩,⟨Z529,Z1536,Z2755,(R Z3999 u112 112)⟩,⟨Z791,(R u34 Z1811 34),(R Z2990 u26 26),(R Z4082 u107 107)⟩,⟨(R Z1151 u151 151),(R u109 Z2096 109),Z3417,(R Z1151 u151 151)⟩⟩,⟨⟨(R Z377 u136 136),Z1412,(R (R Z2538 u81 81) u114 114),(R Z3929 u107 107)⟩,⟨Z609,Z1617,(R u63 Z2815 63),Z4028⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u109 Z1898 109),(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z4103 u103 103) u107 107)⟩,⟨Z1187,Z2166,Z3585,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1192,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3633⟩,⟨Z387,(R u90 Z1423 90),(R u34 (R u18 Z2561 18) 34),Z3937⟩,⟨Z616,(R (R Z1631 u64 64) u160 160),(R u63 Z2824 63),Z4033⟩,⟨Z938,(R u34 Z1917 34),Z3117,(R Z4110 u103 103)⟩⟩,⟨⟨(R u65 Z126 65),Z1235,Z2269,Z3771⟩,⟨(R u1 Z426 1),(R Z1469 u157 157),Z2647,Z3957⟩,⟨(R Z693 u142 142),(R u98 (R u65 Z1694 65) 98),Z2901,Z4051⟩,⟨(R u18 Z985 18),Z1964,Z3185,(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),(R u90 (R u82 Z1316 82) 90),Z2329,(R Z3897 u79 79)⟩,⟨(R u90 Z488 90),Z1508,Z2720,(R Z3976 u79 79)⟩,⟨Z780,Z1764,Z2946,(R Z4070 u112 112)⟩,⟨(R u18 Z1081 18),Z2028,(R (R Z3227 u125 125) u128 128),Z4160⟩⟩,⟨⟨Z309,(R (R Z1389 u95 95) u123 123),Z2446,Z3916⟩,⟨(R Z559 u79 79),(R u63 Z1557 63),Z2781,Z4013⟩,⟨Z797,(R u98 Z1828 98),(R u90 Z2998 90),Z4092⟩,⟨Z1158,(R u34 Z2122 34),Z3493,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1200,Z2228,Z3641⟩,⟨Z397,Z1430,(R (R Z2615 u59 59) u179 179),Z3941⟩,⟨Z630,Z1649,Z2866,Z4037⟩,⟨Z962,(R u98 Z1932 98),(R (R Z3122 u123 123) u128 128),(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1259 u26 26),(R (R Z2274 u107 107) u112 112),Z3800⟩,⟨(R u65 Z443 65),Z1478,Z2670,(R Z3961 u79 79)⟩,⟨Z702,(R u98 Z1730 98),(R (R Z2909 u119 119) u128 128),(R Z4056 u112 112)⟩,⟨Z1037,(R (R Z1984 u47 47) u167 167),Z3197,Z4143⟩⟩,⟨⟨(R u65 Z232 65),(R u90 (R u82 Z1325 82) 90),Z2344,Z3902⟩,⟨(R Z507 u66 66),Z1515,Z2736,(R Z3980 u79 79)⟩,⟨Z784,Z1782,(R (R Z2960 u123 123) u125 125),Z4075⟩,⟨(R u18 Z1089 18),Z2056,(R (R (R u63 (R (R Z3247 u47 47) u59 59) 63) u64 64) u191 191),Z4164⟩⟩,⟨⟨Z320,Z1394,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3922⟩,⟨(R (R Z564 u79 79) u107 107),(R u63 Z1566 63),(R (R Z2801 u86 86) u114 114),Z4019⟩,⟨Z820,(R u98 Z1839 98),(R u90 Z3007 90),Z4096⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3500,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1216,Z2233,Z3670⟩,⟨Z401,Z1439,Z2623,Z3946⟩,⟨Z652,(R (R Z1657 u95 95) u128 128),(R (R Z2880 u64 64) u184 184),Z4042⟩,⟨(R (R Z966 u81 81) u84 84),(R u98 Z1942 98),(R u63 Z3128 63),(R Z4120 u107 107)⟩⟩,⟨⟨Z176,(R u90 Z1265 90),(R u109 Z2307 109),Z3848⟩,⟨(R u65 Z450 65),(R (R Z1495 u95 95) u125 125),Z2679,(R Z3966 u79 79)⟩,⟨Z719,(R u98 Z1736 98),Z2919,Z4061⟩,⟨Z1064,Z2015,(R (R Z3201 u64 64) u190 190),Z4151⟩⟩,⟨⟨Z244,(R u90 Z1337 90),(R u109 Z2361 109),(R Z3906 u103 103)⟩,⟨Z522,Z1530,(R (R Z2750 u119 119) u125 125),Z3990⟩,⟨Z788,(R u34 Z1800 34),Z2966,(R Z4079 u103 103)⟩,⟨Z1136,Z2068,Z3325,Z1136⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1403,Z2513,Z3926⟩,⟨Z596,(R u63 Z1572 63),(R u63 Z2808 63),(R Z4023 u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1877 u45 45),Z3087,Z4100⟩,⟨Z1184,(R u98 Z2158 98),Z3553,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1229 u84 84) u86 86),Z2241,Z3745⟩,⟨Z405,Z1457,(R (R Z2642 u119 119) u123 123),(R Z3952 u112 112)⟩,⟨(R u109 Z664 109),(R u34 (R u1 Z1668 1) 34),(R (R Z2884 u64 64) u184 184),Z4047⟩,⟨(R u18 Z974 18),(R u98 Z1949 98),(R Z3149 u45 45),(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z199 1),Z1273,(R u111 (R u109 Z2315 109) 111),Z3868⟩,⟨Z472,Z1500,(R (R Z2697 u84 84) u114 114),(R (R Z3970 u79 79) u107 107)⟩,⟨Z723,Z1751,Z2931,Z4065⟩,⟨(R (R Z1072 u81 81) u86 86),Z2020,Z3223,Z4156⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1366 u59 59) u155 155),(R u109 Z2365 109),Z3912⟩,⟨Z530,(R u90 Z1538 90),Z2767,Z4005⟩,⟨Z792,(R u34 Z1813 34),Z2992,(R Z4085 u112 112)⟩,⟨(R Z1153 u151 151),(R u109 Z2097 109),Z3420,(R Z1153 u151 151)⟩⟩,⟨⟨(R Z378 u136 136),Z1413,(R (R Z2539 u81 81) u114 114),(R Z3931 u112 112)⟩,⟨Z612,Z1623,(R u63 Z2817 63),Z4029⟩,⟨Z917,(R Z1901 u103 103),(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R Z4105 u103 103) u112 112)⟩,⟨Z1188,Z2179,Z3586,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1196,Z2223,Z3635⟩,⟨Z388,(R u90 Z1424 90),Z2594,Z3938⟩,⟨Z617,Z1643,(R u63 Z2826 63),Z4034⟩,⟨Z940,(R u34 Z1918 34),(R (R Z3118 u123 123) u128 128),(R Z4111 u103 103)⟩⟩,⟨⟨(R u65 Z127 65),Z1247,(R (R Z2270 u107 107) u112 112),Z3774⟩,⟨(R u65 Z434 65),(R Z1470 u157 157),Z2652,Z3958⟩,⟨(R Z694 u142 142),(R u98 (R u65 Z1695 65) 98),Z2904,Z4052⟩,⟨Z1023,(R (R Z1979 u47 47) u167 167),Z3187,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z226 65),(R u90 (R u82 Z1319 82) 90),Z2341,Z3898⟩,⟨(R u90 Z497 90),Z1509,(R Z2722 u181 181),(R Z3977 u79 79)⟩,⟨Z781,Z1765,Z2947,Z4071⟩,⟨(R u18 Z1083 18),Z2029,(R u63 Z3238 63),Z4161⟩⟩,⟨⟨Z310,(R (R Z1390 u95 95) u123 123),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3917⟩,⟨(R (R Z560 u79 79) u107 107),(R u63 Z1560 63),Z2782,Z4015⟩,⟨Z814,(R u98 Z1829 98),(R u90 Z3001 90),Z4093⟩,⟨Z1161,(R u34 Z2128 34),Z3495,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1201,Z2229,Z3642⟩,⟨Z398,(R u90 Z1432 90),(R (R Z2616 u59 59) u179 179),Z3943⟩,⟨Z632,(R (R Z1654 u95 95) u128 128),Z2869,(R Z4038 u103 103)⟩,⟨Z963,(R u98 Z1936 98),(R Z3123 u128 128),(R Z4116 u107 107)⟩⟩,⟨⟨Z139,(R Z1260 u26 26),(R u111 (R u109 Z2303 109) 111),Z3816⟩,⟨(R u65 Z446 65),Z1479,Z2671,(R Z3963 u79 79)⟩,⟨Z710,(R u98 Z1731 98),(R (R Z2910 u119 119) u128 128),Z4057⟩,⟨Z1038,Z2011,(R (R Z3198 u64 64) u190 190),Z4145⟩⟩,⟨⟨(R u65 Z233 65),(R u90 (R u82 Z1329 82) 90),Z2345,Z3903⟩,⟨Z512,Z1516,Z2745,Z3983⟩,⟨Z785,(R (R Z1793 u103 103) u107 107),(R (R Z2961 u123 123) u125 125),Z4076⟩,⟨(R u18 Z1093 18),(R (R Z2059 u103 103) u112 112),Z3317,Z4165⟩⟩,⟨⟨Z329,Z1399,Z2488,Z3923⟩,⟨Z565,(R u63 Z1568 63),(R (R Z2802 u86 86) u114 114),Z4020⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1841 98),(R u90 Z3010 90),Z4097⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3506,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1217,Z2235,Z3697⟩,⟨Z402,Z1447,Z2624,Z3948⟩,⟨(R u109 Z653 109),Z1659,(R (R Z2881 u64 64) u184 184),Z4044⟩,⟨(R (R Z967 u81 81) u84 84),(R u98 Z1943 98),(R u63 Z3135 63),(R Z4121 u107 107)⟩⟩,⟨⟨Z185,(R u90 Z1267 90),(R u109 Z2309 109),Z3849⟩,⟨(R u65 Z452 65),(R (R Z1496 u95 95) u125 125),Z2681,(R Z3967 u79 79)⟩,⟨Z720,(R u98 Z1739 98),Z2921,Z4062⟩,⟨Z1065,Z2016,(R (R Z3203 u64 64) u190 190),Z4153⟩⟩,⟨⟨Z249,Z1341,(R u109 Z2362 109),(R Z3907 u107 107)⟩,⟨Z524,(R u90 Z1532 90),(R (R Z2752 u119 119) u125 125),(R Z3993 u103 103)⟩,⟨Z789,(R u34 Z1801 34),Z2968,(R Z4080 u103 103)⟩,⟨Z1142,Z2080,Z3327,Z1142⟩⟩,⟨⟨Z353,Z1404,Z2525,Z3927⟩,⟨Z598,(R u63 Z1573 63),(R u63 Z2811 63),(R Z4025 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z1886 109),Z3091,Z4101⟩,⟨Z1185,(R u98 Z2160 98),Z3559,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1230 u84 84) u86 86),Z2242,Z3747⟩,⟨Z406,Z1465,(R Z2643 u119 119),Z3953⟩,⟨(R Z665 u79 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2885 u64 64) u184 184),Z4048⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),Z3177,(R Z4135 u112 112)⟩⟩,⟨⟨(R u1 Z207 1),Z1274,(R u111 (R u109 Z2317 109) 111),Z3871⟩,⟨(R (R Z483 u2 2) u26 26),Z1502,(R (R Z2699 u84 84) u114 114),(R (R Z3972 u79 79) u112 112)⟩,⟨Z777,Z1754,(R (R Z2933 u59 59) u185 185),Z4066⟩,⟨(R (R Z1074 u81 81) u86 86),Z2021,(R (R Z3224 u125 125) u128 128),Z4157⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1367 u59 59) u155 155),Z2374,Z3913⟩,⟨Z531,(R u90 Z1539 90),Z2768,Z4007⟩,⟨Z793,(R u34 Z1814 34),Z2994,(R Z4086 u112 112)⟩,⟨(R Z1154 u151 151),(R u109 Z2109 109),Z3488,(R Z1154 u151 151)⟩⟩,⟨⟨Z380,(R Z1418 u26 26),(R u34 (R u18 Z2551 18) 34),Z3934⟩,⟨Z613,(R (R Z1628 u64 64) u160 160),(R u63 Z2820 63),Z4030⟩,⟨Z922,Z1905,(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4106 u103 103)⟩,⟨Z1189,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3587,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1197,Z2224,Z3637⟩,⟨Z391,Z1426,Z2604,Z3939⟩,⟨Z618,Z1644,Z2859,Z4035⟩,⟨Z960,(R u34 Z1922 34),(R (R Z3119 u123 123) u128 128),(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z128 65),Z1248,(R (R Z2271 u107 107) u112 112),Z3794⟩,⟨(R u65 Z437 65),(R Z1471 u157 157),Z2664,Z3959⟩,⟨(R Z695 u142 142),(R u34 Z1720 34),(R (R Z2906 u119 119) u128 128),(R Z4053 u103 103)⟩,⟨Z1025,(R (R Z1982 u47 47) u167 167),Z3194,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),(R u90 (R u82 Z1322 82) 90),Z2342,Z3900⟩,⟨Z498,Z1510,Z2732,(R Z3978 u79 79)⟩,⟨Z782,Z1766,Z2958,Z4073⟩,⟨(R u18 Z1087 18),Z2031,(R u63 Z3240 63),Z4162⟩⟩,⟨⟨Z314,(R (R Z1392 u95 95) u123 123),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3918⟩,⟨(R (R Z561 u79 79) u107 107),(R u63 Z1562 63),Z2787,Z4017⟩,⟨Z815,(R u98 Z1836 98),Z3003,Z4094⟩,⟨Z1167,(R u34 Z2131 34),Z3496,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1202,Z2230,Z3644⟩,⟨Z399,(R u90 Z1433 90),(R (R Z2619 u59 59) u179 179),Z3944⟩,⟨Z650,(R (R Z1655 u95 95) u128 128),Z2875,(R Z4039 u107 107)⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z1937 98),(R u63 Z3125 63),(R Z4118 u107 107)⟩⟩,⟨⟨Z146,(R u90 Z1262 90),(R u111 (R u109 Z2304 109) 111),Z3823⟩,⟨(R u65 Z447 65),Z1481,Z2673,(R Z3964 u79 79)⟩,⟨Z713,(R u98 Z1732 98),Z2912,Z4059⟩,⟨Z1046,Z2013,(R (R Z3199 u64 64) u190 190),Z4147⟩⟩,⟨⟨(R u65 Z237 65),(R u90 (R u82 Z1331 82) 90),Z2348,Z3904⟩,⟨Z518,(R u90 Z1527 90),(R (R Z2747 u119 119) u125 125),Z3985⟩,⟨Z786,(R (R Z1794 u103 103) u107 107),(R (R Z2964 u123 123) u125 125),Z4077⟩,⟨Z1129,Z2064,Z3318,Z4166⟩⟩,⟨⟨Z332,Z1400,Z2499,Z3924⟩,⟨(R Z587 u140 140),(R u63 Z1569 63),(R (R Z2804 u86 86) u114 114),Z4021⟩,⟨(R (R Z827 u79 79) u112 112),Z1850,Z3071,Z4098⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3521,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1218,Z2236,Z3703⟩,⟨Z403,Z1454,Z2630,(R Z3949 u103 103)⟩,⟨(R u109 Z654 109),(R u34 (R u1 Z1663 1) 34),(R Z2882 u184 184),Z4045⟩,⟨(R u18 Z971 18),(R u98 Z1944 98),(R u63 Z3137 63),(R Z4122 u107 107)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u90 Z1268 90),(R u109 Z2311 109),Z3854⟩,⟨Z455,(R (R Z1497 u95 95) u125 125),Z2690,(R Z3968 u79 79)⟩,⟨Z721,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2922,Z4063⟩,⟨Z1069,Z2018,Z3220,Z4154⟩⟩,⟨⟨Z275,(R (R Z1363 u59 59) u155 155),(R u109 Z2363 109),(R Z3909 u112 112)⟩,⟨Z525,(R u90 Z1533 90),Z2753,(R Z3995 u107 107)⟩,⟨Z790,(R u34 Z1802 34),(R Z2989 u26 26),(R Z4081 u107 107)⟩,⟨(R Z1150 u151 151),(R Z2089 u45 45),Z3328,(R Z1150 u151 151)⟩⟩,⟨⟨Z369,Z1411,(R (R Z2537 u81 81) u114 114),(R Z3928 u103 103)⟩,⟨Z600,Z1606,(R u63 Z2814 63),Z4026⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z1887 109),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4102⟩,⟨Z1186,(R u98 Z2161 98),Z3582,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1231 u84 84) u86 86),Z2247,Z3756⟩,⟨(R u1 Z421 1),Z1466,(R (R Z2645 u119 119) u123 123),Z3955⟩,⟨Z671,(R u98 (R u65 Z1689 65) 98),Z2897,Z4049⟩,⟨(R u18 Z983 18),Z1955,Z3183,(R Z4136 u112 112)⟩⟩,⟨⟨(R u1 Z211 1),Z1277,(R u109 Z2320 109),Z3895⟩,⟨(R (R Z484 u2 2) u26 26),Z1503,Z2700,(R Z3973 u79 79)⟩,⟨Z778,Z1755,(R (R Z2934 u59 59) u185 185),(R Z4067 u103 103)⟩,⟨(R Z1075 u81 81),Z2025,(R (R Z3225 u125 125) u128 128),Z4158⟩⟩,⟨⟨Z300,Z1375,Z2375,Z3914⟩,⟨Z541,Z1542,Z2773,Z4009⟩,⟨Z795,(R u98 Z1826 98),(R u90 Z2995 90),Z4089⟩,⟨(R Z1155 u151 151),(R Z2114 u107 107),Z3489,(R Z1155 u151 151)⟩⟩,⟨⟨Z381,(R Z1420 u26 26),(R u34 (R u18 Z2557 18) 34),Z3935⟩,⟨Z614,(R (R Z1629 u64 64) u160 160),(R u63 Z2821 63),Z4031⟩,⟨Z934,(R u34 Z1910 34),Z3111,(R Z4108 u103 103)⟩,⟨Z1190,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3613,Z1190⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
