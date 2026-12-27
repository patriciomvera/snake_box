import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 16443154611) (lf 194620672491619) (lf 1917034)) (node (lf 47830836387863) (lf 516143) (lf 134706483716307) (lf 47830836387863)) (node (lf 87421577519247) (lf 15906480269) (lf 3309861) (lf 87421577519247)) (node (lf 129205167055019) (lf 119311441748167) (lf 113260301500446) (lf 129205167055019))) (node (node (lf 112710479126669) (lf 101167352135830) (lf 1044962122311188646) (lf 112710479126669)) (node (lf 3246879176145877778440) (lf 47834058006599) (lf 8121147447) (lf 3246879176145877778440)) (node (lf 2214830097) (lf 114363102478478) (lf 3244369) (lf 2214830097)) (node (lf 61026184060943) (lf 103972048106303450790821912) (lf 136351119769646) (lf 61026184060943))) (node (node (lf 113811198713999) (lf 136901614182553) (lf 129758144512202) (lf 113811198713999)) (node (lf 50031738724379) (lf 14564270279) (lf 16712016089) (lf 50031738724379)) (node (lf 1482921) (lf 132505178546321) (lf 117657408552976) (lf 1482921)) (node (lf 3288719377) (lf 4501428942933745811482) (lf 128655343566906) (lf 3288719377))) (node (node (lf 1269909) (lf 846779546229620890) (lf 7449960495) (lf 1269909)) (node (lf 103914654638229) (lf 129207314784459) (lf 974943) (lf 103914654638229)) (node (lf 11879653543) (lf 6241820693) (lf 131951596797976) (lf 11879653543)) (node (lf 1378133375436881971) (lf 121510263619740) (lf 133055269191766) (lf 1378133375436881971)))) (node (node (node (lf 4764852231) (lf 12685058197) (lf 16242229475) (lf 1982578)) (node (lf 47832447049751) (lf 4228309023) (lf 134156727763122) (lf 47832447049751)) (node (lf 87971601760398) (lf 44535523139599) (lf 3211569) (lf 87971601760398)) (node (lf 4094009387) (lf 118761685926038) (lf 128653464518686) (lf 4094009387))) (node (node (lf 1171471) (lf 3825655833) (lf 66528037642343) (lf 1171471)) (node (lf 119309428007061) (lf 118211393167559) (lf 7986798679) (lf 119309428007061)) (node (lf 2214797329) (lf 5436465225) (lf 3309923) (lf 2214797329)) (node (lf 4058562945784431820814) (lf 119311441666201) (lf 117659958689846) (lf 4058562945784431820814))) (node (node (lf 113261375783055) (lf 1116994424494424216) (lf 129207784521898) (lf 113261375783055)) (node (lf 10671595675) (lf 15638077641) (lf 1121530463204868280) (lf 10671595675)) (node (lf 56628540203047) (lf 50033618231379) (lf 131951059927056) (lf 56628540203047)) (node (lf 7583703057) (lf 120960977617050) (lf 1523770) (lf 7583703057))) (node (node (lf 1728663) (lf 102816283967642) (lf 1974385) (lf 1728663)) (node (lf 6936696433977169445004) (lf 128657491853515) (lf 778303) (lf 6936696433977169445004)) (node (lf 12416589993) (lf 14832836821) (lf 100066027552796) (lf 12416589993)) (node (lf 12282405043) (lf 778271) (lf 128657491050586) (lf 12282405043)))) (node (node (node (lf 110511187435657) (lf 65424767508503) (lf 4353927054535982596134) (lf 110511187435657)) (node (lf 100615985504407) (lf 34088887386144) (lf 136905641320661) (lf 100615985504407)) (node (lf 2214846493) (lf 4058707078566841499718) (lf 3178821) (lf 2214846493)) (node (lf 12685025453) (lf 5973401685) (lf 1294366) (lf 12685025453))) (node (node (lf 43432789811215) (lf 8120639529) (lf 136904835915977) (lf 43432789811215)) (node (lf 7969714099905612644488) (lf 117661570236615) (lf 66528440164409) (lf 7969714099905612644488)) (node (lf 88521357631633) (lf 7583965201) (lf 3219847) (lf 88521357631633)) (node (lf 96218744414351) (lf 1117012018962530504) (lf 131953610063926) (lf 96218744414351))) (node (node (lf 114910844559501) (lf 67624059232299) (lf 130307833036972) (lf 114910844559501)) (node (lf 14698127515) (lf 1663051) (lf 8255266907) (lf 14698127515)) (node (lf 127005875314855) (lf 14430150867) (lf 86871619387416) (lf 127005875314855)) (node (lf 97318524493969) (lf 6241869909) (lf 128656685744206) (lf 97318524493969))) (node (node (lf 945853788618670228) (lf 4094124061) (lf 16175145169) (lf 945853788618670228)) (node (lf 1302559) (lf 6241787981) (lf 3162371) (lf 1302559)) (node (lf 8560118009301034123400) (lf 1761367) (lf 126454307012636) (lf 8560118009301034123400)) (node (lf 12550856883) (lf 6376054863) (lf 1785946) (lf 12550856883)))) (node (node (node (lf 2885804043) (lf 4353710854812276670486) (lf 128108608413863) (lf 2885804043)) (node (lf 14429708439) (lf 1745097) (lf 136355885252788) (lf 14429708439)) (node (lf 2214846481) (lf 114912858300615) (lf 3162439) (lf 2214846481)) (node (lf 15906218125) (lf 5973385241) (lf 119858445107246) (lf 15906218125))) (node (node (lf 25840603750407) (lf 101717107875993) (lf 1925227) (lf 25840603750407)) (node (lf 7969822190145161560200) (lf 5436416071) (lf 16712114409) (lf 7969822190145161560200)) (node (lf 88521290514576) (lf 132505178595529) (lf 95667175669776) (lf 88521290514576)) (node (lf 96218677297294) (lf 51133398212635) (lf 113262180548666) (lf 96218677297294))) (node (node (lf 7674638256168252850316) (lf 4501284809600976371738) (lf 7584211023) (lf 7674638256168252850316)) (node (lf 120409073901723) (lf 12175328513094859710474) (lf 1007727) (lf 120409073901723)) (node (lf 126456052383911) (lf 133605361377491) (lf 117657945423896) (lf 126456052383911)) (node (lf 132503030800529) (lf 121510733389981) (lf 119861129461846) (lf 132503030800529))) (node (node (lf 99516339658901) (lf 103916332548268) (lf 64329148424243) (lf 99516339658901)) (node (lf 3468267126628559273998) (lf 13758980237) (lf 3350935) (lf 3468267126628559273998)) (node (lf 10994736874783114616842) (lf 4353854988144777773126) (lf 1277980) (lf 10994736874783114616842)) (node (lf 3825639475) (lf 51683221176352) (lf 136354877866086) (lf 3825639475))))) (node (node (node (node (lf 1006706695) (lf 12685090997) (lf 194621209395299) (lf 136355548954736)) (node (lf 47832447000599) (lf 516127) (lf 133605898215603) (lf 47832447000599)) (node (lf 720663361889681550) (lf 8707854109071898132620) (lf 3326245) (lf 720663361889681550)) (node (lf 102266259734699) (lf 119311441649815) (lf 117658348077086) (lf 102266259734699))) (node (node (lf 112711552868493) (lf 101167352037526) (lf 127558852591782) (lf 112711552868493)) (node (lf 101715094462613) (lf 56630687948871) (lf 7986896999) (lf 101715094462613)) (node (lf 2214830097) (lf 114363102445710) (lf 3342675) (lf 2214830097)) (node (lf 61026049777679) (lf 136903762043093) (lf 1425454) (lf 61026049777679))) (node (node (lf 113811198828687) (lf 1116994424628740264) (lf 129758144512170) (lf 113811198828687)) (node (lf 32437673615371) (lf 15638012103) (lf 16712016057) (lf 32437673615371)) (node (lf 1482925) (lf 941365585509941392) (lf 119856431841296) (lf 1482925)) (node (lf 7583703087) (lf 4501428942383386017818) (lf 131953878499386) (lf 7583703087))) (node (node (lf 1728661) (lf 103366643826858) (lf 7449927759) (lf 1728661)) (node (lf 121508719763613) (lf 129207314800843) (lf 974911) (lf 121508719763613)) (node (lf 12416524455) (lf 14564368595) (lf 136349643374616) (lf 12416524455)) (node (lf 1378164161762459699) (lf 778331) (lf 136353804124246) (lf 1378164161762459699)))) (node (node (node (lf 2617434119) (lf 16443220149) (lf 16242262243) (lf 2031736)) (node (lf 10671562903) (lf 4228243487) (lf 133605831098546) (lf 10671562903)) (node (lf 87421510402190) (lf 44535523106831) (lf 3309875) (lf 87421510402190)) (node (lf 11879686315) (lf 118761685827734) (lf 131951999451166) (lf 11879686315))) (node (node (lf 17043571204107) (lf 8120639543) (lf 66527500755017) (lf 17043571204107)) (node (lf 119309428072601) (lf 127007486189767) (lf 7986798647) (lf 119309428072601)) (node (lf 270361) (lf 7583965263) (lf 3342691) (lf 270361)) (node (lf 4058562945234340462606) (lf 136903762043033) (lf 119858981978166) (lf 4058562945234340462606))) (node (node (lf 1187857) (lf 1531963) (lf 132507057873101) (lf 1187857)) (node (lf 102815008792731) (lf 14027399305) (lf 8255332459) (lf 102815008792731)) (node (lf 10847144912192706764806) (lf 63228026216531) (lf 136349106503696) (lf 10847144912192706764806)) (node (lf 91882494582086001678942224) (lf 120960977551514) (lf 117661569302606) (lf 91882494582086001678942224))) (node (node (lf 1466523) (lf 1548349) (lf 62129856716849) (lf 1466523)) (node (lf 8117288054694580748428) (lf 128657491869899) (lf 549504033107984446) (lf 8117288054694580748428)) (node (lf 15637815465) (lf 16443449557) (lf 102265050841116) (lf 15637815465)) (node (lf 12550840499) (lf 6376087639) (lf 131956025983066) (lf 12550840499)))) (node (node (node (lf 109962438246537) (lf 4353710855362368127014) (lf 4353927053985891008550) (lf 109962438246537)) (node (lf 118208171548823) (lf 34088618950688) (lf 136905641320629) (lf 118208171548823)) (node (lf 2214846489) (lf 4058707078566841499662) (lf 3195205) (lf 2214846489)) (node (lf 15906250925) (lf 5973401673) (lf 100067235512366) (lf 15906250925))) (node (node (lf 43433863553039) (lf 8120639513) (lf 136904835915945) (lf 43433863553039)) (node (lf 7969822190145161576596) (lf 126457663258823) (lf 545000433883349048) (lf 7969822190145161576596)) (node (lf 88521357598865) (lf 101553901283135817486237712) (lf 83572547584016) (lf 88521357598865)) (node (lf 96768768688294) (lf 977398781112287384) (lf 133053121708086) (lf 96768768688294))) (node (node (lf 114910844690577) (lf 67624059232283) (lf 131957301805228) (lf 114910844690577)) (node (lf 120409073885339) (lf 50033081294923) (lf 8255266875) (lf 120409073885339)) (node (lf 127005875364007) (lf 133605361361107) (lf 100065759117336) (lf 127005875364007)) (node (lf 132503030849705) (lf 6241869901) (lf 131955220676686) (lf 132503030849705))) (node (node (lf 10537345173) (lf 4094009373) (lf 16175145137) (lf 10537345173)) (node (lf 17044242358287) (lf 14027432139) (lf 3187075) (lf 17044242358287)) (node (lf 1400875) (lf 48934106587159) (lf 128653330300956) (lf 1400875)) (node (lf 133603213631667) (lf 6376054815) (lf 128658296356966) (lf 133603213631667)))) (node (node (node (lf 5033287691) (lf 101717107957927) (lf 127008828350631) (lf 5033287691)) (node (lf 14429905047) (lf 1745101) (lf 8121147507) (lf 14429905047)) (node (lf 270367) (lf 114912858300559) (lf 3342663) (lf 270367)) (node (lf 1433647) (lf 8120901705) (lf 126455514972206) (lf 1433647))) (node (node (lf 43433863667727) (lf 136901614297257) (lf 4501501008774590709802) (lf 43433863667727)) (node (lf 1269787) (lf 5973286983) (lf 16712114393) (lf 1269787)) (node (lf 88521156264080) (lf 114912858284177) (lf 100065222246416) (lf 88521156264080)) (node (lf 1450033) (lf 67626206978075) (lf 117660227125306) (lf 1450033))) (node (node (lf 7674638256168252850312) (lf 103916399648939) (lf 7584210991) (lf 7674638256168252850312)) (node (lf 14698373275) (lf 12175328519691929477130) (lf 1007711) (lf 14698373275)) (node (lf 1384489) (lf 14698602707) (lf 119856968712216) (lf 1384489)) (node (lf 1080961228892078224) (lf 121510666338508) (lf 126458199326806) (lf 1080961228892078224))) (node (node (lf 954862087519273109) (lf 103915929829532) (lf 4501537042520553046098) (lf 954862087519273109)) (node (lf 3468267126078467915790) (lf 14832771277) (lf 3178789) (lf 3468267126078467915790)) (node (lf 102816082665643) (lf 4353854988144777773078) (lf 95668115193886) (lf 102816082665643)) (node (lf 4094107701) (lf 51682952740896) (lf 1884262) (lf 4094107701))))) (node (node (node (node (lf 1543626759) (lf 12416622741) (lf 133606435250403) (lf 1966192)) (node (lf 30238650327047) (lf 4228341791) (lf 134156727894226) (lf 30238650327047)) (node (lf 87971601793174) (lf 1695823) (lf 3162407) (lf 87971601793174)) (node (lf 128654538801323) (lf 118211661586583) (lf 119857371365406) (lf 128654538801323))) (node (node (lf 94568470151309) (lf 100617260679318) (lf 127008761233574) (lf 94568470151309)) (node (lf 119307817394327) (lf 56630151012359) (lf 7986896983) (lf 119307817394327)) (node (lf 270365) (lf 113813011087502) (lf 3211609) (lf 270365)) (node (lf 4058562945784431853606) (lf 119311441764505) (lf 102266795671606) (lf 4058562945784431853606))) (node (node (lf 95668115996815) (lf 1116994424628740248) (lf 1062978719843958954) (lf 95668115996815)) (node (lf 50029859659787) (lf 13490512009) (lf 16711884985) (lf 50029859659787)) (node (lf 12081004712) (lf 1080978823225868432) (lf 126453501706256) (lf 12081004712)) (node (lf 3288702993) (lf 121510733439179) (lf 133053390143546) (lf 3288702993))) (node (node (lf 1269911) (lf 103366643826842) (lf 7449927727) (lf 1269911)) (node (lf 121508719730837) (lf 119860593524939) (lf 909407) (lf 121508719730837)) (node (lf 11342766217) (lf 14832804051) (lf 1245208) (lf 11342766217)) (node (lf 1378164162030895155) (lf 778327) (lf 1753174) (lf 1378164162030895155)))) (node (node (node (lf 4764917767) (lf 9002857885867424759956) (lf 1892455) (lf 4764917767)) (node (lf 12282175639) (lf 34088887451696) (lf 2007157) (lf 12282175639)) (node (lf 1318945) (lf 61028331806735) (lf 3326259) (lf 1318945)) (node (lf 12684992683) (lf 118211594469526) (lf 133051511095326) (lf 12684992683))) (node (node (lf 43431850270727) (lf 66524279136281) (lf 132506789404873) (lf 43431850270727)) (node (lf 119309428007049) (lf 127008023060679) (lf 7986667575) (lf 119309428007049)) (node (lf 270353) (lf 5436465169) (lf 3252619) (lf 270353)) (node (lf 97318524510375) (lf 136903762026649) (lf 126456051843126) (lf 97318524510375))) (node (node (lf 88520417992841) (lf 67624059232307) (lf 132507057873069) (lf 88520417992841)) (node (lf 120407194837147) (lf 15638143177) (lf 8255332443) (lf 120407194837147)) (node (lf 100617059377319) (lf 1522279351986061395) (lf 1179664) (lf 100617059377319)) (node (lf 97318524526737) (lf 120410617757850) (lf 119860592590926) (lf 97318524526737))) (node (node (lf 1728667) (lf 4094124085) (lf 16175177961) (lf 1728667)) (node (lf 8117414157133615939732) (lf 5436448843) (lf 2040049) (lf 8117414157133615939732)) (node (lf 12416524425) (lf 14564368533) (lf 113260167282716) (lf 12416524425)) (node (lf 133603213615283) (lf 6376087631) (lf 133055537627226) (lf 133603213615283)))) (node (node (node (lf 109962438312073) (lf 4353710855362368126998) (lf 128108608643271) (lf 109962438312073)) (node (lf 118209782161559) (lf 178126521466952) (lf 134706483601589) (lf 118209782161559)) (node (lf 2214846489) (lf 4058707078566841466894) (lf 3227973) (lf 2214846489)) (node (lf 12684992653) (lf 8120901719) (lf 102266258800686) (lf 12684992653))) (node (node (lf 25840603750411) (lf 101717107974297) (lf 1117020816129196200) (lf 25840603750411)) (node (lf 7969822186296669536392) (lf 126458200129735) (lf 545000433883217976) (lf 7969822186296669536392)) (node (lf 88521223381137) (lf 132505178595533) (lf 85771570872336) (lf 88521223381137)) (node (lf 96768768688270) (lf 1117012018828214424) (lf 136351656640566) (lf 96768768688270))) (node (node (lf 6493974569610265067656) (lf 4501284810151336230938) (lf 7584211051) (lf 6493974569610265067656)) (node (lf 12550660251) (lf 58829979639883) (lf 8255135803) (lf 12550660251)) (node (lf 100067236446375) (lf 14698586323) (lf 102264782405656) (lf 100067236446375)) (node (lf 132503030849681) (lf 6241869853) (lf 136353267253326) (lf 132503030849681))) (node (node (lf 14295441557) (lf 103916399665309) (lf 1085497268139327664) (lf 14295441557)) (node (lf 3468267126628559306774) (lf 14832738507) (lf 3293443) (lf 3468267126628559306774)) (node (lf 58827831877675) (lf 48934106488855) (lf 131951865233436) (lf 58827831877675)) (node (lf 16308953267) (lf 6375989279) (lf 131956831289446) (lf 16308953267)))) (node (node (node (lf 2885902347) (lf 101717107859607) (lf 127558852821190) (lf 2885902347)) (node (lf 118209782210711) (lf 14228750536) (lf 8121147495) (lf 118209782210711)) (node (lf 2214830105) (lf 113813078204559) (lf 3162443) (lf 2214830105)) (node (lf 26941189316623) (lf 5973286937) (lf 128654538260526) (lf 26941189316623))) (node (node (lf 96217938927759) (lf 136901614297241) (lf 130307900334251) (lf 96217938927759)) (node (lf 32437673631771) (lf 5436416009) (lf 16712114361) (lf 32437673631771)) (node (lf 160532187676712) (lf 132505178595473) (lf 102264245534736) (lf 160532187676712)) (node (lf 3288719405) (lf 4501428942933745877066) (lf 119859250413626) (lf 3288719405))) (node (node (lf 7674638256168252833928) (lf 103916399583387) (lf 7449960551) (lf 7674638256168252833928)) (node (lf 121506840682651) (lf 120410416455883) (lf 1007679) (lf 121506840682651)) (node (lf 3288670247) (lf 16309215443) (lf 126454038577176) (lf 3288670247)) (node (lf 1466419) (lf 121510666338460) (lf 128657222615126) (lf 1466419))) (node (node (lf 1237015) (lf 516155) (lf 4501537042520553046066) (lf 1237015)) (node (lf 88521357615247) (lf 15906513101) (lf 3195173) (lf 88521357615247)) (node (lf 129204361732267) (lf 4353854988144777674774) (lf 100066161770526) (lf 129204361732267)) (node (lf 12416622771) (lf 1859683) (lf 131957099724906) (lf 12416622771))))) (node (node (node (node (lf 2617368583) (lf 16443187381) (lf 15705358563) (lf 136355683172466)) (node (lf 47830836371463) (lf 4228309039) (lf 134156727894194) (lf 47830836371463)) (node (lf 87971601793166) (lf 61028331806795) (lf 3244331) (lf 87971601793166)) (node (lf 128655344107691) (lf 118761685926086) (lf 126454441230366) (lf 128655344107691))) (node (node (lf 112161730035853) (lf 1515577) (lf 1908841) (lf 112161730035853)) (node (lf 119307817394325) (lf 12027736546106405347334) (lf 7986896951) (lf 119307817394325)) (node (lf 2214797329) (lf 1712209) (lf 3318163) (lf 2214797329)) (node (lf 4058562945784431853582) (lf 136903762043081) (lf 113261912113206) (lf 4058562945784431853582))) (node (node (lf 113260302041231) (lf 1116994424628641944) (lf 129758144315562) (lf 113260302041231)) (node (lf 50031738740763) (lf 14564335817) (lf 136904835801273) (lf 50031738740763)) (node (lf 1368103) (lf 1728595) (lf 128652524994576) (lf 1368103)) (node (lf 3288670225) (lf 120960977617098) (lf 136351925076026) (lf 3288670225))) (node (node (lf 1466519) (lf 103366643761306) (lf 7449731119) (lf 1466519)) (node (lf 121508719730829) (lf 128656686547147) (lf 909375) (lf 121508719730829)) (node (lf 15637749927) (lf 16443416787) (lf 86871887822876) (lf 15637749927)) (node (lf 102816619602099) (lf 778319) (lf 126458467762266) (lf 102816619602099)))) (node (node (node (lf 92919001391241) (lf 1499191) (lf 4353927054535982596166) (lf 92919001391241)) (node (lf 14429659287) (lf 34088887451680) (lf 66528306159669) (lf 14429659287)) (node (lf 2214846493) (lf 61028197556239) (lf 3350935) (lf 2214846493)) (node (lf 15906218155) (lf 1777753) (lf 136350046027806) (lf 15906218155))) (node (node (lf 25840603766799) (lf 8120639541) (lf 132506789404841) (lf 25840603766799)) (node (lf 6789122479188201341064) (lf 127008023109831) (lf 2039929) (lf 6789122479188201341064)) (node (lf 88521357631641) (lf 7583965257) (lf 3187075) (lf 88521357631641)) (node (lf 97318524477583) (lf 136903761928345) (lf 128655075131446) (lf 97318524477583))) (node (node (lf 114908697059465) (lf 33539064422427) (lf 130307900154029) (lf 114908697059465)) (node (lf 12550643867) (lf 14564270217) (lf 8255332411) (lf 12550643867)) (node (lf 127005338443943) (lf 133605092925651) (lf 85772107743256) (lf 127005338443943)) (node (lf 132503030849709) (lf 1810525) (lf 126457662455886) (lf 132503030849709))) (node (node (lf 1728691) (lf 4094124077) (lf 16175177905) (lf 1728691)) (node (lf 8117414157133615939724) (lf 6241755211) (lf 2031856) (lf 8117414157133615939724)) (node (lf 15637881001) (lf 16443482325) (lf 119857237147676) (lf 15637881001)) (node (lf 16308936883) (lf 6376087583) (lf 136354072559706) (lf 16308936883)))) (node (node (node (lf 1812062219) (lf 4353710855362368028694) (lf 128108608643239) (lf 1812062219)) (node (lf 12282224791) (lf 1679561) (lf 134706416484532) (lf 12282224791)) (node (lf 2214846481) (lf 4058707078016750108686) (lf 3342661) (lf 2214846481)) (node (lf 15906349229) (lf 5973401625) (lf 117659421818926) (lf 15906349229))) (node (node (lf 43432789794827) (lf 136901614297269) (lf 1117024664621220008) (lf 43432789794827)) (node (lf 7969822190145161576584) (lf 1646665) (lf 545000433077911608) (lf 7969822190145161576584)) (node (lf 88521290514584) (lf 114912858316945) (lf 86871082516496) (lf 88521290514584)) (node (lf 96768768655502) (lf 51133398278171) (lf 1490998) (lf 96768768655502))) (node (node (lf 7674638247921714299016) (lf 4501284810151336165402) (lf 7584211047) (lf 7674638247921714299016)) (node (lf 14698143899) (lf 50033081278475) (lf 1007735) (lf 14698143899)) (node (lf 126455515512999) (lf 16309199059) (lf 113259898847256) (lf 126455515512999)) (node (lf 132503030833297) (lf 121510733455517) (lf 1687630) (lf 132503030833297))) (node (node (lf 12147990677) (lf 103916399599773) (lf 1990771) (lf 12147990677)) (node (lf 3468267126628559306766) (lf 15906480331) (lf 3326211) (lf 3468267126628559306766)) (node (lf 58827831894059) (lf 65426915254295) (lf 136349911810076) (lf 58827831894059)) (node (lf 16308986035) (lf 51683221241888) (lf 133056342933606) (lf 16308986035)))) (node (node (node (lf 95118293082253) (lf 101167352135846) (lf 127558852821158) (lf 95118293082253)) (node (lf 3246879176145877778452) (lf 1630279) (lf 8121147479) (lf 3246879176145877778452)) (node (lf 2214830105) (lf 114363102478534) (lf 3342667) (lf 2214830105)) (node (lf 61026184060967) (lf 8120901657) (lf 131953073193006) (lf 61026184060967))) (node (node (lf 113810124972175) (lf 136901614280857) (lf 129207851638955) (lf 113810124972175)) (node (lf 50029859676187) (lf 14027399367) (lf 136905641107641) (lf 50029859676187)) (node (lf 1417385) (lf 132505178579089) (lf 113259361976336) (lf 1417385)) (node (lf 3288719401) (lf 4501428942933745877018) (lf 126456320278586) (lf 3288719401))) (node (node (lf 1237141) (lf 102816351084699) (lf 7449960527) (lf 1237141)) (node (lf 121508719730843) (lf 129206509478091) (lf 974959) (lf 121508719730843)) (node (lf 3825541159) (lf 16309248211) (lf 128653061865496) (lf 3825541159)) (node (lf 63225878470707) (lf 121510666272924) (lf 131955757547606) (lf 63225878470707))) (node (node (lf 30238650343447) (lf 516151) (lf 4501537041969656250418) (lf 30238650343447)) (node (lf 88521357582479) (lf 15906611405) (lf 3227941) (lf 88521357582479)) (node (lf 129205167038635) (lf 4353854987594686316566) (lf 102265185058846) (lf 129205167038635)) (node (lf 12685058227) (lf 63229100089443) (lf 136355146301546) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14e2306c359070d 0xc4229cc1c90386 0xcac22c860f87ce 0x115c22c85ce8c23) (w 0x1856163829c8c27 0xc8230bc3270641 0x103a30cc325057e 0x116c2cd461b893a)) (q (w 0x11942cf459b8bea 0xa4a2cdc59b08ae 0x524209461d8382 0x18861cf855c8c3f) (w 0x188e14180c701e9 0x163c2e383e30236 0x19413246258bde 0x18a619b83208c4f))) (q (q (w 0x18842fc462b8082 0x18b6202841c8c43 0x164a317c3a90539 0x12d2318c28104fe) (w 0xa0c07c46338456 0x162c19885368c6b 0x18e60b182208c6f 0x18ee13f822b0425)) (q (w 0x88231ec2e3078d 0x59c21b463f844e 0x190e1ac83c68c83 0xc8c322c2f30c29) (w 0xcdc19d829c8c8f 0x2340fa82208c93 0x122c20d82248c97 0x6040dc464d83ea)))) (q (q (q (w 0x19460a481a48c9f 0x98a329c1f30441 0x70c149465583e6 0x17ac1ea85748caf) (w 0x19460e186508cb3 0x196e0848065020d 0x99232ec3950969 0x16f232fc1f701aa)) (q (w 0x1692330c4d109a6 0x176a331c27d04fe 0x17d2332c49d093e 0x1762333c45508ba) (w 0x178a334c3e307ca 0x199633285f90952 0x3da335c0d70791 0x19be08d866d818e))) (q (q (w 0x19c624f84ad0b69 0x19c42f184a10b51 0x191e32383248ce7 0x19d624e84a10b59) (w 0x19d42da84ab0bf1 0x108c0b7821e8ceb 0xfa42c2467782a2 0x9f42ca467987c6)) (q (w 0xe541fd467b8502 0x176415785e68cfb 0x1a0604e810a8cff 0x1a0e16184190869) (w 0xe2a342c2070931 0x12da343c2bf058e 0xcd414e46898852 0x3e2345c2bf0566))))) (q (q (q (q (w 0x1a36144811500fe 0x412347c153083d 0x10c08346918126 0x164c02185a68d27) (w 0x1a5e13e82908d2b 0x1a6606780d10b79 0xc7a348c6910cd1 0xe94317469b855e)) (q (w 0x166402185cc8c5f 0x172c02185968d3b 0xf8c2f8459787ca 0x179424f860a8d3f) (w 0x175425085a68d43 0x1a9625685b68d47 0x16d2353c1530449 0x6d2354c5a9072a))) (q (q (w 0x144414a46ab8086 0x16ec24f85c68d5b 0x15f4250858e8d5f 0x162c22c85808d63) (w 0x4f427c85028d67 0x99c035826289f3 0x15f235ac17b0a07 0x22c08246b784fe)) (q (w 0x42a35dc0d50d73 0xd6c1c446bd81b2 0xa0413f86948d7f 0x1b0e0c084468d83) (w 0x412362c0430215 0x101422146c78132 0x1b2e06b81048d93 0xc8a366c4050915)))) (q (q (q (w 0x10bc21146cf8552 0x13542f446d1829e 0x1622330c6610b82 0x108a369c58b08aa) (w 0x54c0dc46d582a6 0x161c23185808daf 0x160422f85888db3 0x1b7613885788db7)) (q (w 0x15ee14182810af5 0x1b7e1f283e90b05 0x1112370c28b0351 0x111616f817d089e) (w 0xe94371c3510711 0x117422b85fc8dcb 0x12a425185e08dcf 0x1bae0f882208dd3))) (q (q (w 0xbcc1a246ed811a 0xd161918325058e 0x1bbe2fe84610b3d 0x1bbc22d84550b39) (w 0x6340cb84468b3b 0x91c0a082448ddf 0x91e274861c848b 0x41212ac1df04a9)) (q (w 0x1bce04986f1825e 0x1a7401f82470a85 0x91e1f383e30b9a 0x99234ec0c90209) (w 0x6aa37ac1fd0406 0x14bc27846f782ee 0x4f400084fb0df3 0xb3e16780128df7)))))) (q (q (q (q (q (w 0x69a37ec22b0bfd 0x1bfe27484e50382 0x13c627984f10001 0x85a279c2bf0569) (w 0x13cc1904701845a 0x62c0c344f3864a 0x1c161b283e08e07 0xa3a383c1bb0521)) (q (w 0x8ac2b1470984d6 0xffc21d470b8452 0x171c0bb85a08e1b 0xf8c1f385cc8e1f) (w 0x1c4e19c829c8e23 0x13a426d81df04b1 0x1c5e1f285ca8e2b 0xa4a38cc1490351))) (q (q (w 0x6040da471b8456 0x84e0ef82128e3b 0x1c5a38fc0d70799 0xd6c1e6471787ce) (w 0x1a4082472181b6 0x8b403f82148e47 0x1c9e06d83c88e4b 0x1ca60c681910369)) (q (w 0x16f2395c1610369 0xf8c2f3472d87c6 0x1cc61f185e88e5f 0x17ba28ec52f0a39) (w 0xb8c1e6473381ae 0x1cde21384b68e6b 0x5c239cc70904c9 0x152239dc2c50586)))) (q (q (q (w 0x66c0e1859f0382 0x12ce24684b28b3f 0xf1c39ec06d0795 0x8141b6807a8e7f) (w 0xb04159474180e2 0xe323a1c38d0712 0x81c124474580da 0x1d261ac83cc8e8f)) (q (w 0xc9231cc63902ad 0xda414e474b855e 0x1d3e02183208e9b 0xf243a8c0650711) (w 0x1d5606b810a8ea7 0x50c0ed47578132 0x1d6e03683888eb3 0xf223aec13f0491))) (q (q (w 0x1a41e6475f85ea 0x1d8e0aa841e8ec3 0x55a3b2c0430649 0x18e4112476782c6) (w 0x1dae082806b0ed3 0x123425a476d812e 0x437c85108edf 0x82c24c4511852a)) (q (w 0x1dc60f982248df3 0xac23b9c1f304d1 0xa6c1ef47758582 0xd641c443dd87ba) (w 0x1dde1b7848487bf 0x1a5a3bcc3530792 0xb8c18f477b84e2 0x136e26d80f48efb))))) (q (q (q (q (w 0x3d23afc75f0799 0x122a3bfc3f30102 0x106c204478183e6 0x1e160f482208f07) (w 0x1e1e16482bf0845 0x9921e3c2e7078d 0xcac189478981b2 0xb1400a478b88b2)) (q (w 0x31c1e0416d82da 0xd261a485108f1b 0x3da21dc2d50875 0x2f407a478f8062) (w 0xabc1c64791850a 0x1cae39581b88f27 0xb6427b850f0a3d 0x127427542d98002))) (q (q (w 0x1e5609981088a3f 0x41a3cbc1f3090d 0xcb41894799819a 0xc431a479b8062) (w 0x1e7e08a877e8f3b 0x3d23d0c3d507ed 0x107a3d1c2890112 0xfea3d2c151085e)) (q (w 0xcb41fd43298652 0x1ea61e783f68f4f 0xe2228bc5170529 0x10a430d47ab8136) (w 0x1eb603383888c37 0x13aa3d7c02901f1 0xff420747b18cf6 0xdbc0358488881f)))) (q (q (q (w 0x1ed609583f68f67 0xe1a3dbc12507ed 0xad418f47b98566 0x1ef6159838a8f77) (w 0xef23dfc2a306f1 0x1a411047c187c6 0x145628a82948f87 0x190620e86410849)) (q (w 0x96225fc4bf0441 0xb7c3dd47c5818e 0xe3404a83b48f8f 0x80424c47c9870e) (w 0xfda100c4850916 0x13543c647cb871e 0x135406083c08f1b 0x1f3e17284408f9b))) (q (q (w 0x18423e8c2af070d 0x8a414947d3853e 0x1f5e1b786f88fab 0x1b7a346c3e90d19) (w 0x23c37245978b2e 0x188e1f786228dbf 0x19ba348c6910cf1 0x91c33c466f87d2)) (q (w 0x19e61448724848f 0xdf2372c2890429 0xfd43c7437d87ca 0x1e3e1f480f48e4b) (w 0x13aa3ecc3e3077d 0x13d400047db895a 0x627b800089eb 0x4f227bc4fb0279))))))) (q (q (q (q (q (q (w 0x13fc09e44fb89fa 0x4f6280813c89fb 0x146214ac5130529 0x14bc28244ff8a5e) (w 0x13ee29884fa8a03 0x13f214ac5310529 0x14b428a44fd8a5a 0x13d629384f48a0b)) (q (w 0x2286c50f0a19 0x59c34140018a1e 0x144e1f385968a1f 0x1e8a28ac4a10c75) (w 0xa14337451987e6 0x14b61f3878a8a4f 0x1c92297c3ef0f19 0x117427545318232))) (q (q (w 0x18ee26884ea8b2f 0x612337c0690ed1 0x1a0e1348265031a 0x12ac275472580da) (w 0x142e27a850a8f17 0x14623c6c08306f5 0xd943bb47a3817e 0x121c1b3848a8eef)) (q (w 0x1f7e04486e48fbb 0xc7a31dc45f0c75 0x7dc24447e185d2 0x1f9604b82208fc7) (w 0x22407c47e783ea 0x1fae1ae838c8fd3 0xc523f6c2af0132 0xb6231802d054a)))) (q (q (q (w 0x412060c0c1077d 0x63c22942a5812e 0x1fc622084490fdf 0x1a223f9c45909d5) (w 0xd2c3df46898466 0x1fd61aa83c88f7f 0x2d23fbc4cb09d5 0x133c27547f98026)) (q (w 0x117c16a83108ff7 0x428d82a68ffb 0x1ffe05d83c88a37 0x19ba3f8c2e30fe1) (w 0x24c1c4466f80de 0x200e1a383bc9003 0xef414f8347070d 0x1a41c343bd8c22))) (q (q (w 0x10b420e48058716 0x20262028807855a 0x1102405c4050401 0xbbc188480d880a) (w 0x1400042ef85e2 0x203e18a83110036 0x1102408c0d10791 0xb6a409c44b05c2)) (q (w 0xb6e18a83110036 0x1d4a188c29f0715 0x3c0b8475386b2 0x205e0fb848a902b) (w 0x206621282c3083d 0x1f3a40dc32b07f5 0x2076202880d05ea 0x9a240fc35b0e4d))))) (q (q (q (q (w 0x1cc038482183ee 0x209603582209047 0x114a392c06f0e49 0x209e224844102fe) (w 0xa3a414c1f3043d 0xf5c14e482b844e 0xbfc3f7482d87b2 0x5e23f7c4410892)) (q (w 0xfe20bcc4fd0a0e 0x147435644fd8656 0xe3c1fd42db85b6 0x14761b186448a0f) (w 0xa72225c44b0881 0x1072322c3a70746 0xeb414e482f8862 0x1ffc28c43ad875e))) (q (q (w 0xbec30a43af868e 0xd6c408461586d2 0x204601380568fff 0x125a418c1f10449) (w 0x128c3df48338416 0x12fe25f84868f7f 0x7d441ac35f0915 0x20e617d829c906f)) (q (w 0x122241dc1f304c9 0x121a41ec49303da 0x41a41fc48500de 0x1cfa420c03f0262) (w 0xabc20e48438fde 0x211e1a58378908b 0x1eee18f82c10f75 0x1b8a424c3630c79)))) (q (q (q (w 0x63c0c146e38132 0x72c27d85089097 0xdbc1b3863c8397 0x13ee1cb878c86cf) (w 0x2012284c4cb0b2d 0x82c1324597855e 0x213641683ca8f1b 0xdec1bc800d054d)) (q (w 0xa9e1548804801b 0x112a402c3691091 0x1cf431e444b85be 0x1d4038473d85c6) (w 0x212617a874c80eb 0x1eaa427c23d0c95 0x124424247ab86ba 0xd7c06d83cc90a3))) (q (q (w 0x18a616f862890a7 0x1c4a42ac2df063d 0xd741c44713866a 0x1f1e14b87c690af) (w 0x216614b829b0761 0x1f8242dc0890c45 0xd7c1e447e18552 0x1f4242fc0d110bb)) (q (w 0x1943c947d180d2 0xb34320486180da 0xaac4174641883a 0x218e17e829c905f) (w 0x40a432c34b06f5 0x7dc13248678192 0x784286851690d3 0x1436048810883c3)))))) (q (q (q (q (q (w 0x422208c3fd0821 0xf941fb486b807e 0x15f4045855290db 0x169a437c11b0256) (w 0x19d2438c5af08be 0x1a72439c673055e 0x46c2b4857d10de 0x1ae2437c10d024a)) (q (w 0x21d609786b98192 0xf3243bc1811041 0x21e61ad838d063a 0xfe243dc2330b69) (w 0x141c1c4487d87aa 0x604134450787ce 0x2206202844890ff 0xa42436c39710d9))) (q (q (w 0x6fc27b48838386 0xf543db4885837a 0x1fee25187fa8f6f 0x9a2315c2df0c55) (w 0x14ea443c26703fe 0xd8c2424889865a 0x7540da488b86d6 0x223e0c08266911b)) (q (w 0x42a448c4051115 0x6e2449c0d70116 0xb6244ac72b02b2 0x11dc3c142d98036) (w 0x6dc38181b88f07 0x225e0ea81b68e07 0xc8a44cc14f083d 0xbcc174489b8086)))) (q (q (q (w 0x110c17b82e4913b 0x562450c449113f 0x7dc41a48a382ce 0x7b42498486914b) (w 0x22a60a781b2914f 0x164c34a803d1111 0x219625288648d2b 0x222605f83ef01ed)) (q (w 0xf22455c2ab0539 0xc7a456c29d06d2 0x1d443a443398672 0x222c3d687dc915f) (w 0x22c61f485909117 0x1dea37fc1770dfd 0x1dee08681b70376 0x644459c1ff04f5))) (q (q (w 0x22de0338264916b 0x26445848b98216 0xf2c1b288389177 0xafe15f8839879a) (w 0x22540ac813f030d 0x227419148bd8e06 0xe2a45fc765113b 0x1b2a28ec3230a3a)) (q (w 0x1c4445888c18132 0xd6c3a147178e2e 0x23161ac848a9187 0xed20c4c1890df5) (w 0xb0445648c78156 0x23261c683890ebe 0x22c2465c09906b6 0x22b2466c71101ae))))) (q (q (q (q (w 0x232c45848ad8ebe 0x1c441f283e70b96 0x54c11148cb919a 0x233e04b810a919b) (w 0xf942f248d18086 0x22c446580430eae 0x1a240ea85ea91a7 0x2ac399855b0276)) (q (w 0x22540da8221098a 0x2184397806b09c2 0x4240368389071e 0x234c1f285d90192) (w 0x232c021810b07c6 0x50c40848d59162 0xed4124813b0536 0x53426280ab02da))) (q (q (w 0x1c542f6416d8442 0x22f421f848b0bdb 0x5cc0d6816d0b56 0x2ec084877b11aa) (w 0x218403580d50b7a 0xaa418c80c90ade 0x42c0368389071a 0x176445888cb0086)) (q (w 0x5b61f283e311a6 0x4ec344833d0bd5 0x19fc3a7810909c2 0xe3c064816d0eca) (w 0x10c085806d0712 0xf942ec88b11196 0x138646983e30ab6 0x3542de80bb0bd9)))) (q (q (q (w 0xdac25d84988bdb 0x5640a085ed0912 0x1ac3b282af0b56 0x138439945ed80da) (w 0x17b411084c50156 0xe243bd88d502e6 0x324035806d0ade 0x42c06a85bd0212)) (q (w 0x22c40b685d90086 0x232c1f188d307ca 0xf8c46985d90132 0x4120b6c8b107ca) (w 0x1c44458809910c2 0x59c0aa44e18cd2 0x40a0aac41d084a 0xfc049880100da))) (q (q (w 0x4b409585430ab6 0x1a441d5875a8bdb 0x8ac2ad85ef0126 0x19fe33488b10452) (w 0x91e12380990211 0x17b42a1838310d5 0x156a2f6c247025a 0x24c12386898256)) (q (w 0x91c3a28104848f 0x1c44458867f0bda 0x2743b542478cd2 0x1384334816d1162) (w 0x138412385aa89c3 0x212c220424787c6 0x2642ac44e18892 0x22c408082a48bdb)))))))) (q (q (q (q (q (q (q (w 0x19a615784248203 0x264289861d0a81 0xf94274812b0452 0x1c5c08085b7007e) (w 0x22c2f641019162 0x40645883e50202 0x40445886cb048d 0xc9415f83208203)) (q (w 0x144e156829c857f 0x22c408080d7020d 0xabc0aa4101848e 0x104e1fe8412848f) (w 0x150645880d70d3d 0x1a5a2f6c6dd051d 0x70c3ea467f8386 0x1a7e1f185428d23))) (q (q (w 0x42a365c3e30b31 0x15062a088b11176 0x1e4a365c16d0d95 0x1476157874b0a3a) (w 0xe061b183810c8d 0x1c5616682c30715 0x40445880ff1185 0x114a38bc7110a82)) (q (w 0xab44564733832e 0x69a3adc38d0712 0xd6c3ad476b8386 0x3f438887170ef7) (w 0x404458854101fe 0x1c5e1ae840a8e23 0x40407f80fd10f1 0x1f5645885410e22)))) (q (q (q (w 0x1c62408c1c10d95 0x1b2c01484e509d2 0x1c4401f869f1022 0x1c663ea88b10a82) (w 0x10241c6831d09c1 0x1da40f881f500de 0x5b439787190b6e 0x22c4388810101fe)) (q (w 0x13ba425c5410faa 0x130414e885508e2 0x165c21183630e2a 0x3fc42582af0f26) (w 0x150438881011162 0x1e4c38b84248e2b 0x1bfc3964717855e 0x1c642db876903e2))) (q (q (w 0x1c5439887170e5e 0x5b43ea86cb0d3e 0xfc08080ff0052 0x5b645885410e22) (w 0x1bfe1a883690711 0x1a1e14b86870fc1 0x150401f88110d3d 0x13a40d487111162)) (q (w 0x5b40a3802909ca 0x1c4443c85410d96 0x22c42a080fd01fe 0x1a408540fd8202) (w 0x3f42f2410181ae 0x19c10f40fd87ca 0x1222272c22302db 0x22c084454180d2))))) (q (q (q (q (w 0x1b2e04187008d3f 0x112231fc63f051d 0x3e2380c44305ee 0x70c37047118076) (w 0x224256837a8dc3 0x13ee25684fa8e2b 0x99a38bc44d0885 0x1c6638084430e66)) (q (w 0x1ada396c0d904d1 0x5ec0a246b78506 0x121c3ee86848e5f 0x1cce14185908e63) (w 0x42a3eac1590365 0x204604587e181aa 0x212e40080ab0211 0x9920abc04302ad))) (q (q (w 0x90a43cc269031a 0x22b60b181fd0436 0xac2458c32d07f1 0x1ac15248bb9032) (w 0x101420f48bd844a 0x234e10182629197 0x23560b481630365 0xf343af804305cd)) (q (w 0xcb433e85ba91af 0x10c29e88010b72 0x42c08681330156 0x171c39984e9020a) (w 0x1bc33d827d047a 0x1c9246cc22503e2 0x51246dc26902fe 0x8e411a867b10f2)))) (q (q (q (w 0x204243cc8d90436 0x172246ec2690362 0x21e446e88df84fa 0x21e639988d90436) (w 0x23660bd872904cd 0x21f246ec3d51161 0xa04399869509d2 0x5bc21048e184fe)) (q (w 0xa8c20581450b5a 0x16a40c0817b0362 0x214c037835b04d2 0xc4c14f82d1079a) (w 0xa427484e7062a 0x15a447085ab0dea 0x43409786c10d2a 0xa0439981050216))) (q (q (w 0x9fc43c85a50c62 0x1086399808b04fa 0x16da273c1fd11a5 0xcc42e9469584fe) (w 0xf542bc4879865a 0xcc4096887c91a7 0x170c29e856b0b7a 0x13a406a80c901ae)) (q (w 0x6d40e781cd04fa 0x237243ec7330842 0x16e42b585bd025a 0x35406480d70a7a) (w 0x10c01e827d09d2 0x21f6399842110fa 0x108439980d50cf5 0x244425487d90fa)))))) (q (q (q (q (q (w 0x8d443e81449097 0x1eda43ec6950472 0x16ec2e384e9072a 0x3242b58695047a) (w 0x108439980d70b7a 0x108439980d504fa 0x8940d8884a91bb 0x35433d806b00da)) (q (w 0x1a54048887d11ba 0x122210c7330842 0x55a425c74302a6 0xe7c2ad41578f26) (w 0x13a43d3487d8bde 0x23761c4838f0f4f 0x1d0a470c0c90d8d 0x35436348e386ba))) (q (q (w 0x9a2472c8df0d8f 0x7c411288e78362 0x1d063a0838891d3 0xb9a274c4e90f41) (w 0x14ea3d0c3cd0ebe 0x42c01e88e904fe 0x23a646f80d50132 0x3641ad88d70ead)) (q (w 0x131412248d78302 0x10843a081f10712 0x992475c8df0132 0x1bc0bd86f504f6) (w 0x237c06a88df11d6 0x23b604c810a91d7 0x3fc0d888310d29 0x237c47580cb11da)))) (q (q (q (w 0x16aa07fc8df0d8e 0x237436048eb84fe 0x1b0442588308d83 0x239408688e90096) (w 0x237c06a810b0086 0x1bc13446c18132 0x237c07f80d50d82 0x165c263884481ff)) (q (w 0x55c098884a8d83 0x20c43a0810b02c6 0x27406a86c703e2 0x1d0637a814482af) (w 0x58c31881f111b6 0x55c04e80d51062 0x108446f80ff0c62 0x55e024810a81ff))) (q (q (w 0xfdc425c8d30be1 0x236e019831491a7 0xb4e16b82d30691 0x99216bc1eb04c1) (w 0x6044504349819e 0x23760c084489143 0x1e82472c8d50289 0x1bc13247238e46)) (q (w 0x1222474c0db079a 0x1c5a476c86900da 0xa6c1a148ef82fa 0x4fc0c388d48687) (w 0x23c600880b091ab 0x11fa060c4d50181 0xd0414e48f38696 0x23d606983c88683))))) (q (q (q (q (w 0x131c0b782cd086d 0x23de19a8854898f 0x23e616682c10c59 0x55247dc433083d) (w 0xb8c19048fd8336 0xe541cb856291ff 0x240e1cf85589203 0x178a45ec0971179)) (q (w 0x302480c9011206 0xb5430040c187aa 0x155c1cb85ca9207 0x241e203848a920b) (w 0x59e0b58167036d 0xba614b82e90c31 0xdf2484c0970dd5 0x53c0a2490b8546))) (q (q (w 0xf24425490d880e 0x4b429b490f879e 0xbf422349118236 0xa5c14d83b285fb) (w 0x24561b788329227 0x219238ac3f30e29 0xfbc336486587d6 0x19b61f687be87df)) (q (w 0x1fa23dfc4a5108d 0xf9c40d43f387e6 0x136e26e84da8fd3 0x1daa348c27f0d21) (w 0x35c391476b8502 0x206e1f583c28e47 0x69a423c3e307f1 0xa0432b49178502)))) (q (q (q (w 0x246e1f183f69233 0xfba27dc3e509f5 0xfac3df4285850a 0xfbe1d382a687d7) (w 0x13f21f9c28907e5 0x7dc47644fd87ce 0x1ede1f187b68f7f 0x18ea3f9c3e70fe5)) (q (w 0x10c45f463b87da 0x14262518508917f 0x236a3fbc4a50fed 0x236e1f282a3065a) (w 0x12663ee8499090d 0xf2230dc4570c35 0xac431648ed879e 0x247e17182be923b))) (q (q (w 0x1532490c4191145 0x1d0a491c5d7065a 0x249607f822100de 0x249e2eb82a30bf5) (w 0xa92494c1ff0441 0x7d4112492b8192 0x2492497c097125b 0xba415a4925813a)) (q (w 0x206a174c8bf056b 0x24c619088bf85a2 0x10de20f8819086d 0xa9217cc2f9004d) (w 0x196a499c097104a 0x25c084465b807a 0x24de0488104926b 0x206a49cc1830885))))))) (q (q (q (q (q (q (w 0x7a410f481b8696 0x110c38084529277 0x22ee45d84248e03 0x25c36280971049) (w 0x24f606b88ce904b 0x6da07fc0ff0441 0x5f40d9493f808e 0x250e17b84509283)) (q (w 0x1cc2013c301004d 0x79c0a2430183e6 0x251e0c08502928b 0x25124a4c3590909) (w 0x252e134826704ee 0x1d324a6c90107ed 0x1d361c4838d0582 0x253e0a980650449))) (q (q (w 0x110a4a8c06504d1 0x9924a9c7010326 0x26c110495583e2 0x25660a9821e92af) (w 0x2332476c34711d9 0x139c472495b813a 0x8dc11d814491cb 0x1e363c6879692bb)) (q (w 0x17ca4afc27d04ad 0x95a4b0c46508c2 0x133c12a425789a6 0x19b633685b884ab) (w 0x258e041839710c9 0x1566044807f0ab1 0x25960ef84a70429 0x259e13e84a70425)))) (q (q (q (w 0x16a2109c27d0425 0x15662ac85530102 0x25a6017827d034d 0x1832464c3591191) (w 0x1222166c2c3059a 0x22410b496b80ce 0x9a421f878092db 0x25be06d885306be)) (q (w 0x25c618084bd0f2d 0x1a124b9c17f0ca9 0x524365497586d6 0x25e6089828e92ef) (w 0x11be221846f12a5 0x254e0fa85410441 0x18d22a0c0670a81 0x9f4275497b805e))) (q (q (w 0x25fe07e84ea92fb 0x260623384610ba1 0xc524c1c1f30911 0x1d724c2c2a308c6) (w 0x8bc14641438286 0xa123aec4e304da 0x65c28149878052 0x26260c084430e02)) (q (w 0x194a4c5c0690f01 0x26363c0897100d2 0x54c0b6c16d1199 0xca61cd8328931f) (w 0x6940d380070295 0x52e2178898800f 0xe6e06781eb04c9 0x130e0a984c309c9))))) (q (q (q (q (w 0x54c21b816f02d9 0x9ac281416d8d1e 0x264e01488fe9323 0x1e27b8501000d) (w 0x25fa27bc1f312dd 0x89c48c450188b6 0x26561af872692df 0x265e0a980410e05)) (q (w 0x22ea4ccc03d020d 0x25c418499b880a 0x1f824cfc153133b 0x10fc1e649a18362) (w 0x269606184f09347 0x101447dc14f11f5 0x26a601481b6934f 0x13c24d5c1470a29))) (q (q (w 0x11742ed49ad810a 0x95613e8254935f 0xc824d8c46509d5 0x137c10949b385be) (w 0xec0d5419f833e 0x1004247847c8427 0x160a09ec529027a 0x93428a44018ab2)) (q (w 0xa5429283a0849b 0x62c0c98446852b 0xcfe19f83408327 0x1fea1a0c01f00b1) (w 0x126c2f043a184fa 0x14961c787e888fb 0x14a60ff8203043d 0x13922c1c03b0509)))) (q (q (q (w 0xcc48b45e1829a 0x26d616580b08ff7 0x199e33386e70be5 0x15a2373c22b051d) (w 0x129430349b78456 0x142c0f249b9893e 0x26ee01883f283cb 0x9ea4dec1c10e35)) (q (w 0x26fe1328269031a 0x168a3d7c7af036d 0x113c22349c1836e 0x270e27e85fc889f) (w 0x1f7a4e2c5190b6d 0x248c1fc47df895a 0xa841c9837c938f 0x27260bf844e8543))) (q (q (w 0xfca4e5c4550bd5 0x11542e949cd8052 0x248c33e49cf88be 0xcac2a4467d8c16) (w 0x182243cc8790a7e 0x173a4e8c5f1099a 0x108a4e9c46708ca 0x12a42d649d58866)) (q (w 0x7340da49d7895a 0x154a4edc17b13b3 0x154243dc70b10f6 0x27761b885590106) (w 0x277e0e8814d036d 0x246a1b9c373077d 0x8ac32b43bf87aa 0xfdc1b980f48caf)))))) (q (q (q (q (q (w 0x3d41db837a86e7 0xa40d540f587ee 0x173426885d0876f 0x1fee0e087fa93c3) (w 0x278e233845b0ba5 0x27962a5822b0a75 0xdca4f3c63b0b11 0x17321b9c0c709aa)) (q (w 0x88a3dbc56d0f6e 0x6a41498147044e 0x15a4250857693d3 0x27b608d851893d7) (w 0x27be2ec80890b55 0x245a0d2c15f0349 0xeec26d49f182e6 0x75e0eb83408777))) (q (q (w 0xa4a1a0c3bb07ed 0xf021ddc11b0506 0xbb61e983f905da 0x136e2cd84050b39) (w 0x16924f9c33d03ad 0x13542f849f5818e 0x1c3e38785fe93ef 0x27e6092812d0a69)) (q (w 0x11f64dc847d0bc5 0x178e2f884d10c01 0x5124dcc98109d5 0x27f613b89fb84ea) (w 0x17524dbc9b70aed 0x17924ffc5a70456 0x12ac2d446a58d4a 0x13f22d4c9d70bb6)))) (q (q (q (w 0x12942fb49d7824a 0x161a2edc6e90bb6 0x15b2374c58f093a 0x6540754a01824a) (w 0x119428f419584f2 0x26c625489b09407 0x16b23e2c1770f89 0x1802502c4a70946)) (q (w 0x12842d54a078996 0x134c2ff4a098bde 0x134c2bf4a0b8b8e 0x134c2e44a0d8b12) (w 0xd8e1b183b0941f 0xec62d284d30b5d 0x28462e181770bf9 0x284e2e482850b21))) (q (q (w 0x16dc50ac4a10c15 0x16e401d857e942f 0x286e25185f29433 0x1e424fbc9f70b91) (w 0x13542c24a1d8222 0x133c3044a1f8afe 0x12842e34a218b92 0x127c2ea4a238b4a)) (q (w 0x289e0958560944b 0x28a608d812b0aa1 0x28ae2d884a10c05 0x3d21a0c3970681) (w 0x153a07ac3970102 0x159a088c1150222 0x4460888551023e 0x203208fc39f0b8d))))) (q (q (q (q (w 0x182a0c7c881031e 0x1552406c565073e 0x248c1fd411f823e 0x15941cb85e4945b) (w 0x28b64068a2c945f 0x46608c81290aa1 0x46429b81150a65 0x4a651285ca8233)) (q (w 0x28962f284a90bf5 0x17662f7849f0bb1 0x28c62ef849f0c05 0x170a519c2e309c1) (w 0x182251ac5fd09a6 0x283c3004a37940e 0x28e60fa8956941f 0x17c21b3c3670d09))) (q (q (w 0x31c2f84a139426 0x19041c54a3b8b92 0x28fe14d83b4947b 0x17de24d849d0bed) (w 0x28f2520c4a30c0d 0x19043e84a3d855e 0x29042fc47d1855e 0x290627585f78bee)) (q (w 0x1da2521ca3709d5 0x291e04d8a4583e2 0x1baa524c4a30be9 0xabc1c546eb8136) (w 0x16e426a85cc9497 0xe3416083b4949b 0xe0c3ba4a4f8712 0x1e16046878494a3)))) (q (q (q (w 0x15ba529ca2109d5 0xd223c8c7910c46 0xb84421434983e6 0x15541cb85ba9087) (w 0x295e06b82a494ab 0x15402c82cb0029 0x9e0cc8026802b 0xe6a02ac09d01fd)) (q (w 0x83c4ee405984ea 0x66613e825881ff 0x261212bc27d04ad 0xfb43fe425987e2) (w 0x3061f180c08597 0x189a1cdc3e91439 0x119c46d43e380ce 0xfb6256896c87d3))) (q (q (w 0xca21f8c1e70f19 0xa0430e432987ce 0x1876101892887cf 0x26f2313c4a10d95) (w 0x119c3fd46cb8502 0x45e08b897a8f1b 0x1f12143c2870cad 0xa0414644d189a2)) (q (w 0x195e13f871a851b 0x12da1fac3f50e21 0xf9433e471b893a 0x19f622e870c87cb) (w 0x121209ec49b0279 0xa241f6470d880a 0x1f1613e896487db 0xfd2268c27d09a1))))))))) (q (q (q (q (q (q (q (q (w 0x204c42143f58516 0x132e265867c8ff7 0xd0a33ec32d04b1 0x13542a143438532) (w 0x11941d047fd8a7a 0x16ee1ca85ba8743 0x184c2fa84630ba5 0x180422e85fa8c27)) (q (w 0x17764d785dc9087 0x175a46dc84309d5 0xe542f2492988c6 0x179c22e85e892cb) (w 0x25ee017854692db 0x28f24c2c1f100a9 0x1f41fa47d18fa2 0x26f622f85ce935f))) (q (q (w 0x171a494c9290bf5 0x26c32945bb8b76 0x277604d86be8ca7 0x126250ec12b0aa9) (w 0x18e43b84a3d87e2 0x4c4152463983e6 0x296e04d876894b3 0x42c11380c90bd9)) (q (w 0x17b604e8043104a 0x23437687671061 0x297609986ba8ecf 0x8923cac03d0f29) (w 0x1ea431e4a5f80de 0x298e210890894c3 0x9a2532c9851202 0x12c448c4a6793e2)))) (q (q (q (w 0x4d405744b189d6 0xe242f24a6980e6 0x1da2535c38f072a 0x20c2536c06b00ca) (w 0x7c41344a6f8136 0x13ca539c18114e3 0x11ac14948bf917e 0x159a235c4eb07f6)) (q (w 0x16022b3c1250236 0x46c2c34a758236 0x2cc16780ae94ef 0xb3e0678566815f) (w 0x4015833307f5 0x10ac28285170a42 0x149c31180050e36 0xfdc1e883d30466))) (q (q (w 0xcce4c388be8057 0xa9e31782a70539 0x1c3c4af442b8dbe 0x148613784f88a0b) (w 0x53410280a90491 0x28e43d5822500e2 0x2a604d81f506ba 0x291245fc12f126d)) (q (w 0x782522c57b012e 0x11ec23f82b9091e 0x17ec1ff834b06f2 0xf4c30085e50c12) (w 0x7861fb83fb07a2 0x17ea1ffca451481 0x168c1ff847b88ca 0xf4531813a87ff))))) (q (q (q (q (w 0x164404b81050216 0x1e9c2eb447f8506 0x11fc52c88d10a9a 0x164453282830b22) (w 0x13aa23fc3ff0506 0x17dc0f083950bba 0x92c539847f03c3 0x25521ffc3ff041e)) (q (w 0x1bac113828f04d6 0x15ea1ffc47f07fe 0x28f223fc639012e 0x7cc1348181080e) (w 0x159407a8590891f 0x19942f28767012e 0x123c31c8a4708fe 0x1e9c2a140f587fe))) (q (q (w 0x25c2e6810b007a 0x16442cc8a6511a2 0x16621ffc2830502 0x3d42f383ff1406) (w 0x25b428f85e688ff 0x3d41ff847f14e6 0x168c33d89b081eb 0x11ec3d843ff8bf6)) (q (w 0x11fe07a85f70b46 0x296c07a83ff0bc9 0x13aa1ffc47f03ea 0x31c199447f91be) (w 0x1644468866c8bbb 0x9f42df85c50506 0x17742c8466d872a 0x175c46885dd8696)))) (q (q (q (w 0x19b427585c908c6 0x3d42f285f707fe 0x11fa336c6090bf6 0x1c4c4d9447f8bee) (w 0xa42b286df0856 0x16442348a130056 0x118c2eb88d10057 0x11fc2e488430bf6)) (q (w 0x164446889248857 0x10ac277447f8506 0x10ae07a83ff0cda 0x5140e7844d08e9) (w 0x1a2c28482350b82 0x16fc2e2811f08fe 0x8d4477814488ff 0x10244be8843101a))) (q (q (w 0x143c23f84ef0bee 0x1bc52f8957029a 0xe3c535838b06a2 0x3d4336809b0856) (w 0xcca215c4ef07fe 0x2340398071068e 0xfdc425877f0aca 0x175c4688591018e)) (q (w 0x7d44be85e508c6 0x3d42e4827d0cca 0xe542fd83ff0856 0xffc21580a90bca) (w 0x74c0a681b28153 0x2a605485f081eb 0x89c119864b0ab5 0xd042b24333851e)))))) (q (q (q (q (q (w 0x25c3b385e50b22 0x123c31c807d148e 0xd0605489d113ee 0x99413584dd0665) (w 0xd044e889f703e6 0x58c12440a98152 0x242411286f50842 0xa0c2c8809703e2)) (q (w 0xd0649383788667 0xf240f880690c7d 0x1ea4054895504d6 0x19bc1e443338666) (w 0x10ae4ee896487ff 0xcce199838f0152 0x1f0a215c38f0855 0x237c46d447f80de))) (q (q (w 0x16fc23185b8891f 0xd6c1a085e48a13 0xf241e5834705c6 0xccc24783f7079e) (w 0x2a421580a90bee 0xfda199c0a910ba 0xccc1e780a90856 0x12241b786848667)) (q (w 0x17ca1a0c1f50fce 0x39413d448f937a 0x9a40c680710c3a 0x2344a6450f83e2) (w 0x28844aa8a470a1e 0x2a419983ff079e 0xa7c19c89268a1f 0x17941ca84d706f2)))) (q (q (q (w 0xd941f0884d148e 0xffc2878347078a 0xccc51b88131442 0x29cc20480a909de) (w 0xcce1998a21146e 0x2a41e4842b0f51 0xffe389831e86f3 0xccc054835f06f1)) (q (w 0xcce06788d28153 0x17c21bcc0d50e65 0x92c51b837903c2 0xde619980a883c3) (w 0x2a4107875103c1 0x2a40368379071e 0x210c46f8a4283c3 0x29aa0f0c1e10bee))) (q (q (w 0x1cca1bcc06500da 0x28dc46d850f81ae 0x7862fb80a903c2 0x11241c6831d0369) (w 0x2284032806d08de 0xcca224ca470302 0x10240f0844912ca 0xcce05480db0152)) (q (w 0x175a224c8df14a5 0x17ec30484630bba 0x28842e488d30192 0x17c42fb84490bca) (w 0xaa237c0a90666 0x172423285a30bda 0x17dc27784490bf6 0x1d0c18288df03c2))))) (q (q (q (q (w 0xccc036806508de 0x2a41bc85f10152 0x118c53085d68057 0x143c0368a530bf6) (w 0x784199802b0856 0x1742015c5f70152 0x786247845d08c6 0xcce035806d0915)) (q (w 0xde601580a9080e 0xb92215ca6d0151 0x6d423a84470636 0x10d40e7844d02fa) (w 0x53414c829b028a 0x89424482070d0a 0x1ac032806d0442 0xde427780a90856))) (q (q (w 0xec2eb442b8056 0x12d2224c591086b 0x89c1b387430cca 0x12241108a6b091a) (w 0x10ac035806500da 0xae054802b06f2 0x2a6096812b0a65 0xde608682a50af5)) (q (w 0x28a2215c10d0549 0x46c50f446f8ece 0x119424e84eb091f 0xac2158a770a1f) (w 0xde421585a308de 0x4343b643798056 0xb3c28785a28b8b 0xde42e2857b14ee)))) (q (q (q (w 0x43452b43798056 0x168a237c46f0a1f 0x46c2c6857f0742 0xde42878a7708de) (w 0x23441143a18056 0x28a41d0835f03ea 0xac1bc850f0ace 0xde4287856701a2)) (q (w 0x1ddc1ed43798056 0x11be08d85908743 0x27e22c6c02b0856 0x1940648109007a) (w 0x10444645c5821a 0x1b6402089f28bbb 0x8d408d81450a3e 0x1941128221029a))) (q (q (w 0xb3c399848f00d6 0x28a4488856714ee 0xac086858d0b8a 0x11ba0a6c4ef06f2) (w 0xae015814d0a1e 0x182a0a6c33d0645 0x20e43be43798056 0x8cc1f3450f85c6)) (q (w 0x16360f986768467 0x122a2e2c1130aad 0x1cfa2f6c1f506ba 0x26c46145f385ee) (w 0x18fe04d87ea8c73 0x1002336c07f0f89 0xd7410040ff81fe 0x14ca200c4070eee))))))) (q (q (q (q (q (q (w 0xd74405467b8242 0x1b6604987948d17 0x14d23a8c35d0f71 0x215a08ec11d024e) (w 0x19ec2a741278132 0x153e1af866a8a6b 0x1f12289c5130c19 0xa3233dc22d0106)) (q (w 0x47429a428d84d6 0x14d625085ae823b 0x1d9e4e784590bf9 0x16023bbc0fd0f21) (w 0x15323bfc58513ce 0x128431d47918062 0x175424e85ce8f4f 0x1ec604e87bc8f53))) (q (q (w 0x150a31dc4ab0c75 0x4b429f45439162 0x1ef608d85848a7f 0x182a2c4c11b0b11) (w 0x1f323e1c5b70cae 0x282427547c581fa 0x1fae095855e8f9b 0x17fa41cc0fd07ed)) (q (w 0x24c34e45358a6a 0x1e32426c10d143a 0xa641ed478d82ee 0x3f44584857852e) (w 0x175c31d85fa90bb 0x101417f83a08c77 0xc2429743a1903a 0x150e1e785428613)))) (q (q (q (w 0x1dfa401c8030711 0xc24509477f8d62 0x16442f8824b07f2 0x175c1e7811b01fa) (w 0x1742184c1270b22 0x25f240ec9cf0ece 0x12ac2d8488d81fa 0x12ac29d45f58bea)) (q (w 0x230e07e83f89163 0x26e21dec0fd0779 0xcac2f548d38d46 0x5cc4b448db8b9a) (w 0x46c43a85909213 0xe3c1e783b507ee 0xc241b4885707ba 0x1ed42b243f781fa))) (q (q (w 0xe3c1e783f70756 0x16da184c0fd0612 0x160c2d143f78956 0x20ae41588cc8f6b) (w 0x2496039808f0161 0x15ba4a6c4d51119 0x43c2bc456f824a 0x220e140888292cb)) (q (w 0x18ee300863b0b6d 0x1cba4b4c6910ac9 0x21a42e4472f83da 0xf7418480e301ba) (w 0x217432d853c81bb 0x1e6e07e879a8cb7 0x21760a9809b1259 0x16943d384ed0b8d))))) (q (q (q (q (w 0xf3c32d873310ba 0x1b6429e465b8b82 0x287408d812d0afe 0xc2406e85b90cb6) (w 0x1b6607e8a2c8cb7 0x1cbe133872f04c9 0x271a3d3c09b0449 0x122242ec0fd079e)) (q (w 0x514454825b06ba 0x21a413b82750fae 0x1f5e0ea84ed019e 0x21761ee865b10ba) (w 0x1b1c42e87d71221 0x196e1ee80dd0cb6 0x1f5c07e85430b99 0x196c2de86c70f7a))) (q (q (w 0x37606e83dd0612 0x172207bc0fd01ed 0x7dc34145438612 0x168a3ebc0cb0cb7) (w 0x217607e857b11a6 0x1f43e580fd1005 0x25fc29a82d50e22 0x168c4c0885d0efe)) (q (w 0x3742a187d70af6 0x3f41e785e307ba 0x9dc0c282688a6b 0x15ee0f9834901be) (w 0x150c06e83dd0a6a 0xa043e6453589da 0x1a64341471181fa 0x117c2de871103e6)))) (q (q (q (w 0x173427685990bd2 0x178c1ee83090a6a 0x21342bf453581ba 0x3743eb45998236) (w 0x1ac4275469987ba 0x260434c80fd0236 0x178c2cc86310b46 0xf7406e85350612)) (q (w 0x37429a85990af6 0x1004276830907ba 0x7cc04e84be81bb 0x13b406e44018f62) (w 0x12fe06586f281bb 0x13ba275c0cf10d1 0xcac2fe453581ba 0x15240e887ae8af7))) (q (q (w 0x13f407e858b0f36 0x166416a89c28b33 0x90400780b88b33 0x5142cc89111452) (w 0x106c072827701c6 0xe241c3807d09d6 0x1adc09383cf107a 0xd7440e81270bae)) (q (w 0x12ec3f140e58b92 0x3962e4835d01ca 0x260c0a984bd1051 0x3962e4835d01ca) (w 0x5121c3c14f13a9 0x229c275827711f6 0x37418485c901ca 0x1a42072c3dd0a6a)))))) (q (q (q (q (q (w 0x174c2d385570256 0xc5416a857a8b33 0xef22bdc0fd062e 0xb5427e8a1d0756) (w 0xef62dc85c10b86 0x196a2fec3cf09d6 0xf3c1de85fd01be 0xf74184853501ca)) (q (w 0x1a22072c0dd0bc6 0x17ac27e87bd097e 0xf3c07285cd0b7a 0x39606e83dd0612) (w 0xef22fec0bb01ed 0x38c36343bd879e 0x12ac3f9468989d6 0x1a2435b863a8d33))) (q (q (w 0x39429a8309077a 0xef61ee85e301ba 0x3941de84070bd9 0x23ac34c85aa877b) (w 0x17b420087bc8bdb 0x17341e7885709fa 0x17ac2f383090b7a 0x3942038535077a)) (q (w 0xaa06ec5e301ba 0x2644147402b81fa 0x13ac06f882081cb 0x37e06e818107ba) (w 0xef617f82f50d85 0xd961b283690f71 0x164206fc0df0a85 0x1d441da84bf0426)))) (q (q (q (w 0x175c2fd85b70292 0xbfc17a844702e6 0x150c1ee836507b6 0x18c42d189d310ae) (w 0x84e06e83a101be 0x84c06e83a1148d 0x1e2a06fc54301be 0x14242df85a50cc6)) (q (w 0x3741d0830913ee 0x19442db421381fa 0x111c0b986050bf6 0x18c42d189d309da) (w 0xbfc06f8213077a 0xe841b283db05ea 0x170a109c85701ba 0x2574329430989fa))) (q (q (w 0xf6c17a85431392 0xe8442b80df06ca 0x3da06ec21301ba 0x3f43ce40df8076) (w 0xbd609285728427 0x163a1b2c1250ae9 0x47c3f443a18236 0x12842538606823f)) (q (w 0x16cc24d85b4877b 0x117c2ff43bd877a 0x117c30043db8baa 0xfe225fc5d70803) (w 0x3f41e080fd060e 0x3e607e80f8860f 0x3ea1e0c0fd07f5 0x3f41bf40fb81fa))))) (q (q (q (q (w 0xdee07e837a86ff 0xc4a1e1c0fd0785 0x3f418a431381fa 0xc5e07e8316862b) (w 0x1f6a1fcc0fd0c69 0x3f440743fb81fa 0xb607e802c8a13 0xb6a177c0fd05dd)) (q (w 0x3f400642db81fa 0x14d607e87f6801b 0xbb21b9c0fd06e5 0x3f408b42ed81fa) (w 0x147e07e851e822f 0x12c2235c0fd08d5 0x3f41bc44b181fa 0xde60b4814481fb))) (q (q (w 0x3fe2ac80ff0af9 0x150e41f84930289 0x16022acc2a306fd 0x16ce2e585a70fbe) (w 0x9622f6c2d10625 0x228c0d946078052 0x18d616e869a8c63 0xcdc31dc6450b2d)) (q (w 0x1fc1fc46518d36 0xb2e14f82ca8ca7 0xe661cc839d0a2d 0xfe21cec98f0b45) (w 0x5f420546638052 0x1a260e681b31176 0x255a34cc1531061 0xec18a41e983d2)))) (q (q (q (w 0x1ade03e83f88d63 0xde2388c1690bc1 0xc9c1e0418b8316 0xd861b0851086f3) (w 0x74005815f0311 0x3e407b81a9034e 0xd6c3c9400b83f6 0xa4c0058290803b)) (q (w 0x10bc11c88148017 0x19bc3a1415f82a2 0x138c25883c08313 0x1a0fdc4d709be) (w 0xec0054007834a 0x12c606488be834b 0x172271c27d0a01 0x2742288c0b10c2a))) (q (q (w 0x422337ca2111ea 0x8d40a2475180ca 0x1e2e140897e8eff 0x1e2a1e2c3c50fdd) (w 0xb043be479b88b6 0xe3c1bc42c7858e 0x1ebe1c788388f3b 0xc923d8c1f112a1)) (q (w 0x1a43d047b9913a 0x60444a47cb81b6 0x1f5e25e84888f9b 0x8823edc1511061) (w 0x54c21247df8476 0x59c23984368fc7 0x113438c4167883e 0x19c08544438886)))))))) (q (q (q (q (q (q (q (w 0x1336266897e8fef 0xf0a401c0df0b45 0x6a42d1480f85aa 0x90411f8144902b) (w 0x215e14f8316909b 0x217613e84cf12fd 0x392094c12912fd 0x5f44ec40e58302)) (q (w 0x234e1e788389147 0x230a475c06d1079 0xb7445548f58662 0x24b632483210646) (w 0xc8a4a8c45512fd 0x3540234957807e 0x5d437d495d836a 0x3dc12b8019000a))) (q (q (w 0x145a0bac27d0f1e 0x21fa12bc3910726 0xf543e246fb80ce 0xc8c16088488f8b) (w 0x101c3c042c18642 0x604414815300d2 0xdf44f785849093 0x8ac2e3496d87d6)) (q (w 0x1ccc369897e92fb 0x17ac06385c29323 0x26ce253888c9363 0x22324dcc3951071) (w 0x13640d3488d88c2 0x26f41288696937b 0x94613e81c30076 0x26f606d87250f41)))) (q (q (q (w 0x69209ac13511e1 0x193a0d2c4d909ba 0x23c60c081b502c2 0x22824e1c0d51331) (w 0x74402088a90812 0x3a24e3c8f10302 0x17f453349c9819e 0x273e0e184d909ba)) (q (w 0x8824eac3950781 0x27024ecc23503ce 0xf324eec1bb0386 0x5121e5c3cb0e0a) (w 0x3d40d98705839e 0x166c4bf41e783ce 0xe5e1cb853293cf 0x23b641c88ed06f5))) (q (q (w 0xbf24f9c4a50c11 0x27cc2f242fd85e6 0x280e0e1860493e7 0x11fc34287df0a85) (w 0x1e5c3c087dd00d2 0x58c3a0468583e6 0x287e0a988ba8e83 0x1d4602187510d25)) (q (w 0x164413e80d50b29 0x28f604b8592945b 0x1f7c2d087db0055 0x1874134818d028a) (w 0x165451e895503e2 0x1644516859304fa 0x16422c9c28104fe 0x1b122cac695012e))))) (q (q (q (q (w 0x108441245a18192 0x10c08485a10276 0x164c2c886950b2a 0x13a402a8a548843) (w 0x35c2b585bd00d6 0x20e202ac27d0fc2 0x43402a44e99096 0x1e5402186c50212)) (q (w 0x25c02181090262 0x1a542c985910842 0x9f406a85b880ab 0x164408580550b22) (w 0x16e447385928843 0x7c4112805504fa 0x1542dc842101aa 0x25c34a859104fa))) (q (q (w 0x1cca02ac5910d2a 0xc8a02ac05501e2 0x182a179c32505e6 0x1eac192c5e5072a) (w 0x12d2210c4ed071e 0x89c246860b093e 0x1b411085e51306 0x164e0f9806510c2)) (q (w 0x2341138a29051d 0x54c35388d11052 0x165641d826b03e6 0x165434184050d09) (w 0x1dcc41d818d03e6 0x1686157863e8b2b 0x108427685930b29 0x254c3a082248843)))) (q (q (q (w 0x1dcc0c681f30a82 0x164e4c1806d1076 0x175c276842101f9 0x10444b8442180aa) (w 0x174c2ea87a90852 0x10462e784210c26 0x51c20884bd0b25 0x260c20287248823)) (q (w 0x1a9c25e84298f2e 0x165610e81f30822 0x8740f986a70851 0x19341c681288853) (w 0x116c4de872513c2 0x1540f986a70b46 0x1b22094c4210ba6 0x4a40bf8973032e))) (q (q (w 0x16542148207028a 0x4a610e81630822 0x58e3d8818d07c5 0x25c32585c50b01) (w 0x21242d181c30522 0x174c02a826b0f62 0x10840f981290442 0x7cc094822107c6)) (q (w 0x25c4bc85808253 0x155c1f1826b00aa 0x1ec40c681450472 0x20a411383e30406) (w 0x1d02094c1290ee2 0x13ba103c773031a 0x8842c98411897a 0xedc279442983e6)))))) (q (q (q (q (q (w 0x168c0c284db087e 0x20a4424814702a2 0x5143d881730136 0x262c2c9820b02c6) (w 0x164c208842907c6 0x4a621080550252 0x88411282071075 0xec4e7420783e6)) (q (w 0x104626e86e6876f 0x54c3d881630309 0x28dc0348781080e 0x58e51b88290442) (w 0x159404b89790b21 0x80c0c681450472 0x13743d883e304d6 0x178a0b1c163044e))) (q (q (w 0x28dc0b1820701b6 0x70c5084163941e 0x15ac26985728843 0x3644e186828853) (w 0x43c09085910a9a 0x10c39144db821a 0x9a42378799030a 0x136c2bc80d304ee)) (q (w 0x136e2f18a0f021a 0x1c5a2c9c3050ecd 0x8d43c2459582fe 0x174e0648a588b8b) (w 0x57a31fc4670d61 0xbfc2f9415f83b2 0x69e14581a683b3 0x15ea144c2890f1d)))) (q (q (q (w 0x1294266428b8b26 0x1336252837c85ff 0xba22bdc4a91215 0x9f41b942e98086) (w 0x164e1b8896c86e7 0x2a13ec27d1055 0xa044f4400b8506 0xae257802a8507)) (q (w 0x164a0c4c09b0311 0x6042214593894a 0x283c26d82648887 0x17cc06989648be7) (w 0x136c2f187890b22 0x14642f244db941e 0x178c06d8a0e8be7 0x137411587388d0b))) (q (q (w 0x1a1450784db0c16 0x108a358c1630b6e 0x124425c829d0e76 0x1d7c3eb890d028a) (w 0x196c245883d0912 0x63451b85e306be 0x1ac4507826904ca 0x137414846b18d0a)) (q (w 0x136c35881bb04d6 0x136e507868504ca 0x178c26d84071069 0x65c22844db946e) (w 0x1ac606686f08d0b 0x26a21d7c3af0e29 0x35c46446f18376 0x186443183208e2b))))) (q (q (q (q (w 0x58c0f986608e2f 0x1ce63c8859082c7 0xf023b3ca2f0781 0xdc43b347719246) (w 0x1e1622987ce8f03 0x156e2ad807f0b55 0x25fa0cac19501d9 0x5ac45447918942)) (q (w 0x31c2dc47979132 0x203a2c0c5810b9a 0x22c42a247a9818e 0x1f3e1ae88168a8b) (w 0x17c2144c07f0511 0x7e40f247e19206 0x7e61fb85fa83cb 0x180a1fbc97d0b49))) (q (q (w 0xc0a407c5b10456 0x72429b481786f2 0x23c53445378b16 0x20ae3178924904b) (w 0x1c241ac32b0629 0x1b742e4483d811e 0x17ec0a485b68dbb 0x1c160e9870490c7)) (q (w 0x22c630284570bf5 0x6660cc81df0c11 0x29636280a50d25 0x23460a781d302e1) (w 0x136420783c50909 0x17ec21384ed09ae 0x283c164877d124e 0x288416685e50586)))) (q (q (q (w 0xb0e25c843113ee 0x1832164c12b0ac9 0x18b449385e5074e 0x283c4fb8a21053e) (w 0x112444a85a2859b 0x20d430243a78052 0x1e642c843c589b2 0x13f44fb810d0236)) (q (w 0xf1401483cf0c0a 0xa6414b84ed07c2 0xf162eb82c3059a 0x1204207c0d10e69) (w 0xf1416387f10992 0xa5c14c82c307c2 0x283c4fb84ed1442 0xf2c1a987b28587))) (q (q (w 0xf16171882d053a 0xbec3e38359115d 0xb8c3f78405078a 0x35c0888838878b) (w 0x18543dd83ab0e92 0x101441683c5071e 0xf3c51082e30fde 0xb0c50789f709da)) (q (w 0x20b44eb85788223 0x181416189f7079e 0x44608885d709da 0xa3a1e2c4fd0c09) (w 0x15e426e81250dba 0x27dc0888227105a 0x28e05186b08223 0x70c051828d01d1))))))) (q (q (q (q (q (q (w 0x33400f89990b46 0x8fc2c8854d028a 0xb2408d812d0482 0x89c30289f7021a) (w 0xf8430284fd0147 0xa6414b84ed079e 0x9062eb81110586 0x168c0e480410a99)) (q (w 0x89c26e89190526 0xb8c30c83e10146 0xa5c14c82c30482 0x181450789f70222) (w 0xcac2e140a389da 0xb84051873e8223 0x90650789f7075a 0x18141c787e90bad))) (q (q (w 0xa3612082c909da 0xa3416388050765 0xdc41208a0f13ee 0x190c17086448483) (w 0x28c51082410bca 0x1812120ca0f13ee 0x175c16884ed0c22 0xa364fb8a0f05c6)) (q (w 0x179449384310599 0x28c4fb82410ea6 0x1e7c2b242c39442 0x2ec3a985e509ba) (w 0x28c1e480d70b22 0x213c510824113ee 0x159c07c42cd9442 0x22417184dd074e)))) (q (q (q (w 0x1d4c2f285910b6e 0x28c4fb8a0f0482 0x101421f82cd1442 0xf2442f80d70666) (w 0x27dc5078a210146 0xa74161828c8483 0xb84510824106a6 0x9064fb8a0f05c6)) (q (w 0x28c120873f13ed 0x90643c83c08147 0x27220c2c1850ca9 0x1684483428d80e6) (w 0x1702161c1f506ba 0x1f62166c5c308aa 0x8140584353817e 0x27d42d540b1816e))) (q (q (w 0x8164ff85b2816f 0x152a1d3c74901b9 0x7b426d43ad825a 0x7d44a741ed946e) (w 0x120620283328767 0x12161a783a50711 0xa7225cc34f1115 0xd822d9c805058e)) (q (w 0x22c3ca42bd857a 0x48e09188c286c3 0x85a100c7790401 0x1194209460d90f6) (w 0x107426086408827 0x224447c829c8c23 0x19561ca83788c33 0x1e6626d81f7146d))))) (q (q (q (q (w 0x279a3cfc3050251 0xbc2c547b38336 0x58c4e845498a92 0x8940b7894482c7) (w 0x46c2c547bb8446 0x14c02880e88f8f 0x14e16f84e080a3 0x1d823f7c02f0a99)) (q (w 0x274417187b104ba 0x1d861f1879f146e 0x10223d8c0db14e1 0x1e9401547db8fb6) (w 0x1fec41387f18c16 0x18740a287df0fb6 0x5fc1e6895500de 0x274417187610f62))) (q (q (w 0x274406d879f146e 0x1e7e51087618f3e 0xd7c24483670441 0x7d426d87610146) (w 0xd9e3b089f70f3e 0x1cd23b0c76113ed 0x1d843cfc06900ca 0x7d426d436786ce)) (q (w 0xd9e1b38761946e 0x1fee51c84c50f55 0x230a35ac6b50b45 0x22cc4474827921e) (w 0x5043ac483590fe 0x213e0fd878a8eb3 0x80242fc44d088d 0x159a100c33306be)))) (q (q (q (w 0x10da445c10d020a 0x5620b7c41f02de 0x1e2a0acc1650056 0x19341c6443788c2) (w 0x26438a464d86ba 0x129c448c6090e2b 0x147244ac4ad0bca 0x12e434548af807e)) (q (w 0x182420284ad0bca 0x1a2e1078675094e 0x1a2c2ff82d50f89 0x83c44a8a090942) (w 0x3542e380c913d6 0x179428e85d50216 0x83c2508675095a 0x22ce25685e50132))) (q (q (w 0x2641ae88570719 0x175416a802909be 0x182433a88b30fda 0x17fc25685e5094e) (w 0x225450484a10d16 0x163e250858f041e 0x2852345c4bb0e19 0xbcc14e485789da)) (q (w 0x22ce4c38322912b 0x17ea473c3ab1001 0x9418144ab8956 0x1fa43db402585d6) (w 0xe3c42b88390cb2 0x196642b82408607 0x1dc13c8197102d 0x4c401080eb01de)))))) (q (q (q (q (q (w 0x3741c7824b0cb2 0xc0c064840505d6 0x163c3f686450e2a 0x12b42f284ab01e2) (w 0x90206ec4a70c12 0x32427440ef807a 0x2641c7810b0eae 0x1e4c07784ad0bca)) (q (w 0x129c304835d0132 0x17941c784ab10ae 0x294434e40ef895a 0x12ac274813102aa) (w 0x3bc06e820f071e 0x35c04c875a82ab 0x91c0aa419786b2 0x374255819701de))) (q (q (w 0x12b42f284a70c12 0x3bc1238241041e 0xe3c255885701ba 0x37610784ad0bca) (w 0x49a077c2af1129 0x1794253860901ba 0x268413440dd895a 0x65e03787a082ab)) (q (w 0x90651b873513a1 0x4ac119427980de 0x17f42f683cc8467 0x1e411f820c8607) (w 0x8fe0fe86a6841b 0xaa1ccc0010731 0x248419144e982a6 0xc341e045ed836e)))) (q (q (q (w 0xce61558338861b 0x5860b581610845 0x2564131819111c9 0x50a0c8c1530366) (w 0x1d1a0c3c187011a 0x1582211c489097a 0x25fa25ec55708b2 0x1eac30445fd894e)) (q (w 0xf441e986ac8cb3 0x1c5646286088d5b 0x175230cc6190ea5 0x15423a3c54b0062) (w 0x17922a8c78f10da 0x258c2f847538696 0x122e24586088eaf 0x13323a9c7530fb1))) (q (q (w 0xdac37c44cd871e 0x1eae01e810a86d7 0x221c47888d90289 0x208430447b78302) (w 0x1fb647186088fb3 0x121c3ee86f910d1 0x168a40bc1f70666 0x37c2eb482190fe)) (q (w 0x22564c381b690db 0x125640584950e19 0x1822386c1cf1281 0xd6430446c98d92) (w 0x7be0f7860886b3 0x1822249c4930c11 0x12243044487890e 0x101620286088913))))) (q (q (q (q (w 0x182224bc477092d 0x11dc20541f783ee 0x120e24186088817 0x18221a7c34f0c11) (w 0xd7c304435786ae 0xd761ae860886bf 0x18220f9c1f30c11 0x7d430444918922)) (q (w 0x197e32f860883eb 0x10223a4c7490c11 0x1de4304440988ee 0x202e40586088ef3) (w 0x1822404c8090c11 0x1f9c304462d8c5a 0x1f763ee86088fcf 0x182241fc83f0c11))) (q (q (w 0x229c304485390a6 0x20ce23b8832914f 0x2452452c8a50c11 0x21a430448c588ee) (w 0x1efe3df860890d3 0x1822471c8f90c11 0xc0430447318e62 0x126624c86088603)) (q (w 0x182247cc91d0c11 0x20a430449039292 0xfc61f886089053 0x18221efc3df0c11) (w 0x13dc30448c99192 0x15062a0860889ef 0x1822440c8810c11 0x192c3044907932a)))) (q (q (q (w 0x242e4d386088c97 0x176a23ec47708f9 0x63c30445db88ee 0x17de23b85f6831f) (w 0x1822486c4771441 0x20dc30443418682 0xcce1998608906f 0x18221dec4770779)) (q (w 0x190c30444eb89d6 0xd261a486088c87 0x1822397c72f0c11 0x49c30445138a26) (w 0x196e32d8608824f 0x19ba2a7c54f0c11 0x1dcc304466f88ee 0x1f5e3eb86088ee7))) (q (q (w 0x1a222a1c5430c11 0x23ac304468988ee 0x245623b89c691d7 0x1822366c6cd0c11) (w 0x232c30448499092 0x20ee41d86089197 0x1822094c1290c11 0x11dc4e84207840e)) (q (w 0x16862d08608923b 0x27ca428c8510c11 0x1634304492188ee 0xe9e1d386088b1b) (w 0x6620c2c1850c11 0xb0c304419988ee 0x1f3e3e786088587 0x1822240c4810c11)))))))))) (q (q (q (q (q (q (w 0x25ac304464d8c9a 0x1f6e23b87da924b 0x182243bc8770c11 0x121430444b98972) (w 0xece1d98608890b 0x9023fdc7fb0c11 0x2634304424188ee 0x8061008608924f)) (q (w 0x1822345c68b0c11 0x11dc13c492f925e 0x11de4cd860884f3 0x1822211c4230c11) (w 0x205c30446198c32 0x125624a8608902f 0x181229cc5391029 0x128c4bf460988b6))) (q (q (w 0x2506021851c902b 0xf824a2c27f12fd 0x207c071875f0dfe 0x1e0c38381b28dff) (w 0x9fc37f88a1071a 0x9ac363810d0d8a 0x354134806f0a06 0x239c2af49498132)) (q (w 0xa3c11582290bfe 0x9a4135806f1292 0x43406a827f0a06 0x52c0f048e78d8e) (w 0x7ac0a28945103a 0x5ec06a80990d8a 0x252647381810816 0x1c410480e104f5)))) (q (q (q (w 0x1b1c4a48265129f 0x239c06a809902f6 0x27f41ee80249293 0x52c14e846d08e2) (w 0x20740f08807083e 0xd440378265128a 0x235c0d8840b1292 0x1b14473817b0302)) (q (w 0x35404c810b007a 0xd740bd894e804b 0x943ec81f710d2 0x9606a80990d8e) (w 0xdb4070820900f5 0x1c61c48071014e 0x175a03dc27f0dcd 0x1b1413f897f08be))) (q (q (w 0x9604c802501aa 0x7dc434835d00e1 0x129c038c0990d8e 0x982012c0d5004a) (w 0x20c411381b10e12 0x16dc375898503e2 0x264363810b021a 0x1bfa012c0d5004a)) (q (w 0x21fc447891d00de 0x264363879910ee 0x1dea012c02501aa 0x117c2e040a781ae) (w 0xef44bf40e18b72 0xdb648e897e84c3 0x27ba1eec4610b45 0x17a2236c07d0d4e))))) (q (q (q (q (w 0x11542d844719396 0x12944bf46ff8b5e 0x1dee19783c08e13 0x179243fc297147d) (w 0x12941b648d78e12 0x6e00d881a86db 0x1ab427880c501ee 0x21c1e088390572)) (q (w 0xf40db48e790ca 0x90a4a2c14f03a2 0x292c07f42038406 0x10144c4424380fa) (w 0x17b44a184749293 0x17b6020833d0642 0x9524a1c32708e9 0xfcc2f2494f8176))) (q (q (w 0x1ff609687fc92a7 0x1f522b5c1250ad5 0x15c23eac13f02f6 0x19c4644571824a) (w 0x32199c7150666 0x324379400d8696 0x258e22c85c28de7 0x48a4b2c81d06d9)) (q (w 0x102a091c54d1246 0xe541ed496b8c9e 0x25c6019828292db 0x17924b9c07d0505) (w 0x6c445c496592ca 0x181245cc0d50a06 0x281c252860112a2 0x107c239830500aa)))) (q (q (q (w 0x25462058043036e 0x42c408807d0c19 0x15402185b501aa 0x1322306c4a5060a) (w 0x26fc37a820b099a 0x3540a788b913fa 0x354085807d00ce 0x183420c829f0086)) (q (w 0x1d9a266c951028e 0xc9c4088751021a 0x133602184cd1136 0x23c40a280d5110d) (w 0x10c266860d8302 0x10c0b381b6899b 0x85c2db41678816 0xc1402a8167028e))) (q (q (w 0x12bc408887b094a 0x35408586fb00fa 0x267c2f284cd0086 0x59e20588ba80ab) (w 0x125c26444cd8302 0x1dd415884ef0532 0x514382816b02c2 0x15406a88e5110e)) (q (w 0x58602a84cd0366 0x5ae0d880d505ad 0x7fc396869512c9 0x257441a42d789da) (w 0x153409086e6899b 0x182c34a85b70af2 0x9ac4fe84cd05ae 0x6c40d7814502d6)))))) (q (q (q (q (q (w 0xf40b0814f02a6 0x204443d412180aa 0x41c0868695051e 0x1c1c13581b504ba) (w 0x354083810d04d6 0x1a5438441618d2a 0x193a0b5c4bf140e 0x1540b541af9172)) (q (w 0x5860b081af0bca 0x5ae503869511ad 0x20720b0c12102c1 0x584306816b09da) (w 0x287a0b0c12100aa 0x4840b0815312d6 0x11aa02ac5a300aa 0xf2a090c22b072a))) (q (q (w 0x128c280416185ce 0x25ea0b5c5c30b7e 0x191a0d7c5a307ba 0x25fa16bc383074a) (w 0xc9425b42e7921a 0x7f60fe87308707 0x2821e5c3470ab1 0x27e178809f057a)) (q (w 0x1a3215ec0991281 0x20141ff42f18052 0xa741b78618896f 0x101440488131206) (w 0x165c15784b6899b 0x109c25944b785c6 0x140620282468967 0x1b1403480670d99)))) (q (q (q (w 0x16fe20283328ab3 0x6da306c405106d 0x185434d461983a6 0x1bc407c46158b2e) (w 0x36c53946478526 0xdc06280f68d2b 0x18660a786188d9b 0x281a373c9fb0e5d)) (q (w 0x200c486891d0d2a 0x3642bc8591021e 0x247426e80bb019e 0x43e1b385d7121a) (w 0x6241ad809b0eb5 0x66c087891d0313 0x29cc2d144dd86ce 0x281c08784dd0de3))) (q (q (w 0x1d3440f410f921a 0x2434134806700de 0x36c503891d05c2 0x2434390891d121a) (w 0x1c8448e44dd923a 0x44c1fa46fb921a 0x23c3a6470780fe 0x207c1ad87070aca)) (q (w 0x6042d1810f0b6e 0x175c26e82e1121a 0x281c48e86fb05c6 0xd6c0538742821f) (w 0x247450386fb05c6 0x164404c810f0b22 0x29ac3f4410f821e 0x1bee1ae838889bb))))) (q (q (q (q (w 0x1d2383c2e30e91 0x2474130407586a2 0xfb400b81e48e13 0xfb628c83f30432) (w 0x72390c84b09f9 0x174c0ab401d8136 0x48a0abc0970192 0x283a091c5791096)) (q (w 0x12cc24347498f32 0x51c26d84051196 0x128410a821703ba 0xd7425c880a890f) (w 0xd7434544b3880a 0x1472259c4b30df6 0x1a2e2f284b980fa 0x21523a6c1a10525))) (q (q (w 0xabc1c7862f06f2 0x2242b085e51496 0x3e42d8807d00fe 0x66c3c5859d0e9a) (w 0x219a1bcc7b3101e 0x2428d45618262 0x1e3c1bf8393002e 0xd2c252886501f2)) (q (w 0xe4e1af87a081f3 0x237a28dc23b0bc1 0x178639987e503e2 0x1dd639980d511bd) (w 0x1e6646f899d0e65 0x87410d81550e65 0x1dd446f85e10f32 0x9fc2db82810b46)))) (q (q (q (w 0x78410dc97f02ab 0x9fe4d686ac843b 0x4fc0e9845108e9 0xa405d87b68503) (w 0x852228c3f30a32 0xe3c39b421582aa 0x1cce0aa88888bc3 0x140a39bc89d0e95)) (q (w 0x11a3a5c27702fe 0x168a3bac8f1122a 0x66c3b447998d4e 0x18f417d88fe8ed3) (w 0xf7c3f684070b66 0x1b403580650e2a 0x1c564e6891e8c7b 0x86a336c2290cd9))) (w 0x6ec02e47b38cce 0x5541fd47e5864e 0x7f7 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27447607302),(3,18278953901343959779609825784405262378),(5,4058499894838886129678),(6,6612357719400096767539256075337800),(10,53198934889711963091353740),(13,36876480659258539616886795),(14,1040451924875927735),(18,118210050777247),(19,15906078861),(21,15436537977),(22,463914747386011655),(40,63173310847859545213141137),(41,8670987641972487307438),(42,69823362131476081516896302),(44,12550840477),(56,968376734893424754),(58,7933059316282608001174),(61,66524480462880),(79,1886481995069333603016906320723974),(81,16711630971),(82,8006819269330750095513),(83,1040451924875534486),(84,10201727009),(87,55616786528941771532173456),(88,7969808679346279465096),(91,8043618185727237677083),(96,50033282474013),(110,716137765653635104),(111,2914864812663677116442),(112,1053955574985515066),(114,8670811983985236181024),(119,8523364152535823220878),(122,1085468127255675049),(123,279240771163602958),(124,2332729671694228797346510448877590),(125,279240221072211982),(126,16644882615),(127,963870386419859479),(128,120410684514446),(135,14429413491),(136,1080966170586767418),(139,25840603807761),(140,86871620321313),(142,85772108693537),(143,74960263689511699854344224),(144,302093943945616685594185228320),(145,119860593131664),(147,118761685508210),(148,102816619053134),(154,65289410557456870878118033),(158,8194395573819109755978889587687464),(161,136351858401432),(165,1085494518957334697),(166,1085481322938507406),(170,63),(171,927842140230508701),(172,126455045496953),(175,8892371075658583056529),(176,8634062628077853442202),(177,128657491681403),(179,8634116675671562698867),(181,594280738954348670929697456175),(182,9150666051479267631279),(183,9150666051479267647654),(186,264937304471315608136763826202),(188,32038452888361113923944458),(194,70729097265501268822294642),(195,74962034730104752700743831),(196,8080642291466648273050),(197,101716906614955),(199,1058472919582482546),(200,8523238035801391882410),(201,129206173704365),(202,66497783078335928956305556),(203,1053962723153830042),(204,4501523500381562552346),(207,34760712756848120325087279),(210,4538254852894545412127),(211,4058499894839557218318),(215,8633859932003519160335),(229,33851841631294956146851856),(235,72845455256526777952116878),(236,15906595021),(240,128658297176175),(242,4206118888923669282822),(243,72844680538322124993282214),(244,118209849516213),(246,128655411290235),(247,12148170866),(249,102816619585650),(250,12282388594),(251,12550824050),(252,15436529783),(253,4464648056321144643616),(254,1117016964818444402),(256,136354610241650),(257,1116996623853338792),(258,74961296950412145920163890),(259,842273745968218226),(262,75264635128894884081279129),(265,355801964828868625),(266,531455546046693398),(269,8188248174),(270,1053968770467315830),(281,66523607801873),(287,8523229028602338467990),(288,945869731537051763),(289,69823436008529866393845783),(290,136351858475160),(291,8523413693780991590574),(294,4538444011226526048294),(296,37178638273127314790547487),(298,517946946456313882),(299,224306345467980),(300,463918595744325646),(304,9150404782770046746686),(316,932343539492151411),(318,69822218379288214724108320),(319,28110882937750955271315466),(320,72846414752957380297089193),(321,55313890766013748052492302),(322,409860003831472142),(323,544997681010171936),(324,247715573772009497),(325,8855491047726470709262),(326,6936818032816577257612),(330,36271058496239748084465688),(336,531472590087725078),(338,100616052662426),(339,968390482010407065),(346,70730646931632093518160014),(350,1040449725315539103),(351,986402131404865678),(352,995414828620832910),(353,1053960524197716082),(355,1058466323519627465),(356,1245217),(357,896275155826376783),(358,1080992565912526906),(359,102814941667361),(361,27506272503543844001349638),(363,8006855315719552426126),(364,3911061066183834984454),(365,2231327526893942601917421891158086),(371,837734409595371582),(372,70730646931632093517963423),(374,549489187485909018),(375,495447091603677254),(376,78618772627481),(377,113813212414094),(378,128653330300961),(380,111611974221965),(382,129206643695786),(383,517974436394754110),(384,9150602976892477169778),(385,4442367671264627556832459066957838),(387,36876333089811752148008986),(388,8855274875494112641056),(390,499947942451609615),(392,118761685434439),(393,495439944778072078),(394,495439944778039310),(395,495439394686681102),(402,16644751449),(404,66525755678752),(409,124259512541298),(412,1085494517682487497),(415,132505379938449),(416,9150580471538589622386),(417,117112015798416),(418,8855414550312466382990),(420,846779546565058674),(423,118211795902578),(425,4501419935184130924573),(427,14295916658),(428,120410953375858),(430,14430134386),(431,14698569842),(432,96217938993297),(433,1117012018962522312),(434,131951865233441),(435,13893034107),(437,136355885293757),(438,981847948068053054),(441,3394610784961363705887),(444,337599989024353938238641815246098336579615),(445,531473140380483606),(446,531473140380385302),(447,531472590289027094),(448,977399330801049742),(449,9150548897408568066104),(451,1121523314097250473),(457,1053962723153625202),(459,684626314170916880),(460,400862149955633158),(461,32437673631766),(462,127005942538286),(464,136350046027809),(467,8154429267762761384050),(470,136349106503713),(471,66499000149073489048109087),(472,1053944579600900150),(473,1040432130981847154),(475,463043376430113066134853124127),(477,3758489631),(478,136351656632435),(479,50033684906013),(480,5906235424),(481,549489187821797402),(482,131947569995808),(483,8634067138824709456076),(485,7785057480492148449302),(493,1117021364273741935),(494,11677851755),(495,986407080079573106),(497,12617998487),(498,1117005966949933088),(499,30789479956497),(500,463918595676954641),(501,517963990832963654),(502,160632220450346047419922105410513134600198),(503,136903627759817),(504,8338770595064497520754),(505,391843406298734606),(506,355810211233259542),(507,1116994974383554617),(508,17594266599438),(509,67077591982135),(511,1085484072322023622),(512,15704383567),(514,129208120270962),(516,15436898419),(517,15705333875),(519,1058466323049865373),(520,554009278647033888),(521,8375353290849712988198),(528,8855491099951259574315),(529,7748465774756885626994),(532,1053944577856069660),(533,100615985512481),(538,113252852031503),(539,67078129016879),(541,36876296263881448235851818),(545,8670987630975357657242),(546,8670987641972487217325),(548,113260301246479),(549,1085496717980852429),(551,1058458625931321514),(552,71031291772820798623186975),(565,36876591438802725848416288),(566,571994192503022884788084400151),(567,1294369),(568,1080992568060010586),(571,8671010163818981802098),(573,15435948079),(574,136353804116083),(575,14161477815),(576,129208119681138),(577,124808731189362),(578,968391028141899890),(579,571965477083424347134368342038),(580,134154512908402),(581,124258908258418),(583,981886983952359457),(584,136905641074802),(585,136905640812658),(586,9150643533480057020530),(587,134704402956403),(588,1117016964482875506),(597,15436013623),(600,100615985537177),(601,1058472920454709362),(603,8892389116448727556303),(604,1040449725315268631),(606,1080977170468036632),(607,15705161839),(609,1121524415823536303),(611,131957033476281),(613,517972787932512298),(614,8892389116448727556210),(616,3948013091778883608607),(621,15704932475),(622,7748308117430154682400),(624,1058470170803519662),(625,549504033309024303),(626,12349530278),(627,102816753819818),(628,100617059360889),(629,103366643654770),(632,26105430022),(633,1035945575932575886),(634,27179171846),(635,1058466321506164850),(636,224853617901608),(637,47834259185689),(638,62128581632032),(639,3187015),(640,71032915266509249380204658),(641,12617998506),(642,5030616993865470451630607920750618),(643,7933045790085596438560),(644,15089932092239191261207),(645,20602503174),(646,824246703410585742),(647,8670956116774760267930),(648,4482848325663525781442146834940040),(649,69823546729544850863652978),(650,66524144877606),(651,224306009833544),(652,391843406298734618),(653,136901480013993),(654,1040449725315334286),(655,549505682375499838),(656,1842005786659029032),(658,119304595562528),(659,50031738740750),(660,103916131229862),(662,62127709175822),(663,414381198463688735),(664,355818457503318033),(666,517974437468495934),(667,1080950781651591198),(668,52593586324496832644038670),(671,113259361976353),(672,16375799922),(673,1121520563573293170),(674,1035927979517992976),(676,8855148803294063091727),(679,120960977199218),(680,391234994989918279593908977686),(684,71032915230462858631528562),(685,8043600154838469697559),(688,716158662482206862),(691,10604478497),(693,102265050841121),(695,119857237147681),(696,126454307012641),(701,463919145969901590),(704,8043708259925788049435),(705,3357663238224448061471),(708,128653464518689),(710,8523287577596651708530),(711,136347428249630),(713,65893172495472089247703110),(714,1085496717980688557),(715,127008090284239),(716,8855364996969582411823),(717,131956831797359),(718,131957100232815),(719,131951059410991),(720,1040449725315604594),(724,126458199982199),(729,1058466323519627468),(733,1117010367815032890),(735,1058472920723677298),(738,12282405017),(745,100615985537169),(748,1117012568717582426),(749,126458199466099),(750,1085481321395208337),(752,1049458018310078520),(753,15705260155),(758,596757828733772546724802691217),(761,963800558974787610),(762,1080990366620901488),(763,136354877857907),(766,549502383840280631),(771,644071377401937999),(772,16107036719),(774,1058472920723415154),(775,495439944778072134),(776,1080990919330308294),(777,131956832059503),(778,1040453024387555530),(779,113813010628689),(780,1085494515534733454),(781,544997684231815238),(782,103916131229846),(783,35667370426252419142180911),(784,1117019161626460249),(785,409860003831472150),(786,9150566947543889936406),(787,4464503913093844484121),(788,1058459725644046478),(789,1058459725644292241),(790,1058473471284658290),(791,119311441690777),(792,8597218666330316988586),(793,545000433883217975),(794,8523382168583667310797),(795,1080950781651853342),(796,1035948325248549047),(797,1121523315238363340),(798,8486488680432690905202),(799,360331405596942367),(800,9150666051479267909830),(801,990912328974811250),(802,136903762043084),(803,52896629206426463334817814),(804,116562259992721),(805,101167351930994),(806,1040449723704721522),(807,1058448728514674830),(808,9187518998432672465041),(809,247715573772001294),(810,114907085987872),(811,66524144861216),(812,118761685704818),(813,1053945128820097138),(814,545000433883209784),(815,103366643671154),(816,128657491705979),(817,78617229123606),(818,136354878636151),(819,131957100691567),(820,1040455773166624934),(821,120960977617055),(822,517946396431867929),(823,990907377279524979),(824,136351656632407),(825,136353804632183),(826,136354878374007),(827,1040440377856114857),(828,4464643520833666670617),(829,4464630027627574779929),(830,463918595676708878),(831,508939747201507360),(832,968374535870169230),(833,1053945129088696474),(834,130307833036989),(835,8634058129426230091926),(836,571992983282041853086264336499),(837,1040445322906222615),(838,30238650343438),(839,1044962122311065775),(840,508936997617008665),(841,932341340871843994),(842,1058466321506164911),(843,32989308649504),(844,1040434330542137494),(845,1040449725382910154),(846,87971601817750),(847,87971601784974),(848,16644751479),(849,1117005969500332110),(850,14362787959),(851,1040432131183337622),(852,1117010367546597430),(853,932341891634380959),(854,213311497658440),(855,1117010367815278650),(856,986375740105891990),(857,1080977170870689822),(858,103366643785774),(859,83015275634702),(860,87971601817753),(861,102815075917977),(862,986391133402873998),(863,120411020517526),(864,9187519004480523329721),(865,1062978718233223343),(866,932341340804694166),(867,118210050654367),(868,1062978720179241074),(869,544965794635972625),(870,3357663239872708861963),(871,968388282987126926),(872,1085494517078286505),(873,1080992564033478686),(874,1044962120432017583),(875,1040432130981970062),(876,1117005967487270944),(877,1053955573106466846),(878,12483526717),(879,14430150809),(880,4169459582458443063310),(881,118761685950623),(882,4353683833214512390166),(883,56523739202121217682391154),(884,1117019162029252638),(885,118210050850999),(886,102816686727321),(887,129206173802669),(888,1058448729051447342),(889,118208171581593),(890,102816753819802),(891,33249407921889691792883726),(892,136355885252797),(893,118761685434482),(894,1117021357562339383),(895,1080992565644091446),(896,1080993118353195178),(897,1053944579131490446),(898,132503232192687),(899,8670956121173276180594),(900,9150566945341980917822),(901,136349642858551),(902,1085496714558021798),(903,9150639005139001606187),(904,100617193644201),(905,132505379938511),(906,581898014790398278840720031775),(907,1067469673812541582),(908,8855495625550381531290),(909,544992736429408312),(910,1058448728581857422),(911,120410617757855),(912,981870488257683488),(913,1053962723153674399),(914,128657021952174),(915,120960977617083),(916,103915594293390),(917,96218677321870),(918,986391134678106271),(919,6936818041063652671602),(920,1117016964818419826),(921,409845160357371918),(922,1058466323049865370),(923,70730683825120790693068942),(924,86871082917903),(925,7416487435123968778406),(926,129207382008015),(927,14765744330),(928,842274846687944858),(929,1035946125889749142),(930,118210788810902),(931,9150512881256066441231),(932,1917051),(933,129205167038621),(934,4095456438329897385999),(935,936862535503962271),(936,113811198836895),(937,7895755965930320650266),(938,120407194779790),(939,981847946524287001),(940,131953543487632),(941,8523382168583801094294),(942,545000979813539888),(943,120410617782426),(944,15704973435),(945,8560329705972183711912),(946,932356186829086879),(947,117657945374752),(948,1035928531555762223),(949,508967234186854414),(950,1035928531287408799),(951,1103448437078818872),(952,113259362058272),(953,842273747041992818),(954,581897712522198554209873543283),(955,8043483010116975058966),(956,1017933926604423282),(957,62128313147424),(958,1058466322915647686),(959,833266547921584281),(960,83568722837536),(961,124807925784691),(962,72544220164525770350887084),(963,127007620407462),(964,986391685037965471),(965,67078129041455),(966,481928594797748241),(967,279240771163602966),(968,549505682375163959),(969,1040449725517127830),(970,788217356233130129),(971,1040455770481967273),(972,1040432131183132718),(973,67078129066031),(974,14564335648),(975,129207314800791),(976,1053962723422486682),(977,3357699264821437128733),(978,1085494518957400233),(979,118209782366374),(980,36876185511350615042121759),(981,788217356300238993),(982,118761685926067),(983,14563377184),(984,120409074098346),(985,1080992568865407094),(986,6419876808651683659807),(987,1058448728514576526),(988,1053962173465280654),(989,8597025012095827361942),(990,119857371365409),(991,134153036587122),(992,549489738181656650),(993,136351656050720),(994,50032745603101),(995,131951999451169),(996,74961333870937287085834423),(997,1053962723153895575),(998,8671005645374336917646),(999,124259243876466),(1000,9150666051479267893455),(1001,109408990912586),(1002,8486344547104082747565),(1003,1121511768352768114),(1004,102815746965618),(1005,8375664083211111284851),(1006,124259109585010),(1007,1121496924475957398),(1008,128657490829387),(1009,1040455772025577647),(1010,5903611202507966652465),(1011,101167351980146),(1012,62128313196576),(1013,128653061865505),(1014,1035946125620854898),(1015,79167991570447),(1016,1117025213907132585),(1017,549504033309188158),(1018,120960977641626),(1019,98416962257038),(1020,534850550051423518200377278608),(1021,136903627563122),(1022,981886983012835361),(1023,120960977658013),(1024,972895731106177177),(1027,1085494518957662409),(1029,9150643533480191475826),(1030,16644243545),(1031,1117024661197946937),(1032,102815008759950),(1033,1085496717980950733),(1034,549502383840616510),(1035,136354609979506),(1036,127008761258150),(1037,4501523517975896342554),(1038,131957100494959),(1039,120960977658043),(1040,1058448728715903022),(1041,7748434238013682426006),(1042,7932928700348474990728),(1043,945841693990191136),(1044,842274297670320242),(1045,7933018773990558343304),(1046,121510733349021),(1047,1121523315976560841),(1048,102816619479190),(1049,134704403030131),(1050,8670811983992618975386),(1051,124259512279154),(1052,6174736416),(1053,846779546565034098),(1054,7933045805483725889684),(1055,16376414322),(1056,932332544577454225),(1057,15705358447),(1058,1044962122311327951),(1059,50583642439712),(1060,56524071293057989585592434),(1061,14631010397),(1062,136901614207129),(1063,36876702119279263941517344),(1064,1121520566325100658),(1065,120410080764018),(1066,1058460275534569670),(1067,16174211127),(1068,136354006221005),(1069,3357699267022003896351),(1070,64878904459323),(1071,1085496716369961130),(1072,127008023109787),(1073,126456051392551),(1074,517963990832963606),(1076,103366643630194),(1077,932333094467453073),(1078,7600337807385903226906),(1079,12214255649),(1080,1053955574717079606),(1081,1117006520397512823),(1082,10671595673),(1083,1058448728514576498),(1084,131955220938833),(1085,136351656902713),(1086,1117012564556595289),(1087,136354006147224),(1088,1058472919582457970),(1089,62126433886240),(1090,213308745850927),(1091,102816485294234),(1093,85772242960417),(1094,549504032906371119),(1095,1058449279075868826),(1096,120410952949874),(1097,120407194804366),(1098,53199193171117051912388639),(1099,1085463728604979342),(1100,1044962122311000233),(1103,8670987648019868508330),(1104,8670987648019868377263),(1105,1058442131310518414),(1106,124259512311922),(1107,1121520564580032626),(1108,1040428282691272873),(1109,1040448076048335047),(1110,136351858450599),(1111,8523364149783822516369),(1112,16108011631),(1113,62871780463769990797197343),(1114,103915862761628),(1115,103366643630231),(1117,1040455773099507878),(1118,100616455323807),(1119,824246153520562329),(1120,120410952958111),(1121,6174670880),(1122,134705007009907),(1123,9150562458240732831905),(1124,986406526230118514),(1126,1040432681274695830),(1127,100615985512590),(1128,72846340961464289745772680),(1129,14831779872),(1130,1053944579802652841),(1132,842269349196808334),(1133,1080983771161509969),(1134,1058470170803527855),(1136,118208238706845),(1137,1058472920589344882),(1138,842274846889312426),(1139,2474738725360848844226782466146335),(1140,120410080772283),(1141,1121499123700424818),(1142,66194370752548790237134870),(1143,1085496717980590253),(1145,36876591447815424607707186),(1146,62128581246993),(1147,1085496716705767622),(1148,71032952232058840738758770),(1149,1121523315976298665),(1150,1040455772025569327),(1151,1058466322915647630),(1152,136353804386393),(1154,963883580156223566),(1155,120960977428594),(1156,51685637337960382768341009),(1157,9187537021625127215218),(1158,12483256435),(1159,115459191160925),(1160,10604380193),(1161,119311374590104),(1163,495422350444281870),(1164,62126165450784),(1165,50583642505248),(1166,14630740083),(1167,1058466322848104590),(1168,14362271859),(1169,13825605713),(1170,134154512687218),(1171,124257364795506),(1172,15436726383),(1173,100616052662429),(1174,8523382166934332252302),(1175,100616455315570),(1176,515045623493308057539496787994),(1177,101167351988383),(1178,100616052662414),(1179,824246703410593945),(1180,8707921672960638042284),(1181,101167352160422),(1182,120408805466254),(1183,7600851288121161269392),(1185,1085497268139065425),(1186,1040427732532715665),(1187,129205234262191),(1188,8855495628299160641650),(1189,6899906535768945041562),(1190,64878568759355),(1191,698121168188039223),(1193,963800558974787598),(1194,103366643867802),(1195,936862535235395729),(1196,1040432681274720431),(1197,8523364137141049614495),(1199,549472143847800858),(1200,128658296397871),(1201,1080966172600033338),(1203,517946396499173414),(1204,684609269458657312),(1206,9150639016129889771607),(1207,101712409255968),(1208,453131393155324236185228017681),(1209,55312414747264123628871694),(1210,136355885293753),(1211,299617156619161784526542594073),(1216,128656685785135),(1219,644064778452729887),(1220,1080993118353318063),(1223,127005942538415),(1224,8855491084562996314142),(1225,1058466322915647503),(1227,70730683775565250262589585),(1228,788217906391629969),(1233,8670992152169519866010),(1234,1751932692720738310),(1237,91817341542450),(1239,680086977596620831),(1240,8855419042361449373723),(1241,549502383840256055),(1242,65289705903524282327285908),(1243,1116992773615460380),(1244,66526628208672),(1245,3210089283434741751825),(1247,842272098311438490),(1248,96768164479022),(1250,819702963084976154),(1255,463043376430113048541660438542),(1257,126457662529583),(1258,66526292607008),(1260,842273747780182166),(1261,842269349196734606),(1262,91268995489841),(1263,824254950418817166),(1265,131955220668463),(1266,1116992772810154000),(1270,47832447049754),(1271,8043744286519219970071),(1272,770176012641493006),(1275,14631256187),(1276,10470162465),(1278,103916399558813),(1279,1117005969499996217),(1280,113260167282721),(1281,16106528815),(1282,126456051982451),(1283,15704481907),(1284,1117012566570098778),(1285,1117021362931589240),(1286,1053944577990287390),(1287,15704998011),(1289,981886983951613966),(1291,16644489335),(1292,7600896314764337471503),(1293,1053968764628787306),(1294,102264782405665),(1295,8523413693231168676015),(1297,1116994974384054330),(1298,15436791927),(1299,131951596797985),(1300,10604445729),(1301,1117024661198004336),(1303,14362542169),(1304,1117024663345487984),(1305,8670987648569691291822),(1306,1080992565912625264),(1309,119859249930267),(1315,1035946124346056878),(1316,1080990362393010288),(1318,981897980947685454),(1319,9150553451042148909206),(1323,120408805474463),(1326,102815008759953),(1327,116010759012502),(1333,115458788237401),(1335,118210050842790),(1338,113260301500449),(1339,126454441230369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40e099803f0205 0x12ca401c153125d 0x18242d148058132 0x219e09889989013) (w 0x7d424487fb12e9 0x49e1ae81270fce 0x852444c15512ed 0x226e25385c303be)) (q (w 0x22762ef89ed0b61 0xe223c7c1550f1d 0x5540d448b9811e 0x6ae0aa81aa8353) (w 0xa42149c1550525 0x55407b429182aa 0x3ee0aa80fa81ef 0xa3a10bc155042d))) (q (q (w 0x55410c428f82aa 0x14c60aa85308433 0x189a29ac1550a69 0x55428f462782aa) (w 0x11ae0aa846a8a3f 0x1a17fc15505fd 0x554072400782aa 0x1e460aa879081cb)) (q (w 0x21b2181c1550605 0x5543f9486d82aa 0x37e0aa80de8fe7 0x14e22a8c1550aa1) (w 0x554130453982aa 0x4860aa812084c3 0xb9a40ac1551029 0x5541b642e782aa)))) (q (q (q (w 0x1bde0aa86f686db 0x5aa465c15511cd 0x554323416b82aa 0x1b360aa86cc8c8f) (w 0x1c222fec1550bf9 0x5541f6470982aa 0x121e0aa848687db 0xde23a6c1550e99)) (q (w 0x55407c437982aa 0x55605d878e81f3 0x85246bc0cf0ee5 0xd743c948df83ba) (w 0x184c4a4881c91cf 0x193604d864c91e3 0x1972167c0d5059d 0x1274444465d893e))) (q (q (w 0x48624f81209113 0xe0a481c49b0435 0x117c10d438388fa 0x24be252821a922b) (w 0x3dc148824f122d 0x1c4638881da849f 0x86a4a0c1bb0521 0x3fc3c749518bee)) (q (w 0x1b4c04486fe92bb 0x25ae22a857292cb 0x86a4baca070435 0xccc2d44977941e) (w 0x28c10d4979940a 0xfe4185837c92f7 0xdf61ac83c88617 0x86a4bec4670435))))) (q (q (q (q (w 0x247440a497f93ee 0x260e05d80f6902b 0x4a44d782070076 0x6341a449858b92) (w 0x1bb411a8239028a 0x44c2b3856511ae 0x9ac147411381e2 0xd264c285a2831b)) (q (w 0x89c0c2c18d0309 0x262e04b86a68ddb 0x2444c6c0d5040d 0x7cc4c586ed0286) (w 0x6420a1c301080e 0x101c0f9834902f6 0x17240a185910602 0x1a9c03e86468ddb))) (q (q (w 0x61420381f302a6 0x89c0a185910dda 0x98a0a1c5c90602 0x168c0c08185831a) (w 0x89c2e481f3130a 0x25c4c641438286 0x17240a1818d8b22 0xc06113828e8287)) (q (w 0x1dca1a4c24b0691 0x88403e884902aa 0x612376c34903e6 0x8dc11d814502f6) (w 0x92c37682270286 0x16420a1c34903e6 0x164404b8143131a 0x44c0c641438286)))) (q (q (q (w 0x28bc2bd41138286 0x17942b280830bca 0x964014869e8287 0x6160a185e5065a) (w 0x4bc02583050245 0x181c0a181851126 0x1642091c5e5065a 0x48e2f281231376)) (q (w 0xcb4025873904b1 0x23743f041438bca 0x168c01482d10d7a 0x10241f482590c1e) (w 0x118c206832d0226 0x48c2db85e50546 0x224c51741238286 0x25fa0c2c7e10782))) (q (q (w 0x48c12c80290eaa 0x12a4231832d00fa 0x612091c1430bca 0xb4c01482db0872) (w 0x964016860f05de 0x15ec1c888c306fe 0xa8c0a181230542 0xcb42f284630952)) (q (w 0x2fe05f878e805b 0x8ac25a84790429 0x15e406789548247 0x9ac13782730b92) (w 0x616254821a8287 0x86a0c6c8430435 0xa407b41f39252 0x966332821a8477)))))) (q (q (q (q (q (w 0x86a139c1bb0525 0x247410d42a19302 0xb6e28e85e485a7 0x226c177c5190d15) (w 0x640bc432d9362 0x5e640e821a8033 0xf0400180c5013d 0x2843c7868d1072)) (q (w 0xe1cf807f022a 0x27e4488810d0d71 0x15b204fc12b0aca 0xd842d184670d3a) (w 0x4942b2810d0116 0x168a050c09f0256 0x1d4440440c586c2 0x206a08ac0a1021a))) (q (q (w 0x40c05d848109b2 0x4ac2b2856f0116 0xfc19082d111fe 0xcf44ab82af0bca) (w 0x40e050809f022a 0x40c08ac08b0ac1 0x159404f80a1007e 0x46c2bf40a18256)) (q (w 0xd2619583028207 0xd9c10d43618076 0x165c43f85b28723 0x29e04c80a687d3) (w 0x17aa231c8d10b45 0x175a23cc5cd08b2 0x2332254c60508b2 0x77c33c423f847e)))) (q (q (q (w 0x1b34194827e896b 0xca640a85ce84ff 0x1ab22b0c1c30015 0xc4c00482bb09e2) (w 0x2636683b90c1e 0x244215dc0df0b45 0x43446041cd839a 0x103e1ad840e8773)) (q (w 0x15b60f784930911 0x15ee12584a705cd 0x86a2d9c79b0b45 0x10143b146078b1e) (w 0x19e62f1821a8c1f 0x165a345c10f0435 0x86a16bc51d05ae 0x12ac10d469d8ffa))) (q (q (w 0x1af650289748d3f 0x6e2376c7030b45 0x20aa0c5c1b70316 0x6e61ec882d0022) (w 0x6e407681ff0329 0x434039835b107a 0x34448885671452 0x26ca076c3b90ace)) (q (w 0x6a20cac5a308ce 0x8c23383150fca 0x544056829f028a 0x24cc3b687c9028e) (w 0x65443785c5117a 0x1e542d1856b021a 0xeac50080290126 0x20041d4862f074a))))) (q (q (q (q (w 0xb244fc806d007e 0xc5c16a82f48047 0x1fb4240838d053e 0xfc50084670046) (w 0x27e43ca85a30052 0x15bc03682c90126 0x24c086810901da 0x24c08681050592)) (q (w 0x192419040238592 0x2b61c785968127 0x11bc08688e10045 0xd3c24884888047) (w 0x65622b821a81db 0x168a0dcc5dd0b45 0x1be42a041ff8082 0xc5604787ec85eb))) (q (q (w 0x27da18bc1d50b45 0x8e23780230772 0x3a603c827501d1 0xa32154c2a90539) (w 0x8c086801f04ee 0x7e48885671452 0x3c41281690a21 0x1cc07480eb028a)) (q (w 0x8c08680cf011e 0x7c48885671452 0x5140f5807481d3 0x1cc09a800f053a) (w 0x18bc41580cf011e 0x244400f80e90042 0x8c0868a290ace 0x3e08680230d8e)))) (q (q (q (w 0xc4200fc13111c1 0x116c2b04023871e 0xe2c1c0838c80e7 0x49435c857280eb) (w 0x3a608685890fd6 0xb5a09ac7510b45 0x2ec476428d930e 0xd6c04c83888623)) (q (w 0xee646f84da8703 0xee21ecc76f0a81 0x281c2fe422d845a 0xdd61ba85088773) (w 0x168a284c1cf0b45 0x23642d1417b82f6 0x177623e821a8a23 0x168a1c3c3870b45))) (q (q (w 0x127c10d445188a2 0x1d4605183fa8d8f 0xf02072c0e50b45 0x1edc2d1430b8616) (w 0x1b9c13b872e8eab 0xc3618683f88dcf 0x168a091c12306f5 0x232c1f547639292)) (q (w 0x8a43a683f88edb 0x1dbe0a382168e9b 0xae400684ff0d59 0x3641c83c107d6) (w 0x168a15cca1f0b45 0x24bc2f243eb91ba 0x206c16c80f689ff 0xa44c142d985da))))))) (q (q (q (q (q (q (w 0x16ec18685b88f6f 0xc3410247c98112 0x8160ef85e50112 0x2091c0890245) (w 0x3e41768257010e 0x11742ff400d801a 0x11742d7430d8bf2 0x73e0e787d488bb)) (q (w 0xa123eac2ff0bc9 0x169405b800d0036 0x3e200dc91d094a 0x6e2f2801b0112) (w 0x23322bac96b0ae9 0x115430047e58316 0xa5c15847eb8c0a 0x200609c80ae8ffb))) (q (q (w 0x61c404c1f50d4d 0x209604485b6830f 0x14ea415c5a90435 0xf0241ec4ad0426) (w 0xdd412b484986ee 0x169c424883c86eb 0x6d42d1483d895a 0x21fe1fd85e4836b)) (q (w 0x6a60d584210351 0x6ae0a9823f0fc9 0x108601488970e8d 0x1ed41828153050a) (w 0xef42f783a10b8e 0x6aa3a3c0f10936 0x3dc03e87b58052 0x86a449c78f0fcb)))) (q (q (q (w 0x1cc23a3c91d0e8e 0x226e20284b300ce 0x1abc0a981f50f4d 0x2de42b80c7016e) (w 0x1f8c40c889b0561 0x1f8e2028153131e 0xa401888970a99 0x2dc50b815301ee)) (q (w 0x28ec07b40318e8e 0x25fc01885a30076 0x3c36385e48063 0x1b1e44f8880816f) (w 0xc424780b70741 0x171a018c5f101e2 0x108435b40b79206 0x6aa13ec15304fa))) (q (q (w 0x297c53543a1808e 0x188c2e4442180fa 0x168c2e480c70fca 0x9fc10a448f88ce) (w 0xc1c2db81df0456 0x182c06384df09b2 0x856018848f0b92 0x57c4c786890efd)) (q (w 0xc3c07d427f82a6 0x9fc43780890786 0x28a4081834b018e 0x85400785e51222) (w 0x168c26c830501e2 0x12fa07dc03108ce 0x179210ac5a30fc6 0x23c259427f8f92))))) (q (q (q (q (w 0xfdc001855504fe 0x117c2e385c10b4a 0xc423380fb042a 0xa242b24003860a) (w 0x22425985e484ff 0xc1e3c7828980fa 0x16dc200830f818e 0x119c07d82150006)) (q (w 0x61a001c3050062 0x54c4c781b30fc6 0x1a4058418783aa 0x444058899028a) (w 0x23bc14c88e3085a 0x1a40594011880a 0x125403c81fd06c6 0x4447c842f028a))) (q (q (w 0x28a42c4840511de 0x24442b3800f021a 0xc1407880fb0006 0xc423385a308be) (w 0x4607887bc8007 0x12e2001c0030be1 0x126c30540318052 0x2474058c21b00f3)) (q (w 0x2b605685e481f7 0xc631180310509 0x536014814d035d 0x1e3c317807f0ac5) (w 0xa432a8930835f 0x7f61a580c7050a 0x85619e87ef01ed 0x1c3404d823f0289)))) (q (q (q (w 0xd8e15781530da2 0xd8c2d182151165 0x168a1b1c2af018e 0x1f449881ab042a) (w 0xe5414288650052 0xd8c2f2834b018e 0x11cc44a4215923a 0x18041ee81530d1e)) (q (w 0x172430582150816 0x85600180fb0bae 0xe94317871310a9 0x16dc25a83638aca) (w 0xe9626f8597055e 0x19a20fec1fd0bc9 0x16dc20581df1356 0x172430581fd074a))) (q (q (w 0x247407d85d7042a 0xc2eb40fb8006 0xaac216862c8007 0x112c0fa87dd053a) (w 0x168400141fd880a 0x1f4404421581f6 0x263c11381530c8e 0xf0e15788b2874b)) (q (w 0x168c30086a11119 0x27dc2e48215074a 0x7f607d800303fa 0xd3c3c9807d0f1d) (w 0x172406383c30e26 0x2712001c00301f6 0x17240fe85e5018e 0x2112001c5f10006)))))) (q (q (q (q (q (w 0x29d207dc5970bc2 0x109c1c141fd81e2 0xc078846e842b 0x7540eb85ec8007) (w 0x224a0eac33d0082 0x31c15d81d7818e 0xe964f1884e8577 0x6aa200c8930b45)) (q (w 0x75c2d9448f8136 0x37e06f840083af 0x86a200c7f30b85 0x126c20044b588f2) (w 0x247400185b90b8e 0x100415d85d68803 0x12e600186048803 0x247420083bd0fe6))) (q (q (w 0x240c2f744018bae 0x2474001840108f2 0x147400685e48803 0x168c03e8029006a) (w 0xe3c2cb85ba801b 0x11ac113898e8aab 0x2dc22d85a30aaa 0xc2e3849b0b86)) (q (w 0xd1205bc401123a 0x26c28e43458476 0x11f42f789870b77 0x170605b84010936) (w 0xa1431188930019 0x360638305081a 0x165c2f245e1923a 0x1002316c38f072a)))) (q (q (q (w 0x17862e080b70bc2 0x11aa32ac5c105a5 0x139411383f90842 0x1c42210c91d0052) (w 0x108436b81b702fa 0x142210c1530bd6 0xc8429480770176 0x10fc0a2878f0eee)) (q (w 0x277c0db88a300fa 0x108402081ab0dae 0x11c42d1815302da 0x17bc2f5865508b6) (w 0x100400185c10bc2 0x261c1964051816e 0xc2d885c3101e 0x11aa03bc0510802))) (q (q (w 0xe3c01880b787ee 0x2474206801b0b2e 0x1441de8401060a 0x155405b401b80ee) (w 0x1de056846a8063 0x1da05bc1c90525 0x16ac03bc1210456 0xc00d85ef0bd6)) (q (w 0x1441de8401123a 0x234353401b8236 0x5bc24184dc80a3 0x54c2e388cd0d4e) (w 0x23404a811e811b 0x1abc19583a50b46 0x23626b85b90b8e 0x160c18987b50b45))))) (q (q (q (q (w 0x6ac2d1411f85aa 0x12cc42485e4836f 0x188c03e811f0bfe 0x47e26f85d50656) (w 0x168a0e4c6230119 0x72403e85831012 0x142c0f141c9811a 0x70c01a84d10eba)) (q (w 0x12cc2e881ab0b46 0x188c014800500fa 0x127c2f281c9050a 0x236107808d023e) (w 0x1ea208fc6231445 0xdc0008523069a 0xb54297831307a2 0x47c14480850bfe))) (q (q (w 0x19c426b84df0b6a 0xde51186a30656 0x1f41c787d30715 0x16bc16a87e90c46) (w 0x1284311807d0966 0x1a8c3398a23006e 0x10140b64037811a 0x47e43e87e8811b)) (q (w 0x47c04a86630355 0x5bc2418506812b 0x25403e88cd0d4e 0x236c1d285a302a6) (w 0x17342f785d91412 0x230a01bc4d7006e 0x116406f87e90012 0x2342d140098656)))) (q (q (q (w 0x293444985b2812b 0xdc07880090b02 0x198412880948013 0x242e685bd096a) (w 0xa242434009806e 0x1fcc06fc661012b 0x6c2e385a507ee 0x2401b8459129a)) (q (w 0x47e001801b0972 0x169c10d83071039 0x3c408f8581149a 0x6c25c8009006e) (w 0x37c10d411f8006 0x11e42f785ab0456 0xc01b8009023e 0x1582004c4b90036))) (q (q (w 0x37e2d180379432 0x1e3c014807d00e9 0x26c451882af050a 0x1684357411f8b86) (w 0x127c3e885e482df 0x6c00184050c16 0x1dec35641c98012 0xddc1b9803509e2)) (q (w 0x14740d585e50b46 0x149c03e8029000a 0x2408f816f0c4a 0x47e07880030036) (w 0xabc14280290e6d 0x72408f849f0bca 0x47e004801b02de 0x6c08f85a10bb1)))))))) (q (q (q (q (q (q (q (w 0x2342d9411f8012 0xb3410d408d86ce 0x2340eb836702df 0xd9c00d80030c0a) (w 0x17aa0d5c11f0012 0x11c410d408d811a 0xd9c00d808d0393 0xc0d5811f0012)) (q (w 0x1060208736811b 0x16d208fc8730689 0xc9c19b81fb035e 0x47c02085a30786) (w 0x19cc2cb88731456 0x19042028a09018e 0x19cc51188730b2e 0x234004801b0006))) (q (q (w 0x170c04a80308083 0xc2e385a507ee 0x6c020808d0012 0xc18785b08063) (w 0x256018801b011a 0x6c046830f0b69 0x8ac2db411f8062 0x11aa08fc11f011a)) (q (w 0x135418381ab8d52 0x2543e8811f018e 0x6c00184050062 0xc6020808d0012) (w 0x1984020800302dd 0x1f447340958062 0x6c001889d0c46 0x254063808d0012)))) (q (q (q (w 0x1f404482da823f 0x16d414286230052 0x11ac146887a82df 0x5d20d7c597071e) (w 0xf4419785170a42 0x16bc1b989d505da 0x31c115822f0462 0x5d442d81aa82eb)) (q (w 0x47c0b781af0bca 0x1984020808d0012 0x482018c0950062 0xa243e885e5090e) (w 0x17bc11585eb080a 0x25433081c8812b 0x23402080310b56 0xe00d80030012))) (q (q (w 0x1c0a004c0290e05 0x7d4112401b82a6 0xe08d80028063 0x72c11f815b0289) (w 0x191c0a1826d00fa 0x1c341138293051e 0x11a40cd8153131e 0x1a44d140418096)) (q (w 0x1a3c01486d700ca 0x1f449f847307f2 0x23607881530742 0x168c04ac4670bad) (w 0x2c4001808d023f 0x1042e4408d921a 0x2434058811f011a 0x13d406185308083))))) (q (q (q (q (w 0x71c3728085027a 0x15340ef822b038a 0xef4267840d0b6e 0x1042e487c30c16) (w 0x25f2042c5d70872 0x5744b3408d899e 0x11a4137826d0396 0x195c03d822b0096)) (q (w 0x182c1de808d0b6e 0x175c02080850b92 0x5b42d1404189de 0x116407880368097) (w 0x21624f897c806f 0x3dc4d2808707f1 0x18340014087910a 0xe54185408d8082))) (q (q (w 0x23441286730c16 0x10400184cd0bca 0xec039404189de 0x21e0d08086811b) (w 0x1cd2020c0410bad 0x54c3538a5f00d6 0xe54469873e80d7 0x182c17184b70bca)) (q (w 0x1aa061c0410006 0x1edc287406b8f3e 0x165c15785bb0752 0x138c2d1411f87d2) (w 0x47c23e806b0b8e 0x1041b380030c06 0xa430b411f8186 0x170c039845b109e)))) (q (q (q (w 0x93c19389928243 0x181422d81c3109e 0x47c1b382e30242 0x104061806b0b46) (w 0x1ec2db406b8006 0x15dc06887148187 0x18542f280890736 0xb8c2e385b50e7e)) (q (w 0x18544dc85e4823f 0x47c39e82e3079e 0x1ae001804100d6 0x1ac1af84810e69) (w 0x1afa020c0030082 0x234c39e406b811e 0x4862f2811f872a 0x1de209ec6dd00f5))) (q (q (w 0x1020a1c4050902 0xcec18f40418236 0x9f4282415b8556 0x281c24d8577017a) (w 0x5bc25f897482df 0x5d602085c90dba 0x21720d5c3090b71 0x5d440e81ab00f2)) (q (w 0x8120bac3cf0082 0x16da0d5c87112da 0xa3c4db80bd04aa 0x2f60ba85c90dba) (w 0x11f434782a10b45 0x281c2058807085a 0x17240d5821a82eb 0x201c0ba85e508fa)))))) (q (q (q (q (q (w 0x104503840b01e2 0x281c40e80b082eb 0xc05e882d02ea 0x25d2058c11b0082) (w 0x1042e486dd02de 0x5be1c28a5e817b 0x281c10d87ff08f9 0xc02080b1017a)) (q (w 0x2f624d89748163 0x10450380b104c1 0x1c3c01d876a8163 0x2f42d185d50c06) (w 0x2c4020840b02da 0x12fc0208a0704c2 0x11f417340b18082 0x162453a845f001e))) (q (q (w 0x2c602080f10162 0xc00e85350bc9 0x281c13080410bfe 0x281c05889030082) (w 0x8ac07d40bd8082 0x180207dc49b0b6e 0x89c4c7816d87ba 0x7410a868e82eb)) (q (w 0x9b404341ab8816 0x6ac2d1828f0526 0x742f285c902ea 0x48c2db40878c16) (w 0x3ec2f28123872a 0x21c26f840b0c16 0xc02080b1017a 0x17fc22a8602810f)))) (q (q (q (w 0x21e08d80868163 0xd7c0fa80510845 0xdf2028c98f11aa 0x20e43c783cf0176) (w 0xd641c7879300fa 0x168a05ec6730b2e 0xa450c801b8036 0x16e407883590606)) (q (w 0x21c32640e181c2 0x61c49189d481f7 0x283c04285d682eb 0x21c02081750b46) (w 0x13bc30580fb0bca 0x1e442db40858236 0x182c0208a0f097e 0x23242f24085810a))) (q (q (w 0x5d624f839081f7 0x5b20c3c3110f1d 0x1794020817500a2 0x182c0438003003a) (w 0x12842db401d810a 0xe3c1ec879280a3 0xeba0b6c59706b2 0x17944dc83cf072a)) (q (w 0x2142db822b02da 0x21c305801d00a2 0xe540c340038006 0xa028c089003b) (w 0x281c0bc40038236 0x21e0018950810b 0x15320b6c45d0b59 0x24340434175805a))))) (q (q (q (q (w 0x61e0018929010f 0x14540cc815d0031 0x9bc13681df050a 0xac2db865704aa) (w 0x17c42fd8a3b08ca 0x182c21c890d0006 0x253a00cc5c9010e 0xd6c20787350dba)) (q (w 0xac2db81230bca 0x17dc30585c90032 0x181200cc1870006 0x17dc043c5fb032a) (w 0x17dc0c64123921a 0x660018019121a 0x182c10d849d0bf5 0x61e4fb815d8006))) (q (q (w 0x3ea0cac00301f9 0x16da07dc07d0112 0x94c0ca860b0822 0xa720cac15d0b92) (w 0x86a0ccc6490d9e 0x277c0a241ab8cea 0x13a444b41af9146 0xa439c84490b46)) (q (w 0xd9c2eb80f101ee 0x186c1fe8836838b 0x181431c85e50546 0x17ec30585d7038a) (w 0x65400c800306ce 0x17ca0e2c15d030e 0x71e20383b10666 0x18bc17088d30c85)))) (q (q (q (w 0x17942b283df071e 0x1e3c03e808900fe 0x5740e281c70b6e 0x640018195030e) (w 0x1d424282a882bb 0x284c3c7802900fa 0xc8203aca3b01e2 0x1d401482df066a)) (q (w 0x115c30280f11426 0x1d649488430bf6 0x9fc03a89c50bc9 0x182c01585b71476) (w 0x1d6001801902ba 0x1c1c05d823b0c79 0x1d449488430242 0x57400c80030c16))) (q (q (w 0x2ec014891e8007 0xa00cc51907e6 0x1d627680038236 0x175c090c32b0c09) (w 0x172415d85f082bb 0x17f42db41878bae 0xc0518187032b 0x44608885b8838b)) (q (w 0x15941d582cb0715 0x1f4144807f0c02 0x1a943f941c78c46 0x18142eb80a3038e) (w 0x17c40ae85c90b6e 0x61c0018075038a 0x61e11b81e882bb 0x1fb20e2c8150bcd))))))) (q (q (q (q (q (q (w 0xadc15941c78136 0x141cc838b052a 0x1b341c783d100fa 0x230c311828505da) (w 0x12bc302832b0782 0x172406383710146 0x1d4001815d0652 0x160ae81c50faa)) (q (w 0xcac31183750fd1 0x175c1b983d30c0a 0x5742e481c70bca 0x162f8800500ea) (w 0x28c063c1f90435 0x16002815d0006 0x7162e1835b0691 0xa450c848f0b45))) (q (q (w 0x1d42dc80f1038a 0xc05184ff000a 0x3862df80e0838b 0x16e420280370571) (w 0x241af8348806f 0x38401b85b902a6 0x37c03a85c30222 0x3c403a85c3038a)) (q (w 0x70c1274009800a 0x130c2d140378076 0xc302803701bf 0x5bc014830281c3) (w 0x4460a986d5091e 0x181408880370b45 0x1d400480e10242 0xc05184ff000a)))) (q (q (q (w 0xec00d40758bae 0x13b430283490052 0x6e00185bf06b2 0x38626182b10da9) (w 0x3842d180370c09 0x1d400d800309da 0xf12004c0050012 0xd7c1e3401b879e)) (q (w 0x13b400482970036 0x1403a80030c1a 0x18e400240098bae 0x86c0048a250012) (w 0x86a004c0030146 0x242db401b92f2 0xde00180a30bfa 0x124428981550ebd))) (q (q (w 0xd641ef807d124a 0x13b42eb86050a4a 0x160018037000a 0x142f283fb0b6d) (w 0x1600180090146 0xde2cb83a301dd 0x122a03ac9630b71 0x21fa070c06900ce)) (q (w 0x18c4da40ef801e 0x56c39a877d0232 0x20b406882ab058e 0x4463cf82e3021a) (w 0x1a7a08cc3dd01d1 0x79410b41218cce 0x5c0a480390432 0x122200bc78f07f2))))) (q (q (q (q (w 0x26e4056415586de 0xbec32140ad9072 0x18820adc63505ba 0xda0e2c38f0b2e) (w 0x1d3c2d141c787de 0x72e051869e8393 0x182a0ebc7570ac9 0x8b20f1c5650cf6)) (q (w 0x71448041e58106 0x5f60be85a2838b 0x1220c0c1810b45 0x66c02240498336) (w 0x6ce0d985a2808b 0x60a0e9c1d30b45 0x54c2d141838336 0x7a60cd859a82a7))) (q (q (w 0x168a01ec03d0b45 0x10c2d141b18362 0x53e0a785a28087 0x168a0e8c1d10b45) (w 0x66c2ce41ad835a 0x7ee22285a283f3 0x168a102c7650b45 0x1cac2d142158e52)) (q (w 0x8b60cd87248433 0x168a117c6d10b45 0x18ac2d142318d86 0x93e0cd84e08477) (w 0x168a123c19b048d 0x22842d142519152 0x95647785a284a7 0x168a13ec64f0b45)))) (q (q (q (w 0x1b5c2d1427f8d8a 0xa3617485a2850b 0x168a14ac95b0b45 0x52c2d142a191ca) (w 0xa8e0cd89388297 0x168a154c90b0b45 0x276c2d142ab93be 0xade0cd8a468567)) (q (w 0x168a15dc19b1465 0x1cbc2d140f581ea 0xb2e47d85a2858f 0x196a166c19b0d05) (w 0x18c42d142d58336 0xba64cc85a285b7 0x168a176c9470b45 0x110c2d142fb911e))) (q (q (w 0xc1e35585a28607 0x168a184c6890b45 0x1c742d1430b8d26 0xc464ac85a2861f) (w 0x168a0f3c1e70b45 0x2942d1431f8f2a 0xc8638285a2814b 0x168a194c7970b45)) (q (w 0x21dc2d1432d912e 0xcd61d985a2865f 0x14a19bc9890b45 0x20d42d140538336) (w 0xd1634c85a28677 0x168a0c8c1910b45 0x1c342d143498f56 0xdbe0cd8538869b)))))) (q (q (q (q (q (w 0x168a1b8c46d0b45 0x73c2d14375928a 0xdde2f685a2839f 0x168a012c0250b45) (w 0x66c28042bd857a 0xe162ac85a286fb 0x168a1ccc6470b45 0x18642d143a18d2a)) (q (w 0xe9637385a28747 0x168a0c4c19b0311 0x66c0ab43a98f9a 0xa0614085a282af) (w 0x168a1d7c7750b45 0x219c2d143b19006 0xf0e47885a28767 0x168a0c5c18b0b45))) (q (q (w 0x8fc2d141cd839a 0xf160cd860e847f 0x168a08cc19b0231 0x146c2d141af835e) (w 0x5360cd814c878f 0x168a0cdc1d50b45 0x3c2f241d5932e 0xf76086813487b3)) (q (w 0x93c47e87fd05c9 0xfa6001859087bf 0x27e209ac12f0269 0x159406283ef8d72) (w 0xa9a1fbc10d0256 0x32413f43fb890a 0x27040a3821700fa 0x195c14781bb0dba)))) (q (q (q (w 0xfa4021822b0956 0x14ac201861e8803 0xc8c27c8967053e 0xfc0de81bf04da) (w 0x153432b828f067a 0x17ec1f3814908ca 0x100411584ab0b92 0x6f627783e90872)) (q (w 0x6fe0de84ab03e5 0x243404c83590e85 0x9c23a41f393ee 0x16c02b84270262) (w 0xf419681590e36 0xf042a68327062e 0x175c0f98325005a 0x93403d40278bf6))) (q (q (w 0x17ec2e480270292 0x13bc1f481bd037e 0xfc08a40278456 0x27c23289d30ae2) (w 0x4ac2b284ab0436 0xb61f4802707ee 0x77403e835f1045 0x3341158515042e)) (q (w 0x17ec4fb85790292 0x15941fb802d121a 0xfa425581250256 0x72c013c60b004e) (w 0x3241d9402d9162 0x15ac096853d00af 0x27e04580a880b7 0x164208ac2e9020a))))) (q (q (q (q (w 0x3042bc41258032 0x17c41a581d7026a 0x13b401640c18b92 0x44439e4027804e) (w 0x9c0208590805b 0x4ae050857a8223 0x1b62096c48d0cb9 0x4c600f86f3057a)) (q (w 0x4c42f2887503c5 0x4442e48027027a 0x31416441318c16 0xfdc098414993f2) (w 0x67c4d941118222 0x44411584cf0526 0x4c62c7885c8223 0x4462e481110c15))) (q (q (w 0x56608180a105cd 0x56409880a10b21 0x9c02081110b1e 0x42c0d886c68143) (w 0xe1424a88bb00d2 0x20142408201028a 0x13bc20282550296 0x1014096883e8223)) (q (w 0x1042c888050bca 0x182c11580270142 0x129c050c97b0083 0x4c61c78592825b) (w 0x12f20acc6090435 0x29c359866d00d6 0x191431d812d00ea 0x620cfc0270082)))) (q (q (q (w 0x111a00cc57f0206 0x9fa0c1c2e30306 0xb42b341bd81ae 0x9c3cf81bd024a) (w 0x278a016c5e50952 0xb6096802d0306 0x1042768453033e 0x1cfc30a802c824b)) (q (w 0x60e013812505c2 0x12f4035c3ab00d5 0x29c03a86b30cda 0xb40138041025a) (w 0x13b409281d90306 0x28ec40d402d8082 0x10405185910be2 0xb42f280c10bca))) (q (q (w 0x129c47985f0824b 0x60e1fe81df0bca 0x40a092c2d10249 0x60c2e4405b80b6) (w 0x28c31d81250882 0x114c01680270082 0x496254812c8207 0x1e7434d41038206)) (q (w 0x17c20c1c0270b2e 0x60c0cfc5e510b6 0x40c2e482df0b22 0x1b744af402d805a) (w 0x244c05281350176 0x1d640b484970992 0x105420d89c103b6 0x28c17e844102e6))))))))) (q (q (q (q (q (q (q (q (w 0x71c0e482050476 0xb7c14d80430e2e 0x40c02085c9005a 0x4d44fc402d804e) (w 0x8ec01689110152 0x12a42fe402d8206 0x40e1b683d8814b 0x4b2016c02d0249)) (q (w 0x18242fe412d8c12 0x13b4096802c837b 0xe6c2bc402d8082 0x164438a808901a2) (w 0x18ec18385e50032 0x9c171844f0326 0x66016817d0082 0x18ec42a831b0305))) (q (q (w 0x10401382af038e 0x17240cf85908307 0x179406080190306 0x13b409680190306) (w 0x10405180a50082 0x6d200cc04109da 0x5f448881cd03fe 0xb4013805b0256)) (q (w 0x13b409640198032 0x13b409280410032 0xd5c42840198082 0xa7202dc29d005b) (w 0xaa4016854303f6 0x562052c405105e 0xdf4060c5e5095a 0x83c02080a3014a)))) (q (q (q (w 0x12092c0270032 0x12a4050412b80ea 0x4942df85e5095a 0x11e2050c0270032) (w 0xa24050815d0c46 0x642c881250256 0x201406040a1804e 0x9c02080a3014a)) (q (w 0x102092c0a10032 0x20142f2412b8ea2 0x28409280750256 0x86a03ac0270032) (w 0x21d4482412b81ba 0x1d7c1e783e11072 0x1164240835f0a9e 0xb9417b86c8825b))) (q (q (w 0x4b42a1818f02fa 0x4ac4028605005a 0x101405182a900ea 0x28400c80270082) (w 0x278c43f4075824a 0x2840928075100a 0x9c02080190146 0xb4029829c80eb)) (q (w 0x14e22982a2805b 0x1014417802d0149 0x49623780748143 0x9c09284810229) (w 0x49603a810d0032 0x10c41e2813f00a5 0x50c12782e1053a 0x10141ef4053880a))))) (q (q (q (q (w 0x3c050812500a6 0x83c013804100ea 0x6602084ed0032 0x9e08683ef0151) (w 0x4d43e34041807a 0x3a422a8365144e 0x7e410d4053903a 0x1f43b786ec80eb)) (q (w 0x163c00c87b28143 0xc30341258006 0x10a406683b28257 0x2dc2a3828f04e2) (w 0x283411580e91232 0x282c51a84d30cc2 0xc2e48019024a 0x207403b80b0816f))) (q (q (w 0xc2c780190436 0x165a03bc605016e 0x14c07740b18756 0x645078076816f) (w 0x283c029821a80ef 0x64001858f00ee 0x104050810880a7 0x14a03bc10d0032)) (q (w 0x283c001858f00ea 0x283c09040538032 0x1fac10d40a18032 0x25da077c019141e) (w 0x1fc33141218032 0x18ec157856505e6 0x14c2c880050162 0x172406e84df0142)))) (q (q (q (w 0x1607784ad0bca 0x645078075016d 0x1600283d9095a 0x14e00c8a0f0255) (w 0x1bb203ac1f912f5 0x10dc2ff40a18086 0x3762558120816f 0x37606e80191085)) (q (w 0x8ac38580c50759 0x1de002885700ee 0x14e00284ed00a5 0x1b6a077c4610c01) (w 0x43448885670336 0x1de08c80770232 0x28208cc8750279 0x4642b28627028e))) (q (q (w 0x182c2c882bd0bca 0x14c06e8019097e 0x14c00c80ef0006 0x1400c820f00ee) (w 0x14276800300a6 0x662fb87b2800b 0x6da029c0050b6d 0x25ec2774077812e)) (q (w 0x46625185fa81bb 0x46406ec8b101b9 0x496333897a8243 0x21a095c23d0c95) (w 0x48405187fb144a 0x2892043c05309de 0x9cc0d941218586 0x8dc0a9814502fa)))))) (q (q (q (q (q (w 0x14c1e3839d044e 0x107a096c4ef010e 0x4b406fc40b01be 0x13bc043805302a6) (w 0x89c03e8398825b 0x16440fa83110f32 0x21c0298153025a 0x14c0a980a50142)) (q (w 0x21e2778087025a 0x28a40ff85c5035d 0x10449a40a19222 0x21bc08680a1014b) (w 0x512050c005010e 0x5cc0da85c5039a 0x7fc27982d10996 0x3c4888a2914ee))) (q (q (w 0x4f615a87b8826b 0x7fc1558135106e 0x3a41ee84071222 0x21c437800f0142) (w 0x8d41ce40a1800a 0x244451481ff035e 0x2442052c10d014a 0x1443780a503aa)) (q (w 0x4d402086ec826b 0x21bc0508153014a 0x1da020c005010e 0x3f402940778086) (w 0x28602084ed010f 0x284029807707d1 0x1da2020c04109da 0x199203bc09703ea)))) (q (q (q (w 0x11941c840a1824e 0x15f437480410b0e 0x14a001c003000a 0x17dc05040a58722) (w 0x4d601585f88143 0x10405080a508ca 0x297a001c00300a6 0x35c28787350836)) (q (w 0xaec17180970672 0x2861f480030082 0x22fc2a682330ac9 0x246c42580c90ba6) (w 0x2841f480410be2 0x13bc02980030c5a 0x7042a640a18c16 0x233c014803f0506))) (q (q (w 0x1804230809701ae 0x14c1f480a10082 0x151c119855e827f 0x15cc06485d3117e) (w 0xfa4020891b07aa 0x17a400180530c5a 0x10421b813f0142 0x10405b805306ce)) (q (w 0x2de02983670142 0xd4403688c70549 0x1f44403838d08fe 0x11f41578597013a) (w 0xc050840b016e 0x153a050c3e900a6 0x153205bc35f0682 0x174c11380c987ce))))) (q (q (q (q (w 0x104056884b0fce 0x2841f480530006 0x15aa001c60b027e 0x144378a1d0962) (w 0xb24048886a8143 0x434495810d13f2 0xfa400180ad90de 0x28c0b54003800a)) (q (w 0x56209fc0410006 0x50e02080030146 0x7a405241598232 0xa4005415d8082) (w 0x1042e181c30017 0x34436e867e82d7 0x104302835f0e6a 0xc322865881a3))) (q (q (w 0x564029815d144a 0x1534484844682bb 0xb7c14d86290e2e 0x7a40e185910016) (w 0x2e0ae85c90082 0x149c01486290a91 0x574005858b0bd6 0x1040ac85c901a2)) (q (w 0xb7c32880448017 0xe407982d8808b 0x15fc2de807301f2 0x28c02083050b86) (w 0x116c27f40738006 0xb8c39f86050c2a 0x2c00180a30082 0x17940b581c681a3)))) (q (q (q (w 0x170c2bf807308b6 0x103421c80030082 0x17c2039c0d10016 0x3600180a3001a) (w 0x17940e380450c75 0x14c020800d094a 0x1cc068800b0006 0x20bc016400d8b22)) (q (w 0x2c006802d880a 0x2e23780030082 0x10400581f90149 0x9bc0038918801b) (w 0x70c0bb869704da 0x345248a1b0946 0x10400581f9000a 0x4940014007827e))) (q (q (w 0x14c00580070242 0xc03a8040800f 0x51c01481a8801b 0x20bc2f28669006e) (w 0x7e4001840b094a 0x2c003800d0082 0xbc496854c801b 0x18040bb89170052)) (q (w 0x7d41af84890922 0x1040e181f90006 0x95c3bd8516806f 0xdcc00083d307a2) (w 0x69c2f88039006a 0x16842f2860102ee 0x14c0e185c9006e 0x1c020800b03f2))))))) (q (q (q (q (q (q (w 0x62c88605001a 0x2003c6dd1105 0x600184ed08de 0x14a005c35d0ad9) (w 0x4020815900ee 0x18140a3836e801b 0x22bc3c9802914be 0x12942f2809d038e)) (q (w 0x34020814309be 0xb400180530002 0xb600680030082 0x11fa01ac09d0f25) (w 0xb0c01a840b0d82 0x12944b787e6806b 0x181402080a30f36 0xb402980350bca))) (q (q (w 0x13b40018001001a 0x1405640038006 0x1642000c0010006 0x12a402980010012) (w 0x24418f40038002 0x4b40ab80068013 0x181400180530002 0x340938052801b)) (q (w 0x289406e402d8006 0xc02983b1005a 0x42eb400d801a 0x174c2a68971005b) (w 0x14c04e81c3000e 0x400689e30006 0x24451787e8800f 0x1c029802d0006)))) (q (q (q (w 0x424099854c806f 0x28bc14180290066 0x14c01680030386 0x3400089e3000e) (w 0x181401687e9006e 0x1e05b80528007 0xfa409180b712fd 0x4309800510de)) (q (w 0x36001800f0cca 0x282004c0090591 0x129400089e310ba 0x3a2019c00307b2) (w 0x51c01984810dee 0x24dc2868029117a 0x28400489e30592 0xfa4006810d0002))) (q (q (w 0x26002800310de 0x1a72006c92f07b1 0x116445f849f019a 0x14fc4fc80a9075a) (w 0xc43783d90002 0x181400483e9000a 0x1164051800c8013 0xc3e3800114ea)) (q (w 0x21bc514812b0012 0x3600480050006 0x434164823d1265 0x34002886f0067) (w 0xfa2001c0030012 0xb9a004c00309da 0x362fb80011252 0x5141e6843f01e9))))) (q (q (q (q (w 0x35c11f8a5f0572 0x41a68097014e 0xde0a980090006 0xe04020c0ab0491) (w 0x27414a823f117a 0xdc20587a50572 0x24000805302a6 0xefa01bc003001a)) (q (w 0x16ac2a98569073e 0x15c19681530b6a 0xc002803d018a 0x293c15840458012) (w 0x10f423a83430f0e 0x8bc21782390f4a 0x297c0a2832101ea 0xd341ce8097047e))) (q (q (w 0x54c00480030002 0x8fc02088bc80af 0x27414a816f0712 0x102c3d284250572) (w 0x114029815300ae 0x340048001006e 0x4cc52b400d8006 0x182c24d82e6806f)) (q (w 0x360068001012a 0x24002892b10dd 0x5240044041821a 0x55a020c00d0082) (w 0x21bc02080090002 0x15ba022c005001a 0x27e41ec803705fe 0x1443780090592)))) (q (q (q (w 0x1040008a0108ce 0x1572002c045001a 0x362ab85330cfa 0x1600184ed0009) (w 0x1a01bc5d30011 0x22003c009000a 0x14c00280870762 0x2400287e68083)) (q (w 0x254003897e808b 0x12ca02bc0010082 0x1e342a64073813a 0x1cc01685c90c02) (w 0x1401b80410d42 0x15c0048053010e 0x1cc44568476806f 0x4202804500e6))) (q (q (w 0x1f12000c009000a 0x17242bc85f10fc2 0x1c01b8001005a 0x17ea000c08700a6) (w 0x13b4000400582ea 0xe12580018006 0x1e0008409066d 0x2600082e310a5)) (q (w 0x417183eb0812 0xde1978000805b 0x1e000800701b6 0x9a2020c6670d79) (w 0x2022c001032e 0x9d4000405383d6 0x1ce0bf800080af 0x203ac1810001)))))) (q (q (q (q (q (w 0x36c000407783ee 0x2860698000810f 0x2051c0d90001 0x32c00040a584be) (w 0x2b606a80008157 0x205bc0cf0001 0x99c00040cb84c6 0x33e1328000819b)) (q (w 0x2068c2690001 0x7c400040d382f6 0x35e12d800081ab 0x206cc2770001) (w 0x1aec00040db84ba 0x3d6116800081bb 0x207cc2310001 0x1f6400041098e4e))) (q (q (w 0x48e28180008243 0x2092c7190001 0x22940004127914e 0x4b640880008257) (w 0x209fc8690001 0x1efc000414384a6 0x52613e8000828f 0x20acc5110001)) (q (w 0x1bd4000415d9062 0x5be273800082d7 0x20bac8b70001 0x20a400041779296) (w 0x5f6474800082f7 0x20bfc3f10001 0xa8400041818d6a 0x16602c80008307)))) (q (q (q (w 0x20c7c4f70001 0xacc0004193920e 0x67e15b8000832f 0x20d3c6eb0001) (w 0x297400041a98de2 0x6d64aa8000835f 0x20dbc4eb0001 0x26fc00041bf858e)) (q (w 0x72e16680008393 0x20e6c2d50001 0x1dcc00041d594de 0x766176800083af) (w 0x20edc2fb0001 0xc0c00041dd9042 0x78e3e5800083bf 0x20f5c8eb0001))) (q (q (w 0x20ec00041f193fa 0x7de1f1800083e7 0x2072c0e50001 0x4a400041fb903e) (w 0x80618780008253 0x20f3c1e70001 0x81c00042058e82 0x83e2ca8000840f)) (q (w 0x2116c9d90001 0x273c00042318f12 0x8d61db80008467 0x211cc58d0001) (w 0x1f3c00041ed83da 0x8f63dd80008477 0x211fc7db0001 0xcdc000424b8f62))))) (q (q (q (q (w 0x93e19d8000849b 0x2129c9270001 0x205c0004255868a 0x6460c8800084af) (w 0x212dc8870001 0xb3c000425d8e5a 0x73e0e7800084bf 0x2038c0710001)) (q (w 0x1540004025804a 0x98e3b1800080ab 0x2132c3a10001 0x235c0004267874a) (w 0x9b61d4800084d3 0xfb2137c7550001 0x114400042718006 0x9d63a5800084e7))) (q (q (w 0x213bc3af0001 0xf0c00041138226 0x632f800084fb 0x512001c003002d) (w 0x96c0ac80178432 0x106003804082b3 0x86c10cc07709b5 0x199c19985a90513)) (q (w 0x1060208007080e 0x101c41b87610031 0xe5a00cc0070082 0xbe441c8331002a) (w 0xf3448787670bca 0x11fc09b81ad0362 0x1642e281871276 0x34c0438145046e)))) (q (q (q (w 0x10400c83c70c0a 0x6604380d0802b 0x5602080d5002a 0x5453b818507b1) (w 0x1c33380410ec2 0x1d426d81aa800f 0x5b403d830c802b 0x33c1358075002a)) (q (w 0x210c4ba4015810e 0x4de03a80418cea 0x1da0b6c4cb0bfd 0x17200ac015026e) (w 0x17613d80e701c6 0x17419f83d7049d 0x51408481b302ca 0x96c023806f0642))) (q (q (w 0x21c02ec26f03b6 0x5400381cf0032 0x1dc00c40e7805a 0xb6c18d82808033) (w 0x51400b83cd0ebe 0x96c068806f0642 0x102084c1cf008a 0x5600a801901ce)) (q (w 0x159c050805d03b9 0x1c0e78075005a 0x10618b83768033 0x10453a83cb0f41) (w 0x29dc05085910112 0x21bc00c85671222 0x73c33a801507b2 0x142eb4015800e)))))))) (q (q (q (q (q (q (q (w 0x542768006800b 0x75410281a6802b 0x25d4015830c8033 0x13b418281290bee) (w 0xae003801504ca 0x1d840f084ed12a1 0x5fc24c405d84ca 0x101c02e84ed03ea)) (q (w 0x54003802b04ca 0x9343d94007810e 0x19e200ac91d0812 0x136c10d402b8cce) (w 0x28611580e480bb 0x39607b802904d9 0x52073c2ff0b09 0x164200ac007140a))) (q (q (w 0x1d409080bb01ca 0x16a401540e5802a 0x5407284070476 0x16da00ac46f000e) (w 0x54276860b0142 0xac0dc89108057 0x50a050c075002a 0x2dc01b40e58812)) (q (w 0x284072802b0ace 0x1640a2402b800e 0x4de2f1818c8143 0x13b433a80070056) (w 0xae07e8015802a 0x9320a1c3950ed9 0x7fc0cb416589da 0x247408c821a82ff)))) (q (q (q (w 0x13b420481650cce 0x139208cc0070056 0x34c0d88145046e 0x9a43904165878e) (w 0x13b4302812900ea 0x6142038252830b 0x540158119000e 0x159c05b8266800f)) (q (w 0xac1e38119000e 0x38c1274007802a 0x1bc033866b020a 0x28c0ef81dd03b6) (w 0x26e40b685f8802b 0xf3c277810902e6 0xafc03482d10792 0x28c2f2804304fe))) (q (q (w 0x1c2048025002a 0x545038665043a 0xae0038409004a 0xac086830b0e45) (w 0x1c20480a3002a 0x394021826c802b 0x9400a828d0057 0xac10e4109800e)) (q (w 0x4240128665123a 0xa3200ac007002a 0x38413f402b804a 0x540518037080e) (w 0x78412c40e1800e 0x28c01b802501c2 0xdc10c8015000e 0x38600380150146))))) (q (q (q (q (w 0x5400380ad006d 0x1c070802b002b 0x78401282588057 0x178c00380150056) (w 0x5607e801501c2 0x1d2441584ed0ccd 0x1c0168015004a 0x77c27687008057)) (q (w 0x5403a80370812 0x582016c0070146 0xe3c05a8013052e 0x21340e487710282) (w 0x16dc27d800d0d62 0x18c08083490052 0x1e840f1834700de 0x179400a804501a6))) (q (q (w 0xb400380250146 0x9bc09e400d8056 0xda015c0250086 0x19e2016c02b01ca) (w 0x16a4015802d03c2 0x2b40068007004a 0x43408a400d800e 0x2b4003800d0057)) (q (w 0x59449e400d800e 0xb406a825c805b 0x3404b827e805b 0x94c2ed821d000e) (w 0x6a40b18025080e 0x340038015005a 0x1e82003c007015a 0x156a006c07506b6)))) (q (q (q (w 0x159a00ac3f90e66 0x2fc238402d816e 0x1160e88250806f 0x16dc135807b0c15) (w 0x1ee205ac0cf00f7 0x2fe03a89c10832 0x52c0a280530169 0x102c06984ef000e)) (q (w 0xf6c10d40b580ea 0x50c2f840e18186 0x175a072ca070b22 0x282080c601122a) (w 0x102c05a85670296 0x13bc003807501a6 0x28403d80cc8143 0xdac244407b88de))) (q (q (w 0xdea050c35d0b2e 0xd1c05780ff038a 0x82409c84890a82 0x51410182670416) (w 0x2d633985e501a6 0xe8c01483f30b6d 0x1d4020840d016a 0x164405085e501a6)) (q (w 0x1c03d813f00ee 0xd74244404189de 0x13c23140a18416 0x1b7c342824508ea) (w 0xd7424486f90536 0xe8c21781d3008e 0x13bc00380a1028a 0x1d403d80cf01a6)))))) (q (q (q (q (q (w 0x2863428474809f 0x9ac027867301c1 0x10403a84db019e 0x117c21d80108083) (w 0x12640fe839307fa 0x244402b85910336 0x104086856701d2 0x1d403b84db019e)) (q (w 0x484277807b02e6 0x1b4c073401180f6 0x13e04380108083 0x17943c782ff06e1) (w 0x212c3d7838880f7 0x4403280b700da 0x39430540b5809e 0x1d402780b50bca))) (q (q (w 0x1642027c011005a 0x2d62f285b70a32 0x1c00880bb10c2 0x285c31985b681c3) (w 0xe24246838f0c16 0x36c032806d028e 0x402072c04f0022 0x136c07080e50ce6)) (q (w 0x38603a8011014a 0x159a072c27d0435 0x36c02780e1036e 0x1943a2404f8022) (w 0x9ac06140e18f06 0x13c30580c38246 0x642008c011005a 0x12c205807501aa)))) (q (q (q (w 0xbd2025c0070022 0x51411c82b10532 0x5ec01881f302d6 0x1e9c0698129060a) (w 0x64419a815303ea 0x44025803183ea 0x14a40fb404b800e 0x1e9420f8145047a)) (q (w 0x54c03a80d30816 0x13e00380110096 0x79c28481830621 0x12c0a9804f0366) (w 0x4401880070022 0xa2c2ab4011800e 0xfe42db868d0ab6 0x169a018c0750b22))) (q (q (w 0x16da025c5b109fa 0xd54413404f894e 0xc8c1798327053a 0x107421281b1017e) (w 0x34c165814500b2 0x102c0038011105e 0xb043fa40e780ea 0xc6416e84c9053a)) (q (w 0x1c4e082bf0832 0x2e412183f881d3 0x4c09c89910982 0xa40d881ff083e) (w 0x5ac02c807501d2 0x14c067820b0412 0x20bc06982cb028a 0x1792074c0070022))))) (q (q (q (q (w 0x2e400a41098262 0x7fc00981391322 0x42426480bf0052 0xabc2f284a501d2) (w 0x281c41780e7053e 0x82402c857902d6 0x51402980cf0416 0x4403a840b0596)) (q (w 0x5e2009c0d3000e 0x281c00685e5094a 0x5e2006c0750026 0x12c253801580ea) (w 0x164009800d1096 0x102c1658145140e 0x34c003801100ea 0x4e2528974801b))) (q (q (w 0x1bfc23887a30ae9 0x9ac148404b8436 0x51402980cf0173 0x4403a840b0596) (w 0x340dd80d3000e 0x281c0278178801b 0x51402c856680a7 0x1c03a840b0596)) (q (w 0x36006801101a6 0x1bfc03d40bf810e 0x1062f280410a32 0x104430804f0029) (w 0x2ec03a8a07017e 0xb4003800d014a 0x259410d400d801a 0x9e439a899107f2)))) (q (q (q (w 0x56252806f0052 0x105c1b483010991 0x5140f8830907c2 0x1e84023824d008a) (w 0x1d6c46285e5002a 0x1bc13583c90ebe 0x344066815900ce 0x34003801104b6)) (q (w 0x51406c80cc802b 0x1d615783870083 0xa6c41981310991 0xa7c18e80f908a6) (w 0x7c40c183870866 0x1ee13781db04ea 0x102c19481f10199 0x4403a85e500f6))) (q (q (w 0x1d600a800d000e 0x9cc2d5834b06a5 0x14dc148407b923a 0x212c3c985e500f6) (w 0x1bc03381ff04d6 0x77413781db0af2 0x2fe03a8015000e 0x1c2cb82af0c21)) (q (w 0x12c4c840e78816 0x39c2f284a5123a 0x96c00a8075017e 0x9dc0a2404b801a) (w 0xca4020407584ea 0x3400380750816 0x1642020c04b002a 0x1e0c1c685e500f6))))))) (q (q (q (q (q (w 0x15e445a884b0366 0x7740ed806f00ce 0x10400a800d049a 0x540258052802b) (w 0x211a00ac00d04b6 0xa407b85850c6e 0x9ec425817f042a 0x3405b8123010e)) (q (w 0x1b4a020c0150176 0x1542025c6ff0a32 0x8040ff880101fe 0x19443085e51282) (w 0x5bc13582091096 0x2ec006800703b2 0x10404380b70282 0xdb42f24041802a))) (q (q (w 0x21842f2804b00eb 0x2ec00380870082 0x3840a44041802a 0x12e05d80f70052) (w 0x1e3c025875313dd 0x93448e80bb0b22 0x21c05b80531096 0x51200ac0150082)) (q (w 0x222c4888275008a 0x5a020c1dd00ce 0x5e488817f03fe 0x5c1ec84a50109) (w 0x1c00680150082 0x3412d8015005a 0x2702006c015005a 0x270200ac1ff03a2)))) (q (q (q (w 0x1bfc1f980291282 0x179413585910436 0x53c15786a5002f 0x98c3a48011070e) (w 0x3aa016c007001a 0x840b889c1009a 0x2774148402183a2 0xa7402f8021008e)) (q (w 0x1f5c25d84910712 0xe9c1ae82ad0912 0x10cc0a783870c0a 0xc2010c0070022) (w 0x5c44e0884d0052 0x20f400b403181a6 0x51401881d110f2 0xb142c885e501a6))) (q (q (w 0xe4c17580210562 0x1d24135827b005a 0x34131813f00ee 0xe1c14f8433029e) (w 0x1c00880d3028a 0x175c109854c802f 0x862c885b70112 0x5e00680170241)) (q (w 0x12ec2c880b312b9 0x1840a381390fae 0x540db806500da 0x53c06d80bb055e) (w 0x441c3800d014a 0x74439d4015800e 0xe242f282b10042 0x1b40a387d70976))))) (q (q (q (w 0xe1c05280db00ca 0x54003814f0022 0x5c0698145001a 0x32c05b827a802b) (w 0x3dc2c8402180ee 0x60405d82150052 0x5400b800d0042 0x1f042f8401588de)) (q (w 0x7b40ff809305a2 0x212c1ab834704c6 0x504133856d06be 0x1c008800d002a) (w 0x3fc01b821a802f 0x1a9409c80af0b22 0x8400b80e48043 0x2c1af80690d4a))) (q (w 0x5ac2b6826303da 0x99c2bc81bf0412 0x3400880150282 0x4400a81eb000e) (w 0xb801a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12617769074),(1,292188307457485764812016443414),(2,1035945575864991776),(3,1884206),(4,129207314800754),(5,1080963976730624032),(6,1080963976731189294),(7,1761313),(8,16644292654),(9,128650578870359),(10,1080963978207936558),(12,118209782317210),(13,8486520207830917529710),(14,66193153267439371959918614),(15,118208171581585),(17,118207567044679),(18,14429708334),(19,10671489057),(21,87421509550113),(25,136901479882785),(26,75264266387686887511220383),(30,87420906364974),(33,113810124955694),(36,113259362508847),(39,12214788211),(40,66193153267439373503430687),(42,8523359626942741372974),(43,12685058205),(44,1482909),(45,1121520565721038962),(46,128654806794350),(53,136903896260761),(56,118208171556978),(57,15772000427),(58,119861129666670),(59,1466482),(60,16643973235),(66,1080992567254761587),(67,1794203),(70,508950191756541983),(74,13825335343),(79,87421309026337),(80,72846414752957380297203888),(81,14698143899),(83,127008291610783),(84,10201727009),(85,10671595675),(86,1302683),(88,1121523315238363289),(90,963870386418876442),(91,1286299),(92,12683968544),(94,5030609576200090506493945557811231),(96,1080981566500823087),(97,100066967625760),(98,87421443252270),(99,126456052007022),(100,79168595681312),(102,12617859226),(103,12617924762),(104,11946770586),(105,11611234350),(106,1499315),(107,12685041835),(108,12684992669),(110,10738720921),(111,75264266387669292573155374),(114,8855364963981952172078),(118,1121514519010885746),(119,15704383535),(122,15705202735),(123,17594266632206),(125,8080367521303252688919),(126,16644882615),(127,963870386419859479),(128,128656685875318),(129,119854485848097),(135,14429413491),(136,9150643533476633919534),(137,1499250),(139,25840603807761),(142,85772108693537),(143,8670956116769457758240),(144,11409768562),(146,1080993118353178778),(147,136904365744242),(148,12281856078),(149,15168397426),(150,10671562894),(154,136354878382182),(155,128658297274486),(159,12617728114),(166,596757828733844568576121626639),(167,127004935774254),(169,127005875298350),(170,995412629731557490),(171,927842139223859247),(173,8523382168583600185458),(174,12282282134),(175,8892371075658583056529),(178,1121496924005982254),(179,8634116675671562698867),(181,12416622746),(186,12617728151),(187,824252201572737178),(190,14698496188),(195,136903627563189),(196,8080642291466648109103),(197,833264898251276334),(199,129207314604146),(201,14765744242),(202,100063746351214),(203,95117487751214),(204,7933054828629254611086),(207,126458267099183),(210,4538254852894545412127),(211,14429913271),(212,129204898447406),(215,10671562897),(217,96768433111086),(218,12617965722),(222,1080930988496183343),(223,846769099258085422),(227,1121523315238363278),(228,98967993155738),(229,128654807089199),(230,128653196148783),(233,132503030800430),(235,100616723710066),(237,129205233991726),(238,129204562903086),(242,70726698891498371206799385),(244,131956831281199),(246,15704957051),(247,12148170866),(252,131957099716655),(253,14765744343),(258,101716369662106),(259,100615649935474),(262,75264635128894884081279129),(263,132506923581613),(266,103915459821614),(267,531455546046595094),(269,8188248174),(278,100617461899414),(279,1085494517078237230),(280,120409141166239),(281,53801737380825729387978766),(282,53801737380843322580664351),(285,15168364658),(287,1022417732069671027),(288,945869731537051763),(291,8523413693780991590447),(293,14698340522),(298,127005875159086),(299,16644849778),(302,120408470012063),(303,1269793),(304,1116992771334234222),(305,1080993118688264238),(311,129202952192046),(312,2393606609856020066349125359288326),(314,15772000413),(318,1080977167917899822),(319,932332544376094766),(321,55313890766013748052492302),(322,1040432130646196270),(323,544997681010171936),(324,128650780229742),(327,4026990624),(339,968390482010407065),(356,1245217),(361,119854687215726),(363,1040449725315358862),(372,720663361889640494),(375,571990865300133776570471104535),(376,78618772627481),(393,495439944778072078),(394,1035946125620879474),(402,16644751449),(409,124259512541298),(423,118211795902578),(428,120410953375858),(430,14430134386),(431,14698569842),(432,542281209981985928488721580063),(433,72846451578895381797847064),(435,13893034107),(442,1040424433326628910),(444,41210936160199455351396705961651732511),(446,71032915266509249379713071),(447,531472590289027094),(449,9150548897408366739512),(456,113811735363694),(465,1085494515131858990),(472,1040432129907769390),(476,128650578870327),(477,3758489631),(478,136351656632435),(480,5906235424),(483,136901479964718),(498,1117005966949933088),(505,391843406298734606),(506,355810211233259542),(508,17594266599438),(509,7933032308978427805810),(511,1085484072322023622),(514,129208120270962),(516,15436898419),(517,15705333875),(521,8375353290849712988198),(533,100615985512481),(538,113252852031503),(549,1085496717980852429),(567,1294369),(573,15435948079),(579,69820004526785198222139414),(580,134154512908402),(585,136905640812658),(611,131957033476281),(626,12349530278),(655,67078330368103),(662,62127709175822),(674,1035927979517992976),(691,10604478497),(694,136903292002418),(711,136347428249630),(715,127008090284239),(716,8855364996969582411823),(719,131951059410991),(724,126458199982199),(749,126458199466099),(750,1117010363520278638),(753,15705260155),(762,1080990366620901488),(771,1116959785179602974),(772,16107036719),(782,103916131229846),(788,1058459725644046478),(791,119311441690777),(799,360331405596942367),(802,136903762043084),(809,247715573772001294),(811,66524144861216),(817,78617229123606),(821,120960977617055),(823,990907377279524979),(825,136353804632183),(826,136354878374007),(827,1040440377856114857),(832,968374535870169230),(835,8634058129426230091926),(837,118205419774062),(840,508936997617008665),(849,1117005969500332110),(850,14362787959),(859,83015275634702),(862,1053968768856645742),(867,71032915316054894205812850),(869,544965794635972625),(876,1117005967487270944),(880,4169459582458443063310),(881,118761685950623),(887,129206173802669),(889,118208171581593),(893,118761685434482),(894,1117021357562339383),(900,1117012566570066030),(901,136349642858551),(911,120410617757855),(922,1058466323049865370),(926,129207382008015),(929,1035946125889749142),(932,1917051),(934,33549720847840844401811478),(960,83568722837536),(962,72544220164525770350887084),(963,127007620407462),(965,67078129041455),(967,17594266632214),(969,1040449725517127830),(973,67078129066031),(975,129207314800791),(978,1085494518957400233),(982,118761685926067),(1006,124259109585010),(1007,1121496924475957398),(1012,62128313196576),(1016,1117025213907132585),(1019,98416962257038),(1020,534850550051423518200377278608),(1026,1058472920454783090),(1030,16644243545),(1033,1085496717980950733),(1043,945841693990191136),(1047,1121523315976560841),(1052,6174736416),(1056,932332544577454225),(1058,1044962122311327951),(1061,14631010397),(1068,136354006221005),(1071,1085496716369961130),(1072,127008023109787),(1073,126456051392551),(1078,927767363909312538),(1081,1117006520397512823),(1082,10671595673),(1084,131955220938833),(1085,136351656902713),(1092,4464575984431777832985),(1096,120410952949874),(1109,1040448076048335047),(1114,103915862761628),(1116,118761685926041),(1121,6174670880),(1127,100615985512590),(1139,1040449725315334258),(1146,62128581246993),(1147,1085496716705767622),(1148,71032952232058840738758770),(1150,1040455772025569327),(1152,136353804386393),(1164,62126165450784),(1165,50583642505248),(1166,14630740083),(1167,1058466322848104590),(1168,14362271859),(1174,8523382166934332252302),(1185,1085497268139065425),(1193,963800558974787598),(1200,128658296397871),(1204,684609269458657312),(1207,101712409255968),(1209,55312414747264123628871694),(1210,128650780237934),(1214,67078128787503),(1216,128656685785135),(1217,85214298890254),(1248,96768164479022),(1265,131955220668463),(1266,1116992772810154000),(1272,770176012641493006),(1276,10470162465),(1279,1117005969499996217),(1281,16106528815),(1282,126456051982451),(1283,15704481907),(1291,16644489335),(1300,10604445729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x159c51480570419 0x540f784930016 0x442768011001a 0x76c0bb88b48017) (w 0xf1c0d980df03ba 0x8dc0c5816503ae 0x1c008815309ca 0x19412a400d8016)) (q (w 0x2e003800b001a 0x3602182150199 0x4608682e913f1 0x39400ac06904fd) (w 0x86056800a802f 0x1bc01e8879104d 0x340ee827504de 0xb6012805501a6))) (q (q (w 0x212018c03d032d 0x342f284a5005a 0x9402a80d30042 0x8401580070016) (w 0x6ec05c400d8016 0x10c13f89c102ea 0xae003814f0016 0xac13e80d700b9)) (q (w 0x4fc13d88750152 0x12b4131814506ea 0x1794003800d0b6e 0xae069800b004a) (w 0xac2b681ed002d 0x16dc256826309de 0x942f28007001a 0x2b400681210016)))) (q (q (q (w 0x34c061400d8016 0x5e305802500aa 0x37406680d90239 0xc42768017021a) (w 0x1c02a80d30042 0x5e006800b004a 0xa5c3c380a10001 0x74c11780430562)) (q (w 0x5140a783a3085e 0x13b4088802501a6 0x340058007002e 0x405681208003) (w 0xf92000c0170016 0x9ac147887b018a 0x7bc1058489002a 0x942f28141037e))) (q (q (w 0x2c00b84ed0002 0x6fc02b8011001a 0x40a0800b002e 0x59a000c00b015a) (w 0x8414281a90086 0x2c012805501a6 0xec4003800102a6 0x6003800b0002)) (q (w 0xcf42a6400788f6 0x254a005c0290646 0x247c2eb400d821e 0x400680290076) (w 0x86a008ca07123a 0x44003ca05000e 0x4623785b70b22 0x2ec003810f0169))))) (q (q (q (q (w 0xbbc3c740078022 0x560ce82168023 0x85a00bc79b0001 0x129c38582610346) (w 0x254c253868a8043 0x10d42c88001012a 0x247a012c5910002 0x34014802b810e)) (q (w 0x2006c91d140e 0x82006c00d037a 0x9400081c705ae 0x92010c029000e) (w 0x47c305400d801a 0x247408784ed0bca 0xabc1b18596805b 0xfe403f80890bca))) (q (q (w 0xc60038025001a 0x17941bf834b0be1 0x2c48f8021053e 0x129c00880bb01e6) (w 0x1c012800d005a 0x4018802f0052 0x68437e83ba8017 0xfe41dc801188c2)) (q (w 0x13b412385e50112 0x2c00680010816 0x16dc2c88007004a 0x2e06a8234800f) (w 0x1fa431f807d0045 0x622006c32b07ea 0x175a010c001010e 0x43cd80010016)))) (q (q (q (w 0x17943028007094a 0x492005c0070042 0xe24039841b00da 0x1f7c26281450716) (w 0x26c0ae81a7030e 0x1c277802181aa 0x44f1800b00ea 0xec4b983f48017)) (q (w 0x54403981448047 0x88411280d102d6 0xb64b781a6804b 0x1642011c1c30045) (w 0x40cf800b8016 0x280c0d24031800e 0x176c10d80010bae 0x2c00089e30062))) (q (q (w 0x278c011400b8b22 0xb601680008047 0x86c01684a50b95 0x44f180070046) (w 0x2e302800b140e 0x1642011c6b70505 0xb6276800b8016 0xe0a018c10f12f9)) (q (w 0x109c20b8223044e 0xb44189832708ea 0x1cc107844d10be 0x15940af822d028a) (w 0x15341fa807d0102 0xec23381bb0382 0x182c00080310bca 0x401d84670046)))))) (q (q (q (q (q (w 0x1c005802d12ea 0xb403c800108ce 0x3f4003400b8bae 0x2e2c8800b005a) (w 0x67c00384ed0041 0x41c884a50bca 0x2a010c0070016 0x69a016c0070722)) (q (w 0xc62cb8845098e 0x8e00081c30045 0x129401180310bbd 0x71c49040238816) (w 0x8401680230052 0x8627680070016 0x1c011c19f0001 0x8601680210bb6))) (q (q (w 0x13b401086090001 0x72a016c4ef0043 0xde000803181aa 0x69c430816b0491) (w 0xe4201ec0d50cee 0x2c010800700f2 0x23dc317803c8083 0xb401082af0b2e)) (q (w 0x1c011800b000e 0x402084610c02 0x57410282208047 0x92c03980870f3e) (w 0x250c1e0403d81aa 0x1e9410f843d02d2 0x3640a28151085e 0x2dc0da805901a2)))) (q (q (q (w 0x17c4192891b1096 0xb4010803d01aa 0x4d400580070046 0x402084650042) (w 0x1042308601000e 0x1e23785910002 0x1fda005c049020d 0x972010c0010092)) (q (w 0x6bc4b4402393e2 0x1c2db80010c0a 0x1e6c071866e805b 0x42c302813b00d2) (w 0x8402480cf025a 0x16dc25380010016 0x1c056802d000e 0x27450182828043))) (q (q (w 0x882016c6810052 0x354302809712de 0x8601080070002 0xac03780290045) (w 0x247450382411406 0x8410d80070002 0x24740ca402b809e 0xae003802b0146)) (q (w 0x3540cf80250069 0x5a012c001013a 0x94490860506ce 0x2b40158021000e) (w 0x5e0008609000e 0x1c7c168852d0b31 0x2c30281af00d2 0x41408380290002))))) (q (q (q (q (w 0x860818007021a 0xfc04f4025802e 0x4140838025006b 0xcc00b810d000e) (w 0x182400b8007015a 0x12409640178002 0xa44674025835e 0x1c00080d50046)) (q (w 0x8e01580011406 0x1c000802d0bb9 0x8c48e802b002e 0x43048007015a) (w 0x5c0568020802f 0x41c2158035000e 0x43400380ad020a 0x5e0008609002e))) (q (q (w 0x203441c402189da 0x8e36c801f1096 0xda4371402b814e 0x8c0fd881307c2) (w 0xb407a8742805b 0x7c01584090132 0x26408580250092 0x9ac0378230803f)) (q (w 0x20e41e7828f0cd6 0x5c00f890110f6 0x400380250042 0x7e01083bd05a6) (w 0x25c0ab861d0391 0x1c00080d5036a 0x5ac3fc401f803e 0xa5c27688590282)))) (q (q (q (w 0x38c09d83e104f6 0xd5403181050dde 0x1cf40be803f06b6 0x247c39a879f05c6) (w 0x8427687088043 0xae0038017003e 0x420582470d79 0x4a016c01f0056)) (q (w 0x4e01685e50056 0x1772015c097000d 0x35406880730032 0xc41b3801709da) (w 0x2b400f80130002 0x2540004013800e 0x10fc06840198026 0x1e4c1a8806f07fe))) (q (q (w 0x17ec0008247055e 0x119400b80070132 0x7e00c80010026 0x7c205824712c1) (w 0x7e00c80130002 0xb642583251071 0x210443a887b0191 0x5c00384ed005a)) (q (w 0x1c01080190002 0x180400f8019002e 0x4e000801308c2 0x1cc0a2823f0fe1) (w 0x3540da80d10c3a 0x4c00b802b09da 0x1a009c013006e 0xb22009c013015a))))))) (q (q (q (q (q (q (w 0x1c0098001004a 0x41c01f8026802f 0x5c00cc25f021a 0x8ea003c0070026) (w 0x101412b4013880a 0x1f405d8206802f 0x4a400083f501ee 0x4a4000803b000e)) (q (w 0x8a42db401f800e 0x1fc2b240218aca 0x41fa80258b6e 0xae00185ce804f) (w 0xb600086910c09 0x175a018c3f50bad 0x9e2c88a29004e 0x9c019c0070225))) (q (q (w 0xd60038804804f 0x42c068802913e1 0x101409540378002 0x10cc47c403d800e) (w 0x1cc3c28145052e 0x10143638405024e 0x1061958780807f 0x246200bc007002d)) (q (w 0x18140008021001e 0x181402085d68043 0x13b401085e50592 0x224400780228043) (w 0x3e0138021000e 0x218c2b28083042d 0x19cc2f2887b0002 0x16dc010800f002e)))) (q (q (q (w 0x182c0f285648047 0x8433985e50436 0x3c01180011302 0xa22007c0330b6e) (w 0xb42b24021800e 0x9e00380088047 0x16da016c0070665 0x3c18281290046)) (q (w 0xce2768023800e 0x6641a787ad01d9 0x14ec01486290c8a 0x82020c11707f2) (w 0xc14094800106fa 0x182a021c007001e 0x1c000878b090e 0x21ec02180ff0b6e))) (q (q (w 0x3c18281290066 0x1f744554043800e 0x4a4000807711fa 0x1162258007060a) (w 0x1c18281290179 0xcf41788322808f 0x12625085630a96 0x14ec19e86630645)) (q (w 0x21cc08b80230092 0x1c18281290002 0xed2011c00f0066 0x1f43c98687069e) (w 0xdf42cb80470046 0x4a401980010ce6 0x8e0078007060a 0x157c2d7814d0ca5))))) (q (q (q (q (w 0xc14094837d055e 0x11e0008461000e 0x11842af874d0b5d 0x12420280448093) (w 0x116c1bc804701fe 0x4011804309b2 0x3c18281290066 0x17ea011c591000e)) (q (w 0x19d400080438006 0x11e00383050252 0x4a401980230b6e 0x94003800f060a) (w 0x1c00783050252 0x1d22011ca290b22 0x86c0198025802e 0x4a42db80f10b1e))) (q (q (w 0x8c0198007060a 0xcc00b80ef001e 0x28c0e640498002 0x1c2025c0070002) (w 0x13601180ad000e 0x17ec2b288890c15 0xcc000804d0bca 0xc1409485b70092)) (q (w 0x8c00c8007001e 0xfd4015400f801e 0x2011c001000e 0x3a015c0070006) (w 0x224011403380d6 0x1262d485e50047 0x1242d8808d0b4d 0x164401e80330002)))) (q (q (q (w 0xce003800909de 0x12600780070629 0x16dc2f286750045 0x13b401e80238092) (w 0x1c00485910066 0x175a004c007031e 0x16443028001001a 0x4e0038012801b)) (q (w 0x400380770465 0x1534314805a8067 0x18140198029005e 0x4c01f882f0002) (w 0x9c2019c007080a 0x86c1f980390346 0x164400080890066 0x1c00986a50bca))) (q (q (w 0x2004c0090b6e 0x1f400140338dc2 0xbc2a6862907f6 0x218c2fd80330052) (w 0x7a400780070002 0x342db86050002 0x1c02140038012 0x17942db80890002)) (q (w 0xe00480030067 0x18a4153807701d9 0xfe4014802f0a8a 0x42d48007001e) (w 0xe410889188073 0x10201cc5f50002 0x1bea01fc001000e 0x3401c803f00fa)))))) (q (q (q (q (q (w 0x3c00185a90756 0xe2c88009000e 0xc00082870c15 0x1642001c6050b6e) (w 0x13b4001c003003e 0x179404480308013 0x1142db80010026 0x360018007080a)) (q (w 0x104a009c0090046 0xfec22588f7053e 0x3c000804700fa 0x218c2db85fb000e) (w 0x3400186750002 0x19d401980130012 0x7c2c88009001a 0xd7445c40038b22))) (q (q (w 0xa004c007001e 0x2001c5910236 0xd6430285d706c2 0x7e400780070162) (w 0x12b4010400d8002 0x40fc800d0bca 0x1d2400d400d89da 0x340008961080e)) (q (w 0x1e2a006c5b70006 0xeac00440138d4a 0x40fc8013001e 0x13b400680030bc6) (w 0x23c47340098b22 0x27fc00a8656801b 0x4e1fa83f90baa 0x2241fc80110435)))) (q (q (q (w 0x564c180fa8023 0x4c07d80bb10d9 0x6e0008009000e 0x1a8c01d801507e9) (w 0x1c00480010036 0x165c0ad862e802b 0x560078007002a 0x64a009c0130001)) (q (w 0x24b403b835f02aa 0x4c02880070a96 0x2241fc8029005e 0x400a85e50ce6) (w 0x402009c5b70012 0x3400180130bc6 0x2450b8007001e 0x17943398010801b))) (q (q (w 0x178c0048001001a 0x362db80030026 0xc00684070059 0x7401585f88023) (w 0x442f280890cea 0x1d22008c009001a 0x16d42d6851f0006 0xc00089610022)) (q (w 0x4da008c009001a 0x2400686750006 0x1c08985910022 0x3a001c5910236) (w 0x212c47a400981ba 0x4cc2a6812f001b 0x13b401e86050012 0x943a48003001e))))) (q (q (q (w 0xd406085b68013 0x4600480030002 0x1c00080ad0399 0x16da008c0110006) (w 0x5c07780f10c0e 0x4004801109da 0x43406e40098006 0x2400780030023)) (q (w 0x3c04580368013 0x3a009c00700ee 0x230a00ac003035e 0x3c37988911096) (w 0x21e400280070006 0x4a002c009002a 0x342a640138156 0x542cf81e90026))) (q (q (w 0x1401380010012 0x31a002c6050006 0x1400481e90bc6 0xc002804b0002) (w 0x16001800f0022 0x182a004c9e50191 0x13b400485b70d96 0x1600a80050002)) (q (w 0x43400c80ab0015 0x400a800513f2 0x2b410340018006 0x1c00180010122) (w 0x1e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h48 h62 h67 h69 h73 h95 h96 h112 h126 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u82 Z1323 82),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4161 u62 62) u126 126)⟩,⟨Z519,(R u63 (R u32 Z1562 32) 63),Z2946,Z519⟩,⟨Z761,(R u98 Z1950 98),Z3495,Z761⟩,⟨Z1064,Z2198,Z3969,Z1064⟩⟩,⟨⟨Z288,(R (R Z1390 u95 95) u123 123),(R Z2643 u119 119),Z288⟩,⟨(R Z590 u140 140),Z1751,(R u63 Z3025 63),(R Z590 u140 140)⟩,⟨(R u32 Z791 32),(R (R Z2008 u111 111) u119 119),Z3691,(R u32 Z791 32)⟩,⟨Z1139,Z2247,Z4032,Z1139⟩⟩,⟨⟨Z336,Z1440,(R (R Z2747 u119 119) u125 125),Z336⟩,⟨Z628,(R u98 Z1827 98),(R u128 Z3114 128),Z628⟩,⟨(R u82 Z907 82),Z2056,Z3907,(R u82 Z907 82)⟩,⟨(R u32 Z1190 32),(R Z2300 u173 173),Z4060,(R u32 Z1190 32)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R Z1494 u95 95),(R u63 Z2821 63),(R u73 (R u65 Z437 65) 73)⟩,⟨Z709,Z1886,(R u63 Z3242 63),Z709⟩,⟨(R u82 Z997 82),(R u34 Z2135 34),Z3936,(R u82 Z997 82)⟩,⟨(R (R Z1256 u9 9) u17 17),(R (R Z2381 u112 112) u126 126),Z4121,(R (R Z1256 u9 9) u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1331 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4166 u62 62) u126 126)⟩,⟨Z531,(R u63 Z1572 63),(R (R Z2961 u123 123) u125 125),Z531⟩,⟨(R (R Z775 u95 95) u111 111),Z1962,Z3546,(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),(R (R Z2219 u111 111) u123 123),Z3976,(R u18 Z1081 18)⟩⟩,⟨⟨Z300,(R u32 Z1400 32),Z2652,Z300⟩,⟨Z607,Z1777,(R u63 Z3035 63),Z607⟩,⟨(R u48 Z795 48),(R u48 Z2016 48),Z3773,(R u48 Z795 48)⟩,⟨(R Z1154 u151 151),Z2258,Z4039,(R Z1154 u151 151)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z1446 u96 96),(R (R Z2752 u119 119) u125 125),(R (R Z349 u67 67) u69 69)⟩,⟨(R u73 Z645 73),(R u98 Z1837 98),(R Z3121 u123 123),(R u73 Z645 73)⟩,⟨Z935,Z2065,Z3914,Z935⟩,⟨(R u32 Z1202 32),(R (R Z2325 u111 111) u125 125),(R (R Z4064 u62 62) u126 126),(R u32 Z1202 32)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1499 u95 95) u125 125),Z2859,(R u73 (R u65 Z447 65) 73)⟩,⟨Z718,(R (R Z1903 u69 69) u97 97),(R u63 Z3246 63),Z718⟩,⟨(R u82 Z1007 82),(R u98 Z2154 98),Z3944,(R u82 Z1007 82)⟩,⟨(R u73 Z1264 73),(R u63 (R u48 Z2392 48) 63),Z4128,(R u73 Z1264 73)⟩⟩⟩,⟨⟨⟨Z185,Z1351,(R Z2616 u179 179),Z185⟩,⟨Z544,(R (R (R u32 Z1630 32) u64 64) u160 160),Z2994,Z544⟩,⟨(R u48 Z781 48),(R Z1979 u167 167),Z3632,(R u48 Z781 48)⟩,⟨(R u82 Z1113 82),(R u48 Z2224 48),(R (R Z3980 u62 62) u126 126),(R u82 Z1113 82)⟩⟩,⟨⟨Z309,(R u32 Z1412 32),Z2681,Z309⟩,⟨Z613,(R (R Z1794 u67 67) u97 97),Z3081,Z613⟩,⟨Z805,(R u48 Z2031 48),Z3868,Z805⟩,⟨Z1167,(R Z2270 u112 112),Z4046,Z1167⟩⟩,⟨⟨Z395,Z1456,(R (R Z2804 u114 114) u126 126),Z395⟩,⟨(R u73 Z651 73),Z1852,(R u63 Z3138 63),(R u73 Z651 73)⟩,⟨Z952,(R u73 Z2094 73),Z3919,Z952⟩,⟨Z1214,(R u48 Z2330 48),Z4109,Z1214⟩⟩,⟨⟨(R u73 Z455 73),(R u32 Z1503 32),(R u128 Z2902 128),(R u73 Z455 73)⟩,⟨Z724,(R u34 Z1916 34),Z3317,Z724⟩,⟨Z1021,Z2170,Z3955,Z1021⟩,⟨(R u73 Z1273 73),(R u63 Z2399 63),(R (R Z4132 u62 62) u126 126),(R u73 Z1273 73)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z1367 u155 155),Z2630,(R u1 Z206 1)⟩,⟨(R u73 Z551 73),(R u98 Z1736 98),(R (R Z3017 u114 114) u126 126),(R u73 Z551 73)⟩,⟨(R u48 Z786 48),Z1985,Z3642,(R u48 Z786 48)⟩,⟨(R u82 Z1121 82),(R u48 Z2236 48),Z4024,(R u82 Z1121 82)⟩⟩,⟨⟨Z317,Z1428,Z2700,Z317⟩,⟨Z617,(R u34 Z1800 34),(R u128 Z3108 128),Z617⟩,⟨(R (R Z827 u96 96) u112 112),Z2043,Z3900,(R (R Z827 u96 96) u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2285,Z4053,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z403,(R Z1473 u157 157),(R u63 Z2814 63),Z403⟩,⟨Z660,(R Z1875 u33 33),(R u63 Z3238 63),Z660⟩,⟨(R (R Z967 u67 67) u81 81),Z2102,Z3929,(R (R Z967 u67 67) u81 81)⟩,⟨Z1227,Z2364,Z4114,Z1227⟩⟩,⟨⟨Z497,(R (R Z1548 u96 96) u126 126),Z2922,Z497⟩,⟨(R Z749 u143 143),(R u98 Z1938 98),Z3328,(R Z749 u143 143)⟩,⟨(R Z1046 u17 17),(R Z2191 u171 171),(R (R Z3960 u62 62) u126 126),(R Z1046 u17 17)⟩,⟨(R u18 Z1290 18),(R (R (R u48 Z2459 48) u64 64) u176 176),Z4156,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u82 Z1325 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4163⟩,⟨Z522,(R u63 (R u32 Z1563 32) 63),Z2958,Z522⟩,⟨(R Z772 u111 111),Z1955,Z3496,(R Z772 u111 111)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2205,Z3970,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z289,(R (R Z1392 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z289⟩,⟨Z594,Z1763,(R u63 Z3029 63),Z594⟩,⟨(R u48 Z792 48),(R (R Z2009 u111 111) u119 119),Z3706,(R u48 Z792 48)⟩,⟨Z1148,Z2252,(R (R Z4033 u62 62) u126 126),Z1148⟩⟩,⟨⟨Z346,(R Z1442 u96 96),(R (R Z2748 u119 119) u125 125),Z346⟩,⟨Z632,(R u98 Z1828 98),(R u128 Z3115 128),Z632⟩,⟨(R u82 Z910 82),(R Z2059 u112 112),Z3908,(R u82 Z910 82)⟩,⟨(R u32 Z1191 32),(R Z2302 u173 173),Z4061,(R u32 Z1191 32)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1495 u95 95) u125 125),(R u63 Z2823 63),(R u73 (R u65 Z441 65) 73)⟩,⟨Z713,Z1892,(R u63 Z3243 63),Z713⟩,⟨(R u82 Z998 82),(R u98 Z2145 98),Z3938,(R u82 Z998 82)⟩,⟨(R (R Z1259 u9 9) u17 17),(R u63 (R u48 Z2385 48) 63),Z4122,(R (R Z1259 u9 9) u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1332 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4167 u62 62) u126 126)⟩,⟨(R u73 Z539 73),(R u63 Z1573 63),(R (R Z2964 u123 123) u125 125),(R u73 Z539 73)⟩,⟨(R (R Z776 u95 95) u111 111),Z1965,Z3560,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R (R Z2221 u111 111) u123 123),Z3977,(R u82 Z1103 82)⟩⟩,⟨⟨Z302,(R u32 Z1401 32),Z2655,Z302⟩,⟨Z610,Z1778,(R u63 Z3036 63),Z610⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2019 48),Z3774,(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1155 u151 151),Z2259,Z4040,(R Z1155 u151 151)⟩⟩,⟨⟨Z353,Z1447,Z2782,Z353⟩,⟨Z647,(R u98 Z1838 98),(R u63 Z3135 63),Z647⟩,⟨(R Z941 u17 17),Z2076,Z3916,(R Z941 u17 17)⟩,⟨Z1205,(R (R Z2326 u111 111) u125 125),Z4103,Z1205⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1500,Z2869,(R u73 (R u65 Z449 65) 73)⟩,⟨Z719,(R (R Z1904 u69 69) u97 97),(R (R (R u63 Z3247 63) u64 64) u191 191),Z719⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),Z3945,(R u82 Z1009 82)⟩,⟨(R u73 Z1267 73),(R u63 Z2394 63),Z4129,(R u73 Z1267 73)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z1363 u155 155),(R Z2620 u179 179),(R (R Z190 u66 66) u67 67)⟩,⟨Z545,(R (R (R u32 Z1631 32) u64 64) u160 160),Z2995,Z545⟩,⟨(R u32 Z783 32),(R Z1982 u167 167),Z3633,(R u32 Z783 32)⟩,⟨(R u82 Z1115 82),(R u48 Z2228 48),Z4017,(R u82 Z1115 82)⟩⟩,⟨⟨Z310,(R u32 Z1413 32),Z2682,Z310⟩,⟨Z614,(R (R Z1795 u67 67) u97 97),(R (R Z3093 u64 64) u188 188),Z614⟩,⟨Z808,Z2034,Z3895,Z808⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2271 u112 112),Z4047,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z399,Z1457,(R (R Z2805 u114 114) u126 126),Z399⟩,⟨Z654,Z1854,(R u63 Z3139 63),Z654⟩,⟨Z961,Z2096,Z3923,Z961⟩,⟨Z1215,(R u48 Z2331 48),Z4110,Z1215⟩⟩,⟨⟨(R u73 Z486 73),(R u32 Z1514 32),(R u128 Z2903 128),(R u73 Z486 73)⟩,⟨Z735,(R u98 Z1932 98),Z3318,Z735⟩,⟨Z1023,Z2174,Z3956,Z1023⟩,⟨Z1274,(R u63 Z2401 63),Z4153,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1369,Z2636,(R u1 Z207 1)⟩,⟨(R u73 Z554 73),(R u98 Z1739 98),(R u63 Z3019 63),(R u73 Z554 73)⟩,⟨(R u48 (R u32 Z787 32) 48),Z1988,Z3651,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1129,(R u48 Z2240 48),Z4028,Z1129⟩⟩,⟨⟨Z320,Z1429,(R Z2726 u181 181),Z320⟩,⟨Z618,(R u34 Z1801 34),(R u128 Z3109 128),Z618⟩,⟨(R (R Z829 u96 96) u112 112),Z2044,Z3901,(R (R Z829 u96 96) u112 112)⟩,⟨Z1182,Z2286,Z4054,Z1182⟩⟩,⟨⟨Z404,Z1478,(R u63 Z2815 63),Z404⟩,⟨(R u73 Z663 73),(R Z1877 u33 33),(R u63 Z3239 63),(R u73 Z663 73)⟩,⟨Z970,(R u73 Z2103 73),Z3930,Z970⟩,⟨(R Z1234 u96 96),(R (R Z2376 u112 112) u126 126),Z4118,(R Z1234 u96 96)⟩⟩,⟨⟨(R Z511 u66 66),(R (R Z1552 u96 96) u126 126),(R Z2933 u185 185),(R Z511 u66 66)⟩,⟨(R Z750 u143 143),(R u98 Z1942 98),Z3488,(R Z750 u143 143)⟩,⟨Z1051,(R Z2193 u171 171),Z3963,Z1051⟩,⟨(R u18 Z1299 18),(R (R (R u48 Z2460 48) u64 64) u176 176),(R (R Z4157 u62 62) u126 126),(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1328 82),Z2525,(R (R Z4164 u62 62) u126 126)⟩,⟨Z529,(R u63 Z1569 63),(R (R Z2959 u123 123) u125 125),Z529⟩,⟨(R (R Z773 u95 95) u111 111),Z1958,Z3498,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2211,Z3971,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z1393 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),(R (R Z294 u66 66) u69 69)⟩,⟨Z598,Z1765,(R u63 Z3030 63),Z598⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R Z2010 u111 111) u119 119),Z3726,(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1151 u151 151),Z2253,Z4034,(R Z1151 u151 151)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z1443 u96 96),(R Z2749 u119 119),(R (R Z347 u67 67) u69 69)⟩,⟨Z633,(R u98 Z1829 98),(R u128 Z3116 128),Z633⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2063 u112 112),Z3912,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1196 32),Z2307,Z4062,(R u32 Z1196 32)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1496 u95 95) u125 125),(R u63 Z2824 63),(R u73 (R u65 Z443 65) 73)⟩,⟨Z716,(R (R Z1900 u69 69) u97 97),(R u63 Z3244 63),Z716⟩,⟨(R u82 Z999 82),(R u98 Z2148 98),(R (R Z3939 u62 62) u126 126),(R u82 Z999 82)⟩,⟨(R (R Z1260 u9 9) u17 17),(R u63 (R u48 Z2388 48) 63),(R (R Z4123 u62 62) u126 126),(R (R Z1260 u9 9) u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1337,Z2594,(R u1 Z103 1)⟩,⟨(R u73 Z541 73),(R (R (R u32 Z1628 32) u64 64) u160 160),Z2965,(R u73 Z541 73)⟩,⟨Z777,Z1968,Z3561,Z777⟩,⟨(R u82 Z1107 82),(R (R Z2222 u111 111) u123 123),Z3978,(R u82 Z1107 82)⟩⟩,⟨⟨Z307,Z1404,Z2679,Z307⟩,⟨Z611,Z1780,(R u63 Z3037 63),Z611⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2020 48),Z3854,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1156,Z2265,Z4044,Z1156⟩⟩,⟨⟨Z384,Z1454,Z2783,Z384⟩,⟨Z648,(R u98 Z1839 98),(R u63 Z3136 63),Z648⟩,⟨Z948,(R (R Z2088 u9 9) u33 33),(R (R Z3917 u62 62) u126 126),Z948⟩,⟨Z1211,(R (R Z2328 u111 111) u125 125),Z4104,Z1211⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u32 Z1501 32),(R u128 Z2896 128),(R u73 (R u65 Z450 65) 73)⟩,⟨Z720,(R u34 Z1906 34),(R u128 (R u127 Z3295 127) 128),Z720⟩,⟨(R u82 Z1010 82),(R u98 Z2158 98),Z3949,(R u82 Z1010 82)⟩,⟨Z1268,(R u63 Z2396 63),Z4130,Z1268⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z1364 u155 155),Z2623,(R (R Z191 u66 66) u67 67)⟩,⟨Z548,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3001,Z548⟩,⟨(R u48 Z784 48),(R Z1983 u167 167),Z3635,(R u48 Z784 48)⟩,⟨(R u82 Z1119 82),(R u48 Z2229 48),Z4018,(R u82 Z1119 82)⟩⟩,⟨⟨Z314,Z1423,(R Z2697 u114 114),Z314⟩,⟨Z615,(R (R Z1796 u67 67) u97 97),(R (R Z3094 u64 64) u188 188),Z615⟩,⟨Z814,Z2040,Z3896,Z814⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2275 u112 112),Z4048,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z400,(R Z1470 u157 157),(R u63 Z2808 63),Z400⟩,⟨(R u73 Z656 73),Z1866,(R u63 Z3140 63),(R u73 Z656 73)⟩,⟨(R (R Z964 u67 67) u81 81),(R u73 Z2097 73),Z3924,(R (R Z964 u67 67) u81 81)⟩,⟨Z1218,(R u48 Z2333 48),Z4112,Z1218⟩⟩,⟨⟨(R u73 Z489 73),Z1532,(R Z2908 u119 119),(R u73 Z489 73)⟩,⟨(R Z747 u143 143),(R u98 Z1936 98),Z3325,(R Z747 u143 143)⟩,⟨Z1032,Z2179,Z3957,Z1032⟩,⟨(R u73 Z1277 73),(R u63 Z2402 63),Z4154,(R u73 Z1277 73)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1375,(R (R Z2641 u119 119) u123 123),(R u1 Z211 1)⟩,⟨Z557,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3023 63),Z557⟩,⟨(R u32 Z789 32),Z1997,Z3661,(R u32 Z789 32)⟩,⟨Z1135,(R u48 Z2241 48),Z4029,Z1135⟩⟩,⟨⟨Z334,Z1430,Z2733,Z334⟩,⟨Z621,(R u34 Z1812 34),(R u128 Z3110 128),Z621⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2047,Z3902,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 Z1184 32),(R Z2297 u173 173),Z4055,(R u32 Z1184 32)⟩⟩,⟨⟨Z405,Z1481,(R u63 Z2817 63),Z405⟩,⟨Z701,Z1880,(R u63 Z3240 63),Z701⟩,⟨(R u18 Z971 18),(R u73 Z2106 73),Z3934,(R u18 Z971 18)⟩,⟨Z1235,(R (R Z2378 u112 112) u126 126),Z4119,Z1235⟩⟩,⟨⟨Z512,(R u63 (R u32 Z1557 32) 63),(R Z2934 u185 185),Z512⟩,⟨Z752,(R u98 Z1943 98),Z3489,Z752⟩,⟨Z1053,(R Z2195 u171 171),Z3964,Z1053⟩,⟨(R u82 Z1316 82),Z2488,Z4158,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u82 Z1329 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4165⟩,⟨Z530,(R u63 Z1571 63),(R (R Z2960 u123 123) u125 125),Z530⟩,⟨(R (R Z774 u95 95) u111 111),Z1961,Z3521,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2217 u111 111) u123 123),Z3975,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1394,Z2647,(R (R Z298 u66 66) u69 69)⟩,⟨Z604,(R Z1769 u33 33),(R u63 Z3031 63),Z604⟩,⟨(R u32 Z794 32),Z2011,Z3756,(R u32 Z794 32)⟩,⟨(R Z1153 u151 151),Z2257,Z4038,(R Z1153 u151 151)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z1445 u96 96),(R (R Z2750 u119 119) u125 125),(R (R Z348 u67 67) u69 69)⟩,⟨Z634,(R u98 Z1836 98),Z3117,Z634⟩,⟨Z917,Z2064,Z3913,Z917⟩,⟨(R u32 Z1199 32),(R (R Z2323 u111 111) u125 125),Z4063,(R u32 Z1199 32)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1497 u95 95) u125 125),(R u63 Z2826 63),(R u73 (R u65 Z446 65) 73)⟩,⟨Z717,(R (R Z1901 u69 69) u97 97),(R u63 Z3245 63),Z717⟩,⟨(R u82 Z1000 82),(R u98 Z2151 98),Z3940,(R u82 Z1000 82)⟩,⟨Z1262,(R u63 (R u48 Z2390 48) 63),Z4127,Z1262⟩⟩⟩,⟨⟨⟨Z184,Z1341,(R Z2615 u179 179),Z184⟩,⟨(R u73 Z542 73),(R (R (R u32 Z1629 32) u64 64) u160 160),Z2969,(R u73 Z542 73)⟩,⟨(R u32 Z780 32),Z1974,Z3613,(R u32 Z780 32)⟩,⟨(R u82 Z1109 82),Z2223,Z3979,(R u82 Z1109 82)⟩⟩,⟨⟨Z308,(R u32 Z1407 32),Z2680,Z308⟩,⟨Z612,Z1789,Z3071,Z612⟩,⟨Z804,(R u48 Z2028 48),Z3866,Z804⟩,⟨Z1161,Z2269,Z4045,Z1161⟩⟩,⟨⟨Z386,Z1455,Z2789,Z386⟩,⟨(R u73 Z650 73),(R u98 Z1840 98),(R u63 Z3137 63),(R u73 Z650 73)⟩,⟨Z950,Z2093,Z3918,Z950⟩,⟨Z1212,Z2329,Z4108,Z1212⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u32 Z1502 32),(R u128 Z2900 128),(R u73 (R u65 Z452 65) 73)⟩,⟨Z721,(R u34 Z1910 34),(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),Z721⟩,⟨(R u82 Z1011 82),(R u98 Z2160 98),Z3951,(R u82 Z1011 82)⟩,⟨(R u73 Z1271 73),(R u63 Z2398 63),Z4131,(R u73 Z1271 73)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z1366 u155 155),Z2624,(R u1 Z205 1)⟩,⟨(R u73 Z550 73),(R u98 Z1735 98),(R (R Z3016 u114 114) u126 126),(R u73 Z550 73)⟩,⟨(R u32 Z785 32),(R Z1984 u167 167),Z3641,(R u32 Z785 32)⟩,⟨(R u82 Z1120 82),(R u48 Z2230 48),Z4023,(R u82 Z1120 82)⟩⟩,⟨⟨Z315,Z1424,(R Z2699 u114 114),Z315⟩,⟨Z616,Z1799,(R (R Z3096 u64 64) u188 188),Z616⟩,⟨(R (R Z826 u96 96) u112 112),Z2041,Z3897,(R (R Z826 u96 96) u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2283,(R (R Z4049 u62 62) u126 126),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z402,(R Z1471 u157 157),(R u63 Z2811 63),Z402⟩,⟨(R u73 Z657 73),Z1867,(R u63 Z3237 63),(R u73 Z657 73)⟩,⟨(R (R Z966 u67 67) u81 81),(R u73 Z2100 73),Z3928,(R (R Z966 u67 67) u81 81)⟩,⟨Z1224,Z2362,(R (R Z4113 u62 62) u126 126),Z1224⟩⟩,⟨⟨(R u73 Z491 73),Z1534,Z2912,(R u73 Z491 73)⟩,⟨(R Z748 u143 143),(R u98 Z1937 98),Z3327,(R Z748 u143 143)⟩,⟨Z1038,Z2180,Z3959,Z1038⟩,⟨(R u73 Z1280 73),(R (R (R u48 Z2458 48) u64 64) u176 176),Z4155,(R u73 Z1280 73)⟩⟩⟩,⟨⟨⟨Z287,(R (R Z1389 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z287⟩,⟨(R Z588 u140 140),Z1746,(R u63 Z3024 63),(R Z588 u140 140)⟩,⟨(R u48 Z790 48),(R (R Z2005 u111 111) u119 119),Z3670,(R u48 Z790 48)⟩,⟨Z1136,(R u48 Z2242 48),Z4030,Z1136⟩⟩,⟨⟨Z335,Z1436,Z2745,Z335⟩,⟨Z622,(R u98 Z1826 98),Z3113,Z622⟩,⟨(R u82 Z906 82),Z2053,Z3906,(R u82 Z906 82)⟩,⟨(R u32 Z1187 32),(R Z2299 u173 173),Z4059,(R u32 Z1187 32)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1490,(R u63 Z2820 63),(R u73 (R u65 Z434 65) 73)⟩,⟨Z707,Z1881,(R u63 Z3241 63),Z707⟩,⟨(R u18 Z972 18),(R u73 Z2109 73),Z3935,(R u18 Z972 18)⟩,⟨Z1248,(R (R Z2379 u112 112) u126 126),Z4120,Z1248⟩⟩,⟨⟨Z518,(R u63 (R u32 Z1560 32) 63),(R Z2938 u185 185),Z518⟩,⟨Z755,(R u98 Z1948 98),Z3491,Z755⟩,⟨Z1058,(R Z2196 u171 171),Z3965,Z1058⟩,⟨(R u82 Z1319 82),Z2499,Z4160,(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
