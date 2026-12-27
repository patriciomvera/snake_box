import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2563651 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123159932829786) (lf 155655) (lf 155655)) (lf 3288670247) (lf 129207314784459) (lf 130307900334251)) (node (lf 5301985295) (lf 26391433494542) (lf 114912858316945) (lf 68727597867061)) (node (lf 3691192343) (lf 12148170901) (lf 66526963769429) (lf 3178785)) (node (lf 121506572230805) (lf 103916399665309) (lf 53332555800609) (lf 113259361976336))) (node (node (node (lf 13355786375) (lf 136354877866086) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123400) (lf 7315529805) (lf 68726792233005)) (node (lf 44532435656719) (lf 62125695688721) (lf 7718215763) (lf 66528306077753)) (node (lf 1253401) (lf 100617327796375) (lf 50583642456138) (lf 3162419)) (node (lf 2147696654) (lf 1745101) (lf 133606435250403) (lf 102265050841116))) (node (node (lf 5033287691) (lf 129204227498123) (lf 43435743043599) (lf 62129655578704)) (node (lf 7674566190327676371080) (lf 32439284441139) (lf 6241820755) (lf 68727262249052)) (node (lf 7969822190145161560200) (lf 136901614297269) (lf 68725987057755) (lf 3244363)) (node (lf 123705863905425) (lf 1646665) (lf 127558852821158) (lf 123157516910646))) (node (node (lf 86321394720907) (lf 11879686315) (lf 62127843434573) (lf 63779392602162)) (node (lf 10403111059) (lf 102816619585683) (lf 5973368903) (lf 1974497)) (node (lf 120407060603019) (lf 32438948806682) (lf 139103322218715) (lf 3309929)) (node (lf 10847144907794660253702) (lf 15638012041) (lf 132506789404841) (lf 1785946)))) (node (node (node (node (lf 1204363) (lf 133055537627226) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 120410416439435) (lf 129758144512170)) (node (lf 96216999387271) (lf 97318524477583) (lf 132506252353743) (lf 139104933028083)) (node (lf 188435) (lf 16443187381) (lf 66526426767385) (lf 3227941)) (node (lf 121508719730837) (lf 139100906021021) (lf 53332488683552) (lf 131951059927056))) (node (node (node (lf 11208417415) (lf 138554169589866) (lf 11208417415) (lf 11208417415)) (lf 58827831877675) (lf 15906480331) (lf 132507057873101)) (node (lf 79724190736521) (lf 97318524526737) (lf 63228026183699) (lf 66528238960696)) (node (lf 101715631349911) (lf 828762948696850582) (lf 121510733439179) (lf 3211577)) (node (lf 2214830105) (lf 56630151028807) (lf 1892455) (lf 123155772080156))) (node (node (lf 9597722763) (lf 129205167022219) (lf 43435675926542) (lf 16175177905)) (node (lf 7674638256168252833928) (lf 63225878470707) (lf 7852499029) (lf 16980549869)) (node (lf 3959660571) (lf 136901614280857) (lf 68725718605853) (lf 3162451)) (node (lf 1417385) (lf 5973352521) (lf 1908841) (lf 136351656640566))) (node (node (lf 95118293082253) (lf 11879686285) (lf 53331750412305) (lf 134706483585203)) (node (lf 14161240211) (lf 837769598330101906) (lf 5906251846) (lf 3195139)) (node (lf 837755303000948874) (lf 102816351084699) (lf 139103053766861) (lf 3285391)) (node (lf 127005338443943) (lf 58829174317131) (lf 136904835670185) (lf 1966192)))) (node (node (node (node (lf 2617368583) (lf 128657893703776) (lf 2617368583) (lf 2617368583)) (lf 11342766217) (lf 1053955576194228362) (lf 1941613)) (node (lf 113811198697607) (lf 96768768688270) (lf 132505178579089) (lf 139104664576181)) (node (lf 450583) (lf 1499191) (lf 136904298930329) (lf 3162407)) (node (lf 8117414157133615939732) (lf 1135011022429913244) (lf 15101305041) (lf 1245208))) (node (node (node (lf 84122371432583) (lf 136355683172466) (lf 84122371432583) (lf 84122371432583)) (lf 58827831861259) (lf 15906611405) (lf 130307900154029)) (node (lf 97316511015049) (lf 132503030849681) (lf 133604958691475) (lf 16712114361)) (node (lf 119307280490633) (lf 66524279136309) (lf 990912328639266970) (lf 3195205)) (node (lf 6509830169) (lf 12027736546106405347334) (lf 57181517660230) (lf 136349911810076))) (node (node (lf 10403045515) (lf 1053944578930204810) (lf 113813078204559) (lf 16174948529)) (node (lf 5570224147) (lf 11289920813158069854226) (lf 14295916693) (lf 139104664395965)) (node (lf 6107127827) (lf 1531963) (lf 53332555702301) (lf 3342685)) (node (lf 1368103) (lf 14564270279) (lf 66527500755017) (lf 119859250413626))) (node (node (lf 1171471) (lf 15906218125) (lf 62127843418129) (lf 134156727763122)) (node (lf 117110136283283) (lf 3825639475) (lf 1777753) (lf 3293443)) (node (lf 981886983751221386) (lf 846779546229620890) (lf 123709890863261) (lf 3252619)) (node (lf 100617059360903) (lf 58829174300683) (lf 1117024664621220008) (lf 119860592590926)))) (node (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (lf 15637815465) (lf 5436448843) (lf 68726792478797)) (node (lf 927837190414786694) (lf 26941189365777) (lf 8855378520966094717072) (lf 1135041812513849524)) (node (lf 83573018345606) (lf 30239925518358) (lf 51133398278219) (lf 3309867)) (node (lf 2214813711) (lf 696397) (lf 63229100089443) (lf 131951596797976))) (node (node (lf 900812294115631238) (lf 96218878664843) (lf 1695823) (lf 1135037413930401964)) (node (lf 114910844559501) (lf 1080961229026328720) (lf 133055135768722) (lf 2072701)) (node (lf 7969714099905612644488) (lf 66524279021593) (lf 120410617757850) (lf 3342661)) (node (lf 10625756950164750401552) (lf 126457663258823) (lf 128108608643271) (lf 102266795671606))) (node (node (lf 13624369291) (lf 7315234859) (lf 114363102445710) (lf 64329148424243)) (node (lf 10134659219) (lf 133602945179827) (lf 16443482325) (lf 2072817)) (node (lf 85232590957988797898440714) (lf 32439015923739) (lf 105181121517887267174711324) (lf 3309923)) (node (lf 30239724199943) (lf 15638077641) (lf 13282160193960348811304) (lf 131953878499386))) (node (node (lf 5301723147) (lf 26941189316623) (lf 101553901350691461298487368) (lf 66528306159701)) (node (lf 954862087519248530) (lf 7852204085) (lf 8120967257) (lf 3162383)) (node (lf 51129237069837) (lf 68723570860077) (lf 9298167940976811344076) (lf 85771570872336)) (node (lf 819750800968704134) (lf 12175328519691929477130) (lf 59380809351242) (lf 131955220676686))))) (node (node (node (node (node (lf 141838208024582) (lf 126458467762266) (lf 141838208024582) (lf 141838208024582)) (lf 3825541159) (lf 120410282221707) (lf 130307900137643)) (node (lf 81605370723237347941498886) (lf 25841342136334) (lf 123709085573321) (lf 13724918087124272185396)) (node (lf 204823) (lf 16443154611) (lf 66526426865689) (lf 3277089)) (node (lf 103914386186381) (lf 139100906021045) (lf 53332555735073) (lf 119856431841296))) (node (node (node (lf 10134610055) (lf 138553901154406) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 7315628109) (lf 13429734148749316948012)) (node (lf 44533509398543) (lf 62125695672337) (lf 7718264915) (lf 66528305946681)) (node (lf 48932092846103) (lf 828762948696850582) (lf 50583642456090) (lf 3277107)) (node (lf 2147663886) (lf 14228750536) (lf 15705358563) (lf 1277980))) (node (node (lf 2885902347) (lf 102816082649227) (lf 43985767317574) (lf 62129655578672)) (node (lf 7674638247921714299016) (lf 63225610018867) (lf 7852433491) (lf 68727262249020)) (node (lf 1269787) (lf 101717107875993) (lf 53332555816989) (lf 3342667)) (node (lf 123156108116120) (lf 5436416071) (lf 1044962122311188646) (lf 126456051843126))) (node (node (lf 95117487743115) (lf 12684992683) (lf 53331750412361) (lf 63228495937586)) (node (lf 12013723795) (lf 133603213631667) (lf 5973368855) (lf 138555110064352)) (node (lf 120409073885339) (lf 103916399648939) (lf 123709890977949) (lf 3342697)) (node (lf 10847144912192706764806) (lf 8560262142083443769480) (lf 136904835915977) (lf 1835104)))) (node (node (node (node (lf 9799024774) (lf 136354072559706) (lf 9799024774) (lf 9799024774)) (lf 7046897705) (lf 129206509461643) (lf 1062978719843958954)) (node (lf 113809185431687) (lf 96218744414351) (lf 123709085573265) (lf 136905641320661)) (node (lf 3691175955) (lf 12685058197) (lf 123709622493337) (lf 3260709)) (node (lf 121508719730829) (lf 139100905971869) (lf 53332488618016) (lf 138548129792016))) (node (node (node (lf 13355901063) (lf 133057014022256) (lf 13355901063) (lf 13355901063)) (lf 32438747488267) (lf 13758980237) (lf 132507057873069)) (node (lf 97316511015053) (lf 132503030849709) (lf 12470512453668838203410) (lf 66528238829624)) (node (lf 101715094462601) (lf 101167352037526) (lf 121510733373595) (lf 3277113)) (node (lf 2214830097) (lf 6912811079) (lf 57731273482311) (lf 126454307012636))) (node (node (lf 10403029131) (lf 837765199746654346) (lf 114912858300615) (lf 16175145169)) (node (lf 1204243) (lf 63225610002451) (lf 14564368595) (lf 16980549821)) (node (lf 6107144219) (lf 136901614182553) (lf 68725987057749) (lf 3342675)) (node (lf 1482921) (lf 7047094345) (lf 66528037642343) (lf 138550679928886))) (node (node (lf 112710479126669) (lf 15906250925) (lf 62127843434513) (lf 133605898215603)) (node (lf 14161436819) (lf 1089971177462849682) (lf 5906251798) (lf 3227907)) (node (lf 981870491076804746) (lf 103366643826858) (lf 121510733389981) (lf 3277173)) (node (lf 100616656707719) (lf 58829979623499) (lf 1117024664621465768) (lf 1982578)))) (node (node (node (node (lf 4764852231) (lf 131956428636256) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 1053962173263995018) (lf 68727060930667)) (node (lf 783705509597364358) (lf 96768768655502) (lf 123709085524113) (lf 1135043461982863572)) (node (lf 3691175943) (lf 30790016974886) (lf 136903761928345) (lf 3211559)) (node (lf 8117414157133615939724) (lf 1135011022429847708) (lf 15101206689) (lf 113259898847256))) (node (node (node (lf 92919001325703) (lf 138554706460786) (lf 92919001325703) (lf 92919001325703)) (lf 10994520702001000833034) (lf 14832738445) (lf 1135039063399416012)) (node (lf 114908697059465) (lf 132503030833297) (lf 133605361344659) (lf 16712016089)) (node (lf 119309428007061) (lf 66524279136297) (lf 120960977617050) (lf 3227973)) (node (lf 6509830161) (lf 127007486189767) (lf 57181517660198) (lf 138548935098396))) (node (node (lf 11476787339) (lf 1417261) (lf 114363102478534) (lf 1085497268139327664)) (node (lf 3422773267) (lf 11289920815357093109778) (lf 14832836821) (lf 139104127525053)) (node (lf 3959644171) (lf 33539064487979) (lf 68725987057693) (lf 3318163)) (node (lf 30239724216359) (lf 15638012103) (lf 66527500754985) (lf 123157785346106))) (node (node (lf 3154255887) (lf 8707709976289488486540) (lf 62128917192777) (lf 133605831098546)) (node (lf 99516339658901) (lf 4094074931) (lf 6510288981) (lf 3326211)) (node (lf 1286173) (lf 102816283967642) (lf 139103322218653) (lf 3187075)) (node (lf 127005875364007) (lf 58829979607051) (lf 1925227) (lf 123159127523406)))) (node (node (node (node (lf 9597689991) (lf 128658296356966) (lf 9597689991) (lf 9597689991)) (lf 12416524425) (lf 6241755211) (lf 68726792478765)) (node (lf 927837190347636870) (lf 62125695688749) (lf 8855446076609772716176) (lf 1135043461982617780)) (node (lf 100065759912082) (lf 101717107957927) (lf 51133398278171) (lf 3326251)) (node (lf 2214780943) (lf 178126521466952) (lf 194620672491619) (lf 136349643374616))) (node (node (lf 900812294652502150) (lf 129204361732267) (lf 44535523139655) (lf 1135039063399170220)) (node (lf 114910844559497) (lf 1080961229026295952) (lf 133055538421906) (lf 68727329366109)) (node (lf 7969822190145161576596) (lf 11511025036863824265240) (lf 1810525) (lf 3162439)) (node (lf 88521223381137) (lf 113263121064070) (lf 128108608413863) (lf 1490998))) (node (node (lf 13624500363) (lf 4094042157) (lf 113813011087502) (lf 63228563054643)) (node (lf 10403094675) (lf 102816485367955) (lf 14832803989) (lf 2072801)) (node (lf 102814874558611) (lf 32989308665898) (lf 105181121531399715324264476) (lf 3342691)) (node (lf 56628540203047) (lf 14027399305) (lf 13282196222757367775272) (lf 136351925076026))) (node (node (lf 43433863536651) (lf 25841409253391) (lf 101553310987325458780586000) (lf 68727329415253)) (node (lf 1237015) (lf 7852236853) (lf 6510288921) (lf 3244303)) (node (lf 51131384569883) (lf 68723570860061) (lf 9298154428528259072156) (lf 100065222246416)) (node (lf 1035923583082487942) (lf 120410416455883) (lf 59380809351210) (lf 133054732320846))))) (node (node (node (node (node (lf 1138823) (lf 128657491050586) (lf 1138823) (lf 1138823)) (lf 7046766631) (lf 129206375243915) (lf 129207851638955)) (node (lf 96216999387275) (lf 97318524510375) (lf 132505178595529) (lf 13724936101522781667380)) (node (lf 3691192343) (lf 12685090997) (lf 66526963769417) (lf 3178789)) (node (lf 121506572230797) (lf 103916399599773) (lf 53332287299617) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 131957099724906) (lf 11208351879) (lf 11208351879)) (lf 32438747504683) (lf 14027432139) (lf 13429788191944845393964)) (node (lf 44533509529617) (lf 11215841098488869093392) (lf 6107586579) (lf 66527500640313)) (node (lf 119307280507029) (lf 101167352135846) (lf 50583642390554) (lf 3309875)) (node (lf 1745010702) (lf 1630279) (lf 16242229475) (lf 113260167282716))) (node (node (lf 5033385995) (lf 129205167055019) (lf 43985767317518) (lf 62129655382064)) (node (lf 7674638256168252850316) (lf 63225878454323) (lf 6241853525) (lf 68727262117948)) (node (lf 1946378259) (lf 136901614297257) (lf 68725718605909) (lf 3211601)) (node (lf 123156108116112) (lf 5973286983) (lf 127558852591782) (lf 128655075131446))) (node (node (lf 112709673787531) (lf 15906218155) (lf 62127843434569) (lf 134706483716307)) (node (lf 14161207443) (lf 133602945163411) (lf 5973270551) (lf 3162371)) (node (lf 120409073868947) (lf 103916399648923) (lf 139103053766869) (lf 3244397)) (node (lf 100617059377319) (lf 1663051) (lf 136904835915945) (lf 1884262)))) (node (node (node (node (lf 1105927) (lf 138553095848026) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 129207314768011) (lf 129758144315562)) (node (lf 113811198713999) (lf 792729753094504590) (lf 132505178595473) (lf 136905641320629)) (node (lf 3691175943) (lf 16443220149) (lf 136903762026649) (lf 3309861)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 53332220182560) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 136355548954736) (lf 13356032135) (lf 13356032135)) (lf 58827831894059) (lf 14832771277) (lf 139104127639757)) (node (lf 114908697059469) (lf 97318524493969) (lf 133605361361107) (lf 66527433523256)) (node (lf 119307280507017) (lf 100617260679318) (lf 120410684874907) (lf 3350935)) (node (lf 6509830173) (lf 6912860231) (lf 57731273252903) (lf 128653330300956))) (node (node (lf 11476770955) (lf 1053944579064430763) (lf 114912858300559) (lf 16175145137)) (node (lf 1812127763) (lf 63225878437907) (lf 14832804051) (lf 16980484285)) (node (lf 50031738724379) (lf 1116994424628740264) (lf 53332555767837) (lf 3244381)) (node (lf 1482925) (lf 7047159881) (lf 62129454243913) (lf 1523770))) (node (node (lf 918828891648401546) (lf 12684992653) (lf 62128917192781) (lf 134156727894226)) (node (lf 7748434236364146507923) (lf 1089973376486105234) (lf 5906153494) (lf 3260675)) (node (lf 981886983818403986) (lf 103366643826842) (lf 139103053766813) (lf 3309941)) (node (lf 127005875314855) (lf 58829979639883) (lf 1080992019110232232) (lf 2031736)))) (node (node (node (node (lf 2617434119) (lf 133055940280416) (lf 2617434119) (lf 2617434119)) (lf 12416589993) (lf 1053962173398212746) (lf 62129722712141)) (node (lf 927820697673220230) (lf 96218677297294) (lf 132505178546321) (lf 1135043461982863540)) (node (lf 100615582834835) (lf 30790016974870) (lf 1117015867454554312) (lf 3309863)) (node (lf 8117414157133615890572) (lf 1135011022027194524) (lf 1013430876934635680) (lf 119856968712216))) (node (node (node (lf 92919001391241) (lf 138555109113976) (lf 92919001391241) (lf 92919001391241)) (lf 10994736881380184383498) (lf 15906480269) (lf 1135039063399415980)) (node (lf 97317584773263) (lf 132503030800529) (lf 133055538430163) (lf 16712016057)) (node (lf 119309428007049) (lf 66524279136281) (lf 120960977551514) (lf 3260741)) (node (lf 53328528777233) (lf 113812943986823) (lf 57181517430822) (lf 100067235512366))) (node (node (lf 13624270987) (lf 3288703019) (lf 936862535504150670) (lf 1990771)) (node (lf 5570256915) (lf 102816619602099) (lf 16443449557) (lf 1139544861982818492)) (node (lf 6107127819) (lf 33539064487963) (lf 68725718556701) (lf 3162467)) (node (lf 56628003282983) (lf 13490512009) (lf 66528037642313) (lf 126456320278586))) (node (node (lf 5301739535) (lf 1433647) (lf 62127843385361) (lf 2007157)) (node (lf 117108525703317) (lf 7852171315) (lf 8120901717) (lf 3350935)) (node (lf 33537319477275) (lf 1548349) (lf 139103053717661) (lf 3219847)) (node (lf 127005338427527) (lf 12175256455500821782538) (lf 59930565173323) (lf 126457662455886)))) (node (node (node (node (lf 10134560903) (lf 131956831289446) (lf 10134560903) (lf 10134560903)) (lf 15637881001) (lf 7315497035) (lf 68727060930637)) (node (lf 1187857) (lf 26941189333009) (lf 1728595) (lf 2039929)) (node (lf 100065759912070) (lf 101717107957911) (lf 51133398212635) (lf 3211569)) (node (lf 1812127759) (lf 1679561) (lf 194621209362531) (lf 138548666662936))) (node (node (lf 1138699) (lf 102815948431499) (lf 44535523139599) (lf 1974385)) (node (lf 114910844690577) (lf 1080961228892078224) (lf 1744981) (lf 68727329366077)) (node (lf 7969822186296669536392) (lf 11511308765289616048152) (lf 53332555817045) (lf 3342663)) (node (lf 123705863938201) (lf 126457260597382) (lf 127008828350631) (lf 113261912113206))) (node (node (lf 7453250302387237781643) (lf 7315267629) (lf 1712209) (lf 63779392733266)) (node (lf 12013707411) (lf 133603213615283) (lf 16443416725) (lf 2040049)) (node (lf 120407060603027) (lf 32989308665882) (lf 123709890978005) (lf 3178857)) (node (lf 56628003266567) (lf 15638143177) (lf 136905372803303) (lf 138550948364346))) (node (node (lf 3154239495) (lf 26391433527334) (lf 123709085573325) (lf 68727329415221)) (node (lf 1677910035) (lf 12416622771) (lf 8120901705) (lf 3244315)) (node (lf 103914654638235) (lf 68723570810909) (lf 9298167940976408625308) (lf 102264245534736)) (node (lf 1035927981128999046) (lf 129206509478091) (lf 59380809154602) (lf 136353267253326))))) (node (node (node (node (node (lf 1204359) (lf 131956025983066) (lf 1204359) (lf 1204359)) (lf 3825606697) (lf 129207314800843) (lf 129758144512202)) (node (lf 113809185431691) (lf 97318524510351) (lf 114912858284177) (lf 13724936103172250435636)) (node (lf 3691175955) (lf 12416622741) (lf 66526963769369) (lf 3195173)) (node (lf 121508719763613) (lf 139100906021037) (lf 53332488683600) (lf 128652524994576))) (node (node (node (lf 13355835527) (lf 136355146301546) (lf 13355835527) (lf 13355835527)) (lf 58827026571307) (lf 14832738507) (lf 139104396091627)) (node (lf 2951695242168969052172) (lf 11216124826914660876304) (lf 7718199315) (lf 66528238960728)) (node (lf 88520954929289) (lf 101167352135830) (lf 50033282596890) (lf 3326259)) (node (lf 1318945) (lf 5302198343) (lf 16242262243) (lf 119857237147676))) (node (node (lf 5033517067) (lf 129204361715851) (lf 43985767284750) (lf 62129386946608)) (node (lf 7674638256168252850312) (lf 32439284424723) (lf 7852466261) (lf 68726725247036)) (node (lf 1946378251) (lf 136901614297241) (lf 68725718605901) (lf 3244369)) (node (lf 160532187676712) (lf 7047028807) (lf 127008761233574) (lf 131953610063926))) (node (node (lf 112710479093899) (lf 12685025453) (lf 62128917192783) (lf 134706483716275)) (node (lf 12013756563) (lf 133603213598867) (lf 5570617367) (lf 3187075)) (node (lf 120409073868939) (lf 103916399583387) (lf 121510733455517) (lf 3309933)) (node (lf 96218610196615) (lf 50033081294923) (lf 132506789159081) (lf 1917034)))) (node (node (node (node (lf 1543626759) (lf 126458870415456) (lf 1543626759) (lf 1543626759)) (lf 12416524455) (lf 981897982156300426) (lf 129207784521898)) (node (lf 113811198697611) (lf 96768768688294) (lf 123709085556881) (lf 139104664576213)) (node (lf 188423) (lf 9002857885867424759956) (lf 123709622395033) (lf 3326245)) (node (lf 8117288054694580748428) (lf 1135011022429913260) (lf 15101305049) (lf 100065759117336))) (node (node (node (lf 7305658333200028598407) (lf 138554572243056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827026554891) (lf 15906513101) (lf 139104127639725)) (node (lf 88520417992841) (lf 132503030849705) (lf 120410819158163) (lf 16712114393)) (node (lf 101715094446217) (lf 1515577) (lf 120960977617098) (lf 3178821)) (node (lf 2214797329) (lf 5302181895) (lf 56631493189671) (lf 131951865233436))) (node (node (lf 13624254603) (lf 1053937981860438154) (lf 114912858267791) (lf 132506789224625)) (node (lf 3422740499) (lf 11289668611578937106450) (lf 16443416787) (lf 16980353213)) (node (lf 3959644179) (lf 1116994424494424216) (lf 68725987057741) (lf 3277149)) (node (lf 12081004712) (lf 14027399367) (lf 62129454243881) (lf 113262180548666))) (node (node (lf 918828892453707914) (lf 15906349229) (lf 53331750395921) (lf 134156727894194)) (node (lf 86321931657363) (lf 1482805) (lf 5503500310) (lf 3285391)) (node (lf 981886983818403978) (lf 103366643761306) (lf 123709890928797) (lf 3342709)) (node (lf 127004935774343) (lf 50033081278475) (lf 1117020816129196200) (lf 2064508)))) (node (node (node (node (lf 4764917767) (lf 136354475212896) (lf 4764917767) (lf 4764917767)) (lf 11879653513) (lf 1679437) (lf 62129722712109)) (node (lf 927837190414786698) (lf 1450033) (lf 8855446076609906966728) (lf 1117027414004367540)) (node (lf 100615582834823) (lf 30790016876566) (lf 1794139) (lf 3326247)) (node (lf 2214813719) (lf 630857) (lf 1859683) (lf 123155503644696))) (node (node (lf 110511187435657) (lf 102816082665643) (lf 8707854109071898132620) (lf 1080994218401956012)) (node (lf 114908697043081) (lf 1080961229026328744) (lf 119860996235410) (lf 1121530463204868280)) (node (lf 6789122479188201341064) (lf 66524279119897) (lf 990912328639266970) (lf 3293509)) (node (lf 53328528744465) (lf 127007486173319) (lf 56631426072614) (lf 1425454))) (node (node (lf 11476885643) (lf 4094009387) (lf 114363102478478) (lf 64329148555347)) (node (lf 5570453523) (lf 100617462112403) (lf 14564368533) (lf 2072825)) (node (lf 6107389979) (lf 33539064422427) (lf 105180088500219139439820828) (lf 3260771)) (node (lf 56628540153895) (lf 14564335817) (lf 66528037642281) (lf 128655343566906))) (node (node (lf 3154239499) (lf 26941189349391) (lf 62128917192721) (lf 68727597867123)) (node (lf 117110136316053) (lf 4094107701) (lf 6510288969) (lf 3326221)) (node (lf 51129505521691) (lf 68723570860085) (lf 139103053652125) (lf 83572547584016)) (node (lf 127005875298439) (lf 12175328513094859710474) (lf 59930564976683) (lf 128656685744206)))) (node (node (node (node (lf 11208302727) (lf 133056342933606) (lf 11208302727) (lf 11208302727)) (lf 15637749897) (lf 6241787981) (lf 68727060930605)) (node (lf 26940249612303) (lf 62125695688745) (lf 6107603027) (lf 66528306077785)) (node (lf 100065692762246) (lf 101717107859607) (lf 50033349713947) (lf 3244337)) (node (lf 2147696662) (lf 1745097) (lf 194621209395299) (lf 100066027552796))) (node (node (lf 1812062219) (lf 129205167038635) (lf 44535523106831) (lf 62129722695729)) (node (lf 6493974569610265067656) (lf 1466419) (lf 5973385299) (lf 68727329235005)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 53332555817037) (lf 3162443)) (node (lf 123705863938193) (lf 126457663250566) (lf 127558852821190) (lf 119858981978166))) (node (node (lf 9887797121271134789642) (lf 7315365933) (lf 53331750412365) (lf 63779392733234)) (node (lf 14161191059) (lf 133602810945683) (lf 9003002018649834406036) (lf 2040033)) (node (lf 102814874558603) (lf 32989308600346) (lf 123709890977997) (lf 3211625)) (node (lf 56628540137479) (lf 14564270217) (lf 132506789404873) (lf 1687630))) (node (node (lf 5301723143) (lf 26391433527310) (lf 132505178595533) (lf 68727597867093)) (node (lf 1677910023) (lf 12685058227) (lf 8120901657) (lf 3326235)) (node (lf 103914386186389) (lf 68723570745373) (lf 1843297) (lf 1179664)) (node (lf 1384489) (lf 113813212455051) (lf 58830449360938) (lf 138552290541646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20de3bf82a10f6d 0xe8a41cc4670885 0xf3c22b483b87ae 0x20dc323483d88b6) (w 0x2106039827e907f 0xdb2421c157033d 0x120422b484581c2 0x1f4a424c08d108f)) (q (w 0x16842df484b82ae 0x213e2e586a6909b 0x71c39b87530e19 0x83c19348518736) (w 0x2156203852e90a7 0x17c242bc32f064d 0x109441d48598426 0x172c323485b88b2))) (q (q (w 0x120424383a290bb 0x454172832690bf 0x218e2de832c90c3 0xef2432c2e50ce6) (w 0x682433c45b107a 0x1dc43b2486982ae 0x18961cd86250e66 0x9f2435c2450529)) (q (w 0xb8c1b5486d83b6 0x21c633a884e90df 0x1162439c3a508b5 0x7441964875890e) (w 0x213c3f248778b6e 0x13e436c87e90cea 0x1b6c3f186d70fda 0x16fc2e486a690f3)))) (q (q (q (w 0x19d427c88790766 0x1b5c3f686db0fc6 0x1b2430383fd0746 0x21c243cc68f0fce) (w 0x21e42d087e509f2 0x1f8c3f387e90fda 0x21c636d86d90dae 0x14d242dc85b08b5)) (q (w 0x21e6204845b00a2 0x7b42e2821d0649 0x20fe2e5883e90f7 0x163243ec22d04fd) (w 0x1f4c3ed887f89f2 0x220e0fa85c49103 0x1162442c2e70015 0x1dcc39048878916))) (q (q (w 0x71c16887050e43 0x222e184869a9113 0x223634083770d85 0x223e14f85d70c85) (w 0x1fba448c1bd0fc5 0x224e3f087e30ac2 0x170244ac7710e65 0x1f942ee889783e6)) (q (w 0x1fb43f487b70f76 0x1fbc1c487cc8bbb 0x226e1c4836c9133 0xc6244ec343026d) (w 0x584005489f86b2 0x2a451c15d1143 0xe8a452c15b02be 0x14d2453c55f0906))))) (q (q (q (q (w 0x5b2454c56907f6 0xe8a0b6c16f0012 0x22ae3ef816f88fa 0xa42456c2bf06b9) (w 0x7cc19648af8472 0x15a62b483a29163 0x22ce3e084f90f91 0x71c39487750e0d)) (q (w 0x22de1a38326916b 0x1c2c16986ef0e45 0x1c2e397839a8ddf 0x1bd60e386f50e1d) (w 0xdaa387c4090a69 0xa3a45cc36d00ae 0x91430648bb848a 0x22fe2d08608917b))) (q (q (w 0x1712460c5a10ce5 0x3e2461c1e90bc2 0x62618584db0312 0x116422980550125) (w 0x231e0f985c4918b 0x200a464c1f30529 0x1fa2465c81f0946 0x1b7c37087ed0b96)) (q (w 0x1f8425187ea919b 0x16d62e585b4919f 0x36c26d818101f1 0x234e2cc881091a3) (w 0x200246ac30101f1 0x182a46bc7a90296 0x182e1fe823b0c62 0x18c608a82e1064d)))) (q (q (q (w 0x1ea440c85491001 0x98c137860c91b3 0x2376217863a91b7 0x237e1cf83a10935) (w 0x14e2470c3b708b1 0x109420948e3893a 0x2fa472c45908b6 0xd32473c04d00a6)) (q (w 0x1042474c1c9039a 0x23ae2998539084e 0xdb2476c45d08b1 0x1b92477c2fd060a) (w 0xc38288f18ee6 0x89c11788f3838e 0x23de2e486a891eb 0x16da47cc22d0505))) (q (q (w 0x5fc09b48fb83a2 0x23fe26b80f891fb 0xa480c3df0071 0x1162372c6e70dca) (w 0x19dc33046e78056 0x241613082509207 0xe8a483c4cd0af9 0x19dc3624909890a)) (q (w 0x24360ed85b69217 0x243e02b80590c1d 0x244611186110c11 0x183a489c40708b5) (w 0x1ab248ac05300aa 0xa8432349178b96 0x189c304491988ee 0x246e36986068c4f)))))) (q (q (q (q (q (w 0x14bc2b2c5650ad1 0x24760b285328ad3 0x247e13182670521 0x14ba490c20d0521) (w 0x133c25c4923895a 0x12162428458924b 0x1d22493c5990bfd 0x24a639787498ee6)) (q (w 0x229a39fc7730e7d 0x101c29c48a78aba 0x24b630986c69257 0x16fa497c3350fd9) (w 0x184c32249318766 0x214e42981fa9267 0x22ae3ef84831155 0xe8a49ac05108ad))) (q (q (w 0x157c29749378abe 0x24ee1bd87a29273 0x14ca49ec4d30745 0x73415e493f884e) (w 0xcd419587ba9283 0x7241a74943865e 0x251e11687cc928b 0x24da4a4c4cd0745)) (q (w 0x72415c49378aba 0x16643f342b98576 0x120c0b742bb8fca 0x252e10781fa82df) (w 0x1cba4a6c8530659 0x1cbe1cd800311e2 0x1b44478c30d0d35 0x2546171832c929f)))) (q (q (q (w 0xeea4a9c2e306e5 0x11dc2c6495587a2 0x256602c845a92af 0x14cc4adc4d90cd9) (w 0x101c229495d895a 0x1ed4039877a92bf 0x1bbe37781c68f6b 0x67a49fc93f0a71)) (q (w 0xb8c33949618206 0x25962de85a492c7 0x1aaa4b3c2d7064d 0x150429049698cee) (w 0xf9c1f7872e92d7 0xf641e785c492db 0x25c62d0866c92df 0x14cc29780590821))) (q (q (w 0xc0c334869692e7 0x25d621886388d2f 0x25de2ff83590cc5 0x14924bcc6130bf1) (w 0x22543a3497b82ae 0x1cba23dc47b0736 0xe8a3a3c4a5093e 0x149244ac50f0a16)) (q (w 0x8e40e7497d8296 0xc341b5497f8016 0x5240cf49818606 0x172c28386ac9307) (w 0x206436b8816930b 0x1ddc0d5878c930f 0x262e2a085249313 0xe52490c9210529))))) (q (q (q (q (w 0x94462498d8db6 0x16449a498f88b2 0x264610d8038926b 0xfdc379872d0e85) (w 0x18b430349938006 0x265e1fd8846932b 0x19024ccc2e30cdd 0x68a2e6c5cd08e6)) (q (w 0x119c320499b80ea 0x267e088819e933b 0x17024d0c24912a5 0x16324d1c1ed0bc2) (w 0x14ec2c449a588c6 0x26a610681fa934f 0xcaa4d5c5530b11 0x16224d6c1eb0686))) (q (q (w 0x1ce41cd49af8a82 0x26c636e849a8e73 0x26ce09d89910271 0x22124dac11109d9) (w 0x2412549b78492 0x102c00549b985d2 0x115c01384529377 0x26fe0e08594937b)) (q (w 0xef24e0c37b06b9 0x1a6a4e1c453137a 0xa40fd49c58dbe 0xd824e3c325064e) (w 0xbe434249c982ae 0x272e2e585b08d0b 0x85419549cd8b2e 0x27460728326939f)))) (q (q (q (w 0x17944e9c1ed0b81 0x1a3416c866e93ab 0x1cce399839a93af 0xeea4ecc1ef0015) (w 0x16fc4edc5c1005a 0x277e1db85c693bb 0x21662df88590b8d 0x11624f0c30d06d9)) (q (w 0xd1c19549e3804a 0x279e1fe89c293cb 0x24e24f4c3a302de 0x165c2d849398802) (w 0x1cde39b839a93d7 0x19b433983030d35 0x189612e862493db 0xe6a4f7c0750889))) (q (q (w 0x59c29c49299252 0x27ce088831493e3 0x103a26fc0f509bd 0x27d6304860700b6) (w 0x110a4fbc5410b15 0x38c00549f9875a 0x27f603a81a093f7 0x253a46ac0dd11a9)) (q (w 0x45c4d6494f89b2 0x1bc63788002935b 0xa379c6f30005 0x1bac00146e98dd2) (w 0xe37680028dd7 0x71a376c705038d 0x1c240e347058e0e 0x71e38681c68e0f))))))) (q (q (q (q (q (q (w 0xe6a384c7310735 0x1dcc3aa439b8e6a 0x1cc63b9873a8e1b 0x1c4237cc7730df1) (w 0x1dd437447118ee6 0x1c163ba87048dd3 0x1baa384c7750e11 0x1dc438346eb8ee2)) (q (w 0x1cce3b887328e0f 0xa39ac7690ead 0x1da41cd40038ed2 0x1bc63a986f08737) (w 0x1bda39bc7530e6d 0x1cb437f46f78e5a 0x1c5e39687168dff 0x1c9a38dc72d0e35))) (q (q (w 0x1cb437947278e5a 0x1a5e26786968de7 0x1cb627e84f50e6d 0x149c277819d0891) (w 0x1d4e1f689f88e77 0x7ea3aac14d1381 0x3ac3374757803e 0xf244284769896e)) (q (w 0x17442e988508ee3 0x1dd64a5832c8ee7 0x270600380e51299 0x93a4fcc2630729) (w 0x27fe1b9836d04c6 0x1c92500c00901d2 0x5241ae4a038de2 0x281e1fd89c2940b)))) (q (q (q (w 0x256a504c14b133d 0x133c339495b899a 0x15420944cf8cde 0x1bca505c45908a6) (w 0x283e0878a0d8212 0xe9c3974a118346 0x22e41274a13875e 0x2856379874a9173)) (q (w 0x111250bc49d0ce1 0x286e03a8a1988d6 0x1b0250ec49d0a65 0x17d6290865d0bea) (w 0x1b143aa86590a45 0x287e132863a8eab 0x288e3038a218c1e 0x25b2512c0250015))) (q (q (w 0x28a61d78a27874e 0x13aa515c7370ec1 0x1d9a516c4ff0206 0x1d9e12f86230e6e) (w 0x14b449a89bd0015 0x28c60d78960945f 0x28ce30f861d10a1 0xec251ac6130c81)) (q (w 0x14d239ec6f30e7a 0x101c5114a378286 0x15240a687549473 0x52c2a485228eab) (w 0x270607589c09477 0x161a51ec3ed0a41 0x82c2ec4a3f88ce 0x15d42bb83a29483))))) (q (q (q (q (w 0x290e2cb86628aef 0x175c32382070d51 0x291e30986c0948b 0x197a311c7650c45) (w 0x169c2df47658b2e 0x292e2d089ec9493 0x1ab2526c5a10c0d 0x19ba342c6a70d0a)) (q (w 0x106c22146918d22 0x3c3794a4f883e 0x294622384430082 0x13a427680d10955) (w 0x12ac528874a94a7 0x295627484ed01a2 0x1aaa52bc4290821 0x1d92520c6a71482))) (q (q (w 0x5740054765857e 0x1ccc3a6855894b3 0x1cce3ac859a8ab3 0x1d3631484010c0d) (w 0x111c221804107f1 0x297621580c094b7 0x190432384230c49 0x106c2fc46258b96)) (q (w 0x1bd43b14a5f8846 0x298e33b8a4694c3 0x183a532c0350441 0x299e206853500ae) (w 0x29a62e383d30b81 0x29ae1b98387049d 0xbaa536c16306d9 0x29be1b9836f05fe)))) (q (q (q (w 0x924538c15f06dd 0x29d607780ec94e7 0x29de29a80e90971 0xe842af84011272) (w 0x29ee087896c94f3 0x13a253ec3ad09d1 0x3ac5004a7f893a 0x1652540c4b91403)) (q (w 0x18743204a8387b2 0x14d2543c461150b 0x104429a4a8987ca 0x2a3617183249517) (w 0x4fc0a080d901f1 0x15ac2b383a2951f 0x183c2188a1e9523 0x1cfc3854a1f8c0e))) (q (q (w 0x28ac2ed4a9394b6 0x2a562a9858a9457 0x17042df802d03f1 0xcac17e82ec952f) (w 0x4242774a99865a 0x18a43034a9b894e 0x2a7e2f185be953b 0x2a862a584f30b0d)) (q (w 0x2a8e2df83d113b9 0x2a96289850d0745 0x20ee269842d1075 0xe8a53bca770a5d) (w 0x574299462d8c5a 0x26562008994954f 0xdac1b780e705d5 0x2aae08184ec9553)))))) (q (q (q (q (q (w 0xcb2556c5c90b7d 0xc3434c4aaf85c2 0x2ace01a813e9563 0x29f255ac3e50a4d) (w 0x8fc1b54ab78946 0x12cc3394ab985c6 0x2af621683a29577 0x28d255fc2e306d9)) (q (w 0x1a405f4ac188ce 0x1da63b4866c9587 0x29da3aac37b0ea9 0x2b1651c8a1f0742) (w 0x2152563c1970a45 0xfec53b4ac98996 0x2b361fe83a29597 0x16c2567c2650495))) (q (q (w 0x1c72568c3a50b32 0x21c005471d8e0a 0x1c2c39f83f695a7 0x1cfe1d08aca87ef) (w 0x2b560d081471421 0x14d2562c4071589 0x5c1d84ad79522 0x115a56cc4eb09d2)) (q (w 0x102c3078adb80a6 0x2b262698ac895bb 0x1b5256fc3b308a5 0xff454e4ae18d2e) (w 0x14d40748a2e953b 0x16ca517c40710aa 0x68a2e9c5d303ae 0xf9422b4ae38222)))) (q (q (q (w 0x1cdc3b6868295cb 0x2b9e213893c8d07 0x1a0a574c46d0d05 0x2682575c2fb098e) (w 0x102c22b4aed82ce 0x2bc6345866c95df 0x2bae3638aeb0d81 0x2bce25981650a71)) (q (w 0x114a423c3fd108d 0x11fc4844af587fa 0x24261ce89e688ff 0x279e1ce83a10a29) (w 0x145257bc1111085 0xbfc174451587ba 0x24c62ef893095f3 0x252257dc2e706e5))) (q (q (w 0x1c8c1674949884e 0x165c11185fe8e47 0x2bfe39b876c95fb 0x14ca580c3b708b5) (w 0x12cc5534b03895e 0x7dc1db85c4960b 0x16fc1ee8858960f 0x2a7e1d98a9e9613)) (q (w 0xe8a585c20d03f1 0xed422c4b0d885e 0x2c4625184ea961f 0xdb2589c4a309d1) (w 0x1c9c39c4b15910a 0x7442cb85b28e4f 0xf7410c85f0962f 0x1a0433f8a329633))))) (q (q (q (q (w 0x2c762d088589637 0x1b2434d81cd0c75 0xa4072800a8d93 0xa4c0fa85a2963f) (w 0x19241484b21848a 0x90c1b74b238c1a 0x1b5c36d88b2964b 0x2ca61228372964f)) (q (w 0x104a595c5a10c1d 0x1b1a596c45b0902 0x175c5194b2f86f6 0x23c22b45d58baa) (w 0x2cce1c081ce9663 0x54c3794b35870a 0xbe43624b37829e 0x5440aa86f09673))) (q (q (w 0x15c42b783a29677 0x21261fe8848967b 0x2cfe1b782ff06e5 0x2c2a5a0c16306dd) (w 0x19b2585c0250512 0xa4a5a1c4d50996 0x9141b74b458112 0x2d262d08b42968f)) (q (w 0x12da5a5c08f08b5 0x7f414a4b4d8996 0x1044c94b4f9242 0x2d4e016829496a3) (w 0x241614989050529 0x2d5629a80e90a5d 0x17025abc1030345 0x10a42074b5983d2)))) (q (q (q (w 0x1a125adc60f0c12 0xb9c1b64aff95fe 0x64c06d819496bb 0x2d8610981fc96bf) (w 0x288652685a11441 0x2d2455183dd0745 0x1a343374b638b42 0x7a41474b6585ba)) (q (w 0xdbc073836a96cf 0x644136806c96d3 0x52c0d04b6b831e 0x2dbe1d983a296db) (w 0x2dc607080510015 0x171a5b9c5650a65 0x134c2994b7583a2 0xf9422944d38746))) (q (q (w 0x2de64bc881896ef 0x99c5bdc2ff0729 0x14d42668abc96fb 0x2dfe1e78abd8a72) (w 0x19cc336830305d1 0x3dc19f813c9703 0x2e0e30d86c281ef 0x134a5c2c24314dd)) (q (w 0x7cc19544d3927e 0x171c10981f8970f 0x2b3c3034b898b7e 0xf5409c4acf8c1e) (w 0x116c5bf84569717 0x2e360e8896e96ff 0x2e3e0ee81d511e5 0x126a5c8c6110c19)))))))) (q (q (q (q (q (q (q (w 0xb241894b93885a 0x2ac63688ab0972b 0x171a5cbc26f0c75 0x171a5ccc025004e) (w 0x29ac1b64b9b8056 0x2e461118b9094d7 0x27c425c84cd0a69 0x2e7e22e8ae4973b)) (q (w 0x19c25d0c4cd0971 0xed42424ba381ca 0xb041bb835a890b 0x1c243a28478974b) (w 0x1d1633b880c88f3 0x78a1e9c3d30779 0xef25d3c6e90e26 0x1a244cc4ba987a2))) (q (q (w 0x1824214860e8d13 0x20403987809757 0x2ebe1d68446975b 0x68a5d8c46b0c8d) (w 0x26bc3f04bb38102 0x2ede08884ea976b 0x2ee63f181b30efd 0x2ee25ddc62b0c11)) (q (w 0x11125dec1a70192 0x119c3ef4bbf88ce 0xdba5e1c6411783 0x2e5e5d58609172e) (w 0x1c625e2c0810fbd 0x28925e3c2330de2 0x2896148828f00a2 0x73a5e4c36f16d2)))) (q (q (q (w 0x45c1964bcb846e 0x133c4454bcd83e2 0xc6c1a64bcf8cde 0x14e218dc20f05fa) (w 0xedc0174bd181d6 0x2f5653483ba97a7 0x1f925ebc5a10b8d 0x16842e04bd9875a)) (q (w 0x2f76182836a97b7 0x2f7e10a820f051d 0x2aa25f0c3a50b8d 0x133425b4be3870e) (w 0xa5411d890497cb 0x2fa6317860897cf 0x247c1b74beb8476 0xbf45ee4bed846e))) (q (q (w 0x11a423b87f897bb 0x15042a187b297df 0x2fc617e832c8f67 0x2fce37a875b0b39) (w 0x2fd647782eb06d9 0x1ecc3d385531019 0x2fde1d687bc8f67 0x4da5fcc5990f85)) (q (w 0x1d1a47fc13f11fe 0xdaa5fdc3ef07ce 0x9145ad4bfd8706 0x2ffe122860e96b7) (w 0x1faa50bc675142d 0xe7c2bd4c018ce2 0x1ecc46c4c03873a 0x30160fa829291b3))))) (q (q (q (q (w 0x79c5a24c079732 0x302e044828c9813 0xe8a606c2ad03ce 0xa4a247c48f0926) (w 0x2eea607c0230052 0x107c3b84c118476 0x190412d820705ee 0x1dc632186c30d82)) (q (w 0x304e20681610a69 0x94260ac4670b15 0x2f7c60bc29300a6 0x306610a820f0392) (w 0x4e260dc5cb0c85 0xe245a04c1d806e 0x307e02c81689683 0xe8a610c3ed0a49))) (q (q (w 0x58c2994c23892a 0x309e11685fa984b 0xf761ee83d11099 0x2a5a614c5e50b81) (w 0x72411d8a978be2 0x30b64ae83a29857 0x30be1dd8007096d 0x103a618c6b50655)) (q (w 0x177c1d14c338742 0x1c8437646298c52 0x30d620384568e43 0x30de245808d08ad) (w 0xe461c881cd0725 0x14821c9c5990b6d 0xf642f84c398946 0x13e427f87969877)))) (q (q (q (w 0x1e6c27d8816987b 0xfb4414479b987a 0x30fe27d8792987b 0xbb2620c053051d) (w 0x310e195832501c6 0xa4a620cc410525 0xa42622c2190426 0x311e49a80570ca2)) (q (w 0x31261ce84131079 0x27ea625c2db06d9 0x31361b6836f0486 0x313e29d853311b1) (w 0x1ef2515c3a71455 0x64a628c7c708ce 0x13c0374c538856 0x315e079814098ab))) (q (q (w 0x316639c80770de5 0x316e552834918ad 0x2aaa558c4d91561 0xeb45154aab89f6) (w 0x281e1ce8a069457 0x25e04b80050131 0x26608d80070239 0x18da08dc0091709)) (q (w 0x1bec041411d84ca 0x14ac2094b858dd6 0x1a6c3374c5d80b2 0x7c454c4c5f899e) (w 0x14003816898c3 0x318e01585c482d3 0x276a632c53b0a65 0x16ca4edc84d0b42)))))) (q (q (q (q (q (w 0x16ec5b04c678b32 0x9941284c69805a 0xc3a635c28f1882 0x1d6c2cf4c6d8722) (w 0x31c617f832698df 0x31ce176800703f5 0x31d63ff83ad1045 0x25fa63bc0e90ce5)) (q (w 0x17ea4bfc2d905ca 0x31ee3f78c798c26 0x289263ecc490779 0x29a42f84c7f80ae) (w 0xe944634c818b82 0x1ca419d4c838b92 0x172c41a4c858e0a 0x19ac2d24c879046))) (q (q (w 0x181c02d824a9913 0x29842ed4c8b8c12 0x29861d587468bb7 0x32363c2846b0fe5) (w 0x18ea647c2d90b4d 0x20c2648c6091756 0x171a40fc81f0b96 0x1b7c3f14bd597aa)) (q (w 0x1420588669927 0x169c3358538992b 0x20545888800992f 0x326e1f685269933) (w 0x2f2264ec3ed0bfd 0x3840b54c9f848a 0x328e11d828e9943 0x2142214c4290c71)))) (q (q (q (w 0x7ec19148518672 0x2f3a652c00701c2 0xb540e74ca785c6 0x32ae33b87c89953) (w 0x2da41b7805902d5 0x32be2e586a8995b 0x2f460b28bd106d9 0x1f12580c0911601)) (q (w 0x32c63088613117a 0x1bca38ec71d0549 0x14d2659c147028a 0x7b42d24cb582c6) (w 0x32e620689f0996f 0x32ee654838506dd 0xdca65ec2b10521 0x22414a4cbb9976))) (q (q (w 0x3306015832a997f 0xb8c5468029064d 0x7ac65483269987 0x11ac4994cc58052) (w 0x332627f8b10998f 0xcaa665c52b1959 0x1a62666c0250046 0x247a34cc2e305aa)) (q (w 0xa52667c37300a2 0x333c1b54cd183e2 0x334e0708372999f 0x182266ac91510d5) (w 0x14e266bcc9104d6 0x7cc1924cd987ca 0x337624e8c6499b7 0xc9c19581ed1951))))) (q (q (q (q (w 0x148c50b86c499bf 0x33862e585b2942f 0x2952671c1651449 0x101c4e14a55875a) (w 0x175427e86a699cb 0x41418b4ce79466 0xb2418a4ce9866a 0x2f745ef81ce99d7)) (q (w 0xd041a281ce99db 0x33c61c1836c99df 0x19c24f0c9e11331 0x1d44344cf39402) (w 0x33de11b8b6899eb 0xe8a67cc2d70649 0x52c3d04cfb8922 0x444081878e99fb))) (q (q (w 0x6bc0d887848f1f 0x34061f285fc99ff 0xeb4681c0810891 0x341e08883169a0b) (w 0x9243078c8906e5 0x1a42644c9f102ce 0x8fc5f44d0985ba 0xdcc302896297d3)) (q (w 0x342e0b28af30966 0x343665386b11331 0x343e304864919ad 0xc9a688c2c70631) (w 0x2e8a689c2e51746 0x10d431d4ba393f6 0x80c17c81c6886b 0x345e04087f29a2b)))) (q (q (q (w 0x6440c6806b0af1 0xf6c05980389a33 0x347641b87e89a37 0x21f43e281db1035) (w 0x85415b4d1f8502 0x348e3098c269a43 0x3140608217056d 0x349e17186709a4b)) (q (w 0xa4a4a2c1cd1289 0x1cc0d04d2983ce 0x1cda696c1571a57 0x18843634d2f8a96) (w 0x34c61228b408c43 0x2f22542c46d1509 0x18246488d0f04de 0x13c42ca4d33848a))) (q (q (w 0x34de1738aba9a6b 0x34e62a7854b0e71 0x269269dc40d0c1d 0x153c69749a58a0a) (w 0x7dc08b832a9a5f 0x34fe32a8c429a7b 0x277a6a0c7590b39 0x17845ac4d4383ea)) (q (w 0x312e0ad8c4a9a8b 0x32026a3c01503c1 0x1bd26a4c5c1188a 0x333a37ac3330662) (w 0x9c4fd4ccf8486 0x31146208b87064a 0x171c6408219043a 0x2a6a5c89703e6))))))) (q (q (q (q (q (q (w 0x1840c64d4d82b6 0x35460ad836c9a9f 0x11626a9c343039d 0x12cc48e4d5580e2) (w 0x356604588e09aaf 0x2bba572c07115c9 0x107c3204aef810e 0x357612382909ab7)) (q (w 0xa42457c085115d 0x101c5aa4d5f811e 0x358e5cc8bd49ac3 0x322265cccb91109) (w 0x2444824c89881a 0x33340f882929acb 0x35a60438c949acf 0x115a6b5c4071379))) (q (q (w 0x19c26b6c0870812 0x54c3724d6f8966 0x30a60f48c289ae3 0x1c1c3114d738b42) (w 0x19cc26784b68c47 0x35de234858a9aeb 0x14926bcc1d10631 0x281a2fbc6c70bee)) (q (w 0x157c5654d7b88fa 0x1e6c2c6455f8742 0x35f623b89f69597 0x22526bfc10d0dc9) (w 0xdec5024d8188fa 0x2d860128b60940b 0x1bb2343c4c30d0d 0xb241ae4d838e22)))) (q (q (q (w 0x20f45c984569b0b 0xa0c0ce83189727 0x35c60a78d709b0f 0x1bb26c4c6130c85) (w 0x7640e98d8b9ae2 0xd6c5d28d8706f2 0x41c6bf4ba586c2 0x361e2cf85b29aff)) (q (w 0xd6a6c6c5050b0d 0x1a1c3314d8f845a 0x1a1e3b7859b0cbe 0x364603e80770de1) (w 0x285a343c75b0d0d 0xc9a6c9c54102ae 0x16845ea4bcf979e 0x245402b8b7e9b2b))) (q (q (w 0x22b46c94d978c1e 0x8ec3064d9382ae 0x984135860c9b33 0x308e2488c229b37) (w 0xfe41d484630885 0x3121d4c7430e72 0x303c4fd4d9d80d2 0x7cc5c383251882)) (q (w 0x36862cc86629b3f 0x274a6d1c1150015 0xdc09e49d3843a 0x369e16c86909b4b) (w 0xc926d4c3e508a9 0x310a6d5c2ff060a 0x2b942fe4dad83ca 0x36be19f8c5695cb))))) (q (q (q (q (w 0x4e26d8c0f3071d 0x2ed43f74db387b6 0x280e50182d2976b 0x26ba538c24314e1) (w 0x27e41b94db589f2 0x1bf40ac49f986da 0x12745db46fd8dd6 0x36e604882929b6f)) (q (w 0x1bfc3a54dbb852e 0x56606a84ab02b2 0x9e437fc2930f6d 0x36f614b807103a2) (w 0x3012501c0d31405 0xe9422a4c058122 0x370604789209b7f 0x24326e1c5410d89))) (q (q (w 0xd409e490d875a 0xdbc5bd83729b8b 0x91465f4dc7848a 0x37265e281a2997f) (w 0x24414a4dcb8f6e 0x373e1f080389b9b 0x2fbc3c084670f11 0x2fbe0a5819e8f03)) (q (w 0x1a626e8c5e50b89 0x13ec3c84dd389b2 0x375e15482909bab 0x24bc3c84dd9846e) (w 0x376e11f8bba925f 0xa4a6eec1031765 0x148a6efc2ad03ca 0x2b343034de189c6)))) (q (q (q (w 0xe0c0e7462d8c5a 0x76c1404de3870e 0x106403e8c589bcb 0x14945b684a9097e) (w 0x162c2c483c90a46 0x29a2254c14b0a86 0xad40e74c5983de 0x37840cf4de78566)) (q (w 0x146c2754de18b12 0xdaa28dc589033e 0x119c2c648b99172 0x16c3018a569bd3) (w 0x37ae4fb87e094af 0x37b63c585410f05 0x1ebe3d7814b100d 0x15462a8854d0e71))) (q (q (w 0x37826f7c1d10505 0x7b46214de182ae 0x32de65b8c429be3 0x1cba6f9c1110f7d) (w 0x10843b34df582a2 0x36723b3c6c10d8a 0x10642924d9d8566 0x37e629f858b1bef)) (q (w 0x45c04581f717a5 0x1a40c94bd38062 0x14003816a9bf7 0x37fe18181ce9bfb) (w 0x3806002800702e1 0x1ee2701c9af0f95 0x1ac0c74e0582ae 0x37ee1c68dfa9c0f)))))) (q (q (q (q (q (w 0x36c60c98db1031d 0x159c704c0f5031d 0x383607981369c17 0x361a707c109033d) (w 0xd0c5594e118e1a 0x384e079813a9567 0x383a6a8c2e11aa1 0x383e03e8d911676)) (q (w 0x15da70ac029027d 0x385e09d813707be 0x9ca70cc0610181 0x9ce034823f0c56) (w 0x386e2d181f70015 0x1fe26c6c4631b19 0x4ea70ec7f70c26 0x38862868e1f81ea))) (q (q (w 0x1d5a711c53d0e71 0x150440247578422 0x9b40c74e259052 0x2ab44ce4e27871e) (w 0x22643d1499d874a 0x38a633b865c955b 0xc6245ac8b50679 0x127429b4e2b857e)) (q (w 0x38be250872e9c5b 0x1f344e4c22d1391 0x13b2718c2bf05c6 0x1a12530c4eb14c2) (w 0x14f43b687390ba2 0x26bc2c48e0f0de6 0x1dc530819b0212 0x37da3b6c4f900fa)))) (q (q (q (w 0x14fc2c485870332 0x1e8a3b6c4f90eda 0xfa45154a61835a 0x383e2a187a29bef) (w 0x2c42719c3590505 0x149a563c4a3158e 0x73a71ac15507e6 0x76c6334e3784c2)) (q (w 0x38ee28f86629c73 0x38f60d681b30ef1 0x88271fc0290271 0x6ac3d44127824e) (w 0x390e0d98d2c9c83 0x146a722c1b10f21 0x73a28dc4fb0206 0xeb440e438b8716))) (q (q (w 0xa042eb8ba69c8f 0x2932724c2a10c8e 0x1df2725cb2b04ca 0x13ec3ce4e4d80e6) (w 0x6cc0d887768f3b 0x394670e87fe9c9f 0x394e3ff8e1d0d8d 0x2b3a72acb6d0f45)) (q (w 0x6c46ee4e57880e 0x39662648afe9bbb 0x254272dc9151929 0x72c65b4e5d8046) (w 0x397e2258530996f 0x20ae41789691055 0x37c2730cc3b08b1 0x20ac4164df18396))))) (q (q (q (q (w 0x398e124860e9057 0x71a181c30305d9 0x11cc72c4e658536 0x16342c4884f08da) (w 0xac4aa4e598b96 0x259e08a89669ccf 0x2462724c0151c91 0xb40fd49198b96)) (q (w 0x271c6398c429cd3 0x54c0a78e48938f 0x11dc0d181a10502 0x24640d980730542) (w 0x260c42187a698e7 0x39ae11689269c93 0x129c37e4e6d87ca 0x7b410c85c09cdf))) (q (q (w 0x39ce204800a9ce3 0x201a3ccc4fb0f31 0xbcc4444e75925a 0x117422c87809cef) (w 0x1e3627d878c9cf3 0x2fc06283db0075 0x20c43aa880a8077 0xf6e3ed88350f62)) (q (w 0x346a3d8c42718b9 0x9c421a48318036 0x10d613a8d1c84e3 0x22ba625c3811895) (w 0x38c42248af8552 0x278616a89e0908b 0x2e8a62ec2e71a15 0xacc1394ba3800e)))) (q (q (q (w 0x31c61828c7084e7 0x33ca652c0e71949 0x332c1b74cf385ce 0x311e0478c469997) (w 0x2fba139c38504e5 0x6b42544bef835a 0x342e02a8b9c8953 0x12e426683a11515)) (q (w 0x306c4034a8b91d6 0x347613281ce9a37 0x204273dc261049d 0x196c2ff4e7d8c26) (w 0x1ab44b48c869cff 0x6a40d787789d03 0x184c60d47799312 0x223c4468bf29313))) (q (q (w 0x2eba5f9c6131a46 0x9bc6484e8388d6 0x22ee0f288ba9923 0x3202742c2e10015) (w 0x13e43e94e8783e6 0x1c8e00187229d13 0x207e3568e81103d 0x38f671e8e410f09)) (q (w 0x20aa720c08f1929 0x14ec485481f903e 0x36b60e58dac9057 0x2224389800103c5) (w 0xbcc10080018e0a 0x27241af828304b6 0x202a382c22d10fa 0xa3a444c8031a36))))))))) (q (q (q (q (q (q (q (q (w 0x3a243ed4c17982e 0x346e0e889048fb7 0x255a3d5c9830f55 0x3846264e818366) (w 0x3a2e0f28c409d13 0x2eba6aec0851ab9 0x1840e14e8d88ce 0x7ea747c0c70186)) (q (w 0x3a4e1958e918422 0x317a74acbc50505 0x26842d18e9793c2 0x214c4a84e9985c6) (w 0x11746df4e9b85c6 0x115c13588dc9b7f 0x102c04782910c1a 0x19dc6e148dd848e))) (q (q (w 0x18c44a58aae9d3b 0x57c3d14e9f822a 0x3a6600581ad1d32 0x2b5a750c0fb09d9) (w 0x15fc3714ea382c2 0xb844298aae9d4b 0x35d4368853490a7 0xdcc2d1805b1332)) (q (w 0x2f2a368c9a106da 0x2a4d0c37319e2 0x2abe1c48a711aa2 0x10246a8cde90fbd) (w 0x1fac58887e1173a 0x1b4617186d09d4f 0x59c3d18bef0fc1 0x24ac3f04bef82be)))) (q (q (q (w 0x29ac6ee851b0fbe 0x2417080e101ca 0x37763db87910232 0x26a474880871d1d) (w 0x16344a187df08ba 0x1dfc2bf89171bd2 0x1e4428387e512ae 0x1f824a1cddd0016)) (q (w 0x59c254c7a30952 0x246c5aa4e8f82be 0x594535836d080e 0x37a43ef851b0fc2) (w 0x16944a1800905c2 0x1e442838ddd1d36 0x1b44753491b9c8a 0x3ec08a800b17de))) (q (q (w 0x297c23987388da3 0x213c2c4858d0cf2 0x21c64a87e70b32 0x42408787df0de6) (w 0x255c3bf8ea71bd2 0x2c01e87eb0fca 0x250e3688e9b1d3e 0x2c0b2815b0951)) (q (w 0x3a6c3f589431d1e 0x3712254c7b70da2 0x13e425446d18686 0x28fc41e87de8953) (w 0x14c0c9853b0aee 0xb84005806100b6 0x1e8c1c4836f06da 0x69c2bf8bb9035a))))) (q (q (q (q (w 0x6b445287a29287 0x29ac27c894294d7 0x12a6752891b0952 0x1fa248dce8506d9) (w 0x14ec38744a98952 0x1c3e6f485890fbe 0x14d24a1c0090231 0x11cc7114bef934e)) (q (w 0x16342c486f31b8b 0x3492283c50701fa 0x1e8c0dd80611bf6 0x162422e853b0a86) (w 0x141c3c884f90b1a 0x1dfc434807100fa 0x55c4218c731bf2 0xf43db87cd0fc2))) (q (q (w 0xdc2bb8dfa8a0f 0x141a639c0c11a4a 0x141e75284a90622 0x141c387c4f90e1d) (w 0x15dc70483a28a0f 0x21c63984870902 0x2f642234c7380c2 0x2f143ef84671bbb)) (q (w 0x39140d687a318e6 0x1edc3f289190efe 0x141e7528507034e 0x13e46f08dc50b19) (w 0x21a403e80770de6 0x1f9a639c1571bf2 0x14d41f284071cd6 0x35442c48e590a76)))) (q (q (q (w 0x1ae463987e109f2 0x2c06587cd0f6e 0x37ec1c581909aa3 0xe2e01a80370aee) (w 0x73c034838d0319 0xe2c09b833f0686 0x4540d687a301de 0x35440d38e451772)) (q (w 0x3a942bf87e50016 0x4da283c5070952 0x1f9a6a8c0ef0376 0x1f7c577845515a2) (w 0x163472c8de908ba 0x1dfc27c8ad18b96 0x1f943db86b91232 0x31ca6e2c05900a2))) (q (q (w 0x39b43f34c738196 0x31cc3f0885516aa 0x39646f4853b0fbe 0x13e407486b90b12) (w 0x1f343db8dc50016 0x15dc36a4c738fca 0x3046928267006e 0x306c22e8611018a)) (q (w 0xa6c6424dc590ba 0xbe433a8dc5053e 0x172c18886ad109e 0x1edc48c877f0242) (w 0x1e8c0d384f90fca 0x12c0288e45035a 0xd46524dc598e6 0x384722816d1aa2)))))) (q (q (q (q (q (w 0x38260ae8a60994b 0xcbc48c8ca50efd 0x2c27c8e090d5a 0x1f942e58c731b8a) (w 0x3a9425485070f6e 0x287433144a98fd2 0x162c29d85430fc2 0x1f7c3f384670b32)) (q (w 0x1fac0f28dc119aa 0xafc3f287a3039e 0x90c1b982e30b4a 0xdbc1c48383070e) (w 0x1be438545078486 0x255c04184730a7a 0x13e46f4858d0b12 0x21a40ab800f1bf2))) (q (q (w 0x1f8237cc7cd1086 0x9d401e86f90e1e 0x91c69d45078a0e 0x12a42838ea48df3) (w 0x2b444ab877e8a0f 0x3a9435c87e509f2 0x141e283805100b2 0x1f7c3bf808d1bbd)) (q (w 0x268427c8de912ae 0x73a387c00b05c2 0x16d40e88be719f2 0x2346ef8459074a) (w 0xcbc22e87df0efe 0x245c2c68de912ae 0x63248cc00b09f2 0x24643f249a18376)))) (q (q (q (w 0x12a4752870f1233 0xb841b9470f8a0e 0x383c3f04ad1848a 0x56c27c858918e7) (w 0x1c3c283800b02ca 0x141e28384a91232 0x2982387caaf14c1 0xbfc18081a71a9e)) (q (w 0x233c275491985da 0x14ca652c4f9155f 0x329424e8cd58ada 0x246419380fb09d6) (w 0x13e4530857f1772 0x161c52f86249233 0x2bfc336846d0b2e 0x13ac1d5849d0986))) (q (q (w 0x13e42e580fb1d42 0x387a52fc6550cea 0x34ee3368769169a 0x369c2b68dfb039d) (w 0x7942d985971a76 0x246452f832b03a2 0x29845dc8e450d72 0xcbc2e5857f034e)) (q (w 0x13e44278675122e 0x1c3e00587e50e1e 0x354248cc3891235 0x13e448b832f0716) (w 0x29842bf8bb901de 0x1f940d38e45022a 0x141c2548ea50e1e 0x12a60af8a608717))))) (q (q (q (q (w 0x1ae407d8a5f1949 0x652387c4f9109e 0xbb417f83011c2e 0x391400481a7064e) (w 0x2c5c69d4a5f94c2 0x19d43878a5f0656 0x13e448b884f065e 0x29847228009034e)) (q (w 0x326c3ef470f8b96 0x1f9252fc7e70fc2 0x12a453081610e1e 0x240409b44a98096) (w 0x215c48b470f8276 0x39c07084f90fca 0x3a941c584a90016 0xdc060438b8a0e))) (q (q (w 0x141e02083f68953 0x2aea1c5c38b0fd1 0xe2c3f6485785ca 0x240636c87ee8717) (w 0x240255dc05b15b5 0x2b6e1c584f9135e 0x73a58bc0851979 0x343c1484ca58556)) (q (w 0x128c6d04d3b922a 0x2b46568800a9a9f 0x1f943f583930fcd 0x168c36c8e969b43) (w 0x37061718373048a 0x3a2a6e2ce310fcd 0x91c69d4e09855e 0xabc0f2828e9a77)))) (q (q (q (w 0x385e19f83269c1f 0x2e7256dcadb0fc1 0x246a70fc05b0012 0x387c1b74b25964a) (w 0x16ac2744e1f9236 0x14ec299849d0cba 0x13e433b85890d4e 0x2b6c3f287eb0fde)) (q (w 0x274607589d08b57 0x16ae1c586d90b55 0x388e1e883d50279 0x13a45ec8e730fbd) (w 0x2f643ef4e6b89f2 0x12742598e6a9cdb 0x2b6c2d585330a6a 0x2b6e27c85888b57))) (q (q (w 0x16ae2d58e6b8a76 0x2ed2745c47f08a5 0x154c3d14e8f89f2 0x3a962c48e978fde) (w 0x5747524ea782c2 0x3a3c27c8ea70016 0x59400545ab8b56 0x16402888669d4b)) (q (w 0x388e71183bc9d4f 0x16ae1c586d90b55 0x2c8a63bc0e718ed 0x2c8e02c805100ae) (w 0x1f843f78541158d 0xe2c27c86d90fd6 0x3a743f74ea98b56 0x34641ba87eb0fc2))))))) (q (q (q (q (q (q (w 0x29842bf8bb9034e 0x3a7c44d8e989d3b 0x3a665308e4505c6 0x1f842d18dc51ae9) (w 0x34142e88bfa9b8b 0x39b43ef85b109d2 0x37142f98d690b3e 0x42408786f10eb2)) (q (w 0x1f843b68157034a 0x13e401e86550f9a 0x1db63f2857f1772 0x2a577c48d15dd) (w 0x34162d5876d8eda 0x55c2468ab508a5 0xe943e687e11cda 0x3b424e84f909d2))) (q (q (w 0x3414172811501de 0x39145dc8a611d32 0x16ac1c5857f0f6e 0x29ac3b64ab59d52) (w 0x3a4409b476d8b56 0x38406d87750652 0x39143db876d01ce 0x16ac0d38ea9156a)) (q (w 0xdd441588988edb 0xd4425c8e1f184a 0x22662018ad68eeb 0x18470587750fd5) (w 0x39142bf8bb90016 0x114a3baca61034e 0xe94736848d0812 0x34e41bb890a956b)))) (q (q (q (w 0x1a9c10585d10676 0x1fba19dc67712d2 0x1ca419d8d0599aa 0x2a6c08786e90de6) (w 0x12e427c8ab509da 0xc443e687eb007a 0x382c3f281210716 0x29840d38e4500c2)) (q (w 0x1db45dc800b0eea 0x354219dc5ab0afe 0x1fbc4b4832f1d26 0x2ee43f584f90db2) (w 0x298472281150afe 0xcee1c585ab0676 0x15b420685a313d9 0x13a2394c5330a72))) (q (q (w 0x1ca424e84f9156a 0x39140d380611c16 0x1ca6530857f1772 0x12cc172811514e9) (w 0xe2c19d87290016 0x16ac3b68a611c8a 0x16ac3b68a611146 0x1f7c2cc8c9c8677)) (q (w 0x1fac3f087e70e53 0x36c44ad85788edb 0x1244246876d0db2 0x8e412180c50b46) (w 0x1840428d5d0446 0x298472281a7162e 0x15fc5dc82b10fca 0x1fbc2cc8e288923))))) (q (q (q (q (w 0x3b424e87eb0fce 0x1f9456882e11232 0x391400580ef022a 0x1dcc353476d94c2) (w 0xde420e877589f2 0x242c4c586c106ee 0x1fbc25e85410cee 0x1f340ab87eb1d3a)) (q (w 0x2c07786d90fc2 0x12443b68a611c8a 0xe2c2d5833b0fca 0x10b42f78652883b) (w 0x9bc0c78579073a 0xcfc68c838f00d2 0xcb419384b103ca 0x1b646e082e501da))) (q (q (w 0x2c08a80ef083a 0x2ee453082b10922 0x16ac0d3857f1c8a 0x2a20ec38b0676) (w 0x10643b9449198fe 0x1a0433f85871316 0x1db62a086ab0d5a 0x1db24adc08d1979)) (q (w 0x1f843f781cf04a6 0xc9c0f2832f067e 0x38427c86d9065a 0x1f94158849101ce) (w 0x10740a18e451772 0xe2c19d85ab0afe 0x31401b8cfa883b 0x18404288e71c16)))) (q (q (q (w 0x73a248c2b1162e 0x35443f380351822 0x25a432f832f0b32 0xb5c68282bf0cee) (w 0x1db6077811501da 0x23455ac48d08b1 0x127427483a51cda 0x169427c87eb0eda)) (q (w 0x1f940d384910016 0x39142bf8bb914c2 0x16ac20e838b0676 0x12cc17280ec8edb) (w 0x2c08a80ef0eda 0xcec0d3838b0922 0x29842bf8bb91c8a 0x298445185ab083a))) (q (q (w 0x38ba19dc5ab083a 0xe9455a441d894e 0x1db62468d6c8b57 0xc8a451c33b0fd9) (w 0x101c5bf4ab5860a 0x277e0fb89de9823 0x3592653cca71985 0x8545e54cfb83e2)) (q (w 0xdca682c293052a 0xa543db4d5d8486 0x240b38b9c9adb 0x100c0b38534973b) (w 0x2e365c684988807 0x2e726d8c9d31be1 0x2ca43db4dc18812 0xe8425689729b8b)))))) (q (q (q (q (q (w 0x38be134806e9c17 0x2d3a748c0c1018e 0x104c22d4e938486 0x3a7649b8e0a9d33) (w 0x244a50eca1d1205 0xc1c07c4e9f876e 0x181a07cc139027e 0x24bc3dd4ea9885e)) (q (w 0x39d673a8804925f 0x148a755c1570fc1 0x33fc3cb4ead82ae 0x6a43c84cff9c9e) (w 0x22b450b41a98f46 0x76c14148ad829a 0x22b61bd88ac9c9f 0xc5a4e6c3a51399))) (q (q (w 0x204a757c33303ae 0x119c4034e7d9cfa 0xfb44bc4eb18fe2 0x24bc18a87ba9d67) (w 0x3ade53087e29d6b 0x2a75cc2b10525 0x393c3dd4ebb810a 0x2f2a75ecbc50fca)) (q (w 0x29c458a4ebf85ba 0xdbc75f836c962b 0x2d160fa8b449d7f 0x93a760c88513fd) (w 0x1f8a761c06100d2 0xdd468c4ec58dc2 0x29c46a68b149a33 0x2c56233882494e3)))) (q (q (q (w 0x1ffc3fb8e1d0bf5 0x37460f48dd09a9b 0x112422383ed1629 0x387673e8818962b) (w 0x2b3a73ec2430015 0x76c3e34ec78b2e 0x15c437481d903a 0xe1c55c4ec9957e)) (q (w 0x2c01182949d97 0x3342766c2e10642 0xa443db4cd18046 0x33060168cc09d9f) (w 0x73a768c1af16ad 0x1dfa769c7690d1a 0x74437f4ed5835e 0x1f341bd8d8e9daf))) (q (q (w 0x3b663f787e70f46 0x7f276dc3ad09dd 0x2d841484edd804a 0x210c67e4b61851e) (w 0x32b43074cfd833e 0x1840c74cad848a 0x3b861d284469dbf 0x1912771c08708b1)) (q (w 0x3b96236858b0846 0x125a773c081088d 0x14ec4964497884a 0x3bae0a481a09dd3) (w 0x36b2776c1631975 0x144a14eef842a 0x130406a872e9287 0x3bce101827c9de3))))) (q (q (q (q (w 0x7b42f0834314c9 0x3bd627c858694cb 0x3bde0c7883b0281 0x4e205cc0b90329) (w 0x21c70c48319062 0x31fe0048c7e9c33 0x287a77cc22d06c1 0x259422c4efb8a52)) (q (w 0x91404682950c12 0xf5c1e8895e92cb 0x210615088409dfb 0x21aa77fc1bb0271) (w 0x2c443f04f0183e2 0x3c16477834e9e07 0x3c1e6e6808f0015 0x1e42669c2e119a5))) (q (q (w 0x52c3d14f09835e 0x3c3666881189e17 0x3c3e0b280e511d5 0x1fba774c3751dd1) (w 0x1ac43384f118cee 0x13ec64987ec9e27 0xd141934f1589fe 0x3c660f985c69e2f)) (q (w 0x3c6e304862b172d 0x2ab278ec4a30a45 0x110a556c1570296 0x128c2934f1f88ba) (w 0x3c8e1a387ba9e43 0x1eda792c2af0f6d 0xd240e74f278502 0xe1c1b74f298696)))) (q (q (q (w 0x3cb61f28f209e57 0x3cbe127805b1739 0x3cc612f825906bd 0x682126cf2f0499) (w 0x39143f14f2f8286 0x3cd660c87b69e67 0x347c3ea8de50f71 0x3cde03881a29a3f)) (q (w 0x67a79cc4a309dd 0x235c0cf4f3b8286 0x33f43e84f3d8b16 0x13ec2c64cfd9c92) (w 0x3cfe11d81ce9c93 0x22b27a0c3ab0b61 0x152450b48ad8a92 0x375e11d8dd69e87))) (q (q (w 0x3d160d284e70891 0x37d27a3c4a30cc1 0x151c2a285271c6a 0x1cec51e83af074e) (w 0x69251ec4a307da 0x11042774df58102 0x1eda7a4c527034a 0xc40634f4b970e)) (q (w 0x15c47034f4d8112 0xcc08b889c9c0f 0x227607d819e8067 0x3d3e0e581cd056d) (w 0x17127a8c6130d85 0x3b741474ee19dc2 0xfec5b74edd8522 0x3d4e42f845708b2)))))))) (q (q (q (q (q (q (q (w 0x162a7aac0eb05d5 0x196c2934f5788ee 0x3d6e0fa8dcc9eb3 0x17f2313c2450c4d) (w 0x4346594f5d87da 0x32d2659c1a10346 0xf942224f5f8802 0x233e4678a5e9ec3)) (q (w 0x1ef43e284a31935 0x109c2294c9b8f7e 0x3d964e587e49ec7 0xdec5978b9106bd) (w 0x13cc27b87389723 0x119423087389ecf 0x3da61d684ec88cb 0x13a27b5c6770d81))) (q (q (w 0xf445734f6d8e8e 0x14ca1e8c45708b2 0x1bb260fc52f183e 0x19727b7c37d06fe) (w 0x2e644644f718b32 0xa5404282bc9ee7 0x1447664f759882 0x258a766c321052a)) (q (w 0x2a340f98b1f0b46 0x1f827bbc243048a 0x2e8c7bcc7eb1872 0x315c70c800b0612) (w 0x158c01b83b50272 0x22542ca853b167a 0xf940e780f31c0e 0x122c0468459186e)))) (q (q (q (w 0x102403780c098af 0x38662138c03006e 0x3dee09d82fd01d9 0x3dec09589fb061d) (w 0xef44b889650722 0x116401084130016 0xdcc6364391811a 0x2594190811e92cb)) (q (w 0x3de24b2c0090276 0xa544b282fd0ce2 0x304010839100b6 0x136426d81cf18aa) (w 0x18ec49b89490746 0x14ec21383d11c32 0x116461b83e50db6 0xe4662b848b011a))) (q (q (w 0x3b416fc2df0fd5 0x2c274849d0946 0x3040108131025a 0xffc21581cf0fc2) (w 0x16542788895132e 0x11641d28c370722 0x1eb21c8c48b011a 0x4ea3d6c8290a92)) (q (w 0x2124122889517ba 0x19cc57e89809053 0x14943f587ad0ce2 0x3a441485270946) (w 0x32840e780e701b6 0x1b6c0b587e102da 0x24d40a18c3707ca 0x22542ca416b8916))))) (q (q (q (q (w 0x20a629583fb0f5b 0x25965898df309d9 0x259c07486710fd6 0x4d417f830d0016) (w 0x1ac06081950042 0xe94278858f112a 0x20a449a808d08b2 0xbfe079848b186e)) (q (w 0x16540c284a91679 0x20a40b581cf05fe 0x23461b848b0722 0xbfe4da87ba82d7) (w 0xab415482b102d5 0xbfe27882fe82d7 0x127407682bf1db1 0x2da40b684f109d2))) (q (q (w 0x2c0968131032a 0xe94010826104ce 0x122c22c8d250182 0x171468f412d8f6e) (w 0x1c414b81151616 0x216440f83da8723 0x74414043db8b4e 0xf6c17284a9865a)) (q (w 0x4dc1978215069a 0x143c27882970722 0xf6e03885111632 0x2c2c2d385c71a3d) (w 0x4cc06f83270ce2 0x2da41c883db11aa 0x1a6c58c829716be 0x4ce03885110a16)))) (q (q (q (w 0xe54077815b1c0d 0x22540998267071e 0x114473d800b0162 0x3d3c3db812d0116) (w 0x2b9c37083fd0856 0x5ac36d850f112a 0x9a459e806e825b 0xc422c80c1076a)) (q (w 0x1e82037c48b0116 0x3de2099c7a712f6 0xe8c26c83bd12e2 0x104c29d83e51292) (w 0x34821c8c595084e 0x3bc060814104d2 0x11441c88c03006e 0x1b84037800b02d6))) (q (q (w 0x122c0968595084e 0x45447442698db6 0xe460a081391a42 0xe4426d80ef0af5) (w 0x2c13484590162 0x165436f842700de 0x1b6c245812d0dc2 0x25f4099412d82d6)) (q (w 0x99c66581338fc2 0x165459e853b1a4a 0x30444a80370dc2 0x15402d804f07fe) (w 0xf940b5848b025a 0xe4406e84a8825b 0x23a43db800b022a 0x30454780711a42)))))) (q (q (q (q (q (w 0x1bc7a78e2f006e 0x1b7c2b1855d126e 0x102444a86e10b2a 0xa5c245812d07f6) (w 0x384703406f82d6 0x34840058d5101de 0x165444a843704d6 0x2c0778390825b)) (q (w 0x2c4055812d0b1e 0x1b844de8457010e 0x1bc0b5848b0dbe 0x348425488e8825b) (w 0xe4406c80dd027e 0x1b8436f82970b1e 0x32dc17f42698f6e 0x17042d0860116d2))) (q (q (w 0x34841ca8635041a 0x2ea421b826b056e 0x9a42ca88951632 0x2c405583a50016) (w 0x114c7a78071010e 0x1b8436f89bd08ae 0x1bc0b586db0916 0x4443dd406f825a)) (q (w 0x4b672a87e08163 0x5ae40381570fb1 0x9a613786d312e9 0xd8215bc6770cbd) (w 0xabc5b342ff8592 0x13bc25f84aa8723 0x91c30743db89da 0x184c68044378816)))) (q (q (q (w 0x15ee2038d968953 0x30722c7c42514b9 0x101c41e46018376 0xa44106886a8c6b) (w 0x45c6d146d3848a 0x4ec1ef893c8f4f 0x2bc09d43df826e 0x56c0c640af827a)) (q (w 0x2e605e80b8903f 0x20a619f82d5064d 0x24f640c8bbf0ffd 0x241e29a89070a71) (w 0x25d603880fb0345 0xa3a4bec0851772 0x260616a8e0f194a 0x197a4bec6df12f9))) (q (q (w 0x119c49949978b32 0x1fdc6a787f494bb 0x203a3fdc7f10ff6 0x39bc27548d391a6) (w 0x26ac0d1819f00ee 0x2a3e3ca880109f6 0x1dda57ecbb30fe5 0x3374275477789f6)) (q (w 0x50c6ea8b0b8b12 0x45c07d8e45033e 0x1e725afc7e31d0a 0x16343228e250c26) (w 0x30767228467182a 0x20044088a3d130d 0x171c3fd8c1d102a 0x359c3f485a7052e))))) (q (q (q (q (w 0x3d9a40ac86b11ca 0x5444d789878de6 0x20265478808983b 0x26bc3cc846d1839) (w 0x1dc0cf880913ee 0x2c423ccce450346 0x1e64419880d0f3a 0x1b5c40a87b70fc6)) (q (w 0xd4415f869d0dba 0x3334006832101f6 0x2d7c0158117063a 0x3ce23ccce8505c6) (w 0x10ac62a4809875a 0x1e6636f8798902b 0x13aa419caa50231 0x1fee3fd8f691196))) (q (q (w 0x232e00281671c3d 0x3b7a547c0fb1b91 0x69c75b8bb902be 0x90c4be829496bf) (w 0x1ada4bec7990642 0xc7407a81250d32 0x1e6400282e10232 0x32422e8ddc824b)) (q (w 0x32ec2f2821f0432 0x1c436b8b5f024a 0x25c3cc804900a2 0x1f7c75b81a712fa) (w 0x46204bc6df12ea 0x1acc65d821f0282 0x1fea60ec36f0312 0x16945cb80511a16)))) (q (q (q (w 0x1adc2788e670b8a 0x3adc04b8ab1183a 0x1441b78975034e 0x3ec17082e3057e) (w 0x1e640028321063a 0x25e36b86df0dba 0x16940b3890f0ff5 0x14cc57389f092eb)) (q (w 0x12e44ba8b970ff6 0x169408c850d0a26 0x3ec2788e670b8a 0x2d7a4bac6d7000a) (w 0x374c34c8a8f09ba 0x1edc36b86df0f32 0x86405f469992fa 0x57c65d8061043e))) (q (q (w 0x2a3e0d38eb71772 0x204a573c6df1b96 0x125a3c0c781191a 0x3ec573449787b2) (w 0x25e3cc809712fa 0xafc04b89750d6d 0xc8418e82e105c6 0x25e34c86dd0f32)) (q (w 0x1fea4bacbad0345 0x1adc2e084f11196 0x2ee23fdc5a701f6 0x162a465c1a7017e) (w 0x46457e81bb0f66 0x239c061845d157a 0x16c026805301f6 0x8644658975000a))))))) (q (q (q (q (q (q (w 0x1fec0e785e9043e 0xda411e8249009a 0x1a6404b805306c6 0x1b7c36b897d0f6e) (w 0xb5417082e3057e 0x1e64190831d01f6 0x25e2c587e2809b 0x73c22d85e507a5)) (q (w 0xb54029823d00b6 0x30e0268799000a 0x1fa43f3892d0fdd 0x117449a836f06ea) (w 0x57c46c43d3812e 0x39cc65a469982ce 0x150429d8e970fc2 0x141e987ef0fc6))) (q (q (w 0xdba1e9c6d70dbe 0x116c0e7805104de 0x398c2d285b90bca 0x30c1e9840b0c1a) (w 0x1e6416a82e105c6 0xdba061c04d0dba 0xf4e12480fb1e76 0x10c415c8127031d)) (q (w 0x73c31d8087024a 0xd9446d805d072a 0x1834138811907a6 0xb5417082490816) (w 0x1e640028321063a 0x25f436b804d0dba 0x18424d41278186 0x20f422b805d00ce)))) (q (q (q (w 0x19e36f80fb1e6e 0x2dec1368f3700b9 0x1343cc80fb00ce 0x19e1b286d70dba) (w 0x38942a08613100d 0x19d436286c31c3a 0x10241ff88330d6e 0xc74170837500ce)) (q (w 0x30c36f8799000a 0x13436b81270fde 0x117479e40678dba 0x59c0af89350d32) (w 0x14c02d886684db 0x169c2e0800506de 0x1b5c093826d0186 0xc843cc804d0dbe))) (q (q (w 0x19a061c2e301f6 0x1ada033c0c306c6 0x4945af8ab11076 0xd8c1c28a8f1a4a) (w 0x1b5c36e831d05c6 0x13404381a712fa 0x19c75b8bb900c2 0x15e2061c7990dbe)) (q (w 0x2aec21684db049a 0x29cc0c9818d047a 0x57c03080c306de 0x19c0d38eb71772) (w 0xb8c36f86d712fa 0x2e5a026c04d0f32 0x1822033c249121e 0xb6470b40c3848a))))) (q (q (q (q (w 0x1fbc30987e6824b 0x15046f041278c82 0x9b62358446849b 0x27444458f171da5) (w 0x258c6ba84cf01ca 0x73a138c2e31332 0x25e215cc20f11de 0xf1c32042d587ca)) (q (w 0x414276431d8786 0xf4e0028ea686cb 0x1a6602b88c91d4d 0x2f663f80bd1269) (w 0x1e660e781e5182d 0x1ece22d842508b1 0x7ee0fd8e6913c5 0x11623fdcb990125))) (q (q (w 0x1341954833811a 0x1b7427c87ec809b 0x73c1a1879092eb 0x133c2de8a8d1b56) (w 0x14c02d847f08b6 0x3b241718abb04c6 0x16f4750895092fb 0x11fc22d84cf074a)) (q (w 0xdcc49a805900a2 0x1fb24bec2e312fa 0x349c19786750d56 0xb8c07080e9064e) (w 0x4543c849e38016 0x9c2547c2e31162 0x2a3c4ff8c5d0b42 0x254c55f826305c6)))) (q (q (q (w 0x1b644be800b13c6 0x1b7445189750dba 0x2aec49a837284e3 0x9c613887e292eb) (w 0x2e8c68982b90659 0x2afc4a9826305c6 0x1dfc0db858c92fb 0x6de4ba845d091a)) (q (w 0x253c6ab8dc30fc1 0x2afc4be83750cea 0x1fbc0db800b13c6 0x1b7417186d90f36) (w 0x6de3f182710242 0x9c669380e912f9 0x1714011864b11c1 0x25f60fb83b712a2))) (q (q (w 0x26b419f8273039d 0x330c5dc8e4514c2 0xb4015895093c7 0x244c22e8dea951f) (w 0x7ac0f8802503f6 0x244c5da4ab18fde 0x254408b80230f36 0x2a3c65385a31562)) (q (w 0x329c4be85a313c6 0x1f8c0db86d90dba 0x17c20dbc6e10fbe 0x21ec2e2896f0d6a) (w 0x14b43658abe92fb 0x168c4b1866f1a1a 0x330c00282e30826 0xe1467786e293c7)))))) (q (q (q (q (q (w 0x21bc1b98ca10712 0x278c4898d750c0a 0x11643d9845b12fa 0x1417180290046) (w 0x2ac65478cc3000e 0x2b9e0e783851bf9 0x1814437837317ba 0x9448981eb1986)) (q (w 0x2bf654782e3065a 0x2bf433788711a19 0x1ecc22d89e30be6 0x2ac4196802503ee) (w 0x21c65478cc305c6 0xb8c19681eb15cd 0x1fb442e87e89563 0x2b9e21a885d8fca))) (q (q (w 0x2ac408b8f0d0f6e 0x1814437837317ba 0x1c17189130b42 0x25f2558ccc3151e) (w 0x117455889e303ee 0x11643d9845b110e 0x343436f8a8f05c6 0x21c666188710db6)) (q (w 0x1ab24bec0251cb9 0x21c43ef49e389fe 0x2112438c1b712fa 0x250a547ccd304c6) (w 0x36ac54682631aa6 0x24cc3f34ab19d92 0x236c21a87e90fde 0x3adc36d898d0916)))) (q (q (q (w 0xa543db819f08ba 0x50c0af805900a2 0x3b246d58ab106e6 0x2ac607d82e312ea) (w 0x3adc57ec48b0efd 0x57c3d1819f0356 0x3ec17189750286 0x16f44f081ce92eb)) (q (w 0x16c22d886703da 0x25d44a9826300a6 0xae24bacec91562 0x3432558c95304c6) (w 0x2d7e171866f0d96 0x16f40e78ccf1295 0x164028845b16be 0xc9c10783051562))) (q (q (w 0xb8c7648975065a 0x23042de8e989297 0x73c332891f1d36 0x2ac40b2820f0612) (w 0x1b2c44583a1065a 0xc9c00582710d62 0x20c42ca466585c6 0x199403881a1034e)) (q (w 0x36c371888b09aa 0x2ac4365894f0286 0x9c418486b1069e 0xc9c107894b0016) (w 0xa0a26ac2e3065a 0x16f4472866580e2 0x59411187b71d36 0x2afc4378cf71572))))) (q (q (q (q (w 0x9c418481cf09aa 0x83c0e8894b0016 0x1356171832d064e 0x2d7c55f8c770015) (w 0x252c171832709aa 0x20c6422800a89ab 0x258c5af8b1f1519 0x18143328866908b)) (q (w 0x7440f687b7049e 0x334c1118a8d1eee 0x9c41868a8f039e 0x135441888450016) (w 0x122c04946659296 0x168430288671386 0x69c0d14975849e 0x3414046807116d6))) (q (q (w 0x1b8c1cf83a112ea 0xc7c358894f0d36 0xc3436589f90cca 0x334c07080d9151e) (w 0x20c4422800b04e2 0x1f7c4a584d501f6 0x6de0db82e310e2 0xc9c1968ab1157d)) (q (w 0x353c3f0427185c6 0xc7e3f387e50fd6 0x1f9c3f289970fd5 0x19961b38ce289ab) (w 0x213a358c1cd17c5 0x1ac431b484589f2 0x7d45344637823a 0x136026832490e3)))) (q (q (q (w 0xc8a4a5c3ad14fd 0x25d608b81eb0686 0x265e0f583450099 0x29fe34784ad0ce1) (w 0x3ada547cee31189 0xe245364ab199aa 0x1e8c0d5877e94db 0x2d7e0048ba2957f)) (q (w 0x259a5bdc1211e65 0xad45324967867e 0x20c6764883094cb 0x3c3a429c00710a5) (w 0x7040374ba38012 0x2f8e1b48ecc80df 0x18ca34cc0510d31 0x1454746338c6e))) (q (q (w 0x146e0d8851a8c6f 0xcea248c1bb0921 0x1434c433b8d3a 0x12460b084908d33) (w 0x1c12547c2451e35 0x9bc31c470582ae 0x307603a8ae2982f 0x357262ac0911a51)) (q (w 0x2447304c5782ce 0xedc4418c050432 0x32360888eda98db 0x115a65bca890889) (w 0x2e0a586c83d161a 0xf9478f4b8386f2 0x1c1c38f82a69997 0x333e33a86aa854f)))))))))) (q (q (q (q (q (q (w 0x1e32669c1e50f6d 0x1e362c6879d152a 0x1e563ca81010f7d 0x5c40b6804b0329) (w 0x337671381908f3b 0x29c267bc3350d55 0x8645b34d018712 0x37643db4d0b96b2)) (q (w 0x1fc40ab87ce9a27 0x347e11d8edc8f9f 0x273a690c90f02e1 0x2404a49cf841a) (w 0x30f44064d5d800e 0x204470e8f5c987b 0x24f26b3c8010fe6 0x20be3ff882f187a))) (q (q (w 0xc5c49ec2f11405 0x64c75b4a038632 0x26143f44c3d834e 0x1f8c3f287ed0f22) (w 0x1dfc67a87cc930b 0x2a3267ac7e10fbe 0x7960f288bb042a 0x1ffa45dc1c511fd)) (q (w 0x1e740c848ff8a82 0x23fe47f87f08f3b 0x35ba652c2af1949 0x3c1c14a4d6f85ce) (w 0x14d45d085389b2f 0x165444887a29743 0x368e3f1853b0a92 0x1e421fbc41907ed)))) (q (q (q (w 0x374e27884ff1b46 0x97c17b84210c45 0x1aac6e186c10416 0x188e2a086770d4e) (w 0x4544fd82471b2d 0x37665c38cdb03e6 0x101c0b788a71245 0x3474307492392be)) (q (w 0xcdc4284d1d8c0e 0x30e219bc5030a12 0x1f9c308860707ca 0x14ec3f68a631ed6) (w 0x1b6c2ca86df0fde 0x19543f085a90b4a 0x368c78585248a07 0x181c3c883e5037a))) (q (q (w 0x187430f87e7066e 0x14262bf86110c26 0x14247b585450ee1 0x169433b884f195e) (w 0x140c32a87e10b52 0x1fba281c7ed0b96 0x140e28185098db6 0x1f8a428c4091d45)) (q (w 0x1b743708c399146 0x381e48989049b47 0x240270bc9330fdd 0x391c3fc4e198a82) (w 0x387e08887c28ff3 0x1fa2712cefb0cd9 0xaa45dc4bc19782 0x110c20d8a929c4f))))) (q (q (q (q (w 0x2edc5fb8e1e9527 0x3dd25fbc4eb09d2 0x118c69c4e2f848e 0x13a2723c5890b1a) (w 0x3bc40f4e55874a 0x397633a8a46903f 0x398604480311585 0x1112733c1431e39)) (q (w 0x16644e54e6987da 0xc1c09c4e6f875a 0xefc1f14307827e 0x1ef44fe877a877f) (w 0xd7a3bdc19f0222 0x377c3db4e7b845a 0x3a6e2cd865c9d33 0x3a863f489170fc9))) (q (q (w 0x3a8e03a8e830fc9 0x1eda702ce050f7d 0x327c3db4ea7988a 0x3b3655f81a0993f) (w 0x3b661d28b1d1cd9 0x34f276dc6d30f6d 0x10d46634d3d868e 0x393a663c7e90efe)) (q (w 0x344203dc22b00f6 0x10842fc410b8216 0x80c2d944218832 0xf343234d118416) (w 0x3d5c0bc80a69dc7 0x3844584efb88ee 0x168463b4f0785ca 0x3c364e98c809e17)))) (q (q (q (w 0x3c3e3eb85990fa9 0x21b25fccbf90f89 0x3bf41d14f17845a 0x2f642244ac99592) (w 0x8d638c82349e37 0x9540aa8b3b02ae 0x1c667278de5034a 0x1eec0ab89510f99)) (q (w 0x10d238cc719034a 0x16dc736808b0dc2 0x3c7e3f280710502 0xca465783470fd9) (w 0xd7415f82f505e2 0x1fbc37083770fd2 0x2e3c01280230db6 0x1bcc3ad859f1e3e))) (q (q (w 0x42432a822b044a 0x1f340ab81030f22 0x1c6408887bb12a2 0x1c401185f3001a) (w 0x9c5eb87e50f6e 0x39da78fc7e3004a 0x9fc1b081d504b6 0x3db273bc35f0506)) (q (w 0x2ebc1f384630b0a 0x22c3ef8e6d1e36 0x8ac78f857f1772 0x1f340ab88691cee) (w 0x44408487bb12a2 0x195403887b70e32 0x1f84011800d0be6 0x940138bd70fca)))))) (q (q (q (q (w 0x266c4be80b08e33 0x1f7c3bf81b319ea 0x39de37087e899eb 0x1f7c67a87e31d46) (w 0x1c6404480910efe 0x1c66012802717ae 0x1fa267ac92f1309 0x14ec2c54f1f8db2)) (q (w 0x257c22e84070a6a 0x1c479789230fc6 0x682797c719004e 0x3d9c53e4f3980e2) (w 0x3cf422f8bae9e7b 0x1eec4a887cd166e 0xf942244f3d95c6 0x50c79e849d0a72))) (q (q (w 0x8c00680711e72 0x1c6473687df0fca 0x3cbc012802717ae 0x3d3e1f28f1a9e7b) (w 0x3db60d081430a6a 0x158c7baceeb0f45 0x1eec4a887cd1eda 0x1f7c79e87e315c6)) (q (w 0x1c6401180711e5e 0x3cbe012802717ae 0x24dc0d4850f01f1 0x3cf60d3855d0ac6) (w 0x3db62ca845d175d 0x1e4444a894b1271 0x3db427884ed0206 0x248c3ef8e6d1e7a)))) (q (w 0x3dde0d38bd70fca 0x2ebc24e858514f9 0x1f9478d83e50a5e 0x2ee404587df0fc6) (w 0x9c5eb87191eee 0x1c01180250036 0x7bdcf2f00e2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(25,6752269527285920596103),(29,435805674616520401644369838214),(38,1121499123901980838),(51,9298240006267967332491),(55,1013423727491358865),(61,3800385095994014294027),(75,123151476981792),(76,12215058583),(87,65288783350142316842197135),(88,1490967),(92,66498631664601462463430801),(94,7637740264971633303691),(97,1062978719843836079),(123,65289853396423623583121544),(124,534854175943384603354314457224),(133,32439284318227),(141,8929066404873044705419),(142,1080994218401956011),(146,1094475326912929942),(147,1135035756541968464),(150,119857236672526),(153,981886983817887818),(172,282277532887434866873424109578),(180,102265051635847),(181,1080983769819512859),(182,119859250954395),(183,123709286916303),(196,121508719665298),(212,10470228001),(219,133603213631566),(227,222104838832168),(242,8966176068551893704873),(253,8486439136440018600103),(282,14905446625006609326090),(294,563003285842649120),(308,130307833176253),(310,508950193299922958),(312,1094477526070411414),(313,8892389092256384262289),(339,4132304886632550826000),(347,563016481593114674),(348,842274846687944858),(349,128658296430691),(362,914299451417124962),(367,99517816004722),(383,517946396431958042),(385,1103514962096447634),(387,7969808679346279465096),(397,136351858450599),(398,62129655324743),(399,1089999768120934450),(411,4464512927989814886425),(413,1035928528602734689),(434,48383209693209),(453,9150666050926625734753),(456,1085494515534741673),(457,517972787932479526),(461,220457719136328),(468,8275485592711628962385909294661642),(479,574473699432974590558946263174),(488,995414828620832910),(489,126457729998987),(493,12470512453667898179602),(494,1094503917571219657),(495,66800678634040638034854036),(507,32039633637626512138633226),(513,990912328303599755),(526,4243124977508542398470),(528,58830449418317),(532,1135037413930393772),(538,131951059410991),(539,1058470171138973835),(562,1837530776011939919),(572,33853465102418673280843848),(573,29017319088589939268976656),(575,132505379938511),(578,1085481323139809415),(583,123709286916241),(584,72845861093901949281116299),(587,8855486617253091852491),(596,914299451417124906),(615,133605831123122),(617,986407629500252314),(618,1089999768120098866),(623,73752592536779443454320793),(641,614086269606655247254847103079),(643,32039633624114613744893967),(644,1843324),(650,1117020815726682324),(653,6510305305),(680,1837521980522823709),(684,37480131907821365445066780),(687,1089994819580321997),(690,139103053766856),(692,1139531116342493384),(699,139103053611165),(701,1058470171944542347),(711,7564079388915934544008),(725,1085481319381712967),(730,544997684231585830),(742,508966138433773641),(745,544992186337779753),(746,37783396483989687744757812),(749,36271648864101102147436584),(750,8338468814851498491950),(762,37783212025555049519997010),(763,37782879880570133077647386),(768,65289410557456870878118033),(773,8670987641972487217325),(784,563000536124063789),(785,2535600816706715727047924634026065),(786,2515318406498379772374779905572936),(787,9335137998015013806255),(788,8892398125847945208020),(790,9335110971468507898056),(792,842274297670213779),(793,73148867591322213893497014),(794,1058466322848489614),(795,936862535235518603),(818,8080525187430506422427),(833,36272091640008665385730100),(834,112434676561689027271131220),(835,1010196553185014907750503055410),(836,9335174031210079281335),(840,1139544311555596466),(843,136355885244595),(844,932345739924955275),(856,9335142475223409205418),(868,9150688574425945243852),(872,65288746528713412862705809),(873,1058448728514699406),(882,213856219643910),(883,936862532081139847),(884,216055242899462),(885,218254266155014),(886,213308745809960),(887,34456525915544702910005266),(888,222652312666118),(889,224851335921670),(890,1842038771873669164),(891,3350797),(892,1058470171944280203),(894,27202970889757340920266758),(895,96768164479022),(898,282282671486287045049480241166),(899,218256548134952),(900,216059672625224),(901,213310893555784),(902,3187043),(903,455612715245090992391564951686),(904,3186983),(907,3350823),(908,1094503916698198151),(909,3350827),(910,1918682085339255078928),(912,168778524885032),(913,17531416866987303042629638),(915,168780672630856),(916,7600576531156267917354),(918,222659225526348),(919,3099395317538511470598),(920,3187015),(921,222108463186019),(922,3285347),(923,222656742391880),(924,224306009833544),(925,409872651369660486),(926,30830486416546749686562822),(927,1089992070801252557),(930,9298140864396686942298),(931,3357681261970483920902),(932,3187027),(934,1085496717980950733),(937,481941791085035599),(938,563013181447299101),(939,126455515504777),(946,124806583189619),(947,309520072802661997625461055560),(948,1099011914909565140),(950,1085487920612253835),(952,309520072839564499569540235321),(953,36573880323514957748928556),(954,299616552156297025304266178604),(955,684626314707804176),(956,85772108693537),(957,927841588460388378),(960,1080987069696835665),(966,9297861658260877738016),(967,12215058455),(970,981884784526180375),(972,70729023460508926341406892),(973,136354475475033),(974,544759510679549847462585991314),(979,100615582834826),(981,8486204891527316242454),(982,8302025739450220544153),(983,1080983767806246939),(984,128657693171867),(985,113813212414094),(986,819750799357165583),(999,981897980947316763),(1005,1117015865373171770),(1020,1080990368231456839),(1021,8523413671236775043210),(1028,517970588103991318),(1034,111611974221965),(1038,8855473083357954695207),(1039,56826413324833400894414988),(1044,842273747780182166),(1045,995364245246730300),(1047,623994323983093688972834996238),(1048,8965964399369407094918),(1049,936862535235526801),(1051,95667176218673),(1052,508960089509019718),(1053,14832836817),(1054,113813011112078),(1055,6420115522525302939728),(1056,62125561430033),(1057,50031738748950),(1058,544999334170386529),(1059,1058459725644046478),(1060,1058459725644292241),(1061,1008908577555570715),(1062,1094503917638443206),(1063,544999334170386520),(1064,986402131270672523),(1065,8486344547653704138899),(1066,1058466873409683663),(1067,1094498968963309715),(1068,9150666051479267770566),(1069,977397681265098894),(1070,1117024664418910256),(1071,116562259992721),(1072,1094475876802961555),(1073,8523418188582915293334),(1074,73450766883216111613165715),(1075,1035941727305842822),(1076,50031738748942),(1077,1058448728514674830),(1078,463901001410535466),(1079,1094478076094898346),(1080,1040455772226838663),(1081,113813010628679),(1082,932355637073027214),(1083,6752310054181652938822),(1084,990912328437907595),(1085,1040440377856114857),(1086,481917598943272974),(1087,66526963695648),(1088,9150593969136419160096),(1089,1044962120431952007),(1090,1094477525801844870),(1091,1013423728900579470),(1092,74962256289210157727694896),(1093,1135043461982617785),(1094,563016481123033141),(1095,544997684566941737),(1096,88521223381088),(1097,121504357154906),(1098,123709622419609),(1099,1044962122311065775),(1100,8080597252170094690443),(1101,1139513522008596634),(1102,10133700634),(1103,2176963522319282823190),(1104,986374640459989126),(1105,1117019163707097185),(1106,102814874558598),(1107,1013431426891784399),(1108,1139531116141191322),(1109,123709286916174),(1110,1094443435035156509),(1111,96218878451851),(1112,1040432131183337622),(1113,1117015865104736310),(1114,4427475311459307946008),(1115,1121496924475826326),(1116,8633923006042299809964),(1117,4543715367559849150847873566507144),(1118,1062978718233223343),(1119,1094504467595583658),(1120,1094503917571162290),(1121,1085494517078286505),(1122,7674777888649368436870),(1123,1044962120432017583),(1124,1040432130981970062),(1125,8264934056631018258465),(1126,15100354663),(1127,1089999767315529754),(1128,121508115734677),(1129,8634112177563386011744),(1130,116560246309013),(1131,1008926173768187931),(1132,1135030266030686301),(1133,129206173802669),(1134,9298240006266692165771),(1135,1080987070167130256),(1136,1040445877024571527),(1137,120410080493651),(1138,8634058125027579117706),(1139,6494024117452704669832),(1140,136351858475181),(1141,8634062630277010899082),(1142,113812742193233),(1143,102816753819802),(1144,1135043461982617789),(1145,1918659564040838266886),(1146,32340684347767820887670790),(1147,128101225758776),(1148,481917598876090382),(1149,91816133935174),(1150,467996951341241270804879163528),(1151,9298140911124588765262),(1152,1974396),(1153,563016481592983602),(1154,8633913992245169733770),(1155,76170591763467142023053466),(1156,1058472370229600461),(1157,563016481593065532),(1158,463924642990972975),(1159,129207784136843),(1160,129207783759915),(1161,1058466322848465038),(1162,129207784038539),(1163,544997684231733304),(1164,76471457997153916479946886),(1165,6936818045460759527558),(1166,990912328639144083),(1167,103915594293390),(1168,96218677321870),(1169,8966176089445030813894),(1170,134706416476306),(1171,517972787932512298),(1172,186372858675272),(1173,1058466323049865370),(1174,563012083009683516),(1175,136351656902713),(1176,1085494518957596873),(1177,563012083009585200),(1178,114363102093451),(1179,123709890977992),(1180,1058469622188753101),(1181,85770296074299),(1182,34456525938062699905761286),(1183,120410617782426),(1184,1080963428250878096),(1185,10201784459),(1186,136351858401432),(1187,102261762416683),(1188,121510196502728),(1189,116005389664335),(1190,8486326530506415587462),(1191,136355885326525),(1192,1094477526070509718),(1193,1094477526070542490),(1194,119310837670022),(1195,508960090112655377),(1196,932353984919879819),(1197,1085481321395208337),(1198,1094498968963555482),(1199,1058466322915647686),(1200,2147696665),(1201,1094498968359362743),(1202,981884782043136070),(1203,100617461899411),(1204,563016481593032760),(1205,563003285842837578),(1206,27506161805062804009533446),(1207,127007620407462),(1208,1099011915513651410),(1209,8634067138824709456076),(1210,824256599686324359),(1211,34760565358550211042435099),(1212,563012083009732682),(1213,50583642390587),(1214,1094477526070321287),(1215,73448995856160252103032966),(1216,72844680538322124993282214),(1217,32437740740630),(1218,9150666050929377345592),(1219,3579069212449138884614),(1220,4612231016111888195632),(1221,563003285842771994),(1222,1013413832088191132),(1223,7674777888649368625296),(1224,900821639964467334),(1225,32039412254177976394006534),(1226,1139539913509396685),(1227,1121499123834757255),(1228,1099011914909311159),(1229,43432856961041),(1230,69823804520032289587585095),(1231,3691249690),(1232,56825306493165181198278796),(1233,1085494518957400233),(1234,544988886527975456),(1235,121502545149984),(1236,1035925232752582790),(1237,563003285641101341),(1238,100616656593031),(1239,563003285842886688),(1240,9187487469936544645264),(1241,534850549165912247018506551430),(1242,5906153527),(1243,8966176068551625236614),(1244,56221766037669437796352171),(1245,1058459725509836934),(1246,114363102478471),(1247,8302025743848535433361),(1248,1035943925054292115),(1249,1035942277397692616),(1250,1135041811372998836),(1251,599232499111769452597506064552),(1252,481935191867539503),(1253,544997684231815238),(1254,1022426524941164647),(1255,100617193595030),(1256,116010826260627),(1257,1040455771153162409),(1258,1121523315976364201),(1259,1121529913046130869),(1260,1040424433863508106),(1261,8966176093294126809288),(1262,1044962122311254216),(1263,1040455772629557383),(1264,8966135536155247419546),(1265,66527433261081),(1266,1121496923670519958),(1267,136354476007629),(1268,8671005666267071373512),(1269,124801549918278),(1270,9298276039463033012434),(1271,43985767317521),(1272,986403780672577675),(1273,3758546994),(1274,8707921672962785788108),(1275,563003285842821152),(1276,9298001285247925452954),(1277,98416425255046),(1278,43432856993809),(1279,8633918497494601515146),(1280,1053958323832209555),(1281,282267860410764114538807771142),(1282,68723436568605),(1283,1035948324778795213),(1284,50031470313501),(1285,8634058125577939419334),(1286,224851671465990),(1287,27447713802),(1288,224852275478538),(1289,3099408830539973672970),(1290,186368428949510),(1291,73448811145479500027363354),(1292,508950193568358414),(1293,62127709175825),(1294,66499000446331959605354546),(1295,9298240006267967611082),(1296,76171292834334579537576138),(1297,9298240006267967471818),(1298,792729753094414482),(1299,27506161805062803942424582),(1300,3357685767219580559378),(1301,36271648783040158756298792),(1302,8120844313),(1303,1058466873409667279),(1304,1745035281),(1305,37783101318056363772248104),(1306,563012083009781840),(1307,120960977551387),(1308,76171182131347190535807180),(1309,68725584314397),(1310,563013182521303119),(1311,508960090381549647),(1312,108807788399861599707005000),(1313,124802287943730),(1314,544999334170198057),(1315,563013732679901276),(1316,1089999768255258822),(1317,76171477315286115515269330),(1318,1094504467595583690),(1319,51132592922694),(1320,15089796983700009967634),(1321,12470512453669106647110),(1322,34458186293668466259525711),(1323,130305953980587),(1324,986374640459923590),(1325,99740291233318485568880710),(1326,4612194984015663063088),(1327,1053962173397221402),(1328,10469777441),(1329,4612231017211802509404),(1330,8892371075658583056529),(1331,1058470172011749515),(1332,127008761258150),(1333,842258351462817825),(1334,1139531114798792861),(1335,8929066404872709161106),(1336,8965964399368870273158),(1337,1058449279075721355),(1338,63475173277808086433841299),(1339,1089992070801293514),(1340,1090000317541212365),(1341,27506161805062804009574418),(1342,56630755082319),(1343,1139544311086096562),(1344,8929278090550621724846),(1345,8597196169225585631392),(1346,563012082808397901),(1347,563012082808250445),(1348,120960977158219),(1349,73148646149313139567640714),(1350,1094477526137757862),(1351,76170997623352613364146330),(1352,121510733349021),(1353,262471399174598938029111967814),(1354,563003285104230429),(1355,614090803558139179633424580776),(1356,8929061901822569136274),(1357,7718092819),(1358,1085496717980852429),(1359,1121523315976560841),(1360,68725986992208),(1361,1044962122311344334),(1362,136903761952921),(1363,990912328638898323),(1364,8929070911221921120426),(1365,6510133273),(1366,103912171069467),(1367,133055537414166),(1368,9335061428024181473313),(1369,65288746528717261354746001),(1370,6973693518111768363158),(1371,517970588104065103),(1372,8966176069101918019757),(1373,114363102224523),(1374,986403230916870298),(1375,10470162465),(1376,4612194984016132972623),(1377,53199119357155448965939336),(1378,76171255940846431783051471),(1379,517964540790112289),(1380,1058466323519627468),(1381,9150593950445862518816),(1382,1058462474557808840),(1383,8670987639222433071242),(1384,71031291808897980798419078),(1385,932325396946477190),(1386,224852275601422),(1387,986399382491603098),(1388,12027736551604634632264),(1389,66526963793952),(1390,1058470171206344843),(1391,1040445877025063113),(1392,76473708738656327737770163),(1393,3691249678),(1394,7674777839166848057359),(1395,9150666050924008046639),(1396,2434178864865948489930935166894132),(1397,309521281802277595749064212552),(1398,8966176086144348250251),(1399,1085496716705276043),(1400,1121529913046376658),(1401,1094495119531794579),(1402,1058460275534569670),(1403,50031738937376),(1404,851282596369686674),(1405,1094477525197996179),(1406,123709085573136),(1407,307045703955143722258691358792),(1408,1040445326933483655),(1409,990912328840200339),(1410,1094495670428213395),(1411,1044962121035997319),(1412,9150666051479267909830),(1413,8080367511959618453526),(1414,1067469673812541582),(1415,936862535436583047),(1416,63228026224662),(1417,63228026224710),(1418,72544182690003443488702478),(1419,1085463728873414795),(1420,1117024664621359281),(1421,37783396502006285545832488),(1422,74962367014719950362837190),(1423,116009685147786),(1424,68613440138143526198296711),(1425,1085496714557874315),(1426,6936818045462168944774),(1427,139100435456054),(1428,1058448728716075162),(1429,1094503917571096746),(1430,579421832554398342737652990090),(1431,563009333223710749),(1432,936862535503962251),(1433,851283145454321821),(1434,103916399558813),(1435,224854087524358),(1436,563000534983188533),(1437,222657211752454),(1438,123709890822301),(1439,102816485294234),(1440,1139531114798727325),(1441,133605831155925),(1442,1040428282691068039),(1443,1058449279075868826),(1444,1094503917571219669),(1445,932356186829086859),(1446,119861331779730),(1447,8486322025257252274310),(1448,32039412254177976394047494),(1449,896312544523829383),(1450,120960977551507),(1451,2147688462),(1452,1044962122311000233),(1453,71032730812578761746538634),(1454,1094478076094660755),(1455,134156727279763),(1456,8597218666330316988586),(1457,8966176092743431471308),(1458,1121529913046163637),(1459,1040428282691272873),(1460,103366643761299),(1461,544755278406032920444406988938),(1462,50029926785038),(1463,1040448076048335047),(1464,85222285762694),(1465,1139531116342476954),(1466,127008761233447),(1467,114363102445643),(1468,76170591286032248228020298),(1469,15032655897),(1470,1135011021960126620),(1471,986402131404865678),(1472,8966135548799832473746),(1473,563013732276854829),(1474,23575750664013640577925126),(1475,1040432681274695830),(1476,8523413684433464967302),(1477,65289410746611903719719060),(1478,72544072514005389804699687),(1479,31131758528153741401669642),(1480,71031844949965777588690970),(1481,72543814313632103021019278),(1482,517946396499173414),(1483,76171182131347188388020378),(1484,127008760782983),(1485,1040455769877831815),(1486,1089991519904424075),(1487,113808983597131),(1488,1089991519904153746),(1489,8634062628076712550547),(1490,4611951761045328355370),(1491,30829600828698431366184966),(1492,126458401448070),(1493,129207784546474),(1494,113259361722383),(1495,56630218186766),(1496,508963937799503889),(1497,43433863675926),(1498,1135026959375073312),(1499,5906251831),(1500,15033565217),(1501,1085496717980573866),(1502,8265078190510791786529),(1503,508960089509019662),(1504,131955220553809),(1505,927803652893900897),(1506,13824811023),(1507,17531121683048928624328710),(1508,846779546095444138),(1509,842272098110234792),(1510,824256600088977543),(1511,76171477315281164491440278),(1512,986399381686542483),(1513,8523328107792261324935),(1514,1040455772562309254),(1515,1094503917571063974),(1516,15435685959),(1517,1094503917638443174),(1518,102816753819818),(1519,101716571013289),(1520,127008760971335),(1521,6899906540717217112215),(1522,121510666330258),(1523,6862977020473640075402),(1524,1139539913509134509),(1525,1139539913509036205),(1526,842269349196808334),(1527,8080583716078418067488),(1528,833266548525547670),(1529,2535600816404521170138761018073132),(1530,73146948904731627220058258),(1531,1035941176207409234),(1532,8634112154473641828406),(1533,3357681263619953197062),(1534,1139513522210095274),(1535,1058470170803527855),(1536,134154512908402),(1537,1135028616763613340),(1538,1040445325188653191),(1539,1040455770549117063),(1540,792729753027223687),(1541,6494042137350181625991),(1542,788223404620783751),(1543,96768768532615),(1544,1058466322848104590),(1545,1058466873409249419),(1546,508960090381475872),(1547,1135037413930401981),(1548,1053944579802652841),(1549,544997684567400496),(1550,43434400546833),(1551,8117553796211801292946),(1552,481935743771074586),(1553,132505379938449),(1554,990912328639144093),(1555,486447590205251631),(1556,1121523315976298665),(1557,5030631863957386563715866889134251),(1558,8966135553748842905754),(1559,8043735295270669844679),(1560,1121524412602171542),(1561,981901830581215370),(1562,1058466322915647630),(1563,1013423729169260689),(1564,1117019166458962054),(1565,1117024664621293736),(1566,8265132240304329556001),(1567,927825092632322126),(1568,96768768655499),(1569,8929061902373466046630),(1570,128104850071694),(1571,1085481321395085451),(1572,8634058125027780444298),(1573,102816485187731),(1574,6936818041062713122950),(1575,9298167934925336166493),(1576,8855364996965891448886),(1577,66498484158208914712928410),(1578,932341891634372743),(1579,986391134678147211),(1580,1040455772226789511),(1581,75263159357832243644145800),(1582,8966176086144348250259),(1583,9298276039463032750258),(1584,73146875099735434166681735),(1585,1044962118284271751),(1586,120410617364573),(1587,517972787999858726),(1588,128106460790951),(1589,8744810635517526139046),(1590,9150666051477992497287),(1591,224308023345251),(1592,103916131229846),(1593,119857237205085),(1594,1135033563760001095),(1595,133605830647955),(1596,563012083009732650),(1597,1134969235685785642),(1598,579425459663898580501503492230),(1599,96768768565387),(1600,9150666051479267508390),(1601,1040432130981437511),(1602,2103172047373022330904),(1603,9298276032309361516649),(1604,1058472370967634059),(1605,8707921672960638042284),(1606,56630352404535),(1607,1053967119656853683),(1608,76171182140359338062487722),(1609,2039904),(1610,1058472370161959051),(1611,8634098664021563957402),(1612,8929233057845164572694),(1613,70730204155713530599227418),(1614,481939042305957930),(1615,1058449279075876910),(1616,981870491076845706),(1617,1058442681200779430),(1618,132503232192687),(1619,76171477315281164759916679),(1620,842273747646120104),(1621,9150404784419448447030),(1622,71032730812568866141888668),(1623,544999334170386488),(1624,500184299868763656465291255862),(1625,1842002486312017934),(1626,990912328102273181),(1627,8117553765418361544718),(1628,73450914497707145518538886),(1629,6899906535768945041562),(1630,1085463728873414798),(1631,8670811983992216232071),(1632,109413756493959),(1633,1094477526137757831),(1634,6899911046515666509959),(1635,8855085742453584158767),(1636,544998782937538582),(1637,114912588849222),(1638,101167351849095),(1639,134698295296056),(1640,824254950485975175),(1641,100616656707630),(1642,1139531116342124698),(1643,9298240006267967250602),(1644,120410617364555),(1645,1040432681274720431),(1646,623988277582909994478114914452),(1647,8523238036351483216022),(1648,544997684231815206),(1649,8080516174183870578843),(1650,8671005662968268054728),(1651,309521584107542003044846043176),(1652,66524144779289),(1653,517946396499173398),(1654,842274846889312426),(1655,136901614297260),(1656,1139513522210095258),(1657,9003105611335123452051),(1658,9150666050929377591448),(1659,544999332492271641),(1660,828762948898177171),(1661,70729798237272470224715911),(1662,981886983817396246),(1663,123155504037921),(1664,9335146978822566682758),(1665,43435675926575),(1666,6899915548466227757198),(1667,3758546982),(1668,1139544311555645621),(1669,1040455770481967273),(1670,9298253512116429856951),(1671,1135036313881682090),(1672,56631425966121),(1673,842268247806033966),(1674,1819518574713471015),(1675,1008919572671488015),(1676,41875225666782004071175515186278834237),(1677,8633913992243559088167),(1678,1058470170803470504),(1679,71032878224385271357874344),(1680,8670987648018525937810),(1681,4612194984015730008111),(1682,594274089419844137426158207116),(1683,1099011913835569335),(1684,792729753027199111),(1685,25840670949393),(1686,409860004838113297),(1687,1824026575072108616),(1688,9335110967618539217053),(1689,9298240006267967332527),(1690,1013430876397371481),(1691,1094498968963342483),(1692,1837537373954220104),(1693,1135036313881665675),(1694,1121523313090437255),(1695,6863017558368784269427),(1696,222109000056931),(1697,1040455772629491847),(1698,1085494518957334697),(1699,10847144907794660253719),(1700,74962256293718159898493070),(1701,9150666051479267631279),(1702,76171182126832587670929450),(1703,517972787932651570),(1704,55616380669045303061651592),(1705,833266548458487961),(1706,114363102445583),(1707,1094495670428459155),(1708,1040445877024596103),(1709,508966138500849741),(1710,113259563843727),(1711,932341891634380939),(1712,1058466873409659027),(1713,1040455772562309263),(1714,70729798237268071574225031),(1715,623994323983093688972834766890),(1716,1058472370161983627),(1717,1058466322915647623),(1718,93469629595694),(1719,1099011914439549075),(1720,213858971246598),(1721,9187573052624927580329),(1722,1094498968896159890),(1723,436899746691678225),(1724,91812912316438),(1725,1035951624051876045),(1726,4612194978517701885969),(1727,213858702778378),(1728,1013429227197423769),(1729,162181455118376),(1730,517946946456313882),(1731,13060808272824979218470),(1732,563012083009781808),(1733,2176950012070290743302),(1734,544988887400439881),(1735,481918149437308975),(1736,222654258888719),(1737,8965680623108684742715),(1738,8966176092742692946054),(1739,932341341542989970),(1740,1062978718233125037),(1741,129206173704365),(1742,72845455256526777952116878),(1743,1040432681274704047),(1744,1089999768119722022),(1745,132506587684998),(1746,65289410679054060817121425),(1747,1139544311555612853),(1748,936862535235256395),(1749,103916131229862),(1750,8929061902373466005673),(1751,65288746582760457151651976),(1752,8929264587446643253417),(1753,65289705903524282327285908),(1754,563016480385097760),(1755,14160691255),(1756,932341891634348167),(1757,932341341274300465),(1758,3288653839),(1759,932356183070220359),(1760,1089991520239968395),(1761,563013731606028348),(1762,1058448728715903022),(1763,76170997447705630625464474),(1764,113252852039702),(1765,113261374865430),(1766,932341341542989959),(1767,1049431081818857606),(1768,1121523314097250473),(1769,62868754850967482184458329),(1770,10201342041),(1771,1058442131310518414),(1772,581901641567992283501677453446),(1773,1085496717980688557),(1774,126449206550542),(1775,824254950418817166),(1776,436899747497205792),(1777,139100906021032),(1778,463901001410535438),(1779,132503232192657),(1780,508960090113040416),(1781,981853444753719328),(1782,9298140877039728304144),(1783,91812375379982),(1784,8929264565456276480169),(1785,119858981978135),(1786,43433863626774),(1787,297137952068360558589661208616),(1788,436899196801646618),(1789,76472675437228434505547921),(1790,119857237680263),(1791,134702188298408),(1792,119859250946183),(1793,76169041687463665823301664),(1794,981886985562406939),(1795,542280306423910036403689472138),(1796,1085468127255666827),(1797,8966171583096624423118),(1798,55617266144289887205113992),(1799,1085468127255675049),(1800,14352080357984647831590),(1801,65288783476248604570755222),(1802,65288783413198209518993543),(1803,1134969235685638192),(1804,132497661468763),(1805,8634098644228005576842),(1806,9298240005718076661856),(1807,126456051843095),(1808,75263491412736369298186390),(1809,69520577260728968090386566),(1810,623995533241026763870011367643),(1811,1008903635055517729),(1812,563016481593114706),(1813,98409981984790),(1814,990912328102002771),(1815,72544219934816898037104779),(1816,8965941876968122966063),(1817,2176945510119796596750),(1818,58829979664395),(1819,98967926169768),(1820,4243233079294842822703),(1821,4243192539749491818523),(1822,123155772473377),(1823,65288156192370657376403591),(1824,1058472370162229387),(1825,436899195593809937),(1826,10201341985),(1827,15053106167432635605024),(1828,53331682918425),(1829,1094503917571096749),(1830,837748699420811279),(1831,463901001343385614),(1832,9298240005716868702286),(1833,76171182126832587268276284),(1834,13355384914),(1835,71032730817082911062605962),(1836,307045703955184262902547415072),(1837,1058472371437559947),(1838,1103450635766685788),(1839,66499000698579723998519450),(1840,435807790716356108556700885127),(1841,1058470170803527819),(1842,14905478146905801613352),(1843,85219869425755),(1844,481935193277063182),(1845,121504155836448),(1846,15436726343),(1847,4464630041924447559759),(1848,1040455771018895529),(1849,986402131471908998),(1850,72544183234957690970783804),(1851,1843312),(1852,8855328947281171587153),(1853,481918149437284378),(1854,842269349062525062),(1855,4243233067748024541226),(1856,62128917250065),(1857,508963388043436046),(1858,842273747645841542),(1859,74962256293718160435437736),(1860,6936818041062511763590),(1861,1085484072322023622),(1862,508963389251903502),(1863,1135026960985759776),(1864,515044717463179285298995609736),(1865,69520134529876093897367686),(1866,113252852121638),(1867,138548934877277),(1868,824251650273296430),(1869,13060817284972170494034),(1870,73450877631245545411035336),(1871,8671010166567827783815),(1872,1080990362527006776),(1873,126451421143057),(1874,986391133134340230),(1875,128104447197230),(1876,1058470171273437386),(1877,14630215707),(1878,50583642456123),(1879,544992183451983894),(1880,8855419053355559501905),(1881,4612194984015730270287),(1882,1116992773346967574),(1883,15033663521),(1884,1085463728604979342),(1885,788210208870621318),(1886,1035941176207073322),(1887,8965964399368870363290),(1888,73450877460084016599351430),(1889,8633859946850014077069),(1890,1974368),(1891,8670879544034477555811),(1892,1094478076094898315),(1893,9335147005211651268781),(1894,85771570855950),(1895,96768432914478),(1896,1677860878),(1897,75264598406563865749192872),(1898,9663946777),(1899,96766553079847),(1900,74962367014719948685115463),(1901,1058448728111824942),(1902,8486322025807343861928),(1903,66496823744058005491163275),(1904,8560329672979988996110),(1905,508955691529609264),(1906,508960089374588960),(1907,43985767284783),(1908,995399429887238251),(1909,32437740740622),(1910,8080516178031825715357),(1911,8929061901823307538601),(1912,28110587807869520008265734),(1913,256731570193645609),(1914,66526963794000),(1915,4239479217460481894408915371786376),(1916,481917599077490714),(1917,279803767100653159093612191758),(1918,1058466323519627465),(1919,65287787225962336526409864),(1920,8670811988390866698375),(1921,119854485667862),(1922,9150427335406357004440),(1923,8966158051953823932563),(1924,10200817681),(1925,1094503917570711699),(1926,74962256293718160569720998),(1927,8634112156672665083962),(1928,138546586230899),(1929,1121529911972405426),(1930,729113),(1931,3948067134974747607087),(1932,1040455772025577647),(1933,126449139400718),(1934,63228093358106),(1935,2072688),(1936,63228026109978),(1937,136901614051382),(1938,132503030800430),(1939,95660733153294),(1940,136901614207129),(1941,1139513521673158810),(1942,111608148484122),(1943,1094503911664967712),(1944,59927343505434),(1945,15033630753),(1946,1053944579802603566),(1947,9596829718),(1948,9596829722),(1949,10402136086),(1950,68010231800574262264266785),(1951,1058444880224018600),(1952,57181517660233),(1953,73448811145478948190920730),(1954,373842204747317262),(1955,63779392675890),(1956,409872651369267222),(1957,1040432681274490926),(1958,62870636662092568835793031),(1959,126457460940814),(1960,563013732679901244),(1961,8523382166934332252302),(1962,1089987120515678387),(1963,508960090381090833),(1964,4243197043349052088346),(1965,1040445325121503367),(1966,486447589735653418),(1967,8670960626971792859293),(1968,111605799575566),(1969,995409880751382726),(1970,1035894442332799046),(1971,224306882355276),(1972,56630755057686),(1973,563016481593196636),(1974,68010194893580810635042830),(1975,1747465378990456861),(1976,522480785875066962),(1977,8523413676186657964167),(1978,85765866651662),(1979,330793511283612806796952575281445092990990),(1980,133055537446986),(1981,1094503916832415879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563651,get4 s2563651 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563651 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44409f8f230fd9 0x29f427784f109f2 0x3df619f81ce9e47 0x2ef41ef80330566) (w 0x6140c0845d1782 0x3c6c1f28539175e 0x1f7c3f181a70fca 0x16145d741818ad6)) (q (w 0x6043dd811109da 0x39b47bd8f23093a 0x3adc799808b0fbe 0x69c7bb87e31772) (w 0x2f5c3f287191e5e 0x8c012801b004e 0x29620c0c071000e 0x2214594418580a2))) (q (q (w 0x1f7c0388f1a87bf 0x61429c83e51256 0x28447b347198302 0x2ebc53e845f0b0a) (w 0x1f8c01e80710fbe 0x16242378aea94b3 0x2b8c3dd833b0b16 0x1dfc5dc860d0c22)) (q (w 0x1f8c3f78a59010e 0x14ec2b1856d0782 0x14c02a8c1315ae 0x1c6424e84b30016) (w 0x60432a8071030a 0x3bac3e641858b52 0x1c6601b893688df 0x3bac55f8eb71e7a)))) (q (q (q (w 0x69407d81030f22 0x1f3252cc7a30292 0x15429a8a591912 0x6142d480710012) (w 0x14e47a787de94b3 0x296400584b31256 0x29662d4818100e2 0x22547b687190271)) (q (w 0x69c75b81a91272 0x1c43ef809508de 0x2e2c49b446f8f46 0x6a44918939112a) (w 0x3bac42a81a71d6e 0x36c07087cd08de 0x14400584b302ca 0x1c40c287a314b2))) (q (q (w 0x4446bc40db8302 0x1eec5ea82bf030b 0x3c2c42b892b0ce6 0x168448a800b0966) (w 0x36e0c080db0fca 0x3c6a237c5630351 0x1c663f087e707da 0x248e24584890869)) (q (w 0x373a52cc5cb1c71 0x263c5eb4b29843e 0x2e2e0b783b31416 0x11143f383e51441) (w 0x2ef603a846b1cd2 0x2c59480ef0271 0x244525884d163e 0x282c5c58bd70816))))) (q (q (q (q (w 0x22ac1d9845308b2 0x22543bf8bbd0fbe 0x2e2e6cb87b69653 0x16cc57d81d103b6) (w 0x12744f685970c0a 0x149429087cd0286 0x287a5dec3e512f6 0x14ec5de8453139a)) (q (w 0x1da24e6c7ed0b96 0x27342d187e71cba 0x1fbc29d87df1156 0x1e445948ea30fca) (w 0x69c3bf8b3d035e 0x15c437087e90f76 0x158c3f0856f0ae6 0x16522b8cabf1772))) (q (q (w 0x1f822b9c50f0906 0x1c40a189cd9822 0x444571819f1086 0x16fc3598b089653) (w 0x2d241ee83a2977b 0x2d2674b858a87bb 0x1f846bcc5411de9 0x2ca659487cc9b9f)) (q (w 0x21fa72ec87f0fd9 0x2ee472e4e6988ba 0x1b84751c7e308ba 0x39a43f64f238dba) (w 0x3cbe37087e30dba 0xc2426589691801 0x4e40e7832f0636 0x39841dc8137005e)))) (q (q (q (w 0xc46048c0f0112 0xc6e07a87ed168a 0xee62578a91154d 0x308c75b845d1b9e) (w 0x1fbc37087e30fda 0x3c8c24a86dd0db2 0x2c2488dce9cc3 0x3adc799831b1cc2)) (q (w 0x1fbc328845d034e 0x1b743f684f90db2 0x125424686e10fc6 0x13e42c68f231846) (w 0x1b843f186dd0fda 0xc471f431b88ba 0x373c1dc88a09b9f 0x171455e852f0996))) (q (q (w 0x11141d28e6d07ca 0x35e43f085671dce 0x2f1475b8f3301ea 0x1f7c0d387e308ba) (w 0x192c24684951846 0x1fbc36e87ed0dc2 0x2ee418d87b70db2 0x392218dcf2f0dc2)) (q (w 0x1f8c08b87911e66 0x22865bd8e488c97 0x1fbc31f86d710b9 0x7444bc85f90b66) (w 0xc43f2802f0b32 0xf94450879117a6 0x22c3f4864b0fc6 0x37ec654836c9143)))))) (q (q (q (q (q (w 0x31cc0f587cd0376 0x50c0ab8aad0a76 0xc42938521005e 0x25ac28d87ef0f22) (w 0x1f9c20387e10946 0x192c3f183e51142 0x1234245808b0fd6 0x22c22d845908ba)) (q (w 0x3dc3c8464b8016 0x13a427784f10206 0x30d41d187e10946 0x23d207bc7eb108e) (w 0x368449381d51536 0x1fac17780f70fce 0x379c32940f78fca 0x16c42fc85c90c22))) (q (q (w 0x3d477f41d58b32 0x40c0a587910f46 0x2c4c277852709e2 0xe8c450c7e10946) (w 0x7543f38847186a 0xf9475c87b701ee 0x1fac006848d137a 0x228207bc08b0fca)) (q (w 0x22c4de8c3507ca 0x1b447be41d58fd6 0x181c268862f027a 0xe8c5628ac90ad2) (w 0x13e44f287ec827b 0x4f43f08b131143 0x112c3f18aab0f22 0x211c1d181d50916)))) (q (q (q (w 0x3dc04585a50fd6 0xed401680210056 0x13b209ec3a5076e 0xd1c3c881031e2a) (w 0x16644e587ed0656 0x3dc3f4813d0fce 0xb4010802b0fca 0x192c1d283b7076a)) (q (w 0x30b207bc7eb0016 0x50c71887e11af6 0x24142d187b71df2 0x10e40db87cd0be6) (w 0x25ea09ec32d057e 0x1fbc3f686ad1ba6 0x1b6c36f88cd0fc2 0xcbc09e87e7080e))) (q (q (w 0xf941da802b0656 0x6dc3e689bd08b2 0x122c47087e50872 0x7ea09ec08b0fc6) (w 0x238409e81f103d6 0x4f604587e30916 0x1fb41a3868b0d6d 0x1fb20eac4f109f2)) (q (w 0x754552832f1d42 0x3d42f68139026e 0x2f4c08b8031135a 0x15fc0d38f331d6e) (w 0x26b42f681d48c97 0x75678a879117a6 0x7560ea864b0b19 0x217a325ca9110a9))))) (q (q (q (q (w 0x1234243848103aa 0x3a820eac00b08ba 0xd1c4c587ed1202 0x55c28d87911142) (w 0x6dc3e68ce50fc2 0x23841da89bd07ca 0xb4195832f0872 0x4f40ea84590056)) (q (w 0x279607b800b0116 0x25743db81431df1 0x1f9c2d18413120a 0x6dc3e683a113ca) (w 0xafc4de88e10872 0x1164015802d065a 0x22c07b813d03aa 0x38c43db49e58016))) (q (q (w 0xfec3f389050fc2 0xcb44f283a307fa 0x11641da802d0056 0x6dc09e81d5137a) (w 0x2c045843901ee 0x12b4325816881ef 0x149a09ec39f1822 0x1fba0b4c4a302ae)) (q (w 0x10d4499885d0dae 0x75622e831b0fd2 0x192e3f484351265 0x27963f3822d1081) (w 0x3ec08b8f090345 0x3be41bb8d8a9557 0x1b6415f87ef1b1e 0xa745558299065a)))) (q (q (q (w 0x27943f4807310fa 0xa663f387cd001a 0x7dc0f581d503f5 0x1f9c3bf82750532) (w 0x75467d87b683ab 0xcfc71b41d58016 0xafc08b89750646 0x88c51883610f22)) (q (w 0x24414987cd0efe 0x7ee00581f11b9a 0x7ec0a181571399 0x7543e6800b0122) (w 0x1834111884083f7 0x1fa421a86450c22 0x101c4de845d0636 0x34b214cc7b70efe))) (q (q (w 0x1dfc32388cd1772 0x1fa421a87e10f9a 0x1aec427429d8fca 0x1fb43f786431ba6) (w 0x1b7c36d88cd0a4a 0x11dc4de87e307ca 0x1dfc3f2829d08ba 0x10d43e687e102ae)) (q (w 0xedc5eb429d8fd2 0x2a6214ec29d03ee 0xf9422d802d0056 0xa743f584a30a4e) (w 0xa763e687e102ae 0x1f8a4e6c31b11c1 0x1dfc14e86e11c86 0xa763f087b70f9a))))))) (q (q (q (q (q (q (w 0x8c01281811531 0x7540fd8299053a 0x244460d41d58016 0x1dfc3f484351082) (w 0x35e427c862283f7 0x1b8436c87e30fde 0x1edc2f981fb0c7a 0x1e4428d87e283f7)) (q (w 0x1fb402683470dbe 0x1fac3f285a503f6 0x7ee0128439036e 0xcb42cb82bf0cc5) (w 0x8c01281fb0ff6 0x6dc3f584a30016 0x191a0fdc43903aa 0x172422e87e9086a))) (q (q (w 0xa6658388e1139a 0x1b7c28184f11625 0x11dc22c87e3074a 0x1fba14ec7e108ba) (w 0x1b5c3f18bb913ee 0x1dfc14e885d0dbe 0x10d43f487e50fc2 0xa7621c81b70fd6)) (q (w 0x25ac2a383c908f1 0xe943f785211626 0x26f422c86d907ca 0x18f421c84a308ba) (w 0x2ee470c858a88f3 0x12f423c8ec50afe 0xa742428a9d0746 0x1fac0fd82990b4a)))) (q (q (q (w 0x2c21c87b7036e 0x7ee3f080f703aa 0x34aa14cc0911e01 0xa760a18163157e) (w 0x7ec20381b71742 0x2c21c82990f6e 0x7ee07b81d50efe 0x224a14cc29d0efd)) (q (w 0xe4c2c48b8f0cfa 0x129c0d184e709c6 0x158c55f429d8a76 0x1cc28b829d1772) (w 0x1274113822f0a66 0xf9433184d5124e 0xa644ff8ba1057e 0x277c3f285990efe))) (q (q (w 0x6dc3f5800b0b4e 0x10e407b81d50f6e 0x69214cc1fb0fce 0x38d439180d30212) (w 0x128c32e82f500e6 0x166414c831f0fc2 0x1fac2d389df0fca 0xc4421c87b7036e)) (q (w 0xd443bf800b001a 0x7ec3f380f703aa 0x33c43984ee8533 0x249c1f283f30e46) (w 0x1fac2d389df0fca 0x1f9c1a8800d0622 0x10e40db82f50fc2 0x7c46e682230122))))) (q (q (q (q (w 0x11e621c81b6853b 0x11e42d389df063d 0x3dc43f2429d853a 0x1f9c3f585a713be) (w 0x11e43f584a3053a 0xcfc682429d8fc2 0xac51883230f22 0x2e8422d814306d2)) (q (w 0x277c3f2892707ca 0xa740db87eb0b4e 0x2440f88dcd0446 0x7540fd87e70532) (w 0x10e400580f70efe 0xa66265813883ab 0x204c40888d316f1 0x197c2518744853b))) (q (q (w 0x1b7c5dc44798cc6 0x188e03987888a07 0x203a3a2c58d1931 0x32a23c4c82110fe) (w 0x1fee195832d043a 0x204e002800703a9 0x31821fec3fd159d 0x8c3734873800e)) (q (w 0x244619f8e0c8dcf 0x9c214cc4d10531 0x258c6ba80e901ca 0x384495496b85c6) (w 0x23c74949bd81ca 0x10c432949cd800a 0xaac1474431885a 0x3de24f2c1f1046e)))) (q (q (q (w 0x70444a85950a76 0x263e36f898f128a 0x26c0f985eb077d 0x114447b83e2877f) (w 0x19c43f58677077e 0x37c19685391d22 0xcbc44580070012 0x1fb460188d511a2)) (q (w 0x4fc18380f90fde 0x1b7c55985950272 0x1b8428780370db6 0x3adc0d3839d073e) (w 0x263a1dfcabf0352 0x1c196894d1182 0xf8c170813287c7 0xe8c50584db0276))) (q (q (w 0xf944a48427011a 0x24dc29d8453110e 0x259c0e783bf0b2a 0x69c0d48abf1566) (w 0xafc48141339d6e 0x109e73380ec87c7 0x21943f584a307c6 0x1b6c3f784cd09b6)) (q (w 0x1f8436f87ed0a76 0x69c75b8595126e 0x1c1df8133077a 0xc9c0978426899b) (w 0x1fac25a84a307c6 0x6a475b86db0fde 0x1da2097c7e10a76 0x32409782e510c6)))))) (q (q (q (q (q (w 0x13341d1869b0866 0x259c3f68133077a 0x69c2ca86df126e 0x1bc36d8007077e) (w 0x4be0d48eb7157e 0x10cc0648135064d 0x69c172812f112a 0x2afc03781150916)) (q (w 0x5b2099c1a91d6e 0x4d41f180ed0c62 0x1f8406484a30262 0x24dc21984b50fda) (w 0xefc44a850b0a22 0x45424581a7025e 0x3adc36d87ef00de 0x4cc3f58abf0352))) (q (q (w 0x5b658987e08267 0x2f3a1f1c7eb0e7e 0xef41f182e510c6 0x1c36d8115074a) (w 0x271a1f1ceb70352 0x17c443086311492 0x2340648035026a 0x114c4438af50856)) (q (w 0x1444370896707c6 0xefc09984f1112a 0x69c08a806f025e 0x2afc75b848b0352) (w 0x19455d805c825f 0x176043893507fe 0x22c018806f018d 0x13c22b40658916)))) (q (q (q (w 0x3dc043806f018a 0x3adc0d3848b025e 0x1eda07bcabf0352 0x1b7c75b412f8112) (w 0x4d62cc8c788267 0x13ba1dfcc0f0f6d 0x72c4a043e38222 0x1b3402c836e87ff)) (q (w 0x2b8a213c8bf1656 0x19342e0442b80e2 0x10ce0fa8b990526 0x3522266c0291735) (w 0xcaa26dcb9903ea 0x3202288c1f71e1a 0x17c22f5c5c1043a 0x1ab210fc3e1043e))) (q (q (w 0x3ada431c5c50b92 0x1b8475b48658db6 0x21ce08b887291a3 0x350246acc910c11) (w 0x8b443e886d1b22 0x3644727859c91ef 0xa7c37681c70e1a 0x8b469188f70536)) (q (w 0x1d6433d8e9a91ef 0xfbc1f686f112da 0x250616c8d748cf7 0xa2603882891dc1) (w 0x395a4a4c4f91355 0x2b940d1498f8af6 0x28c62b68cb4938f 0x5440cf80d10a4d))))) (q (q (q (q (w 0xeb427c84ec9493 0xa4011886a95cb 0xd9627f836496f3 0xc3e0798349061d) (w 0x2e6e25281091e91 0x37a423384e5088d 0x300e17e88b097a7 0x30b622d805b11c9)) (q (w 0xef4433805b1891 0x7c40f9833a98c3 0xa4c63484589923 0x86410685c498d3) (w 0x32660fa8cbe841b 0xf6a65fc26719d9 0x2f740e74ce58e96 0x26041c882ab19b6))) (q (q (w 0xdaa67dc1f3051e 0x7cc1478cdb197e 0xf9450d877e997f 0x1346768d9b0552) (w 0x1f7c32f86770fda 0x32fc15f82e11b2e 0xa3c35c8d330b2e 0x91467d87e903e6)) (q (w 0xf9450c877e9437 0x8546548d9b0552 0x1f7c147886b00e2 0x1fa40f982e11b2e) (w 0x266a50cc24519f6 0x1fbc1c4877f157e 0x2c50d8b47010a 0x2e1c66680fb17c6)))) (q (q (q (w 0x365c3f587df1432 0x7cc43582e105c6 0x28661228cbf048a 0x18346cd86490579) (w 0x336c5ef81f3051e 0x286e4648055010a 0x2a144c5c90511 0x21a43f04a1b9436)) (q (w 0x2540d789bd17c7 0x2403882a90efe 0x6340d481a2997f 0x24ac04a80ab016a) (w 0x1fb433884ff155e 0x73c1a083091b56 0x45406c8791197e 0x2dc450d800901ca))) (q (q (w 0x23241478bdf00e2 0x336c50c87cd03e6 0x14e2055c8b101f6 0x7cc4958bd50c0a) (w 0x91c00580e101ca 0x2aba05ac8b10156 0x3ec05a8f151182 0x2c08a879101ca)) (q (w 0x2ae45880ab048e 0x172467789e30fd9 0x45c5f385c50f22 0x2ac002802b0046) (w 0x7cc4588cdb065e 0x1d455540ab9432 0x1bb205ac2b10efe 0x35c4321835b04be)))))))) (q (q (q (q (q (q (q (w 0xce405a87e906c2 0x171411185c90d5a 0xac66887df052e 0x7ec177800d181e) (w 0x7cc1768a990016 0x286405582bf0f9a 0x14dc2378b7a816b 0x2c4403887e116ae)) (q (w 0x273c5ef86050526 0x38c621834f13a6 0x7cc16b80e701d6 0x4843f580ab1432) (w 0x250c05a40d98206 0x28640f980d91532 0x191a05ac69d0242 0x36614b846b0512))) (q (q (w 0x1f7c4958103155d 0xaa43f4877f01b2 0x8ec5f3828f194a 0x3ac6218345039e) (w 0x7cc00482d701ce 0x2d43f68a190156 0xd6c35e865e83f7 0xd8459b86870c86)) (q (w 0x171c11185c90b2e 0x340158cd10b8a 0x1fa471782970016 0xbbc1a086dd1b3e) (w 0xbb454c81cb039a 0x16a405a87ed03f6 0xafc3e685f303e6 0x3c5450c87eb0156)))) (q (q (q (w 0x1f842518662816b 0x1dfc06c87df1256 0x17ac46482a90b2e 0x38dc0e783470fd2) (w 0x39c0758c43194a 0x2ac15f81f305ae 0x1edc50c8eef0fd6 0x1fbc2cb82b681b3)) (q (w 0x1b7436c8bd50fda 0x73419f8e2f1bb2 0x3bbc06c82ed0016 0x1fac05582bf03e6) (w 0x286405a879110e6 0xd0c79f40d98f6e 0x3646cf828f05fa 0x2ac0f980b50f22))) (q (q (w 0x8744bf40b58f6e 0x7cc6cf828f180e 0x73c13588be81b3 0xb6406c82191c6e) (w 0x2ac0f98bdb0b42 0x5b2055c7b7016a 0x11443f188a10a72 0x17ac78c83a50dc2)) (q (w 0xd3c5ea8d9f03e6 0x169c5cc87eb03e6 0x1edc6cf82fd0156 0x2f5205ac0eb01ce) (w 0x7ee3db816d83e6 0x7ec0468ed10efd 0x1c405a83470f22 0x367c05585a71732))))) (q (q (q (q (w 0x2e6400589fb0f6e 0x169c6d8828700a6 0x2cc205ac7b70156 0x17740b6864708ba) (w 0x17242d483110d3a 0xa5c05585a7112e 0x143db81f30526 0x6be0d7899a82db)) (q (w 0x3204327845717a9 0x2414002805b02da 0x7cc6d880b50526 0x1edc05585a7112e) (w 0x31347388c0e816b 0xd8c1b48ca90ff6 0x225c0f980b5046e 0x2d63db80ab0b4e))) (q (q (w 0x2f2c0058dab1d11 0x4544a2416d8486 0x1f7a0fdc2510016 0x1dfc22b8791035e) (w 0xac43278053067e 0x7ec620805b1c6e 0x5b407d88970bd6 0x22c466d802b13a6)) (q (w 0x2ac2d38f19016a 0x3b52029c7b703e6 0x2f540b6c1a3011a 0x1e4471b829300e2) (w 0x3ec0f983470682 0x274c78c88b10056 0x2ac2d380b519b6 0x2f52029c0530f6e)))) (q (q (q (w 0x169c7b988c9011e 0x1edc0f980530156 0x6be7688790816b 0x2d4005825f822a) (w 0xa3c64082b10efe 0x169c7b98d0b03e6 0x14c46480710156 0x5b43c840b58f6e)) (q (w 0x1c40f9811517aa 0x9b43bf416d81f6 0x2c04780850fbe 0x2d434e85dd02da) (w 0x3c641d285a90622 0x1c405585a71ee6 0x2d63db80531192 0x17ac3bf8347035d))) (q (q (w 0xbf40e78ca50552 0x1c405a8b871162 0x14c464828f1a16 0x2ac3db81f30b4e) (w 0xb9412f88b080a7 0x14c048808f0016 0x320c27640b58f6e 0x6be19f894282db)) (q (w 0x25462082ab039e 0xfa439c425f8046 0x17fc59b84fd09ea 0x165c00683610d5a) (w 0xa3c06c822312fe 0x1f3415f82fd194a 0x87412f89511162 0x1f7c05587e70b92)))))) (q (q (q (q (q (w 0x7cc029877f016a 0x36619787ed0f6e 0xb6419f89431161 0x382462082ab039e) (w 0x3644638027012a 0x2d43db81f300a6 0xb6465240958efe 0x25206cccdb1b3e)) (q (w 0x14c3db80d90dba 0x1b6c77a87e2812b 0x1b5436b853b0fda 0x199c1318c790fde) (w 0x22c42cb8c6b0f32 0x2c6078c0712fa 0x7cc1478c410446 0x14c05587e70f6e))) (q (q (w 0x17245d8425f8fd2 0x9b2131c77f0fd2 0x98c463826b874a 0x2543f487b7052e) (w 0x98e3bf80b50fbe 0x2c0e6897d04a1 0x98c1478c4104be 0x7cc0298d5d0156)) (q (w 0x2543f4846b0f6e 0x2563bf80b50fbe 0x1fb435b84f112ad 0x1f8c23b8bb910fe) (w 0x117470b40b58efe 0x1f7c05a8abb0db6 0x33044fd866704d6 0x86410a88c719b6)))) (q (q (q (w 0x1fa415e8e71139e 0x1dfc02980ab0fce 0xa4c14b88c904c2 0x2d63db81f3012a) (w 0xb6445881af01b1 0x98405a82af039e 0x7cc04a82931192 0x28b20d7c7b700a6)) (q (w 0x24146938251893a 0xcfc3f68791035e 0xabc0e786dd0612 0xa4c13080b501b2) (w 0x1edc0f980951192 0x1f7a04ac0530156 0x23bc07081d500ea 0x241454689511a0a))) (q (q (w 0x8547be40b580e2 0xd845bf8eaa81b3 0x1f7c06c8cdb057e 0x984111811900ea) (w 0x15c00480050526 0x2d412187cd00b6 0x23240f980530efe 0x2ac3db809500e2)) (q (w 0x22c44e7897e8233 0x7cc14988c900a6 0x2d400281190f6e 0x1c43bf80530156) (w 0x2563db81f3012a 0x1fb427f816d0d59 0xcbc06c83410f22 0xb644588cdb01f6))))) (q (q (q (q (w 0x1edc15482ad039e 0x7ea05ac09500a6 0x31ec3f440d99e0a 0x1f9c06c86dd0dae) (w 0x2ac78382231b3e 0x2f542cb88b1022a 0x3104029800b05ca 0x7cc149808d051e)) (q (w 0x1edc04a80b5168a 0x349c27f8cce81b3 0x3641a28c190fda 0x22c407281150f22) (w 0x2d14197800b05ca 0x25405a8d9f1882 0x1edc0f980ab00a6 0x2d60ab81a4812b))) (q (q (w 0x25da06cc4ff09d9 0x3ba41b7411987ca 0x17ec1f282230a6a 0x242a0b6c61312f2) (w 0x1eda0d7c17702ea 0x24143db41fb851e 0x98e33b8f5084bf 0x2d8a144c5991d65)) (q (w 0x1faa147c5a10e9a 0x2fec22142d797ae 0x3da427784f70b0a 0x14fc38542ef875a) (w 0x117c2c342fd8a7a 0x8b45d243098a7e 0xb0416388f68673 0x1faa160c3390592)))) (q (q (q (w 0x52472642c79b26 0x14ca1a7c19f0346 0x6ac775446f8ac2 0x122422b41ab80e6) (w 0x17760028b888a6f 0x196c327c6730fd5 0x2d232dc49d0b2e 0x1d474140b58102)) (q (w 0x1a1e13a80948ce7 0x2cfc3698bed039d 0x22475d474d848a 0x225e57d87ea8ff7) (w 0x133c5ae86cb11e1 0x1b2e1738c770cde 0x1fbc3f382630fd1 0x183429486709143))) (q (q (w 0x24b430886750fce 0xdec29d8b2f0d8a 0x23042cb8f6491ef 0x3a7425684cf1db2) (w 0x1fa4247848b0926 0x3d443f349458fda 0x25fe33889390cea 0x3b6404a8e7b0fcd)) (q (w 0x2edc3dd80f71cda 0x22544bf849d09d2 0xd7415f84f10a1e 0x1b6c3f7837b0292) (w 0x3adc3f487a30352 0x251447b859492ff 0xd7415f81a712fe 0x1fbc1bd835f0446))))))) (q (q (q (q (q (q (w 0x1e8c0a48abf0db6 0x3adc36f8eb70fd2 0x23dc45687e091ef 0x1e8c75b86db0fde) (w 0x2912456ceb70dc2 0x339c47bc59508ba 0x1b0c29d8555112a 0x228433b890b14f2)) (q (w 0x1d543f086df0fda 0x23443f4835d058a 0xdec0a481a70fd6 0x3adc0d486db0fde) (w 0x1eda2aac8ad0f46 0x8740a048ad9bea 0x1d1a468c21f0be2 0x69418e80130082))) (q (q (w 0x349c3dd8111136a 0x251624e86750d7a 0x251436085d50d4d 0x15543e68525093e) (w 0x1e8c51d817506fa 0x251675b86db0fde 0x19d446689710fc9 0xfac36086410fce)) (q (w 0x12744a284190c3a 0x1b6c3f78a3b0a4a 0x25163d181751d6e 0x1f9a4bfc6a113e5) (w 0x1f7c21080651972 0xafc4bf8a870c82 0x19b433887bb0b2e 0x19d430e849d1a4e)))) (q (q (q (w 0x6dc5db87ba939f 0x33cc70d49d3950e 0x21342df8ec9118e 0x2edc1d287bb0b8a) (w 0x1f947b7874914a6 0x274c2e488cd0bae 0x18743608675139e 0xdd40d386550732)) (q (w 0x9c40fb8ea48baf 0x2edc07d87bb12a2 0x10f43ef474989d6 0x19451a8979034a) (w 0x22143f3811112fe 0x25c43dd8597057e 0x19d4693866d0ce2 0x19c624e8175034e))) (q (q (w 0x1f9c2ea84bd1495 0x19c452386c10d4e 0xdf43f68749093a 0xc7439b44bd8fde) (w 0x81c64281c7136a 0x245c33f86bd1836 0x238c5db4671909e 0x3b241b787bb00b6)) (q (w 0x19c43f284bd02ce 0xdf41ba87ed0242 0x1f842eb87ef06fe 0x1fb40d48abf128a) (w 0x3adc36d87ef0266 0x1e8c3f485550f9a 0xafc4f987ba86ff 0x1a8c2cb866f1332))))) (q (q (q (q (w 0x184c52385fb0cea 0x175e2458c34897b 0x3ec08889510f75 0x2f1474a81a503a2) (w 0x36c12287b70bae 0x19c611184bd0fce 0x1a8c3b883331465 0xafc3dd89f30d4a)) (q (w 0x19c4351c36b10de 0x1fbc55f84fd09ea 0x15543e68eb70db6 0x1a8e27e86a28ce3) (w 0x1edc5e2848b08ad 0x88c25e87e7048a 0x138c0d280710d46 0x28ec29283e5097e))) (q (q (w 0x5d41bf86710fc2 0x1fb455f837506fa 0x3adc36d87ef0266 0x1e8c3f485550f9a) (w 0x1edc0328ebc82eb 0x183445e8223136e 0x12741f282e312e2 0x52c51d8525142e)) (q (w 0x1f9473689ea86ff 0x3e225ec9710cda 0x13bc01884f101f6 0x1f94736800b14fa) (w 0x19c63ef81a71912 0x293471284010f59 0x12b424786710b42 0x36c2eb84bd093a)))) (q (q (q (w 0x17541bf87e11ade 0x19fc34087e70c22 0x1b1449686c70cea 0x6a455f81a702ea) (w 0x1b6c3f781330fda 0x1fa42aa87cd1d6e 0x7dc5ec41758f46 0x3ec00581b712a2)) (q (w 0x13a427584030f76 0x16542788895176e 0x69c24e84ad091e 0x3b64705437f9aae) (w 0x117424784930886 0x168c7a28748897b 0x27b42c780711272 0x1654278850b112a))) (q (q (w 0xc403287df097a 0x14cc1f281670016 0x1f846ab837f0a5e 0x5d429d81770a92) (w 0x4cc0d48abf034e 0x1f3475b86db0fde 0x3adc37087a30aaa 0x5de04081a082eb)) (q (w 0xdfe15482ad039d 0x1f32042c0850f6d 0x128c71444bd8aaa 0x151c30e86c08aab) (w 0x5541f785268b1f 0x175e0a88b9a8bab 0x1112338cf650fd1 0x20477386819452)))))) (q (q (q (q (q (w 0x1a961558ca28d47 0xbfc164827b0631 0x1b1645f87ea8d7b 0x1faa176c65505d9) (w 0xb743f542d985b2 0x1a3634687ea85bb 0x1faa337c66f0fd5 0x16843f5466d8cda)) (q (w 0x1a4e32a86928b43 0x169a3a4c8850fd5 0x199c3f545a78caa 0x19ae33587ea8ccf) (w 0x1faa175c65505d5 0x12b43f5468f8d1e 0x12c625887ea895b 0x12e225ac6550969))) (q (q (w 0x195425d44b98caa 0x12ce25987ea8977 0x1faa334c6690fd5 0x195434a42e385c6) (w 0x1a2e34587ea8d2b 0x1faa173c2e70fd5 0x195449242e585ca 0x169632a85a48ee3)) (q (w 0x1faa442c9630fd5 0x27b43f548bd92ba 0x231e4db87ea917f 0x1faa471c9510fd5) (w 0x21343f549259496 0x133e26787ea909b 0x29da49cca4d0fd5 0x1da43f549458caa)))) (q (q (q (w 0x254657987ea8ed3 0x1faa4aec65514f1 0x2d0c3f54963963a 0x25fe32a8ac492e3) (w 0x2a624dbcb050fd5 0x1a243f549cf8caa 0x274e51087ea8d13 0x46a4f1cb650fd5)) (q (w 0x2d8c3f5411b8caa 0x27b65ae87ea93d7 0x1faa4fdc65517e9 0x276c3f54a1798be) (w 0x286666187ea93b7 0x1faa4ccc9990fd5 0x2a343f5486f90de 0x1a4634887ea9437))) (q (q (w 0x1faa510cd270fd5 0x27843f54a299702 0x28ce55c87ea93c3 0x1faa522cd090fd5) (w 0x31743f54a4b9a1a 0x29de69b87ea949b 0x1faa53ccb5f0fd5 0x369c3f549d793ae)) (q (w 0x2a666ba87ea951b 0x1faa2afc6550abd 0x2f3c3f54aab9656 0x2ae66ab87ea955f) (w 0x1faa430c8610fd5 0x19545544abb9ae6 0x2b1672587ea9553 0x36b2579c6551be1))))) (q (q (q (q (w 0x19546d04afb8caa 0x215e42b87ea960b 0x36c258ecca70fd5 0x19545ce4b2b8caa) (w 0x2d0e32a8dc09663 0x1faa5abcc770fd5 0x382c3f54a7194e2 0x2d7e75f87ea96bb)) (q (w 0x1faa5b1cecb0fd5 0x19545404b659d82 0x254e4a987ea9503 0x1faa545c6551515) (w 0x3b4c3f54b719e26 0x230646087ea96f7 0x1cfa5c0cbdb0fd5 0x1954319473f8caa))) (q (q (w 0x6de0db87ea8c67 0x135218fc655063d 0x3d0c3f544d58caa 0x9c613887ea9737) (w 0x29ba418c8310fd5 0x29fc3f54a6f8caa 0x25f64be87ea94ff 0x1faa358c6550d61)) (q (w 0x19545d04af195e2 0x233e32a88ce973b 0x1faa5d0cd010fd5 0x7943f54bb19db2) (w 0x109e21387ea83cb 0x1faa4a0c9410fd5 0xf743f54bcb9e16 0x36e06d87ea87bb)))) (q (q (q (w 0x1faa439c65510e5 0x2bb43f543df87be 0xc0e32a830295db 0x1faa5e7c6551ea9) (w 0x25ac3f545718ae2 0x4f609e87ea92d7 0x1faa3a2c6550e89 0x195402941818302)) (q (w 0x19566ca87ea80a7 0x1faa147c28f0fd5 0x4943f546cb8d96 0x5d60ba87ea824b) (w 0x36923f5c8371e4d 0x1ca43f045138a26 0x39f41b747298fca 0x1524610483793da))) (q (q (w 0x2f5e27886b693db 0x15241bd85f706bd 0x35dc3ef414d829a 0x17de7ae87bc86f7) (w 0x202a5ecc5990bf5 0x1f12405c80109f2 0x22c46f945f78bee 0xe4c3ea48b181f6)) (q (w 0xbec3304bdb8fae 0x319a5fac2c51b1e 0x1c44764c198b96 0x1f5471c87b891db) (w 0xb2426a4c418fae 0x38e43dd4c438f76 0x3be2626c7e50fce 0x1fc0d24c5d8592))))))))) (q (q (q (q (q (q (q (q (w 0x14bc265894498bf 0x31de0208f2098d7 0xbf437281550342 0x43c2c685890786) (w 0x1652641cb110212 0x99c1c74ca3891e 0x329e182834c871f 0x2cf407a81311945)) (q (w 0x2dc3d64131806e 0x2de01b8b3d00d6 0x19b23d6c2bf1801 0x1e3c0d14cb9893a) (w 0x33061f289d2997f 0x194a661c5a11a65 0x123422b8c690852 0x1cc6f24429811a))) (q (q (w 0xdee1bd877e98d3 0x3b7211cc2391abd 0x161a666c1c9046e 0x351c1894ccf88da) (w 0x1a40644cd1862a 0x1af40d242b38566 0x166c68a865e99cf 0x16b42e287e499df)) (q (w 0x191c2e487eb04da 0x11ac3db863d086a 0x11bc55845ad8efe 0x1eb633a87ac9563) (w 0x290257ccaf90da9 0x132432e47618ec2 0xf2c7a04cf38942 0x1cc42518ad88797)))) (q (q (q (w 0x1b9417e4ad985fa 0x340662281ce99f7 0x64418080dd05d5 0x132c25a4d0986da) (w 0x343670187c0896b 0x1fca693c59714d1 0x1ddc3c24c3f987e 0x34ae64c800a8eef)) (q (w 0x1f843d185491215 0x22843f64d2d8fde 0x24ee49d87ee9143 0x198269bc5491e39) (w 0x128c6c28f1d0d7e 0x30c3db46bf8592 0x35062b18c248187 0x2ee2634c2a118d1))) (q (q (w 0x2d0c25d4ad395a6 0x11526a3c439036e 0x19126abc08710be 0x63c55f4d5f88ba) (w 0x1cc0d14d6f834e 0x35d676a87909ae7 0x35de3f088430f99 0x169c4b784ad0745)) (q (w 0x171c48986e70f66 0x3940ea4d8b8046 0x21e62b188789b27 0x2ee422a84871579) (w 0x3dc0b0887915a6 0x63a22ac0050812 0x2b4c5dc806112b2 0x25660ba81a7000a))))) (q (q (q (q (w 0x12602880491add 0x13e0278059031d 0x1654245804908b5 0x69c0ba804f12b2) (w 0x2f9425b84bb09a2 0x2a62024c455169a 0x3ec6bb43218642 0x3946c98d470092)) (q (w 0x3ec79b845a88ab 0x115420480e50092 0x28dc0cf44559b26 0x28de24e84ee92b3) (w 0x115407d8abd874a 0x351e0dd8ede88ab 0x21724dfc48b137d 0x122422e8d779246))) (q (q (w 0x36566dc87b69b27 0xd3e1ff88ef069e 0x364c0e789fb1e69 0x2afc3d1834f131a) (w 0x164c0a08b6b11d2 0x122429684d1095a 0x229c6c0848b02de 0x3ec373845b0f66)) (q (w 0x7401480050132 0x47c011802b1226 0xa46c5845501ca 0x1154072811f0056) (w 0xe7c4d8434f8dbe 0x1ecc1a786e70972 0x39408f802b0046 0x31142f6448988aa)))) (q (q (q (w 0x35941a48d048b27 0x164e00285930d6e 0x27fc12781cd05d5 0x3adc5a4424f94de) (w 0x1adc094834919ba 0x209440e8c668253 0x69c0dd81270f56 0x17b4620834b0282)) (q (w 0x1edc12781290b92 0x123436b829d0b26 0x1dc41cf84d10912 0xa400280fb0972) (w 0x11741a78913003a 0x14a429683e50dce 0x1ecc04c8aa508b6 0x39408f802b0046))) (q (q (w 0x24cc3c5412788aa 0x4a60d180730c46 0x1e1c40d8c691049 0x1edc21a81290f8a) (w 0x24cc3f441299772 0x1fbc22e80291b76 0x217c23f81290fce 0x3ec09384ad0dae)) (q (w 0x1b9c22e834f1226 0x39408f80230056 0x39743f1412788aa 0x47c75186e68253) (w 0xd3c093845501ca 0x12263288c0e849f 0x1b9a2c9c93b0f99 0x13e427544898912)))))) (q (q (q (q (q (w 0xa722f6c8271022 0x1fb40c8838909f2 0xcbc67587db1d6e 0xa7645981a70282) (w 0x198c1648a6f1101 0x1e2449385990446 0x13ac459829d0bda 0x217c26584d1095a)) (q (w 0x3ec093824f091a 0x244c00e8099093a 0xf94373845d069e 0xac22d85290a5a) (w 0x1154072811f0046 0x47c01580291b16 0x13aa093c45501ca 0x6f467e424f89e2))) (q (q (w 0x1b410a8d6f0282 0x2de413082bd02e2 0x1407d8c0f1b9a 0x1eda00ec01d0052) (w 0x134436f801d1aee 0xa416b86e708ba 0x1422d83a10826 0x12dc08f802b0046)) (q (w 0x3945a68be50976 0x7622a8099024e 0x47c00e849b0dcd 0x12dc1d0839f08aa) (w 0x162a00ec0e5024e 0x68c03987851bda 0x1edc373845d1772 0x1b6437080fb0912)))) (q (q (q (w 0x39408f8127003a 0x5444c3401d88aa 0x1484293853f02aa 0xf9400680fb09d6) (w 0x47c011802b08b6 0x1f8c072849d08aa 0x26400e89bf0fc2 0x3940938b4d17ca)) (q (w 0xf9422d401d88aa 0x2662d2891480db 0x3663c880d90fd9 0x3963f18a950fdd) (w 0x2512093c52917c9 0x6320b8c3a10802 0x165c63c41bd81e6 0x35450a84aa84c3))) (q (q (w 0xeb47b484ef097e 0x68c0cf803f00fe 0x10ec08984ec853b 0x118c291852517f6) (w 0x1a04223434f8b06 0xd04662804c88ab 0x5e402f4489839a 0x1ce437b80a70342)) (q (w 0x131432286170c2a 0x255c2c582a11dc6 0x301432888e080bf 0x253c60040a78122) (w 0x2a440ae819082f3 0x168454e83dc8543 0x12ae0f782d68937 0x73a25dc6d71a65))))) (q (q (q (q (w 0x9145228be91a16 0x36622f6c5a11986 0x383c0e746238c56 0x126c14746238c46) (w 0x126e1578292851f 0x740cf81431255 0x29cc48d465181f6 0x1be47528ad08d03)) (q (w 0x265c0e746e783e2 0x12dc49244898912 0x1b8436f8963073e 0x116237bc6db000e) (w 0x103c36486090516 0xe741cf89d30ed2 0x1b6c69d85f11876 0x213410986e10dbe))) (q (q (w 0x1bdc2d08b8905ae 0x258c1cf89248ee3 0x37fc5dd862f0dbe 0x84c2d0866d0c9e) (w 0x18be36282d7109a 0x73c36f8bbb12c5 0x84c2d0839f1282 0x12dc3b882d7109a)) (q (w 0x274a317c0090c5e 0x133c31485f1073a 0x347416c89d7151a 0x1684317805b1272) (w 0x1dc416b884d0426 0x73436d8a168c5f 0x25ac005824b05ca 0x1dc40f986f70b42)))) (q (q (q (w 0x92e36f862f05ae 0x1e1e26782e50015 0x2eac31486c90ed1 0x1e1c36f824b0d8a) (w 0x213437b87710c5e 0x1b7c492424b8b42 0x103c00484b70db6 0x2eac55583a30766)) (q (w 0x276a317c24b0b42 0x17c4016800b0816 0x168431d81c91902 0x2aac36286e10d93) (w 0x18bc1cf824b1756 0x2a5a37bc6df0b42 0x18ec66b82910392 0xb9420784510dc2))) (q (q (w 0x2aac36286f70012 0x133c1cf824b1756 0x1b6c36f85a10c5e 0x103e1d98acc8523) (w 0x18be36f8c2f1249 0x168420789f5073a 0x103e49c86db0496 0x26e40e78d0116b1)) (q (w 0x1b7c17282df1856 0x11441db88c70016 0xe8426789f50dc2 0x24e402d840f073e) (w 0x16e148824b0b42 0xe8416fc6e113a5 0xa4402d86030db6 0x1b6c317824a881f))))))) (q (q (q (q (q (q (w 0xe7416f462f881e 0xa4402d86030db6 0x7e40e589c485bf 0x1b6c14583fd12d6) (w 0xe8c2178add076e 0x18bc58685a10ed2 0x16c301824b05be 0x1a6a0fcc40f0522)) (q (w 0x3202125c1cb0bca 0x1da42e0824b16f6 0xe8c3178a9d03f2 0x16c132840f05be) (w 0x16e2d082910db6 0x7e603c81550341 0x2d7a125c1e90935 0xaec2ff42659666))) (q (q (w 0x2eb40d242918be6 0x238c05f80fb1026 0x7ac10a821b0f6e 0x25f450c81cf19da) (w 0x60c1c08385114a 0x2fe0a1886f02fa 0xdaa0bec2a91815 0x158c2ca4183956a)) (q (w 0x101c7548d6a8437 0x331400542df9472 0x7f2207c249047e 0x347a0fec86b0da6) (w 0x3bc4275442f8392 0x341c01f893c8937 0x180e4cf8ae30632 0xe8a317c3a51369)))) (q (q (q (w 0x11746d4469b9756 0xbec7a346c58a4a 0x4c39e42fb85e6 0x13bc27b803f02a2) (w 0x128c58881a3033e 0x1bde0888b108da7 0x17442d883c50d4d 0xfc527872e8ba3)) (q (w 0x25b422485210a4e 0x1dc625184fd09ea 0x68a3c4c68b1801 0x11a443f478b97a6) (w 0x194c36c863888d3 0x34fa157c1c9055e 0x50c3a6463999f2 0x1eae571899f00e2))) (q (q (w 0x1f6e0e78ca917f9 0x20761c2823f1551 0x2aac2d08059172d 0x4444c140598492) (w 0x231e53887b69103 0x2386276843f0b19 0x23e2215c42b1821 0x44418c491b80e2)) (q (w 0x24f628c8a7c9277 0x3124a7c49d1485 0x122c03780c7016e 0x255e30083a2816f) (w 0x24003815b1231 0x45417288b69233 0x2fe05f895292c7 0x1aae35587ad0629))))) (q (q (q (q (w 0x2072213c249084d 0x2fac54747ad839a 0x6d60da8efa903b 0x273a4b6c07d0de5) (w 0xbb4194498783ee 0x87661d81cb043a 0x1f9c3f1807300bd 0x3d4c22e816f0efe)) (q (w 0x102401e8aab08ae 0x5d43f4805100ae 0x1a643db84ad02c2 0x11fc22b405f87a6) (w 0x12b4204805100be 0x1f340d587a280bf 0x6dc1d988510efe 0x12b4745876d0872))) (q (q (w 0x2dfc04787b70a72 0x3dd43e641ab8812 0x140d58da28653 0x2af40078a0c8357) (w 0x3d9c3bf8a111aae 0x162c2c4846d08ee 0x14ec29c84ad007a 0x6ac3f484090a6a)) (q (w 0x2e443f343d38fc6 0x1e8c2c98149125a 0x15fc2b185611126 0x102429a853b0a2e) (w 0x1fa421c81b70f9a 0xf5406041ab8356 0x2b4c42f885100c2 0x69c5dc81750092)))) (q (q (q (w 0x2400281ab07a6 0x1262048539095a 0x18da0d5c40916fd 0x102441e43d38766) (w 0x1f3231bc04900a2 0x15a42c9814306ba 0xe8c26c8c01057e 0x10240288457085a)) (q (w 0x240b08c1f0c6e 0x12402f8439036e 0x2ee436e81288093 0x102429b845708ba) (w 0x1445ce405f8eda 0x1024024800900be 0x13663708bb880bf 0x2c1229bcb490fc5))) (q (q (w 0xa541d288dd03a2 0x1242048b4b1192 0x18de028805700be 0x184422e82770c89) (w 0x1f9c3068c351dd6 0x1f343d1835f1cf6 0x102431b87b70fd2 0x15c0a1859300be)) (q (w 0x1bc062405f80a2 0x3adc55f81a90916 0x144025805f034e 0x3dc03883288097) (w 0x10240048b9c80bf 0x12c02f8b7e8c6f 0x18dc024404b8812 0x12e025816100bf)))))) (q (q (q (q (q (w 0x1260258b430091 0x1b5c36d8eb70251 0x17c024816108ba 0x14da024c05f126a) (w 0x1e3c0cf404b9c7a 0x12c36b834d1176 0x217c71e803907fe 0x50c22b845d107a)) (q (w 0x124004811f02c2 0x15c63f8c471242 0x12e2048005011e 0xa643c7879b09d9) (w 0x39202fc6e30ad2 0x2ec75b805f0dae 0x20f402588df017a 0x47c22b845d074a))) (q (q (w 0x1e8c62380490012 0x23c5a58c7f02c2 0x12b2025c409000a 0x1b6c29785931142) (w 0x12c36f893702de 0xa5462385bd0af6 0x219c22b883d1696 0x58402b8409011e)) (q (w 0x4ea025c00502ce 0x132c26882991322 0x23c0258b7e80bf 0x3e43bc404b8812) (w 0x86c56940bb834e 0x2ea41cf83d50176 0x69c043844f077a 0x1240028009023e)))) (q (q (q (w 0x1456940bb8356 0x21e205ec1ab0012 0x21c55f80bd0176 0x229c1e940bb8356) (w 0x102429a804b126e 0x2400280bb15a6 0x2b8c3dd40bb8356 0x2ec0388049017b)) (q (w 0x1ed40d040bb8356 0x3e6058819e81cb 0x5840ba41ab8286 0xf56165831887a7) (w 0x1df40d6848b0fa5 0x69435e80730f42 0x58422b81670286 0x1eec088804b0f6e))) (q (q (w 0x12405d80510812 0x113c1e980ba889f 0x113e0a1899e87a7 0x392265c0bb07a6) (w 0x2c9c2c640e58916 0x3943e08a950f96 0x11741e984cb0f3e 0x50c0b0805108ae)) (q (w 0x1024024804b0176 0x1246b0800a8093 0x2ee03c86f28097 0xb8c50c8831064d) (w 0xc5432c84ea81cb 0x41619a810519ee 0xf4e1e1841f1de1 0x3ae2204c8e10345))))) (q (q (q (q (w 0x245a265c1f3011a 0x19cc3bf453789fe 0x3ae22bdc7e50fd2 0x7c44e740898112) (w 0x6060c080070046 0x383c4c08183039d 0x16920c1c1f113ca 0x25f436d8d330d0e)) (q (w 0x60412280230306 0xcac10a81ce8303 0x145f38bf10526 0x604435832b03e2) (w 0x3c547b4418183e2 0x1f7c04a87e50f22 0x9d4003800503aa 0x6060c0811701f6))) (q (q (w 0xa520c1c59710ed 0x91c69d859711f6 0xb940c18aae848f 0x32e20c1c2470016) (w 0x16f64278a7d0cea 0xd761ad804306b9 0x18de1bc8f310d8d 0x35e232cc9470fcd)) (q (w 0x12d4076434f869e 0x19ce2d08a28896b 0x15d4034838d0329 0x1a1e2588788871b) (w 0x3147a680610015 0x1fec5308e45034e 0x2ee4611857f1772 0x1c46f746bd8afe)))) (q (q (q (w 0x3c643db845b0b8e 0x1de629d8f1c8edb 0x3c723c4c6131eb9 0x66c0cc8b110b02) (w 0x1ed608f813e8f43 0x2c623fdc3ad0891 0x300c5c348318d66 0x214623982fc907b)) (q (w 0x117c222841b0b15 0x3f607e86f090ef 0x111e58a8eb1088d 0x21e63f081570f99) (w 0x111400983c519f5 0x7e40a8851d0886 0x147607a83a28887 0x1eda35ec2b10d79))) (q (q (w 0x8ac47948bb98da 0x34bc0e3422b844a 0x98e13187ee91bb 0x38da46fc267039d) (w 0xa561498295042a 0x2282470cab10fdd 0x217c22b48fb86ea 0x264607a8d46928f)) (q (w 0x22d2146c28d0f6d 0x256c3db49978406 0x26c604687b692b7 0x1a9a17fc14305fd) (w 0x2c5c3db49b98cee 0x273e1bf87b6938b 0x1b1a4edc2b10f6d 0x190c0e3858304b6)))))))) (q (q (q (q (q (q (w 0x2a1458d87370c82 0x1aec32045838cfe 0x1a9c2c184731dea 0x13e435683330662) (w 0x69c14c84b68b07 0x35641db8b2c8d5b 0x38477b46bb800a 0xfe2070c0ef1aa2)) (q (w 0xe6a1fcc6eb0e82 0x22d439583790c42 0xbdc59c433d867a 0x13cc275433d867a) (w 0x4418c46218942 0x1c2c39883b08e57 0x1cc603f8b368763 0x68c0388d1b0631))) (q (q (w 0x27960a8819e8e83 0x27d600880130725 0x27ee02180450bfd 0x3bca50ac2c90631) (w 0x13945284a43840e 0xaac3db4a518212 0x8de11b87b694c3 0x1eda538cbed0f6d)) (q (w 0x3c743f04a8d9ba2 0xafc32d4a8f90f2 0x196e0ed890d0632 0x1eda26dc4db0f6d) (w 0x1d343db4a978f56 0x9941c28b5e8e9b 0x1bcc63783ca84cb 0x17b43db43cb97f6)))) (q (q (q (w 0x2aae6418b128bdb 0x4c01f841f0935 0x67c0d185890786 0x2c443a2880109da) (w 0x16241e9858c8937 0x67c0d1803f0026 0x2bc21e9c4ed09d6 0xf4c3f94745895a)) (q (w 0x10244074aaf9ed2 0x2b62557caaf0fea 0x16242c68b130786 0x118c4948a52956b) (w 0x16242c68a4f0a96 0x294e5ff87b69253 0x1c560f086f10e29 0x692425c84b1001))) (q (q (w 0x1c4c374807902a6 0x33ac18c833303c2 0xd2470946e98592 0x1c4e5958e868693) (w 0x2aaa50ac1111429 0x283c7b34aab89f2 0x283e55a86d31bf2 0x333255ec53b1c59)) (q (w 0x387c36942ab8556 0x1cdc68a4acd9006 0x2b66772841c8e6f 0x16b256ec4730b19) (w 0x7443f4877f04d6 0x9ae3db84350502 0x20343e58af70fb9 0x1f1451e87be8b5b))))) (q (q (q (q (w 0x1f2c3d585ac961b 0x65c3bc85948b5b 0x69c58984ef09e2 0x31dc43447798946) (w 0x1f043dc8e05141e 0x267c369884a8f57 0x326a3d5c7ab0222 0xa545c347b9933e)) (q (w 0x2c5e27c8e58962b 0x2c663e18e590f91 0x160a154c2a9085d 0x2c6e3f4842f8b96) (w 0x1632593c4670ea5 0x7143874b2d8f02 0x2ce61a38d9e9667 0xb9408a815d14e9))) (q (q (w 0x1bcc3ad4a758966 0x5543a34b438b3e 0x7cc41e8b149693 0x162c21e8524907b) (w 0x3ec038883c962b 0x35e25a5c19f0342 0x6943f1898b087a 0x1fb40ab87bb0222)) (q (w 0x2fea21ec275012a 0x15044c585231b1a 0x1edc05a810f0fc6 0x55c36c87ef087a) (w 0x1b843f087cd0fda 0x1c966c88724887b 0x3d8c50542d185a2 0x250456281ce969b)))) (q (q (q (w 0x25062d080090816 0xe8c1d985df1099 0x250400582e5099e 0x16844d189df153a) (w 0x1fbc1268ec4958b 0x1eea5c3c6d90f9a 0x74448d4af795ee 0x1f8248dc5c708b2)) (q (w 0x150478e4b87970e 0x1b643f786e10fc6 0x3b125c8c7e110f2 0x1c422b83e51316) (w 0x2b143f787e70e0a 0x2e4443c87cd0db2 0x16a418884cb0f6e 0x1f7c26c848d0fc2))) (q (q (w 0x10a2265c43d170e 0x123404682b11b3a 0x2b166aa81a48563 0x55c3f184f90c5e) (w 0x44437087cd0fda 0x1f7c24684cb0f76 0x10f45c384d90fc2 0x5dc5a587b6887b)) (q (w 0x2e466bf86ec8997 0x2d2c3db8077141d 0x55c21c85a910d2 0x2ea679684569697) (w 0x2eae0ab886900e2 0xf1400984f50761 0x37d42778b11034a 0x3c7425185270836)))))) (q (q (q (q (q (w 0x210c26580b08763 0x1f3443c87e10fbe 0x10e42d487aa97a7 0x1f343f087e31696) (w 0x2bf25a5cbd30f57 0x14c4348bab00e6 0x2f4c5a58af70f9a 0x115257ec7cd0fc2)) (q (w 0x1e8623387a10a7a 0x166c2358cf308a9 0x1bc438187590372 0x20405a810f0006) (w 0x175c3d084a30baa 0x44462f86e88007 0x28b400180530f76 0x233c2f98a8f0bae))) (q (q (w 0x1f3443c85a90fbe 0x12f40b987e10946 0x354c070400395fa 0x2b4077838d1222) (w 0x114c569885f0166 0x2c4c3f783a508b6 0x1f8c40984f90a82 0x2b60d387ed1772)) (q (w 0x74468e88f90fcd 0xc9c1968b2b067e 0x240c2aa82bf0b2e 0xf9405686db0fde) (w 0x66c0818f210f22 0x14c1d88a8f01f6 0x12f43e688790b52 0xc3f08afd0946)))) (q (q (q (w 0xe3f6843d0fd2 0x2b63f184f91621 0x2b436d86bf0fdd 0x1fb400187bb0222) (w 0xe3f088790f9a 0x3782056c5a11a95 0x2ce3f1812910a2 0x1b6c3f38d230fdd)) (q (w 0x1d642ce80b300b6 0x1dc0848d910dca 0x254434884300fa 0x1f343f080030b52) (w 0x1f3457b843d0fd2 0x36ac0de40b38fc2 0xdfc02b80611286 0xa4c48288c9107a))) (q (q (w 0x1474468405783e6 0xf742d08b8114d2 0x120402e83fc81c3 0x15e0468056837b) (w 0x66c03c8a1309d9 0xc242c3853d08aa 0xa4e2eb846709f2 0x1d6c3f7859d1d65)) (q (w 0x1fc03c86f30db6 0x1f9c52f83ed1e8a 0x175c14987e300b6 0x1f8400185a90fbe) (w 0x1fb421e87e910f2 0x3bc4ab42938166 0x25040058787022a 0x6f41ee80e103da))))) (q (q (q (w 0x5d40d380ad1026 0x16c5dc8f330b42 0x1c443a8858837b 0x4441c6c1a50c5e) (w 0x1f8c27c81bd0f76 0xc02d85a11772 0x2cc3f6843d10f2 0x129416841bd8526)) (q (w 0x39ec0cd82f309d6 0xc4404a87051df2 0x14ec02743b18b52 0x217c209858701ea) (w 0x116422d87b308ba 0x4440d2862f00e2 0x1f8c27c83b10f76 0x5d40d38f331772))) (w 0x27c7e70fc2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,1117019715812147315),(14,14161666199),(25,6752269527285920596103),(29,435805674616520401644369838214),(36,14698537099),(37,1058466873409659014),(38,1121499123901980838),(39,38884604667990264512820693519864963098),(41,127005874872366),(43,4746655838121414902998089755500689),(44,76171182131349937166835826),(45,1058472921126355058),(46,936862535705043083),(47,527426234951974958342899630214),(50,8301967166263362986119),(51,9298240006267967332491),(54,113812742193227),(55,1013423727491358865),(61,3800385095994014294027),(66,79724190720046),(68,1085463728604979335),(74,15503646766),(75,123151476981792),(76,1058472365866967155),(83,1085494517682266247),(85,129208119910446),(86,74962256311735307723989106),(87,65288783350142316842197135),(88,1490967),(89,1117019715812147232),(90,409871000759820310),(91,68009715026031669142495374),(92,66498631664601462463430801),(93,1842015679511912454),(94,12214075406),(95,842273747042017394),(97,1062978719843835950),(108,136349642965014),(109,129207314276466),(112,41210936229538909918150507829535121522),(114,846779546632380530),(123,113811735674913),(124,12214075418),(126,1823971594523983878),(130,544998782736457753),(133,32439284318227),(140,61357228578518425515024411),(141,6899902034917157068915),(142,1080994218401956011),(146,824258247879999602),(147,121510196502674),(148,136354474885152),(150,119857236672526),(151,79724190687278),(152,68007981018575742270840969),(153,16711385121),(154,4612203994514123972650),(158,581898015011997952937150177394),(166,563008783400787997),(172,282277532887434866873424109578),(180,63228026110011),(181,1080983769819512859),(182,66195588399807584363438178),(183,123709286916303),(184,1058466873409642611),(186,10469916705),(187,43433863675930),(188,9150580471538992431218),(190,6457139642003507781767),(192,1058469619772547207),(193,343045836690994699371701892065269455315014),(194,11207630898),(196,121508719665298),(212,10470228001),(213,12215083040),(215,4612231017206433161243),(218,34155733288652300682928142),(219,102816619053134),(222,1117021915708080314),(227,222104838832168),(234,113811735593098),(242,8670811988390866919538),(252,50033080926219),(253,96768433111086),(254,71032878246906568029356166),(262,127006882013353),(269,8302021240248908120221),(270,41210936224580500004994884107664244851),(271,136355549880457),(277,17833574512392270791196678),(282,14905446625006609326090),(283,102815948431406),(284,932341891634405515),(291,76170997393644290940133446),(293,1085494515534733454),(294,563003285842649120),(295,14563295254),(296,14160961561),(303,8633913987295756763182),(304,1022385842474016810),(305,9297704011934028619836),(306,6899870505871676227698),(308,130307833176253),(309,1080959577744859150),(310,508950193299922958),(312,842273745968218226),(313,8892389092256384262289),(324,37783175123059703584350287),(326,792727004046802990),(327,8892389116448727572594),(328,1035891143395065898),(329,1117019715812311226),(330,833264898855452814),(332,7859263322892843270280),(334,4206321569050722041878),(336,66196068168295132548989075),(339,4132304886632550826000),(340,8671005642625088069777),(341,8892366574258851537069),(343,72846414752957380297089193),(344,5111763977948954719380881364197521),(345,72845455256526777952116872),(347,563016481593114674),(348,842274846687944858),(349,128658296430691),(352,4612194984013112729647),(355,4612199482117329485883),(360,34456378341592113434738703),(362,914299451417124962),(363,1058472919313989746),(364,100617462112370),(366,102816485367922),(367,76171182131347190535807111),(369,102816619585650),(370,100617327632498),(371,102816350888050),(373,819754100241612915),(374,837768498751094899),(375,31133418933297999916482566),(381,63228026003509),(382,1747449987975569480),(383,698121168120897578),(385,1103484175300837491),(387,7969808679346279465096),(388,436899197540229197),(391,75264635128894884081279129),(397,1974481),(398,62129655324743),(399,1053968771272564786),(400,68312352412893236899758194),(404,102265050628110),(411,4464512927989814886425),(412,4612167936026800963631),(413,1035928528602734689),(414,2535598333874280522691849012707352),(420,75263602079690012673384598),(423,2535600811265774694456306232991770),(430,32989308665867),(434,66525151551513),(445,927820694585835552),(447,98967926202513),(453,9150666050926625734753),(454,41210936219633878557178796604691529750),(455,1135011022429913265),(456,1085494515534741673),(457,517972787932479526),(461,220457719136328),(468,8275485592711628962385909294661642),(472,4685689738956248189237082011738138),(476,986405429805555859),(479,96767157788718),(485,155186373676205608826086274678133320925190),(488,995414828620832910),(489,53332219789334),(490,517944196267687955),(493,12470512453667898179602),(494,1058472920589369458),(495,71031291772857637833588850),(497,5503500343),(507,32039633637626512138633226),(508,32039854976035745423245318),(510,71032730763038616022532234),(511,131953543487632),(513,990912328303599755),(516,436897547668422678),(519,71031291813405979613388946),(526,4243124977508542398470),(528,58830449418317),(531,9335110974215608688754),(532,5111763977948954719381432126767249),(533,8670956116771672088608),(535,37783396483986388672765985),(536,1085495068377850032),(537,1085494518957334663),(538,131951059410991),(539,1058470171138973835),(542,1117025214242963642),(545,240188478504378099226483359771),(547,594281949061138198750518886414),(551,10402324512),(554,3357685767769604374542),(562,1837530776011939919),(564,544988886527639569),(567,1139534415481421978),(572,9298140864396552585266),(573,29017319088589939268976656),(575,132505379938511),(578,1085481323139809415),(580,1121499123834781831),(583,123709286916241),(584,72845861093901949281116299),(587,8855486617253091852491),(589,8265123192968470331414),(596,914299451417124906),(597,8671010155020405497970),(598,120410819158130),(600,117112149532786),(601,120410684416114),(602,539807447921874420545266802803),(604,116562393710707),(605,9187559541825710022831),(606,12483526689),(613,1040432124538388506),(614,127008760848519),(615,124259109585010),(617,986407629500252314),(618,1053968764427460658),(620,16174415905),(621,9150666051479267237934),(623,73752592536779443454320793),(641,16711286817),(643,32039633624114613744893967),(644,1843324),(648,74962256293718160435232903),(649,75263048690874751508447377),(650,1117020815726682324),(653,6510305305),(667,544997684231471129),(680,1837521980522823709),(682,563016481593114715),(684,37480131907821365445066780),(687,1013430326574817395),(690,139103053766856),(692,1139531116342493384),(696,9150580456142809219105),(697,8302025738900263403673),(699,139103053611165),(701,131956831551567),(705,37783396483986938428579873),(711,563013732679770189),(713,138550948626493),(720,129208120270962),(722,15436898419),(723,15705333875),(725,1085481319381712967),(726,76170997587321067565711392),(730,544997684231585830),(734,68308773433764872922529871),(742,508966138433773641),(744,544999333499256905),(745,544992186337779753),(746,50033282637835),(747,6107553811),(749,36271648864101102147436584),(750,8523413684433464967307),(757,9150666051479267647654),(758,8855495628299160141870),(762,37783212025555049519997010),(763,70729761325728686972256298),(768,65289410557456870878118033),(769,34456525929048354161082374),(773,8670987641972487217325),(784,63228428853270),(785,72846451511323793389117610),(786,2515318406498379772374779905572936),(787,9335137998015013806255),(788,8892398125847945208020),(790,9335110971468507898056),(791,13355384887),(792,842274297670213779),(793,72544293987523164351414387),(794,1058466322848489614),(795,563000534915981338),(796,6863017558367844589683),(805,8855085742453584166959),(807,124258908258418),(808,1058466322848079904),(810,8671010159418250674290),(812,128655343083563),(813,3800403121387640053782),(818,8080525187430506422427),(819,134705409581170),(820,134704335839346),(821,124808731189362),(822,134155586912370),(823,134155586650226),(824,1080990362527088710),(825,71032915243979706371031154),(829,20771520163811004558456401839370944518),(832,71031328720404924974973062),(833,36272091640008665385730100),(834,112434676561689027271131220),(835,1121513417150193778),(836,9335174021861613166706),(837,136905641074802),(838,136905640812658),(839,139104664330354),(840,1139534962686836850),(841,1135043461982617715),(842,1135043461982355571),(843,136355885244595),(844,932345739924955275),(845,1058470171474722986),(849,3357685767769604612114),(850,1085496714558021798),(853,63473070155292609173970966),(854,65894242384129611611045921),(856,9334894774494520754291),(861,70730683825116388485349511),(862,72845602839478869496176673),(863,4612203982416274448410),(866,62569216715271979502542874),(868,2810231495004491473314439260366349970583994482),(869,1117016964952383602),(872,65288746528713412862705809),(873,34760380886610822390087702),(882,213856219643910),(883,71032730817071915745009831),(884,20106906165914918995887324693736341510),(885,218254266155014),(886,213308745809960),(887,34456525915544702910005266),(888,222652312666118),(889,224851335921670),(890,1842038771873669164),(891,63228026224695),(892,1058470171944280203),(894,27202970889757340920266758),(895,96768164479022),(898,282282671486287045049480241166),(899,218256548134952),(900,216059672625224),(901,213310893555784),(902,3187043),(903,455612715245090992391564951686),(904,3186983),(905,614090803558139171936910303347),(906,30829305680793252013359110),(907,3350823),(908,1053968771272269838),(909,3350827),(910,1918682085339255078928),(912,168778524885032),(913,17531416866987303042629638),(914,168778189127695),(915,168780672630856),(916,8486484171882576568362),(917,247725468772589575),(918,222659225526348),(919,3099395317538511470598),(920,1842015682263474191),(921,222108463186019),(922,3285347),(923,35364179619045444489150503),(924,224306009833544),(925,409872651369660486),(926,30830486416546749686562822),(927,990912328437964915),(928,579412159893152001696259637270),(930,1121520566727778418),(931,3357681261970483920902),(932,842271545871089778),(934,1058448727105191982),(937,481941791085035599),(938,563013181447299101),(939,126455515504777),(944,122105972415622520628772936),(946,124806583189619),(947,309520072802661997625461055560),(948,1099002568523808882),(950,69823804943422338385764394),(952,299616249482084232331742298118),(953,36573880323514957748928556),(954,299616552156297025304266178604),(955,1008889889079107600),(956,8301971645119817367585),(957,927841588460388378),(960,1080987069696835665),(964,4612194984015260409898),(965,508960089508675598),(966,9297861658260877738016),(967,12215058455),(970,981884784526180375),(972,70729023460508926341406892),(973,136354475475033),(974,544759510679549847462585991314),(976,284760364769128811599063425042),(979,100615582834826),(981,69823731205988387421839392),(982,8670811987840976789619),(983,1080983767806246939),(984,128657693171867),(985,113813212414094),(986,534845714274322054591552749702),(988,70730204155713530599047194),(999,981897980947316763),(1005,9334894775044209459368),(1013,783705507583279118),(1020,1080990368231456839),(1021,56630151036942),(1028,517970588103991318),(1029,1117015867520663641),(1033,13893034119),(1034,111611974221965),(1038,8670987630975357657242),(1039,56826413324833400894414988),(1044,842273747780182166),(1045,995364245246730300),(1047,623994323983093688972834996238),(1048,131957033476273),(1049,936862535235526801),(1051,6936818041062712983666),(1052,508960089509019718),(1053,14832836817),(1055,6420115522525302939728),(1056,62125561430033),(1057,50031738748950),(1058,544999334170386529),(1059,1058459725644046478),(1060,1058459725644292241),(1061,1008926175781453851),(1062,1058473471284658290),(1063,544999334170386520),(1065,8486344547653704138899),(1066,1058466873409683663),(1067,1017933924591100018),(1068,9150666051479267770566),(1069,977397681265098894),(1070,1117024664418910256),(1071,116562259992721),(1072,828762947018973298),(1073,8523287566047618203704),(1074,16979820577),(1075,1035941727305842822),(1076,50031738748942),(1077,1058448728514674830),(1078,463901001410535466),(1079,846779546565165170),(1080,1040455772226838663),(1081,6863013050369298194547),(1083,436892599731879950),(1084,14631256091),(1085,1040440377856114857),(1086,481917598943272974),(1087,66526963695648),(1088,32439284269085),(1089,1044962120431952007),(1090,1017928977057505394),(1091,1013423728900579470),(1092,74962256289210157727694896),(1093,1135043461982617785),(1094,563016481123033141),(1095,544997684566941737),(1096,88521223381088),(1097,121504357154906),(1098,123709622419609),(1099,842266599142613106),(1100,8080597252170094690443),(1101,1139513522008596634),(1102,10133700634),(1103,2176963522319282823190),(1104,9298276037814301646908),(1105,1117019163707097185),(1106,102814874558598),(1107,1013431426891784399),(1108,1139531116141191322),(1109,123709286916174),(1110,95662813429782),(1111,96218878451851),(1112,8523377644640859275287),(1113,1117015865104736310),(1114,4427475311459307946008),(1115,1121496924475826326),(1116,8633923006042299809964),(1117,9150666051477992169518),(1118,1017933926604423282),(1119,9298276030116244635762),(1120,1058472920119394418),(1121,1085494517078286505),(1122,7674777888649368436870),(1123,6936818031165765992494),(1125,8264934056631018258465),(1126,15100354663),(1127,1053962173397491738),(1128,614090803631881119930512515220),(1129,8634112177563386011744),(1130,9298240006267967348906),(1131,1008926173768187931),(1132,1135030266030686301),(1133,129206173802669),(1134,37782510950181812616658984),(1135,103915929870504),(1136,986403777450836001),(1137,842273746773524594),(1138,8634058125027579117706),(1139,6494024117452704669832),(1140,136351858475181),(1141,8634062630277010899082),(1142,113812741693455),(1143,102816753819802),(1144,1135043461982617789),(1145,1918659564040838266886),(1146,32340684347767820887670790),(1147,557139516568214010620359352361),(1148,481917598876090382),(1149,9298276037814302253171),(1150,467996951341241270804879163528),(1151,9298140911124588765262),(1152,1974396),(1153,563016481592983602),(1154,8633913992245169733770),(1155,76170591763467142023053466),(1156,1058472370229600461),(1157,563016481593065532),(1158,463924642990972975),(1159,129207784136843),(1160,55315034689386229911437448),(1161,1058466322848465038),(1162,129207784038539),(1163,544997684231733304),(1164,1139513522344140947),(1165,571996610133431802196637737007),(1166,990912328639144083),(1167,103915594293390),(1168,96218677321870),(1169,1013424829015400495),(1170,76171477279255118197964914),(1171,517972787932512298),(1172,309519467786277808306190336032),(1173,1058466323049865370),(1174,563012083009683516),(1175,136351656902713),(1176,1085494518957596873),(1177,563012083009585200),(1178,114363102093451),(1179,123709890977992),(1180,1062978720179503218),(1181,3691397158),(1182,3800448163983198380107),(1183,120410617782426),(1184,581901641973924235914247233650),(1185,10201784459),(1186,990912328773484659),(1187,954876934013198478),(1188,563016480384614429),(1189,116005389664335),(1190,8486326530506415587462),(1191,124808730665010),(1192,986399381619105906),(1193,842273747041992818),(1194,119310837670022),(1196,990912328101003286),(1197,1085481321059459118),(1198,1058469622188712051),(1199,1058466322915647686),(1200,2147696665),(1201,1121496922798055538),(1202,981884782043136070),(1203,100617461899411),(1204,563016481593032760),(1205,1017933375104016498),(1206,1841998087325868042),(1207,127007620407462),(1208,124259378307186),(1209,8634067138824709456076),(1210,824256599686324359),(1211,34760565358550211042435099),(1212,563012083009732682),(1213,50583642390587),(1214,842273745229897842),(1215,76171182131347190535807091),(1216,72844680538322124993282214),(1217,32437740740630),(1218,9150666050929377345592),(1219,69822329095781459772366963),(1220,4612231016111888195632),(1221,563003285842771994),(1222,1013413832088191132),(1223,8670987648569691291822),(1224,66498779098929819039178891),(1225,32039412254177976394006534),(1226,1139539913509396685),(1227,4427475311459307937816),(1228,1099002566443196530),(1229,43432856961041),(1230,69823804520032289587585095),(1231,3691249690),(1232,56825306493165181198278796),(1233,1085494518957400233),(1234,544988886527975456),(1235,121502545149984),(1236,1035925232752582790),(1237,563003285641101341),(1238,100616656593031),(1239,563003285842886688),(1240,113809185431598),(1241,534850549165912247018506551430),(1242,5906153527),(1243,990912325082046578),(1244,563016481593163864),(1245,1058459725509836934),(1246,1058466322848080019),(1247,8302025743848468324497),(1248,1035943925054292115),(1249,1035942277397692616),(1250,1085460978416574510),(1251,62871780058454819286024214),(1252,481935191867539503),(1253,544997684231815238),(1254,8486434621845811880075),(1255,98967925956654),(1256,116010826260627),(1257,76171182131349938308202610),(1258,1121523315976364201),(1259,1121520564311597170),(1260,1040424433863508106),(1261,132503030603822),(1262,1044962122311254216),(1263,1040455772629557383),(1264,8338770595064497520754),(1265,1121520564580032626),(1266,50029926727699),(1267,136354476007629),(1268,8671005666267071373512),(1269,8671010165468249555058),(1270,4612167953620597448730),(1271,43985767317521),(1272,986403780672577675),(1273,3758546994),(1274,517972787932028935),(1275,563003285842821152),(1276,9298001285247925452954),(1277,58830448975883),(1278,43432856993809),(1279,8633918497494601515146),(1280,1053958323832209555),(1281,282267860410764114538807771142),(1282,68723436568605),(1283,1035948324778795213),(1284,50031470313501),(1285,8634058125577939419334),(1286,224851671465990),(1287,284757040223115857019598487562),(1288,224852275478538),(1289,3099408830539973672970),(1290,63225878470694),(1291,9298276030114096889970),(1292,842274297670066290),(1293,842274297670320242),(1294,66499000446331959605354546),(1295,9298240006267967611082),(1296,1098993770350174322),(1297,9298240006267967471818),(1298,792729753094414482),(1299,27506161805062803942424582),(1300,8338874179505261527154),(1301,36271648783040158756298792),(1302,8120844313),(1303,1058466873409667279),(1304,1139531115805499549),(1305,8670816494190054449266),(1306,563012083009781840),(1307,14160543766),(1308,76171182131347190535807180),(1309,68725584314397),(1310,563013182521303119),(1311,508960090381549647),(1312,108807788399861599707005000),(1313,31339235852329),(1314,1139534963089514610),(1315,563013732679901276),(1316,50032745381907),(1317,9298176929482153582706),(1318,8670956105778502721650),(1319,51132592922694),(1320,1842021181231325207),(1321,1058470170803527726),(1322,34458186293668466259525711),(1323,130305953980587),(1324,36574249303445074409349167),(1325,99740291233318485568880710),(1326,4612194984015663063088),(1327,1053962173397221402),(1328,132503030833198),(1329,4612231017211802509404),(1330,8892371075658583056529),(1331,1058470172011749515),(1332,127008761258150),(1333,842258351462817825),(1334,1139531114798792861),(1335,6899902032168378056819),(1336,842268248410013742),(1337,1058449279075721355),(1338,8080498149338524049522),(1339,1017933924859535474),(1340,134150553231474),(1341,27506161805062804009574418),(1342,56630755082319),(1343,1139531116543623282),(1344,8634031105628100214899),(1345,8597196169225585631392),(1346,563012082808397901),(1347,563012082808250445),(1348,120960977158219),(1349,70730241049186286936604787),(1350,1121523314097201198),(1351,119859250618460),(1352,121510733349021),(1353,262471399174598938029111967814),(1354,563003285104230429),(1355,1058448720460628000),(1356,1017933374499733618),(1357,7718092819),(1358,1085496717980852429),(1359,1121523315976560841),(1360,68725986992208),(1361,1044962122311344334),(1362,136903761952921),(1363,990912328638898323),(1364,6936818044912748806259),(1365,544998783340732448),(1366,103912171069467),(1367,8486511193478528237590),(1368,1139531116342100001),(1369,65288746528717261354746001),(1370,34760380886610823061553184),(1371,517970588104065103),(1372,990912327095312498),(1373,9187537021625127215218),(1374,986399379404070995),(1375,10470162465),(1376,4612194984016132972623),(1377,53199119357155448965939336),(1378,936862535234306070),(1379,517964540790112289),(1380,1058466323519627468),(1381,9150593950445862518816),(1382,569518311243576736612646240288),(1383,8670987639222433071242),(1384,71031291808897980798419078),(1385,8265073670418691309601),(1386,224852275601422),(1387,986399382491603098),(1388,2332756908188334204152617969467398),(1389,66526963793952),(1390,508960090112991264),(1391,1040445877025063113),(1392,76473708738656327737770163),(1393,3691249678),(1394,544992186270867478),(1395,9150666050924008046639),(1396,2434178864865948489930935166894132),(1397,309521281802277595749064212552),(1398,8670956105778502656114),(1399,1085496716705276043),(1400,1121520566325100658),(1401,8523233532751855820915),(1402,1058460275534569670),(1404,626471413061253008454340468882),(1405,6863017558368448749683),(1407,307045703955143722258691358792),(1408,1040445326933483655),(1409,990912328840200339),(1410,1053968764359983142),(1411,1044962121035997319),(1412,9150666051479267909830),(1413,8080367511959618453526),(1414,70730204047595803461148726),(1415,936862535436583047),(1416,63228026224662),(1418,29319845736435318991831055),(1419,37481165033591828967596064),(1420,41210733274188887150868609200074178592),(1421,72540161407888364140945441),(1422,76171477238698530349047922),(1423,116009685147786),(1424,68613440138143526198296711),(1425,1085496714557874315),(1426,6936818045462168944774),(1427,4169446102449846444111),(1428,1058459724368240672),(1429,8523413677836462268531),(1430,72543814246043466947297312),(1431,563009333223710749),(1432,986399381619040371),(1433,4543715363933071692003986176606342),(1434,103916399558813),(1435,224854087524358),(1436,9187518980838405824665),(1437,222657211752454),(1438,123709890822301),(1439,102816485294234),(1440,1139531114798727325),(1441,4206335084793312657414),(1442,1040428282691068039),(1443,1058449279075868826),(1444,3357681261970484060166),(1446,8634071641874446803142),(1447,8486322025257252274310),(1448,32039412254177976394047494),(1449,896312544523829383),(1450,120960977551507),(1451,124255217016946),(1452,1044962122311000233),(1453,71032730812578761746538634),(1454,8634067138824910782578),(1455,6936818041063652671602),(1456,8597218666330316988586),(1457,9335110950026084720754),(1458,70729060313450380912541810),(1459,1040428282691272873),(1460,103366643761299),(1461,544755278406032920444406988938),(1462,50029926785038),(1463,1040448076048335047),(1464,1121511768352768114),(1465,1139531116342476954),(1466,127008761233447),(1467,114363102445643),(1468,1058448728514551943),(1469,75263971181233261386203250),(1470,1135011021960126620),(1471,986402131404865678),(1472,1058473471284396146),(1473,563013732276854829),(1474,23575750664013640577925126),(1475,132505782403104),(1476,8523413684433464967302),(1477,932338592495321134),(1478,72544072514005389804699687),(1479,31131758528153741401669642),(1480,2029376059480614297610),(1481,72543814313632103021019278),(1482,517946396499173414),(1483,76171182131347188388020378),(1484,127008760782983),(1485,53801811172329814988398618),(1486,986399379404505203),(1487,113808983597131),(1488,9334894770645156020338),(1489,8634062628076712550547),(1490,4611951761045328355370),(1491,30829600828698431366184966),(1492,7674777857859083001882),(1494,113259361722383),(1495,56630218186766),(1496,74962256311721564968992839),(1497,43433863675926),(1498,1135026959375073312),(1499,5906251831),(1500,15033565217),(1501,1085496717980573866),(1502,1080990919330308294),(1503,508960089509019662),(1504,131955220553809),(1505,927803652893900897),(1506,13824811023),(1507,17531121683048928624328710),(1508,846779546095444138),(1509,1058472916428152946),(1510,824256600088977543),(1511,950359589014364275),(1512,986399381686542483),(1514,1040455772562309254),(1515,1121530463204606041),(1516,517973337956999210),(1517,70730646787462470421659686),(1518,102816753819818),(1519,101716571013289),(1520,127008760971335),(1521,119850727112718),(1524,1139539913509134509),(1527,8080583716078418067488),(1529,2535600816404521170138761018073132),(1530,4243233067197262110767),(1531,1035941176207409234),(1532,8634112154473641828406),(1533,3357681263619953197062),(1536,134154512908402),(1539,1040455770549117063),(1540,792729753027223687),(1542,788223404620783751),(1544,1058466322848104590),(1545,1058466873409249419),(1546,508960090381475872),(1547,1135037413930401981),(1548,4464630041924447559718),(1549,544997684567400496),(1550,43434400546833),(1552,481935743771074586),(1553,132505379938449),(1554,990912328639144093),(1555,486447590205251631),(1556,1121523315976298665),(1558,8634058125027579355278),(1560,1121524412602171542),(1561,981901830581215370),(1562,1058466322915647630),(1563,1013423729169260689),(1564,1117019166458962054),(1566,8265132240304329556001),(1567,1008919576429928526),(1569,8634112154473709068347),(1572,8634058125027780444298),(1573,102816485187731),(1574,8634112154473641869359),(1575,9298167934925336166493),(1576,8855364996965891448886),(1577,66498484158208914712928410),(1578,932341891634372743),(1579,986391134678147211),(1580,1040455772226789511),(1581,75263159357832243644145800),(1582,4243233054552609906714),(1583,43432454307847),(1584,579425459663898580503449682054),(1585,1044962118284271751),(1586,120410617364573),(1587,517972787999858726),(1588,508963386433069073),(1589,990912329109028979),(1590,9150666051477992497287),(1592,103916131229846),(1593,119857237205085),(1594,1135033563760001095),(1596,563012083009732650),(1597,1134969235685785642),(1598,579425459663898580501503492230),(1600,9150666051479267508390),(1602,2103172047373022330904),(1603,9298276032309361516649),(1604,1058472370967634059),(1605,8707921672960638042284),(1606,56630352404535),(1607,1053967119656853683),(1608,824254950284402785),(1609,2039904),(1610,1058472370161959051),(1611,8634098664021563957402),(1612,8671010148973494280327),(1614,481939042305957930),(1615,1058449279075876910),(1616,981870491076845706),(1617,8302025743848803926161),(1618,132503232192687),(1619,1116996623853338792),(1620,842273747646120104),(1621,9150404784419448447030),(1622,71032730812568866141888668),(1623,544999334170386488),(1624,500184299868763656465291255862),(1625,1842002486312017934),(1626,990912328102273181),(1627,8117553765418361544718),(1629,6899906535768945041562),(1630,1085463728873414798),(1631,100065758937102),(1632,76171182131349938307481675),(1635,8855085742453584158767),(1636,544998782937538582),(1637,114912588849222),(1639,508960090381549645),(1640,88859811129698100147765288),(1641,100616656707630),(1642,1139531116342124698),(1644,120410617364555),(1645,1040432681274720431),(1646,623988277582909994478114914452),(1647,8523238036351483216022),(1648,544997684231815206),(1649,8080516174183870578843),(1650,15053056623987235405842),(1651,4243016879570935824406),(1652,66524144779289),(1653,517946396499173398),(1654,842274846889312426),(1655,8194969976183617383572034726232103),(1656,1139513522210095258),(1658,9150666050929377591448),(1660,828762948898177171),(1663,123155504037921),(1665,43435675926575),(1667,3758546982),(1668,544750443698991235197847158899),(1669,1040455770481967273),(1670,76170591596771825752129568),(1671,1135036313881682090),(1672,56631425966121),(1673,842268247806033966),(1675,1008919572671488015),(1676,41875225666782004071175515186278834237),(1678,1058470170803470504),(1680,8670987648018525937810),(1682,594274089419844137426158207116),(1683,127007083249763),(1684,792729753027199111),(1685,71032915140390865211629706),(1686,9298140883638408863804),(1687,1824026575072108616),(1688,9335110967618539217053),(1689,9298240006267967332527),(1690,1013430876397371481),(1691,563013181447053338),(1692,1837537373954220104),(1694,1121523313090437255),(1696,1013430326775996573),(1697,1040455772629491847),(1698,1085494518957334697),(1700,74962256293718159898493070),(1702,76171182126832587670929450),(1703,517972787932651570),(1704,55616380669045303061651592),(1706,114363102445583),(1708,1040445877024596103),(1709,508966138500849741),(1710,113259563843727),(1711,114906549289008),(1712,1058466873409659027),(1713,1040455772562309263),(1715,623994323983093688972834766890),(1716,1058472370161983627),(1717,1058466322915647623),(1718,93469629595694),(1720,213858971246598),(1721,25840670916625),(1722,10201727009),(1724,563016480385097808),(1725,1035951624051876045),(1726,4612194978517701885969),(1727,213858702778378),(1729,162181455118376),(1730,517946946456313882),(1731,13060808272824979218470),(1732,563012083009781808),(1735,481918149437308975),(1736,222654258888719),(1738,932341891030114350),(1745,132506587684998),(1751,65288746582760457151651976),(1753,65289705903524282327285908),(1754,563016480385097760),(1755,14160691255),(1758,3288653839),(1759,932356183070220359),(1761,563013731606028348),(1762,1058448728715903022),(1763,76170997447705630625464474),(1764,113252852039702),(1765,113261374865430),(1766,932341341542989959),(1767,65288156192370657376477319),(1770,10201342041),(1771,1058442131310518414),(1772,581901641567992283501677453446),(1773,1085496717980688557),(1774,126449206550542),(1775,824254950418817166),(1777,139100906021032),(1778,463901001410535438),(1779,132503232192657),(1780,508960090113040416),(1781,981853444753719328),(1782,9298140877039728304144),(1785,119858981978135),(1786,43433863626774),(1787,297137952068360558589661208616),(1788,436899196801646618),(1790,119857237680263),(1792,119859250946183),(1795,542280306423910036403689472138),(1799,1085468127255675049),(1800,14352080357984647831590),(1802,65288783413198209518993543),(1803,1134969235685638192),(1806,9298240005718076661856),(1808,75263491412736369298186390),(1809,69520577260728968090386566),(1811,1008903635055517729),(1812,563016481593114706),(1813,98409981984790),(1815,72544219934816898037104779),(1817,2176945510119796596750),(1818,58829979664395),(1819,98967926169768),(1821,4243192539749491818523),(1822,123155772473377),(1824,1058472370162229387),(1826,10201341985),(1827,15053106167432635605024),(1831,463901001343385614),(1832,9298240005716868702286),(1833,76171182126832587268276284),(1834,13355384914),(1836,307045703955184262902547415072),(1837,1058472371437559947),(1839,66499000698579723998519450),(1841,1058470170803527819),(1842,14905478146905801613352),(1844,114907086069792),(1845,121504155836448),(1846,15436726343),(1847,4464630041924447559759),(1849,986402131471908998),(1850,72544183234957690970783804),(1851,1843312),(1852,8855328947281171587153),(1853,481918149437284378),(1854,842269349062525062),(1855,4243233067748024541226),(1856,62128917250065),(1858,842273747645841542),(1862,508963389251903502),(1863,1135026960985759776),(1866,113252852121638),(1867,138548934877277),(1868,824251650273296430),(1871,8671010166567827783815),(1875,128104447197230),(1878,50583642456123),(1879,544992183451983894),(1880,8855419053355559501905),(1881,4612194984015730270287),(1882,1116992773346967574),(1883,15033663521),(1889,8633859946850014077069),(1890,1974368),(1891,8670879544034477555811),(1894,85771570855950),(1895,96768432914478),(1899,96766553079847),(1901,1058448728111824942),(1902,8486322025807343861928),(1907,43985767284783),(1909,32437740740622),(1910,8080516178031825715357),(1912,28110587807869520008265734),(1914,66526963794000),(1916,481917599077490714),(1918,1058466323519627465),(1921,119854485667862),(1927,8634112156672665083962),(1928,138546586230899),(1931,3948067134974747607087),(1933,126449139400718),(1934,63228093358106),(1935,2072688),(1936,63228026109978),(1938,132503030800430),(1940,136901614207129),(1941,1139513521673158810),(1945,15033630753),(1948,9596829722),(1949,10402136086),(1954,373842204747317262),(1957,1040432681274490926),(1960,563013732679901244),(1961,8523382166934332252302),(1963,508960090381090833),(1964,4243197043349052088346),(1965,1040445325121503367),(1966,486447589735653418),(1967,8670960626971792859293),(1968,111605799575566),(1971,224306882355276),(1972,56630755057686),(1973,563016481593196636),(1982,833266547921584281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563651 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c43bf80b70f21 0xec4382807309fe 0x69c2d48311012a 0x27c70b43b182ea) (w 0x11ae3bf86db0142 0xe94240c3650f21 0x1c42358887016e 0xec43dd8111034a)) (q (w 0xa4c0de87e7009e 0x21e43e687ed0fd2 0x2cc0d381750fc2 0x162a001c43d0006) (w 0x1d82027c45f0a9e 0x13c7b340b39a5e 0x10240cf807f166e 0x19dc3b341bd8346))) (q (q (w 0x16242c587ef0a02 0x14d44d2853b0ada 0x2f140bb83290286 0xa4e3ef87ed0be6) (w 0x1eec27c811107a5 0xc14983b180a6 0xa4e31e87e30fda 0x166c33c84a10cb9)) (q (w 0x5c59b875b0e72 0x2ecc43b89a51a06 0xec43ef8bc502ee 0x17cc2d4829307ca) (w 0xa4e3f187ed0f9a 0x54c0a7854b1425 0x5dc43b85891252 0x10221d8c7df178a)))) (q (q (q (w 0x13e41d880950162 0x145c14986d90fde 0x1f8c3f687cd0006 0x2f0409442938fbe) (w 0xa4c21ec7e307a7 0x13e44d38d608527 0x1243f187ed03aa 0x2fba235c0030526)) (q (w 0x1eec27c81111e76 0x101c3f187ed08d6 0x1b84149c0030526 0x287c093892488d7) (w 0x322a093c5a10aba 0x29a464086c90392 0x2c20081f705ae 0x2b42d08857159e))) (q (q (w 0x1b6c0938a67015b 0xc149885708d6 0x2f2c33941278b42 0x11ae2d088bd095a) (w 0x147649b88a715bd 0x28bc6b086e10439 0x7dc5838855003a 0x876203851d0096)) (q (w 0x166c32e86770a11 0x340c00b8b370eb6 0x14cc29a849d07ca 0x5dc19481430ac6) (w 0x17cc2d48bc51766 0x1fb43e682930006 0x164c48543298fbe 0x14ec2b185611126))))) (q (q (q (q (w 0x1ba2284c57f0a2e 0x67c0d1814f00fe 0xca402987bb0222 0x1f7c3f687cd0b52) (w 0x2a093c1270653 0x372c5d886f910e2 0x249424e84b309de 0x11ac37081110db6)) (q (w 0xca42d081270f76 0x2562093c0030526 0x2d540ea87bb0222 0x49c20380490a3a) (w 0x284a093c0030526 0x127427784eb09ea 0x50c0a9814f0a66 0x118465b42939bea))) (q (q (w 0xca66fa82930286 0x14f61d9848708a5 0x7414cc0310531 0x2a4442a804b128a) (w 0x3822b0c4070a7a 0x168405681f7132a 0x19e6548804a81c3 0xee40058117130d)) (q (w 0x22542ca8493091e 0x4e2364c5631826 0x2c0188dcf18c6 0x123c07a83b911a2) (w 0x304c44a85950926 0x339c3db41398ac6 0x2b636d80ac8773 0x1d9c07d84a109d5)))) (q (q (q (w 0x29940e78ef51222 0x124e33b84f9147e 0x1c0e33b87671de9 0x124c3dd81110c42) (w 0x1fbc3f484950566 0x15b451f83c1006e 0x3ccc0d3853b1522 0x1f7c3f184f91772)) (q (w 0xe642a787028927 0xf947a24399872e 0x4ec32e8c6b0e07 0xe8c4ee80f50b2e) (w 0x73c24a82b28e0b 0x65c38280371222 0x17241cc829301f6 0x19dc4b486a7065e))) (q (q (w 0x29945e286d90fde 0x2ee479981a700a6 0x5c43ef87e309f2 0x1f343f684bd0926) (w 0x18f409380030be6 0x129c14986e882e3 0x26d43308399075e 0x19dc164811109f2)) (q (w 0x5c43dd86d90fde 0x1f7c3f185a90c7a 0x1f343f684bd0926 0x5c600185f3024e) (w 0x14bc149c2990015 0x3ec1f2894516aa 0x69c5e28329088a 0xa663ef8bb91e66)))))) (q (q (q (q (q (w 0x2edc1d784a70dd1 0x14c3dd8111136a 0x5c43f48bc10532 0x16a43ef84931826) (w 0x12f43e680030be6 0x49c3f687e309f2 0x12f40d380030ac2 0x5c60938bb91e66)) (q (w 0x274c3148e551099 0x249424e85291272 0x13e42b3856d0ad6 0x2b0c0e742998fda) (w 0xe665328daf1bce 0x124e3dd8db70ce5 0x13e40d3828f0732 0x2c01880db0fda))) (q (q (w 0x1f8c14c89b71826 0x2ee40018171097a 0x124a147c1271e66 0x26dc005828f01c2) (w 0x69c00182991826 0x1f8c27c8f33097a 0x3860b887ed024e 0x1b242ca8b8d0fd5)) (q (w 0xca40818791112a 0x69c0298275178a 0x1fa43ef895d0f9a 0x38425e85630dc2) (w 0x5c609387ed0006 0x165432f8d270931 0x1fbc09c88950cee 0x285436d8eb503a2)))) (q (q (q (w 0x5c43dd81110592 0x1b843f687cd034e 0x49c4ae84bd0ac6 0xee209cc0e10006) (w 0x1eec58081430222 0x101c10e804b0a6a 0x12f42b187cd0272 0x4e6001812701c2)) (q (w 0x2ec44268b091505 0x19cc24e84ef074a 0x304c0d380ad0162 0x4e44db85a10dc2) (w 0x49c25e80e10ac6 0x26dc0058e9f0006 0x158c609813901b6 0xc09384bd01c2))) (q (q (w 0x80400a8ba6815b 0x108c4ce8a4e802b 0x21f400a88f881c3 0x2f145d98153029e) (w 0xc4402980158996 0x391a093c7df0b52 0x13c4d287390a02 0x2e541028cd08273)) (q (w 0x4e438b86f50d52 0xb2433b8b830672 0x49c3dd890102e3 0x1f343f687e70fbe) (w 0x35fa102c5a9015a 0x1c2c775898300f2 0x305428080e10ab2 0x5c410287e91bd2))))) (q (q (q (q (w 0x16a44d281270f76 0x1f342d380030a2e 0x1f7c3f187e70fda 0x24440e740e1815a) (w 0x358c08b80211586 0xa5c0e885c717aa 0x268c5e2887d11f2 0x1f9c3e685a700a6)) (q (w 0xce40a188e08043 0x129c1d786e918ba 0x4445db89b5093a 0x2fd46c141278592) (w 0xe9c1d7841d03c6 0xa7c14d83e907e2 0x21f45df88f91dce 0x845e287e91782))) (q (q (w 0x13e409387bb00a6 0x69c7998eb71772 0x1f9c3f187df01c2 0xc2d487cd0fda) (w 0x39fc77c4021815a 0x2dcc2b4814307ca 0x3a5a070c49d045a 0x13a424e80e1154e)) (q (w 0x39ac48d83a50766 0x21fc27c845d0b12 0x169c02989df0016 0x3863f387cd0092) (w 0x2b8c22e862f1aa9 0x1fb4010812909f2 0x8407087bb0fc6 0x1f8c05687ed0006)))) (q (q (q (w 0x65c1ba8e7a81c3 0xe941d984ed0542 0x69c2d380531236 0xac419c87b6824f) (w 0x1eec36c82c90fde 0x356400580ef024e 0x3adc5dc84f9091a 0x12407081a71e66)) (q (w 0x1fb43e680030042 0x3863f180ad0fce 0x107403b81530341 0xe9427684e9021e) (w 0x1174239846d1236 0x1fb43f184f90252 0x12bc72f405380a6 0x121c42f88591522))) (q (q (w 0x3adc077815d024e 0x1240ea80531e66 0x13e4740877f0b4e 0x1f8c3f387e90fda) (w 0x18bc5ba8a1480a7 0x38427c80530f76 0x843e687ed0fc6 0x8605680030b4e)) (q (w 0x43c231854d0e5d 0x162443b8145028e 0x2042658bb310fe 0x38608681a280a7) (w 0x49e0cf81431615 0x49a0a2ca750015 0x29020a3c11109f2 0x35c42ac875d0992))))))) (q (q (q (q (q (q (w 0x118c1d88589021e 0x14c204887702ee 0x16a431e812909f2 0x1f3401080030a2e) (w 0x2f143ef87e30fda 0x14e3f183d3012a 0x54c0a783af174d 0x20b8cdf509da)) (q (w 0x39ec77c825b05e6 0xa0c1008171032e 0x2f1402984f904fe 0x1fb401085a90fbe) (w 0x25411683110fc6 0x605687e70f9a 0x14ec0ae8eb715b5 0x17fc1f28b550a72))) (q (q (w 0x75425988570b2e 0x25411680010092 0x1fb43e680030042 0x63f180ad0fce) (w 0x14e0d18731033d 0x14c08681070de5 0x13e4088840882e3 0x227a0f1c7df0f76)) (q (w 0x165c7a285ff03a2 0x22fc21d843f0b8a 0x2a442b385870bbe 0x2edc24e81110a76) (w 0x22b2100c9b5074a 0x26dc29986bd0286 0x1f3436c820116ba 0x2ee475b87df0fce)))) (q (q (q (w 0x1eec5db849d0222 0x8400081e309f2 0x1fb43f18003015a 0x165c4bc85588403) (w 0x14bc514841707ca 0x14ec26089b712e6 0xe9c10087e9147e 0x13e45db89b5093a)) (q (w 0x1f7c0f18eb7035a 0x1fb400180210a2e 0x1eec3f180ad0fce 0x51c3f641e38002) (w 0x1eec100c7e3028f 0x17fa102c0030002 0xf945c4822d0b2e 0xac42298d590f6e))) (q (q (w 0x69c3f386d9091a 0x1a3c3088af8843b 0x165c7a985f914fe 0x6941c683e500e2) (w 0x15b40a1815d0a5e 0x4443f380031562 0x18bc10e8bb7093a 0x1eec3f687e309f2)) (q (w 0x78c1028eb71772 0x2b401087cd0002 0x2e0c46e86c084b7 0x184c2c1831d0d42) (w 0x8743f4825b0fde 0x127435583330662 0x8431789b5176e 0x78c05687e70f9a))))) (q (q (q (q (w 0x1f8c27c8bb91d6e 0x1eec10281110fda 0x8637080018002 0x1f7a0f1c6db0001) (w 0x1f343f38095002a 0x5618880ad0b52 0x23e40e88b2b1901 0x1edc5e287cd0fce)) (q (w 0x2b42d386e10e26 0xde45f942058002 0x2f14194819706be 0x1f7c3f487ef045a) (w 0x1f343f687e7012a 0x5d42b186e10db6 0xc2d48015040a 0x2a2200ac001015a))) (q (q (w 0x184c2c985fd02ba 0x1fbc4508509045a 0x1f343f687e703aa 0x8438987e90f6e) (w 0xc024800103c6 0x81600a80ad0b4e 0x1fbc116826110ad 0x1f9c04a81d50fd2)) (q (w 0x2b401081e30f9a 0xc10280150092 0x106c4f782a4802b 0x119438f85570c8a) (w 0xccc37a87070ea2 0xddc1bc84c113e6 0x184c5318a051206 0x1b6c3f788a10582)))) (q (q (q (w 0x15fc00185170592 0x1f9c3f687cd0002 0x5405687bb0fbe 0x1e8a102c0210fd2) (w 0xb5210ec7cd1102 0x50c3ad85350b3a 0x158c088819f00a6 0x81436d87ef043a)) (q (w 0x1f7c3dd80210fd2 0xc2d487cd0fce 0x8600a8001015a 0x1d02102c08d1ea5) (w 0x1fbc19c87b70222 0x8402482c903c6 0x2b43f387cd0006 0x350a0f1c0150f76))) (q (q (w 0xf9400589790b2e 0x8745bf8563136e 0x67c3db80710286 0x1b843f482c10346) (w 0x78c08886db0fde 0x1243e687e70f76 0x405680030042 0x13c44df4021802a)) (q (w 0x441ab81a483c7 0x1c4420d81e10bfa 0x1d4450a86ed0aae 0x198437a83330982) (w 0xddc1bc8315148e 0x5cc33b82c10c26 0x1fbc3f488a10592 0x1f343f687e7097a)))))) (q (q (q (q (q (w 0x145c2d486db0dc2 0x42bf80ad0006 0x5401087bb0222 0x6941d78d70843b) (w 0xa8c03a826d0dda 0x28d4499877f0412 0x1d6088845d091e 0x2c24297859705a9)) (q (w 0x26d45db83a5093a 0x1d43ef425b89e2 0x2a03ac7e716ba 0x165403a804918da) (w 0x184c3db888d04b6 0x1f9c3f787e90582 0x1b8436d87cd0fda 0x8740ba8563136e))) (q (q (w 0x5401081a70f76 0x600180ad0002 0x2d42001c49d0231 0x3c740b481090836) (w 0x14043124015801e 0x119c6f48c15134a 0xcec7348d6a8043 0xf945248b8480eb)) (q (w 0x9d4472845b007a 0x1d9a01ec0710872 0x27dc4d785010a0a 0x186c2fd41198a82) (w 0x173469c41698452 0x8a63088640843b 0x95c0cf8b911909 0x17e45ec804706ae)))) (q (q (q (w 0x21e212dc2f71a22 0x3f2130c1430a6a 0x95c0cf81c701fe 0x2f6412d804706ae) (w 0x3f617b8d110bf2 0x11644af807117c5 0x95e22e812881ff 0x1fb433883a501fe)) (q (w 0x2344c7425b8fbe 0x9b60a188791822 0x1f8443c8f5906c1 0x18241f284070446) (w 0x682147c7cd0c0e 0xe9413685b51b7a 0x117423b80ff0efe 0xa3c3088c1b0c82))) (q (q (w 0x1f8c01087df04b6 0x1fa42e587cd0b4a 0x448087e50fda 0x3fe3f786db0be6) (w 0x15b466a800304c1 0x50c43c81490f46 0x141474040038f9a 0x8c437282fd170a)) (q (w 0xa44524897b045a 0x1f34736843900da 0x16cc00c83a50fce 0x1c43f285cb0576) (w 0x1c403682908033 0x8c4116825e8463 0x643f08e6d0092 0x74433883a50f9a))))) (q (q (q (q (w 0x1f943f485cb0b66 0x1f9c00181a100e2 0x1f8a00cc7ef0576 0x3fc00c82318db6) (w 0x43f687ef1202 0xd5441585328033 0x19dc32e865f093a 0xd5450e40ff8286)) (q (w 0x19dc7b586c30a76 0x228c3dd425b8286 0x4e43798171001a 0x96c308828f0fbe) (w 0x16940a9814f01fe 0x400c87ed0f9a 0x1f7c05d8e4681ff 0xb243dd807509f2))) (q (q (w 0x1f3432e865f01a2 0x1dd203ac00f0cee 0x22342a7854b06f2 0x19dc3e68f6b0d86) (w 0x1e416686f28177 0x88c3ef83610272 0x2ec3088609051e 0x67c0d0800f00ea)) (q (w 0x169408c87e101fe 0x6433b87e50f9a 0x18f42f980010fda 0x21143f440759d8a) (w 0x6433b80010fca 0x23dc64240ff8fda 0x1e4416482c51122 0x187c24e83371206)))) (q (q (q (w 0x1e8c12d85330c3a 0x50c43c81490a12 0x1f8c27886770f9a 0x1dfc4fe801484b7) (w 0x224409d813f0262 0x1f343f087550f46 0x67c07d81a10fc6 0x73c078800a802b)) (q (w 0x375c01a8031091e 0x70409d813f0b2a 0x27f43db877f0df2 0x68403887df178a) (w 0x28e423e8c3481e3 0x1e4400a850901e2 0x68407d812300e2 0x3fc3f1825b033e))) (q (q (w 0x213c65784f1065e 0x16942f980750fd2 0x6433b86b90fca 0x1dca00ac0010fda) (w 0x13e42c486a70a96 0x2e0c3f280bb0c32 0x3b143e682c50cee 0x19dc00a84d50fce)) (q (w 0x1d600087ed0032 0x2284657861301f9 0xaec3f380750fd2 0x43f287cd002a) (w 0x1fb400c86770d72 0x662218c14802b 0xa7203acc910655 0xe8a05dc7fb033a)))))))) (q (q (q (q (q (q (q (w 0x324414a40f18ae6 0xb64196407580ea 0x2b9203acc9100ea 0x117451740fd8222) (w 0x3fe56d887f0a76 0xcec09c800d0de5 0x1edc0c081828247 0x67c07d8177075a)) (q (w 0xfe2098c1a100e2 0x2ebc2248419008a 0x2c54434413b821e 0x5458b41838fbe) (w 0x2e1c3f487e50fda 0x141a12dc7e30002 0x262c60a85050a02 0x37e412d8541135e))) (q (q (w 0x17cc43c87ed0fc6 0x1f343f088690fd2 0x4c4058425b970e 0x21e43f287df04bf) (w 0x1b6c3e687e11086 0x96e00a800104b6 0xcbc29384e3122d 0x1e44433886107ca)) (q (w 0x32540ea8103000e 0x2c443c87e10fca 0x210c434807104b6 0x1f3400a8b870fd2) (w 0x96e3f080010fda 0x9363f0824d0fdd 0x1ae436c8b170fd1 0x1fb400a824d04c3)))) (q (q (q (w 0x9b600087cd0fca 0x1bcc3a984651ced 0x308403c80d10982 0x1f9c43c87df14be) (w 0x1f844218869001e 0x25843c8400f8f9a 0x28c3bf81bf016e 0x184c51a87a31836)) (q (w 0x172c36d87ef029a 0x1f8c00786e10fd2 0x1f9c434807104da 0x1f343f0887904b6) (w 0x3e00087e50fda 0x4e409181710f75 0x53c36c80a38fde 0x1fba091c7cd02a6))) (q (q (w 0x1eec36c81710272 0x3ec3db807900ea 0x48c0cf81770342 0x36c00087ed0f9a) (w 0x1f7c3f1800f002a 0x1d45e0887e80eb 0x219a03ac7e30fda 0x48e06d8407027a)) (q (w 0x2e4c6b081d501f1 0x50c091847f10be 0x1242038c11186a 0x400a807501b6) (w 0xf9405d4075801e 0x5243d185630a6a 0x145c3e680bb8286 0x53412f819e829b))))) (q (q (q (q (w 0x1f9400a87df0db6 0x53603a800f0002 0x10e461a81231155 0x1d40a6812381b6) (w 0x1d600780150002 0x335424e84f914f9 0x54c0a787a30146 0x1f943e681430292)) (q (w 0x1fbc50681388147 0x68403f807904c2 0x1f943f680a3033e 0x28e0008015001e) (w 0x4e63dd885703a9 0x12427c81270222 0x3c3f680a30fbe 0x1d400085a3002a))) (q (q (w 0x14cc2b187a28147 0x2ea0a6c1430292 0x13d423240bb8a2e 0x1fbc4668a350b7a) (w 0x1b8437986db0fd2 0x43c05d81a100f2 0x1f343ef829d0212 0x3c205dc5170fca)) (q (w 0x14d43c883fb1122 0x12742568563145a 0x50c0a4814d0f46 0x267c09c40f18fc6) (w 0x1f8c05d804901e2 0x1d42d187e70146 0x543e687ed001e 0x43c3b8400f8002)))) (q (q (q (w 0x2adc1d685d71012 0x3da427e8746802b 0x1fec0cd807f00f2 0x13f453d40758a4e) (w 0x1d428c8a7d09de 0xeb42eb85470a8a 0xf9c39686848147 0x1d642918525093e)) (q (w 0x24f205dc7350ed6 0x2ec52780750e5a 0x1d205dc3ad0eb2 0xeb461083ed149e) (w 0xe942738ac481e3 0xe5c20f86248273 0x272c0468ec6829b 0x96e2298457074a))) (q (q (w 0x97e2ad839b0e9d 0x16d2130c6151ab5 0x13840d287470022 0x2eba136c4e309fa) (w 0xfbc0cd810f0796 0xa6625280f11ed2 0x2ee07880bb0b3d 0x2a1c1f7826d0531)) (q (w 0x3c629285230b96 0x1e406b86f319c9 0x9b60d28c5f09de 0x127410d8ccb0a5d) (w 0x158c27684ef09e2 0x14bc278894a8543 0x1fec22e83e50436 0xeb4150819b175e)))))) (q (q (q (q (q (w 0x1d2150c563034e 0x541848a7d0532 0x204c451407589f2 0x3bd2151c7e30533) (w 0x172c78f42a58d8a 0x150429f87ef15fe 0xe941d5849f054a 0x6944da8bb700e2)) (q (w 0xa8c3dd81111e06 0x1f8443c80750fbe 0x1f8c27c80010fca 0x88203ac00f0fda) (w 0x7ac55984d70a2a 0x73c01982b50686 0x2f0401882b31222 0x1eec5d788a308ba))) (q (q (w 0x3da44da80fb0336 0x2ee479987e5034e 0x1f7c3f687e309f2 0x425e80339cda) (w 0x234703419b801e 0x28540e881db0f6e 0x1245dc87e50f9a 0x400782a30f76)) (q (w 0x76c47c408d874a 0x11643f387b700e2 0x7ae246895f1066 0x215466782610fcd) (w 0x1fbc261856d15fe 0x1fa458d85cb109e 0x2edc24e808d03d6 0x1f344da83a50756)))) (q (q (q (w 0x13e45dc87e5097a 0x1eec03a87ed0fc6 0x4007819b0546 0x2ec05180f080eb) (w 0x1b843f486710b96 0x1fb43f08879002a 0x39b43ef80750fca 0x1f92046c001001e)) (q (w 0x43ef808d0542 0x23603a800f097a 0x117415d8229051d 0x1fa43f789c30aaa) (w 0x1b8436d88cd0ae6 0x14ec1f28a2d0f22 0x16945478f210946 0x1d43f287ed034e))) (q (q (w 0x3c43c87e1011a 0x165c45f40a38002 0x148c09c849d0ce2 0x1fb429d85910ade) (w 0x3ec70089b28177 0x27c72081a516d6 0x165422e885d107e 0x27a41d0850b01ea)) (q (w 0x1dfc36d80bb0ae6 0x23425e81a71aea 0x1fb405186e10fd2 0x1f8403a87e510f2) (w 0x22fa04fc001001e 0x19c42ca859712e2 0x149424e81390a76 0x35a412d83e50a4e))))) (q (q (q (q (w 0x69c04f86db0916 0x28c37087e9011a 0x1d43f288790fda 0x27e000800f0fc2) (w 0x28d430980a50c85 0x2ee3bf86db0fde 0xf0424f83eb08f5 0x14ec59e85230a4a)) (q (w 0x19d43b440f18afe 0x16542788971109e 0x122c3f78a3501e2 0x1f9c05d809d0db6) (w 0x1fa42e5809f0b46 0x1f8443c80a30dc2 0x3c25e87ed034e 0x10e403a80010fca))) (q (q (w 0xd4c63c409f811a 0x19dc15d87e709aa 0x1fb42d2897f1142 0x1e42051c7ef0fd2) (w 0x2ec032892f0a6e 0x26dc3f3800b03aa 0x1b6c46680a30246 0x158c02486e10fd2)) (q (w 0x69c03a808d013e 0x3c25e87ed0f9a 0x1b74007c0010fca 0x23636b800e80eb) (w 0x27e3e889f70fb9 0x1e62051c07f01c1 0x73a05dc37f115e 0x14d2070cdd71bbe)))) (q (q (q (w 0xac61840f1943e 0x2c0fb8b8105ae 0x215c4eb8d1d081a 0x2262091c5a113aa) (w 0xd1457d413982c2 0x66e101871482c3 0xc620f5c1ef039d 0xb24675814f0336)) (q (w 0x68c476858c8337 0x74443142298c5e 0x4e61ce813884b7 0x2592130c9e707b9) (w 0x8ac17f428f874a 0x127425382f91256 0x198c32f81d903a6 0x4441648315142a))) (q (q (w 0x388442d813e8457 0x2e24014801f004a 0x37c6d942a18b8e 0x14f4495895f19fe) (w 0x2a440ae83b31dfa 0x37e4de8407034e 0xc410c8497018d 0x358c2e08c8115ae)) (q (w 0x3bc2063ca6917aa 0xe9c1d78bb70836 0x86602289b5147e 0x894378875b19dd) (w 0xd741ad814f166e 0x7641648d851b1e 0x7447198318844b 0x3c420083a314d2))))))) (q (q (q (q (q (q (w 0xa9608881430332 0xcbc3278b1f027d 0x74418c8317057e 0x27ac1d18a69006e) (w 0xace2d0840d0802 0xacc4e98139159d 0x6b40d887a50f26 0x6946fa8d17175a)) (q (w 0x1edc08881a7054a 0xf8470a41398b42 0xe943cd884d1712 0x193c24e84ef176e) (w 0xc6418b82bf065e 0x9841d18a6903a2 0x69c09c86d7132a 0x11ac2d087bb0222))) (q (q (w 0xe942ee8ace8273 0x3ac45df8ee707ca 0x55c0b587cf1096 0x8620b5c7b70332) (w 0x5445df86a309e6 0x2d3a0d6c111034a 0x2baa0d8c45b16a6 0x14d429d858b08da)) (q (w 0x86630985fd07ca 0x34e460a8f570105 0x20e37586f30df6 0x77c0d180130b69) (w 0x5342c541df821a 0x22cc58c414d88da 0xad62828adc854b 0x6640ed889f1c9d)))) (q (q (q (w 0x4f41de42c58222 0x4f631a89130746 0x33c17982d10341 0xb3677c8e7b033e) (w 0x319c7ab83c70aa1 0x2e1437986fd17b6 0x1d0448282cb03a2 0x27ec13a85170092)) (q (w 0x68c4fa80711e1e 0xb4621c87d50fae 0x1f416582c311e9 0x291a16ac1a30632) (w 0x127433a8bb70b02 0x76c03e8a0285b3 0xa7c39042f7807e 0x393c6f282d304aa))) (q (q (w 0x8d217cc19901a6 0x379402182550de2 0x41c086819d1c9e 0x6840228bbe8087) (w 0xbdc0d1407980f2 0x19dc08c4235833e 0x1f746be87d88233 0x2a4a17bc7d10efa)) (q (w 0x13cc2338c15075a 0x53438542fd89ee 0x53615a8e590a02 0x2d0c089865b09dd) (w 0xeb4486807b0216 0xe8a03dc5f303b6 0x154c597410b8bce 0x33642ff42ff8c26))))) (q (q (q (q (w 0x412184c663093a 0x8ec3db410589fe 0x91612287b68477 0x1eda0f8c1f10f6d) (w 0x7d43db40918122 0x79e0f387b683eb 0x24a18ec8830f6d 0x90c3db409384ea)) (q (w 0x7ce0f987b68487 0x26a145c28b0f6d 0x23c3db409b84ea 0xa1e14387b6811f) (w 0x1eda0f4c1e90f6d 0xa143db42ad855a 0xca613a88c4850b 0x1eda19bc60b0f6d))) (q (q (w 0x24843db4339923e 0xd5613a8a008687 0x1eda1adc2751381 0x21243db435d9186) (w 0xdfe59087b686bf 0x25321c6cb4f0f6d 0x46c3db439784ea 0xe6613a8b888237)) (q (w 0x1eda1cdcb670f6d 0x30343db43ab9792 0xee651287b68763 0x1eda1decbdf0f6d) (w 0x2f343db43cb96b6 0xf8643587b687a7 0x1eda1f3cc370f6d 0x32c43db43e9997a)))) (q (q (q (w 0xfc669487b687df 0x34921fccd310f6d 0x33b43db440984ea 0x10ee6a287b6883b) (w 0x322a221cce30f6d 0x2aec3db444984ea 0x11ee6e687b688e7 0x1eda23ec275131d)) (q (w 0x9d442944939c1e 0x125e59287b6892b 0x1eda24ccb230f6d 0x1be43db44a79c82) (w 0x130656887b6897b 0x26a2248c4910f6d 0x9d43ab44c384ea 0x135e5af87b68993))) (q (q (w 0x27fa270cc290f6d 0x9d45b244e384ea 0x14065a287b689cf 0x1eda282c2751d85) (w 0x9d4540450796c2 0x142e65687b68a13 0x1eda28acb470f6d 0x9d445c4519903a)) (q (w 0x14de31387b68a53 0x1eda21bc4370f6d 0xe443db453f9dba 0x15367ad87b68723) (w 0x1eda2a9cc570f6d 0x1a643db455796b2 0x156e33287b68ab3 0x1eda2b0ccdb0f6d)))))) (q (q (q (q (q (w 0x31543db45699302 0x15ce6ec87b68adf 0x1eda2c1ce2f0f6d 0x30243db458d994a) (w 0x164e68587b68b23 0x1eda0f2c1e50f6d 0x21cc3db459f980e 0xf7e1ef87b68b67)) (q (w 0x1eda2dac9cd0f6d 0x9d41fe45bd9a66 0x17366e387b687fb 0x1eda219c4330f6d) (w 0x32643db45dd96f2 0x179e5d087b68bbf 0x1eda2fcc6a50f6d 0x39f43db46079922))) (q (q (w 0x186645887b68c17 0x1eda30dcd490f6d 0xaac3db461d9a86 0x187e69587b68557) (w 0x1eda214c4290f6d 0x20dc3db42398472 0x29e05387b68c4b 0x1eda25dc4bb0f6d)) (q (w 0x1b9c3db46238c46 0x92e12587b68c4f 0x1eda132c2650f6d 0x7f43db417d82fa) (w 0xabe15787b683fb 0x1eda135c27504d5 0x1d043db4295852a 0x196e71387b68c53)))) (q (q (q (w 0x1eda2d6c5ad0f6d 0x2243db4247848e 0x6060c087b68113 0x1eda332cb390f6d) (w 0x9d409c42d185a2 0x38607087b68273 0x5aa0b0c1610f6d 0xf43db416b84ea)) (q (w 0x1a3e41987b6807b 0x1eda34ccb010f6d 0xaa43db41b18362 0xac615887b68553) (w 0x1eda102c2050f6d 0x15c3db40bb8176 0x9d613a82a080af 0xa02150ce110e01))) (q (q (w 0x2152050c0a50142 0x2a42052c47d129e 0x29605284070a7a 0x96a350c53b147d) (w 0x211c09e425b874a 0x172c708814c827b 0x13f627e872e829b 0x1202351c1d11ad9)) (q (w 0x5c41d444819cda 0x305403c89f70a96 0x2ca43ef8bc1009e 0x1f943f187e90fde) (w 0xea63e6808d0be6 0x101c16f8a1f0095 0x1f840ab86be85bf 0x127429746a58fde))))) (q (q (q (q (w 0x4441f284ef143e 0x14be3f187e91072 0x1a944bf87df075a 0x169404687e50f9a) (w 0xea2353c00f0dbe 0x37aa1d4c00f0dbe 0x4f2354c7ef1782 0x219a09ecbb91362)) (q (w 0xf940208b85001a 0x3ab44bd81a5094a 0x1f8c2a0811110f2 0x2743f087cd0872) (w 0x2343f78bb91362 0x4f635383a9027a 0x9b40eb833d0629 0x6642c084f70b6e))) (q (q (w 0x2a8452a81110b2e 0x1fa45e0852f1d1a 0x3ccc09087ef0fc6 0x1a7428b87df075a) (w 0x1fc17741d78fca 0x1f8c3f48e8d0222 0x1f7c0eb87e100ff 0x1a9c04687e50f9a)) (q (w 0x4f609e800f0752 0x257c04584870cf1 0x165c2db83a508b6 0x290a0ebc47d080e) (w 0xc641bb88b506a6 0x4441638d070c6e 0x76c3f18541058a 0x75c3f08f330242)))) (q (q (q (w 0x2ee40ed807b0fbe 0x5d43f287cd0fde 0xea4353808d0d3a 0x3c36f813d001e) (w 0x4f60aa83f680f7 0x14820ebc8430fc1 0x75a136c60f07ca 0xc462d41d78222)) (q (w 0x13dc101833c858b 0x28544f986210b02 0x4843f18111136a 0x60a163c2c91e66) (w 0x1f8443c87ef0a82 0x3a5c1bd41838fc6 0x1ee03a807a85df 0xa7641181110539))) (q (q (w 0x1f8c3f084f91569 0x37c6b043538fda 0x37a407f835281bf 0x1f8c3f684f9087a) (w 0x101c5ce437b8fd2 0x83e10781ce8753 0xfde09f830711d2 0x1b5c056c0ad00f5)) (q (w 0x16de3518318890f 0x1f8a310c0df1d6d 0x1a8e24386378d52 0x1a9e3f18541151d) (w 0x1a963e684870d49 0x1e8a35ec3a509dd 0xb242158a0502ba 0x2c24387cd0fde))))))))) (q (q (q (q (q (q (q (q (w 0x12403d84070d32 0x75e0eb87cc8d7f 0x165c11546bf8d7e 0x1afc35287cd08fa) (w 0x1ce41e28a5a8457 0x1e40b846bf8e86 0x13142a786bf02e3 0x1f7c5e08de90b16)) (q (w 0x17cc3f187ef0fd2 0x8ac24387cd0a2e 0x2b436e822b0d46 0x1a64310800a8457) (w 0x3ada310c4070092 0x1f341648bb9014a 0x29603d822b0c42 0x78419e87171a71))) (q (q (w 0x27cc1d783a70406 0x3ccc1638121142a 0x78616487ef0fc6 0x27cc0d283570449) (w 0x2f140888ba5142a 0x1f3424387ef0592 0x78403d85a9014a 0x1fbc3ef8bc11542)) (q (w 0x1a742d487cd0fc6 0x1ec1158487015a 0x29605686dd014a 0x1a920f0c9b11d9d) (w 0x29605686df014a 0xe8a112c4b115e1 0x2c1128b7b066e 0xb7c239861d086e)))) (q (q (q (w 0x1f7a115c5a1153e 0x1f343f187ef037a 0x2b436b81111652 0xcde259864e837b) (w 0x6f605686df0379 0x2411283fd0745 0xe8431d8448844b 0x2a6417484b7039a)) (q (w 0x2a7c11582250ce6 0x8ae2d086d705be 0xb5c5e581f50015 0x14bc15983a501e2) (w 0x168436b846b097a 0x1f7c7998bb9034e 0x1ec052822b0222 0xace05681bd0622))) (q (q (w 0x262c51f84f717f5 0x21e42a08ead18be 0x1f8c3f482b30fc2 0x1f7c36b87ef0f9a) (w 0x44418880ad0456 0x2b436f80a500f6 0x37d409c816a8567 0x16843e687df0222)) (q (w 0x1ec052822b0566 0x1b7c0de80ad0622 0x1ee05686dd015a 0x1f4c08882d1133d) (w 0x1bb2052c07b0fb2 0x27cc6b8867d0406 0x310c0b4899f142a 0xc443f787e70576))))) (q (q (q (q (w 0x44c31440ad8592 0x294164808d015a 0x3052052c07b0092 0x1f9c3098171043a) (w 0x1f8c3f787e90fbe 0x2943e6808d0fca 0x26c45cf40a580f6 0x1f7417b809f12f2)) (q (w 0x1f5c3ec87d30dae 0x294007807b1e1e 0xb2403d831e813f 0x60a04fc09f014a) (w 0x29404f87cd011a 0x28544cb89f2813f 0x19dc0b4867d0592 0x29616485990cbe))) (q (q (w 0x294056c08d0fdd 0x1f943e68f330242 0x27e03d809f0fce 0x209c3fb80211035) (w 0x2af2010c811104a 0x25e460a866307ca 0x1fa43ef87e70576 0x3a052c7e30fde)) (q (w 0xa243f341138dbe 0x1fbc3f487df0fc2 0x44c04f41398fca 0x3c5c31f8c26813f) (w 0x1fa43f382bb189a 0x1ec3e683110fca 0x6000809f813e 0x267c0a980110335)))) (q (q (q (w 0x4650a811115c6 0x420b4c6d70001 0x463e6809f0b52 0x1a740e88be1058d) (w 0x1ec2d3800f142a 0x1f340b4809f0fde 0x1b7c00040118022 0xb0405640018022)) (q (w 0x43e687e90fce 0x11dc325400180f6 0x12e2008c7e90efe 0x33540c884d101de) (w 0x21143f1409f8ada 0x5a604686e2815b 0x86404183590e55 0x50c0a7803f09ee))) (q (q (w 0x4444cf8ae30452 0x1a743e6800103ae 0x1fbc3f387e902d2 0x20e03d808d0fc6) (w 0x5c42a583cd0e71 0x37a460a8ac1009e 0x1fa43e680830fbe 0x2343f187ef0fce)) (q (w 0xde438e404f80f6 0x24cc49685cf06ee 0x20e2c28581146a 0x26c422c8af110bd) (w 0x39b45dc807b0b46 0x26d45db83a5093a 0x1f3400081b30106 0x1fbc3f387e902d2)))))) (q (q (q (q (q (w 0x1ec046804f0fc6 0x12b426f40838fca 0x53e34585670a1a 0x13dc317416b840a) (w 0xfac1bb845b0d06 0x24b4523849f07ca 0x21e42a08ead1316 0x44d8816b0fc2)) (q (w 0xbfc3d181690d3a 0x1fbc03d87e70f9a 0x391404187e9011a 0x60278bb90fc6) (w 0x24b41bb83790bb5 0x28aa0b5c58109ee 0x5ac4da85870a9e 0x29745608aa10412))) (q (q (w 0x1f3400087df1782 0x1f9c3f481690d3a 0x23402787e30fde 0x604185a900f6) (w 0x1f9c3f482c10f99 0x404687ef00f6 0x13e0a78f528003 0x203dc25b06c9)) (q (w 0x3c4426a40018226 0x1ec67440838fda 0x44e27f807b866a 0x1eec000c0750001) (w 0x5a612687cc829f 0x3c36b85a505be 0x1bcc3b7416b8fc6 0x128c4bb8f2082e3)))) (q (q (q (w 0x5a60b487e28307 0x1f9c3f782bb12f1 0xf940d9c7e90337 0x53c046881310ce) (w 0x153c7ab41bd82d6 0x1fbc0cd877f07ea 0x54c4348a110e86 0x26c43f187e90342)) (q (w 0x1f3421c81bd00e2 0x5a20a9c16b011a 0x204c36b8867080e 0x2a0b5c14f001e) (w 0x75e02481bd90ae 0x204c0b585a302d2 0x3c0a9814f0dae 0x12cc5b8832682d7))) (q (q (w 0x204c00582e5137a 0x80c2d181bc8407 0x1b5c04781691026 0x5ac0078153029e) (w 0x54c04a814e82a7 0x26c44b380e082a7 0x204c5dc8f330016 0x40a987bb094e)) (q (w 0x259c32d81ce82d7 0x1f841118e731d9e 0x219c1f28183124e 0x3ccc3f289b10b32) (w 0x23920c1c8131772 0x196c11c8ecf18c2 0x60c0eb89d7039e 0x168c5dc89b11d32))))) (q (q (q (q (w 0x1f340b587e7001e 0x40a987bb1026 0x38419f857282d7 0x204c5dc8f331362) (w 0x2ee402b8eb681c3 0x43dd80e1034e 0x3c36f815302d6 0x38663e88e480af)) (q (w 0x1fa43f38f510fdd 0x15e03a805682a7 0x5ae42c848308b1 0x11f400786d702d1) (w 0x115a0c1c0570b4a 0x5742be842d01b6 0xb9425986871256 0x124203804b0016))) (q (q (w 0x60c0b4800f1026 0x24a0b4c08d029e 0x12c2b286350a7a 0x3d9a049c049080e) (w 0xecc33c87a315aa 0x11b422b895f00e2 0x1f8c2c4858b08ba 0x101c02587e90a76)) (q (w 0x60e0b4814f1026 0x60e0c187ab02d1 0x275c11289bb1a39 0x60c2d089d5153e) (w 0x53c409805702d2 0x5a600786df001e 0x388c42f8af50745 0x35440778e21006e)))) (q (q (q (w 0x204c6b4800b022a 0xd1c5dc8eb7034e 0x37c00541839e66 0x60c75b88130092) (w 0x1fba0dec00f029e 0x80e3f0808d0d4e 0x2a10cc169037a 0x275454f82251282)) (q (w 0x60c0de82190b42 0x3c0a7881300ae 0x5a600786df02d2 0x67c15f80fb072d) (w 0x4d43f7800306c2 0x1f943f386590576 0x1fa402b81690f9a 0x75a001c14f1026))) (q (q (w 0xb320c1c5a31026 0x43e687e710f2 0x60e0c181bd80ae 0x9f46c8829f038d) (w 0x53a10ccb8f11f2 0xe00181690306 0x3ac27488b71ba9 0x14c41d2849d003a)) (q (w 0xf94548815d0eda 0x184c17f85fd0f46 0x12436b81d50fde 0x53c2d387ab153e) (w 0x1f9c3f487cd0006 0x15c0b487e30cb2 0x335463d4003801e 0x2c42b84b30b2e))))))) (q (q (q (q (q (q (w 0x50c0a480490f46 0x400182cd037a 0x1fa43e6814f1026 0x15c0b486590fce) (w 0x283c0ce86d28007 0x116402e8b6e8293 0x1b7c001405d90be 0x4d43f44003801e)) (q (w 0x5a43e687e7045a 0x251a0c1c7ef00ae 0x38846a8818f0152 0x2c08a80ef02ba) (w 0x69c40980491522 0x2a679983471772 0x80c05484a90fd1 0x1fbc0c187e5153e))) (q (q (w 0x3dc00785a7011a 0x5a43f3822d029e 0x2a600187cd00ae 0xfcc29184a50431) (w 0x1fa43f1898b0a82 0x272473d82f306f2 0x1fbc0eb87e102ae 0x204c2d187e50dae)) (q (w 0x5120abc7e7045a 0x2a0a2cf330092 0x204c0018f3312c6 0x116a0aec14f001e) (w 0x268433687b10b72 0x3d435b801d0f3a 0x174345850d1c42 0x574004808700c2)))) (q (q (q (w 0xd1c5dc81a702d2 0x204c00181451e66 0x1f8a043c14f001e 0x184c363815d8a82) (w 0x1f8404383750fd2 0x55c36b87ef028a 0x15c3e687e70152 0x3dc0b4800f1026)) (q (w 0x3c36f814f0006 0xbf46f4400380ea 0x1f7c3f485170be6 0x2ac3f287e30006) (w 0xc3f186a9029e 0x1e2c3ef4057811a 0x1f8c0018087978a 0x14a02bc0570fd2))) (q (q (w 0x28d41e68d3914a2 0x1fa43e68de90b16 0x1f8c5e087e70fbe 0x1b5c00180570fde) (w 0x27dc3df4053801e 0xc8432a40578f96 0x14a046c5a10246 0x91a029c00f0dbe)) (q (w 0x1f941d680a9810a 0x8ec34d40ab8dae 0x259c0e78e210a26 0x2ac005811501de) (w 0xd1c75b87df034e 0x16cc0b085a50006 0x3ccc00087bb001e 0x2f5c7b440ab80a6))))) (q (q (q (q (w 0x18e42e480fb0606 0x7442d8832b064a 0x2ac3f383930b32 0x1f7c1d68f33068e) (w 0x1eec00780030fca 0xcaa055c00100a6 0x2a0a2c11703e2 0x51436b89630152)) (q (w 0x2ea054cf33068e 0xd1c0a2800b13ae 0xeb405485a31e66 0x1eec00187e50fbe) (w 0x2ac43080530002 0x14c3dd8f33068e 0x3b9a054c00f0002 0xc3ef87e31782))) (q (q (w 0x1f7c3f283ad0152 0x2a600786df0006 0x2ae0298503001d 0x2c0e78583191d) (w 0x2f5432d82ad022a 0x19947a58561028a 0x2ac054800303e6 0x14c3dd8f33068e)) (q (w 0x102205dc00f0002 0x6340ca883b00a2 0x73463880f30692 0xd1c0d3832705da) (w 0x3c00080530f76 0xf945ce405180c2 0x37d45df87e10286 0x1f7c3f18bc5016a)))) (q (q (q (w 0x14407d87cd0006 0x3ccc69e8eb70016 0x2ac05480010f76 0x14c05d800f0fd2) (w 0x10b41c780c480a3 0xe8c03489a119ba 0xc9c28981cf01ce 0x3bc4b3809b1c42)) (q (w 0x1b5c0288009022a 0x2ec75b81a70006 0x2ac0548af31a7a 0x14c3dd8f33068e) (w 0x30f2004c00f0002 0x101471088d50af2 0x2c69080630482 0x258c0e78d1d011a))) (q (q (w 0x48c2d081ed13ae 0xd1c0d380030caa 0x34f475b80090dae 0x1eec05580a91e66) (w 0x26007800100a6 0x1f343f38597184d 0x34f405d800317aa 0x1fbc00487e70c26)) (q (w 0x2ac3f480a90dae 0x3c00087bb1e66 0x74474a400180a6 0x243f3822d0002) (w 0x1b7c05d80030f9a 0x181c0444001801e 0x1d400040038676 0x1f8466487908003)))))) (q (q (q (q (q (w 0x14e41ad8b9c8013 0x1f8c4a487ee801f 0xd4400040518fda 0x183c20387de80a7) (w 0x1fea031c001048a 0x183c1f281fd00e2 0x1a600082450b4a 0xa5c3f48c1b0fd9)) (q (w 0x1a40038a6f0886 0x18c0618611048a 0x18e3f280010b4a 0x35b40e8814d0fc9) (w 0x1fb43f180db1d6e 0x17cc35c8b410fd2 0x1f92034c001048a 0x36c6b681d119c2))) (q (q (w 0x16f42cb87e90fda 0x4031824500d2 0x2f0414b864680c7 0xe2c303847b03f6) (w 0x1fb43f187e50b96 0x412280630fd2 0x2544048800a80c7 0x9142da84070362)) (q (w 0x294c2d281b70002 0x1a60008439080e 0x403185a50975 0x58c75b899e80eb) (w 0x36c3dd874d0286 0x2a03ac0750002 0x29342ad82670912 0x16f42d2886f12a6)))) (q (q (q (w 0x18c03a86d71912 0x114a031c001048a 0x19c41f283a504ae 0x1f9c3f682bb0522) (w 0x1a5c31986d480eb 0x29b42b68cd51152 0x23600081630712 0x2a6111806300e9)) (q (w 0x30542208cb30aa1 0x1f7c3d18671134a 0x1fa43f182bb0522 0x28c2055c7ed0f76) (w 0x8414880ab07ca 0x2b8205ac0010d72 0x29b42b68cd514ae 0x40b183891462))) (q (q (w 0x18c05480b48177 0x23405d40a98446 0x23603180a91d6e 0xa5c0d081b50efd) (w 0x35b40fd80711362 0x1f8c3f28c1903a2 0x1fb43d187e70fd2 0x1c6c11940a99d6e)) (q (w 0x2174320855104ba 0x1e415a85cb182a 0x1f7c5e080ab0f46 0x1fb43f487e30fca) (w 0x8601080531d6e 0x2345a08eb70152 0x1e600080630d72 0x20b441081351069))))) (q (q (q (q (w 0x203c70e8bd8811b 0x1e603c86e28157 0x2b8c0a1807116fd 0x4d41f287cb133e) (w 0x2f3c47540b5924e 0x459f83730236 0x3161f28b7e8177 0x17f2073c6d700f1)) (q (w 0x2b8c3098071018a 0x1fa405a87c31046 0x48e2cc8822816b 0x1fba055c0ab1021) (w 0x1fa43f387e5026a 0x88c03180e7029f 0x55e16d800081cf 0x20b0c2dd0001))) (q (q (w 0xe0400041698706 0x63e11f80008307 0x20cac2490001 0x1d2400041b5848a) (w 0x59e0b38000837b 0x20b2c1650001 0xda4000416382c6 0x57e0af8000839b)) (q (w 0x20adc15b0001 0xdbc00041d786d6 0x80e1b8800083e7 0x210cc36d0001) (w 0xdcc000421d8712 0x8ae02982d2844b 0x2116c053059d 0x8dc000423385c6)))) (q (q (q (w 0x8e61218000846f 0x211dc2e70001 0xd8c000423f85c2 0x8f611e80008483) (w 0x2121c3870001 0xd9c0004245870a 0x9263188000848f 0x2126c8850001)) (q (w 0xd54000425791c6 0x976539800084b7 0x2144c9510001 0x2474000429186fe) (w 0xad644b80008567 0x2160c6890001 0x2e5c00042c796d2 0xb364f880008593))) (q (q (w 0x2167c9e30001 0x14c5e3411b8236 0xb4e1d5800085a3 0x216dc3cb0001) (w 0x29c400042dd87c2 0xb8e612800085c3 0x2172cb410001 0x2f7400042e791de)) (q (w 0xbb6654800085d3 0x217bccbb0001 0x266400042ff87de 0xc7e43780008607) (w 0x2190ca1b0001 0x2884000432597a2 0xcd664480008657 0x219eccdf0001)))))))) (q (q (q (q (q (q (w 0x33c4000434987f2 0xd564f0800086a3 0x21abca330001 0x292c0004359948a) (w 0xd8620e800086b7 0x21b1cc4b0001 0x29dc0004365949a 0xda6221800086cf)) (q (w 0x1bf21b5cab90001 0x378c000436d80a6 0x566029815886df 0x21b8cd130001) (w 0x2294000427384e6 0xdde24a800086e7 0x21bccb1d0001 0x29ac000437f892e))) (q (q (w 0xe0e26080008703 0x21c2c4030001 0x231c00043879662 0xe3e26b80008713) (w 0x21d3c9f90001 0x139c00043ab89c6 0xf3628480008797 0x21f0ccb50001)) (q (w 0x254c00043ef9cc6 0xfe6554800087eb 0x21fec50b0001 0x371400044038a2a) (w 0x102628c8000880b 0x220ecba30001 0x2cd4000442d9dda 0x112629480008887)))) (q (q (q (w 0x2061c0c30001 0x327c000445b8a6e 0x11ce76d800088d7 0x20dbc1b70001) (w 0x29b4000447b8aa6 0x121e5f4800088fb 0x224ac55b0001 0x15a4000404d809a)) (q (w 0xae615c8000892f 0x2138c2710001 0x14c37744a794de 0x12c66ed80008953) (w 0x225bc8290001 0x1ac400044b992fa 0x7960f280008977 0x2213c4270001))) (q (q (w 0x2bb400043df87be 0x13062da8000897b 0x2268c0530e45 0x173400044d58b7a) (w 0x138e4b5800089af 0x2273c5dd0001 0x5b400045098bbe 0x142e365800082db)) (q (w 0x2286cb3f0001 0x179c000451396c6 0x146650c80008a2b 0x2294c60b0001) (w 0xaac000452f9a12 0x14c630f80008557 0x229bc6250001 0x3d7c000454b9a82))))) (q (q (q (q (w 0x15462f680008a9f 0x22a9c6270001 0x1224000455b9d0a 0x99613280008913) (w 0x205fc0bf0001 0x7f4000440f881e 0x15863a6800083fb 0x22b2c0530c05)) (q (w 0x3cac00045698d02 0x15e654b80008ae7 0x22c1c7db0001 0x16400045858f5a) (w 0x19e033800080b3 0x22c3c9190001 0x226c00040e581ca 0x640f80008b63))) (q (q (w 0x8d2021c0530085 0x14c17c423580a6 0xbe61a181ce80a7 0x33c0688bf90cc5) (w 0xb8417c40cf820e 0x1c4170c50d01a3 0x1eec4cf8ae30286 0x5b2073c0e70687)) (q (w 0x1f943f781630b32 0x39c3f487e71d6e 0x1e603180790dae 0x335408e86690da9) (w 0x87423e856d1152 0x51c15240e782c6 0x1e43f187e90d72 0x14a40de8336823b)))) (q (q (q (w 0x1f2c4a4879e828f 0x47437142a58f92 0x74632858a823b 0xe8c1da802f1cf2) (w 0x4fa017cb7f07f6 0x71407d878f0d5e 0x7340b1819f0cde 0x38742fe43378286)) (q (w 0x2dfc01783e51022 0x1b5c3a28223066e 0x79c10b82ad042a 0xd9c00580910ade) (w 0x168c08e82cf039e 0x8e411b807900c6 0x8561568590805f 0xbf640d82fd0fed))) (q (q (w 0x17f42d784410fe9 0x159417e861302da 0x13bc3fc8c750026 0x2abc0a188eb093a) (w 0x145c088899f15c6 0x8e411187e30f76 0x18c017811d0dae 0xb92017c34300f2)) (q (w 0xbc371817501ce 0x5d2073c06300f2 0xbc03c80e70066 0x17a40f382208067) (w 0xf941448ad70016 0xab401a86130bfa 0x2ee43f481631e52 0x1b5c3f781751e66)))))) (q (q (q (q (w 0x88c11b8239039e 0x4fa073c2cf0fce 0x6f408f8385154a 0xd2c01a83b10a76) (w 0xdd412281cf125a 0x1fbc0f98225056a 0x2ee43f4816305ca 0xb3c07381751e66)) (q (w 0xbc0d387e70066 0xbe03185a300f2 0x88c21c8075036d 0xd611c8a8a8067) (w 0xcb203cc38b000e 0x1e40a181cd113a 0x2b2a03cc38b03e2 0x8cc073c46707a6))) (q (q (w 0x1fa41c58079036e 0x2044737880e80f3 0x12745168796823b 0x215c126800b07a6) (w 0x205c3f9811d0466 0x18c2d1803300f2 0xce11c802f0fd2 0x156c00581650449)) (q (w 0x2cb203cc0491026 0xe2c4ba83b10f36 0x8861218582823b 0x75c1ba811d1142) (w 0x127415d8662823b 0x3ce46b6428991d6 0xafc144814305fb 0xe2c00281f1023a)))) (q (q (w 0x39c1c5411d8fc6 0xf4c3cd40e78fd2 0x39c407800b14fa 0x215c126847b093a) (w 0x1e408e81b70466 0x18c01785a30066 0xd14669804c8067 0x11dc01d877681cf)) (q (w 0x313c3c688150b12 0x70c142828b0a72 0x259c67c89d10156 0x73c1a0835106c6) (w 0x14a42ad816510ae 0x88c11b82390912 0x39c03187e90b46 0x1dc02f0066)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6936696433977102327948),(1,72846266958293768692572206),(4,981868289771593750),(7,69521315211573202707701807),(8,8855085742453584306223),(10,544998783743385679),(12,279803768687329882652430041115),(14,14161666199),(16,2765619114574625756052387066943384812110856224),(23,8855473106454880632878),(25,74962256289213463711301664),(26,579422134675010628176915095598),(29,72544035688078381406339104),(30,38884340954569406796321739557623160838),(33,3911173644627768205335),(36,14698537099),(37,1058466873409659014),(38,136901547188390),(39,5050891985803742064346595903783026),(40,1135043460571856925),(41,2312474500397038155412144472203291),(43,76170370235846239235522592),(44,9298240006268302483570),(45,1058472921126355058),(46,8523350638984000815243),(47,527426234951974958342899630214),(49,8855495627751888216110),(50,8301967166263362986119),(51,1135039063265132683),(52,1058472370967797806),(54,113812742193227),(55,1013423727491358865),(58,5030631863655118206320706714943520),(60,120410416275626),(61,1040398040282095641),(63,72543813782143567061770273),(65,9298276034515498328114),(66,79724190720046),(67,927803652155236384),(68,1085458779393286190),(70,623996742056120814831286444074),(71,113809051181102),(72,113809051148334),(73,76473229100791863127883823),(74,15503646766),(75,123151476981792),(76,1058472365866967155),(77,927820147581829167),(79,626463855503722754023441506419),(80,364817410890670097),(81,43434400546823),(82,343044507442832886027757372782853084299296),(83,1085494517681938478),(84,41210936227062728346179259653038170158),(86,1008872844770025575),(87,65288783350142316842197135),(88,1490967),(89,2535600817008947163937183552438344),(90,343044507361676007792986386088766162157600),(91,68009715026031669142495374),(92,66498631664601462463430801),(93,579422134675060176569446064174),(94,12214075406),(95,100616723734642),(97,129758144512046),(98,986402128183541835),(99,22655951782511281176564194527848695797180970246289),(103,8634112154473641205779),(104,810741401750978606),(108,136349642965014),(109,129207314276466),(111,581901642195339221187691700257),(112,70730646931628240864886918),(114,103366442541170),(115,136901479964718),(120,76171182131347190535766170),(123,113811735674913),(124,12214075418),(126,544992186270867511),(127,8670956116769457840160),(130,66528171450393),(133,1085495617529675945),(137,127001713631257),(140,309521584070644009649404862496),(141,819739803905843246),(145,9298194909241348546659),(146,824258247879999602),(147,986341650613927958),(148,136354474885152),(150,119857236672526),(151,79724190687278),(152,41875712486706382904238911376182214682),(153,16711385121),(154,4612203994514123972650),(156,76171182126845789864575091),(157,2150190460838915695434659262513166),(158,262470794490314689931347820571),(162,828762947018874926),(163,68312389252322244730699822),(164,284757040223115857019598397450),(166,2515318406800869495211766445293600),(167,9298240005718479364138),(169,1135039063197122620),(171,12148170899),(172,34457706651298199509360650),(173,10537361555),(174,123153691680859),(175,10537361547),(176,12148170866),(177,14698127515),(178,14698111123),(179,14698111115),(180,16980091061),(181,614090803558139193378997846158),(182,8080367527354459578466),(183,123709286916303),(184,205060126621702),(186,10469916705),(187,43433863675930),(188,9150580471538992431218),(190,6383339152709354840110),(192,1058469619772219438),(193,12685058205),(194,11207630898),(196,121508719665298),(199,15772000427),(202,15771984011),(205,9298212981913974349898),(212,10470228001),(213,12215083040),(214,279803768687289349704417402894),(215,4612231017206433161243),(216,69520872489714884996612142),(217,9298240005718479364170),(218,15771983918),(219,12281856078),(222,98415552807026),(227,222104838832168),(230,12013887643),(234,113811735593098),(235,12617924778),(239,4464621029224144437255),(240,932341891298631726),(241,8302025738897042055257),(242,1058446529088340014),(243,92919940833326),(244,127004935774254),(245,1040430481513177223),(248,100616522227758),(249,12617859226),(250,127004801294382),(252,50033080926219),(253,96768433111086),(254,8671005642622873157678),(256,1117015867587485728),(257,103366039781530),(258,8523382166934332252206),(262,127006882013353),(263,101716906573991),(266,92918464438318),(268,12617924762),(269,8302021240248908120221),(270,16980091037),(271,136355549880457),(272,1139514621855875240),(274,11946770586),(276,7637388944061812178966),(277,1378164161628233746),(278,1378131176279400466),(280,2072672),(281,12282388594),(282,4206321549807121072150),(283,11611234350),(284,11476754478),(285,12013690994),(286,11611234443),(287,12282388627),(288,12685041835),(289,16980091053),(290,12684992669),(291,12684976283),(292,101167351931027),(293,1085494515131858990),(295,14563295254),(296,14160961561),(299,100616455241842),(301,128657021624367),(302,129205234016395),(303,37480242601796606584487964),(304,9150643533480996839538),(305,9297704011934028619836),(306,756691059396722734),(308,130307833176253),(309,1080943080708104206),(310,8670987621623938113618),(312,100615649935474),(313,1085496714423672977),(314,338959623495970136505510162163166673575983),(322,97318256042030),(323,97318255845422),(325,94019452526638),(326,792727004046802990),(327,981894132388487256),(328,8375614537016328380462),(329,527426233476203905599208038538),(330,833264898251276334),(332,1117019165318111329),(334,623991297609765489847518552096),(336,10662731543242737508390),(337,1117019166459158711),(338,76171477040523098542489632),(339,4132304886632550826000),(340,8671005642624953622574),(341,1085493966248714286),(342,97318121644078),(343,72846414752957380297039918),(344,5111763977948954719372634825564206),(345,120960977617043),(346,93468824330354),(347,563016481593114674),(348,101716369662106),(349,128658296430691),(352,1139547610090496114),(354,616555801459361739932842467463),(355,12617859219),(356,9298240006267967193242),(358,120410617757835),(359,136904365744242),(360,1697298636805591089158),(361,103365905563694),(362,2332742040212813377453618920423446),(363,1058472919313989746),(364,606654394699015990405199487009),(365,8670987648019867975726),(366,129203757498414),(367,9298240006267967594703),(368,93468824289326),(369,120960977617053),(370,139102919147677),(371,12416622746),(372,12416622762),(373,819754100241612915),(374,100617327837352),(375,9298086840444423774240),(379,824252201572737178),(380,810742502336348206),(381,63228026003509),(382,765703199205359642),(383,61057469068393686743040046),(385,134155586691186),(387,7969808679346279465096),(388,66194370739048437453832234),(391,75264635128894884081279129),(397,1974481),(398,1044962120431624238),(399,103366375325810),(400,101167352037490),(402,120410080772243),(404,7674777888647355088943),(405,134154512949362),(410,129208053096587),(412,103915459821614),(413,1035928528602734689),(414,1040432681274671254),(420,1139539913039126574),(423,2535600811265774694456306232991770),(424,139100369076378),(425,74961665939299978242015264),(426,1017914133247639666),(427,1058449278807416946),(428,139103388999794),(429,1135031363327942770),(430,1085494517078237230),(431,1058459725644046382),(432,101716369686574),(433,12147990675),(434,1058466321237434482),(435,124259511984242),(436,986385086827159598),(437,120960977100914),(438,3320540048901900681222),(439,16980091048),(440,95117487751214),(441,10537361542),(443,1035928529676689455),(444,9298276030114297864306),(445,74962256311731454869291040),(447,846777345595457582),(448,85221144535073),(449,8670793958046955520046),(451,120410080370803),(452,846763050601955374),(453,9150666050926625734753),(454,8486322022506594091054),(455,846769099258085422),(456,1085494515199189038),(457,517972787932479526),(459,8486326530504804843567),(460,8523413684433464639535),(461,1040428282355720238),(467,1135006074090520730),(468,8670956116771672834163),(469,1053940179675463727),(476,792727003308638254),(478,101716235460654),(479,96767157788718),(485,8633769856713981050927),(486,1053958875198152751),(488,995414828620832910),(489,824256598612434990),(490,517944196267687955),(493,12470512453667898179602),(494,1058472920589369458),(495,8670663344861400154158),(496,120960977551517),(497,5503500343),(499,1013423729169014830),(500,1085460978416599086),(503,129207784521867),(504,792726452680319022),(506,100616723710066),(507,614083548195174838264646516872),(508,846776797584769139),(510,8670987648018660163630),(511,131953543487632),(513,129205233991726),(514,129204562903086),(516,1058470168857100334),(519,8670798477591716356242),(526,1053962723153600659),(528,58830449418317),(531,1139539913844285554),(532,5111763977948954719381431925219374),(533,8670956116771672088608),(534,986388935117963421),(535,37783396483986388672765985),(536,1085495068377850032),(537,1085494518957006894),(538,131951059410991),(539,1058470171138678830),(541,1085494518957285422),(542,1117024664017289248),(545,12684951709),(547,594281949061138198750518886414),(548,1053945678844493871),(551,10402324512),(554,3357685767769604374542),(557,1139543212648316974),(562,1837530776011939919),(564,544988886527639569),(565,129205234171950),(567,1139534415481421978),(569,129203958825006),(572,9298140864396552585266),(573,120408469757998),(574,139102919213213),(575,132505379938511),(576,1035941174194413623),(578,1085481323139809415),(579,139103993348269),(580,136901479989383),(583,123709286916241),(584,72845861012834956428271662),(585,1085468126920122414),(586,986392234055393326),(587,8892154900677513232430),(588,1085496713215565870),(589,8265123192968470331414),(595,819748601005752435),(596,4206091864026900660242),(597,8671010155020405497970),(598,120410819158130),(600,132506923581613),(601,120410684416114),(602,539807447921874420545266802803),(603,100617461899414),(604,100614911615090),(605,1139510772894089331),(606,1058466321237368946),(608,1035941725963640878),(609,1035925232282550319),(612,126455045496879),(613,1040432124538388506),(614,127008760848519),(615,124259109585010),(616,1992482575180009390086),(617,986407629500252314),(618,1135039063265132590),(619,9298217453630516314158),(620,16174415905),(621,9150666051479267237934),(623,73752592536779443454320793),(624,1121523315976249390),(625,124259445170290),(627,129202750808110),(638,36573289942131804184068102),(640,1040428280677720110),(641,16711286817),(642,8633846428353745231919),(643,8597218666330316947502),(644,1058472915756965934),(645,136354609651826),(646,12148097178),(648,74962256293718160435232903),(649,1139539910623338610),(650,1139497026381037614),(652,101167351783538),(653,6510305305),(654,8523409193480704614602),(660,94018043166766),(663,66497856874319423049252979),(664,8671010126431492587566),(667,846761401334513710),(670,1040445326933696657),(671,8486322025807008301102),(677,123709756686493),(678,1040445324785672238),(679,1058466873409642653),(680,1080993118688264238),(681,8670987648568080523310),(682,563016481593114715),(683,1044962122310950958),(684,932345738582646830),(685,100617327558790),(687,1013430326574817395),(688,129202952192046),(690,4206105367678151737350),(692,8670816491989286207622),(695,932341891231440942),(696,9150580456142809219105),(697,139099832139930),(699,139103053611165),(700,129196307628064),(701,131956831551567),(706,1058445979601313907),(707,139100503122067),(710,132503232192558),(711,563013732679770189),(713,1040455770146414638),(719,1040455770548789294),(720,129208120270962),(722,15436898419),(723,15705333875),(725,1085481319381712967),(726,76170997587321064142520352),(728,139100167577754),(731,6272532526448259743766),(744,544999333499256905),(745,544992186337779753),(746,50033282637835),(747,6107553811),(757,9150666051479267647654),(762,37783212025555049519997010),(763,70729761325728686972256298),(764,1085496714423746606),(768,65289410557456870878118033),(771,824250549150687278),(780,8523377644635154661399),(781,74962256293718159294316590),(782,1040455772629164078),(785,72846451511323793389076526),(790,9335110971468507898056),(791,13355384887),(795,9298240000220116664352),(805,8855085742453584166959),(807,124258908258418),(808,1058466322848079904),(819,134705409581170),(821,124808731189362),(822,134155586912370),(823,134155586650226),(824,1080990362527088710),(829,20771520163811004558456401839370944518),(834,112434676561689027271131220),(838,136905640812658),(839,936862535235280942),(840,1139534962686836850),(841,1135043461982617715),(842,1135043461982355571),(848,995357646566129743),(853,63473070155292609173970966),(854,65894242384129611611045921),(861,70730683825116388485349511),(862,13355335702),(872,65288746528713412862705809),(873,34760380886610822390087702),(888,222652312666118),(889,224851335921670),(890,1842038771873669164),(891,63228026224695),(895,96768164479022),(897,914276359390576654),(900,216059672625224),(902,3187043),(903,455612715245090992391564951686),(908,1053968771272269838),(914,168778189127695),(915,168780672630856),(916,8486484171882576568362),(918,222659225526348),(921,222108463186019),(923,35364179619045444489150503),(924,224306009833544),(925,409872651369660486),(926,30830486416546749686562822),(927,990912328437964915),(931,3357681261970483920902),(946,124806583189619),(955,1008889889079107600),(956,8301971645119817367585),(957,927841588460388378),(960,1080987069696835665),(964,4612194984015260409898),(965,508960089508675598),(966,9297861658260877738016),(967,12215058455),(970,981884784526180375),(973,136354475475033),(976,284760364769128811599063425042),(979,100615582834826),(983,1080983767806246939),(985,113813212414094),(986,534845714274322054591552749702),(988,70730204155713530599047194),(1021,56630151036942),(1028,517970588103991318),(1029,1117015867520663641),(1033,13893034119),(1047,623994323983093688972834996238),(1048,131957033476273),(1056,62125561430033),(1059,1058459725644046478),(1062,1058473471284658290),(1067,1017933924591100018),(1068,9150666051479267770566),(1070,1117024664418910256),(1074,16979820577),(1078,463901001410535466),(1085,1040440377856114857),(1087,66526963695648),(1091,1013423728900579470),(1092,74962256289210157727694896),(1093,1135043461982617785),(1095,544997684566941737),(1097,121504357154906),(1098,123709622419609),(1104,9298276037814301646908),(1105,1117019163707097185),(1113,1117015865104736310),(1115,1121496924475826326),(1117,9150666051477992169518),(1118,1017933926604423282),(1119,9298276030116244635762),(1120,1058472920119394418),(1125,8264934056631018258465),(1127,1053962173397491738),(1129,8634112177563386011744),(1130,9298240006267967348906),(1131,1008926173768187931),(1132,1135030266030686301),(1133,129206173802669),(1135,103915929870504),(1138,8634058125027579117706),(1139,6494024117452704669832),(1141,8634062630277010899082),(1144,1135043461982617789),(1145,1918659564040838266886),(1146,32340684347767820887670790),(1149,9298276037814302253171),(1150,467996951341241270804879163528),(1151,9298140911124588765262),(1152,1974396),(1153,563016481592983602),(1155,76170591763467142023053466),(1156,1058472370229600461),(1157,563016481593065532),(1159,129207784136843),(1162,129207784038539),(1169,1013424829015400495),(1174,563012083009683516),(1175,136351656902713),(1176,1085494518957596873),(1177,563012083009585200),(1178,114363102093451),(1181,3691397158),(1183,120410617782426),(1185,10201784459),(1194,119310837670022),(1197,1085481321059459118),(1198,1058469622188712051),(1202,981884782043136070),(1203,100617461899411),(1204,563016481593032760),(1206,1841998087325868042),(1207,127007620407462),(1212,563012083009732682),(1218,9150666050929377345592),(1220,4612231016111888195632),(1221,563003285842771994),(1222,1013413832088191132),(1224,66498779098929819039178891),(1225,32039412254177976394006534),(1229,43432856961041),(1231,3691249690),(1234,544988886527975456),(1237,563003285641101341),(1238,100616656593031),(1239,563003285842886688),(1240,113809185431598),(1242,5906153527),(1244,563016481593163864),(1245,1058459725509836934),(1247,8302025743848468324497),(1250,1085460978416574510),(1251,62871780058454819286024214),(1255,98967925956654),(1256,116010826260627),(1259,1121520564311597170),(1260,1040424433863508106),(1261,132503030603822),(1262,1044962122311254216),(1263,1040455772629557383),(1266,50029926727699),(1270,4612167953620597448730),(1273,3758546994),(1274,517972787932028935),(1275,563003285842821152),(1277,58830448975883),(1278,43432856993809),(1283,1035948324778795213),(1284,50031470313501),(1285,8634058125577939419334),(1288,224852275478538),(1289,3099408830539973672970),(1291,9298276030114096889970),(1297,9298240006267967471818),(1299,27506161805062803942424582),(1302,8120844313),(1307,14160543766),(1309,68725584314397),(1310,563013182521303119),(1312,108807788399861599707005000),(1313,31339235852329),(1315,563013732679901276),(1316,50032745381907),(1324,36574249303445074409349167),(1326,4612194984015663063088),(1328,132503030833198),(1329,4612231017211802509404),(1330,8892371075658583056529),(1332,127008761258150),(1340,134150553231474),(1346,563012082808397901),(1349,70730241049186286936604787),(1350,1121523314097201198),(1352,121510733349021),(1354,563003285104230429),(1356,1017933374499733618),(1357,7718092819),(1358,1085496717980852429),(1359,1121523315976560841),(1360,68725986992208),(1361,1044962122311344334),(1365,544998783340732448),(1366,103912171069467),(1369,65288746528717261354746001),(1370,34760380886610823061553184),(1371,517970588104065103),(1375,10470162465),(1379,517964540790112289),(1380,1058466323519627468),(1382,569518311243576736612646240288),(1385,8265073670418691309601),(1387,986399382491603098),(1388,2332756908188334204152617969467398),(1389,66526963793952),(1393,3691249678),(1395,9150666050924008046639),(1396,2434178864865948489930935166894132),(1397,309521281802277595749064212552),(1399,1085496716705276043),(1409,990912328840200339),(1410,1053968764359983142),(1414,70730204047595803461148726),(1415,936862535436583047),(1416,63228026224662),(1420,41210733274188887150868609200074178592),(1421,72540161407888364140945441),(1427,4169446102449846444111),(1433,4543715363933071692003986176606342),(1437,222657211752454),(1438,123709890822301),(1444,3357681261970484060166),(1446,8634071641874446803142),(1451,124255217016946),(1462,50029926785038),(1463,1040448076048335047),(1467,114363102445643),(1470,1135011021960126620),(1471,986402131404865678),(1472,1058473471284396146),(1474,23575750664013640577925126),(1477,932338592495321134),(1484,127008760782983),(1485,53801811172329814988398618),(1486,986399379404505203),(1492,7674777857859083001882),(1494,113259361722383),(1497,43433863675926),(1498,1135026959375073312),(1499,5906251831),(1500,15033565217),(1501,1085496717980573866),(1502,1080990919330308294),(1503,508960089509019662),(1504,131955220553809),(1505,927803652893900897),(1506,13824811023),(1511,950359589014364275),(1514,1040455772562309254),(1531,1035941176207409234),(1532,8634112154473641828406),(1536,134154512908402),(1544,1058466322848104590),(1545,1058466873409249419),(1546,508960090381475872),(1547,1135037413930401981),(1548,4464630041924447559718),(1549,544997684567400496),(1550,43434400546833),(1553,132505379938449),(1558,8634058125027579355278),(1561,981901830581215370),(1564,1117019166458962054),(1566,8265132240304329556001),(1567,1008919576429928526),(1572,8634058125027780444298),(1575,9298167934925336166493),(1576,8855364996965891448886),(1577,66498484158208914712928410),(1580,1040455772226789511),(1588,508963386433069073),(1593,119857237205085),(1597,1134969235685785642),(1600,9150666051479267508390),(1603,9298276032309361516649),(1606,56630352404535),(1609,2039904),(1611,8634098664021563957402),(1614,481939042305957930),(1616,981870491076845706),(1617,8302025743848803926161),(1619,1116996623853338792),(1621,9150404784419448447030),(1631,100065758937102),(1632,76171182131349938307481675),(1635,8855085742453584158767),(1641,100616656707630),(1648,544997684231815206),(1652,66524144779289),(1658,9150666050929377591448),(1665,43435675926575),(1667,3758546982),(1670,76170591596771825752129568),(1671,1135036313881682090),(1676,41875225666782004071175515186278834237),(1686,9298140883638408863804),(1690,1013430876397371481),(1691,563013181447053338),(1692,1837537373954220104),(1702,76171182126832587670929450),(1703,517972787932651570),(1708,1040445877024596103),(1710,113259563843727),(1711,114906549289008),(1715,623994323983093688972834766890),(1718,93469629595694),(1721,25840670916625),(1722,10201727009),(1724,563016480385097808),(1725,1035951624051876045),(1726,4612194978517701885969),(1731,13060808272824979218470),(1732,563012083009781808),(1736,222654258888719),(1738,932341891030114350),(1745,132506587684998),(1754,563016480385097760),(1759,932356183070220359),(1761,563013731606028348),(1764,113252852039702),(1774,126449206550542),(1778,463901001410535438),(1780,508960090113040416),(1782,9298140877039728304144),(1785,119858981978135),(1786,43433863626774),(1787,297137952068360558589661208616),(1788,436899196801646618),(1790,119857237680263),(1806,9298240005718076661856),(1808,75263491412736369298186390),(1812,563016481593114706),(1813,98409981984790),(1818,58829979664395),(1819,98967926169768),(1821,4243192539749491818523),(1822,123155772473377),(1831,463901001343385614),(1832,9298240005716868702286),(1833,76171182126832587268276284),(1837,1058472371437559947),(1842,14905478146905801613352),(1846,15436726343),(1847,4464630041924447559759),(1850,72544183234957690970783804),(1856,62128917250065),(1862,508963389251903502),(1863,1135026960985759776),(1867,138548934877277),(1871,8671010166567827783815),(1875,128104447197230),(1879,544992183451983894),(1880,8855419053355559501905),(1881,4612194984015730270287),(1883,15033663521),(1890,1974368),(1894,85771570855950),(1895,96768432914478),(1899,96766553079847),(1907,43985767284783),(1912,28110587807869520008265734),(1914,66526963794000),(1921,119854485667862),(1933,126449139400718),(1934,63228093358106),(1936,63228026109978),(1938,132503030800430),(1940,136901614207129),(1945,15033630753),(1949,10402136086),(1963,508960090381090833),(1966,486447589735653418),(1968,111605799575566),(1971,224306882355276),(1973,563016481593196636),(1982,833266547921584281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563651 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e32055c1650015 0xf4c110817d0f02 0x39c005848903e2 0x75c112847b02ca) (w 0xec03c80e7085a 0x29208ec02f0066 0xbb415f80790ae6 0x7c417e40a581ce)) (q (w 0x2940a181670ab6 0xcc08e803b00c6 0x7c40be40a5805e 0x2c3c28489023b) (w 0x11ec0a1816513fa 0x5b440c417d844a 0x4743c241c38ae6 0x50c0b389fd0ab6))) (q (q (w 0x234c0be82ed0386 0x1fa405287f31022 0xec03c80e700c6 0xa32052c02f0066) (w 0x2c13381f10972 0xc7c4eb847b072a 0x29411982c110ae 0xcc073803b085a)) (q (w 0xce01780630b46 0xee75b847d0dc5 0xc243ef822300f1 0xafc11985991cde) (w 0x1f9c3f487ed0076 0xcc3f28eb702c6 0x14a201dc063005e 0xd1c2168249028a)))) (q (q (q (w 0x3ccc75b803b01ce 0x42a017c02f0066 0xacc39f82af095e 0x2b6c43f853b08ba) (w 0xaac0c181cf0fda 0x1e8a019c529036a 0x1b64019803b80a2 0x15ba019c02f0432)) (q (w 0x60c01d40519e4a 0xcc36c8051039e 0xce10c802f0556 0x13e44108c8d0ff9) (w 0xbba031cbf71166 0x32ac32e407993b6 0x18a052cbf90f96 0x1f8c01988eb093a))) (q (q (w 0xa92019c1b50472 0x1b643f1810b933e 0x1b64017411d805e 0x50c0b1811c828b) (w 0x281c1d140338066 0x18c048847f090a 0x12cc25687e30016 0x8e4017864f093a)) (q (w 0xce0da85a30066 0x1b6408ec2bf0105 0xbc01981b502fb 0x1fcc60e87848387) (w 0x23ac24e80630f82 0x6f41c7821500a2 0xcc0e682410386 0xce01781b50472))))) (q (q (q (q (w 0x1254028c0790fc5 0x1a40eb822502c6 0x32203cc5a508b6 0x3261ca818b030e) (w 0x324611856709ad 0x73c15981fb0422 0x14346ae80eb0b1a 0x3262b08403094e)) (q (w 0x1e4064864906d1 0xaac2d280c308b6 0x1e60348033005e 0xf7a0e1c1ab0449) (w 0x7ec1dc81e7066a 0x58411d858d039e 0xbc15580790386 0x113415740798066))) (q (q (w 0xbe429c893f0a0e 0x894075858d039e 0xaac25380bb0a1a 0x93679281ce8443) (w 0xaac12681690215 0x8841b481630286 0x1e43f1802f0066 0x42c0be81d68217)) (q (w 0x42e03c8033005e 0x18c1eb83f70f2d 0x15f43298187145a 0x1b6421882690746) (w 0xb3429a849d095a 0x2c2608055023e 0x141c0f382110fda 0x7ec1dc82d31d9e)))) (q (q (q (w 0x58411d858d039e 0xcc03c810b0386 0xf7a019c02f0556 0xfa409784050192) (w 0x2ee40b183490922 0x6d40348f331d6e 0x10a2031c02f0556 0x28da03cc9db0db2)) (q (w 0x1e43ef88eb075a 0x1f940b184910222 0x18c7998eb71772 0xbc15580330f76) (w 0xcc36e802e8067 0x125c2d285528067 0x18e0da840507ea 0x2c27381f10645))) (q (q (w 0x75c1b7839505d2 0x5941b48a6105da 0x124c216806302ce 0x1b741514063836a) (w 0x368a064c033005e 0x18c11c8a8b000e 0x234c15b88188217 0x8940fd8607057e)) (q (w 0x1b7436c810b0fda 0xd5450b410b80c6 0x5f636e86d90466 0x38dc36c818300a1) (w 0x3c9417682250432 0x168c0be810b14c2 0x38a43f7410b80c6 0x166447586d9093a)))))) (q (q (q (q (q (w 0x3adc5dc87e50922 0x42c3f687e71e66 0x168c36e80c902fa 0x18e019802f00c6) (w 0x14a40f883bf0659 0x18c0b283b9039a 0xdd40eb40c98066 0x3240a280508217)) (q (w 0x5940ea81631d6e 0xcc017806302ce 0x100c36680c2805f 0x88c03a40338b4a) (w 0xb447240518066 0x1d60488d9500c7 0x1445dc89b101c1 0xbc019811b00ea))) (q (q (w 0x8742bb852e8193 0x312402881a71d6e 0xcc08d80c9050e 0x8740544051805e) (w 0xce019805103e6 0x88c028c7290fcd 0x169401982db0153 0x82064c02f0236)) (q (w 0x3240f9821d1d6e 0x1ae408d803305b6 0x8637185a5005e 0x67c02081071709) (w 0x2ab47ab8b6d0a4a 0x1f9463987a303be 0x1ae410e87bb0fc2 0x13e44da8b188067)))) (q (q (q (w 0x14dc04888e5074a 0x130421c86b90066 0x3263f681b50fd2 0x145410e8215071d) (w 0x1f8a0a2ceb71772 0x840a2802f0192 0x90c0f381ce8193 0x14340f9800b1716)) (q (w 0x8426080c9056a 0xcc6398c148043 0x2c9c3f44033843a 0x1f9c3ef87e50fc2) (w 0x1f8c0da8021005e 0xce01987e88043 0xbc10e8eb70fda 0x863f1802103e6))) (q (q (w 0x1434005809101a1 0x8437140c9856a 0x15e62880568043 0x34611181b51acd) (w 0x1c447284f9051d 0x30b20bec4c10342 0x26d40d283a500e2 0x1fb427c81b50222)) (q (w 0x840a1802f0f76 0x1a3c29d80b8830f 0xc04444802d0a4a 0xa5c5c5800b07fe) (w 0xff40eb82c707f2 0x1fb4260803308d6 0x183c1f286090c22 0x5f40a185a509aa))))) (q (q (q (q (w 0x1fb40108143005e 0x117442e40b9830e 0x244016845902fb 0xb1c14b81bd1716) (w 0x1304019846b03ae 0x61c05c802f0fda 0x24403141c38dc6 0x75c16381bd1716)) (q (w 0x18c01986e280c7 0x130401780b90386 0xbe2019c1870fda 0x1bdc3f040b982c2) (w 0x70e3f684f90f76 0x26c415480b903ad 0x2e675b8bb9043a 0x2444d883731c79))) (q (q (w 0x1fa40e88ce083ab 0x165c0ea82dd0fca 0x1d205cc0b909aa 0x2ee41c08183139e) (w 0x2e401780631d6e 0x61c3f680330386 0x86010802f0982 0x1ee2019c90f05b5)) (q (w 0x3f43ef40638286 0x2e63dd87ed0fca 0xc1a010c7e30042 0x3c846f940fd89e2) (w 0x2b644034187833e 0xe9414b84ef0946 0x384472800d00ea 0x126c038803f09ee)))) (q (q (q (w 0x3a020eac11115c6 0x2e143798df91ece 0x37cc084810f0f8e 0x67c4cf81a10082) (w 0x46c16d4041830e 0x646f441878066 0x1b5c010401988ce 0x11dc54a836c83cf)) (q (w 0x68c3c180cd021a 0x6c403889b10342 0x25e4111804707ca 0x20144068599026a) (w 0x13543df88071006 0xfac39340478b4a 0x13dc27982f5045a 0x34346a789790cba))) (q (q (w 0x1f1c3e28bf90f96 0x2b3425181d502a2 0x130421c80470082 0x79c01785a509aa) (w 0xf944c585ac8083 0x68403881b11be6 0xdca023c1b5033e 0x11a0d8cca109ce)) (q (w 0xbc0da80c90286 0x11e02084c103ce 0x104c27784170e8d 0x239422b800d074a) (w 0x444571807101c2 0x11b43098aea83ab 0x7520f8c7c70f8a 0x13dc0f8899f02aa))))))) (q (q (q (q (q (q (w 0x27dc4d7854108ba 0x1a7426087e10fde 0x840178041008e 0xbc0f3863703ce) (w 0x7f416282f88083 0xaa40da89b106be 0x11c03f87de808f 0x1f847998eb71772)) (q (w 0x69c010802f0fca 0x26d2010c0410f76 0xe9401589cf01fa 0x38447280750062) (w 0x1fc3ef84c11362 0x1f943f08f331772 0x1040d387bb0042 0x1f2a010c7e3005e))) (q (q (w 0x1b643f085791b6a 0x1b743f6802f0042 0x2ee2020c7e30042 0x6d4010804112b6) (w 0x1fe2d28186808f 0xfa4097837307bd 0x10475b8bb9138a 0xbc0da804700fe)) (q (w 0x1b6401040418042 0x11c74787ec808f 0x1f8c01086dd005e 0x8415580791772) (w 0x1b743f180b90082 0x1445140218042 0x11ca020c29905b6 0x13541b78b6d00e2)))) (q (q (q (w 0x128c13640478b4a 0x1ea4023845b11b2 0x156c1b981d71d6e 0x8440984370706) (w 0xbc40085a5036a 0xcc48a8560808f 0x1694020804705b6 0x188a020c021005e)) (q (w 0xcac182888b1866 0x2c65080e9064e 0x37f41b786e30932 0x79418f80bf0872) (w 0x1040db823307ea 0x106010802f036a 0x1fb2023c2a30041 0x1f9c3f287df1cde))) (q (q (w 0x11a43c1407f8fd2 0x3f60018aab0fe2 0x3f20c3c15b0015 0x1fc3f680031772) (w 0x11c0208021005e 0x205c00a87f28007 0x11c001880f1002 0x1042d184e3005e)) (q (w 0x1352001c021005e 0x1f9c020c6d70dba 0x27d401e40478b4a 0x3ec1c981a3074a) (w 0xd04026832703a2 0x26c41b881cf05da 0x1dfa01ec0e7013a 0x1b5c01e87ef1afa))))) (q (q (q (q (w 0x8e42ac8224807b 0x26c41b880e105da 0x1f8207ec81301ce 0x169402087e9007a) (w 0xdc201ec7e5008e 0x3f45dc40479362 0x3f436e803c81fb 0x8400185a50082)) (q (w 0x1cea01ec7e3005e 0x1f7c1d684a307da 0xf43f387e50fc2 0xc01785a50082) (w 0x2fc46c8c14807b 0x1fa40db81b50dae 0x168c27140418dba 0xc01e802f0082))) (q (q (w 0x992017c7e30042 0x3ccc75b83d306e6 0x39c01e8233005e 0x3c72001c0210006) (w 0x2d43f340218a86 0xc11186e10db6 0x11bc041402f80d2 0x143411282bf179e)) (q (w 0xbe0348003005e 0xdd436d86e11141 0x14a447580eb0432 0xc017811b036a) (w 0x26345e7854a807b 0x14341fc82250812 0x1694001803d0176 0x240c091403d805e)))) (q (q (q (w 0xdd410c82bf0612 0x1b843f3808d1142 0x6d4475849d0db6 0xf400384a70446) (w 0xbe001811b005e 0xf60b78b0f0745 0x1062ae84ad0a65 0x51c6bd80910079)) (q (w 0x12403480c90b46 0x152a01ec0030082 0x163426b84d50cd6 0xf7c01281fb04ce) (w 0x100c28686db066a 0xc0da8561080a 0x20e11c8146804b 0x26345be81c90a7d))) (q (q (w 0xb8402a85350ac6 0x14dc046c2250a1a 0x20c15a800b0db6 0xc01780250b46) (w 0x2d62788bf68107 0x864073c8f10cdd 0x9436d85a30082 0x1f2a07ec02f0006)) (q (w 0x46e7288613053a 0x14ec575869f148d 0x10641e48c870a6a 0x17f4322864307ca) (w 0x1fa43f38bf70236 0xfc437082970a2e 0x127407e8161039e 0x1b6c11b822311d6)))))) (q (q (q (q (q (w 0xf40128083000a 0x2f2017c003005e 0xbe017808380e2 0xbc07ec08305c1) (w 0x46e37084d4805f 0xa091c5a50db6 0x2db43ca41478db6 0x23ec10c41d58346)) (q (w 0x51c08e812303cb 0xc37080030246 0x79e3708002823b 0x3820f8c2ff0bed) (w 0xbc0da82390106 0x17f430987ee83fb 0x1bcc3a583db0a3e 0x2b8c277803f01aa))) (q (q (w 0x1f9c3f48111133e 0x24461683a50f76 0x88c08e81fd001a 0x360da802f028e) (w 0x4442b280a30fbd 0x28c0388ed68147 0x7c43e540a395c6 0x90407341f18f7e)) (q (w 0x1fa405181f083fb 0x10540a38223023a 0x8e40da802f001a 0x1f944c487ee801b) (w 0xa5c3f387e90fda 0x1b840da8147001a 0x20c2b0400d8006 0x7c62bc87ba8147)))) (q (q (q (w 0xb42064c4c10191 0x3d7460d8a4904aa 0x7e40ef861307da 0x1f943f787e70fbe) (w 0x3243dd87e90fc2 0xbc00180a30db6 0x1b8408e800d0fda 0x51c687400d8006)) (q (w 0xa017c5a506d2 0xb46b640a38246 0xb6260838d11ca 0x47610b821103f5) (w 0xb72091ce6d0ce1 0x75a00fc01b003e 0x6ac00640e781ce 0x1b8436d88d4801b))) (q (q (w 0xc2d2802f0806 0x58c0ba402f836a 0x34017802503bf 0xbe48a82da804b) (w 0xbc2cb86e10245 0xc3f685610192 0x960518025036a 0x75a017c2ad1ae9)) (q (w 0xafc197892f11fa 0xb740e883191a0e 0x50c0da81a500e2 0x4dc01741238222) (w 0x5fc1228361039e 0x48a017c1a70306 0x7c27387bb034e 0x28c012817506e6))))) (q (q (q (q (w 0xaec0b64025801a 0x1b843f387ef0fd2 0x1b84111814e8147 0xc01286db0247) (w 0x1b8447d82c6829f 0x53c01680910016 0xc36d84c10146 0x14ac4df40a3804a)) (q (w 0x6a455f889507ce 0x53e0018d7b02c6 0x2444d88187157d 0x28c0a78123005a) (w 0x3436d84c1004a 0x137445f40a38006 0x35d435681910cda 0x85c156802b167a))) (q (q (w 0x1d40e788e51892 0x2c0b082410122 0x8dc0ba850b1532 0x168c0d380c9007a) (w 0x3436d84c1004a 0xb2015c0a30006 0x2a6400581cd0122 0xac0ba816302b6)) (q (w 0x168c00684c10146 0x1b8403f402b804a 0xb6012802b0006 0x8e40fe8c530821) (w 0x109405a8594807b 0xf40f9808d0822 0x152c1f086db093a 0x69c00180410ac6)))) (q (q (q (w 0x9401581750b46 0x73a01ec00d005a 0x1d611b8529042a 0x1d417080710e31) (w 0x2a640b087df0af6 0xc370803d0a16 0xb4012802b0b46 0xafc0e685b68057)) (q (w 0x4440d280711532 0x50c0ba816302b6 0x942d1802d0056 0xc36f800d0f76) (w 0x9636f8002801b 0x1fba015c4810fd9 0x1f7c3f087a313da 0xef4191402d8fce))) (q (q (w 0x5a465081cf19a6 0x46c0da81d7043a 0x156c1c181d704de 0x6dc2d280c3086e) (w 0xc0c0843900d2 0x156a01ec1b5001a 0x158420283f50132 0x6d400680030302)) (q (w 0x5940b3800a80d3 0x340018181011b 0x4c4401409980d2 0x1fbc11981b71736) (w 0x1b6c3d1831f06ea 0x16941b986df02ea 0xc0c080990066 0x50c01e81b5001a)))))))) (q (q (q (q (q (q (q (w 0x1b6c450403d80d2 0xc1bf806986ea 0x3421c81b71026 0x79c00186df007a) (w 0x274415c832c8133 0x34294855b083a 0xf411c88eb046e 0x2a2c1bc40a38132)) (q (w 0x8e40a380a3000e 0xf404c85a3001a 0x2a2c02a82e08147 0xfd4112823f173a) (w 0x3401e80990146 0x3405484e28147 0xf404c80a30b46 0x51c09c83f48153))) (q (q (w 0xf404c80a30152 0x1b8400186df001a 0x204c03f40998006 0x3404c81650a52) (w 0x56c76640a3807a 0x38429480711362 0x50c01e800d1026 0x28c02882390132)) (q (w 0x2a028c03d0446 0x51c028837916ae 0x8e401e85a3001a 0x14600186e10132) (w 0xa5c005817d1269 0x28e00688130772 0xf40a3810b1141 0x28c04c40a980a2)))) (q (q (q (w 0x34054823f00a2 0x39a04cc03d00fe 0x51c04c8233099e 0x14401e85a3001a) (w 0xe01280030dc2 0x1dfc3f184770251 0x360f486ff055a 0x340e783511141)) (q (w 0x101400182370106 0x98a006c21906ea 0x1f9c75b87ed08fa 0x1fa410c8375001a) (w 0x128c1f1400d880a 0x964b2880b1166 0xe94616828b0b8d 0x3420285a7004a))) (q (q (w 0x10140f2400d8006 0x28243f0403d8db6 0xf400640518f76 0xf6475385f0801b) (w 0xedc04884590b86 0xdac028409183ea 0x1b8c2d886cf0f46 0x51437140998432)) (q (w 0x31ec3f340998132 0x2a62cb82230147 0x1fa428580b5880a 0x22ec29480990db6) (w 0x14a2006c003001a 0x169c001809989b6 0x36006843c8187 0x1a6006840500d1))))) (q (q (q (q (w 0x1f7c3f787890fc1 0x1a410c40c98fce 0x3adc2d886e280d3 0x28a01ec069007a) (w 0x1fa426d80698b2e 0x39e25988ea81c3 0x38429480690a15 0x1b6c20282230fd2)) (q (w 0x3601e800d0006 0x60c2d880b5142d 0x343f4821902ea 0x14a2006c225007a) (w 0x6d42d380030c3a 0x169c041861a807b 0x55c0e781e9036a 0xc006803d046e))) (q (q (w 0x20e0da80c280d3 0xe943ef84470461 0x7a430d85c700e2 0x3ac0ab88eb039e) (w 0x8e411b80030106 0x32205ac1b50b4e 0x20c07587e911d6 0x88c03480b50187)) (q (w 0x1a60da800d0472 0x2ee40f489b10c35 0x2d40ab86db039e 0x3411b80030106) (w 0x20e03481b50b4e 0x26c405ac1371ae9 0x155c30d85eb043e 0x55c07181cf03d2)))) (q (q (q (w 0x8dc001803d01ba 0x30c0d381b50b4e 0x6d411180690106 0x1dfa01ec00d0472) (w 0x2f40ce8d4d1336 0x1a621e86db01f2 0x2ee43f486db0191 0x165c33588eb00d2)) (q (w 0x8ec45d84db00ea 0x8e401e81bd02c2 0x340018223036a 0x1a60a587e0807b) (w 0x3f2041c2ad0735 0x14340e740c3807a 0x91455f40c98976 0x143417081cf1362))) (q (q (w 0xf406180e183e6 0x34b428784d281d7 0x161475b81a9015e 0x73c5e780dd01c6) (w 0x129c6ae8375194e 0x1fb42b084030a1a 0x61464040af8192 0xc07580af0b4e)) (q (w 0x1eec01e800d057e 0x38c05a40af8186 0x47417582ad01ba 0x2bc0e5839b077a) (w 0x3400180c3034e 0x25543da40af807a 0xab41068d75004e 0xe6c1de811d1716)))))) (q (q (q (q (q (w 0x5d412281cf03d2 0x7cc17080c3034e 0xf405782b502c2 0x2b6a006c003001a) (w 0xea01ec7e31d2e 0x169c21d81cf06c6 0x1f0201dc237036a 0x1e7c057c8b31356)) (q (w 0x1b8401d40b58f96 0x73c1a8861d0a52 0x6d42d380030876 0x30b201dc237001a) (w 0x30e0da86ff0b76 0x187429481570075 0x34001843b039e 0xee0da85a7046e))) (q (q (w 0x13ba01ac1b50069 0x44454a81a3087e 0xf440b88350ffa 0x73c0c180b50f46) (w 0x8dc0da85a70876 0x23ac36c849d0dc2 0xec11c800d0006 0x34b43f6403b836a)) (q (w 0x1f2c58687bc81bb 0xec0c180dc81c7 0x10ec0e7821906ea 0x340da85a70db2) (w 0xb201dc2370006 0x2062016c7a300d2 0x1f7a06ec80d1556 0x3ae3f387e1147a)))) (q (q (q (w 0x73c0ab84330a51 0xc00685a70876 0xee0da803b046e 0x73a07cca3d0fc1) (w 0x140421d852906c6 0x1b8475b8bb913b6 0x6d411b85a70076 0xf201dc00d0006)) (q (w 0x73c2c286e11d6e 0xe4406487ed0a1a 0x42e01d8003001a 0x9143708ae30169) (w 0x143417081cf00e2 0x2d61c880c903e6 0x1fba08dcaab0f81 0x2d400640eb81d6))) (q (q (w 0x3e205ac03b0006 0x1fbc15887df0176 0x1b843f38eb71772 0x32408580b5034e) (w 0x34001803b0722 0x12cc0bc836a8077 0x1e3c3cd84ea816b 0x29e424e870f0193)) (q (w 0xc3418581c51802 0x8dc0e78ca704ca 0x1efc6da87c081f3 0x92c0388ae30f96) (w 0x6d403c86e101f2 0x2d436c80a7046e 0x14a429b81bd0fda 0x34001803b014e))))) (q (q (q (q (w 0x1af418e40798472 0x2b8c03882910c9a 0x2bc3e540a78222 0x1b8413287a3014e) (w 0x9c1ae40a78db2 0x7f405380af8496 0x39c24e84ad0a52 0x3400186d911d6)) (q (w 0x8640da80790472 0x305c32940a78076 0x2bc1dd839d12de 0x7a42f08f2506ba) (w 0x29c0168183039e 0x3400186d90432 0xb603c8237036a 0x9040de80af071d))) (q (q (w 0x1f8203cc2390006 0x1f7c0738597193a 0x60c1588075142e 0x69c0ba87e71772) (w 0x8e403c8219005a 0x1b643708223036a 0x322016c00d0076 0x47c24e81891666)) (q (w 0x4b465385390a6a 0x7d40de89c500aa 0x1c412281fb02ea 0x89417081cf0b1a) (w 0xe4415a81f30a1a 0x3401d86e1005a 0x22cc55a400d8006 0x1b6c4cf87bf0f82)))) (q (q (q (w 0x32016c4390b52 0x59404c403b8356 0x1fba03cc5a70006 0x21943d187e11a6e) (w 0x244294816502b6 0x6d42d381430006 0x233c0b188648123 0x6d403c40998286)) (q (w 0x50c01d8091119e 0x1dea03cc1b5001a 0x14a40fa861d0112 0x340a1800302ca) (w 0x24603c81b50b4e 0x18643cf80210f81 0x1efa010c19f0222 0x1b844cf87c90236))) (q (q (w 0x24403c800d0286 0x276c28085288123 0x1b8475b8bb902b6 0x3400180790122) (w 0x22ec1c4817480f3 0x165c54c40918006 0x1f843ef815b193a 0x88c04881750fce)) (q (w 0x340ef81cd048e 0x2460da80790076 0x24437080891771 0xec0ba838903ea) (w 0x34001824700f2 0x2262a6800a80f3 0x5940b384db0015 0x7c42d3800d0006))))))) (q (q (q (q (q (q (w 0x56c0af80888123 0x50c048802c8113 0x3daa016c003001a 0x1f2c3df86130a92) (w 0x1e8c4cf87c70f8a 0xc3f68089005a 0x7c403c800d0286 0x18c006402d8122)) (q (w 0xb60f8802d0122 0xf2031c0890005 0x1fb436c80630dc2 0xf603c802d001a) (w 0x35b4013864d0639 0xda400581f500c7 0xb4006816502ce 0x3c72044c00300f2))) (q (q (w 0x1b84048c7e111b2 0x34044814306e6 0x11e2053c02d0db2 0x73c0c181d7057e) (w 0x7d46fe85f90fda 0xcc2cb86d9014e 0xe44006803d0112 0xb60018079005a)) (q (w 0xb401e8089119d 0x782016c00d0286 0x3adc0d48abf00de 0x34001854d06e6) (w 0xfe2019c02d00f2 0x6c400f83ff005e 0x57c1b983b90a62 0x7e001816302b6)))) (q (q (q (w 0x1554017c08d0fc1 0x13543f787ed0b2e 0x3adc55f86db0a12 0x1e40068003003e) (w 0x34dc017401f805a 0x50c1b987a30fde 0x7c2d384db0132 0xb400680030066)) (q (w 0x276c0ad83b8803f 0x7c37084d91d6e 0x7e03c800d005a 0x17141a68831027d) (w 0x6c6ba83ff041a 0x35b40978023004e 0x56c1b983b903ea 0x3401d81a702ea))) (q (q (w 0x6e03c801f0006 0x1c0fa80630771 0xdcc0ba40238006 0x7c00d80230076) (w 0xc04a800d00f2 0x6e2788964801b 0xe8c2578c4f012d 0x30c22c87b308ba)) (q (w 0xd442df85c70516 0x73c0ab83630dbe 0x3454f823709c2 0x7e0da85a70006) (w 0x1adc1d183d11605 0x2dfc2dd844b07f6 0x32fa011c0030dfe 0xe40e286b30282))))) (q (q (q (q (w 0x1c414589b10b82 0xb9c1b186df0046 0x55c10c830d0616 0x8dc27081cf0a52) (w 0x8e001800d153e 0xe40e2814103a9 0x1adc06180711362 0x7c1d280230036)) (q (w 0x1e8c17386df153e 0x864186830b06c6 0x13840e7852902ae 0xc00681b50b4e) (w 0x3d9c70e401b846e 0x1f7c21f8640803f 0x4c01f86f3003e 0x2c427784eb033e))) (q (q (w 0x178c1d18417017a 0x4e00680030b92 0x12bc0098aa30d6d 0x8e447587e9093a) (w 0xb9c36f83510196 0x14a40ab8219061a 0x342d384e1039e 0x6d400d82370006)) (q (w 0x1ef460a87c08027 0x52c758401f8f8e 0x236406880210b16 0xd8c3d1801b0026) (w 0x14a40ab83510dbe 0x6d42d384e1039e 0x4e11b8003001a 0x54c27786570145)))) (q (q (q (w 0x81425780ed01f6 0xdd41a882230fd2 0x73c0ab82190616 0x340da85a709c2) (w 0x8200dc2370006 0xffc3d1801b00d2 0x14a40ab86df06c6 0xe9411b84e1039e)) (q (w 0x3400982850b8e 0x2f5400181b50b4e 0x6d42d38013050a 0x362440340138006) (w 0x13bc2518805101a 0x17241d280e30222 0x17042e38035052e 0x1c0fa861d0b3e))) (q (q (w 0x169c001800d0dae 0xd8c75b401b836a 0x169c27081cf0dbe 0x3411b8003036a) (w 0x4e00d85290026 0x133409b401b8356 0xdcc794803101e6 0x69c75b8f331772)) (q (w 0x73c00986df0036 0x6d411b85a709c2 0x3f4009c00d0006 0x8649d80e28037) (w 0x39d446b80190f5d 0xce4038882f0342 0x23641ba8e53039e 0x24200cc00d0dae)))))) (q (q (q (q (q (w 0x50c00686d70dbe 0x6e00d808d06e6 0xaf41ff826707f1 0x7ec0978027151a) (w 0x73a011c1f51ada 0x3adc5dc85850106 0x38405d402d8dbe 0xbe00185a70b26)) (q (w 0x140c02389b105f1 0xafc0104031801a 0x4cc0e884430406 0x164c017803117aa) (w 0x6c36b802d0b4e 0xc00680130046 0xb61b981328043 0x3400980230036))) (q (q (w 0x4c28680210006 0x4c011801b005a 0x1f8a009c003001a 0x19d40ac8aad1b86) (w 0x13bc14a86b7097e 0x267c038803f09e2 0x1eec05e89b50222 0x5cc00dc3750dbe)) (q (w 0x1b5c29b8237072a 0xe942f281e90026 0x3411b81cf151a 0x6c10c40218006) (w 0x266c6f6401b8cd6 0x15c2c5811111fe 0xe9a011c7811ace 0x23ac335801b02e6)))) (q (q (q (w 0x841db82150046 0x2a340f485e5074a 0x8dc11c81cf09c2 0x3436f86d70446) (w 0x6e00180130aa2 0xef433389550d6d 0x110c2708a8d0bca 0x8940de808f03e6)) (q (w 0x1dda010c00305c2 0x2edc3c78c3f1336 0xe45de86b5027e 0xe7400f83bb13ba) (w 0x14d4483849d0a76 0x47c00c8c97059a 0x840e283950392 0x6f4047808500aa))) (q (q (w 0x154400686df0dae 0xb840f98225056a 0x6600980030036 0x9c0fd8a8d11bd) (w 0x7cc170801903ea 0x6ac001800d0036 0x6e12283888033 0x73c2fd859709c1)) (q (w 0xc010801b0446 0x4bc03a8d6c8037 0x7e001800703ea 0x184c00f83730035) (w 0x2ee43f387ef0fd2 0x1b7c36b801902ea 0xc0098551001a 0x154405187e88033))))) (q (q (q (q (w 0xc36b850d0446 0x3400c82cf0b2e 0xc3a00dc1ab0026 0x6c0ba8f330306) (w 0x1b7c00c81610d1a 0x3436e800d0026 0x2f2001c003012a 0x70c3f1400d978a)) (q (w 0x69c0c68eb68027 0x6e05b87a28033 0x7e0d180430341 0x1fb43dd8a590fcd) (w 0x364473240218fca 0x76c727827d1486 0x8c11182248047 0xc6415f82cb0586))) (q (q (w 0x4443f281db1a0e 0x8e3f480030f76 0x8a013c21d013d 0x13e4762402d8db2) (w 0x2f1460881111e06 0x17cc00f80710046 0x1eec3f287ed0006 0xb0c1988312805f)) (q (w 0x1bc42e981c68063 0x43411782270b32 0x68c727801f019e 0x2c1200fc1db0062) (w 0x1cc5e2877f0b56 0x76c00f803180e2 0x7e00187e50fda 0x242c36184231de1)))) (q (q (q (w 0xce06b84d105e6 0xcc0ee80170725 0x197c0d181a113f6 0x34e448540178ba2) (w 0x134437987c105e6 0x5c03e80770dc2 0x1f1432f85d101ae 0x1f2c5fc87c91956)) (q (w 0xbc00f87c3014a 0x1b7401680230006 0x954153401f8046 0xb66f28e4f040e) (w 0x304422c83a50049 0x2043ef848d0dc2 0x136404e802d00e2 0xc6416183170c7a))) (q (q (w 0x1eec00181db0222 0x1f94011801f0dba 0x136404e802c805f 0xb0c01880338c7a) (w 0x4440ed83170632 0xbc3f280030f76 0x1fa200fc01f0046 0x8e0e9827d053e)) (q (w 0x7a017c10707a9 0xdba018c7bb089e 0x88c16a820303fe 0x9f201ac319057e) (w 0xbc401a80231cca 0xbc18c83171b22 0xbe6af89c68047 0xc5419886d70fd9))))))))) (q (q (q (q (q (q (q (q (w 0x1f403b88f30586 0xd600181d3033a 0x198426383c50e6d 0x35454d831509d6) (w 0x185c30a803501a6 0x8c13c827b005e 0x1fa40ce81430006 0xc5e287e7133e)) (q (w 0x8e3dd8ae30db2 0x2b8a017ce9f0125 0xd4a01ac003178a 0x2b8c038802f0db6) (w 0x8c21c85a90006 0x1eec36b80350062 0x64c28281f28047 0x5ec3d181bb005f))) (q (q (w 0x228453183750a76 0x1f9c3f48791198e 0xe63f781430fda 0x67c290813d0b15) (w 0x324a01dc54109e6 0x6a01ec7e10da6 0x1dfc02880090382 0xf421c87ed06a6)) (q (w 0xc03980710872 0x50c0ce8c110013 0x2b8c03885a9133e 0x190a01fc031006a) (w 0x9dc16a83170416 0xf9430985fd04f6 0x10e401e8b7f0fce 0xb5201ec00300e2)))) (q (q (q (w 0x184c44785fd04f6 0x22021c7e70fda 0x1c401e8043018a 0x50c0ce87e90006) (w 0x16a4571803f133e 0xc401180350fde 0xf144f2873c8013 0x8e24d80251016)) (q (w 0x1f843f18db50fd9 0xee251803a804b 0xf637086dd0401 0x1dc08884390045) (w 0x68c01e86e100fa 0x44400486dd0b52 0x260018031006a 0x1eea011c45d1ec1))) (q (q (w 0x21c00140098012 0x132018c7e90fc6 0x89201ec34503da 0x73c0c782c90eca) (w 0x22540e084b71566 0x3ec08181430f22 0x2ecc265826b0cee 0x1fbc3ef8bc50fda)) (q (w 0x257436f86db0006 0x1d6a01fc0310012 0x15540fc859b1422 0x1f7c5e287ed0fc2) (w 0x1b6c36f803f0fde 0x16a42f980030062 0x2f143c587e2807f 0xc2021c7e90fbe))))) (q (q (q (q (w 0x42409d40478dbe 0x37247368177002a 0x1f943ef8bc50fda 0x17cc001804700a3) (w 0x1b6c018403f807e 0x1e8c0df802e80ab 0x298c1ba853b02f6 0x50c02a87ef1142)) (q (w 0x1f9c3f6817704d6 0xfc00187df178a 0x1972017c0470062 0xbc3f44017802e) (w 0x2b6a018c6dd005f 0x19dc4d284f90166 0x16a43f187ed0fde 0xbc01886d90c7a))) (q (q (w 0xfe3ef802f0dc2 0x5a023c5f300a1 0x19dc02387e70576 0x2f143f287ed1202) (w 0xc01780090622 0x7ca00bc031007e 0xcf44dd840f11b6 0x1e441a38249009a)) (q (w 0x68407d81430206 0x3042017c8130346 0x1f82018c0490156 0x1dc018803f8292) (w 0x10e42d4802f00e2 0x1b7c3f180031026 0xddc07d803a805f 0x2ed400589f70792)))) (q (q (q (w 0x169416f80670fc2 0x10e400187e3005e 0x1fbc36f86dd0be6 0x2400b88130dae) (w 0x12417b812c805f 0x92419e800b047a 0x50c0818791068e 0x204c0d181a101f6)) (q (w 0x5941d54031807a 0xc024800b0ab6 0x1b7c3f1803f0077 0xc2d4803100ee) (w 0x1f82018c8130872 0xe5c0b682bf1c76 0x68c0d080fb0286 0x2c146df8932807f))) (q (q (w 0xfc038827b04ee 0x1f9415d83e5026a 0xc3f480310366 0x1b743f387ef1026) (w 0x1b5c0048017005e 0x12c28e86e2805f 0xc600184070126 0x1f842aa8b3b0e65)) (q (w 0x1b6c023c7ed0fde 0x204c087803106f6 0x16a401781a30342 0x14600b80090be6) (w 0x1b6c24580471751 0x17cc1bd87e10efe 0x1f403988130062 0xbc001805100e2)))))) (q (q (q (q (q (w 0x11e00b80090b52 0xc024855b0755 0x240c17d84d080a3 0x55436d87ef1142) (w 0x1f841a9810f0946 0x68406684390fda 0x6840a180510346 0x67479040558622)) (q (w 0x115c1d283e509de 0x1dfc251848b110e 0x1c421c87e106a6 0x277c02a80730076) (w 0xc2d480470b4e 0x11e0178009002e 0xb7c02586b91125 0x102c1f7404b8a2e))) (q (q (w 0x1e4408a839680ab 0x1f8400584a3145a 0x15e2ad80030fda 0x169402a838b0096) (w 0x9ec01f404b9026 0x1b6c3f7819b0146 0x1fa415d87e31832 0xe2c3f687e70fca)) (q (w 0xbc023804b0006 0x5c4098009002e 0x3fc3f0403f8012 0x1fb43f787e30232) (w 0x20d2023c5f30c7a 0x1b64023404b81ba 0x26e43f740478dc2 0x1b841a940638fda)))) (q (q (q (w 0x277c2d484390076 0xbc00480470b4e 0xe5a023c017007e 0x204c2ad80030ca2) (w 0x204c02b406780aa 0x11c2d2805500ce 0x15e0048017005e 0x2002033c8a3102d)) (q (w 0x19c19d88d30aaa 0x1b8440986d90096 0x11c02b88130076 0xbc00b8009007e) (w 0x5e01287ee8013 0xebc5ce80cb06d9 0x2efc77383e5008a 0x3adc3f1817308ce))) (q (q (w 0x1b7c012c1430a2e 0x240888003034a 0x131c2328454805f 0x1bcc3ac859b0cba) (w 0x55427783af0de2 0x6942518b1102a2 0x1f7c5e2802f0fc2 0x1fa42f981110006)) (q (w 0x9a017c5a90f76 0x946fa402782c6 0x963ef8bc50fd2 0xc00487bb0222) (w 0x165401183e08077 0x1e443d188950ac6 0x1fbc6fa8105035e 0xc3ef8bc50fda))))) (q (q (q (q (w 0x1b6c0048111034e 0xbc3dd803b12ba 0x13bc2308a128047 0x128c2eb815508aa) (w 0x3c0c3f08df509ea 0x1f7c5e287ed0fd2 0x1eec011803b8222 0x3cca011c02f0006)) (q (w 0x69c36d8eb7004e 0x1b7c01240278012 0x1eec08880030012 0x37d40828038805f) (w 0x4443ef87ed004e 0x8c01780030f76 0x8c36b80ea805f 0x1eec017803b005e))) (q (q (w 0x117c77a40238006 0x14cc3af853b0e12 0xccc24e84a10bb2 0x25a45db8063078e) (w 0x1b843f184f9136a 0x6940a186dd0fda 0x1f7c5e280270fde 0x18f42d481110006)) (q (w 0x1b743708012805f 0x8e3dd8023005e 0x289c22a841f0a41 0x692017c3af1426) (w 0xc3dd8111178a 0x8e011801f0286 0xf9427286a10a69 0x58c5e08bbf1dce)))) (q (q (q (w 0x1f7c0128eb70fc6 0x2e72012c7e9178a 0xafc11f89030e06 0x1d941964039874e) (w 0x59c00581f70a22 0x3ec25b803902ca 0x1fb433b81af1bea 0xc0d487a30dbe)) (q (w 0xe600480270fde 0x8641d2887b0885 0x240c1f282bf1a06 0x158c3f6849d07c2) (w 0xe436f81630a96 0x1f7c5e287ef004a 0x8c01380030012 0x11542798ac6804b))) (q (q (w 0x1fa43ef8bc10f42 0x1cb40878b108073 0x166c2c787590de2 0x1fbc51e86770aaa) (w 0x1f8c36f87ed0db6 0x128c2eb85d50072 0x1f7c5e287e90fc2 0x2401280030b52)) (q (w 0xe61a3804c804b 0xbc33d84c50a41 0x2c4427783c5075e 0x8f4545402f8946) (w 0x86411f82ed031e 0x58c5328443085a 0xee3708eb71e66 0x3ec13984b7039d))))))) (q (q (q (q (q (q (w 0x299451e802f0fce 0x16a475b8f330fde 0x175c25185d50db2 0x136401d87e10fbe) (w 0x943ef80810dc2 0x9601180090006 0x2043fd83e5001d 0x1f9475b87df02c6)) (q (w 0x25741f28a22801f 0x1b7c040807f1e36 0x9c00785a50fbe 0xc01280090046) (w 0xe4264813e801f 0x1fb407d84f1068e 0x1f8400a8809156e 0x69c3f287df1e66))) (q (q (w 0x1f9400a87ec805f 0x3c01786df0fc2 0xc0048023004a 0x62c060400f8fbe) (w 0x1c19280370136 0x14d45ce838715ae 0x3b9c3fd845d07ca 0x69c75b8f3302c6)) (q (w 0xc3708081075a 0x1f7c26c80250fca 0xba007c009001e 0x1f84773845d0ef2) (w 0x1f943ef83ad001e 0x240018023004a 0x58c29e8ad6801f 0x12bc00e8292802b)))) (q (q (q (w 0x69c54883a305c6 0x3ccc75b8bb90092 0x7454f86e2803b 0x5420383fb0b4e) (w 0x3adc0138bb9001e 0x204c02840238012 0x169400f82df004b 0x2475b81630046)) (q (w 0x291a011c027001e 0x26fc33b87e70a76 0x19444a87ed0062 0x6a455f87e90dbe) (w 0x8c2af87ef034e 0xbe013800f0012 0xe7c00583b710b1 0x101c2d383cd04b6))) (q (q (w 0x1b7c2a5856307c2 0x3c0248003005e 0x1b7c010402f8046 0x169416f87e901ee) (w 0x240118003005e 0x7a010c027001e 0xb7c0108163004a 0x3c013802f0b4a)) (q (w 0x2406f83a88043 0x17940e7402382c6 0x86479481830d6e 0x19743318675057e) (w 0x1ad42df40258b2e 0x69c2c2802504ea 0x9625184ef074a 0x694293807100d9))))) (q (q (q (q (w 0xbe04586ba804f 0x50c01285a70732 0x13bc27883a5004e 0x3c3dd8111176e) (w 0x128c7998eb71772 0x8400480030fc2 0x57c07a8018804b 0x2b4c005805d00c2)) (q (w 0xf41a382490886 0x2ee400780251026 0x660048f331d6e 0x8742c3825d0015) (w 0x2642012ceb70dc6 0x2c02e815f0aea 0x3adc5dc858715a6 0x298a018c8131e66))) (q (q (w 0x1f9c01887ef02ba 0x1fa40098813004a 0x243f080190fda 0x312200cc00f0042) (w 0xe6442c80051732 0x1e8c2518a3a800b 0x1b6c01087e10fde 0x9fc4918452804b)) (q (w 0xafc11282230c0a 0xe6201dc5970cc6 0x169a01ec16b1732 0x50c0cc803d0076) (w 0x128c27783a5004e 0x1eec08880030fc2 0x2400786df0042 0x17c26f403b8032)))) (q (q (q (w 0x13c4245816f1aea 0x13a43bc8b3d01f6 0x69c1d283b309de 0xf600484a3001e) (w 0x73c33182bf10f5 0x7b40e7403f8b2e 0x1a5401e803f0b8e 0x1b6c2b482450306)) (q (w 0x1f8425188130dbe 0x8400c80250076 0x640128373001e 0xfe007803b1026) (w 0x1a5426e81830321 0xecc01e8b3d0d26 0x3c36f86db034e 0x120c505403d8012))) (q (q (w 0xf2022c859073a 0x169c3f0804506e6 0x9436f8021007e 0xec00788130032) (w 0x13bc1d280268033 0x131420d825e804f 0x3c7479083c50b02 0x4445db814309de)) (q (w 0x128c00c87bb003e 0x184465403b8012 0xf626484c315a6 0x7c0888143004d) (w 0x128c00c800f0f76 0x2a01fc0210fc2 0xd1c01c8249007a 0x3c001803f1026)))))) (q (q (q (q (q (w 0x3ccc75b8bb90032 0xa8c01d40398012 0x1f8400c800f0d72 0xe475b81730042) (w 0x19dc056403b8012 0xe43f6803b0fde 0xe600c87e50fd2 0x65c29d8d351e05)) (q (w 0x288c1f28f210a42 0x16940d3848b1212 0x88c420877f0946 0x1fa42ad815b044a) (w 0x204c2d28e5b0016 0x165201dc0030fc2 0x2ddc790403d969a 0xf42788b11032e))) (q (q (w 0x69c2458779074a 0xca41d28778807b 0xf421a885d08ba 0xfc40987e10076) (w 0xe436d86df004a 0x240018019001e 0x24c400e40198042 0x5401183fb0b4e)) (q (w 0x3adc00c800f09b2 0x1b7400940218012 0x73a009c0190042 0x9cc577800b12ce) (w 0x13f2011cf331d6e 0x13bc54d84e9021e 0x2b4c0358000804b 0xe9422c8a0b0886)))) (q (q (q (w 0x17d42a28547004a 0x3ccc75b81a71c6a 0x1fbc33b84a31ab2 0x299401187e70062) (w 0x1fb401087e10026 0x13642468d590dba 0x247998019001e 0x1f8425180268003)) (q (w 0x7c088814302c6 0x475b800f0f76 0x3bc30040138012 0xea400e8ac9022a) (w 0xdcc2468a0700a2 0x400c84d91e66 0x3c00988131d6e 0x12d4368401d8012))) (q (q (w 0x60c08a80ef039e 0x9cc2b4800b0ab6 0x7e1b985a51cb6 0x155415f85b10fdd) (w 0x7c3f388d31a9e 0xcec1b9801d0fc2 0x4c40986dd0fda 0x3adc79980010fca)) (q (w 0x2400c84d9001e 0x9fa000c0190dc2 0xe942764009886a 0xc2d08399001f) (w 0x3c16b40138002 0xd6424381cf03de 0x1e6c67a85a10026 0x1b6436b80010f1e))))) (q (q (q (q (w 0x1334288400f8db6 0x1684213850b0016 0x1462009c0010db2 0x461c8985065e) (w 0x3ec0a182708033 0x6dc0018bb30342 0x6dc00180810002 0x1b6c00c401d8002)) (q (w 0x1b5c00786d90026 0x4e6e48002801f 0x328a00cc78f1e66 0x158c2a788bd07ba) (w 0x69c0ba8d7502c6 0x4c000805b0b42 0x8d2009c78f0032 0x1b7c015401f8202))) (q (q (w 0x4e00980190f76 0xc3446a8bbb039d 0xc84072840f03da 0x2304181835b13a2) (w 0x8600082330b42 0x8e799801d0025 0x1e44736810301b1 0x1b7c009800f0042)) (q (w 0x944355400f8046 0x1fb4000879109fe 0x1eec3c786df125e 0x250c1d540138032) (w 0x4119800304e2 0x1e440818df48033 0x50c00081b70006 0x3e00780130032)))) (q (q (q (w 0x2c1d18c59039d 0xd9c45e8401031e 0x16407882c9059e 0xe62009c0010b42) (w 0x18b41d98a6903d6 0x168434884cf090e 0x421c81b70006 0x73c1db84aa8033)) (q (w 0xd6402a8487037a 0x6600085a10032 0x1f943f681db19d1 0x1f92011c7910f76) (w 0xc3c887bb003e 0x40078439036e 0x1f8c27d8126803f 0x10e40db878f0f22))) (q (q (w 0x9636f8001001e 0x1e443f0851b1925 0x44c3f64025804a 0x10e40db87bb004a) (w 0x7c3c88001001e 0xe642678b6e803f 0x10e40db8003037a 0x84c0e740258002)) (q (w 0x2a6442682d702c2 0x1e0128007076e 0x10e40db807b0f75 0x1e4427f8001001e) (w 0x7c79986df0fda 0x10e40db80030046 0x3ccc36f8001001e 0x8d4001400f803e)))))))) (q (q (q (q (w 0x34001401f8002 0x8e2b5854e801b 0x1eec0888f3b0855 0x10341f74027801a) (w 0x22dc08b800a8057 0xc60008233001e 0x2c28c89ad1ef9 0x401886e30a26)) (q (w 0xc6c3294031801e 0xcac478839f0bde 0xd5c30682670a5a 0x9c40e7818f0c56) (w 0x146408b89ad067e 0x1b6436e800b0042 0x9c1b284bd0062 0x7a010c00f0002))) (q (q (w 0x1eec00fc7e50222 0x3d9c0aa896c8063 0x67c4f281a308da 0x1f8408889f7135e) (w 0x1eec3f187e90fde 0x8401dc0030073 0x6401c403d8dae 0x360108003001a)) (q (w 0x1fb43f281db0299 0x17cc00087bb0fc6 0x1ae401e800d0006 0x7401087e90076) (w 0x3201cc6d9001b 0x36d43fe403d8dba 0x2ecc3f987f10ffe 0xe401080030222)))) (q (q (w 0x1a01cc7bb007a 0x12c401c8a9d00aa 0x3401080010b42 0xc2003c01d0062) (w 0x1c000802700b6 0xdac4ec4007803a 0x58c2b68c13018e 0x1b5c5dc81a7001e)) (w 0x42d0800702ea 0x6c0190db2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,46),(2,41210936227063030651470699544855363631),(3,1925152),(4,1080943078560579598),(6,9335110974218092372137),(7,152),(8,8855085742453584306223),(9,76171514195263464052318362),(10,8523382164185217736849),(11,1135043460573380640),(12,139103993389263),(13,68009715026029469582344220),(14,1499168),(15,15435489312),(17,129207314784413),(18,8523413689382743392390),(21,129207784661131),(22,277329700742956809251503341582),(23,8634116677870652891271),(25,596718230878584920175477530638),(26,13824876576),(29,9298240000220116467744),(32,1013430326977052786),(33,1080987069696040992),(36,14698537099),(39,5050891985803742064346595903783026),(41,2312474500397038155412144472203291),(45,1058472921126355058),(46,8523350638984000815243),(50,8301967166263362986119),(80,364817410890670097),(84,1135035764192927857),(92,1117019165250994273),(94,12214075406),(95,100616723734642),(109,129207314276466),(146,824258247879999602),(147,986341650613927958),(177,14698127515),(183,123709286916303),(184,205060126621702),(186,10469916705),(199,15772000427),(202,15771984011),(214,279803768687289349704417402894),(219,12281856078),(222,98415552807026),(241,8302025738897042055257),(256,1117015867587485728),(257,103366039781530),(263,101716906573991),(269,8302021240248908120221),(270,16980091037),(276,7637388944061812178966),(277,1378164161628233746),(281,12282388594),(285,12013690994),(295,14563295254),(299,100616455241842),(304,9150643533480996839538),(336,10662731543242737508390),(363,1058472919313989746),(364,606654394699015990405199487009),(369,120960977617053),(370,139102919147677),(400,101167352037490),(423,2535600811265774694456306232991770),(428,139103388999794),(448,85221144535073),(460,8523413684433464639535),(485,8633769856713981050927),(496,120960977551517),(507,614083548195174838264646516872),(528,58830449418317),(535,37783396483986388672765985),(548,1053945678844493871),(579,139103993348269),(583,123709286916241),(596,4206091864026900660242),(598,120410819158130),(615,124259109585010),(642,8633846428353745231919),(645,136354609651826),(670,1040445326933696657),(677,123709756686493),(696,9150580456142809219105),(711,563013732679770189),(720,129208120270962),(791,13355384887),(805,8855085742453584166959),(807,124258908258418),(823,134155586650226),(834,112434676561689027271131220),(853,63473070155292609173970966),(889,224851335921670),(890,1842038771873669164),(902,3187043),(914,168778189127695),(924,224306009833544),(931,3357681261970483920902),(979,100615582834826),(1056,62125561430033),(1059,1058459725644046478),(1062,1058473471284658290),(1078,463901001410535466),(1098,123709622419609),(1118,1017933926604423282),(1119,9298276030116244635762),(1139,6494024117452704669832),(1146,32340684347767820887670790),(1174,563012083009683516),(1212,563012083009732682),(1225,32039412254177976394006534),(1231,3691249690),(1242,5906153527),(1273,3758546994),(1284,50031470313501),(1285,8634058125577939419334),(1312,108807788399861599707005000),(1315,563013732679901276),(1326,4612194984015663063088),(1332,127008761258150),(1346,563012082808397901),(1352,121510733349021),(1356,1017933374499733618),(1358,1085496717980852429),(1360,68725986992208),(1385,8265073670418691309601),(1395,9150666050924008046639),(1396,2434178864865948489930935166894132),(1399,1085496716705276043),(1421,72540161407888364140945441),(1438,123709890822301),(1444,3357681261970484060166),(1472,1058473471284396146),(1494,113259361722383),(1499,5906251831),(1500,15033565217),(1503,508960089509019662),(1504,131955220553809),(1505,927803652893900897),(1506,13824811023),(1536,134154512908402),(1544,1058466322848104590),(1549,544997684567400496),(1566,8265132240304329556001),(1588,508963386433069073),(1632,76171182131349938307481675),(1667,3758546982),(1676,41875225666782004071175515186278834237),(1708,1040445877024596103),(1721,25840670916625),(1724,563016480385097808),(1731,13060808272824979218470),(1761,563013731606028348),(1774,126449206550542),(1787,297137952068360558589661208616),(1808,75263491412736369298186390),(1813,98409981984790),(1862,508963389251903502),(1867,138548934877277),(1879,544992183451983894),(1881,4612194984015730270287),(1907,43985767284783),(1914,66526963794000),(1971,224306882355276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563651 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x73c00681ad0fc1 0x1f7c5e08bc50fd2 0x6436c848706b2 0x1f8c00080030b42) (w 0x1bd43ad8d86801b 0xc0ed83170002 0x96443640198222 0x172c00c829b1836)) (q (w 0x17cc00687e50006 0x1b643f486d70fda 0x58c009400d8f76 0x2f045e281ac8027) (w 0x3d9a00cc7e30fbe 0x1bcc2e4862f150a 0x7440ec8b8105ae 0x12a2010c0030002))) (q (q (w 0xa0410382f10536 0x5440108d070632 0x44400081a502aa 0x330429240218006) (w 0x840388199108e 0x4c3f085410032 0x40ba80030fd2 0x343f787bb1772)) (q (w 0x4e36e87e3000e 0x86009800d0dc5 0x29a401b802907ed 0x22f428583a30016) (w 0x3c0b180230056 0x16845dc8175034e 0x2e000800704c2 0x117c23183af1691)))) (q (q (q (w 0xd3c6bc89b509d6 0x9e27c81110fbe 0x2bbc54e8d590049 0x2c3f08027091a) (w 0x168400987ed0042 0x1fbc3dd8bb90002 0x2e3f18007001a 0xc3ef8bc51d19)) (q (w 0x3042009c7e50fc6 0x8600080db02c6 0x264c60086750b1d 0x1f403b849d094a) (w 0x14c0d285230a4a 0x341c18c82bf05e2 0x10e401087e10a82 0x1fbc0ba85f30026))) (q (q (w 0x76c3f18111001a 0x1c3dd800b0fca 0x1fa2009c0010006 0x1fba009c0130dba) (w 0x1eec3f1800d1636 0x1c4016400d800e 0xe9468384590662 0x18f405c848d136a)) (q (w 0x4c3f684f9001a 0x1f8c00587e503b6 0x1eec5dc809d0006 0x1e9c007400b800e) (w 0xc9c092820e801b 0x6540c7800d04ae 0x3c0008233017e 0x4c36f800a8027))))) (q (q (q (q (w 0x86000800702ea 0x21343ef80811bb9 0x86c1ec83cf08ba 0x10444a84070746) (w 0x158c0b1802307c2 0x4c00581a70006 0x40038175001e 0x172c15081b88047)) (q (w 0x1f943f68c6903b6 0x48400080030fd2 0x17cc011805b001e 0x1b842bf87bb02e6) (w 0x1c0ba80130016 0x2ba2003c0210002 0x162c27b84f306fa 0x4440938a47125a))) (q (q (w 0x1fa436b87ef1d2e 0x1c3f3869d0002 0x42005c6dd0f46 0x10c0d18071009e) (w 0x3c00086d70fde 0xc00387e70fc6 0x1f8c00581110dba 0x1b5c01d87bb003e)) (q (w 0x13e4114400b8dba 0x1f8c3f680430222 0x1b643dd80030016 0x1eec00582008023) (w 0x4c00580168027 0x37da005c01d0022 0x2efc7738aa10412 0x2f145e08bc314ba)))) (q (q (q (w 0x1fa430987e30fbe 0x25e42cb83988023 0x13c1f284510116 0x1b743f48011002a) (w 0x1a745dc87e7001e 0x40ba86d70fde 0x4e00380030016 0x19bc32782d90fd1)) (q (w 0x76c18c82bf0dba 0x1f9c00985a30fca 0x1b5c3f787e30222 0x1eec00380030002) (w 0x2a410140138016 0xcbc71040158cde 0x27cc569811f00ba 0x5415f823b037a))) (q (q (w 0xbc1ba86750702 0x1fa4008892d148e 0x1f9c0d3800f0dba 0x1504001869d1772) (w 0x1b5c3f780130fc2 0x1c00081750f76 0x370a008c7e30016 0x19d407480ef1a32)) (q (w 0x19bc32784cf1532 0x1f940ed8319057e 0x4c3f080110b46 0x3c3f186d70fde) (w 0xc5dc8175034e 0x1eec0888001000e 0x141417240118016 0xc10e856d187a)))))) (q (q (q (q (q (w 0x5d40b18bb9000e 0x2902009c0010016 0x1bd43b187390cfe 0x17fc4bc8421044e) (w 0x16a435588bf0b2e 0x38aa00ac0010006 0x168c3f2864f03b6 0xf9477a83c1002a)) (q (w 0x14e429d85671522 0x13e45db849d05c6 0x443f687e70fc6 0x1eec00380030222) (w 0x1fbc000817502c6 0x5c2009c00b0026 0x17242ff868507e6 0x7440ec85c511ea))) (q (q (w 0x9f200bc0010006 0xc64254829b044e 0x640028597002e 0x26d41d287e70fd2) (w 0x4c3f0849f094a 0x127435583310666 0x43f184f9176e 0x1eec08880070006)) (q (w 0x1ae436c80110fda 0x12a41298448800b 0x341c18c8331057e 0x143f281db1d5e) (w 0x1f8c27c8bb7094a 0xc08880110fda 0x4c3f087bb000e 0x40058175043a)))) (q (q (q (w 0xf941d08014800b 0x1f9c01384531416 0x35e41e1845d0222 0x143f780130fc2) (w 0x2edc24e89b5074a 0x443f687e309f2 0x5600587bb000e 0xcc411587250065)) (q (w 0x10bc68383190fd2 0x129400a87e503b6 0x43f184f9176e 0xc08880110fda) (w 0x1fbc00987e10f76 0x32002c00b000a 0x95c190812b11ce 0xa0c13f81d1052e))) (q (q (w 0x88c00780010006 0x6dc05f8081001b 0x69c0ba8bb9000a 0x1600080030016) (w 0x1eec3bf81111ae5 0x12008c0030017 0x50c1e540138dbe 0x440e08065133e)) (q (w 0xc3dd80350092 0x14003800f0002 0x1c400d8bc48023 0x2c05e8a090382) (w 0x3c00187bb0fc2 0x1f7a005c011000a 0x5bc2478bad088a 0x13ac278821b08ba))))) (q (q (q (q (w 0xf8424e84ad07ca 0x5d40d385630a96 0xc00280010016 0x2cf40f1862e8023) (w 0xf94245853d08a6 0x167475989790fbe 0x2740dc87010e1a 0x1eec2bf81210002)) (q (w 0x1b6c3f785a902e6 0x3e00786e10fd2 0x16540ec8747049d 0x28423a8471045e) (w 0x1dfc325884108ba 0x1f843f4800f0ae2 0x4c00887e70fde 0x1c0d386db0222))) (q (q (w 0x2c0ba86e10f76 0x3e00180050002 0x86c22e848f15cd 0x127425684eb09e2) (w 0x4c08881a70a96 0x5d437087bb001e 0xc00580050002 0xc640ed87e48017)) (q (w 0xafc2858a988023 0x168c009800b0022 0x43dd8111001e 0x74003c0070006) (w 0x1c00680088017 0x1b8405f82230006 0x20400581a702ea 0x1c00081b70006)))) (w 0xa 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h79 h95 h96 h97 h107 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2563651 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4124,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z971 18),Z1886,Z2733⟩,⟨(R u15 Z320 15),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2041,Z2978⟩,⟨(R u15 Z518 15),(R u82 Z1322 82),Z2235,Z3469⟩,⟨Z704,Z1532,Z2448,Z3906⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4156,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1021,(R u34 Z1917 34),Z2773⟩,⟨Z362,Z1192,(R u43 Z2067 43),Z3086⟩,⟨Z565,Z1381,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3553⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u98 Z1739 98),Z2525,Z3945⟩⟩,⟨⟨(R u1 Z207 1),Z1059,Z1971,(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨Z401,Z1236,(R u34 Z2122 34),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z617,Z1424,Z2332,Z3665⟩,⟨Z821,Z1799,(R (R Z2642 u119 119) u123 123),Z4041⟩⟩,⟨⟨Z275,(R u82 Z1103 82),Z2014,(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R u65 Z443 65),Z1273,(R u43 Z2172 43),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z653,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2358,Z3799⟩,⟨(R Z940 u17 17),(R u98 Z1841 98),Z2680,(R (R Z4069 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4130,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),Z1893,(R (R Z2748 u119 119) u125 125)⟩,⟨Z332,Z1161,Z2045,Z2992⟩,⟨(R u43 (R u15 Z525 15) 43),(R u82 Z1329 82),Z2243,Z3491⟩,⟨Z716,Z1536,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3914⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4161,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1032,(R u98 Z1937 98),Z2782⟩,⟨Z380,Z1211,Z2083,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z597,(R Z1391 u123 123),Z2307,Z3582⟩,⟨(R u15 Z778 15),Z1752,Z2594,Z3952⟩⟩,⟨⟨(R u65 Z221 65),Z1069,(R (R (R Z1984 u47 47) u55 55) u167 167),(R u128 Z2900 128)⟩,⟨Z405,Z1248,(R u34 Z2134 34),(R u128 Z3214 128)⟩,⟨(R u15 Z621 15),Z1436,Z2339,Z3697⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),Z2647,Z4048⟩⟩,⟨⟨Z287,(R u82 Z1114 82),Z2020,Z2948⟩,⟨(R u65 Z450 65),(R Z1282 u81 81),(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z3319⟩,⟨(R Z665 u79 79),Z1490,Z2363,Z3823⟩,⟨Z950,Z1855,Z2693,(R (R Z4075 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4136,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z999 82),(R Z1901 u97 97),Z2753⟩,⟨Z345,(R (R Z1179 u95 95) u119 119),Z2053,Z2998⟩,⟨(R u43 (R u15 Z531 15) 43),Z1341,Z2268,Z3498⟩,⟨Z720,(R Z1549 u96 96),(R u128 Z2475 128),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨Z172,Z4165,Z172,Z172⟩,Z1043,(R u98 Z1948 98),Z2789⟩,⟨Z385,Z1218,Z2100,(R u128 Z3110 128)⟩,⟨Z606,Z1398,(R Z2324 u111 111),Z3633⟩,⟨(R u15 Z784 15),(R Z1769 u33 33),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3959⟩⟩,⟨⟨(R u65 Z231 65),(R Z1074 u81 81),Z1997,(R u128 Z2905 128)⟩,⟨(R u1 Z421 1),(R Z1259 u17 17),(R u98 Z2152 98),Z3222⟩,⟨(R u15 Z631 15),Z1447,Z2344,Z3749⟩,⟨Z917,(R u98 Z1827 98),Z2655,Z4055⟩⟩,⟨⟨Z300,(R u82 Z1121 82),Z2027,(R (R Z2961 u123 123) u125 125)⟩,⟨Z495,(R u18 Z1290 18),Z2223,Z3325⟩,⟨(R Z670 u79 79),(R Z1498 u125 125),Z2370,Z3854⟩,⟨Z960,Z1868,(R Z2699 u114 114),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1009 82),(R u34 Z1906 34),Z2761⟩,⟨(R Z351 u79 79),Z1185,Z2060,(R Z3016 u114 114)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2281,Z3524⟩,⟨(R u15 Z726 15),(R u34 Z1723 34),Z2499,Z3936⟩⟩,⟨⟨(R Z190 u66 66),Z1052,Z1958,(R Z2804 u114 114)⟩,⟨Z395,(R Z1232 u96 96),(R (R Z2114 u97 97) u107 107),Z3177⟩,⟨Z613,Z1414,(R (R Z2328 u111 111) u125 125),Z3641⟩,⟨(R Z803 u32 32),(R (R Z1793 u97 97) u107 107),Z2623,Z4034⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1083 18),(R (R Z2009 u111 111) u119 119),Z2922⟩,⟨(R u65 Z434 65),Z1265,(R u98 Z2160 98),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z643,Z1464,Z2354,Z3773⟩,⟨Z934,(R u98 Z1837 98),(R Z2670 u50 50),Z4061⟩⟩,⟨⟨(R u15 Z315 15),Z1135,Z2032,Z2968⟩,⟨(R Z510 u66 66),(R u18 Z1303 18),(R u43 Z2229 43),Z3382⟩,⟨Z680,Z1509,Z2376,Z3896⟩,⟨(R Z964 u81 81),(R Z1877 u33 33),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4127,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z972 18),Z1887,Z2736⟩,⟨Z323,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2042,(R Z2989 u50 50)⟩,⟨(R u43 (R u15 Z519 15) 43),(R u82 Z1323 82),Z2239,Z3472⟩,⟨Z705,Z1533,Z2450,Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4157,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,(R u34 Z1922 34),(R Z2776 u50 50)⟩,⟨Z363,Z1198,(R u43 Z2076 43),Z3087⟩,⟨Z575,(R Z1388 u95 95),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3559⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z211 1),Z1063,(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨Z402,Z1239,(R u34 Z2125 34),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z618,Z1428,Z2333,Z3670⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 Z1800 34),(R Z2643 u119 119),Z4044⟩⟩,⟨⟨Z276,(R u82 Z1107 82),Z2016,(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R u65 Z446 65),Z1274,(R u43 Z2174 43),(R u128 (R Z3316 u96 96) 128)⟩,⟨Z654,Z1478,Z2359,Z3800⟩,⟨(R Z941 u17 17),Z1850,Z2681,(R (R Z4070 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4131,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z985 18),Z1894,(R Z2749 u119 119)⟩,⟨Z333,Z1167,Z2046,Z2994⟩,⟨(R u43 Z528 43),(R u82 Z1331 82),Z2262,Z3493⟩,⟨Z717,Z1545,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3917⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4162,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1037,(R u98 Z1938 98),Z2783⟩,⟨Z382,Z1212,(R Z2089 u33 33),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z599,(R (R Z1392 u95 95) u123 123),Z2311,Z3585⟩,⟨(R u15 Z779 15),(R u43 Z1754 43),Z2597,Z3955⟩⟩,⟨⟨(R u65 Z225 65),(R Z1070 u81 81),Z1985,(R u128 Z2902 128)⟩,⟨Z406,Z1251,(R u98 Z2145 98),(R u128 Z3216 128)⟩,⟨(R u15 Z622 15),Z1440,Z2341,Z3706⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),Z2652,Z4049⟩⟩,⟨⟨Z288,(R u82 Z1115 82),Z2021,Z2958⟩,⟨(R u65 Z452 65),(R Z1285 u81 81),(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z3321⟩,⟨(R Z666 u79 79),(R (R Z1495 u95 95) u125 125),Z2364,Z3847⟩,⟨Z951,Z1860,(R Z2695 u114 114),(R (R Z4076 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4137,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),(R Z1903 u97 97),Z2755⟩,⟨(R Z347 u79 79),(R (R Z1180 u95 95) u119 119),Z2055,(R Z3012 u114 114)⟩,⟨(R u43 Z532 43),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2269,Z3500⟩,⟨Z721,(R Z1550 u96 96),(R u128 Z2481 128),Z3928⟩⟩,⟨⟨⟨Z175,Z4166,Z175,Z175⟩,(R Z1044 u17 17),(R u98 Z1949 98),(R Z2800 u114 114)⟩,⟨Z386,Z1224,Z2109,(R u128 Z3114 128)⟩,⟨Z607,Z1403,(R (R Z2325 u111 111) u125 125),Z3635⟩,⟨(R u15 Z786 15),Z1778,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3960⟩⟩,⟨⟨(R u65 Z232 65),Z1076,(R (R Z2005 u111 111) u119 119),(R Z2908 u119 119)⟩,⟨(R u1 Z423 1),(R Z1260 u17 17),(R u98 Z2154 98),Z3223⟩,⟨(R u15 Z632 15),Z1452,Z2345,Z3756⟩,⟨Z922,(R u98 Z1828 98),Z2656,Z4056⟩⟩,⟨⟨(R u15 Z308 15),Z1126,Z2028,(R (R Z2964 u123 123) u125 125)⟩,⟨Z497,(R u18 Z1293 18),(R u43 Z2224 43),Z3327⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),Z2371,Z3866⟩,⟨Z961,Z1872,Z2700,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4153,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1010 82),(R u34 Z1910 34),Z2762⟩,⟨(R Z352 u79 79),Z1186,Z2063,(R Z3017 u114 114)⟩,⟨(R (R Z561 u79 79) u107 107),Z1369,Z2283,Z3525⟩,⟨(R u15 Z729 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3938⟩⟩,⟨⟨(R Z191 u66 66),Z1053,Z1959,(R Z2805 u114 114)⟩,⟨Z398,(R Z1233 u96 96),(R (R Z2116 u97 97) u107 107),Z3194⟩,⟨Z614,(R Z1415 u32 32),Z2329,Z3642⟩,⟨Z814,(R (R Z1794 u97 97) u107 107),Z2630,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1087 18),(R (R Z2010 u111 111) u119 119),Z2932⟩,⟨(R u65 Z437 65),Z1267,(R u98 Z2161 98),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z650,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2355,Z3774⟩,⟨Z935,(R u98 Z1838 98),(R Z2671 u50 50),Z4063⟩⟩,⟨⟨Z316,Z1141,Z2033,Z2971⟩,⟨Z512,(R u18 Z1306 18),(R u43 Z2230 43),Z3385⟩,⟨Z681,Z1510,Z2380,Z3901⟩,⟨(R Z966 u81 81),Z1880,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4128,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z974 18),Z1888,Z2745⟩,⟨Z329,Z1156,Z2043,(R Z2990 u50 50)⟩,⟨(R u43 Z522 43),(R u82 Z1325 82),Z2240,Z3488⟩,⟨Z706,Z1534,Z2453,Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4158,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1025,(R u98 Z1932 98),(R Z2778 u50 50)⟩,⟨Z373,(R Z1203 u32 32),(R u43 Z2077 43),Z3091⟩,⟨Z595,(R (R Z1389 u95 95) u123 123),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3560⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1746,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3949⟩⟩,⟨⟨(R u1 Z212 1),Z1064,(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨Z403,Z1242,(R u34 Z2128 34),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z619 15),Z1429,Z2335,Z3690⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z1801 34),(R (R Z2645 u119 119) u123 123),Z4045⟩⟩,⟨⟨Z277,(R u82 Z1109 82),Z2017,Z2946⟩,⟨(R u65 Z447 65),Z1277,(R u43 Z2179 43),Z3317⟩,⟨Z663,Z1479,Z2361,Z3813⟩,⟨Z948,Z1852,Z2682,(R (R Z4073 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4132,Z88,Z88⟩,(R u82 Z997 82),Z1898,(R (R Z2750 u119 119) u125 125)⟩,⟨Z336,(R Z1176 u95 95),Z2047,Z2995⟩,⟨(R u15 Z529 15),(R u82 Z1332 82),Z2265,Z3495⟩,⟨Z718,Z1546,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4163,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,(R u98 Z1942 98),Z2787⟩,⟨Z383,Z1214,Z2096,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z600,(R (R Z1393 u95 95) u123 123),Z2320,Z3613⟩,⟨(R u15 Z781 15),(R u43 Z1763 43),Z2604,Z3956⟩⟩,⟨⟨(R u65 Z226 65),(R Z1071 u81 81),Z1988,(R u128 Z2903 128)⟩,⟨(R u1 Z417 1),Z1254,(R u98 Z2148 98),(R u128 Z3218 128)⟩,⟨Z628,(R Z1442 u96 96),Z2342,Z3745⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),Z2653,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1119 82),Z2025,(R (R Z2959 u123 123) u125 125)⟩,⟨Z455,(R Z1286 u81 81),(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3323⟩,⟨(R Z667 u79 79),(R (R Z1496 u95 95) u125 125),Z2365,Z3848⟩,⟨Z952,Z1866,(R Z2696 u114 114),(R (R Z4077 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4138,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1007 82),(R Z1904 u97 97),Z2756⟩,⟨(R Z348 u79 79),(R (R Z1181 u95 95) u119 119),Z2056,(R Z3013 u114 114)⟩,⟨Z541,(R (R (R Z1364 u31 31) u59 59) u155 155),(R Z2270 u107 107),Z3505⟩,⟨Z723,(R Z1552 u96 96),(R Z2483 u111 111),Z3930⟩⟩,⟨⟨⟨Z184,Z4167,Z184,Z184⟩,(R Z1048 u17 17),(R u98 Z1950 98),(R Z2801 u114 114)⟩,⟨Z387,Z1227,(R (R Z2111 u97 97) u107 107),(R u128 Z3115 128)⟩,⟨Z611,Z1404,(R (R Z2326 u111 111) u125 125),Z3637⟩,⟨Z792,Z1779,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4017⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1077 18),(R Z2006 u111 111),Z2912⟩,⟨(R u1 Z424 1),Z1262,(R u98 Z2157 98),(R Z3228 u125 125)⟩,⟨(R u15 Z633 15),Z1453,Z2348,Z3765⟩,⟨Z924,(R u98 Z1829 98),Z2664,Z4059⟩⟩,⟨⟨(R u15 Z309 15),Z1129,Z2030,Z2965⟩,⟨Z498,(R u18 Z1297 18),(R u43 Z2226 43),Z3328⟩,⟨Z674,Z1500,Z2374,Z3868⟩,⟨Z962,(R Z1874 u33 33),Z2706,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4154,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1011 82),(R u34 Z1911 34),Z2767⟩,⟨Z353,Z1188,Z2064,Z3071⟩,⟨(R (R Z563 u79 79) u107 107),Z1370,Z2285,Z3546⟩,⟨(R u15 Z735 15),(R u98 Z1735 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3939⟩⟩,⟨⟨Z194,Z1057,Z1962,Z2859⟩,⟨Z399,(R Z1234 u96 96),Z2117,Z3195⟩,⟨Z615,(R Z1420 u32 32),Z2330,Z3651⟩,⟨Z816,(R (R Z1796 u97 97) u107 107),Z2636,Z4038⟩⟩,⟨⟨Z244,(R u18 Z1089 18),Z2011,(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R u65 Z440 65),Z1268,(R u98 Z2163 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z651,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2356,Z3793⟩,⟨Z936,(R u98 Z1839 98),Z2678,Z4064⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2039,Z2972⟩,⟨(R u15 Z513 15),(R u82 Z1316 82),(R u43 Z2231 43),Z3445⟩,⟨Z700,Z1519,Z2381,Z3902⟩,⟨(R Z967 u81 81),Z1881,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4129,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z981 18),Z1892,(R (R Z2747 u119 119) u125 125)⟩,⟨Z330,Z1158,Z2044,(R Z2991 u50 50)⟩,⟨(R u15 Z524 15),(R u82 Z1328 82),Z2242,Z3489⟩,⟨Z713,Z1535,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3913⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4160,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1027,(R u98 Z1936 98),Z2781⟩,⟨(R Z377 u136 136),(R Z1208 u32 32),(R u43 Z2080 43),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z596,(R (R Z1390 u95 95) u123 123),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3561⟩,⟨Z777,(R u43 Z1751 43),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3951⟩⟩,⟨⟨(R u1 Z213 1),Z1065,(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨Z404,Z1247,(R u34 Z2131 34),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z620 15),Z1430,Z2337,Z3691⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1802 34),(R (R Z2646 u119 119) u123 123),Z4046⟩⟩,⟨⟨Z282,(R u82 Z1113 82),Z2019,Z2947⟩,⟨(R u65 Z449 65),Z1280,(R u43 Z2185 43),Z3318⟩,⟨Z664,Z1481,Z2362,Z3816⟩,⟨Z949,Z1854,Z2692,(R (R Z4074 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4135,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z998 82),(R Z1900 u97 97),(R (R Z2752 u119 119) u125 125)⟩,⟨Z342,(R (R Z1177 u95 95) u119 119),Z2052,Z2997⟩,⟨(R u43 (R u15 Z530 15) 43),Z1337,Z2267,Z3496⟩,⟨Z719,(R Z1548 u96 96),(R u128 Z2473 128),Z3923⟩⟩,⟨⟨⟨Z139,Z4164,Z139,Z139⟩,Z1039,(R u98 Z1943 98),Z2788⟩,⟨Z384,Z1215,Z2097,(R u128 Z3109 128)⟩,⟨Z605,Z1394,(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨(R u15 Z782 15),(R u43 Z1764 43),Z2610,Z3957⟩⟩,⟨⟨(R u65 Z227 65),(R Z1072 u81 81),Z1991,Z2904⟩,⟨(R u1 Z420 1),(R Z1256 u17 17),(R u98 Z2151 98),(R u128 Z3219 128)⟩,⟨(R u15 Z630 15),(R Z1446 u96 96),Z2343,Z3746⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1826 98),Z2654,Z4053⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1120 82),Z2026,(R (R Z2960 u123 123) u125 125)⟩,⟨Z486,Z1288,(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3324⟩,⟨(R Z668 u79 79),(R (R Z1497 u95 95) u125 125),Z2368,Z3849⟩,⟨Z953,Z1867,(R Z2697 u114 114),(R (R Z4078 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1008 82),Z1905,Z2757⟩,⟨(R Z350 u79 79),Z1182,Z2058,(R Z3015 u114 114)⟩,⟨Z546,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2276,Z3506⟩,⟨(R u15 Z725 15),(R u34 Z1719 34),Z2488,Z3931⟩⟩,⟨⟨Z185,Z1051,Z1955,(R Z2802 u114 114)⟩,⟨Z392,(R Z1230 u96 96),(R (R Z2112 u97 97) u107 107),(R Z3121 u123 123)⟩,⟨Z612,Z1410,(R Z2327 u125 125),Z3639⟩,⟨Z795,Z1791,(R (R (R Z2620 u55 55) u59 59) u179 179),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1081 18),(R (R Z2008 u111 111) u119 119),Z2920⟩,⟨(R u1 Z426 1),Z1264,(R u98 Z2158 98),(R u128 (R u127 Z3291 127) 128)⟩,⟨(R u15 Z634 15),Z1455,Z2351,Z3771⟩,⟨Z926,(R u98 Z1836 98),Z2665,Z4060⟩⟩,⟨⟨(R u15 Z314 15),Z1132,Z2031,Z2966⟩,⟨Z501,(R u18 Z1299 18),(R u43 Z2228 43),Z3380⟩,⟨Z675,Z1507,Z2375,Z3895⟩,⟨Z963,(R Z1875 u33 33),Z2710,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4155,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1012 82),(R u34 Z1916 34),Z2768⟩,⟨Z361,Z1189,(R u43 Z2065 43),Z3085⟩,⟨(R (R Z564 u79 79) u107 107),Z1375,Z2294,Z3547⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u98 Z1736 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3944⟩⟩,⟨⟨(R u1 Z205 1),Z1058,Z1965,Z2872⟩,⟨Z400,Z1235,(R u34 Z2119 34),Z3196⟩,⟨Z616,Z1423,Z2331,Z3661⟩,⟨Z818,(R (R Z1798 u97 97) u107 107),(R (R Z2641 u119 119) u123 123),Z4040⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z1094 18),Z2013,(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R u65 Z441 65),Z1271,Z2166,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z652,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2357,Z3794⟩,⟨Z937,(R u98 Z1840 98),Z2679,(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2040,Z2977⟩,⟨(R u15 Z517 15),(R u82 Z1319 82),(R u43 Z2233 43),Z3449⟩,⟨Z703,Z1520,Z2435,(R (R Z3903 u32 32) u96 96)⟩,⟨Z970,Z1882,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4113⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
