import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 548875) (lf 63225475784723) (lf 1612345848116068390) (lf 3416479)) (node (lf 1812111379) (lf 8389107771) (lf 1657395039200673840) (lf 131951999451166)) (node (lf 50031738707979) (lf 129206509461643) (lf 3162371) (lf 119861129461846)) (node (lf 3691307015) (lf 1761367) (lf 3293509) (lf 3691307015))) (node (node (lf 11208351879) (lf 4094074931) (lf 108807456308923179341512744) (lf 113259361976336)) (node (lf 15944596496403) (lf 1135011022027194524) (lf 68727597867123) (lf 15704342563)) (node (lf 6862900449933387776138) (lf 1504253957890457670) (lf 3424537) (lf 15704342629)) (node (lf 1400875) (lf 16711868569) (lf 3473751) (lf 1400875))) (node (node (lf 5033517067) (lf 12282388631) (lf 129758144512202) (lf 10201096216)) (node (lf 47832446984211) (lf 827469) (lf 139104664330421) (lf 131953610063926)) (node (lf 10551960966121102983182) (lf 1974417) (lf 3359023) (lf 136355683172466)) (node (lf 4094042157) (lf 120410617757850) (lf 3178857) (lf 4094042157))) (node (node (lf 43432789811215) (lf 1414162721943142426) (lf 132507057873101) (lf 119857237147676)) (node (lf 7896026202252887867526) (lf 126457663250566) (lf 14020102025498824769596) (lf 14630469699)) (node (lf 1368227) (lf 120410953375891) (lf 3440955) (lf 1368227)) (node (lf 1450033) (lf 106993846205060452603936802) (lf 3539313) (lf 1450033)))) (node (node (node (lf 1204359) (lf 63225878437907) (lf 127558852821158) (lf 3441023)) (node (lf 3422773267) (lf 4094074909) (lf 64329148424243) (lf 12214255651)) (node (lf 102815008792731) (lf 1679437) (lf 3260675) (lf 131955757547606)) (node (lf 127004935774343) (lf 1540282755446358086) (lf 3244363) (lf 127004935774343))) (node (node (lf 13745036271623) (lf 12685058227) (lf 136904835915945) (lf 126453501706256)) (node (lf 954862087250813074) (lf 12483739806) (lf 64329148440629) (lf 16643981347)) (node (lf 86321998758028) (lf 13893198023) (lf 3440927) (lf 128658296356966)) (node (lf 3959775243) (lf 2039961) (lf 3391835) (lf 3959775243))) (node (node (lf 10403045515) (lf 101717107875993) (lf 129207784521898) (lf 126454038577176)) (node (lf 47832446984199) (lf 1736908) (lf 2039929) (lf 113262180548666)) (node (lf 2214846493) (lf 63227757764691) (lf 3506479) (lf 2214846493)) (node (lf 15906218155) (lf 68725718605909) (lf 3391851) (lf 15906218155))) (node (node (lf 5301723147) (lf 103916399648939) (lf 130307900154029) (lf 138548935098396)) (node (lf 828746454143238280) (lf 50033081294923) (lf 16980541628) (lf 16107044931)) (node (lf 10773348927599370633250) (lf 1089988771796639890) (lf 3277117) (lf 10773348927599370633250)) (node (lf 7583703081) (lf 128658297348258) (lf 3342709) (lf 7583703081)))) (node (node (node (lf 1335443) (lf 133602945179827) (lf 66528037642343) (lf 83572547584016)) (node (lf 12013707411) (lf 95509714816837451367415836) (lf 1666395641519685682) (lf 13825064995)) (node (lf 120409073885339) (lf 1679563) (lf 3350935) (lf 14630559834)) (node (lf 7046766631) (lf 14430134471) (lf 3490127) (lf 7046766631))) (node (node (lf 92919001391241) (lf 16443154581) (lf 58830516477995) (lf 136349106503696)) (node (lf 47830433718291) (lf 175930450870304) (lf 139104933028083) (lf 102266795671606)) (node (lf 103364630315148) (lf 16174932173) (lf 3178789) (lf 138553901154406)) (node (lf 129205167038635) (lf 52232909840411) (lf 3514795) (lf 129205167038635))) (node (node (lf 13624500363) (lf 1531963) (lf 62129722712109) (lf 136349643374616)) (node (lf 100615582834823) (lf 47834057990151) (lf 206716776947816) (lf 126456320278586)) (node (lf 18143888220177) (lf 63227757748243) (lf 3309875) (lf 18143888220177)) (node (lf 3288686631) (lf 6376087639) (lf 3178861) (lf 3288686631))) (node (node (lf 113810124972175) (lf 12550824091) (lf 1080994218401956012) (lf 102265185058846)) (node (lf 50029859676187) (lf 99740291179273090748661770) (lf 1056863) (lf 119860592590926)) (node (lf 1417385) (lf 7852433491) (lf 3440961) (lf 1417385)) (node (lf 7583703085) (lf 860261) (lf 3424633) (lf 7583703085)))) (node (node (node (lf 2617368583) (lf 133603213598867) (lf 66527500754985) (lf 10939924496)) (node (lf 14161207443) (lf 139100906021021) (lf 134156727894194) (lf 14630469667)) (node (lf 120407194820747) (lf 1695823) (lf 3547567) (lf 133055537627226)) (node (lf 12416524455) (lf 16711868629) (lf 3342675) (lf 12416524455))) (node (node (lf 2885804043) (lf 170427993702422) (lf 1630361895557480490) (lf 10200834072)) (node (lf 30238247673863) (lf 614467) (lf 139104664576181) (lf 119858981978166)) (node (lf 18144022421519) (lf 16174932113) (lf 3326245) (lf 138554169589866)) (node (lf 1417261) (lf 12765570287955624935450) (lf 3359079) (lf 1417261))) (node (node (lf 918828891648401546) (lf 32439015923739) (lf 68727060930605) (lf 102265050841116)) (node (lf 118209782145171) (lf 118211393151111) (lf 2072701) (lf 136351925076026)) (node (lf 319523) (lf 133605361361107) (lf 3506487) (lf 319523)) (node (lf 166029477363750) (lf 6376054815) (lf 3375473) (lf 166029477363750))) (node (node (lf 927820697673220230) (lf 1548349) (lf 62129722695729) (lf 119857371365406)) (node (lf 32437673615371) (lf 120410282221707) (lf 1056893) (lf 131955220676686)) (node (lf 1368103) (lf 14295916693) (lf 3547567) (lf 1368103)) (node (lf 1466419) (lf 57731273482279) (lf 3187075) (lf 1466419))))) (node (node (node (node (lf 548883) (lf 32439284424723) (lf 1612345298024710182) (lf 3359103)) (node (lf 1812127763) (lf 33539064504349) (lf 16175177961) (lf 133051511095326)) (node (lf 85232590831888008332066826) (lf 129207314768011) (lf 3187075) (lf 14362124374)) (node (lf 6912663591) (lf 52232641470535) (lf 3342661) (lf 6912663591))) (node (node (lf 13355835527) (lf 7852171315) (lf 108807751488355205353373736) (lf 117657408552976)) (node (lf 29139004497941) (lf 1532087) (lf 66528306159669) (lf 15704809578)) (node (lf 8043618172539877081226) (lf 1504253957890457614) (lf 3490073) (lf 16107044965)) (node (lf 3959791659) (lf 2040021) (lf 3490135) (lf 3959791659))) (node (node (lf 9597722763) (lf 828762948696850582) (lf 129758144512170) (lf 113259898847256)) (node (lf 30238650327047) (lf 827477) (lf 1135043461982863540) (lf 136351656640566)) (node (lf 10551960966121102950414) (lf 131955221430416) (lf 3408175) (lf 138554706460786)) (node (lf 7315267629) (lf 14698561690) (lf 3211625) (lf 7315267629))) (node (node (lf 5301739535) (lf 12685107379) (lf 132507057873069) (lf 128653330300956)) (node (lf 1253401) (lf 126458200121478) (lf 14020102025498287898684) (lf 827459)) (node (lf 1400995) (lf 133605092909203) (lf 3473723) (lf 1400995)) (node (lf 401453) (lf 106994141352965631956762658) (lf 3359091) (lf 401453)))) (node (node (node (lf 1335431) (lf 92484965266054652776169490) (lf 127558852591782) (lf 3473791)) (node (lf 5570256915) (lf 8389107765) (lf 63228563054643) (lf 12215148598)) (node (lf 120407194837147) (lf 6241755211) (lf 3285391) (lf 133055269191766)) (node (lf 127005875298439) (lf 1540282755446358038) (lf 3342667) (lf 127005875298439))) (node (node (lf 22541666230281) (lf 16443154611) (lf 136905372803241) (lf 128652524994576)) (node (lf 1237015) (lf 4094042145) (lf 68727597867093) (lf 16644333688)) (node (lf 103364630364308) (lf 113813078204559) (lf 3473695) (lf 131956831289446)) (node (lf 7181131819) (lf 136353804877976) (lf 3490139) (lf 7181131819))) (node (node (lf 11476787339) (lf 136901614297241) (lf 1941613) (lf 128653061865496)) (node (lf 84022336846697872777953286) (lf 1630279) (lf 1693423836756607080) (lf 117660227125306)) (node (lf 18144022437905) (lf 63227623530515) (lf 3522863) (lf 18144022437905)) (node (lf 12684992653) (lf 51133398294557) (lf 3441003) (lf 12684992653))) (node (node (lf 2080497671) (lf 103916399648923) (lf 139104396091597) (lf 10603487262)) (node (lf 1269787) (lf 58829979639883) (lf 16980476092) (lf 16643981379)) (node (lf 1384611) (lf 1089990970819895442) (lf 3350935) (lf 1384611)) (node (lf 401425) (lf 133056343859362) (lf 3252619) (lf 401425)))) (node (node (node (lf 89070240874630) (lf 133603213615283) (lf 62129454243913) (lf 85771570872336)) (node (lf 14161191059) (lf 103916399665309) (lf 1666395090623021106) (lf 13825761358)) (node (lf 102815008776339) (lf 15906480331) (lf 3449251) (lf 126458467762266)) (node (lf 3288670217) (lf 14430134423) (lf 3539279) (lf 3288670217))) (node (node (lf 92368641532038) (lf 1499191) (lf 1630362445917470794) (lf 138548129792016)) (node (lf 17044108140551) (lf 1441222253529661472) (lf 136905641320661) (lf 12214362166)) (node (lf 1302559) (lf 13893214353) (lf 3195173) (lf 131957099724906)) (node (lf 129204227498123) (lf 50033349713947) (lf 3162467) (lf 129204227498123))) (node (node (lf 95118293082253) (lf 33539064487979) (lf 68726792478765) (lf 138548666662936)) (node (lf 118209782161559) (lf 56630687883271) (lf 16712114409) (lf 128655343566906)) (node (lf 2214830105) (lf 102157552558725185994768402) (lf 3359031) (lf 2214830105)) (node (lf 3288686607) (lf 6376087631) (lf 3244397) (lf 3288686607))) (node (node (lf 113810124955787) (lf 12550758555) (lf 1135037413930401964) (lf 10603749406)) (node (lf 50031738724379) (lf 120410416455883) (lf 25636634718) (lf 13825253454)) (node (lf 1482921) (lf 7852499029) (lf 3473729) (lf 1482921)) (node (lf 3288670225) (lf 893029) (lf 3449251) (lf 3288670225)))) (node (node (node (lf 4764852231) (lf 6863008549520194945170) (lf 57731273269289) (lf 100065222246416)) (node (lf 12013756563) (lf 139100905971869) (lf 134156727763122) (lf 14631067738)) (node (lf 120409073901723) (lf 43435743043599) (lf 3383707) (lf 136354072559706)) (node (lf 11342766217) (lf 14430150809) (lf 3359063) (lf 11342766217))) (node (node (lf 5033287691) (lf 170427993604118) (lf 130307900334283) (lf 10939990040)) (node (lf 47832447000599) (lf 680003) (lf 134706483601589) (lf 12214640694)) (node (lf 17044242358287) (lf 1974477) (lf 3162411) (lf 133057014022256)) (node (lf 3288703019) (lf 12765570287405265141786) (lf 3424615) (lf 3288703019))) (node (node (lf 1171471) (lf 1414163272303001642) (lf 62129722466349) (lf 10469531676)) (node (lf 118209782210711) (lf 127007486173319) (lf 68727329366077) (lf 138550948364346)) (node (lf 352291) (lf 120410819158163) (lf 3522871) (lf 352291)) (node (lf 166029477363726) (lf 6375989279) (lf 3441009) (lf 166029477363726))) (node (node (lf 26940249612303) (lf 4094124085) (lf 1657395039200706664) (lf 10604027934)) (node (lf 50029859659787) (lf 129206375243915) (lf 8658034801) (lf 133054732320846)) (node (lf 3691323431) (lf 2007253) (lf 3178821) (lf 3691323431)) (node (lf 32439284441139) (lf 57731273252903) (lf 3219847) (lf 32439284441139))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225878470707) (lf 127008828350631) (lf 3383707)) (node (lf 3422740499) (lf 68723570860085) (lf 132506990739632) (lf 136350046027806)) (node (lf 87421711769747) (lf 981897982156300426) (lf 3195139) (lf 126458199326806)) (node (lf 6912532487) (lf 52232641470487) (lf 3211591) (lf 6912532487))) (node (node (lf 11208417415) (lf 4094074901) (lf 136905372803303) (lf 119856431841296)) (node (lf 46731190542357) (lf 1532063) (lf 68727329415253) (lf 16107044899)) (node (lf 1286173) (lf 1504253957890424846) (lf 3244315) (lf 16643981413)) (node (lf 7181017131) (lf 1745049) (lf 3539287) (lf 7181017131))) (node (node (lf 10403029131) (lf 101717107974297) (lf 1062978719843958954) (lf 117657945423896)) (node (lf 47830836371463) (lf 11953940565911115726914) (lf 1117027414004367540) (lf 138550679928886)) (node (lf 10551960965571011592206) (lf 1728595) (lf 3440943) (lf 138555109113976)) (node (lf 12684992683) (lf 14698496154) (lf 3342697) (lf 12684992683))) (node (node (lf 2080497675) (lf 12685107371) (lf 139104127639757) (lf 131951865233436)) (node (lf 1261025489527685140) (lf 7047028807) (lf 16980541676) (lf 15435874371)) (node (lf 1466531) (lf 133605361344659) (lf 3506491) (lf 1466531)) (node (lf 7583703085) (lf 106994141370980030466244642) (lf 3391859) (lf 7583703085)))) (node (node (node (lf 1204363) (lf 92487031301390908245950482) (lf 127008761233574) (lf 3506559)) (node (lf 5570453523) (lf 8389107757) (lf 1666395641519816786) (lf 12482723875)) (node (lf 120407060603027) (lf 7315497035) (lf 3293443) (lf 136353804124246)) (node (lf 819747502366670982) (lf 1540282755446259734) (lf 3359055) (lf 819747502366670982))) (node (node (lf 40133852274697) (lf 16443187381) (lf 136355549880488) (lf 131951059927056)) (node (lf 17044108140563) (lf 175925887369248) (lf 68727597867061) (lf 16912449571)) (node (lf 103364630364300) (lf 113813011087502) (lf 3490079) (lf 133056342933606)) (node (lf 7181000715) (lf 1794139) (lf 3178845) (lf 7181000715))) (node (node (lf 11476885643) (lf 136901614182553) (lf 68727060930667) (lf 131951596797976)) (node (lf 87421443301523) (lf 47834058006599) (lf 1693423836756607080) (lf 119859250413626)) (node (lf 2214846489) (lf 63228026216531) (lf 3162419) (lf 2214846489)) (node (lf 15906349229) (lf 68725718605853) (lf 3457387) (lf 15906349229))) (node (node (lf 5301723143) (lf 103916399583387) (lf 139104396091565) (lf 10940039198)) (node (lf 17044376608779) (lf 50033081278475) (lf 139104597409980) (lf 16912449603)) (node (lf 1417379) (lf 1744981) (lf 3375425) (lf 1417379)) (node (lf 925745) (lf 133056612294818) (lf 3375481) (lf 925745)))) (node (node (node (lf 1006706695) (lf 133603213631667) (lf 62129454243881) (lf 86871082516496)) (node (lf 10403111059) (lf 139100906021045) (lf 134706483716307) (lf 14362001443)) (node (lf 120407194820755) (lf 1941709) (lf 3482023) (lf 128657491050586)) (node (lf 7046832169) (lf 118211594469526) (lf 3277139) (lf 7046832169))) (node (node (lf 1138699) (lf 30239992635415) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 30238650343447) (lf 175930450772000) (lf 136905641320629) (lf 113261912113206)) (node (lf 18144022454295) (lf 1974479) (lf 3260709) (lf 133056611369066)) (node (lf 129205167022219) (lf 12765570287955625001034) (lf 3309923) (lf 129205167022219))) (node (node (lf 112710479126669) (lf 33539064487963) (lf 59930564993069) (lf 86871887822876)) (node (lf 100615985488019) (lf 98530627489893313900199942) (lf 16712016057) (lf 131953878499386)) (node (lf 2214830097) (lf 120410953392339) (lf 3424567) (lf 2214830097)) (node (lf 3288653839) (lf 6376087583) (lf 3342701) (lf 3288653839))) (node (node (lf 113810124955783) (lf 102816351084699) (lf 1135039063399170220) (lf 113260301500446)) (node (lf 32437673615379) (lf 129206509478091) (lf 8658067577) (lf 126457662455886)) (node (lf 1482925) (lf 1745107) (lf 3506497) (lf 1482925)) (node (lf 7583703081) (lf 958565) (lf 3473785) (lf 7583703081)))) (node (node (node (lf 4764917767) (lf 8929061900174174208146) (lf 66528037642313) (lf 102264245534736)) (node (lf 14161240211) (lf 139100905906333) (lf 133605831098546) (lf 15435874339)) (node (lf 120409073868947) (lf 52232104534031) (lf 3277079) (lf 138553095848026)) (node (lf 15637749927) (lf 2040023) (lf 3408215) (lf 15637749927))) (node (node (lf 2885902347) (lf 1396146124410372118) (lf 130307900334251) (lf 100065759117336)) (node (lf 30238650327059) (lf 811075) (lf 139104933028053) (lf 126456051843126)) (node (lf 52228882915343) (lf 1679505) (lf 3244331) (lf 136355548954736)) (node (lf 4094009387) (lf 120410684874907) (lf 3457383) (lf 4094009387))) (node (node (lf 17043571204107) (lf 1414163272303001626) (lf 110016824881924623227781164) (lf 113260167282716)) (node (lf 118209782145159) (lf 127008023044231) (lf 14020102025498824900700) (lf 13825065027)) (node (lf 417827) (lf 133604958691475) (lf 3359035) (lf 417827)) (node (lf 166029477330958) (lf 1859683) (lf 3457393) (lf 166029477330958))) (node (node (lf 9731956877) (lf 4094124077) (lf 13577380161132188991536) (lf 126454441230366)) (node (lf 50031738740763) (lf 129207314800843) (lf 1056889) (lf 136353267253326)) (node (lf 6912548903) (lf 1745045) (lf 3227973) (lf 6912548903)) (node (lf 63225610018867) (lf 1612345848116297798) (lf 3375485) (lf 63225610018867))))) (node (node (node (node (lf 1138823) (lf 63225610002451) (lf 127558852821190) (lf 3408255)) (node (lf 5570224147) (lf 68723570860061) (lf 1990771) (lf 138549069316126)) (node (lf 87421711769739) (lf 1053955576194228362) (lf 3227907) (lf 128657222615126)) (node (lf 127005875314855) (lf 47834326425623) (lf 3342663) (lf 127005875314855))) (node (node (lf 13356032135) (lf 7852236853) (lf 132506789404841) (lf 9664503824)) (node (lf 86321931657363) (lf 1499295) (lf 68727329415221) (lf 16107462768)) (node (lf 103914386186389) (lf 12322848423038629232654) (lf 3359007) (lf 16912449637)) (node (lf 32438613270539) (lf 16711852185) (lf 3359067) (lf 32438613270539))) (node (node (lf 13624254603) (lf 136901614297269) (lf 129758144315562) (lf 119856968712216)) (node (lf 47832447049751) (lf 1745101) (lf 1135043461982617780) (lf 12482797626)) (node (lf 87421510402190) (lf 50033618231379) (lf 3457327) (lf 87421510402190)) (node (lf 11611234445) (lf 120410617757850) (lf 3359083) (lf 11611234445))) (node (node (lf 43432789794827) (lf 12685107355) (lf 139104127639725) (lf 136349911810076)) (node (lf 1261025489527685128) (lf 1663051) (lf 139104597409980) (lf 15704342595)) (node (lf 1859747) (lf 981902380739747986) (lf 3522875) (lf 1859747)) (node (lf 401449) (lf 133606435250403) (lf 3424627) (lf 401449)))) (node (node (node (lf 1335435) (lf 92487031319405306755432466) (lf 1908841) (lf 3539327)) (node (lf 10403094675) (lf 8389107741) (lf 1666395641519816754) (lf 548899)) (node (lf 120407060603019) (lf 7315628109) (lf 3326211) (lf 138552827412566)) (node (lf 1384489) (lf 12617996332616565440534) (lf 3457359) (lf 1384489))) (node (node (lf 92919001325703) (lf 16443220149) (lf 1925227) (lf 133050571571216)) (node (lf 30238247673875) (lf 175930450870320) (lf 112434676557187076642734132) (lf 16912769148)) (node (lf 846763051944411276) (lf 1695949) (lf 3522847) (lf 136354877866086)) (node (lf 90068884532266470469812234) (lf 52232909905947) (lf 3318163) (lf 90068884532266470469812234))) (node (node (lf 13624369291) (lf 1116994424494424216) (lf 62129722712141) (lf 133051108442136)) (node (lf 100615582834835) (lf 56630687948871) (lf 206716776947828) (lf 12483076154)) (node (lf 2214846481) (lf 50033618214931) (lf 3277107) (lf 2214846481)) (node (lf 15906218125) (lf 12839492372788570325020) (lf 3539307) (lf 15906218125))) (node (node (lf 5301854223) (lf 12550824107) (lf 139104127393965) (lf 100066161770526)) (node (lf 32437673631771) (lf 99739700883462732043010058) (lf 139104597409980) (lf 117661569302606)) (node (lf 1482915) (lf 6241820755) (lf 3408193) (lf 1482915)) (node (lf 7583703057) (lf 827491) (lf 3408249) (lf 7583703057)))) (node (node (node (lf 1543626759) (lf 133602945163411) (lf 66527500755017) (lf 9663963152)) (node (lf 12013723795) (lf 103916399599773) (lf 134156727894226) (lf 14362632278)) (node (lf 102815008776331) (lf 1679501) (lf 3514795) (lf 131956025983066)) (node (lf 11879653543) (lf 1761493) (lf 3293523) (lf 11879653543))) (node (node (lf 1812062219) (lf 170427993702438) (lf 1630362445917274154) (lf 86871619387416)) (node (lf 47830836387863) (lf 581699) (lf 139104664576213) (lf 117659958689846)) (node (lf 18144022454287) (lf 1695889) (lf 3309861) (lf 136355146301546)) (node (lf 837764100167843978) (lf 12765570287955625000986) (lf 3342691) (lf 837764100167843978))) (node (node (lf 112711552966797) (lf 33539064422427) (lf 68727060930637) (lf 100066027552796)) (node (lf 118208171532435) (lf 127008023109831) (lf 136905574121656) (lf 133053390143546)) (node (lf 2214797329) (lf 133605092925651) (lf 3473719) (lf 2214797329)) (node (lf 2886000655) (lf 6376054863) (lf 3285391) (lf 2886000655))) (node (node (lf 711647915559436422) (lf 846779546229620890) (lf 1974385) (lf 117658348077086)) (node (lf 50029859659795) (lf 129207314784459) (lf 8658067569) (lf 128656685744206)) (node (lf 98967590600866) (lf 16443416787) (lf 3522881) (lf 98967590600866)) (node (lf 7583703057) (lf 1892455) (lf 3539321) (lf 7583703057)))) (node (node (node (lf 10134610055) (lf 1482805) (lf 66528037642281) (lf 9664225296)) (node (lf 14161436819) (lf 851282596235411612) (lf 2007157) (lf 15436374118)) (node (lf 120409073868939) (lf 52232104501263) (lf 3375385) (lf 15435874405)) (node (lf 15637881001) (lf 1761433) (lf 3424599) (lf 15637881001))) (node (node (lf 5033385995) (lf 12282388647) (lf 130307900137643) (lf 102264782405656)) (node (lf 47830836371475) (lf 598083) (lf 139104933028021) (lf 128655075131446)) (node (lf 10551960966121102983190) (lf 16174915729) (lf 3309867) (lf 138554572243056)) (node (lf 7315234859) (lf 14698561738) (lf 3539303) (lf 7315234859))) (node (node (lf 2080514063) (lf 1414163272302936090) (lf 139104396091627) (lf 117658213859356)) (node (lf 6715326495144419672198) (lf 117661570228358) (lf 14020102025498824900668) (lf 14362001475)) (node (lf 811043) (lf 133605361377491) (lf 3391803) (lf 811043)) (node (lf 166029074677774) (lf 63229100089443) (lf 3482023) (lf 166029074677774))) (node (node (lf 1204243) (lf 4094124061) (lf 1657395039200706608) (lf 128653464518686)) (node (lf 50031738707987) (lf 120410416439435) (lf 1056881) (lf 138552290541646)) (node (lf 56628540153895) (lf 16443416725) (lf 3260741) (lf 56628540153895)) (node (lf 63225878454323) (lf 1612345848116297766) (lf 3391869) (lf 63225878454323))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16e23a3c05f03b5 0x181429345b98c0a 0x15123a4c56d0a4f 0x18142b6474b8be6) (w 0x1d3e3a482b28e9b 0x1da3a8c0fd027d 0x14642bb404b8096 0xad428b857480ef)) (q (w 0x17cc2f845778a5a 0x176a3aac5710ea7 0xad23abc5f10be6 0xf9c203475983ee) (w 0x1d7630285408eb7 0x13ca3afc4110995 0x14b428b860d8c1a 0x13ca3b1c1430ec3))) (q (q (w 0x17b43b2c51b0c06 0x1da630285ec8ecf 0x17c628985f1099d 0x1d7c1fe85b90bd9) (w 0x18142ae476b8822 0x16042d785368abb 0x133a2c0c2c502d2 0x14542de476d8ece)) (q (w 0x1d7a3b7c4030b7b 0x1d342a047718ece 0x1da63b485528a83 0x10b23b9c2fd077d) (w 0xc441644775833a 0x1de630285d88eef 0x14ba3bdc3330591 0x3f40a0852f8a32)))) (q (q (q (w 0x7623bec4f30c1e 0x1d742ec477f8306 0x1e0e0f682b48f03 0x1e1627985190c1d) (w 0x14ae2a385df0a55 0x5023c3c27f0cc9 0x1ddc196478981fa 0x1e360d581da8f17)) (q (w 0x1e3e0b282190025 0xaba2a6c5f90a99 0x8b426347918502 0x7642a08790845b) (w 0x107c23e479383da 0x1d5c23e479583d2 0x15742b6479789a2 0x1e6e1ba87768f33))) (q (q (w 0x4a3cec3c50786 0x924074479f8d2e 0x1e8e2ef858e8f43 0x15242c8c5b10b21) (w 0x144e28985548a93 0x169a3d2c3d10cf1 0x145c2b245a78c0a 0x1e9e300855e8acb)) (q (w 0x4a2b2c5650b55 0x169c2fe469b8d36 0x1c741e8870e8b4f 0x1abe35780128f53) (w 0xb22304c60909e5 0x1eb61d287ab865e 0xb223c2c7850ab5 0xf5c38047af8736))))) (q (q (q (q (w 0x14542a347b187a6 0x1ed62b981dd0f67 0x1ede34383d90e1d 0x1ee633a83d90ddd) (w 0x1ee41ed83d70ced 0x154e30285528f73 0x15b23ddc755099d 0x1efe11d87bd8aa6)) (q (w 0x15623e0c1f904b9 0x1f0e296823b0a2e 0x167a3e2c777077d 0x1f1e294859f8be6) (w 0x18142cd47c9871a 0x1a2e34580128b37 0x13cc2a385df0c15 0x152a3e5c1dd0a8f))) (q (q (w 0x18042ff454b8a32 0x145e28b852c8f9b 0x153a296c7ad0d69 0x142e29a820f0a16) (w 0x14e234bc69702ed 0xf12288c1690a22 0x44c34d453985fe 0x12623e7c11b022e)) (q (w 0xf9c22147d18962 0x16a630085a88fa7 0x1cfa3eac4fd0e19 0x1f6637f87d7866a) (w 0x19da2aac74b0aa9 0xf54380474b8f4a 0xefa3a5c74b07b2 0x9fc33447a585fe)))) (q (q (q (w 0x1d3430147db8502 0xa3c301c4f30566 0x1f7620884008e9b 0x1f7e34283db0df9) (w 0x1f8634283d90e19 0x4a2bbc5770285 0xf7c33f46938d26 0x17723f2c6830fc7)) (q (w 0x111c1f647e78a2a 0x73422347e9809e 0x18142e347eb838a 0x1fbe0f582b48fdb) (w 0x15842f3c5f30bcd 0x171e3bc85c68ac3 0x18142f147f188fa 0x17623f9c56d0c0b))) (q (q (w 0x17b426847f58c0a 0xac43cc825c8fef 0x1fee2fc85008ff3 0x1ff60b480050a62) (w 0x13323ffc1a5035a 0x12843424801881e 0x179630085e49007 0x133a402c6050bd9)) (q (w 0x201e2f1851b0bda 0x1da4267480989e2 0x202424883850472 0x6ac0ef438589e2) (w 0x200e40186868ed3 0x20260ed85410565 0x140628185010009 0x1242281c49f09bd)))))) (q (q (q (q (q (w 0xb8c196480b8942 0x157c300854285c7 0x1e663cc825e8a87 0x203627882810562) (w 0x138228cc5190acd 0x60c20144e18942 0xfae0b383ea8acf 0x203e026804f0891)) (q (w 0xe12408c2fd0659 0x1fda409c2050942 0x7bc24047f78822 0x205e20884d0902b) (w 0x163240cc45f0885 0x1de6240858d8ef2 0x139228ac5150ae5 0x9fc3fc481b893e))) (q (q (w 0x14542ee47f989e2 0x207613c84e88a2b 0x117c272481f893e 0x1fe610287f89043) (w 0x1312411c2050925 0x1ef411c482586f6 0x177c2e647bd8562 0x1392413c5630b9b)) (q (w 0x972414c4eb045e 0x18042e4482b840a 0x20b61bb83688b93 0xa7a417c44b09d5) (w 0x146412d48318216 0x1e063c081da9067 0x1bfa41ac183046d 0x45435748378942)))) (q (q (q (w 0x13c43ac48398f52 0x7b40f5862c8eb3 0x20f622684e29077 0xb2241fc0750659) (w 0xb841ca4841872e 0xf1e1af83c685c3 0x16ea421c44d08fd 0xb5c19645bb8be6)) (q (w 0x211e1bd82c8908b 0x76216cc2d90729 0x5c412745558aaa 0x146c2f1848c9093) (w 0x173421b451b87be 0x212e3d981da8bc7 0x1a6e34d83d10f3d 0x15ea31dc63b0025))) (q (q (w 0x15ee16280050ff6 0x294050802d0052 0x1fee0a880e501ce 0x21360fd82030ff9) (w 0x213e37e83d30e35 0x191a0b5c16b0025 0xeaa428c64307a6 0xf443774853858e)) (q (w 0x13923d8c7b10de2 0xf5c383485586f6 0xf5c31048578dee 0xf5c37c48598c46) (w 0xf44366485b8e12 0xf44389485d8d96 0xf44323485f8e0a 0xf4438b48618c8a))))) (q (q (q (q (w 0xbdc1e248638e12 0x219e1ac83c290cb 0x5a2434c05f0c35 0x9ac090450b8a16) (w 0x2dc09f426b8136 0x85424e486b87b2 0x21be250876c90db 0x15ea438c5a90c0d)) (q (w 0x125a174c2e905da 0x13c183487387ce 0xac243ac3c3077e 0xac243bc4f9051e) (w 0x10ca3ddc4fd0f76 0xa043624879889a 0x182e30584f290f7 0xe9416445df8bbe))) (q (q (w 0x21fe1d182c890fb 0x1112440c33b0591 0x11163bb82c9062a 0x13ca441c2d70729) (w 0x15ac2c546078c0e 0xbc600282f10a1e 0xbd4442c4650881 0x222610a8498910f)) (q (w 0x163a3c2c7850471 0x1d8409f458f8bbe 0xe2c3e381429117 0x1f263e4813e911b) (w 0x61c447c4270811 0x1d863b087509123 0x17fc300c6010c0d 0x160e2c182c48bff)))) (q (q (q (w 0x223a449c1cf0261 0x223e0bb84750312 0x168a2eec5df0bb9 0x6d43c745a38b62) (w 0x98428c860e8bbf 0x15e42ad489589e6 0x15e605d87848ab7 0x4fa44bc55b0479)) (q (w 0x10441fe4899818e 0x10a40c384089137 0x227e1ba8366913b 0xb7a2bec57d0589) (w 0x101c450c409004e 0x229616d840c9147 0x101c3bac7750819 0x157e300855e914f))) (q (q (w 0x12c4272460184be 0x22ae07e82609153 0x131a456c2f7077d 0x22be24b849d0456) (w 0xff420181910845 0xff62d885aa8323 0xc122afc55f04b9 0x16ae221844100a2)) (q (w 0xeda458c4b709c9 0x6da1dbc4f310e2 0x228a438c269038a 0xfa2459c39d09a6) (w 0x59410e43e982ce 0x6360b0818c843b 0x6da1f6c16707d9 0x59410d41b782c6))))))) (q (q (q (q (q (q (w 0x21c60b288708437 0x108245ac4fb0ebd 0xae4177442187e2 0x6be0ad81ae85df) (w 0x12ba211c3f10845 0x57410744af87ea 0x8360ae820c841f 0x1172105c15d0415)) (q (w 0xaec1a9445d87e6 0xb5615b82d486a7 0xf821f1c15f07c5 0x57c1f243e182be) (w 0x1d461ea875087cb 0x1daa3cac4fb0f29 0x20e43db476b89f6 0xbc615c82f09073))) (q (q (w 0x1fa23c9c4ff0f25 0x56c3ff47e982ce 0xba615c82e88fff 0x223a3a6c4f90e99) (w 0x1434002488f8016 0x143e28780048a1b 0x12282c5050009 0x142400245078a0e)) (q (w 0x14262988168800b 0x5a2298c53302d1 0x14dc0b445338a6a 0xb162bf82c482d3) (w 0x1482279c60f09e5 0x16c429145218be6 0x14d62fc85b28a47 0x141229bc5f90a75)))) (q (q (q (w 0x17ec29845058bf6 0x141e2f585068a63 0x1229dc5eb0af9 0x175c29940058bae) (w 0xb162eb82c48a67 0x14322bec5af0b2d 0x15ac287450d8b5e 0x5860b080128a1f)) (q (w 0x4a0b7c16f0025 0x58c009416782ce 0x5960b2801282c7 0x4a0b6c16d0025) (w 0x1a7c009456b8cda 0x165e35380128aff 0x4a2d7c6ab0025 0x186400945b18d46))) (q (q (w 0x2e00581768027 0x5da007c00f02ed 0xaf41f140118022 0xf8615e83e082ef) (w 0x5da1f1c2bd07c9 0xfbc1f0417787de 0xf8e1f783e287c3 0x22621f2c4f90f21)) (q (w 0x1343f445b387b2 0x17ae0c5821a8baf 0x27c0b282dd06cd 0x3c00581648be7) (w 0x17ee13f82b08bf3 0x183e20b84190b01 0x11fa30cc7650ad9 0x145423f45dd8bba))))) (q (q (q (q (w 0x12641bb849c8cdb 0x1a8e0fb847e8d3f 0x13a4353c1cd08e1 0xa3428846ab89ca) (w 0x138c2d383b88f23 0x138e14383cd01e6 0x169e14085150565 0x1fa616583dd114d)) (q (w 0x16da44cc6190569 0x163c19148b78a1e 0x22e633682b28b1f 0x134245dc56d0565) (w 0x22fe15a88bd8eaa 0x230620781790815 0x66c01948c38596 0x66e22685dc8067))) (q (q (w 0x177624f82790f75 0x231607583450785 0xe52463c311077d 0x186415848c985ba) (w 0x233614c84e89197 0x233e22481c908e9 0xb3417448d18882 0x133a168c2d111a7)) (q (w 0x1dc2f682b1103e 0x10822cdc5a50b36 0xf82210c5310b86 0x17342d04531916e) (w 0xb3c1ef83890866 0xf122d0c34d05d6 0x52c43545c385fa 0x116422b8580916f)))) (q (q (q (w 0x116614087ba88af 0xf1246ac4bd0d55 0xefa46bc2e701d6 0x234246cc34505ce) (w 0xa0430148db85fa 0x237e28a848091bb 0x237c15948e1856a 0x238e11784ea91bf)) (q (w 0x2a2117c22f0989 0x2396098812d011e 0x13aa473c0230729 0x1172117c4e5045e) (w 0x10220dfc433037e 0x134411b840f02f2 0xf7424948e9840a 0x23b628885d491d7))) (q (q (w 0x22ba477c855045d 0xf9c22048f187ce 0x12dc1ab849691e7 0x23de25c849891eb) (w 0x123c246808d06a5 0x23ee2da83e091f3 0x23f623082f70881 0x10ca464c0dd1191)) (q (w 0x171247fc30f0616 0xc0c1e249018a22 0xf1402684489207 0x13aa483c303120b) (w 0x15b415a426784ce 0xf1404e83689213 0xb1c17b88ad1217 0x126c07587c0921b)))))) (q (q (q (q (q (w 0x7d41f247c18786 0x24461cb8880921f 0x244e18a82c7045d 0x207e3b6881f0561) (w 0x6321d3c3a70591 0x24562048407004e 0xb2248bc4610881 0x1340db49198732)) (q (w 0x11a6220844908d2 0x13aa485c90b077d 0xb223f5c4670fd6 0xa04158491b88ca) (w 0x247e08683c2923b 0x21d2490c2810565 0x91c26b492386ee 0xbdc4424247897e))) (q (q (w 0x21942328266924b 0x18242f3848c84cf 0x24a614e84ea924f 0x12722d3c5a70901) (w 0xc4c1df492b86ca 0x24be23684e6925b 0xd64164846b1151 0x1dcc1ba890a9263)) (q (w 0x24d623082c89267 0x6da49bc3750ee5 0xbcc485493984ca 0x24f617a82c89277) (w 0x1dca49fc1c9036d 0x7d4288494186ee 0x235646a82c89287 0x123a49dc2c71275)))) (q (q (q (w 0x8ba4a2c4a703fa 0x245a4a3c2c908ca 0x7c44a1491785ea 0x10640bf83fe9287) (w 0x2526063814282ff 0x125a4a5c40f0815 0x253e1ab894d8966 0xb224a8c3310591)) (q (w 0x1d424a9c45f10aa 0x1d9c2684751818e 0x25562a7820a8ecf 0xf0a4abc9370591) (w 0x62c452495986b6 0x247e1b2891e914b 0xdaa4adc2db0815 0x11ac117436b86ea))) (q (q (w 0x9fc12f495d858e 0x258618a82c892bf 0x13a427283150d4d 0x25961a6838a92c7) (w 0xe224b3c105028d 0x12843dd4969869a 0x2dc1a6888c8f77 0x1fde3b287f6911b)) (q (w 0x242a2b2c56504bd 0x156c11d496b873a 0x25be197887e92db 0x25c625684ab08ad) (w 0x1a2a4b9c3e7114d 0xf9c224468b820a 0x25de30c83e492eb 0x115e20e841f08ad))))) (q (q (q (q (w 0x195a345c1070d15 0x1454421497982aa 0x25ee14582b08a2b 0x25f60f181e70a11) (w 0x1e6614087991241 0x25fe07b80fb0a19 0x5a24c0c27b0561 0x125a4c1c1e303ce)) (q (w 0xf9c4c2c37b06ea 0x262617e8932930f 0x262e1e2809d077d 0x1eea4c6c3a31101) (w 0xcf443e498f8502 0x7b420888be9323 0x4b40478130917f 0x23cc1f388ce811f))) (q (q (w 0x264e4c382c8919f 0x265610984b50931 0x19524cbc1ef03b5 0x5e42064999850e) (w 0x2676102848e9337 0x10d23fac7f508f5 0x152c0ed499f83a2 0x210c0d587809343)) (q (w 0x9fc27887bc8f03 0x268e3df82b48f7b 0x86a4d2c09702c9 0x269e24e84970456) (w 0x13c413f87bf0561 0x26a61af849c8f7f 0xd7c24b822b0939 0x26ae0de87fc8457)))) (q (q (q (w 0xd7c115821b0939 0x7dc28a89208457 0x10340ce818c8a2b 0xce4312418d880e) (w 0x7b40f58717135b 0x150e2a1825e935f 0xaca3dfc1530f7d 0xb624d8c27f02aa)) (q (w 0x55c3ac49b386ea 0x112449f8440936b 0x26de16b840c927f 0x11224dcc2d70319) (w 0x5f43fe49bb85fa 0xf7c24649bd830a 0x15862b08490937f 0x14224e0c1ef0c39))) (q (q (w 0x179424849c38a6e 0x271e2a581d8938b 0x220a4e4c205046d 0x1e2a4e5c8450f36) (w 0x7624e6c3750722 0xfbc3fe49cf8a82 0xb5c20549d1857a 0x15b42a9823693a7)) (q (w 0x275e0e8825a93ab 0x8601080230819 0xf12011c32b127d 0x34070432b8216) (w 0x109420440e1800e 0x7ec142825a93b3 0x13c405d89a2850b 0x1eb432349db82ae)))))))) (q (q (q (q (q (q (q (w 0x27761e887b113b6 0x27744efc3370c49 0x1ec44d783d10f62 0x55c3c149af87a2) (w 0x1ec427887ad10c2 0x210c25b87a890c3 0xf9c1ae87150936 0x13c40fc82050e32)) (q (w 0x2ec1d2864686bb 0x1a6c1ae823907a2 0x103c205840905b6 0x15cc2a987e70902) (w 0xa9442e88610ada 0x1eac431862503de 0x1d2c2788335066e 0x60c42f817907a2))) (q (q (w 0x1ae21aec7b1135e 0x1d2c1ae869b854e 0x1eb43d8435d87a2 0x1ef610287bc8f53) (w 0x142234dc0bb0d35 0x28423f850108b6 0x39c07280290146 0x1d62014c4f10ff6)) (q (w 0x1c4401485230aea 0x1a6c01a86e10d32 0x5443a583d106ba 0x1dc3ac402983de) (w 0x54401480a18bc2 0x51c15380e08053 0x15c429080e681c3 0x217434d84f11362)))) (q (q (q (w 0x1c07180e10f9e 0xa401581ef02a2 0x1d2c039833510c6 0x277c3d883d106ba) (w 0x191a014c7b107a2 0xa61e880290f52 0x198408387a901c1 0x1d2c1ae80730052)) (q (w 0x1392014c3d10f62 0x2614164407388ca 0x41e258807301c3 0x54622183130891) (w 0xc5422082fb036d 0x544137821b02ea 0x126424b809f01c2 0x18c037861481c3))) (q (q (w 0x19d402f862084df 0xe743dc435d84de 0x15d6167832488b7 0x1d8a2a3c54703bd) (w 0x118c221466180de 0x13e427f873e88c7 0x1a6e41984f28d33 0x3c2b547118502)) (q (w 0x11ca3d4c0110016 0x1032239c485062a 0xf9c20447cf87ce 0x130e27584c29067) (w 0x5da42ec45f0909 0xc8242fc5110b6e 0xbac191486185d6 0x26be18b813090c7))))) (q (q (q (q (w 0x21024d8c36305c1 0x181424849dd8626 0x20de41b86fa8923 0x1af24efc4b109cd) (w 0x275415749e187be 0x278e19e82c893ab 0xf124f2c1c90f51 0x27a618189e7821e)) (q (w 0x7b44f5c41108f9 0x117c471882093db 0x27be212848491c7 0x163a4f8c8551101) (w 0x27c22c7c3d305d6 0x13c09049f188da 0x27d622f84e693e7 0xf0a4fbc2eb0771))) (q (q (w 0xa6c27449f98222 0x27c48c889e93f7 0x227e21d83130932 0x67e26a819f0859) (w 0x15740ed803704bd 0x10d226ac1ab0eba 0x3449f49fd8356 0x23ca4ffc1870436)) (q (w 0x261c16482f5062a 0x195413c812e9403 0x109c4ff84089407 0x233c0e485df0f52) (w 0x233e1f388f30892 0x73c0e6812f0ca9 0x1a1c225847509c6 0x138e02881b6839f)))) (q (q (q (w 0xc1427582c7115d 0x26c27181c50786 0x10fc50083e7013e 0x5c40db49ff80a2) (w 0x1441888304940b 0x4bc4cc4a079402 0x22543d380eb04b6 0x1ea40e381c50c0e)) (q (w 0x12dc34384f5140a 0xd6424b84bb06fe 0x1ee450382f70592 0x19c44ff856b05ba) (w 0x6843428a0107ce 0xb224ccc1f900a2 0x22ba4ffc2f710ce 0xc1416385f309d6))) (q (q (w 0x2664134827513fe 0x14421f8a0107ce 0xb7c004836684d3 0xb741b1856a84eb) (w 0xb2417b8274887f 0x127434f843f0be7 0x28041f3805104d2 0x15262a481dc84d3)) (q (w 0x10b24ccc09b0785 0x223c451817108c6 0x12dc4cc856b05ba 0xc0c1ac84970976) (w 0xb2434f84431402 0x26661f3826902a2 0x137426f83cd1405 0xdfc27a87650bfa)))))) (q (q (q (q (q (w 0x23d424b8687093e 0x11c02782df06ae 0x19e418283d3000e 0x54422582c91332) (w 0x19d41f382690886 0x233a023c6851402 0xd5c47a84970976 0x9a61f382c70d3e)) (q (w 0xb242328391115d 0x280400382df04d2 0xd5e1f3804711e6 0x10fc134891b115d) (w 0x11c47983e705ba 0x9d423288ae84d3 0x9a44c383e70592 0x11c4798a0106ae))) (q (q (w 0x12ec25b888e86af 0x25841638359092e 0x23cc0e48a0105be 0xd5c1f380470892) (w 0xf1c026826886ff 0x11c224835706fe 0x10a44f2404787ce 0x17cc451815111e6)) (q (w 0x28041f3843f0592 0x9a602384b50966 0x102401385df036d 0x11c1f387a90852) (w 0x9c10b856a86af 0x5c42698409122a 0x12cc164815106ae 0xf9c24e8047096a)))) (q (q (q (w 0x844070426984d2 0x261c2f943578932 0xdfe1f38497127e 0x10fc1bf821501c1) (w 0xf9c13484970932 0xf9c08342699402 0xc0c44f8496820f 0x9a40d984430892)) (q (w 0xb221bfc3e7008e 0x6cc0a8837f0966 0x9a4108889d0f52 0x11121bfc3e7008e) (w 0x12cc25a821b0bbe 0x9a4006800707ce 0xdfc070837f008e 0x2804459426987ce))) (q (q (w 0xf9c02382690932 0x12d449a842c808f 0x1ea410884990d3e 0x1440d988f3031a) (w 0xf9c206819d000e 0x6da0d9c0470eb6 0x84c0db4211932a 0xa8c0db42698932)) (q (w 0x15344be81d886ff 0x8ec11b8085041e 0x13342fb854b0ab6 0x6dc128867b0cd6) (w 0x5e43ad840f090e 0x13d424f821f0342 0xdfc33786850d0e 0x5d410882690972))))) (q (q (q (q (w 0xf9c023840d0366 0x83e2f5856a836f 0x134c263409f813e 0x6cc04f84990d3e) (w 0x6dc3d484d90362 0x1d6c1f3840d033a 0x85c0c6409f808e 0x83e206820f0012)) (q (w 0x1a1c25889f10859 0x83c24c849d013e 0x6cc0db87a90362 0x1d6c1f3840d033a) (w 0x117c453409f808e 0x27c2218047020e 0x156c11b419d87ce 0x1dd43ad41b38bc2))) (q (q (w 0x3820dbc3e7008e 0x27c0a882c90966 0x13c0e7421187ce 0x84410a8671041e) (w 0xd641bc80290cf2 0x1a7c4a784970cee 0x5d40db82c90966 0x11c340847509ee)) (q (w 0x112417381510886 0x67434383e7013e 0x11c4c38934808f 0x11e1f3809f0886) (w 0xae016802b0b01 0xb61ef876f0c15 0x13ba04fc2c70685 0xd720cec2c708e2)))) (q (q (q (w 0x1a0a0dbc3350682 0x10ac23941cf808e 0xa8c1538670841f 0x85623284ea8423) (w 0x9a61888315088d 0xb221bcc06f0d69 0xc54423437f8982 0xa2215c4eb09d2)) (q (w 0x13e449040298702 0x12ee27b8842887f 0x1382260c0110bf1 0x13dc41e44dd89ea) (w 0x16061e8896489c3 0x25ea2efc3d50f11 0xf644a445e189ea 0x17ce0af89d08bd7))) (q (q (w 0x14522fcc4fb13d9 0x54c3de451589fe 0x83e0b8820e8edf 0x21ba3b8c4fb0ee1) (w 0x13dc2d3477589ea 0x115e1f884568b4f 0x22323c4c3f312e1 0x5644de47bd87aa)) (q (w 0x183e1f8860e907b 0x166a421c3a312d5 0xf444b4459b89fa 0x1e6627c879887a3) (w 0x23723c1c4ff0f05 0x13e4388486f89f2 0x16861eb85a08e23 0x1e02446c4ff117d))))))) (q (q (q (q (q (q (w 0x131c24c478189ee 0x7c473488f8d3e 0x1d6c1f388a0803f 0x22861ef83fe913f) (w 0xf8a459c2cf0801 0x10b420448bf8b6e 0x1cc42088744919f 0x110c271844091bb)) (q (w 0x110c0a8847489c7 0x1cb4208874091cf 0x24d616f840c9243 0x252638584a10e1d) (w 0x24ba4a7c2eb0871 0x582497c46d0986 0x128439d49658022 0x14cc2b449698e7e))) (q (q (w 0x15a625086c28a67 0x12ea4b5c1110789 0x130c27349718fce 0x25ee0f786148987) (w 0x137627a85ff09b9 0x19fa2ffc2cf0ce9 0x132a023c683008e 0x8e222bc4f508ae)) (q (w 0x1441e34999840a 0x7dc46f43c7809a 0x237e2788155051e 0x9823dac7b5055d) (w 0xefc07583450ac2 0x1843be4261878a 0x76c2a082ae8ac3 0x4400581628a83)))) (q (q (q (w 0x1bd40c186b48efb 0x27462128914937b 0x19124f2c0630df5 0x1afa4f6c0c7016a) (w 0x1624ffc6b10356 0x116098812b008a 0xf561e983d50ce9 0x27b431e80b70d6d)) (q (w 0x60c05a86489403 0x1afc43186b49407 0x76c29585de90c7 0x44005857e8a57) (w 0xb9c21b4a05801e 0x14ae02f852a940f 0x1cba4e3c9c709e5 0xf0a504c6c30306))) (q (q (w 0x13dc3054a0b86be 0x283e063823a941b 0x7740ec80391355 0x28464e782ae9357) (w 0xaca47bc21311ed 0x80c11e4a1383da 0x7ac02f8576942b 0x1afc0c18728942f)) (q (w 0x1ce250cc1dd0f1a 0x13e44bb4a1b87ca 0x13fc27e873c943b 0x288622689fc943f) (w 0x288e324814d0cf9 0x2122512c37b0755 0x15941dc484982ea 0x3f402f81408773))))) (q (q (q (q (w 0x14ae0d5852a8acb 0xaba3c8c28b0f21 0xe40d74a278eaa 0x28ae0d088e69453) (w 0x28a60ec8a2903b9 0x217e25084ad10bd 0x28b626684db08f9 0x267638589491339)) (q (w 0x262a517c5cd0869 0x235c21c4a3185fa 0x235e2ae87ed04be 0x131a26bc42509ad) (w 0xd0431144c786f6 0xbd617a84469467 0x28d623082f7088d 0x28de3dc82fd0e95))) (q (q (w 0x1c2a51cc9910c45 0x53c51c4a3b8f76 0x140251cc14d0c8a 0xa7434b4a3d8186) (w 0x127c4004a3f8536 0x290618a887c9003 0x4c2257c371095d 0x206c266413186fa)) (q (w 0x206e4f584110896 0x157a521c4b109d1 0x7b44374a45840a 0x29264c68708948f) (w 0x1f4c070844b0a05 0x100c17284228a07 0x7b41f24a4b87fe 0x16d41f1817e949b)))) (q (q (q (w 0x5c280850d0a12 0x76411d81a90346 0x80c3ae85530b72 0x1ed42b6820503f6) (w 0xa0427c83e513aa 0x28cc3844a4f8306 0x264a528c1ed03d6 0x143a529c3e711fa)) (q (w 0x60404185b70352 0x266441583e104b6 0x1c2c4ce82051392 0x1ec24cec6950dbe) (w 0x1c1450e833514a6 0x154c2ae8605133a 0x294452783e50ada 0x10bc36f87030d2a))) (q (q (w 0x1adc38782810e1a 0x5cc4474a558d96 0x96c0bc81f9119e 0x103c48a4a5783b2) (w 0x239c225817108fa 0x1c2452b81a10fa6 0x1f9c4ce83e714aa 0x1d742a9855d0c0a)) (q (w 0x293c2b685730e0a 0x1b7c2178a5107ca 0x13e435b86950e06 0x1c34365870f0502) (w 0x273e4e783e4933b 0x1c244e781eb1465 0x6ac38781830f26 0x5dc4fe47938e0e)))))) (q (q (q (q (q (w 0x143428485b508a6 0xa1410282030a02 0x15743f684d504b6 0x273c2b6818102f6) (w 0x28ce0d5828107ca 0x2674383879314a2 0x1adc34a87030dbe 0xb523c9c6cb0e1e)) (q (w 0x100c20d831f863e 0x16d42c383e307fe 0x1404286850f0a12 0x154c2dc823b002e) (w 0x68c10281fb0406 0x27543da856d0352 0x13e450e83e5139e 0x1c0c36f81830502))) (q (q (w 0x2944217870f0d2a 0x12d42148696933b 0x5a407084090372 0x80c385850d07ce) (w 0x5e40c0817b040a 0x96c142825f006e 0x1c0c36f8541139e 0xa0427c86b70d2a)) (q (w 0x6e61f2856d0aba 0x123a281c3e70a05 0x16dc0b483e1094e 0x5ec041850f0a1a) (w 0x8144e489990302 0x68c281870b1056 0x1f340dc81a10352 0x15bc2a9855d0c0a)))) (q (q (q (w 0x1c0c36f83e50ada 0xa0427c86b70d2a 0x29444ce8705085e 0x28ca0dcc70f0d6e) (w 0x6ac52889cf0306 0x1b7c3c981b90e0e 0x1c3c35b86950e06 0x5ec11b41b98d96)) (q (w 0x140e05e8a3c894f 0x6a40c0817b1099 0x6ac34d456f8346 0x143c45f817e8d37) (w 0x1c223c9c203109a 0x27bc384485d90ba 0x76422581e103da 0xf9c38381ab086a))) (q (q (w 0x12bc24948bf87ba 0x14d42f483e1091e 0x1022257c5090a22 0x17a61f384991002) (w 0x6ce0c181b30bf1 0x10da2aac555046d 0x21722fcc03f105e 0x10040f0840f0822)) (q (w 0x200600b801d03ba 0x112c207847d0e11 0xf9c3e984091032 0xf84251848e905f) (w 0x213242ec5b502d2 0x194286499d802e 0x12dc27449cf80d6 0x1e4c400823a943b))))) (q (q (q (q (w 0x68c3ae85530b72 0xabc508856d0352 0x1c0c36f870714a2 0x1e4e0c184fd0d2a) (w 0x20060d58a511421 0x1e4e0c184fd0f26 0x1e4a519ca5113a9 0x60c27e8a33040a)) (q (w 0x28f644087088f27 0x206c51e4a4f83da 0x15143ae87530bb2 0x13a425b8a4f03b2) (w 0x13f410282530e16 0x206e3c982790306 0x112c22f81b30e11 0x29440ec41b389d6))) (q (q (w 0x1ecc0d987070356 0x9e440d82370aae 0x26720d9c1830f26 0x133411d8709083e) (w 0x127c2a987531032 0x15c40d081a90346 0x1ed450884990ada 0x1b7c52883e7055e)) (q (w 0x7e427e86950e06 0x1c1a266c2050e16 0x1c1427e84cd1002 0x1adc0dc870d0366) (w 0x289c2f444cd8d96 0xbba2f4c4fd14a2 0x10e422a83b1063a 0x16d42c5817713fa)))) (q (q (q (w 0x97c426850d0a1e 0x15743f684d50eca 0x81415785410ada 0x1c1c528831d8406) (w 0x6040bd856f0bd2 0x81438584cd02f2 0x1a5438186df03f2 0x1c340d9870509fa)) (q (w 0xec636586b70372 0x143442e882f0e15 0x20c0d081a90346 0x1f9c11c825d04b6) (w 0x15cc2a9855d0c0a 0x1c1c52882af0ada 0x1c1434a87030dbe 0x5ec0c081790366))) (q (q (w 0xaba22ac4fd1466 0x96c2ae856d14a2 0x13f41d884550356 0x1b2c35b81b90e1a) (w 0x12dc48d84ea8763 0x1c2c1d8827909d2 0x6e436586b7040a 0x7642f8854488ab)) (q (w 0x172a266c4fd149e 0x15064fe84d58be2 0x5ec284853502ee 0x12dc22a8707099a) (w 0x13ac274844b093e 0x1c0c10282530e16 0x1c340d984fd0d2a 0x9ec13e82790d6e))))))))) (q (q (q (q (q (q (q (q (w 0x11560dc86cb0762 0x123a266c4b70591 0xf84266870b100e 0x15540bd85090a6a) (w 0x127c27e86950e06 0x155c3f3847e899b 0x2bc43e86448b97 0x8e40c081690a1a)) (q (w 0x6a42e58237094e 0x117c2328709099a 0x294427584e90896 0x1a5438186df0e0e) (w 0x1552266c1b309fa 0x17e4286455594a2 0x1e1444a85c90106 0x172e34a86df0c0e))) (q (q (w 0x13a4225849f0a81 0x13f4243817709d6 0x17a619a87b08a83 0x98417384d5086d) (w 0x13a4275849f0896 0x19da130c7090bd2 0x224c23844d59402 0xc5443e83ab06fa)) (q (w 0x1c2c130847709d6 0x10bc0d984fd0a82 0x172c35b870d0356 0x5ec0b485090a6a) (w 0x13340d585550302 0x9fc13d865f08aa 0x13f41d8827904fa 0x1adc36586950e06)))) (q (q (q (w 0x23ba0d9c70d0372 0x9e452142619482 0x115608387068763 0x6040bd8705063a) (w 0x1c0c36f8a110306 0xc7a18ec6b70d2a 0xffc201841b0b0e 0x2e4382884d0a1e)) (q (w 0x15bc3da823b117e 0xf7418e81a90346 0x1b7c0fc82030fa2 0x1d7435b86950e06) (w 0x1d943f685b90aa6 0x1c1218ec2af0ada 0x96c0c181ab08aa 0x157435b831d13aa))) (q (q (w 0x292218ec2af0ada 0x191418e831f89fe 0x6e436583b10752 0xd4a18ec1b314a2) (w 0x123c24984a9075e 0x12bc2da859907c2 0x6a40d1850d0a1e 0x20ac12d80830356)) (q (w 0x157430287651332 0x60c0c0817b0aa6 0x81415789d50ada 0x13bc25f80a8875f) (w 0x26bc18b8315011e 0x197c43f83a90746 0xeba054c27904fe 0x1a5438186df063e))))) (q (q (q (q (w 0x1adc52884c909b2 0x1b2c18e870b0152 0xa9c0d9c1b30372 0x1341e241b98cee) (w 0xebe1538676863b 0xd9a20dc1ab04b5 0x125c4c282171262 0x11721b3c4b10932)) (q (w 0x1dc158445591da 0x112c1ee89fd0b9e 0x109c0c384850812 0x12160f68602830f) (w 0x764186817d08a9 0x17243d989fd0872 0x1c2c1ef86070c16 0x9e413e827b1486))) (q (q (w 0x136434a87030c06 0x5f636581ab08ee 0x11721b3c3670365 0x10e4288830d0baa) (w 0x17240ff84a993fa 0x1c2c1ef86070d36 0x136434a870306ce 0x79c36581ab08ee)) (q (w 0x1a5a0bec17d03c6 0x7844f7846d030e 0x109412386cb0c06 0x13a20c3c7070366) (w 0x17145254247897e 0x232a25fc51106cf 0x1b2c266c28109f2 0x10442d345418e1e)))) (q (q (q (w 0x1c1419a870903da 0xc7449f45558e1e 0x1d2c2aa83e712ea 0x1b2c1538a370f72) (w 0xc762a0870d0366 0x6cc15383350f71 0x1e6409e83ae8aab 0x155438481ed1012)) (q (w 0x6cc18e87070356 0x1b2c387828109f2 0xa9c3a5431d8a82 0x166619488a68adf) (w 0x1c3418e82811475 0x1bba18ec6cb0e1e 0x15940378623066e 0x1ee22b2c0fd0282))) (q (q (w 0x15042e5c2a712de 0x1e7218ec1b3063a 0x157412f854181d6 0x13f415a45cf8356) (w 0x13f452886190bab 0x273c4c145e98e1a 0xebc29385648be3 0xebe0d986cb0e02)) (q (w 0x22a42b2c46510fd 0x1816486887e8bf3 0xec42e745f98bf2 0x112c503890a8b9f) (w 0x12f627484eb097a 0x197c382889d147d 0x97c46b80ef07be 0x1c2c1f684bd04f2)))))) (q (q (q (q (q (w 0x17e438381ab0b9e 0x1fb41d782a70cee 0x17a418e86cb0aba 0x85443f43af8366) (w 0x294418f82b304f2 0x61c38244bd863a 0xacc0f6870902fa 0xc741f680a90e0e)) (q (w 0xebc2b684bd0d96 0xec415840a98bd2 0xebc2b6831d0152 0x2a62f4831f0bd2) (w 0x5f6054856f0365 0x1dcc2208495045d 0x1ee42728a371282 0x1e3409e825e830f))) (q (q (w 0x19dc0c387070356 0x157415384eb04f2 0x7b4159856d0eba 0x13ac13c85550e12) (w 0xc740d986cb02fa 0x2a209ec0a909e2 0x19b42ea417d8aaa 0x112c38680a909e2)) (q (w 0x5f438481ed027a 0x5f615387b8827b 0x6cc05485cb0279 0x4f6085879c8153) (w 0x2a60548a390371 0x61e0d585430f19 0x76a0dcc9710ae5 0xaec1c7431d80c6)))) (q (q (q (w 0x7cc15a431f856e 0xa46299829083e7 0x1fba1d7c2cf0acd 0x19ba1d8c7650ada) (w 0x2ec31b437986f2 0x50a25ec3811402 0x150e05b853380de 0xbd22aac00f0ef9)) (q (w 0x24f422042f588ca 0x1f2a2eac91b0b9f 0x117c39b45e98306 0xb3c01645f98e7a) (w 0x18c40446198306 0xa3c39f466d83d6 0x15242ba46958cca 0x74c2ef45498306))) (q (q (w 0x183443786010a2e 0x76a34bc0fd0502 0x154094425784ae 0x14ae0f5852a8e03) (w 0x1c0e27e81ed1131 0x121234bc4f90d2d 0x60c459448589fe 0x2c00885968efb)) (q (w 0xd342494011801e 0x4042864793840a 0x6ac45540ff81fe 0x1e660c188a08203) (w 0x1cca3dac97b0d01 0x18b23e5c6d50356 0x187431586330f02 0x1b2403786708fa3))))) (q (q (q (q (w 0x1a1c3c086809003 0x7bc31047818ce2 0xbf449f48078df2 0x206e22f84e29013) (w 0x1c72202c4050729 0x59a415c6db01fa 0x1cea417c0d901ba 0x229a449c73f0eea)) (q (w 0x6ac39c489d85ae 0x224c39e48ab8db6 0x6d60da84489127 0x3e007800b12c9) (w 0x248a16bc2d70f15 0x13a427584c508de 0x131620886f488df 0x18ba3c5c1630891))) (q (q (w 0x8cc25e48b393ca 0x15d61eb8574897b 0x2052430c3d310c1 0x13ec4f5481589fe) (w 0x235e0ba892e917f 0x150a42fc15f10bd 0x53c50b454387ae 0x11561f9845491db)) (q (w 0x1982426c15d1099 0xf5c30c466187b6 0x246e1e989f68c33 0x217a491c4b70d55) (w 0x13f43f7485f87ea 0x226627e8898925f 0x15820cdc4f70335 0xdac00f456187a6)))) (q (q (q (w 0x7260e48554803f 0xdae274895d06fd 0x23722ffc5ff0cf9 0x242a498c7670eea) (w 0xe9444049658eee 0xc7e18f86de92e3 0x22fe45f87571169 0x24824aac00512a9)) (q (w 0x224e44987671262 0x2102490c58705a9 0x25ee1af8931915a 0x1e024ccc35f077d) (w 0x1e061ae867f0f6a 0x239a4cec33d1081 0x22342cb48e782c6 0x7b40ec457f8afe))) (q (q (w 0x2796153868093ab 0x3a24f5c44b09d9 0x85c49549f7814e 0x83613d820c9257) (w 0x281e0ae815f0925 0x206c40c81c511ad 0x1d942b6881e91af 0x20640e2881a903f)) (q (w 0x13c02482e29037 0x26c04e849c85c7 0x285e17983c09423 0x172a513c3590f55) (w 0xf6438345cb873a 0x11343f847078cfe 0x1bc23f8c4f11442 0xf561ea867907b6))))))) (q (q (q (q (q (q (w 0x26143d54a21854e 0x23bc22587969467 0x28ee1ba83688f2f 0x1a1c47786a70855) (w 0x104451987e50fe2 0x1ee41f4832f0cfa 0x1a040f687070fc2 0x248c34346a787b2)) (q (w 0x103c19787ab0fe2 0x103420583dd07da 0x7b4353818b05b6 0x8443dc85cb0d02) (w 0xa9c38380a907b2 0x1a9e15387b9066a 0x1a9c519c9370f55 0x18da353c2a70f72))) (q (q (w 0xa8c3534a3d90fa 0xd7c1cb87c48d4f 0x1eaa520c6a7147f 0x1a9c06e89b39366) (w 0x292e18a822e9493 0x172c489c9131081 0x1a02527ca410d4e 0x7b445f4a51911a)) (q (w 0x1be441b86ff089a 0x20de52883db0dee 0x22fe33e83db0de9 0x20ec1ae814f0fa1) (w 0x1f7c41b899d0f02 0x190a3c0c8bf0b96 0x29243c04837829a 0x1e0652086a7149e)))) (q (q (q (w 0x290634083db0df1 0x1e0615382a30f01 0x190a179c2f31081 0x2202524c63707b6) (w 0x24443534a4f858e 0xfb420647818f02 0x62c46482dd06be 0x11a2206c6a70f02)) (q (w 0xfac420886505ee 0xa8c353840d12f6 0x90c151821c88d3 0x2204216819f02e6) (w 0x232416e840b06aa 0x10344bd84690316 0x172c00486a701ba 0x104445e8758833f))) (q (q (w 0x67c2b7421d89e2 0x67c4d983d4881b 0x1bd20cfc40d01ba 0x7a206c71307a6) (w 0xa9c0cf401f8012 0x1c5c1e986f8833f 0x172e1e9862488d3 0x1e92353c7f31015)) (q (w 0x2a41ec856b144e 0xfa4495819f0546 0x59a389c17d054e 0x67c15188091316) (w 0xf123acc71305fa 0xbf43ac878185c6 0x1c4e0be8713033e 0x24ac0cf87a502c9))))) (q (q (q (q (w 0x1a4a3acc35f093a 0xb82349c56b07b6 0x67c24e87590482 0xf6c37f424186be) (w 0x24c41f447598d0e 0x906389835f0482 0xaba389c3970f55 0x1dc2ec85ed145a)) (q (w 0xf522dcc5bf0b72 0x1c4c2b747f38e26 0x9061208a210482 0x15be3cf83d90ad5) (w 0x1c1638283d90cf9 0x1e7e38483d90d01 0x1dac2f683830a35 0x1a0c3f28803116a))) (q (q (w 0x1eda1c1c7e107b2 0x1f8420887f10f2e 0x1f9443f81ed09e2 0xa8c05483d90422) (w 0x1d2c12087b91276 0x28c4383879f0e0a 0x1ee43a5819f0ade 0x1e9441686aa8423)) (q (w 0x343a587b91276 0x1dae08f83c48a37 0x1e021c1c3830e0d 0x67c108874b05fe) (w 0x5342bf42118f72 0x67c2d780d30c76 0x90c3d6824e8aff 0x5842b582110afe)))) (q (q (q (w 0x1a4c0b5816502de 0x5ae108839d033e 0xd844c582f305c1 0x8440cf816b01b2) (w 0x5be3f9821082d7 0xd543d5416b82d6 0x24b4477424f8f4a 0x11ba2bfc3931082)) (q (w 0x8bc2388175039a 0x15fa117c87506aa 0x8440b5824f08b6 0x292c117446f8482) (w 0x67c23782e106aa 0x844120816b049e 0x5ac108824f08b6 0x5ac1278210845f))) (q (q (w 0xbe617c83be849f 0x1bea22dc3931082 0xf6c37b446f87b6 0x11bc341457f8cfe) (w 0x5ac22d821088df 0x26fc40288b488b7 0x16be1ce87df0942 0x67c22d82e1068a)) (q (w 0x8bc3ac8a410422 0x22fc2bf824108de 0xfac4824211849e 0x5ac10883030482) (w 0x171c23d416b82de 0x26fa0b7c4f10866 0x846278844d0fea 0x5d40e6882509d1)))))) (q (q (q (q (q (w 0x262423841cd91de 0x8be49d88ef039a 0x14e2120c11512b1 0xc4c485424f8232) (w 0xf5c37e42e1858e 0xa9c0b543038e1a 0x5f60be833502d7 0x116e36483d30d99)) (q (w 0x11ee38e83d30dfd 0x5ac19d884102f9 0x1b241ed867082d7 0xbe617c887482fb) (w 0x18522e3c5cb0c41 0x1ee21edc62107b6 0x172e19a833b1082 0xf6a31dc39d1225))) (q (q (w 0x278c250845902ae 0xe7c1cb87df1492 0x5f423787b9073a 0x18ec3ac417d8546) (w 0x5f63dc817d08b3 0x5f2349c3111081 0x5f61ea87b9147e 0x7bc3da83d90c45)) (q (w 0xf64338470d8f3e 0x10fe054843f0eb3 0x5f2365c7590d95 0x55c51e47598e26) (w 0x59c22585d68f03 0x236c23f898b078a 0x15cc38387e7146e 0x18543c0843f0a2a)))) (q (q (q (w 0x7b436580a907b2 0x1d2c3cf87b70546 0x172c0cf84f10eb2 0x10fe0be832f066e) (w 0x15ce22582791171 0x229c2b783291315 0x67c1f688d50a36 0x5f4197816b0b96)) (q (w 0x5ae21f87590e96 0x2504274857309c9 0xf6430a878102d6 0xa8c3d581ed0152) (w 0x10fc3ac874b0f3e 0xcbc19b85cb09e2 0x1c3425d416b82fa 0xf7421987ed0bb2))) (q (q (w 0x20e4173844d1256 0xefc38389230ade 0xd643b987a50786 0x1d643a5879f0f56) (w 0x5f419b832f02d6 0x5ae153819f0b96 0x22b42f683450921 0x5f62788841099e)) (q (w 0x22fa0cfc8c710e9 0xe742d78391114e 0x11bc52083450f72 0xd5444083ed0afe) (w 0x1ee422c87b9033e 0x152c1ae8996887f 0x111c26781a10bee 0xc542508a4107b6))))) (q (q (q (q (w 0x1ddc3ef888113c6 0x13c41ce83971082 0xf6e21f846f0f72 0x10fe10286a707c9) (w 0xf6e3dc83db08b1 0x1ada21fc1f7087d 0x11660b5866f07b2 0x24ca237c3d90d05)) (q (w 0xf7c0b74491946e 0x1c4c1ed416f889a 0x2524250846e8a37 0x16641df446f8f6e) (w 0x15ce1ed833507da 0xb6c194876b0add 0x1eac2b9835b114e 0xf6c28d833507da))) (q (q (w 0x5bc46c82108653 0x1e7c1c184110e16 0x11bc3db83db066a 0x5be28d87070fc2) (w 0x1b2c1ec88130d05 0x5bc38283290366 0x1f843db845902d6 0x146c248416f8a36)) (q (w 0xf6c4b7816f07b6 0x146c19a822e82df 0xf6c4b7816f07b6 0x5bc420874a82df) (w 0x5be0b783d5065e 0x8461ea87130e95 0xd7c1df82f3033d 0x8a4022422f82de)))) (q (q (q (w 0x9c4090821b02ea 0x5bc0b5849b0136 0xdf41bd879d0f4a 0xcdc19787ab06b2) (w 0x11611787b902de 0x1eaa090c4bd09a9 0x8a619a832f1246 0x8be022897b02dd)) (q (w 0x1ee4179ca270ee5 0x8440b78045045e 0xa3c15286da808b 0x251a0b7c0450fb6) (w 0x1c52108c39712f6 0x8da117c6f707a6 0xd6443a432983fa 0xf5c37f4383858e))) (q (q (w 0x54c0ab861287ab 0x1b0441a872a87b3 0x18b40ab864c87b7 0x5b60b688e688b3) (w 0x112237c2a50365 0x5ac0d98491854a 0x46c4d344d58052 0x1140b5835910ce)) (q (w 0x1bec1e987188a37 0x5b60b3816c87a7 0x1c3a2b7c1191205 0xf5c32e43d587aa) (w 0x264c4de45738cbe 0x1c2c1eb86fa8aff 0x39c051802a8b33 0xf5c35a402b81ca)))))))) (q (q (q (q (q (q (q (w 0x1912051c16b0d6e 0x228a2d7c64307ae 0x1dbc36445cb884a 0x5ac0d983d70176) (w 0x65c10745d78146 0x83e4e884250812 0x26d22fbc9110f61 0x171a0dcc1f70372)) (q (w 0x11a43d881b9133a 0x2142117c22f0bee 0x1ec411785f7873e 0x55c2ee422f88f6) (w 0xc542e384eb09ca 0x1ec41cb884113c6 0x1d4c47445dd909e 0x13c42b685710aa6))) (q (q (w 0x17dc2ee822e8c8b 0x8be3d8839d0f62 0x6e439b821d0e51 0x13c40fb88e111ba) (w 0x1c4c11745dd82ae 0x45c2cb422f89aa 0x28425d41138226 0xd7c0cf40a183ee)) (q (w 0x42c0964117845e 0x11643dd82790d2a 0xe5c42089e3062e 0x244439e873b073e) (w 0x13561178117008a 0x13542fbc9110e7d 0x1cd40dc864e89ab 0xa044e0465f8c5e)))) (q (q (q (w 0x1f343f384df0976 0x128426785ef0bea 0x19422f7c44d09e2 0x17bc31885f58372) (w 0x1a9e1cf865e8d2b 0x1afc315843f0da5 0xc1a21fc5ef02d6 0x1e7411743078622)) (q (w 0x14560aa85148bdf 0x1cdc31886d90cce 0x17bc08d810b087e 0xd141aa89e30d4e) (w 0x45c1178045033e 0x19142ee443f89aa 0xe5c4f18633136a 0x1b143a2839f0ca6))) (q (q (w 0xfb43a186db02d6 0x45e26a8117087e 0x11408b811b0bdd 0xd7c31d4117845e) (w 0x1c4c1178117033e 0x204c3644117873a 0x22041ba819e887f 0x145442c44d5845e)) (q (w 0x204c2cc838313c6 0x45c42b80a3045e 0x6cc2b983d70d92 0x5ac2f7811b0216) (w 0x216c181822f008a 0x22ea28ac11709aa 0x6ac12f855d02aa 0x13ac364827903de))))) (q (q (q (q (w 0x15cc42c831507ae 0x42c4f182c90366 0x1e741ba80eb0236 0x216c28a83d5033e) (w 0x5ac278885709aa 0x135608b822f008a 0x173421c83dd0a35 0xa1c0d5825f0ac6)) (q (w 0x46c08586d50cca 0xefc1e182e701d6 0x1f64120873306b2 0x8bc19782c90632) (w 0x97e26a8335008a 0x204c28ac2a50da9 0x1143ec825f0e76 0x1cf408b87090632))) (q (q (w 0x135419a816b0d82 0x81408d86d484bf 0x127c1bb83850786 0x97c11486ab0e76) (w 0x1c2439e86c10592 0x45c117804502d6 0x97e26a8335065e 0x197c34a88130da5)) (q (w 0x6cc12f84d5066e 0x2821bbc16b022e 0x286308863502aa 0xf6430e81ab1019) (w 0x3ac08580a10372 0x11419b83590786 0x256a050c32f0592 0x276c2d8840f02f2)))) (q (q (q (w 0x17740ab82410b4e 0x1b4c32587ab03ee 0x97c19b80a10c56 0x8bc02284d5049e) (w 0x2860b581170366 0x1afc30d81b90c79 0x135419b816b0142 0x28626a87ad04be)) (q (w 0xddc32f86950d7d 0x97c26a833702d6 0x1354197887d0142 0x1cdc2fa825e8143) (w 0x135419b80a10c62 0x28626a832f10fa 0x276c16d88c111c1 0x13c40fb85dd02ae))) (q (q (w 0x1abc19b863304be 0x8bc12787ab0482 0x45c0d9804509aa 0x194c0b580a10d8a) (w 0x1354197887d0142 0x1eaa050c045054a 0xcd405086ab06f6 0x2202050c4d5065e)) (q (w 0x278a120c22f0706 0x216c0dc88590706 0x45c42b822f0482 0x197408585ee8373) (w 0xf540dc85990bae 0xf5c11780450b5e 0x45e0b581170366 0xa9408b896f0141)))))) (q (q (q (q (q (w 0xc544544117808a 0xef443f88430373 0x45c050819f0f3a 0xcd446a419f845e) (w 0x45c0cf80a1065e 0x1032050c0a10752 0x166208bc157043a 0x10fa0cfc5730bae)) (q (w 0x6cc181859907ae 0x8760b580a307aa 0xc542e388f3022d 0xe5c420877713c6) (w 0x11a408bc7b10142 0x8be42787b11222 0x1eec4f181570b8d 0x11ec14087b1072e))) (q (q (w 0x214411783d3109e 0x8be3d8839d08b6 0x282120c2f71081 0x214c2bf425f92f6) (w 0x1efc1eb80a102d6 0x1121bbc0a30176 0xddc2b94385827a 0x6cc1eb86c9070a)) (q (w 0x16bc0b5822f04be 0x1eea12fc22f04be 0x1b6432c86d702de 0x1fe43a1416f901a) (w 0x5bc36286690db6 0xc5422383d90342 0xe5c420877713c6 0x1143ce80eb0216)))) (q (q (q (w 0x97c10e822f0142 0x5f4050416f82d6 0x18f410286510942 0x194c31f864f02d6) (w 0x8bc12f816f0b5e 0x1fec0d3802a82df 0xc2440680a510b2 0x21fc07580e513c6)) (q (w 0x15c4290879d0746 0x28c05d815310ee 0xf5c34886dd0de6 0x16bc1ce83850ae6) (w 0xf540d983d70d92 0x5bc117816b073a 0x1c4c015c045054a 0x6cc1798028814b))) (q (q (w 0xac050816b014a 0xa405281b282df 0xb6c40840a582d6 0x262c0b6807502fb) (w 0xbf446d83eb049e 0x284022816f014a 0x12440158335065e 0xac1cf87b08057)) (q (w 0x2961cf802a80eb 0xc5447984c511bd 0xe943bb88590606 0x15cc4c883a910fa) (w 0xf5c1ea80a10216 0x216c022816b0366 0x1d4052802b12e2 0x5bc432887c82df))))) (q (q (q (q (w 0x5be03a80a10056 0x2840b7890d10f9 0x124403a80a50056 0x1102015c02b0f5a) (w 0xaf42984075862a 0x5be31d802a814b 0x11a41ce8117109d 0x5bc42887b11222)) (q (w 0x45e3d8839f0f62 0x22020d3c0a112f6 0x28410ec821096e 0x227c4de422f8056) (w 0x54c47089a3081e 0x15cc0f683d70176 0x16bc1c2885b0366 0x8bc15281a70146))) (q (q (w 0x284022816b09e2 0x125444240a3822e 0xd0c3e2877700e6 0x8bc0518991013e) (w 0x28e01580a1022e 0xa940b7819f0b5d 0x28c08b8385008a 0xe7c302826082df)) (q (w 0xac08b80a302de 0x11bc389802b8142 0x28cc014804502d6 0x1d94014c0a10056) (w 0x13ec27a873e8057 0x28601488ca808b 0x28e0a781490c25 0x18d208bc02910dd)))) (q (q (q (w 0xa1c1dc416b829a 0x13320b7c02901e6 0x60c2a3419f8052 0x7b44bb41a78052) (w 0x5aa0d9c4f90052 0xbac43c416b8292 0x19d40a78620845f 0x97e27e86fc849f)) (q (w 0xaba179c4fd0e35 0xa4301430383da 0x13e427e874486ef 0xee61ee822e870b) (w 0x5ac31b81530ca9 0x186a1dec39f02d7 0x20d21e9c6290306 0x2d429943d583f2))) (q (q (w 0xa436086810c9a 0xf660a7867c87af 0x10360c18a030cf9 0x10fe39581830d81) (w 0x14ca22dc0290c11 0x15da234c0290f86 0x11be014806103ee 0x185223dc0291131)) (q (w 0xeda248c65502aa 0x117c27543b78052 0x28e0518490892b 0x50a09fc029027d) (w 0xa41c441438052 0x50601481408713 0xed20a2c0290289 0xa41c643b58052))))))) (q (q (q (q (q (q (w 0xe3e014838e871b 0xeea1c5c0290715 0xa419143bb8052 0xc9601483248647) (w 0xc9a190c0290641 0xa43b143278052 0x131601485768923 0x1dd2266c0290e99)) (q (w 0xa43c244d58052 0x146e014857889e3 0x13ca290c0290ed9 0xa430344f38052) (w 0x151e014860c8a63 0x22522aec0290c15 0xa444545638052 0x15de01487108ae7))) (q (q (w 0x249a016c0290059 0xa43b845798052 0x166601488628aff 0x157a26ec02909b9) (w 0xa4506455f8052 0x16be014869a8b4f 0x291a0cdc0290335 0xa44e345b18052)) (q (w 0x175e01485e88b8f 0x18022a4c0290a91 0xa447645dd8052 0x17be01486968bd3) (w 0x12122fac0290e05 0xa452244858052 0x180e01488928c03 0x1d9a302c0290fed)))) (q (q (q (w 0xa418f46078052 0xec601483b0863f 0x1d82304c0290f91 0xa4299460b8052) (w 0xa6014881e8a67 0xe32304c0b70c11 0x484337460d8b46 0xf340b741219402)) (q (w 0xf363e3838e82df 0x184e19d84830b55 0x246231ac0610285 0x1d2448e46458666) (w 0xd0439d465d8bbe 0x3bc0a0465f83da 0xdbc045857a8d2b 0x15ee1b0888286df))) (q (q (w 0x4fa34bc0770569 0x20605680e50102 0x14340b4827b055d 0x5ec0c081a30352) (w 0x1dc2a581dd03b6 0x1a6e29784f2815b 0x5e41fd840b0e59 0x22cc0ee8481064a)) (q (w 0xfee37d862f03de 0x102e279807707c9 0x1a9e157802b0ad9 0xfea355c7cd0a61) (w 0x2054192840f0596 0x15742ec87b30f46 0x1cec37d88b30056 0x1d0419d832f09fa))))) (q (q (q (q (w 0x264431783a910fa 0x197e32f862e87f7 0x1ade1fd864f02ae 0x15b41f282a50dad) (w 0x193c0a686830056 0x27aa341c4f907f6 0x1764157847f04f2 0xdec27f802b0ada)) (q (w 0x1d0c1a0873b13c6 0x193c0ab862f0d06 0x158a1fdc6b707f6 0x13f4014462f8356) (w 0x14a42898a0e8053 0x193e0f787468a53 0xeea08dc11b0789 0x163419145a98b52))) (q (q (w 0xede1a683b68b1b 0x1a12341c34d0775 0xf7c39b46b7931a 0x1a644c683848d97) (w 0x1a6627e86d8870b 0x1cea36bc4fd0e81 0x13f439b46fb89fe 0xcd44b78a1e8e07)) (q (w 0x106e413841a8e0b 0x1b52383c7c70715 0x13fc38b470b89fe 0x1c3e27f86808e1b) (w 0x1c22388c4ff0c99 0x21fc381471989fe 0x1c1443f825e8e07 0x1b5e4c686d684bf)))) (q (q (q (w 0x228c27e887f0e5d 0x1c1422584830b42 0x254c381825f0faa 0xbcc477833b070a) (w 0xe8c4a983ed10ea 0xcec3828385072e 0x120e44083750dae 0x98c219841b0d31)) (q (w 0x126c0fc898507ba 0x112c179827905d6 0x22c4381887509d2 0x22044a9837b06ea) (w 0xcec12f8483131a 0x1caa12fc705070a 0xa9c360426389fe 0x2ec38784ff05e7))) (q (q (w 0x1c641d48711016e 0x106e12f8a1f073a 0xa8c387814d07ad 0x14bc1d48711054a) (w 0xe7438c838b0b4a 0x1c2c27f825f143e 0x1c641a6841b0356 0xf5e12f8a1f073a)) (q (w 0x18b2241c14d0a85 0x13fc4f1883b063a 0xe2c2d2854b07ae 0xe7438c834d0836) (w 0xc7612f8a1f0746 0xb2418e81b90df5 0xe1412f8a1f0746 0x3ac13c81868373)))))) (q (q (q (q (q (w 0x46c1e28a430e16 0x278c41d839d1216 0x97c50f83a3070a 0x6e438680630622) (w 0xe8c16489e30c5a 0x46e27f825f143e 0x3ac1c587c7027d 0xc4c49683c5068a)) (q (w 0x98e2038262830f 0xb7c2f2848d07be 0xda41c580090b3a 0xfb437d8705068a) (w 0x134c24f842f1152 0x2dc0a6818709ca 0x46c38783a90e22 0x6e4386839d0e32))) (q (q (w 0x287c1c283a30592 0xb3c13142df84be 0xf0c07586090596 0x13941f684d305be) (w 0x2dc0a681871152 0xe7438c811b0e1e 0xe8c16483a90e22 0x6e4386842f143e)) (q (w 0x1be208dc38504be 0x1ef20c3c70509fe 0xab20dcc14d00de 0xbca131c5a500ee) (w 0x116413185810176 0x6e438789e31076 0x1bec48682790e1a 0x1ccc23288a909d6)))) (q (q (q (w 0x1c441ce871909fe 0x287c1d182c90752 0x97c0c3811b070a 0x61e23689288237) (w 0x5020dcc02b1211 0x175c358425f80be 0x1242131ca190da2 0x46c05042ad8236)) (q (w 0xc4e08d802a85bf 0xc7622083110b55 0xe1605a814d1345 0xf5e240802b0bb1) (w 0x158a203c0b70715 0x46c298441b8236 0x124c248c5e508db 0x167608d85468a87))) (q (q (w 0x8142d0c11b09e1 0x16ae0a6886a8b4b 0x137a304c5a3071d 0x46c2bc46998d56) (w 0x1b5e2d1859c8d57 0x16440a28387064d 0x1c0e0f681b88df7 0xe3a382c9c50a61)) (q (w 0x1c2e1dd81450636 0x1572386c11b06ed 0xa9433b470f8f46 0x1572388ca390152) (w 0x3443d045e38bc6 0x145c2ce402f805e 0x157209fc13f01a3 0x13dc34c47198b9a))))) (q (q (q (q (w 0x7b41c244f7889a 0x175e08d85d6870b 0x7b408d87110371 0x1c0e08d87028d33) (w 0x142a396c0850a15 0x127c45a47358442 0x10860ca84208e87 0x1c441a083b10c45)) (q (w 0x188e08d86990e12 0x5022f1c2eb0bc5 0xbdc4b546998d36 0x1d260fc82368e8f) (w 0x13ca3a5c2a50241 0x7ac34b474d8236 0x1d8617583ba8eb3 0x1af2138c2710935))) (q (q (w 0x1d8e36184fb102e 0x1d96167860d0a8d 0x1ff222dc11b08b5 0x64c00a81c1044a) (w 0x39c15a808101ca 0x27cc1e140158286 0x9240084081877e 0x5415840e5848a)) (q (w 0x39e38c8438802b 0x6e20a1c47b0d09 0x3f436a41938236 0x225c27942258e2e) (w 0x1c6608d80e68493 0x46c2d747678356 0x158e10285628b5f 0x171a3b5c11b0c0d)))) (q (q (q (w 0x7ac32f476d8236 0x1d0232fc3fb08f6 0x6e232fc65f131a 0x1cec0f6811b07f6) (w 0x71422143fb8cbe 0x9ec0b4465f89d6 0x177e34d85de8e77 0x140c12e827b0a11)) (q (w 0x146442684f10276 0x208234dc11b09e6 0x24123a0c9511282 0x163423f476f85fa) (w 0x1dc61d289468b1b 0x1a02193c06f064d 0x46c3b247758902 0x198608d86608ecb))) (q (q (w 0x21fa25dc1ed0975 0x7b439f4781867a 0x1e5e24286808f0b 0x135e26b837b1101) (w 0x58a3cfc0bb0719 0x1c17141638136 0xb8e1a28388800f 0x19d2353c11b0d4d)) (q (w 0x18ec4b247a1906e 0x10141f447b186f6 0x118a202c9a906be 0xb1c49144638362) (w 0x1ee627c891c8f6f 0xbe23ddc4ff1425 0x13f40f942f98f4a 0x11be27f846e83e7)))))))))) (q (q (q (q (q (w 0x108227cc4f90cb9 0x13fc1c2442187e2 0x13f61d48770870b 0xdba27fc46b09d5) (w 0x114301436f8576 0xace08d82b2808b 0x11ba301c4fb0c09 0xe74108446f829e)) (q (w 0x181619a86128423 0x502022c4c90089 0x184e02f81eb0e9e 0xb5a32ec1e30841) (w 0xf123a7c9b90042 0x18ca3b8c8ef13ba 0x254c43a47a58682 0x1ef6440833b06ea))) (q (q (w 0x1a0433e85ff0fb9 0x18b23dfc6770d0a 0x118418e47c380c6 0x1d8607e8760863b) (w 0x8661b182190939 0x1a123e3c0b50cc1 0x15823afc67d0ebe 0x1bc37c45618236)) (q (w 0xa3c36d47c98d02 0x27ea147c7db0cb2 0x15409644b98972 0x11040e4844880ab) (w 0x196617f89e68393 0x19f23eac11b0ac5 0xe2a3ecc6bd018e 0x12d41ab47db868a)))) (q (q (q (w 0x13fc16441c98392 0x12d614c816a86af 0x16023efc1110f39 0x1de42ba47e18dae) (w 0x152431047798822 0x15223f2c61b0c52 0xeda0f7c06303de 0x46c2ae43b78236)) (q (w 0xc8a3f8c5bd0fdb 0x2dc09f47f385d6 0x1bee28b86fa8feb 0x15e23fbc1ab0bb9) (w 0x53c30d47f987c2 0x1ff60a786248ff7 0x20ec316814f0d2d 0x46c15848058236))) (q (q (w 0x1a040a486648563 0x167437d85a89013 0x16a603782eb08da 0x18c237dc1ed08fd) (w 0x204e328880d9322 0x26c240ac15302aa 0x1a40d348178012 0x30450a481f8352)) (q (w 0x119e233865e9043 0x18540a6887d0c21 0x209e18a89ee8cbf 0xc7241ac3e71421) (w 0xf7c368431d91fa 0x278435f48378da6 0x210e0d5877e9073 0x1c3a2e2c5c50845))))) (q (q (q (w 0x14fc0d7470f8236 0x3ac0688140909f 0x214e068814490a3 0x27644f7819713a1) (w 0x215e2088798832f 0x2166316814f0d01 0x18423fdc7fb0cdd 0x5340a7885b92e2)) (q (w 0x21ae07e83ba90c7 0x19e2437ca3b0785 0x17c34047fd8ffa 0x20ec0dc48858c5a) (w 0x19440a686849117 0x8942d5864c9127 0x168c1c548958d02 0xd3405b8706912f))) (w 0x1c5c340864d112a 0xe0f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(3,1035945575932190859),(5,98967590600839),(7,98967590600871),(8,1080962878159519856),(9,657604719695413264),(10,3568508561318233504757196377244577747408437258),(15,1089990971020664967),(16,127008760782983),(17,71032730763035317487394954),(20,16979533856),(21,3383424),(22,4722884455657577693222),(23,824251650810216583),(25,91818885718150),(34,1135040163112337529),(35,1040418382992457758),(37,770202407363797126),(42,923341288241315985),(57,139104597401805),(58,129207784546506),(59,3547457),(64,8080619762471717273746),(71,103364630306956),(79,131955691208848),(80,8590426144),(81,86871888756769),(82,32040297801453765893636102),(84,14362820694),(86,71947061667895796344796043814839140366),(104,287),(112,1099011915513610422),(114,8855270421928506237040),(115,576519582752784426),(127,122407096840672632358789126),(128,11585037213481465954335),(131,1139547611231772903),(137,8855279415932480438384),(139,68723436552224),(141,129),(144,963870386419859479),(152,117110606110860),(158,14698143901),(159,17594266632214),(160,1288047087694594062),(161,1116979572227964958),(162,1288046537603203086),(168,129207784546474),(176,91819019944070),(177,806238351946498182),(178,98416089710726),(179,124804368777350),(180,14905419600110310195234),(181,86871888822305),(182,9298240006262598221958),(183,4612095886679368613917),(187,194621209362531),(190,8671010166567827783815),(191,13208413748962376736809),(195,139104395567261),(198,1040455772025569414),(200,7302553858654636807934968194465862),(201,393248),(203,9187564045975429071030),(205,68727060914224),(206,76473561182725833286451372),(207,8389091360),(211,576517380843585550),(215,10994736881380184383498),(217,8389533755),(218,1058470170803527819),(219,16174530575),(220,8590327840),(223,7383693401798483610300883088785451),(228,9187573052624592257192),(230,139104865894573),(231,1058472916629209118),(247,4169428079254035685393),(249,1441218403963764753),(261,11289668611578937106450),(262,92487031332919954129707026),(263,76171514199766513923932342),(264,139103993290967),(266,139103993176252),(268,1094498968694907027),(269,837769598330101906),(270,139104530342123),(274,8855419042361449373723),(276,139104530284751),(277,73450582456316567458594962),(278,1135043461982617785),(279,109412398870107956041179215),(288,129207314866379),(291,139104932561077),(292,576490992228941846),(295,927828394321231905),(299,11142108172536653242382),(303,1288047087694594065),(304,139104865894553),(305,747786514375157185347024453646),(307,1139539913039519931),(308,15772262570),(309,6973675491067398676618),(311,86871082917903),(312,1099011913835569307),(314,8043744303020015993031),(322,11585118260682304167978),(327,138550948626493),(328,2515266397298923014271456770277404),(342,17594266599438),(344,21475328032),(345,175925887369248),(354,14794739153262386675778),(360,2028466291749552967052931537059858),(362,12027664488512367419398),(363,1040449725651345550),(364,968389382498336903),(367,491552),(368,1090001416650145997),(369,188030649032774),(372,2028466290842674116885172300431366),(375,12175256455500821782538),(376,262466865186225991416331452422),(377,131952066560054),(378,1139539912234213546),(380,128657559011467),(385,175930451304508),(387,128656686538890),(393,413),(398,1085496717980844237),(399,188030850195478),(400,183623744045126),(401,183623744045070),(402,183623744012302),(403,1504245711217672223),(404,1396179110094872614),(405,120410080534685),(425,12470404365078758055954),(427,139104395886780),(430,113260302041103),(435,1010267275345448851108805279782),(437,9335169527061702738101),(439,2028471242300489109506482273075206),(443,70372771102752),(444,927841589400092687),(447,139104664256693),(449,1094503367010066638),(450,508936997013020697),(452,188022327492678),(453,188022327492630),(454,188022327394326),(455,1540278906820018198),(467,16711778457),(471,13208332681419566997559),(472,8590196753),(474,1558296054712647754),(475,517964540790104090),(476,109416162059945487457017935),(477,1558295504352788506),(478,118208104464417),(483,1094495120404078731),(486,1292580927314640918),(488,1540294300586926150),(489,1035927979517337616),(490,170436315635767),(491,70376328331312),(492,1035914782559182865),(493,11438062316066542846002),(496,194620672491619),(497,194621209395299),(498,175930249535536),(500,15705358563),(501,16242229475),(502,16242262243),(509,1982578),(510,3514715),(514,73450877604221746274427030),(515,1540278906819698713),(517,70377133269040),(518,8486213926214093299735),(525,32438948806682),(528,277330306866150144393750085666),(529,13282196226605859799080),(533,2072764),(543,1080990366620844071),(546,129207784603818),(554,307042983687456028022492430370),(555,62476251402708055010567875212901515298),(556,1080947483117223969),(557,420),(558,13429788193594314162220),(561,1085496717980688557),(563,139103993348269),(564,2914833282518483197974),(566,416),(567,508950190682718225),(569,9298244509318241452204),(573,8120565792),(577,1288077327485624345),(578,7583793184),(584,371),(586,139104396075196),(595,170427993702441),(596,4036603679599397980529884507149926254457978914),(599,4125806661722910743014263376384913609589063714),(602,9334903784441547784225),(604,139104529850525),(605,202318529044587),(606,711652309847171095),(607,487304290122605574901487157182466651111458),(608,98968060395688),(609,9335169527061367193780),(610,4722582673246025596942),(611,138555110105268),(614,68722698223645),(618,8389599347),(619,136905372786872),(622,563016481593065532),(624,14020088508102268911676),(625,1062978719843827884),(632,70372435574806),(633,3539072),(635,563013732679901244),(636,4612095878431219376142),(638,139104463184025),(639,139104395829436),(640,14351864145614343323654),(641,117570471175457090184601610),(642,14499438098204019736582),(643,14647012050793696149510),(644,14315123789751604543522),(645,2312442300355490579888528234397714),(646,14942159955973048975366),(647,15089733908562725388294),(648,15089887040847405711394),(649,3449143),(650,131952066560058),(651,3514655),(652,3547451),(653,576508584750628889),(656,8590925940),(657,3514649),(659,3383583),(660,1292580925502439455),(661,3948013091777675517969),(662,100065826422838),(663,3547423),(664,3408000),(665,1288072926284996630),(666,3187043),(667,3186987),(668,120410416038027),(669,14647165200672710262850),(672,1794075),(673,63228495937586),(675,3506304),(676,3800421135786149543950),(677,3547439),(678,3186995),(681,3383607),(682,98967590625448),(685,3547447),(686,3473536),(687,576493741612089370),(688,3357663238223441420305),(689,4722884429266077171738),(690,139104932962539),(691,1612345298024710199),(692,9150404784419448447030),(693,711649014735487006),(695,129207314407563),(697,576478346570055702),(698,1504258906229694478),(699,68723436568618),(700,576524531696156754),(701,8523382168583599734931),(702,3318099),(703,66528239034471),(704,1540294300586926102),(705,15052993570294320398402),(710,38689795678260987381022734),(711,576519582283063310),(712,3514703),(715,1080944184179867760),(716,100953939941889617061920782),(717,188583223697440),(718,428),(719,3449175),(720,3691397142),(721,3514711),(722,63225878470678),(723,28455182449),(724,3948013107173992423450),(725,1288077324264357913),(727,58827899101234),(728,68727060520992),(729,10551929453568162258970),(732,108505815239912319534039088),(733,3449191),(734,3481959),(737,129207314800794),(738,15053083657681976754216),(739,70371965747238),(740,3416427),(741,9187564043226314358990),(742,3481963),(743,1062978719844040911),(746,1139539913509339343),(747,56628540211214),(750,576493741612023834),(751,4722776342873476685838),(752,1441220608355901472),(753,4722852930459380867114),(754,3416435),(755,3449203),(756,70370824732689),(757,10551929453568162258958),(759,562999985160060959),(760,247607957051781775102520213519),(761,29922832695026112912244742),(762,8121098272),(763,138552894521456),(764,9335169524304802873450),(765,1441222253462421533),(767,8486430102296889712670),(768,4722884429816101527578),(769,8121098343),(770,1085496718450770138),(771,8590925928),(772,1932092074401251350),(773,4722776342873476685846),(774,235851083202582),(775,2454431560583041301546289728946210),(777,4722636716441554075665),(780,38689869460746877604061239),(785,1753174),(791,576519580135342106),(794,10551893412126692392977),(797,16980525271),(802,136903627759761),(807,1360149212691685393),(812,120410416062603),(814,33853797224871843798065186),(815,918821195066122256),(816,43432857034774),(822,4722722300228375150609),(833,12765664862997775466522),(837,6715331001493094449206),(841,1761483),(842,10551803340134145040398),(843,238052857741344),(844,576478346570055694),(845,136123914096138964260731154650329780404230),(847,133605831123122),(849,1657395039200706577),(851,491568),(853,63779392733266),(855,1134987379708313724),(859,132501755330590),(869,9150638968851158327395),(875,343),(893,202318730371180),(896,923324245609709713),(897,925728),(898,576524531696025650),(899,594277112177051976973281001559),(901,57496048109911269118111202800784588822),(902,4026925088),(903,335),(904,14362001441),(905,1761487),(908,58830449360938),(918,2312442300355490579888528234397719),(922,2312442301262406305528384630046738),(925,122105197404644304371384354),(928,1139543212648259791),(929,1693488158186807399),(931,1058466322714157213),(932,170436315242534),(933,963873136809541655),(934,432),(935,8523413693781327339702),(936,86441553801713007995387935),(937,3449209),(938,3088705),(939,3088753),(940,238052857610257),(941,1094503917638443206),(942,3383599),(943,931005871429635986757021212702),(944,104576031409769848825667615),(945,13873068562593222631478),(946,56630687948822),(947,58830449360955),(948,1360145915297710094),(949,991336),(950,3221569574),(951,1058470171944542347),(952,9335169527060226564250),(953,129207314825423),(954,111230030553340381506175006),(955,1736907),(956,316949224232528772160746291214),(957,14228775057),(958,13208337187767973437495),(959,1360143716006101034),(960,2039953),(961,21475762208),(962,138554572242993),(963,1080949679992578107),(964,2535600817311215543840439949131810),(965,8670987639219748421766),(966,1360145915297792014),(967,1094477525801844870),(968,15089999657227509891106),(969,111829881506892948957519927),(970,1657391190910009385),(971,1080950776014307358),(972,13208386729564038815799),(973,1728715),(974,1794202),(975,1540278906014588953),(976,927828394858102817),(977,3481935),(978,138554639351824),(979,3416379),(980,810742502202261534),(981,1736911),(982,1695897),(983,14430077081),(984,139104664568027),(985,3481903),(986,1080950781651591198),(987,1139544312495554773),(988,175930249535520),(989,175929444237344),(990,139104395944142),(991,7261716728910819203424703360581662),(992,94909679945351480543248443),(993,1080943082922958863),(994,14698578130),(995,355814609279770649),(996,1080977170870697999),(997,1080992565912535083),(998,3416445),(999,1094503917571063974),(1000,623994323982922511494460604430),(1001,1094504467595583658),(1002,517946396431958042),(1003,138552357650544),(1004,8486322015906839584791),(1005,188030649032726),(1006,13208413754460270542886),(1007,14698373277),(1008,63228026216470),(1009,8633787858466026315806),(1010,569514684466248488864689815566),(1011,3481969),(1012,1117024664486174791),(1013,139103993151661),(1014,424),(1015,175930450640913),(1016,359),(1017,1504261105521385486),(1018,391830761847865369),(1019,576519580202524698),(1020,106994657924858337414660178),(1021,819742003264143393),(1022,981871589849776161),(1023,264949393987766173110248816646),(1024,927843788423381007),(1025,9298275992726473170974),(1026,1950190589711351839),(1027,1080977169930895409),(1028,1080950782457413665),(1029,13651153631026661179442),(1030,136349710483472),(1031,129207784136843),(1032,1058466322848465038),(1033,136347495104528),(1034,136347495178269),(1035,8966153565948462940307),(1036,1139543212648317098),(1037,9335137998015013822650),(1038,16980541501),(1039,4722830397065933545483),(1040,11437373171306787553299),(1041,13651108582383788974135),(1042,136355885498548),(1043,1121528813870227632),(1044,16980476085),(1045,9298140900131283918875),(1046,1103514963975757970),(1047,1022435325195247754),(1048,66195662330929307807113371),(1049,1094503917638443174),(1050,1094503917570711699),(1051,8634112156672665083962),(1052,8634112154473641828406),(1053,16107307057),(1054,255045873673483131460744527882),(1055,932356186828955783),(1056,1761484),(1057,11142315362309506523184),(1058,1040449725315760270),(1059,2007244),(1060,136351858401432),(1061,233649442471950),(1062,2028404386284037923462673126735878),(1063,14905446625006609326090),(1064,85214298890254),(1065,17044175241230),(1066,16980476117),(1067,108203325485551235583762487),(1068,1080950781652107297),(1069,132500815020048),(1070,549957784193497929607120731413282958934050),(1071,37783396502000237560561704),(1072,1504261105521385542),(1073,132500815093791),(1074,129207314784410),(1075,133605361361050),(1076,819734300642762767),(1077,12765556771658043711519),(1078,1094498968359362743),(1079,1089991520709460114),(1080,103915862712458),(1081,1099011915513651410),(1082,1053962723422486732),(1083,175930249314333),(1084,13356005721448725102666),(1085,1135007165749616694),(1086,1671321),(1087,2040012),(1088,1974484),(1089,1040449725517127830),(1090,1080950781652107279),(1091,1139539913509298381),(1092,1099011914909311159),(1093,131951060058144),(1094,66528037625888),(1095,9298276039463032750258),(1096,1085494518957400233),(1097,1116979579208007713),(1098,708174246064032567532456902743),(1099,235851083300886),(1101,13208413754460270772294),(1102,9150666051479267893455),(1103,8966176093294126874830),(1104,13208386729564038815782),(1105,1044962122311319758),(1106,1040455772629557383),(1107,1117024664487215302),(1109,1135035761441079339),(1110,129207314825421),(1111,9298276039463033012434),(1112,139104530301141),(1115,10551929440373620023313),(1121,127000640020519),(1122,14697521179),(1124,1040449725516931207),(1126,139104597008541),(1127,9150666051479267508390),(1128,9298240006267967471818),(1129,16617195862012337906097615151594356742),(1130,1139547611030438092),(1131,76473708765689471985008826),(1133,76171182131347190535807180),(1137,139104396075189),(1138,7822266262949379375244),(1141,1666456664415027250),(1143,139104865894636),(1144,76171477315286115515269330),(1145,1094504467595583690),(1146,1139544311555875029),(1147,1139544311555645621),(1148,916177787583101432530488442964),(1149,222108463186019),(1150,1085496717980950733),(1151,1630361895557636173),(1152,13318999609771288756258),(1155,129207784661131),(1157,1089991520709935306),(1158,1090000317138518221),(1159,1441220607819079721),(1160,1974487),(1162,1044962122311057576),(1163,1085496717980852429),(1164,16711868620),(1165,12765628834750780792858),(1167,133605360902291),(1168,15052930516600733884422),(1170,1139539913509396685),(1173,1094498968963309715),(1174,130306826453197),(1175,175929980878865),(1178,8523413693231168536710),(1179,129207314849999),(1180,103915392950410),(1181,1089991520709894349),(1182,129206845038795),(1183,1058470170803519626),(1185,15089945614031377539106),(1186,13651153627726985224245),(1187,1139547061408850132),(1189,127006881923177),(1190,1121529913046376658),(1191,13355924648408021327914),(1192,16174973135),(1193,139104396075212),(1194,1338782651207984607975840436797446),(1195,129207314800844),(1198,1139547061408899277),(1199,1414162721406165018),(1200,1941716),(1201,139104597442794),(1203,716158662482223246),(1204,9298249016208954138736),(1206,238047958712342),(1207,2040015),(1208,1974425),(1209,9150679567226556440774),(1210,1094503917571096746),(1212,819740897712545809),(1213,133606435152087),(1214,1747451634491203618),(1215,122407096840658888262115334),(1216,1441222253462593568),(1217,1819509228529131554),(1218,16309305557),(1219,133606435250389),(1221,14698496147),(1222,2040049),(1223,563016481592795168),(1224,1253521),(1225,133606435250380),(1226,1121529913046163637),(1228,133605361377482),(1229,127008761233447),(1230,1761425),(1231,13355929156955920539687),(1232,238047488983054),(1234,98416425255046),(1235,8966135548799832473746),(1236,1094498968963571890),(1237,411077715929231053555777610326019267510278),(1238,1085487370855989264),(1239,112712559599764),(1243,1040455773166624934),(1244,8523413693780991590534),(1245,1058470171944542378),(1246,1035941176207327271),(1249,11031603344631304355874),(1252,1396179110363324454),(1253,1040449725315334286),(1254,118211661652110),(1255,14942159955973921456143),(1256,9187564043226314096808),(1257,1044962121573064870),(1258,166033839439910),(1259,11584825526706189508647),(1263,1139547611231781052),(1265,1736849),(1266,131953677172766),(1268,129207314391179),(1270,963853886832238615),(1271,1121528814205984944),(1272,16980517037),(1274,1139544862318485692),(1275,6789108968389319221384),(1276,120410617634973),(1278,1630362445917470779),(1279,1053944579600334891),(1280,963870386016215063),(1282,1035926881885814886),(1283,203417369329699),(1284,1117019163639873575),(1285,133605361377434),(1287,1396163716931960863),(1288,133605830647955),(1291,986403781008269466),(1293,11807051242930184871984),(1294,139104530112700),(1297,1035914785915191329),(1298,136355885269144),(1300,91284894117785883143143462),(1301,9298240006267967209515),(1303,1914089222441812010),(1304,129207314800787),(1305,15772377295),(1306,1085496717511073962),(1313,139104933011644),(1318,175930249977915),(1319,1974477),(1321,1094507216374653147)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28a06ec0dd05b1 0x12ac29042d9866e 0x15b415787910b06 0x176423e841d0056) (w 0x11e426f47918056 0x13543334899855e 0x22ce03187f29153 0x1fe2413c8271231)) (q (w 0x143417485b5094a 0xe32174c2ed05d6 0x14c0ce44a5802e 0xcf44f188470262) (w 0x67605a85328263 0xec20dcc1e70371 0x14ce0ab83b18236 0xeea3fcc3130ad9))) (q (q (w 0xff407b8573010e 0x46c2ee45478a8e 0xd3c05f870a916b 0x1c2e3878860869f) (w 0x15cc050825509e1 0x52c31a40a18236 0x51607e814484ab 0x14ec100834b0925)) (q (w 0x11542e885d30a02 0x70c0ca847908ba 0x171c172803b0036 0x13cc2a588a103be) (w 0x14c42f2855d0b7a 0x39e1ef80e7061a 0x70e1cb87ab0c85 0x19241ce86030ca1)))) (q (q (q (w 0xd2e440864c8403 0xfea100c3970402 0x11561ce865109aa 0x11544b9839111e1) (w 0x8041cb839d09b2 0xbec49c44559222 0xf9c22087d308ce 0x194c4a3846509d6)) (q (w 0xe74100839708aa 0x217c29042019082 0x1e5411785e3034a 0x173401585d9089a) (w 0xa217dc4fb0aba 0x115624f84e9096a 0x117626a85210ca6 0x115608d84550a41))) (q (q (w 0x11e61ce8651054a 0x9c61af82710785 0x267430888630eb1 0x18dc1fb82fb0c9a) (w 0x11e432984f3054a 0x804325839d0ca2 0x191a17dc11b0386 0x148424f82fb04e2)) (q (w 0xa9408d845d07f6 0x1f02138c39d0ca2 0x13dc1a542fb86be 0x128417d83fa8697) (w 0x19441cb834b093e 0x13cc28c863f073a 0xa04100864b04e2 0x1dc217dc2710c7e))))) (q (q (q (q (w 0x18421a5c39d1416 0x11ac4ce864d0d46 0x1fdc13c84eb0896 0x192c420802b0bb2) (w 0x3ac10082710c7e 0x46c17d86530696 0xb2c3d188608057 0x11dc27d88a70aba)) (q (w 0xbee014865084e3 0x184413c807b055d 0xbec4f1842b0646 0x13cc2ae80770f46) (w 0x191c1758397073a 0x80432581c30056 0x17341dc407b8236 0x193427a855d04e2))) (q (q (w 0x191c03d86531222 0x192c1ce86510056 0x1932015c1c30402 0xe74328807b8c06) (w 0xe5c440802b0c92 0x117c42a83aa8057 0x8063e783fa8387 0x9c62ee82ab0b8d)) (q (w 0x272217dca4307f5 0xfea1a5c20513ae 0x231438243b99352 0x1ad222ec2050ac6) (w 0x1b0223cc61b00c2 0x1ef2278c64d0176 0x2d401544f3866a 0xfea27dc12109eb)))) (q (q (q (w 0xe0c1fd449d893a 0xf74245849c8707 0x7fc12e448b868a 0x1bc0a242838506) (w 0x13d627a89ec828b 0x14c61ce85810c45 0xdda29dc81707f5 0x46c36a87871012)) (q (w 0x5ac4c880a286ef 0x46c20e86068147 0xabe08d82ae82d7 0x157608d806f0d31) (w 0x1bfc37885ef0d91 0x171e0a786288ae7 0x174e34383e50ce1 0xf5a181c11b0605))) (q (q (w 0x14c1a143d78236 0x534308405380ae 0x53c31b40578c2a 0x15e202bc05702ae) (w 0x15e608d834d0942 0x3ee07d82ed0775 0xc8a07bc0f7069d 0x75c12442d185a2)) (q (w 0x92608d8563040a 0xbb61e980631379 0xfea1a7c7c30df1 0xd7c1fd45638fa6) (w 0x84e10983fa86bf 0xfea24cc49907f5 0x126c1fd4497892e 0xf9e1f383fa8937)))))) (q (q (q (q (q (w 0xfb22eec78f07f5 0x46c15a43ed890e 0x12c625883fa856b 0x133a25bc4b707f5) (w 0x46c26844cf8236 0x132e08d84ca89a3 0xda21acc35907f5 0xd941fd4369890e)) (q (w 0xd8e1b183fa86cb 0x11f223fc11b08fd 0x46c26f447d8236 0x12ce25983fa89bf) (w 0x120210bc21707f5 0x46c26244818236 0x178e243882c898b 0x20921f5c48707d5))) (q (q (w 0x21b41fd4607890e 0x18d643383fa8c23 0x146a34cc8af07f5 0x22c41fd451b8236) (w 0x1e3e3db83fa8ee3 0xfea3dbc8f107f5 0x1d6c1fd47bd91ea 0x148608d85208eb7)) (q (w 0xfea34fc69f07f5 0x121c48547c191e6 0x1f3e243890c8f87 0xfea3e9c48711dd) (w 0x26141fd481792e6 0x20b64c383fa904b 0xfea430c11b1301 0x8ac1fd4867923e)))) (q (q (q (w 0x38607083fa8457 0xfea436c99507f5 0x46c2c748a79326 0xb608d802c8b1f) (w 0xfea447c88f07f5 0x121c4b4489f913e 0x222644483fa915f 0x130a458c9df07f5)) (q (w 0x269c1fd44c3890e 0xf1e1e383fa9173 0xfea2afc11b0abd 0x23dc1fd48bb9416) (w 0x9862438260917b 0x24ea083c10707f5 0x25d41fd48bf890e 0x1fbe08d87ee9183))) (q (q (w 0x17a2336c11b0cd9 0x46c30c45e98236 0x180608d86008c33 0xfea022c4870089) (w 0x121c1b5487390e6 0x23164bd83fa86d7 0x235a463c92b07f5 0x46c30548cb890e)) (q (w 0xb8624382e08c17 0x7a46bc48712b9 0x121c31d401f890e 0x73624381cc8c77) (w 0x69a46cca1107f5 0x26641fd41a78236 0x1a5e08d869691bb 0x98a056c11b0159))))) (q (q (q (q (w 0x46c2fd42638236 0x5608d80148bf7 0x1632419c83307f5 0x46c3ba458d8236) (w 0x1ec624387b08eeb 0x13f2202c40507f5 0x46c38244fd890e 0x184e08d86128e0b)) (q (w 0xfea46fc94d07f5 0x12e41fd421d843a 0x1de608d87788973 0x18ba351c11b0d45) (w 0x46c3af462f8236 0x177e08d85de8ebf 0xfea10cc21907f5 0x46c40f41c98392))) (q (q (w 0x238650e83fa903f 0x1fda0dcc11b0371 0x20d41fd47f78236 0x222e08d888a906b) (w 0x2262243c48710dd 0x46c3ac486f8236 0x1bee08d86fa8eb3 0xba23c8c11b0f21)) (q (w 0x8a41fd42e98236 0x102e08d840a8453 0x16e22a3c11b0a8d 0x46c07345b98236) (w 0xfee52983fa81cf 0x1172138c11b04e1 0x1e1c36a411b8236 0x13a4235837e88bb)))) (q (q (q (w 0xf7c517437f89d6 0x152c3a6446b8fda 0x1b4c01686d08f0f 0x23c091812c9133) (w 0x48e20888a0811f 0x1b4c36887990d61 0x23a62d286c091cf 0x1482476c2050c5d)) (q (w 0x23c624d88ef893e 0x1b0a079c0f3076d 0xa436248f389aa 0xe7c015815311e6) (w 0x23d61ce86c30cae 0x18f447bc9910c35 0x9820aac15302aa 0x16043a589038752))) (q (q (w 0x188c35c859d0b46 0x17ec358474b91ea 0x554189856d0e96 0xdd43e141558cae) (w 0xa4361474b877e 0x5543cd874a8f87 0xe8c3e2479b91ea 0x1f0a3cdc1550f36)) (q (w 0x21f431e865702a6 0x55447a87d305c2 0x7ac26641558f36 0x195c4f181530c36) (w 0x1b141d183a90c7a 0x55436288f302aa 0x3ac50b86b482ab 0x1e0430d88b704aa))))))) (q (q (q (q (q (q (w 0x16041c586b9068a 0x18f42ce85170b46 0x21fc1d486231402 0x19bc26a86c3073a) (w 0xab44b7847884ab 0x186c0a587810cde 0x19bc1ce87811402 0x3ac2d542e18c7a)) (q (w 0x16041a286b90786 0x167428b85a3080e 0x18f433786231402 0x52c17087c28747) (w 0x1b141d1899d0c36 0x240c31e866f04aa 0xb120a5c2550d8a 0xba428e83b50792))) (q (q (w 0x202c00e80850196 0x1aec1a6858107a2 0x38c09986b30d12 0x21f4184839f0c46) (w 0x179c2ce83fd0b46 0x15fc3d686b508b6 0x1b142b484cb083a 0x1b0418985ed1206)) (q (w 0xea4361814b12e2 0x4a404983688197 0x32c35c810b0782 0x21f41d28311062e) (w 0x32e0aa814b073e 0x72c021807d00b1 0x10e094812b028e 0xb9c469883f0d69)))) (q (q (q (w 0x10c075868b0d06 0xb2c00e80ab0162 0x168c1fe83890716 0xdf4311859d069a) (w 0x1aec163836d072e 0x4f435c863d0d12 0x10e0a581550196 0x19b40d0826913fd)) (q (w 0xb2431e805982ae 0x1eac35a89e30c36 0x55406581090086 0x13bc43d407d8296) (w 0x9e44d788e50462 0x32c08486b100fa 0x10c1648317062a 0x16203ec14b02aa))) (q (q (w 0x1f409682a504f2 0x1eac18b861b0d6a 0x52c02182c913c6 0x10e065863d02aa) (w 0x1af202cc69311b9 0x1e3c36088730c06 0x211c02186c306ea 0xcf43c089e30682)) (q (w 0x1662058c7fb00fb 0x164435e87c100c6 0x1ae41eb859d0822 0x1b0c195831503ee) (w 0x1ddc021887d0d82 0x14b44b883a9074a 0x2c40ab863d0f5a 0x186c4bc807d0c36))))) (q (q (q (q (w 0x1f0435e406380fa 0x2c6380887c80fb 0x1f2065c09b0935 0x66c1eb86bf0822) (w 0xea40fb83150d86 0x10c43e83a50eee 0x18c36289710d82 0x126a03ec9910c36)) (q (w 0x1e2437d410983f2 0x1dac29085d9083e 0x1acc344816b0626 0xd0436080630d8a) (w 0x186a031c7810d86 0x1f431e806302ae 0xc4c2f6876280c7 0x1c2c3f4822e80fb))) (q (q (w 0x42c1c186b88217 0x173403e88a70d7e 0x1b0402186c50b4e 0x1d543b1407d8d6a) (w 0x1e3c13c882d0562 0xcdc360807d11c2 0xcf4031834113c6 0xec203ec0430f02)) (q (w 0x1f603e861b00c6 0xa64085c31509d5 0x4b640a86668253 0xffa0a5c7711101) (w 0x31c09f41558fe2 0x7de13f86008397 0x188a117c1e7097d 0xec431842318742)))) (q (q (q (w 0x524078855c84ab 0x926124885281e3 0xd2a162c2a700c5 0x7a40ee42e18556) (w 0x4e4281850902f6 0x8ac46c88ba85d3 0x42624f81088457 0xc461a483730d55)) (q (w 0x11aa18bc6090b39 0x9e4353432b889a 0x116c2cf838a8693 0xe8e0a682ac86d3) (w 0x1b521d2c8050e99 0xda431143b58e06 0x193a1b4c3450156 0x1a021e0c73f1156))) (q (q (w 0xe4c1b443c98e06 0xc7648b831c86d3 0x1db43a682ed1341 0xf4605d823a85db) (w 0xc7a168c2d10649 0x1d9a18fc6df018e 0xf5e36382bd0572 0xc9c203c2a50ce5)) (q (w 0xadc2ce83d70b22 0x107619a86dd0572 0x125220fc40f0ed5 0x208a23cc2b104f2) (w 0x229a266c2bb057a 0xc9a28ec3e7122e 0xae443543278e1e 0x1244266452d8576)))))) (q (q (q (q (q (w 0xae415b8326899b 0x101c193c3350dba 0x1b840b7865a8b33 0x24404d8635025e) (w 0x223c37682c90436 0x27c40e281c7063a 0x65c27181a102ea 0xf9c11982b90ac6)) (q (w 0x107437385990d8e 0x24423088a68123 0x246266841d0dce 0x19cc04882a50d8d) (w 0x12843554091864e 0x1b1a097c2bb057a 0x1fc4201416f899a 0x1b9415e82b70306))) (q (q (w 0xb22048c091032f 0xa9405141c58966 0x22c413c8299090a 0x4e420341c78dd2) (w 0x1ba40f681dd0476 0x2644320421b8122 0x101e0a7814d0c3e 0x1bac2fa82a50ce6)) (q (w 0x21e422586ed038e 0xae43f685cd0866 0x71e04886e9057a 0x19cc0a787810c3d) (w 0x1bb41a484e6883b 0x173421988790896 0x71c35587ed093e 0x7b415d82bd0572)))) (q (q (q (w 0x13a20e3c0910dd2 0xaec15e86ab093e 0x1bac09786ed0692 0x4be04886e903da) (w 0x116c2cf839d063d 0x4be09782a50ce6 0x152c2ad821b0f05 0x60c44d85bf00ee)) (q (w 0x24437482bd056e 0x11f43ab84ca863f 0x20cc284840f044e 0x1a3c371817902f6) (w 0x11fa113c0910dd2 0x7b410d85570fce 0x158c22580910dd2 0x1cd210dc31f0dca))) (q (q (w 0x144c2ec82370f2a 0x89c10d85450eba 0x158c0d7844b0a6e 0x1a3c37181a1037a) (w 0x7b412880030002 0xc7c37280910dd2 0x127c26740018dce 0xf9c11b81f90932)) (q (w 0x1342001c5130ea6 0xc0bc8833081e 0x86e2a280038ea6 0x1202113c75309a1) (w 0x20cc20782270bb6 0x410d81d902f2 0x1b9404886e903da 0x637386eb063e))))) (q (q (q (q (w 0x415780030ae1 0x1b9404886e903da 0x17d437386eb063e 0x604886e90992) (w 0x112c2b181b10aa9 0x21b4207842908fa 0x28ac3b6400387ce 0x20cc48a817902e2)) (q (w 0x437581070006 0x7b411983130bb2 0x1b9c1f380910dd2 0xe0c482008003) (w 0x71c0978001032d 0x1fb43d183208003 0x5ba048c2b9056e 0x167c1c4412f8002))) (q (q (w 0x5be15d82b708b6 0xe5c3a741898dbe 0x1b74119819707ce 0xf5c373812f0122) (w 0xe2436f40018002 0xaec15b86d70002 0x1bb4140855e8003 0x7e407582c9096e)) (q (w 0x184424e83c30d8e 0x1acc1f38873115a 0xbdc49f412f8002 0x1acc1f382a30592) (w 0x4bc1ac89070002 0xa8c1eb412f87ce 0x4bc37380010d66 0xadc3f8889a825f)))) (q (q (q (w 0xbea0cbc6e5057a 0x45c24286ed04f2 0xa8c15386c7083a 0x4bc0cb86eb03da) (w 0x19ca097c0010d66 0x4bc37482a7064e 0x19ca097c0010d66 0x1b1c2968197854e)) (q (w 0x4359812f0dc2 0x1acc2ce83fd0546 0xaf42a1412f8002 0x19720d8c12f0576) (w 0x64c381876b0446 0xe7437581b10d56 0x1a3c15e816f0dbe 0xfdc09782bf0576))) (q (q (w 0x1acc2038196825f 0xe7437540018002 0x6000812e82df 0xcd4374889b02dd) (w 0xaf415b845b0b76 0x1b72000c0010dca 0x60c480010122 0xd0a048c0b70989)) (q (w 0x26443d6812912e2 0xb2419d88168253 0x134c070412f905a 0x3863ad83e7025e) (w 0x4be1f38151114d 0xf9c11f84d30931 0x5bc302881682df 0x3843ad820107ce)))))))) (q (q (q (q (q (q (q (w 0x584180889e81c3 0x5c4467842d004e 0x229a013c3e708ea 0xe4413a416f88ca) (w 0x3840b787710313 0x13ac438849c832f 0x1f04028893d032e 0x4bc1f3816f0ee2)) (q (w 0xe74269889e80a3 0xf9c0c484970f6e 0x1f0449e805101c2 0x20b44b083e7104a) (w 0x3861bd84ec80a3 0x4be32185ab0ddd 0x1d646d82fd00e9 0xf0a0b7c2f70591))) (q (q (w 0x267402b418986c2 0x6c62ad8a0e832f 0x17ea0e3c0d90af5 0x55c3f7415382a6) (w 0x86e49288a683b3 0xd7c028422787ce 0x1b5211fc2dd072a 0xee213ac73f0f72)) (q (w 0x1441e388bb02c6 0xf9c11f88a702a2 0xade38186f882c7 0x403680690a01) (w 0x157401e85028573 0xa9434042bb8002 0x94c36a82bb057b 0x8844be82b903be)))) (q (q (q (w 0x8ec11b847b010a 0x1a94360843f0e7a 0x144c15b87030e46 0xb7c3f687b308b6) (w 0xa9401482748577 0xafe39e83130ada 0x273c0ef803d0281 0x260c15f83c90a06)) (q (w 0x8ec042822112fa 0x144c3d9851707b6 0x1fb42ce82df08f6 0x1a94391843f08b6) (w 0xafe000873d0d82 0x188c44183750ef5 0x1b0415685eb0156 0x142217dc59d0a2e))) (q (q (w 0x8ec11b85030442 0x79c17d81d500ca 0x11ec28981e31076 0x1a94391845b05be) (w 0x415f873d0d82 0x188c05589ca857f 0x19340a682bc85f7 0x64c0ea81b0863f)) (q (w 0x6c606382ad0e9a 0x1c24193c0c70fc1 0xdee20b84ca8693 0x8fc01282dd0401) (w 0x1cf44a5876a804b 0xaf211fc2dd073a 0x1d342ad823b016a 0x5e4360839f0c9a))))) (q (q (q (q (w 0x18b211fc2a3047e 0x117416f42dd9322 0x145c0e986948723 0x1a042ce8377116a) (w 0x202422e86650daa 0x45408e80eb06ef 0x20241c8410d821a 0x14ec3b983e8822b)) (q (w 0x27404d80950772 0x26e03b82b0812b 0xd9408ec10d0785 0xe5e4fc880886cb) (w 0x1f241e3c0c70559 0x13bc39f43d78d02 0xb9c21b844b09b6 0xd1438283c5093e))) (q (q (w 0x1fb413c85cd023a 0x43439987cb0b5e 0x28c41b286d5040a 0xa941d2868087b7) (w 0xe941ad877a874b 0xa9c1ed86c0874b 0x1e321edc885074a 0x170c203c7330f0e)) (q (w 0xe9436a810d1076 0x17c43b643a587b6 0x43f687b30ed2 0xd6c3bd83a487b7) (w 0x22bc267435b823a 0xe5c1eb43a58e7a 0xa9415186c106b6 0x4ac40443978e12)))) (q (q (q (w 0xe5c04983d7054a 0xa9415186c10e12 0x4340c4835b021a 0xf5c15186c08127) (w 0x1c2414c83979012 0x1b0440485ea8533 0x27dc12683a487af 0x5c40b983650542)) (q (w 0x17b404c82990062 0x19343a688050626 0x1c2434080930906 0x167428b811d06c2) (w 0xf5a018c35b0df2 0x1c2404982a30526 0x167428b811d06c2 0x5ce1ad87c90d02))) (q (q (w 0x5cc0088297072d 0x1c24049835b0062 0x46152811d06c2 0x1982018c3df0e65) (w 0x1be432680b7029a 0x24e340835b0e12 0x1d3405380b11009 0x440868093022a)) (q (w 0xd8408e40938d02 0xb8405640938126 0x476000814700b6 0xe4413c80a70255) (w 0x474086801105be 0x1d3439186a500fe 0x144c23687a70daa 0x3341b2801108b6)))))) (q (q (q (q (q (w 0x24c179810d0126 0x24e153809282e7 0x23a427881890e11 0x1b5408681730126) (w 0x1e2008c3650022 0x3400487ad1322 0x632049c0cd028e 0x175c39583e70046)) (q (w 0x24038883b080e 0x16c36a86c1001a 0x1be43f987328047 0x16742c882d080e3) (w 0xe7c384834f019b 0xf2c3d689910df2 0x1c5c39186a500fe 0x24c08286650022))) (q (q (w 0x5ce1a78574821b 0x1ccc41a872b1322 0x16742c883fd1236 0x1be41cf870901e6) (w 0x44c36a80eb0e2e 0x41433280110012 0x24e3d6810d0126 0x220c4dc834511d5)) (q (w 0x43621f89c881e7 0x156c102800901e6 0x1b0423685e50e9a 0x259c33240f3854e) (w 0xc4c2b6802302a6 0x24c32680f3054e 0x54c33240f384a2 0xc4c2b680930c9a)))) (q (q (q (w 0x23a401189668227 0xa9c04984f104a2 0x8e08980f30e12 0x133c19981c50e79) (w 0x126c0ec849f0c5a 0xc4c2b685ed11d2 0x2ac06a8099012e 0x8e049864d0046)) (q (w 0x1e0404c88f10e79 0x14cc0fc862d12ce 0x1c2427888e90b42 0x24c32682a70d82) (w 0x25c06b8146812f 0x7ec2104097820a 0x1d9428d84d1059a 0x1c2439e84f1071a))) (q (q (w 0x1934352899d0f02 0x168c18985ed0d82 0x1d3405681e30b3a 0x44c04b805b00f2) (w 0x3400482a70d82 0x24c39186a500fe 0x8e00080230df2 0x1a941c583470199)) (q (w 0x16742d186f90e46 0x60c1e840798e2e 0x8e01185148127 0x222c04bc99d0e11) (w 0x1a040a681b10133 0xe7c38440cd8046 0x1be4030807881ab 0x4403f862d0f5a))))) (q (q (q (q (w 0x33432680d5018e 0x264403cc0230d02 0x1c2203fc0cd0c9a 0x53419788410fea) (w 0x1fc36082a3044a 0x33600880230d02 0x267438480b70c15 0x3542b0862c81ab)) (q (w 0x33437c82a30daa 0x1a040a680110e2e 0x193403f86c10046 0x1843d686f8819b) (w 0x264436a862d09f2 0x1a0400887170546 0x33403f86c10046 0x264401940d58e7e))) (q (q (w 0x85c00480e90486 0x2c2004c0cf014e 0x8c42c849b013a 0xa742744033814e) (w 0x39410b803301aa 0x33403f86c10012 0xa74029808e8067 0x4400681290f5a)) (q (w 0x91426340538046 0x2407280530066 0x92c066807f0d82 0x1fc36080cd0012) (w 0x8c2f786808013 0xa8c36a80110e2e 0x4438380988067 0x14e15180090046)))) (q (q (q (w 0x13f4030858f0e65 0x26443d6862d0df2 0x1c5c019873f00a6 0x2401186810022) (w 0x19344c888588067 0x1a040198053829a 0xe7c1a440338046 0x8c34080110e2e)) (q (w 0x18600480330d82 0x1e601980790d81 0x8c34084f50fc1 0x2403080330d82) (w 0x1e404b80110e2e 0xa8c01181148013 0x26004807f0d82 0x8e17581bf129d))) (q (q (w 0x1ffa019c3a10c99 0x428340618002 0x16000800480f3 0x143a03fc0010a19) (w 0x42c1408f8002 0x2660008500812f 0x25fa04ec0010a09 0x441e40a78002)) (q (w 0x336000860e8163 0x26aa067c00108ad 0x44e740d58002 0x396000850281af) (w 0x3fa074c0011099 0x405640f38002 0x3fe000869a815b 0x1e4200ac0010029))))))) (q (q (q (q (q (q (w 0x44aa41058002 0x39e00080e68227 0x1d32000c00105d1 0x1b0421f811592da) (w 0x626293814082a7 0x222424c83d50d81 0x116c2908513093e 0x3320c6c72b07d2)) (q (w 0xb7c25684ab051a 0x115439f876b0a42 0x1a940b1872b054a 0xe7439e88410612) (w 0x1cf2066c39f063e 0x2d4360418d831a 0x145c03b80150546 0x1c8c2ce874d0a46))) (q (q (w 0x165c15e80350d4a 0xe74004818d047e 0x3341cf831f0c9a 0x2405581528013) (w 0x134c39e40cd8546 0x5e424f89d30a42 0x144c0fc823b0936 0xda4055845b0b42)) (q (w 0x33415186c10012 0x148408485a0819b 0xe7439e80ab0726 0xe8a084c6c10012) (w 0x36c32686810f92 0x2ac066810901a6 0x4cc27d40098012 0xcb41658388819b)))) (q (q (q (w 0x124054834505fe 0xd7c151845b0b3e 0x36e1d8861c81a7 0x504084c2570565) (w 0x1d3428b80770a96 0x34c040418d8b3a 0xa8c1538539021e 0x4643cb40d3801a)) (q (w 0x184c242862c837f 0xdda0dfc1bf01d6 0x4640758335090a 0x14e408c82d9051e) (w 0x6fa0e2c2a30cb2 0x25443bd84eb04f2 0xefc1aa83bd12c2 0x43c0e282a705fe))) (q (q (w 0xbfc069874b0a72 0x6fe1ac82f881a7 0x71606383cd0b65 0x76639c87b90da5) (w 0xbfc223893712c1 0x5020fdc539009a 0x89628b80c710d2 0x7ec1f4822b000d)) (q (w 0x8fe0698539023e 0x1c642c5844f05dd 0x27fc358808f13fa 0x1a2441c86bf0d82) (w 0x11b42e480c7017e 0x195c4af86b0848b 0x146408780eb13fe 0x34c29c811f0e9a))))) (q (q (q (q (w 0x2484016424b83f6 0x239c0c1808f0826 0x23b436a86d10d1a 0x1b4c0fb8662849b) (w 0x91412580bd049a 0x145c2dd8141002e 0x8fc2ce845b027e 0x3ac01a83ad0632)) (q (w 0x47c0fd8335021e 0x12920fbc0d30a72 0x7a431180e905a6 0x1db411581c10b46) (w 0x106c3fb859d034e 0x1a040d5818311da 0x19ec33f867d0ce2 0x28a0f4c3e90cde))) (q (q (w 0x1c29c4245821e 0x92e103823c800f 0x1b4c0358183049a 0x156c12488530da2) (w 0x92622d85bb0e9a 0x198c0f282830001 0x98c35087210da6 0x2f40618139049a)) (q (w 0x16ec00383810492 0x1d3422d854b0a32 0x7dc0318809047e 0xc640fd833503d2) (w 0x43c07580d3006a 0x629c8119023e 0x1e29c81190489 0x124424983450ee5)))) (q (q (q (w 0x81433f876f07ba 0x34c33780eb11da 0x14e408f81190ce2 0x11c13f87f6806b) (w 0x3ac32a8671006a 0x408c811f021e 0x89409f40358a72 0x188c075877b0b3a)) (q (w 0x12417f8001108a 0xd400380d30a72 0x13417f88c1037e 0x22d208cc0010a72) (w 0x7144ff86b1103a 0x341df83450bc6 0x1c19682cb01d6 0x44228623006a))) (q (q (w 0x464069804905fe 0x22d2006c539023e 0x195c35886c5050e 0x3ac00681cb13fe) (w 0xd4003811f021e 0xbfc00088450c46 0x606985390092 0x134000826912ad)) (q (w 0x28c43c540018a72 0x262c00081670002 0x363f888a0800f 0x16842ce8489112d) (w 0x8e201ac0bb0a42 0x1a1a024c4cf0912 0x1f5a026c71d0bbe 0x25c432940d388ee)))))) (q (q (q (q (q (w 0x1b6c037804d029a 0x34c37f82a30d0e 0x120c31f404d854e 0x972069c6c90ce2) (w 0x1a0208cc25b007a 0x264284405380a6 0x6fe17e8006823f 0x11aa0e2c3e71171)) (q (w 0xecc18b40e781ce 0x7961d086368397 0xac20f4c29b06fd 0x3a20fbc20b0442) (w 0x97445a81a30352 0x16120fdc74d0a32 0x22a4334409d813a 0x32e1b180ca844b))) (q (q (w 0xabc11b82530c39 0xf4a11cc1d702ae 0xbb411c81dd02ae 0x152c189856d00c6) (w 0x65a11cc74d0ab6 0x10ac3194197873e 0xabc30e82790502 0x20ec189856d02ae)) (q (w 0x21041cf802b149e 0x9160ab861c847f 0x4a11fc99d047d 0x18aa009c56b029e) (w 0x15a124c047029e 0x21bc265424d8f5a 0x8fc152819684bb 0x8fe4e68394832f)))) (q (q (q (w 0xac2131c7db0785 0x6c016426984f2 0xfc38c401b8032 0xae44be4283807a) (w 0x8f40fc848a850f 0x1c6a147c183075e 0x1d9451142978b02 0x1241c542998f42)) (q (w 0x1263a985130b3e 0x1b3214dc35911bd 0x123c2468205069a 0x167c02482968543) (w 0xa5e00885968093 0x1c7436287510db5 0x56c0ac81de855f 0xaf6063807c8567))) (q (q (w 0x1a1a166c5290bd5 0x23c2db42d9833e 0x23841ab42e987c6 0xbce1a0861c85d7) (w 0x135436c42ff8762 0x264427a431f8db6 0xd1e07e855c865f 0xd04431434985fe)) (q (w 0x18921a4c34906af 0x25c4323435b8682 0xec41ad4361829a 0xd261a4836106b7) (w 0x64a1b1c8d712a5 0x7fc1b2c0d71306 0x177c28c81010412 0x1a4436486f70e9a))))) (q (q (q (q (w 0xd8c19a83490de6 0x8261a485728203 0x18741b4c9910c7d 0x40419a820886ef) (w 0x13a40f486068203 0x7cc13e873a8413 0x1ce20f9c07f0562 0x9e4215437f8bde)) (q (w 0x18721c4c2df0703 0xe4e1d8838d8672 0xd2436485ef0dfd 0xe4e1c983958712) (w 0x14ac19c85ef0c65 0xe5428e839306fe 0x26b2080c1010712 0xd2408086f10762))) (q (q (w 0x4cc4b887a08203 0xe4e4b8863e86ff 0xd241bf833910c5 0xce41bf41018202) (w 0xe5607285088693 0x4ba1cbc1010769 0x145c1ae8991133a 0x3f4099859d0bbe)) (q (w 0x28921a3c397068e 0x1a8c3128991133a 0x1c7427584e90896 0x1b343dd82790502) (w 0x17643a680770e2e 0xd1e08083470626 0x4cc2ef83371109 0x4041a383970e06)))) (q (q (q (w 0xa04215871c868f 0x1d3403b87bb04f2 0x4041cb83470e2e 0x4040998052868f) (w 0x31c2d24397868e 0x15e418883ce8747 0x23c2d685b707c2 0x51406283a58132)) (q (w 0x18c407b876101f6 0x1d3429783f7049e 0x11b42f28a070b46 0xff41dd830b0266) (w 0x1c441db834d0b3a 0x224a07bc0fd032e 0xe9207dc1331322 0x2fc0ed878d0082))) (q (q (w 0x7b43f08139018a 0x281c18580f701f6 0x152c1fe85e50776 0x1d342ce846d076e) (w 0xddc07e834d0292 0x1c440a7814d072e 0x3de1fb8347032e 0x3ee3fe89910c8d)) (q (w 0xd1c0a6813301ee 0x76c02082f081ef 0x4e406280bf0f1a 0xeec18581ed0fc2) (w 0x16741db854b07fa 0x65c388834d0e9a 0x4e619b8858818b 0x3120a2c3370c39))))))))) (q (q (q (q (q (q (q (q (w 0xc6423685e5140e 0x3f40cb8711069a 0x3dc0998139028a 0x3ec0808347029e) (w 0x3160998347029a 0xdda07bc5f50da9 0x4061a3814d029e 0x192a0a2c80d1125)) (q (w 0x53409982491322 0x1e844c8824e85e3 0x3f402882f10b52 0x4cc0cb87110202) (w 0x4cc07d8347018a 0x278a062c347029a 0x4cc12640fb8f1e 0x3160628347066e))) (q (q (w 0x1cfa080c07f0a7d 0x3ac2ae424d931e 0x269440788ba85e3 0xf9c0b180250772) (w 0x15b403781888617 0x1d1407582810f76 0x244439e8211078a 0x31437e86d90482)) (q (w 0x1b2417883c48313 0x263c2ae86fe85e3 0xbc41e280eb0422 0x31412080c50312) (w 0x1b242a0855c8313 0xdd41644211818a 0x9062ae80eb0786 0x7ac4b880910c85)))) (q (q (q (w 0x4cc0db83410c42 0x6243e780a90482 0x442434091818a 0x15740c680eb03da) (w 0x314048818900de 0x10ac37f40118422 0x1be424285b104f2 0x4604882110022)) (q (w 0x138a048c0c507f6 0x804467802702e2 0x24fc0b682f70316 0x9e1f388c70616) (w 0x3140488227120e 0x712048c01107ce 0x5b631a8359106a 0x1b5423789e30c39))) (q (q (w 0x28403e41718d92 0xaf40b683fb02e2 0x2441f3822b0152 0x255a008c0c50022) (w 0x205c048c713117e 0xbf400382db066a 0x9a003c0c50022 0x1632008c3e70436)) (q (w 0xb9c037844b03da 0x14c3d0874b0fa6 0x4cc1ab819704c2 0x197a013c0c5000e) (w 0x65c3e78133029e 0x33a050c0c5000e 0x1284247831103fe 0x116c2f383130bda))))) (q (q (q (q (w 0x6840f681da819f 0x33c1ee844300de 0x17f42a584df0896 0x128426e83130e9a) (w 0x194c32686390502 0xd5c0a687111126 0x1e8400381970266 0x9c05083691322)) (q (w 0x2440038133029a 0x266c5074027818a 0x116c18b85130596 0x1c4415e806307ce) (w 0x440e28345032e 0x28c43389e906ae 0x9c0628133000e 0x1dcc1ac87aa800f))) (q (q (w 0x2c1aa89348023 0x21d40f482c9001e 0x3e1f688d7030e 0x1d64013c3390c61) (w 0x71c0b040918e9a 0x2864528001136e 0x219c17c81670d31 0x59c1dc40cf8706)) (q (w 0xd7c43382f902ca 0x5b61ee849882c3 0x5c60ac89d50d49 0x260c03f80b30cc1) (w 0x19443a28861022e 0x3d43338971001e 0x1bf42ae80ef01f2 0x15b439286a90db2)))) (q (q (q (w 0x3e1f688910626 0x3c488841f1145 0x3e062800707da 0xa4059c7030e79) (w 0x16c437f40ef801e 0x3d609987c900de 0x50408487b90f09 0x3c1da80ef01ea)) (q (w 0x1d342b685170a96 0x90a007c3130b3a 0xa7c06c84051092 0x13ac1cf808104d6) (w 0xbe449681611052 0xd7c45d88751192 0x1014116824281b3 0x20441782170196))) (q (q (w 0x22ec17c80cf0d32 0x2061af88c90706 0x95424189910ca1 0x167428b80290dfa) (w 0x1c09980d90152 0x1932065c0c5001e 0x33e0f6883b1322 0xeaa06cc991025d)) (q (w 0x4cc040838312e2 0x26e140809a8103 0xed407a818d0f0a 0x1c065874d0102) (w 0x258a007c0c5001e 0xc1a040c4f30f62 0x8943ce874b021e 0x31404081970292)))))) (q (q (q (q (q (w 0x2a065c00f000e 0x13ac14e8127005e 0xeac08783150026 0x12e43ce89e30592) (w 0x2e0518867032e 0x7b44f1835d0fa1 0x2c1ab814f00a6 0x31400780cb0706)) (q (w 0x242005c0070266 0x11c2007c00b0052 0x121413c84eb039a 0x28445f800f052e) (w 0xfb445280c50002 0x2a007c00b000e 0xf043194013866a 0x1d342a580db0b62))) (q (q (w 0x229414b800f066e 0x2c1f680c50002 0x18ca007c013000e 0xcdc37d862b089a) (w 0xd5c14b814f005f 0x41f688a50102 0x1c00783130bb2 0x8a2007c00b018a)) (q (w 0x246007800b000e 0x1d3436a809b0e7d 0x26e189856d0f06 0xba009c0910026) (w 0x4e411483130bb2 0x3c0098357029e 0xaa400381330016 0xcdc02b400b8266)))) (q (q (q (w 0x232a009c7ad001f 0x11e2017c00b07d6 0x127c08d40918ff2 0x31605883da8143) (w 0x1d12065c03b00fd 0x25c432440db8712 0x3e61d887a481df 0x235c43e402f805e)) (q (w 0x2a446b88408213 0x42419a813301a6 0x12a2069c59d0a2e 0x185c31383df0356) (w 0x79c1a0862b0c52 0x9ec13e819303d6 0x11b42e4802f08ee 0x3e416f80d30016))) (q (q (w 0x34e01480da805f 0x34c005804501b5 0xd0412a402f805e 0x11426a802e808b) (w 0x1cf42d886d8808b 0x1b442bf86d481a7 0x114069819f0942 0x1b62017c02f0016)) (q (w 0x1d0c27440458052 0x11441540d384f2 0xd6c381871681b7 0x1b6a06dc0db01fa) (w 0x11e41f44045808a 0x150406d40f98456 0x97c1c6880081b7 0x167428b81410266))))) (q (q (q (q (w 0x1b4406982de81fb 0x1b5418985ed0db6 0x2c06d86d901fa 0x3f62ae86fc81a7) (w 0x2542084c33112a5 0x43e08483e90f7a 0x2dc40940fd81fa 0x3f4054813f0762)) (q (w 0x3fa07ec7450166 0x64c03381f503e2 0xbc00580fc80cf 0x21406240fd81b6) (w 0x18bc032827b04fa 0x1a440a081ab0fee 0x145c37a86f70de6 0x8742ce813f0aba))) (q (q (w 0x19244c88628818b 0x97c19c885a81ff 0x167409f8517016e 0x31408781178152) (w 0x7ca062c00b005e 0x1e0c3e4405d80ba 0x43e189856d0266 0x314068c0d10282)) (q (w 0x18b208dc0db01a6 0xb72093c6c1065e 0x1a94391889500ba 0xc4c2b687030266) (w 0x1c4c05480bf002e 0x4fc2ce85170282 0x36c06980fd018a 0x1c0c15f40c58236)))) (q (q (q (w 0x134381873e8237 0x19c2fb404d818a 0x177c35687270dfe 0x18cc1cd877b0e3a) (w 0x2d4054805d0ca6 0x13436282af017a 0x4fc00b856d0a2e 0x1c742ef83130b3a)) (q (w 0x3f406287270d5a 0x362026c0d301b6 0x145c0a0835d00b2 0x166099859d0aba) (w 0xd7c06e81650771 0x832033c8c70002 0x35c31787f70aa2 0xfa40338116818b))) (q (q (w 0x19a02cc0590e82 0x13c06880dd02ce 0xd7c45d8095077e 0x19e02c80d0809f) (w 0x20441df82cb05c5 0x16c2ce85a305fa 0x31439940d18152 0x19c06887030d4a)) (q (w 0x50402780a9017e 0x1642ce813f0a2e 0xce4319404f8466 0x504037825f0dfe) (w 0x37404a86ae80b3 0x6000835f1176 0x194c02e89910c65 0x405480b7017e))))))) (q (q (q (q (q (q (w 0x50400b805901ea 0x167409f856d0a2e 0x1d1439386ad0626 0xbc0058045009e) (w 0x1b52000c04d01b6 0x31c05480f90c06 0x2c36c86d10d62 0xbdc1f44045805e)) (q (w 0xe6c11588dd0592 0x2d40548651009f 0x23da02cc6c3018e 0x2fc35d868900ba) (w 0x17605481210b66 0xbdc21d80e10591 0xac41f483bf04f2 0x16402e835f0456))) (q (q (w 0xbc0268133008a 0x50400b83130ada 0x409f859d0a2e 0x194a022c0db0016) (w 0x31c05a80a9009e 0x409f80450d8a 0x13406d802f0016 0x67c17f83b48003)) (q (w 0x17841b240018002 0x137a017c3130ada 0x288a022c3f507e6 0x4cc026c5c71322) (w 0x972005c00b0002 0x53c0a2404f895a 0x14a02cc0010266 0x1641ab81330c06)))) (q (q (q (w 0x98a000c0010016 0x65c38880eb026a 0x16618e88a68017 0x209a02ec1f50569) (w 0x206c24a406783c2 0x2de2bb8730812b 0x18fa05fc39905ad 0x4dc12b40c5806a)) (q (w 0x34e17b88a681a3 0x124c247837106a5 0x36e0af82e881b3 0x30c05e809d05a9) (w 0xcac073409d818e 0x81c0fe806081bb 0x144c156823d00d6 0xb4c03040e188b6))) (q (q (w 0x105410381fd01ba 0x60c473823d1132 0x1ac4368868d0d9e 0x116c2dd85130da6) (w 0x3d60c1823a81bb 0xf40dd807f109d 0x30c09d81a70bae 0x156c07a40f9817a)) (q (w 0x1b240f7861c81eb 0x2943c940fd8da2 0x3cc47d40a58192 0xa3c18b40f38f26) (w 0x207c41080db0192 0x10bc0c182cf075e 0x116c2dd874d0ab6 0x4be26886d8822f))))) (q (q (q (q (w 0x4d63da835d0bad 0x1b6436484110ef9 0xbb209cc6d50da2 0xb4c40380db0352) (w 0x10443ee877d02aa 0x60c410845b0b76 0x1be20a2c74d0ab6 0x7bc318414982e6)) (q (w 0x16440a481450dfa 0x31436c41458b3a 0x1c42054c0a9018b 0x1e4c1f34149832e) (w 0x230c1e8415587ba 0x4be31f812f0f3e 0x127c1c583450935 0x146c26780bb03f2))) (q (q (w 0x168c18985ed0c46 0x1a020b0c64b0b3a 0x36c1d741658c06 0x116c2ad85bb1042) (w 0x16c0d340db8e9a 0x51e0758259028e 0x142c14681e30d4d 0x12b411b823b010a)) (q (w 0x1354290855b0832 0x1b440c1874d0ed6 0x7ea0b3c68d0d9e 0x2ac0648173828e) (w 0x156c0c182370476 0x61e35381e70e9a 0x79c0b941898502 0x1a9c11b80ab0192)))) (q (q (q (w 0x5ce3a6855b0476 0xb6433e809102c9 0x254a0b2c0010ce2 0x180c33e418b8676) (w 0xd044b88056831b 0x5940c68681038b 0x1ee43d241658002 0x17d413a83b105e6)) (q (w 0x71e01483130ada 0x81405487ad0271 0x1ea0e6c45b0b76 0x264403d41db8f5a) (w 0x8cc0ed8139028a 0x156c049845b0b76 0x60c11b81cd0e9a 0x71c0a48197085e))) (q (q (w 0x13a203dc74d0ab6 0x1cac181827911de 0x4e6189856d00f6 0x52e04a83eb0295) (w 0x1cc209cc13908be 0x1ec368872b149a 0x1ee09c83130ada 0x60c03d89c90725)) (q (w 0x5243a6855b0126 0xcd403d4093838e 0x76e0b386da839b 0x94c06d86f3030d) (w 0x76c0a382710352 0x2ac0648093039a 0x1d342ad82370476 0x5240b2842f0306)))))) (q (q (q (q (q (w 0x18a2049c139038e 0x1a9c06dc1eb0682 0x1b440a3c7310502 0x1ee03d81390126) (w 0x1f4c3d589e30289 0x52437d844b10aa 0x10bc11981ed056a 0x15b439e872f0db2)) (q (w 0x24e03d83130bb2 0x15b40498a4d0e89 0x1ec39e86d90626 0x10bc2fc814a8127) (w 0x5cc0a4413988ee 0x4e43a282810f72 0x8cc50483130ada 0x1c9400086850db2))) (q (q (w 0x1ee049807b0e5e 0x24e1f588871231 0x123a09cc2330551 0x4020a2c3f507de) (w 0x56c0de81af010a 0x8dc11d8039002e 0x60c2eb877f1392 0x9ec0bd84ae8073)) (q (w 0x1a74102827d1392 0x7b418180390da2 0x7b401c83028297 0xb9c2b2844082cb) (w 0x1b4436482cf0642 0x15a0d4c96f0292 0x71e1d4887f067a 0x736258807310fd)))) (q (q (q (w 0x8cc1da87030219 0x6a20edc74d0ab6 0xfac03d859d0b22 0x5140a541a983b6) (w 0x6a4086814b840a 0x1364264842f0466 0x156c2a583130ada 0x1ec22d85e70e9a)) (q (w 0x1cfa086c07b039a 0x152c189856d0296 0x116c2f3874d0ab6 0x2ac060811c8353) (w 0x7a628c855b0292 0x19c40a787810c39 0x5241d1868683df 0x65c3e7887e83e7))) (q (q (w 0x1e0404f844483eb 0x7ee086809a813f 0x14c0f781b30295 0xc4c2b684c9085e) (w 0x179c3a6855b0a96 0x52e0fd807b08b6 0x1b520d9c3a90c7d 0xc4c2b686d102ca)) (q (w 0x7fe3a6855b0a96 0x56c07581e90b41 0x6a414085770c02 0x52c0ff8205028a) (w 0x1d3422d85e703f6 0x43403d84c9085e 0x52e4b7807a821b 0x3f20d4c3a900ad))))) (q (q (q (q (w 0x52c0a486d50f02 0x192207ec07b03f6 0x8e41d48643022e 0x52c07e87811076) (w 0x4340fd81490466 0x60c4e440fd80f6 0x45e19f83a6821b 0x52e36883af0d91)) (q (w 0x1ee03d898d01f9 0x1f5207ec4d50d0d 0x5a40eb807f006e 0x9ec4e484a7015a) (w 0x156c06480c104fa 0x1d342d081490d4e 0x19ec38181ed040a 0x7ee34086710cd6))) (q (q (w 0x9d207bc0f70db1 0x7fe189856d0c76 0x13c42cd85810e2d 0x8cc1c884fd027a) (w 0x7fc311824d0bea 0x1ec00381fb0bea 0x2b2059c0b301ee 0x157c3ea82ab03ae)) (q (w 0x5140ac811d01d6 0x179c05580c11392 0x116c2d0855b0a32 0x2b610281490e9a) (w 0x65c05484fd063d 0xf9208ec0b301ef 0x1dc2ad85190696 0x2b408e413d8502)))) (q (q (q (w 0x2cc03d800703f6 0x1e9208ec2ff0167 0x11e43dc8159925e 0x1ee41b1874483f7) (w 0x474189856d03f6 0x60411e411d8166 0x129c42e41fb8192 0x14940818125025a)) (q (w 0x68c0fd807900fe 0x157c12d811902b6 0xd4424f89f504f2 0x5142498155091e) (w 0x116c2ad85190bce 0x5241fb842f0e9a 0x25604a83dd040a 0x25207bc0f70239))) (q (q (w 0x474059807b000e 0x4f4343409581ee 0x254059c74d015a 0x3dc08e807b000e) (w 0x3de1138050812b 0x1442b780d3127d 0x1ec1f38007039e 0x10a44514007812a)) (q (w 0x40e0f6847c812b 0x46622d85e70541 0x119c43f846509c5 0x4962b28828823b) (w 0x219410a88310271 0x496003812510fe 0x4943f582f710fd 0x21fc0034125800e)))))))) (q (q (q (q (q (q (w 0x68e1ce8006825b 0x4941ee81190c45 0x4b423284e5093e 0x4660d18007023a) (w 0x1a08ec9190c45 0x230c192412592de 0x46404d412d83ba 0x1ff20d1c007131a)) (q (w 0x68404f81550f02 0x116c0f985770bce 0x7bc0fa820500f6 0x4940d18149000e) (w 0x9140d9409f8232 0x27c09980b30f02 0x26340d180070232 0x34c0e4409f800e))) (q (q (w 0x1441ce8075012a 0x1ec00383e7020e 0x27c1f38059013e 0xc4395400780f6) (w 0x25bc3d680c48063 0x1c0c39940598292 0x27e381872a80f7 0x18424982230d55)) (q (w 0x32406089d5070e 0x3740c18567082a 0x20dc47386d30daa 0x152c11986cf0da2) (w 0x116c2f385bb0e9a 0x59439440c5800e 0x152c189856d0e66 0x34e003874d0ab6)))) (q (q (q (w 0x5c407581e90fb1 0x6ac476810d0b4a 0x314102814501a6 0x152c11981db0292) (w 0x116c2f3874d0ab6 0x6ac08680b6818b 0x22fc46a40b7840a 0x30421880a481a7)) (q (w 0x1f542d286830082 0x281c3c9859d07fa 0x116c2f38149069a 0x2960ad81708083) (w 0x1cca050c0a109d1 0x20ec23d40dd8f06 0x1c0c332873d0262 0x43616f827904fe))) (q (q (w 0x4c438b834f00e1 0x9fc33280a112de 0x6ac2d7870304f2 0x16742c8810d00f6) (w 0x1c61da8205000e 0x1ee39985b10e71 0x6ac2bb87830e7d 0xed4102807100f6)) (q (w 0x1c600383130ada 0x264405d85310151 0x1b24459861d06ee 0x1b4c04080590d9a) (w 0x65c2ce85a30b22 0x16600380710292 0x9f4060817b023d 0xdc2d289d504f6))))) (q (q (q (q (w 0x1c540798040806f 0x1060a4845b0bce 0x23b42d780370f19 0x7b404080410356) (w 0x116c2f381450a96 0x1d342ad820503f6 0x1a0201bc149000e 0x3ac15580d103d2)) (q (w 0x1ccc47685af0b4a 0x1641028145006e 0x152c06283f7014a 0x1c22d85e70e9a) (w 0x12ec36d403780e2 0xc4c2ec86d30daa 0x286a020c007006e 0xdc00383130ada))) (q (q (w 0x7a434340598082 0x102c2d280eb01a2 0x1c402c88ed0b5e 0x1d342a580a5006e) (w 0x179c0208205028a 0x1c402082e108b6 0xde3a6855b0a32 0x1a9a020c19b0db5)) (q (w 0x1b540f680598702 0x1b4c36a81ed0082 0x60411d4041800e 0xad44f1883a80e3) (w 0xdc3c783130ada 0x25a03dc09b000e 0xdcc42f88ff02d6 0xfdc0f884f71286)))) (q (q (q (w 0x243c140804f09c2 0x19ec343818d0ba6 0x1a14340867f0cd6 0x1f342e480410002) (w 0xc4c2f6856d08da 0x55c329404f800e 0x42c1a140818c66 0x3ec114830304f2)) (q (w 0x1c189856d006e 0x101c3d6834e812f 0x25c4f1883b08b2 0x10401b80070f1e) (w 0x20c20d409780f6 0xec07480990b42 0x14242db81770e32 0x275400c817b0a22))) (q (q (w 0x1c9c45588430f1a 0xf9450d827b04fa 0x10401b81ed0606 0x152c05283130ada) (w 0x6600380970e9a 0xa0c07480c900e1 0x79c4be853502ee 0x15dc0c387f703c6)) (q (w 0x1f2c140840b050a 0x64391873f0e66 0x156c0208037009e 0x1d342a580a50a32) (w 0x1c03d8149012e 0x102c3c0883a806f 0x25c01b80190e7e 0x9e417540198082)))))) (q (q (q (q (q (w 0x7e40b6403785be 0x9e422585af13fa 0x18c2020c4e909ca 0x4aa027c1eb0682) (w 0x3ac333888106fa 0xb7c476827904fe 0xa439b86d90032 0xa600c8037000e)) (q (w 0x25c41a082450c7d 0x25c40208160806f 0x148424f846d0b92 0xdc0cb8007015a) (w 0x1c600c81390052 0x2b44b88a250081 0x11b403885c90e6e 0x4e40148197006e))) (q (q (w 0xa42014c019000e 0x2404211403783fa 0x7040f380368083 0x156c16f8193046e) (w 0x78c3bf40378e9a 0x66426b4071834a 0x1ee212840913a2 0xa404bc98d0031)) (q (w 0x76405b831f0053 0x1d342ad83130ada 0x8ba04cc0070052 0x15b415881930516) (w 0x1c422d85bb0626 0x1b4436d81830137 0x1a3436786d3106e 0x1d342a5801908ee)))) (q (q (q (w 0x1ce2050c0070052 0x284054c0b7027a 0x1d342ad80990992 0x52a04cc0070052) (w 0x16ec00c8837066a 0x2640a4800708b6 0xa43a6855b0152 0x59c36c4099800e)) (q (w 0x1cb2050c0290db6 0x8dc11d828b03ce 0xc4c2b682b10326 0x1c4054c74d0ab6) (w 0x1b4c36886db0306 0x152c04c868d0d9e 0x26600380290e9a 0xcd44be82b90dfd))) (q (q (w 0xac411b827b0406 0x1cc44218183034e 0x67c0d586ad0e4e 0xc4c2b6801903b2) (w 0xa43a6855b0a96 0x5ca04cc099000e 0x1cc442181830556 0x62056c1490e4e)) (q (w 0x1ce205bc099038a 0x5ca05dc7210312 0x2ec0568281008a 0x17f40a381490306) (w 0x2843a6854b0626 0x26400380290032 0xbca04bc097016e 0xc4c2b686d9125e))))) (q (q (q (q (w 0x5643a240998032 0xc4c2b680990f72 0x58204cc0290032 0x4ba050c19712e2) (w 0xc4c2f6809712e2 0x16742d1874d0ab6 0x25e04c81490032 0xa44b883410101)) (q (w 0xb42040c0190132 0x18941428089050e 0xe0c0d587f70b5e 0x284310861706da) (w 0x7ac19a83411102 0x20414083e5008a 0x15b400080970166 0x1d3428c83130bfa))) (q (q (w 0x2640a4859d0b22 0x1e00c80070052 0x1b643a2804f0815 0x263400c8029000e) (w 0x1c0c36040078032 0xa600380630033 0xa415380010791 0x116003807c8053)) (q (w 0x12a027c0070589 0x246405f82f50c8a 0x20630186848097 0x1d3434087811009) (w 0x1140148703054e 0x7b402c85d28053 0xa9c00083130ada 0x166003802900c6)))) (q (q (q (w 0xa4031800113c9 0x6a4003c059000e 0x13c00387810052 0xa64b880078052) (w 0x1852027c341000d 0x402780598762 0xa41a080568003 0x1a000c001000e)) (q (w 0x1141538001131a 0x2003c2510003 0xa5400040298426 0x13e1498000808b) (w 0x2044c5dd0001 0x9dc00040978222 0x28600381ae8133 0x2056c0070415))) (q (q (w 0xa9400040b38546 0x2ee1398000816f 0x2062c2650001 0x99c00040c984da) (w 0x3a60038a2881a3 0xa42079c8bd0001 0x6d400040fb800e 0x43623180008217)) (q (w 0x2088c7df0001 0x8640004119896a 0x4ae4668000824b 0x2089c0070225) (w 0x4a4000412f8e8e 0x600480008253 0x3e2004c00703ed 0xf9800e)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,131955824672880),(1,8671010155020405497970),(2,1805962143481282566),(3,59),(4,11807294338350325170194),(5,1540351471298797595),(6,517972787999858726),(7,113810057920545),(8,129207314800754),(9,13892829217),(10,53174921293819925693719580242392301578),(12,131953609588768),(13,517972787932028935),(15,981902925864427635),(16,127008760782983),(17,7383693401798483610300884095459404),(18,1058472920454586482),(19,1117025212631547920),(20,12148170866),(21,14429650968),(22,517972787932479526),(23,309521583516890365980823404559),(24,8855491124144945102947),(25,1121528263039909912),(26,544998782669348889),(27,2515303547287128330429838141947932),(28,767614102499545250082788401200),(32,2434166482744992814041768730624034),(33,12214755382),(34,16980091061),(35,1040418382992457758),(36,127248593081348227099713558),(37,626472924181683594133886976134),(38,1035914782559182879),(39,12685058205),(40,129208120197234),(41,131951999451169),(42,923341288241315985),(43,86871620321313),(44,86871082532894),(46,175929444081696),(48,32342455257716895141478406),(49,12214255649),(51,1121528813870309425),(56,1360145918250639405),(57,139104597401805),(58,9298240006267967594703),(59,3547457),(60,1787947744971800582),(61,1121528813870399670),(62,1490998),(63,1823976541990764550),(64,1116979576590622750),(68,98415552807026),(71,1841990940500246534),(72,139104396075040),(73,76473745627646373356232819),(74,9187519004480456212649),(75,14698127515),(76,103366039781530),(77,3367582686102276395203274163834859742032052256),(78,193140409412957761349448032266),(79,131956831207456),(80,1342130966025822218),(81,10604478497),(82,20268843043),(83,14942272545964605792262),(84,2535583481010701430096534398320672),(86,1378131176279400466),(88,31133529438102815655477258),(89,183),(91,159),(93,1400987),(95,1121523315238363278),(98,1548459),(100,12684976283),(101,14942200488369695350790),(102,819738698756382743),(103,16106528792),(104,139103993290957),(105,626472924366164547869358022771),(106,50180385232885341968700090921890496518),(107,1823976542863245327),(108,916177787546131378791088799762),(109,132506587021361),(110,1441283837858234400),(112,19109822904840388575423500195379535894),(114,14351814606019314769930),(115,2515303549404408924402198767779874),(116,11143175551486863441958),(119,132506587021336),(120,50033080918045),(121,139103388999794),(122,238051180077078),(123,139103993389170),(124,32040334496783530580992023),(125,307039355139001662269479469084),(126,1134993975637073950),(127,126450682494992),(128,1346594981489491974),(129,202317723697256),(130,2535600816102105216254874847871010),(131,1139547610694869106),(132,139104396075215),(133,129207784521867),(134,132506923581613),(135,1080977162414317583),(136,1794205),(137,16322417255883433553510406),(138,3691298838),(139,136905372147857),(140,1139514620178006049),(141,9150666038282174070815),(142,16711778390),(143,247603725516224686323537100806),(144,963870386419859479),(145,108203325485551235583762470),(146,124259243548786),(147,8855256872087497924624),(148,16979828889),(149,16980541597),(150,100956448811631300242178062),(151,129207314784413),(154,72543149947084031692038174),(159,17594266632214),(160,1288047087694594062),(161,1116979572227964958),(164,704545),(168,129207784546474),(169,1080990366620844054),(177,1058472920454709362),(178,792375328036014906303717367863),(180,14905419600110310195234),(183,129207314841803),(190,8671010166567827783815),(191,13208413748962376736809),(197,16980517099),(200,7302553858654636807934968194465862),(201,393248),(203,1761313),(205,68727060914224),(206,10551893424771143295001),(211,56628540162062),(216,47832447057951),(219,16174530575),(220,335904),(223,129207314800774),(225,9335169526511544483992),(227,16711401505),(228,9187537018878160076914),(229,3357699275819103510550),(230,139104932946034),(231,1058472916629209118),(242,1121514515318685720),(260,9335169526508389900403),(263,76171514199766513923932342),(270,139104396075122),(276,139103926083698),(280,16711360598),(287,968387732626915470),(291,139104932561077),(292,70730683554865774146175009),(293,11437499269896189689875),(295,927828394321231905),(303,1288047087694594065),(308,21476384800),(311,86871082917903),(321,58830448975883),(327,886458763679773548575596142614),(332,69520835398051855727861782),(333,1121520566727778418),(342,17594266599438),(344,21475328032),(345,20267163662),(346,21475229728),(347,131955220398112),(348,1751943688038268943),(349,9150666050928169631776),(351,74962256185607575356833823),(358,3209981187697836023822),(362,12027664488512367419398),(367,491552),(375,12175256455500821782538),(381,1040445322906222615),(389,1058472920723677298),(393,413),(398,132506923581645),(401,183623744045070),(403,517963990765592607),(404,1396179110094872614),(420,1085447230024065055),(430,113260302041103),(432,1085487363003785247),(435,1010267275345448851108805279782),(437,9335169526508390097011),(439,2028471242300489109506482273075206),(444,927841589400092687),(445,1693419988130259017),(447,1085480765128712223),(450,508936997013020697),(453,188022327492630),(455,1540278906820018198),(458,2028377149487147582856308617043978),(467,16711778457),(472,262161),(483,391843406298734606),(484,131951998795806),(492,1035914782559182865),(496,194620672491619),(499,129208120270962),(501,15436898419),(502,15705333875),(509,1085496718316494962),(510,3514715),(518,8486213926214093299735),(543,1080990366620844071),(557,420),(563,139103993348269),(564,2914833282518483197974),(565,517973337956999210),(566,416),(569,9298244509318241452204),(572,1441290985154633760),(573,8120565792),(575,202317723697200),(605,202318529044587),(606,711652309847171095),(607,487304290122605574901487157182466651111458),(608,98968060395688),(609,9335169523759611019379),(610,216190376380383246),(613,206716307144808),(615,25233924212),(618,8389599347),(622,563016481593065532),(623,1711436585663037500),(632,8855256894083166822423),(639,139104395829436),(644,14315123789751604543522),(649,3449143),(651,3514655),(653,47832447205401),(659,3383583),(663,3547423),(665,204817),(666,3187043),(667,3186987),(675,409868250168680467),(676,3800421135786149543950),(677,3547439),(678,3186995),(681,3383607),(682,98967590625448),(685,3547447),(686,43432857034778),(691,1612345298024710199),(692,9150404784419448447030),(698,1504258906229694478),(702,3318099),(704,1540294300586926102),(712,3514703),(718,428),(720,3691397142),(721,3514711),(729,10551929453568162258970),(732,13245325261404917006384),(734,3481959),(737,129207314800794),(738,15053083657681976754216),(739,1035907085977788447),(740,3416427),(741,9187564043226314358990),(742,3481963),(743,1062978719844040911),(746,1139539913509339343),(747,56628540211214),(752,1441220608355901472),(754,3416435),(755,3449203),(756,2080555025),(757,10551929453568162258958),(761,29922832695026112912244742),(762,8121098272),(767,8486430102296889712670),(774,235851083202582),(780,4243233078744013463607),(785,1753174),(816,43432857034774),(833,12765664862997775466522),(843,29058531360),(847,124259109585010),(851,491568),(859,132501755330590),(869,9150638968851158327395),(897,925728),(902,4026925088),(905,1761487),(908,58830449360938),(932,170436315242534),(934,432),(937,3449209),(940,29058400273),(943,113648177664750485859344414),(945,13873068562593222631478),(946,56630687948822),(950,3221569574),(954,13577884589029197217822),(956,36574175471421786570489870),(959,1360143716006101034),(960,2039953),(961,21475762208),(962,138554572242993),(972,13208386729564038815799),(974,1794202),(976,927828394858102817),(980,810742502202261534),(982,1695897),(983,14430077081),(985,3481903),(989,175929444237344),(991,7261716728910819203424703360581662),(995,355814609279770649),(996,1080977170870697999),(1005,188030649032726),(1008,63228026216470),(1009,8633787858466026315806),(1010,569514684466248488864689815566),(1014,424),(1017,1504261105521385486),(1025,9298275992726473170974),(1031,129207784136843),(1036,1139543212648317098),(1052,8634112154473641828406),(1053,16107307057),(1056,1761484),(1061,233649442471950),(1064,85214298890254),(1065,17044175241230),(1067,108203325485551235583762487),(1068,1080950781652107297),(1070,549957784193497929607120731413282958934050),(1071,37783396502000237560561704),(1073,132500815093791),(1076,819734300642762767),(1083,175930249314333),(1086,1671321),(1089,1040449725517127830),(1090,1080950781652107279),(1091,1139539913509298381),(1094,66528037625888),(1097,1116979579208007713),(1102,9150666051479267893455),(1103,8671014676764995207282),(1107,129208120082546),(1122,129207314866290),(1128,9298240006267967471818),(1136,139102516641906),(1137,139104396075189),(1144,115460667285618),(1148,916177787583101432530488442964),(1150,1085496717980950733),(1163,1085496717980852429),(1164,16711868620),(1175,175929980878865),(1186,13651153627726985224245),(1192,16174973135),(1193,139104396075212),(1200,1941716),(1208,1974425),(1214,1747451634491203618),(1217,1819509228529131554),(1222,2040049),(1224,1253521),(1231,13355929156955920539687),(1244,8523413693780991590534),(1245,1058470171944542378),(1246,1035941176207327271),(1249,11031603344631304355874),(1253,1040449725315334286),(1258,166033839439910),(1265,1736849),(1271,1121528814205984944),(1272,16980517037),(1282,1035926881885814886),(1284,1117019163639873575),(1287,1396163716931960863),(1297,1035914785915191329),(1305,15772377295),(1306,1085496717511073962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2a201bc007006d 0x20e42494007800e 0x21605e8085010e 0x20e436285690919) (w 0x2a6365872e810f 0x39404e85c10321 0x1a1c43b86548263 0x5244c882988267)) (q (w 0x93c3b285c68273 0x18c0a480c70272 0x44608880a28273 0x145c0a08017027d) (w 0x10342d0413d8b3a 0x51622d8513046e 0xf2438182bf0575 0x1a0421f8a0e828f))) (q (q (w 0xab407c81408297 0x5340b280fe81f3 0x19f20aac063029e 0x1ecc289815502ca) (w 0xc4c3f6845b0ada 0x31c024415580c6 0x215c34241578292 0x52c0aa81570cfa)) (q (w 0x1fb422d85bd0a26 0x51c0a480630f3a 0x55e0fc8098828f 0x270c074415984f2) (w 0x596507862282c3 0x1f2444381679232 0x116c28b851301f2 0x1a940a383eb0b3a)))) (q (q (q (w 0x10fc39586c10d02 0x1820b5c42f0e06 0x79c04280c30512 0xdc0c9815305be) (w 0x11b401685e501ce 0x1cac21f816b0e66 0x1a9439186810d82 0x3a201bc4d90e06)) (q (w 0x14f44c1870d051a 0xb9c2a3807901ae 0x1d4199871711a2 0x3e43e4806b00ca) (w 0xec4316873f085e 0x1ecc39186810d4a 0x26c399416b8fda 0x144c194816b0062))) (q (q (w 0x1fb422d85170f66 0x1cac39f843f0b3a 0x1c0c35287230d82 0x51c26483eb006e) (w 0x26e0a381c7006f 0x206422f80c50985 0x51e04d83eb018b 0x75415680b501fd)) (q (w 0x28240c1892f08f6 0x35a0b5c3130ada 0x260c0b6c237040e 0x1a420b8c6a10e42) (w 0xfc417380e7065a 0xb400687190596 0x16c037817107be 0x1fb43d981a70efe))))) (q (q (q (q (w 0x5c622d85130652 0x79c00683f100c1 0x175c07c80850186 0x179c2ce8517055a) (w 0x56c22d85130652 0x5ce0e9819282b7 0x5c60b8815b82b6 0x30c03080d703bd)) (q (w 0x63c11d82071306 0x1ca4502823708f6 0x5c434e871f0e5e 0x13644f8816b0652) (w 0x116c28987ed0f66 0x112c13484c282d7 0x5de189856d08d6 0x123a0c3c1d10d2d))) (q (q (w 0x14251854f0012 0xab4042801d00c2 0x179c189856d03a6 0x1afc0d6868908b6) (w 0x61c1ff84190806 0x16f441c874d0d76 0x5dc34b86bd0fda 0x5ac35e86c30d7e)) (q (w 0x6840ab40098e9a 0x60c0bb823704f2 0x19f4337867f05be 0x51c22d85130012) (w 0xc744a940098136 0x18ac19c86f6828f 0x1a4419c861682af 0x1e6401683f101ce)))) (q (q (q (w 0x69c037805f02ae 0x16f40c1815b0306 0x8c432441578fda 0x19843e380c702b7) (w 0x1d6431483390dea 0x10c3a684d902ae 0x2426481470d6e 0x25f2004c09b07d6)) (q (w 0xca411d806501ca 0x1ab4393847b01f2 0x144c2ce85170e8a 0x3e20a3c18308b6) (w 0x1ecc2ce85170566 0x9a404c40f98fda 0xba0abc5550982 0x100420183f102be))) (q (q (w 0x2ac05e823f0596 0x16c0c187ed0b7a 0x60c21780f90476 0x8ea0afc45b0a26) (w 0xca423d897d01ca 0x116c28986f30d22 0x5920b5c06500de 0x116c289816b02be)) (q (w 0x3e400481470306 0x9c37e415f885e 0x3e4037805f02be 0x1cc2013c09b085e) (w 0x9c0afc72f09aa 0x17b426740278012 0xce415c867482cb 0x5de04c81a1034e)))))) (q (q (q (q (q (w 0x142411b81f9040e 0x185413c828b0a26 0xb7c0c7845b03c6 0x1ea40c1847b0762) (w 0x19ec33e86850d0e 0x43400480270cd6 0x132a013c3eb0136 0x2820c3c6c307f2)) (q (w 0x123c0c381df007a 0x25f429b854d015a 0x50434b808303c6 0x1aec344842f055a) (w 0x17b42ce85170e9a 0x179c3f687b30626 0xce41bc408388b6 0x15b430d85e10106))) (q (q (w 0x1b0c2b483130762 0x9c35e866f0d8a 0x382013c0090136 0x39c0d681a5072a) (w 0x1ce41ef802d02fe 0x1fb42de86ad0e4e 0x116c28981830652 0x5fc1f881688107)) (q (w 0x6941ef879900fe 0x3e404280c3035a 0x1ecc15682b3034e 0xca42f387ed0b7a) (w 0x2b622d85130306 0x6540d6808f06cd 0x175c0d380850186 0xffc22d85e7055a)))) (q (q (q (w 0x3863f685bd0306 0x21401783f10995 0x116c2f383130bda 0x8dc0ae80ad0942) (w 0x116c28980830476 0xce437e40838306 0xec4070863100de 0x20c35480a90e6e)) (q (w 0x12840b2408388ee 0x20c39787310153 0xec08f40ad8626 0x11ac38c801b08a6) (w 0x7411d401b834e 0x81c00d80610077 0x5fc2b3848f0652 0x19fc34387e30306))) (q (q (w 0x19ec33e88030d0a 0x1fb42de80ad0cd6 0x6e22d85e70a26 0x137426f830f06dd) (w 0x23604681130442 0x2340c2801d0059 0x145c15681410506 0x179c24785fd0b3a)) (q (w 0xc4c2f6837b08b6 0x2b619a8378811b 0x1b0c2b486bf011a 0x19bc04386c51072) (w 0x6c34486bb0d7a 0x26c013845b0bce 0x31c08e40278012 0x144c0c1823d0227))))) (q (q (q (q (w 0x283c16a411d88b6 0x60c2b383ff05ca 0x116c2898166823f 0x2d40ad41678306) (w 0x167428b82ad0bd6 0x61619c862882b7 0x61e037805f0dea 0x9c18e816702b6)) (q (w 0x19d20b3c3eb0136 0xb9c1918189866a 0x19f40d381a10892 0x59c2ce8591036e) (w 0x3820b3c3eb0136 0x1ecc15980f907be 0xce431540e18fda 0x23c2c3811f07be))) (q (q (w 0xb1c08e815d040e 0x144c3f685bd12a2 0x194037806b08b6 0x4c411d411d80be) (w 0xf7c3cc802d05ca 0x47437b86f30d22 0x60c070806f00ca 0x1fb42de84c908ee)) (q (w 0x56c08ec45b0a26 0x10208fc11d030e 0x175c0d38195034a 0xb944a281b70083) (w 0x1a1c3f187990ace 0x19ac33d867d0cfe 0x116c2de85e7023e 0x2423b81670fda)))) (q (q (q (w 0x2604d80270992 0x9e1d883410c35 0xb940ca808f0b89 0xb400681dd003a) (w 0xde419c8868801b 0x26c0048026811f 0x52406381148013 0x47e03180278306)) (q (w 0x53407741318012 0x2404d813101df 0x47e08f80ee8263 0xfac34280c501f9) (w 0x18640c440c5931a 0x19f4062815d8cfe 0x240a480630262 0x1c9406a40098136))) (q (q (w 0x1e0c395409b814a 0x276172809c818b 0x1fb2098c1830ed9 0x29c06c41679096) (w 0x17ac0a080bd046a 0x15f40c081d5055a 0x116c2f3859d0a2e 0x35c072824a81b3)) (q (w 0x144c06c81df00ca 0xf843f6845b0f66 0x64c4c1897d0a6a 0x1a742178009043e) (w 0xab206cc67d0e3e 0x192405a819303a6 0x3640d08151074e 0x28206cc67d07d6))))))) (q (q (q (q (q (q (w 0x57a01ec03d0202 0xdc00488e301b2 0x10bc0db80f881b3 0x92a080c03701b2) (w 0x5640a2415f817a 0xfac0a883a705be 0x2bc0f28622828b 0xae4103823d0182)) (q (w 0x6840d383390cea 0x7ac4be8615028a 0xdc004821f0326 0x36422d85130306) (w 0x2be080867b0cd6 0x7e410381770c29 0x8dc497804f12fa 0x2bc34281330286))) (q (q (w 0x87c080866b0cf6 0x15b40c180370012 0x36422d85130626 0x13e01b800911c6) (w 0x1f2057c53f01d1 0x5ec1ca404f809e 0x77415681a5035a 0x3063f687b302ce)) (q (w 0x56c06cc1d502d9 0x87c00d81931306 0x116c28980370012 0x13c33e871f0d3a) (w 0x87c0c380c081d3 0xac2060c71f0d3a 0x50407280ed01f6 0x79c0f180d9055a)))) (q (q (q (w 0x1364060898312fa 0x1c7c33e872901d2 0xdc004821f0d3a 0xc4c2b6859d0a2e) (w 0x306027845b0a26 0x17cc1ff840f08e5 0x1ac03281e703c6 0x87c0ba815f01c2)) (q (w 0x144c3f685bd08ee 0x3660f0818308b6 0x1f8c0f381e3097d 0x64c06c866b0cf6) (w 0x2410f801b0992 0x1fb42de803708ee 0x6e0608183009e 0x4c40d087490131))) (q (q (w 0x1140c1845b0a26 0x81c00e806081b3 0xb411b823b01ce 0x5c4335867b0cfe) (w 0x6c26c80d903ce 0x2410f80c10306 0x6e027845b0a26 0x6b40d280850161)) (q (w 0x1ecc0b381dd055a 0x30622d85e70fda 0x132400681e30161 0x1aec3448477043e) (w 0x21c2b4808c801b 0x214141800d0d86 0x2b415681410182 0x167428b821f0d8a))))) (q (q (q (q (w 0x116c2f387ed0f66 0x19bc35e86bb0d12 0x302006c6bf1072 0x1af435d821f011e) (w 0x100a043c6bf0cde 0xa0c03f80b1003a 0x145c1568141010a 0x179c3f685bd0b3a)) (q (w 0x39c201408588b6 0x260c04281d503a6 0x3426c808703c6 0x1af433788390d7e) (w 0x16f400d86890d76 0x87c01b804f0fda 0x1a0c1b0400d8012 0x11241bf82e70b86))) (q (q (w 0x68409b806f07fa 0x3bc09885d70b3a 0x1a9a00dc14907d6 0x116c3d985130072) (w 0x18c00d867d0fda 0xd2200dc00d085e 0x218c07785d700de 0xdc0ae867c806f)) (q (w 0x34031801b0292 0xde08f800c8037 0x8ec01cc9910241 0x7ac22d86150a26) (w 0x65c01b867d0306 0x6e00d800d00c6 0x14a01bc04d0cf9 0x34217801b02aa)))) (q (q (q (w 0x9c01b800c809b 0x1a1a013c00d00c6 0x14c013867f0976 0x13400d83130bb2) (w 0x57c03f4027801a 0x10540b482d30d0a 0x6b409180a507e2 0x27543cc8071005a)) (q (w 0x91c0c1814b02aa 0x144c0138045006e 0x1fb422d87b30b7a 0x340a480630036) (w 0x2144004c009043e 0x3402f8184801b 0x24075855d0dea 0x189c0178630801b))) (q (q (w 0x51c19c805f0c2e 0x10bc07c89170226 0x1bf200dc13f017a 0x190c348802f0742) (w 0x188c00d86ff0de6 0x4fc06380b5017a 0x3ac2ae800d01f2 0x361f5842f0012)) (q (w 0x19e434188410c45 0x3ac22489bb05ce 0x6e1f589170012 0x4c40f583390c29) (w 0x6e33e801b0342 0x112418280970265 0x203c0d381a102a2 0xc4c2b683eb0012)))))) (q (q (q (q (q (w 0x19f42ce83fd0036 0xa3c1c74027801a 0xbc4c884bc805f 0xbe33a867d0bfe) (w 0xfac05d81511231 0x8dc103807e806f 0x188c01b81431306 0x9bc034806d005e)) (q (w 0xca400d8675004e 0x168c1fe85bd0a26 0x60c2ce87ed08b6 0x34335867b0cfa) (w 0xce430d400d8012 0x19bc2ae83b10d6a 0x3600480eb001a 0x6e1cc89610b9d))) (q (q (w 0x35c14681ed015d 0x51c05282df057e 0x1fb43d9842f0036 0x188c0a0813f017a) (w 0x3ac2ce85170b66 0x17406a401b8306 0x1a4419487bb03da 0x60c00d87c90de6)) (q (w 0x4f40a080bd013e 0x3ac1f5855d027e 0x15b42ce85170012 0x144c3f687b30626) (w 0x58200dc00d08b6 0x1eec0f6805d051a 0x1a1c34081830652 0x6c335867b0cfa)))) (q (q (q (w 0x1ecc189856d085e 0x3422d85130fda 0x324275400d80fa 0x6e1f5881908be) (w 0x17d40f6805d0135 0x24c15f82df0652 0x15b409e80c50306 0x144c3f687b30626)) (q (w 0x31c31180bd08b6 0x3ac006801b027e 0x6f405040278012 0x35c29f89d50f76) (w 0x9c4de87c90d22 0x1ecc05e814100ca 0x1fb409f85170ada 0x157400d859d0626))) (q (q (w 0x34217800901d6 0x1e0c23c86808037 0x3400d83130ada 0x2741ff400d8086) (w 0x16f435280310ace 0x3fa00dc1830fda 0x2d42ce851704be 0x20a013c0eb027e)) (q (w 0x240068027023a 0xbc381801a805f 0x4fc0a08065004e 0x145c00480eb0aba) (w 0x18200dc00d0b3a 0x12840bf848f040e 0x179c4a281a70082 0x60c01682e508b6))))) (q (q (q (q (w 0xec3f685bd0f32 0x116c33d866b0a26 0x10e2013c183005a 0xcd433a831b02e6) (w 0x1f8c2e68477004e 0x19fc01687ed0d0e 0x1a02013c67d0306 0x19fc34380270976)) (q (w 0x3418985d90036 0x9e073802c8037 0x3fc0c184d902e1 0x3ac09f825f016a) (w 0x9a017c74d0a5e 0x1fa018c18302e6 0x8dc11d8207003a 0xca401881dd1306))) (q (q (w 0x6b43a6855b0a96 0x19fc0c1802d004e 0xbc33e866b0cf6 0x34004801b09b2) (w 0x1e0c37c40098086 0x16cc05586231396 0x15b4037805b027e 0x363a6852f0626)) (q (w 0x72a00dc0bf1139 0xc3419682ef0596 0x172438c843505ce 0x176423f401d88da) (w 0x7f42d040278626 0x1e42c4801d0be6 0x1bc035806500b6 0x760bd81d70276)))) (q (q (q (w 0x114400e808b0715 0x168c08a81d5004e 0x1d342a580a50b3a 0x1f8438b401d8276) (w 0x188c00e82bf01a6 0x4ec02d83ed0036 0x43c06e8009001a 0xbea00ec3130ada)) (q (w 0x1d34297813f0b66 0x5ac0ea847a804f 0x8ea016c06f0dfa 0x4ec15a802f83aa) (w 0x7403d802d004e 0xc4c3a6856d0ab6 0x7602d83ed0012 0x6c010c0211371))) (q (q (w 0xec43c181268037 0xc615683130ada 0xfc2f9821f02ad 0x13ac2258435086e) (w 0x1024158842704f2 0x3ac4f8817903a2 0x23e201bc1e703c6 0x1bcc2e885950046)) (q (w 0x17cc1fa82c10586 0x6b403080e5000a 0x79c01b81df0652 0x11dc26c819303c6) (w 0xc4c2b683ed0062 0x172422d85e70ab6 0xacc06180bd08da 0x1d3429781410a96)))))))) (q (q (q (q (q (q (q (w 0x18aa002c2ad018e 0x8e32583b11322 0x8c00280211395 0x2ac05a80c70c46) (w 0x2400e83ed055a 0x1ea200ec3c9000b 0x5e4204842706d6 0x1ebc31b402187da)) (q (w 0x8dc10380610172 0x1954144802103be 0x156c2a5867b0412 0x79c4f8867f0e9a) (w 0xb7c01c827909fe 0x18541f6807b0286 0xc4c2b686b7125e 0x8e00e8009000a))) (q (q (w 0x156c01180210475 0x1ec16f82790e9a 0x2400289f107da 0x32c21b401d803a) (w 0x112c00b8983040e 0x13ac11d8329046e 0x50c13c81d503a6 0xfb4004807b05be)) (q (w 0x1d342ad867b0cd6 0x1433f846d0b92 0x10c00283c9003a 0xf2400bc091000b) (w 0x860be81be803b 0x8e00b80310039 0xca018c3c70c45 0xab405a819303da)))) (q (q (q (w 0xde38187c88067 0x7a00bc0170046 0x2fc48c804b01a2 0x1c0c1938716803f) (w 0x424018805b0042 0x24002801f0c46 0x7200fc017003a 0x5e00f80170236)) (q (w 0x1d340c9855b005d 0x140488016803b 0xf844a240058086 0x5e05385b51306) (w 0x7e1e380330c45 0x1e140f680a90e79 0x7c010c3130326 0x64a011c3c9000a))) (q (q (w 0xce018802f80ce 0x7740ef81bb0079 0x77c11a84928073 0xf0c1ee81a1068a) (w 0x1d342a588fd146a 0x194201dc45b0bce 0xec3d7865309aa 0x3ec0fe885c8077)) (q (w 0x1d1407880a70562 0x1c6a01ec7270e3a 0x5e0548725002e 0xec00b803d0dfd) (w 0xacc07581e303ce 0x152c2f381410326 0x2d4061851700ee 0x16743a6831308b6))))) (q (q (q (q (w 0xc421783f7055a 0x8c00280090066 0xbe0178008802f 0x27bc04b843d0131) (w 0x9e40f0865503f2 0xb7c0c988770b42 0x1852019c74d00ee 0x19e201dc3b1022e)) (q (w 0x16742d180330b02 0xec25e40338cee 0xbc33b85cb0066 0x2400286870046) (w 0x13543424023802e 0x5c3438023005f 0x263401b4017800a 0x5c0168023802e))) (q (q (w 0x1a1c011802e802f 0x7a00bc005002e 0x7e0028021006e 0x18cc05a89910ca5) (w 0x1d143a68077125e 0x1543334021855a 0x1dc16f887704f2 0x194431887af0e9a)) (q (w 0x145c0a080eb016a 0xab40c981eb0b3a 0x83c01083130152 0x167428b85eb0c46) (w 0x7c107802d07da 0x5c1f680050012 0xba010c3c9003f 0xfb40048021041e)))) (q (q (q (w 0x7c0028687002e 0x124c11a8038800b 0x6c44183dd068a 0x30c0a080a50c46) (w 0x179c05580bd018e 0x116c15685170a96 0x5e217859d0e9a 0x5c1f6801b0061)) (q (w 0x6e09d801c802f 0x240028017001a 0x220c1ba8950801b 0xab405580c70c46) (w 0x360048005001a 0x24002801b004d 0x188a004c00d00b6 0x241e4400d8362))) (q (q (w 0x186a002c005066a 0x1402140098762 0xfcc0818722800b 0xc04085401787e2) (w 0x1605980048037 0x71c002401d8222 0x31c22d801d0092 0x2cc002814900c6)) (q (w 0x1a1c24f812a803b 0xc4c2f684d5099e 0xd740968774803f 0x16742c881ed0f02) (w 0xc4c2ec874d0a96 0x8600e86750d02 0x3f2011c0a30009 0x18c01a86370252)))))) (q (q (q (q (q (w 0x52400e86850046 0x4c01080b3000a 0x4d40314021800a 0x1a0404087810166) (w 0x74010867d000a 0x1a12010c0050026 0x84051898d003e 0x8ea002c01d000a)) (q (w 0x2dc002401d937a 0x37a00fc1cd000b 0x941f38163024a 0x8e00280f68043) (w 0x1d7c0ce89bd0709 0x21043b18073093e 0x1d4c2b685270046 0xac0cb87830ae2))) (q (q (w 0x8740004025803e 0x72012c005004a 0x13142a9837900de 0x9e3c181ed0ada) (w 0x1f24360843f0599 0x2234342402b804e 0xae01586810cfa 0x15c08c88e113c5)) (q (w 0x70c015402d800a 0x943118121005a 0x7e059801f0046 0x9604a816f0391) (w 0x140e78661056d 0x28c09788a68057 0x1302017c00500a2 0xb24213869f0052)))) (q (q (q (w 0xac08688fd113e 0x840908051005e 0x1d32010c00507ce 0x60c06d402981ea) (w 0x131403e8469087e 0x1f2013c06f004e 0xa2013c027019a 0x9c35a86f5019a)) (q (w 0x78c00340278042 0x1a1c0c181930053 0x19ac33d866f0cfa 0x8400f8005004e) (w 0x8ec3068558803f 0x4845118183059e 0x65c0a480630f42 0x7e0598021003e))) (q (q (w 0x48433081b10d69 0x33433040218c46 0xd04000402780fa 0x3342f487030c42) (w 0x8400280270d6a 0x2c3f986468043 0x167442985910b46 0x484037814d0c96)) (q (w 0x7c01081970f42 0x18541a086808017 0x7e31b85330e06 0x7e42d187db11e1) (w 0x1e04449851b0b3a 0x65c0a480570242 0x2c31b866f003e 0x2e05b80b3000a))))) (q (q (q (q (w 0x7e38184f102a5 0x1752010c7130015 0x9e00283e70d3e 0x22426082db0005) (w 0x9c079801b08ce 0x188a001c00507ce 0xc0598021003e 0xe00581090016)) (q (w 0x188c00c81b10791 0xc00282288033 0x1d2001c02d0016 0xe7400c401b87ce) (w 0x6600583350166 0x1438183350001 0x14bc03280148003 0x1aec31e856d0a3e))) (q (q (w 0xc4c3a682ad0d12 0x431181210362 0x267a000c00b0166 0x172400384db10be) (w 0xc4c23681e302ca 0x1a1c0a182df0372 0x19ec33780470d0a 0xc1fb80010cd6)) (q (w 0x1e00280b30032 0x19ec335802908f5 0x1a1c0c1866f000a 0x4337867d0d0a) (w 0xc0598019000e 0x4007800a8003 0x3d437a4001816e 0x2001c74d0cc2)))) (q (q (q (w 0x6c01240078742 0x41c14d800707f6 0xc2a003c00507ce 0x141fd400b800a) (w 0x10fc0638468801f 0xa00ac6810df2 0xaa001c623018e 0x154c00e4019818e)) (q (w 0x1e0c262856d00de 0x1c028401d83da 0xea40004007800a 0x31c00e8014803f) (w 0x1b043bc86b4802b 0xd7400a86c30d7a 0x8c0c580cf1466 0x144c888c50c46))) (q (q (w 0x7600f800101c6 0x3c00d801900f9 0x74002800b0c46 0x3e1cf80008017) (w 0x5600089710029 0x186c3ac85930ae9 0x1af41bc86b51322 0x188c0088001002a)) (q (w 0x2e002800b001e 0x2c028800f0005 0x18c2001c07d000a 0x131402f88850bea) (w 0x7c00183371076 0x25c40078623018e 0x162001c07d0002 0x2cc00180011322))))))) (q (q (q (w 0x1f942a483d88007 0x1e04127826f1076 0x18c0a48013000e 0xc00080b312e2) (w 0x4097887c800f 0x4e2005c0030146 0x14059800b00a2 0x1eb4000400b8006)) (q (w 0x1eb43df400b8016 0x60c0f684110b72 0x19f434386810d0a 0x4a4003800b039e) (w 0x28c059806312e2 0x40028003032e 0x24007800c8007 0x264402c80011322))) (q (q (w 0x264400040078002 0x414184887c8013 0x18cc507844d02f6 0x216441d82490c62) (w 0x2940a780170012 0x1fb42ec85130f66 0x4a400f831308b6 0x400280a312e2)) (q (w 0x1c0a480630006 0x143d68138800b 0x66a002c001000e 0x19fc343868103da) (w 0x28c4b88129000a 0x2cc0018001000e 0x16e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h23 h28 h32 h55 h59 h61 h95 h96 h97 h104 h108 h112 h114
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u108 (R u104 (R u98 Z1836 98) 104) 108)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u104 Z2466 104) 108) 112)
  have u110 := (R u112 (R u108 (R u104 Z2472 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2478 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2479 104) 108) 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1245,(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨(R u1 Z411 1),(R u32 Z1504 32),(R (R Z2884 u40 40) u55 55),Z3977⟩,⟨Z638,Z1894,Z3317,Z4114⟩,⟨(R u23 Z934 23),Z2170,Z3639,(R u23 Z934 23)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1293 18),Z2670,Z3906⟩,⟨Z460,(R Z1552 u96 96),Z2966,Z4007⟩,⟨Z665,(R (R Z1979 u40 40) u55 55),Z3434,Z4143⟩,⟨Z1023,(R u108 Z2259 108),Z3721,Z1023⟩⟩,⟨⟨(R u1 Z213 1),(R u95 Z1379 95),(R (R Z2747 u119 119) u125 125),Z3926⟩,⟨Z528,(R u34 Z1724 34),Z3010,Z4046⟩,⟨(R Z748 u31 31),(R u112 (R u104 Z2057 104) 112),Z3536,Z4165⟩,⟨(R u18 Z1087 18),(R (R Z2324 u110 110) u111 111),Z3793,(R u18 Z1087 18)⟩⟩,⟨⟨Z309,(R (R Z1473 u31 31) u61 61),Z2782,Z3951⟩,⟨Z562,(R (R Z1795 u97 97) u100 100),(R Z3200 u61 61),Z4083⟩,⟨(R u82 (R u65 Z859 65) 82),Z2103,Z3593,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,Z2511,Z3832,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1254,(R (R Z2642 u119 119) u123 123),Z3883⟩,⟨(R u1 Z423 1),(R u32 Z1512 32),Z2922,Z3983⟩,⟨Z647,Z1905,Z3323,Z4120⟩,⟨Z953,(R (R Z2191 u44 44) u59 59),Z3665,Z953⟩⟩,⟨⟨Z146,(R u82 Z1319 82),Z2682,Z3912⟩,⟨(R Z509 u66 66),(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2975,Z4013⟩,⟨(R (R Z719 u80 80) u110 110),(R u104 Z1985 104),Z3463,Z4153⟩,⟨(R u23 Z1037 23),(R u112 (R u108 Z2268 108) 112),Z3735,(R u23 Z1037 23)⟩⟩,⟨⟨(R u65 Z231 65),Z1428,(R (R Z2752 u119 119) u125 125),Z3934⟩,⟨Z532,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),Z3071,Z4053⟩,⟨(R u32 Z780 32),Z2067,Z3542,(R u32 Z780 32)⟩,⟨(R u82 Z1109 82),Z2335,Z3803,(R u82 Z1109 82)⟩⟩,⟨⟨(R u23 Z316 23),Z1478,Z2789,Z3960⟩,⟨(R Z612 u80 80),Z1854,(R (R (R Z3226 u110 110) u125 125) u128 128),Z4095⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2114 u97 97),Z3602,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u23 Z1189 23),(R (R Z2537 u97 97) u114 114),Z3849,(R u23 Z1189 23)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1265,Z2652,Z3895⟩,⟨(R u65 Z440 65),Z1525,(R (R Z2935 u59 59) u61 61),Z3993⟩,⟨Z654,(R u104 (R u98 Z1932 98) 104),Z3328,Z4125⟩,⟨(R u18 Z974 18),(R u108 Z2198 108),Z3686,(R u18 Z974 18)⟩⟩,⟨⟨Z184,(R u82 Z1334 82),Z2719,Z3916⟩,⟨Z516,(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2992,Z4034⟩,⟨(R (R Z723 u80 80) u110 110),(R u104 Z2040 104),Z3488,Z4157⟩,⟨Z1058,Z2291,Z3763,Z1058⟩⟩,⟨⟨(R u65 Z239 65),Z1447,Z2757,Z3938⟩,⟨Z546,Z1764,(R (R (R Z3096 u28 28) u44 44) u59 59),Z4059⟩,⟨Z788,Z2080,Z3560,Z788⟩,⟨(R u23 Z1130 23),(R u63 Z2394 63),Z3810,(R u23 Z1130 23)⟩⟩,⟨⟨Z335,(R u95 Z1485 95),(R Z2802 u114 114),Z3965⟩,⟨Z622,Z1875,(R u63 Z3235 63),Z4104⟩,⟨(R u82 Z906 82),(R u34 Z2125 34),Z3616,(R u82 Z906 82)⟩,⟨(R u32 Z1197 32),(R u34 (R u18 Z2557 18) 34),Z3860,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1280,Z2656,Z3899⟩,⟨(R u65 Z447 65),Z1536,(R (R Z2960 u123 123) u125 125),Z3997⟩,⟨Z659,Z1958,Z3339,Z4130⟩,⟨(R u82 Z998 82),(R u108 Z2252 108),Z3706,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2726 u55 55) u61 61),Z3920⟩,⟨Z520,(R u34 (R u1 Z1666 1) 34),Z2998,Z4040⟩,⟨Z729,(R u104 Z2047 104),Z3496,Z4161⟩,⟨Z1076,(R Z2300 u61 61),Z3784,Z1076⟩⟩,⟨⟨(R Z296 u66 66),Z1464,Z2768,Z3945⟩,⟨Z554,Z1790,Z3177,Z4063⟩,⟨(R u18 (R u1 Z833 1) 18),Z2096,Z3578,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u63 Z2401 63),Z3826,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R Z349 u87 87),Z1500,Z2872,Z3971⟩,⟨Z632,Z1887,(R u63 (R u32 Z3268 32) 63),Z4110⟩,⟨Z917,(R u98 Z2152 98),Z3620,Z917⟩,⟨Z1235,Z2598,Z3866,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1247,(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨(R u1 Z417 1),Z1506,(R u104 Z2897 104),Z3978⟩,⟨Z640,Z1898,Z3318,Z4116⟩,⟨(R u23 Z935 23),Z2181,Z3641,(R u23 Z935 23)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1297 18),Z2673,Z3907⟩,⟨Z471,(R u127 (R u95 Z1592 95) 127),Z2969,Z4008⟩,⟨Z670,(R (R Z1982 u40 40) u55 55),Z3437,Z4145⟩,⟨(R u23 Z1025 23),(R u112 (R u108 Z2261 108) 112),Z3722,(R u23 Z1025 23)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1391 u123 123),(R (R Z2748 u119 119) u125 125),Z3928⟩,⟨Z529,(R u34 Z1726 34),(R Z3013 u114 114),Z4048⟩,⟨(R Z749 u31 31),(R u104 (R Z2060 u100 100) 104),Z3538,Z4166⟩,⟨(R u18 Z1089 18),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3794,(R u18 Z1089 18)⟩⟩,⟨⟨(R u23 Z310 23),(R u95 Z1474 95),Z2783,Z3956⟩,⟨Z565,(R (R Z1796 u97 97) u100 100),(R Z3201 u61 61),Z4087⟩,⟨(R u82 (R u65 Z862 65) 82),Z2106,Z3594,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u32 (R u23 Z1184 23) 32),Z2512,Z3833,(R u32 (R u23 Z1184 23) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1256,(R (R Z2645 u119 119) u123 123),Z3884⟩,⟨(R u1 Z424 1),(R u32 Z1513 32),Z2932,Z3984⟩,⟨Z648,(R u34 Z1910 34),Z3324,Z4121⟩,⟨Z963,(R (R Z2193 u44 44) u59 59),Z3670,Z963⟩⟩,⟨⟨Z158,(R u82 Z1323 82),Z2691,Z3913⟩,⟨Z512,(R u32 Z1620 32),Z2977,Z4014⟩,⟨(R (R Z720 u80 80) u110 110),Z1997,Z3464,Z4154⟩,⟨(R u23 Z1038 23),(R u108 (R Z2273 u100 100) 108),Z3739,(R u23 Z1038 23)⟩⟩,⟨⟨(R u65 Z232 65),Z1430,Z2753,Z3935⟩,⟨Z533,Z1746,(R (R Z3092 u44 44) u59 59),Z4054⟩,⟨Z782,Z2074,Z3543,Z782⟩,⟨(R u82 Z1119 82),Z2336,Z3805,(R u82 Z1119 82)⟩⟩,⟨⟨(R u23 Z317 23),Z1479,Z2793,Z3961⟩,⟨Z618,Z1866,(R (R (R Z3227 u110 110) u125 125) u128 128),Z4099⟩,⟨(R u82 Z901 82),(R Z2115 u97 97),Z3613,(R u82 Z901 82)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R (R Z2538 u97 97) u114 114),Z3854,(R u32 (R u23 Z1190 23) 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1268,Z2653,Z3896⟩,⟨(R u65 Z441 65),Z1532,(R (R Z2938 u59 59) u61 61),Z3994⟩,⟨Z656,(R u98 Z1937 98),Z3333,Z4127⟩,⟨(R u18 Z982 18),(R u108 Z2200 108),Z3688,(R u18 Z982 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),Z1341,(R (R Z2721 u55 55) u61 61),Z3917⟩,⟨Z517,(R u32 (R Z1630 u31 31) 32),Z2994,Z4036⟩,⟨Z724,(R u104 Z2041 104),Z3489,Z4158⟩,⟨Z1059,Z2294,Z3765,Z1059⟩⟩,⟨⟨Z287,Z1452,Z2762,Z3939⟩,⟨Z548,Z1766,(R u108 Z3111 108),Z4060⟩,⟨(R u32 Z789 32),Z2086,Z3572,(R u32 Z789 32)⟩,⟨(R u23 Z1132 23),(R u63 Z2396 63),Z3813,(R u23 Z1132 23)⟩⟩,⟨⟨Z341,(R u95 Z1487 95),(R Z2804 u114 114),Z3967⟩,⟨Z628,Z1880,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4106⟩,⟨(R u82 Z907 82),(R u34 Z2134 34),Z3617,(R u82 Z907 82)⟩,⟨(R u32 Z1199 32),(R u34 (R u18 Z2560 18) 34),Z3861,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1282,Z2657,Z3901⟩,⟨(R u65 Z449 65),Z1545,(R (R Z2961 u123 123) u125 125),Z3998⟩,⟨Z660,Z1971,Z3341,Z4131⟩,⟨(R u82 Z999 82),(R u108 Z2253 108),Z3716,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2732,Z3921⟩,⟨Z522,(R u34 (R u1 Z1668 1) 34),Z3001,Z4042⟩,⟨Z735,(R u112 (R u104 Z2051 104) 112),Z3517,Z4162⟩,⟨(R u18 Z1077 18),(R Z2302 u61 61),Z3787,(R u18 Z1077 18)⟩⟩,⟨⟨Z300,(R (R Z1469 u31 31) u61 61),Z2769,Z3947⟩,⟨Z557,Z1791,Z3195,Z4064⟩,⟨(R u18 (R u1 Z836 1) 18),Z2097,Z3579,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R u63 Z2402 63),Z3828,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨Z361,(R u32 Z1501 32),(R (R Z2880 u40 40) u55 55),Z3973⟩,⟨Z633,Z1888,(R u63 Z3269 63),Z4111⟩,⟨(R u23 Z922 23),(R u108 (R u98 Z2157 98) 108),Z3632,(R u23 Z922 23)⟩,⟨Z1236,Z2604,Z3868,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1248,Z2636,Z3881⟩,⟨(R u1 Z420 1),Z1507,(R (R Z2907 u119 119) u128 128),Z3979⟩,⟨Z645,(R Z1900 u97 97),Z3319,Z4118⟩,⟨(R u23 Z936 23),Z2183,Z3644,(R u23 Z936 23)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1305 18),Z2678,Z3908⟩,⟨Z472,(R u127 (R u95 Z1595 95) 127),Z2971,Z4009⟩,⟨Z671,(R (R Z1983 u40 40) u55 55),Z3445,Z4149⟩,⟨(R u23 Z1027 23),(R u112 (R u108 Z2262 108) 112),Z3724,(R u23 Z1027 23)⟩⟩,⟨⟨(R u65 Z225 65),Z1423,(R Z2749 u119 119),Z3929⟩,⟨Z530,(R u34 (R Z1729 u2 2) 34),(R Z3015 u114 114),Z4049⟩,⟨(R Z750 u31 31),Z2064,Z3539,Z4167⟩,⟨(R u82 Z1107 82),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3800,(R u82 Z1107 82)⟩⟩,⟨⟨(R u23 Z314 23),(R u95 Z1475 95),Z2787,Z3957⟩,⟨(R (R Z588 u28 28) u44 44),(R u34 Z1802 34),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4091⟩,⟨(R u82 (R u65 Z864 65) 82),Z2109,Z3595,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u23 Z1186 23),Z2513,Z3835,(R u23 Z1186 23)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1259,(R (R Z2646 u119 119) u123 123),Z3885⟩,⟨(R u1 Z426 1),(R u32 Z1515 32),(R (R Z2933 u59 59) u61 61),Z3985⟩,⟨Z651,(R u34 Z1911 34),Z3325,Z4122⟩,⟨(R Z964 u87 87),(R (R Z2195 u44 44) u59 59),Z3680,(R Z964 u87 87)⟩⟩,⟨⟨Z159,(R u82 Z1329 82),(R (R Z2699 u100 100) u114 114),Z3914⟩,⟨Z513,(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2978,Z4015⟩,⟨(R (R Z721 u80 80) u110 110),(R (R Z2010 u111 111) u119 119),Z3465,Z4155⟩,⟨(R u23 Z1039 23),Z2276,Z3742,(R u23 Z1039 23)⟩⟩,⟨⟨(R u65 Z237 65),Z1440,Z2755,Z3936⟩,⟨Z539,Z1751,(R (R Z3093 u28 28) u59 59),Z4055⟩,⟨(R u32 Z783 32),Z2076,Z3553,(R u32 Z783 32)⟩,⟨(R u82 Z1120 82),Z2339,Z3806,(R u82 Z1120 82)⟩⟩,⟨⟨(R u23 Z319 23),Z1481,Z2794,Z3962⟩,⟨Z620,Z1867,(R (R Z3228 u110 110) u125 125),Z4101⟩,⟨(R u82 Z902 82),Z2117,Z3614,(R u82 Z902 82)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R (R Z2539 u97 97) u114 114),Z3858,(R u32 (R u23 Z1191 23) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1274,Z2654,Z3897⟩,⟨(R u65 Z443 65),Z1533,Z2946,Z3995⟩,⟨Z657,(R u104 (R u98 Z1943 98) 104),Z3335,Z4128⟩,⟨(R u18 Z983 18),(R (R Z2222 u111 111) u123 123),Z3703,(R u18 Z983 18)⟩⟩,⟨⟨Z194,Z1355,(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨Z518,(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2995,Z4038⟩,⟨Z725,(R u112 (R u104 Z2045 104) 112),Z3493,Z4159⟩,⟨Z1069,(R Z2297 u61 61),Z3773,Z1069⟩⟩,⟨⟨Z288,Z1453,Z2763,Z3940⟩,⟨Z550,Z1768,(R u108 Z3117 108),Z4061⟩,⟨(R u32 Z791 32),Z2091,Z3575,(R u32 Z791 32)⟩,⟨(R u23 Z1135 23),(R u63 Z2398 63),Z3817,(R u23 Z1135 23)⟩⟩,⟨⟨Z344,Z1490,(R Z2805 u114 114),Z3969⟩,⟨Z630,Z1881,(R u63 Z3265 63),Z4108⟩,⟨(R u82 Z910 82),(R u108 (R u98 Z2145 98) 108),Z3618,(R u82 Z910 82)⟩,⟨(R u32 Z1200 32),(R u34 (R u18 Z2561 18) 34),Z3862,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1286,Z2664,Z3902⟩,⟨(R u65 Z450 65),Z1546,(R (R Z2964 u123 123) u125 125),Z4005⟩,⟨Z663,Z1973,Z3427,Z4132⟩,⟨(R u82 Z1000 82),(R u112 (R u108 Z2255 108) 112),Z3718,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1367 u31 31) u59 59),Z2733,Z3923⟩,⟨Z524,(R u34 (R u1 Z1669 1) 34),Z3003,Z4044⟩,⟨Z739,(R u112 (R u104 Z2052 104) 112),Z3521,Z4163⟩,⟨(R u18 Z1081 18),Z2320,Z3789,(R u18 Z1081 18)⟩⟩,⟨⟨Z302,(R (R Z1470 u31 31) u61 61),Z2779,Z3949⟩,⟨Z558,Z1792,(R Z3198 u61 61),Z4079⟩,⟨(R u18 (R u1 Z838 1) 18),Z2100,Z3589,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2488,Z3829,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R u104 Z383 104),(R u32 Z1502 32),(R Z2881 u55 55),Z3975⟩,⟨Z634,Z1892,(R u63 (R u32 Z3271 32) 63),Z4112⟩,⟨(R u23 Z924 23),(R u108 (R u98 Z2158 98) 108),Z3635,(R u23 Z924 23)⟩,⟨Z1239,(R (R Z2615 u55 55) u59 59),Z3873,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1251,(R (R Z2641 u119 119) u123 123),Z3882⟩,⟨(R u1 Z421 1),Z1510,Z2912,Z3980⟩,⟨Z646,(R Z1901 u97 97),Z3321,Z4119⟩,⟨Z952,Z2185,Z3651,Z952⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1306 18),Z2680,Z3910⟩,⟨Z486,(R u127 (R u95 Z1598 95) 127),Z2972,Z4010⟩,⟨Z703,(R Z1984 u55 55),Z3460,Z4151⟩,⟨Z1031,(R u108 Z2265 108),Z3733,Z1031⟩⟩,⟨⟨(R u65 Z227 65),Z1424,(R (R Z2750 u119 119) u125 125),Z3930⟩,⟨Z531,(R u98 Z1739 98),(R Z3017 u114 114),Z4051⟩,⟨(R (R Z772 u80 80) u111 111),Z2065,Z3540,(R (R Z772 u80 80) u111 111)⟩,⟨(R u82 Z1108 82),(R (R Z2328 u111 111) u125 125),Z3801,(R u82 Z1108 82)⟩⟩,⟨⟨Z315,(R u95 Z1476 95),Z2788,Z3959⟩,⟨(R (R Z590 u28 28) u44 44),Z1852,(R (R Z3225 u125 125) u128 128),Z4093⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2112 u97 97),Z3596,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z2525,Z3837,(R u32 (R u23 Z1187 23) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1260,Z2647,Z3886⟩,⟨(R u65 Z437 65),(R u32 Z1516 32),(R (R Z2934 u59 59) u61 61),Z3989⟩,⟨Z653,(R u34 Z1922 34),Z3327,Z4123⟩,⟨Z970,(R Z2196 u59 59),Z3684,Z970⟩⟩,⟨⟨Z175,(R u82 Z1332 82),Z2700,Z3915⟩,⟨Z515,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2991,Z4016⟩,⟨(R Z722 u110 110),(R u112 (R u104 Z2039 104) 112),Z3467,Z4156⟩,⟨Z1048,Z2289,Z3756,Z1048⟩⟩,⟨⟨(R u65 Z238 65),(R Z1446 u96 96),Z2756,Z3937⟩,⟨Z541,Z1763,(R (R (R Z3094 u28 28) u44 44) u59 59),Z4057⟩,⟨(R u32 Z785 32),Z2077,Z3559,(R u32 Z785 32)⟩,⟨(R u82 Z1121 82),(R Z2355 u48 48),Z3809,(R u82 Z1121 82)⟩⟩,⟨⟨(R u23 Z320 23),(R u95 Z1484 95),Z2799,Z3964⟩,⟨Z621,Z1874,(R (R Z3229 u110 110) u128 128),Z4103⟩,⟨(R u82 Z903 82),(R u34 Z2122 34),Z3615,(R u82 Z903 82)⟩,⟨(R u23 Z1192 23),(R u34 (R u18 Z2551 18) 34),Z3859,(R u23 Z1192 23)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1277,Z2655,Z3898⟩,⟨(R u65 Z446 65),Z1534,(R (R Z2959 u123 123) u125 125),Z3996⟩,⟨Z658,(R u104 (R u98 Z1944 98) 104),Z3337,Z4129⟩,⟨(R u82 Z997 82),(R u112 (R u108 Z2250 108) 112),Z3704,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2724 u55 55) u61 61),Z3919⟩,⟨Z519,(R u34 (R u1 Z1663 1) 34),Z2997,Z4039⟩,⟨Z726,(R u112 (R u104 Z2046 104) 112),Z3495,Z4160⟩,⟨(R Z1070 u87 87),(R Z2299 u61 61),Z3774,(R Z1070 u87 87)⟩⟩,⟨⟨Z293,Z1455,Z2767,Z3944⟩,⟨Z551,Z1789,(R (R Z3119 u123 123) u128 128),Z4062⟩,⟨(R u32 Z794 32),Z2093,Z3577,(R u32 Z794 32)⟩,⟨(R u23 Z1141 23),(R u63 Z2399 63),Z3823,(R u23 Z1141 23)⟩⟩,⟨⟨(R Z347 u87 87),(R Z1498 u125 125),Z2859,Z3970⟩,⟨Z631,Z1886,(R u63 Z3266 63),Z4109⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z2151 98),Z3619,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R u32 Z1202 32),Z2594,Z3864,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1288,Z2665,Z3904⟩,⟨(R u65 Z452 65),(R Z1547 u96 96),Z2965,Z4006⟩,⟨Z664,Z1976,Z3432,Z4141⟩,⟨(R u82 Z1011 82),(R u112 (R u108 Z2256 108) 112),Z3719,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u95 Z1378 95),Z2736,Z3924⟩,⟨Z525,(R u34 Z1714 34),Z3004,Z4045⟩,⟨(R Z747 u31 31),(R u104 Z2053 104),Z3524,Z4164⟩,⟨(R u18 Z1083 18),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3792,(R u18 Z1083 18)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z1471 u31 31) u61 61),Z2781,Z3950⟩,⟨Z559,(R (R Z1794 u97 97) u100 100),(R Z3199 u61 61),Z4081⟩,⟨(R u18 (R u1 Z840 1) 18),Z2102,Z3591,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2499,Z3830,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨Z406,(R u32 Z1503 32),(R (R Z2883 u40 40) u55 55),Z3976⟩,⟨Z637,Z1893,(R u63 (R u32 Z3273 32) 63),Z4113⟩,⟨Z926,(R u98 Z2163 98),Z3637,Z926⟩,⟨Z1242,(R (R Z2616 u55 55) u59 59),Z3874,Z1242⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
