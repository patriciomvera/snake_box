import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 31339772796967) (lf 6376087631) (lf 86871619387416)) (node (lf 114908697059469) (lf 614467) (lf 139104396091565) (lf 119858981978166)) (node (lf 50031738707979) (lf 7315628109) (lf 3482023) (lf 50031738707979)) (node (lf 98967590600866) (lf 2007253) (lf 3473755) (lf 98967590600866))) (node (node (lf 11208302727) (lf 8120639513) (lf 893029) (lf 100066027552796)) (node (lf 12013723795) (lf 56630687883271) (lf 203417436569650) (lf 138550948364346)) (node (lf 1286173) (lf 12322848423038629232654) (lf 3260709) (lf 1286173)) (node (lf 1044936279962468488) (lf 1761481) (lf 3539307) (lf 1044936279962468488))) (node (node (lf 2885804043) (lf 846779546229620890) (lf 1621353597059760200) (lf 113260301500446)) (node (lf 30238650327059) (lf 5436416071) (lf 13872528070710125199416) (lf 138552290541646)) (node (lf 720663361889681550) (lf 14027448465) (lf 3522871) (lf 720663361889681550)) (node (lf 352271) (lf 12765570287955625001034) (lf 3424633) (lf 352271))) (node (node (lf 1171471) (lf 139100905971869) (lf 130307900334251) (lf 14362001443)) (node (lf 12416393353) (lf 99740291179273090748661770) (lf 1139544861982818492) (lf 1966181)) (node (lf 725166411895472272) (lf 120410953392339) (lf 3293509) (lf 725166411895472272)) (node (lf 819754100241744018) (lf 16980353243) (lf 10201727000) (lf 819754100241744018)))) (node (node (node (lf 1204363) (lf 1396146674501828646) (lf 6375989279) (lf 10201096216)) (node (lf 936836693155217544) (lf 827469) (lf 1135039063399170220) (lf 16107618358)) (node (lf 120407194837147) (lf 15906480331) (lf 3211543) (lf 120407194837147)) (node (lf 6912532487) (lf 52232641470487) (lf 3162467) (lf 6912532487))) (node (node (lf 13355835527) (lf 136901614182553) (lf 56631493189671) (lf 119857237147676)) (node (lf 7748434236364146507923) (lf 127007486189767) (lf 8389599349) (lf 15435874371)) (node (lf 8117414157133615939732) (lf 936862535504150670) (lf 3162411) (lf 8117414157133615939732)) (node (lf 7181000715) (lf 14430052505) (lf 3285391) (lf 7181000715))) (node (node (lf 9597722763) (lf 8389107771) (lf 132506789404841) (lf 126454441230366)) (node (lf 47830836371463) (lf 15638012103) (lf 16712016057) (lf 128657222615126)) (node (lf 2214846489) (lf 132505178579089) (lf 3473723) (lf 2214846489)) (node (lf 32439284441139) (lf 121510733439179) (lf 3219847) (lf 32439284441139))) (node (node (lf 2080497671) (lf 1135011022027194524) (lf 129758144315562) (lf 15436374118)) (node (lf 17044376608779) (lf 129207314784459) (lf 1056893) (lf 16108011622)) (node (lf 811043) (lf 119861130461395) (lf 3457359) (lf 811043)) (node (lf 4094074931) (lf 139103053766861) (lf 12214992950) (lf 4094074931)))) (node (node (node (lf 1006706695) (lf 828762948696850582) (lf 14765654176) (lf 126454038577176)) (node (lf 3422740499) (lf 1745097) (lf 16175169744) (lf 113262180548666)) (node (lf 120407194820755) (lf 15906611405) (lf 3359007) (lf 120407194820755)) (node (lf 127005875298439) (lf 1540282755446259734) (lf 3457383) (lf 127005875298439))) (node (node (lf 84122371432583) (lf 32439015923739) (lf 1612345298024710182) (lf 16107405340)) (node (lf 17044108140563) (lf 118211393151111) (lf 112434676557187076642734132) (lf 16912449603)) (node (lf 18144022454295) (lf 1712209) (lf 3457327) (lf 18144022454295)) (node (lf 129205167022219) (lf 16711852185) (lf 3424627) (lf 129205167022219))) (node (node (lf 13624270987) (lf 8389107765) (lf 1117020816129196200) (lf 138549069316126)) (node (lf 100615582834835) (lf 1908937) (lf 14020102025498824900700) (lf 14630559834)) (node (lf 10805829789) (lf 16174948497) (lf 3350935) (lf 10805829789)) (node (lf 32439284424723) (lf 120960977617050) (lf 3441021) (lf 32439284424723))) (node (node (lf 113809185431691) (lf 12483739806) (lf 1639378441399468108) (lf 1966243)) (node (lf 32437539397643) (lf 129207314768011) (lf 3195139) (lf 136355146301546)) (node (lf 1859747) (lf 6241820755) (lf 3359063) (lf 1859747)) (node (lf 7852236853) (lf 14832803997) (lf 14630912090) (lf 7852236853)))) (node (node (node (lf 2617434119) (lf 8120639543) (lf 15436898466) (lf 138548666662936)) (node (lf 5570453523) (lf 47834058006599) (lf 7852548147) (lf 126456320278586)) (node (lf 120409073868939) (lf 52232104534087) (lf 3522847) (lf 120409073868939)) (node (lf 15637749927) (lf 118211594469526) (lf 3342697) (lf 15637749927))) (node (node (lf 900812294652502150) (lf 1414162721943142426) (lf 127558852591782) (lf 10940039198)) (node (lf 30238650343447) (lf 963883583378350214) (lf 138555110105268) (lf 126457662455886)) (node (lf 10551960966121102950414) (lf 14027448521) (lf 3359031) (lf 10551960966121102950414)) (node (lf 12684992653) (lf 16711753881) (lf 3277173) (lf 12684992653))) (node (node (lf 95118293082253) (lf 139100906021045) (lf 1630362445917470762) (lf 12483584058)) (node (lf 10330428900450345598996) (lf 50033081294923) (lf 139104597410012) (lf 136354072559706)) (node (lf 88521223381137) (lf 5704933395) (lf 3522881) (lf 88521223381137)) (node (lf 92484965266054652776169490) (lf 68725718605853) (lf 3441023) (lf 92484965266054652776169490))) (node (node (lf 113810124955783) (lf 466977) (lf 139104127639757) (lf 102266795671606)) (node (lf 32437673615371) (lf 1679437) (lf 3326211) (lf 138555109113976)) (node (lf 1482915) (lf 14832804051) (lf 3490135) (lf 1482915)) (node (lf 12685090997) (lf 139103053717661) (lf 1966224) (lf 12685090997))))) (node (node (node (node (lf 1138823) (lf 31339772796951) (lf 6376087583) (lf 10200834072)) (node (lf 936828446616682632) (lf 680003) (lf 132507057627309) (lf 12214640694)) (node (lf 85232590957988797898440714) (lf 7315496973) (lf 3514795) (lf 85232590957988797898440714)) (node (lf 1368103) (lf 1745045) (lf 3490139) (lf 1368103))) (node (node (lf 13355786375) (lf 11511308765289750364184) (lf 958565) (lf 102265050841116)) (node (lf 14161207443) (lf 98530627489893313900199942) (lf 203417436438578) (lf 13825065027)) (node (lf 85837127663781805736280076) (lf 114912858300615) (lf 3309861) (lf 85837127663781805736280076)) (node (lf 1400875) (lf 2040023) (lf 3178861) (lf 1400875))) (node (node (lf 5033287691) (lf 1548349) (lf 1621361843598295112) (lf 117658348077086)) (node (lf 47830836371475) (lf 7047028807) (lf 1693423836756607032) (lf 119861129461846)) (node (lf 1318945) (lf 132505178595473) (lf 3211577) (lf 1318945)) (node (lf 319503) (lf 12765570287955625000986) (lf 3449251) (lf 319503))) (node (node (lf 2080497675) (lf 139100905906333) (lf 130307900137643) (lf 14362632278)) (node (lf 6789122479188201341064) (lf 120410416455883) (lf 1056863) (lf 16643981413)) (node (lf 319523) (lf 118211795902611) (lf 3342661) (lf 319523)) (node (lf 837768498751226002) (lf 14832853149) (lf 10470162460) (lf 837768498751226002)))) (node (node (node (lf 1335435) (lf 1396146674501828630) (lf 1810641) (lf 113259898847256)) (node (lf 1204243) (lf 827477) (lf 132507057856721) (lf 136351656640566)) (node (lf 120407060603027) (lf 14832771277) (lf 3522841) (lf 120407060603027)) (node (lf 10847144912192639614982) (lf 47834326425623) (lf 3309923) (lf 10847144912192639614982))) (node (node (lf 11208417415) (lf 1531963) (lf 1612345848116297798) (lf 10469810204)) (node (lf 86321931657363) (lf 113812943986823) (lf 8121131093) (lf 15704342595)) (node (lf 8117414157133615939724) (lf 114363102478478) (lf 3309867) (lf 8117414157133615939724)) (node (lf 58827831861259) (lf 16711868569) (lf 3482023) (lf 58827831861259))) (node (node (lf 13624254603) (lf 33539064504349) (lf 136904835915977) (lf 128653464518686)) (node (lf 47832447049751) (lf 13490512009) (lf 136905574121656) (lf 16107880534)) (node (lf 2214830105) (lf 16174948553) (lf 3506491) (lf 2214830105)) (node (lf 3691421747) (lf 120410684874907) (lf 3375485) (lf 3691421747))) (node (node (lf 43432789794823) (lf 1532087) (lf 129207784521898) (lf 15704342563)) (node (lf 32437673631771) (lf 120410282221707) (lf 1056889) (lf 136354877866086)) (node (lf 1368227) (lf 117661972979858) (lf 3490127) (lf 1368227)) (node (lf 7852171315) (lf 121510733389981) (lf 12483428410) (lf 7852171315)))) (node (node (node (lf 1543626759) (lf 1515577) (lf 1859683) (lf 128653061865496)) (node (lf 5570224147) (lf 1745101) (lf 16175136976) (lf 117660227125306)) (node (lf 120407194820747) (lf 14832738445) (lf 3408159) (lf 120407194820747)) (node (lf 819747502366670982) (lf 12617996332616565440534) (lf 3178857) (lf 819747502366670982))) (node (node (lf 92918464454791) (lf 1414163272303001642) (lf 127558852821190) (lf 136349911810076)) (node (lf 30238247673875) (lf 127007486173319) (lf 139104933028053) (lf 117661569302606)) (node (lf 17044242358287) (lf 14027448525) (lf 3522863) (lf 17044242358287)) (node (lf 837764100167843978) (lf 2040009) (lf 3473779) (lf 837764100167843978))) (node (node (lf 11476885643) (lf 8389107741) (lf 1117024664621220008) (lf 12214255651)) (node (lf 118207768879251) (lf 1646729) (lf 14020102025498824900668) (lf 126458467762266)) (node (lf 88521357598865) (lf 8855378520966094717072) (lf 3375425) (lf 88521357598865)) (node (lf 3959873587) (lf 120960977551514) (lf 3359103) (lf 3959873587))) (node (node (lf 113809185431687) (lf 499769) (lf 139104396091627) (lf 16643981347)) (node (lf 50031738724379) (lf 981897982156300426) (lf 3227907) (lf 138554169589866)) (node (lf 160535408967714) (lf 7852433491) (lf 3408215) (lf 160535408967714)) (node (lf 12416622771) (lf 16980353229) (lf 1179749) (lf 12416622771)))) (node (node (node (lf 4764917767) (lf 66524279136281) (lf 15705333922) (lf 86871887822876)) (node (lf 10403094675) (lf 56630151028807) (lf 7852417075) (lf 128655343566906)) (node (lf 6862900449933387776138) (lf 43435743043599) (lf 3178789) (lf 6862900449933387776138)) (node (lf 12416524425) (lf 1761493) (lf 3391851) (lf 12416524425))) (node (node (lf 900812294652559497) (lf 12685107371) (lf 127008761233574) (lf 100066161770526)) (node (lf 47830836387863) (lf 1035941177416278150) (lf 136355885252788) (lf 128656685744206)) (node (lf 88521357615247) (lf 132505178595529) (lf 3408183) (lf 88521357615247)) (node (lf 15906349229) (lf 1117010369560772760) (lf 3342709) (lf 15906349229))) (node (node (lf 112710479126669) (lf 103916399599773) (lf 1630362445917274154) (lf 548899)) (node (lf 10330428900450345598984) (lf 58829979639883) (lf 139104597409980) (lf 138553095848026)) (node (lf 10805813401) (lf 6107619411) (lf 3547567) (lf 10805813401)) (node (lf 100617462112403) (lf 68725718491165) (lf 3473791) (lf 100617462112403))) (node (node (lf 711647915559436422) (lf 1056825) (lf 139104127639725) (lf 12214362166)) (node (lf 50029859659787) (lf 6241755211) (lf 3350935) (lf 50029859659787)) (node (lf 1417385) (lf 16443416787) (lf 3539287) (lf 1417385)) (node (lf 16443187381) (lf 139103053652125) (lf 16644178040) (lf 16443187381))))) (node (node (node (node (lf 1204359) (lf 31339772698647) (lf 6376054863) (lf 100065759117336)) (node (lf 936836693155233932) (lf 811075) (lf 1080994218401956012) (lf 126456051843126)) (node (lf 87421711769747) (lf 14027432139) (lf 3547567) (lf 87421711769747)) (node (lf 3691307015) (lf 16443482325) (lf 3318163) (lf 3691307015))) (node (node (lf 10134610055) (lf 136901614297269) (lf 1892455) (lf 113260167282716)) (node (lf 14161240211) (lf 98531217821732469624815622) (lf 203416228479026) (lf 14362001475)) (node (lf 103914654638235) (lf 113813078204559) (lf 3326245) (lf 103914654638235)) (node (lf 3959775243) (lf 1761433) (lf 3244397) (lf 3959775243))) (node (node (lf 2885902347) (lf 4094124085) (lf 136905372803303) (lf 119857371365406)) (node (lf 47832446984211) (lf 14027399367) (lf 1693423836756508728) (lf 14362124374)) (node (lf 18144022470681) (lf 16174948557) (lf 3359035) (lf 18144022470681)) (node (lf 166029074677774) (lf 12765570287955624935450) (lf 3539321) (lf 166029074677774))) (node (node (lf 43432789794827) (lf 851282596235411612) (lf 129758144512202) (lf 14630469667)) (node (lf 1269787) (lf 129206509478091) (lf 25636634718) (lf 16912449637)) (node (lf 352291) (lf 120410819158163) (lf 3211591) (lf 352291)) (node (lf 1482805) (lf 139103053766869) (lf 10604380190) (lf 1482805)))) (node (node (node (lf 1335443) (lf 1396146674501730326) (lf 1810593) (lf 117657945423896)) (node (lf 1812111379) (lf 11953940565911115726914) (lf 132506990739664) (lf 138550679928886)) (node (lf 120407060603019) (lf 15906513101) (lf 3244315) (lf 120407060603019)) (node (lf 100616656707719) (lf 1540282755446358086) (lf 3359079) (lf 100616656707719))) (node (node (lf 13356032135) (lf 33539064487979) (lf 1612345848116297766) (lf 126454307012636)) (node (lf 954862087250813074) (lf 127008023060679) (lf 8121131061) (lf 1966147)) (node (lf 8117414157133615890572) (lf 114363102445710) (lf 3408175) (lf 8117414157133615890572)) (node (lf 10994736881380117200906) (lf 2040021) (lf 3359091) (lf 10994736881380117200906))) (node (node (lf 10403045515) (lf 68723570860061) (lf 136905372803273) (lf 16107421726)) (node (lf 47832446984199) (lf 1712329) (lf 2072701) (lf 136353804124246)) (node (lf 88521357631641) (lf 14027399313) (lf 3522875) (lf 88521357631641)) (node (lf 3959857203) (lf 120960977617098) (lf 3391869) (lf 3959857203))) (node (node (lf 5301723143) (lf 1532063) (lf 1941613) (lf 15704809578)) (node (lf 50029859676187) (lf 129207314800843) (lf 3162371) (lf 138553901154406)) (node (lf 1400995) (lf 119860996235410) (lf 3277139) (lf 1400995)) (node (lf 4094107701) (lf 139103053766813) (lf 13825605710) (lf 4094107701)))) (node (node (node (lf 2617368583) (lf 3825655861) (lf 7181492323) (lf 16107372568)) (node (lf 3422773267) (lf 14228750536) (lf 132506990739664) (lf 119859250413626)) (node (lf 120409073901723) (lf 15906480269) (lf 3440927) (lf 120409073901723)) (node (lf 1035927981128999074) (lf 14430134471) (lf 3211625) (lf 1035927981128999074))) (node (node (lf 92919001391241) (lf 1414163272303001626) (lf 127558852821158) (lf 138548935098396)) (node (lf 47830433718291) (lf 127008023044231) (lf 139104933028021) (lf 119860592590926)) (node (lf 10551960966121102983190) (lf 132505178595533) (lf 3162419) (lf 10551960966121102983190)) (node (lf 12684992683) (lf 1646745) (lf 3506547) (lf 12684992683))) (node (node (lf 13624369291) (lf 11658900734477227950108) (lf 1925227) (lf 12215148598)) (node (lf 118209782145171) (lf 15638012041) (lf 14020102025498824769596) (lf 128657491050586)) (node (lf 10805829785) (lf 1728595) (lf 3408193) (lf 10805829785)) (node (lf 3691405331) (lf 120410617757850) (lf 3383707) (lf 3691405331))) (node (node (lf 113810124972175) (lf 499745) (lf 132507057873101) (lf 16644333688)) (node (lf 32437673615379) (lf 1053955576194228362) (lf 3260675) (lf 16644964472)) (node (lf 1384611) (lf 7852499029) (lf 3424599) (lf 1384611)) (node (lf 12685058227) (lf 14832738461) (lf 15436218470) (lf 12685058227)))) (node (node (node (lf 4765048839) (lf 3825639449) (lf 827491) (lf 10469269532)) (node (lf 12013707411) (lf 56630687948871) (lf 6644457523) (lf 16107651130)) (node (lf 8043618172539944263826) (lf 12322848423588720623686) (lf 3195173) (lf 8043618172539944263826)) (node (lf 15637881001) (lf 16711868629) (lf 3441003) (lf 15637881001))) (node (node (lf 1138699) (lf 12685107355) (lf 1908841) (lf 102265185058846)) (node (lf 30238247673863) (lf 1035945575462789254) (lf 2039929) (lf 16107814990)) (node (lf 10805829787) (lf 114912858284177) (lf 3424567) (lf 10805829787)) (node (lf 15906218125) (lf 1794139) (lf 3252619) (lf 15906218125))) (node (node (lf 918828891648401546) (lf 139100906021037) (lf 1630361895557480490) (lf 13825064995)) (node (lf 10268876937) (lf 50033081278475) (lf 139104597278908) (lf 15435874405)) (node (lf 10805813393) (lf 5839151123) (lf 3178821) (lf 10805813393)) (node (lf 102816619585683) (lf 14832853205) (lf 3506559) (lf 102816619585683))) (node (node (lf 927828394321764490) (lf 1441222253529727008) (lf 130307900154029) (lf 113261912113206)) (node (lf 50031738740763) (lf 7315497035) (lf 3416479) (lf 50031738740763)) (node (lf 1482921) (lf 14295916693) (lf 3391835) (lf 1482921)) (node (lf 16443220149) (lf 9298154428528259072156) (lf 16912613500) (lf 16443220149))))) (node (node (node (node (lf 1335431) (lf 30239992635415) (lf 6376054815) (lf 102264782405656)) (node (lf 936836693155233928) (lf 598083) (lf 1135037413930401964) (lf 128655075131446)) (node (lf 87421711769739) (lf 14832738507) (lf 3383707) (lf 87421711769739)) (node (lf 6912663591) (lf 1761367) (lf 3514795) (lf 6912663591))) (node (node (lf 11208351879) (lf 136901614297241) (lf 57731273482279) (lf 117658213859356)) (node (lf 14161436819) (lf 118211393167559) (lf 2007157) (lf 14630469699)) (node (lf 8117288054694580748428) (lf 114363102478534) (lf 3162407) (lf 8117288054694580748428)) (node (lf 7181131819) (lf 16711868617) (lf 3342701) (lf 7181131819))) (node (node (lf 5033385995) (lf 4094124061) (lf 132506789404873) (lf 10604027934)) (node (lf 30238650327047) (lf 1646791) (lf 16712114409) (lf 126458199326806)) (node (lf 2214846493) (lf 14027432081) (lf 3391803) (lf 2214846493)) (node (lf 1466419) (lf 12765570287405265141786) (lf 3187075) (lf 1466419))) (node (node (lf 5301723147) (lf 1135011022429913260) (lf 129758144512170) (lf 15435874339)) (node (lf 17044376608787) (lf 113813212455051) (lf 8658067577) (lf 128658296356966)) (node (lf 417827) (lf 120410953375891) (lf 3342667) (lf 417827)) (node (lf 3825639475) (lf 121510733455517) (lf 1179683) (lf 3825639475)))) (node (node (node (lf 89070240874630) (lf 1396146124410372118) (lf 1712289) (lf 119856968712216)) (node (lf 1812127763) (lf 1679561) (lf 16175169768) (lf 12482797626)) (node (lf 120409073885339) (lf 14027432077) (lf 3391773) (lf 120409073885339)) (node (lf 127005875314855) (lf 1540282755446358038) (lf 3424615) (lf 127005875314855))) (node (node (lf 7305658333200028598407) (lf 33539064487963) (lf 1612345848116068390) (lf 128653330300956)) (node (lf 1237015) (lf 127008023109831) (lf 8389566517) (lf 16643981379)) (node (lf 1302559) (lf 113813011087502) (lf 3440943) (lf 1302559)) (node (lf 129205167038635) (lf 1745049) (lf 3391859) (lf 129205167038635))) (node (node (lf 11476787339) (lf 4094074909) (lf 136905372803241) (lf 136350046027806)) (node (lf 84023517546404981246148614) (lf 15638077641) (lf 68727329366077) (lf 138552827412566)) (node (lf 88521357631633) (lf 132505178546321) (lf 3277117) (lf 88521357631633)) (node (lf 3557187603) (lf 990912328639266970) (lf 3416479) (lf 3557187603))) (node (node (lf 5301854223) (lf 1499295) (lf 1639370194860933196) (lf 1966115)) (node (lf 32437539397651) (lf 120410416439435) (lf 3187075) (lf 16108044394)) (node (lf 1466531) (lf 1744981) (lf 3293523) (lf 1466531)) (node (lf 7852204085) (lf 16980353237) (lf 14362476630) (lf 7852204085)))) (node (node (node (lf 4764852231) (lf 3825655833) (lf 106993846205060452603936802) (lf 136349643374616)) (node (lf 5570256915) (lf 1630279) (lf 7852548179) (lf 12483076154)) (node (lf 120409073868947) (lf 1695823) (lf 3490079) (lf 120409073868947)) (node (lf 12416524455) (lf 14430036119) (lf 3309929) (lf 12416524455))) (node (node (lf 110511187435657) (lf 1414163272302936090) (lf 1044962122311188646) (lf 10603487262)) (node (lf 17044108140551) (lf 1035945575865450695) (lf 139104664330421) (lf 13825253454)) (node (lf 10551960966121102983182) (lf 114912858316945) (lf 3277107) (lf 10551960966121102983182)) (node (lf 15906218155) (lf 2039961) (lf 3539315) (lf 15906218155))) (node (node (lf 13624500363) (lf 103916399665309) (lf 1630362445917470794) (lf 12482723875)) (node (lf 118209782145159) (lf 1663051) (lf 14020102025498287898684) (lf 16107913306)) (node (lf 10805829777) (lf 5839167571) (lf 3440961) (lf 10805829777)) (node (lf 3959840787) (lf 1810525) (lf 3408255) (lf 3959840787))) (node (node (lf 113810124955787) (lf 1056829) (lf 132507057873069) (lf 16912449571)) (node (lf 50029859659795) (lf 1053962173263995018) (lf 3293443) (lf 16913399932)) (node (lf 1417379) (lf 1745107) (lf 3473751) (lf 1417379)) (node (lf 16443154611) (lf 16980353181) (lf 15704653930) (lf 16443154611)))) (node (node (node (lf 9597689991) (lf 8120639541) (lf 860261) (lf 10940022812)) (node (lf 14161191059) (lf 56630151012359) (lf 203417436569682) (lf 136351925076026)) (node (lf 8043618172539944263818) (lf 12322848423588720623630) (lf 3227941) (lf 8043618172539944263818)) (node (lf 15637749897) (lf 14430150809) (lf 3457387) (lf 15637749897))) (node (node (lf 1812062219) (lf 12550758555) (lf 66527500755017) (lf 10603749406)) (node (lf 47832447000599) (lf 1646665) (lf 1693423836756607080) (lf 136353267253326)) (node (lf 10805829775) (lf 16174948559) (lf 3506487) (lf 10805829775)) (node (lf 352295) (lf 51133398278219) (lf 3375481) (lf 352295))) (node (node (lf 918828892453707914) (lf 139100906021021) (lf 130307900334283) (lf 13825761358)) (node (lf 10805780617) (lf 58829174300683) (lf 139104060407996) (lf 15704342629)) (node (lf 10805780625) (lf 102157552558725185994768402) (lf 3227973) (lf 10805780625)) (node (lf 837769598330101922) (lf 14832853197) (lf 3539327) (lf 837769598330101922))) (node (node (lf 927828394321764486) (lf 581699) (lf 139104396091597) (lf 117659958689846)) (node (lf 50031738707987) (lf 6241787981) (lf 3449251) (lf 50031738707987)) (node (lf 1482925) (lf 1810645) (lf 3440987) (lf 1482925)) (node (lf 1499191) (lf 6376087639) (lf 85772107743256) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bee13f82850855 0x1bf60b181690859 0xcaa37fc2cd0529 0x1632380c32f058a) (w 0x1754288458d8baa 0x1c16027807a8e07 0x1562383c3370655 0x170c2e045598a0a)) (q (w 0xa52384c5570b83 0x174c27243a98752 0x17542df470b8a0e 0x174e2ea85d28e1b) (w 0x16422a2c5d50a89 0x1c3e21885918a02 0x13022e9c5d30b7d 0x1c3429c47118b7e))) (q (q (w 0x1c4e17683cc8e1b 0x1bfa38ac19908a5 0x1c5e19686ff860a 0x1c6619b833d0529) (w 0x1462173c2e70529 0x1774272471b8a0a 0x139428285de8e3b 0x91c31845198a32)) (q (w 0x1c8614b832c8e3f 0xcba391c0fd026d 0xd0419647178e2e 0x14d62e385348e4b) (w 0x154a393c2190411 0x11cc24645458a8a 0x1cae1bb86fe8e53 0x1cb61e983d10822)))) (q (q (q (w 0x172a397c663001d 0x16ac2b447318a0e 0x15ae2c3856a8ad3 0x144229ec4ff0a79) (w 0x173c2aa45118e62 0xffc32247318b9a 0x1cd6281854a8e67 0x144c2a3c5cf0a8d)) (q (w 0x1cd639a85828e6f 0x158a32cc659001d 0x1ce6292828d09f6 0xc9a39dc3390529) (w 0xf7c39d473d855e 0x17662ec84e48e77 0x1cfe1f983ef0529 0x1d061f482e307a5))) (q (q (w 0x1b0a1d4c39f0751 0x14c23a1c401080a 0x2408e45018a02 0xccc14a411d823e) (w 0x194420386ce823f 0x190420386b28e8b 0x102420286428e8f 0x175429c47478e8e)) (q (w 0x1d2e38484c28e93 0x14fa3a6c7490aa5 0x1bfc1e6453f8a06 0x15d23a7c3e10822) (w 0x1d4628a85758b86 0x17542b847538722 0x14523aac5bf0ae3 0x195400747578a7a))))) (q (q (q (q (w 0x14c42d585da8cab 0x1414299453189ca 0x19fc10c86cc8a67 0x1d6e1f482948eb3) (w 0x17323aec1d3041d 0x140c28b475f8b9e 0x150c2e4851c8a07 0x198c0c0451782e6)) (q (w 0x5cc27d85248a87 0x13f42d784a289f7 0x198e17783d28a4b 0x8d23b0c26d0cf1) (w 0xd2c39f476383a6 0x15f62e7857c8ecb 0x13ac32747678ae6 0x1bb422286f68ed3))) (q (q (w 0x1db627586cc8ed7 0x1dbe360833f0ded 0x1dc636584450d8d 0x4e23b9c47f0921) (w 0x1ccc32147758ea6 0x101c20186c28e67 0xbbc1e647338e66 0x1de61ad86d28eef)) (q (w 0x1dee12482470c69 0x1df634c82470c59 0x1dfe32784030db1 0x1e0632784090d7d) (w 0x1e0e32784070d99 0x88e37185170445 0x192a28bc65f001d 0x161c2ee465f882a)))) (q (q (q (w 0x1e1628c81388bbb 0xb343c3c2d10925 0x154234841a8f13 0x6d40dd84688f17) (w 0x1e3e159832c8f1b 0x1e4612681a7046d 0x16b22d8c5c30b61 0x12a426a45d58baa)) (q (w 0x1354398827c8f27 0x16bc2e7853a8e63 0x1e5e2df84c48f2b 0x151613e85450469) (w 0x146c3ccc5c709d9 0x6a43cdc1730002 0x1e7e254864e8f3b 0x82a2d7c5cf0b5d))) (q (q (w 0x130a3cac4a10f2a 0x16b62d685070b7e 0x1c3426147a189c6 0x1e8425183890416) (w 0x69c0e2438989c6 0x1e7e3cf86508f43 0x13b627784ed0001 0x128a277c2c50579)) (q (w 0x1c3426244a38952 0x13bc195470d841a 0x74c10544ef865e 0x154c28385390f47) (w 0x86430b450784fa 0x5ac0ca4539842e 0x1e960d3869e832b 0xa523d3c11507a1)))))) (q (q (q (q (q (w 0x14142a647a98676 0x15360c384308a0b 0x11aa20cc1710831 0xcba3d5c05300aa) (w 0x14423547ad85da 0x12a41c4404f809e 0x1ec623984668f5f 0x15123d9c4a709b1)) (q (w 0x13722a2c4e3048e 0x1ede25387b58486 0x15123dcc47309b1 0x74c252454583a6) (w 0x1d6e1f2875a8f77 0xe0425d47bd879a 0x9f43a6820a8f7f 0x1f0e08b83d08f83))) (q (q (w 0x15242cfc5ab0b3d 0x137c0fe84d88b57 0x1f1e0d3845a8f8b 0x16ae22d85ab046d) (w 0xdaa3e4c5cf0b35 0x141411947cb86f6 0x1f3e223848c8f9b 0x1b023e8c38509bd)) (q (w 0xf7439d47d38952 0x1f5617683d48e77 0xa523ebc079065d 0x1f661cc82a70736) (w 0xaee1cc82c70575 0x163c22e83190861 0x14bc27e84ff0b36 0x10540d381c50a5a)))) (q (q (q (w 0x13f62e1858e8633 0xf4a27fc2af065d 0x134195452d87be 0x163e1ef82948a5f) (w 0xa522cdc3df0799 0xc2c16685c386fe 0x1f7615383268fb7 0xa523efc30707a1)) (q (w 0xe8414a47e18702 0xac41cc47e38736 0x1f9e0a884108fcb 0x1fa614a837f07a1) (w 0x10423f5c3b30529 0xf742c747ed827e 0x1fbe09f832a8b1f 0x47a3f8c59f08b5))) (q (q (w 0xcfc19347f38672 0x43cc855c8feb 0x7443cd455d851a 0x100436c41c98392) (w 0x5d400747998d7e 0x1fde1a5829482eb 0x1fe634084010cf9 0x1fee30584010c1d)) (q (w 0x1ff614782930775 0x1d0c35a83ff0d65 0x1ce639c81728e87 0xf843ffc2cd0821) (w 0x200e12184de9003 0xf32402c38109b1 0xddc1b5480786ee 0x17bc20285ec9013))))) (q (q (q (q (w 0x1b2c20286bc9017 0x18341ff860e901b 0x1b2c1ff86d6901f 0x204e16382b89023) (w 0x20561f482e907a5 0x137240bc2ed064d 0xb1c1cc481987c2 0x1f7e3ef83d49037)) (q (w 0x207620380bb0269 0x174e27285d30985 0x15f42eb481f8952 0x208e27283c11043) (w 0xb6616c82dd0ab9 0xb7616782c50871 0xbd2412c1bb09b1 0x209e1e883cd00aa))) (q (q (w 0x1d5e10587570271 0x20a6274825304f9 0x1d2e275874b04f9 0x8e01182cb0071) (w 0xa52165c4450925 0x124a415c3b5075e 0x884262882d887a 0x1fae1d687ea905f)) (q (w 0xa523fbc3450fed 0x20c63c4848f0906 0xe2419c0eb0269 0x7e0448085003e) (w 0x14ba41ac2af0731 0x15442b3452f80aa 0xb8600082e109f2 0xb942b3c47908c9)))) (q (q (q (w 0x82c29f8578906f 0xe3c3a881388a7f 0x1d4e3a981349073 0x112421a483b8196) (w 0x17742bc483d831e 0x175c27245dd89ca 0x17342e785d6907f 0x134626885cd89ca)) (q (w 0x15e22b1c5630519 0x14142ef45798b0e 0x210627282390baf 0x177c2a0c55b0a81) (w 0x86c421c4e50416 0x57c03d4845817e 0xcac0148326908f 0x212e12682349093))) (q (q (w 0x1042426c33f1091 0x212415e484f8286 0x32c09a4851864e 0x157e2af828c90a7) (w 0x10cc21a802d0571 0x215e159843a90ab 0x1c5621987150875 0x214211cc0fd0471)) (q (w 0xba42cd485985ca 0xa362b0828c8b37 0x160a2b0c4430855 0x4641ea45838b0e) (w 0x175e2eb84e48b0f 0x119c232805705e5 0x175e2eb823490b7 0xf0a384c70904f9))))))) (q (q (q (q (q (q (w 0x1042410c4e51042 0xf74389485d86fe 0x2186222848c90bf 0x64a0f1c16f03c5) (w 0x5c420d419382d6 0x7860b781e08837 0x77a0d9c16d0365 0x107c22041df82de)) (q (w 0xa9613f82a48883 0x110a0d6c1650359 0x108c2584443883e 0x7660b381d88963) (w 0x11ba238c42108e1 0xa0c1af446f8842 0x62e0b1818a86bf 0x105a151c27f0545))) (q (q (w 0x19cc111441782d2 0xb8614082e08447 0x1e723c5c1710f15 0xa0416c479d82ca) (w 0x13de27b800085b3 0x227cc4f90001 0x13cc00044f189e2 0x627a800089e7)) (q (w 0x5ca27ac51b02e5 0x147c0b9451b8a3a 0x147e29081728a3b 0x13920b9c52302e5) (w 0x176c27245218bbe 0x143e2e7850e89cb 0x1622285c55b0a15 0x171c29345238b8e)))) (q (q (q (w 0x14a62e385288a4f 0x146a278c5c909e1 0x16f4279451b8b92 0x14762de851c89e7) (w 0x22adc5bd0abd 0x16a428f40018b52 0x157e2c2856e8a3f 0xa3227bc58509ed)) (q (w 0x154427c428d8b0a 0x5ae0b5800e89f3 0x3a0bcc179001d 0x5b4007417182e2) (w 0x5be0b7800e82db 0x3a0bbc177001d 0x19a400745518c72 0x1616338800e8adf))) (q (q (w 0x3a2c4c61f001d 0x19b400745a98cea 0x1e0038180801f 0x602005c00b0301) (w 0xa1420b400d801a 0x101c4294181883a 0x16f6029878a882f 0x121c0bd84510925)) (q (w 0x212a2e4c4910b8f 0x1c0b745cf81e6 0x91c13e45db8016 0x124230fc2210bbf) (w 0x10fc39c46398622 0x19b638585528cd3 0x19c62618755071d 0x19d620881550775))))) (q (q (q (q (w 0xbda3aac2e310a1 0xcb4193878b80a2 0x214e0dd84849097 0x574208486389ba) (w 0x219e1fa834710cb 0x21a6072835507a1 0xe62435c3050799 0x140c09a486d856a)) (q (w 0x2fc338486f8e3a 0x21c6336827c8ce3 0x14400182bd0659 0x214443ac2f710e7) (w 0x173c24d83c290ef 0x97c26e487989aa 0x21f60db848890f7 0x14fa43fc46508d6))) (q (q (w 0x86c338453f83a6 0xa6614c82d88ce3 0x16fc13e87b70985 0x15c62bd85710ab2) (w 0x110628d85950881 0xe3422b859f0aed 0xd6c16d829d082a 0x15de03087208a37)) (q (w 0x1d2a2cac41b0e29 0x1362440c2210492 0x12ce259886390c6 0x21fa441c0e507a1) (w 0x3cc43c488585da 0x7f425d487987b2 0x22262d8857e910f 0x221e26c888709bd)))) (q (q (q (w 0x208a445c47108ad 0xfec14a482385b6 0x13ec2d343f987f2 0x20161bf880487f7) (w 0x1694237488d910e 0xab4223843288df 0x223e20984a0855b 0x224616482c50919)) (q (w 0xb3e24882cf091d 0x762449c2970865 0x2641af48958406 0x119244bc4a1093e) (w 0x21b244cc47505d2 0x13ec2cc486d81ae 0x10ec16484349137 0x227e11e84de913b))) (q (q (w 0x1ca616682d10e51 0x22861e980a506d5 0xf7c451c2e90b36 0x1fdc20848a58526) (w 0x22a614e838c914f 0x124a455c39b114d 0xa4c44348ad888e 0x11fc44348af861a)) (q (w 0x29417a83d29163 0x22ce413836b0012 0x1ede2e987b704f9 0x9f245ac3b10529) (w 0x68c11948b78426 0xfac1f382949173 0x11ac188887c9177 0xb40c9487d88ca)))))) (q (q (q (q (q (w 0x22f623f84d8805b 0xb621a802d0865 0x22fe23a83490919 0xd761ae80c30725) (w 0xa52460c47508c9 0x6ca461c3a7073a 0x1194235847d00a6 0x2316225843288fb)) (q (w 0x231e21982c710a9 0x123245ac3b91169 0x22841e648c988ea 0x11ec3c684de9143) (w 0x232e124827c8f1b 0x89625a82250995 0x13722b3c2e90acd 0x227a466c4b504b2))) (q (q (w 0x127a40ac81508f2 0x10ba44fc5d90b62 0x98c26f48cf887a 0x22a61ad88a891a3) (w 0x22a2464c7f71191 0xb3445645dd8bba 0x235605c813491a7 0x235e18883090799)) (q (w 0x136a46cc30b0529 0x93443c48db8902 0x23761bb88a090f3 0x11d414a48df8e26) (w 0x238e157843291c3 0x239619382c710a1 0x2282473c3770e25 0xb9414a48e985c6)))) (q (q (q (w 0x23b60db81b291d7 0x23be14b84150855 0x1c4e1c2837b0e25 0x23a2259c4b30529) (w 0x22ec1e948f18526 0x12bc0e584a091e7 0xa5423c888691eb 0x239e1bf88e691ef)) (q (w 0x82a460c2e51181 0x32c09c449b8936 0x10ae14b842a91f3 0x170a47dc0270325) (w 0xb9438348fd860e 0x23fe184848c8e0f 0x240619a84450e7a 0x1ea2481c2e5064d))) (q (q (w 0xcec3ee47a9866a 0x21661478858920b 0x1ca4483c8050529 0x1e2c196490988e6) (w 0x171a3c5c2af0e7a 0x7622e3c4910612 0x6ac22e490b8a6e 0x215e0c888568357)) (q (w 0x1c52486c37706d9 0x22c2487c43305a2 0xaa446248b18526 0x24461868294918b) (w 0x137426c830d10a5 0xaae155832c90a7 0xe32489c35b071d 0x12a43a5491586b6))))) (q (q (q (q (w 0x2ec1ad8838922f 0xc9c172841a9073 0x246e39a82369233 0x2282474c3df11d1) (w 0x24763f583a307be 0x212a47bc73f11ed 0x1ca4425491f858e 0x1cfa490c28f058e)) (q (w 0x1362491c4110766 0x141411b4925898e 0xa54188848c924f 0x11fc492848c9253) (w 0x24ae1bb8826924b 0xf0a496c3330fd5 0x41432a492f81e6 0x24c6110868a820b))) (q (q (w 0x24ce197833705ed 0x1f9415883770e2d 0x4160838104926b 0x9f2083c4a90d15) (w 0x135249bc21f04a2 0x7be128827d03de 0x24e607b80fb09ed 0x24ee1fa83f10529)) (q (w 0x24f6122821d04f9 0x195249fc3490ee5 0x1956003800d0016 0x13724a0c30d08d1) (w 0xbb446f494383ea 0xf4c05283cc928b 0x1dd605d8774814b 0x251e1d688c90fd5)))) (q (q (q (w 0x8844a4c249122d 0xf1c3b3838c9297 0x25361a084108ecf 0x4b24a7c8671055) (w 0x7a04dc12b0136 0x7e044819f05aa 0x1d044a8c2a90529 0x255620d843a92a7)) (q (w 0x386070819b0075 0x66e15880730659 0x171a158c75b07a1 0x74c3ca49578f0e) (w 0x1f6c02683ce8f2b 0x25661778327065e 0xcb24adc33b064d 0x60c386495d859a))) (q (q (w 0x1c36219843b087a 0x1f023d9c7b3093d 0x91c3e0c4e3042e 0x286050816e92bf) (w 0xf541e9837911b1 0x1cae395832c82df 0x64a3f4c7df0fd1 0x64e219843b0332)) (q (w 0x236636b83430be1 0x1f924b0c1d30411 0x74c3e0496386ee 0x206e40d87e88f83) (w 0x23b623588ed08c9 0x5ba4b2c2af0875 0xb16197832b058a 0x11aa4b3c2af0325)))))))) (q (q (q (q (q (q (q (w 0x24341cc496985da 0x25ae0c4879a921b 0x1f944b1800506d9 0x1f9620a849e86db) (w 0xabc27f872b1069 0xddc1ca87168e57 0xa1420e879a92db 0x8240df82328f37)) (q (w 0x25c6126863092df 0x25ce01380290875 0xdaa4bac5af0949 0x161c1bcc3d306f2) (w 0xde61bc83d48b0f 0x245a3d7c1d30f5d 0xb24196497784a6 0x17c2164c33b0926))) (q (q (w 0x25e61ff873302ae 0x20ac3f983f50821 0xc1c195497b875e 0xd0403a84111056) (w 0xcb40cf802292fb 0x1d44be8493010e 0x1ccc46c85f11022 0x8e4bc83ff0e86)) (q (w 0x2382408c4a90db5 0x24b420848d98f12 0x24b60e9895e91c3 0xaf24afc4150da9) (w 0xccc41542bd858e 0x25f620a84a092f3 0x11aa4bfc44d0919 0x17924c0c4670612)))) (q (q (q (w 0x26162f6898380de 0xe3a4c3c06f0f09 0xba429649898196 0x190407586248a5b) (w 0x3ac318498b8d22 0x119a4c6c69d0c9a 0x32c3ab498f88ee 0x1f363e685208eaf)) (q (w 0x1c32c49918492 0x154232cc00d0016 0x264e00680070016 0x137c26d83850975) (w 0x124c1868486870b 0x227415c4995891e 0x12e43e884ba932f 0x114616884508973))) (q (q (w 0x123a25dc7f70925 0xc3c09647d188e6 0x3824ccc3f50822 0xd8c14a40e185a6) (w 0x266e18487e286c7 0x1a12014c0291219 0xa441fe490d882a 0xa524cec7ff051e)) (q (w 0x22521a6c347069a 0x137a44ac1e70122 0x1114247499f8e7e 0x1fac1a289249343) (w 0x1fac39f88bc9347 0x1faa45ec44d098e 0x1f6c24689a588fe 0x1f2422c48bd917a))))) (q (q (q (q (w 0x1faa4d3c1a7107e 0x22f44d149a9924a 0x26ae16d8644917b 0xf424d6c34f0529) (w 0xb4422949af821e 0x11620cec4c9033a 0x111c14a44c9834e 0xbb419549b188ea)) (q (w 0x105438784e49367 0xa4414983528e1f 0x26d616d86f286a7 0xa4c1f7848509c1) (w 0x26e63f9832a936f 0x26124ddc28f1055 0x23624dec33f06a2 0x23664ca84cb0702))) (q (q (w 0x23524dfc44f1329 0x9bc31e48d5828a 0x11e426f49c184d6 0x27161f1872c9387) (w 0x19f24a0c3051281 0x12dc14a49c780de 0x272e1d0858e9393 0xc5c20287f90cfe)) (q (w 0x8e1c380228ff3 0x25fa2edc00d0bb5 0x139c3c9497f8676 0x262620389888f27) (w 0x1c8a489c3ff1225 0x100445447238806 0xd76203835c9153 0x24da490c2cd1241)))) (q (q (q (w 0x101c47c493789ce 0x1e6e0b4879a91f3 0x24b22eec4010bb9 0x5ec4df492d8296) (w 0x207e273881e937f 0x1cc23aac28f0ea9 0xffc3b3473189d2 0x7be27481ee8ecf)) (q (w 0x25aa41cc4031071 0x107c334496b82c6 0x1dd620387748cd3 0x15c248ec3ad1239) (w 0x13ac417457189d6 0x1f4001807e905f 0x1fe1ff891480fb 0x2642411c4011045))) (q (q (w 0x101428d491589d2 0x20561f488148a37 0x46e00180050235 0x10b24c8c8a50fd5) (w 0xbb416249cd882a 0x119402b81b2939f 0x2604244405788ce 0x342d4448988ce)) (q (w 0x10ea4e8c0070016 0x5f40f14997932e 0x275625486ce93a7 0x17a01cc2d50071) (w 0xd6c24f405f862a 0x120425c88da85ab 0x236e1fa87e28973 0x1bda4ebc00d02d5)))))) (q (q (q (q (q (w 0x147c2a749d98952 0x276e20788e48a9f 0x27761cc82c70b85 0xeb43fb84830921) (w 0x17343c944838fd6 0xa7432045cd89ce 0x1c742b5832093bf 0xc44248861493c3)) (q (w 0x203e205880f0fc6 0xa5416884930c29 0x203e40783df07ba 0x18524f1c3a10e7d) (w 0x1832407c80f067e 0x1fec30584051396 0x209426e47fb901e 0x2c003800e901f))) (q (q (w 0x1c0b6400f801a 0x1c28b4825801a 0x19f24f2c00d0016 0x18a24f3c6b9030e) (w 0x4dc39189e981d6 0x27b6222802c93d7 0x27a22d5c1a70b55 0x2e430649e981fa)) (q (w 0x69c34349ef8196 0x3f430d49f18cf2 0x100c32049f381e6 0x2ec34949f58802) (w 0x19fa4fbc6070c7a 0x27e64f786050176 0x27ee0c380b90c21 0x2c00680070add)))) (q (q (q (w 0x1a2c0c386ea93fb 0x28061a1849293ff 0x2352501c0cb0419 0x52413e48d581d6) (w 0x7441074a05842e 0x281e27586f483a3 0x282630881490c91 0x282e3c483810775)) (q (w 0x21248dc91b0789 0x13a426b4a0d837a 0x284625484d2941f 0x1162509c0730f1d) (w 0xbb40524a158b3e 0x28661768848942f 0x286e03882ef0655 0x132a50ec0f909d9))) (q (q (w 0x147423744cb888a 0x118e231832a88df 0x11a228ec9270a41 0x1cca493c47505d2) (w 0x189a50fc74705da 0x18340a385ef129e 0xccc3aa4a218292 0x23a614988e89447)) (q (w 0x1f42512c0c709d9 0xc3441547d18892 0x12c61b984b0944f 0x4b2514c3ad114d) (w 0xebc1a6412d8706 0x74c2eb4a2b8822 0x23641c08830945b 0x1dc4418c9a10996))))) (q (q (q (q (w 0x110a46cc6c70d96 0x28be21684310586 0x12443c483110529 0x28ce42e88a71463) (w 0x28de0ab8a3586a2 0x28e613886cb0bde 0x125251dc445128d 0xedc1888313003e)) (q (w 0x55c1a884110fd6 0x83a00fc6cb0bde 0x280251ec1c50266 0x287251fc6cb0ee2) (w 0x3045124a1d81ea 0x1f360d387cc944b 0x2384520c3f50fd5 0x291652084109487))) (q (q (w 0x12c625084b10949 0x13ec29185bb0302 0x12b42504a4789ea 0x29262c581730302) (w 0x292e034806309ed 0xd44526c4730921 0x1042527c6cb0bde 0x294e0ab8a5186a2)) (q (w 0x219252ac82b0c19 0xfdc26f4a5786a2 0x296e4fc864294b3 0x2232518c37f1461) (w 0x289e1f08411144e 0x2b252ec33f0925 0xc3404d84e1096a 0xedc1d68999061e)))) (q (q (q (w 0xfdc0a88a450fd6 0x26e12182470c4e 0x2b6321826f1471 0x11ac02780530589) (w 0x12d61378642861f 0x8ca1a4c3491359 0xd3c3e74999834e 0xfee1fd8470935b)) (q (w 0x22da52fc2fd08e1 0xcc2d081a10ab2 0xb7415c84130992 0x280421a843908da) (w 0x11240c7848f0926 0x111c1a78492831f 0xbf42d384708343 0xae6264845d09f6))) (q (q (w 0x20fc3e687c9039a 0x133433086c5082a 0x267a16ec693034e 0x63c2a1434f859a) (w 0x1a4c4d085ef0902 0x1b2451c8445044a 0x20fc3e4845c831f 0x16645174225882a)) (q (w 0x295245bc4fb0b43 0x284252ac9170442 0x17bc1a8849108da 0x13a438585cb0d96) (w 0x284636686930492 0x1b3a530c4e90cd9 0xf8c4324a119422 0x1ccc4748a5490cb))))))) (q (q (q (q (q (q (w 0x92451c826f0e8e 0x1a4c36786cd1422 0x295603787229423 0x298e1a0815d1489) (w 0x4dc03785ef0d66 0x11d43f54a6581fa 0x28442f783510922 0x5445214a678d96)) (q (w 0x29a651187ea9487 0x124420a846d134d 0x84c365835111b2 0x13a4530827d0bde) (w 0x284434986cf0492 0x1cca46cca670d92 0x288c243401f803e 0x28fc2488483084a))) (q (q (w 0x1d1c2f786cb06a2 0x299c46c826f003e 0x293c00fca391422 0x121e52581728907) (w 0x140c0e681d70e46 0x1b14352871d1082 0x3f40d384eb0cc2 0x1b3424186c90d26)) (q (w 0x13ac33640ad815a 0x187c313466d8d9a 0x1044415815d0c1a 0x1b2c2f7893f06a2) (w 0x2b436183e10cda 0x7c34986cd09d6 0xb740c786c6815b 0x29920c7c6c90d96)))) (q (q (q (w 0x26c31386430a32 0x7c361818f048e 0x26e05684830d26 0xcb4363843d11dd) (w 0x26f43598861091a 0x140c391806100de 0x8dc2a4854b0b22 0x12d40d3812f01fa)) (q (w 0x269436186c90d26 0x7c24186cb1472 0x26e056809b04ee 0x26c1f089a30d95) (w 0x1cca04dc01f015a 0x26c51c80ad84de 0x1d1c19f8490831f 0x26c3658a3904de))) (q (q (w 0x16742e0882e84ef 0x1314121870885bb 0x124c505843d1032 0xcfc415860d0442) (w 0x138c51c826f0e8e 0x11fc0c786cd0136 0x7e3658277003e 0x1faa13bc26f0e8d)) (q (w 0x9bc3a3848391d2 0x28e404d801f031e 0x26e0af8a2a803f 0x63e0a881090e59) (w 0x7c51c8a210969 0xfc43fb8a44803f 0x131610c8620896b 0x186a28cc4491401))))) (q (q (q (q (w 0x1434081454992ee 0x113c344410389e6 0xa0c1c944f38caa 0x153c12a450d84fe) (w 0x152e14e854c84ab 0x40a2a7c21509e9 0x268230fc06500d6 0x18447c46558376)) (q (w 0x1c2603489388cdb 0x23661a1844f0925 0x1812477c9c70c75 0x40a498c5391262) (w 0x2fc300493f8cca 0x4e24bbc38713f2 0x269605d89a380de 0x244a412c00b1049))) (q (q (w 0x11924d3c5150aea 0xbec17048eb91d6 0x17ec10c85e885c3 0x1bda4e3c27d05f7) (w 0x168a505c63104a6 0x1140d64a1189da 0x28ae07e886e9447 0x1c8a51fc2430ec5)) (q (w 0x1c7428e85030382 0x12fa527c0fd0492 0x21c2530c423083e 0x21c6327863b0432) (w 0x299636180cb0d01 0x49a533c0590255 0x98c5334a6b80b6 0x13640fe826494cf)))) (q (q (q (w 0x1e963d286f083fb 0x62a067c509019d 0x293a0c5c4f50a4e 0x10427b450989d2) (w 0x131626286328083 0x149e33e82190d7d 0x2c003800d0b09 0x74c1ad84a4949f)) (q (w 0x1b84356873894db 0x6e409347398cde 0x40427b426784ce 0x69c11c40ff81fe) (w 0x29be23f88608473 0xd6c48981310785 0x29c60c389cc8263 0x18cc32780eb0f21))) (q (q (w 0x1bba539c69f0df2 0x18f253ac69d034e 0x180253bc69100de 0x2ec30b4a5594aa) (w 0x29ee14e86e894f3 0x29f6305898b1039 0x21ba53fc2ed11d9 0x15a4c5c9871316)) (q (w 0x3f436d4a8188e6 0x29cc3784a838d42 0xf3e08683ce94e7 0x243a542c81f0ded) (w 0x1c4eb4a87855e 0x1c2c3cb400b8016 0x1244184884a8f2f 0x1a524ebc2af0e7a)))))) (q (q (q (q (q (w 0x11aa544c62301da 0x21f44504a8b82da 0xe2546c29305d2 0x6f402f4039833e) (w 0x67e0ff897680bf 0x1d5a25cc17f0971 0x10842374757880e 0x25de20289a488df)) (q (w 0x24fa41dc4071075 0x10841fd46a78d4e 0x7260b381c887f7 0x278249fc409130d) (w 0xffc09849878802 0xffe44c8a8c8263 0x27220dbc1b71049 0x26963ad84dd1162))) (q (q (w 0xeea4efc9df0c91 0x3cc31a49e190ba 0x1a541ec8622951b 0x4b61f8812c951f) (w 0x51632681450c61 0xfc620886ff1141 0x27aa548c3af114d 0x2782549c71d0a06)) (q (w 0x1b4a3fec7fd123e 0x104248fc62d01e6 0x44854a9587c2 0x5160a286149217) (w 0x8d23c9ca8f0f25 0x2a5e1268a8f81d6 0x27a21a3c3470fc5 0x190254cc0e50562)))) (q (q (q (w 0x27a43224a7d94fa 0x5b42444a9b93e6 0x122608688f282db 0x2a7615387410529) (w 0x2a7e055815901c5 0x299c09482610019 0x2ac01a803707f2 0x299e1f683d0801b)) (q (w 0x1060b980130081 0x2a860b381690949 0x12e2551c7730529 0x2a9654087b1036a) (w 0xc9c553c3090921 0xcd45514aa99096 0x154c3db4aab8526 0x6d454047b78e16))) (q (q (w 0x8842d64a818f62 0x7de0fb89428b5b 0x13ba4a1c7a9064d 0xcb202ac055009a) (w 0xd0c50d44ef8686 0x192c20386c89437 0x2abe17187ea955b 0x29a61378a690e8d)) (q (w 0x1114558c4070c99 0x6441598439003e 0x9ac137874714d2 0x1ad2534c0ad0746) (w 0x27d64fa86450812 0xe8c5344ab384de 0x20ac417860094d3 0xa522cec59d0b82))))) (q (q (q (q (w 0x7a155c7f30556 0x116a55ac26f1562 0xb8c248846d0b3a 0x2ad4426833f05ae) (w 0x69c53487830e8e 0x101c4e0826f155a 0x239c3f9459d803e 0x16741768849156b)) (q (w 0x1676135826f0e8e 0x1fcc14a82e31091 0x167406b83a112c6 0x193420486bc9093) (w 0x192420486b892c7 0x2ae61a385f8956f 0x258a55dc1490c15 0x1f8a424c26f1092))) (q (q (w 0x16744268abd85c6 0x23fe1a288fe909b 0x17dc2f583190bd9 0xf4c08d815d130a) (w 0xf7c4538ab711fe 0x102430543198526 0x152432848ff8c02 0xec4e982108a93)) (q (w 0x35c002802f01c2 0x63422883188077 0x57403e803b0306 0x235c1e983950236) (w 0xa3c13584910b8e 0x29a445888a7068a 0x1f8c1ef8293074a 0x9bc424884d0b3a)))) (q (q (q (w 0x64415a89548077 0x11f201dc59d0076 0x10643f1852d05d2 0x1f6135859d0076) (w 0x5f4108826b03c5 0x1242070c453033a 0xe8407089b10fee 0x21b415a843906c2)) (q (w 0x35c01d807d0322 0xee53480050b3a 0x100c324407d815a 0x100c32840ad8da6) (w 0xdb44fa40e18db6 0xee03e80d70076 0xea014c0050051 0x100435e403b84de))) (q (q (w 0x10042f8407d8dae 0x1f4c2008810831b 0x78e3bd8998833b 0xc662a884090a2d) (w 0x10e632884090d81 0x114636b84030c99 0x1802229c0510659 0x1a5223ec60f0806)) (q (w 0x101c2a845178806 0x101c32445518e5e 0x2ac4365459d8d8e 0x2408c85869023) (w 0x212601d85848b0f 0xb8c1d083630fb1 0xd8c4e580a486c7 0x212406a83670576))))))))) (q (q (q (q (q (q (q (q (w 0x192a15dc8110076 0x11421b1c6d50806 0x1344dc42bb8576 0x20443bb83d306c2) (w 0xa523ecc2bb05de 0xbbc40887f30fba 0x1f641ee83df0576 0x192c20486ba8577)) (q (w 0x114415d89628fb3 0x1f7619987e28577 0x5fc0dd87bf1031 0x1212424c3e1111a) (w 0xf844468849128a 0x44c331448591d2 0xa4c18488a08cc7 0x1b3420286be909b))) (q (q (w 0xaee13782ba90db 0x180432f82dd0991 0x9ac00f84071382 0x22342368aad067e) (w 0x1fac41589090f06 0xcfc3aa859d07c2 0x255a4a2c7330576 0x1d543f589db143e)) (q (w 0x25143aac733067e 0x1e1c2c749458576 0x1e1e399833f0822 0x2a8a4a2c2bb128a) (w 0x255619f839b0742 0x26e63fa83950799 0xe8c1d0840d0b8e 0x26e24e9c955067e)))) (q (q (q (w 0xaec4e982ed081a 0x26e44e584109373 0x26e615d8945067e 0x274e4a289550575) (w 0x145e13585171381 0xc442088143122d 0x1dfc23e84910442 0xcfc1d183a50fc6)) (q (w 0xc442e44a6981c2 0x172655482a70922 0x38428b824914d1 0x251415d89b913a6) (w 0x239417689568a2f 0x145e1378516928b 0x9da4abc3771165 0x4641e942778a2e))) (q (q (w 0x16b43f249b985d6 0x16b627188d706aa 0x152412484090d21 0x152621c8221122e) (w 0x11d43ec84a90b59 0x23fc55184910872 0xe941cd83a10fc6 0x2adc15d83a30f02)) (q (w 0x145e28b827713ea 0x16b636d84010d81 0x9da28bc26f0a2d 0xaec28b83450fc6) (w 0x18f44a5860084ef 0xf4a15dc01f080e 0x116a28bc2ef0a5e 0x1d14446846d05ba))))) (q (q (q (q (w 0x20ac0d382bb0c02 0xb5c50f82e3155a 0x154420380a51382 0xec3c18517003e) (w 0x50c3a3873304d6 0x9dc16588110822 0x234c14a42bb9022 0xaec16ec3df07ba)) (q (w 0x9bc13b87331022 0x106c4eb87148577 0xe843f182e31206 0x9dc39e82af0746) (w 0xd9c3e143dd8576 0x165238ac9b90632 0x235c4434595872a 0xc640858548910f))) (q (q (w 0x1c541e883cd05d6 0x1f8c2088143110e 0x23fc3c0839b0076 0xbae1ee82bb074a) (w 0x221e34884090c79 0xe8413b859505d5 0x4342a442778576 0x14b4052831911ee)) (q (w 0x23fc13b826b05d2 0xe6c1d087e30286 0x1e0415d8411074a 0xaec4e5803b07ba) (w 0xee15d83a304de 0x2aca0c6c18d0bd9 0x18a201dc3dd0076 0x1d2a13bc6250802)))) (q (q (q (w 0x221a0cec253033a 0x10e4254826b1102 0x50c1d187811162 0xe9447f87e31156) (w 0xf7413782bb0076 0xf7413789f51396 0x10242f2403b8576 0x1f8c3a342bb8bda)) (q (w 0xbae01d833f068a 0xc661d188af0fc5 0xf761cd834d0575 0x18f2200c7470076) (w 0x10022a4c693080e 0xbac408803b0fba 0x102433e403b84de 0x141a175c03b0c76))) (q (q (w 0x50c440440189c6 0x23fc21c84a90822 0x1d1c1d18781074a 0xc5401080828813) (w 0x25cc248843b0576 0x10244438715056a 0x1d1c1d187e31162 0x243a010c9630836)) (q (w 0x175424f84131132 0xe5425484c30b7e 0x23dc2cd843906aa 0xe841cd84e30042) (w 0xe9447f821b0fc6 0xbac3a383a30f02 0xd542e383cc8043 0x130c2df85d50fca)))))) (q (q (q (q (q (w 0x138c45884390952 0x23fc10d87e30742 0x1d1c1d18781074a 0x258c55b87d905d6) (w 0x22644b142b58042 0x1f8c0108419056a 0x21ac41340218e8e 0x841ee8746856b)) (q (w 0x18ec10c87ae8043 0xc9a15dc03b080e 0x8455e83cd072a 0x18ec203867e85d7) (w 0x25cc3c743158076 0x20442a8841b0eaa 0x843bb841105d6 0x28e415d854887bb))) (q (q (w 0x1f0c1ee42bb8076 0x1fac3c187450576 0xaee175802111d2 0xf7616388ad121d) (w 0xeec1ee89451021 0x1fac41582bb06ee 0xbac20d802111d2 0x8450f88de8577)) (q (w 0x98412c811a87bb 0x111c2248007134a 0x1e3c1598027086e 0x197c2538794804f) (w 0x101c0cf85391032 0x46c51c8549024a 0xaaa08dc3150076 0x58440c80730702)))) (q (q (q (w 0x167408d89af047a 0x212420d882b004e 0xf7415d84850822 0x8417588e90fd6) (w 0x151c51f402787a2 0x82c253853b09ba 0x18040e9821b0712 0x28e42a48407033e)) (q (w 0x39401385510f86 0x20ac18a803b07a2 0xf7415d85170f06 0x8417588e90fd6) (w 0x46e3c483ba804f 0xaec242802706ee 0x23a441587eb07ba 0x1f74013c02105d6))) (q (q (w 0xbbc2c3423d8042 0x9c19f88108557 0x1a02010c23d0042 0x9e01d863b0806) (w 0x2aa420a82970a99 0x16fc2c689d7015a 0xe9423e821b0986 0x9c4fa873309c6)) (q (w 0x841b1877f0952 0x1142013c02108a2 0x27d401380ad867e 0xb943f140278042) (w 0x124423a87e2847b 0xbae11e873c8577 0x9c39982bb08a1 0x27d4056802101c2))))) (q (q (q (q (w 0x8439983a30042 0x106c4eb8a86804f 0x1ccc4aa8450815b 0x86010802713ea) (w 0xe8c1cd83a111ed 0x3860cf8a5a804f 0x204218ac9cb0041 0x843a3840d0f0e)) (q (w 0x234c4a24315862a 0x1cf4183878a86c7 0x8419f83dd8b92 0x114418a89f50e66) (w 0x8439983a10e7e 0x18e43f14403862a 0x27d40108733067e 0xc1c43e4407862a))) (q (q (w 0x10643f180210e7e 0xe84201840705d6 0x102c18a873313ea 0xc5439983a30042) (w 0x17ea175c13d0043 0xf4a183c02102ae 0x1f8c20882eb154e 0x100e0ab85f8862b)) (q (w 0x282c3a544078042 0x840a8814313b2 0x104418a84068813 0x6760ce85ac862b) (w 0x632203c5450d21 0x84208831502ae 0x10de0c38726862b 0x67221cc26d0d41)))) (q (q (q (w 0x1fe433e419d8296 0x67413b44518076 0x86c39f87e307ea 0xe943fd89cb0f32) (w 0x1c9a0cec31508a2 0x19d401042778396 0xc560ce87430b1e 0x24aa23ec4050d81)) (q (w 0x1d0c2c783150526 0x101c3124315833a 0x24c451c84050cfa 0x5441e880e5022a) (w 0x104441583770286 0xa543a180210076 0x1d0c2c78315114a 0x52c2f1419d833a))) (q (q (w 0x1a2421b86e8862b 0x12a45058730880f 0x6742e387ee886f 0x24c405684090042) (w 0x674010803b02aa 0x8403a80848813 0x121418a8436890b 0x1fec1eb83fd0626)) (q (w 0x24ec01d89310dee 0x217420883a507ba 0xc1c204c19d0812 0x10441ee86f4860f) (w 0xc1e0ce8409060e 0x255401084030821 0xc1e183819d0e7e 0x10640ce831111d5))))))) (q (q (q (q (q (q (w 0x1cf41cd87e30fda 0x67411e80210656 0x5dc0b6423d860e 0xe5409d832882db) (w 0x104401083cd07a6 0x8f40ce8abd0b1e 0x8f61368020833b 0xc1e011803b1472)) (q (w 0x9b451c4329833a 0xddc17583d087bb 0x10440aa819d0776 0x676194858f0042) (w 0xec1ee82eb8742 0x5b2194c0230042 0x11f4367416d82e2 0x189c202862487bb))) (q (q (w 0x840ab880a8807 0x1ebc348440985d6 0x28e44988451080a 0xf7413683b50ffe) (w 0x21b40ce80210076 0x1024400840905d6 0x1c5a204c329033a 0x67414882c7027e)) (q (w 0xd8a21bc0210812 0x67414888a707c2 0x10dc17584090652 0x1c5c03a85f885d7) (w 0x6741488021058e 0x19f20cec2eb0812 0xbae01d867f080a 0xca630584050c19)))) (q (q (q (w 0x1a1c31087910cf1 0x102622288c686c7 0x101405f892d0d21 0x10de175803b1472) (w 0xe8c201832904da 0x840aa8151033a 0x6741d1830688a3 0x12164df89ec88fb)) (q (w 0xe8c2288aaf1141 0x11f40ce840d075a 0xecc2c78410881b 0x67623e819d081a) (w 0xd440c6440d8816 0x67203ec07d033a 0x1f740ce418d8632 0xc1e183807d08a3))) (q (q (w 0x22aa23ec40f0339 0x2ae40ce834b0b1e 0xd2e23e8307033a 0xbd223ec3a51261) (w 0x1cb418342f5860a 0x1fdc1bb82b489c7 0x20342068307033a 0x86434445078696)) (q (w 0x145e01d819d067e 0x1ebc29dc26d0d39 0xc5c010876f0a2e 0x1a2437a834b0d96) (w 0x674283833f0076 0x74c08a869c8a8b 0x129c1bd83890562 0xa542a288630a2e))))) (q (q (q (q (w 0xec36586f50d12 0x10341a583070042 0x141c19c833f0666 0x2fc3e04115833a) (w 0x1a2430a869d1416 0x840a881430076 0xcfc01d834b1472 0x4241f184e28713)) (q (w 0x10dc20086250286 0x1a4405f82170492 0x84175832907ba 0xd2c51c8405060e) (w 0x1cec47042eb8076 0xbac1c4819c87bb 0x4541ee83068713 0x9b41758389033a))) (q (q (w 0x10dc20143898042 0xca4010815107bb 0xf2c48e434b8696 0x67415a834b0e5a) (w 0xc1c1c483e1022a 0xcfc19c84b2856b 0xf8408a819d0666 0x8f415a434b860e)) (q (w 0x4541db83890696 0x8413682ea822b 0x8c51c8451056b 0xacc3d640238076) (w 0x2940b680790077 0x221420c858f0cc6 0x454010802305da 0xad419c833f0666)))) (q (q (q (w 0x1d0a011c23d033a 0x8a03cc023074a 0x2294415416d874a 0x1e40b68023022a) (w 0x8e0ce802312f2 0x8a03cc30d08c9 0x5b601183e1031a 0x8c1f0818f0041)) (q (w 0x5b41ee8328831b 0x1f40c6802104da 0xe944c88a2682db 0x8403e816d02aa) (w 0xc1a010c1150046 0x67408a8021156a 0x8e18a85e08043 0x1f6303814b0c45))) (q (q (w 0x178a08aca8d0db5 0x3f41e1416d828e 0x52c314418d8042 0x51c314418f8c1e) (w 0x5242ff419d8c8a 0x3cc126891a847b 0x71215ac2db0042 0xbae01081870a62)) (q (w 0x124422784771325 0xc2c31c43078926 0x8f60a3823c8617 0x1b6218ac4eb0d7d) (w 0x13ac37c432989d6 0x52c30d433989d2 0x18d21a5c23d0c02 0x13a436d4389828e)))))) (q (q (q (q (q (w 0x17d40c385e887bb 0x100e27486f68803 0x10160c389fb0c91 0x103637481870d11) (w 0x192a21bc0211041 0x11cc4cf44519356 0x5b60b685e489c7 0x4d2283c7d30d7d)) (q (w 0x8409c41358042 0xe36010838c8273 0xf1209bc021026d 0x841e143c58042) (w 0xf0601083c08787 0xe4a1c8c0210721 0x841c743938042 0xf1e01083c6871f))) (q (q (w 0xc7218fc021063d 0x84190431d8042 0x145e01087848643 0x20ca298c021103d) (w 0x8442145458042 0x154601088448a93 0x174a2c3c0210e15 0x84290458d8042)) (q (w 0x165601085d88a43 0x1c722cdc021107d 0x84272459d8042 0x16b6010867089cb) (w 0x21ba2e4c0211081 0x8443c45d38042 0x176601089148bab 0x1c3a313c021125d)))) (q (q (q (w 0x8444f46398042 0x134601084d08cc7 0x1732338c02113d5 0x842eb45cd8042) (w 0x19d601088d48baf 0x892349c0210f99 0x8443842258042 0x1476010851c8e17)) (q (w 0x1422286c0210a19 0x8451645098042 0x1c560108a848e1f 0x1e5a38ec0211525) (w 0x844c547318042 0x1d0e01087528e67 0x268a3a2c0211455 0x843db47478042))) (q (q (w 0x1d0e05d87428043 0x18ea3a5c5790721 0x1b3a070c9f901c2 0x2abc472475389d2) (w 0x18623aac3a3067e 0x13a4360476f89d2 0x1dfe23b84908eef 0xe4a3c0c4e90ca1)) (q (w 0x1cd431347838ea2 0x1cd6171873c8c4f 0xcde39e83371185 0x29ba012c0250051) (w 0x3ac09b4029868a 0xdc404b855c8f0b 0x15761b38834812f 0x4d23c3c4810921))))) (q (q (q (q (w 0x23605880d9011a 0x11a2058c71b0a41 0x69c2e440d988f2 0x36617280d88f17) (w 0x1e3e16682c7102d 0xf1a21bc35b086d 0x7e426e479186b6 0x1e5645e864e83f3)) (q (w 0x20723cbc4150de1 0x18640a480bb134e 0x106c4634799876e 0x1dd23d6c445128e) (w 0x1fd4195829700c2 0x1fac43385fc8f5f 0x3b43cc47b78672 0x1d4c3d78aaf07ba))) (q (q (w 0x100c3f583450746 0x1dbc3db86350296 0x10e23ccc339076e 0x1e643c087b7022a) (w 0x1e7208ac339155e 0x127c25280b503d6 0x15d42d8845d1226 0x16042bf82a10b3e)) (q (w 0x105408a83c70ece 0x124c1ee876b06b6 0xb5c1728aaf0de6 0xedc3b783a30ea6) (w 0x1ac419c87eb068a 0x214208ac4030dca 0xecc1d181150596 0x100c19c87eb068a)))) (q (q (q (w 0x1fac1a28490822b 0xf7221cc4030672 0x11d4379851b123a 0x1d4c376843908da) (w 0x1fac08a87770746 0x100c3d684030672 0x45608a83390746 0x4521eeca1108e1)) (q (w 0xce43f58345154e 0x17a08ac4e90806 0x17e19580830096 0x4541d18955140d) (w 0x100e275869e8673 0x10e6365835b0dad 0x21622c0c26d02c1 0x25fc3d4829510c2))) (q (q (w 0x11fc22688768d63 0x293424882cb0926 0x1dae1d98a068ea7 0x27423b7c4eb0de1) (w 0x1e243b5477789d6 0x49409d81608f03 0xcfc208882b065a 0xac43ad838109ba)) (q (w 0x1e04171829506ee 0x4f40b0413b822a 0x1374208882b024a 0x4ec19181150702) (w 0x1d6c14a83770562 0x49617181150f02 0xb8c09287eb140d 0x1d6c46e87bc824b)))))))) (q (q (q (q (q (q (q (w 0x49408a87810672 0x5d40bc8776824b 0x13ac30b413b82ee 0x1dd409f864e827b) (w 0x50c03083af0c2e 0x2a8c27586cd09d6 0xcac3fa82970672 0x1e0408a873f0822)) (q (w 0xa414a4161867e 0x1e0419f83ad10a2 0x5860b081150672 0x1843ba813f0c99) (w 0x50c193832b052e 0x47c49186cb0c2a 0x58450383ad076e 0x4fe3c08339022a))) (q (q (w 0x6a405a801b07b9 0x244c03f83c10602 0x15e42c1845708ba 0xd6c2d985b50b3e) (w 0xa541d68a0680ff 0x1e0408a82e51212 0x2aac43a4161827e 0x454503833f02c2)) (q (w 0x4fc09287810672 0x1e0447e892482eb 0x4fc0ba87eb022a 0x133403f87b282ef) (w 0xd6c37786ad0cde 0x1ba430a86ef082a 0xc240bb86cb0dae 0x45447e81610fd6)))) (q (q (q (w 0xb5c09287810672 0x47c0ba83b7027e 0x1fe0ba8781075a 0x1da40a884eb0c65) (w 0x16020bac0f301fa 0x45426e817784be 0xd6c0ba876682f3 0xa5c0bc801f0806)) (q (w 0x14419f832d10ba 0x58417b8a070652 0xe041bf83ad075e 0xb5c09283390526) (w 0x12445034179827e 0xeec19f882b0612 0x4fc3c08339140e 0x3cc3b3432382f2))) (q (q (w 0x1f9c32643dd86b6 0xf743b3863101fa 0x1e0408f43dd86b6 0xf7434e411f82f2) (w 0x10cc14b8177003e 0x136426f841b098e 0x1fac01483090dae 0x47c47e841102c2)) (q (w 0xb5c03f8323076e 0xce43c08125027e 0x1d0436b407f822a 0x47e08a80e501da) (w 0xb8c03088390dad 0x1d0c14b83270e2e 0x193430a811f0d96 0xeb43f580290c62))))) (q (q (q (q (w 0x55c0a181150746 0x1fc208815f02ba 0x4fe3e78906824b 0x16aa0b0c1a10529) (w 0x5de23683cd05ae 0x212c14b87430279 0x7c2018a9902ee 0xddc26e824304b2)) (q (w 0x1ddc0b082910702 0x24243b7813f0902 0x1da428c87730fc6 0x50c08a8125140e) (w 0x10440af815d02ae 0x5dc201412580fe 0x1374121876f100a 0xbdc15880e50702))) (q (q (w 0x10444aa89db10e6 0xa441498909024a 0x4f6503811506ee 0x1ddc039803300bd) (w 0x4f43e182590276 0x242426e848105ee 0xe041bb880510e6 0x1fc0ae82910526)) (q (w 0x281c08a895513b6 0x255408d81250822 0x10440af8115140e 0x2abc1e6403380fe) (w 0x15d41c783550872 0x47c05d881d0a2a 0x18c432686150d96 0xecc1d689a9052a)))) (q (q (q (w 0x5740af80330746 0x1fc208814302ae 0xd0403f4033822a 0x1fe490873e80bf) (w 0x45402f803307c2 0x46c3b582948237 0x45401983ef07e6 0x1fac3b7403380be)) (q (w 0xcc3f5831480bf 0x13ac3f586ea8237 0x122c28d88c7023f 0x46c3b6803308da) (w 0xd1408a890900be 0x106c4138329111a 0x4541cd83ad1212 0xddc1a2840b0066))) (q (q (w 0x2fc34541258fee 0x124a09dc4eb0c2e 0x1ddc08f813d8892 0x11b424082590a36) (w 0x5d4201888d09ba 0xe042b9857d078e 0x46c16d812510ba 0xe6c3b6835b00be)) (q (w 0xddc48488270652 0x454019837f0526 0x5d42d5413f875a 0x11b4121826b0806) (w 0x21741c0888d09ba 0x4ec02f82db024a 0x46c09f83af1226 0x209c194839b0eda)))))) (q (q (q (q (q (w 0xcc1bf83771212 0x17e14983ad022a 0xa543f182d1118d 0x4ee1f088b28237) (w 0x15f444683d70781 0x146c1ad857308da 0x4ec19482db1152 0x4543f1811f0eda)) (q (w 0x47e3b78033062a 0x46a09dc3f31161 0x4ec484811f0836 0x17e02f8033022a) (w 0xfcc492411b8fd6 0x17c09281150236 0x55c1a6841080bf 0x47e13786888237))) (q (q (w 0x185405d80bf0c9a 0x281c1d186cb076e 0x5244bb412580be 0x58608d85f8827f) (w 0x1c6c09f81758c9a 0xd6c092838f0af6 0xedc30a83a30d96 0x281c1d6829507e6)) (q (w 0x49608a805f0ed6 0xa5408a83f302c1 0x17c50383ad0ed6 0xe3c3a8813482c3) (w 0x235c1e9835501ca 0x10cc37441778612 0x16bc24f841502f3 0xe3c00285731026)))) (q (q (q (w 0x106c019835506d6 0x136426384a708aa 0x185405d814902ee 0x1b2c0b0864d076e) (w 0xfcc09286d70746 0x4543b583ad052a 0x5e217bc05f140e 0x3943a18297053a)) (q (w 0x106c26382f70fbe 0x2ec0a4817709b2 0xe8c36581610c9a 0xa541f983b70c2a) (w 0x11543b58a07075a 0x45402f81250dae 0xce01986bc824b 0x5d40a4806f1071))) (q (q (w 0x1b2c37788a50dae 0xfcc1db86150746 0x1dac50383ad052a 0x17c0198125022a) (w 0x17e3fb848c8067 0x18ca08ac8890785 0x1204468412581da 0x9f42c3855282c3)) (q (w 0x216a0bbc03302eb 0x137a0bcc465060a 0x12043d8830b036a 0xc2605d838e85ef) (w 0xe4a18ac1491039 0x51c31243238af2 0xce6292859a8653 0x12421d9c26d0c85))))) (q (q (q (q (w 0xecc00f43c38686 0x1fc427243b39442 0xfd61fa8a6a87bb 0x100e4dd893b1521) (w 0x140c21cc0330b39 0x1392245c13508cb 0x754107451b8b3e 0xcb417189508a4b)) (q (w 0x1cfa2b9c7190656 0x160604d857b876a 0x1cfc1f784470975 0x100e0ad84028977) (w 0x12f43ac85870e21 0x8061008a2e8b57 0x267a2d9c3051211 0x16cc20d45b58e52))) (q (q (w 0x106c23984690922 0x11cc2da45b38d96 0x28e411d86cb0b6b 0xd3e239834e8c4b) (w 0x16ce20d86250b65 0x189636583510bdd 0x124c019843d0b55 0x1b2c36689d50c4a)) (q (w 0xd4424945b38b66 0x17bc2d984450e23 0x1b2a2d9c6cb0832 0x27542d54741949a) (w 0x1834018802e8e87 0x8241078217015e 0x1e6c04581d50e5e 0x184033806d0bde)))) (q (q (q (w 0xadc0ca81e5085a 0x11342a1818705d6 0x1b342278771088a 0x1b2c33f843d0e86) (w 0x13942c885210a82 0x6bc249802f8d66 0x1b2c51c81a30362 0xe20cac6250e82)) (q (w 0x12c3668083116a 0xbc3a18003009e 0x1d0424985ef087a 0x11ac365898f0c4a) (w 0xbe2d981951302 0x135c24c82730411 0xc7c14682ff09a2 0x161c2e581c102e6))) (q (q (w 0x16742b585210a82 0x10bc216836f0536 0x150c0c3829503ca 0x1b342278771089a) (w 0x1984362843d0e86 0x1644365867f0d4a 0xbc24986cf09ca 0x263c31286b30e82)) (q (w 0x11ac16b89810d96 0x16cc0ca846708da 0x208c24b8456805f 0x137436183d705b6) (w 0x16ac12c84b7134a 0x111c3668543052a 0x29c43638771027a 0x10f4236847f0902))))))) (q (q (q (q (q (q (w 0x19fc51c84930922 0x164436486250d96 0x1acc01784e50b3e 0x29c43b886cc809f) (w 0x164433f843d0e86 0x1b24027849309ca 0xbe31286cb005e 0x13e31284930d95)) (q (w 0x96425b84bb09b9 0x12443a184810a86 0x112421e86251472 0x1b2c02784450d9a) (w 0x124423f8742832b 0x11143668195052a 0x10f431286cb088e 0x13f42ca4195809e))) (q (q (w 0xcb20d8c6c914e2 0x288c09b428d80ea 0x30409a429b85d6 0xa6c0348a4b1272) (w 0x13d4294828d0c86 0x11dc2a181e502e6 0x1b3422784910bde 0x1a9433086c50e86)) (q (w 0x115451c822b0766 0xa5c40b86c30e36 0xbc2728591085e 0x10f40d88521149a) (w 0x1b1c33f8187009e 0xcc3658625032a 0x13e16d83dc805f 0xd6c2bf85751311)))) (q (q (q (w 0x6c64f1888c832b 0x1672146c5bf105d 0xade14e829b8e96 0x23f217fc4a909a1) (w 0xb1e195832d058e 0x177a1eec4150dd1 0x35c2c24447828e 0xcc2cd40d781aa)) (q (w 0x11de28d845c889b 0x163a24bc2190d3d 0x18ca25bc09b076a 0x3f434e44d1828e) (w 0x74c2e444d78dae 0x150e39b8a968a37 0x232a1c8c53f0721 0x1aaa29fc7a30e9a))) (q (q (w 0x115e140828508ae 0x119a2bfc4750d61 0x13d2233c4df036a 0x4cc5128235048a) (w 0x152450e854e8b57 0x14140e485ab0ba6 0x1ee22d5c0330a42 0xcec3d4875b0e26)) (q (w 0xc3e176830e8677 0x10422d9c2ed0e01 0x170a2e4c3f702b6 0x23da2e1c0e305a6) (w 0xc822f7c3af076a 0x85c106460d80de 0x19863ed8a308c4b 0x18ba33fc8670fd5))))) (q (q (q (q (w 0x1e1432846b192fa 0x1c8a361c6a10c6a 0xe043fb40b18162 0x145a265c4cb0596) (w 0x1b84363c1731496 0x79c10981670996 0x2ec28680bb04f6 0x1b2437186c68d93)) (q (w 0x2ec28681e702ce 0x15213dc27b0442 0xc1419640558006 0x150c2a2450d865e) (w 0x2a5403f84108a87 0x2aec320407f867e 0x1b1e1f488f08a8b 0xac2364c7890529))) (q (q (w 0xfc2366c29106c2 0xe0654a83810632 0x263a1f8c2931191 0xfa445841af835e) (w 0x1c4e27488ca8d9f 0xfd2391c3f70fcd 0xc4442643f582ba 0xad61ec82b48623)) (q (w 0xaea1ffc56707fd 0x107c22042bb867e 0x13a6274853e8883 0x25a29fc3b70bdd) (w 0x13ac01040978506 0xbfe27382fe8043 0x23e218cc40b0631 0x18ea205c103007e)))) (q (q (q (w 0x107c21644eb8432 0x1c04488832a8acf 0x6c44cd83d28bdf 0x242441341b187c2) (w 0x2a54453834506ee 0x134028816e8e5f 0x11d40bc849080a3 0x5e6133812882df)) (q (w 0x99e30382210d3d 0x4da23ac449091d 0x1b6a338c6711512 0x13ac3274737936a) (w 0x125e24b86788e83 0x1d0e34482190de9 0x1c4a3a8c503026d 0x1bc35e47598432))) (q (q (w 0x2a23b4c64d0ecf 0x94c35040d381a6 0x1bda3b5c77b0c46 0xe323b6c619051a) (w 0x16c095476f853a 0x122617784888257 0x24a23b8ca7b0d79 0x18423b9c37f0fb6)) (q (w 0x1dbc1c78685017e 0x1804110864e8eeb 0x1ea422989048eef 0x97c1a54453854e) (w 0x1e0608789c48ef7 0x1f823c4c8670fc5 0x1dca3ccc3f70ffe 0x17323d1c64d088a)))))) (q (q (q (q (q (w 0x194430d87ad84a6 0x1cfc1eb87a30c9e 0xedc1a547a39276 0xf5c3d6864e8f5f) (w 0x24ec30d873f0ca2 0x16b61ad85ac8f67 0x190c2ee88e50c81 0x19141d187db11fa)) (q (w 0x1ecc3d186490b1e 0x27cc31147a38066 0x1ece4f4869501da 0x18c23dbc1a70a39) (w 0x1f8a3dcc64d028e 0x7ec0fc47c187e2 0x185c2c085fa83f3 0x91c28e41fb8296))) (q (q (w 0x3140e847cd81e6 0x119e23d846683a3 0xc364d0830d0595 0x5ba23dc2930afd) (w 0x105434c416f9132 0x2434343457f8d36 0x1f4e36789088f9f 0x1e3e473878f0529)) (q (w 0x240a3ecc0330a41 0x16642214335866a 0xc862b583208fbb 0x17823f0c52b0359) (w 0x1f9e0a487e58806 0x6361ad81950319 0x10aa0cac0bb0e89 0x20241e8442b887a)))) (q (q (q (w 0xb5436247ed87c6 0xb56211841d0da2 0x1b1630b81490c9d 0x18623f7c5d90ded) (w 0x65636d8651032a 0x1b4e32485090da5 0x1fc626e880f04c9 0xd2a3fac3a50695)) (q (w 0x1ecc08a43b5876a 0x4560e381dd0946 0x454054826b0239 0x674044835b01ba) (w 0x163c189836909a2 0xed441583af076e 0xd043fa83b30286 0xd2c2c0838901a2))) (q (q (w 0xd2c04d83d702da 0x51c2c4408982da 0x1cc01880868153 0x12c19540318682) (w 0xc40548071010a 0xd2c0a183410112 0x161c2df403182da 0x1ce4bc84108097)) (q (w 0x259c47d802b1269 0x143414a402b92ca 0x1644db4085855e 0x219c1a68799025a) (w 0x2a4202cc3f70822 0x1faa044c9bb0b1e 0x29fa054ca2907be 0x198404d40d1861e))))) (q (q (q (q (w 0x174c04983c681bb 0x4562ce858301ee 0x8208ec21b0419 0xccc481412d87ae) (w 0x5d4117854883bb 0x820bac0330ba6 0xd6425243138442 0x1694276855b039e)) (q (w 0x5c23883fb0b46 0x27340e282c30086 0x13942c885210a66 0x11dc17e859b0b5e) (w 0x102c09a41cf882a 0x134c0f686688667 0xdc42df85cb097e 0x14c417f86630b0e))) (q (q (w 0x186423684a909ce 0x18243018aab0922 0x184420a861705f2 0x1f8c1d183a10c2a) (w 0x184c1cd860b0fe6 0xb8c1d180ac83db 0xe6c3f981ed0e7a 0x1852056c7e30c16)) (q (w 0x2b630580ad0576 0x12a4273804b097d 0x185c1d088f70c32 0x1f8c1f8843d0746) (w 0x82025c6150736 0x129c39f84dd0ef6 0x24c4298858d0c32 0xe84135826d0066)))) (q (q (q (w 0x17a0f6c3a30c2e 0x134c21e861508da 0x185c1cd84a9097e 0x161c2e585bf0746) (w 0x17e0f686070492 0x18520d8c3a30361 0x1edc12184df08fe 0x7b430386130fc6)) (q (w 0x3941d0858f0096 0xcc02f86190362 0x24c41378a5480bf 0x148438d86170042) (w 0xd342f041b18066 0xe8c0d881430822 0x183c0f686070736 0xe8439f80ad00be))) (q (q (w 0x17fc3c485e08363 0x184c05681a7056a 0x183c0f686070096 0x12e0d8861900be) (w 0x114a02fc4a90c2d 0x74c4b740ad8522 0x7b613a82790363 0x74c28d88690671)) (q (w 0x185405f868884eb 0x1fc1f0872e856b 0xbe605c804a8577 0xbfe147847f133d) (w 0xcaa1a0c0b90c0d 0xb3c4cf4359867e 0xbe617c89ee86d3 0x26a1c4c7510b39)))))))))) (q (q (q (q (q (w 0xe221d0c9bb0f46 0x1a421c4c03300de 0xebe36086b50a12 0xed62f281490bc1) (w 0xf1e17788bb079d 0x12fa1e7c0330985 0xcc26043f18066 0x114e01984d28817)) (q (w 0x9f2238c03309a9 0xcc28b427d8066 0x12fe01985488947 0x161a260c0330aa1) (w 0xcc2c644c38066 0x134e019859489a3 0x175226ac03309c9 0xcc2ee44e58066))) (q (q (w 0x1436019893c89cf 0x18e228bc0330e19 0xcc33145218066 0x154601985d68a93) (w 0x261a2adc0331409 0xcc34945878066 0x89601982248b13 0x29822c6c0330e15)) (q (w 0xcc49f45958066 0x1476019851c8b37 0x1c722cec0330e1d 0xcc39845a58066) (w 0x175601987328ba7 0xbaa2ebc0330e89 0xcc21b42eb8066 0x111e0198446886f)))) (q (q (q (w 0x177a28dc0330a35 0xcc4e345dd8066 0xade01982b68bbf 0x13a23bc03308ed) (w 0xcc14d404f8066 0xce601983388537 0x1e2a31cc0330f99 0xcc05846638066)) (q (w 0x16b601985ac8163 0x1eda0cac0330329 0xcc08a46698066 0x73e01981ce822b) (w 0x1a72019c03304e9 0x130c2a942758e3e 0x1c2e10b81768d27 0x2722313c6270b9d))) (q (q (w 0x1c3626f84dd08fe 0x1c3e26a84151429 0x13e348804f0d29 0x7344cc81f10671) (w 0x19e20f8c7d90a0a 0x1c7634d869914e2 0x85c38fc1d3097d 0x198a397c6150d12)) (q (w 0x3cc21b466383a6 0x278c3d6868c8e63 0x18841eb83a30d16 0x1a2c23e85308e67) (w 0x11f4010868c88fb 0xe94025814b1262 0xe8c34587330c42 0x137c32a81fc88fb))))) (q (q (q (q (w 0x201c45041fd88fe 0x1cce4ab882688ff 0x22823a2c2931145 0xfa614982e907d2) (w 0x1a223a8c5810bd1 0x1d8439883d714a6 0x244c3a880e10bd2 0x1a0401784390af2)) (q (w 0x1812398c62108fa 0x223418983111056 0x1cc41f0847d0d16 0x3840ab85e88ef7) (w 0x50c3bd83b70f17 0xf8423f83cb0e5a 0x17e21e5c47d0e62 0x1e9c0ab877503fa))) (q (q (w 0x2abc3a780e10cfa 0x15e43f583ad076e 0xbc1c583cb0872 0x11f439883e108fe) (w 0x18840a5877a83fb 0x2234188882b0c0a 0xe2e398847d07c2 0x1e2c3a741fd83fa)) (q (w 0xd541c583ad076e 0x10e42bc81fd071a 0x7f623e8731005e 0x131c14d88930d09) (w 0x19f426c841b056e 0x1fac557831107d2 0xf8423f81fd0716 0x7f623e802f0e62)))) (q (q (q (w 0xadc34288610d11 0xc4447883050cfa 0x1a043f583df08fe 0xbc21c85791226) (w 0x46c2f4429b88fa 0x1d8215bc3df0237 0x38415b868109ca 0xa6c3f583ad076e)) (q (w 0x160c26185cb0c42 0x1a343ec85050872 0x125214dc47d03fa 0x114c2368689068a) (w 0xade415843d04a6 0x14c2182c1551261 0xa6c1a2c68b1262 0xfc415b81fd0d1a))) (q (q (w 0x172c14d868b020e 0x7f434684c30b7e 0x147c29b41fd8c42 0x100c344429b83b2) (w 0x14c449882b783fa 0x19fc2f4438b897a 0xe2e0fe838b0d16 0x1a041e880e50629)) (w 0x15e4184891306aa 0xbc4fc84390a06 0x1a3430283f70c76 0x1d6c1fd0716))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600871),(6,626446022704158281875865084041),(7,1053941280395296874),(15,14362820694),(16,1139531660124422176),(17,85772108693537),(18,119861197004935),(19,16980467927),(20,1139547611097522381),(21,8523413693780991590568),(22,1044962122311057576),(23,14362787926),(24,7637776292119451017247),(25,8117553744526231134250),(28,128103306305670),(29,8671010166567827783815),(32,247607957051754753504219119631),(37,14429650968),(39,65894058065284569856688170),(40,986403230782185611),(42,1035945575932190859),(43,1062978719843827884),(44,76473413581726353521352849),(47,1116976278861160472),(57,120960171901081),(60,1058470171273437386),(62,837755302798901281),(63,139104395845792),(66,8523364152535823220878),(68,132505849299097),(70,86448526531346436739768339),(75,2028471242300489109506482273075206),(77,14765203601),(80,98416425255046),(82,120960977551507),(84,136905372688544),(86,1085485721589457035),(88,409860003831472142),(103,118477903405421912725274630),(104,1058470171944542394),(105,64987511238522682488291475),(107,1080982120351064202),(108,1139539912234213546),(110,16174489745),(112,963870386419859479),(127,122407096840672632358789126),(129,1825580289944514897476308764278790),(130,6715331001493094449206),(131,1116992771535577142),(138,409868250168680467),(141,990908478469169206),(142,11437526291493953937430),(143,16107429942),(146,9150287688078612226075),(149,66498484090639526938230929),(150,1139477232419799072),(152,104584701383993040281280543),(154,1288047087694594070),(155,1288047087694594062),(156,1288047087694561294),(157,139104865886413),(158,132506654998697),(159,1288077327485624345),(162,1080950782457741345),(176,1139543211641249949),(181,91819019944070),(182,86871888756769),(183,1085496717980844237),(184,124804368777350),(185,222108060123170),(186,2176968032515577339926),(187,4026990624),(188,623988277582909994478114914452),(192,194620672491619),(197,30831297992210755663183878),(198,3394610784961363894303),(199,981870490875019297),(201,1040455772025569414),(202,623987672086856398450318598176),(205,968388282986668167),(206,981871590655082529),(207,711652309847171095),(208,132506654941329),(213,13355924648406880313355),(214,1342130966965346314),(215,1085496717980688557),(216,11585951427163391983671),(217,102266125508746),(219,130304208887976),(228,30225580726326077035724806),(231,20605244982263295998680281816553013282),(232,11437373171306787553299),(236,11289668611578937106450),(238,129206509478086),(239,102266796671155),(240,100067639189650),(241,11585690271164783878194),(246,1414300711256514593),(247,14020966716625668972576),(248,58829375496245),(251,139102986346675),(252,139102986379445),(253,1139547053219913757),(254,12215091254),(256,891425031574011809570312609843),(273,9150125523854927757336),(274,58830784905258),(284,11585037213481465954335),(286,85772107784223),(298,37480390031619712922959900),(307,1116994972370288697),(314,131953878859837),(315,1396182408629755942),(317,6937156039043260865820726036471826),(318,175925887434784),(326,1855615551587426329),(332,16617195862012337906097615151594356742),(333,30225285555901250278801426),(337,12027664488512367419398),(338,12027736550504451858438),(341,986405980031377547),(342,1085494518957662409),(344,1139531116342476954),(346,1080963976328306711),(347,12215066678),(348,7342539317994102932668354847391778),(349,139104395944096),(350,126458200121478),(354,986402131404865678),(355,121509995208846),(356,132505044328590),(357,136905372786896),(359,16175169737),(362,203424282624101),(364,2028466290842674116885172300431366),(366,132506655105243),(368,262471398731836522570574807046),(371,954876934080757899),(373,56628540162062),(378,1053957225595887754),(379,9335137998015013953709),(380,83566574952471),(381,136351656837177),(383,139104395829436),(386,1116992773951840313),(387,75264524660114467851583518),(388,1540278906819698713),(389,16175046861),(390,136905372786893),(391,1058470171944542347),(392,130306826485965),(393,1139531660124225561),(394,1288077324264357913),(396,16980304081),(398,1504246261309063238),(399,1504246261309063182),(400,1932087675817869326),(401,1932092074401251350),(404,927827290380050463),(409,26125345419253054536899987026500122338348176130054),(410,1085496716705767622),(411,9187518998432672465041),(412,7785300018),(413,9335137998014544224463),(416,6862873374452841963543),(418,1116992773347582006),(419,14430118033),(420,132505379938449),(421,86871888822305),(422,14228791441),(423,1139543212648177852),(425,1080981022584717456),(428,132505044336782),(430,1540278906014392339),(431,12470404365078758055954),(433,777497073694674804765800972314),(436,139104396083388),(438,981902930159517831),(444,986405979695562898),(448,1139545410664882336),(450,1139547061005811892),(452,43432857034778),(453,12214837302),(454,188022327492678),(455,188022327492630),(456,3210048753238729482262),(457,1540278906820018198),(464,86871687438366),(468,14430077081),(470,963870386419859510),(471,76170370343981558425452575),(473,14362001441),(474,86871620321313),(480,1558296054712647754),(481,132506990534801),(482,1558296054712582170),(483,8080619774019407945867),(487,206716307144760),(494,131956831248483),(504,206716307144808),(506,923324245609709713),(508,139103053611165),(509,558506282278354978),(511,1058470171944599757),(512,126456052187175),(513,16174522521),(514,8486213926214093299735),(515,11438062316066542919730),(516,9187564043226314358990),(517,1693419988130267192),(518,131956831862823),(523,10551929453568162258970),(524,1884387),(525,1917155),(533,1612416773058781282),(539,50583642497050),(540,428),(544,472934040799182882),(545,197920146923592),(547,1441184320109928477),(550,416),(552,8634058098081557733406),(553,1711436585663037500),(555,199027308986435),(561,8744815151213861757070),(562,287),(563,1139539913509404845),(567,490950638600355874),(568,1711436585662906428),(570,132506990731433),(571,58830449360938),(573,9187564045424532250829),(575,120960977649866),(577,136903896252623),(578,76171514199766513923932342),(579,30225580694789333429927951),(580,986402131270672523),(581,17594266632214),(587,1116994974383554617),(589,11437508292489815449622),(593,17594266599438),(600,112443752373287389384572978),(601,76473745650166570851860680),(602,1121528813198770333),(603,14698094737),(604,1139547061341356205),(605,139104396042461),(607,30790016974870),(608,544983387359035417),(609,413),(610,1116992773615460380),(612,1630362445917470779),(613,136905372786872),(616,8121122872),(617,420),(618,424),(619,1080983769818849307),(625,1139543212648104124),(626,114860719424487787185266717),(627,56630956449871),(628,4611951761595419590678),(629,819742001720664094),(630,14351864145614343323654),(631,1085481322938507406),(632,14499438098204019736582),(633,9187527987488173162550),(634,213311967100962),(635,14942159955973048975366),(636,15089733908562725388294),(637,224856839192610),(638,3449191),(639,1040449725315760270),(640,3481903),(641,3514655),(642,3547451),(643,1135043459364593742),(644,562999985160060959),(645,3547417),(646,1441184319908610073),(647,3416349),(648,3121439),(651,69823804902845401987997718),(652,1085494517682217105),(653,32439284351002),(654,32989308600346),(655,220458792681506),(656,58830784872486),(657,3187043),(658,1396146123604934675),(659,1117005969499996217),(660,3186987),(662,129207314784410),(663,114363102093451),(664,8389599288),(665,3547439),(666,3186995),(668,136349642858551),(669,16107429946),(670,3449143),(671,16980467865),(672,3547447),(673,37781108803955435071840278),(674,927828394858102817),(675,3416379),(676,7785431122),(677,13208332681419566997559),(678,1612345298024710199),(679,1747451634826797090),(680,32989308665882),(684,3547457),(685,1441184869798633497),(686,8523382168583599734931),(687,3318099),(688,891425031574011810672575840326),(689,15052993570294320398402),(691,1612345298226266150),(692,3481935),(693,3514703),(695,1035908187906162790),(696,12655605966224876830752),(697,8523382166934332252302),(698,3449175),(699,114363101405199),(700,3514711),(701,16980353177),(702,3416411),(703,1053968769124950074),(704,16979796113),(705,3514715),(706,131951194357894),(707,409871001766641678),(708,58827899101234),(710,9150404802557564420126),(711,14832853192),(712,3481959),(714,25233924197),(717,43432857034774),(718,32989308706842),(719,3481963),(720,15054155518791203438630),(722,8043483010116975058958),(724,1116972981198831736),(725,16616688732438838041762871605100363782),(726,4464634533428104454169),(727,3416435),(728,3449203),(729,1058466322848489614),(730,139104396075196),(734,129757607059595),(736,3449209),(737,66800678634040638034854036),(739,623996742093032377856596467912),(740,139102180843673),(742,68727597662268),(743,11585118278274758623261),(745,8121024568),(746,62266542610603327629811734),(747,409860003831472150),(748,68723436568618),(749,98968060395688),(750,1441184320109936669),(751,11807033199946923212832),(759,1067469673812541582),(774,1504245711217672223),(783,14955417426364607916704153666395979791),(786,1396146123604959254),(787,37782326473739374294351901),(796,50031738830877),(810,1121528813870096557),(812,837768498281513018),(815,1053929181136314398),(816,1974493),(817,58827831959578),(820,58827899101210),(822,10552181672741024563231),(824,86446239720617418101612558),(826,10551803352778528759833),(831,16711393425),(841,321),(851,539769060099315557196938428422),(856,111834272093205015187308572),(865,708177871660773688811612012558),(866,1116979579208007713),(867,1139531116610969805),(868,16174973132),(870,1139531116678127770),(871,1139547061341610189),(873,69521278119894782356971552),(893,196819561537603),(894,196819561537571),(895,14228791499),(896,113813011112078),(897,3383583),(898,770202407363797126),(899,1058459725644046478),(900,122407096840658888262115343),(901,32989040082969),(902,9335137989766931775669),(903,59380809392170),(904,16175136913),(905,1441220604195176480),(906,138554572218424),(907,116562125701262),(908,116562259992721),(909,3547423),(910,108207494967665988297621562),(911,32439351566358),(912,114363101986887),(913,139102180860061),(914,113812742217870),(915,1396182408629731366),(916,139104396075209),(917,1040449725315334286),(918,120960977207450),(919,1080963976328077334),(921,8634067138824977891532),(922,8523382168583667310797),(923,9298212975317508284491),(924,1080910095158149172),(925,121510733422799),(926,1040449725382910154),(927,16980353224),(928,1116992773749678110),(929,136355549462585),(930,1058466873409716429),(931,1288072926284996630),(932,3383607),(933,235851083202582),(934,2629943),(936,139100435980342),(937,76473745654661373983588559),(938,1121528813803233487),(939,26296202859679909463449614),(940,11806479223651947700256),(941,139103053766856),(942,1396148323769171990),(943,3416445),(945,1414163272303042586),(946,139104395960529),(947,131955220013071),(948,131955221053455),(949,138550948626493),(950,15201252138202178748537),(951,1540287703248683087),(952,1080990368231252039),(953,132506722214088),(955,1116979579207491614),(956,1035947767908458579),(958,1035930179346415677),(959,132506923434157),(960,120409073909917),(961,1292580927314640918),(962,10551803340134145040398),(963,139104395853997),(964,14429692049),(966,1139539913106604205),(967,129207314800844),(968,1558295504688332826),(969,940900323176949431902776295482),(970,1139543207480066078),(971,1117021358502240355),(973,445884951620042758),(974,32342455320772237928316934),(975,1135043456143368222),(976,1360145915297710094),(977,121509457936414),(978,1117021362931564587),(980,132505379938511),(981,129207784136843),(983,136899802136609),(984,1139543212648317098),(985,8043618172539943247899),(986,139104597278781),(988,131951999811617),(989,1666385743700254775),(990,1139531116342493384),(991,16645005492),(992,132506923630807),(993,990912328639144083),(994,139104060407989),(995,1630362445917274171),(996,3416427),(997,134704537428114),(999,1053968768856514614),(1000,1139543212648358057),(1001,1139547061341741275),(1002,1058466323049865370),(1003,932356186828955783),(1004,432),(1005,1810641),(1006,224308425990216),(1007,120410617782426),(1008,1819512527466618890),(1009,1761484),(1010,132501688418328),(1011,1085453831523016735),(1012,120410617741466),(1013,2040012),(1014,986405976675664018),(1015,1135039051452530730),(1016,9335151500564874297500),(1017,14228791503),(1019,16174973137),(1022,614088989689740372977409851544),(1025,139104060407869),(1031,139104597278893),(1034,1139539913039519931),(1035,1058466322915647686),(1036,139104597270716),(1037,986406529988247702),(1042,98967590625448),(1043,8634067138824709456076),(1044,1441220603993653277),(1045,1671321),(1046,16174940265),(1047,1693485965002088473),(1048,9298280541963551563960),(1050,1040449725517127830),(1051,1139539913509298381),(1053,3210048751038095417370),(1054,1085494518957400233),(1059,5940563244597837381766),(1063,14765654049),(1065,9335151511563212128465),(1066,8560329705974331457736),(1067,1040455772629557383),(1070,14295892128),(1071,1058466323251216591),(1072,1121528814205984976),(1074,120410483171473),(1075,13758603409),(1085,1139544860908806301),(1086,9298240006267967611082),(1087,9298240006267967471818),(1089,120960977616923),(1090,76171182131347190535807180),(1093,110025605586145804856950858),(1094,139104865845468),(1095,203424885801010),(1096,132506990485703),(1098,1378133375638200343),(1099,111838108835818465202454612),(1100,1085496717980950733),(1101,198468560125986),(1102,127008761258150),(1106,129207314858189),(1107,132505916833952),(1109,132505916858528),(1113,70730278001254219290099916),(1114,16711778457),(1115,886401339703400408729478545442),(1116,1414224295265525810),(1117,121510733349021),(1118,16980582641),(1119,1085496718383489169),(1120,1085496717980852429),(1121,16711868620),(1122,1121523315976560841),(1126,1139547609687875765),(1127,1612416766616059942),(1129,16175128777),(1132,1121528812259319953),(1133,14832820381),(1137,1044962122311327951),(1139,129207314849999),(1140,120410886234317),(1141,8707921672962383143112),(1142,1058470170803519626),(1143,927841589400092687),(1145,986399382491603098),(1146,1666400588180938805),(1148,10551929453568162258958),(1150,14832722120),(1152,9187564043225576104141),(1153,1058460275534569670),(1154,1085485721589465289),(1156,139104396075212),(1157,1338782651207984607975840436797446),(1161,188022595969046),(1163,563016477901783072),(1164,1022431478515605702),(1166,16711901386),(1167,8486484144393913065499),(1169,139104932724896),(1171,1085496717511073962),(1176,136351656902713),(1177,579421832554398342737652990090),(1179,1441220608355901472),(1180,122407096840658888262115334),(1181,14832697501),(1184,129206643695786),(1185,1085484072322023622),(1188,563016477834674208),(1190,120960171901073),(1191,10537345169),(1193,76473081472792229632860314),(1196,986403781008212107),(1197,1085481323207401670),(1198,113812943978638),(1199,1053962166485147738),(1200,1396148323836420134),(1202,1040455773166624934),(1203,8523413693780991590534),(1204,1058470171944542378),(1205,31133529501157608485175306),(1206,118211661652110),(1208,1080949680864993339),(1209,127008760782983),(1210,229254751731762),(1211,10551929466762301792281),(1213,113810192179353),(1216,129207784546474),(1217,86871082917903),(1218,113260302041103),(1220,1540278906819895327),(1222,1080966175754780699),(1223,1085496717980573866),(1225,810742502202261534),(1226,1135039612953886892),(1227,8523413693231168536710),(1228,1414189110893436978),(1230,1135026966354985116),(1232,136905372827879),(1234,76473708761173775380611253),(1238,1085497268072161425),(1239,990912328639144093),(1240,8892398125847945208020),(1241,1058466322915647630),(1246,132505178193935),(1249,1139539913106628796),(1250,120407261946010),(1253,14832853207),(1254,1612347497450889254),(1255,1058466322848104590),(1256,1116991675178483832),(1259,72846414748459278966325455),(1260,138554572218485),(1262,995413729243398294),(1263,8486430102296889712670),(1264,9150548945242827260056),(1266,927840490828922958),(1267,1035941176207327271),(1270,9187564043226314096808),(1272,1053944579600334891),(1275,7896044219949998620695),(1278,1035926881885814886),(1279,1117019163639873575),(1280,132506722099345),(1281,11437373169657520111647),(1284,1035914785915191329),(1285,138554572505149),(1286,8744693534779314937998),(1287,1711436585126035516),(1289,1040445877024596103),(1291,1058466873409659027),(1292,1058466322915647623),(1293,1085487920612253835),(1294,117570471193471488694116358),(1298,117570471175457090184601610),(1300,136905372696736),(1303,13283268087715086483494),(1305,16174940320),(1306,16174547089),(1307,16174538897),(1309,136905372819687),(1310,767614100285683726121861111835),(1312,16711917725),(1313,136903090495645),(1314,136903157612701),(1315,7504798598752546588773300688011298),(1316,1000367381845491118797169770530),(1317,14942159955973921456143),(1318,139104396075216),(1319,131953476337832),(1320,132505916407953),(1321,132505916399761),(1323,132505916383377),(1324,139104060145821),(1326,16175136975),(1327,200119438647371),(1329,136903090479249),(1330,8043744286519219970071),(1331,1139531116342124698),(1334,13651032017342168522807),(1336,1612347497450889271),(1337,777502516148493539412584661112),(1338,131957100331051),(1339,927843788423381007),(1340,9150269673679834308631),(1342,5801279234161443803774831741747232),(1343,8670987648569691291786),(1344,9335137998015013822650),(1345,9298140900131283918875),(1347,9150666051479267893455),(1349,8670987639219748421766),(1351,11584825526706189361181),(1354,139102919458976),(1357,981871590654828571),(1358,76472638732920062094139546),(1359,55616380669045303061651592),(1360,24830951459),(1362,9335169526511544582330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7f41d687890bd1 0xe2e1c5868d0ea2 0xeb60a881091389 0x6e4024808100b9) (w 0x12609381290282 0xb5c14c87d70cf9 0x12407281050f22 0xa5c00d80af016a)) (q (w 0x15e42c1838d071e 0xe0c017843906b6 0x1a0c149836f0736 0xeb434086050ca6) (w 0x7f40a88411056e 0x15d426940498716 0x12408d405d9226 0xd1434640498716))) (q (q (w 0x1243ed83f7148a 0x7f41c58151056e 0x2061fa882a8093 0x5da02dc05b1055) (w 0x1d7c22940b58492 0x1e9411941058aaa 0xf84263880e8237 0xaea0dcc481091e)) (q (w 0x7f624b81770286 0x15043d282190361 0x1f640e985050466 0x6e425c825d0486) (w 0x97412181ff03fa 0x6e43e981b90972 0x7ee0fd86328373 0xfcc14a82d10929)))) (q (q (q (w 0x203c24087db06fe 0xe120fec17f0f7e 0x248a14cc17f04ba 0x7f40a18a290eca) (w 0x98c2408a5883fb 0xb460bd89ec856f 0x16e42cc82010961 0x80610a851f09f6)) (q (w 0x8040bb824306d1 0x120426686970cae 0x134c2d884fd03fa 0x159c0c388b6868b) (w 0x72c26984fd030e 0x136c25384a102ce 0x16c4240834504ba 0xbdc484434589a6))) (q (q (w 0x974240836885ef 0x12f41a2857f04bb 0x5da1a2c41905ee 0x12e414c84970486) (w 0xeac017436f8902 0xd1412e869886ff 0x9760fe81ff06de 0x18b41a2c2470b39)) (q (w 0x257c100436f923e 0x5940d186d10f62 0x1d8c119821901e6 0x7f426682470bba) (w 0x14142ac81d30832 0x134c2d884fd0fb2 0x6e415b825d06de 0xe2e20a862e81e7))))) (q (q (q (q (w 0x136c25382f70d61 0xe2c10042f78902 0x6d40bb87b10432 0x187431582f70486) (w 0x13f42d8836f01e6 0x106412e81d309a6 0x6e415b81fd099a 0x129c44782d081e7)) (q (w 0x6e624084db0972 0x129c14a83ef09b1 0x104c20d84a11282 0x5da12ec4d30b62) (w 0x9743d887a50432 0x6d43c38233059e 0x74c0dc82430caa 0x7f424081ff0456))) (q (q (w 0x16c43ec850501e6 0xd3c20d41b589a6 0x120416888610caa 0x129c25d84d88373) (w 0x9f42ab85c10816 0x123c21e869f092e 0x12e414c8243036a 0x12040ff80f30372)) (q (w 0x3b41c440f383fa 0x15043ec40ed828e 0x6e61378048836b 0xf0430182d90c15) (w 0x33405f841f0956 0x174c2688583018a 0x1d41ad843900ba 0x12f44f082bf010e)))) (q (q (q (w 0x1fac49881fb05a6 0xecc011834b0286 0xd2c1a681b903fe 0x1cfc0c787e30046) (w 0xf5c1f783e107e6 0x83a043c57b07ee 0xdd42a4418f830a 0xab439941b986ae)) (q (w 0x406080851a83f7 0x134a0fac1f503bd 0x86413e41fd8b62 0xa662b484d484bb) (w 0x250a15bc3e3135d 0x10e2056c0ad05ce 0xe7c38b42bf8646 0x6d410642cf872e))) (q (q (w 0x5be460816e836b 0xa4c147893b114d 0x13b412584f4851f 0x74c07880ef0b12) (w 0x472077c1850cc6 0xe5415e40bf817e 0xa040d3847681e3 0x18fa08ec68f050a)) (q (w 0x4742b5860d04da 0x1a8c140827f0872 0x92e48088c2823b 0x1a9215ec4750055) (w 0x115c23682bd071a 0x10e422685790f92 0x7fc141827f0836 0x4a208ec11d08aa)))))) (q (q (q (q (q (w 0x16d215ec8bb0216 0xb4e12e82d18486 0xabc17688e71285 0xa0c14287ba85b3) (w 0xa6614c860c85cf 0xa62173c1fd05cd 0xafa140c28104fe 0xa66141827f0196)) (q (w 0xbde15783350fc5 0x47435582990d4a 0x47414086a2823b 0x2424480888c823b) (w 0x9b4347429988e6 0x47608e863f05ce 0x10c4173c59109a9 0x1aa4142827f030e))) (q (q (w 0x1f8a08ec6ad023a 0x9bc31f41dd83ba 0xa144ba844c8647 0x91c54743358506) (w 0xd3e3ed873c869b 0xe32140c2810645 0xa0c13f84390af2 0x174c0f5844084ff)) (q (w 0x182411083350a92 0x1a941d183a50d5e 0xa0c32d828504fe 0x1a920f5c425050e) (w 0x1f0422b427f84fe 0x1ab419f848d08da 0x1f2427e86fb087a 0x7ac354844d09a6)))) (q (q (q (w 0x474140867a83d7 0x47613f81eb0d46 0x19603280fb026d 0x3ee30583150d65) (w 0x221417680791431 0x7ae1b3881a80f3 0xed213fc3610529 0x66a140c34b0f12)) (q (w 0x9fc4ee419b8686 0x35606a855c8507 0x1772142c00512ce 0x1d6434e42878296) (w 0xc5637b86890dea 0x13b2191c74302ed 0xcd608e806d00ce 0x4741c480451449))) (q (q (w 0xdbe136864c86af 0x714116869d06ae 0x2440f484f5066a 0x10343a1820d0412) (w 0x1af4370866f0d12 0x135428084d30a7a 0x8b429d43578646 0xe2e136827486eb)) (q (w 0x42436b812d0789 0x53c1368141062a 0x13b4021803f0716 0x1d41ba82eb0026) (w 0x11342be85f90dd2 0x2bc04884c30aa6 0x13d42068743041a 0x134c29e840703d2))))) (q (q (q (q (w 0x1bd434486e10646 0x4da096c11d0cde 0x289452581c5008a 0x13d40b9812d0c9a) (w 0x101c106809103d2 0xc8c29e85010a06 0x103426984d50872 0x1bd4344866f0dc2)) (q (w 0x2462096c11d0e86 0xabc1bb83a90e32 0xbc41a8a870c2a 0x128c47c80af0172) (w 0x53e21c85030d12 0x82451281e909e9 0x53c0e18063041a 0x134c191853d0bf2))) (q (q (w 0x1d0c344866f0dc2 0x1caa096c11d025a 0xdba0a7c02f015e 0x4d2191c6150292) (w 0x4d608e81390e12 0x283a1b7c43f07e1 0x1ee450581370a22 0x11ba1bac6f70c9a)) (q (w 0xdd409181ef0606 0x1d7c2878a0b0cde 0x154c31886f70a26 0x48e32681370e06) (w 0x1e120f7c27502ed 0x147428183038382 0x18c434e864d0872 0x3941bac7b904ea)))) (q (q (q (w 0x42e0858111022e 0x140c0e680410f09 0x10e424585510a3a 0x1a7432686e10cde) (w 0x4743dc82750c62 0x51425b85f88083 0x35e06b881a8223 0x170c2e682270de9)) (q (w 0x5e412483d707d6 0x18c453381590dee 0x11342a385f9069a 0x2740e3810b0c9a) (w 0x29c00280090142 0x45e13781db0d3a 0x50c0ac85430c61 0x18c40888542828b))) (q (q (w 0x5140718037057a 0x24050809d038e 0x38a0a2c64d000a 0x50c08886f7001a) (w 0x19340658747028a 0x24050809d0216 0xdc3f4400d800a 0x42c006815301c6)) (q (w 0x1400480a1013a 0x140c2fc86bd014e 0x7d40ef81f30872 0x1b2c34e81170d12) (w 0xde050881a801b 0x42c05380050012 0x1ba453a8224813b 0x442050c7d50dde))))))) (q (q (q (q (q (q (w 0x32c25140a7856e 0x45e326876901c7 0x1cec088866d0659 0x516281864d056e) (w 0x1a2432680cb0e95 0xa5c0a241538d96 0x1a2436587c302a6 0x5141aa8988828b)) (q (w 0x1b2c344864d0af2 0x1fcc40b414584da 0x141445c41538552 0x1bdc2db8469049a) (w 0x1d6c25286310622 0x54c20988f3052a 0xd5434e800914fe 0x54e08583c906ca))) (q (q (w 0xfb422d84cf0ded 0x3bc3cd8631008e 0x16bc3d084a5030a 0xce40f885010b3e) (w 0x198c2c484d5089a 0x1840a986ef14ea 0x22c1aa83c9058a 0x74c08586e10cde)) (q (w 0x64a077c11d0d3a 0xc943ea841b000a 0x1a720bcc10b07aa 0x10ec0c187a104d6) (w 0xf54030832502f2 0x1354280841b0dde 0x11c20bcc10b0faa 0x1bdc3b581e30932)))) (q (q (q (w 0x1a741eb83e507ce 0x76c2b985f883b7 0x113423b85cb0a8e 0xf440bc8a750986) (w 0x9ac37783d505ae 0x1020edc10b0faa 0x42c0504041931a 0xf5416b826b03b6)) (q (w 0x25c437b40a18216 0x1c5a0edc2b11176 0x5e40ed82910552 0x5e634e810b07a2) (w 0x11b426784e10ded 0xf4c25382d708b6 0x5e41aa80ef0672 0xa1426a82430b3e))) (q (q (w 0x1bbc20d8a750b12 0x3be34e81d30216 0xbb43ea834f02a5 0x74c08580ef142e) (w 0x15dc15f40ef8d3a 0x54e1aa80cb0946 0x54c08880810645 0x42c38c826d0c9a)) (q (w 0xd9c365809f06ca 0x2062fc826b0d12 0x135428084870f41 0x21940204153823a) (w 0x17e438c808b04de 0x12920bcc08106ca 0x1a240e980ef07ba 0x1bbc22685af02f2))))) (q (q (q (q (w 0x3be040869d06aa 0x23cc088898d0245 0x10641eb89530552 0x285c40b806100ea) (w 0x115417689cf14fe 0x2042fc871901de 0x1d6085800906ca 0x299c3f740818142)) (q (w 0x162413a810b00ea 0x29d4040868903a6 0x42c03a87d50dde 0x22ec1e840818d3a) (w 0x1bd44ec83ce8143 0x204135814481df 0x156c32641238872 0x154c344824304da))) (q (q (w 0x9ac1d486150986 0x1d408580810fbe 0xdc12041458246 0x105423b81a3028a) (w 0xb5c09189670dd2 0x106c040826b07aa 0x1403a87d50dde 0x45a01bc10b0012)) (q (w 0x9ac3448037014e 0x4a203ac6cb04da 0x9b40a1811107c6 0x1b2c03a809f022e) (w 0x42c136826b0d12 0x2bc2cd4075806e 0x1d41b3881b014e 0x1af4085826d0c9a)))) (q (q (q (w 0x42c40d4075806e 0x27e13586888103 0x2bc04086cb0196 0xdc35e864d0b36) (w 0x9b4053408184da 0x45c04f40818102 0x1b2c12f809f8222 0x1a2408888f8814f)) (q (w 0x84c11480ee822f 0x5ec0be8269153e 0x16fc05180a7006a 0x4fc30a85f90986) (w 0xd9c365864d00ea 0x1af421c85030102 0x95c08b4035806e 0xd9c365807504d6))) (q (q (w 0x193421c85030102 0x27a051c0370ed2 0xd40518a4f04b6 0xd9c3658075006e) (w 0x166a01ac26d0102 0x1d630a80bb0292 0x1af404e86cb001a 0x363268035006e)) (q (w 0x1af2040c4150ddd 0x193401b86cb00ea 0x17e402d8126806f 0x104055815b07c6) (w 0xd4085808b006e 0x42c00480d6806f 0x28202dc03706ce 0x18c410d86f5074e)))))) (q (q (q (q (q (w 0x185405c8675097e 0x74c21c85030c9a 0x2ac02040758d12 0x22c02d807501a6) (w 0x3401a869d0216 0x4a2006c03706ce 0x2ac0a686f707da 0x5dc0f787130486)) (q (w 0xd434e84c30aa6 0x83a01bc10b001a 0x6940df84f7019a 0x151c0b982730466) (w 0x854269853d089a 0x106370866f023a 0x1d0c02083ab0d95 0x7fc0e981ed006e))) (q (q (w 0x11342a3869d0116 0x47c01a84d30a7a 0x9bc0064037801a 0xad40f586ca801b) (w 0xdc006872f015e 0x3601a869d0216 0x15e418e83bf0edd 0x1ba43b884390ad6)) (q (w 0x61c05f40358d7a 0x1060ad897a806f 0x52430a894f0bf1 0x1d6065805c80b7) (w 0x2763f183f30821 0x1e7204fc2db1115 0x47400040a1823a 0x28e08e84f68003)))) (q (q (q (w 0x158a053c11d09f1 0x47427640bf823a 0x35e08e84f081a7 0x25aa077c11d1271) (w 0x474525410b823a 0x47e08e8a24822f 0x2872091c11d0391 0x4740814127823a)) (q (w 0x51608e861e8207 0x16aa07fc11d01fd 0x474485414d823a 0x5f608e81ce82f3) (w 0x6d208ec11d0665 0x1eca0dac689081a 0x4bc01841c9825e 0x73e25a8a288063))) (q (q (w 0x17aa0edc12f0ba9 0xbbc1ac41df9436 0xf1c1aa82be83c7 0x178c00e8019003e) (w 0x3ac0518965113a 0x1e842f281730306 0x179c01e806100ee 0x1f642998a1b0be6)) (q (w 0x7340eb80e5058a 0x17dc12485890cd2 0xbbc20d8a1b0bfa 0xddc4ac401d83be) (w 0x72056c2af015a 0xde200ec0ad0556 0xbbc004838700aa 0x77e3f3816c80ab))))) (q (q (q (q (w 0x2bc1e9830b0505 0x140c2f281df0272 0x18402680770872 0x15400f89051436) (w 0x9ac0f182ef003a 0xde40268358803b 0x741878419015a 0xdd400ec2ef0012)) (q (w 0x17e202ac11301ca 0x147200ec01d00e2 0xbbc162407181d6 0x7602a801d00ef) (w 0xa9c02ac2cd064d 0x241bc82ef0912 0x9ac00e810d05de 0x1d6c54e8054803b))) (q (q (w 0x241bc83d30d9a 0x257202ac01d05de 0x14ba056c75b054e 0x2b41e683610fe6) (w 0x154026801d05de 0x1d6a0f5c2ef08fe 0x15402681eb0e02 0x105a00ec01d05de)) (q (w 0x1bc202ac0cb0f06 0x1bcc343869b0eb2 0xc9c166805083d7 0xd3c078807705de) (w 0xf54177800307a6 0xbbc004837905de 0x1de20c830e80a3 0x3c6028804d03c5)))) (q (q (q (w 0x137a0f1c0cb0d11 0x1a342368243015a 0xd8c33c84c9046e 0x3943e7868713e2) (w 0x1f64282804d021a 0x14408c844d0f92 0x1a72056c077003a 0xd1431741f18cc6)) (q (w 0xbc05681f10d36 0x434072848b03c6 0x14408c807701e2 0x198c31e40ad803a) (w 0x2b20f1c63b0c96 0x1dc07881e30222 0x46408680e5003a 0x44203bc0510226))) (q (q (w 0x144089810d01e2 0x12941aa885e815b 0x11a420985ef03fa 0x198c0e9864b061e) (w 0x7431d805301ca 0x44c31e804d05de 0x1472078c0510232 0x1544f886790f6a)) (q (w 0x1ef43ad83550f96 0xa5c38080e50012 0xbc07880ad065e 0x134177807709fe) (w 0x4460288119003a 0x19e4346824d0a39 0x122a0f1c9f10c42 0x39408881e30196)))))))) (q (q (q (q (q (q (q (w 0x3c40568119021a 0xbbc03b84ff005e 0x7600e8051009a 0x1e3a03bc465026d) (w 0x134195801d1282 0x76177805100a6 0x5c400e8a171515 0x2732026c0a5003a)) (q (w 0x126c1e7405185ce 0xb1c20840538432 0x2260aa8088815b 0x193c3bb882d0ba5) (w 0x18f409f860681e3 0xd6c15f41118d22 0x4fe4c683748233 0x8d20b8c2df0355))) (q (q (w 0x1ee20d5c233008a 0x122a02dc64d00b6 0x40a0f1c5510406 0xfc06d808d0022) (w 0xfe06984f48023 0x23650c82ed0099 0x10e206dc17d0e1d 0x1802081c29d0642)) (q (w 0xc34461417d8756 0x7ce222883083e3 0x7d613083f90e19 0x9f20fec44f13c9) (w 0x76410e821b83d2 0x33e06b80ce843b 0x13d2112c0b90b35 0x69409142278846)))) (q (q (q (w 0x1f6428282350a3a 0x35e06b85648247 0xfc2114c2cf0e55 0xe9414042358952) (w 0xd2c25b816c846f 0x96e10c8530849b 0xe94011828f0bf1 0x18d2011c7e30286)) (q (w 0x1dac0a586330b9a 0x27442783d711b6 0xe9402583a30286 0x1672011c023068e) (w 0x78412042699536 0x8c136823683c3 0x8de4b683988047 0xc50982b31265))) (q (q (w 0xa06121825c8007 0x1482141c0f70915 0x11da00bc015002e 0x1c2a142c045008e) (w 0x1274107428f8492 0x1b62148c1870a96 0x4447c42a79226 0x14c1c74011882e)) (q (w 0x14e2e0853d0aea 0xaae0e9835b0d29 0xa9e2ba8053054d 0x161215bc0cb0eb9) (w 0x58c0e242bd801a 0x10f41f842c582ca 0x1944124858c859b 0xb7e49b84f4859f))))) (q (q (q (q (w 0xa1a173c5950dc5 0x1f444e842878442 0x9862da826104c6 0x794050801b0b0d) (w 0x1a6c32c804f05b6 0x293409e846d0902 0x13e34b83170922 0x13a09ec789003d)) (q (w 0x166c07b85eb06a2 0x14c2027c06f0712 0x99e34f826384ce 0x99c201876b0f25) (w 0x11343af804f0d42 0x160417c404f8d3e 0xb6e07e838884cf 0xf5c098404f809e))) (q (q (w 0x10e4208857d0af2 0xecc0ef8351089a 0x4bc02781430046 0xd440ae8a32809f) (w 0x1bc2d285f10263 0x100c30742ef8d2a 0x676097819d0292 0xb82027c04f05de)) (q (w 0x10dc06187911542 0x1a4395801f06b6 0x16bc057806100c6 0x11342eb80b10b06) (w 0x2422170c0fd0872 0x45c0b9413b8276 0x8e40eb81cd05df 0x1aec3ec80b10a0a)))) (q (q (q (w 0x13c35b865d0d22 0xc362c085ea8473 0x1a7c261828d0c0e 0xc4619f89d6861f) (w 0x1843c882d706b1 0x1134058857d062f 0xc3c07e8311003e 0x8e609d8239067e)) (q (w 0xc7635f82d30cf9 0xa6439488fd069d 0xc8602783ae8533 0xc8e2f580dd0c0d) (w 0xc2621c85790612 0xbdc00f835b05c2 0x8e4190804f08aa 0x3f418b80b085c3))) (q (q (w 0xd6c226857d0612 0xc841708311003e 0x14c435040b18472 0x1efa11cc69f092e) (w 0xb861fc84dd03ea 0xe7c1d487a91205 0x1843d042f78c32 0xc2621d832d0306)) (q (w 0xd0c14680dd0c1d 0x1ad436c84c30be2 0xfc2058c04f0162 0x10cc2e8843d0b82) (w 0x12a4236845f08a6 0x170441683f08623 0x124423684530ba2 0xca218bc4a90492)))))) (q (q (q (q (q (w 0xc8609785450806 0x13c190814300fd 0x100c303407f8162 0x26b4188895a864b) (w 0x1ff44f082490552 0xc9420186c50c32 0x8c0a1814900fe 0xc409781df0686)) (q (w 0xc6058804f0642 0x104430383d70319 0xecc0a1814901ba 0x77c1a1819d0046) (w 0x1240278321025e 0x13d2018c0b10062 0xc434e404f823e 0x1fc16d86bc80ff))) (q (q (w 0x2c601886d70062 0x17e41fb815d1299 0x142437b812f027e 0x1b5c01880b100fe) (w 0xabc0ee407f8062 0xc4097805a8163 0x49c16f403180fe 0x1a435b865d0d82)) (q (w 0x28c295407f80de 0x7764a486f6831b 0x23619d875b0119 0x14a16dc0cb09d1) (w 0x1dfc0d940538196 0x1fdc44c89270b7a 0xe6c3f183d31362 0x1f8a0d9c9cb0f82)))) (q (q (q (w 0x6cc37a42df85d2 0x1a820d9c03105be 0xf8c1f0876b0b9a 0x3941c4431187ae) (w 0xca6348831107a6 0x1b02199c9cb0061 0x12c11089490712 0xf4c0728027074a)) (q (w 0xc40d983290666 0x29e2013c03105be 0x1afc2fd859b096e 0x57c39641b3803e) (w 0x166c07289f70bd6 0x1a44188812f0712 0xb7e01880270366 0x3941e883770d91))) (q (q (w 0xd442f643118712 0x1f4c18b86c08653 0xb7c16e83110652 0xc401388a50366) (w 0x18c400687ec8367 0x9c1c480e501d6 0x1af416f80310366 0xb6c31a40278366)) (q (w 0x5120d9c621098a 0x23a43c7414583aa 0xc401382db8162 0xaa419e8326804f) (w 0x4bc52881de85bf 0xf8c02d81df8286 0x9c02dc12f049a 0x1c7c2f540278062))))) (q (q (q (q (w 0x1b0a188c04905f6 0x29cc2e686c100de 0x10e43ec85030a0a 0x152218bc76b025e) (w 0xf43cd80d3044e 0x844550819102d6 0x16c405780c30192 0x76c0f281f903ee)) (q (w 0xdec00f87f109a6 0xd54018836106ca 0x22cc1568294807b 0xc43678827007a) (w 0x265a01ec0270836 0xa54005800706c2 0x58441381fb03ea 0x209a003c41b0d9e))) (q (q (w 0x106c15686cf04fe 0x11b440186688017 0xb5c158845b01ca 0x1d6c14a80a506ca) (w 0x17ec1a183090552 0x1bc434f86c70f4a 0x16a406a87d90a66 0x29600e841b10ae)) (q (w 0x16240e6827b0445 0x29437c82490e26 0x11342a985790f92 0x35400f84c30872) (w 0x7fc42b85a90116 0x1a7c018801d0836 0xaa052c0270de2 0x532061c8e30892)))) (q (q (q (w 0x105c47c80f9002a 0x14f4061801f056e 0x1a2c21c84d30a06 0x1b8c339869f014a) (w 0x5aa00ac0270836 0x215c00e896501aa 0x87c0c58152814b 0xea41a085168187)) (q (w 0x111a06ac735055e 0x154c075824703c6 0x31c09c414d8986 0x28c05b859a82c3) (w 0x100c30b850d02e6 0x3ac07c80f50c66 0x19cc34f86bf0712 0x2de26185530dc6))) (q (q (w 0xc41f080070079 0x1e013841b107a 0x9c1eb83e3062d 0x103c417403d8062) (w 0x16fc1d2804b1156 0x3ac31a416b8986 0x1a8430c83890806 0xfc411084a90a0e)) (q (w 0x10f426185bf0ba6 0x234c01e816b10aa 0x9c20d80b7000e 0x84110804a800f) (w 0x182a01ec3e1074a 0x4e42cd89850136 0x49c27a40b7825e 0x3ea093c137058a))))))) (q (q (q (q (q (q (w 0x2614099806f0136 0x87c05b80c9024e 0x7c18982e70042 0x16fc09783e1007a) (w 0x14cc21c85030986 0x1c34e86f50fb2 0x1fc245403d8062 0x140c26185530272)) (q (w 0x643d0407f8872 0x1b8437787130186 0x4dc16280f50dee 0x1a7401e807f0ece) (w 0x140c29980070dea 0x130c21c87d90aa6 0x1e01381ff084a 0xaec1c088531529))) (q (q (w 0xb740ef401987c2 0x11fc08682f4807b 0x18c41f18411138a 0xf40a18023028e) (w 0x1e00380270062 0x1f2418987c70c25 0xcfc2268015061e 0x11fc16b86c71056)) (q (w 0x11b4013841b014a 0xc41f08007111a 0x215c018801d057a 0x1fe00380270836) (w 0x20ac21e82350ed9 0xd6204dc5bf0926 0xa4c17183bb108e 0x26c00a40b7803a)))) (q (q (q (w 0xcfc20880b70986 0x1fc46980a50b1e 0x1c013841b10ae 0xaf200ac12f0062) (w 0x106c018801d10ae 0x5600a8027000e 0x106c42b803d0579 0xc40138015003a)) (q (w 0xb740184007800e 0x1b3c0058732802b 0x2e00a80270062 0x131425b814d0bd1) (w 0xc40bb84971262 0x2c3b58015800e 0x195c0a286908017 0x1c7c25f84a30916))) (q (q (w 0x1fe49882f90242 0xef400580490806 0x82005c0070062 0x9d400a409b892e) (w 0x56c03f40158016 0xef400c80150092 0xc5401380070062 0x1c00584c30aa6)) (q (w 0x56010869e8017 0x74c1c885770ead 0x7c49882f9002a 0x1b3c3f180491056) (w 0xc41f0800b067e 0x26c34f4015800e 0x1fe003803107c2 0x5d449880410989))))) (q (q (q (q (w 0x1fc02480cb029a 0x106c00a8a87003e 0x5601380070016 0x1454303850b0021) (w 0x14c06584030b8a 0x7c3b58253079e 0x1a8406a89170952 0xef432b869f092e)) (q (w 0x9c024833f0836 0x1c0058031002a 0x82c3a6827c8023 0x20ea029c93105f2) (w 0xc9c0d9829701d6 0x20ac1d282e3003e 0x74c19f876b00a6 0xc400a80490022))) (q (q (w 0x1862029c0070016 0x13a43a486f9051a 0x100c49882f90416 0x12400881d300a6) (w 0x1c00a800b067e 0x14e00380488023 0x5600a80070471 0x32c00a874302e9)) (q (w 0x44543801f00a6 0x9c00580070836 0x1c7c25b86068017 0x52402487430622) (w 0x12401183b30196 0xc4005803d000e 0x1044a683b4800f 0x91c038400b8286)))) (q (q (q (w 0x5620c8aa48023 0x1a4c1694031800e 0xce2538032807b 0x42a029c8c11211) (w 0x7fc11c407183ae 0x734085815280ff 0x19a42c480f901ea 0x26e37886730dc6)) (q (w 0x8b422c8a5f08ed 0x13ec2d385bb0962 0x26c26985b1048a 0x1bc420a86730dc6) (w 0x1a7c37c813b0dd6 0x296003844d0f92 0x4c05bc0430145 0x8b4245813708ee))) (q (q (w 0x16ec25881d7045e 0x140c12284fb02e6 0x30e26985b10872 0x1842052c0a50de9) (w 0x17f206ac62d0806 0x42075c76b0262 0x100c31a86c30382 0x3ac0bb82210c32)) (q (w 0x1a8409784390a06 0xc6052803101eb 0x19c400f86cf0fc5 0x3e60978a770222) (w 0x11b402881bf0e1d 0x3ee52e83c3087a 0x3ec088813d01f1 0x140c097830d0bd6)))))) (q (q (q (q (q (w 0xc434c869b0872 0x69c15c40f9800e 0x1874315810d882a 0x432090c62f0c5a) (w 0x17dc2fa85e70be6 0x91409083f714ae 0x11343e48031048e 0x42086c0f9000e)) (q (w 0x140c09080118606 0x4c60bb821f0872 0x4c41fb8a570fc9 0x3e408681770442) (w 0x294003844d0f92 0xc605280f50062 0x88430a40f58d3a 0xfdc01040f98a7e))) (q (q (w 0x43607c82750043 0x4621c85030021 0x29408680f902ed 0xd421b40f98062) (w 0xd626b86d70082 0x1062fc815d00b1 0x18c202cc24304ea 0xd400f410d8022)) (q (w 0x172400c8331074a 0x88430a810d02b6 0x3d407c805902ee 0x1bdc0038031014a) (w 0x295c2fd40198062 0x18cc28486d907c6 0x62018c69f0022 0xf6c237403584c6)))) (q (q (q (w 0x1dac31185cd08a6 0x133432b80350806 0xc449b84a90b96 0x64261855308aa) (w 0x11bc21e86fc806b 0x11b418080d5091e 0x173422980110442 0x24dc01a82490e26)) (q (w 0x172c27e80310952 0x1c26184d30aa6 0x9f2008c4550032 0x92404d4031820a) (w 0x6400386eb0d3e 0x86414d40358022 0x26429886570d2e 0x154c2d889370942))) (q (q (w 0x15fc26184d30a92 0x6e405f40598952 0x105427d801f06de 0x184c30186110096) (w 0x1252025c4c30b7e 0x1e142f1409b859a 0x10e4281812f137a 0x12c04d840306a2)) (q (w 0x114c23684210602 0x16fc2e5821f0442 0x12a426181770b9a 0x4401a80590492) (w 0x11ba008c019000e 0xc040bb821f0cde 0x130c2e584530b9a 0xd637a84a90492))))) (q (q (q (q (w 0x15241b783710e71 0xc0401a86e9082a 0x16fc2e5821f08a6 0x12a426181770b9a) (w 0x4437a869d0492 0xcb2008c019000e 0x16042fa40198f52 0x99c2fc40358c22)) (q (w 0x171c1ac404b8d12 0xbba02cc33f0592 0x26e2618553126e 0x296211842108a5) (w 0x17d4316894f1411 0x1c008812f028e 0x2fe0ce86d6800f 0x8c1d9800709ce))) (q (q (w 0xc8435e40078022 0x1a72003c011000e 0x3d60e48149064a 0x4407a80fd017d) (w 0x4bc005823c81eb 0x10dc1eb814300e6 0x3d405f80230766 0x1862003c011000e)) (q (w 0x160435040738806 0x4205fc5eb0c0e 0x1672003c00700b6 0x1bdc34e86890492) (w 0x1ac0b0401189ae 0x1c4c10981f280b7 0x3d654085b480d7 0xd244c781fd0925)))) (q (q (q (w 0x8cc1d886bb0346 0x7940e682451332 0x32405d81270c16 0x10e428186910946) (w 0x17b43ec85050a66 0x1bb205dc0070d6e 0x19fc2f540c98bb2 0x2161ce808481f3)) (q (w 0x128436d84a90db1 0xee43b9874481fb 0xf643134105916a 0x1b5c31886f706b6) (w 0x12841b9835e821b 0x279c1074127894a 0x35c151412f8b36 0x4c606580c70182))) (q (q (w 0x1a40ea81cb0141 0x134c29e84a3041e 0x11405187e0827b 0x304063813305d6) (w 0x536416871c828b 0x2342398891102d 0xbc41bc408d8676 0x3f2004c0090226)) (q (w 0x21207ec1d314da 0x13943074085874e 0x139c34841138bfe 0x236c45541538d2a) (w 0x2a44ce87a282b7 0x1faa0aec1cf1452 0x8c1d9416188f6 0x5d6003864c82d7))))))))) (q (q (q (q (q (q (q (q (w 0x14c43284015802a 0x7fc3a080150317 0x64610c8714802b 0xbaa0cec0cd0145) (w 0x394118814100c2 0x82405780cd0246 0x48e3ec8541041a 0x8200ac0070029)) (q (w 0x8640f740218432 0x106407a40218042 0x17aa010c0210283 0x28dc2fe41b3946e) (w 0xc5410c81b30e26 0x540ff84c30aa6 0x1e3c1fe40218042 0xcfc208885d0616))) (q (q (w 0x8240e9869c8373 0x8643ec8541030e 0x174a0e4c1410dd2 0x54c4b080fd084e) (w 0x1f6426985410b62 0x6460e4819081fb 0x100c04481b901f9 0x50c00a89610c0e)) (q (w 0x61c10c81910392 0x5ac3ec8541006e 0xd442fa40158042 0x840a180151466) (w 0x8637a80158322 0x1c4c2ef83051469 0x9e409140898492 0x924044814302d6)))) (q (q (q (w 0x130c2a981410df2 0x193c34f81ff13fe 0x5437586e3000e 0x20dc46140158042) (w 0x7fc13840218832 0x108c20e84a081fb 0x74406680d28247 0x64623c87ea8283)) (q (w 0x1fac1da88670695 0xedc30a41b9876e 0x10344b082170393 0x1f642a081ff0d3a) (w 0x21f402641cd802a 0x193203cc2ed00f2 0x15040f640118022 0x290400541d78a0a))) (q (q (w 0x76e4a786308017 0x40203ec3b700f9 0x74406680d3034a 0x85c30c83ab005e) (w 0x61c4b0820f0a9e 0x7fc33b86ed0db6 0x74c09187d90a82 0x181a080c4d30b62)) (q (w 0x150406e82f90c4a 0x18f40c387d90bd6 0x19fc2f241df8d32 0x153c1078269023e) (w 0x5940d281bf014a 0x150428282490362 0x130c3ec85d90b96 0x14c0ef81d30202))))) (q (q (q (q (w 0x10640688015039a 0x77e0118160814b 0x78e3b5870b0645 0x14142c1828f0225) (w 0x130c3ec84390b96 0x290c0f18101076e 0x106402980d1014a 0x14e00a81cd03be)) (q (w 0x2962a78141041d 0x25840e883350a9d 0x19dc37681870206 0x67410740d18d82) (w 0x6940df817303a2 0x1c4c2ec821502ca 0x154c0e9812301a2 0x16c43ec85410986))) (q (q (w 0x152c34840d189a6 0x1c2c30341138d32 0x4742f58253096e 0x1c6c065805b06ba) (w 0x195c21c85790fb2 0x1dac385405b877a 0x5540a88607023b 0x1a84054805b0c7a)) (q (w 0x54408e861880b7 0x139c34a411d82aa 0xe8c017829d00b6 0x3d40ff86990d22) (w 0x540298419039a 0x3f400488ec80b7 0xe8c01780d105ae 0x10640e680f503fe)))) (q (q (q (w 0x2600a805300b6 0x6ac0b281bf0149 0x40412485d90e26 0x48c1d1802f0012) (w 0x14142d8805b03a6 0x1f6426985530a82 0x7fc20c80f50986 0x1a62004c1cd002a)) (q (w 0x75c3ec405b82a6 0x5ac029805b014b 0x73400481430152 0xe840b64009802a) (w 0xc5418c8722802b 0x14e26181ef0aa6 0xad42b889130dad 0x7bc1fb853f075a))) (q (q (w 0xbc0ee821903fe 0x19340ff821900a6 0x1bd434e8009004e 0x150428281b080a7) (w 0x29434e405b8492 0x6cc31e405380a6 0x2a60298009004e 0xb4c12e875901d5)) (q (w 0x22409d86f881a3 0x130c2a980d10c9e 0x2401381ff0152 0x3340c7402780a6) (w 0x2a4052802680a7 0x12841558548804f 0x1cfa044c4d30b62 0x11e402b40a98896)))))) (q (q (q (q (q (w 0x2a401640578fd6 0xb602b817b08ce 0x99202bc1910f89 0x14b44e180fd0212) (w 0x9c1f080570fd6 0x1e3417487ea80af 0x15e01383e100ae 0x9a054c7eb004d)) (q (w 0x22401740d18746 0x136425380570826 0xb405483f308f2 0x3440ff8009004e) (w 0x15e461802e805b 0x4601681ff0021 0x1ae261855300d5 0x44044c3a30905))) (q (q (w 0x290c0864011804e 0xb434e81d30022 0x9c04483a3005e 0x9c0048a3b03fe) (w 0xd4c37f891c8023 0x2260a8867f148a 0x2243b5870b0391 0x3f40088027005a)) (q (w 0x17e40ed86148023 0x141437b828f0b9e 0x1a740e987d90dae 0x2451d802d0022) (w 0x3e403e4009804e 0x260048027014a 0x272008c0810dd1 0x46a013c157068e)))) (q (q (q (w 0x1414261855304ba 0xb60e980090fb2 0x16240c3827312c1 0x69c064807d83a6) (w 0x1d6c259408183a6 0xcc40c40898d8e 0x104318403387c2 0x1bbc2c48243048e)) (q (w 0x10634e81d30012 0x10437781a70fdd 0x106004869d03a6 0x4a41be80ab06d5) (w 0x295a04ec3ed14ce 0x179430d80a987ee 0x2aa064c5dd0157 0x50c15d86450c72))) (q (q (w 0x69c26185530192 0x7fc31e87410c96 0x2ae02080070012 0x17ac01b8027005d) (w 0x13340ff8699017e 0x294c20040278156 0x7fc090896107ee 0x1f243ec8541099a)) (q (w 0x9c2ee8245089a 0x154c10c81770156 0x243ec85410986 0x12ec52940278082) (w 0xfdc52940378bd6 0x146c07f86290be2 0x6140df81730066 0x74c4b0812302c6))))) (q (q (q (q (w 0x134c2d887d90a82 0x9c01b85dd048a 0x130c0bb85530486 0x9e10c80410156) (w 0x54445383830251 0x91c072863307ee 0x2ac01686630486 0x9c378869f0082)) (q (w 0x294c2f540278012 0x52c05f403387ee 0x29426680330c46 0x10405580270067) (w 0xde0e58254804f 0x822055c89b0885 0x1f642a08177006e 0xdc12788b6806f))) (q (q (w 0x13342bf820102ee 0x61c34b8657097a 0x9c26985b109fa 0x132a05fc0090d32) (w 0x111421a89ed032e 0x34c13981aa8193 0xeac01780cd03a2 0x83c33586130a9e)) (q (w 0x15040ff818700fa 0x74c09187d90a0a 0x1f610b84d30b62 0x5dc2fa80a90ef9) (w 0x15040208961030e 0x1622054c0bf0fb2 0x1f437380d5048e 0x2fc0e980a9042e)))) (q (q (q (w 0x2a601380410012 0x10405480290fd5 0xcc0dc4029804e 0x9e0148041004e) (w 0x7ac040802980fe 0x1504261855303fe 0xce00480270fb2 0x154c13e8251116d)) (q (w 0x1fe26984fd0986 0x61c03f8215116d 0x1a5c2bf86990d42 0x9c26984fd0cae) (w 0x1f402d407f8012 0x1fc04086f30dce 0x1f642a08033097a 0xba019c009004e))) (q (q (w 0x474039815b0982 0xb4124876b0df2 0x74c013804103fe 0x44c19f814c805b) (w 0x13f402081ff0afe 0xcc0b5800909a6 0x6ac0e880d280e7 0x16c12481870a9e)) (q (w 0x20433586f30dce 0x1cc0e9812300a6 0x14142d8803302d6 0x9c3ec84d30a82) (w 0x233c24940338012 0x663d48019052e 0x9c0ff8007059d 0x102029c0070c7a))))))) (q (q (q (q (q (q (w 0x14c01680530366 0xb40528028805b 0x10420d84848053 0xa40ff8033004e) (w 0x17fa004c0490012 0xcfc05640278f0a 0x2413781748053 0xce1378008805b)) (q (w 0x193c201828d0c01 0x1792020c4c3000e 0x186c143860101ba 0x18f4327833f0082) (w 0xb400384c30aa6 0x1ea020c00904de 0x1343ad85b305be 0x1c12026c01d05da))) (q (q (w 0x21417280d9066e 0x2c3d740539186 0x16e20a80c28017 0x1042fc8a63027d) (w 0x106446088c280e7 0x1bb402d866880f7 0x12f433b86e51506 0x11ec484405b8082)) (q (w 0x1ae035865080fb 0x1fe19f82cb0ea9 0x20619f83a30ea5 0x104039807b02c1) (w 0x1a6407d85ea80f7 0x29603d80730d36 0x17c202dc05b0de5 0x1b4c28486d501f6)))) (q (q (q (w 0x1cc03f808100b6 0xb2c052807b0082 0x16e039833f0082 0x13942f2867f0c35) (w 0x113428286510afa 0x1f6432280810b96 0x16c31e807f0986 0x104005804100e6)) (q (w 0x1792005c00904de 0x19fc2fc40418742 0x24016826f027e 0x25dc03780268013) (w 0xb62018008804f 0xfdc00f80b50329 0xd4452b878910ca 0xb43bb863d0012))) (q (q (w 0xb600385e5000e 0x5da020c0070081 0x186c12380410eee 0xb6003863d005a) (w 0x1041da835101e1 0x1e0048007005a 0xe8c003402d876e 0x2ec33f89848083)) (q (w 0x140c004800b14fa 0x178202dc0070872 0x140c01389770cfe 0x44402d80278872) (w 0x1c20c84390a06 0x10400f800b005a 0x29f433f85ec805b 0x10e42818111004e))))) (q (q (q (q (w 0x22013c0070016 0x5c4038405b917a 0x1faa038c5890a42 0x197c038407387fe) (w 0x143432280730c96 0xe8430d860109ca 0x194412485e50cfe 0x191c31e841900b6)) (q (w 0x7c4ef86490c82 0x141426185cb0aa6 0x11343e4857d0fb2 0xb4003800b0082) (w 0x104013801e8017 0x1aa00fc007076e 0x1c005800900b6 0x1a004c01f0c7a))) (q (q (w 0xfea003c0090372 0xcc0034009843e 0x1a005c22b000f 0x95c003401f84b2) (w 0xb60878006804f 0x1a019c241000d 0x2c0d6404184be 0x1ae00581d880b7)) (q (w 0x1a038c26b000d 0x8fc003407384da 0x1fe11d800680f7 0x1a040c815000d) (w 0x2c44a40a5919a 0x2b600582548153 0x1a05ac00b0d4d 0x1e0400340bb835e)))) (q (q (q (w 0x30e43d8006817f 0x1a066c00b02f1 0x2c10e400783c2 0x366005814481a3) (w 0x1292005c00b006d 0x30404880930f9e 0x1a34083849e806f 0x1e5c37540918f9e)) (q (w 0x160c3c88a648127 0x3ae01784390916 0x47c09885930ac1 0x3d614b811881e3) (w 0x1054249842b0659 0x1944414861a81f3 0x93207dc64f09d6 0x101425f40bf817e))) (q (q (w 0x3f6269853d0412 0x3fe326812d06ad 0x193420687431405 0x14f407f816b0092) (w 0x36409b40ff89a6 0x71c01940d98946 0x5ca084c2430203 0x32c5018135042a)) (q (w 0x273c36b88c3005e 0x3640308769106e 0x10e426985030a7a 0x1b8433780ff0832) (w 0x103437486890c9a 0x93c050410d88aa 0x6d40bb8037018e 0x164406d82010016)))))) (q (q (q (q (q (w 0x113426a85210b5e 0x103408680110dde 0x1b8432686890dd2 0x3fc25e84cd0cde) (w 0x72c10a82088017 0xb5c08a82ee821b 0x1e438386d710fe 0x115406c80610ed2)) (q (w 0x1b84326866f0bf2 0x1e400888b680f3 0x140c2c8853d021a 0x103421c84d509a6) (w 0x19bc37086890dd2 0x3fc25e84190016 0x1e607f81b90017 0x1ec4239807f0709))) (q (q (w 0x3fe03c841900ff 0x70c25180b90069 0x75408b410f830e 0x1bc436f81730e4e) (w 0xcbc32e41118cd6 0xa5c20f82d701b6 0x1054290805108ee 0xbac030806f0222)) (q (w 0x446269853d021a 0x31c028841f0141 0x140c25180d9006e 0x14f408685b10872) (w 0x44e0e0816509a6 0x45c0e241118222 0x7540b980c70142 0x1b9c10c8727041a)))) (q (q (q (w 0x44433386dd0dd6 0x1404266810f021a 0x43e269853d09aa 0xe14121800904f9) (w 0x1c3c23b846d05fa 0x262618553099a 0x12b429b80d10941 0xa740508001019e)) (q (w 0x128c33e80370036 0x130c2a981c11402 0x194c2f484d30b62 0x10f421886870352) (w 0x1f3c34181bf085a 0x2434284d50b22 0x1a143e7868b0d0e 0x402067c10f0ca6))) (q (q (w 0x2410482430346 0x13ac2c6865f030e 0x192431d864f0c96 0x134c29e80cf0c6e) (w 0x2422004c07901fe 0x236435d40cf82de 0x179a007c5f7001e 0x36c236865d0786)) (q (w 0x29c4290870f083e 0x61c175806f001e 0x13542c881870226 0x3461bf8610801f) (w 0x1ae42cd82250196 0x3fe4fe85f511b2 0x12426680f3001e 0x12f40678795001f))))) (q (q (q (q (w 0x2603c84190012 0x4341068063009d 0x19dc372821901b2 0x14f421c85030df2) (w 0x362067c18709a6 0x140421c8503058a 0xa0401940d989aa 0x26a080c8250bb6)) (q (w 0x10bc218841f02d2 0x2bc0608237052e 0x1840c384d50b22 0x115406c8219041a) (w 0x43e269853d030e 0x43427a811f0419 0x14f429386b70cba 0x44e031806f09a6))) (q (q (w 0x43c01782191405 0x61c269853d0226 0x115406c8009019e 0x4543cd8430821f) (w 0xcac19682d7052e 0x4344e783430db2 0x18c08786bf0bf6 0x364030806900de)) (q (w 0x164403c8455030e 0x43e269853d09aa 0x466375825b0dd9 0x1902087c009021e) (w 0x68c1758a01066a 0x71c0ea811b8066 0x13d42058727087a 0x90c12885bf0a7a)))) (q (q (q (w 0x5dc26184d30bca 0x193c32884eb030e 0x18dc32386490f3e 0x43e03c8009021e) (w 0x1a0430687d50a4d 0x10a407780470816 0x194c0c4810b084e 0x16a08ec68b0d06)) (q (w 0xd5408e81c5008a 0x14d403583390942 0x23c0b984f50a52 0x194c22a84a3026e) (w 0x10e42b585030d06 0x135428084c30b7e 0x452035c4d30b62 0xd0c340832b05ae))) (q (q (w 0x184477809b139e 0x154c2f4893700d6 0x1a3434581070986 0x194c34186850c76) (w 0x1ae0048079021e 0x36c0d4804f0279 0x19dc37286f30a42 0x134c29e818704ee)) (q (w 0x28c20f8172809f 0xdc06381a914e2 0x128c16282eb01b2 0x16c426a85910a02) (w 0x134c29e818704ee 0x6a405385a0811f 0x128c1758037018e 0x16440c384d30b62)))))))) (q (q (q (q (q (q (w 0x814298410f89aa 0x47605081c4822b 0x102a08ac11504ee 0xdc10c809b083e) (w 0x134c2d884c30b7e 0x1c82047c08f0952 0x59c04741218686 0x13c10c820d0412)) (q (w 0x13e0c384d30a7a 0x18403784ef0d7d 0x153408785fb052e 0x13c33980930de2) (w 0x464027c4d50b22 0x5c021803e811f 0x190200bc2eb08ee 0x28414f803f94ba))) (q (q (w 0x9dc21e81d5002e 0x61c538854d0942 0x1e7c327864b0cbe 0x23c31b86470c92) (w 0x16c429e84d50b22 0xc0404b404389a6 0x3340f485cd08a6 0x6c290408f8132)) (q (w 0x4dc142808f0312 0x172c21c85030946 0xdbc26985b10942 0x23ba047c4c30b7e) (w 0x1a1c047806100b2 0x1a343e7868b020e 0x1a0c342863b0122 0x134c2d880430ca6)))) (q (q (q (w 0x166004807900d6 0x83c035c0cb00ad 0x24e269853d030e 0x15a04bc187145d) (w 0x26f41964057857e 0x107427a409980c2 0x45c0698597012e 0x3640318069097a)) (q (w 0x24c0e581d508aa 0x24c0b384d50b22 0x23e405c80d0819b 0x34621c85030946) (w 0x1bc35c88d90be9 0x2ec06680fe8247 0x106403c805902de 0xb5c18f803e819b))) (q (q (w 0x68c183846b0662 0x264c227864905d6 0x26f4183403f8176 0x33421c856b007e) (w 0xfe20c807900b2 0xb1406c8415021d 0x15a066c4d50a02 0x105424e85f70242)) (q (w 0x75408b8597012e 0xa4c035809302ce 0x13542c884bd0032 0x5a00cc061030e) (w 0x83c04a81e70142 0xb0c078848b041a 0x197420a8a710a42 0x18c00c86bb0d6e))))) (q (q (q (q (w 0x61c066806900de 0x14f426a8591097a 0x66068801789a6 0x20c00280df0071) (w 0x6dc0de8a0d000e 0xd0c24984910376 0x48c35c85f513fa 0x5c00c806100de)) (q (w 0xb0c47a80aa800b 0x194432f8a710a9a 0x18dc32386490c96 0x134c2c885b1000a) (w 0x12f4004803f09aa 0x17a2002c07900b2 0x1e05d84f30e22 0x12bc25080a90435))) (q (q (w 0x130c2a986830216 0x429b84d30b62 0x1f7200cc6530312 0x14400d82c3014e) (w 0xa1400c80398a42 0x12f42518137006e 0x10e4281868d0ca6 0x1f3c34284d30b62)) (q (w 0xd0c07c40198d0e 0xfe03088ef0bd2 0x164400386870032 0x14342863b09aa) (w 0x1e420c800900b2 0x14f413c820c800b 0x61c0b580cb09a6 0x2600280078092)))) (q (q (q (w 0x660a3814901a9 0x2600280790012 0x62a003c0070031 0x1064327807f09d6) (w 0x6445e815c8033 0x14c406d40198286 0x13ac10680c50142 0x14f4323863704ee)) (q (w 0x61c29082a109a6 0x14408680aa80a3 0x192c53885210586 0x134c2c8853d0032) (w 0x191c324818709aa 0x5ac02480090c6e 0x4c2002c079000a 0x3bc09340098586))) (q (q (w 0x23e409b80c1040e 0x157c0c281c30946 0x134c2d884390a06 0x45c08f85248033) (w 0x14f400c81c500c6 0x60426a84d30a02 0x7940b984f50a46 0x1b743338455000a)) (q (w 0x70425140198c92 0x260445a86110172 0x192420c80190346 0x1140c6805a8033) (w 0x6600c8118808b 0x64028c01f0b69 0x153200cc00b000a 0x24c14b81d50f36)))))) (q (q (q (w 0x79420c88c10132 0x3640318069000a 0x6426a859108aa 0x75409740578016) (w 0x5cc27a8117023e 0x79402b865d0d6e 0x1bc269853d000a 0x115400c80d900c6)) (q (w 0x166060852480af 0x10c414b80990225 0x18c02b80590f36 0x140f280d900d2) (w 0x16440c384550016 0x64269853d09aa 0x1c2c08480fc80af 0x260445a8601042e))) (q (q (w 0xd0c231405b8832 0x5f4017407f8786 0x75410780c50166 0x18403f8641066a) (w 0x179402d81a305d6 0x2c00281e509ea 0x64269853d030e 0x16e02b86470c6e)) (q (w 0x7542f2843d0235 0x9c20584f5038e 0x1d0407d879f0e4e 0x18dc323805b0c9e) (w 0x2c00281e500ae 0x130c2df8553030e 0x14400c84d30a7a 0x66024800b000a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,70730683825116388485349511),(2,1035927981934231706),(3,1085493966247567391),(4,259990984923097718137762799626),(5,8855473083361042579488),(6,16107921555),(7,5132066196709851480571440118628383),(8,131957100691555),(10,711654513299431454),(11,5050916749138848258296840783659039),(12,8671005642623947063328),(14,14698537099),(15,16980091061),(16,9335174026812301435087),(17,1761313),(18,119861197004935),(20,132505043992718),(21,8523413693780991590568),(22,14698127515),(23,14362787926),(24,4612208495361817772064),(25,103366039781530),(26,139103656787992),(27,111834272426507666664382483),(28,297137951994366391969462239242),(29,8671010166567827783815),(30,9335137998007966294048),(31,886437912624290528637735059471),(32,16980091037),(33,5111781311226121239386941592887328),(34,3910903417103911632902),(36,1490998),(37,1139542659334135831),(38,76473229100791863128080518),(39,41875712501564385193057795292363227167),(41,626472924181683594133886976134),(42,26297162157928485549760538),(44,1396146123605008403),(46,6107619350),(47,1116976278861160472),(50,10551947481160811274251),(53,9187397383090589655063),(56,183),(57,159),(58,50033617985567),(59,17594266632206),(60,1080990366621221018),(61,1400987),(62,9335174030111171854543),(63,8892389103251366224014),(64,139103993290957),(66,1121523315238363278),(67,16980353057),(68,626472924366164547869358022856),(70,1139543212648259791),(71,11419330894640988916261227769081475593975781122062),(72,916151800548456154392152391734),(76,1085481322938613775),(77,309521583516890365980823404559),(78,626463856463079548295373340825),(79,901329760961706433389148102732),(80,3948053620326769246214),(81,1823976541990764550),(82,139104932823221),(85,4427691510631579942946),(86,4575242923781300437020),(88,129208120172751),(90,65889777709046191922167814),(91,14942200488369695350790),(93,132506923581613),(95,120407261954081),(97,139104597278877),(100,1121528813870399670),(102,4746653354683114629074428476252174),(103,623996737775917734027000545311),(104,616563659513821458308295548942),(105,1751918947952836614),(107,1472695771055865862),(108,3911173644626761605134),(109,307041472308928677687792549922),(110,16174489745),(112,963870386419859479),(113,391843406298734606),(117,65894353195156653968973850),(118,50033080918045),(119,14942272545964605792262),(121,139104395567159),(122,109407514583062),(125,792357796619683900137452863518),(128,792336033150962685012301242400),(129,463918595677175822),(130,75264524660127664608821401),(131,1116992771535577142),(133,3800479667736824397834),(134,170427993727014),(136,41210814522687075322221045887246008351),(137,74961001694350748468633615),(138,422000315874405389557207768168547594911750),(139,1823976542863245327),(142,747748126183627400183957012486),(143,14351814606019314769930),(145,75264524637575024002457615),(146,9150287688078612226075),(149,66498484090639526938230929),(150,9150666038282174070815),(152,193140409412957761349448032266),(155,1288047087694594062),(156,1288047087694561294),(167,8523328107241766830103),(181,704545),(185,222108060123170),(187,4026990624),(192,194620672491619),(201,1040455772025569414),(205,1085485721588998279),(207,711652309847171095),(208,132506654941329),(220,16711401505),(231,136905372205213),(248,136905372786903),(276,1040449725315358862),(293,1121528813870309583),(301,8389599287),(302,1441218405239021600),(304,76473708761182573553754232),(318,175925887434784),(321,409845160357314579),(322,58830448975883),(328,886458763679773548575596142614),(332,9335137998015349579983),(338,12027736550504451858438),(339,15533275522623636693014),(342,1085494518957662409),(354,20267163662),(355,121509995208846),(360,139104396075069),(361,96723400707168341942788128),(362,203424282624101),(364,8892389116448727556303),(365,129208120205519),(368,9335169526509195460765),(373,56628540162062),(375,3689583020616311783439),(379,623994626251401542333050617880),(381,136351656837177),(383,139104395829436),(398,6490997545790706143291930548224032),(399,1504246261309063182),(421,86871888822305),(430,1540278906014392339),(436,139104396083388),(438,981902930159517831),(452,43432857034778),(457,1540278906820018198),(464,86871687438366),(468,14430077081),(487,206716307144760),(513,16174522521),(516,9187564043226314358990),(523,10551929453568162258970),(524,1884387),(525,1917155),(540,428),(550,416),(552,8634058098081557733406),(578,76171514199766513923932342),(581,17594266632214),(593,17594266599438),(603,14698094737),(607,30790016974870),(609,413),(610,1116992773615460380),(617,420),(618,424),(625,1139543212648104124),(629,819742001720664094),(634,213311967100962),(638,3449191),(641,3514655),(652,1085494517682217105),(656,58830784872486),(664,8389599288),(665,3547439),(668,136349642858551),(670,3449143),(672,3547447),(676,7785431122),(678,1612345298024710199),(684,3547457),(693,3514703),(695,1035908187906162790),(700,3514711),(704,16979796113),(705,3514715),(706,131951194357894),(710,9150404802557564420126),(711,14832853192),(712,3481959),(717,43432857034774),(719,3481963),(726,4464634533428104454169),(728,3449203),(759,1067469673812541582),(774,1504245711217672223),(815,1053929181136314398),(816,1974493),(897,3383583),(901,32989040082969),(902,9335137989766931775669),(909,3547423),(914,113812742217870),(915,1396182408629731366),(917,1040449725315334286),(923,9298212975317508284491),(928,1116992773749678110),(947,131955220013071),(948,131955221053455),(955,1116979579207491614),(956,1035947767908458579),(968,1558295504688332826),(970,1139543207480066078),(973,445884951620042758),(975,1135043456143368222),(980,132505379938511),(981,129207784136843),(984,1139543212648317098),(996,3416427),(999,1053968768856514614),(1000,1139543212648358057),(1004,432),(1007,120410617782426),(1009,1761484),(1044,1441220603993653277),(1050,1040449725517127830),(1053,3210048751038095417370),(1089,120960977616923),(1099,111838108835818465202454612),(1100,1085496717980950733),(1114,16711778457),(1115,886401339703400408729478545442),(1117,121510733349021),(1119,1085496718383489169),(1120,1085496717980852429),(1121,16711868620),(1122,1121523315976560841),(1129,16175128777),(1137,1044962122311327951),(1140,120410886234317),(1141,8707921672962383143112),(1146,1666400588180938805),(1148,10551929453568162258958),(1153,1058460275534569670),(1161,188022595969046),(1171,1085496717511073962),(1202,1040455773166624934),(1203,8523413693780991590534),(1204,1058470171944542378),(1209,127008760782983),(1216,129207784546474),(1217,86871082917903),(1218,113260302041103),(1225,810742502202261534),(1226,1135039612953886892),(1232,136905372827879),(1234,76473708761173775380611253),(1238,1085497268072161425),(1241,1058466322915647630),(1255,1058466322848104590),(1256,1116991675178483832),(1263,8486430102296889712670),(1266,927840490828922958),(1278,1035926881885814886),(1309,136905372819687),(1310,767614100285683726121861111835),(1315,7504798598752546588773300688011298),(1316,1000367381845491118797169770530),(1336,1612347497450889271),(1347,9150666051479267893455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x9e0e18059022d 0x794021817301a2 0x134c29e800b000a 0x6432486dd0cce) (w 0x15e16380a480a3 0x1bac07480ad04b9 0x128c09b80d1023e 0x13340b984f5004e)) (q (w 0x199c36e864900a2 0x10e4281800503ca 0x134c29e84c30aa6 0x10b421e8994804f) (w 0x33403480630f36 0x16440f2817f00b2 0x61c269853d09aa 0x191c32f88b680a3))) (q (q (w 0x10c25e80510c6e 0x1644005800503ca 0x9c0c3801909aa 0x14633080a48087) (w 0x36c0ea801b0141 0x1d042908727041a 0x18dc323864b0f2a 0x10c26680510222)) (q (w 0x140f28027030e 0x64269853d0016 0x13542c8803e804f 0x42c01c403f8d0e) (w 0x1a0c32981e5097a 0x244083808e8073 0xdc14280390d16 0x1a3401f84a3026e)))) (q (q (q (w 0x134c2d884390a06 0x18ec34286830ca6 0x10c201cc6870f9e 0xa14051810b0036) (w 0x140c2518137006e 0x16c426a85910872 0x36c218403789a6 0x5cc01b81c30382)) (q (w 0x1f3c3438039099a 0x194c34186850c76 0x6426a8591004e 0x1600281e50016) (w 0xe840704007800e 0x179429e820d0017 0x19240c3827909a6 0x140248023000e))) (q (q (w 0x39403b400580f2 0x15200cc005000f 0x22c17740238ef2 0x8c017819b0ade) (w 0xd0c4d9832d052e 0x79400c80610bea 0x1b7433384190f56 0x1407283890d72)) (q (w 0x48c12d86ea8033 0x1bb400c89fd000e 0x1e00284190176 0x179c2f9809b0bf5) (w 0x26c06e86168033 0xa5c2a68169083a 0x33c00c8343065a 0x36403088c100d6))))) (q (q (q (q (w 0x2e426a859108aa 0x1afa011c48b0182 0x182c32e809b0756 0xbc01186c10d6e) (w 0x122c06580b90182 0x3941c4800701b2 0x1e20c8455000a 0x19143c887e3005d)) (q (w 0x394235896905ae 0x8e20c88c1000a 0xbac030807f0bc9 0x8e32480230346) (w 0xb401788c301f5 0x11ac16b82f30206 0x1eac17581a31302 0x130c2a98419000a))) (q (q (w 0x10e42c180230c82 0xe4a013c0070c92 0xe840cf40378522 0x190432489df006e) (w 0x1ec4c088c2806f 0x75405140398832 0xe43a081730412 0x19c0368037005e)) (q (w 0x8c32080271306 0x160c2c8853d021a 0x10e426a84d30af2 0x18dc3238649030e) (w 0x3aa003c005000e 0x26cc19582d70fc6 0x23041a1813700c2 0x10e433e85e90a06)))) (q (q (q (w 0x1064003863b0712 0x23aa003c00501ca 0x230c1ce82e50bde 0x4dc030812d074e) (w 0x10e42818417005e 0x106409b876901ca 0x10e4281800501ca 0x124003864d000e)) (q (w 0x106403d87b0800f 0xbc010812c8047 0x1c011848b0196 0x4dc3b4800501ca) (w 0x39401184390a06 0x1e52010c007000a 0x130c2a9864d05a6 0x1e02480070042))) (q (q (w 0x442a680090859 0x61c26a85910cde 0x29c400485208023 0x1842004c6bb0cba) (w 0x2e437485f501ba 0x13a010c0e50916 0x140038021002e 0x4dc03180210022)) (q (w 0x1407283890916 0x5e00384390a06 0x12a425081d50141 0x16c447a82eb0156) (w 0x61c29082c309a6 0x8626a859114e2 0x84275801b0419 0x191c31b853d0156)))))) (q (q (q (q (q (w 0xb0c26985b111ea 0x164453881870a42 0xcfc196402189aa 0xc6c0e0845c8047) (w 0x8403080230c82 0x1354328865f0b3e 0x61c3258521052e 0x1c00b864d0c92)) (q (w 0x8606d8520802f 0xd0c0888057001d 0x3e0c384cd0bee 0xcb409883430bcd) (w 0x29c429082970586 0x61c26a8591001e 0x260c38008801f 0xd4004800f0021))) (q (q (w 0x4dc05c806100c6 0x1c6c072848b0712 0x2626984fd0fb2 0x8340ea801b0145) (w 0x5cc05582190e4e 0x6a43ec8541021a 0x13f453882c30042 0x192c0c3852109a6)) (q (w 0x2432486370c8e 0x1c0028017099a 0x1cac35e40058092 0x122c20b80af005e) (w 0x1f6438d806f00c2 0x260428a86800f 0x224007c05d0dad 0x24017812d118a)))) (q (q (q (w 0x1c09980610836 0x5ca008c767000a 0x83408682190dc6 0x1f642a081170386) (w 0x5e099841b0192 0x5644b2809d0db1 0x86429c82fb0082 0x16425f84c50306)) (q (w 0x5c04a80f701ce 0x1f642a080e50266 0x53a00bc41b0192 0x1f6438d848b082e) (w 0x59c0b18a3c8037 0x18400d801702ca 0x5e3ec85410a66 0x832010c1c30225))) (q (q (w 0x5c01040238386 0x106c00280110192 0x5e4b989668023 0x12c25140098012) (w 0x79408089d0804f 0x116422d80470f36 0x1124121836908da 0x8140df843504fa)) (q (w 0xd607280f30306 0x168c2b6809f112d 0x108c144828b0d6e 0x28408f80010f36) (w 0xd40e2810d0352 0x106c01380c9099a 0x16c42a084c30aa6 0x30422687c909a6))))) (q (q (q (q (w 0x4dc29982c5018e 0x128c06587d90e36 0x184c2c085f68003 0x400b872a806b) (w 0x2e4065802f006a 0x4420d84a3015e 0x463268001800a 0x112422889a51325)) (q (w 0x60c0df843508b6 0xda4236864b0836 0x2f41d48600802f 0x71410481d50142) (w 0xb8430d824f002e 0x1f642a085330c8e 0x3cc325844d0f92 0x1d04005824305fe))) (q (q (w 0x106c06481a10b1a 0x4400280010bca 0x2c00b820c8017 0x11343e487d90a82) (w 0x6842c682430e82 0x3cc2f2841b0192 0x2e00880050002 0x14644c983ef0e19)) (q (w 0xbfc14a800b0c82 0x163412185e50342 0x1400880f30192 0x116a005c0010836) (w 0x4c0b981d5016e 0x834086820908da 0x90c0e181c106d2 0x1406487410b1a)))) (q (q (q (w 0x150432386370836 0x192c22687c90fb2 0x4326800b0002 0xf43ca40018092) (w 0xec026400b8002 0x2e005864c8023 0x166c38185530639 0xb440bb40138272)) (q (w 0x19cc3718a46802f 0x86410a82030b62 0x1154266801709a6 0x2c0028013084a) (w 0x1f444f240138002 0x26144d684e3003e 0x2c002801300de 0x2684000847301e6))) (q (q (w 0x4e002800108e6 0x5e00980270015 0x185200fc0e3005d 0x9e25180b90756) (w 0x4e0098769002d 0x230c02980810049 0x1d436b4017810a 0x1f400f80610022)) (q (w 0x140008017005e 0x4b2008c0130016 0x2c00280010532 0x2a00bc0110026) (w 0x960088013025a 0x14e43ec85410045 0x1b6413081248047 0x1f64245855905a6))))))) (q (q (q (q (q (q (w 0xbc0658025011a 0x2c0098011002e 0x602480050002 0x162c0b9818111e9) (w 0x9c017400b81de 0x96c37a401181c6 0x400880138dee 0x7c400f40178c9a)) (q (w 0x9e02281c4804b 0xd540e282070949 0x249c3ef84130346 0x16c43ec85331132) (w 0x14c430b403589a6 0xd41d486190a72 0x2b40e58a48806b 0x1be407680ef04ba))) (q (q (w 0x1b6201bc6e50db6 0x2e12d86e30016 0xd400580370d81 0x16c409b82c501ca) (w 0x31c28185590a66 0x10e43ec84d30172 0x7c22a84250946 0x5c0008005004a)) (q (w 0x960f880048017 0x268401684610065 0x12fc121861b038e 0x156410b870b1052) (w 0x22fc45a402d8fb2 0x1802019c4450bca 0xb6222802d020a 0x15e401689130c89)))) (q (q (q (w 0x67a016c6430872 0x190c204802d0066 0x43288017004a 0x193a00bc00b000a) (w 0x194400b802584b6 0x1da2005c0010016 0x5e002800b1476 0x92005c00b0042)) (q (w 0x40058651002e 0x13d410a88288017 0x4c3b48010802f 0x12dc30c40118002) (w 0x35c15240138172 0x183418f80650582 0x17f2016c7370db6 0x15ac212802d0026))) (q (q (w 0x1f6429982c511f2 0x140c25180c70182 0x22ec09540138872 0x20a4121863302b2) (w 0xb63ec855902ee 0xce10a82050239 0x3bc36c802d0751 0xcc0bb825102e6)) (q (w 0x1bc437186170bf6 0x31c05c80c1058a 0x10e4281813701ca 0x96c3ec85330946) (w 0xbc15684850026 0x106c21c850311f2 0x1b0408a86be8027 0x31c00986b70d76))))) (q (q (q (q (w 0x150429984a30182 0x8420d84850fb2 0x40028011090a 0x1934008c00b0836) (w 0x8624280248027 0x2c20d80050026 0x2e00880010ca2 0xd542528207004d)) (q (w 0xbc00488350826 0x32c06381370cde 0x14cc2d880af0182 0x1f6426984a30a06) (w 0x7a008c4550872 0x46008841b0012 0x2c04282290045 0xba009c061000a))) (q (q (w 0x4cc4e78013001e 0x44030800701ca 0x1c92007c0050016 0x7400685850566) (w 0x1b5c07a8192801b 0x4cc2fc800d0006 0x106c0048007005e 0x2c0088061001e)) (q (w 0xea402f4003800a 0x1ea420989030a92 0xbdc1aa837712ce 0xabc125883506da) (w 0x2e4065802f05b2 0x2c00184a3015e 0x5a003c0050002 0x199436d80b501a6)))) (q (q (q (w 0xbc1ae839306b6 0x273c009829705aa 0x16c407281330132 0x134c00d85790ab2) (w 0x2c00184390fb2 0x18c03080050002 0x8a003c00700d2 0xaa004c5fd01ba)) (q (w 0x364b288e30332 0xa5c1bb88831075 0x23a4196858f052a 0x128c030833f11a6) (w 0x106c006802f0196 0x17c41418018801f 0xa4004802302be 0x12142518061001e))) (q (q (w 0xbc06580010006 0x2c003841b001a 0x1e3268003800a 0x2600282db0015) (w 0x3600580b10009 0x124423682530061 0x1804201861b0e82 0x28ec3cf864f0b5a)) (q (w 0x19140068643067e 0x194400580070012 0x2600180050002 0x2420d8021000d) (w 0x400280030ca2 0x2fa000c0710092 0x2001c0010286 0x134c00182a70372)))))) (q (q (w 0x40b580490196 0x21c061400380e2 0x14c41e78651094e 0xd2a002c4c30b7e) (w 0xc3264007802a 0x193c3bb80048013 0x2400381cf0806 0x1cc00180010286)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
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
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h24 h32 h55 h57 h59 h61 h95 h96 h97 h108 h112 h114
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1343,(R u63 Z2396 63),Z3919⟩,⟨Z383,(R u34 (R u1 Z1666 1) 34),Z2794,Z4040⟩,⟨Z638,(R u34 Z1922 34),Z3335,Z638⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u108 (R u98 Z2157 98) 108),Z3738,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1413 32),(R u34 (R u18 Z2560 18) 34),Z3944⟩,⟨(R u65 Z446 65),Z1766,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4064⟩,⟨Z671,(R Z1984 u55 55),Z3493,Z671⟩,⟨(R Z1021 u88 88),(R u112 (R u108 Z2254 108) 112),Z3809,(R Z1021 u88 88)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1498 u125 125),(R (R Z2670 u20 20) u56 56),Z3969⟩,⟨Z524,(R u34 Z1800 34),(R Z3093 u59 59),Z4113⟩,⟨(R Z772 u111 111),(R u112 Z2046 112),Z3579,(R Z772 u111 111)⟩,⟨(R u24 (R u23 Z1132 23) 24),(R Z2297 u61 61),Z3860,(R u24 (R u23 Z1132 23) 24)⟩⟩,⟨⟨Z300,Z1545,Z2733,Z3995⟩,⟨(R u108 Z611 108),Z1875,(R Z3229 u128 128),(R Z4145 u56 56)⟩,⟨(R Z824 u96 96),Z2091,Z3639,(R Z824 u96 96)⟩,⟨(R Z1285 u121 121),(R u112 Z2358 112),(R Z3895 u8 8),(R Z1285 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1363 u31 31) u59 59),(R u63 Z2402 63),Z3926⟩,⟨(R Z405 u88 88),(R u34 Z1724 34),(R Z2805 u114 114),(R Z4046 u56 56)⟩,⟨Z648,(R u98 Z1937 98),Z3424,Z648⟩,⟨(R u23 Z936 23),Z2183,Z3765,(R u23 Z936 23)⟩⟩,⟨⟨(R u65 Z127 65),Z1440,Z2610,Z3951⟩,⟨Z455,Z1778,(R u57 Z2966 57),Z4091⟩,⟨Z720,(R Z2006 u111 111),Z3517,Z720⟩,⟨(R u23 Z1039 23),(R u108 Z2258 108),Z3823,(R u23 Z1039 23)⟩⟩,⟨⟨(R u65 Z221 65),(R u32 Z1504 32),Z2680,Z3975⟩,⟨Z530,(R u98 Z1828 98),(R u108 Z3117 108),Z4119⟩,⟨(R u32 Z783 32),Z2053,Z3594,(R u32 Z783 32)⟩,⟨Z1236,Z2307,Z3868,Z1236⟩⟩,⟨⟨(R u23 Z317 23),(R Z1552 u96 96),(R (R Z2750 u119 119) u125 125),Z4006⟩,⟨Z620,Z1886,(R u63 (R u32 Z3268 32) 63),(R Z4154 u56 56)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2111 u97 97) u121 121),Z3684,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1293 18),Z2363,(R Z3901 u8 8),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1391 u123 123),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3934⟩,⟨(R u1 Z420 1),(R u98 Z1736 98),(R (R (R Z2909 u88 88) u119 119) u128 128),Z4053⟩,⟨Z657,(R u98 Z1948 98),Z3460,Z657⟩,⟨Z963,(R (R Z2195 u44 44) u59 59),Z3789,Z963⟩⟩,⟨⟨Z172,Z1464,(R (R Z2620 u55 55) u59 59),(R Z3957 u56 56)⟩,⟨Z513,Z1790,Z2991,Z4101⟩,⟨Z725,Z2011,Z3540,Z725⟩,⟨Z1069,(R u108 Z2265 108),Z3837,Z1069⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1513 32),(R Z2697 u114 114),Z3980⟩,⟨Z541,(R u108 (R u98 Z1839 98) 108),(R Z3198 u61 61),Z4125⟩,⟨(R u112 Z807 112),(R u112 Z2057 112),Z3613,(R u112 Z807 112)⟩,⟨Z1247,(R (R Z2325 u111 111) u125 125),Z3876,Z1247⟩⟩,⟨⟨Z330,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2779 u22 22) u56 56),(R Z4010 u56 56)⟩,⟨Z626,Z1898,Z3319,Z4160⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2122 34),Z3716,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1306 18),(R u112 Z2368 112),(R Z3908 u8 8),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1401 32),(R (R (R Z2538 u97 97) u114 114) u121 121),Z3939⟩,⟨(R u1 Z426 1),Z1751,(R u57 Z2921 57),Z4059⟩,⟨Z664,Z1969,Z3467,Z664⟩,⟨(R u82 Z1000 82),(R (R Z2222 u111 111) u123 123),Z3800,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1473 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3962⟩,⟨Z518,(R Z1794 u97 97),(R (R Z3013 u114 114) u121 121),Z4108⟩,⟨(R Z749 u31 31),(R u112 Z2042 112),Z3572,(R Z749 u31 31)⟩,⟨(R u82 Z1119 82),(R u108 Z2269 108),Z3847,(R u82 Z1119 82)⟩⟩,⟨⟨Z287,Z1533,(R (R Z2722 u55 55) u61 61),Z3986⟩,⟨(R Z588 u44 44),Z1854,(R (R Z3224 u125 125) u128 128),Z4131⟩,⟨Z814,(R u57 Z2074 57),Z3619,Z814⟩,⟨Z1256,Z2339,Z3883,Z1256⟩⟩,⟨⟨Z344,(R u32 (R u24 Z1623 24) 32),Z2787,Z4034⟩,⟨Z632,Z1905,Z3327,Z4167⟩,⟨(R u82 Z903 82),(R u98 Z2148 98),Z3722,(R u82 Z903 82)⟩,⟨(R u82 Z1325 82),Z2374,(R (R Z3914 u8 8) u56 56),(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1344,(R u63 Z2398 63),Z3920⟩,⟨(R Z402 u88 88),(R u34 (R u1 Z1668 1) 34),Z2795,Z4042⟩,⟨Z643,(R u34 Z1924 34),Z3337,Z643⟩,⟨Z917,(R u108 (R u98 Z2158 98) 108),Z3739,Z917⟩⟩,⟨⟨(R u65 Z118 65),(R Z1418 u20 20),(R u34 (R u18 Z2561 18) 34),Z3945⟩,⟨(R u65 Z447 65),Z1768,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4079⟩,⟨Z695,Z1985,Z3495,Z695⟩,⟨Z1023,(R u112 (R u108 Z2255 108) 112),Z3810,Z1023⟩⟩,⟨⟨(R u1 Z207 1),Z1500,(R (R Z2673 u20 20) u56 56),Z3970⟩,⟨Z525,(R u34 Z1802 34),(R (R Z3094 u44 44) u59 59),Z4114⟩,⟨Z777,Z2047,Z3582,Z777⟩,⟨(R u24 (R u23 Z1135 23) 24),(R Z2299 u61 61),Z3861,(R u24 (R u23 Z1135 23) 24)⟩⟩,⟨⟨(R u23 Z314 23),Z1546,Z2736,Z3996⟩,⟨Z612,Z1880,(R u63 Z3235 63),Z4149⟩,⟨(R u18 (R u1 Z833 1) 18),Z2094,Z3641,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1286 u121 121),(R u112 Z2359 112),(R Z3896 u8 8),(R Z1286 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1364 u31 31) u59 59),(R u112 (R u108 Z2472 108) 112),Z3928⟩,⟨Z406,(R u34 Z1726 34),Z2897,Z4048⟩,⟨Z651,(R u98 Z1942 98),Z3439,Z651⟩,⟨(R Z941 u20 20),Z2185,Z3773,(R Z941 u20 20)⟩⟩,⟨⟨(R u65 Z128 65),Z1447,(R (R Z2615 u55 55) u59 59),Z3953⟩,⟨Z486,Z1779,(R u57 Z2968 57),Z4093⟩,⟨Z721,(R (R Z2008 u111 111) u119 119),Z3524,Z721⟩,⟨Z1043,(R u108 Z2259 108),Z3830,Z1043⟩⟩,⟨⟨(R u65 Z227 65),Z1506,Z2681,Z3976⟩,⟨Z531,(R u98 Z1829 98),(R (R Z3119 u123 123) u128 128),(R Z4120 u56 56)⟩,⟨(R u32 Z789 32),(R u112 Z2054 112),Z3595,(R u32 Z789 32)⟩,⟨(R u57 Z1239 57),Z2320,Z3873,(R u57 Z1239 57)⟩⟩,⟨⟨Z318,(R u127 (R u95 Z1592 95) 127),(R (R Z2752 u119 119) u125 125),Z4007⟩,⟨Z621,Z1887,(R u63 (R u32 Z3271 32) 63),Z4156⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2114 u97 97) u121 121),Z3686,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1297 18),Z2364,(R Z3902 u8 8),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1394,Z2488,Z3935⟩,⟨(R u1 Z421 1),(R u98 Z1739 98),(R (R (R Z2910 u88 88) u119 119) u128 128),Z4054⟩,⟨Z659,(R u98 Z1949 98),Z3462,Z659⟩,⟨(R Z964 u87 87),(R Z2196 u59 59),Z3793,(R Z964 u87 87)⟩⟩,⟨⟨Z173,(R (R Z1469 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3959⟩,⟨Z515,Z1791,Z3003,Z4103⟩,⟨Z735,(R u112 Z2039 112),Z3543,Z735⟩,⟨(R Z1070 u87 87),(R u112 (R u108 Z2266 108) 112),Z3839,(R Z1070 u87 87)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1516 32),(R Z2699 u114 114),Z3983⟩,⟨Z542,(R u108 (R u98 Z1840 98) 108),(R Z3199 u61 61),Z4127⟩,⟨Z808,Z2060,Z3614,Z808⟩,⟨(R u57 Z1248 57),(R (R Z2326 u111 111) u125 125),Z3880,(R u57 Z1248 57)⟩⟩,⟨⟨Z333,(R u32 (R u24 Z1617 24) 32),Z2781,Z4013⟩,⟨Z628,(R Z1900 u97 97),Z3321,Z4161⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u34 Z2125 34),Z3718,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩,⟨(R u82 Z1316 82),(R u112 Z2369 112),(R Z3910 u8 8),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1404,(R (R (R Z2539 u97 97) u114 114) u121 121),Z3940⟩,⟨(R u65 Z437 65),Z1752,(R u57 Z2922 57),Z4060⟩,⟨Z665,Z1971,Z3488,Z665⟩,⟨(R u82 Z1010 82),(R u112 (R u108 Z2250 108) 112),Z3803,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u95 Z1475 95),(R (R Z2646 u119 119) u123 123),Z3964⟩,⟨Z519,(R Z1795 u97 97),(R (R Z3015 u114 114) u121 121),Z4109⟩,⟨Z752,Z2043,Z3574,Z752⟩,⟨(R u82 Z1120 82),(R u108 Z2273 108),Z3849,(R u82 Z1120 82)⟩⟩,⟨⟨Z288,Z1534,(R (R Z2724 u55 55) u61 61),Z3989⟩,⟨(R Z590 u44 44),Z1866,(R (R Z3225 u125 125) u128 128),Z4132⟩,⟨(R u112 Z816 112),(R u57 Z2076 57),Z3620,(R u112 Z816 112)⟩,⟨Z1264,Z2349,Z3884,Z1264⟩⟩,⟨⟨(R Z347 u87 87),(R u32 (R u24 Z1624 24) 32),Z2788,Z4036⟩,⟨Z633,(R u34 Z1910 34),Z3328,Z633⟩,⟨(R u82 Z906 82),(R u98 Z2151 98),Z3724,(R u82 Z906 82)⟩,⟨(R u82 Z1329 82),Z2375,(R Z3916 u8 8),(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1349,(R u63 Z2399 63),Z3923⟩,⟨(R Z403 u88 88),(R u34 (R u1 Z1669 1) 34),(R Z2802 u114 114),Z4044⟩,⟨Z645,(R u98 Z1932 98),Z3339,Z645⟩,⟨(R u23 Z934 23),(R u98 Z2160 98),Z3756,(R u23 Z934 23)⟩⟩,⟨⟨(R u65 Z125 65),Z1424,Z2594,Z3949⟩,⟨(R u65 Z450 65),Z1770,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4081⟩,⟨Z700,Z1997,Z3496,Z700⟩,⟨(R u23 Z1037 23),(R u112 (R u108 Z2256 108) 112),Z3813,(R u23 Z1037 23)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1501 32),Z2678,Z3971⟩,⟨Z528,(R u98 Z1826 98),(R (R Z3096 u44 44) u59 59),Z4116⟩,⟨Z778,(R u112 Z2051 112),Z3589,Z778⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2300 u61 61),Z3864,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨Z315,(R Z1547 u96 96),(R (R Z2747 u119 119) u125 125),Z3997⟩,⟨Z618,Z1881,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4151⟩,⟨(R u18 (R u1 Z836 1) 18),Z2097,Z3644,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1288,Z2361,(R Z3897 u8 8),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1366 u31 31) u59 59),(R u112 (R u108 Z2474 108) 112),Z3929⟩,⟨(R u1 Z411 1),(R u34 (R Z1729 u2 2) 34),(R (R Z2906 u119 119) u128 128),Z4049⟩,⟨Z653,(R u98 Z1943 98),Z3445,Z653⟩,⟨Z951,(R (R Z2191 u44 44) u59 59),Z3784,Z951⟩⟩,⟨⟨(R u65 Z130 65),Z1452,(R (R Z2616 u55 55) u59 59),Z3955⟩,⟨(R Z509 u66 66),Z1780,(R u57 Z2969 57),(R Z4095 u56 56)⟩,⟨Z723,(R (R Z2009 u111 111) u119 119),Z3538,Z723⟩,⟨(R Z1048 u22 22),(R u112 (R u108 Z2261 108) 112),Z3833,(R Z1048 u22 22)⟩⟩,⟨⟨(R u65 Z231 65),Z1510,Z2690,(R Z3977 u56 56)⟩,⟨Z532,(R u108 (R u98 Z1836 98) 108),Z3177,Z4122⟩,⟨Z804,(R u112 Z2055 112),Z3596,Z804⟩,⟨(R u57 Z1242 57),(R (R Z2323 u111 111) u125 125),Z3874,(R u57 Z1242 57)⟩⟩,⟨⟨(R u23 Z319 23),(R u127 (R u95 Z1595 95) 127),Z2753,Z4008⟩,⟨Z622,Z1892,Z3317,Z4157⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2115 u97 97) u121 121),Z3703,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1299 18),Z2365,(R Z3906 u8 8),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1395 32),(R u57 Z2499 57),(R Z3936 u56 56)⟩,⟨(R u1 Z423 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2911 u88 88) u128 128),Z4055⟩,⟨Z660,(R u98 Z1950 98),Z3463,Z660⟩,⟨(R Z965 u87 87),(R u108 Z2198 108),Z3794,(R Z965 u87 87)⟩⟩,⟨⟨Z184,(R (R Z1470 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3960⟩,⟨Z516,Z1792,Z3004,Z4104⟩,⟨(R Z747 u31 31),Z2040,Z3553,(R Z747 u31 31)⟩,⟨(R u82 Z1107 82),(R u112 (R u108 Z2267 108) 112),Z3840,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1525 u22 22),Z2700,Z3984⟩,⟨Z554,(R u98 Z1841 98),(R Z3200 u61 61),Z4128⟩,⟨(R u112 Z810 112),Z2064,Z3615,(R u112 Z810 112)⟩,⟨(R u57 Z1251 57),(R (R Z2328 u111 111) u125 125),Z3881,(R u57 Z1251 57)⟩⟩,⟨⟨Z335,(R u32 (R u24 Z1620 24) 32),Z2782,Z4014⟩,⟨Z630,(R Z1901 u97 97),Z3323,(R Z4163 u56 56)⟩,⟨(R u82 Z901 82),(R u34 Z2134 34),Z3719,(R u82 Z901 82)⟩,⟨(R u82 Z1319 82),(R u112 Z2370 112),(R Z3912 u8 8),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1406 32),(R u34 (R u18 Z2551 18) 34),Z3941⟩,⟨(R u65 Z440 65),Z1763,(R u57 Z2932 57),(R Z4061 u56 56)⟩,⟨Z667,(R Z1979 u55 55),Z3489,Z667⟩,⟨(R u82 Z1011 82),(R u108 Z2252 108),Z3805,(R u82 Z1011 82)⟩⟩,⟨⟨Z194,(R u95 Z1476 95),Z2647,Z3965⟩,⟨Z520,(R Z1796 u97 97),Z3071,(R Z4110 u56 56)⟩,⟨(R u95 Z753 95),Z2044,Z3575,(R u95 Z753 95)⟩,⟨(R u82 Z1121 82),Z2276,Z3854,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1535,(R (R Z2726 u55 55) u61 61),Z3993⟩,⟨(R u108 Z606 108),Z1867,(R (R Z3226 u125 125) u128 128),Z4141⟩,⟨(R u112 Z818 112),(R u57 Z2080 57),Z3632,(R u112 Z818 112)⟩,⟨Z1273,(R u112 Z2356 112),Z3885,Z1273⟩⟩,⟨⟨(R Z350 u87 87),(R u32 (R Z1629 u31 31) 32),Z2789,Z4038⟩,⟨Z634,(R u34 Z1911 34),Z3331,Z634⟩,⟨(R u82 Z907 82),(R u98 Z2152 98),Z3735,(R u82 Z907 82)⟩,⟨(R u82 Z1332 82),Z2380,(R Z3917 u8 8),(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1355,(R u63 Z2401 63),Z3924⟩,⟨(R Z404 u88 88),(R u34 Z1714 34),(R Z2804 u114 114),Z4045⟩,⟨Z646,(R u98 Z1936 98),Z3341,Z646⟩,⟨(R u23 Z935 23),Z2170,Z3763,(R u23 Z935 23)⟩⟩,⟨⟨(R u65 Z126 65),Z1430,Z2598,Z3950⟩,⟨(R u65 Z452 65),Z1777,Z2965,Z4083⟩,⟨Z719,(R (R Z2005 u111 111) u119 119),Z3498,Z719⟩,⟨(R u23 Z1038 23),(R u108 Z2257 108),Z3817,(R u23 Z1038 23)⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1503 32),Z2679,Z3973⟩,⟨Z529,(R u108 (R u98 Z1827 98) 108),(R u108 Z3111 108),Z4118⟩,⟨(R u32 Z780 32),(R u112 Z2052 112),Z3591,(R u32 Z780 32)⟩,⟨Z1235,(R Z2302 u61 61),Z3866,Z1235⟩⟩,⟨⟨(R u23 Z316 23),(R Z1548 u96 96),(R (R Z2748 u119 119) u125 125),Z4005⟩,⟨Z619,Z1882,(R u63 Z3265 63),Z4153⟩,⟨(R u18 (R u1 Z838 1) 18),Z2103,Z3670,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1290 18),Z2362,(R Z3898 u8 8),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1367 u31 31) u59 59),(R u112 (R u108 Z2479 108) 112),Z3930⟩,⟨(R u1 Z417 1),(R u98 Z1735 98),(R (R (R Z2907 u88 88) u119 119) u128 128),Z4051⟩,⟨Z654,(R u98 Z1944 98),Z3452,Z654⟩,⟨Z952,(R (R Z2193 u44 44) u59 59),Z3787,Z952⟩⟩,⟨⟨Z139,Z1453,(R (R Z2619 u55 55) u59 59),Z3956⟩,⟨Z512,Z1789,(R u57 Z2972 57),Z4099⟩,⟨Z724,(R (R Z2010 u111 111) u119 119),Z3539,Z724⟩,⟨Z1058,(R u112 (R u108 Z2262 108) 112),Z3835,Z1058⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1512 32),Z2691,Z3979⟩,⟨Z536,(R u98 Z1837 98),Z3195,Z4123⟩,⟨Z805,Z2056,Z3602,Z805⟩,⟨(R u57 Z1245 57),(R Z2324 u111 111),Z3875,(R u57 Z1245 57)⟩⟩,⟨⟨(R u23 Z320 23),(R u127 (R u95 Z1598 95) 127),(R (R Z2776 u22 22) u56 56),(R Z4009 u56 56)⟩,⟨Z624,Z1893,Z3318,(R Z4158 u56 56)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2117,Z3704,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1303 18),(R u112 Z2367 112),(R Z3907 u8 8),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1400 32),Z2511,Z3938⟩,⟨(R u1 Z424 1),Z1746,(R u57 Z2920 57),Z4057⟩,⟨Z663,Z1958,Z3465,Z663⟩,⟨(R u82 Z998 82),(R u108 Z2205 108),Z3799,(R u82 Z998 82)⟩⟩,⟨⟨Z185,(R (R Z1471 u31 31) u61 61),(R Z2643 u119 119),Z3961⟩,⟨Z517,(R Z1793 u97 97),Z3010,Z4106⟩,⟨(R Z748 u31 31),Z2041,Z3559,(R Z748 u31 31)⟩,⟨(R u82 Z1109 82),(R u112 (R u108 Z2268 108) 112),Z3841,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1532,(R (R Z2721 u55 55) u61 61),Z3985⟩,⟨Z558,Z1852,(R Z3201 u61 61),(R Z4129 u56 56)⟩,⟨(R u112 Z812 112),(R u57 Z2067 57),Z3616,(R u112 Z812 112)⟩,⟨(R u57 Z1254 57),Z2329,Z3882,(R u57 Z1254 57)⟩⟩,⟨⟨Z341,(R u32 (R u24 Z1621 24) 32),Z2783,Z4015⟩,⟨Z631,(R Z1903 u97 97),Z3325,(R Z4164 u56 56)⟩,⟨(R u82 Z902 82),(R u108 (R u98 Z2145 98) 108),Z3721,(R u82 Z902 82)⟩,⟨(R u82 Z1323 82),(R u112 Z2371 112),(R Z3913 u8 8),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1407 32),(R u34 (R u18 Z2557 18) 34),Z3942⟩,⟨(R u65 Z441 65),Z1765,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4063⟩,⟨Z668,(R Z1982 u55 55),Z3491,Z668⟩,⟨(R u82 Z1012 82),(R u108 Z2253 108),Z3806,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u95 Z1487 95),Z2655,Z3967⟩,⟨Z522,Z1799,(R (R Z3092 u44 44) u59 59),Z4112⟩,⟨(R u95 Z758 95),(R u112 Z2045 112),Z3578,(R u95 Z758 95)⟩,⟨(R u24 (R u23 Z1130 23) 24),Z2281,Z3858,(R u24 (R u23 Z1130 23) 24)⟩⟩,⟨⟨(R Z298 u66 66),Z1536,Z2732,Z3994⟩,⟨(R u108 Z609 108),Z1868,(R (R Z3227 u125 125) u128 128),Z4143⟩,⟨(R u112 Z821 112),Z2086,Z3635,(R u112 Z821 112)⟩,⟨(R Z1283 u121 121),(R u112 Z2357 112),Z3886,(R Z1283 u121 121)⟩⟩,⟨⟨(R Z351 u87 87),(R u34 (R u1 Z1663 1) 34),Z2793,Z4039⟩,⟨Z637,(R u34 Z1916 34),Z3333,Z637⟩,⟨(R u82 Z910 82),(R u108 (R u98 Z2154 98) 108),Z3737,(R u82 Z910 82)⟩,⟨Z1341,(R u63 Z2394 63),Z3918,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
