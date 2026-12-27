import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2574537 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62126769446929) (lf 193520556802136) (lf 12214681654)) (node (lf 6420178585566483398790) (lf 136901614280857) (lf 1693419987324829752) (lf 136355548954736)) (node (lf 10404224881745549475850) (lf 8486466154191170060422) (lf 3359031) (lf 10404224881745549475850)) (node (lf 56628540203047) (lf 6241820755) (lf 9664544784) (lf 56628540203047))) (node (node (lf 2617434119) (lf 133602945179827) (lf 57731273252903) (lf 126456722931776)) (node (lf 10403111059) (lf 35738221912093) (lf 8389369917) (lf 10403111059)) (node (lf 8117414155484147122316) (lf 13893214411) (lf 3293509) (lf 8117414155484147122316)) (node (lf 2751782921) (lf 119311441748119) (lf 10201563160) (lf 2751782921))) (node (node (lf 13624254603) (lf 16443154611) (lf 9150666052578913616040) (lf 117661569302606)) (node (lf 47832447049751) (lf 12953526449) (lf 3482023) (lf 47832447049751)) (node (lf 15101075615) (lf 1504246261309030414) (lf 3375457) (lf 15101075615)) (node (lf 102816082665643) (lf 119311441764505) (lf 126454441230366) (lf 102816082665643))) (node (node (lf 25840603750407) (lf 100617260679318) (lf 134706483716275) (lf 136354475212896)) (node (lf 6715326495144419672198) (lf 1026937276964864194) (lf 3522847) (lf 6715326495144419672198)) (node (lf 1400995) (lf 132505178595529) (lf 3309941) (lf 1400995)) (node (lf 1360113478899384334) (lf 120960373571738) (lf 16644333688) (lf 1360113478899384334)))) (node (node (node (lf 1597575) (lf 106114751783081) (lf 1843409) (lf 13087752250)) (node (lf 14027202705) (lf 1531963) (lf 16712016089) (lf 16644014200)) (node (lf 10537361547) (lf 5436416009) (lf 3522871) (lf 10537361547)) (node (lf 127005338443943) (lf 14564368595) (lf 86871619387416) (lf 127005338443943))) (node (node (lf 11208351879) (lf 133602945163411) (lf 127008828350631) (lf 12885917760)) (node (lf 14161240211) (lf 106115557187765) (lf 1974497) (lf 14161240211)) (node (lf 157232243326990) (lf 6241787981) (lf 3359055) (lf 157232243326990)) (node (lf 11879653543) (lf 118761685827734) (lf 131951865233436) (lf 11879653543))) (node (node (lf 11476885643) (lf 1499191) (lf 130307430383788) (lf 13825294414)) (node (lf 100615985504407) (lf 680003) (lf 3326217) (lf 100615985504407)) (node (lf 12953297041) (lf 114363102478478) (lf 3514795) (lf 12953297041)) (node (lf 837764100167843978) (lf 119311441666201) (lf 12215148598) (lf 837764100167843978))) (node (node (lf 113809185431691) (lf 35737953558553) (lf 134156727894194) (lf 16107044965)) (node (lf 7896026205551489900678) (lf 98531217821732469624815622) (lf 3326245) (lf 7896026205551489900678)) (node (lf 1384611) (lf 132505178546321) (lf 3449251) (lf 1384611)) (node (lf 96218744414351) (lf 14094516378) (lf 105564793733166) (lf 96218744414351)))) (node (node (node (lf 1335443) (lf 132503030849681) (lf 860261) (lf 12483117114)) (node (lf 3422724115) (lf 102816351084699) (lf 1024107) (lf 3422724115)) (node (lf 102815008776331) (lf 14027399367) (lf 3440961) (lf 102815008776331)) (node (lf 127005875364007) (lf 16443449557) (lf 13087473688) (lf 127005875364007))) (node (node (lf 13356032135) (lf 1482805) (lf 127008761233574) (lf 1876163)) (node (lf 117108525703317) (lf 103916399599773) (lf 3162371) (lf 117108525703317)) (node (lf 10671595673) (lf 14832738507) (lf 3539279) (lf 10671595673)) (node (lf 11879653513) (lf 53332287348809) (lf 100066161770526) (lf 11879653513))) (node (node (lf 918828891648401546) (lf 1396146124410372118) (lf 1657386792527724592) (lf 123159664394326)) (node (lf 118209782161559) (lf 1859779) (lf 3490073) (lf 118209782161559)) (node (lf 15101075601) (lf 62128917192783) (lf 3309929) (lf 15101075601)) (node (lf 12684992683) (lf 8265118743802991411352) (lf 1597603) (lf 12684992683))) (node (node (lf 113811198713999) (lf 106115288719541) (lf 112434676543674628493180980) (lf 1876092)) (node (lf 10330573028832560988168) (lf 127008023060679) (lf 3162411) (lf 10330573028832560988168)) (node (lf 1482921) (lf 12470512450370236071954) (lf 86871082516496) (lf 1482921)) (node (lf 96768768655502) (lf 68725987057693) (lf 11677958190) (lf 96768768655502)))) (node (node (node (lf 1006706695) (lf 1466419) (lf 1908965) (lf 13087801408)) (node (lf 5570256915) (lf 846779546229620890) (lf 8389566557) (lf 5570256915)) (node (lf 12550627467) (lf 14564335817) (lf 3547567) (lf 12550627467)) (node (lf 8486285992611741450374) (lf 1540279456911474758) (lf 126454038577176) (lf 8486285992611741450374))) (node (node (lf 1812062219) (lf 7852204085) (lf 108807751456828358694338600) (lf 16107724912)) (node (lf 17044108140563) (lf 175926222979120) (lf 3293443) (lf 17044108140563)) (node (lf 10671562897) (lf 14832738445) (lf 3424599) (lf 10671562897)) (node (lf 1400875) (lf 66526426882073) (lf 113260301500446) (lf 1400875))) (node (node (lf 17043571204103) (lf 100617327796375) (lf 16174948529) (lf 126458870415456)) (node (lf 100615985488007) (lf 1745091) (lf 3359007) (lf 100615985488007)) (node (lf 319523) (lf 123709085573325) (lf 3482023) (lf 319523)) (node (lf 1433647) (lf 14832787659) (lf 868387) (lf 1433647))) (node (node (lf 96217938911367) (lf 106115288719513) (lf 2039929) (lf 16107044970)) (node (lf 17044376608787) (lf 127007486173319) (lf 3506479) (lf 17044376608787)) (node (lf 1876149) (lf 14430134419) (lf 105562780467216) (lf 1876149)) (node (lf 35737416622097) (lf 14832803997) (lf 117659958689846) (lf 35737416622097))))) (node (node (node (node (lf 1138823) (lf 106114751783085) (lf 193520556802128) (lf 131953610063926)) (node (lf 7600770206283894702214) (lf 136901614182553) (lf 16712114409) (lf 16107143280)) (node (lf 102814874558611) (lf 7047028807) (lf 3424567) (lf 102814874558611)) (node (lf 88859811084653856798556166) (lf 6241853525) (lf 131951059927056) (lf 88859811084653856798556166))) (node (node (lf 9597689991) (lf 133603213615283) (lf 1612345848116297766) (lf 12885770304)) (node (lf 12013723795) (lf 68723839311917) (lf 2040049) (lf 12013723795)) (node (lf 17044242358287) (lf 13758980235) (lf 3342661) (lf 17044242358287)) (node (lf 3825606697) (lf 118211661586583) (lf 105563585773596) (lf 3825606697))) (node (node (lf 10403045515) (lf 12685090997) (lf 7315742763) (lf 123159127523406)) (node (lf 87421443301523) (lf 1581241) (lf 3514795) (lf 87421443301523)) (node (lf 10537345169) (lf 1504245711217672206) (lf 3440993) (lf 10537345169)) (node (lf 102815948431499) (lf 123709622509769) (lf 10604068894) (lf 102815948431499))) (node (node (lf 43433863667727) (lf 1515577) (lf 134706483585203) (lf 15033401440)) (node (lf 7895918115861830975622) (lf 1630279) (lf 3178789) (lf 7895918115861830975622)) (node (lf 1466531) (lf 114912858284177) (lf 3252619) (lf 1466531)) (node (lf 1360112928808026126) (lf 14765670554) (lf 1015843) (lf 1360112928808026126)))) (node (node (node (lf 1204363) (lf 97318524493969) (lf 1859683) (lf 113262180548666)) (node (lf 7674638247921714299016) (lf 103916399648939) (lf 16712016057) (lf 7674638247921714299016)) (node (lf 12550643867) (lf 7047159881) (lf 3277117) (lf 12550643867)) (node (lf 100616656707719) (lf 14832804051) (lf 10939990040) (lf 100616656707719))) (node (node (lf 13355835527) (lf 133603213598867) (lf 127558852821190) (lf 13826023502)) (node (lf 14161436819) (lf 106115557187757) (lf 1974465) (lf 14161436819)) (node (lf 10671579287) (lf 7315529805) (lf 3440975) (lf 10671579287)) (node (lf 12416524455) (lf 118211594469526) (lf 136349911810076) (lf 12416524455))) (node (node (lf 13624369291) (lf 1396146674501828646) (lf 1974385) (lf 131955220676686)) (node (lf 118208171548823) (lf 1630403) (lf 3244303) (lf 118208171548823)) (node (lf 12953264273) (lf 114363102445710) (lf 3539297) (lf 12953264273)) (node (lf 4094009387) (lf 136903762043033) (lf 12483584058) (lf 4094009387))) (node (node (lf 96216999387271) (lf 66524816023607) (lf 134156727763122) (lf 16242221170)) (node (lf 7896026205551422750854) (lf 118211393167559) (lf 3211559) (lf 7896026205551422750854)) (node (lf 1417379) (lf 132506252353681) (lf 3187075) (lf 1417379)) (node (lf 792729753094504590) (lf 1810525) (lf 123156980039726) (lf 792729753094504590)))) (node (node (node (lf 1597587) (lf 106114751733905) (lf 893029) (lf 131953878499386)) (node (lf 1812127763) (lf 103366643826858) (lf 1024059) (lf 1812127763)) (node (lf 10671579275) (lf 14564270279) (lf 3473729) (lf 10671579275)) (node (lf 127005338427527) (lf 16443482325) (lf 113259898847256) (lf 127005338427527))) (node (node (lf 7305658333200028598407) (lf 3825639475) (lf 1908841) (lf 15436636262)) (node (lf 954862087250813074) (lf 864795044384964764) (lf 3227907) (lf 954862087250813074)) (node (lf 10671595665) (lf 13758980237) (lf 3277139) (lf 10671595665)) (node (lf 15637815465) (lf 66526963769431) (lf 102265185058846) (lf 15637815465))) (node (node (lf 918828892453707914) (lf 101717107957927) (lf 1657386792259289136) (lf 14362165334)) (node (lf 100615985488019) (lf 696393) (lf 3522841) (lf 100615985488019)) (node (lf 1008911880251736216) (lf 53331750412305) (lf 3342697) (lf 1008911880251736216)) (node (lf 11611234445) (lf 9150593986187843240088) (lf 13825761358) (lf 11611234445))) (node (node (lf 96217938911371) (lf 101717107974297) (lf 136905641320661) (lf 15435907174)) (node (lf 14563877015) (lf 127007083520135) (lf 3359023) (lf 14563877015)) (node (lf 1876137) (lf 133605092925651) (lf 95667175669776) (lf 1876137)) (node (lf 96218677297294) (lf 15101305045) (lf 105565330604086) (lf 96218677297294)))) (node (node (node (lf 2617319431) (lf 92487031319405306755432466) (lf 1941733) (lf 113262583201856)) (node (lf 5570453523) (lf 102816283967642) (lf 8389566525) (lf 5570453523)) (node (lf 1286173) (lf 15638077641) (lf 3178821) (lf 1286173)) (node (lf 8486322021408760414342) (lf 1540279456911474710) (lf 10201415704) (lf 8486322021408760414342))) (node (node (lf 2885804043) (lf 12416622771) (lf 136905372803303) (lf 16644595832)) (node (lf 30238650343447) (lf 12953559225) (lf 3326211) (lf 30238650343447)) (node (lf 12953313433) (lf 1695823) (lf 3490135) (lf 12953313433)) (node (lf 58827026571307) (lf 66526963769369) (lf 117658348077086) (lf 58827026571307))) (node (node (lf 25840603766799) (lf 101167352135846) (lf 1085497268139327664) (lf 15033253984)) (node (lf 118208171532423) (lf 1679561) (lf 3440927) (lf 118208171532423)) (node (lf 352291) (lf 132505178595533) (lf 3506545) (lf 352291)) (node (lf 26941189316623) (lf 14832787611) (lf 1335402) (lf 26941189316623))) (node (node (lf 113810124955783) (lf 136902151184567) (lf 1693419988130267224) (lf 16241279082)) (node (lf 17044376608779) (lf 127008023044231) (lf 3522863) (lf 17044376608779)) (node (lf 1026919682631073954) (lf 133605092909203) (lf 113259361976336) (lf 1026919682631073954)) (node (lf 62126769446959) (lf 14832738461) (lf 123157516910646) (lf 62126769446959))))) (node (node (node (node (lf 1204359) (lf 97318524526737) (lf 193520556769360) (lf 136351656640566)) (node (lf 1187857) (lf 9150449853405433594024) (lf 16712114393) (lf 136355683172466)) (node (lf 10537361555) (lf 4899528713) (lf 3473719) (lf 10537361555)) (node (lf 100617059377319) (lf 7852466261) (lf 136349106503696) (lf 100617059377319))) (node (node (lf 10134560903) (lf 102816619585683) (lf 128108608643271) (lf 131954281152576)) (node (lf 14161207443) (lf 68723839311901) (lf 2040033) (lf 14161207443)) (node (lf 157232243359766) (lf 13893197963) (lf 3162439) (lf 157232243359766)) (node (lf 7046832169) (lf 118761685926086) (lf 113260167282716) (lf 7046832169))) (node (node (lf 11476787339) (lf 16443187381) (lf 68727060930667) (lf 15369617486)) (node (lf 100615582834835) (lf 1581233) (lf 3547567) (lf 100615582834835)) (node (lf 12953297049) (lf 114363102478534) (lf 3473761) (lf 12953297049)) (node (lf 102816082649227) (lf 123709622509721) (lf 136350046027806) (lf 102816082649227))) (node (node (lf 81605370723237347941498886) (lf 35737953558581) (lf 133605898215603) (lf 868453)) (node (lf 7896026205551489900690) (lf 56630687948871) (lf 3195173) (lf 7896026205551489900690)) (node (lf 1859747) (lf 132505178595473) (lf 3375481) (lf 1859747)) (node (lf 97318524510351) (lf 14765605018) (lf 1335420) (lf 97318524510351)))) (node (node (node (lf 1335435) (lf 132503030849705) (lf 1035953273856082082) (lf 117660227125306)) (node (lf 1204243) (lf 103916399648923) (lf 1121530463204868280) (lf 1204243)) (node (lf 102815008776339) (lf 5973286921) (lf 3350935) (lf 102815008776339)) (node (lf 127005875314855) (lf 16443416787) (lf 100065759117336) (lf 127005875314855))) (node (node (lf 11208417415) (lf 6863008549520194945170) (lf 127558852821158) (lf 14362001475)) (node (lf 29139004497941) (lf 106115557187741) (lf 1843393) (lf 29139004497941)) (node (lf 87421577519247) (lf 7315628109) (lf 3457359) (lf 87421577519247)) (node (lf 15637749927) (lf 1777753) (lf 10469998620) (lf 15637749927))) (node (node (lf 13624500363) (lf 1396146674501828630) (lf 1657386792527921232) (lf 136353267253326)) (node (lf 100615582834823) (lf 1663171) (lf 3457297) (lf 100615582834823)) (node (lf 15100747921) (lf 113813011087502) (lf 3424615) (lf 15100747921)) (node (lf 4094042157) (lf 136903762026649) (lf 12885426211) (lf 4094042157))) (node (node (lf 113809185431687) (lf 66524279136281) (lf 133605831098546) (lf 16644874360)) (node (lf 1253401) (lf 127007486189767) (lf 3309863) (lf 1253401)) (node (lf 1482915) (lf 8855446076609772716176) (lf 3219847) (lf 1482915)) (node (lf 96768768688294) (lf 53332555767837) (lf 11677810734) (lf 96768768688294)))) (node (node (node (lf 873787397950750854) (lf 8855301943827497320616) (lf 958565) (lf 136351925076026)) (node (lf 5570224147) (lf 103366643826842) (lf 942187) (lf 5570224147)) (node (lf 12550660251) (lf 15638012103) (lf 3506497) (lf 12550660251)) (node (lf 127005875298439) (lf 9003002018649834406036) (lf 117657945423896) (lf 127005875298439))) (node (node (lf 9740205152083657170950) (lf 7852171315) (lf 66528037642343) (lf 868419)) (node (lf 954862087519248530) (lf 175926223011896) (lf 3260675) (lf 954862087519248530)) (node (lf 12953313437) (lf 14832771277) (lf 3342675) (lf 12953313437)) (node (lf 15637881001) (lf 53332287348761) (lf 105563719991326) (lf 15637881001))) (node (node (lf 1171471) (lf 101717107957911) (lf 16175145169) (lf 136353804124246)) (node (lf 118208171532435) (lf 11953940565911115726914) (lf 3244315) (lf 118208171532435)) (node (lf 1008911880251736208) (lf 62127843434513) (lf 3285391) (lf 1008911880251736208)) (node (lf 12685025453) (lf 9150593986187843141784) (lf 14362632278) (lf 12685025453))) (node (node (lf 113810124955787) (lf 136901614297269) (lf 136905641320629) (lf 136354877866086)) (node (lf 7969822186296669536392) (lf 127008023109831) (lf 3440943) (lf 7969822186296669536392)) (node (lf 1482925) (lf 16309199059) (lf 100065222246416) (lf 1482925)) (node (lf 1450033) (lf 15101305037) (lf 13087719478) (lf 1450033)))) (node (node (node (lf 2617368583) (lf 102816619602099) (lf 2007269) (lf 123158187999296)) (node (lf 12013707411) (lf 1548349) (lf 8389501021) (lf 12013707411)) (node (lf 12684861595) (lf 15638143177) (lf 3195205) (lf 12684861595)) (node (lf 3288670247) (lf 1540279456911376406) (lf 131951596797976) (lf 3288670247))) (node (node (lf 2885902347) (lf 12685058227) (lf 132506789404841) (lf 1015875)) (node (lf 47830836387863) (lf 12953559217) (lf 3350935) (lf 47830836387863)) (node (lf 15100797081) (lf 1504246261309063238) (lf 3539287) (lf 15100797081)) (node (lf 58827831894059) (lf 123709622509781) (lf 123155906297886) (lf 58827831894059))) (node (node (lf 43432789811215) (lf 101167352135830) (lf 1990771) (lf 131956428636256)) (node (lf 118209782210711) (lf 1745097) (lf 3473695) (lf 118209782210711)) (node (lf 417827) (lf 114912858316945) (lf 3539313) (lf 417827)) (node (lf 1360113478899417126) (lf 14161633435) (lf 16107044899) (lf 1360113478899417126))) (node (node (lf 113811198697607) (lf 101717107875993) (lf 1693419988130267192) (lf 16643981418)) (node (lf 32437673631771) (lf 7896134315035445444742) (lf 3277107) (lf 32437673631771)) (node (lf 1368103) (lf 16309182611) (lf 123154966773776) (lf 1368103)) (node (lf 62125695688721) (lf 1008927826794610844) (lf 15369420854) (lf 62125695688721))))) (node (node (node (node (lf 1335431) (lf 132503030849709) (lf 1843421) (lf 12214829110)) (node (lf 10035389090457605750792) (lf 9150449853405299277976) (lf 16712114361) (lf 16241361010)) (node (lf 102814874558603) (lf 7047094345) (lf 3506487) (lf 102814874558603)) (node (lf 96218610196615) (lf 6241820693) (lf 9664692240) (lf 96218610196615))) (node (node (lf 10134610055) (lf 133603213631667) (lf 128108608643239) (lf 136352327729216)) (node (lf 12013756563) (lf 95509714816837451367415836) (lf 2040001) (lf 12013756563)) (node (lf 157232243359758) (lf 927853687049044106) (lf 3211591) (lf 157232243359758)) (node (lf 7046897705) (lf 118761685926038) (lf 10469851164) (lf 7046897705))) (node (node (lf 13624270987) (lf 16443220149) (lf 62129722712109) (lf 126457662455886)) (node (lf 87421443301511) (lf 581699) (lf 3383707) (lf 87421443301511)) (node (lf 15100780697) (lf 936862535504150670) (lf 3490145) (lf 15100780697)) (node (lf 783720904639398026) (lf 136903762043081) (lf 10604216350) (lf 783720904639398026))) (node (node (lf 96216999387275) (lf 35737953558569) (lf 134156727894226) (lf 1876074)) (node (lf 7896026202252887867526) (lf 98531217785703672605851654) (lf 3260709) (lf 7896026202252887867526)) (node (lf 10773348927599370633250) (lf 132505178579089) (lf 3424633) (lf 10773348927599370633250)) (node (lf 97318524477583) (lf 120960373571738) (lf 100067235512366) (lf 97318524477583)))) (node (node (node (lf 1597579) (lf 132504104607919) (lf 1089996469384528034) (lf 123157785346106)) (node (lf 1812111379) (lf 103916399583387) (lf 1024115) (lf 1812111379)) (node (lf 10671579283) (lf 7047028745) (lf 3375425) (lf 10671579283)) (node (lf 100617059360903) (lf 14832836821) (lf 105563317338136) (lf 100617059360903))) (node (node (lf 13355901063) (lf 8929043885775664726162) (lf 127558852591782) (lf 14362894422)) (node (lf 46731190542357) (lf 103916399665309) (lf 136355549806784) (lf 46731190542357)) (node (lf 87421510402190) (lf 14027432139) (lf 3490127) (lf 87421510402190)) (node (lf 12416589993) (lf 53332287348821) (lf 10940039198) (lf 12416589993))) (node (node (lf 7453250302387237781643) (lf 1396146674501730326) (lf 1657386792527921200) (lf 13825441870)) (node (lf 118207768879239) (lf 1728707) (lf 3424537) (lf 118207768879239)) (node (lf 15101075609) (lf 1712209) (lf 3211625) (lf 15101075609)) (node (lf 11879686315) (lf 136903761928345) (lf 12886237248) (lf 11879686315))) (node (node (lf 113810124972175) (lf 66524816023577) (lf 2007157) (lf 1015909)) (node (lf 10330573028832560988180) (lf 113812943986823) (lf 3326247) (lf 10330573028832560988180)) (node (lf 1417385) (lf 1728595) (lf 3383707) (lf 1417385)) (node (lf 96768768688270) (lf 53332555702301) (lf 131953073193006) (lf 96768768688270)))) (node (node (node (lf 1105927) (lf 8855301943827363070096) (lf 1876195) (lf 12483264570)) (node (lf 3422773267) (lf 103366643761306) (lf 876603) (lf 3422773267)) (node (lf 12550627475) (lf 13490512009) (lf 3522881) (lf 12550627475)) (node (lf 6715398561535624495238) (lf 1761367) (lf 123155503644696) (lf 6715398561535624495238))) (node (node (lf 110512261177481) (lf 4094107701) (lf 108807456308923179341512744) (lf 1597546)) (node (lf 1237015) (lf 175926223011888) (lf 3285391) (lf 1237015)) (node (lf 15100797085) (lf 15906611405) (lf 3359063) (lf 15100797085)) (node (lf 8560118009301034123400) (lf 66526426882121) (lf 13087522846) (lf 8560118009301034123400))) (node (node (lf 17043571204107) (lf 101717107859607) (lf 16175145137) (lf 14362312790)) (node (lf 118209782145171) (lf 1679555) (lf 3326235) (lf 118209782145171)) (node (lf 1008911880117485712) (lf 62128917192721) (lf 3457393) (lf 1008911880117485712)) (node (lf 15906349229) (lf 9150593986187708924056) (lf 15436374118) (lf 15906349229))) (node (node (lf 113811198697611) (lf 106115288719529) (lf 1117027413064843444) (lf 15436054630)) (node (lf 1269787) (lf 118211393151111) (lf 3457327) (lf 1269787)) (node (lf 1876141) (lf 16309215443) (lf 102264245534736) (lf 1876141)) (node (lf 35737416622125) (lf 15101304989) (lf 113261912113206) (lf 35737416622125)))) (node (node (node (lf 4764852231) (lf 100617462112403) (lf 1892455) (lf 15369502784)) (node (lf 14161191059) (lf 35738221977629) (lf 8389500989) (lf 14161191059)) (node (lf 14832607389) (lf 1663051) (lf 3260741) (lf 14832607389)) (node (lf 3825541159) (lf 1540278906820018198) (lf 136349643374616) (lf 3825541159))) (node (node (lf 11476770955) (lf 12148170901) (lf 136904835915945) (lf 1597564)) (node (lf 47832447000599) (lf 1581245) (lf 3449251) (lf 47832447000599)) (node (lf 15100797073) (lf 1504246261309063182) (lf 3318163) (lf 15100797073)) (node (lf 90068884532266470469812234) (lf 136903762043093) (lf 15369224222) (lf 90068884532266470469812234))) (node (node (lf 43433863553039) (lf 101167352037526) (lf 7852679219) (lf 133055940280416)) (node (lf 118209782145159) (lf 1745101) (lf 3490079) (lf 118209782145159)) (node (lf 1368227) (lf 123709085573321) (lf 3277173) (lf 1368227)) (node (lf 1360113478899417102) (lf 14765670602) (lf 16107462768) (lf 1360113478899417102))) (node (node (lf 113811198828687) (lf 136901614297257) (lf 1693419988130136120) (lf 1015914)) (node (lf 32437673615371) (lf 8486430125394151096454) (lf 3309875) (lf 32437673615371)) (node (lf 30239724216359) (lf 1744981) (lf 126453501706256) (lf 30239724216359)) (node (lf 62126769446953) (lf 1843297) (lf 126456051843126) (lf 62126769446953))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17aa345c3770749 0x17a22f5c57d03fa 0x15e22f4c1fd0402 0x15ce2f4857303f6) (w 0xb822f4c3510679 0xc441a4468d8632 0x16c0ef468f869a 0x13662b784d88d23)) (q (w 0x15a427a46938a1e 0x196421a86608d2b 0x1a661dd85988d2f 0x167234dc56f0a1d) (w 0x1676340865d0776 0x145a340c0a10529 0x1a6432c469d898a 0x130c28a46998cea))) (q (q (w 0xa5234fc4df0572 0x15a42b346a181ee 0xb82352c5110d47 0x15bc27943c98792) (w 0x159c2b485428d4f 0x1502354c4050acf 0x1ab609486ab89b2 0x15bc2b246af880a)) (q (w 0x1ace35584048d63 0x1a6c27946b5824a 0x1ac635885008d6f 0xf7a35cc1ad0881) (w 0xcbc34646bb86ee 0xd8c17046bd8696 0x1504202435d86ba 0x1afe29b834f098e)))) (q (q (q (w 0x772270c4c509c1 0x89c12e46c18302 0x1b1611382928d87 0x1372363c1fb0571) (w 0xe62364c4f70ab2 0xd5c20246cb85c6 0x1af635e834c8d9b 0x63421781b504b5)) (q (w 0x1b460c9842e8d9f 0x1b4e0b1822b0029 0x92a06ec0dd025d 0xe4423346d584d6) (w 0x11da36bc373074e 0x1b2409346d9848a 0x49c14e86a08db7 0x130428784dd056a))) (q (q (w 0x13ce27984f7098e 0x1a8626084f703c1 0x10b236ec12909ba 0x1a4c09446df8322) (w 0xab430b46e1856e 0x175400a46e38c52 0x15242a345d58c5e 0x100c372c5150c5f)) (q (w 0x1ba62ac852c8dcf 0x14be27c85490a5d 0x100a25fc4bf0a05 0x42400a46eb8d56) (w 0x42c30485cb020a 0x179431f8014820b 0x18642e780148ddb 0x18242e580148b9f))))) (q (q (q (q (w 0x18261af82e08b97 0x182230cc2f50689 0xf041e4460987ea 0xf2637282b68783) (w 0x144a27bc4c109ed 0xd6417046a18d42 0xb3416783de8ddf 0x14062b785008de3)) (q (w 0x143a379c6a508fd 0x1bde12786f58a02 0x14e237cc4c30a0d 0x1bee26d85398ad2) (w 0x15bc29b46fd873a 0x136a380c5650dff 0x13142ae4703897e 0x94228bc51708a6))) (q (q (w 0x14f2382c4df0df2 0x172400a4707898a 0x131427d45c98bea 0x13ee0c88260898b) (w 0x17ec2fc83b30c09 0x1c2637f85408beb 0x14da261c4c309bd 0x9ac33044df8d36)) (q (w 0x5ea29bc5fb0c3a 0x19c42f285f10406 0x86c25b84fc8d37 0x8242f844b789ce) (w 0x146c16a469b8d36 0x19c42f2817a8e17 0x59c25e84e88bcb 0x13a62948340897b)))) (q (q (q (w 0x105c386c41d08d1 0xa5402482928e1f 0x1c4e08a812e8e23 0x1c560af816304c1) (w 0x44438bc073025d 0xb2c16783aa8e33 0x150426384e88e37 0x13a603f812e898f)) (q (w 0x14a2350c6a1056d 0x15be2a085298ade 0x10ee33b843b0d05 0x10ba38ec6e909b9) (w 0xe7238fc189087a 0x140a383c5090e0e 0x11c04045038d2a 0xc0234ac34b068a))) (q (q (w 0x1bf409447218596 0x1c9619283de8e47 0x1c9e2d382a50cfd 0x1ca616582d10861) (w 0x52395c69f0251 0x5238ac71b0e2a 0x2d22e9c62b0ba6 0x107423340b5847e)) (q (w 0x7140f7423f882e 0x57c0cc462b80ee 0xaa410e82928333 0x314112825c8e5b) (w 0x1cc626085568e5f 0x1cce16e82df06d9 0xd2a39ac2f90695 0x106c2244737869e)))))) (q (q (q (q (q (w 0x8ec12182948e73 0x140e28181e28477 0x138c258c56b0961 0x165a39dc1670002) (w 0x198429b813b04da 0x9ac31145378492 0x1adc15b473d8cfa 0xc44390473f83be)) (q (w 0x1d0e017834a8e83 0x1ac612786b10901 0x1d061a687410691 0xff20e4c1cf0391) (w 0xe2c1fe41cf823e 0x1d1e14e82b48e8b 0x1d26134826b0b3d 0xb823a5c11507c5))) (q (q (w 0x9b423f474d86c2 0x1d4613582b88e9f 0x13062ab84c10a25 0xad43a9c6f50499) (w 0x1d5e08b83e28eab 0x1d660e881d503dd 0xd2a3adc1a903dd 0x45414d475d86c2)) (q (w 0xb3416783e88ebf 0x1d8e237847e8ec3 0xa52304c3f30c11 0xc540db47478e8e) (w 0x7e42c14765862e 0x17be0ec81fb0bde 0x4ba3b3c26d0c4d 0xea23b4c07b005a)))) (q (q (q (w 0xddc1f4476b85d6 0x1dbe22284508edb 0xd322a6c5690a99 0xfd4170477185ea) (w 0xb401883aa8ee7 0x1dde1c782e08eeb 0x85a3bcc33107c5 0xf0c170477b82ea)) (q (w 0xbdc1d543bd877a 0x1dfe1dc847e8efb 0xd32377c35f0ddd 0x6ac0cc478180fe) (w 0x16442c580148f07 0x4258851a8b17 0x91c23b44b185aa 0x5a60b480148a37))) (q (q (w 0x982205c40b08d1 0x89c14d4591844e 0x1e1e15582968f0b 0x10323c4c2470565) (w 0xdc170440d882e 0xc4c17e403782e6 0xf261e484008f17 0xe9a2adc5490ab5)) (q (w 0xe4c233478d86ee 0x1e461ba83e30f1f 0x1bd612686f50571 0x8d422f84b702cd) (w 0x49437d839a88bf 0x1de63bc83e8896f 0x11b23c9c0bd0249 0x87c12e4795844e))))) (q (q (q (q (w 0xc6c188842e843f 0xf7c02583268f2f 0x1c0c094479987c6 0xa9415a479b849a) (w 0x1bce37982b48f3b 0xa52224c3370891 0x1c24202479f822a 0x1aa42404709873a)) (q (w 0xeaa354c4350776 0x1d6c0f947a185ea 0x1e8e25682b28eb7 0x1e9602580430691) (w 0x11a22a3c55b0a8d 0x1be429d455b844e 0x1c0c12646f9849a 0x4923d4c1250f4f))) (q (q (w 0x1eae06086fd8dfa 0x4a2291c52305a9 0x2fc38447ad8182 0x14ee2a4853a8f5f) (w 0x1e723d8c13d01cd 0x4ba3d9c54b0d3a 0x146428440f381e6 0x1ed606087548a13)) (q (w 0x1ede1d2802f074d 0x1ee61a4802b0689 0xe923d9c7b30801 0x100a3ddc7b705fe) (w 0x1ee418047bd86a2 0xd442284301868a 0x97401681988f73 0xd5c201419984b6)))) (q (q (q (w 0x15642a284028f7f 0x30409245578aae 0x150c29c839a8f83 0x1f1613b825a8f87) (w 0x1ae621586b90861 0x11da290c52105a9 0x1f1e233846d0482 0x100a3e4c26f0569)) (q (w 0x49a3e5c33f0ade 0x14b6296855909ba 0x10123e6c05d0682 0xe3c1ef44c7898e) (w 0x1f4608c83e88f9f 0x1c223e9c3eb0805 0x30412647d5817a 0x2c605883948faf))) (q (q (w 0xa521cac34f08a5 0xbd41d242ad855a 0x1f6e13482b88fb3 0x103204ec09d0169) (w 0x57c0cb40b582ca 0x10360b2840e832f 0x8ba17ec2cb05f9 0x5840e3422f82c6)) (q (w 0x66e0af819a838f 0x8b217fc2cb05fd 0x107436c422d82c6 0x11de20e8476881f) (w 0x1102193c2cd064d 0x5840e444418832 0x1b66165878a8393 0x10da28dc3930a35))))))) (q (q (q (q (q (q (w 0x105423844378822 0xba616382e888e3 0x10e20dfc15b037d 0x57410d44398822) (w 0xdc616483708437 0xb9a0c1c1590305 0x105422f42e7858e 0x117e1da87ae882b)) (q (w 0x225cc4b90001 0x12cc00044bb8976 0x625a80008967 0x59a25ac4e302cd) (w 0x139c0b344e389ca 0x139628e82d482cf 0x133a16ac51f05a9 0x156426644cf8ad2))) (q (q (w 0x13462a484d0899b 0x1492269c51909a5 0x15ac27844e78ad6 0x138e2b684e289e3) (w 0x12ca272c56d09c9 0x155400044b38ac6 0x59e2aa81668003 0x12e216ac55505a9)) (q (w 0x14fc29044b98a7e 0x132628684c88a33 0x13ba26bc50d09ad 0x143425d44ef8a1a) (w 0x57e0af80148977 0x520b6c16d0029 0x58400a416582ca 0x58e0b1801482c3)))) (q (q (q (w 0x520b5c16b0029 0x175c00a450d8b5e 0x147e2ef80148a3b 0x52290c5e10029) (w 0x1c0bd40158bb6 0x36006817a800f 0x5ea008c01102f5 0xb4405a417b8ba2)) (q (w 0x103620b840c816b 0x59228dc41d0a35 0x18c40bd416585a2 0x14362db850c82f7) (w 0x147a28ec6330a39 0x18ec290451f8c72 0x5631b80148a43 0x17c220ac15d0829))) (q (q (w 0x1c0b145258922 0x1240e3453f801a 0xa540e881c68a93 0x2a42acc29b0aab) (w 0x130422845638016 0x12e427f44c1856e 0x11fc380839a89ff 0xc0619083008ad3)) (q (w 0x11b22b5c38b0f1d 0x17b21c6c469071a 0x1140e345258a4a 0x16be1b786ca8adb) (w 0x16de15c86a50901 0x102a296c52d067d 0x15543c2440b8432 0x2f425b4555844e))))) (q (q (q (q (w 0x175e17d83aa8ba3 0xe6a2b4c0bf0ad1 0xa40af45db817e 0x15a613685688bbf) (w 0x1786271854f086d 0xae22f6c11507c9 0xac1d545178a2e 0x18ce31784048c63)) (q (w 0x7c17446398a2a 0x11c2174c33f067a 0x8e623d84810472 0xe641ce809506e1) (w 0xbec06783aa812b 0x1b2e1a884048d4b 0x154a2ebc0df0bad 0x1b942004553897a))) (q (q (w 0x126c15a4701856a 0x10c418a842c8f17 0x1ebe3e184008f1f 0xea23e1c3f10801) (w 0x8f411747dd85f6 0x4923efc29b052e 0x41c14b46eb8dd6 0x1f861728398820f)) (q (w 0x96a2b1c0ab0ac5 0xfe417047e3844e 0xc40cb47e587f6 0xb823f3c42d0856) (w 0xb823f4c3c7077e 0x1a321e7c3cf079a 0x11b2346c38f066a 0x2ec09247eb86fa)))) (q (q (q (w 0x1fbe19a82e08fdb 0x11aa3f8c2270529 0xa5a3f9c4750446 0x89c0cc47f5822a) (w 0x1fe617a842a8fef 0x12322edc3b50bb5 0x91c14a47fb84c6 0x1ffe02283488ffb)) (q (w 0x65a2b3c5670801 0xddc23348018052 0x201619887769007 0x201e1bd80d7074d) (w 0xfa2404c47308cd 0x1d32405c37d022e 0x11bc235435b86b6 0x2036115829a8e9b))) (q (q (w 0x1f62407c3b30809 0x204617a83a9014a 0x204e05480a10f41 0x1ae6215831d0d71) (w 0x1b3440ac54708a5 0xbbc1a546cd86ae 0x20663698294902f 0x110240dc0bb0f35)) (q (w 0x14240ec31d0366 0x2940af40518666 0x1244300481f805a 0x101c1f248218c0e) (w 0x1ece1f887b29047 0xf2615283f10791 0x1af2412c26f0c09 0x1df417b83a90712)))))) (q (q (q (q (q (w 0x20a61928348904f 0x1c061dd826f0e01 0xa5c415c23d0535 0x4400685c8905b) (w 0x119a417c0070bfa 0x7c2418c3910712 0x48c384483380d6 0x43c061812e8247)) (q (w 0x1d6c0cd81f2906b 0x1dce1c78772906f 0x7260f881c903e5 0x10b2391c0bd0e45) (w 0x88c14948398312 0x15be2b7833e9077 0xf4e1e982dd07a9 0xa521eac5fd105d))) (q (q (w 0x10d42db482f8456 0x6b40cd45b783f6 0x88c23a8468907b 0x21060c481ec907f) (w 0x210e14b80a70525 0xd2a422c2ed05c1 0xf82423c2f700da 0xd141a6868d0086)) (q (w 0x207c1d443e1864a 0x43c0974849874a 0x8f4159484b81aa 0x1bdc15c484d83aa) (w 0x213e05181628def 0xfa41f2838b0fdd 0x8b2188c3110fdf 0x214623684670482)))) (q (q (q (w 0xeac1d3831305fd 0x214e1bb846c85ff 0xddc233824108d9 0x1cee0e5873a8483) (w 0xddc120822d08d9 0x1f7e0e287de845b 0x7ca42ac19104bd 0x1e0242bc16102be)) (q (w 0x1bda3c0c2cb059a 0x6b40cb46f784d2 0x15f20cbc42b0862 0x7ec0fc865d06ca) (w 0x165406a858a90b3 0x216e17a84308b17 0xc461a683110691 0x65a42ec2f105c1))) (q (q (w 0x7f42bb485f85ea 0x12d627884b48aef 0x772278c1fb0fb5 0x140412546b78d6e) (w 0xac218424b8a1e 0xa7439f47db8052 0x218e1d683a890c3 0x2196001800b01cd)) (q (w 0x7440e383250621 0x1962433c1150536 0x29423548698302 0x1d76177875c90d7) (w 0x1bca436c07b0e69 0xd543e6486f88de 0x17c03185708f9b 0x16e402d857a8ae3))))) (q (q (q (q (w 0xb941a045718ae2 0x21a643485fa90e3 0xe6a2b7c56f0809 0x60437b48738182) (w 0x141a43bc1fb10eb 0x1692319c3510c66 0x3f630585b901fa 0xcfa305c0c10f35)) (q (w 0xc6c246487986a2 0x80c00343198632 0x80c29f487b8412 0x57c0f6487d8412) (w 0x5ec006800702c2 0x7b402185de90ff 0x220e421888183de 0xa5a43fc01110fd))) (q (q (w 0x3428648839106 0x16fc00885bf000e 0x3400885ce8a1b 0x103a2dfc61f000e) (w 0x11fa30fc469071a 0x6ac0f645678ace 0x1fc1934885835e 0xa5a443c3e90ef2)) (q (w 0x7aa444c1c10eb2 0x192a445c1af0356 0xc9a446c35306ae 0x4ba447c3e90ef2) (w 0x224e06d889180f2 0x5841bc88871095 0x71408a87611126 0x221e0c782609097)))) (q (q (q (w 0x38244ac2e50bed 0x7c2070c3a70f6e 0x61c41948978326 0x9c01681f09133) (w 0x834103850c9137 0x227624885c28a1b 0xd6186801b0069 0xc362d984970b85)) (q (w 0xf8a1b4c36905c1 0x10fc21645b38216 0x14be29781e0913f 0x11022b4c3b90ad1) (w 0xee42cb431b8636 0xed433048a18766 0x16522cfc8a10b3e 0x167c32a86510776))) (q (q (w 0x175638a85d48b3f 0x19461d283150f75 0x228632d83b50b35 0x228e0f8804503d9) (w 0x22960d981ad03e1 0x1e94024845903dd 0x22a62708128914f 0x105c05a818910fd)) (q (w 0xa5c0e2884e9157 0xfac1f148ad852a 0x14e0208052915f 0x10321e1c3c30ee5) (w 0xb3c40f440d85a2 0x10602080508ee7 0x2012028c41b0891 0x68401a441b859a)))))))) (q (q (q (q (q (q (q (w 0x686008853e806b 0x209a224c0df110d 0x1bc43cc453f8012 0x1e6611f87c68de3) (w 0x1fba3e3c3b50fa9 0xb6c18047d58ec2 0xf8600783e08603 0x396072800501d1)) (q (w 0x1f7a074c17b0341 0x132c03241a18016 0x11dc23440658966 0x9c31844cb871a) (w 0x193c1a985868c63 0x9dc138887e8fbf 0x193c17286768fdf 0x207e05b8708900b))) (q (q (w 0x1102413c0491101 0x1a223c7c42d0f1e 0x7ba443c677086a 0x154c21c48b1808e) (w 0x1d7603d875c8aa7 0xd562be83550c85 0x215a459c07d0e85 0x21ec00688b58022)) (q (w 0x22de101820902f6 0x1c00680110a41 0x11941f448b98cda 0x10c041440d881a) (w 0xaac154887e8107 0x15262a482949177 0x1cb615481750e5a 0x187a45ec0d104b9)))) (q (q (q (w 0x63405a461f844e 0x89c3f188bf8996 0x1fbe20b87ee9183 0x1c006801102c9) (w 0x6e414948c3882e 0x34008815e918b 0x59c28548c782f6 0x23261bb87b68a17)) (q (w 0x232e07d80f90975 0x7ba466c10b07c9 0x28414d48cf8422 0x1f8c016825c91a3) (w 0xc4c3bb48d3844e 0xc4e1d383ab0e36 0x1d623bbc2e5073d 0x2356149829b0086))) (q (q (w 0x22ba46bc0d704b9 0x22742e348af86de 0x23661048840913b 0x16e246dc1171101) (w 0x2fc35848dd85ca 0x230a358c26d0772 0x156a46fc27504fe 0x1343b647fd8ffa)) (q (w 0x36c2c548e18092 0x1c00a458b872e 0x238e3338011001a 0x582472c1c11085) (w 0x132a473c011000e 0x9ec13b88e99186 0x3400385d291d7 0x1652008c6450022))))) (q (q (q (q (w 0x17e22cac0c10176 0x16562ca858d017a 0x19d22fcc1810db9 0xf8a322c6050302) (w 0xc4e1bb87790626 0xc5618a831d0d15 0x28c0b183250ca1 0x2324345846b084a)) (q (w 0xb8420d83930ad6 0x1d84189876d062a 0xc561bb83e30ef2 0xc763de80630d59) (w 0xd0a212c1f9056d 0x304127434380c6 0x77401d873a8ca3 0x124432d46ad83c2))) (q (q (w 0x108c237840a91db 0x12fc2a6847d0daa 0x9bc2db440b8d46 0x187c243855a8847) (w 0x16de0fd82b68a9b 0xad236ac8ed0cc5 0x21ac12e48ed84d2 0x213c43548ef8452)) (q (w 0x23c6031812890d7 0x197e331848f0cbd 0x23ce0fc805b0e55 0x15ce2f785730c49) (w 0x94e149825303d9 0xb4416782d90f31 0xaac0e186c485b3 0x17be113846a8387)))) (q (q (q (w 0x13c6134875309e1 0x195a3a9c18703e1 0x1faa47ac6530922 0xec0df47eb8456) (w 0x97a01dc1dd03c2 0x194a0dfc195019a 0x1e3a306c60d092e 0x235247bc42d114a)) (q (w 0xac42748d5838a 0x2294451885504b6 0x10c43c781b3036a 0x100a36fc6df0322) (w 0x144c3988451093a 0x1d5a47cc5150c5e 0x1b439a48fb86fa 0x23fe03b81ee91fb))) (q (q (w 0x20a20e4c07d0391 0x62444f482980d2 0x24061ba83e2913f 0xc02481c17d04a1) (w 0xa441e430186b2 0x136428788ec86b3 0x157c238483d8fda 0x16ee2ca85ba920b)) (q (w 0xda2483c6c903bd 0x226c427436786ce 0x64442a825b1146 0x12041c2847086d3) (w 0x90c12d438588fa 0x17c0ef4471847a 0x1244344447d83f2 0x13fc10d48558cfa)))))) (q (q (q (q (q (w 0x228e24c86f289ff 0x2152484c4910c45 0x7e43a8490b8766 0x41e0e281068ea3) (w 0xaca381c7030ca1 0x243614a829b03a2 0x402487c9090c51 0xa6a259c4b309aa)) (q (w 0x1b240f144d58232 0x125433f46c98252 0x1a162478684892b 0x1b72488c07d03e1) (w 0x1a4c093491380b6 0x40426b8534922b 0xe7a080c09906e2 0x1492163c2c70592))) (q (q (w 0x1540be81db03e2 0x25c27f41db83ea 0x1f444b42c982ba 0x13fe440852489af) (w 0x14d606087a70f81 0x1d6a153c50b054d 0x16c370450b80ee 0x245e4448524912f)) (q (w 0x225a48cc07d03e5 0x864481489783f2 0x10ba481c29b03da 0xd442c1443b8876) (w 0x10ba2bdc88d0af6 0x12442c04583887e 0x9a405f8754911b 0x70410281ee9237)))) (q (q (q (w 0x1684248859a923b 0x1d24412858c923f 0x1d243b3858e904b 0x165405f85888e93) (w 0x2f44784589872e 0x5ec00688e68ecf 0x248611a82c891cf 0x78a335c23f0cd5)) (q (w 0x152414944f389e6 0x7e402f873e8a93 0x161413585749247 0x1ee60fd87b8924b) (w 0x1ef2493c15f04b5 0x1a0a40ac351102a 0x1b1a2d4c5a9054a 0x148a372c7bd0dca))) (q (q (w 0x183a494c3ef07da 0x14bc438460f8926 0x1a4c3ce452f8302 0x105604d84149257) (w 0x228a496c4970cf9 0x1b1c2d448a38942 0x45c2e9492f856a 0x58c49345d38232)) (q (w 0x9cc11088bc924f 0x140e28182508443 0x1a0c498c4910cf1 0x24d611182949267) (w 0x169a49bc21904a1 0x123c24a4939828a 0x19ec2488686891f 0x24b430a4495891e))))) (q (q (q (q (w 0x125c24886168c2b 0x184c0de86788cf7 0x1844249867e8d0f 0x15dc30944938cf6) (w 0x1d9c1a886b28aef 0x164c1dd864c8c27 0x16ae1f885aa8cf7 0x1d9e2d283f10c9d)) (q (w 0x195a496c05b0251 0x1a2249dc5a1076a 0xd442ce45ab8b56 0xffc20084030cf6) (w 0x24f625586828b3b 0x1aba49fc64f0c26 0x15522b8c5710af6 0x974071800b0142))) (q (q (w 0x24ca2aac22711a6 0x24fc24886490c26 0x1642309c4ab076a 0x65439a893f804e) (w 0x45c35a8165069e 0xaac0e1829501ee 0x1cb426580b51186 0x89c05e83b50c26)) (q (w 0x12540ec8493094e 0x3b40ec85548c27 0x124c3098277072e 0xc417f4613892a) (w 0x167217fc25f0756 0x3dc1f581250d56 0xff2355c3e907be 0xeb42b88149071e)))) (q (q (q (w 0x1a2c19186f107fe 0x2dc214815f0d56 0x97446b825b08da 0x15c61bb85d705b2) (w 0x4a4092806301f9 0xbc42a587e509c2 0xfac12c842f0b3a 0x12c3788313062a)) (q (w 0x58c11f86ab0646 0x3f611483770bae 0x10a412cc8310f31 0x2dc12f878d0756) (w 0xb641bb857101fa 0xe4c37840fd894e 0x1aaa12fc40f05be 0x37c42787910096))) (q (q (w 0xbfc207c799016e 0xb6407e80b50332 0x12ac47a84a706ee 0x66630980ed03b2) (w 0xbc402587cf07ad 0xc4c1d583a70e2a 0x2d411482550bae 0x8fc12f846708d6)) (q (w 0x66413d860d06ee 0x66630980ed07fe 0x11b2114c6130c19 0xb6405a82ff081e) (w 0x8a41bb84a701fa 0x3b40cc82770956 0xf840b286b881fb 0x1e8417a87d901ae))))))) (q (q (q (q (q (q (w 0x213c42941998bae 0x1b5c2b588c90e4a 0x66405a87991062 0x8fc25584a705b2) (w 0x184c07e860d06ee 0x5c445f87c481fb 0x8a613888ea8333 0x95606b80df02c9)) (q (w 0x6541d5837b0ba9 0x70c12a85910852 0x129c26580b51186 0x956113872d11ea) (w 0x2d43ca83770aa9 0x95413b87c5031a 0x3b40ec80fd044e 0xc6c1a540fd8c26))) (q (q (w 0x3f607e849484ab 0x97e03183510d5d 0x10aa138c21d0e59 0xbd41d442f18832) (w 0x1dc416686bc85ff 0x3f444e431b85ea 0xe9e05a861e81fb 0x87a1ebc14b0b01)) (q (w 0xd5c3b7421f818a 0x3f607e891e87c3 0x148413881c30019 0x234c0c684a70cda) (w 0x9e439784950fc6 0x9c60ec849301fa 0x103e11381990fed 0x1a2434284a704f2)))) (q (q (q (w 0x76407e8271094e 0x70c46142718926 0x664396815f0996 0x125411387e305b2) (w 0x6fc0ec84790e5e 0x124c13880fd04f2 0x11e40ec840e8333 0x3f413c819904e2)) (q (w 0x77a07ec4950926 0x24c25941998db6 0xd2c2bd41bf807a 0x228432941c3869e) (w 0x1bb4248801484e3 0x44c11f831284f3 0x7642b9423f86ee 0x1556065858a881f))) (q (q (w 0x162218ac4190629 0x28c34042498492 0x15ce10e87fc8ae3 0xc022c4c00510d5) (w 0x10442a942d785ae 0x154e0b888c08603 0x16222c5c077114d 0xafc14a45898026)) (q (w 0xb0c113825d0256 0x3f607e8493092a 0x4ae06c80d302c1 0xab22cec0fd0cbd) (w 0x23742e045d58216 0x183644685868baf 0x119a309c6e910e1 0x7f42c04467859e))))) (q (q (q (q (w 0x22e20dec1bd0d0e 0x18b232fc2ab0552 0xaac11442c7858e 0x194c1dc859a8453) (w 0x1a0610485248c5b 0x195a2d5c1450b55 0x198a342c6630766 0x1c22343c5f101fa)) (q (w 0x12b42ce46ab86a2 0x2840b0459d8a4a 0x1b1446982950e22 0x167411382d90d86) (w 0x183a15fc2bf0586 0x1a1c15f852501fa 0x70447340fd895a 0x1c440508926857f))) (q (q (w 0xaac47440a1852a 0x234c0c280a10552 0xb6411386c30fc6 0x28607e8495074e) (w 0xda4112821d10f9 0x94a161c19104b6 0xb0415d87ef0382 0x1ca436f84170586)) (q (w 0x3f425580a10322 0x15cc26540a18926 0x249a07ec227016a 0x94e16c81650c3e) (w 0x218215dc78110ad 0xb0614d82950372 0x1eba161c6b7056d 0xfa41f2836f07d6)))) (q (q (q (w 0x172c24b801486d3 0x37603980dc892f 0x1ffa2cec1190a41 0x19c46745cb809a) (w 0x1c5c27483268c1f 0x125407e8492864f 0x1a1e1ad834481fb 0x168e31483f10b45)) (q (w 0x1abe05380a908d9 0x1abc249811904a5 0x3f624a80fd016a 0x20a218bc3170e41) (w 0x187c46946b786ca 0x7cc0d782be8c3f 0x1fc15d42bf83e2 0x1af6023834a8577))) (q (q (w 0xe92191c32307bd 0x1ae2165c2cf0596 0x59442d42f185e2 0x1ae617a88111092) (w 0x113a191c3230de1 0xc841de46c383f6 0x9242dd42cd859a 0x16ee432812e8493)) (q (w 0x1b5e0af81690f1d 0x1b6e34582cb10b9 0x2ca36fc1c5106d 0x1d242f9409f813e) (w 0xac01383a88167 0x17ce02e85868753 0x132a388c0db109d 0x1f9a38ac179082e)))))) (q (q (q (q (q (w 0x106620b81730832 0x3a238bc8250571 0x2062394c2230382 0x1ca414a472d820e) (w 0x64c4194729852e 0x1e0636985588e5f 0x1e3e0ca80df0b21 0x1fc4024810302c1)) (q (w 0x6e414c47af8d8a 0xbec3684299853a 0x160e0c485828f8b 0x1b4c08181610525) (w 0x582081c1070e5a 0x9ac2054107838a 0x13ce03184f28817 0x1aa633986a90b35))) (q (q (w 0x1263f880490d89 0x582349c6930b6d 0x1126130844901ae 0x119a396c1ef0a49) (w 0x9242d8446785a2 0xdbc1cf42498b2a 0x16c637d839e8b2b 0x7ba0cdc0290335)) (q (w 0x4a21acc1ed06b2 0xc8430c47cf80ba 0x17410086e08c33 0x1fbe034834a8fcf) (w 0x4a23fbc71d10f1 0x1ffe02d87fd920e 0xe1e1c3808f0961 0xf4010819f0e75)))) (q (q (q (w 0x49c0f081df0126 0x8dc27084c50252 0x24e0d38300807b 0x1a7415c803d056d) (w 0x3bc0478124807b 0x2c413408f8172 0x67e1a886388173 0x8e211bc351098d)) (q (w 0x16da11cc523060e 0x7f43484301854a 0x17bc12282be8963 0x1a4637f839a898f) (w 0x1cee48c807702c5 0x11aa408c22511a1 0x1fcc4864819890e 0x22243ad800c904f))) (q (q (w 0x47c1f24829838a 0x36c06a85ce9063 0x20ce42681ee8b9f 0x161a383c7070499) (w 0x4ba42ec5a1029a 0x1c45a48619136 0xa04473400d801a 0x209405942818506)) (q (w 0xdbc07b84b68167 0x12de10082b68507 0x2f61dc80bd0735 0x85234fc69f024d) (w 0x16ea10ac17102ea 0x220a2ddc1c70ada 0x80e0e082ab0406 0x13dc22884430961))))) (q (q (q (q (w 0xaae0fe84dd0e62 0x7b2412c75310ad 0xaca0cdc1ef0336 0xc84422411d823a) (w 0x21161ae83490696 0x1efa435c1931231 0x8041f047bf8c5e 0x6960d285e087c3)) (q (w 0x24a2037c06f0695 0x231436044c98992 0xac4157887e8bc3 0x7840be879690e3) (w 0x7f4201854b098a 0xd7c1f586030bf6 0x15d43ea83e506c2 0x1dc03480430bce))) (q (q (w 0x1541a2834f0bfa 0xdf42ef435f869a 0x1d843ea83e90f2e 0x11ac1c9835c8bbf) (w 0x59408780a70102 0x177c1ed819705a2 0x2061a2834d0832 0x1e5c217845506d9)) (q (w 0x2403680290c12 0xd1419a834d0102 0x1eb4186406d8832 0x15da040c4f90986) (w 0x2040f081e3037a 0xd843cb817d0536 0x1f54206852511ea 0x10c1af81970eda)))) (q (q (q (w 0xc022807500d2 0x1541a2841900da 0xec4291406d869a 0xddc1174081875e) (w 0xed4202419786f2 0x8be1dc8722837b 0x1e52186c36f0ba1 0x1f8c0c88773016a)) (q (w 0x129c0504345838a 0xd860cd852486bf 0x21020eec1fb03b9 0x16c4092436d841a) (w 0xd3407b836f05c6 0xada1bcc3e507be 0x158c4474419922a 0x1492291c00b022e))) (q (q (w 0x18e43e4456383e6 0x177e135869e8aef 0x6622f3c2691035 0xb0414980f70372) (w 0xa7434981268bfb 0x7ec16085fd01ee 0xc1426480348583 0xd040438403080a)) (q (w 0x14a4266862f03c2 0x143c28985150d4e 0x9a4127403586a6 0x87412e40878176) (w 0x16c43d6421d84e6 0x1d141f443058182 0xa7425b434187ca 0x132610380e8896f))))))))) (q (q (q (q (q (q (q (q (w 0x14a266c2270929 0x16a415b40538666 0x143c22783338c4a 0x16a626e84d90e62) (w 0x17f634181fb0c51 0x180e478871d0685 0x15ee2bd83550cb9 0x17f40fd84450c45)) (q (w 0x1f8a222c453089a 0x1492226c27f031a 0xc1c0494205840a 0x6ac11d88e6860f) (w 0x189605f839c8c13 0x193c3b385570edd 0x2e404487a48aaf 0xd34197834a8c73))) (q (q (w 0x17ac36e85bc865f 0x124432445eb8cba 0x174c2b9465d8c9e 0x1a4e11384cb0c3e) (w 0x2dc493804d06d1 0xb6410e8243043e 0x12a432186410766 0x1fc43c284a30c9a)) (q (w 0x9f42a9421d8ba6 0x1fc40e8821d1186 0x128c34985d30f0a 0x9840ca83a6843b) (w 0x89c10e88d3019a 0xac43d7421d8946 0x9f43d988c30b4a 0x87e1af861b04c6)))) (q (q (q (w 0x1b3c37f85af0bdd 0x1bcc008850f08de 0xa7415882af0f92 0xb6411380fd0f5e) (w 0x164c13787b30b4a 0x190c32083b3043a 0x193c251864d0952 0x2d2008c35f0c36)) (q (w 0x6d42c8802f085e 0x8ea0c5c8d30316 0x187c0c582870216 0x1ecc2d2801111a6) (w 0xecc10e859304de 0x186c25486430c82 0x128c326864f06be 0x9841bb87748023))) (q (q (w 0x62e008822701be 0x1c041f583770b65 0x1ecc2d287af053a 0xd7c30d83bb04de) (w 0x87c2148862836b 0x22f406884cb04c2 0x3f40da85930442 0x193c32680110316)) (q (w 0xb6425482270c86 0x1af434340118946 0xbd43ec837306b6 0x201c12980fd0317) (w 0x6d616c82270e2a 0x153210ec04d0621 0x242c47a421f816a 0x6d625183ad036a))))) (q (q (q (q (w 0x10a447a881f0b21 0xd343b8838d05c6 0x114026834f06b6 0xb6411387150b96) (w 0x88611384d50946 0x163a1d3c11704a5 0x3142c4826310de 0x89c0c884fb0fc6)) (q (w 0x89c2ac87f1053a 0xdec06b83aa818b 0x31442a40d785ea 0x128c1108253074e) (w 0x31625180fd036a 0x6d62e587a50535 0x17ba062c0c50da9 0x62c1ad83910712))) (q (q (w 0x1c5406b8253036a 0x15da06bc2d9044e 0x1240da829d069e 0x9820c5c3bb044e) (w 0x8862c488ef0c12 0x74414e86f308de 0x94c1d387850fe2 0x1c541dd826f0316)) (q (w 0x89c110418b844e 0x8863f8878503a2 0x8841c4c51b11f5 0x1c5412983a70fe2) (w 0x1a742124253844e 0x1614315854b0a4a 0xd3c1b28459080a 0x94c02481b5053a)))) (q (q (q (w 0x243c25182270316 0x3b425180d70b3e 0x882062c6d5018a 0x3f2054c5ef0152) (w 0x1cd2062c4a3018a 0x1644217802708aa 0x164206bc19505f2 0x187a018c031005e)) (q (w 0x31425180d7016a 0x461af84a90022 0x10bc3cb848b0881 0x87c46940c58d9e) (w 0x9c1a580c501af 0xc44698227005a 0x9840ca80d6818b 0x24fa062c227018a))) (q (q (w 0xa0c2f740298052 0xa1c1dc82450476 0x1b3c217848b0c9a 0x2dc113854d016a) (w 0x164c1af86410b22 0x33406f80d90b72 0xc646980310b22 0xc406bc195043d)) (q (w 0xc600888d3018a 0x31640881d10ae1 0x3f624388df0ab5 0x230c220842d0e41) (w 0xc42068c27d01a2 0x3f4068828702e6 0x114026834d0d1e 0x1f8c007828f03a2)))))) (q (q (q (q (q (w 0x89c26a804908e2 0x2d41d1879481a3 0x231a07ec34d0e82 0x10a42348573083a) (w 0x1341a680fd031a 0x4643c281d1008a 0x346024822701a2 0x182407ec8c30e19)) (q (w 0x6ac113878503a2 0x23543c1418b8486 0xd342a684291186 0x90c0c5804b0086) (w 0x344130825d0356 0x62a025c2270092 0x9740258165022e 0x1fc2068c22704c2))) (q (q (w 0x12c0b280d1022e 0x346113825d0a9a 0x5840b282cf0f29 0x1f8a0cac6c50ae2) (w 0x6ae3ca854d0ee6 0x3144088345038d 0x12c06881ab02ca 0x87c2438388843f)) (q (w 0x6ac20b81650152 0x197402580d1032a 0x46008835f0062 0x974130818b0fe1) (w 0xbdc1974031844e 0x92c363404b80fa 0x62e1d9840081a3 0x4ba0d5c4cd04b5)))) (q (q (q (w 0xd1412e421f80f6 0x3642e885c28443 0x1e3c27d88f50c5a 0x2a405a816506de) (w 0x19f42cd855b0bde 0x88413a8273048a 0x124362854901ee 0x5d433384950fe2)) (q (w 0x19e41b3845a8153 0xb0c2c081f503f6 0x199c1f280511246 0x13418886490c6e) (w 0x14943c281b90ada 0x5940c884270232 0x5f41ba80b506fa 0x188c2ad85ef11a6))) (q (q (w 0xaa4123824308e2 0x12540ba80a9053a 0x17b2028c6370cce 0xacc1bb80e3023e) (w 0x18b41cd40a9892a 0x1bfc47082458ca6 0x98c13e82b50a1e 0x11340c6867d0fc6)) (q (w 0x2dc0e888e3053a 0x188c24a828f0062 0x47c3c4424b86de 0x92c05a846907ca) (w 0x1340e88051092a 0xf9a125c28f0ab2 0x1e5405a844d0a36 0x13424a824b0bde))))) (q (q (q (q (w 0x744471828f0ab2 0x42125c35f00a2 0x143c26c812700c6 0x188a129c495056a) (w 0x234c13182530452 0x45c08a80150b86 0x3dc292829d0232 0x92e24a824b0f0a)) (q (w 0x97440881190029 0x94e147849511a6 0x222c0f581d511c5 0x45c00a8029031e) (w 0x125414782530232 0x9120c7c24b00a2 0x11bc37f85ef06de 0x18b415a86f30a1e))) (q (q (w 0x9f422486230cfa 0x98c304827704fe 0x7040e2834511c6 0x63c0188785016e) (w 0x199c24a829d0496 0x131a0c7c0510c6e 0x18b42e18029061a 0x166c09581950ca6)) (q (w 0x9f42c884490cfa 0x884471818504fe 0x14431b86670382 0x1fc407b86c50092) (w 0x169a028c495031e 0x19fc287810b0f3a 0x3dc311879309b2 0x282110c59b04c6)))) (q (q (q (w 0x194c11080a184f6 0x6542e180df019a 0x1243f886370256 0x42110c4950d8a) (w 0x6e41af862309e6 0x8842c8817d04c6 0x63c02885250d8a 0x4542e14051892a)) (q (w 0x12540c787f100a2 0x234c0ca825c80a3 0x12540c7804900a2 0x126024819480a3) (w 0x64440880c5038d 0x1dcc3ca80b502ca 0x18c36440c5892a 0x198c49d8368831f))) (q (q (w 0x63c2e380c9080e 0x23841f2864f0cae 0x2dc0be84170622 0x12414781b9001e) (w 0x14940268045092a 0x239a0c7c0c5038a 0x63c2348573083a 0x1f8c0288491031a)) (q (w 0x97402481d1051e 0xaca0c6c49511a6 0xd7c2b981d11062 0x314026818d016a) (w 0x234c024828f0fc6 0x1e120c6c49504ba 0x974062818d0232 0x31624a88d30fc6))))))) (q (q (q (q (q (q (w 0x18a20c6c1190dd9 0x136428782b50452 0x227432b85a10f26 0x98c0288491092a) (w 0x33406c829d018a 0x204407b818d01be 0x124424a86c50f0a 0x1d4c2f2418d80a2)) (q (w 0x63e0148003038e 0x161c045836b02a5 0x70429288f3125e 0xae40fa818f03a6) (w 0x125401482630c52 0x7c40e34153913a 0x54c15c817503ea 0x136428780a10c52))) (q (q (w 0x195c2d0810b0f26 0x98c0288491113a 0x6340628257016e 0x37c24a80290006) (w 0x3dc06c8025019a 0x6bc07e82be804b 0x8ec2ac81d103e2 0xc01480250fe2)) (q (w 0x6340628257092a 0xa607e88e6804b 0x1f42050c6910a1d 0x34c095804d0152) (w 0x2a624a804903a2 0x3361be837701c5 0x146c2ac804d07cd 0x15406685ef098e)))) (q (q (q (w 0xad428784d90252 0xb6431480a9113a 0x5cc13f827d04ee 0x90c14781d10052) (w 0x6340128049053a 0x124424a80b704ae 0x96062826300a2 0x46408b80d702bd)) (q (w 0x31402884910c7e 0x125401280310b22 0xa63f78694804b 0x238a012c0250925) (w 0x76434d82090922 0x14600780b88093 0xc8a054c2cb1091 0xb2c3dd40b98e4a))) (q (q (w 0x360bd800c818b 0x18e2066c4110349 0xc01440d3801e 0x35e08888288053) (w 0x1e7a01ac05f0069 0x1cc06b40d990ce 0x37e1e288c881af 0x38e02d81f90831)) (q (w 0x214c1d582fb0169 0x49447a80b706ee 0x232207ec4950f82 0x1cbc2c041538796) (w 0x24cc0fd82010a4a 0xde20bac1f50946 0x7ec292817b80fa 0xb9432486871266))))) (q (q (q (q (w 0xf741ed839f05c6 0x19cc236838d06de 0x23d40608175016a 0xad4135867d02a6) (w 0x136429c850f056e 0x20f42cd80fd09b6 0x19fc2d38601054a 0x9424a86670c46)) (q (w 0x9e4004810b01ee 0x5d62498119022e 0x1a1c2fe817b0be1 0xf6c1cf82e3100a) (w 0x11b41c6836f07ba 0x19c40048495016a 0x9e407e84db0a72 0x3dc2498119022e))) (q (q (w 0x5d424886070182 0xac21d418d804a 0x1cbc2c381f10402 0x63e20f81f50326) (w 0x63c29284a30bf9 0x46408b8279031a 0x5d424886290926 0x18c39a864e831b)) (q (w 0xd3c221819900aa 0x1cc424884530b52 0xc2c04a418f89ba 0x25621c82d30606) (w 0x2040c8c4a50cc5 0x94410d809b10e6 0x16a40c7832b0306 0x128c499809508a6)))) (q (q (q (w 0xa2424a845d083e 0x45c13c801701ee 0x14e425f863d0232 0x11e426e873109b6) (w 0x14cc27e84bd0182 0x138c2a784eb02ce 0x16b415b82a1053e 0x178c33784930216)) (q (w 0x136428782b904ce 0x1492040c4910c52 0xe7c402817b0bc2 0x11b41b783dd07b6) (w 0x14e424a80b50cee 0x3f426e84f709b6 0x124c08c811704f2 0x9430380c101ee))) (q (q (w 0x63415b829d0102 0x143c314815311ea 0x124430380fd09b2 0x45c13c802502ea) (w 0x125407b84930232 0xeb404880ee8103 0x23d427e88c90436 0xa7c0ce818d02ce)) (q (w 0x2ec12682b9039a 0x168413488ed010e 0xa2424a845d0102 0x178c08585ad0c52) (w 0x136c25f84cf0cde 0x181c07e84d90a1e 0x9e401281750922 0x3dc2498119022e)))))) (q (q (q (q (q (w 0x11ac1d687628103 0x60a043c3771192 0xedc21080cd03f6 0xe1404d8873073e) (w 0x13f42af84eb0436 0x14d40ce816709c6 0x21c47a80c10ca2 0xae415a81cd053e)) (q (w 0x143c040868904d6 0x136435184bf0a72 0x178c33780fd09b6 0x124431485ad0c0e) (w 0x125422e802502ea 0x5c08580f70512 0x124c08c811704f2 0xee40a785a08103))) (q (q (w 0x21e34483970d0a 0x60c21b825f05cd 0xdc404d82510842 0x13bc2a8853309ce) (w 0x24a428c82d50e16 0xc0c20083ef0702 0x2440a786628123 0x11fc0d3826d0b42)) (q (w 0xdbc235846f08f6 0x1a24043839b0dfa 0x20400b849508ba 0x13642a084bf0d46) (w 0x3f426d8539058e 0x3dc08c811704f2 0x42c2d683970182 0x204253866f0926)))) (q (q (q (w 0x2462538080810f 0x25632d82710f85 0x26e1cd841508fd 0xecc066c14f0cb5) (w 0xdbc3a6877e82cf 0xe5c24a82450b36 0x59c23f41758cfa 0x21ca0bdc67d08de)) (q (w 0x5ec235836f02ce 0x19f4060849502ea 0x59e0b3867c82eb 0x166c0b387c30199) (w 0x24433e817504da 0x150404384910b4e 0x136c26c86a30a72 0x9e408580f701fa))) (q (q (w 0x124c0408119022e 0xa5428d83e2810f 0x124c24a846b0123 0x46c118890c819b) (w 0xe400f84b30592 0x13643e087ad012e 0xa7415a87550a1e 0xa24314826b052a)) (q (w 0x53c2f1863d0182 0x59c05e85a082cf 0xe5c439839f0d0a 0x9ac3a340bd8182) (w 0x16840b3c14f0c52 0x5d61cb86850772 0x2f429e869d02cd 0x21c34480cd06de))))) (q (q (q (q (w 0x208424a845d0926 0x641644167804a 0x15a407887d7046a 0x5ee01c80c104da) (w 0x1f5c23f801d1241 0x17c200ec0390ca2 0x5c0308279038a 0x158411c418d8926)) (q (w 0xfb40c684b90976 0xab414d85ad01f2 0xca400e826b0c52 0x59c3318401080a) (w 0xe40ba817b0b42 0x15042b287c10f5a 0x1a7427084d30a12 0xdf405e853d0dfe))) (q (q (w 0x117434480cd06de 0x21c2498289092a 0x178c31e80251042 0xc7c2f4401d8cde) (w 0xb240ed8250817b 0x33631482b704ca 0x161a0b3c4a70c51 0x129c06641438286)) (q (w 0x18f4060828908ba 0xa743e087ad0072 0x7428480cd852a 0x208404384950922) (w 0x20920bac493004a 0x128c2fe85f1038a 0xa540e8863f0bca 0x14920bdc1f50536)))) (q (q (q (w 0x109c25181f10bfa 0x11d441f848d016a 0x18a415b81f502f6 0x14f443983ad094e) (w 0x124400e826302ea 0xdf41b787ad00aa 0x21c14a829d092a 0x5d624980251042)) (q (w 0x740ba82b502cd 0x21c14a829d0922 0x59e24980251042 0x5d625980390f59) (w 0x1d54287809709b2 0xd2a0c7c0c1056a 0x19dc4028421072a 0x76c1718731085e))) (q (q (w 0x9441cf851302fa 0x30428086ff019a 0xada066c7ad00aa 0x234066850f02f6) (w 0xe425981010592 0xa2422e87ad00aa 0xebc14e85e30c7a 0x123423a890d0236)) (q (w 0xa540e886710502 0x129c31482650536 0x3361d683971276 0x63a080c4b70285) (w 0x143c26c87c1019a 0x24cc486811b0202 0x123431484a308ea 0xa2449d8281094e)))))))) (q (q (q (q (q (q (q (w 0x178c338863d072e 0xa741d68495003a 0x21c14d829503a2 0x64424980251042) (w 0x1cbc13c40cd803a 0x20c2080c4930ab2 0xa6c14a8101009a 0x129c48641438926)) (q (w 0x193a0a1c4930286 0x18a416080630622 0x128c49981430552 0x714022804d0a4a) (w 0x7431f86710202 0x2084043829b052a 0x6da0a1c493004a 0x230c2398483006e))) (q (q (w 0x11ac3bc88191156 0xdf43c0846d0fe6 0x18fc0a180050016 0xa540e88495003a) (w 0x9441080870536 0x1d9421740378926 0x230c239848305c2 0x11ac3bc88191156)) (q (w 0xdf43c0846d0fe6 0x74424a80050016 0x50e249829b052a 0x160c13c802b03e1) (w 0x124c0e2889f1156 0x18a40fe893c82f7 0x5ec29288970ffe 0x5b20bdc1b90bca)))) (q (q (q (w 0x17c432781c509ae 0x18a449988970fce 0x50c0bd82a90946 0x19c406080370b0e) (w 0x74414e801d0c7e 0x2084043829b052a 0x1ef201bc493004a 0x232c1d880651252)) (q (w 0x1f04439803901f2 0x198c26c86ff0c5e 0x143c28a818d094a 0xadc37081d9010a) (w 0x16b44998215042e 0xabc251862906de 0x12540b882a90fe6 0x178c31e80c10926))) (q (q (w 0x7d40e8829d0cde 0x24cc3f3864e80cb 0x9e4314858705f2 0x8241058583041a) (w 0x6d2042c493038a 0xfa4327838b06ba 0x1342c3806307ca 0x14942ac87ff0ffa)) (q (w 0x6e431f86710182 0x9441080870536 0x50e01b81f50926 0x30403280850bc9) (w 0x160a032c1d1053a 0x230c170808585da 0x1de4447882707f2 0xdf43ab87eb0fe6))))) (q (q (q (q (w 0x50c0e284a700ca 0x18fc3388495006e 0xa6c14a81d1003a 0x124c0128821010e) (w 0xadc06680a0806f 0x22dc13c8629002e 0x19c406081c503ca 0x11b41be836f053a)) (q (w 0x20fc2f281b303ea 0x125400e8037016a 0x21c14d829503a2 0x19624980251042) (w 0xb0c2c382130c51 0x19429281810ffe 0x6e414e80c103ea 0x2d441f85e50cee))) (q (q (w 0x74424a801d006e 0x2084043829b052a 0x22a032c493004a 0x161c1ae8347062e) (w 0x1b24031805b0c9e 0x604001803f009a 0xe5c29285590ada 0x74431f86710182)) (q (w 0x124c14d81b9052a 0xdc05a87910cee 0x12540128821010e 0x13840b3403f80ca) (w 0x1f445240658d3a 0xe7c4398805019a 0x9e400b80650a7a 0xdf42f2803f038a)))) (q (q (q (w 0x2d4236883f06de 0x7433f80c1006e 0xa6c14a81d1092a 0x124c0128821010e) (w 0xde0fc87fe803b 0xfe37082990ff9 0x192414d821d0ab1 0x124c01f805500c6)) (q (w 0x9441080c1010e 0x7424886370cce 0x128c33e403f83b2 0x143c032c2b504d6) (w 0x1adc32488f109b2 0x124c14a8559053a 0x9441080c1010e 0x24cc0ec801d0922))) (q (q (w 0x1ce201fc03f03f6 0xfc311408b83ae 0xfa201fc01d0922 0x14e41cd80cd86de) (w 0x53c316414389b6 0x129c33e83b30cb6 0x3041cb81290286 0x18c18886488287)) (q (w 0x1564022804d0286 0x21c249803f0536 0x18dc33380251042 0xfe0ec801d0922) (w 0x12c431184ab1265 0x4a426e84f7006e 0x124401f858100b6 0x9441080c1003a)))))) (q (q (q (q (q (w 0xdc0dc829a806f 0x9441080870926 0x143c0328932806f 0x4a437084d90402) (w 0xb2426c87c0807f 0x9ac3ce87550a1e 0x20fc157867d0b4e 0xa2424a845d0462)) (q (w 0xa7424886350182 0xe7c2108452808b 0x140437f873104a2 0xadc1ab850f0a26) (w 0x7d425286d51266 0x19f413c87530946 0x9ac04680970132 0x1764144818f0966))) (q (q (w 0x239c02a81c50c6a 0xfc02b8059008a 0xa540e880c1053a 0x21c01b85250536) (w 0x199c24980251042 0x24ca032c01d0922 0x9ac100867d0946 0x136428782b5056e)) (q (w 0x243408d80650f82 0x15c05a8673008a 0xa74311803f00b2 0x3042498087052a) (w 0x7424880251042 0xb843f2890080af 0x624486842f05da 0xc441908171114a)))) (q (q (q (w 0x64c3cb873480b3 0xdf41ba827905c2 0x164471824708d6 0x1924188832100ae) (w 0x125401f805500ba 0xa7431b86670182 0xa6c0e2829503a2 0x124c0128821010e)) (q (w 0x124431180370a4a 0x99c0c1403f803a 0x12e43aa825109da 0x1f0401c80f90592) (w 0xadc28784d90a02 0x40400b81f50dc2 0x11ac2d3837d04f2 0x11741188247055e))) (q (q (w 0x18d42ec80c10512 0xa6c0e28295053a 0x124c0128821010e 0x160431180370a4a) (w 0x107c00e8491007e 0xdf44474057892a 0x82c0f8810100e2 0x125402b88e70312)) (q (w 0x71414a81d10cce 0x9441080870536 0x160401b85250926 0x15e00e8491007e) (w 0x9e4035820b0ea5 0x71424a846d06fa 0x24aa02cc4930536 0x3ec33e87c104d6))))) (q (q (q (q (w 0xabc022883f0b4e 0x9e400b805911c6 0x15c05a846d06fa 0x1254311803f0b02) (w 0xa540e8801d0922 0x2084043829b038a 0xdc2928493004a 0x5440a58094807f)) (q (w 0x17418240458922 0x1f43a9405785ca 0x1bfc2a0804480b3 0xb9402b839f0b02) (w 0xdf413c80590c92 0x2d4339846d06de 0x7140608397092a 0x199c47382ad0b4e))) (q (q (w 0xaa4024801d0922 0x21c14d829503a2 0x149424980251042 0x19f2022c03f006e) (w 0x2361d98065894e 0x1504256865b0f86 0x7c402a812909b2 0x239c02480450312)) (q (w 0xfc15682a90b4e 0x149414a829b03a2 0x742488667006e 0x208424980870182) (w 0x20740f8401d804a 0x64c31888c90f8a 0x24408c811704f2 0xddc23584ab094e)))) (q (q (q (w 0x124c24a8853016a 0xa6c0268558806f 0xdc24984950eda 0x1f0c256865a806f) (w 0x3f41d684d90a82 0x45c2d382791192 0xdc07b81190216 0x7447a88210926)) (q (w 0xfe33f8495004a 0x19f43a485670cb5 0xeb41e087e9077a 0xf8c1f583930db6) (w 0x208401f80810ef2 0x214c05a82d10e1e 0x23d41bb846b08de 0xfe24a8025003a))) (q (q (w 0x1a243a485670cc5 0xeb41e087e9077a 0xf8c1f583930db6 0x1c3c41080810ef2) (w 0x11bc42980b505a2 0x7447a837708d6 0xfc2488495004a 0x1d3c2538688808b)) (q (w 0x136c06786a30b42 0xbec07e83ad0756 0x46408b82791192 0x1244022803701ee) (w 0x11ac05a846f007e 0x7447a837710a6 0x944108493092a 0x212c4708558803b))))))) (q (q (q (q (q (q (w 0x227408a829b092a 0xad201bc493003a 0x2fc31482690142 0xbcc368403f8b42) (w 0xdf41ba827907a2 0x1294234846b016a 0x16ec0e284850912 0xa6c3cf81d1004a)) (q (w 0x124c00e889d022a 0x2242022c495006e 0x71413c8081818e 0x3ca043c493022a) (w 0x1de41be80870ada 0x7443b08045079e 0x227408a829b0f3e 0x12543878493003a))) (q (q (w 0x20542ab8648808b 0x10cc499840f0386 0x123417e84a30daa 0xfac1a0878905b6) (w 0x4e409880d90276 0xc02683e5027a 0x21c29285590ada 0xa0402280370ec2)) (q (w 0x1e7c0e884950e1e 0x7444e81150536 0x1de419340458926 0xdf4061880b0ab2) (w 0x45424a80450016 0x116249801d113a 0x2d4170808511cd 0x1de43f9888f0726)))) (q (q (q (w 0x1d843a5846d08d6 0x16ec0e284950e1e 0x1e7c0e88025008a 0x227408a829b006e) (w 0xfa042c493003a 0x108436640919276 0x19cc13886f708be 0x12442cd86230b02)) (q (w 0x9a43d940958122 0x166c31185a704e2 0xabc36a80910922 0x160c25384a5000e) (w 0xbc0e8829d016a 0x124c08a8079025e 0x70c04a4007913a 0x128c0fa820b1266))) (q (q (w 0xbc05b84a71136 0x124c08a8079025e 0x10c414e86d5113a 0x1e40978773005e) (w 0x9e4003883f11ce 0x2141b781c506fa 0xdc47a80450b76 0x1e7c0e880251042)) (q (w 0x7444e81150536 0x24624a870f0926 0x2440a081371219 0xdf413c8007107e) (w 0x16ec0e2808506de 0x208424a870f008a 0x45414d879f03a2 0x23d4249801d113a))))) (q (q (q (q (w 0x1a22003c025006e 0xfe2d0803f0772 0x2fc15a84df0489 0x12442cd86230cfa) (w 0x11aa01fc749007e 0x1e7c24a874b0a36 0x1c00e889d0926 0x504043803e808b)) (q (w 0x45414d88210ab2 0x7444e879f053a 0x9401b88f50926 0x1141be836f000e) (w 0x4f42dd4085892a 0x7440128085038a 0x227408a829b0f3e 0x21601b8493003a))) (q (q (w 0x13409780b706d1 0x1e7c0e885590ada 0x7444e81150536 0x1c42a83b30926) (w 0x21436a803711ea 0xaa40248860810b 0x21c13c803f00f2 0xdbc1be8085038a)) (q (w 0xdc47a8007008a 0x1e7c14d829d03a2 0x208400e889d022a 0x1e01284950926) (w 0x95200ec3b30acd 0x1b4426b81b300fa 0x1fdc094402585f2 0xfe0608776806f)))) (q (q (q (w 0x592022c71f0a49 0xc4c1d5810f05f6 0x2a2024c377047e 0x1f6c17a80030636) (w 0x171a042c85f10b6 0x6cc42040878be6 0x247429240919072 0xdec115846c812b)) (q (w 0x28611982c8812f 0x2a619f887906a9 0x130428a849d0f7d 0x108a061c201056e) (w 0x192c2c9864d0cf6 0x83426440d98c8e 0x3ee135875481e7 0x170207ec73b03e5))) (q (q (w 0x1492080c5ff0182 0x2fc2cc4143830e 0x5463f0839b0bfe 0xe6443988950201) (w 0x4061cc85d70736 0x1a0b3c219000d 0x23e415c417b8522 0x10141d889288307)) (q (w 0x88c00341878806 0x184c26e418d892a 0x63e3e7835300ba 0x12520c8c309070d) (w 0xddc31840318062 0x6661548934832b 0xbc20cec2a91075 0x12520d2c42b0912)))))) (q (q (q (q (w 0x6be19d81a78022 0x6d60fc805b0079 0x199a061c3570185 0x9c3a141b78922) (w 0x7361bb8494838f 0x4624a80110925 0x124a0e8c75b0a49 0x74e24a8007044e)) (q (w 0x75e00180770dbd 0x76e19a833708b5 0x14920f2c0730a49 0x9a40c142019136) (w 0x5c60b8877a8307 0x1abc1be87910f31 0x84e12c87b68413 0x8563ed819311ed))) (q (q (w 0x10042a5869d0f15 0x67c363421b803a 0x43c08a822c833f 0x20aa024c3130092) (w 0x43e45680d7038a 0x200410ec02d0a7d 0x312110c85b10be 0x31616e83bf06e6)) (q (w 0x5941bd80d50f41 0x105c18d807b00ea 0x89e03b852081ab 0x8a613682191035) (w 0x2ec3f6826d0f4d 0xb941d9839c8463 0xc7c1f587ca846b 0xf7a11cc3e907c6)))) (q (w 0x136418f85410fa6 0x8e407b81270a5a 0x1cfc01081be8473 0x128435086e101c6) (w 0x6d42a5840307e2 0x10c05b03f2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,178),(6,8412526041763293757582),(8,1499214),(10,80273610948714),(14,4464634536726975143992),(16,170157800778008365090270654876587661713425),(18,9150666051477992497287),(20,7674777888649368551563),(24,102816619380886),(26,53337301812014360908795231627752177681),(27,34155733428288628411514894),(29,747805852612901954708832616486),(30,8782530966338704686193726175043598),(31,103366957998188231465033759),(32,111611974123661),(34,1085494517078237230),(36,73450766964289700931821718),(37,968387733096882311),(40,96768768565387),(41,111611974221965),(43,31133049957884130555584529),(44,932341891634372743),(50,12952993898),(54,601708682713170795202264613038),(55,936862535235395729),(64,788217356300263559),(65,7600770212331275804806),(66,571997215260460432665081200814),(67,711647914283884559),(69,15906472125),(70,869253008709066839),(71,86448526675474818955157523),(72,1040455770481967273),(73,297137347494716231541116469282),(74,842268247806033966),(75,1094498968694907027),(77,511841506800300719987525046715560516452374),(78,116560246309013),(79,954879131560116373),(80,282270278373169389826809610246),(84,827011653689239581708784320526),(88,73752592536779443454320793),(89,1116998272919207993),(90,1884387),(92,14765670539),(94,12323339334091253866566),(97,4612194978515957284881),(98,9187573049875075080398),(102,13557252179),(104,34154552733074675485499430),(105,932341340536184971),(106,601708682934576767230818246815),(107,8412557569709665673355),(108,5030631862445306618670890688716847),(110,7932924206644854997131),(111,1094498418938814599),(112,65289927304997658451706002),(114,963870386419859607),(116,1026919683100868776),(121,8892357563211104788655),(125,4464404832802530803734),(126,62569069307998211073687698),(128,846820507706706249576388157522),(129,73449401725068867697614982),(130,86322065752122),(131,7158178969948368552070),(135,4624869766891562727773359695814790),(142,864795044384964763),(145,240186967199489090452912824335),(149,7158160953350030549130),(161,92919940833326),(168,846820506821127387566534443087),(169,1121529912307687559),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(179,51),(180,873791246241448070),(181,873793445264703622),(182,873797843311214726),(184,1080969475833340048),(186,389297484450790414671770269821277091020806),(189,12550758555),(193,309519165554777856006628442137),(195,1010265461218782103424949829661),(197,1585333595798208599),(198,1532085),(199,31133418915283601272782865),(200,136128400686889749762659555718424179056646),(202,133605092352135),(203,968389930576674995),(204,1094480824873951386),(205,8486322025807343861928),(206,1094480824873951402),(207,34155733468823776118898735),(208,8929066404873044705419),(210,1080990919330308294),(211,12550856782),(213,102816686727334),(215,13893066935),(219,1876093),(222,1585320400987488281),(225,8855328947281171587153),(227,114363102060679),(228,7637789812264853913735),(230,1761491),(231,1008927826794610877),(232,93469830922286),(233,183),(235,8486434621845811880075),(237,1085495068377850032),(238,11142342363015744405542),(242,87420772114478),(256,96767157788718),(257,873804443132747949),(258,97318390079534),(260,136355751149715),(265,9150679559528632696967),(266,9150666051479267565703),(269,309521583406471141107037642808),(270,8412683685342102012039),(271,932332544376094855),(272,571997215260460429914624344232),(275,74961038556363733322481784),(276,6604479344181581651982),(278,8966135551548611543186),(279,4464503917490280275982),(280,4464359791307088150553),(282,103367622153040725921095702),(283,4169401058206027399182),(284,7748069404107633582094),(288,133605831139509),(292,963870386419859479),(303,34155733468823774910734358),(316,9799024774),(320,9187505471138766872729),(339,2515266397298923014271456770277404),(341,86744597003439445391958033),(349,7637740263871517638790),(351,68915671633582329186009230),(356,282270278373146871828672757766),(358,8412728726839155613899),(362,14794739153262386675778),(363,1035951623716331725),(372,827042477460455760500823244872),(382,963883583378350214),(383,1040450275608486038),(384,11806479219254303776797),(386,3210102802481504575502),(387,297137347494756763937762803746),(392,8412647653798116016270),(393,1094500068206264470),(394,133606300901530),(396,1121530461661241528),(397,69823878775441777262977166),(398,34155733486838173420216342),(407,113813212414094),(409,11806997176648268120112),(416,1008918480274292890),(417,12322780866295170981919),(428,8597218666330316988586),(429,8892357580805304344770),(430,8412670175645416308881),(431,1581239),(432,8486322025807008301102),(436,7453178213453494149142),(438,1085494515534741673),(440,1522279351851835410),(468,118761685377159),(480,8412692696941886718105),(481,8412728729038313152706),(484,4612122915974116933661),(487,9187505488733100589209),(489,1117015867454570648),(490,819754099772031030),(491,106113140604944),(496,111225787599529899735916561),(517,1042418959786412277015595376678),(518,124808127209626),(519,1080969473349263407),(525,1026942225639629000),(544,1117024664621220008),(546,111230030706454522499825711),(563,16376553667),(571,136355885252788),(574,11142189240628413808657),(583,115),(585,186),(586,242),(587,102264380407942),(601,163425615864559321056148537350),(602,11031603344631304355874),(606,15089887040847405711394),(607,3449143),(608,4169450593402942357552),(609,3514655),(610,3547439),(613,1117026313418735794),(614,12550856883),(615,3449113),(616,3514649),(620,3383583),(624,3547423),(626,14499591248083033849922),(628,932341340804694166),(632,34154552728568326877552662),(635,3481903),(639,7158129427602614665262),(640,3383607),(641,16624574905800796888285198),(644,3547447),(645,932341341543014539),(646,8892141388779454971934),(651,4169432579004432842800),(653,136355885326525),(654,1035908187906162790),(655,1080944184179867760),(656,1116972981198831736),(657,113262248444051),(658,1425454),(660,3383631),(663,255041945181199821217651351566),(666,3209985700644520189978),(667,9150593954294085918775),(668,3449175),(669,3514711),(671,8412683685340961161351),(675,3023201),(682,968361341193633816),(684,842270998531358858),(689,93469629595694),(693,133605831188693),(695,3579064711052628934670),(701,1080987069696835665),(705,1121523314097250473),(709,1085481321395085451),(714,1540347076876484630),(718,9150427318912206028920),(719,1117015867252736089),(721,864776896872423488),(725,9150454339408713490525),(728,1292580927314640918),(731,1441214007528095791),(735,864790096045736000),(740,819735405792378934),(743,7932964730244871307328),(746,106115422896285),(749,12618009843415447429145),(751,36572404367796484641603598),(754,98967590600828),(755,2398324455051618361358),(756,12322934001327489499206),(757,39881383564149585715570954143646531598),(758,120959836577951),(762,9150593984536427307062),(764,31131869213123432016953358),(769,2914918868504595914774),(773,3209985700644520189966),(774,1179664),(775,1085463728873414795),(778,16644522104),(780,1040449725382910157),(786,12617969311017995788313),(791,3514721),(793,1400681613029474383),(802,9150620988537844391975),(808,11437373169657520111647),(814,1687630),(815,9150454359204419666040),(821,15369650290),(832,106114751733806),(834,1008923972597653593),(835,72846193301955953345216706),(837,133605160050886),(838,1026942225639678146),(843,9150621011627119288416),(844,9150621011629736509529),(846,3547457),(848,2398346971951317434382),(849,3449209),(850,1040449725516685447),(852,569498361717041313238466822200),(853,34155733468828175105048598),(854,3367548648892260790728930442054176270729756678),(855,133605830647955),(856,4464580488031405129753),(857,157786428866640),(858,3579064711049407315990),(860,69823436044572409723961478),(861,133605428486346),(863,188580270710872),(864,11142297321521979711530),(865,13577312604388730609711),(867,1441214007528063023),(869,1585329197751664719),(872,1044962120431952007),(873,8965991420966902775942),(874,1835104),(875,614090803558139176332473483398),(876,977398780709625990),(877,73450766964290252902662348),(878,1771099121151404851214),(880,2398346971950243561486),(881,851266649557827642),(882,34155733486838174628380719),(883,176478126571600),(884,3481935),(885,3579082725447916797974),(886,80273610948732),(887,8412728724089973891266),(888,120960373604556),(890,2398328961401300058134),(892,1544765462205054998),(893,2810143),(895,3383639),(896,4464548965583463874585),(897,10588822942266880737311),(898,1292563332980850710),(899,26599578080273431238426646),(900,3579064714900986707990),(904,7932973748439779303562),(905,102815008735374),(907,11807033199947460124720),(908,842269348257251467),(909,14430003350),(915,85769021038653),(916,73450656103665879947215002),(917,2398328957551734079502),(918,96768432914478),(920,3481969),(921,1080987070167130256),(922,1040445877024571527),(923,113812742193233),(926,1116998267818156087),(933,120960373448863),(935,13872496542762075086873),(936,11806461178466844139537),(937,792729753027199111),(938,2398346976349900914710),(940,103915594293390),(941,96218677321870),(942,1085481323139948679),(943,102816283967647),(948,932336942758183047),(949,972895730905194646),(950,133605092835482),(951,13577366650333239574576),(956,14094540954),(958,968389382498336903),(960,73449401720558119835222150),(963,869297544030929050),(966,133605160050838),(968,133605831123098),(971,127007620407462),(972,1117026313418997970),(973,2066283061724846407694),(976,1040449725517127830),(977,1013413832088191132),(980,2066283061724846440470),(981,3247018808627060531226),(982,1288077325875011598),(984,68009973379528992255787142),(986,26296534923594534450774047),(988,111225344855148633803726895),(992,1288077325875011610),(993,1585335794821431325),(995,3579060207452397232153),(998,4169319983513908494353),(999,1288072926217814033),(1000,115462278439051),(1003,11437373169657520209951),(1004,1040450275608510671),(1005,127008760782983),(1006,1040450275608019079),(1007,927820696397815889),(1010,1026942224498704541),(1012,9187505488733838868674),(1013,133605830910099),(1018,103366643761311),(1020,1044962122311327951),(1021,1121530463204868153),(1022,1771099123350428106766),(1025,134156727894231),(1026,1035941172315086919),(1028,1121529913046376658),(1030,1094477525197996179),(1031,1585333595798167632),(1033,1040449725315375251),(1035,936862535436583047),(1037,2066283061724846432270),(1038,1117024664621359281),(1040,1490998),(1041,15101149338),(1046,102816485294234),(1047,1094478076094660755),(1049,58035413017002614572941454),(1050,87421443268750),(1051,8486322025257252274310),(1055,1121529913046163637),(1056,1040428282691272873),(1057,103366643761299),(1058,69823878752919379871146126),(1059,968388282986668167),(1062,864795044317896860),(1063,873796744135131270),(1064,8966135548799832473746),(1065,133605831139506),(1066,2031736),(1067,7158124910807975280774),(1068,67707557569739948162424879),(1069,1040455773166624934),(1070,123703379820560),(1074,963870386017198219),(1076,8486511180284925698087),(1077,1040445325121503367),(1078,1040445877024710791),(1080,68915745429563624255717533),(1082,31132238179530654429159446),(1083,34155954726156673856249878),(1085,8412584591307564245127),(1086,564559297937638673671957897362),(1088,7158129430352400441490),(1089,7158183480145401471146),(1090,101716571013289),(1091,1117019159747502185),(1092,842269349196808334),(1094,9664700432),(1095,115462546604170),(1097,968370137823658119),(1100,792729753027223687),(1101,96768768532615),(1102,1294366),(1103,1121523315976298665),(1105,4612231005115496538168),(1106,128104850071694),(1108,238046347968526),(1111,10335526995),(1112,914327493124898955),(1113,936862533691826311),(1116,1116991675178483832),(1117,68915893012529460567990440),(1121,124806650757288),(1124,133605160050823),(1126,120959836577949),(1132,1040437628540108969),(1133,7158178970498392998043),(1136,133605092581515),(1138,846779546028318867),(1139,1026919682631098536),(1144,1288072927291629590),(1145,2398328957001978265617),(1146,1753174),(1149,133605428256915),(1150,1040445877024596103),(1151,932341891634380939),(1153,767579348133044891700750114838),(1154,14757953769650516557876),(1156,12885925952),(1157,136345952133207),(1159,1572928),(1160,932341891634348167),(1161,1771099121151404851217),(1163,842268248410013742),(1164,932341341542989959),(1165,3210026235790281293849),(1167,1245208),(1170,9150404794861318774800),(1174,1288055334031769617),(1176,16107151472),(1177,1966192),(1179,1396214294466838550),(1180,106113140604956),(1181,963853891463290969),(1182,12953026672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574537,get4 s2574537 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574537 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x492071c3b90c49 0x12fc49b417582ea 0x6fe4708494836b 0xfec1fc87e90db5) (w 0x8fe42984948477 0x90e2ba805d0bed 0x91617283530e11 0x15f4060805b0bd5)) (q (w 0x782123c5fb10d2 0x12fc0bf86510346 0x5fe26e84f709b6 0x1a0c33b81fd0bf1) (w 0x11b424a41a380b6 0x5ec10e891883c3 0x5ee30a807d0cda 0x75a10ec86b0b39))) (q (q (w 0x1a0d3c33b034e 0x3043e084db036a 0x181407b81150b8a 0x5ec32a817d035e) (w 0x69c290891902f7 0x4542e241a7843a 0x17120d7c0f7024a 0x6d602a807f0252)) (q (w 0x143c26c81af0535 0x7d445c82b7047a 0x189c14e81ef0eb2 0x7d448141af8cbe) (w 0x136c08b86e1097e 0x1f40da85210b8a 0x6bc02a807700fe 0x197c313829d0c0a)))) (q (q (q (w 0x5ec0d7c29703a6 0x74c0f3821d106e 0x18ec0d781171102 0x246411381f282f7) (w 0x5ee0d7811702f6 0x45c0d7c80d0929 0x1d6c285807d0a42 0x1954060817a836b)) (q (w 0x7542e2819b0f42 0x2ac45c860509d2 0xa6c4168225109e 0x1400581171086) (w 0x5aa055c1b50c76 0x7543ac88ff00fa 0x18ec41682971172 0x2ac0d380ab036a))) (q (q (w 0x45e41784948157 0x12520bdc28b000d 0x1400381a78da6 0x1244339400b8016) (w 0x19741728805036b 0x5740ac850283af 0x88c24a415d82b6 0x7be234849483cf)) (q (w 0x125210ec4610929 0xdd424a422388ca 0x89e1be8494844b 0x125211ec4630929) (w 0x8ac24a424b88e6 0x94e3b684948457 0x125212ac7910929 0x15ac24a42578f32))))) (q (q (q (q (w 0x96e345849484b3 0x1252116c22d0929 0x20fc24a42418482 0x68622e81a084bb) (w 0x1252130c4cb0929 0x200c24a42719192 0x9de428849484e7 0x125213dc3150929)) (q (w 0x1fac24a427d8626 0xa1e47d84948507 0x1252147c6af0929 0x1aec24a41038206) (w 0xa663948494852b 0x1252152c6db0929 0x1e0424a42a98816 0xabe2338494855b))) (q (q (w 0x1252036c06d0929 0x202424a415382a6 0x25e04b8494856b 0x12520ccc1990929) (w 0x12424a419d833a 0x35606a84948093 0x125206fc0df0929 0x84c24a42c18f1a)) (q (w 0x31606284948427 0x1252104c2090929 0x8ec24a4195832a 0xb0e49285788477) (w 0xa5a163c1151125 0x223a165c117020e 0x4c00542d1839a 0xb4c15d82d085a7)))) (q (q (q (w 0x43a169c115058e 0x3c16381cd0cd6 0xb4c06e81a10e32 0xc1c22740dd822a) (w 0x504059410f88a2 0x7e429741a1827a 0x5bc0e0819a858f 0xa3c051827c8337)) (q (w 0x7ca051c22d047e 0x2192116c0790326 0x1792169c7190276 0x5e40bb8173036e) (w 0x58414d849682e7 0xb3c0138075109e 0x8941704161814a 0xb3c0e3832f0f2e))) (q (q (w 0x1bba0bbc173004e 0xb3c0e38179844a 0x5cc0e980a501d6 0x5cc1678178836f) (w 0x170c496858082f3 0x12440d1858685b3 0x842c041a39042 0x18d433285d90cfe)) (q (w 0x227412381a30c46 0x8629284930512 0x63411e82bf0631 0x129c01080070926) (w 0x894170835d06b6 0xb447a82cf016e 0x71c1a7832f036e 0x2940758027005e)))))) (q (q (q (q (q (w 0x1a22010c17303a6 0xd6c25742478d0a 0x3ac0e382cf044a 0x6dc01081d3014a) (w 0x6dc36a42bf82e6 0x150437f839b1216 0x2dc1b788f50042 0x19842d5840285cf)) (q (w 0xbc61d986d485db 0xbb417884050da9 0x6dc07288f505ce 0x29407581c7069e) (w 0x5dc15f802103a6 0x294075802f005a 0x7f4489402183a6 0x18042c086730302))) (q (q (w 0x82072c9330346 0x213c0034021839a 0x5b40b2826081d7 0x68e05282cf109e) (w 0x1d41a583a30f61 0x29425281c70346 0x5e60e981790042 0x10602981330081)) (q (w 0xe6a029c1790da9 0x167c0d1c1c70d7e 0xdbc05b88f501ce 0x6de0e98179014a) (w 0xdbc47a85db123d 0xe841d1825a83fb 0x934283853b03fa 0x14c05b80070432)))) (q (q (q (w 0x36c19285c883fb 0xafe0e98021014a 0x23d407383b50345 0x2dc0fe858d057e) (w 0x14c0e980a506de 0x68c25180b28347 0x21dc29241a383a6 0x155415d85c90a3a)) (q (w 0x2dc28f85cf0d72 0x36c0e980a5059e 0x68c19283a10042 0xbc016817683fb) (w 0x7f405281d301ce 0x18a443a85a082ef 0x188a15fc6070cee 0x1244300859b0306))) (q (q (w 0xd7420782bf1262 0x5cc1a782cf044a 0x27c0bd81208307 0x5c4020873302ae) (w 0x7cc48888890112 0xd2c0c185250392 0xf640298179016e 0xbc010807b005a)) (q (w 0x68c0bb80a501ce 0x74c0fe886507ba 0x1060b3824c805b 0x14240db85fb0a6e) (w 0x2dc2cf839b0a7a 0x23d40bc802106de 0x73401684a703a6 0x31c19280ea805b))))) (q (q (q (q (w 0xb6010802d059e 0x5840b982cf0622 0xb41a640538042 0xb60298021025a) (w 0x44c016802f092d 0x840528053022a 0xb60c684928043 0xf02029c17305c1)) (q (w 0x5cc377407b82e6 0x27e0b987e88113 0x1f92052c1730d19 0x5cc1e740e782e6) (w 0x4860b9853e81d7 0x3a2096c1730621 0x5cc43e40e982e6 0x5de0b9887a82c3))) (q (q (w 0x22ea0bcc1730835 0x5cc13e417b82e6 0x68e0b988e68307 0x1a1a0dbc1730635) (w 0x5cc16641c982e6 0x7f60b9829883e7 0xa0213ec1730549 0x5cc006428182e6)) (q (w 0x35e0b980d6801b 0xd7214cc17310e1 0x5cc04242a582e6 0x3ce0b980f2810b) (w 0x12215fc1731089 0x5cc110404982e6 0x8ee0b9823a8443 0xf0a051c1730145)))) (q (q (q (w 0x644078417382e6 0xbfa0c8c32901de 0x18f2166c7d90042 0x27c16642cf8922) (w 0xb3e167863485c3 0x4b2173c1150925 0x133400342ed864a 0x7c610681f085e3)) (q (w 0x7c2179c3fd0de1 0xd9442341f18312 0x36e06d821e85ff 0x94432880390141) (w 0x138428487c10f5a 0x2c24940a1859e 0x10625f80408607 0x58c08cc1190925))) (q (q (w 0x60c1d580a705f6 0xc1e38d8007039a 0xbec0d282230755 0x2dc2ca41a58fba) (w 0x89e11381e085f7 0x2053c0a7000d 0xb3c16a4001859e 0xc2616784e485ab)) (q (w 0x12ca186c2cf0d59 0xb3c1644311859e 0xf6167803c8593 0x61a01ac2cf0069) (w 0xb3c0ba4187859e 0x646167819082eb 0xb4a08bc10d022d 0xcec05442cf86be))))))) (q (q (q (q (q (q (w 0xb4e22584448153 0x3c15282c502a9 0x14408981090692 0x1cca028c32500ee) (w 0x162c1a4805101a6 0xd24204832500ee 0x1f02028c32500ee 0x4b2069c0c10b62)) (q (w 0xc94007807700a2 0x42600782ec80a3 0x39607280c11041 0x2082089c32504a5) (w 0x724152c2e3060a 0x1a402a800f01ca 0xdbc08988f50212 0xc941f483e50716))) (q (q (w 0x1a6028852503a6 0x14403482a500d9 0x74c47a810900aa 0xfa41f2836f0226) (w 0x42403a889d064a 0x7341f140518232 0x1b604b80a280d3 0x15ba03ac07d0241)) (q (w 0xbc430b40e580be 0x24ec12241098512 0x195c2d080bf0cae 0x48602f82c68227) (w 0xce43768107009d 0x4542f680810682 0xc7c24988350c7e 0x4c417283ff067a)))) (q (q (q (w 0x4ec31481210a4a 0x13e32b83530226 0xfac38982fb0e95 0x124c29c85410806) (w 0xd4c027852b0a52 0x1bb2027c65705ca 0x13c03980790606 0x4ec31481210a4a)) (q (w 0x44c32b83530c7e 0x171c060818e809f 0x181a027c657009e 0x13e249804f0212) (w 0x18bc1cd88af0801 0x1ce28785150dfe 0x3c404780190621 0xd4411c40198072))) (q (q (w 0x2dc128410980c6 0x4861d986b28227 0x14920c7c4891039 0x58c1304025804a) (w 0x7ac29241c982ca 0x98601083a4848b 0x1492038c0710a49 0x84429242a58c1e)) (q (w 0x7ae0be81ea8423 0x6a60d481b3085d 0x69c0d9c0cf0ef9 0x1922162c1cd00a2) (w 0x1c0e682c50212 0x1741eb42c78c6e 0xb1432483510472 0x170c31b8007039a))))) (q (q (q (q (w 0x28c25586790276 0x22c2051c35f016a 0x149408387d102c2 0xb1c00580cf109e) (w 0x18dc0038307031a 0x12ac33c813b0b86 0x2e0e680a30926 0x28e33f83f11271)) (q (w 0x636005808d0ca5 0xe6c07b836f07c5 0x150427086ff0f82 0x3040c684010a96) (w 0xd7c300800b0ca6 0x636051813b0b86 0xffc3bc814507f9 0xdfc1b780f7031a))) (q (q (w 0xe4000853306e2 0xe743d6801f0bb2 0x13843e08099091e 0x150437f839b0a96) (w 0x180406080a30802 0x194c09d85c306be 0x2c329808d0016 0x166c1dd80648003)) (q (w 0x18cc126400b8002 0x1c25582190cf2 0x42cd867d04da 0x2fc00fc35f0c02) (w 0x42cd86010ca6 0xd7c02886490016 0x7c05b82c080cb 0x19402886490016)))) (q (q (q (w 0x2dc1834065894e 0xd44354801f011b 0xf4c13684ab0cf2 0xd7c30083ff0cfa) (w 0x192400580010b36 0x7e253806500a2 0x15940c584990e9d 0x93428385010c5e)) (q (w 0x9b432980bf0cfe 0xd7c30080010b36 0x84a032c0070432 0x82400a8065039a) (w 0x19f400f800b016a 0x226c0d240a3894e 0xc0c0b0801500ca 0x1c05184ab005a))) (q (q (w 0x2c00f84a70cfa 0x59c3d4400b8c6e 0xb6200ac0bb04da 0x6c0c8401f8292) (w 0x3c412784050802 0x136426784bf0a82 0x7c1dd826d09b6 0x19942ec801501fe)) (q (w 0x129c33e800b0a4a 0x18042e180bb0b4e 0x56000859b06be 0x1344261808f0621) (w 0x206c283803900c2 0x175410c8231049a 0x170c05d80150c22 0x9b400585250bb2)))))) (q (q (q (q (q (w 0x19f41dd835f0c02 0x169c000859b094e 0x9da005c5a7026a 0x73405a828f022a) (w 0x194c2e183070306 0x180405b80bf0176 0x56000859b06be 0xc3c19482d51209)) (q (w 0x1d3c24080af015a 0x3c420284010f86 0x1344317856501de 0x86412685070a02) (w 0xeec1368007091e 0x19f400580150037 0x1804000859b094e 0x1492000c66506be))) (q (q (w 0x80c292400b840e 0x7e0e08524802b 0x1492032c5830a49 0x126c00e408f842a) (w 0x7613788a30e02 0x932051c2250569 0x81c0cd40ad84d2 0x56c0ac81e2815f)) (q (w 0x30438287c081df 0xd4c09087ce81e3 0x45638187ac81ff 0x1772090c15f10b5) (w 0x71a0a4c15903ba 0x204c35a8165069e 0x2dc16683ad01ee 0xfd40b9827c82c3)))) (q (q (q (w 0x7cc14a417387e6 0x14920c5c2cd02e6 0x13c2c3418d83d6 0xd440918236809f) (w 0x1d429241238766 0x78405c816280eb 0x1ae03585248323 0x66e03d876b00a5)) (q (w 0xf626280ef0079 0x3be13381ff0571 0xb6c16e83c704f9 0xeb41388190834b) (w 0x73437586b507d6 0x71e18f83428383 0x22a2090c1650241 0x10040db854b00aa))) (q (q (w 0x58403483eb071e 0x2dc16683ad00a2 0x196a0b0c1cd0f42 0x8cc16440018002) (w 0x6040308251049e 0x9840cd40398072 0x1ee02982eb00f6 0x142409280390251)) (q (w 0xcd414a412589c2 0x6f2094c6190642 0xb3434c419b869e 0x2fc00d41b7875a) (w 0x176c0a8859283c7 0x6de0db859e82a3 0x14920f5c1650dad 0x1f42924185830a))))) (q (q (q (q (w 0x64e0c9852480fb 0x14920f9c6d10a49 0x7b4292407980f2 0x7fe106852483db) (w 0x1492101c20f0a49 0x7a429241c5838a 0x1de03b852483d3 0x149203fc07f0a49)) (q (w 0x624292406780ce 0x81e10585248313 0x1492104c8570a49 0x2104292417782ee) (w 0x83644185248417 0x1492107c50d0a49 0x13a42924215910a 0x8de45985248467))) (q (q (w 0x149211cc8a50a49 0x1d4c292417b82f6 0x9864728524849f 0x1492137c8db0a49) (w 0x40c29242718e32 0x7f60fe85248207 0x156213bc89f0a49 0x764156427d83b2)) (q (w 0xab61ac8524851f 0x1492006c00d0a49 0x35c29242b59066 0xa6614c852481af) (w 0x149215cc1d90a45 0x21ac29242c586da 0xa60ec8028858f 0x1492042c1d90109)))) (q (q (q (w 0x204292404b8096 0x16602c85248103 0x149207ec0fd0a49 0x226429240f381e6) (w 0x24604885248593 0x14920ecc1d90441 0x41c29240ab8156 0x2be0578524820f)) (q (w 0x1492110c2cb0a49 0xaec292422d845a 0x37606e85248577 0x1492165c2cf0a49) (w 0x236429241f183e2 0x1be1b2806e859f 0x12c010809f0749 0x212025c07505ee))) (q (q (w 0xb8416682df01aa 0x2161e582cc80eb 0xfe41e682250161 0x7ba058c2bf0496) (w 0x356157816502c6 0x124a027c04f0ced 0x79c24941ef8512 0x69e0d3849283cf)) (q (w 0x124a085c10b0925 0xa4424941118222 0xa3614684928513 0x124a086c10d0925) (w 0xa5c24942918526 0xa5e14d84928527 0x124a14dc4cd0925 0x714249401f803e)))))))) (q (q (q (q (q (q (q (w 0x8ae1158492838b 0x124a145c28b0925 0x7bc08242af8562 0xac60f786e2820b) (w 0x124a0d7c1af0925 0x97424942bf8fa2 0xb563fa849284bb 0x124a106c20d0925)) (q (w 0x245c24942d98f0e 0x5ee0bd849285bf 0x124a01dc1ef0075 0xa0c249426184c2) (w 0x9be13784928507 0xa9a143c2870925 0x25424942a783de 0x9c61388492812b))) (q (q (w 0x124a081c1030925 0x9f424941fd83fa 0xa3e147849284fb 0x124a172c8cd0925) (w 0x35c24942eb8e96 0xbb62f6849281af 0x124a14cc2990925 0x5424942b98572)) (q (w 0x26e0f7809a802b 0x124a0d5c1ab0925 0x25c24940318062 0x6660cc8492812f) (w 0x5d20cec19d0925 0x20b4249417583de 0x2ae055849285e3 0x124a17dc75f0925)))) (q (q (q (w 0x2bc2494107820e 0x8861108492815f 0x124a06ec0dd0925 0x1c4c24942cb8596) (w 0x2860f780a0861f 0x6208bc1170925 0x7bc01c401983de 0x4960f781248073)) (q (w 0x7be18f83eb05c9 0xb7c0e8c1d10019 0x41c0d3822685cb 0x68c3408059044f) (w 0x6660e2801f0332 0xc46248826b0c51 0x1c1448199095d 0x42c0aa4313816a))) (q (q (w 0x19dc1f0857e862b 0xe7c21086210ce6 0x56422981750132 0x138405086ff0e62) (w 0x46c2a585410a8a 0xfac1fe84030dd6 0xcc0e1802107c6 0x4b4190805305de)) (q (w 0x227400380c10512 0x81c41089330daa 0x50c47a81f50362 0x5c03e804b00b2) (w 0x28c0d1828304f2 0x2d418984a704ba 0x5e0e2801f091e 0xce11f828905a1))))) (q (q (q (q (w 0x1eaa025c2070591 0x21540eb83b30246 0x24cc36a865d113a 0x5c01988f51042) (w 0x8e204cc0b5038a 0xa04182848d00aa 0x247c1d6836f047a 0xa243e38709111e)) (q (w 0x1c0eb83510182 0x24cc36a865d113a 0x26412e81a31042 0x71400b803311ea) (w 0x72200bc0b5003e 0x73403682410426 0x25400a83148133 0x9e403e81d105be))) (q (q (w 0x5c0288303005a 0x48e02a818c8143 0x26423b82590171 0x2661208273039a) (w 0x1a43bc811f05e5 0x70205cc1cd0526 0x197444e80bb06a2 0x69c0a9891f0daa)) (q (w 0x28c05c80f70232 0x2084036823f0132 0x28400b80b51266 0x1eb4091825080db) (w 0x2e628484e10182 0x213415b89090561 0x13a091c29d03ea 0x1b54000814b0922)))) (q (q (q (w 0x1a7409180b8825b 0xc7c06640b98432 0x14c429e85e9073e 0x2e606082930172) (w 0xfac37480bd07bd 0x34c37584dd06de 0x4b405c80f70f82 0xd4406087c7123e)) (q (w 0x197444e800703ae 0x23d441089330daa 0x74c00b80a100da 0x9fc0c281aa802f) (w 0x1660ff805880db 0x171433a803f0c99 0x23d408085f50766 0x20843d6889c807f))) (q (q (w 0x15f2050c53d09c2 0x16f432c864300ae 0x23d4050803f0bf6 0x223c019805506de) (w 0x3cc0258059049e 0xa2c0d381e703fa 0x71405a80070512 0x1542ef4033802e)) (q (w 0x74410785bf07aa 0xfe0ff820303ea 0xf9411281db039d 0x50c0b48047057e) (w 0x13fc106872d055a 0x8ac07980e903da 0x2bc019800703ce 0x13c3274033802e)))))) (q (q (q (q (q (w 0x128c00b40578cc6 0xb9200bc1d30066 0xbc414b816300fa 0xa240034033835e) (w 0x286146800680b3 0x6aa04ac0710129 0x7c0f481a304ea 0x1cc36a406d80da)) (q (w 0x2040fa859f0e2e 0x243c0f081a70402 0x8cc0cc80b70042 0x37447a80510066) (w 0x1ce00b82e7016a 0x2cc0a880b70df1 0xdbc03c8081061e 0x37447a888f034e))) (q (q (w 0x12ac06b821905ce 0x1bfc2a086cb1266 0x20840eb836f0732 0xb4485865d04ae) (w 0x37447a8255000e 0x1cc00b82e7016a 0xaea039c1d30daa 0x2be00b80510606)) (q (w 0x86448780ad123d 0x8cc05b8007094e 0x100c2a5850905ce 0x2bc0408237069e) (w 0x208401083e307d6 0x5c17380730466 0x219409882b4815b 0x41c13882cb03ca)))) (q (q (q (w 0x1c18181a70442 0x2be00b82e701ba 0x247c49983b50d55 0x128c05b81d70cba) (w 0x2bc03c8081061e 0x37447a8073015a 0x20636a801705ce 0x714036812b061d)) (q (w 0x1b414d82fa80db 0x5e00b80730102 0x1b6044881700a5 0x1ce1f9822507c5) (w 0x89c16b807d00d9 0x14401980b50132 0x95a019c01700e6 0x5c03981cd016a))) (q (q (w 0x1ce0e2822680db 0xd8203ec2f105c9 0xfdc3d1884d02de 0x12b403e804707ca) (w 0x6bc0b1829705e2 0x88405a8073052e 0xa2c0034073802e 0x17444680868103)) (q (w 0x19740eb8821060a 0x79c0d1804b113a 0x7c447836f000e 0x1b447a80730006) (w 0x53416140038066 0x22740eb822e8097 0x53c122891f00aa 0xb640bb80e90286))))) (q (q (q (q (w 0xa5c178885511ea 0x30407d890e80bb 0xa7402e889d1042 0x215414b82930432) (w 0x1b447a80730006 0x272001c0170066 0xa02ec0f5028e 0x3c4410406d80b2)) (q (w 0x86407e817d113a 0x26447a80a10522 0x2d400180f7014e 0x1f04121407380da) (w 0x12b400b4087824e 0x1f34025891e8113 0x20840eb82310a6a 0x23d442a865d1266))) (q (q (w 0x276188873c8097 0x28414882190095 0x264036808901ee 0x5c0018073016a) (w 0x79c079404b913a 0x12c036800704de 0x129400b40038006 0x1be2001c0030097)) (q (w 0x75c48f80e3017e 0x1c10c88551042 0x23d400b813d0342 0xc173803301ba) (w 0x85a001c1d30096 0x223a00bc299055e 0x69c012808f0446 0x960038003038a)))) (q (q (q (w 0x11c16c8823095d 0x7b40c9815f00fa 0xa4c0ea81af0006 0x11c2064033804a) (w 0x6a410e802b01aa 0xcc074820b0122 0x1f400381e7035e 0x5ea012c003004a)) (q (w 0x41a019c2cf057a 0xac022404b8606 0x22c22d406d83e2 0x69c03681fc80e7) (w 0x1c0e280030516 0xa940aa4089804a 0xabc0f68193034e 0xbc414b80e901e6))) (q (q (w 0x12a404482c50526 0x22600180250956 0x7ac001408b80b2 0x2460448119014e) (w 0xfa050c45703e5 0x464137816d02d6 0xc16380f7014e 0xcc0748290807f)) (q (w 0xc167819d002a 0x22743cd8820802b 0x17402a80b30492 0xb741488219095e) (w 0x63c22081d50752 0x6a421788c3050a 0x9c015802302e2 0x23c27f856300d6))))))) (q (q (q (q (q (q (w 0x22404880050326 0x56001808b002a 0x22c00a803f0155 0x22c13740238112) (w 0xb400640278112 0x9c108800b0106 0x22c0018015058a 0x282005c0230112)) (q (w 0x64c27f85630056 0x540058003000a 0x2e0e980890116 0x3604a807103a1) (w 0xbe44478223000d 0x68c13b80650096 0xc005801f038a 0x123412986d8802b))) (q (q (w 0x19421f8215043a 0xa4c253801704ee 0x69c03b8067008e 0x554001807d052e) (w 0x129c25281a700ce 0x5403e82970016 0x1940ea88c2802f 0x64c01587db03da)) (q (w 0x54149807d002e 0x16400ac0030016 0x69c08e8290802f 0x2c25381d10086) (w 0x40a011c003058e 0x340118155055e 0x2c25384a5058e 0x3600b80150006)))) (q (q (q (w 0x3a402181890ac5 0xc1598291034e 0x98408c82088047 0x9bc10281d50106) (w 0x2c25381050046 0x8e0068017002a 0x1cc428784530665 0x2272013c4dd09b2)) (q (w 0x23d40858027010e 0x15ec21984890752 0x7d4015806b03e6 0x140c984ff0ac6) (w 0x3dc00b800d0046 0x2c25384a5002a 0x2c251802d0006 0x164116400583a6))) (q (q (w 0x94088810d03d6 0x4ba005c0050006 0x882006c079005e 0x68c032800d0102) (w 0x7c00280030016 0x35c0b1400b805a 0x8b417881af052e 0xb9c00280030016)) (q (w 0x1cc08b400b800a 0xbf408382db0f2e 0x7fc022806d00fe 0x68c0c481f1087a) (w 0x1400180dd003e 0x4340d7400d8016 0x35c006822d0392 0x2c2518003000a))))) (q (q (q (q (w 0x12d401d4003805a 0xd941a540058396 0x142db400b80aa 0x160fd80ef03ba) (w 0x360ad81490b99 0x216c3fc81ad03b1 0x23c437d8234802b 0x104c3618668802f)) (q (w 0x6e416a401f8822 0x13142db81df053a 0x1f7c07240238d3a 0x198c123864f0b0e) (w 0xae0b384f0804b 0x1c48f82190bcd 0xc32e80631042 0xce0e9889d121e))) (q (q (w 0x8fc0c182190225 0xb9c018403b85ce 0xfe1f582ec8063 0x196433086970551) (w 0x10e00185fb10d2 0x5e412587fb0dc9 0x9ec3bc805307d6 0x73412981a500d2)) (q (w 0x1b54499800305ce 0x11632e8033121e 0x134179811f05a9 0x94c03482d10ef2) (w 0x11406282e7039a 0x2fc01540458066 0x12e2cb85fb008f 0x1cc4300876f0c0d)))) (q (q (q (w 0x6f40cf854504d2 0x247c1a881fb076a 0x243c49986d50cba 0x11602288f50006) (w 0x149c174831f05d9 0xcb41c1830b0612 0x1ee4365851707d6 0x7ec1cb83510dca)) (q (w 0x1454317850f0a52 0x1b1c2898731003e 0x166046802a809b 0x17600185970bf6) (w 0x1342c980590bed 0x243c019841f00ba 0x24cc02280b30006 0xec0c0804c80b3))) (q (q (w 0x2d402180d91042 0x143c288850100b2 0x243c01989330d8e 0xee02280b30006) (w 0x67c2c980470bed 0x23d42cf89330096 0xc02280b30076 0xb5201dc4a3121e)) (q (w 0x2dc3aa81bf053a 0x1c18382190e22 0xb540df82d08087 0x10c410404585ce) (w 0x243c01d80b30087 0x146c17540478066 0xb40cb8273008a 0x11c05a8045800e)))))) (q (q (q (q (q (w 0x92023c03b0066 0x6c18f85ad0266 0x7405f866f06d2 0x167c36a8855123e) (w 0x23d448782e70006 0x208401980470076 0x161c27b847c803b 0xb5424885050372)) (q (w 0x2fc14e8727049a 0x9632e891f1236 0x1a201dc4a50039 0x59c012404782e6) (w 0x23d401d80b3121e 0xc019813f026e 0xaa012c821003a 0x20844998183016e))) (q (q (w 0xc4878025123e 0x74254803305ce 0x58430e401d83a6 0x65409040258b6a) (w 0xfac014834b050e 0x18bc2028401069e 0x94363805d0a2a 0xbd400180151266)) (q (w 0x4405982cd075a 0x1a012c01d0676 0x5842be82ff034e 0xcec008801511e6) (w 0x1e8405b80510006 0x4a41704015839a 0xac4994029803a 0xee48f80030067)))) (q (q (q (w 0xcec008804b9042 0x440148249121e 0xa6251801d0676 0xc841a380a50529) (w 0x69c04f82f7032a 0x73404b823f01c2 0x136028833b0022 0x134124804b121d)) (q (w 0x7419d8011016a 0x92014c4a30052 0xa4059818b002a 0x243c00e833b0022) (w 0xd3c4078858802b 0x1c5c02a87350952 0x69c28885430bce 0x247c00380410432))) (q (q (w 0x44001803b10aa 0x23d412488210676 0xa40598051002a 0x243c00e833b0022) (w 0x2d404c4015913a 0x440148015004b 0x26a025c01d0676 0x7dc35185390772)) (q (w 0x1cac26d817f0c8a 0x1363d6860b022a 0x1b54317819b0695 0x1c1c254850705c6) (w 0xee410c80550fae 0x215448f8007009a 0xcec00880030076 0x12c47a82491042))))) (q (q (q (q (w 0xa400a890f0166 0x227400e833b0022 0xc05f8032802b 0x23d4251890f123e) (w 0x54410800300ea 0xa600e833b0022 0xce19d80110085 0x1da44998455085d)) (q (w 0x724015886d05f2 0xc0c1738051017e 0x23d4001891f005a 0x2cc410890f0066) (w 0xcec00880150052 0x13c44994029803a 0x2dc015c821123e 0xa3c13e821f0432))) (q (q (w 0xcec00882e700a2 0x5448784a30006 0x36c0d3402d803a 0xce00382e700a2) (w 0x1d7425480e702ad 0xbc01582eb00de 0x23d410f80bf0042 0x14404c8219034e)) (q (w 0xc48f800705ce 0xcec008802d002a 0xa405a890f003a 0x7419d80111042) (w 0x19da00ac4a70023 0x8a448f401d836a 0xc0318855000e 0x441af80151042)))) (q (q (q (w 0x62010c89d0cba 0x6c26d850709a2 0x10440d824d0f52 0x86405d866f0bc6) (w 0x247c36a849104da 0x6dc0008855000e 0x4425384ad083e 0xd7c410889d0042)) (q (w 0xd7c01240198022 0x5400c80110043 0x1ac4443893c804b 0x7400081810922) (w 0x9447a8855123e 0x5400c80110006 0xa62548932804b 0x740c086b1086a))) (q (q (w 0x8447a8855123e 0x640088003004a 0x441af8821002a 0x19bc00d85ac8033) (w 0x2dc48f86d510aa 0x5400c8135060e 0x6e00880010922 0x215433781e30b59)) (q (w 0x124447a891f0cc6 0x6c05a40218002 0x540108033008a 0x4400c813506be) (w 0x208400880190282 0xc72008c01106be 0x193a00ac61b0b46 0x97c0fd85a50792))))))))) (q (q (q (q (q (q (w 0x228c10d4015802a 0x72c04940198766 0x8601c87c08037 0x123c00184d90a02) (w 0x1b9c18040258182 0x130c010402b87e2 0xc27a84f9097e 0x1a2010c0c1091e)) (q (w 0x23d2016c10b0476 0xbe05b80c10306 0x24cc32e81090005 0xce0088085039a) (w 0x1ff401382650035 0x23c40ae860b0dc2 0x19741d8806306a2 0x1c10c80c1002a))) (q (q (w 0x160200ac93303f6 0xac061834f11fa 0x6e33f85a70e4e 0x110c013c55d021d) (w 0x1ff401e82650396 0x7ec060860b0dc2 0x18bc25e81868057 0x14541338265088e)) (q (w 0x30415b87550982 0x61c2a382d28073 0x99c24684bd0866 0xa7c15086f504c6) (w 0x3ac029824b0072 0xcbc2c3834f06c6 0xac02a805b0e6a 0x124433785e30b5a)))) (q (q (q (w 0x1440d382f90036 0x24cc10c81fb002a 0x107c23c8011000e 0xcc47a80c10006) (w 0xda00ac4a30daa 0x6e031831d03de 0x15402d80b10b0d 0x19fc33785e30056)) (q (w 0xc20f84790022 0xae00382191266 0xf4151849f004d 0x1602013c1fb0dc2) (w 0x9c02a805b0162 0xac24885d90cca 0x1bd4132801b0cba 0x1c499821903f6))) (q (q (w 0xc20f84790022 0x23d4085802f0daa 0x562518015005a 0x64415f833107f9) (w 0x440a981cd04f2 0xa9a00dc3030146 0x6ec24887c101f2 0x1426185b7061a)) (q (w 0x7c287800d0d82 0x18401280210a0e 0x49436e82510aba 0x99400d88f50182) (w 0x6040fd80d104ce 0x1c00e89330432 0x5400180b5091e 0x1ec301865c804f))))) (q (q (q (q (w 0x94c3bc82e3063e 0x441e581cd04b6 0xae05a80a30006 0x16dc0dd8491054d) (w 0x143c00686c1000a 0x9940128021003e 0x34436e855d04ce 0x8640c0812503f6)) (q (w 0x123c003801d1266 0xbc01588f50006 0x54013811b0216 0x2274410890f0946) (w 0x8640fd86f4800b 0x2154003893304d6 0xb8c0e3840c801b 0x9440be842f085a))) (q (q (w 0x136c26e84bf0dd2 0x46413d821911e2 0x33c0b082790cba 0xc1838099016e) (w 0x5618180070022 0x203a00fc09d10a9 0x150c171865d0e6e 0x104383805500c6)) (q (w 0x3041d9801f0c16 0x1b5410c801511ea 0x140018855000e 0xb8c00540159042) (w 0x1c1c305864f0b0e 0x86400b801911e6 0x7400f800d0766 0x30442a80070daa)))) (q (q (q (w 0x23d44108003121e 0x1400a80b50132 0x9e2002c1d3113a 0x4402380df0232) (w 0x1244393400b8606 0x1ed4479814710ba 0x7c00588f50182 0x440768003094a)) (q (w 0x20840038219000a 0x1294002400b921e 0x7c0688028801b 0x2c00e8181001a) (w 0x140018821121e 0x74c44e80070432 0x100c18f803e800b 0x8c298854b0152))) (q (q (w 0x1e1ab805f03f6 0x9e4005c0c7043d 0x1832006c2e700a2 0x197409c86d5000e) (w 0xc4878933001a 0x128c18180050022 0x440658048800f 0x7e401a8750802b)) (q (w 0x4c42d681390c1a 0x5447a80190cde 0x3442a865d003e 0xc0c36a8821121e) (w 0x440768003000e 0x2c1474007800a 0x4e4008400b80a2 0xb9c005400d800a)))))) (q (q (q (q (w 0xb02005c0110006 0x1400880cb0796 0x1c9c0fc86a0802b 0x2084306818100be) (w 0x243c00e865d0922 0x1c00a80570006 0x140088131001a 0x13c00c88f4802b)) (q (w 0x243c0228821003e 0x2d442a865d0daa 0x340038005002a 0x4409e80050016) (w 0x3240184007800a 0x160088005000e 0x1e002814b0021 0x23c2005c4a70009))) (q (q (w 0x2084306802f0556 0xc44e865d1266 0x59408c800506be 0x440e680990d4a) (w 0xc15c800106be 0x1425580070af6 0x30407f400d8016 0x1b5441088550c1a)) (q (w 0xd7c47a889d0cba 0x1c005800d000a 0x215406080168017 0x7432e86d51042) (w 0x141af8003113a 0x6c2488056801b 0x2d40038011028a 0x5600280010016)))) (q (q (q (w 0x5404c800d11e9 0x141af800b016a 0x2e00280110276 0xa3c11f80a702c9) (w 0x7340d98003034e 0x1eb2006c0510022 0x208402d83570556 0x1b54306889d1266)) (q (w 0x4003835f0006 0x2c00688f5000a 0x4409d80050956 0x44002814f000a) (w 0x2001c0090003 0x4c0004005801e 0x2800304f2 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h80 h95 h109 h117 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574537 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1202,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z4045 u117 117)⟩,⟨Z347,Z1436,(R (R Z3096 u59 59) u64 64),Z4163⟩,⟨(R Z643 u45 45),Z1796,Z3572,(R Z643 u45 45)⟩,⟨Z935,(R u34 Z2122 34),(R Z3913 u117 117),Z935⟩⟩,⟨⟨(R u1 Z102 1),Z1265,Z2604,Z4073⟩,⟨(R u65 Z443 65),Z1514,(R u61 Z3187 61),(R u65 Z443 65)⟩,⟨Z722,(R u109 Z1880 109),Z3639,Z722⟩,⟨(R u18 Z973 18),Z2200,(R Z3939 u126 126),(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1323 82),Z2699,Z4103⟩,⟨Z531,(R u128 Z1650 128),Z3335,Z531⟩,⟨(R u80 Z813 80),(R (R Z1983 u47 47) u55 55),Z3758,(R u80 Z813 80)⟩,⟨Z1051,Z2253,Z3975,Z1051⟩⟩,⟨⟨Z317,(R (R Z1393 u95 95) u123 123),Z2947,Z4139⟩,⟨Z559,(R u98 (R Z1745 u66 66) 98),Z3467,Z559⟩,⟨(R u82 (R u65 Z862 65) 82),Z2043,Z3848,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R u109 Z2324 109) u111 111),Z4014,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1213,(R u128 (R u80 Z2481 80) 128),Z4052⟩,⟨(R u80 Z399 80),Z1447,(R u128 Z3114 128),(R Z4167 u126 126)⟩,⟨(R u109 Z653 109),(R u34 Z1812 34),Z3579,(R u109 Z653 109)⟩,⟨Z950,(R u98 Z2145 98),Z3919,Z950⟩⟩,⟨⟨(R u65 Z126 65),Z1277,Z2636,(R Z4078 u126 126)⟩,⟨(R u65 Z450 65),Z1527,(R u128 (R u127 Z3298 127) 128),(R u65 Z450 65)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z1916 34),Z3680,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z997 82),(R (R Z2221 u111 111) u123 123),Z3957,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1341,(R (R Z2804 u117 117) u126 126),(R Z4109 u117 117)⟩,⟨Z544,(R u34 (R u1 Z1668 1) 34),Z3359,Z544⟩,⟨(R u80 Z817 80),(R (R Z2008 u111 111) u119 119),Z3763,(R u80 Z817 80)⟩,⟨(R Z1074 u117 117),Z2258,Z3984,(R Z1074 u117 117)⟩⟩,⟨⟨Z330,Z1400,(R (R Z2960 u123 123) u125 125),Z4145⟩,⟨Z563,Z1770,Z3496,Z563⟩,⟨(R u82 Z901 82),Z2056,Z3861,(R u82 Z901 82)⟩,⟨Z1167,(R (R (R u109 Z2328 109) u111 111) u125 125),Z4019,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1218,(R u34 (R u18 Z2557 18) 34),(R Z4060 u117 117)⟩,⟨(R u1 Z414 1),Z1490,(R u63 (R u61 Z3126 61) 63),(R u1 Z414 1)⟩,⟨Z658,(R u98 Z1826 98),Z3616,Z658⟩,⟨Z961,(R u98 Z2157 98),Z3927,Z961⟩⟩,⟨⟨(R u65 Z130 65),Z1288,(R (R Z2646 u119 119) u123 123),Z4090⟩,⟨Z498,Z1534,Z3317,Z498⟩,⟨(R u80 Z804 80),(R u98 Z1936 98),Z3688,(R u80 Z804 80)⟩,⟨(R u82 Z1008 82),Z2228,Z3964,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1367 u31 31) u59 59),(R (R Z2883 u55 55) u64 64),Z4115⟩,⟨Z548,(R u98 (R u65 Z1695 65) 98),Z3437,Z548⟩,⟨(R u80 Z823 80),Z2019,Z3799,(R u80 Z823 80)⟩,⟨(R u82 Z1107 82),Z2271,Z3992,(R u82 Z1107 82)⟩⟩,⟨⟨Z336,Z1421,Z2990,(R Z4152 u126 126)⟩,⟨(R Z590 u16 16),Z1780,Z3517,(R Z590 u16 16)⟩,⟨(R u82 Z907 82),(R Z2089 u45 45),Z3897,(R u82 Z907 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2345,(R Z4033 u126 126),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1235,(R u98 (R u82 Z2583 82) 98),Z4066⟩,⟨(R u1 Z424 1),(R Z1498 u125 125),(R u61 Z3183 61),(R u1 Z424 1)⟩,⟨(R u109 Z664 109),(R u98 Z1836 98),Z3620,(R u109 Z664 109)⟩,⟨Z966,(R (R Z2191 u47 47) u59 59),Z3934,Z966⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1303 18),Z2671,Z4096⟩,⟨Z513,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3325,Z513⟩,⟨(R u80 Z808 80),(R u98 Z1949 98),Z3719,(R u80 Z808 80)⟩,⟨Z1023,Z2233,Z3969,Z1023⟩⟩,⟨⟨Z305,Z1381,(R u128 Z2905 128),Z4135⟩,⟨Z555,(R u98 Z1732 98),Z3460,Z555⟩,⟨(R u18 (R u1 Z833 1) 18),Z2039,Z3830,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1129,(R u109 Z2307 109),(R Z4007 u117 117),Z1129⟩⟩,⟨⟨Z343,Z1426,Z3071,(R Z4158 u117 117)⟩,⟨Z619,Z1791,Z3542,Z619⟩,⟨(R u82 Z914 82),(R u109 Z2103 109),Z3903,(R u82 Z914 82)⟩,⟨Z1190,(R u109 Z2362 109),Z4039,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1210,(R (R (R Z2459 u16 16) u47 47) u64 64),Z4046⟩,⟨Z348,Z1440,(R u128 Z3108 128),(R Z4164 u126 126)⟩,⟨Z650,(R u34 Z1802 34),Z3575,Z650⟩,⟨Z940,(R u34 Z2128 34),Z3914,Z940⟩⟩,⟨⟨(R u65 Z115 65),Z1268,(R (R Z2616 u55 55) u59 59),(R Z4074 u117 117)⟩,⟨(R u65 Z446 65),Z1515,(R u128 (R u127 Z3295 127) 128),(R u65 Z446 65)⟩,⟨Z735,(R u109 Z1887 109),Z3641,Z735⟩,⟨(R u18 Z981 18),Z2211,Z3946,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1325 82),(R u61 Z2709 61),Z4105⟩,⟨Z539,(R u128 (R u80 Z1651 80) 128),Z3337,Z539⟩,⟨(R u80 Z814 80),(R (R Z1984 u47 47) u55 55),Z3760,(R u80 Z814 80)⟩,⟨Z1057,Z2254,(R Z3976 u117 117),Z1057⟩⟩,⟨⟨Z320,Z1394,Z2948,(R Z4140 u126 126)⟩,⟨Z560,Z1746,Z3488,Z560⟩,⟨(R u82 (R u65 Z864 65) 82),Z2044,Z3854,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z4015 u126 126),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1214,Z2488,Z4053⟩,⟨Z402,Z1478,(R u128 Z3115 128),Z402⟩,⟨(R u109 Z654 109),(R u34 Z1813 34),Z3602,(R u109 Z654 109)⟩,⟨Z951,(R u98 Z2148 98),Z3921,Z951⟩⟩,⟨⟨(R u65 Z127 65),Z1280,(R (R Z2641 u119 119) u123 123),Z4080⟩,⟨(R u65 Z452 65),Z1528,(R u128 (R u127 Z3299 127) 128),(R u65 Z452 65)⟩,⟨(R u80 Z751 80),(R u34 Z1917 34),Z3683,(R u80 Z751 80)⟩,⟨(R u82 Z998 82),(R (R Z2222 u111 111) u123 123),Z3959,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1363 u31 31) u59 59),Z2859,Z4110⟩,⟨Z545,(R u98 (R u65 Z1689 65) 98),Z3385,Z545⟩,⟨(R u80 Z820 80),(R (R Z2009 u111 111) u119 119),Z3764,(R u80 Z820 80)⟩,⟨(R u18 Z1081 18),Z2259,Z3986,(R u18 Z1081 18)⟩⟩,⟨⟨Z332,Z1401,(R (R Z2961 u123 123) u125 125),Z4148⟩,⟨Z564,Z1777,Z3500,Z564⟩,⟨(R u82 Z902 82),Z2057,Z3866,(R u82 Z902 82)⟩,⟨(R Z1176 u95 95),Z2329,Z4025,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1225,(R u34 (R u18 Z2560 18) 34),Z4061⟩,⟨(R u1 Z417 1),(R (R Z1495 u95 95) u125 125),(R u63 (R u61 Z3128 61) 63),(R u1 Z417 1)⟩,⟨(R u109 Z659 109),(R u98 Z1827 98),Z3617,(R u109 Z659 109)⟩,⟨Z962,(R u98 Z2160 98),Z3928,Z962⟩⟩,⟨⟨Z139,(R u18 Z1290 18),Z2647,Z4092⟩,⟨(R Z509 u66 66),(R Z1552 u126 126),Z3321,(R Z509 u66 66)⟩,⟨(R u80 Z805 80),(R u98 Z1938 98),Z3703,(R u80 Z805 80)⟩,⟨(R u82 Z1009 82),Z2229,Z3965,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1369,(R (R Z2884 u55 55) u64 64),(R Z4119 u117 117)⟩,⟨Z550,(R u34 Z1720 34),Z3439,Z550⟩,⟨(R u80 Z826 80),Z2020,Z3800,(R u80 Z826 80)⟩,⟨(R u82 Z1108 82),Z2272,Z3994,(R u82 Z1108 82)⟩⟩,⟨⟨Z340,Z1423,Z2994,(R Z4153 u117 117)⟩,⟨(R u80 Z598 80),Z1782,Z3536,(R u80 Z598 80)⟩,⟨(R u82 Z909 82),Z2093,Z3900,(R u82 Z909 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u109 Z2356 109),Z4035,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1260,(R u98 (R u82 Z2586 82) 98),Z4067⟩,⟨(R u1 Z426 1),(R (R Z1499 u95 95) u125 125),(R u61 Z3184 61),(R u1 Z426 1)⟩,⟨Z671,(R u98 Z1837 98),Z3632,Z671⟩,⟨Z967,(R (R Z2193 u47 47) u59 59),(R Z3935 u117 117),Z967⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1316 82),Z2678,Z4100⟩,⟨Z518,(R u128 Z1645 128),Z3327,Z518⟩,⟨(R u80 Z809 80),Z1958,Z3722,(R u80 Z809 80)⟩,⟨Z1027,Z2242,Z3970,Z1027⟩⟩,⟨⟨Z308,(R (R Z1389 u95 95) u123 123),(R Z2908 u119 119),(R Z4136 u117 117)⟩,⟨Z556,(R u98 Z1735 98),Z3463,Z556⟩,⟨(R u18 (R u1 Z836 1) 18),Z2040,Z3831,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1135,(R u109 Z2309 109),(R Z4008 u117 117),Z1135⟩⟩,⟨⟨Z344,Z1427,(R (R Z3092 u59 59) u64 64),(R Z4159 u117 117)⟩,⟨Z620,Z1792,Z3543,Z620⟩,⟨(R u82 (R Z916 u66 66) 82),Z2106,Z3906,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1191,(R u109 Z2364 109),Z4041,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1211,(R (R (R Z2460 u16 16) u47 47) u64 64),Z4048⟩,⟨Z353,Z1442,(R u128 Z3109 128),Z4165⟩,⟨(R u109 Z651 109),(R u34 Z1803 34),Z3577,(R u109 Z651 109)⟩,⟨Z948,(R u34 Z2131 34),Z3916,Z948⟩⟩,⟨⟨(R u65 Z116 65),Z1273,Z2623,Z4075⟩,⟨(R u65 Z447 65),Z1516,(R u128 (R u127 Z3296 127) 128),(R u65 Z447 65)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u109 Z1893 109),Z3642,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z983 18),(R (R Z2217 u111 111) u123 123),Z3949,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1329 82),Z2755,Z4107⟩,⟨Z541,(R u128 (R u80 Z1652 80) 128),Z3339,Z541⟩,⟨(R u80 Z815 80),(R (R Z2005 u111 111) u119 119),Z3761,(R u80 Z815 80)⟩,⟨Z1063,Z2256,Z3979,Z1063⟩⟩,⟨⟨Z323,Z1395,Z2958,(R Z4143 u117 117)⟩,⟨Z561,Z1763,Z3489,Z561⟩,⟨(R u82 (R u65 Z866 65) 82),Z2047,Z3858,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1158,(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z4016 u126 126),Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1215,(R Z2537 u117 117),Z4054⟩,⟨Z406,Z1479,(R Z3121 u123 123),Z406⟩,⟨Z656,(R u34 Z1814 34),Z3613,Z656⟩,⟨Z952,(R u98 Z2151 98),Z3923,Z952⟩⟩,⟨⟨(R u65 Z128 65),Z1282,(R (R Z2642 u119 119) u123 123),Z4081⟩,⟨Z471,Z1529,(R u128 (R u127 Z3300 127) 128),Z471⟩,⟨Z761,(R u34 Z1922 34),Z3684,Z761⟩,⟨(R u82 Z1000 82),Z2223,(R Z3960 u126 126),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1364 u31 31) u59 59),(R (R Z2880 u55 55) u64 64),Z4112⟩,⟨Z546,(R u98 (R u65 Z1692 65) 98),Z3395,Z546⟩,⟨(R u80 Z821 80),(R (R Z2010 u111 111) u119 119),Z3787,(R u80 Z821 80)⟩,⟨(R u18 Z1087 18),Z2265,Z3987,(R u18 Z1087 18)⟩⟩,⟨⟨Z333,Z1404,(R (R Z2964 u123 123) u125 125),Z4150⟩,⟨Z565,Z1778,Z3505,Z565⟩,⟨(R u82 Z903 82),Z2063,Z3868,(R u82 Z903 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2342,(R Z4029 u117 117),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1230,(R u34 (R u18 Z2561 18) 34),Z4063⟩,⟨(R u1 Z421 1),(R (R Z1496 u95 95) u125 125),(R u63 (R u61 Z3135 61) 63),(R u1 Z421 1)⟩,⟨(R u109 Z660 109),(R u98 Z1828 98),Z3618,(R u109 Z660 109)⟩,⟨Z963,Z2166,Z3929,Z963⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1297 18),Z2652,(R Z4093 u117 117)⟩,⟨(R Z510 u66 66),(R (R (R Z1629 u16 16) u31 31) u64 64),Z3323,(R Z510 u66 66)⟩,⟨(R u80 Z806 80),(R u98 Z1942 98),Z3706,(R u80 Z806 80)⟩,⟨(R u82 Z1011 82),Z2230,Z3966,(R u82 Z1011 82)⟩⟩,⟨⟨Z300,Z1370,(R u128 Z2902 128),Z4122⟩,⟨Z551,(R u34 (R Z1729 u2 2) 34),Z3445,Z551⟩,⟨(R u80 Z827 80),Z2021,Z3823,(R u80 Z827 80)⟩,⟨(R u82 Z1113 82),Z2274,Z3996,(R u82 Z1113 82)⟩⟩,⟨⟨Z341,Z1424,Z2995,Z4156⟩,⟨Z615,Z1789,Z3539,Z615⟩,⟨(R u82 Z910 82),(R u109 Z2096 109),Z3901,(R u82 Z910 82)⟩,⟨Z1182,(R u109 Z2357 109),Z4037,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1262,(R u98 (R u82 Z2587 82) 98),Z4070⟩,⟨(R u65 Z440 65),Z1500,(R u61 Z3185 61),(R u65 Z440 65)⟩,⟨(R u80 Z700 80),(R u98 Z1839 98),Z3633,(R u80 Z700 80)⟩,⟨(R u18 Z971 18),(R (R Z2195 u47 47) u59 59),Z3936,(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1319 82),Z2680,(R Z4101 u126 126)⟩,⟨Z519,(R u128 Z1647 128),Z3328,Z519⟩,⟨(R u80 Z810 80),(R (R Z1979 u47 47) u55 55),Z3724,(R u80 Z810 80)⟩,⟨Z1038,Z2250,Z3972,Z1038⟩⟩,⟨⟨Z309,(R (R Z1390 u95 95) u123 123),Z2912,Z4137⟩,⟨Z557,(R u98 Z1736 98),Z3464,Z557⟩,⟨(R u18 (R u1 Z838 1) 18),Z2041,Z3832,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u109 Z2320 109),Z4009,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z345,Z1428,(R (R Z3093 u59 59) u64 64),(R Z4160 u117 117)⟩,⟨Z621,Z1794,Z3559,Z621⟩,⟨Z917,(R u109 Z2109 109),Z3909,Z917⟩,⟨Z1192,(R Z2381 u126 126),Z4043,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1212,(R u128 (R u80 Z2477 80) 128),(R Z4049 u126 126)⟩,⟨(R Z378 u16 16),Z1446,(R u128 Z3110 128),(R Z4166 u126 126)⟩,⟨Z652,(R u34 Z1811 34),Z3578,Z652⟩,⟨Z949,(R u34 Z2135 34),(R Z3917 u126 126),Z949⟩⟩,⟨⟨(R u65 Z125 65),Z1274,Z2624,Z4077⟩,⟨(R u65 Z449 65),Z1525,(R u128 (R u127 Z3297 127) 128),(R u65 Z449 65)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z1901 u117 117),Z3644,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z985 18),(R (R Z2219 u111 111) u123 123),(R Z3956 u117 117),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1332 82),Z2757,Z4108⟩,⟨Z543,(R u34 (R u1 Z1663 1) 34),Z3341,Z543⟩,⟨(R u80 Z816 80),(R Z2006 u111 111),Z3762,(R u80 Z816 80)⟩,⟨(R Z1072 u117 117),Z2257,(R Z3980 u126 126),(R Z1072 u117 117)⟩⟩,⟨⟨Z329,Z1399,(R (R Z2959 u123 123) u125 125),(R Z4144 u117 117)⟩,⟨Z562,Z1769,Z3493,Z562⟩,⟨(R u18 (R Z900 u2 2) 18),Z2053,Z3860,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1161,(R (R u109 Z2327 109) u125 125),Z4017,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1217,(R Z2539 u117 117),Z4056⟩,⟨(R u1 Z411 1),Z1481,(R u63 (R u61 Z3125 61) 63),(R u1 Z411 1)⟩,⟨(R u109 Z657 109),(R u34 Z1815 34),Z3614,(R u109 Z657 109)⟩,⟨Z960,(R u98 Z2154 98),Z3925,Z960⟩⟩,⟨⟨(R u65 Z129 65),Z1285,(R (R Z2645 u119 119) u123 123),Z4082⟩,⟨Z472,Z1532,(R u128 (R Z3316 u126 126) 128),Z472⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1932 98),Z3686,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1007 82),Z2224,Z3962,(R u82 Z1007 82)⟩⟩,⟨⟨Z244,(R (R Z1366 u31 31) u59 59),(R (R Z2881 u55 55) u64 64),(R Z4113 u126 126)⟩,⟨Z547,(R u98 (R u65 Z1694 65) 98),Z3434,Z547⟩,⟨(R u80 Z822 80),Z2011,Z3794,(R u80 Z822 80)⟩,⟨(R u82 Z1103 82),Z2269,Z3988,(R u82 Z1103 82)⟩⟩,⟨⟨Z335,Z1413,Z2965,(R Z4151 u126 126)⟩,⟨(R Z588 u16 16),Z1779,Z3506,(R Z588 u16 16)⟩,⟨(R u82 Z906 82),Z2064,Z3881,(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2344,Z4030,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1234,(R u98 (R u82 Z2577 82) 98),(R Z4064 u126 126)⟩,⟨(R u1 Z423 1),(R (R Z1497 u95 95) u125 125),(R u63 (R u61 Z3139 61) 63),(R u1 Z423 1)⟩,⟨(R u109 Z663 109),(R u98 Z1829 98),Z3619,(R u109 Z663 109)⟩,⟨Z964,Z2170,Z3931,Z964⟩⟩,⟨⟨Z186,(R u18 Z1299 18),Z2670,(R Z4094 u117 117)⟩,⟨Z512,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3324,Z512⟩,⟨(R u80 Z807 80),(R u98 Z1948 98),Z3716,(R u80 Z807 80)⟩,⟨Z1021,Z2231,Z3968,Z1021⟩⟩,⟨⟨Z302,Z1375,(R u128 Z2903 128),(R Z4123 u126 126)⟩,⟨Z554,(R u98 Z1731 98),Z3449,Z554⟩,⟨(R u80 Z829 80),Z2031,Z3829,(R u80 Z829 80)⟩,⟨(R u82 Z1120 82),Z2275,Z4006,(R u82 Z1120 82)⟩⟩,⟨⟨Z342,Z1425,(R Z3017 u126 126),(R Z4157 u126 126)⟩,⟨Z618,Z1790,Z3540,Z618⟩,⟨(R u82 Z912 82),(R u109 Z2102 109),Z3902,(R u82 Z912 82)⟩,⟨Z1184,(R u109 Z2359 109),Z4038,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1264,Z2594,Z4072⟩,⟨(R u65 Z441 65),Z1512,(R u61 Z3186 61),(R u65 Z441 65)⟩,⟨(R u80 Z713 80),Z1852,Z3637,(R u80 Z713 80)⟩,⟨(R u18 Z972 18),(R (R Z2196 u47 47) u59 59),Z3938,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1322 82),Z2682,(R Z4102 u126 126)⟩,⟨Z522,(R u128 (R u80 Z1648 80) 128),Z3333,Z522⟩,⟨(R u80 Z812 80),(R (R Z1982 u47 47) u55 55),Z3756,(R u80 Z812 80)⟩,⟨Z1048,Z2252,Z3974,Z1048⟩⟩,⟨⟨Z310,(R (R Z1392 u95 95) u123 123),(R u61 Z2919 61),Z4138⟩,⟨Z558,(R u98 Z1739 98),Z3465,Z558⟩,⟨(R u82 (R u65 Z859 65) 82),Z2042,Z3847,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R u109 Z2323 109) u111 111) u125 125),Z4010,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z346,Z1429,(R (R Z3094 u59 59) u64 64),(R (R Z4161 u117 117) u126 126)⟩,⟨Z632,Z1795,Z3560,Z632⟩,⟨Z922,Z2117,Z3912,Z922⟩,⟨Z1200,Z2435,Z4044,Z1200⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
