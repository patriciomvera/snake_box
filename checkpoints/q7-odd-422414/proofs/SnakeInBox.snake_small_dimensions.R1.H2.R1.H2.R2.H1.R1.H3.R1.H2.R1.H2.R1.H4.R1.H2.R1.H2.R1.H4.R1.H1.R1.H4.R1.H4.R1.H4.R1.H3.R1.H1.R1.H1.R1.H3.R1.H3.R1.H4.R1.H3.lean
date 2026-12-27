import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2576148 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12483166266) (lf 90119) (lf 90119)) (lf 1384489) (lf 6241787981) (lf 3490079)) (node (node (lf 43432789794827) (lf 16241279088) (lf 43432789794827) (lf 43432789794827)) (lf 62125695688745) (lf 7852433429) (lf 3490135)) (node (lf 47832446984211) (lf 100617260679318) (lf 14832738461) (lf 113259361976336)) (node (lf 12684861589) (lf 696397) (lf 7718330451) (lf 11678277678))) (node (node (node (lf 2617368583) (lf 14362001475) (lf 2617368583) (lf 2617368583)) (lf 32438747504683) (lf 1504245711217672206) (lf 3359023)) (node (lf 113810124955787) (lf 63225878470707) (lf 1540279456911376406) (lf 3359079)) (node (lf 100615985488007) (lf 101717040857256) (lf 1876195) (lf 10201071640)) (node (lf 10537345169) (lf 98531217821732469624815622) (lf 16443662517) (lf 1335392))) (node (node (node (lf 84122371432583) (lf 117661569302606) (lf 84122371432583) (lf 84122371432583)) (lf 7315234859) (lf 62128917192781) (lf 3522875)) (node (lf 11879456909) (lf 1482805) (lf 53332287348761) (lf 3539313)) (node (lf 1269787) (lf 103366643826842) (lf 1908841) (lf 100066027552796)) (node (lf 1417379) (lf 5436416071) (lf 16443613405) (lf 13087653934))) (node (node (node (lf 11476787339) (lf 1876064) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417126) (lf 16309199059) (lf 3211591)) (node (lf 12013756563) (lf 16443154581) (lf 14832787611) (lf 3244411)) (node (lf 10671579275) (lf 12684992669) (lf 15168258218) (lf 95668115193886)) (node (lf 88859811084653856798556166) (lf 15638012041) (lf 3227913) (lf 12214599734)))) (node (node (node (node (lf 1335431) (lf 1597504) (lf 1335431) (lf 1335431)) (lf 3288670217) (lf 6241755149) (lf 3227941)) (node (lf 43433863536647) (lf 35737416605713) (lf 14295916693) (lf 3375457)) (node (lf 87421443301523) (lf 35737953558569) (lf 193520556802128) (lf 15369109520)) (node (lf 17044242358287) (lf 1679561) (lf 134706483716307) (lf 12483584058))) (node (node (node (lf 4765048839) (lf 827459) (lf 4765048839) (lf 4765048839)) (lf 11745468587) (lf 936862535504150670) (lf 3522863)) (node (lf 113811198697607) (lf 102816619602099) (lf 118211661586583) (lf 3539303)) (node (lf 6715326495144419672198) (lf 4094124075) (lf 1892455) (lf 117657945423896)) (node (lf 1335331) (lf 127008023060679) (lf 1693419988130267224) (lf 15435874339))) (node (node (node (lf 110511187435657) (lf 126457662455886) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 114912858284177) (lf 3408193)) (node (lf 1812111379) (lf 3825639445) (lf 53332287332377) (lf 3309941)) (node (lf 32437673615379) (lf 1548349) (lf 66528037642281) (lf 13087506460)) (node (lf 1876137) (lf 5973352521) (lf 134156258083004) (lf 11677769774))) (node (node (node (lf 13624500363) (lf 983136) (lf 13624500363) (lf 13624500363)) (lf 97318524477583) (lf 133605092909203) (lf 3342667)) (node (lf 10182981059645284720658) (lf 1396146674501828630) (lf 14765670554) (lf 3416479)) (node (lf 6862900449933387776138) (lf 175926223011896) (lf 1941677) (lf 10603749406)) (node (lf 127005338443943) (lf 1486229663507824650) (lf 3490065) (lf 12214730806)))) (node (node (node (node (lf 1597579) (lf 827456) (lf 1597579) (lf 1597579)) (lf 12416524455) (lf 15906480331) (lf 3162407)) (node (lf 113809185431691) (lf 62126769446929) (lf 16443482325) (lf 3490145)) (node (lf 100615985504407) (lf 66524279136281) (lf 13060808269526108487714) (lf 9664659472)) (node (lf 1288046537603203086) (lf 1876181) (lf 134156727894194) (lf 1597475))) (node (node (node (lf 10134610055) (lf 15435874371) (lf 10134610055) (lf 10134610055)) (lf 102816082649227) (lf 1712209) (lf 3424567)) (node (lf 7600842263877932630150) (lf 133602810945683) (lf 972895731106496662) (lf 3309933)) (node (lf 1253401) (lf 3959775259) (lf 1612345848116068390) (lf 126454038577176)) (node (lf 811043) (lf 118211393151111) (lf 942139) (lf 16241279011))) (node (node (node (lf 1812062219) (lf 14362083414) (lf 1812062219) (lf 1812062219)) (lf 11611234445) (lf 114912656949392) (lf 3522881)) (node (lf 5570224147) (lf 12416622771) (lf 66526963769369) (lf 3424633)) (node (lf 10671595675) (lf 35738221977629) (lf 128108407095464) (lf 10469810204)) (node (lf 1026919682631073954) (lf 5973286921) (lf 3293443) (lf 133052584837166))) (node (node (node (lf 918828891648401546) (lf 1876080) (lf 918828891648401546) (lf 918828891648401546)) (lf 792729753094504590) (lf 5973385299) (lf 3457359)) (node (lf 1237015) (lf 101717107957911) (lf 1810525) (lf 86871082516496)) (node (lf 51129237069837) (lf 581699) (lf 1657386792527921200) (lf 10603986974)) (node (lf 100617059360903) (lf 13758980235) (lf 3522841) (lf 12482797626)))) (node (node (node (node (lf 1105927) (lf 16241279040) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 1695823) (lf 3162411)) (node (lf 96217938927759) (lf 1466419) (lf 48934106587159) (lf 3228003)) (node (lf 118209782161559) (lf 94298575369917379513745432) (lf 827491) (lf 10939990040)) (node (lf 87421510402190) (lf 56630151028807) (lf 66528306159701) (lf 13825761358))) (node (node (node (lf 13355901063) (lf 16241279043) (lf 13355901063) (lf 13355901063)) (lf 6862972516324592599178) (lf 62127843434569) (lf 3211577)) (node (lf 10035389090457605750792) (lf 133603213598867) (lf 53332287348821) (lf 3441009)) (node (lf 12416393365) (lf 103916399583387) (lf 127558852821190) (lf 86871887822876)) (node (lf 1859747) (lf 8486430125394151096454) (lf 2007229) (lf 100067235512366))) (node (node (node (lf 5033517067) (lf 14362214486) (lf 5033517067) (lf 5033517067)) (lf 15906349229) (lf 63227757748243) (lf 3227973)) (node (lf 14161191059) (lf 12685090997) (lf 119311374647448) (lf 3539321)) (node (lf 12550643867) (lf 103916399599773) (lf 15839543498) (lf 133051376877596)) (node (lf 30239724199943) (lf 13490512009) (lf 3482023) (lf 12214362166))) (node (node (node (lf 25840603766799) (lf 1876088) (lf 25840603766799) (lf 25840603766799)) (lf 1450033) (lf 7852466261) (lf 3342675)) (node (lf 47830836387863) (lf 101167352135846) (lf 1810645) (lf 102264245534736)) (node (lf 10478020865789331144716) (lf 1630403) (lf 7852679267) (lf 10604118046)) (node (lf 6715398561535624495238) (lf 1663115) (lf 3359007) (lf 12483035194))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133053390143546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541159) (lf 7315529805) (lf 3522847)) (node (node (lf 43433863536651) (lf 983152) (lf 43433863536651) (lf 43433863536651)) (lf 35737416622097) (lf 14564368595) (lf 3539287)) (node (lf 30238650327047) (lf 1515577) (lf 53332555800657) (lf 117657408552976)) (node (lf 121508719730837) (lf 11953940565911115726914) (lf 7718330419) (lf 12214255651))) (node (node (node (lf 4764852231) (lf 14362894422) (lf 4764852231) (lf 4764852231)) (lf 10994520700901422022666) (lf 114912858300615) (lf 3440943)) (node (lf 113811198697611) (lf 63225610002451) (lf 1540278906820018198) (lf 3424615)) (node (lf 118208171532423) (lf 101716906541208) (lf 1908965) (lf 10201096216)) (node (lf 10604478616) (lf 118211393167559) (lf 16443416757) (lf 1876003))) (node (node (node (lf 110510650499207) (lf 13825212494) (lf 110510650499207) (lf 110510650499207)) (lf 4094042157) (lf 62128917192777) (lf 3277117)) (node (lf 14027202705) (lf 3825639475) (lf 66526426882121) (lf 3359091)) (node (lf 17044376608787) (lf 103366643761306) (lf 66528037642343) (lf 102265050841116)) (node (lf 1482915) (lf 5973286983) (lf 16443613373) (lf 113261375242286))) (node (node (node (lf 13624270987) (lf 15435874400) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417102) (lf 14295916691) (lf 3342663)) (node (lf 14161240211) (lf 1499191) (lf 14832722075) (lf 3277179)) (node (lf 12550660251) (lf 851282596235411612) (lf 1941613) (lf 100066161770526)) (node (lf 88859811120682653817520134) (lf 8560262142083443769480) (lf 3326217) (lf 12214640694)))) (node (node (node (node (lf 1597575) (lf 13825065024) (lf 1597575) (lf 1597575)) (lf 7046832169) (lf 100344827939109294114947084) (lf 3260709)) (node (lf 43433863667727) (lf 62126769446957) (lf 14832836821) (lf 3408225)) (node (lf 100615582834835) (lf 35737953558553) (lf 193520556769360) (lf 126453501706256)) (node (lf 157232243359766) (lf 1745097) (lf 134706483585203) (lf 524323))) (node (node (node (lf 9597689991) (lf 1876035) (lf 9597689991) (lf 9597689991)) (lf 102815948431499) (lf 114363102478478) (lf 3309875)) (node (lf 113811198828687) (lf 133602945179827) (lf 118761685926086) (lf 3211625)) (node (lf 7895918115861830975622) (lf 4094124059) (lf 57731273252903) (lf 10201333784)) (node (lf 319523) (lf 118210990497927) (lf 1693419988130267192) (lf 15436374118))) (node (node (node (lf 1138699) (lf 13825343566) (lf 1138699) (lf 1138699)) (lf 7315234829) (lf 114912791199944) (lf 3440961)) (node (lf 3422724115) (lf 7852204085) (lf 66526426865689) (lf 3342709)) (node (lf 32437673615371) (lf 35738222026805) (lf 108807456308923179341512744) (lf 113260167282716)) (node (lf 1482925) (lf 7047094345) (lf 3162371) (lf 15369355310))) (node (node (node (lf 42333143932939) (lf 15435874405) (lf 42333143932939) (lf 42333143932939)) (lf 96218744414351) (lf 16309182611) (lf 3391821)) (node (lf 117110136348821) (lf 1396146674501730326) (lf 14765605018) (lf 3383707)) (node (lf 1286173) (lf 175926223011888) (lf 62129722695729) (lf 13087522846)) (node (lf 100616656707719) (lf 13893214411) (lf 3522833) (lf 133053121708086)))) (node (node (node (node (lf 1335443) (lf 1876032) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 14832771277) (lf 3211559)) (node (lf 87420906365063) (lf 97318524526737) (lf 14832803989) (lf 3514795)) (node (lf 118208171548823) (lf 66524816023605) (lf 16309346531) (lf 85772107743256)) (node (lf 10671579287) (lf 1026937276964864194) (lf 134156727763122) (lf 1335363))) (node (node (node (lf 11208351879) (lf 15436636262) (lf 11208351879) (lf 11208351879)) (lf 12550791339) (lf 53331750412365) (lf 3473719)) (node (lf 7600842271574514024582) (lf 102816619585683) (lf 118761685827734) (lf 3342701)) (node (lf 48932092846089) (lf 11584825526706189451290) (lf 1612345298024710182) (lf 10201464856)) (node (lf 1368227) (lf 127007486173319) (lf 25368084538) (lf 16241680498))) (node (node (node (lf 2885804043) (lf 14362124374) (lf 2885804043) (lf 2885804043)) (lf 15906218155) (lf 1728595) (lf 3547567)) (node (lf 3422773267) (lf 12685058227) (lf 119311441764505) (lf 3449251)) (node (lf 10537361555) (lf 35738221912093) (lf 15906660555) (lf 15369207836)) (node (lf 1368103) (lf 14027399367) (lf 3326211) (lf 11677925422))) (node (node (node (lf 918828892453707914) (lf 16241279077) (lf 918828892453707914) (lf 918828892453707914)) (lf 96768768688270) (lf 6241820755) (lf 3490127)) (node (lf 17044108140563) (lf 101717107859607) (lf 53332555767837) (lf 10939924496)) (node (lf 51131384569883) (lf 614467) (lf 1657386792527724592) (lf 10604027934)) (node (lf 127005875364007) (lf 1695947) (lf 3244315) (lf 13087752250)))) (node (node (node (node (lf 1006706695) (lf 983104) (lf 1006706695) (lf 1006706695)) (lf 15637881001) (lf 1504246261309063238) (lf 3244331)) (node (lf 113810124972175) (lf 32439284441139) (lf 48934106488855) (lf 3260771)) (node (lf 100615985488019) (lf 94300641405253634983526424) (lf 860261) (lf 95667712540696)) (node (lf 10671595673) (lf 56630687948871) (lf 66528306159669) (lf 14362001443))) (node (node (node (lf 13356032135) (lf 16241942642) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 62128917192783) (lf 3359035)) (node (lf 9731956877) (lf 6863008549520194945170) (lf 66526426882133) (lf 3457393)) (node (lf 14563877013) (lf 102816351084699) (lf 127558852821158) (lf 10469269532)) (node (lf 368681) (lf 8486466154191170060422) (lf 1941725) (lf 102266258800686))) (node (node (node (lf 10403029131) (lf 133055269191766) (lf 10403029131) (lf 10403029131)) (lf 1433647) (lf 12470512450370236071954) (lf 3293509)) (node (lf 10403111059) (lf 12416622741) (lf 119311374549144) (lf 3162491)) (node (lf 102815008776339) (lf 12685107373) (lf 15839543466) (lf 10469965852)) (node (lf 56628540203047) (lf 14564335817) (lf 3514795) (lf 13087719478))) (node (node (node (lf 43432789811215) (lf 15435956326) (lf 43432789811215) (lf 43432789811215)) (lf 35737416622125) (lf 5973385237) (lf 3359063)) (node (lf 47832447000599) (lf 101167352135830) (lf 1810637) (lf 9664200720)) (node (lf 10478164998020038606868) (lf 1663171) (lf 7852679251) (lf 133051511095326)) (node (lf 8486322024707362447522) (lf 5436448843) (lf 3408159) (lf 12483076154))))) (node (node (node (node (node (lf 1138823) (lf 12483231802) (lf 1138823) (lf 1138823)) (lf 2751782921) (lf 5436448781) (lf 3178789)) (node (node (lf 25840603750407) (lf 16241328242) (lf 25840603750407) (lf 25840603750407)) (lf 62126769446959) (lf 14832804051) (lf 3244381)) (node (lf 47830836371463) (lf 35737953558581) (lf 1585320401323098192) (lf 9664462864)) (node (lf 8117414155484147122316) (lf 1646787) (lf 7718199347) (lf 12215148598))) (node (node (node (lf 2617434119) (lf 786499) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 113813078204559) (lf 3457327)) (node (lf 96217938911367) (lf 92487031301390908245950482) (lf 119311441748167) (lf 3457383)) (node (lf 118209782210711) (lf 1531963) (lf 1941733) (lf 13087473688)) (node (lf 10604478608) (lf 127007486189767) (lf 1103514964915290292) (lf 1335397))) (node (node (node (lf 110511187370119) (lf 13825253454) (lf 110511187370119) (lf 110511187370119)) (lf 3288702989) (lf 62128917192721) (lf 3350935)) (node (lf 7674638247921714299016) (lf 7852171315) (lf 66526426882073) (lf 3178869)) (node (lf 17044376608779) (lf 846779546229620890) (lf 62129454243881) (lf 10469507100)) (node (lf 1417385) (lf 7047028807) (lf 16443482301) (lf 117659421818926))) (node (node (node (lf 11476885643) (lf 917600) (lf 11476885643) (lf 11476885643)) (lf 1360113478899384334) (lf 16309215443) (lf 3162443)) (node (lf 14161436819) (lf 30239992635415) (lf 14161633435) (lf 3309947)) (node (lf 12550627475) (lf 35738222010417) (lf 1639370194458083372) (lf 102265185058846)) (node (lf 100617059377319) (lf 1663051) (lf 3244301) (lf 15369420854)))) (node (node (node (node (lf 1204363) (lf 14362001472) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 14027432139) (lf 3309861)) (node (lf 87420906365067) (lf 35737416572945) (lf 16443449557) (lf 3440993)) (node (lf 118207768879251) (lf 66524816023607) (lf 1859683) (lf 9664593936)) (node (lf 157232243359758) (lf 1876169) (lf 133605898215603) (lf 1335360))) (node (node (node (lf 11208302727) (lf 1597541) (lf 11208302727) (lf 11208302727)) (lf 12550774955) (lf 114363102445710) (lf 3326259)) (node (lf 6420178585566483398790) (lf 102816485367955) (lf 972895731106496662) (lf 3342697)) (node (lf 7896026202252887867526) (lf 3959840811) (lf 1612345848116297798) (lf 10201374744)) (node (lf 352291) (lf 127007083520135) (lf 1693419988130136120) (lf 917539))) (node (node (node (lf 2885787659) (lf 133054732320846) (lf 2885787659) (lf 2885787659)) (lf 11879686315) (lf 114912791199888) (lf 3473729)) (node (lf 5570207763) (lf 4094074901) (lf 66526963769417) (lf 3252619)) (node (lf 10404224881745549475850) (lf 35738222026797) (lf 108807751456828358694338600) (lf 117658213859356)) (node (lf 1876141) (lf 5436416009) (lf 3187075) (lf 126455514972206))) (node (node (node (lf 42333143965709) (lf 15436914790) (lf 42333143965709) (lf 42333143965709)) (lf 792729753094504590) (lf 8929188018558074372242) (lf 3359055)) (node (lf 954862087519248530) (lf 1396146124410372118) (lf 120960373571738) (lf 83572547584016)) (node (lf 33537051025429) (lf 175926222979120) (lf 62129454063665) (lf 113260301500446)) (node (lf 127005875314855) (lf 13893214411) (lf 3326229) (lf 12214796342)))) (node (node (node (node (lf 1597587) (lf 15435874368) (lf 1597587) (lf 1597587)) (lf 15637749927) (lf 15906513101) (lf 3309863)) (node (lf 96216999387271) (lf 97318524493969) (lf 9003002018649834406036) (lf 3539297)) (node (lf 100615582834823) (lf 66524816023593) (lf 8929260084949279064226) (lf 86871619387416)) (node (lf 10671579279) (lf 1630279) (lf 133605831098546) (lf 1597603))) (node (node (node (lf 13355835527) (lf 917571) (lf 13355835527) (lf 13355835527)) (lf 11745452171) (lf 62127843434573) (lf 3506487)) (node (lf 1187857) (lf 133603213631667) (lf 118211594469526) (lf 3285391)) (node (lf 10330573028832560988180) (lf 103916399648939) (lf 128108608643271) (lf 133051108442136)) (node (lf 1400995) (lf 127008023044231) (lf 2007277) (lf 983075))) (node (node (node (lf 5033287691) (lf 15369683030) (lf 5033287691) (lf 5033287691)) (lf 12685025453) (lf 63227757764691) (lf 3178821)) (node (lf 5570256915) (lf 12148170901) (lf 119311441666201) (lf 3473785)) (node (lf 102814874558603) (lf 11658617006051033448476) (lf 15906463915) (lf 126454307012636)) (node (lf 30239724216359) (lf 14564270279) (lf 3350935) (lf 102266795671606))) (node (node (node (lf 1171471) (lf 16242221170) (lf 1171471) (lf 1171471)) (lf 96768768655502) (lf 7852433491) (lf 3539279)) (node (lf 47830433718291) (lf 100617327796375) (lf 53332555702301) (lf 95667175669776)) (node (lf 51131384569877) (lf 680003) (lf 1657386792259289136) (lf 15369224222)) (node (lf 127005338427527) (lf 13893197963) (lf 3326235) (lf 113262180548666)))) (node (node (node (node (lf 2617319431) (lf 13825065027) (lf 2617319431) (lf 2617319431)) (lf 15637749897) (lf 1504246261309063182) (lf 3309867)) (node (lf 113811198713999) (lf 63225610018867) (lf 1540279456911474758) (lf 3309923)) (node (lf 118208171532435) (lf 101717107974297) (lf 893029) (lf 100065759117336)) (node (lf 10671595665) (lf 47834057990151) (lf 13724904574675183108148) (lf 14362632278))) (node (node (node (lf 7305658333200028598407) (lf 983107) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703019) (lf 53331750412305) (lf 3440955)) (node (lf 11879456911) (lf 8929043885775664726162) (lf 53332287348809) (lf 3482023)) (node (lf 14564139161) (lf 846779546229620890) (lf 127558852591782) (lf 10940022812)) (node (lf 10773348927599370633250) (lf 8486466157489704943750) (lf 1941693) (lf 11677466670))) (node (node (node (lf 11476770955) (lf 14362280022) (lf 11476770955) (lf 11476770955)) (lf 26941189316623) (lf 14430150867) (lf 3342661)) (node (lf 12013723795) (lf 16443187381) (lf 119311240331416) (lf 3187075)) (node (lf 10671579283) (lf 12685107357) (lf 15839346858) (lf 10603487262)) (node (lf 56628003266567) (lf 15638077641) (lf 3547567) (lf 113261912113206))) (node (node (node (lf 43433863553039) (lf 133056342933606) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688749) (lf 7852499029) (lf 3424599)) (node (lf 30238650327059) (lf 828762948696850582) (lf 1810589) (lf 9664225296)) (node (lf 10478164998020038606860) (lf 1728707) (lf 7852679219) (lf 10604183582)) (node (lf 8486285992611741450374) (lf 6241755211) (lf 3440927) (lf 15369453626))))) (node (node (node (node (node (lf 1204359) (lf 548928) (lf 1204359) (lf 1204359)) (lf 3825606697) (lf 7315628109) (lf 3195173)) (node (lf 43432789794823) (lf 62125695688721) (lf 16443416787) (lf 3318163)) (node (lf 47832447049751) (lf 66524279136309) (lf 193520556802136) (lf 9664503824)) (node (lf 1302559) (lf 1745091) (lf 13651113095330339110962) (lf 12482723875))) (node (node (node (lf 4764917767) (lf 1597536) (lf 4764917767) (lf 4764917767)) (lf 96218878664843) (lf 114363102478534) (lf 3506479)) (node (lf 113810124955783) (lf 92487031319405306755432466) (lf 119311441748119) (lf 3506535)) (node (lf 118209782145159) (lf 4094124083) (lf 2007269) (lf 113259898847256)) (node (lf 10470228112) (lf 113812943986823) (lf 66527500640313) (lf 1876131))) (node (node (node (lf 92919001391241) (lf 15369617486) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 114912858316945) (lf 3375425)) (node (lf 1204243) (lf 4094107701) (lf 66526963769429) (lf 3277173)) (node (lf 32437673631771) (lf 102816283967642) (lf 66528037642313) (lf 10469531676)) (node (lf 1482921) (lf 4899528713) (lf 15906611389) (lf 11677728814))) (node (node (node (lf 13624369291) (lf 16241279072) (lf 13624369291) (lf 13624369291)) (lf 1360112928808026126) (lf 14430134419) (lf 3293515)) (node (lf 7748434236364146507923) (lf 1396146674501828646) (lf 14765670602) (lf 3342715)) (node (lf 12550627467) (lf 1441187618913452080) (lf 1941709) (lf 10603724830)) (node (lf 96218610196615) (lf 43435877294091) (lf 3457297) (lf 126456051843126)))) (node (node (node (node (lf 1335435) (lf 786496) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 14832738507) (lf 3326245)) (node (lf 96216999387275) (lf 62126769446953) (lf 14564368533) (lf 3473761)) (node (lf 87421443301511) (lf 66524279136297) (lf 13060754226330580041762) (lf 133050571571216)) (node (lf 157232243326990) (lf 1745101) (lf 134156727894226) (lf 548899))) (node (node (node (lf 13355786375) (lf 1876163) (lf 13355786375) (lf 13355786375)) (lf 11611234443) (lf 113813011087502) (lf 3359031)) (node (lf 7600770206283894702214) (lf 133603213615283) (lf 118761685926038) (lf 3244397)) (node (lf 7896026205551422750854) (lf 3959840795) (lf 1612345848116297766) (lf 15369175064)) (node (lf 417827) (lf 127008023109831) (lf 1693419987324829752) (lf 1335408))) (node (node (node (lf 5033271307) (lf 13825409102) (lf 5033271307) (lf 5033271307)) (lf 12684992683) (lf 114912791167120) (lf 3506497)) (node (lf 1812127763) (lf 7852236853) (lf 53332287234073) (lf 3375481)) (node (lf 102815008792731) (lf 35738222026781) (lf 128108541542568) (lf 10469769244)) (node (lf 1876149) (lf 7047159881) (lf 3227907) (lf 11677859886))) (node (node (node (lf 9887797121271134789642) (lf 917605) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 96768768688294) (lf 1744981) (lf 3440975)) (node (lf 954862087519273109) (lf 101717107957927) (lf 14094516378) (lf 85771570872336)) (node (lf 33537051025421) (lf 1597507) (lf 1657386792527921232) (lf 117658348077086)) (node (lf 127004935774343) (lf 1679563) (lf 3424537) (lf 12482773050)))) (node (node (node (node (lf 873787397950750854) (lf 917568) (lf 873787397950750854) (lf 873787397950750854)) (lf 12416589993) (lf 15906611405) (lf 3326247)) (node (lf 113809185431687) (lf 97318323159184) (lf 1761367) (lf 3162467)) (node (lf 118207768879239) (lf 66524816023577) (lf 1876069) (lf 10200834072)) (node (lf 87421577519247) (lf 47834058006599) (lf 2007157) (lf 13825064995))) (node (node (node (lf 11208417415) (lf 1597552) (lf 11208417415) (lf 11208417415)) (lf 12550758539) (lf 53331750412361) (lf 3522871)) (node (lf 10035389090457605750796) (lf 133602945163411) (lf 1777753) (lf 3375473)) (node (lf 10330573028832560988168) (lf 103916399648923) (lf 127008828350631) (lf 10201530392)) (node (lf 1466531) (lf 7896134315035445444742) (lf 2007261) (lf 1335416))) (node (node (node (lf 2885902347) (lf 126458199326806) (lf 2885902347) (lf 2885902347)) (lf 15906250925) (lf 47834460741651) (lf 3195205)) (node (lf 12013707411) (lf 16443154611) (lf 119311374647496) (lf 3506553)) (node (lf 10537361547) (lf 12685107381) (lf 15235375275) (lf 10469900316)) (node (lf 56628003282983) (lf 15638012103) (lf 3449251) (lf 12214337590))) (node (node (node (lf 17043571204107) (lf 983141) (lf 17043571204107) (lf 17043571204107)) (lf 96218677297294) (lf 6241853525) (lf 3293523)) (node (lf 30238650343447) (lf 828762948696850582) (lf 1567303803253391388) (lf 100065222246416)) (node (lf 51131384569869) (lf 811075) (lf 1990771) (lf 126454441230366)) (node (lf 127005875298439) (lf 13893197963) (lf 3391773) (lf 117660227125306)))) (node (node (node (node (lf 1543626759) (lf 13826023502) (lf 1543626759) (lf 1543626759)) (lf 1400875) (lf 1504246261309030414) (lf 3326251)) (node (lf 96217938911371) (lf 32439284424723) (lf 1540279456911474710) (lf 3342691)) (node (lf 118209782145171) (lf 101717107875993) (lf 958565) (lf 102264782405656)) (node (lf 10671562897) (lf 98530627489893313900199942) (lf 16443662549) (lf 786467))) (node (node (node (lf 9740205152083657170950) (lf 1597560) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094009387) (lf 62127843434513) (lf 3473723)) (node (lf 14026940559) (lf 8929061900174174208146) (lf 66526963769431) (lf 3506545)) (node (lf 7969822186296669536392) (lf 103366643826858) (lf 127008761233574) (lf 95667980976156)) (node (lf 1384611) (lf 1646665) (lf 1810621) (lf 11677491246))) (node (node (node (lf 10403045515) (lf 827488) (lf 10403045515) (lf 10403045515)) (lf 25841409253391) (lf 133605092925651) (lf 3162439)) (node (lf 14161207443) (lf 12685058197) (lf 14832787659) (lf 3219847)) (node (lf 102815008776331) (lf 12685058205) (lf 129757540335786) (lf 10940039198)) (node (lf 88858040197222780681601030) (lf 15638143177) (lf 3383707) (lf 117659958689846))) (node (node (node (lf 25840603750411) (lf 15436021862) (lf 25840603750411) (lf 25840603750411)) (lf 35737416622121) (lf 6241820693) (lf 3473751)) (node (lf 47830836371475) (lf 101167352037526) (lf 14832803997) (lf 13087408144)) (node (lf 12684861595) (lf 1859779) (lf 64329148424243) (lf 11677319203)) (node (lf 8486322021408760414342) (lf 7315497035) (lf 3473695) (lf 126456320278586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1a443c4650955 0x1592444c705050e 0xa443de488b8a3a 0xa1437d488d850e) (w 0x106a446c88d0dea 0xf6c1c9488f8876 0x10bc1e9842a9123 0x22561ca852c9127)) (q (w 0x98a44bc88d0ae9 0x1bac350489980f2 0x14cc44ec6471137 0x17e637585f8913f) (w 0x228e0c588a18c8e 0x1a8c452c6d30c45 0x21a2454c261114f 0x1cc2455c8630a86))) (q (q (w 0x22be2a188ad89a2 0x1cca458c6eb0c8d 0x22ce441886509a2 0xd0245ac0610159) (w 0x111c21548b781b6 0x16ac2ec86d49173 0x177432848bb8d4a 0x17f245fc36d117b)) (q (w 0x218a460c6a30da6 0x193a456c87f115a 0x230e300836d0bb6 0x23162ac858909cd) (w 0x1b42463c1410681 0x232e32588c98da6 0x233636886d30d71 0x14e2467c3db09b9)))) (q (q (q (w 0x13541c948d18a26 0x2356375862091a7 0x1b4446bc6d30d19 0x16b446dc50b11b3) (w 0x237e2a185a891bb 0x63c470c5f90d11 0x1b3a472c50b11c7 0x1b442d648e78dd6)) (q (w 0x1bac34446d18bae 0x23ae470850a91d3 0x14b4476c89b0d9d 0x18ea477c54311be) (w 0x1114385463b8dd6 0x111437848f190f6 0x1a1c30648f38ef2 0xe0c47ac1bd0cb6))) (q (q (w 0x23e62ec86a491ef 0x188247dc8eb0315 0x23f61b688b19162 0x156247fc8e70c5d) (w 0x139a480c5b507e6 0x22ec297490387e6 0x24042c489029177 0xdfc2ac49018b6e)) (q (w 0x8542a8490586f6 0x242623284e6920f 0x10b4485c40d1121 0x243e37586b6921b) (w 0x111e22384490725 0x42c488c2b705f5 0x180e2ee86029227 0x182448ac6cd0d5d))))) (q (q (q (q (w 0x196248bc1bd0aca 0x15961c18565122a 0x1afc2f4c6930bd1 0x24661198276922b) (w 0xbea48dc1db04c1 0x235435b491d856a 0x24860a08342923f 0xdb2491c2b5067d)) (q (w 0x1af42ff4925850a 0xe5421749278c4a 0x23f647e82609253 0x1272495c34f0ead) (w 0x1114285492d872a 0x24c608b84b2925f 0x10ba499c15d09d1 0x86c17c490d921a))) (q (q (w 0x225a49ac1ed0a7a 0x169c2ba48978a86 0x1adc1b6850b0b4f 0x14f249bc6470d12) (w 0xae400b493983ea 0x4940cc493b836e 0x24fe18682e6927b 0x250614085490ae1)) (q (w 0x250e1e983db0965 0x15bc350c90f0d41 0x16bc4668570928b 0x251e493818c919b) (w 0xda40c68349118d 0x177c2ec86470bfe 0x63a310c6210c4a 0x18ec32348c781ee)))) (q (q (q (w 0x252e1f9874a9293 0x25362ec862504c9 0x14ea4a7c18f0bfe 0x22840c7495183e6) (w 0xd743f7495386d6 0x208c3ce801692ab 0x1ee405587dc92af 0x1e1404f801692b3)) (q (w 0x1a424adc7b90fb6 0x257e327895d8d26 0x19c24b0c36b0a12 0x1a4c33949638d7a) (w 0x18c24b2c6270ce7 0x238428445d78bae 0x54c0ab801692cf 0x5643f9878912d3))) (q (q (w 0x20243c6801692d7 0x1e8441380168f1b 0x1fcc3c480168f43 0x25b61d784268f13) (w 0x25be27d83eb09d5 0xdaa469c4d311a5 0x1764312497192be 0x25364a6864c8c4b)) (q (w 0x25ce008801502d1 0x139a3d3c7a7002d 0x18ba4bac37b06fa 0x23fc17549778dd6) (w 0x25ee46585ac92f3 0x191a4bec8bd06d5 0x176c31a497f92ee 0x260e30082eb1303)))))) (q (q (q (q (q (w 0x17f44c2c6d30cf9 0x19ea4c4c4a1130f 0x262e367867b8dd6 0x1b024c6c5d70bf9) (w 0x19444c7c5750bba 0x18044c082ec8ca3 0x1f6c3c280169323 0x264e2ee86288f0b)) (q (w 0x2614337499584ca 0x1f7c186885c932f 0x7cc1804999901a 0x267627d83929337) (w 0x1f843ef84bf0fd9 0x268633d8688933f 0x18024d1c5090942 0xc3443445db8bb6))) (q (q (w 0x181a300c7e1101e 0x26960de86390dbe 0x1e7642a879d03a1 0x183a4d3c6550705) (w 0x23d22eac1bd0baa 0x9da164c3830592 0x384177801700be 0x183e1128343067e)) (q (w 0xd0a47ac66d083d 0x149c2c849a982ce 0xcfa4d6c5211357 0x1a224d7c34100ca) (w 0x6624d8c26511aa 0x119c25749b382c6 0x26de050878c936b 0x26e60d981b70601)))) (q (q (q (w 0x6624ddc23304dd 0x26fe0af89bd813e 0x12d24dbc9b71015 0x23d24e0c37906fa) (w 0x8cc2ae45df8bbe 0x177e2ef868891eb 0x2ac0cc49c38a12 0x271e289855a938b)) (q (w 0x5a4e4c94d06d5 0x1bac33649cb82ba 0x17fa4e7c689139b 0x23e433f49d192c6) (w 0x18c6452863093a7 0xb7c249818301d9 0x124e1bc83ba8307 0x19ba452c989031d))) (q (q (w 0x7cc29e49d58da6 0x27660f9827693af 0x276e3ff834f0ea9 0x27763ac834f1005) (w 0x277e1bc837f0a7d 0x63a4f0c5430a61 0x269418d49e39186 0x1e043e080168637)) (q (w 0x27044dc8016934b 0x207c3cc80169373 0x279616a80ec8f33 0x279e29085270b1d) (w 0x7f24f4c23104e5 0x51c3aa41fd8366 0xbea4f5c7ff0eee 0x11424f6c10b0566))))) (q (q (q (q (w 0x10b421783db081a 0x27be2ec86ba881b 0x1f4a4f8c0670ab9 0x15724f9c7c5097e) (w 0x11424fac24f04b2 0x10b24fbc38b071e 0xa0c1b649f98766 0x27f648f857093f7)) (q (w 0xe4a361c6eb0d85 0xec421746eb88ba 0x2806218842c93ff 0x280e16882d90681) (w 0x172a318c63104cd 0xc3028a058dba 0x15042d54a07837a 0x282e2cc85ac9413))) (q (q (w 0xdaa506c4d10b59 0x22c41b54a0f8c8e 0x172c0014a1184c6 0xf4c24945cb8b9a) (w 0x284e01c842c8b9b 0x285617588ff0b5d 0x173621785cd0855 0x285e185830d0e6d)) (q (w 0x7ea50cc94906d1 0xc343de41fb8366 0x58c2744a1b8f72 0x25a40548238943b) (w 0x19024b4c06102b2 0xc442d645dd8bba 0x28361888a0c8c83 0x145250fc1db0a65)))) (q (q (q (w 0x18ca28ac1b90a42 0x19c2b04a218bb2 0x158c2ad4a2380ca 0x10ba513c21f144b) (w 0x18c2b04a2987e6 0x25fc49f4a2b80c2 0xa1c2ba4a2d86da 0x150c2d74a2f888a)) (q (w 0x243e487866c9463 0x17643264a338aea 0x28d61b685d98d76 0x156251bc30d0ecd) (w 0x13e44ce4a398b8e 0x98a51dc4e7133b 0x119c27749fd93fa 0x12342d24a3d82ca))) (q (q (w 0xda44bf82e8947f 0x234c08684ac9483 0x5942744a43802a 0x291e1d1899c948b) (w 0x2926127825504e5 0x1a92525c20f04e5 0x121c23646a59442 0x293613987c69443)) (q (w 0xd1a527c91f04c5 0xdf42774a5182c6 0x1b743324a5386f6 0x272e41f89ca8ccb) (w 0x295605380ab1349 0x16ba52bc3f309dd 0xa0c3864a598a82 0x96c1428a5b8f9e))))))) (q (q (q (q (q (q (w 0x296e4468a5a94bb 0x206a52fc67b0d6d 0xdc0cc4a618622 0x29961d184b294c7) (w 0x13ba533c4e50331 0x1b4c3514a6988ca 0x29b61d7842e94d7 0x12d24bcc9790b55)) (q (w 0xe4a537c0370076 0x250c2578a718916 0x2ac2154a738826 0x202c05389b694eb) (w 0x19b6473866c936f 0xa5a473c40f09d1 0xbfc3eb4a778396 0x12d253cc3030622))) (q (q (w 0x122c2744a7b8762 0x7141914a7d8726 0x14c435282ea94ff 0x2a0611a82768d4b) (w 0x15ca541c3f909dd 0x2ac2174a4f949e 0x18a64c78628950b 0xbec4c7c21103f9)) (q (w 0x5a544c301150f 0xba238cc7250e32 0x281432a4a8b8bae 0x5a502c3830006) (w 0x14342c841bf837e 0x2a3e15a8300951b 0x141a548c2b5068d 0x1a4c35f497192e2)))) (q (q (q (w 0x2a5623284ae9527 0x2a5e27d83ef09d5 0x163a498c8d31261 0x11842748a998922) (w 0x2a761f984269537 0x12ba54fc4c10a0d 0x2202550c4b507aa 0x127a551c5b108ca)) (q (w 0x13ba552c18b130e 0x3e40c548e791ce 0x2aa615a8594954f 0x14f229bc5370a29) (w 0x163a555c3dd07a6 0x26340c74aad8a26 0x162c2d24aaf85d2 0x25ec1b4458b85ae))) (q (q (w 0x2ac60b1834092f7 0x163c2a085970b51 0x155c1a34ab38a72 0x10744e78504956b) (w 0x26842854ab78876 0x63255cc4a11343 0x1ec21e8abb91d6 0x2afe0a3818a957b)) (q (w 0x150c26888db0b5d 0x3e426089889583 0xdec3754ac3954e 0x2b161d784b48dd7) (w 0x9da563c9010b25 0x17c2154a4b9496 0x159c2ac4ac980ce 0x1a42566c3ed1597))))) (q (q (q (q (w 0xad42c846919526 0x2b3e1fc85609527 0x2b4628589cf0835 0xba24c0c9810d01) (w 0x235c2834ad38532 0x261c0c7467d8cfa 0x10ec2b748d7893e 0x26264c4818a95ab)) (q (w 0x8dc5484ad7820e 0x2b6e21b850a95b3 0x25ea56ec20f03f9 0xc7c17f4adf8606) (w 0x1a442b74ae183d6 0x2b9621d8ae38a0e 0x2b9e06281a100e5 0x62a32ec65d0705))) (q (q (w 0x13c42834ae98282 0x2bb601d853a95d7 0x1c6a577c59f0b1d 0x23b42d74af18232) (w 0x18ba579c5430a5a 0x2514296462f91d2 0x2516083818e91d3 0x23a257ac0fb1571)) (q (w 0x1a02474c5430876 0x8dc49d46818d26 0x2bde27c84e68d27 0xe6c57cc43b15a1) (w 0x194c31b4afb8f86 0x12ac01c84ae8c6f 0x2bfe218842695fb 0x2c062158035084d)))) (q (q (q (w 0x29ec1d88031085d 0x2bdc2a98aee9607 0x2c162a18ae295ef 0x10ec447890f0add) (w 0x2c2631b82ec960f 0x2c2e57e83b90955 0xeea586c43b0a11 0x15ca1ddc4271602)) (q (w 0xdc0fe4b0f8876 0x139a588c2f905f6 0xe4c20bc4170822 0x2bde3e587c115ee) (w 0x1422589c4450a11 0x15bc35d86bd0d1e 0x2c5e52f849c962b 0x1aec35e868f0a15))) (q (q (w 0x127258cc56f0d77 0x41c0c54b1b9342 0x2c7e2b38392963b 0x1f2c3e08af708c2) (w 0x2c860b1876095ef 0xe0c34b86dd0ca9 0x2c8e23083928cab 0x1b2258ac5431629)) (q (w 0xe0c2ce865b0d0e 0x2c9e2a1852c964b 0x127a594c21705fd 0x14ea595c68d130a) (w 0x19641c14b2d83da 0x2cbe34485068cb3 0x14e429d803b076d 0x2cce1d9853e9663)))))) (q (q (q (q (q (w 0x241e29c89070a7d 0x12ac25a811909b9 0x196e32d8382966b 0x163a59bc3ef09cd) (w 0xda259cc5970a1a 0xfbc51d4b3b862e 0x2cf63e587c10726 0x16a259fc2470ac9)) (q (w 0x43438d4b4191b2 0x2d0e25b84d1095e 0x10745a2c9cf0a11 0x2d2621e807b168f) (w 0x19c435e85ff0319 0x2d2e03d841f0ce3 0x13ba2efc5df0a15 0x13c42844b4d82ce))) (q (q (w 0x2d4607c8ab8969f 0x237a5a9c10705d1 0x2b02336c88f0cda 0x2c9c3e74b55862e) (w 0xc5c5784b578f9a 0xda2578c7bd1436 0x2bea5acc5af1196 0x13e4273890307ca)) (q (w 0x1f1c4f987cd0f9e 0x1a8a57dcb3d0f8a 0x2d5c44786a393aa 0x240c58549d58f9e) (w 0x48c47d876096b7 0xe5425a80f116bb 0x50407089d5002e 0x139c27483e507f2)))) (q (q (q (w 0x2c2c21d84b70916 0x1f1c3e987810f86 0x164c3e08b3d15f6 0x1e063e7858f0a1a) (w 0x2cf43c084f91205 0x12342488b5a8f03 0x2cf43e08afb0f02 0x2bee1cd888e8f03)) (q (w 0x2bbc59ec3ef0725 0x144c2ac87c10f96 0x142a3c0caf70f02 0xebc2554af78862) (w 0x2d7e4c5849c96b7 0x6325b0c31712f5 0xe5420f4b6380f6 0x14561bf851496cb))) (q (q (w 0x14da4f2c0d713c9 0x6dc15f453786f2 0x7e60d981f8857f 0xef22d2c5270b49) (w 0xde41db43bd86f2 0xaf60db82bc876f 0x11b211cc1b50471 0x6cc0ff446d86fa)) (q (w 0xee61bc83b883ff 0x242a15dc1b70575 0x148c2a7490b86f6 0x154629185508a9f) (w 0x288252ac0a114a9 0x149c51f4a2186fa 0x162e293858a947f 0x16722a5c51b0a95))))) (q (q (q (q (w 0xdc41d0459d8a3e 0xfa61b983e88743 0x1532111c1ad0445 0x6bc153454d8a36) (w 0xa960d782a4854f 0x116a0efc1ab03bd 0x6ac0f1445b86ea 0x7860d581e083c7)) (q (w 0x143a1cfc371073d 0x6c4288450f8362 0x2a0604f8a808a23 0x272a570c11515c1) (w 0x6d44b449cb8f6e 0x29ce4e08a7292d3 0x183a53cc31714f1 0x130457a460f8382))) (q (q (w 0x17462e8800295eb 0xa2e9c5d30005 0x18140de40038b9e 0x181630381bc8b9f) (w 0x6f2303c6090379 0x18340de46098c16 0xe0e32b8382837b 0x16ca205c66b0815)) (q (w 0x1b8c2d9460b8dc2 0x195e37285b28c1b 0x16ca335c6e70b65 0x1ba42fb45b38db6) (w 0x102e374840a8bef 0x179a2f7c6d30bdd 0x194c2f545e78d7a 0x17c632985f08bd7)))) (q (q (q (w 0x197a329c6dd0d2d 0x1b74308465f8dba 0x186636e86188c23 0x18122d9c6dd0b65) (w 0x1b7c1c146058dbe 0x1a5e36686988707 0xa2f0c6cd0bc1 0x1b3430340038d9a)) (q (w 0x196636686588c0f 0x182234cc6b50d35 0x1a1c33346098d6a 0x19de34386768ccf) (w 0x196a2e8c6870ba1 0x19142f1465b8d0e 0x17b632285ec8bc7 0x185a2fac6450be9))) (q (q (w 0x191430f46178c8a 0x18b6322862c8c3f 0x5a2e9c6450ba5 0x70c00b41b38366) (w 0x6e60dc80168387 0x5a0d4c1a9002d 0x6dc00b41b5836a 0x7060e08016836f)) (q (w 0x5a322c793002d 0x1d7c00b46878f4a 0x1ad63d580168d37 0x5a35ec7b3002d) (w 0x1cf400b46cd8f5e 0x1b6e3db80168da7 0x74200bc6f3002d 0x3c0e840098012)))))))) (q (q (q (q (q (q (q (w 0x4e00981d0801f 0x143a0e8c79503a1 0xddc288450f86ee 0x143e28c850e8a23) (w 0x1e9a288c5190a21 0x121c2c54519905e 0x6e61bf81b88b17 0x19120d4c7910351)) (q (w 0x20b4343464586de 0x74641781d08d0f 0x1ad234dc76b0d35 0x20ec35e46b59066) (w 0x1b3641b86cc8d7b 0x1b6a369c7490da5 0x1bfc00b46db907e 0x1b7603289f0802f))) (q (q (w 0x1e043e587c11645 0x130c25d865a8dbf 0x1b8e5af88de8dc3 0xc02372c1f70575) (w 0x240db46e78066 0xd3c1b446e9801e 0x1c06f8a888de7 0x1cf62ec85728dff)) (q (w 0x1744315475f86d6 0x1e4e4cb84208f23 0x16523cac4851531 0x10823d2c591090e) (w 0x6343b047a78ce2 0x1ebe0a783408f57 0x4143d9c0ff0ba5 0x7dc0d947b7831e)))) (q (q (q (w 0x48408d81b8905b 0x27c64f78572905f 0x24b254cc21b0aa1 0x232c2d7492d88a6) (w 0x244d24b2386da 0x14f25afc00f0026 0x19c420e4b6783a6 0x2da603d843f0ce3)) (q (w 0xbea546c2991519 0x26925b5c2b70236 0xed425a4b6d83ee 0x2dc6092876096df) (w 0x2dce2b7890f0835 0x1d825bac5630ab1 0x3c42594b778316 0x2dee2b1856e96f3))) (q (q (w 0x152a5bec0330365 0x13aa5bfc6050d56 0x15f42d54b8182c6 0x2e0e2eb88c905d2) (w 0x12bc57e80db1349 0x139c2748067170b 0x28a25c4c45d170f 0x2c044d24b8b872a)) (q (w 0x16b25c6c4e51592 0x1a725c7c2e90afe 0x45c4d24b918dc2 0x5042744a439486) (w 0x2e560a084ea9727 0x2e5e22983e509cd 0x1bfa328c65106d9 0xe5425a46ff81ca))))) (q (q (q (q (w 0x2e6e01a84b49733 0x193c5cec95d0a15 0x2d7e3e58b5e973f 0x223c011c0230741) (w 0x14ea5d0c43b083a 0x152a5d1c54103a6 0x44c257454b841a 0x13fc2808392974b)) (q (w 0x2e9e45e86748a03 0x106a5d4c1f70a7d 0x1562011c41d0046 0xb2c2ce4bab8a26) (w 0x117c2c74bad8b5e 0x2eb42d44baf8b3e 0x2ec62d08590975b 0x2ece20083fd0835))) (q (q (w 0x106c02a801f0ba5 0x116c33c8bb5883e 0x2ede24e84a101a2 0x16b25dcc3ad1349) (w 0x13da2a5c5a90a96 0x2e125ddc6590d0a 0x13a41fc83ef11a6 0x2e163e587c109ce)) (q (w 0x107c20d805507d1 0x2efe21d850a977b 0x2dda5b7c12716dd 0x2cfa5bbc0f10226) (w 0x150c2b78575080e 0x1efc3e487cf167f 0x11945c34bc18fa6 0x1ab62ea86ac970f)))) (q (q (q (w 0x19f6229867d0939 0x257c2834bc3872a 0x290c2564bc586d2 0x2e141d4899c9487) (w 0x2e163e587c10956 0x2a525e3c15714d1 0x2042e94bc98232 0x180c32e8bcb831a)) (q (w 0x2b4434a80ff072e 0x13d400c850b11f6 0x1cfc3b089a509e6 0x5040ac816302ca) (w 0x139c27483e507f2 0x1dfc3df87c909e2 0x1040fb803c979b 0x2c7437a80f10f72))) (q (q (w 0x269403a807b15d2 0x58c0b28ab70ec2 0x13a41f283f90282 0x27b45b64ae989ce) (w 0x2a0e0b38a8296db 0x14f25e7c5b10f76 0x16a4181854116da 0x2ea44d24bd18b5a)) (q (w 0xd0c15985571753 0xc025e9c4e30682 0x59419d89a503ee 0x16fc5e984ef0aba) (w 0x3c424f4bd38b76 0x1eec5e88bd30af6 0x24fa5e8cbcf0b62 0x16bc2be854116ce)))))) (q (q (q (q (q (w 0x2d9e3dc8a1b0b5a 0x180c3de8ae917a2 0x1a2433d86950c6e 0x2f34282868d1192) (w 0x1f3c21d85b10f76 0x26740b28bb895d3 0x223c1f284e709de 0x27345e78ae9072a)) (q (w 0x1f045e685050d12 0x10ec2d887bb0f96 0x154429e4ae98f9e 0x26941c581f715c2) (w 0x93c5af4bb988da 0xd041a3893505b2 0x2ee407180e513da 0x2ee61fc84ea96bf))) (q (q (w 0x2d9c3de4bd182ce 0x2f4e2dd855c96cf 0x2f5e1fc8bd597a2 0x2d9c5af8bd9846e) (w 0x1f442d887bb0fa6 0x2d7c1ca8b1a96bf 0x114c46d8b9d0c6a 0x27cc3e7843b15d2)) (q (w 0x2ba63e887d30f8a 0x13d41f3806b0815 0xe7407a83550b96 0x127424f86430cb6) (w 0x151c2e78609037a 0x90c147856b0af6 0x16b42d78a0b059e 0x19ec464836906da)))) (q (q (q (w 0x1a24345868d117a 0x1c6c18b850b0d2a 0x1f3c21d87bd15d2 0x1f4c3bf87bf0f92) (w 0x1f442d889f30f8a 0x12742bd88de80d7 0x1a24346867b1192 0x15e447c8b5681eb)) (q (w 0x114c24e86e30cfe 0x10ec07a8505179a 0x1ac3e6839b0f9e 0x1eec4f987c50fa6) (w 0x13b2035c7d10b62 0x19a207ac16707f2 0x1692205cbbd176a 0x279409f456b85ae))) (q (q (w 0x2ba62bd849e8d17 0x234258dc3ad0a7d 0x268424f4b5f8a82 0x2c6a5cec1071343) (w 0xadc4d28b1b83ee 0xe545af4bcd8a26 0x19ec4f7849d0ade 0x2c225afc6890d1e)) (q (w 0x2acc29f86d903a6 0x24ec3dc83ad020e 0x165455480f50532 0x3d628987c10f02) (w 0x3841fc8bcd0575 0x13a4273858f05ae 0x2ace28987810b2a 0x2eac1ca83f91751))))) (q (q (q (q (w 0x2d7c33d8563093a 0x27cc3e2850b0d12 0x11ac22987cf0a26 0x14fc0198a629613) (w 0xfbc27286df075a 0x15a411c4a638a26 0x298c5d5856116bf 0x298e2358513134a)) (q (w 0x2ea61fc816109d5 0x1d82531cab314c6 0x2c243dc8a63173a 0x27cc3e28ab308a6) (w 0x13a407a8b2094c7 0x23441d68b3081eb 0x269450d85af0a82 0x3d42358b0911b6))) (q (q (w 0x1f3c21d8a6317a2 0x1f143e984190f82 0x3d6035851313e6 0x236e29f83d70a75) (w 0x298e28985b70b1d 0x158c2a08ae50f9d 0x137c5e18bab11a2 0x1f1407a84f114c6)) (q (w 0x62a07ac06b13e6 0x14f2559c0f10c06 0x141a572c30314b2 0x2ce43364b099656) (w 0x139c1f287cf13aa 0x3d43e6839b0f9a 0x1f4c3e289f300d6 0x27561a789708cdb)))) (q (q (q (w 0x2edc24e847511bd 0x1a344e6867b1192 0xe6c21d85050d12 0x2cae0ac83409643) (w 0x1efc3bf8b210f9d 0x3d43e6866d09e2 0x1f144f9806b0aee 0x199c5de466d8fa6)) (q (w 0x2c842888bb30d3a 0x1efc3e78b570876 0x23e44b185770efe 0xe6c229849d0cfe) (w 0x19b403587d30f9a 0x1ae3e280f513e6 0x3d61ca80f10969 0xf943b08ad111f6))) (q (q (w 0x13a4273814102c6 0x7dc57282fe8ccf 0x18dc4648b67024e 0xed428586950d1a) (w 0x2b962b18b188cdb 0x173c297861103bd 0x91c2bc859b061a 0x15bc46f85af051e)) (q (w 0x226c4f788c90aea 0x142c344868f0d1a 0x19b43e685430f7a 0x199c23389a50032) (w 0x10ec3e9877f0f92 0x16c43dd8bd10f9e 0x1422333c06b0fa2 0x273434786b71782))))))) (q (q (q (q (q (q (w 0x12b41ca841b12c6 0xf943e689a5022e 0x13a42738b8502ca 0x12b65e887cf0876) (w 0xaf2590c3b50965 0x2e161a18b3985a6 0xeac2594b9d868e 0x1f042b383931787)) (q (w 0x2f444d284b70f96 0x2f363e885b10f76 0xfbc49883ab0725 0x2c8428a8bcd0ab2) (w 0x119c22e89a5022e 0x131c268871b095a 0x2f4433384b7099a 0x1f043e885b10f76))) (q (q (w 0x12b603587d30f96 0x1f3c4d2843b16b9 0xf5425a80f101b6 0x19c0a084b70f02) (w 0x11945c384e909ce 0x2eb2256c06b095a 0x1acc365888b0702 0x91c10382cb0baa)) (q (w 0x23242ba88df0b5e 0x2b8c347868d13de 0x62a123c5430a0a 0x1d840a3866792ce) (w 0x12bc38d80f10226 0x10ec12384b709a2 0x13f43e6873f0f9e 0x16c43e8846514c6)))) (q (q (q (w 0x1ace278877f0f92 0x1f3447d8b7116cd 0xda409a8ac102da 0x13540788af10e36) (w 0x10ec25584b50f7a 0x15e446f47818f9e 0xe541d48b570f9a 0x18dc44d88c90f02)) (q (w 0x1a2434688bd0be2 0x1f3c21d85050d2a 0x290e3e58a428f03 0x13bc1f28b45111d) (w 0xe541d589a502ca 0x12dc268871b1486 0x1f3c21d8bcf0f02 0x8dc33689a48f03))) (q (q (w 0x16ec2ac855d0a2a 0x19b63e7843b0fa2 0x1a541a2863715a5 0x1ee42ae85090b8e) (w 0x3c408c8af1046e 0x1f0449884b3134a 0x157a521c4f10f96 0x145411b854316f6)) (q (w 0xeac1d489a50f9a 0x142434789ef1486 0x19b425b84d10e36 0x1e0423384df09c2) (w 0x13f439f87cf0876 0x1f043e8899d09f6 0x1acc3dd84f10f96 0x19b63e9806b095a))))) (q (q (q (q (w 0xad43dc831105d1 0x16dc2c947818532 0x1c6c34a86370f02 0x12dc26a80f10a0a) (w 0x10ec27884ab096a 0x1dfc3e482468f03 0x1f3c3e6843b1487 0x2b4e1fc8a6894c7)) (q (w 0x298c5a189a502ce 0x26743c083ab0752 0x19b42bb84650f9e 0x12b427886b30f76) (w 0x1ac3e987cb0f82 0x1684157859080d7 0x13ac071846c895b 0x15041ca85388cdb))) (q (q (w 0x1e061cd849c8d67 0x298e33d84530939 0xbe2035c06b0f8d 0xc0c1b44af1856a) (w 0x2d160918b209687 0x2d765de8665134d 0x7e25b3c90f0ae5 0x2dc629d85390076)) (q (w 0xc0417f82d1057d 0x2ef609081f716f7 0x2d925e6c4b70a15 0x2f3e0cc84b300ea) (w 0x242a5edc5c70685 0x49c590490b8906 0x114c5c98b1c97bb 0x2f7e33483e89727)))) (q (q (q (w 0x224624584131121 0x13a2336c66d09cd 0xfbc5654be182a6 0xd0c07082bc9597) (w 0x174c3344be3867e 0x2dd61f28b7497cb 0xcfa5f3c2b30601 0x16525f4c2b5045a)) (q (w 0x3dc0c54beb88d6 0x2fbe209839297db 0xd0a5f8c2b50681 0x19542884bf382c6) (w 0x115c5f283e88cab 0x127402a801f0702 0x19ec447841f176e 0x14144d18689139a))) (q (q (w 0xad4588401f8876 0x194e32985ce9347 0xebc29c4be58a22 0x2fde241890297eb) (w 0x1eae03a8a550f55 0xe4a1f5c3eb0cd9 0x2444d24bf987da 0x295445a4bfb812e)) (q (w 0x121c48148b58062 0xe3c1f54bfd8922 0x6340a287b687d7 0xe4017813e8f6f) (w 0x5043d544938926 0x3006348857297ff 0x10aa601c50109d5 0x30161fb856100c2)))))) (q (q (q (q (q (w 0x1722245c48b17ed 0x119c5ff458b8b16 0x2fde1f9890309d6 0x2d6c2ae80df1169) (w 0x22442dd89430892 0x1a543018bf7133a 0x29b43e587c10a12 0x1f0c1f9896d0862)) (q (w 0x269245ac7c700d6 0x30145808239147a 0xfcc2ac856104a6 0x1f3458a87ce97ff) (w 0x15645ff84310ac6 0x1f1c1f988b50a2a 0x22d603587c30fa6 0x240c27580e31719))) (q (q (w 0xe944ce8b1587e6 0x1f2c3e083f3084e 0x24a25c6c06b0f86 0x504071849d0f56) (w 0xfcc48184eb08a6 0x1eec5b6871a8f57 0x27541818a1b062e 0x1574446806106da)) (q (w 0x224c2248aab0e7e 0x1eac4ce84fd0b76 0x22f43e587c10f7a 0x19ec1f986950c06) (w 0x1f0c21885050d12 0x1f145c687cf00d6 0x59433e84ee8f77 0x2c0411c8395134a)))) (q (q (q (w 0x94c3e28c05084e 0x19f61f985590ac2 0x19f42188b050f9d 0x14541f985590ac6) (w 0x22d44f987bb0f9a 0x1f4c3e3806b0f86 0x1eee46c85068cfb 0x1752330c3830cc1)) (q (w 0xba245ac28b051e 0x11942c7457f8afe 0x103e2078a7091b3 0xe9446883dd084d) (w 0x144c1f98acb0dbe 0x1b7e33e806b0f86 0xfcc1ca8aff048d 0x165c2c7850d16ae))) (q (q (w 0x1a3444d88c911be 0x15dc3bf87c90d12 0x141c123c7cd0f9e 0x1dfe03587c308ca) (w 0x11142168bfb0de9 0x12741ca8a430862 0x91c33d845308d6 0x15dc03587c30d12)) (q (w 0x1f1428387cf0f9a 0x1f1c3e986df0efe 0x59c56c42478cfa 0x1bd61fb842a8dbf) (w 0x1dfe234811f095d 0x1f26235816509dd 0x2e1a45cc3ed1171 0x1f2c3e08887148e))))) (q (q (q (q (w 0x1f0c12384b713e6 0x91e33e87c700d6 0x1a5233ec469095d 0xe3c26b4929917e) (w 0xb4c15d4a1b8712 0x291e15c83469487 0x142a582c65b0d91 0xe545004b57897e)) (q (w 0x2db61d9842e9403 0x1a24301867b0f55 0x10c43e3850b0d2a 0x1f0c12384f1162a) (w 0x118c27447ab80d6 0x2e362358be0970f 0x2f860fb83b30a79 0xebc25980df16b5))) (q (q (w 0x14e41ef890697ff 0x2d065a0850a980f 0xc43448bcd1641 0x17c5fb89a50bf2) (w 0x10c423384eb085e 0x1f1c58a890307e6 0x1f0c1d7824709e2 0x27cc3d549a580d6)) (q (w 0x26943e287c70f57 0x10c45728558934b 0x1f3c2a18b1507e6 0x1f1c03587c30fa6) (w 0x1f3428a824709e2 0x10541c947cf934a 0x250c3018b7695cb 0x13ac1c986c10282)))) (q (q (q (w 0x2c541f98acb1782 0x1f0c27887cb0f82 0x13445c4871b00d6 0x13c43e989f3099a) (w 0x12dc4d285150f9a 0x1f3c23b87c70a06 0x41c5524503848e 0x13c423289028e37)) (q (w 0x1ac3e18503048e 0x91e348857480d7 0x1f12281c445125e 0x1ae3e3806b0f56) (w 0x12aa3d5c5430ae9 0x2aba3e1c4650746 0x300449747cb81ee 0x91c28547cd888a))) (q (q (w 0xf7c10c8550848f 0x269628989068f9f 0x27ce01b80df0365 0x1f9a58ac1230331) (w 0x267c3f48b210f56 0x10f428584b70fda 0x257432689ef0fba 0x24ba5bbc7e10c9e)) (q (w 0xecc2068b21133e 0x1f843f685430fce 0xec4259440d8dee 0x111420685749713) (w 0x193c4ae864d13de 0x1fa437b8b770fc2 0x2c02206c36b033e 0x9d43dc4b7787e6))))))))) (q (q (q (q (q (q (q (q (w 0x1f9a5e0c279050a 0x15d42a085430a7a 0x267c285868f13de 0x1fa25e6c7e10fda) (w 0x13c45dc4bf78876 0xd0a604c1611773 0x1f542df8c0b846e 0x1f7c23287eb0b62)) (q (w 0x13bc2758453093e 0x5840cc80f107f2 0x302428386890cf6 0x303e1a187d4981b) (w 0xdac608c3290692 0x18437b828304c6 0x303403a808d12b6 0x141c34a88bd1326))) (q (q (w 0x30263c281611812 0x142a606c2350ab9 0xd0a609c3171252 0x5843c24c158462) (w 0x101423d82c8982f 0x5f40bd8207048a 0x5f62b1855c82f7 0x91624b899f1811)) (q (w 0x1fa2164c3e502f9 0x2f343f44405850e 0x1f8421e840508f7 0xd43ee87b90dee) (w 0x29c05280930066 0x9143f04bcd892e 0x2f3420c80b1001a 0x13ba122c0b504b6)))) (q (q (q (w 0x304260cc3f308d6 0x22f4131836b043e 0x24bc49b869511aa 0x1fb44cf87e9088a) (w 0x1f84202849700ea 0x1f74050878502ba 0x303a122cbcd048a 0x98c1a4834f043e)) (q (w 0x1a5445e899306d6 0x1c743a084c10a16 0xa1421d819f033a 0x2343c2815d0fd2) (w 0x1d404d87dd179a 0x9163f082450dee 0xc54124804f140d 0xdac05b839d0626))) (q (q (w 0x17ac20f841d06da 0x24dc34a89cd117a 0x1114148850b0f9a 0x1f643f687e90fc2) (w 0x267c06387e30f06 0x2f344ad849700ea 0x1ee404c86f712b2 0x13ba027c7d7048a)) (q (w 0x91623384b5084a 0x6f21cec3170fd9 0x17441248315058e 0xa41b5836d0ae6) (w 0x107445e89ef00b2 0x1a3c1318265083e 0x142c46a89cd0d2a 0x1f643ee843b126e))))) (q (q (q (q (w 0x109614287e30f06 0xb1c026801d140d 0xdb405b80b9062a 0x22f42f5824106d6) (w 0x235434a826304ca 0xa1449b87cd125e 0x109404d86f7088a 0x1f643f687e90fae)) (q (w 0x31c03a87e30f06 0x47425b89b4884b 0x1f84212804f0fbe 0x2f36089871c884b) (w 0x273425b84d1179e 0x1fb43f489371812 0x101402f804f0fbe 0x1f8405087dd087a))) (q (q (w 0x10943c2808d0dee 0x225c1d044258fae 0x173c3f687e90cbe 0x99411f82c70406) (w 0x1f5c1b5836d04c6 0x27bc05c841f078e 0x22f44c985eb139a 0x142c34a86890d1e)) (q (w 0x96c03a87e30f06 0xc425984b70032 0x10f401a804f0fbe 0x10143f080a70fba) (w 0x101621280930dee 0x12d425b83950bbd 0x8cc1a34425895e 0x10f42338424981f)))) (q (q (q (w 0x26437b895900ea 0x1ee4052895b023a 0x1f8402787df080a 0x10161a7836a809f) (w 0x1fb44cf84d11799 0x256e289856092b3 0x1c7445e839d06d1 0x1d043ea834f033e)) (q (w 0x2f3637b87d7033a 0x304628584d10fd9 0x10c45fb8b770fb9 0x305c0cf871d1822) (w 0x1a5437b87e102ba 0x24325e6c163179a 0x29ec1d884b30906 0x13c5e087e8921b))) (q (q (w 0xa443f44bc18fae 0x1d040d3834f081a 0x305c0b181510faa 0x2d4027819302ba) (w 0x1f7205ac7d7179a 0x10c4216840d97ee 0x13c05a81990072 0xe401b8bc108f6)) (q (w 0x13c05a81990246 0x8dc1a3447b8fc2 0x141c27889329783 0x1304250867b0d12) (w 0x37c08e871d0fbe 0x3c41fa87850212 0x1f8423d80b50332 0x13c215842d072a)))))) (q (q (q (q (q (w 0x30461f9842a979b 0x47438e84c10fbd 0x2e2c55c4c178212 0x2564604811d0fbe) (w 0x6640788bcd0862 0x11ec3eb804f016a 0x15ec3f54bcd8fc2 0x127c2d685970b26)) (q (w 0x1a24346867b1192 0x1fa418b843b0a16 0x1f743eb80f10fda 0x305c06e80df179a) (w 0x1f7c084871d0fc2 0x13c05a8199023a 0x6644ac8c08979b 0x2d45e687e1009e))) (q (q (w 0x2f12027c47b0fae 0x98a05ac4d1062e 0x52c2e9447b9162 0x9fc2e749598292) (w 0x155c13b4bcd84f6 0x305e0fa853f1813 0x306e13d827f0379 0xd1a60ec16309dd)) (q (w 0x30861a18c1f85a6 0x1f94009800f0f09 0x309618a85d49847 0x308a613c1590685) (w 0x120c2c74c238012 0xd741a14c29891a 0x30b604a82749857 0xd0a617c1891571)))) (q (q (q (w 0x144c6144c318466 0x57408481989867 0x30de051842e986b 0x30e652581ff04ed) (w 0x139a61dc03b04ed 0x229261ec4eb01c6 0x7a429d48a581f2 0x227644e852e987f)) (q (w 0x136a620c9cf0839 0x2eb226cc4d90716 0x1f9461144db960a 0x2eb615c8340960b) (w 0x2c8a611c09d04e9 0x14c2591c2850a86 0x150c476c5af11da 0x1e1449d8bea9887))) (q (q (w 0x7a41374c458fb6 0xd0c070833e988f 0x36c56487849893 0xb14364859c9897) (w 0x106c1ff856e8d93 0x1adc3538673086a 0x25c2164c4d9136 0x26742744c4f8762)) (q (w 0x314e350852e98a3 0x315625589f30965 0x14fc2a081d31429 0x264c1314c578a72) (w 0x18a41324c59843e 0x25f64be86a88c53 0x66253ec8e714f9 0x290262dc11d02ba))))) (q (q (q (q (w 0x3740db4c5d8616 0x13ac2428bee98bf 0x31861e98bef89de 0x16542c782d70575) (w 0x10b448584b298c7 0xee61ea83b89217 0x1652632c4b5095e 0xb5c2ca4c6788ca)) (q (w 0x281a634c4650b1e 0xaec2ca4c6b847e 0x2e72634c46518d2 0x7cc17f4c6d8462) (w 0x6d40d9827698df 0xde41bd8a8498e3 0x31d609e81a698e7 0x14e429f821503f1))) (q (q (w 0x76c18087e098ef 0x29ec24184b298f3 0x2d7c2ac4c7b8762 0xf7c29e4b5f8ac2) (w 0x23fe47f82e898fb 0x10aa63fc3af0a7d 0xe4a630c42f18c2 0xebc63b4c818752)) (q (w 0x32161f985609907 0x71c10882bf05f5 0x281a643cb7b03fa 0x173a644c1dd03ae) (w 0x19841cf4c8b8c32 0x104c228466186e2 0x323e15082e6991b 0x14842918bf510d9)))) (q (q (q (w 0x29b44858ac49923 0x22c4130490b875e 0xf7c1eb84b29163 0x191c4bb82e69927) (w 0x325e27284b4992b 0x12d425780350771 0xcc01a853e8773 0x12bc1d48a7c9933)) (q (w 0x12ca64dc9c1096a 0xa145084c9d8752 0x32861a48a10993f 0x662651c4b70965) (w 0x13aa652c15d01be 0x255a653c15109fa 0x14fa654c1210236 0x87c0be4cab8072))) (q (q (w 0x11b424284ea995b 0x340964caf969a 0x48462f412d800a 0x11b2658c2ff05f2) (w 0x76c4314485890a 0x32d606f85929967 0x32de1c9846118a1 0x66265cc1d304c1)) (q (w 0x29c4fc4cbb80ea 0x32fe10f8c48997b 0x1582660c59712f5 0x2d2a661c55b0822) (w 0x1fd437c8765087e 0x27f614289fc998b 0x331e03e808b0de1 0x331c3b680790e01))))))) (q (q (q (q (q (q (w 0x332e1cd841e9993 0x2c62666c43f0ae9 0x32cc3f04b198876 0x3106620850a9967) (w 0x41c24f4ccf8876 0x1db40a3874a99a3 0x51c3ab4cd38fea 0x2aba66ac8010ef2)) (q (w 0x10ec20e4cd7820e 0x21ec1cd842099b3 0xa144054cdb9096 0x202c045876699bb) (w 0x158c5b3888e99bf 0x10ec2b0855b07ca 0x12742c0852c96cf 0x33861cd867b1136))) (q (q (w 0x21d400780090d79 0x3c004878899c7 0x17c5be4ce58ffa 0x33925bec27304de) (w 0x57c1a14ce58026 0xd0c6248b7c99cf 0x33ae12a860e99d3 0x1dd4004800f0d35)) (q (w 0x1e32676c7750026 0x204c004800f0026 0x7c408a830099df 0x33ce052878c99e3) (w 0x33d604f80a50385 0x2e92679c09f19e5 0x1eec2d6413d827a 0x56c0af878c8f77)))) (q (q (q (w 0xb441778320974b 0x3942774cf78422 0x33ee46d83b699f3 0x203267ec5130a7d) (w 0x14ea67fc8150736 0xb6419f4d018a26 0x85c108826e9a07 0x341e44d852e9a0b)) (q (w 0x9da684c35b17c5 0x15a42ad4d0b8452 0xd0a687c2291a1b 0x340a688c2251492) (w 0x11144254d0385a2 0x13443894d13887a 0x11145604d158eb6 0x34661d584dc9a2f))) (q (q (w 0x319268dc9cd0839 0x27c00b4d1d88d2 0x66268fc0a50132 0x26e2690c123014a) (w 0x7c41804d23824a 0x23404989b89a4b 0xaf41a04d27824a 0x34ae11583429a53)) (q (w 0x1f72694ca031a51 0x18c5344d2d8736 0x34c611985609a5f 0x9d2699c4d10f99) (w 0x34de64c8d3583ea 0xa540f3809504d9 0x34ee64a83669a73 0x34f6018803704e9))))) (q (q (q (q (w 0x34fe1fc815709d5 0x35062ad80690ab1 0x761e8801d007d 0x11362268389089d) (w 0xa14227c5430ae1 0x12744cb841a9a87 0x309e1ae8c26932f 0x5a26a2c5b10ef5)) (q (w 0x5642744d4780ce 0x86c1ef85509a93 0xf7c1ea88d09a97 0xfb42b38baa9a9b) (w 0x1e5423089029a9f 0x1dac1d28d4f0726 0xeda6a7c5130eea 0x7a446d8d519936))) (q (q (w 0x144c3ba8ced0472 0x35426a9c0691a9e 0x7141148b7107ae 0xadc07080dd1aa6) (w 0x1dd400380e50562 0x2bba158cd4f0a26 0x35461c98aef88c2 0xac434d83ad07de)) (q (w 0x1a428987750ed6 0xfbc54d83928563 0xeb428987750ed6 0x1dac158893b0676) (w 0x11ac34d42b180d2 0x16543d28b3d075a 0x1dd43b580690562 0xfe434d42b18a26)))) (q (q (q (w 0x25941324d5388d6 0x354c2da858e9aab 0x144c158855b075a 0x1dd41588cc31aa2) (w 0x2c7a158c5130ed6 0x2eac3ba876b15de 0x312577c5130562 0x99c1308cc904f2)) (q (w 0x107c21f8778963f 0x331e06286f1198e 0x2dc46a8c2ab1761 0x19cc663820f19da) (w 0x1743b08b1f0c4e 0x1db41ca8a2b046a 0x158410f8bab04a6 0xf641eb83d30562))) (q (q (w 0x2bbc46d81d31a9e 0x1704276405d8a26 0x11ac2c7859501c2 0x2bbc1d6805d0d36) (w 0x17628982b11756 0x8bc63b8d5119d9 0x14fc10a8005046a 0x8be02e88d10a26)) (q (w 0xabc34d81f50471 0x16842c7859101ca 0x174289853f0396 0x1b9434d42af845e) (w 0x1c15b8c768563 0x8a45f5853f0562 0xabc676822d045e 0x2344289853f042a)))))) (q (q (q (q (q (w 0x11143b842b180ba 0x98446a86b70aea 0x326406286f1050e 0xac41ee83e10d36) (w 0x8a43b087790aa2 0xabc676824d04a2 0x74c2a0821f045e 0x2344289853f042a)) (q (w 0x1b2c2ce422f80ba 0x16ac13e85d50996 0x1b3c2b889410b5e 0xb9c319897713de) (w 0xdc09f87150622 0x1dcc3ae825b18ee 0x9463b1853f03a6 0x9443b081f51aa5))) (q (q (w 0xa6415582d105aa 0xb042d0858f0b22 0x15446038ced07c2 0x1dd42b4877d0ef2) (w 0x14fc10a85410aee 0x158c2b0805d11a2 0x176289822f0ab6 0x1caa117c3dd0aa1)) (q (w 0x21a2128c4bf098a 0xabe12887370982 0xac642884d10e51 0x21721d6c4d10e29) (w 0x255a265c2af0562 0xf5c58544ed9372 0x18413746e58956 0xbe406e82be8ec3)))) (q (q (q (w 0x12fc40d494185fe 0x1d863b0827495df 0x9d2585c05d0ef5 0x63a58fc219042a) (w 0x8c462f4cc78c06 0x13a26a7c3410686 0x22c3ee4d5389e2 0x25861a789609aaf)) (q (w 0x3566084810f0f09 0x2fea4f9c37d13e5 0x4946544bfb813a 0x94612882b09953) (w 0x72158c37b081d 0x4446ac401d840a 0x103e00986e8840b 0x3492364c57d0d91))) (q (q (w 0x2c48646e9824e 0x24c60058930921b 0x2d425dec0071779 0x294c5f74b518982) (w 0x32260d58c8897df 0x103a53eca5314f9 0x34636440f83a2 0x33963fe8ce498db)) (q (w 0x2dea5cdc0311735 0x1c0b44d2583e2 0x2bb41db4d59800a 0x3182576c8d10a26) (w 0xa40ef4d5b87e6 0x1bbc21e874a9abb 0x4400a878c9abf 0x358e16982fa9ac3))))) (q (q (q (q (w 0xc026b2c03105fd 0x7026b3c11b056e 0xaac15b8cef044e 0x1945be42279ac2) (w 0x14ec46d85509ac3 0x35ae2c685149ad3 0x15326b6c61303bd 0x7c40d946ad8d5a)) (q (w 0x10fc4214d6f9962 0xe462f4d718e0a 0x284e0548a129ae7 0x35d643e85431109) (w 0x1b6a6bbc01318e1 0x21e4004800f0026 0x33ee67d853e9af3 0x35ee00283f70b99))) (q (q (w 0x27026bec3f518c1 0x35fe00589571952 0x4a26c0c487095d 0x17c0574d8381b6) (w 0x361e08c82fa9b0b 0x6e248ac9150171 0x1484004800f0026 0x362e154840e9b13)) (q (w 0x190a6c6c0130365 0x150c2d546098c12 0x59467c83408c87 0x2db60548b6c99f3) (w 0x2bf26c7c23319d1 0x50c2e94d9188ca 0x5642754d93828a 0x362c1ac83429b2b)))) (q (q (q (w 0x25413b4d97868e 0x366e14a8d8a9b33 0xbe26cec0db068d 0x2c466c58b1103ee) (w 0xbea6cfc03905fd 0x368615a8af1006e 0xdc0f58d8b05f5 0x369645a865c9b47)) (q (w 0x29c26d3c05f0d35 0x12bc25a89c107aa 0x36a65df877094e3 0x23726d5c05f13b1) (w 0xe6c2514dad888a 0x35960198d649b5f 0x369a6d8c1f104ed 0x158c2b84da78062))) (q (q (w 0x36d651589189b67 0x35b26dbc2870de1 0x8646b44d6d8c0a 0x36ee06d869a9b73) (w 0xbe26dec11f05f5 0x114c6a94dbf83e6 0xbfc0f68d8a9aa7 0x7b467d4dc185f6)) (q (w 0x371609382fe9b87 0x1db26e3c16516f9 0xe6c5db4dc98736 0x2a741bc83ba976f) (w 0x3ec50a43bb87e6 0x31ba50ac311098a 0xa841744dcb824a 0x340c6828d888543)))))))) (q (q (q (q (q (q (q (w 0x37046b982f89b9b 0x14ec29f89df0436 0xd5c1a04d7383da 0x1940348a689b9f) (w 0x46c09087189ba3 0x37561128c489ba7 0x375e00980090369 0x4c00780090f31)) (q (w 0x76c3ee4dd9908e 0x229c2974ddb9092 0x22a6454852e914f 0x1e226eec5b119c9) (w 0x21326efc6bd0b62 0x16c443e4de180fa 0x1ca26f2c7ff1bc7 0x1a926f3c10701ee))) (q (q (w 0x243d046a583b6 0x1fda6f4c00f0026 0x37ae38f876501f2 0x379c38e80f90fbd) (w 0x37b600780169bcf 0x1ad26f4c8611bd1 0x21b400780130012 0x338e0098ce29bdf)) (q (w 0x259613189650839 0x37c63f681db10fd 0x11944738a7109d1 0x11cc2008a049be7) (w 0x142c01483c101aa 0x12fc250849f0a0e 0x1fc43fd87870fee 0xf5c1ef88869beb)))) (q (q (q (w 0xf4c1ed888687af 0x6dc1fa86e487a7 0x221c2c9853501ba 0xac424887951b22) (w 0x37cc53483d70726 0x119427488e714a6 0x2c3404588e28563 0x1246045842087af)) (q (w 0x41c17545358736 0x9840298c6a8dcb 0x384634479584ca 0x346425a48e398ce) (w 0x364409388d31852 0x19419d87a111c6 0x319c070882710c2 0x163c2db84e691c7))) (q (q (w 0x10d45c885109a33 0x232420d8b2711be 0x18f41cd896311f2 0x238c19988510c7e) (w 0x156c42183e5043e 0x20944808d191596 0x165414c857710be 0x163c2da81410b2e)) (q (w 0x317a5c8c86510d2 0xbfc17c8d19822a 0x944181860103a6 0x29ac46f85ab0a62) (w 0x22ac43488271192 0xdaa6fbc52910ca 0x22d40de8df9869a 0x1b3c2d58313062a))))) (q (q (q (q (w 0x1a742888b271136 0x209425d86e10cba 0x203c434879f10be 0xe4c1df85291156) (w 0x21842cf882707de 0x19bc20d84350c96 0xe6c2cb83f91bee 0x21941f2884310a2)) (q (w 0x37ee2d888671202 0xd3445a888b0ae1 0x1a5c5c886af0696 0x143428884e90d3e) (w 0x37ec37188ef08a6 0x19bc35c841b086a 0x217c1f283f91bee 0x22ac40788690f3e))) (q (q (w 0x16dc2cb852910ca 0x240442188510736 0x1aa371c5b110ce 0x49c13b87e103b6) (w 0x36c0e987a11736 0xe5444d84b50a5e 0x21a42d488ef0d9e 0x165c29488651156)) (q (w 0x1b8c23284e907f2 0x16dc46285570a1a 0x2e462d888670b6a 0x2bf425780db0f41) (w 0x2e44471855a9bf7 0x11942748dfb096e 0x23141fc83ef0dc6 0x16c443385b50b6e)))) (q (q (q (w 0x49c5cc8af28dc7 0xb4c39582bb062e 0x154c1f785c911a6 0x203c413886109c6) (w 0x238e070850d10ca 0x13f453881231ab1 0x1e8447184e709f6 0x238e4308dfb01c2)) (q (w 0x1f8430088ff0b5d 0x37cc0788c5f024e 0xc94413886111c6 0x14a443288ab10d2) (w 0x11942c9829911b2 0x238e37185b110ce 0xfe42ae85bb09cd 0x12ba47fc4651ba2))) (q (q (w 0x238c25b8afd18be 0x209c232859311fe 0x238e37185b110ce 0xa140e9826f0f8d) (w 0x18dc1b3893f04f2 0xd3c59386a9117a 0x13f4421874f0736 0x1f8430083f30aae)) (q (w 0x38415b84ef09d2 0x2144432880f10d2 0xa642c7850d11c6 0x1b8c2d888670b26) (w 0x7c417687e095e7 0x174c13b80ff03a6 0x1dc429a80810f8e 0x10846b88075033e)))))) (q (q (q (q (q (w 0x18dc339865d0836 0x2c9c35486a7189a 0xfcc2ab88430736 0x1e7c42f882507ca) (w 0x143429488651156 0x219c2c982990b1e 0x12ec12886e30b62 0x21a447188510986)) (q (w 0xc0c50c4b918032 0xd3c087813f0666 0x1d3c6ac89e5043e 0x13f40a080450aba) (w 0x13bc51d85bb09f2 0x209c4308b9109ce 0x164c14c880f064a 0x12dc37185b110ce))) (q (q (w 0x116471886904a2 0x13bc2dd80650ab9 0x180250cc3f909ce 0x16bc0e983031962) (w 0x18f447c88c90a5e 0x87c1a783330c7e 0x5042ae874f1ab2 0x139c27785bb09fa)) (q (w 0x203c4348325104e 0x163c28688651156 0x16c443385930532 0x28643d080450dc6) (w 0x136a31ecaf30a52 0x106c24e843908ea 0x313433986810d9e 0x2c9c47786a71136)))) (q (q (q (w 0xf941f988430736 0x28643d080450c7a 0x20942c7850d15e6 0x16c4433886910be) (w 0x1b8c29488651156 0x1caa022c8e310a2 0x18f618b82ff022a 0x16bc0e983030c02)) (q (w 0x19ec47c86cf0a62 0x203c434849d0cfe 0x214429488651156 0x18fe022845311c6) (w 0x93c15d8ae11bd1 0x158c2e4855b05a6 0x1a74370843516e6 0x209428685110b22))) (q (q (w 0x2bce432886710be 0x67c3b880810f65 0x106c21084a31ae2 0x313433986810cba) (w 0x12ec5798b270d4e 0xefc1cd863f04a2 0x137c1f983931086 0x209443083e507de)) (q (w 0xc94413879f10be 0x14a443288ab10d2 0x114c47188510dc6 0x219c022846b08c2) (w 0xcca3d9c0190b62 0x2f2a579c59d0696 0x67c3b8895901fe 0x313432e8b5d1ae2))))) (q (q (q (q (w 0x1e7c42f88250832 0x130c25d801910ca 0x19cc354860310d2 0x111c3824b738d4e) (w 0x2c0421885750522 0x128a5c8c82710c2 0x2e44421839b16e6 0x1a9c44d86810d6e)) (q (w 0x14a443288ab101e 0x114230845310a2 0x9443d985b110ce 0x37da340c8e310d2) (w 0x1b0435c85dd15e6 0x13ac21a81410ade 0x16ec10f86e10d8e 0x1a7434c82990ac6))) (q (q (w 0x14442c885590ac2 0x20941cd852d0a1a 0x2194455880f10be 0x12ec3d986e30a52) (w 0x1a0443488e310a2 0x219c022846b0f42 0x2a444944bb8b62 0x1b865658b5f0726)) (q (w 0xc4371cc7900d5 0xe540e9842f0152 0x14342c68b270a5e 0x1a0425d88430dc2) (w 0x21a4192882710c2 0x118429488651156 0x11423587a10f66 0x14ba25dc5b110ce)))) (q (q (q (w 0xcc018889b0dc6 0x1adc286858d0152 0x210c5c886e1085e 0x12ec31f83950736) (w 0x209c43087a10f66 0x2194455880f064a 0x118447188510a52 0x16c4433804508d6)) (q (w 0x15742dd84ea808b 0x12ee1fc806100be 0x1ac296828512f9 0x1d3c11a850d069e) (w 0x16ec27e855d0ab2 0xfe443288ab101e 0x12ec6bd88430736 0x238c42880450a52))) (q (q (w 0x350c13c8a4c8c7f 0x226c45e86b706d6 0x158c1a7852d0d52 0x15842ae874f0a1a) (w 0x18fc275806502ae 0x12ec6bd88430736 0x238c428804507f2 0x21a440788651156)) (q (w 0x35ac1a340458a52 0x2d340b382370ac2 0x1143fc85290a5b 0xa1451a8d428c7f) (w 0x34441078de88d03 0xd0c169827304ee 0x76c69d46e1868e 0xa1440787e10c02))))))) (q (q (q (q (q (q (w 0x18fe1fc863e8dc7 0x3332371c6e3101d 0xa4442183690bb2 0x34e437087050152) (w 0xcd449d86e30f8e 0x18fc4138299066e 0x21a44328543101e 0xd6c6f483490c02)) (q (w 0xcde02287f906ae 0x1b8660784e511e9 0xa140ed889d06cd 0x164c28686e10f8e) (w 0x150c40783370b22 0x18043f0886910ca 0x1fe42de85b90692 0x22c41b34337808a))) (q (q (w 0x8cc3e3828503b6 0xcdc28a855b043e 0x1fe429483490b7a 0x1f84432880f008a) (w 0x15e429743378c02 0x232453586e18b56 0x98451385708dc7 0x145437186230d72)) (q (w 0x21a42a1852910ce 0x1ece432880f050a 0x14bc2b1850d0ab5 0x18cc4f788f90ae2) (w 0x87c19f829905ce 0x21a42a180450ff2 0x203c14283370c02 0x18ce3f081db10ca)))) (q (q (q (w 0x14bc44ec5971519 0x175c53585ab127e 0x98431188e39192 0xa140ed87b30c66) (w 0x21a44328543101e 0x219a319c6010fc2 0x16ac49f852f113a 0x23242eb8a6b0dc6)) (q (w 0x21a44328543101e 0x36ca371c6010fc2 0x8cc674855b04f2 0x150c02287f9104e) (w 0x1f1c19b886910ca 0x1ae637186b90c66 0xcfc31b8299127d 0x143429782330d52))) (q (q (w 0x203c02287f90d72 0x1f8443488650a86 0x1ae631987c7066e 0x210c3828a351999) (w 0x1e8413c80a9012a 0x8cc48c8c4919d2 0x74c371c80f104e 0xcdc31987c70d72)) (q (w 0x18fc02287f90c02 0xcde43488650a86 0xc0417d82111bd1 0x312406d835706b6) (w 0x18ce1598233181e 0xd6c6b28d051bd1 0x8cc371891906ae 0x18cc3d081f110ca))))) (q (q (q (q (w 0x1ae4181863c8d73 0x21a431987a103e2 0xc5c5914633901e 0x1ae639584cb0c7b) (w 0x203c17f8127022a 0x150c19b86330f8e 0x1fe431f886910ca 0x132c59146e3808a)) (q (w 0x22760938115104f 0x2bf425983ab0dd5 0x158c25b82510ab2 0x2b2c43086811646) (w 0xc0c44e8a8f0a2a 0x150c31987c70dc6 0x203c43285290c7e 0x1143fc833710d2))) (q (q (w 0x29361168d0c944f 0x14545138ae11bd2 0x22741808a8f0552 0x1f1c40786e30606) (w 0x21942a183370c66 0x1143fc863f10d2 0xd6c5f446e38a52 0x87c28688a8913b)) (q (w 0x22746f48d031762 0xa143d982b51346 0x21a42a186330f8e 0x14a402287f90c7e) (w 0x7ac0e98865101e 0x29323d9c3370dc6 0x36846d188a98a2a 0x218437187b30606)))) (q (q (q (w 0xcdc02287f90a52 0xc5c4f6872a8dc7 0x36f441347b38606 0x150c31987c713da) (w 0x1e843d982b310ca 0x203c19b863f0dc6 0x268e02287f910d2 0x2f9c085811f104d)) (q (w 0x1e843d989a3131e 0xcdc31987c70dc6 0x21a440788650a86 0x18fc02287f90a52) (w 0xd1c2ab8aa8808b 0xcde0b287c908d6 0x11945cd8a6f1231 0x18fe142836a8c67))) (q (q (w 0xbfa371c30b06d1 0xa7c17647b39b46 0x209e62f8cb4853f 0x268e08681170369) (w 0x253a513c08b1085 0x22c0c74a8d8116 0x2d362d8886695e7 0x2dce141807913c5)) (q (w 0x205a316c62d0d95 0x29fa5c8ca5d111a 0x2e844204a7f8396 0x21742658c129733) (w 0x20325d0c72910a2 0x21025e5c8591a86 0x304e2ac8be987e6 0xd9a626c3951539)))))) (q (q (q (q (q (w 0x1952465c5af1196 0x16ac2ba85790882 0x192c32688c913de 0x195626684c706ce) (w 0x8cc28885b10fed 0x158c32d855b0d3a 0x27bc2ba85710882 0x143442988210c9a)) (q (w 0x10ec2b18c1298f3 0x19344f785750ae2 0x217442c85430a1a 0x32c61b58c1390a2) (w 0x2f9265ac233184d 0x255a5f2c5b1069a 0x15a40338d8b15c2 0x15842ad833f0686))) (q (q (w 0x2f943fb823313da 0xc0c18a89990626 0x13342658c7906da 0x1e6c42a8853098e) (w 0x32c41a488510a1a 0x31e642c885d0a86 0x33a419f85691b35 0x2f943fb82330ab6)) (q (w 0x1c0c18a89990626 0x31e4609850306da 0x214c4288cb10692 0x1434411879b10aa) (w 0x31e642e88590a86 0xdb232ac6551195 0x2b8458848cb9826 0x35041168b1192ae)))) (q (q (q (w 0x304e4f688550ab6 0x2f444ab81150f65 0x27b460985bb0ad2 0xc4c3948be50fee) (w 0xc0c18a8999062e 0x214c63c8cb11196 0x2174286879b10aa 0x110459f85089197)) (q (w 0x131c266865d17cb 0x1a745f2865a98f3 0x131c26685790a22 0x27bc4ae85af0b56) (w 0x192c326864f1192 0x33a22bcc54306d2 0x2f96119855b0b7a 0x1754189834b0af1))) (q (q (w 0x1fdc2d885110d3e 0xa3c3e2885117ca 0x232c13c82850516 0x208c3cd88531042) (w 0x203442c885d0a1a 0x167445a86ca8af3 0x16bc2d584c7059e 0x28d42b846cb86d2)) (q (w 0x99402982229197 0x133456d405384c2 0x2b6e2b18d40946b 0x32c60fb811505fd) (w 0x35ca599c1f51665 0x7cc6b48761038a 0x34f43b089569a1b 0x36e269dcc6f03e6))))) (q (q (q (w 0x3436686895103e6 0x984131802103c5 0x35ae69b89569a87 0x34ec63780dd05f1) (w 0x7cc6b482190436 0x15e442b850d12a2 0x175411d879c9a77 0x24fc14c829b1762)) (q (w 0x152429d81d303d2 0x16c432a885b0a82 0x14343cd88531042 0x1f7c42e885910ae) (w 0x25dc2bc850f0d3e 0x34ec4cc836d0c8e 0x323c2ce4d7390a2 0x16bc2d581d3098e))) (q (w 0x175410085491ad2 0x23246b9834d0696 0xdb4323864b12ee 0x215c286879b10a6) (w 0x1f7c428885d10b2 0x1b1c34f8d3b1332 0x1b1e2bc850f0d32 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,1188999232510689289),(15,18943791092408439989870880025708347426),(17,827042477460455760500823244872),(34,843872),(39,12215115830),(41,91284893901607603404111910),(46,133606166216734),(53,1425454),(90,4464548965583463874585),(122,118211593429015),(150,963870386017198219),(158,968389381022015641),(189,25942769225122153660684405521167855167062856146970),(190,13557383277),(193,121508719665298),(212,80273610948643),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(222,14905419600110310195234),(223,873791246241448070),(224,873793445264703622),(225,873797843311214726),(232,107214464712872),(239,10846928735012546469894),(240,10847144907794660253702),(241,10847144912192706764806),(252,819750800968704134),(253,1035927981531660455),(254,1035923583082487942),(255,1035927981128999046),(258,716156463526002742),(273,1342104577746755594),(275,601694174053664785228046057536),(279,15638077608),(284,837765199746654346),(290,7933032281490435760271),(291,4169432588351825379376),(296,117657945710681),(335,11437247068317056942099),(336,11437499272096421175318),(338,11289920813158069854226),(339,11289920815357093109778),(343,10201276503),(344,1094502817858248858),(349,837769598330101906),(350,1089971177462849682),(351,1089973376486105234),(356,11409399883),(397,2434136757675242939008448914014232),(411,1094477526070608019),(449,14499591248083033849922),(462,819690870134980633),(463,12027664488512367419398),(464,12027736550504451858438),(470,5829855740962542395422),(475,963883583378350214),(476,8486470663288824971407),(477,1035945575999725768),(478,1035945575865442438),(489,133605092892873),(491,34155733486838173420216342),(500,181424519471114),(501,1089992070465708237),(514,1441187618846277661),(517,6774522901905032740218755923238930),(518,927841585306673206),(519,1026919683100868776),(523,15906521293),(530,64987511112390551941013518),(547,8412670175645416308881),(550,14027440272),(551,13577348635934797389872),(557,1522279351851835410),(566,1089988771796639890),(573,1445681871819456526),(578,1089992620221554834),(581,14564368591),(584,12322780866295170981919),(585,569517707961641409315949715604),(598,133605830910133),(605,1171595),(613,14362542169),(620,14564376728),(621,62476170255734852596722090179832643650),(630,6752183951195412414550),(640,1026942224498704541),(641,4169432588351825117201),(647,23757373539),(648,23757471843),(650,16242229475),(652,125903880405126),(662,126457394716811),(666,100949106358957323512569887),(667,133056142303399),(677,931039717331005828323848421448),(678,13282196222757367775272),(679,15638249640),(680,15638003880),(690,32946918311657541894422572),(693,134706416484531),(700,117654657196118),(703,93696068076206599713513494),(709,1062970472500002995),(718,1675403390463148084),(722,134706416484532),(723,111225640025567413313937456),(729,26106282042),(741,14351864145614343323654),(742,8486466158039661658246),(743,14315123789751604543522),(744,14942159955973048975366),(745,15089733908562725388294),(746,15089887040847405711394),(747,3449143),(748,3023169),(749,3514655),(750,3547451),(751,3579064711052628901902),(752,3252489),(753,3350793),(755,3481873),(756,3514641),(757,3547409),(758,3350805),(759,3449113),(760,3547417),(762,3350811),(763,3416349),(764,3383583),(768,12214599737),(769,3547423),(770,14499591230488700059682),(771,14647165183078376472610),(772,11695686131284848214050),(773,26576044090),(774,26844479546),(775,480377561656164984347566645382),(776,3186983),(779,3350823),(780,3186987),(783,3350827),(784,91583030719768198914498574),(786,3481903),(788,34155991687194967395319822),(790,3055923),(791,2892087),(792,1400645325454360590),(793,1094492919501807751),(795,3547447),(797,3383611),(798,36574175471422335386771481),(799,1441214007528095791),(800,13872496542762075086873),(801,13872496542763753201720),(802,80273610948675),(808,4169432579004432842800),(809,13097638680886774136866),(810,164715443044792894965101877502881521139760),(811,27112915002),(812,14647165200672710262850),(813,14942313105852063088706),(814,15052993570294320398402),(815,3187015),(816,247614002861602096447494873094),(818,3187019),(819,3579082725447916797974),(821,27381350458),(822,1089992070465749194),(824,2951834876848101343246),(825,3514703),(827,3318099),(829,3383639),(830,1094493471136465043),(832,36574175493948579860906031),(835,80273610948709),(837,534854176828931903333271257224),(840,3023201),(841,8965991420966903046278),(843,3252579),(844,3285347),(845,711649014735487006),(848,3023207),(849,2941263),(850,31435871654542306642878486),(854,2434149150677748454006948261855266),(857,127008760471623),(858,1035908187906162790),(860,529884280459909142792360173615),(861,202866405605456),(862,1089951383434608754),(865,3383667),(867,64683988155712105662079024),(868,222109201236019),(869,4192975678860301862589501662445438529217896482),(870,80273610948720),(872,1896081971361808440),(873,702641815480746012),(877,80273610948728),(878,15838961803),(879,133603213631627),(880,931039112868091513011654033446),(881,1441187618913443865),(882,11437373169657520111647),(883,824256598411174023),(884,968374537145409671),(885,8412683687543608795336),(889,1441187618846343197),(890,114363101986955),(895,1035943925054292115),(908,684627416971264024),(909,3247018815224130297882),(926,1445717610041311280),(943,4169450593402942357552),(944,96768768655499),(959,1094493471136735379),(960,12618036865563303231567),(962,819735405792378934),(964,837749804301860922),(966,80273610948672),(968,11326598117525976858630),(969,1544778107864006670),(970,3367548648892260790728930442054176270729756678),(972,927821796849270862),(974,963869287847886934),(976,80273610948704),(978,133605831123122),(979,2914918868503522131982),(981,13577348635934461657136),(983,846779546229530781),(985,68915671629080378624622727),(987,1012721393541574235948121825294),(989,4464634536726975152184),(993,1094493471136932041),(996,133604220297363),(997,2066283061724846432270),(998,4169450602750334599185),(999,15638143153),(1043,73753440987893553203069062),(1046,8523269560998045040778),(1047,1022417731398590602),(1091,133605160050886),(1092,783705507583754289),(1093,200118431744044),(1094,95667176218673),(1095,12322934001327489499206),(1096,1026942225639678146),(1097,113813011112078),(1098,1612398074985767010),(1099,111227595520068409375907920),(1100,11142049619144025038865),(1101,3383655),(1102,133603213631661),(1103,1445712111812001830),(1104,2629919),(1105,176473696845846),(1106,3247018808625449869326),(1107,1364647868610920486),(1108,133056343531693),(1109,126451421356128),(1110,126454038577241),(1111,69518842983037269615321177),(1112,1445681871819456550),(1113,10201464921),(1114,123616834470152191827386402),(1115,846779546229465235),(1116,113813211979918),(1117,36574286156398625823326246),(1118,3547457),(1119,238048629948464),(1120,2941215),(1121,157784281120816),(1122,1103515515208040650),(1123,1288059732078305294),(1124,3449209),(1125,4169450606597081858096),(1126,36574175493949131160223792),(1127,119311240405144),(1128,133606233923782),(1129,8412692696941886718105),(1130,3383599),(1131,3247018815222519611406),(1132,134156727894231),(1133,127008761258150),(1134,4464634536726706651192),(1135,13872496542763753201752),(1136,2892063),(1137,8539496118570289373311757392994342),(1138,3579064711049407283214),(1139,14094540954),(1140,299615645646426784365235789894),(1141,157786428866640),(1142,36573843430029008950460454),(1143,36574286196931022469922886),(1144,1035907085978312785),(1145,711647912471961630),(1146,129755929600175),(1147,2028448957264014187371642338213922),(1148,3481959),(1149,3579064711049407315990),(1150,2398328957552807985190),(1151,16309215371),(1152,16443662543),(1153,14765670607),(1154,1933507),(1155,1040456873416392902),(1156,133605428486346),(1157,8523422700980246069390),(1158,8412683685340961161351),(1159,3023183),(1160,1094475876802936979),(1161,1094475876802961555),(1162,13614057440757258764296),(1163,32946918275615548856664098),(1164,102816082608270),(1165,11142297321521979711530),(1166,1094477526137757846),(1167,3023151),(1168,103366643761179),(1169,1094478076094898346),(1170,1441214007528063023),(1171,2482463),(1172,194068164837424),(1173,702623118883528763),(1174,1540347084392824919),(1175,1585329197751664657),(1176,8412683683694915035271),(1177,120960373219475),(1178,1040440377856114857),(1179,124523824041332732282282032),(1180,1044962120431952007),(1181,8965991420966902775942),(1182,968374535870169230),(1183,11437526296992653131814),(1184,8929061902373466046630),(1185,118211527385238),(1186,1288077325875011598),(1187,166578092195854),(1188,2629947),(1189,111610899841052),(1190,1445681871819423758),(1191,1771099121151404851214),(1192,1044962122311065775),(1193,2398346971950243561486),(1194,103914385440826),(1195,963850593868234838),(1196,123615100291544634567647238),(1197,133606166577322),(1198,3514721),(1199,2892097),(1200,29319845686888028321480733),(1201,3481935),(1202,24181431311148993462222862),(1203,157786428899408),(1204,62569069276470813786333327),(1205,86322065752122),(1206,1040449725382910154),(1207,13893214362),(1208,3579082729848245289008),(1209,878304192523108507),(1210,1802435),(1211,3383607),(1212,36574286156372784414244886),(1213,4464634531777360658488),(1214,197366699753520),(1215,2629943),(1216,2810167),(1217,1292563883072208918),(1218,3449175),(1219,2810143),(1220,3247018808625449877526),(1221,3088727),(1222,2547999),(1223,1035929630799093894),(1224,1292563332980850710),(1225,3547439),(1226,1950085030084919310),(1227,26599578134329822517215302),(1228,117659958689849),(1229,1040432131183337622),(1230,125359158264002),(1231,117659958714422),(1232,3579064714901121007638),(1233,7932973744041330139274),(1234,1094501718346498246),(1235,14315123807345938333762),(1236,103366643761291),(1237,133606032556210),(1238,16309330098),(1239,103366643826827),(1240,1589797059895279630),(1241,102815008735374),(1242,118761685434515),(1243,716152614697943104),(1244,7932924192900087103622),(1245,102816149790886),(1246,788217356300238987),(1247,842269348257251467),(1248,14430003350),(1249,3579082725451138383886),(1250,932341340804694166),(1251,133606502359210),(1252,2398346971951317434382),(1253,716157562165182584),(1254,3383631),(1255,2892111),(1256,2744607),(1257,2941271),(1258,29319845722916825340444701),(1259,1044962120432017583),(1260,1040432130981970062),(1261,8486340029205837258813),(1262,8929061886975671803965),(1263,15503745190),(1264,13208413754460270542886),(1265,2398328957551734079502),(1266,116560246309013),(1267,16309330130),(1268,842269899086741643),(1269,8486340030308973068315),(1270,842274297670213779),(1271,3481969),(1272,1914091971287842864),(1273,116009685147786),(1274,13557538989),(1275,14295900304),(1276,1040445877024571527),(1277,1441187618644942865),(1278,34156139369243293977493518),(1279,968387732895285383),(1280,113808983597127),(1281,102816753819802),(1282,2028448957264014187361744988487686),(1283,2028404384168011861222355525255174),(1284,1693481561117065272),(1285,13872496542212319518776),(1286,13872496542762679066649),(1287,226503757889584),(1288,2398346971951317467150),(1289,936862533691826311),(1290,4464580488031405129753),(1291,83567246254135),(1292,1720459),(1293,14564376781),(1294,120960373448863),(1295,13208332681418425950255),(1296,1103514963975757970),(1297,15167873163),(1298,15167996013),(1299,927794302950825999),(1300,13893157006),(1301,15167774859),(1302,36572404372303933834919974),(1303,13577312602189237444625),(1304,13872496541113814548536),(1305,1508768004556062768),(1306,1585333595798102089),(1307,711635265403674654),(1308,124259646652605),(1309,1026936177319018690),(1310,118211057508499),(1311,134706416525492),(1312,2398346976349900914710),(1313,851282596369686674),(1314,120960373448851),(1315,1094477525197996179),(1316,103915594293390),(1317,96218677321870),(1318,15168135341),(1319,34156139261147557071765518),(1320,102816283967647),(1321,1597594),(1322,932332543839166510),(1323,14094557338),(1324,1693481561116835896),(1325,95667175825457),(1326,79169199677487),(1327,3023191),(1328,35188197744665),(1329,1860102650487038022),(1330,972895730905194646),(1331,950371132476932238),(1332,133605092835482),(1333,3449191),(1334,1040449725315760270),(1335,118211594215559),(1336,8412710711340798935190),(1337,8412710711340798976150),(1338,936862535503962271),(1339,99517681959056),(1340,747680009636225049),(1341,968389382498336903),(1342,1026940026146586778),(1343,12416557208),(1344,96218408804491),(1345,14094393483),(1346,932356186829086879),(1347,69519986937908557633470598),(1348,8486326530506415587462),(1349,1896046233139953686),(1350,2914801762269296582678),(1351,1094477526070509718),(1352,1094477526070542490),(1353,1099011914909311159),(1354,133605160050838),(1355,1679514),(1356,15638003897),(1357,133605831123098),(1358,13960339654),(1359,1585320401323089945),(1360,118211594494102),(1361,118211660873787),(1362,3247018815222519644182),(1363,1288077324264357913),(1364,1094498968359362743),(1365,127007620407462),(1366,134156727935186),(1367,2066283061724846407694),(1368,103366643826847),(1369,238054401105946),(1370,1022428728394137754),(1371,34155733486843123370377230),(1372,3579064714900986707990),(1373,3579064711049407315982),(1374,3579064710499651502097),(1375,1288061931101593622),(1376,36574175471427284195803161),(1377,3579060201952221806617),(1378,1040449725517127830),(1379,133604757332146),(1380,114363102093451),(1381,1851597),(1382,15168299213),(1383,15167996043),(1384,3579064711052628934726),(1385,133605092442251),(1386,13577312604388730871887),(1387,3247018808627060531226),(1388,1094477526070411403),(1389,15167742061),(1390,1035925232752582790),(1391,6825840306605026451516),(1392,100616656593031),(1393,34156139369260889183813712),(1394,8744783628215627874498),(1395,4219246330294658315468693994291336),(1396,12618099930801560543254),(1397,193528878342232),(1398,8966162581944348033224),(1399,53332287348800),(1400,1094477526137757862),(1401,1288072927291629590),(1402,3579060207452397428761),(1403,193528073035864),(1404,4169401058206027432006),(1405,100949475365906288218857546),(1406,118761685926023),(1407,113813011087441),(1408,114363102478471),(1409,968389382498762887),(1410,819754099772031030),(1411,34156139369260888311283782),(1412,3579082729849721864214),(1413,127004197142558),(1414,1585329197751697487),(1415,13577312604388260962352),(1416,310373079274049338310293697046127989309526),(1417,1585329197751697425),(1418,968361341394993287),(1419,1661876646850478150),(1420,4169450606599229603919),(1421,1040455772226904199),(1422,1288077325875011610),(1423,128104850071694),(1424,1040450275608019079),(1425,36574175471422335386845231),(1426,289712427268365160154757873716),(1427,13208413754460270772294),(1428,824256049930616982),(1429,103366643826845),(1430,1044962122311065769),(1431,226505905635416),(1432,70126220951341723301773506),(1433,1040455772629491847),(1434,7933054830278254051511),(1435,14765670605),(1436,1089975025887764626),(1437,1441218405574606873),(1438,1026937276897755330),(1439,61146942257473754413815136910865662018),(1440,4464634540575601393744),(1441,175934276116540),(1442,1040450275608092807),(1443,3579082725451138416654),(1444,3579082724901046706193),(1445,2951834874649078087697),(1446,16241131579),(1447,193528878342224),(1448,3579060207452397232153),(1449,11437373169657520209951),(1450,36574175471427284195876889),(1451,1585333595798167632),(1452,4464580488581832212536),(1453,1040450275608510671),(1454,6774572421017909044438524787998786),(1455,1017924578943811722),(1456,4464634531777360658457),(1457,1288072926217846801),(1458,1504311682318065678),(1459,68310581210171699127435312),(1460,4169319985712931749905),(1461,1094475876803010707),(1462,1040445326933483655),(1463,1040449725516931207),(1464,8560329705972183711912),(1465,2398328957001978265617),(1466,15167496267),(1467,13960339591),(1468,118761685827607),(1469,8929061901822569136274),(1470,7158129430352400441490),(1471,2271889873848535090615370251567138),(1472,120959836577951),(1473,127243907144476693860114454),(1474,73146911988722182323912850),(1475,120960574505107),(1476,972895730904776839),(1477,13892698183),(1478,133605428011155),(1479,7626953570371634206016490371997718),(1480,95667175694383),(1481,10552528449914211328031),(1482,14765604891),(1483,14764630091),(1484,55501881419451628801568643782382534728),(1485,118211594018951),(1486,8929066404872709161106),(1487,176478126538832),(1488,7895891057975417643056),(1489,127008760471591),(1490,842260551895662656),(1491,2744641),(1492,14765252747),(1493,133606502359242),(1494,1094478076094660755),(1495,133605831139541),(1496,133605830860978),(1497,1504253408134668358),(1498,8296332496021207130562548075782162),(1499,465561775529117575319551556915063255744546),(1500,10335903837),(1501,30226576963107594317611036),(1502,8929264565456209174663),(1503,1585329197751664719),(1504,102816283836555),(1505,972895730502123655),(1506,3579082729848245289016),(1507,1094492920508293259),(1508,1094493471136735385),(1509,111229071156004367213707311),(1510,117269494144196338226946082),(1511,827009236169709322316370542671),(1512,14765482123),(1513,14832713898),(1514,111063225155723),(1515,12550750347),(1516,1532043),(1517,1067474620272427162),(1518,1040450275608289415),(1519,224305472954378),(1520,1044962121035997319),(1521,8929070911221921120426),(1522,1017920180964425903),(1523,842273746773524627),(1524,117661367976014),(1525,133605830836371),(1526,1288059732078313497),(1527,1026935627563204762),(1528,1094478076094898330),(1529,103366643761311),(1530,1044962122311327951),(1531,819708463931842614),(1532,8412670174545636294850),(1533,932325396946477102),(1534,16443416783),(1535,1040450275608486035),(1536,1589832798117167152),(1537,8412625134700467560602),(1538,124258774278283),(1539,1040456873416532166),(1540,1022428727588733070),(1541,103366643630219),(1542,129755929501835),(1543,102816284008602),(1544,13960339598),(1545,4787208280043982472364982355042390),(1546,846779546028163211),(1547,8523310101641565421703),(1548,133604555571347),(1549,122105197422654854925770786),(1550,115462278439071),(1551,851283146058317978),(1552,102816485294234),(1553,932341891634348177),(1554,1012671525831125987457279295522),(1555,12550750365),(1556,133605831155925),(1557,102815746990234),(1558,792729752825897095),(1559,240186967199489090452912824335),(1560,103366643802266),(1561,133606166700245),(1562,87421443268750),(1563,932356186829086859),(1564,8486322025257252274310),(1565,896312544523829383),(1566,14765605011),(1567,1044962122311000233),(1568,3579064711052628934670),(1569,36574175471422335722389542),(1570,73450582312183234219262006),(1571,1040428282691272873),(1572,103366643761299),(1573,62871780391747587306209334),(1574,13960339527),(1575,968388282986668167),(1576,1026936177184751770),(1577,1661885444017373222),(1578,7969961822627082592394),(1579,571996609764109550677930729494),(1580,1950152650117210126),(1581,118208171499662),(1582,2398346975799809351702),(1583,873796744135131270),(1584,8412647653798116016270),(1585,8966135548799832473746),(1586,8486470663288824971398),(1587,133605831139506),(1588,8966135551548611543186),(1589,16616688737389691836617105506075492358),(1590,8929066404873044705419),(1591,1040432681274695830),(1592,7158124910807975280774),(1593,113812541137055),(1594,119309428031632),(1595,8523413684433464967302),(1596,67798092583311215165189315126358646850),(1597,968391031765778567),(1598,1040450824424702118),(1599,1040455773166624934),(1600,69823878766432928203858114),(1601,69823804979453883109982342),(1602,15168299178),(1603,599232499111764944048062873734),(1604,2089335797133173826439968242941962),(1605,11031603344631304355874),(1606,121510062260368),(1608,125908511481958),(1609,128107534688406),(1610,1445686270402904102),(1611,968385533603700886),(1612,127008760782983),(1613,8523422700980447428758),(1614,1040450275608436886),(1615,4169256927622641041422),(1616,6973162020229423120398),(1617,118210788769881),(1618,116009148244110),(1619,13557293213),(1620,824246153117778006),(1621,1040455769877831815),(1622,13556883499),(1623,73147908202978552159813771),(1624,1040432681274515591),(1625,1035927976296177703),(1626,12550791325),(1627,8966144552701491953818),(1628,1360178899908419626),(1629,87421510402063),(1630,1040445877024710791),(1631,103366643572779),(1632,9039449580055466311736),(1633,15168282794),(1634,510087517066008461280727744538),(1635,238046347968526),(1636,927828394320977935),(1637,12322888959833724805134),(1638,13577312602188029493265),(1639,4169401058206027431950),(1640,12617969311018801094687),(1641,7600896314770914394139),(1642,837756402579406875),(1643,3209985700644520189966),(1644,12322934001327489499150),(1645,100953792367898544210264078),(1646,927803650880184367),(1647,927828388952268815),(1648,124825834094778407486939215),(1649,8929251051358054056050),(1650,837768498281513018),(1651,846779545692659851),(1652,7158183480145401471146),(1653,480377259350914093897645138054),(1654,810742502202261534),(1655,98967590600768),(1656,824256600088977543),(1657,788217355763310656),(1658,7158151948349799022735),(1659,12416606375),(1660,111063292403859),(1661,8523413693231168536710),(1662,133606166544550),(1663,1035945567341568064),(1664,133606233923750),(1665,102816753819818),(1666,101716571013289),(1667,1860043827621675046),(1668,8929066404873380405418),(1669,96218878623886),(1670,8523422707026218115247),(1671,15168037037),(1672,842269349196808334),(1673,113256207884305),(1674,702645111263797276),(1675,36574175471427282584936465),(1676,7158160957747674407050),(1677,1860030631871332366),(1678,73450730012249808406995078),(1679,788217355763310608),(1680,968370137823658119),(1681,7932924197847889428614),(1682,73146875099735434166681735),(1683,7932924197847889485967),(1684,73146948904731627220058258),(1685,846779545893945483),(1686,7600878270131204579382),(1687,1094492917286953099),(1688,124258371461295),(1689,36574175493945280184918033),(1690,1040428282691043463),(1691,1040455770549117063),(1692,788223404620783751),(1693,963870937316089942),(1694,96768768532615),(1695,14765236363),(1696,15839543435),(1697,747804643539490373091471999016),(1698,133051510644766),(1699,7490215850328657715346),(1700,120960373448861),(1701,15638143161),(1702,133606166700233),(1703,58639839069350577686372486),(1704,133605830877365),(1705,10335526995),(1706,1508732266602610702),(1707,7600878243190485016591),(1708,837756402579759239),(1709,1026934527514329230),(1710,10847005300604660940839),(1711,7600761199081552486428),(1712,7158129430351393734795),(1713,851281496925184150),(1714,101167351849095),(1715,1094475325906346131),(1716,127008760987814),(1717,571996610354653106850938044502),(1718,2028374673607142817089751238328326),(1719,58639691477383589835980938),(1720,927820695659610193),(1722,1089997561312190569),(1723,4624869764775942602002249773301894),(1724,98967590600824),(1725,1035945575932084363),(1726,8412647649397385052299),(1727,7195054434899507363926),(1728,1103500670391722134),(1729,6715326496793754263686),(1730,7600770212331275804806),(1731,968375087236792473),(1732,124806650757288),(1733,8412557571359201657000),(1734,564559297457987292910505246854),(1735,873801694353686703),(1736,133605160050823),(1737,123615100178952994481725446),(1738,120959836577949),(1739,68915671624569631903293594),(1740,788223404419457159),(1742,842270998262898835),(1743,896317493198766215),(1744,1094477526137757831),(1745,68915671629080378624761991),(1746,18777373889419200718953653516160606242),(1747,5829869268257387700254),(1748,12987219458760962072606),(1749,8523220017004298854539),(1750,36574286196927723263688721),(1751,12618036865013211848726),(1752,824254950485901447),(1754,1017916331868340363),(1755,5829819707764255350814),(1757,5829869268256850755614),(1758,968375087236792467),(1759,1040432681274720431),(1760,69823878640316744065187990),(1761,69823804974949733793865862),(1762,968375087236694151),(1763,7158178970498392998043),(1764,7600770183740147687454),(1765,8523364137141049614495),(1766,8375664084311025746090),(1767,102816485359770),(1768,133605092581515),(1769,6752224486891466080280),(1770,846779546028318867),(1771,68915929865476964667949194),(1772,927840490828922958),(1773,8486430115490425069607),(1774,837768498281513075),(1775,1089973374204067974),(1776,8929151935873978343439),(1777,133056342835259),(1778,133056343523430),(1779,963870386016215063),(1780,98967590600800),(1781,7896044219949998620695),(1782,564555065922452710034360025104),(1783,1035926881885814886),(1784,1035927977906790439),(1785,1094500068206264470),(1786,479174401462397367159654690125783740104714),(1788,1441187618846277677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576148,get4 s2576148 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576148 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fc174802503c1 0xa6c1b4864712ee 0x1b1c14788b50696 0x214c287869f0c2e) (w 0x217442c85790f36 0x34ec4cc87df04b6 0x2d9c5f441e18fee 0xe54130821f0ac2)) (q (w 0x143429d853903a6 0x2164428857910ae 0x2d9e120888a8d8f 0xc546a182210ba9) (w 0x150432a8313061a 0x214c41088d50d8e 0x1fdc42e88510f36 0x21640f087c5050a))) (q (q (w 0x15e4287869f0c2e 0x7843e28285141e 0xca447e4be990b2 0x80418a8d6903a6) (w 0x2fa41a6834b0baa 0x1e6c429850f0d3e 0x21742bc88570a1a 0x7843e282850fee)) (q (w 0x326448c41e190b2 0x19c49f895703a6 0xcfc1a189770532 0xdb42de86471892) (w 0x1f7c4cc85610ab6 0x143442a8d0d0466 0x2fa642e857910ae 0x208432a85410d8d)))) (q (q (q (w 0x235442e885110a6 0x21640f08be90f8a 0x74c1008d688cab 0x1b1e30f80530baa) (w 0x74c1678a090a75 0x187e30f80530d8e 0x8fc4658ba304c1 0x232432a861f0492)) (q (w 0x1e6c429836d0c96 0xc9442e88570a1a 0x1f142bc850f0d3e 0x235442c81e117d2) (w 0xcfc1fc8d188c3f 0x87c2de8dc10ac2 0x1b1c6a18c130476 0xc4c18683150e52))) (q (q (w 0x187c1818999062e 0x1e6c42a885311aa 0x217442b850d1046 0x143c34f8617064a) (w 0x7845f487c50af2 0xe4c58d89568477 0x11bc5668c0513da 0xc5c32d88410e52)) (q (w 0x110c21d83031332 0x24dc1b684310882 0x214c410823b0c8e 0x215c286882310aa) (w 0x21440f0885d10b2 0x8ee2bc850f0d3a 0x9e41428be50f89 0x216428688230476))))) (q (q (q (q (w 0xd2c61241e183c2 0xa141b58925069a 0x14ec58f8d688477 0xc3c18385d48a1f) (w 0x317c56d8570860f 0xbfc17c80390a82 0x1dba187c53f0a76 0x78440645798116)) (q (w 0x35a410d830e83c3 0xd462f430f8a76 0x2c7c3b08c6f05f2 0x14fc6b482190436) (w 0x2eea30fc95103e6 0xd3c32ac407098e 0xe641b58b0d0a16 0x1afc44788bd12ba))) (q (q (w 0x24dc2ba89cd0d82 0x1fdc1f988410876 0x156c2ac823307ca 0x150c42988210ac6) (w 0xd346fa469d90a2 0x18140c5804b1b6a 0x454309876f12ae 0x77c06e80f10222)) (q (w 0x74c17c82ff0e52 0xc0c18b83150052 0xdb4593852f058e 0x19ec44d895d06d6) (w 0x1adc35f88bd0c06 0x214c34e85710d82 0xb8c12d81e10f36 0x215c428885d0a86)))) (q (q (q (w 0x184e40688230c3e 0x10ec44786b30ae9 0x1a7442b83f31082 0x27342b1855907ca) (w 0xdb432689ef0c8e 0x274608469d90a2 0x111442087030d67 0x15cc363c4310876)) (q (w 0xdb432689ef0d3a 0x184c42e899910a2 0x304c3944613901a 0x215a34ec303062e) (w 0x223c18785750a56 0x98442081d30876 0x156410f83e507e6 0x273446a88230ab6))) (q (q (w 0xc3c0f6879c8a57 0x2f2c2c888570556 0x14ac2b185690b6a 0x214441185b110b6) (w 0x14ac428495190ba 0x1d4608452b8f8a 0x21040e9826515b7 0x215c218843b061e)) (q (w 0x14ac2b18bcb0ae6 0x208c1b5864d13de 0x235442e88510f8a 0x76c6b488569637) (w 0x8e413081c503a6 0x1f142ad8d41043e 0x2dc40e382ba963f 0x163c42b854101ca)))))) (q (q (q (q (q (w 0x16d45e585710b22 0x16c442d8b1f0ac6 0x1f7c42e87c50fee 0x2b3457387029747) (w 0x21042658431088a 0x150444785af0aea 0x14ec10c821d072a 0x1d442b8d690a7e)) (q (w 0x98413181d303b6 0x156410f822d07ca 0x2174428855b1a82 0x255a573c9cd11aa) (w 0x2f966028261197e 0x14ec42081d303de 0x1504218843b16e2 0x2f2c2b8857310ae))) (q (q (w 0x2e8c57385630b7a 0x192c32688c913de 0x2c6c3ef899906ce 0x235442e8851101a) (w 0x1dba58dc6130f8a 0x1ca407881110316 0x2494181831705fe 0x98436081d3117a)) (q (w 0x2174195832912a2 0xdb24a8c8d50bf2 0x14ac36088bd0d3a 0x30f44ab452b90ba) (w 0xc3c42081f707e6 0x2f2c2b988570876 0xc3e42e88511046 0xc5c39489ed1621)))) (q (q (q (w 0x1b0445e836d0606 0x16ec2b48bd1061e 0x25443fb852b0ac6 0xc3e42e87c510aa) (w 0x118442b88db0725 0x24fc2c781d303b6 0xc9c2b385b510b6 0x21543fb8b1f0b62)) (q (w 0x14ae42e87c51046 0x210401d81d317c9 0x10c421d85390a76 0x1a042b9854110ae) (w 0x27bc57385631196 0xdb4325864d1192 0xc3c3ef89990a56 0x23544bb8b1b0692))) (q (q (w 0x214430987c5101a 0xfcc5af430f90ba 0x27b42b48b108a57 0x1ca4602852b1826) (w 0x10ec18183171082 0x215449b836d0862 0x1a06323885d10a2 0x191c34089991249)) (q (w 0x184c3e2880d061e 0x173c3088d42861f 0x150c0ed852e8c27 0x3c40c5468190ae) (w 0x2f9c06d8c0e8d3b 0x2a405181b90566 0x2a7442048cb9232 0x35b24a8c4310876))))) (q (q (q (q (w 0xdac1898315069a 0x15d436088bd06da 0x14bc1ca802912a2 0x144c42b8543164e) (w 0x1e6c42985b110b6 0x362c19f4ae783c2 0x275c2de85690432 0x107c1f2839511ea)) (q (w 0x1d4420843b19b2 0x7cc4ec88cb04de 0x232e119885110aa 0xd6c0e98dcd15e1) (w 0x14542a189230a5e 0x1fdc11988cb10ae 0xb8c428885d15ce 0x1f1444d89cd03c2))) (q (q (w 0x15d42a188569197 0x16c442d86c70a26 0xf941f98b9895cf 0x158c4d388f50cbe) (w 0x142427a84f30a8e 0x1b1c3a685750ae6 0x208428a8529196a 0x217457387f710a6)) (q (w 0x10ec3304ae790a2 0xa423c84cd0882 0x14bc2d585af0aea 0x144c42b8543164e) (w 0x23244f7895d15ce 0xdb4325864d0c9e 0x232c428885d1332 0x20340f088530f8a)))) (q (q (q (w 0x198644d89cd061e 0x304404b80910371 0x10ec22288410e06 0x144c34048cb8862) (w 0x2b9e4ce89028d03 0xe9429b8be701be 0x10ec4a888cb1082 0x14de28a882310aa)) (q (w 0x185c3588b671a85 0x131c203865d0cb6 0x142c28485490a8e 0x27bc4ae85750ae6) (w 0x26a2588c64d0c9e 0x32c40dc8b1b846e 0xdb41a4830313da 0x14dc5d08b1106d6))) (q (q (w 0x14542d885290fee 0x2174429882110b6 0x15e229bc85105c6 0x98c17f839f0222) (w 0xca41818663099a 0xdac1b6823b0a16 0x1b0435f88bd12ba 0x214c4a88ba10aea)) (q (w 0xe54428885d0f36 0x3c1ad89ae8477 0x42c18e831f0372 0xc0c59184cb022a) (w 0x1fdc15a8a8f15e2 0x14bc01481d30476 0x144c42b8543164e 0x23540f088550a6e))))))) (q (q (q (q (q (q (w 0x6e211dc85d1136 0x21041f983b3187a 0x74c1d0853d16ba 0x90450882610042) (w 0x1ac432f888b0492 0x101c5e8865b134e 0x15042a384c709e2 0x15d42b9850b0a12)) (q (w 0x273446a88531042 0x267461e45378a52 0x232c42083f3074a 0x257429b843b12a2) (w 0xdb4326864f13de 0x216c28a85b10fee 0x2174428882310aa 0x8ec3ef89990d02))) (q (q (w 0x20340f0866110ba 0x6e211dc89b061e 0x26bc48e8da1116e 0xdac1b683490606) (w 0x11ac5224537856a 0xdb429b89988af3 0xd3448b4537901a 0xdb4189831506d6)) (q (w 0x150c2ba85710882 0x16c442d851310ae 0xc3c406879b10a6 0x214411d86b70c8e) (w 0x24437a466190ba 0x32c44f681b90d03 0x145439488410e06 0xc5c218843b088a)))) (q (q (q (w 0x24dc29b83031332 0x217433087f706da 0x191c187880d10a2 0x3574297423b8476) (w 0x2102187c543164e 0x14bc1cc81d31846 0xe662a181e1164e 0x271a29bc4070ac9)) (q (w 0x16443ce85b50452 0x7a449f82991762 0x15bc2a0853b03a6 0x142c26384cd0a6e) (w 0x25dc4f7895d0a12 0x2084323864d0c9e 0x9ca2b2c85110a6 0x1ac65158661846a))) (q (q (w 0x1d3427e8b8d1ad5 0x1b1c2b28369069e 0x1f7c4cc85b110b6 0x217414588230c3e) (w 0xa143e286b110a2 0x159611d8279101a 0x31e2358c4c70a6d 0x257418785af0c2e)) (q (w 0x193c44d88c913de 0x150c323864b0c9a 0x226c308830e8c2f 0x1b2c1a586cf0b9e) (w 0xa14145861706d2 0x142a30bc543051e 0x257435b872998f2 0x184418786a71136))))) (q (q (q (q (w 0x185c18988b50b9e 0xc3e14782850516 0x16bc2b786b10a11 0x23244f7895d0732) (w 0x192c326864f1136 0x150c42988210c8e 0x27bc4ae87288c2f 0xd2c36a86d7116a)) (q (w 0xc3430b83690d96 0x150c2d886c7061e 0x214c410856510ae 0xa2c13c81e10f36) (w 0x214442e82910e06 0x203411d82850f8a 0x1ac62d8885a8acb 0x1b1c30b47298a26))) (q (q (w 0xa44381828b04f2 0x8ec14287c510ba 0x15943948857101a 0x10ec1cf47df90a2) (w 0x14bc1cc850b0052 0x25743318c79164e 0x1b5c45a889b13de 0x1b2c1a586cf0daa)) (q (w 0x214c41087df06d2 0x1c0c13c81e10f36 0x8ec14287c50522 0x16c442e8543101a) (w 0x21442b2872910ae 0xc34363830e8053 0x1ca442b85b10052 0x1e6c42988210aca)))) (q (q (q (w 0x1f14428885d03c2 0xa6406823b050a 0x215c4cc861706d1 0x21040f481e50876) (w 0xd6c1ab809d0f3a 0x33a413782730692 0x214401487f70466 0xa2c13c882310ba)) (q (w 0xa4438182850f8a 0x27a2014c80d0476 0x28c13941e1811e 0x30f2187c2350477) (w 0x198c1d0439987e6 0x15961f28cd8873f 0x9d2296c3f90a59 0x27ca30bc0a903e2))) (q (q (w 0x18dc173466387ea 0xa601488588d8f 0x15721f6c3ed0ab9 0xa4466646cb87de) (w 0x1e6e0e982ec8e53 0x172a3e2c07504e9 0x165c50447df8206 0x21462208da49047)) (q (w 0x62c2fe83271515 0x17e432386e290a7 0x1ac43fb46e397da 0x24760e982e69197) (w 0x25464498c8d0855 0x1f7a4ccc43b1581 0x1fc2e847df81fa 0x88413049e9810a)))))) (q (q (q (q (q (w 0x28266f3876e93e7 0x33ea545c92704c5 0x1946304b118a26 0x157258fc5611456) (w 0x317a5b3c24d04ae 0x31bc17c87611a7a 0x42c4ab4b9983e6 0x2cb610d8b2c9743)) (q (w 0x16725d1c5131aa1 0x11e62d585af08f2 0x25025e5c2b717d5 0x18c5b34be583ca) (w 0xa0c03e826297d3 0x3016186836897d7 0xa9a609c30d0e81 0x263437247918f22))) (q (q (w 0x308e0ac8d96931b 0x2462612c18d0d35 0x17cc0a64c7983a6 0x249c13345f38006) (w 0x2a413a4927831e 0x323e450818c991b 0x116c0a685f50cf1 0xdd425140d581aa)) (q (w 0x8cc035414d86e2 0x32fe13a806a8beb 0x9e403a81d304ba 0x6bc06987909a1b) (w 0x1e4648c806a81a7 0x2cba68cc0a91a69 0xdb2597c5f9096e 0x18241aa4d35851a)))) (q (q (q (w 0x18260518a4a86ab 0x287a69dc1b90ac1 0x11c09f4d438736 0x195e32d86569abb) (w 0x35ae04080870be5 0x2ae26b6c2331b31 0x35ce1cb84bd086e 0x1e6a6cbc0a904ed)) (q (w 0xa643cd4d998bae 0x17f26cdc34704de 0x10ec3864d999b32 0xba26d2cd130e02) (w 0xa4c139462f8c5e 0x355e6ab87629b67 0xe7650b839d0e39 0x298650b8a610e41))) (q (q (w 0x125c6f380fb0e29 0x36e607c8af29b6b 0x37d614a81e504e9 0x375e0e8800f1bad) (w 0x2fe21f6c56707d9 0x1a225fcc55906f6 0xd4c0de4d079a0e 0x24941b583150626)) (q (w 0x279c43a4df7850a 0x338e43a8ce293cf 0x37ee141807d1421 0x2c3a4f8c9f10bfd) (w 0xfe42ae4b0f850a 0x37fe0d982f89bfb 0x3806405807d0df5 0x2b52701c6950a15))))) (q (q (q (q (w 0x337a348cb0d0d22 0x257c4924e05850a 0x196c60d495f961a 0x8fc10183549c0f) (w 0x13cc32e4e09858e 0xd441b44e0b89ea 0x76c6aa8cca9c1b 0x12fc1868bc49aab)) (q (w 0xd4c101831a978b 0xdac1b6826506a2 0x250218dc6270c9e 0x146c2d4494183da) (w 0x17842f2451f8a3e 0x178618182fe8b53 0x1796132836d03a6 0x383e1bf83790a71))) (q (q (w 0xdb44bfc97f0dc9 0x3c6c58dce9c23 0x59c0b287989c27 0xd661ac8d2a9c2b) (w 0x34ae00480131bd9 0x37fa6f6c5b11099 0xed429e4dff836e 0x125625b84949c2f)) (q (w 0x254a318c63105d9 0x19ec5db4e1981e2 0x12fc2d74bb7939a 0xe6c2994e1b861a) (w 0x304e609875a9c3b 0x387e3ee830d109d 0x3886582830d1af1 0x3c00480130da5)))) (q (q (q (w 0xd841af8ce49c47 0x2400986cc99cb 0x20d447b4e25801e 0x127247bc7ad10de) (w 0x1adc33d8bb708e6 0x10ec2a1801f0aea 0x2fe200fc39b097e 0xbb25fcc3930ace)) (q (w 0x11545024e278532 0x38a62d887ee88ab 0x1dda715c24d1bad 0x632716c76d1996) (w 0x190c4024e2f828e 0x1dba718c7ff1002 0x180c4e6818d1c5a 0x1de2719c6950d12))) (q (q (w 0x1a2c6c34db79b6e 0x22c3b2468b8232 0x158c5274e358fea 0x7c3be4a4f843e) (w 0x1da43bc876f0eee 0x2baa00fc76d0eba 0x21c47124aeb8d12 0x36e421d88ea9c4b)) (q (w 0x20042d8888091d7 0x38e61cd887a9c6f 0x23ae04588eb114a 0x38ee39384d1109d) (w 0x14c26a2cd450ec9 0x7c1cd854304ba 0x1dec02e87771c5a 0x1a242d889cd1136)))))))) (q (q (q (q (q (q (q (w 0x1db43bc843b0a16 0x7e3b7877d0eca 0x140a02ec4d11009 0x1c24695425d8a86) (w 0x1c262a188148a63 0x1cd202ec05d0e3d 0x22ca695c71f0b62 0x141c2848e3b0876)) (q (w 0x23ae26088ea9c5b 0x319271ec031151d 0x38fe17f84b50076 0x13c40c588e11c59) (w 0x390627784e70282 0x1634721cc070965 0x14a456283af1922 0x47c09381b89c8b))) (q (q (w 0x3926218896c9c8f 0x392e426843d0e1d 0x390a726c08b199d 0x10b2721c3af1922) (w 0x198c4b64e4f845e 0x2fd4603822f16b6 0x35a429483af1922 0x198e2948e42845f)) (q (w 0x1bfc5bd803b190d 0x25060e38940990f 0x22c472c43b11c9 0x390e29185389923) (w 0x346e344843d1a35 0x3632728c3af0965 0x363600781d10012 0x1372729caa31001)))) (q (q (q (w 0x395625784b507aa 0x22126eecddd19c5 0x36042d24e578b62 0x13c45e84a3f947e) (w 0x142c67086889b03 0x150c5174ce18876 0x396635b8574945f 0x201272dc2870a05)) (q (w 0x86429d4e579cae 0x6d42b04e5d83da 0x251e4a382629cbf 0x1d5a711c7531c45) (w 0x3692730c6ef088a 0x213a731c431085a 0x1c3a732c71100fa 0x96c5c84de19bc2))) (q (q (w 0x369e0cb8da69723 0xac26e9c1111ba5 0xb8c6da42b18a46 0x5560aa83589b6b) (w 0x35fa1acc35d19c9 0x37445b4ce58022 0xcde15c8336916f 0x358a413c007104d)) (q (w 0x146c3564d6385b2 0x14de28e85368d5b 0xd0a601ca531805 0x147c26d44e389c6) (w 0x147e06d8da689b7 0x209a672c01519c9 0x18c6574827802a 0x48408d81b49aff))))) (q (q (q (q (w 0x35fe0068d7e9b4f 0x332a733c5b10ff1 0x1dda734c575121e 0x16c43b24dc99b92) (w 0x39b62d886f89cd7 0x240c4264e6f8e1e 0x39ce2d8871e9ce3 0x363273ac37d0b1d)) (q (w 0x5344104e77841e 0x26ee0f289ba829b 0xbda73cc2b3036d 0x7cc6b44e7b822a) (w 0x1fdc25f87f89cfb 0x39fe73e806a8fef 0x3a060f989df1731 0x30f435e4e8380d6))) (q (q (w 0xde41c38b349d0b 0x2cd61ca8b78870f 0x2de626884450dd9 0x8ba5f2c1c717c9) (w 0x2fd463f8663042a 0x198e03c8946845f 0x1fd25a6cb4d0ff1 0x12fc6f44bf59bda)) (q (w 0x1ffa6f4c79d1af2 0x1d45144ded8b62 0x1dc412e86f09d0f 0x16c4400425d8efa) (w 0x216425f88649d13 0x16c44024e8b9106 0x12fc35887f69d1b 0x2012358cb4d1cae)))) (q (q (q (w 0x232426d47f78fee 0x36f61598dbc89b7 0x4ac00a80db1a9d 0x3a461128dd69d1f) (w 0xe1e1c2837d070d 0x390623283f91c81 0x34ba749c08f0cc1 0x3a566e8827316fa)) (q (w 0x47c2c9848d1ca9 0x3a5e234877f056e 0x1c6274cc11f1369 0x1ad43c686cd0c7a) (w 0x1e3418b87189d37 0x84e10981fc9d3b 0x38161308e0504cd 0x232449287090b5d))) (q (q (w 0x142c34a868d117a 0xacc0b28c0e9d3f 0xad45438a8e9d43 0xacc08f8a889d47) (w 0x27b44c78be69d4b 0x464276498f8216 0xc040728b7a9d4f 0x3aae0488d7a9d53)) (q (w 0x384a543ca8717cd 0x2252756c34306b6 0x2640d348959136 0x3ac61fc8cae9d5f) (w 0x4943c68eb395b2 0x10a275acba50236 0x13ac254899d0892 0xf5a214c3f509de)))))) (q (q (q (q (q (w 0x1d9c035880b1b02 0x10a604884289d6f 0x3c440488131d6e 0x1ac2a18e5b0df6) (w 0x13443c6812b02ce 0x295c4054eb78e42 0x36c06f880d11d6 0x3ad43b38eb7023e)) (q (w 0x23ae0358721102a 0xfe45edcbdb0ab9 0x59c3c6823717a2 0x28e461e4eb58f1a) (w 0x202c0b2834107e6 0xacc752880d19c2 0x3a8c28a88191d6a 0x134440a854311d6))) (q (q (w 0x2f3c4db48eb8e42 0x12fc4e6880d131e 0x28bc72d86b7096e 0x6640cf86fb088a) (w 0x20542a18ba50222 0x1e340b38eb29d6b 0x202a759c1190216 0x1bec4068ce11d56)) (q (w 0x206440a85431cb6 0x234c0c1813e9d6f 0x60e1fa896f09d6 0x202c72682c91631) (w 0x3ab418f80470306 0x1e3475b82370686 0x1bec75988091026 0x263c40a85431cb6)))) (q (q (q (w 0x3ad43b38eb31d46 0x5943c642c980d6 0x2eea164c2c902ce 0x2dc284840902e2) (w 0x180c2f5895d031a 0x111451786c10d7e 0x1ac44686fb00f2 0x3572759c811100e)) (q (w 0x8ac7094d5d863e 0x684345422b9d5a 0x1174115831f008e 0x12bc3c681671d66) (w 0x1334406898f0232 0xb2425b84bf098e 0x204c0358eb50ece 0x1bb2023c8eb102a))) (q (q (w 0x150c5918e5b062e 0x23c418b8e9e8593 0x2dca475c2c90e62 0x1cc43858777062e) (w 0x4421442c98592 0x23c62fc818e8853 0xa1421d808b126e 0x2dcc214872696e7)) (q (w 0x2c8c18b872f0e2a 0x10a44244e1381e2 0x384c436877716e6 0x158c2e442c98592) (w 0xa146c0897090db 0x384c1a48c0a9c27 0x68a605c04700d6 0x6640d14e138236))))) (q (q (q (q (w 0xd7450880751c26 0xd1c1a0821f0692 0xa146058e9b0566 0x3a6a709c06b008e) (w 0x1ac709816702ca 0x24dc03c88f09c27 0x13441428b790dda 0x38ec39784288ddb)) (q (w 0x1bb638a86ed16e6 0x3c426884cb024a 0x283e1a48a0e91e3 0x69a478c16711e1) (w 0x66404680611856 0xe8c4b7839296f3 0x107c4e6893692df 0x25bc71d843b0116))) (q (q (w 0xa145bc871508ba 0x12bc268872f0e4a 0x12dc26584b3072a 0x3a9438c88f102ce) (w 0x1ac70984d10996 0x87c6504725808e 0x2de61a3834111e3 0x3ac2615c39b15a1)) (q (w 0x384e56c8ca1801a 0xacc0da4e9b8232 0x37fa756c3430682 0x3ac65918303131e) (w 0x142c21d83f31091 0x13c44ae84eb1d62 0xd241b589710c9e 0xa146058a531d5a)))) (q (q (q (w 0x302e392806b008e 0x11f432d4eb182ce 0x1a2446f8df70a0e 0x110422188c90c8e) (w 0x62c47d85fd0bf2 0x1d410f89fc9d67 0x15642e685610ac6 0x1af4670879907e6)) (q (w 0x3c475184ed1372 0x1a6c36985431d66 0x1ad434381a90c8a 0x5940b181590372) (w 0x11c60581411d62 0xfd442041a980d6 0x2b643b78caf16e6 0x3407881190222))) (q (q (w 0x1845ed84ea8d0f 0x6924fec19900c6 0x14946fe4ad99aba 0x11744f28ad90456) (w 0xd1c6138ca1095e 0x1a1c75189fd046e 0x12dc392804700d6 0x2e82343c1a9097e)) (q (w 0x235465c49fd8232 0xdac18f864705ee 0xd241ad821f1bae 0x3ab41a38dcf10aa) (w 0x13b400a82b31d4a 0x11c142868713fa 0x6a425f872500d6 0x27f40b284ec808f))))))) (q (q (q (q (q (q (w 0x6a425f804702ce 0x53c36940478e4a 0x360405a41a982b6 0x1ccc11b83430692) (w 0x234a17bc047102e 0x319422e868b152e 0x8dc1a18c270306 0xbfc109800d0022)) (q (w 0x8ac18f8ea31942 0x11c17b8e9b10e2 0x13c437f84e88307 0x22c41b5422b816a) (w 0x8ac4c7873285ef 0x1b3400a8ead0692 0x60e02388170306 0x59c115c1650d99))) (q (q (w 0x11e02381830d0f 0x202c21d8cff1571 0x396c37d808d1af6 0x3c403588150a86) (w 0x27520c1c1250052 0x1c7c389868b9772 0x1c961428b23062e 0x1c943ff868b0ea9)) (q (w 0x60c14288eb033a 0x11c03581250996 0x202c66f88e48307 0x134472d86fb0852) (w 0x205439087670a86 0x1bb2214c0f11026 0x10a416480f109a2 0x3403581830256)))) (q (q (q (w 0x3aac00f412b81e2 0x2754377401f84ba 0xfd427584f109fa 0x2c220c1c6f90e02) (w 0x13bc275845309e2 0x12fc164c3f904bb 0x3c409581190052 0x10a645e89248257)) (q (w 0x225c40a89db06d5 0x1a5434788bd13de 0x329c27584f10a12 0x284031888d1b4a) (w 0x38ca345c199011a 0x141c3a2843b028e 0x13c427e8cdf1016 0xfe46f984eb1d56))) (q (q (w 0x396c37d85b11032 0x2062376c7671026 0xa46f987258b62 0x1fbc2a186ed097e) (w 0x1d2a376c813102a 0x13ac27884fd13aa 0x60c34087f507f2 0x396c12384310876)) (q (w 0x321a0c1c543050a 0x215625784b308ca 0x60c25b84bf0052 0x276c4b8418380d6) (w 0x2122458c4f109fa 0xf941fa88e59c9a 0x23ae14288b109d6 0xa425784651bc5))))) (q (q (q (q (w 0x1ddc47584b7097e 0x1a2c37681830ffe 0x4ae023806b0256 0x396c25f82450051) (w 0x60e08d809b0df6 0xc0c2d88b6b1031 0x67c21d87211582 0x6640c180b11016)) (q (w 0x1e343f7806b0236 0x4644da41838a86 0x12fc26880290e42 0x306440c468b896e) (w 0x11ac40c46ed8b62 0x333c1f285b109de 0x1a2c3768cdf1016 0x1e343f7806b0306))) (q (q (w 0x60e0958047102a 0x1a2e00b8b6b1cdd 0x3a743938c191a55 0x23ae1f9825c8ddb) (w 0x3c408589fd0f32 0x6dc0d982fc8217 0x26d628a852a931f 0x4ec1f149119222)) (q (w 0x39c02481fd042a 0x11ac65b82fd077a 0x213454b8df3056e 0x1fd442387010b62) (w 0x1bb4085898f1222 0xc5c218843b14a6 0x2c8c72d82470606 0x42e0358543050a)))) (q (q (q (w 0x70c4fe8df31bb9 0x1c6428c81bf0382 0x134401483871d32 0x42e08584b7097e) (w 0x12dc25f877f0051 0x21f423584e91162 0x42c3ff86b50b62 0x60c142812b008e)) (q (w 0x1a04405410b80d6 0xc62095c4310876 0x6344f4863901e6 0x9f430181bd0c0a) (w 0x23ec34a82cb0502 0x142c5a08e9f048e 0x201c72d86fb0256 0x20542a1878b1022))) (q (q (w 0xa45e487208257 0x4ac25b84bf09a2 0x16c440c81610ece 0x1fbc0a0806b05c6) (w 0x12fc25780288257 0x2a744054183896e 0x23bc218843b072a 0x164c28685971682)) (q (w 0x60c2d888190b2a 0x1e3407080db01c6 0x20542a187ef0256 0x1c5475987128257) (w 0xc5c39687170e46 0x2bac27341fd9646 0x2a940c584530bf2 0x7f408c8029003e)))))) (q (q (q (q (q (w 0x1c0200fc28501e2 0x84c06241fd9822 0x7c0fe82ff15ba 0x91c18184310876) (w 0x5042a18b231cb6 0x58402d8067050a 0x11c095805f02ae 0x212200fc10b00d6)) (q (w 0x17e46bd818d0116 0x139c43e864708ca 0x276c45885b106d6 0x50400f87ff0eee) (w 0x55c0b08067050a 0x1ac023812b00be 0x1f0c51d401f8216 0x1c546958e4108ca))) (q (q (w 0x4407881190e5e 0x1344014885500b7 0x58400f84b7097e 0x7e023810b00ce) (w 0x13f455284531205 0x1e640b4869b13fa 0x3c406d8dd30e32 0x67c38c41fd8282)) (q (w 0x23ba109c15d0d16 0x164c2868597189a 0x192a10ac9b50b2a 0x27541b584f309b6) (w 0x20743a585b1069e 0x38407182150fea 0x263a10ac54302d2 0x8540a984fd12ea)))) (q (q (q (w 0x110422181fd0426 0xc0c18b84310876 0x150c5918e5b048e 0xf9447241fd850a) (w 0x57461e89030eee 0x7f435a88b101c6 0x26e20fec06b050a 0x1c62109c15d1952)) (q (w 0x377a10ac0db13fa 0x8540c180e308ca 0x7f425f84d10052 0x11c085812b003e) (w 0x3aac1cd884a803f 0x275433d8a5d093a 0x13f428387570d12 0xa4745845309e2))) (q (q (w 0xfe453484ef09d6 0x205c03585b11102 0x7c43d80471002 0x22c6bd884a8217) (w 0x17e4273818d1546 0xdac4b8864709e2 0xf4c7298a3a8257 0x444388c111af6)) (q (w 0x7f640085b11102 0x141c21984f31c0d 0x20d43d6812b0a16 0x17e4344834f10de) (w 0x3192095c08b031a 0x12dc745805b1ca6 0x2cec51a83130256 0x17e4323868906d2))))) (q (q (q (q (w 0x7f4425808b031a 0x55c3bc8757069e 0x504033805f02c2 0x200440b806b0216) (w 0x13a202dc047003e 0x11ac2c9810b8b6e 0x220410ac2b70257 0x1b34165c8010b62)) (q (w 0x25ec18182fa8633 0x164c3ab8597069e 0x60c2d8888102a6 0xc6407080db01c6) (w 0x200440b805b0d9a 0x2f4a00fc01f008e 0x11e1fc84eb046a 0x7a02dc235159d))) (q (q (w 0x2b244244319808e 0x164a1dec4310876 0x314c2b844db88be 0x15742b085630a1a) (w 0x2df413b827903a6 0x19c00680110a86 0x7c18c806500be 0x276c13c875e8b6f)) (q (w 0x15740ab8b7d0ac6 0x59c2db8815077a 0x3418c806700ca 0x2f9a18cc01f0022) (w 0x3a9c38c43bd823e 0x18e615983468b6f 0x6d41a346818466 0x156a345ca53036e)))) (q (q (q (w 0x6dc0da85910b6a 0x1e242d88a530d7a 0x4c419146ed8372 0x16dc6ff81bf0386) (w 0x1bb21c3c497070e 0x2bec5fa45b78d16 0x13c42838689139a 0x13bc27483e507e6)) (q (w 0x2b8a345c0e5056e 0x2742b18e6f088a 0x30f42e6855909e2 0x2b42376c51507e6) (w 0x10ec1cd8b1916ea 0x21562d887f48e33 0x1454376871917e9 0x12fc345812b0ddb))) (q (q (w 0x4ae2a186810052 0x119c27783f318c9 0x85443e468b823e 0x4ac34087ff0b62) (w 0xc6400f85b70d16 0x15841f98e148257 0x255c25f82330e32 0x6da10ac5430372)) (q (w 0x24042c7859106fa 0x16c435e87190f32 0x255c10a84bf0f12 0x6e435a8543070e) (w 0xc0c28688ba842b 0xbec2ca859703a6 0xa21c3c5930602 0x16ec2ac45b78dda))))))))) (q (q (q (q (q (q (q (q (w 0x16dc63283f31206 0x60c2a183870a2a 0xbec2cb8ade870f 0x54c43e89db0b26) (w 0xe1c40a87ff0b62 0x36c07181650306 0xc64095821501c2 0x13f4274412b803e)) (q (w 0xb2c34086cc842b 0x4ac00f80470d9a 0x12dc2578e8a808f 0xc661cd889e8597) (w 0x74c286834f06d6 0x1d5c42c82791096 0x2df40fe82770ac2 0x17c032815711fe))) (q (q (w 0x21ec008800d00ce 0x7f640085b11102 0x165c181834f12f5 0x164c17d82cb0eae) (w 0x38406d80e302a6 0x16c444081fd0d9a 0x7c02386871002 0x24f200fc12b102e)) (q (w 0x13f43ad4047813e 0x223422289608257 0x35ec75580a30e22 0x3a4c3e941fd9036) (w 0x9e414882850e22 0x7f4427843b12c2 0x13ac27884fd0eb6 0x206c709880507f2)))) (q (q (q (w 0xb2e1f985cc83fb 0x2bec2e98bb317bd 0x213c041839b161a 0x193c4e6895d0596) (w 0xdac03a81dd0c8e 0x1f4c1428b7905ee 0x217443f883d0f6a 0xd1c10f86db018e)) (q (w 0x3ab415983490d02 0x206c0fe86db107e 0x2bea165c01f1106 0xfcc4278b0d139e) (w 0x13a427784f107ca 0x1b6c1658e5708d6 0x21fc441885d03fa 0x2b4c72b41fd803e))) (q (q (w 0x1a0475242cb8a5a 0xe1c6f98e56870f 0x7f416586db023e 0x1b6a0fec01f10f2) (w 0x1b6a165c15b02be 0x7c0b2838782ce 0x19cc18d45b783fa 0xc6e142808b1996)) (q (w 0x74c13c897d0a65 0x158413b82730a1a 0xe6c5a8831b0fa6 0x21746bd884f0876) (w 0x21fc43b87b505c6 0x3c408c8e408637 0xe241e98a711822 0xc6c2328a3b09ce))))) (q (q (q (q (w 0x55c3be875b069e 0x19c02f806502c2 0x206c441883f10f2 0x213c18c83688637) (w 0xc04563830303a6 0x21fc40d885d05f6 0x234c27d89028633 0xc643bf8e9718ca)) (q (w 0x16543ad850d069e 0x38406d80e302a6 0x201472b831b0db6 0x20fc43c81fd0b6e) (w 0x2a1a00fc01f1036 0xdec0db41fd8566 0x1a0411983470ac2 0xc6e18a8d348633))) (q (q (w 0x3ab4034800d195d 0x3ab2034ca5317e6 0x5ac1b143d3982a 0xf541ec813e8b6f) (w 0x1a2e67f880a87b3 0x1732376c9751cbd 0x84a38cc06700be 0x1652109c49702c2)) (q (w 0x139a3e9c0e101c6 0x24f244fc45309e2 0x1a60348bf300c2 0x37ca22ac45908a9) (w 0x2fbc54e4459823e 0xecc28a48b187e6 0x141f98a2916be 0x1de431e87149177)))) (q (q (q (w 0x9dc10b8e9091cb 0x58c49e491184ea 0x7c40528b7b12fb 0xafa4c7c127000e) (w 0x71c0e282fd1b82 0xbf629185511a96 0x32ba26dc59f09b5 0x109a2cfc00d02ce)) (q (w 0x12aa4dac37906f6 0x2e1a4e7c37d06f2 0x18c4dc49d582ba 0x31940cc84eb08ce) (w 0xc8a4dcc1250426 0x6dc6ff83010222 0x27f60e181bf0366 0xfc61f8816709d5))) (q (q (w 0x2a1e1fa8ac909d5 0x253649282851299 0x1bd2567ce43180d 0x6e463f46f58142) (w 0x2b4e1d78bff18aa 0x139a56cc4671489 0x2cb44a04add87f2 0x2b7e14886509283)) (q (w 0x1c9a504cdb51411 0x6fc6b44ae3898a 0x11ac4994aeb8366 0x1ca64f787289613) (w 0x273e44389cf1901 0x30e25b9c2790ca1 0x546314b758462 0x19425c3c37f06fa)))))) (q (q (q (q (q (w 0x31cc5af4ba1850a 0x2f261d98a289773 0x2f4e29085250ab1 0x12ca5edca610fad) (w 0x317a5efc0350062 0xc4462b4bf58246 0x301e68d850897ff 0x2d8a605c43d00fa)) (q (w 0x5a60ac43d12ce 0xeac498401780fa 0x31364c1818a9833 0x314e3b6843b0ef1) (w 0x2f0a62bc3130b9d 0x2c9c3bb4bc3824e 0x24ae495881698ff 0x2c82640c39d06d9))) (q (q (w 0x45c5904c879a7a 0x30b60fa8c2c9953 0x2efa657c3b51271 0x14345af4cb98d12) (w 0x9e41a48ce899c3 0xc344714ce986d2 0x1fa458687e091c7 0x229e28688a699ff)) (q (w 0x346e43d81db0fd1 0x2bca69ac2351c8d 0x1f431449839306 0x205c37d8b91087e) (w 0x360607b89829a97 0x341a674cce906d9 0x3abc0cc4d078a1a 0x202c4f1876c9b6b)))) (q (q (q (w 0x2fc403289229b83 0x377e1a48e189ba7 0x6d26f1c8a10c7d 0x381e18086e9023e) (w 0xbd40db803104ed 0xc46d84e138566 0x3866139806a9b63 0x1d8a719c37f1ce9)) (q (w 0x367a504cde71412 0x43433e4d9f8076 0x261e4c384a28cfb 0x7fa4b9c97314a5) (w 0x1ec0c74de78066 0x2cd659a841e9c83 0x390e03d829112a5 0x132626484cf0cb9))) (q (q (w 0xc0c13c8b9900d5 0x133e1b5863f06d2 0x3946c581550371 0x5561808ea91ad2) (w 0x107a5c4c1271711 0x111405c4b998116 0x3a464e88cd89ceb 0x63a74bc0d90309)) (q (w 0x80c1304a8b9516 0x11fc0648a049d37 0x941018c6a88ff 0x99413180cf00ae) (w 0x180c4c9818f031a 0x119c5624a05858e 0x9402b85d298d7 0x6341328263019e))))) (q (q (q (q (w 0x22c2fc88d515e6 0x1c37f8c64804b 0x1ab610686ac8dff 0xdaa74dce9b0c25) (w 0x281645e836d140a 0x3cc09a80c90315 0x22f44c985e48193 0x17961fc8ca681e7)) (q (w 0x42608781090d79 0x1faa5e0c15f1781 0x346b04e9d861a 0x2a9c25a885a9ac3) (w 0x7d443e4e9f81e2 0x10442d803d15f6 0x273474f873511a6 0x1a2407883950c06))) (q (q (w 0x142c47d8ad10d2a 0x393421d807500d6 0x2da43878867199e 0x1dec1f98881109a) (w 0xf940a081510d7a 0x21d451d821502a6 0xe3c1c584b71076 0x35d458c4e9f8906)) (q (w 0x6140ce80709d4f 0x15ae2b585c89d57 0x1722757c2331495 0x3ac60e585690b4a) (w 0xc340cc82050e69 0x221446e8075062e 0x165c667843b1032 0x3a9a102c5c910ce)))) (q (q (q (w 0x158c2a988670a72 0xf541f284b7040a 0x21d4440839307be 0x10ec5cf42059076) (w 0x2214759cb3b1d4f 0x21d4469873510ce 0x333a75ac4b71076 0x11b406f88671976)) (q (w 0x8141a488191d6a 0xfbc10a884d1102 0x329c0a883f307ca 0x3342102ce9f096e) (w 0x21f44eb87eb1726 0x1a241cd86030cf6 0x1ac2858ad10d2a 0xf7c4408e4d0876))) (q (q (w 0xfbc426839307aa 0x12dc41d887507e6 0x8143bd8e9f07ca 0x2132102c86710b6) (w 0xd241f783f31d6a 0x17242a98ace9727 0x2374560859710fa 0x12dc1f9884d0876)) (q (w 0x1cd418b8881110a 0x20ec1c988d307aa 0x22144338e9f10ea 0x81440c88811726) (w 0x1c3c1868dac9d6b 0xb746c381a10fd6 0x17242b585970b4a 0x3ad41c4841109ba))))))) (q (q (q (q (q (q (w 0x206444288811726 0x81474f84b710ce 0x142c21d884c840b 0x193c43e895d12da) (w 0x220418b89250c7a 0xe4c46983db0e6a 0x104625b883b10ea 0x9941b68e0906d5)) (q (w 0x17fc2fc86250c8e 0xa14045818d128e 0x36b61028d949727 0x104643384111109) (w 0x15721b0c3611d61 0x1f4411c84110ace 0x2b04657887c8823 0x2a7418b884d0876))) (q (q (w 0x220439a8867110a 0xe4c46983db07be 0x1542704c83b10ea 0xe242e485a5038e) (w 0x7d429e817f0ace 0x10447048acb0a2a 0x129435e881906c2 0x139c61e866d09d6)) (q (w 0x34fc74f82051b5a 0x11745658392840b 0x21d441d899d09ce 0x129621d88668823) (w 0x19742e48025141d 0x15cc1e2856307fe 0x12945cc841d0aea 0x1b0433a846f090e)))) (q (q (q (w 0x1ec4142808b140a 0x251a1e2c8731072 0xf942ae821f172a 0xcc433543ff8ac6) (w 0x180c0128263031a 0x15cc36086b71326 0x10743d8883907fe 0x177e21d85de87ff)) (q (w 0xdac587834910d9 0x1a5434788bd13de 0x21b621d82850a16 0xa9e2ce862d054d) (w 0x16761ed83d51539 0x15ca316c2871131 0x2a2235dc43b0d76 0x7c448c46e78dce))) (q (q (w 0x365c05181b69133 0x2e561598d9c941f 0x362c1378be904ed 0x6ca5f4c23105ea) (w 0xbfc17d81f10566 0x3444525800e9b3b 0x243c20e4dad8462 0x301e21e8c069c13)) (q (w 0x3a7e091811d0f19 0x2e62758c9870321 0x2bcc0354eb5872a 0x3ae6132806a9d6f) (w 0x35de00780091aed 0x3a5e0a98e9709d1 0x3aee39080fb0fad 0x1e325edc39d17b5))))) (q (q (q (q (w 0x383c5984ebd81b6 0x128c5cb84209663 0x17f42ff898512c6 0x1e9a707c945020e) (w 0x275275fc3e50282 0x20ea4eac393133a 0x23f2760c7f30b62 0x387c40548fd850a)) (q (w 0x36ce1148db29d87 0x23d2762c3950a79 0x1b448b4ec78ac6 0x15cc16383530406) (w 0x24941b58265016e 0x22f44c985eb0d6e 0x632036c675139a 0x15b428548c39186))) (q (q (w 0x191c34485af06da 0x3b262fe85f91192 0x271a765c4b715ed 0x22c23d4ecd84ae) (w 0x2d8a23dc285124a 0x2d9429e4ecf8bf2 0x9dc10c807516cb 0x9ba768c1e9188e)) (q (w 0xaf26f3c2731bce 0x10c456d4ed381ca 0x33a61198ce895b7 0x3b562b383ef11e9) (w 0x2dfa76bc1f51b2d 0x40c6c9420b8416 0x382a5bfc18d031e 0x2c9c40a45e38bc6)))) (q (q (q (w 0x12e425e865c9db3 0x1fb451887e69db7 0x10e421a865c9dbb 0x303c01b8c5e886b) (w 0x16c43ea44399232 0xe0422b840a9dbf 0x273433d8bb7093a 0x102e1cd850b0d12)) (q (w 0x6c12182cd140d 0xdb406481350412 0x315a104c18f026e 0xdac1b48289051a) (w 0x142c2f3868e8513 0x351c274428d816e 0x59c36642cd89ce 0x20dc1e98c4908af))) (q (q (w 0x8c41154a0783e2 0x7c441b83d3140e 0xd5c1ad8e248457 0xbfc115c1e50456) (w 0x341412a8e24940f 0x8ac5dbc2d904de 0xf4a62bca070462 0x1441b827700be)) (q (w 0x315e115823118ae 0x191c2fc892116c5 0x9bc5db827906da 0x1de4054884b0606) (w 0x244404a870d014a 0x21c450382a90456 0x205c62b82b30d9a 0x8ae11583010466)))))) (q (q (q (q (q (w 0x244618e831f1c49 0x26ea104c20906d1 0xa5a490ce25042e 0x281e3b08277011e) (w 0xc41de811b1d1d 0x17c19e43bd8456 0xc41de81c30462 0x8ac17882f3106e)) (q (w 0xbcc490891905b2 0xda219ec9110456 0x2edc19f43bd9146 0xbcc178833d044a) (w 0x115a178c2f90456 0x2e541a382f103e2 0x254c3bc42f18456 0x1d413c809f102e))) (q (q (w 0xbd413b826f1c26 0x3c441b834905e2 0x17c70942f18456 0xd0c179c2f504ee) (w 0x8ac41b82f1067e 0x49c366422b8466 0xc343f742f1823e 0xc34492433d900a)) (q (w 0x115e3f58819110a 0x228e5e082371709 0x116a130c28504c1 0x248625084a308e2) (w 0x246a2ecc5d9161d 0x22f44c9836b0652 0x2ede485885a970b 0x2eda62bc34b0379)))) (q (q (q (w 0x2ede43a80f1020e 0x351e4a3832b1421 0xcc4647cc8f06d5 0x384e0458d470652) (w 0x3b863e88e8f850a 0x378a58fc3f3163d 0xa146a3818d0652 0x382670485729dc7)) (q (w 0x21d441d8a970725 0x3b9e60b887c9dcb 0x3ba61ca839b00ea 0x3bae3e88997199e) (w 0x206444283c5097e 0xfcc440884d0876 0x118c35e83e508a6 0x20ec28088671806))) (q (q (w 0x3b9460183f910ea 0x13a21e2c87510b6 0x3bb641d88750a02 0x309c2e482531d55) (w 0x15a4755425386ba 0x176431f4eef8b92 0x2940f382768bb3 0x3ba677487d083cf)) (q (w 0x2064358886d1dd5 0xfcc440884d094a 0x122422986bd04a6 0xf941c789d510ce) (w 0x121c1e2877b194e 0x140442d8eed1dca 0x1dec2f2883b10ea 0x3652129ceed078a))))) (q (q (q (q (w 0x3c455243c589fa 0x7dc42d86b116f6 0x1ac438d45e597ba 0x9dc770471b90b6) (w 0xed45368c55109a 0x17943f5871b17be 0x25d42b088190a2a 0x1af427581411006)) (q (w 0x22042738453187a 0x365638d87ea93ab 0x329c3bd820513a9 0x17946ca49d589fa) (w 0x17960a084fd040a 0x2a943f580f11a49 0x14545af86b10e36 0x329c3bd885b0bca))) (q (q (w 0x30f435e84eb0282 0x179627e84e708a6 0x2f6c13c84d11199 0x22146ba82750e6a) (w 0x2f7c5e18c1918aa 0xeac43e8875008a 0x23364b4842e8e37 0x15642b1871b1101)) (q (w 0x25d428a8acb0822 0x8e461e86bd040a 0x139c2f2845d06c2 0x194238dc9d509fa) (w 0x9e4440884d094a 0x45c40c8bdb0a82 0x2f746578c87119a 0x8e438d83b51642)))) (q (q (q (w 0x27542f2845d06c2 0x13ac61e84e70d7a 0x179627e820512ea 0x13f410284e515f9) (w 0x2b0477387d08e37 0x2f6c43388851d1e 0x1cd4252877b1032 0x12cc49888810246)) (q (w 0x1bac1d58bdf1786 0x200c43a871b042a 0x21341f784fd040a 0x852102c5e507e6) (w 0x81435e815308ce 0x7cc49a8154840b 0x41c74787eb0fa2 0x21f4652849f0ef6))) (q (q (w 0xe541cd80750cf6 0x142c4cb8ccf0d12 0x21d440c88670d62 0x1c229885b1006) (w 0x129444080e501be 0xfcc42683e51102 0x94c1c5846d0bca 0x2b420aac215040a)) (q (w 0x1ac43388e8f1dd2 0x2204252881910ce 0xfcc42683e51006 0x54c3bd86bd10b6) (w 0x8140aa814102a2 0xc5c46e41558bca 0x1aa102cd2b00ba 0x9dc03542539726)))))))) (q (q (q (q (q (q (w 0x168c07584948bcb 0x1ac14a8ddd0a16 0x1ec045895d1cde 0x10ec2b98e090d7e) (w 0x28ec48183e50fea 0x9e43fe84fd12ea 0x3ae40085690ac6 0x2a9473781a11bd5)) (q (w 0x117446586b10f9a 0x5446a280eb08a6 0x20042b182790282 0x614060807081d7) (w 0x15a407582150912 0xe3c0aa85b109fa 0xe5449c87fe8183 0x2b442a0854300d6))) (q (q (w 0x1ac45a08e4d01d7 0xf9421d8afd1a8a 0x28ec3fa896b02a2 0x121c5fe848d09d2) (w 0x172472b88010b2e 0x1ff427e89750182 0x3065a681550b62 0x71c28a8551195d)) (q (w 0x15742d282391596 0xfbc2e4896b0cda 0xd841c98567152e 0x12563fe84fd12ea) (w 0x1ac45a08b9301d5 0xf9421d8afd1a8a 0x1fd40a0896b02a2 0x12343f784e91476)))) (q (q (q (w 0x2d342cb848717fa 0x5ac2e48e571002 0x1fec3fe84fd12ea 0x2df412940eb8f0e) (w 0x1fec1f985550fea 0x2d7a129c1410f0e 0x2dec0f881f70a2a 0x2a9407881070faa)) (q (w 0x114c22e88cb0d62 0x54c6a2825309ce 0x5ac0a0896b02a2 0x393470c45a392ea) (w 0x1fd403880bb1a8a 0x155435881851dde 0x117424483e507e6 0x1fbc2d1821509d6))) (q (q (w 0x15a440085b5169a 0x12541c780c101d6 0x2ee0aa85b109fa 0x1ac4f782850ae9) (w 0x86470d826f0daa 0x14f42ab87d50a82 0x1ffc0f78907126a 0x10ec4cb83950736)) (q (w 0xafc5a687f51002 0xfcc46586b10f12 0x114c22e846307ca 0x395c0bf821509d6) (w 0x25541af87fd09fa 0x5542d880bb06b2 0xe4c0bf8a968183 0x13f44ba80bb0182))))) (q (q (q (q (w 0x2ee0aa85b10ffa 0x34ac6fa86e30fa9 0x39bc33881a100ea 0x2e4c5b4843b00d6) (w 0x1fec0b58801169a 0xd644aa83490f0e 0x13ac1f987f507ca 0x5542d884fd02fe)) (q (w 0x1745cf8b3a8183 0x11b2075ce571a56 0xe243fe87891832 0x1ac466742bf8716) (w 0xafc06384671ad6 0x20045a6843b01d6 0x1e1c3f8816b0182 0x8544aa83490176))) (q (q (w 0x13ac1f987f507ca 0x5542d884fd02fe 0x395c02e8eb28183 0x66c6958801169a) (w 0xfcc3fa80c11a8a 0xd244aa817f09d6 0x3060aa85b109fa 0x8120bfc1511d55)) (q (w 0x1c43fa81a10876 0x395c275818507e6 0x237421d87f4830b 0x34ac02e8317119a) (w 0x11b415f855d0756 0x25ac72b838b09ca 0x81472b435f82a6 0x2da473781a1040b)))) (q (q (q (w 0x139c3fa83e50876 0x6140a0835f1206 0x1694170817f1a8a 0x20045a685970fde) (w 0x16c44ba80c10b92 0xe2c1b0838902aa 0x224a060c4fd0176 0x16d4060417f87e6)) (q (w 0x3a5c0d08070830b 0xe2427e8215057e 0x1fd413c86ba80e3 0x19b4358890304a6) (w 0x25ac0a98c1908da 0x5ac5a687ef00e2 0xd841c487fd12ea 0x158c27e80bb0716))) (q (q (w 0x5542d880c11002 0x2eea038c0c10b7a 0x2d40758a0b0802 0x16c43f887fb00ba) (w 0xc5c1b4864b1192 0xdb2075cd2b1cae 0x1a541aa88bd0516 0x81428585490b36)) (q (w 0x1e1c3fd843b1632 0x1746958e57062e 0xc44a142058b62 0x13ac336896b1602) (w 0x8143fa83f31126 0x1c45a687ef01d6 0xefc1c584fd02d6 0x30440085630176)))))) (q (q (q (q (q (w 0x1ffa038c1550b62 0xeac03a806b182e 0x11b4667886d1582 0xc5c02e843b0f12) (w 0x2d3406c87ef1a56 0x13f4777819b1cae 0x200405d838b0712 0xf940a88215030a)) (q (w 0x351465383f30fea 0x2ee0aa85b100e2 0x1d473782911c11 0x1aa06cca4b0132) (w 0x2d3421d80d90bb2 0x2ec1a4895506b2 0xf941f985550fea 0x20040388d45194e))) (q (q (w 0x5542d880c10ac6 0x15ac24385c880e3 0x2ee1ae84fd1a92 0x1a52060c21f12c9) (w 0x22c1428b0d140a 0x3ae2e38c4881b3 0x55618580f713c5 0x18f20c2c3e51d8d)) (q (w 0x19d41ff4205898a 0x20e43d8808b140a 0xc34516425390e6 0xd740a78342857f) (w 0xd6626887ba829f 0xcfc0a0821f128d 0x378c0c6435f96f2 0x2de41af81410692)))) (q (q (q (w 0x178c00e435f850a 0x2e4284850b078e 0x179c4ae8265083e 0x193432788d5139a) (w 0x1eba00ec43d0c8e 0x8dc67340b986ba 0x10f40798e0286c3 0xffe18582ea878f)) (q (w 0xbea19ac3350b91 0x32fa24ac31d0552 0x1b822d1c279050a 0x25122dac6a90db2) (w 0x1e622ecc107130e 0xa143b345e387ae 0xd241a145e78ef2 0x1b865c885748d77))) (q (q (w 0x212a38dc15f1941 0x274424847af99ba 0x22c3bb47fd95e6 0x36946b888649197) (w 0x25560a086ba919b 0x15824b4c2330ab5 0x207a4b5c37f06f6 0xa4c03549b5936a)) (q (w 0x28b621f841e93ab 0x375a560c3cb0d59 0x12825c9c2111406 0x31562608b9f81f6) (w 0x6d2643c1ed17cd 0x276438c4ca181c2 0x30c564471980ca 0xdec2174cdd9ac2))))) (q (q (w 0x253c3b84ce786f2 0x218a444c8651112 0xc45144045808a 0xec01c8a8e9a57) (w 0x35260198a289a8b 0x35146a48d2b151d 0x35260198e3c9a57 0x24d44248205109d)) (q (w 0x2fc4501824f1bb2 0x17e455381411522 0x246403589250c8e 0x48439388410eda) (w 0xad45478115024e 0x35246d083031a8a 0x102c80b1096 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,44131105699797614385815567),(14,436939176444021644564850537494545839562766),(15,126456119214177),(17,827042477460455760500823244872),(18,1022662088029662530512739385375),(20,1753174),(34,1884256),(35,7932924206644854997131),(39,12215115830),(41,91284893901607603404111910),(45,15168037003),(46,837753100084912186),(52,599219805427552470343078731910),(53,1425454),(54,455997149047937053395895111328681188007950),(56,133053390495882),(90,4464548965583463874585),(92,102816283877533),(93,1090000864746561693),(96,51684530623402246461054990),(100,86448526675474818955157523),(105,282270278373146871828672757766),(106,34457485285851971472023562),(108,18777373921610477701906416211834716191),(117,1067474620272427155),(121,130872972157190267312922638),(122,118211593429015),(132,8928940288138948984946),(133,16443392154),(149,14832042012),(150,963870386017198219),(158,968389381022015641),(166,188030850195478),(167,102815747006621),(170,2398324453952106733582),(189,25942769225122153660684405521167855167062856146970),(190,13557383277),(191,13893181582),(193,945838393240854617),(194,102816082141259),(212,6899798441129537486876),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(222,14905419600110310195234),(223,873791246241448070),(224,873793445264703622),(225,873797843311214726),(232,107214464712872),(239,10846928735012546469894),(240,842269899086766219),(241,10847144912192706764806),(243,788223404620898439),(252,819750800968704134),(253,1035927981531660455),(254,69520134534379144305860742),(255,1035927981128999046),(258,73449844442420837472067662),(260,29233222134314316329596799643072931737703702249482),(261,2271889873848535090615370587144226),(265,968374535870177414),(266,14094147738),(273,1342104577746755594),(275,601694174053664785228046057536),(277,102816619552880),(279,127008761372879),(284,837765199746654346),(285,932341891634380939),(290,7933032281490435760271),(291,4169432588351825379376),(296,117657945710681),(297,40213609284890992586139119821389160479),(302,7453178213453494149142),(304,11142342363015744405542),(324,960738189015586725194300145681),(326,29319698112926089977380876),(335,11437247068317056942099),(336,11437499272096421175318),(338,11289920813158069854226),(339,35365286459710967164330002),(343,10201276503),(344,133606300901530),(349,837769598330101906),(350,1089971177462849682),(351,4464404830053416173606),(356,5682223228382966636566),(357,842260551895662712),(358,8117513250619136376978),(376,968374535333167216),(377,480377259277109102104450130071),(379,2398346971951317467174),(382,4908920073965484100296704517128338),(387,123617129618052973334986786),(391,113811266068619),(396,68311208714765065155330182),(397,1441218405574451217),(410,9003074078441150505131),(411,133603213631635),(414,102258474164279),(426,247606446115881701997610811420),(428,4464634536726974890009),(431,56523849616816649693028366),(432,103366643671179),(449,14499591248083033849922),(451,842258352268427384),(460,14765645971),(462,100065759207481),(463,15053002578592818323462),(464,12027736550504451858438),(470,5829855740962542395422),(475,963883583378350214),(476,8486470663288824971407),(477,1035945575999725768),(478,2398346976348290105366),(482,13557522589),(483,30409133005207465247511797777200979982),(489,58639839069354977142194310),(491,34155733486838173420216342),(492,7416487435122425118868),(500,181424519471114),(501,1089992070465708237),(502,13893214378),(504,120960037904523),(511,11437274089914821189654),(514,1441187618846277661),(517,18943588268311194510422012578941386775),(518,927841585306673206),(519,1026919683100868776),(520,8929242063402266329202),(523,15906521293),(530,64987511112390551941013518),(532,1950120765420929071),(538,123314603015258981840576578),(540,58639802121807689665331338),(547,8412670175645416308881),(550,14027440272),(551,13577348635934797389872),(554,19109680895795185690677187267669344262),(555,11807006178347146158127),(556,8966144558747664728211),(557,1522279351851835410),(566,1089988771796639890),(572,113652751966364216383176756),(573,34155069282441685553725471),(575,16617236399593237087901235419493253126),(578,1089992620221554834),(581,14564368591),(584,12322780866295170981919),(585,569517707961641409315949715604),(586,842273747780182166),(594,1089933789570408527),(598,133605830910133),(605,1171595),(612,123314123386405014953541657),(613,14362542169),(615,96722588838731328396992572),(620,14564376728),(621,133605092925618),(625,995407130697097386),(630,6752183951195412414550),(640,1026942224498704541),(641,4169432588351825117201),(647,1040455770481934478),(648,23757471843),(650,16242229475),(652,125903880405126),(655,85222285762590),(661,1017927327722881162),(662,15436570763),(664,810742502202146832),(666,100949106358957323512569887),(667,4021809089018348453932),(677,931039717331005828323848421448),(678,13282196222757367775272),(679,15638249640),(680,15638003880),(690,12323339334091253866510),(693,8929287102147990094003),(700,133605428256915),(703,93696068076206599713513494),(709,1062970472500002995),(718,14564319433),(719,1089988771125354635),(721,747675611052908593),(722,134706416484532),(723,111225640025567413313937456),(724,2203913),(729,26106282042),(730,130568453148416927244681254),(731,851282596235411485),(741,14351864145614343323654),(742,8486466158039661658246),(743,14315123789751604543522),(744,14942159955973048975366),(745,15089733908562725388294),(746,15089887040847405711394),(747,3449143),(748,3210102802481504575502),(749,3514655),(750,3547451),(751,4169401058206027399182),(752,100616455241785),(753,34230582464975670898278034453320425494),(754,93469629595694),(755,86864707313694),(756,3514641),(757,3547409),(758,3350805),(759,3449113),(760,3547417),(761,163425615864559321056148537350),(762,12550758446),(763,3416349),(764,3383583),(768,12214599737),(769,3547423),(770,14499591230488700059682),(771,14647165183078376472610),(772,932341341543014539),(773,26576044090),(774,26844479546),(775,480377561656164984347566645382),(776,3186983),(777,411078048925814595148352666896638757109794),(779,932345739992227975),(780,3186987),(783,1040455771757142191),(784,91583030719768198914498574),(786,3481903),(788,34155991687194967395319822),(790,11142342353119804121105),(791,1589801458478759958),(792,16624574905800796888285198),(793,1094492919501807751),(795,3547447),(796,842273747041992851),(797,3383611),(798,36574175471422335386771481),(799,1441214007528095791),(800,13872496542762075086873),(801,13872496542763753201720),(802,80273610948675),(808,4169432579004432842800),(809,13097638680886774136866),(810,2454441463197140911797272880627740),(811,34458075586175828362805306),(812,14647165200672710262850),(813,14942313105852063088706),(814,15052993570294320398402),(815,3187015),(816,96768768458891),(817,1771099123350428139537),(818,3187019),(819,3579082725447916797974),(821,27381350458),(822,1089992070465749194),(824,2951834876848101343246),(825,3514703),(827,3318099),(829,3383639),(830,1094493471136489619),(832,842273747377537171),(835,102814740168816),(837,1035945575864393792),(840,4169450606599229636687),(841,8965991420966903046278),(843,3252579),(844,3285347),(845,711649014735487006),(846,157240296464410),(848,3023207),(849,2941263),(850,31435871654542306642878486),(854,297137347494716231541116469282),(856,133055269781593),(857,114363102257297),(858,1035908187906162790),(860,529884280459909142792360173615),(861,102815746965565),(862,1089951383434608754),(865,3383667),(867,1950089428668399654),(868,222109201236019),(869,15839371434),(870,80273610948720),(872,1896081971361808440),(873,702641815480746012),(877,80273610948728),(878,15838961803),(879,133603213631627),(880,13577452218725958287407),(881,2398346975798534291481),(882,11437373169657520111647),(883,8486326530506415587471),(884,968374537145409671),(885,8412683687543608795336),(886,8338919224295212269702),(889,1441187618846343197),(890,114363102126219),(895,69521167655635012883234963),(900,1035894442332856384),(908,529900905477604360850783690886),(909,1089988770118492299),(914,16240869435),(916,15680241426590918516753),(926,1445717610041311280),(943,4169450593402942357552),(944,96768768655499),(959,1094493471136735379),(960,12618036865563303231567),(962,819735405792378934),(964,837749804301860922),(966,80273610948672),(968,102815478431790),(969,1544778107864006670),(970,3367548648892260790728930442054176270729756678),(972,927821796849270862),(973,1396207697397170198),(974,963869287847886934),(976,80273610948704),(978,133605831123122),(979,2914918868503522131982),(981,13577348635934461657136),(983,113254932553775),(985,68915671629080378624622727),(987,1012721393541574235948121825294),(989,4464634536726975152184),(993,1094493471136932041),(994,96768768655375),(996,133604220297363),(997,2066283061724846432270),(998,4169450602750334599185),(999,15638143153),(1001,133605830647955),(1007,117570471175457090184601610),(1019,117660227149882),(1022,2914918868504595914774),(1041,1693488165703065656),(1043,1099011909875818634),(1046,8523269560998045040778),(1047,1022417731398590602),(1064,153824247165813226898073070772647151149090),(1065,18438295717155610424459286),(1066,113262180851790),(1078,604181234260745436961408819247),(1091,133605160050886),(1092,430850891554281778150948126734),(1093,200118431744044),(1094,95667176218673),(1095,12322934001327489499206),(1096,1026942225639678146),(1097,113813011112078),(1098,1860096054491144290),(1099,111227595520068409375907920),(1100,842273747377438855),(1101,3383655),(1102,133603213631661),(1103,13556752467),(1104,2629919),(1105,73146911988711186133827723),(1106,3247018808625449869326),(1107,1364715488643178534),(1108,133056343531693),(1109,126451421356128),(1110,126454038577241),(1111,69518842983037269615321177),(1112,1026934527917342874),(1113,10201464921),(1114,123616834470152191827386402),(1115,103366643605651),(1116,113813211979918),(1117,8929156479064548163719),(1118,3547457),(1119,238048629948464),(1120,2941215),(1121,2398328957551734112270),(1122,1103515515208040650),(1123,1288059732078305294),(1124,3449209),(1125,8486213898727913283599),(1126,13825605713),(1127,119311240405144),(1128,133606233923782),(1129,8412692696941886718105),(1130,3383599),(1131,3247018815222519611406),(1132,134156727894231),(1133,127008761258150),(1134,4464634536726706651192),(1135,13872496542763753201752),(1136,2892063),(1137,1042418959786412277015595376678),(1138,391234996059901507758966824990),(1139,14094540954),(1140,299615645646426784365235789894),(1141,7637645654190589665302),(1142,36573843430029008950460454),(1143,36574286196931022469922886),(1144,6973639411135840378894),(1145,711647912471961630),(1146,129755929600175),(1147,33853022344527157685223464),(1148,3481959),(1149,3579064711049407315990),(1150,4169256925423617785894),(1151,16309215371),(1152,16443662543),(1153,14765670607),(1154,1933507),(1155,1040456873416392902),(1156,133605428486346),(1157,8523422700980246069390),(1158,8412683685340961161351),(1159,3023183),(1160,833266547921461360),(1161,1094475876802961555),(1162,13614057440757258764296),(1163,32946918275615548856664098),(1164,102816082608270),(1165,11142297321521979711530),(1166,1396207697464320050),(1167,3023151),(1168,103375628089502813068115986),(1169,1094478076094898346),(1170,1441214007528063023),(1171,1734183115005848895502),(1172,194068164837424),(1173,85769423659067),(1174,1540347084392824919),(1175,1585329197751664657),(1176,8412683683694915035271),(1177,120960373219475),(1179,124523824041332732282282032),(1180,1044962120431952007),(1181,8965991420966902775942),(1182,968374535870169230),(1183,11437526296992653131814),(1184,8929264587446643253417),(1185,118211527385238),(1186,1288077325875011598),(1187,1771099123350428139534),(1188,2629947),(1189,111610899841052),(1190,4169256925423617753102),(1191,1771099121151404851214),(1192,995409330659524750),(1193,2398346971950243561486),(1194,102815746203675),(1195,963850593868234838),(1196,123615100291544634567647238),(1197,133606166577322),(1198,3514721),(1199,34155733486838174628380719),(1200,29319845686888028321480733),(1201,3481935),(1202,24181431311148993462222862),(1203,157786428899408),(1204,129757540212911),(1205,1597610),(1206,1040449725382910154),(1207,68916704772862491877720218),(1208,3579082729848245289008),(1209,107214867251356),(1210,1802435),(1211,3383607),(1212,36574286156372784414244886),(1213,4464634531777360658488),(1214,968376736504078478),(1215,11843201539279130247199),(1216,2810167),(1217,23878351220449002249248790),(1218,3449175),(1219,1292580927314640918),(1220,3247018808625449877526),(1221,3088727),(1222,10588822942266880737311),(1223,8929192506212366934151),(1224,1292563332980850710),(1225,3547439),(1226,1950085030084919310),(1227,26599578134329822517215302),(1228,36574175471427284128694297),(1229,1040432131183337622),(1230,125359158264002),(1231,117659958714422),(1232,3579064714901121007638),(1233,7932973744041330139274),(1234,1094501718346498246),(1235,14315123807345938333762),(1236,103366643761291),(1237,133606032556210),(1238,16309330098),(1239,103366643826827),(1240,1589797059895279630),(1241,102815008735374),(1242,13960241230),(1243,716152614697943104),(1244,69521352163620791612858502),(1245,842273747444818089),(1246,788217356300238987),(1247,842269348257251467),(1248,14430003350),(1249,3579082725451138383886),(1250,932341340804694166),(1251,133606502359210),(1252,2398346971951317434382),(1253,716157562165182584),(1254,3383631),(1255,73450766964290252902662348),(1256,2744607),(1257,2941271),(1258,97318390079534),(1259,1044962120432017583),(1260,1040432130981970062),(1261,8486340029205837258813),(1262,8929061886975671803965),(1263,15503745190),(1264,13208413754460270542886),(1265,2398328957551734079502),(1266,116560246309013),(1267,15369650290),(1268,122406174417886809864421391),(1269,8486340030308973068315),(1270,842274297670213779),(1271,3481969),(1272,1292595222710714416),(1273,11142099159290017587238),(1274,13557538989),(1275,14295900304),(1276,1040445877024571527),(1277,1441187618644942865),(1278,7158160946752088260742),(1279,968387732895285383),(1280,113808983597127),(1282,8782530966338704686193726175043598),(1283,6457135138404014801035),(1284,963870386419859479),(1285,13872496542212319518776),(1286,13872496542762679066649),(1287,512565815771121345115649622159),(1288,2398346971951317467150),(1289,936862533691826311),(1290,4464580488031405129753),(1291,83567246254135),(1292,1720459),(1293,14564376781),(1294,120960373448863),(1295,13208332681418425950255),(1296,1103514963975757970),(1297,15167873163),(1298,15167996013),(1299,927794302950825999),(1300,13893157006),(1301,15167774859),(1302,12322933991431280402446),(1303,111225640025575111036100625),(1304,13872496541113814548536),(1305,1508768004556062768),(1306,1585333595798102089),(1307,711635265403674654),(1308,124259646652605),(1309,1026936177319018690),(1310,118211057508499),(1311,1103514964042612886),(1312,2398346976349900914710),(1313,851282596369686674),(1314,120960373448851),(1315,1094477525197996179),(1316,103915594293390),(1317,96218677321870),(1318,15168135341),(1319,71635164107590728847581198),(1320,102816283967647),(1321,1597594),(1322,932332543839166510),(1323,14094557338),(1324,1693481561116835896),(1325,95667175825457),(1326,79169199677487),(1327,3023191),(1328,10201014327),(1329,1860102650487038022),(1330,972895730905194646),(1331,950371132476932238),(1332,133605092835482),(1333,3449191),(1334,1040449725315760270),(1335,118211594215559),(1336,8412710711340798935190),(1337,8412710711340798976150),(1338,936862535503962271),(1339,99517681959056),(1340,747680009636225049),(1341,968389382498336903),(1342,1026940026146586778),(1343,12416557208),(1344,96218408804491),(1345,14094393483),(1346,932356186829086879),(1347,120960239394955),(1348,8486326530506415587462),(1349,1771099123350428106766),(1350,2914801762269296582678),(1351,1094477526070509718),(1352,1094477526070542490),(1353,1099011914909311159),(1354,133605160050838),(1355,1679514),(1356,15638003897),(1357,133605831123098),(1358,13960339654),(1359,1585320401323089945),(1360,118211594494102),(1361,118211660873787),(1362,3247018815222519644182),(1363,1288077324264357913),(1364,1094498968359362743),(1365,127007620407462),(1366,134156727935186),(1367,2066283061724846407694),(1368,103366643826847),(1369,238054401105946),(1370,1022428728394137754),(1371,34155733486843123370377230),(1372,3579064714900986707990),(1373,3579064711049407315982),(1374,3579064710499651502097),(1375,1288061931101593622),(1376,297137347494756763937762803746),(1377,3579060201952221806617),(1378,1040449725517127830),(1379,133604757332146),(1380,114363102093451),(1381,1851597),(1382,15168299213),(1383,127008761389254),(1384,3579064711052628934726),(1385,69823436044572409723961478),(1386,13577312604388730871887),(1387,3247018808627060531226),(1388,120960708993171),(1389,13892198415),(1390,14765670539),(1391,4169432579004432842769),(1392,100616656593031),(1393,7600743172038122463310),(1394,8744783628215627874498),(1395,1026936177654563010),(1396,12618099930801560543254),(1397,8523413682232025497734),(1398,8966162581944348033224),(1399,53332287348800),(1400,1094477526137757862),(1401,1288072927291629590),(1402,3579060207452397428761),(1403,193528073035864),(1404,4169401058206027432006),(1405,100949475365906288218857546),(1406,118761685926023),(1407,113813011087441),(1408,114363102478471),(1409,968389382498762887),(1410,819754099772031030),(1411,34156139369260888311283782),(1412,133605428027539),(1413,127004197142558),(1414,1585329197751697487),(1415,111225344855148633803726895),(1416,8966158068998334627974),(1417,1585329197751697425),(1418,968361341394993287),(1419,1661876646850478150),(1420,4169450606599229603919),(1421,12617998475),(1422,1288077325875011610),(1423,1026944973747536011),(1424,1040450275608019079),(1425,36574175471422335386845231),(1426,289712427268365160154757873716),(1427,13208413754460270772294),(1428,824256049930616982),(1429,103366643826845),(1430,1040455771153162409),(1431,157794482004060),(1432,8560329705974331457736),(1433,1040455772629491847),(1434,100953275899579284265820174),(1435,14765670605),(1436,1089975025887764626),(1437,1441218405574606873),(1438,1026937276897755330),(1439,61146942257473754413815136910865662018),(1440,4464634540575601393744),(1441,175934276116540),(1442,1040450275608092807),(1443,3579082725451138416654),(1444,3579082724901046706193),(1445,2951834874649078087697),(1446,16241868896),(1447,193528878342224),(1448,3579060207452397232153),(1449,11437373169657520209951),(1450,36574175471427284195876889),(1451,1585333595798167632),(1452,4464580488581832212536),(1453,1040450275608510671),(1454,6774572421017909044438524787998786),(1455,1017924578943811722),(1456,4464634531777360658457),(1457,1288072926217846801),(1458,100953866267494516076961806),(1459,13557440685),(1460,4169319985712931749905),(1461,1094475876803010707),(1462,1040445326933483655),(1463,1040449725516931207),(1464,8560329705972183711912),(1465,6530656366031048024120),(1466,69520134529876093897367686),(1467,13960339591),(1468,56523849801464234482458638),(1469,8929061901822569136274),(1470,7158129430352400441490),(1471,1012721392766761445256419581966),(1472,120959836577951),(1473,127243907144476693860114454),(1474,130870020295329207393058863),(1475,133603750527158),(1476,972895730905047175),(1477,13892698183),(1478,133605428011155),(1479,7626953570371634206016490371997718),(1480,9664077871),(1481,68915671633577930871070874),(1482,842273747041968275),(1483,14764630091),(1484,12322785372643577421855),(1485,118211594018951),(1486,8929066404872709161106),(1487,12617969311017995788313),(1488,4169432579004432842799),(1489,133606166421685),(1490,842260551895662656),(1491,2744641),(1492,14765252747),(1493,133606502359242),(1494,1094478076094660755),(1495,133605831139541),(1496,133605830860978),(1497,1504253408134668358),(1498,8296332496021207130562548075782162),(1499,599232802117798418224710410263),(1500,68311946670107403721367690),(1501,30226576963107594317611036),(1502,8929264565456209174663),(1503,1585329197751664719),(1504,102816283877515),(1505,972895730502393991),(1506,36573585126071831024336951),(1507,1094492920508293259),(1508,127007485706375),(1509,133605830877331),(1510,117269494144196338226946082),(1511,827009236169709322316370542671),(1512,14765482123),(1513,1876170),(1514,111063225155723),(1515,12550750347),(1516,1532043),(1517,12215058489),(1518,1040450275608289415),(1519,118761685377159),(1520,1044962121035997319),(1521,8929070911221921120426),(1522,8929061902373466005673),(1523,842273746773524627),(1524,564557181948514960797456326795),(1525,11142189240628413808657),(1526,1288059732078313497),(1527,1026935627563204762),(1528,1094478076094898330),(1529,103366643761311),(1530,7932973748439779303562),(1531,819708463931842614),(1532,8412733227689466986690),(1533,932325396946477102),(1534,16443416783),(1535,571996609764109550677863374870),(1536,1589832798117167152),(1537,1026931779137937562),(1538,1441218405574606903),(1539,3579082724901046591502),(1540,1022428727588733070),(1541,3579082724901046837265),(1542,129755929501835),(1543,102816284008602),(1544,13960339598),(1545,819740898450939932),(1546,3579082724898160984081),(1547,8523310101641565421703),(1548,8412683683695116361863),(1549,122105197422654854925770786),(1550,115462278439071),(1551,851283146058317978),(1552,102816485294234),(1553,8412557571358597644445),(1554,86444025931174699101011982),(1555,12550750365),(1556,133605831155925),(1557,31133418919791602235465802),(1558,1040428282691068039),(1559,240186967199489090452912824335),(1560,103366643802266),(1561,133606166700245),(1562,87421443268750),(1563,932356186829086859),(1564,8486322025257252274310),(1565,896312544523829383),(1566,14765605011),(1567,1044962122311000233),(1568,3579064711052628934670),(1569,36574175471422335722389542),(1570,73450582312183234219262006),(1571,1040428282691272873),(1572,103366643761299),(1573,62871780391747587306209334),(1574,2066283055127776673814),(1575,968388282986668167),(1576,1026936177184751770),(1577,927828391167139870),(1578,12618009843414642122777),(1579,1000285777286429109445917474850),(1580,1950152650117210126),(1581,118208171499662),(1582,2398346975799809351702),(1583,873796744135131270),(1584,8412647653798116016270),(1585,8966135548799832473746),(1586,8486470663288824971398),(1587,133605831139506),(1588,8966135551548611543186),(1589,1040449725315334291),(1590,8929066404873044705419),(1591,1040432681274695830),(1592,7158124910807975280774),(1593,113812541137055),(1594,119309428031632),(1595,8523413684433464967302),(1596,102816082411559),(1597,968391031765778567),(1598,1040450824424702118),(1599,886434587192676242981432901662),(1600,1441251946517766192),(1601,69823804979453883109982342),(1602,15168299178),(1603,8523238035800787697811),(1604,2089335797133173826439968242941962),(1605,11031603344631304355874),(1606,932341891634348167),(1607,2398346971950243594254),(1608,34155733468823774910734358),(1609,128107534688406),(1610,1445686270402904102),(1611,968385533603700886),(1612,127008760782983),(1613,8523422700980447428758),(1614,1040450275608436886),(1615,4169256927622641041422),(1616,7158142938951252525190),(1617,118210788769881),(1618,116009148244110),(1619,13557293213),(1620,1040450275608043655),(1621,1040455769877831815),(1622,13556883499),(1623,1044962121572802695),(1624,1040432681274515591),(1625,1035927976296177703),(1626,12550791325),(1627,8966144552701491953818),(1628,1855545175393894479),(1629,87421510402063),(1630,1040445877024710791),(1631,96768164479022),(1632,9039449580055466311736),(1633,15168282794),(1634,510087517066008461280727744538),(1635,238046347968526),(1636,927828394320977935),(1637,12322888959833724805134),(1638,13577312602188029493265),(1639,4169401058206027431950),(1640,12617969311018801094687),(1641,7600896314770914394139),(1642,837756402579406875),(1643,3209985700644520189966),(1644,12322934001327489499150),(1645,100953792367898544210264078),(1646,7637825841061134737547),(1647,927828388952268815),(1648,909829390988296291),(1649,1089970077414260850),(1650,107214665932886),(1651,13893132430),(1652,11806790008317904691256),(1653,480377259350914093897645138054),(1654,810742502202261534),(1655,98967590600768),(1656,824256600088977543),(1657,788217355763310656),(1658,7158151948349799022735),(1659,12416606375),(1660,111063292403859),(1661,8523413693231168536710),(1662,133606166544550),(1663,1585367130567204918),(1664,133606233923750),(1665,102816753819818),(1666,101716571013289),(1667,1589895470011703334),(1668,8929066404873380405418),(1669,96218878623886),(1670,3288653839),(1671,15168037037),(1672,842269349196808334),(1673,113256207884305),(1674,702645111263797276),(1675,36574175471427282584936465),(1676,1040445325188653191),(1677,1035927977369919527),(1678,73450730012249808406995078),(1679,788217355763310608),(1680,968370137823658119),(1681,7932924197847889428614),(1682,73146875099735434166681735),(1683,7932924197847889485967),(1684,73146948904731627220058258),(1685,1094488521455362183),(1686,7600878270131204579382),(1687,1094492917286953099),(1688,124258371461295),(1689,36574175493945280184918033),(1690,8375790184001080483991),(1691,1040455770549117063),(1692,788223404620783751),(1693,909820593016225926),(1694,96768768532615),(1695,14765236363),(1696,15839543435),(1697,108202661326189092844003375),(1699,19647221500737045271928846),(1701,5313130711024602046502),(1702,133606166700233),(1703,58639839069350577686372486),(1704,133605830877365),(1705,10335526995),(1706,255041945181199821217651351566),(1707,7600878300365559554063),(1708,837756402579759239),(1709,1026934527514329230),(1710,65288746528713412862705809),(1711,7600761199081552486428),(1712,873795096478441611),(1713,103916131229846),(1714,101167351849095),(1715,1094475325906346131),(1716,127008760987814),(1718,842269348726972551),(1719,58639691477383589835980938),(1720,927820695659610193),(1721,436896997912944662),(1722,1089997561312190569),(1723,68915929865478614002499726),(1724,98967590600824),(1725,1035945575932084363),(1726,8412647649397385052299),(1727,8929188004810353401995),(1728,23878351220449002249248793),(1729,6715326496793754263686),(1730,7600770212331275804806),(1731,968375087236792473),(1732,124806650757288),(1733,8412557571359201657000),(1734,1026919682631073959),(1735,873801694353686703),(1736,133605160050823),(1737,123615100178952994481725446),(1739,932341341542989959),(1740,1292624905967648790),(1741,767579348133044891700750114838),(1742,58639802162356030840946826),(1743,109413756493959),(1744,1094477526137757831),(1745,68915671629080378624761991),(1746,113259362132049),(1747,7158160953350030549130),(1748,12987219458760962072606),(1749,8523220017004298854539),(1750,68915671611061580860604555),(1751,12618036865013211848726),(1752,824254950485975175),(1753,96218878451854),(1754,6457076583911337951382),(1755,711647909250457630),(1756,10551929466763308425241),(1757,5829869268256850755614),(1758,968376736571383955),(1759,1040432681274720431),(1760,62265509232592255197560846),(1761,69823804974949733793865862),(1762,968375087236694151),(1763,7158178970498392998043),(1764,8486430102296889712670),(1765,8523364137141049614495),(1766,8375664084311025746090),(1767,102816485359770),(1768,133605092581515),(1769,1094478076094898315),(1770,846779546028318867),(1771,1026919682631098536),(1772,927840490828922958),(1773,8486430115490425069607),(1774,1089973376486047912),(1775,6973549339143292837902),(1776,8929151952371149299727),(1778,133056343523430),(1779,8486322025807343861928),(1780,963869287847886937),(1782,126456320385126),(1783,1035926881885814886),(1784,1035927977906790439),(1785,1094500068206264470),(1787,8194885798074592952549515871928349),(1788,1441187618846277677),(1789,2914878330610391531537),(1790,15839084683),(1791,7158165463545855164550),(1792,927820692370874383),(1794,91281500151093737711550502),(1795,532372856547274895651708911754),(1796,34156139261164601313984526),(1797,123314123386407213708361757),(1798,1441187618644992029),(1799,66494130168096287231303694),(1800,26296534905579585715617823),(1801,2914878330060702867487),(1802,927844337978490958),(1803,1044962121572728967),(1804,96768432914478),(1805,113643491624268673533354039),(1806,13208332681419566997542),(1807,927841584031473721),(1808,6715425585332478287929),(1809,810742502202245148),(1810,98967590600816),(1811,1396214294466838550),(1812,12483190848),(1813,1026919682966642856),(1814,1585380328733417564),(1815,1288061931101593614),(1816,13872987473606244515896),(1817,16376553667),(1818,7600896314764337471503),(1819,16241868912),(1820,1035889492785487943),(1821,927825092632322126),(1823,69521167673662056447795350),(1824,1288072926217814033),(1825,34155069282443883503075345),(1826,8966158069548157657238),(1827,1022435325195247754),(1828,1040449725315760209),(1829,8929151952371149709393),(1830,34155733468823776722804767),(1831,1049452525919731854),(1832,1040450275608486038),(1833,118211661480048),(1834,968390482211307670),(1835,16241868920),(1836,1855545175863590960),(1837,4169432588351825109009),(1838,1040455771018895529),(1839,8338838155103873089670),(1840,702640713217220636),(1841,891791900586811473),(1842,927820696128970767),(1843,12483190880),(1844,279805884750227058823260405774),(1845,102265185525790),(1846,102264246001680),(1847,133053390389264),(1848,1089992070196510798),(1849,102264782872600),(1850,82211125134830995513655304),(1851,1026919682966651047),(1852,7158178974346951868550),(1853,6789226075724599992455),(1854,1040455771018879144),(1855,1040455771018821678),(1856,1040432681274704047),(1857,1040432681274703918),(1858,8929215034653381017714),(1859,13893156879),(1860,12483190896),(1861,14362214489),(1862,12483231859),(1863,4169319980767008645151),(1864,10588940058398791647246),(1865,96768768483467),(1866,73450176515335513948962955),(1868,118761685704851),(1869,411078048925822023393198867443441444667426),(1870,8929043853335708835897),(1871,968361341193633856),(1872,102816619552915),(1873,73450729886136376067539078),(1874,69521167570066619963170950),(1875,1445717609303179343),(1876,8929174493463661822102),(1878,58639839069354975732777094),(1879,102816082632846),(1880,26297162157915291007500302),(1882,12323321301549594304543),(1883,1288125156241432598),(1884,1360182748199043086),(1885,819738700904136727),(1886,698140964632444992),(1887,7490076195303727554574),(1888,16241942714),(1889,113261912113209),(1890,127558852329543),(1892,86744892178375571109584952),(1893,193528610824289),(1894,1094501714923724970),(1895,1860030078893899793),(1896,100953829121806994521063503),(1897,1089987120515678387),(1898,13758849199),(1899,1040445325121503367),(1900,108207346902780901425987648),(1901,123314123386405015691821122),(1902,113647513365766309310562358),(1903,102266796138550),(1905,34154552746581075045859342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576148 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87c54988a704c1 0x3762453cd0305ba 0x213c2a188a7113a 0x212c6d0880b1092) (w 0x7c403581eb03a6 0x816695820503ee 0x93c5c98d891355 0xb6410882b51522)) (q (w 0xad42dc8590849f 0x6e40b2824e85b3 0xad418082fb0dbe 0x229c0b28bf0914f) (w 0x6ca453c6df0372 0xb641be8bf10fa6 0xad418088a71552 0xdf455448a78dbe))) (q (q (w 0x248c45b81b50372 0xb6419b81b8926b 0x81436f88a7126a 0xc041278bf0840b) (w 0x3422127c2b505f6 0x59c35e42d98396 0x26ae0fa88da914f 0xd7a501c8c91c35)) (q (w 0x5944534aa98116 0x2fc664a8924914f 0x281264ac4bf0a0d 0x19ec5744d038116) (w 0x3426053819895d3 0x34ae1c5845d18a1 0x6626a2c39b1c1d 0x35260b180a50242)))) (q (q (q (w 0x1aa6b5cec90315 0x1040d14d9583e2 0x27c45b14041818a 0x374c49a40c58522) (w 0x1e1c3f885f2926b 0xcac028801b02da 0x63c0648137026a 0x22f430185f106d2)) (q (w 0x3e4552849f0d06 0x5b61ae8b2a8037 0x6a2413c00d104d 0x1c75241a982be) (w 0x2cae0088d6093e3 0x30620fec00703f9 0xe446954c198712 0x25be1bc896e9a57))) (q (q (w 0x82a0e8c1d11aed 0xcec179420b8a36 0x1c6602f871885e7 0x3a5266ec01119b9) (w 0x57c0344d618022 0x35de0af8dac80d3 0x228a22ac37508a9 0x10fc06248a3801a)) (q (w 0x7603e801c818b 0x30626d6c23304e5 0x4458f4c19871a 0x1c660028718963f) (w 0x35826bfc1671afd 0x47c37f4d61801a 0x35de04f8d768dff 0x323a17ec3df05f9))))) (q (q (q (q (w 0x2efa1efc0790506 0x22c0354dd3896e 0x120406582a69bc7 0x190409a82e9058a) (w 0x17c426280fb0622 0x19ec36786830c6e 0xb164ae8bbe854f 0x2c92240c19f0df1)) (q (w 0x142c1e0840108fa 0x257424e85ad0a0e 0x192c327867b1192 0x1eea1e0c4bf0c8e) (w 0x131400d4641897e 0xd6c1ab8d888037 0x8640548e4e964b 0x37ae1d989391a32))) (q (q (w 0x1d8a6face91031d 0x9ec1054a37946e 0x36be0838dae9c07 0xd44028802101a5) (w 0x251458e86e516a6 0x22f4301863706d2 0x383e68686e496a7 0x2b3a3e2c2790f89)) (q (w 0x198a71ecb45076a 0x111c62746638506 0x224c572842a9c9f 0x3a4603e870c95cb) (w 0x2fbe02f806317dd 0x3a56093811f0381 0x3a5e38f83171009 0x30fe61f8219188d)))) (q (q (q (w 0x3a9623482b90b29 0x2ba594c20f1651 0x34a755c007001a 0x28dc3be42c38586) (w 0xcf619e87d49d67 0x1fa440b830d1105 0x1c844cc88169d8f 0x203c40588151036)) (q (w 0x1ddc472877c9dc3 0x33245c8894691cb 0x107466c8d709dcb 0x26ec10b8af09ae3) (w 0x289c3b841e583ca 0x213c71d863c9377 0x289e424884b0e4e 0x2bc63bc808b1095))) (q (q (w 0x29024ccc3111331 0x283c13b4e3b861a 0xdb42b1873c941f 0x13ac24284ee9dcf) (w 0x3ba600f880e890b 0x3bae20f86a313c1 0x3bb60b0815d0f19 0x2ac2158a1314cd)) (q (w 0xfcc4498a3a9427 0x299e05588131012 0x2714777c0391451 0x299c0558ca50f1a) (w 0xd8c2c485c89de3 0xfac20a81c70ab2 0x342c0618451052e 0x10bc1d8803b04ea)))))) (q (q (q (q (q (w 0x13942708a131126 0x58c0a88eed14ce 0x35f477844158156 0x2ac4098809082a) (w 0x162671c884a882b 0x284e3f381070eed 0x73c0e481cd1bb9 0x32e633d8cb894cf)) (q (w 0x1c26bece8f00d5 0x1fba038c4fd1a7e 0x3ec39847258e4a 0x37763c0849f0fce) (w 0x38e640b843b1015 0x20025e3c3f9178d 0x32e43c04ef18876 0x36c0dc85949973))) (q (q (w 0xfe425784e918be 0x3bce484846515fa 0x106c1fe837316b9 0xf061e083689deb) (w 0x3bde4258d5510f5 0x12746688d2d1425 0x284e24e8dc9093e 0x10ec424844f109d)) (q (w 0x8d45034d2d8ae6 0x3be6054817e940f 0x1a8622786a1164d 0x1c5638a83170ef9) (w 0xc0c17d8d87024a 0x5ee1e4817a9b0f 0xf2657e8dbb095d 0xa26ddcda11d45)))) (q (q (q (w 0x3a8e25b84bf1b22 0x1a92734c5431cd1 0x3552352c39b020e 0x206a77dc07d050e) (w 0x1eae40b88150f56 0x202a77ecc3100d5 0x14f277fc74b069e 0x2e445024eb59d6a)) (q (w 0x205c3d6886f106a 0x31fe6e48c7e9e03 0x1d12781c2850ae5 0x5ec2834f05862e) (w 0x1a241b583690a12 0x17ec2fc85f70c8e 0x1c68e417b869e 0x4e416d83228bf7))) (q (q (w 0x46c180821101ce 0x3c14389413996d6 0x25ae119896a85b7 0x27cc2e74b6b99d2) (w 0x27ce1828309179a 0x127a080c101053d 0xa7e33d89770afe 0x15d22bfc3cf0a6d)) (q (w 0xf461e783d1122a 0x25745898171016d 0x1f4a0b8c4450bd2 0x2cb46b445e98a26) (w 0x117c26984ae922b 0x2cb62ce8bf889a7 0x2f36245859d0725 0xa8403a8c790fdd))))) (q (q (q (q (w 0x180c31b88c705d6 0x30f45fd42a181ee 0x24bc1f98c110df6 0x10c427888171c72) (w 0xa8434a850b0a0e 0x1f5c40d84d104b6 0x1f2a150c72117b6 0x38e42be8c1100ea)) (q (w 0x1f2e21886d9141a 0x8403f83cd08fd 0x62c09b813505d6 0x180c2f88637118e) (w 0x142c28384010f96 0x13443c588071022 0x27a4364402181ee 0x3241748a0d1416))) (q (q (w 0x17c431b88c9118e 0x8434a868d0c06 0x201c07b82a100d6 0x206c39084d10f16) (w 0x1e32010cbdb0fae 0x2e4a064c10d022e 0x16fc0344137845a 0xcc092824f1702)) (q (w 0x1e32034c93d00c6 0x31d42ae8bdf00c6 0x8b41a18c2304b2 0x2ea12cc8131b16) (w 0x203c69981a70ac6 0x206c39088171722 0xc041278259063e 0x1bec679806b05fe)))) (q (q (q (w 0x24f40928be71a4e 0xd1a034c0690177 0x36f41598137826e 0x2ec01980690f1a) (w 0x295a034c93d1026 0x202c4db846b02ba 0x96666c88168177 0x27343448e390a11)) (q (w 0x3bb2150c41904b2 0xf3653484651736 0x14fc64c826b0161 0x1a2c4ad851300c2) (w 0x270c20c8395079a 0x1bec21e84f100ea 0xf9460343cd901e 0x13c403a86fb079a))) (q (q (w 0x2adc40b43cd901e 0x3746f9880d097e 0x1a8c6a1447f9026 0x37ca12cc80d04b2) (w 0x205412c86a39d3e 0x1f5c2ca850d0a26 0xf9440d847f0272 0x3bb4035846b09de)) (q (w 0x24c04680990f1a 0x13c403a8813079a 0x204c3514139901e 0xf3609c80ba84b3) (w 0x2e4421f8e691035 0x11fe40a86fb102e 0xcc01a80930a7e 0x11ac679878d00d6))))))) (q (q (q (q (q (q (w 0x203403a83cd09d2 0x144c23f43cd8176 0x26dc0028075079a 0x24c052806b000e) (w 0x34bc12c43cd901a 0x9662328b9b1dda 0x2ec031813909d5 0x11ac09c84e888ff)) (q (w 0x2ec1e6847f0f1a 0x22c205dc19504b2 0x12dc2ce8abb0282 0x1eaa09cca9d0862) (w 0x14245c8868f13de 0x10c41f984eb09e2 0x2aea0cac80f153a 0x20340ca814115de))) (q (q (w 0x1ac2188139110e 0x2a404b8a9d101e 0x2ec3b3881300ea 0x4e6019803519fa) (w 0x332c25b88871019 0x6342ff89631576 0xf362328b9a84b3 0x1d9c03a8e3904b1)) (q (w 0x33f440588150176 0x96609c8033006a 0x3b6c1f487930f01 0x2bbc3c0447f8cd2) (w 0x10cc665866f130a 0x1fbc4ac814b08fe 0x20442ec87d7151e 0x141a23fc78b100e)))) (q (q (q (w 0x180c344818f0932 0x13c42108675139a 0x114c27784e907ca 0x1d412c814108fe) (w 0x2ec3b380310032 0x1a2c4058815101a 0xcc01a8cfd079a 0x33ba09cc80f0272)) (q (w 0x54c3c64259863a 0x24ec607447f80be 0x4e423f82148933 0x1e4e03a85d88d47) (w 0x1e4c3e5c01f0fad 0x125c3b381390d16 0x1f2a4e1c80f0a52 0x1ac0ca83950bb2))) (q (q (w 0x203c4e180910146 0x1a8c229846b0f1a 0x1d9c09c807508fe 0x203a23fc5290176) (w 0x17f44c2849d15de 0x1f5c10287ef1c5e 0x1ac0ca83950bb2 0x1d420c80910146)) (q (w 0x1d1429480bb0ece 0x18c277845308fe 0x258c1fd8cca832b 0x38bc3d385ff07d2) (w 0x4142e98669028e 0x201c0a38eb101fe 0xfee3a287670f16 0x2a44351c5d90fad))))) (q (q (q (q (w 0x202c34583fb0fde 0x18c2778453032a 0x1d9c03a804b00c2 0x11fc29484970176) (w 0xf94150880e832b 0x13a4277880b09e2 0x6543c6846b14ae 0x206a0cac13900ea)) (q (w 0xa86278880f192a 0x17e41f28689187a 0x1a2c3f78e2f0f4e 0x125c3b380751016) (w 0xfee3c687450a52 0x38bc2fc86890541 0x5943f783fb1206 0x50402f878d08d6))) (q (q (w 0x1d423f8745032a 0x65605d87670272 0x7a44e3856919dd 0x33ec05982d704d6) (w 0x17a452b8aad0b2a 0x144c515878d08d6 0x4e424b8195102a 0x17a46f940b38176)) (q (w 0x28ac633878d01ba 0x203409c88130a26 0x167457340bb8166 0x1e3406d8a950772) (w 0x4e4404881300be 0x2ec059880d08ca 0x2f6c1ac880e8177 0x1c842c985971036)))) (q (q (q (w 0x1e340648c5f08b2 0x29a4274806309e2 0x203423280bb1be6 0x4e440488130166) (w 0x2ee0488b908167 0x6562ac8a4f0ac1 0x5dc01f85a900dd 0xf440998409009a)) (q (w 0xfe11f8e75016e 0x1bc41948bf30df1 0xfc38386fd140a 0xdac28585090692) (w 0x17ac45e81ad06da 0x75c0ee86bf12ba 0x1d4360899304ca 0x1361fb8c36807f))) (q (q (w 0xe4a037cad3075e 0x28a205bcc331a9a 0x3042099c78d012e 0x357412c4177812e) (w 0x15642448569027e 0x204c1c98bcd1476 0x203c5a887211012 0x22e40bb84310846)) (q (w 0xe404b8515101a 0xe541d983a7005e 0x1c92017c78d0266 0x1d9c0908d0902c6) (w 0x28ea017c78d005e 0x202440983f308c2 0x5de28089028267 0x204c2248133088d)))))) (q (q (q (q (q (w 0xe9c1dd41339012 0x25c099842d13f2 0x3562017c02f0f1a 0xe2c6ad846102ee) (w 0x5de0908d088267 0xe40ebcb29052d 0x365c13a82291452 0x7763c680a903e2)) (q (w 0x20542a188950d6d 0x144c40d87ab1452 0x205c28687250272 0xfcc58084311722) (w 0x1e340ee806b0a56 0x966054889883bb 0x158410f8b9104c5 0x1b8440b426b8a2a))) (q (q (w 0x18941358be10a82 0x1e40c685ff13de 0x10c40a081630ece 0xfcc1028b01090a) (w 0x1e3420c825900d6 0xbe01781dd0df6 0x77614180791409 0x32220bbc16302ed)) (q (w 0x180c130818b01fe 0x1fc1a883531326 0x15cc1af875f0d82 0x1bbc385870d111a) (w 0x1ac38386fd0e06 0x87c19d86630ac6 0x1ac28a85590ac2 0x2a646b2426b8282)))) (q (q (q (w 0xecc5f08aab1452 0xa861f98b0103ee 0x564580843104d5 0x1142135c3f3090a) (w 0x65403a82d782fe 0x9ac37882830ef2 0x10c415085151596 0x96403583f31602)) (q (w 0x5dc20c8205005e 0x158419d830084b3 0x121428a803b0072 0x8141f982a11452) (w 0x96400380970832 0x1de212cc007000a 0x12fc24e426b9e02 0x21fc5ab886286b3))) (q (q (w 0x86c6c543a790ae 0xeee29182ff0602 0x28121fdc0071a49 0xcac0d687fb0fe2) (w 0x6344c9897104c6 0x102628386950c06 0xf7e198832907bd 0xcc477144239a8e)) (q (w 0x1dc43fc8d4708a3 0x1144745445990ca 0x225a228c4090fee 0x1ddc4798779007e) (w 0x116410f84510efa 0xfe035807514b6 0x32544028d470ef9 0x1146131862712ba))))) (q (q (q (q (w 0x1c4440283df0ef9 0x1024194876487bf 0x11441ef84bf12e2 0x1c1421187f88813) (w 0xf3448644238ee2 0x140621486d888ff 0x135a2d4c285048d 0x1aa23fc48b08fe)) (q (w 0x15d42d482790c2e 0x122e285868f13de 0x1364241812714f5 0x45423f4483919e) (w 0x8e21edc3db0906 0x159c2c6855d19e2 0x28ec23083931596 0x351a23fc00b000a))) (q (q (w 0x1ac52d877d07be 0x3be42248075014e 0x3a8c3fb847f02fe 0x14003802f0996) (w 0xf7e1ed8b8907e6 0x1ac11c817d1e05 0x10bc4968a3a82fb 0x27bc0be80a91df2)) (q (w 0x142c344868f0cf6 0x1c017800b07be 0x2e241f98029000a 0x1120bec43107b6) (w 0x11841c98acb0a26 0x296c21142399476 0x112403a80a700d6 0x2c11c817f1df2)))) (q (q (q (w 0x9ac035423987e6 0x3be42248075014e 0x2a4373426b82fe 0x2b2c51489a50b1a) (w 0x127c1c9839501e2 0x28ec2298461093a 0x1a54344867b04d6 0x2c1ef817d0a16)) (q (w 0x10c411c83f30052 0x1c1ed8b89005e 0x23142e4417d800a 0x29c52d840884d7) (w 0x26740bf844900ea 0x185c035826b09e2 0x5f45b389f50ad2 0xbc00583f30472))) (q (q (w 0x2e240148005000e 0x2ef46f2417d87b6 0x12142458d590a86 0x395c71b80070d62) (w 0x2d3403883f30e4a 0x22c40538d588473 0x49c1d8890d1286 0x10c40be80710472)) (q (w 0x1454596417d96ee 0x49c63d82050542 0x10640be82591712 0xfcc5e9417d8016) (w 0x2d820bec17d0473 0x1064102425184a2 0xa862df8bd084d7 0xf6e2b08b950371)))))))) (q (q (q (q (q (q (q (w 0x294c27780df0369 0x5f415083db0672 0x199c3d042a187e6 0x50427884310a3e) (w 0x294c4ba89b519ce 0x5f420c83db036a 0xa8445b80f107e6 0x18e2150c2a11636)) (q (w 0xf6e2b081b902ca 0x4c51c8c870a29 0x13ac75681b51ac6 0xf6c1168bd314a6) (w 0x5f41f982a117b2 0xd7c366426b84d6 0x6d434d8ce700ea 0x5940b1833b0f1a))) (q (q (w 0xf6c119806b04d6 0x9ae0be83f317b2 0x1a54148899500d5 0x141473789d703a6) (w 0x10c422383dd1556 0xe943588a9d1c6e 0x167400f807515a6 0x13e44ce8b4d02fe)) (q (w 0xfcc0da8c3d09e2 0x5f45338ec10e4a 0x11ac56342a184d6 0x241215bc2a1056e) (w 0x6d471989750b82 0xa860be82a1056e 0x30f215bc1b91909 0xadc1f9855d0b76)))) (q (q (q (w 0x12120bec17d0542 0x5fc2ce805f1ca2 0x1272150c3f5001a 0x1ac458b43db8cf6) (w 0xa41ca806b1e06 0x28a44ec85631c6e 0x17c36e84311216 0x114c2758a8700ca)) (q (w 0x14541508a3b133a 0x9ac5338725163e 0xa860be83f50022 0x19402f895b1af5) (w 0xf761fa890909d6 0x2ec22c803f08a1 0x284048807509e2 0xfe01480a300d6))) (q (q (w 0x144c02f80b31be6 0x138453940bb963e 0x2ec6ad842b1af6 0x9ac1ee8b1f0a26) (w 0xa840be83f50022 0x2ee0be83f517a6 0x128a150c3f71819 0x36c52b43df94be)) (q (w 0x1f0c01f43f781be 0x26740bf859d0166 0x2f4c58f85130022 0x5f413583dd07e6) (w 0xfcc25d8a6c807f 0x114c1ef8f0287bb 0x1ac1ca8a3b1c6e 0x28a40bf84310ac6))))) (q (q (q (q (w 0x17c56486dd0e32 0x14541ee8029090a 0x4458f803f0e4a 0xfcc5e983f702fa) (w 0xfe05d80f104d6 0x2ee00280a316e9 0x1d2a0bec09f00d5 0x303c035426b885a)) (q (w 0x3984627874a87bb 0xf7e3ab84310876 0x10aa204c1631861 0x3862211c74b1296) (w 0x14f2216c279050a 0x67c3774451875e 0x11fe0e38a7688b3 0x3aba241c3571351))) (q (q (w 0x122e118855d00c6 0x135e13b81d3057d 0xd6c2de848b1c45 0x8c424181670686) (w 0x9cc2b48e768907 0xfe425d855d04ee 0x7fa245c2350ea6 0x281c1fc895b003e)) (q (w 0x72c11a85b10eb2 0x120c3a1848b038e 0x1a82241c74f000a 0x158c28687550736) (w 0x1d342ae856112b6 0x16c43ac88ff07f2 0xd0a245c75b0e86 0x271c4ad85bd00ce)))) (q (q (q (w 0xa145eb848a89b3 0x3452270c48300d6 0x257439c850b033e 0x37ec327808b0dde) (w 0x87c142863f1422 0x10ec241806b09c2 0x195428544838e9e 0x193c4f7895d161e)) (q (w 0x2e841b685470c9a 0x1d1c3a8828512be 0x13863a78c130eb6 0x2e6403e84590e71) (w 0x4642598395083e 0x12dc25f8d150052 0xca430944598eb6 0x2c3c189824906aa))) (q (q (w 0x1a3c45e89ef06da 0x16a45df85490d2a 0x24dc46a89cd08b2 0xb8c3a7801f0a52) (w 0x1d6c39d875109c2 0x11661428483000a 0x116622c843b0e9d 0xd0c14c805f09ad)) (q (w 0x135e3ad8231135e 0x135c245c2350915 0x116439f87410692 0x3a4c37744d78906) (w 0x1cfc26b82790522 0x36ac1e944d788b2 0x1d8413c848b0462 0x1d243a7801f03e6)))))) (q (q (q (q (q (w 0x1cfc2418349000a 0xf4e3a284d708b2 0x10c42ae842d1dcd 0x12ec630842b00ca) (w 0x1d1460987490ea6 0xf4c3a583f5007e 0x2bf401443d38eae 0x11661ca8792885b)) (q (w 0x1f4c235810b0b1d 0x120e01b8caa8217 0x1bbc16d8d170e25 0x9dc715829515c2) (w 0x7c43ad875304ea 0x1bbc7308ade8917 0x359404a83030977 0x150c6a8874f0916))) (q (q (w 0x1d6c3a4861f0eaa 0x1d5c1e9810b0da6 0x39842a18ade8917 0x326404a87550dde) (w 0x135e3a787570eb6 0x1d3225dc4bb0ead 0xdb41ef864b1406 0x1d3c60987410ca2)) (q (w 0x13863ad87570a86 0x3a8c5148bbf0e95 0x74c01d88e30d1a 0x1d6c2a184e10b46) (w 0x135c3a787410eae 0x42c369848b1826 0x7d4287450587a6 0x135c28287550a3f)))) (q (q (q (w 0x304c1e9810b0da6 0x326428f448b8916 0x10ec75185a889af 0x1384282c03f0e96) (w 0x1b4c3ad85430e9e 0x1ac14283d30216 0xbfa270c7570916 0x35a228fc1f7122a)) (q (w 0xc822c7c53b0436 0x163c0f78cf71762 0x279417085908643 0x2854389813f01da) (w 0xe2c59085410e9a 0xec4838acf0a72 0x1d6c3a981d3005a 0x120c28f83210e82))) (q (q (w 0x42c36984e10eaa 0x386c3a7402d87a6 0xed42a0874d0a02 0x304c016853f0a76) (w 0x1d54241851f0e82 0x1d6c245806b09c2 0x1d5c1e9810b0da6 0x10c421d826a805b)) (q (w 0xb6016874481db 0x8761f0821d0aa1 0x1c4a135c5130059 0x1d2c2fd810d1332) (w 0x37ca170c7550eb6 0x2404563882701c2 0x11a400f874105c2 0xb863ab8753000e))))) (q (q (q (q (w 0xc8618182ff1825 0x25121f0c5130ea9 0x180c31b836d1c1e 0x244c369448b917a) (w 0xc0c16d8c131962 0x1b4a270c3d30eb6 0x2f7c3694501822a 0x12dc25f802905c2)) (q (w 0x14ee3a783d30eb6 0x1cfc3a5809d0975 0x1d043a681db0736 0xf4c369801f05c2) (w 0xb8629487450e9e 0x12ec5918bfb0e95 0x14bc1708007177e 0x1b5c44d895d164e))) (q (q (w 0x150c29d85af0d9e 0xb4286875b0a52 0xb41f087450e9e 0x345433e802885c3) (w 0xf863ad84b7097e 0x1944259803b0b45 0xa436983df022e 0x12dc25f8d1507c2)) (q (w 0x1d143a783d30eb6 0x3b42d1857487bf 0x2c9c297839503a6 0x1b3c36a889b13de) (w 0x1d6c2a183df0b5e 0x1d143a7802d0a1a 0xb6135875505c2 0x150c0f885050e7d)))) (q (q (q (w 0x7c08a87550642 0xb416d8c1309c2 0xb63ad874f0e8a 0x3b625b84bf0859) (w 0x9ae245868319a1 0x1d5a170c1170da5 0x434170402d805a 0xf4c23386d285c3)) (q (w 0x1cfc5b9827487bf 0x10ec3a283211742 0xf4c170875b0a86 0xec43aa87570e96) (w 0xf7c5ef8b210076 0xa417081830966 0x1d6c1e984bf1a2a 0x1b4a170c74f096e))) (q (q (w 0x9da190c11b0242 0x7c40cc83010676 0x2e4c1a343df814a 0x1b4c0d482b317ce) (w 0xf866ce8a7f07be 0x388c1598225068d 0xf7c18f86d30352 0xc8424a87491b3a)) (q (w 0x4dc5f3422587a6 0x4de0ad82b313da 0x1d2c03a83c70e9d 0xc841708d090332) (w 0x1bbc0b1828307a6 0xc8409b86d3033e 0x89439f83d30ea6 0x8967538924826f))))))) (q (q (q (q (q (q (w 0x1d14170874f0eae 0xc7c0bb874a863f 0x1d6c3a2813705b6 0x7b41ab832282ef) (w 0x2f9c0fe8ead05f6 0x5dc36981a90566 0xf4c190874904b6 0x1cfa0bbc745026e)) (q (w 0x1d4c09b817707c2 0xf4c19087450e92 0x5de2d88742826f 0x4de0168759026e) (w 0x6a601681770eb1 0x141c1e584411775 0x257450585af0a16 0xdb4325864f1192))) (q (q (w 0x1d443a78757050a 0x1d643ad831f8e8e 0x304c190c2e1005a 0x1d5a191c745026e) (w 0x1a5445e836d0522 0x2ac3778d5f0a16 0x6621e3c2e10132 0x16c43a181630872)) (q (w 0xb43ac83d30e92 0x4dc609874f078e 0x4de191873f0e8a 0x142c5df84310845) (w 0x33a4327874f12ba 0x1d5c17087490352 0x14046ce43238e8a 0x5dc1e9874913da)))) (q (q (q (w 0xc8c18182db1826 0x1d1401687590eb6 0x45445487b282ef 0x6a44f686d31962) (w 0x1d4c18182db1826 0x1d143ad802d07a6 0x1d640bb873f063e 0x1d14170875b005a)) (q (w 0x2efc4a584ea805b 0x193c618895d0b7e 0x3b240c68ce90282 0x1cfc3a787570352) (w 0xb843ad87490642 0x1d409b87390e8a 0x27b40d44137805a 0xb6c6098d650da6))) (q (q (w 0x1d6c01681370606 0x318a016c74507a6 0x307a09bcc770952 0x5de6a78d770462) (w 0x2a0448c80a5036d 0x2d920d4cc0f0d02 0x3332118c07504d2 0x285443442db921e)) (q (w 0x1b6a170c7e10e56 0x19dc22d431f8146 0x5c431343218d92 0x1e4143862d128e) (w 0xa1c4d88b128647 0xf2e2188966878f 0x14aa1e9caf71539 0x24435e43df963e))))) (q (q (q (q (w 0x394408681171452 0x12dc25f885b075e 0xfcc74243af910a 0xf864268b77150e) (w 0x142c5df84f10862 0x193c4ae85070847 0x206418b87d1124a 0x221439a888109a2)) (q (w 0x13c4129442d90ce 0x20e43d8843b01b2 0x2064142886710e6 0x11244ce42538fa2) (w 0x216a21cc83b10ea 0x295c23384530bb2 0x2edc55f4495872a 0xc341d780751d92))) (q (q (w 0x51c44285151dc6 0x1f4443a880307be 0x1fac40c8867085a 0xebe129884d007e) (w 0x216c0ed83031c21 0xec4244887d0926 0x10e445389030766 0x10ac6ad8bcd0726)) (q (w 0x21d40bf88b91452 0x2064142842d1076 0xfc3f583f30fa2 0x10e61d78253109a) (w 0x229c35e84951539 0x1d404b8091017e 0xfc3f583af0872 0x10b2129c253109a)))) (q (q (q (w 0x94e12987590342 0xebe1cd84bf0941 0x13a41f284f1168d 0x2d3c273443989de) (w 0x19c42fc83e50d12 0x122621c8141031a 0x21cc41c84f30cad 0x94e12988808927)) (q (w 0xc8a24ac1171ca1 0x101c29b8bbb0482 0x2c4c78183d108ee 0x1e41418445125e) (w 0x77434a86c11102 0x1f4443988390f62 0x94c387881910ce 0x1dec0cf842c84a7))) (q (q (w 0xf46226832384a6 0x58c0848d090d79 0xd244ee836119f2 0x94c3bd842d1032) (w 0x64c485410987e6 0x2844275866d00ea 0x142428a821f09e2 0x158c4ae85590aba)) (q (w 0x42431f875f0c9e 0xf441f9888113ee 0xa0c218886710ea 0x1f4440c83230e1e) (w 0x10b4129877b0336 0x2eec00e83e08213 0x101c2788477079e 0x1d7c5898575125e)))))) (q (q (q (q (q (w 0x27bc4ae8881088a 0xa0c1b5864d0c9e 0x21cc41c83230e1e 0x219c21681310fa2) (w 0x15fa00ec1091032 0x3c0c2ba84770492 0x1a543608b13125e 0x2772084c4450506)) (q (w 0x19ac192813180e2 0x22120c9c2490baa 0x20e41248537099a 0xfc6f080f287a3) (w 0x1dec21684570222 0x2064387828304a6 0x220408488bd0fa2 0x1c3c00e88671072))) (q (q (w 0x763e888190646 0xf42084c9371109 0x263c4dc425388ee 0x1fac42d8dcb007e) (w 0xc0c00e830d097e 0x1b0445e836d110a 0x94e27882530ae6 0x1abc163820d0c0d)) (q (w 0x101c45e888b06da 0x1f3428186950492 0x21cc3d88253125e 0x64a129c291088a) (w 0x15cc2ba82c7041a 0x1a3c45e89ef06da 0x1ec412985090d2a 0x1c3c148844510e6)))) (q (q (q (w 0x22044ee819d10ce 0x20641a4801d0812 0x216c24a806e8327 0x7441d84b7097e) (w 0x23ec0a088ea84a7 0x1acc387432390ce 0x94c1918431088a 0x41c00e888510ce)) (q (w 0xc8e618880284a7 0x10ec47d832b0282 0xf461a4801d097e 0x41c129884d10ce) (w 0x2dac0984253910a 0x1a5463788bd0606 0x741e88bbf01e2 0x21321e8c4bf1032))) (q (q (w 0x1fac43383d1007e 0x64c3bd888104a6 0xed44984253910a 0x4c461888a71daa) (w 0x7440c834910ea 0x173a129c25310b6 0xd4c46484790a92 0x1d6432586c506a2)) (q (w 0x8cc6138b6b0b66 0x206418b8131064a 0x1ec444282530e6a 0x94e440801d10e6) (w 0x1b040e983090d8d 0x362c2b88d6d0fd6 0x31410085450e1e 0xd441a9884d0b9e))))) (q (q (q (q (w 0x1d6414c856307e6 0x16cc13c8141114e 0x309c19f89691a62 0xc941198d8f1862) (w 0x21d443987b10262 0x7468783491076 0x64c3bd88811032 0x64e129851510fa)) (q (w 0x2462129c403122d 0xbaa1e8c0370062 0x5046ad43e18622 0x2e7a201c83b10ea) (w 0x6343bd4407898a 0x102600e80750156 0x10b62048bb70315 0x10ec42684091821))) (q (q (w 0x1d640bd89610862 0x1ec427884fd10ce 0x206444088731072 0x5e406580e88813) (w 0x382c268824b0bda 0x257451a8bbf0a6e 0x13cc324864f0bee 0x25841b5875f0666)) (q (w 0x18ec038875913ba 0x22044398839126e 0xc9444282c11032 0x213425280cb90ce) (w 0x3a6440801d0d66 0x117418683c110b5 0x1fac0c9886708a6 0x213401f84471206)))) (q (q (q (w 0x102407484310196 0x21d44398839110a 0x338c16088191076 0x305a065c279052e) (w 0x106c11886bd072a 0x1dec4e685511266 0x2da449b838b090e 0x213446688670b4a)) (q (w 0xfcc1fc88850b92 0x157428a83e50812 0xa4c12b870f1a1e 0x32c0e5824d04aa) (w 0x206413c8881003a 0x2b744d18ed08197 0x1ac40c18735109a 0x28345fe84871aea))) (q (q (w 0x165c2d2865112f6 0x158c2e4830d1192 0x1d7c1b187eb0c96 0x64c0388be506d6) (w 0x7140e3801d1076 0x20644338937139a 0x219c2228881110a 0x1c3c10b82791102)) (q (w 0x1024192801d052a 0x63a065c0cb04f2 0x1d413782991b32 0x3a66d68233181e) (w 0xcac1914179820e 0x64e1a48141003a 0x338a06ac05101a9 0x71600e8293052a))))))))) (q (q (q (q (q (q (q (q (w 0x2212125c2d11335 0x36fa126c73509a2 0x7c35e8c6f01ba 0x7c400f4257803a) (w 0x7a168ce8105fe 0xfa2191c1f103e6 0x19941d080230002 0x2cfc4d38b5d0cbe)) (q (w 0x142451a84c709ea 0x27344f7895d0a16 0x10ec323864d0c9e 0x1fac08c82d08047) (w 0x2cec181830d0e6a 0x1af2168c01d0de6 0xe8600e8d1918d6 0x2b2c2088bcd14c9))) (q (q (w 0x20ec43a83a10a2a 0xe8600e830f07e6 0xe8469e83f70d79 0x8c426801d061e) (w 0x1c43ac888505a2 0x21cc41c88030262 0x295a168c4971032 0x14b2187c03f1da6)) (q (w 0x39476986bd03e6 0xc3c426843b0872 0x9bc607803305a6 0x36b41198dc700ea) (w 0x7441d82d11b1e 0x32e443e42d19102 0x1fac01f8e81109a 0x21cc41c83c1061a)))) (q (q (q (w 0x7cc74e43a1803a 0x22f443e82750de6 0x2adc34a839b00ea 0xf9421d8bbf15a2) (w 0x13a4277884d09e2 0x10261d0845314ae 0x1fac1918e7b04ad 0x1bcc59d830d0e6a)) (q (w 0x13c47384257803a 0x2574208cc95177e 0xccc10f8b7c889b 0x177412b829901c2) (w 0x114c2088695117a 0x50459588810742 0x200c098801d1076 0x95e44280710eb2))) (q (q (w 0x200c12b84090039 0x221403887590262 0x193c229844c84af 0x95c18183690782) (w 0x221409888731072 0x25742118c9484af 0x95c18983690c9e 0x4c444286b11102)) (q (w 0x4c6168885b1032 0x392c04c81790ef5 0x1a0407284390fd6 0xb4c18786bd109a) (w 0x1d413783470066 0x36b41198d7f1b8e 0xb4442d81311b1e 0x2202098c01d1076))))) (q (q (q (q (w 0xd5c0e241798876 0x71c14b42578262 0x159447a42d184aa 0x1d7c0848563139a) (w 0x338c757881900ea 0xd2413c801d05a2 0x4c40bc825704aa 0xb4c18742579102)) (q (w 0x145476b88a7181e 0x95c42683f31a62 0x42212bc01d0466 0x2064689884d1d9e) (w 0x2f8c38782591102 0x5040988279038a 0x2fcc3bd8c31114e 0x42600e823304ae))) (q (q (w 0x30546b983fd0925 0x1c3c4268e4b083a 0x24646b68a0f00ea 0x175c4b182ed03a6) (w 0x41c58e85fd0bfe 0x125c08482a90fd6 0x50462483251076 0x1dec19f8299114e)) (q (w 0x5643ac823317e6 0x42600e82571862 0x2af427a83c30925 0x5041928c151696) (w 0x1d641198bf30ef6 0x7412b8c3102b2 0xafc442425982f2 0x1c3c40c8d6d03a6)))) (q (q (q (w 0x10ba15fc279003a 0xb461f983b10152 0x71415482bf0fd5 0xb4442682590e1e) (w 0x229c14c810910b6 0x8cc12b8c31067e 0x2062084c131003a 0x4c413c81c586d6)) (q (w 0x9340898bce84af 0x257428584b70d62 0x95c323864f139a 0x5e408481410326) (w 0x12fc01188808327 0x20e4327895d0a16 0x2214038875910e6 0x32a0bcc1790212))) (q (q (w 0x4c40c982570652 0x64e0bc81091006 0x51c06583290389 0x9e40bc81930ef6) (w 0x1c43ac88030262 0x191c0e241798212 0x158428a842d0bf2 0x51c065821f0652)) (q (w 0x1d64401813104f2 0x1fac1f9810900e2 0x64e0bc884d007e 0x1af410f803b1b2d) (w 0x100c0b0815d0196 0x1dec0558a851ab6 0x5e442683f30326 0x21d409881091006)))))) (q (q (q (q (q (w 0x142a00ec01d1076 0x261434484a11402 0x14f2065c5fd0bf2 0x35b2084c219041e) (w 0x9546e6413183ea 0x64e33c892082f3 0x1a200ec01d10cd 0x5e419f41c5974a)) (q (w 0x5e60f9826f1b7e 0x14f420e85411465 0xf9437d8035087e 0x9545b382930c1e) (w 0x1d440982171b16 0x202c13782791232 0x7cc1598809141e 0x3b42126c233102e))) (q (q (w 0x1bec21f8e4113a2 0x3c46ff808f17d2 0x1d9c1268c6f1aca 0xacc5078cf31016) (w 0x7cc48c88131012 0x1e32126c233102e 0x5e406d8db11446 0x8cc126899b181e)) (q (w 0x95e02f8ebc849b 0x7cc1378b67052d 0x18c0478dbf1a0a 0x1504118425993b2) (w 0x9643c64231999a 0x295c05e80ae84b3 0x964006811b01be 0x7cc4ec826f04ae)))) (q (q (q (w 0x155c27742579336 0x7cc7038a5719f6 0x8d43c680db01be 0x95e4cd82571012) (w 0x95c01c8cfd0e49 0x95e12681f31336 0x9bc69b821b044d 0x33ba10dc1f31d02)) (q (w 0x86c10c8e2b1d9a 0x204c68085130556 0x934392825703e6 0xb6c516421b8f7a) (w 0xd1c2eb8e26844f 0x2f3a126c2650c46 0x95e09280f30cea 0x96603d8b351c81))) (q (q (w 0x7215fccfd0039 0x1ec3ee42db98ce 0x1ec42743a18dee 0x19d420f43c18e22) (w 0x219477d88428787 0x1f1c43187e10e0a 0x13c44814403919a 0x21942a182e08813)) (q (w 0xb864348cb310c6 0x104639980fb0fd1 0x2374285829f0d11 0x41c03c88888847) (w 0x1e63f08cb30e0a 0x754372820704c9 0x17fc31285fd0bae 0x1c3403e8ef683ab))))) (q (q (q (q (w 0x662103c4190fd2 0x165400e442d8772 0x156c1f280c0889b 0x81c42540c18ab2) (w 0x115e21f8efa840f 0xe1a23cc0a91451 0x145469843879dae 0x106403380bb040a)) (q (w 0x365c01d8478890f 0x11e61c384870db6 0x5040c581630ef9 0x2ac0c7877c890f) (w 0x121c1a3449380ea 0xdac16986470bf2 0x9cc52482791af2 0x366a169c81b0692))) (q (q (w 0x5944a985d704f2 0x124c36d877d0bfa 0x1d405180ab0152 0x206c1a487ed05a6) (w 0x28a2169c343007e 0x20fc0b28b7d04d2 0xe1c61c82d30076 0x5945be803f04d2)) (q (w 0x9da134c83f05a6 0x5941348d97063e 0xc3c1a3426985a6 0x1b6c0b28a47038e) (w 0xb4e52586090152 0x2b1442e810704d1 0x271412a877d1bce 0x317c0728d790fda)))) (q (q (q (w 0x31241a38c210566 0x20fc003800d02ca 0x2a40e0426985a6 0x35e412a8a490476) (w 0xb4c41f8c210686 0x8ee134847904d2 0x2ca46378ceb1af1 0x258c1184269907e)) (q (w 0x3c40c785ff13de 0xaa4441843f04d2 0x1c4413c8075000a 0x8c604f877d011e) (w 0x9a60838a6910b9 0x1c4440d88831c86 0x213c13b808f00c6 0x1df41a183490476))) (q (q (w 0x1fb443c8c211aee 0x264472042d39522 0xd1c14c884f04d2 0x21e46108d770efa) (w 0x9cc03181d30fda 0x7fc10781e10e22 0x8ec1698a91000a 0x83e13c826e83c3)) (q (w 0x2172134c0331b59 0x254c08382d39be6 0x9b410780750062 0x2a443f6887904d2) (w 0xb4a134c3430692 0xf040c7894501e2 0x35e43238d390bf2 0x9a413c825506d6))))))) (q (q (q (q (q (q (w 0x1df41a4823b10f2 0x2a4461083430fda 0x29452442699036 0x9b40f38d7884db) (w 0xd0c0f0893b04d2 0x78641f83471842 0x1c4421f8a250ebd 0x83c4418899012a)) (q (w 0xd2459c81f11036 0x78428a823b109e 0x1b6a0f3c343000e 0x3a2107c1e71892) (w 0x2bc42e8107052a 0x287456c8eaf0efa 0x156c16c85c71af2 0x3940f085150476))) (q (q (w 0x1b6c15987ed055a 0x145402d820f03ce 0x35e2074c34703c2 0x786610834306b6) (w 0x30847578d111af1 0x8cc0f041e78466 0xf446378b3883c3 0x21a2107c0af1d56)) (q (w 0x83c0d48ed30872 0xd0c6108347107e 0x340468281e700ea 0x220c21f81e90432) (w 0x3a462382950e22 0x8cc11d884f03c2 0x83c1188c6c841f 0x311c0f482191a02)))) (q (q (q (w 0x3a41a381e703c2 0x786119823b109e 0x206c5b481850189 0x78442781411106) (w 0x8cc11d87110efa 0x38436d80a5012a 0x206a062c1e100be 0x3aac5be8279191e)) (q (w 0x8ec41f80750efa 0xcfc1a481e10282 0xb2a062c233018a 0x59436d4185814a) (w 0x61402f80c5012a 0x291c00e40c583c2 0x7862fd801c830b 0x18c20f3c8c10a65))) (q (q (w 0x6be0d681af0356 0x1ffa107ced9102d 0x1e62118c801164e 0x3a444254017802e) (w 0x9a64e3801c8477 0x9b63b5808b103d 0x72165c3ad0ef9 0xaac00e42d388ca)) (q (w 0xc7e2d0801c8557 0x721c3c5910039 0x144c00e43ad8b26 0x119649d801c8783) (w 0xaf223cc58d0039 0x240400e42bd8aee 0x117e22f801c890f 0x11b2230c4610039))))) (q (q (q (q (w 0x11ac00e446d8aee 0x11a6234801c88d7 0x7215ac2b50039 0x29a400e42b98572) (w 0x12562bb8a208927 0x72252c5770a29 0x1a4c00e44bb9536 0x1386547801c898b)) (q (w 0x72280cbaf0039 0x1e9400e450591a2 0x14565d5801c8a27 0x2ef2295c8870039) (w 0x15dc336452d8aee 0x14fe3bf801c8a77 0x722a2c7c90039 0x1f0c00e45499852))) (q (q (w 0x15965c6801c8aa3 0x2dea2bfcc690039 0x32dc00e458d8aee 0x164e2bb8c6c8b23) (w 0x722cacc450039 0x15dc69445a1975a 0x16ce576801c8b4b 0x722e0cd910039)) (q (w 0x368400e45d991b2 0x17ae549801c8bbb 0x722f6c9230039 0x318c00e45f79762) (w 0x18266e8801c8bf7 0x72307c6330039 0x37cc00e42b18562 0x12b6256801c8c27)))) (q (q (q (w 0x7219bc3370039 0x354400e46179746 0x18c64ad801c8c5b 0x2f8a2bcc5790039) (w 0x15dc51f46338aee 0x18ee722801c8c73 0x72324caad0039 0x136c00e46559796)) (q (w 0x195e2bb8ea889b7 0x22ea17ec57705f9 0x15dc4c7465f8aee 0x19966b0801c8cc7) (w 0x1ac2336c5771281 0x15dc2cf46778aee 0x19f63e9801c8b3f 0x72349c9090039))) (q (q (w 0x15dc59c46a1913a 0x1ac64e7801c8d5f 0x72359c8e30039 0x2c2400e46bd970e) (w 0x1b162bb871a8d7f 0x72363ca910039 0x15dc2b546c99c66 0x1b4e680801c8ad7)) (q (w 0xfaa36ac5771145 0x81400e43eb8aee 0x93e127801c840b 0x2e7236ec9350039) (w 0x26b400e46e18aee 0xb662bb82d88dcf 0x72242c5770909 0x231400e46ef9de6)))))) (q (q (q (q (q (w 0x1c62bb80708e07 0x72383cea30039 0x3a9400e470b978e 0x1c4e6dd801c8e1f) (w 0x3b0238cc57714cd 0x79400e471b8aee 0x136626c801c83cb 0x722f4c5e90039)) (q (w 0x2cc00e40b7816e 0x4de09b801c8167 0x721fdc57707f5 0x1b7c00e44998932) (w 0x1c9654a801c8dbf 0x3b4a269c4d30039 0x4cc00e47358aee 0x42e085801c8267))) (q (q (w 0x7239dcd670039 0xf3400e41398272 0xc3e2bb830e879b 0x3ae200ecb110039) (w 0x90448d4577911a 0x1d2649588008e7f 0xe1a3a6c1631a41 0x12622dccb250b72)) (q (w 0x1d46119896b0dc2 0x3ba3a9c5bf15b1 0x4ec247818105be 0x168423484af01ce) (w 0x1e12073c11d0572 0x1a0402740ef9a46 0x3be0b1874d01de 0x1d440b187531861)))) (q (q (q (w 0x58c3a680ef05c6 0xb4c4f3817681df 0x164c4df80110e9a 0x3be0b180ef008e) (w 0x3e14a8293001d 0x4ee0ae84671935 0x1404f82351871 0x1dc44798572813f)) (q (w 0x26440c841818ef2 0x15cc56085708323 0xb7e22188508527 0x257c247cce900d5) (w 0x1f743ed87d717b6 0x267426a859d0fd2 0x13c42838695117a 0x1f6c3f287e1096e))) (q (q (w 0x1f9476a88d28ae3 0x8c3ee45a18fb6 0x33a43f487e1179a 0x1f943ec87e31daa) (w 0x1d043f684970fb6 0x16863eb85a1073a 0x87c340c5670d95 0xd4c6408e9b11a6)) (q (w 0x18fc142892506a2 0x22f44c987e90fae 0x1e0c3f185070d2a 0x1d0425b87db0fca) (w 0x1b2e29485a100d6 0x1d362a38443048d 0x8c4ae83d30fb9 0x1d3432d8df70c9e))))) (q (q (q (q (w 0x1fa43eb83b5050a 0x1e0c3f18bd10f0a 0x1fb424b84b70fb2 0x1b2c27a84f315b2) (w 0x168403585710e82 0x18f43f443d38fc2 0x1f6c3f288d30e3a 0x15c63eb87ed096e)) (q (w 0x91c21d8bf90fb9 0xe3c3f482850a86 0x1f843eb85710712 0x1fb41e987e7094a) (w 0x1f6c3f285a100d6 0x2f321e9cedf096e 0x1fa45df87dd07d6 0xf4c25b87db0fca))) (q (q (w 0x151c29b43eb89e2 0xdac2ba857306a6 0x177c1cb8e0a8a8f 0x9cc18980750baa) (w 0xa2c0358ce90466 0x151c13c8285051e 0x2f343f487dd0876 0x1e0c3f187ed1436)) (q (w 0x12dc3ed87e50fb2 0xe5e3eb84f30052 0x311c03a8ccb0fcd 0xa14035823304e6) (w 0xe5c3ea457184f2 0x1a3c45e85b113de 0x1d041e983eb0d2a 0x25c40b7828c872f)))) (q (q (q (w 0x36941d08291182a 0x3b545e687e90fba 0x1f8c37b81dd00d6 0x1f6c3f287d90f06) (w 0x5be25b85070d2a 0x1f9c0b38131036d 0x150c19f8c311892 0x1f6c4b885750692)) (q (w 0x12dc283868f13de 0xd5c58241dd8466 0x77413c85711b1e 0x364035823305b2) (w 0x1f8c3f487ed0876 0x27343ed87d90f06 0x3b7c0b785070d12 0x1f5c25b83d30052))) (q (q (w 0x14ea0b7c741072e 0x7761c783ef09f6 0x7745e6816f0fb9 0x5be3f287db07a6) (w 0x5bc027c04f0ec5 0x3841d6416f8fc2 0xa362a0865083bb 0x9662fc89cd04b1)) (q (w 0x31f21c7c1170f41 0x33d4330439787aa 0x70e0e181c703f2 0xd6c1dd853d0f55) (w 0x87c4e68bf30d6e 0x12141f28965083a 0x1d4270816300d2 0x2e4401980350062)))))))) (q (q (q (q (q (q (w 0x1bec21f8cf30f7a 0x69a034c9b70126 0xf9465384851262 0x1b8410f8a9712ca) (w 0x1d409c81631026 0x33cc3de8b91006a 0x26dc04986fb087e 0x167c363406980d2)) (q (w 0x18c209ccba5038a 0x2e9403080630dc2 0x1e3403180610272 0x11e40ca41f980d2) (w 0x3c41a386e118ca 0x115c0ed880d049a 0x4e43eb81f9102a 0x18437d8b91087e))) (q (q (w 0x1e345d2808d00c6 0x26dc3de841900d2 0x1762034c07519e6 0x2c9c46f850d0b2e) (w 0x14ac35883950fce 0x2f6c76e408d8fca 0x1fa404680b711a6 0x1f6c3f284f909f6)) (q (w 0x1a3446486891136 0x2363f684f10a0e 0xb6c33e80dd0c25 0x35ac3f441398afe) (w 0x1fb43b187d717b6 0x14ac3f084b701e2 0x165408b8a1d0282 0x1f9409c84e902ce)))) (q (q (q (w 0x29c20fcc2d3096a 0x141c27d86951566 0x1d8c2e084b70fc2 0xb4c0b381630b2a) (w 0x93627887e50272 0x1f842e084b70119 0x1e1430484e28743 0x176424985c50742)) (q (w 0x1f9409c82db0572 0xae40a0824c8573 0x1f845fb8ad0849b 0xec425b82b98fba) (w 0x59c1ca85950b82 0x1a4c27481f907ca 0xb4c3f28139049a 0x29ec1ca82b883f3))) (q (q (w 0x1a4c1f282d3096a 0x1fa2126c5c1096e 0x1a4c1f987dd177e 0x1a243f085c1096e) (w 0x48c3b1818b0bf2 0x13a40a0824d01e2 0x123459e424d85a6 0x12d439283ad07aa)) (q (w 0x9343c280db01c2 0x1f6c34984e900ce 0x1f82033c2d30fca 0x23603384b7011a) (w 0x1d8a126c4fd0e81 0x312c0b084310cce 0x295c1fb81410f0a 0x19c27882d30fc2))))) (q (q (q (q (w 0x23439280f10b82 0x17e43448cfe8573 0x1f543b18741157e 0x1e1454181610e16) (w 0x170403384f101b6 0xae43ee872501e2 0x13221d0c2d3011a 0x10cc04380810ba6)) (q (w 0x1a2420d84210a0e 0xec62ff85f912c6 0x12643ea8abf0499 0x1f8c1d88af30f72) (w 0x19c27887d90f06 0x14ac3ee80f1072a 0x1c7406383e50572 0x6e408e8763021a))) (q (q (w 0xe8424983f903f2 0x2342e087250fb6 0x267c1ed40678fc2 0xff422d8b0d0d12) (w 0x19a433c83e90702 0x223c20f8bb500aa 0x19c01487d90f06 0x267c5df40558876)) (q (w 0x19c02a89cd0d12 0x19c01480ff0fd2 0x290c2e440558fc2 0x19241c384df08d6) (w 0x2d042b185970a2a 0x1fb43f0843b1632 0x15041e0849b0fd2 0xa41cd87e70a0a)))) (q (q (q (w 0x15602a839500ce 0x92410682c706a9 0x2c3c492863f0b52 0x27bc34a88bd0876) (w 0x1ee43eb8bbf0d1e 0x2f343ee8cb50fd2 0x1f8c25b8edf0b62 0x5ac3f287db0f06)) (q (w 0x300a046c7e102de 0x1f9476f815907de 0x236046838902de 0x5ae1c685231661) (w 0x33ea0b7c15f0b25 0x7d413b41f98372 0xc0c1b6420d814a 0x56c6b7424d98de))) (q (q (w 0x8cc0d48a811b9a 0x6a60f989df0c3e 0x24641068a5503f1 0x2ac67d42b98466) (w 0x37341ec43558a1e 0x2c940848db5076e 0x53c0558c5f01ae 0x24646078c3104de)) (q (w 0x1c0ad83550466 0x6a40b789df0572 0x16f44b440d780d6 0x25ac0d98c49164a) (w 0x35c0f481f50466 0x35e03581a902de 0x1e220a7c41d1085 0x88a0b7c15d02c2)))))) (q (q (q (w 0xe6c62141a98482 0x21e46f48e2103b6 0x1e742d987e51bde 0x149c1c685d90bd6) (w 0x73c0e48cef0a46 0x14844b4806b039a 0xae611c88470a4a 0x148c0e4852116e1)) (q (w 0x1cbc0cf87748703 0x35542988af50116 0xe046f784570736 0x25a4035828505c6) (w 0x10ec67785250a42 0x21c44308239108e 0x7240e781cd0f3a 0x46c09085188713))) (q (q (w 0xec603a84388743 0xe840fe819908da 0x25a41c886c502c6 0x8e442385250a42) (w 0x340c33a8b9883fb 0x20ac3d1851719da 0x7340e781c919de 0x21846f7839b03fa)) (q (w 0x1494290896900d6 0x7343ce8239108e 0x1f940b581c9039e 0x25a403582850712) (w 0x72467785250a42 0x211c21d81cd039e 0x21c415c88610472 0x2d7)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,8412526042863006523531),(9,1026919682631073939),(11,62265066808017147323080719),(13,460550267830307604527801688089),(14,8523359645634908962930),(15,126456119214177),(16,6715299453202065784863),(17,6510953098417537457938057503719453),(18,1022662088029662530512739385375),(20,1753174),(22,1277980),(23,7896138809285666750528),(31,1695927),(32,515036254908655006599934476423),(34,1884256),(35,7932924206644854997131),(38,113812742463627),(39,12214255646),(41,91284893901607603404111910),(42,56221765740376878754291735),(45,15168037003),(46,837753100084912186),(51,118209714733110),(52,6899798436182070534208),(53,1425454),(54,455997149047937053395895111328681188007950),(55,69823436044572409724264582),(56,12483534963),(60,4665404871608287048862721133371423),(70,119309226369078),(79,1035927981598695563),(89,9597501504),(90,4464548965583463874585),(91,8523422702079556730994),(92,102816283877533),(93,8486434621845811880075),(96,71334961645915842145542158),(98,102816082419832),(100,968358042658750528),(101,86748065148960638346387478),(105,282270278373146871828672757766),(106,34457485285851971472023567),(107,69823362131476081516896302),(108,18777373921610477701906416211834716191),(115,7932942212246935855218),(116,8486344543255389225080),(117,1067474620272427155),(118,945830146903646297),(119,118210050777247),(121,130872972157190267312922638),(122,118211593429015),(128,11437373171306787553299),(132,127006882013353),(133,15167807602),(149,14832042012),(150,963870386017198219),(152,1040434330005020807),(153,4624916814658385768171141057273970),(155,38386042735230309766337391595998986354),(156,8412733229337324994674),(157,8523422700977024843923),(158,968389381022015641),(166,188030850195478),(167,12323352835543146250254),(170,2398324453952106733582),(181,15369683131),(182,12550815901),(183,837756952268292154),(184,1062186709440144928164131512334),(187,4624869766891562727773359695814790),(188,69823841746828046554751146),(189,47688082829932397457944366957449158682),(190,87420772114478),(191,13893181582),(192,13577515286163439878174),(193,945838393240854617),(194,842266599142613106),(200,16624574865262352122691598),(201,123323051687096784127180818),(202,68311761801783068609339406),(212,1342132616232787978),(215,247723820377620494),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(222,14905419600110310195234),(223,873791246241448070),(224,873793445264703622),(225,480375748046034092325476647046),(226,7932942225441410826304),(232,8412526041763293757582),(234,86743637538542289527496718),(235,824256050131812496),(238,1098993768202395762),(239,10846928735012546469894),(240,8486470661086043594866),(241,10847144912192706764806),(242,842273747377660018),(243,1292589724481404966),(252,69823362217041175029825670),(253,1035927981531660455),(255,1035927981128999046),(258,102816619053134),(259,4665464295147507733390974425366575),(260,29233222134314316329596799643072931737703702249482),(261,277330306866150144393750085666),(262,1040427732599824519),(263,13208904651217364893760),(265,968374535870177414),(266,14094147738),(269,127005874454574),(270,1908873),(273,1342104577746755594),(274,34155733468823776118898735),(275,34155991682703462462791694),(277,102816619552880),(279,127008761372879),(280,108207347195519275251580986),(284,1876175),(285,927820695592099855),(290,7933032281490435760271),(291,4169432588351825379376),(293,8523229028602338467990),(294,96722588789187336932433968),(295,842273745968218226),(296,64683139704580399499280409),(297,32946918298133546993516578),(299,294039691734152220993784279180682342031374),(300,124829560836968210466332689),(302,7453178213453494149142),(304,11142342363015744405542),(308,129757875617906),(309,26599578134321574636347423),(310,927848736225615887),(324,960738189015586725194300145681),(326,8596691689091371565104),(329,61146921975065661993044060364001869858),(335,1022573837773095336522956595222),(336,129756265046155),(338,11289920813158069854226),(339,103669853657478479611355161),(341,100617462112370),(343,10201276503),(344,128107534303346),(346,102816619585650),(347,932338591153078406),(348,125906631671921),(349,837769598330101906),(350,819754100241612915),(351,127006881923186),(353,282270278373169389826809610246),(354,1932106369059192911),(356,5682223228382966636566),(357,711652310518538270),(358,8117513250619136376978),(360,118211392954503),(361,14430134386),(363,941366135265296526),(364,842273197487636595),(365,124259243802738),(367,18777373921608059924054163248659177506),(368,8486322012607902048303),(376,968374535333167216),(377,58639802157850232190361751),(379,2398346971951317467174),(382,576949881779781130929118003315),(387,123617129618052973334986786),(391,932344090925940851),(396,68311208714765065155330182),(397,1441218405574451217),(399,16443154546),(400,4317051569790614134802),(401,100617059360865),(410,9003074078441150505131),(411,102816619323506),(414,102266795671609),(426,69823804974932690222702726),(428,12618117935304398225478),(431,56523849616816649693028366),(432,103366643671179),(448,127008962429102),(449,14499591248083033849922),(451,134155586650226),(455,7932789085461021802592),(459,127008157278374),(460,14765645971),(462,100065759207481),(463,15053002578592818323462),(467,1585393527033741392),(470,134154512908402),(471,103367622153040725921095702),(472,7748326143922218336335),(476,8486470663288824971407),(478,2398346976348290105366),(480,15504007282),(481,1945599024791339022),(482,13557522589),(483,34155733486820580630077454),(484,65289927304984464110731294),(485,157793945133148),(486,118207097659506),(488,102816082485383),(491,34155733486838173420216342),(492,7416487435122425118868),(494,102816283836462),(495,1026944973747470510),(496,11437526291493953937430),(502,13893214378),(504,120960037904523),(509,6863013050369096867955),(511,11437274089914821189654),(513,69520835506150345238380631),(514,1441187618846277661),(515,12618117929805699014681),(516,14094557277),(517,18943588268311194510422012578941386775),(518,927841585306673206),(519,1026919683100868776),(520,819738702582046743),(522,113811198828608),(523,15906521293),(529,2454456317570585903229726376779798),(530,64987511112390551941013518),(532,1950120765420929071),(534,69521167673662054769836182),(538,123314603015258981840576578),(540,7748326118632310038542),(547,8412670175645416308881),(550,124258908258418),(551,13577348635934797389872),(552,1044962121573064870),(554,2332724718724998253256490438705158),(556,7342448203917374709791),(559,118211795902578),(560,14295916658),(562,7158178972145177116786),(564,118211661160562),(565,14161174642),(566,963886882650996851),(572,124808731189362),(573,34155069282441685553725471),(575,12148154512),(576,837756952133451792),(577,127008760848519),(578,963881381267652723),(579,16443367538),(580,7748069404107633582094),(581,15975272216737939382303),(583,11806790008310522642478),(584,12322780866295170981919),(585,118211057238130),(586,1103499570611110003),(588,58639802121807688792850546),(594,15436898419),(598,124257364779122),(605,124259109388402),(610,7158178972147391709298),(613,14362542169),(615,96722588838731328396992572),(617,968391028141899890),(619,127008761045127),(620,1040434329669427314),(621,118211795632242),(624,842273746773524594),(630,6752183951195412414550),(640,124259244089458),(641,4169432588351825117201),(648,23757471843),(649,124259109585010),(655,1040455771018674311),(661,118761685827698),(662,8523233532200489115763),(666,100949106358957323512569887),(667,4021809089018348453932),(671,972895729294139506),(674,111063224967282),(675,500948815681904179454358911030488581144605),(676,124259378307186),(677,931039717331005828323848421448),(678,13282196222757367775272),(679,15638249640),(680,972895730905194610),(690,120956816351346),(693,8707854111269780349043),(699,11142617126028152455182),(700,120958829617266),(708,1035941171509780551),(709,1062970472500002995),(710,6863013045421294633075),(711,127008761127078),(712,8412634141899722276978),(718,14564319433),(719,963881383482187891),(721,747675611052908593),(722,56826413437437135541125235),(723,111225640025567413313937456),(724,34155991763778153507987503),(729,8560329699376724770930),(730,130568453148416927244681254),(731,851282596235411485),(732,851283145856974962),(736,118761685311602),(741,14351864145614343323654),(742,8486466158039661658246),(743,14315123789751604543522),(744,14942159955973048975366),(745,15089733908562725388294),(747,3449143),(748,134155586953330),(749,3514655),(750,842274297670066290),(751,4169401058206027399182),(752,100616455241785),(753,34230582464975670898278034453320425494),(754,93469629595694),(755,86864707313694),(756,127003996086386),(758,846779546565165170),(759,3449113),(760,3547417),(761,163425615864559321056148537350),(762,12550758446),(763,124256962101362),(764,3383583),(765,8338874179505261527154),(768,12214599737),(769,3547423),(770,14499591230488700059682),(771,14647165183078376472610),(772,118208976740466),(773,26576044090),(774,26844479546),(775,968376735967010930),(776,3186983),(777,1026938922876452978),(779,127005875413106),(780,3186987),(783,1040455771757142191),(784,91583030719768198914498574),(786,3481903),(788,34155991687194967395319822),(790,124257096343666),(791,1589801458478759958),(792,127007150391410),(793,6936818044912748806259),(795,3547447),(796,1103500118286581875),(797,8523364149785164693618),(799,1441214007528095791),(800,4464634536726975143992),(801,13872496542763753201720),(802,80273610948675),(804,134155922456690),(808,4169432579004432842800),(809,13097638680886774136866),(810,124257096065138),(811,7785363769252576936051),(812,14647165200672710262850),(813,14942313105852063088706),(814,15052993570294320398402),(815,7637789811713487462515),(817,7932924206644854841459),(818,968370688653090930),(819,3579082725447916797974),(821,27381350458),(822,8523413677836462268531),(824,2951834876848101343246),(825,3514703),(827,117660227362905),(829,3383639),(832,1679530),(835,102814740168816),(837,1035945575864393792),(840,4169450606599229636687),(841,120960709116018),(843,3252579),(844,3285347),(845,711649014735487006),(846,157240296464410),(848,102816619536498),(849,55009334895268109557686286),(850,257522661221303457866307723295),(854,297137347494716231541116469282),(855,851280397144834163),(856,69823878770938177635582066),(857,1042382087290659613793833115686),(858,1035908187906162790),(860,529884280459909142792360173615),(861,102815746965565),(862,107214867447922),(863,120956950569074),(865,3383667),(867,842273747041992818),(868,16376160370),(870,80273610948720),(872,1896081971361808440),(873,127558852329586),(874,6899902026121064046707),(877,80273610948728),(878,6936818045460558168178),(879,102816619257970),(880,6899902032168378056819),(881,2398346975798534291481),(882,11437373169657520111647),(883,15369388146),(884,968374537145409671),(885,8412683687543608795336),(886,8338919224295212269702),(887,990910679707304050),(889,1441187618846343197),(890,114363102126219),(895,8486470661088258408595),(897,1103511665843454066),(899,608052477799702617),(900,1035894442332856384),(901,118208037216370),(903,1017931725836279922),(905,69520134538887693346193522),(906,711652308370792478),(908,15369453683),(909,13087752307),(914,118761685434482),(916,15680241426590918516753),(922,950359589014364275),(925,824250001945419890),(926,1445717610041311280),(927,91277921235013572783104045),(932,102265051283517),(960,12618036865563303231567),(962,819735405792378934),(964,837749804301860922),(966,80273610948672),(968,102815478431790),(970,3367548648892260790728930442054176270729756678),(972,927821796849270862),(973,1396207697397170198),(974,963869287847886934),(976,80273610948704),(979,2914918868503522131982),(983,113254932553775),(985,68915671629080378624622727),(987,1012721393541574235948121825294),(989,4464634536726975152184),(994,96218407903247),(999,15638143153),(1007,117570471175457090184601610),(1019,117660227149882),(1022,2914918868504595914774),(1041,1693488165703065656),(1046,8523269560998045040778),(1047,1022417731398590602),(1065,18438295717155610424459286),(1066,113262180851790),(1078,604181234260745436961408819247),(1092,430850891554281778150948126734),(1095,12322934001327489499206),(1096,1026942225639678146),(1097,113813011112078),(1101,3383655),(1103,13556752467),(1104,2629919),(1106,3247018808625449869326),(1109,126451421356128),(1110,126454038577241),(1111,69518842983037269615321177),(1113,10201464921),(1114,123616834470152191827386402),(1118,3547457),(1119,238048629948464),(1120,2941215),(1121,2398328957551734112270),(1123,1288059732078305294),(1124,3449209),(1125,8486213898727913283599),(1126,13825605713),(1129,8412692696941886718105),(1130,3383599),(1131,3247018815222519611406),(1133,127008761258150),(1134,4464634536726706651192),(1136,2892063),(1138,69519064483563995998314526),(1139,14094540954),(1140,299615645646426784365235789894),(1142,36573843430029008950460454),(1143,36574286196931022469922886),(1144,6973639411135840378894),(1146,129755929600175),(1147,33853022344527157685223464),(1148,3481959),(1149,3579064711049407315990),(1150,4169256925423617785894),(1153,14765670607),(1154,1933507),(1155,1040456873416392902),(1158,8412683685340961161351),(1160,833266547921461360),(1164,102816082608270),(1165,11142297321521979711530),(1166,1396207697464320050),(1167,3023151),(1170,1441214007528063023),(1171,1734183115005848895502),(1172,194068164837424),(1173,85769423659067),(1176,8412683683694915035271),(1179,124523824041332732282282032),(1180,1044962120431952007),(1182,968374535870169230),(1183,11437526296992653131814),(1186,1288077325875011598),(1187,1771099123350428139534),(1188,2629947),(1190,4169256925423617753102),(1191,1771099121151404851214),(1192,995409330659524750),(1193,2398346971950243561486),(1194,102815746203675),(1195,963850593868234838),(1196,123615100291544634567647238),(1198,3514721),(1201,3481935),(1202,24181431311148993462222862),(1204,129757540212911),(1205,13087760559),(1206,1040449725382910154),(1207,8412683688093565903002),(1209,107214867251356),(1210,1802435),(1211,3383607),(1212,36574286156372784414244886),(1213,4464634531777360658488),(1214,968376736504078478),(1215,11843201539279130247199),(1216,2810167),(1217,23878351220449002249248790),(1218,3449175),(1219,1292580927314640918),(1220,3247018808625449877526),(1221,3088727),(1222,10588822942266880737311),(1225,3547439),(1227,26599578134329822517215302),(1228,36574175471427284128686105),(1230,125359158264002),(1231,117659958714422),(1232,3579064714901121007638),(1235,14315123807345938333762),(1237,1040455772226838663),(1241,102815008735374),(1245,927828391099752463),(1246,788217356300238987),(1248,14430003350),(1252,2398346971951317434382),(1253,716157562165182584),(1254,3383631),(1257,2941271),(1258,97318390079534),(1260,1040432130981970062),(1261,8486340029205837258813),(1263,15503745190),(1264,13208413754460270542886),(1265,2398328957551734079502),(1266,116560246309013),(1267,15369650290),(1268,122406174417886809864421391),(1269,8486340030308973068315),(1270,842274297670213779),(1271,3481969),(1272,8486470650642897944723),(1273,64473683330876377718920003313610309666),(1275,14295900304),(1277,1441187618644942865),(1278,7158160946752088260742),(1279,968387732895285383),(1282,8782530966338704686193726175043598),(1284,963870386419859479),(1285,13872496542212319518776),(1286,13872496542762679066649),(1287,62569069307998211073687698),(1288,2398346971951317467150),(1289,846820507706706249576388157522),(1291,83567246254135),(1292,1720459),(1295,13208332681418425950255),(1297,15167873163),(1299,69520835371000020790157359),(1300,13893157006),(1302,12322933991431280402446),(1303,111225640025575111036100625),(1304,13872496541113814548536),(1306,1585333595798102089),(1307,819742001720664094),(1309,1026936177319018690),(1310,118211057508499),(1312,2398346976349900914710),(1314,120960373448851),(1318,15168135341),(1320,102816283967647),(1321,1597594),(1323,14094557338),(1324,1693481561116835896),(1325,95667175825457),(1326,79169199677487),(1328,10201014327),(1329,1860102650487038022),(1330,972895730905194646),(1333,3449191),(1334,1040449725315760270),(1335,118211594215559),(1336,8412710711340798935190),(1337,8412710711340798976150),(1338,936862535503962271),(1340,747680009636225049),(1342,1026940026146586778),(1343,12416557208),(1346,932356186829086879),(1348,8486326530506415587462),(1349,1771099123350428106766),(1350,2914801762269296582678),(1355,1679514),(1358,13960339654),(1359,1585320401323089945),(1360,118211594494102),(1361,118211660873787),(1362,3247018815222519644182),(1363,1288077324264357913),(1364,56523849616824347482513439),(1365,127007620407462),(1367,2066283061724846407694),(1368,103366643826847),(1370,1022428728394137754),(1371,34155733486843123370377230),(1372,3579064714900986707990),(1373,3579064711049407315982),(1377,3579060201952221806617),(1380,114363102093451),(1381,1851597),(1382,15168299213),(1384,3579064711052628934726),(1386,13577312604388730871887),(1387,3247018808627060531226),(1388,120960708993171),(1389,13892198415),(1390,14765670539),(1391,4169432579004432842769),(1392,100616656593031),(1393,7600743172038122463310),(1394,71637267482341324170477710),(1396,15237537589268316872726),(1397,8523413682232025497734),(1400,927828392173494287),(1401,1288072927291629590),(1404,4169401058206027432006),(1405,100949475365906288218857546),(1407,113813011087441),(1408,114363102478471),(1409,968389382498762887),(1411,34156139369260888311283782),(1413,127004197142558),(1414,1585329197751697487),(1415,111225344855148633803726895),(1417,1585329197751697425),(1418,968361341394993287),(1420,4169450606599229603919),(1422,1288077325875011610),(1423,125359493865611),(1424,1040450275608019079),(1425,36574175471422335386845231),(1427,13208413754460270772294),(1428,100617193595030),(1431,157794482004060),(1433,1040455772629491847),(1434,100953275899579284265820174),(1435,14765670605),(1437,1441218405574606873),(1439,61146942257473754413815136910865662018),(1440,4464634540575601393744),(1441,175934276116540),(1442,1040450275608092807),(1444,3579082724901046706193),(1449,71946777681974904421364665488796540957),(1450,36574175471427284195876889),(1451,1585333595798167632),(1452,4464580488581832212536),(1453,1040450275608510671),(1454,6774572421017909044438524787998786),(1455,1017924578943811722),(1457,1288072926217846801),(1459,13557440685),(1461,1441254696840339512),(1462,1040445326933483655),(1463,1040449725516931207),(1464,8560329705972183711912),(1467,13960339591),(1468,56523849801464234482458638),(1471,1012721392766761445256419581966),(1472,120959836577951),(1473,127243907144476693860114454),(1474,130870020295329207393058863),(1477,13892698183),(1479,7626953570371634206016490371997718),(1480,9664077871),(1483,14764630091),(1488,4169432579004432842799),(1491,2744641),(1492,14765252747),(1497,1504253408134668358),(1500,68311946670107403721367690),(1501,30226576963107594317611036),(1503,1585329197751664719),(1504,102816283877515),(1505,972895730502393991),(1506,36573585126071831024336951),(1508,127007485706375),(1510,1026940025945292994),(1512,14765482123),(1514,111063225155723),(1516,1532043),(1517,12215058489),(1518,1040450275608289415),(1519,118761685377159),(1523,842273746773524627),(1525,11142189240628413808657),(1526,1288059732078313497),(1527,1026935627428520075),(1528,34154552733074675485499430),(1529,103366643761311),(1530,7932973748439779303562),(1532,8412733227689466986690),(1534,16443416783),(1535,571996609764109550677863374870),(1536,1589832798117167152),(1538,1441218405574606903),(1540,1022428727588733070),(1541,3579082724901046837265),(1543,102816284008602),(1544,13960339598),(1545,819740898450939932),(1548,118210990121095),(1549,122105197422654854925770786),(1550,115462278439071),(1552,102816485294234),(1554,86444025931174699101011982),(1555,12550750365),(1557,31133418919791602235465802),(1558,1040428282691068039),(1559,240186967199489090452912824335),(1560,103366643802266),(1562,87421443268750),(1564,8486322025257252274310),(1565,896312544523829383),(1566,14765605011),(1567,1040455770481967273),(1568,3579064711052628934670),(1571,1040428282691272873),(1574,2066283055127776673814),(1576,1026936177184751770),(1577,927828391167139870),(1578,12618009843414642122777),(1579,1000285777286429109445917474850),(1580,1950152650117210126),(1581,118208171499662),(1582,2398346975799809351702),(1583,873796744135131270),(1584,8412647653798116016270),(1586,8486470663288824971398),(1591,1040432681274695830),(1592,7158124910807975280774),(1593,113812541137055),(1594,119309428031632),(1595,8523413684433464967302),(1599,7261672152790878712977948169396254),(1600,1441251946517766192),(1601,69823804979453883109982342),(1602,15168299178),(1604,2089335797133173826439968242941962),(1605,11031603344631304355874),(1606,932341891634348167),(1608,34155733468823774910734358),(1609,128107534688406),(1610,1585333595798208599),(1611,968385533603700886),(1612,127008760782983),(1613,8523422700980447428758),(1614,1040450275608436886),(1615,4169256927622641041422),(1616,7158142938951252525190),(1617,118210788769881),(1618,116009148244110),(1619,13557293213),(1620,1040450275608043655),(1622,13556883499),(1623,1044962121572802695),(1624,1040432681274515591),(1625,1035927976296177703),(1628,34155954870290006558785615),(1629,87421510402063),(1630,1040445877024710791),(1631,96768164479022),(1632,9039449580055466311736),(1633,15168282794),(1634,510087517066008461280727744538),(1635,238046347968526),(1636,927828394320977935),(1637,12322888959833724805134),(1639,4169401058206027431950),(1641,7600896314770914394139),(1642,837756402579406875),(1643,3209985700644520189966),(1644,12322934001327489499150),(1645,100953792367898544210264078),(1646,932341340536184971),(1647,927828388952268815),(1648,909829390988296291),(1650,107214665932886),(1651,13893132430),(1655,98967590600768),(1656,824256600088977543),(1660,111063292403859),(1665,8782530970267750569991162705494047),(1667,1589895470011703334),(1668,932332544376094855),(1669,96218878623886),(1670,3288653839),(1671,15168037037),(1672,842269349196808334),(1677,1035927977369919527),(1679,788217355763310608),(1680,968370137823658119),(1683,7932924197847889485967),(1685,118211795763354),(1686,111229661834623443360555056),(1688,124258371461295),(1690,8375790184001080483991),(1693,909820593016225926),(1694,96768768532615),(1695,14765236363),(1696,15839543435),(1698,66494720499940390758244366),(1700,842273747377578119),(1701,5313130711024602046502),(1705,10335526995),(1707,7600878300365559554063),(1708,837756402579759239),(1709,1026934527514329230),(1714,101167351849095),(1716,127008760987814),(1717,2454451365810428662616239160639510),(1718,842269348726972551),(1719,58639691477383589835980938),(1720,100952906644960378473758734),(1721,436896997912944662),(1723,8412557569709665673355),(1724,98967590600824),(1725,1035945575932084363),(1726,6419975887843888685087),(1728,23878351220449002249248793),(1729,6715326496793754263686),(1730,7600770212331275804806),(1731,7932924208287813410846),(1732,124806650757288),(1733,8412557571359201657000),(1734,1026919682631073959),(1737,123615100178952994481725446),(1738,100616522227758),(1739,932341341542989959),(1743,109413756493959),(1745,68915671629080378624761991),(1746,113259362132049),(1747,7158160953350030549130),(1748,12987219458760962072606),(1751,103366957998188231465033759),(1753,96218878451854),(1754,6457076583911337951382),(1755,711647909250457630),(1756,10551929466763308425241),(1759,1040432681274720431),(1760,62265509232592255197560846),(1761,69823804974949733793865862),(1762,968375087236694151),(1763,7158178970498392998043),(1764,8486430102296889712670),(1766,8375664084311025746090),(1767,102816485359770),(1769,1585386373430124623),(1770,846779546028318867),(1771,1026919682631098536),(1772,927840490828922958),(1773,8486430115490425069607),(1774,846820506821127387566534443087),(1775,6973549339143292837902),(1777,95662813470735),(1780,963869287847886937),(1781,127007485976711),(1782,126456320385126),(1783,1035926881885814886),(1784,1035927977906790439),(1786,34155733428288628411514894),(1788,1441187618846277677),(1790,15839084683),(1792,927820692370874383),(1793,2271889873847502041422045460684834),(1794,91281500151093737711550502),(1796,34156139261164601313984526),(1797,123314123386407213708361757),(1798,1441187618644992029),(1800,26296534905579585715617823),(1801,2914878330060702867487),(1802,927844337978490958),(1803,1044962121572728967),(1804,96768432914478),(1805,113643491624268673533354039),(1806,13208332681419566997542),(1807,927841584031473721),(1808,6715425585332478287929),(1810,98967590600816),(1812,12483190848),(1813,1026919682966642856),(1814,1585380328733417564),(1815,1288061931101593614),(1816,13872987473606244515896),(1818,7600896314764337471503),(1820,113256207884352),(1821,4464404832802530803734),(1822,1040455773166231687),(1823,69521167673662056447795350),(1824,1288072926217814033),(1827,1022435325195247754),(1828,1040449725315760209),(1830,34155733468823776722804767),(1831,68916704772862491541774471),(1832,1040450275608486038),(1833,118211661480048),(1834,968390482211307670),(1836,1855545175863590960),(1837,4169432588351825109009),(1838,1040455771018895529),(1839,8338838155103873089670),(1841,891791900586811473),(1842,927820696128970767),(1843,12483190880),(1844,299615645461887276137289482254),(1845,102265185525790),(1846,102264246001680),(1849,102264782872600),(1852,7158178974346951868550),(1854,1040455771018879144),(1855,1040455771018821678),(1857,1040432681274703918),(1859,13893156879),(1860,12483190896),(1861,14362214489),(1862,12483231859),(1863,4169319980767008645151),(1865,96768768483467),(1866,7932973750639742083210),(1867,837753097937174585),(1868,118761685704851),(1869,411078048925822023393198867443441444667426),(1871,968361341193633856),(1872,102816619552915),(1878,58639839069354975732777094),(1879,102816082632846),(1880,26297162157915291007500302),(1881,100066161795102),(1882,827014072463315075702471385119),(1883,1288125156241432598),(1885,819738700904136727),(1887,7490076195303727554574),(1889,113261912113209),(1890,127558852329543),(1891,12214730809),(1892,86744892178375571109584952),(1893,193528610824289),(1898,13758849199),(1899,1040445325121503367),(1903,102266796138550),(1904,1035941174193946680),(1905,34154552746581075045859342),(1906,62265509529824882399109146),(1908,126456119214144),(1909,299615645461855750389538013198),(1910,87421577379904),(1911,113809588076679),(1912,837722862441324602),(1914,826974172819597133426425659462),(1918,103366643630126),(1919,927827290380279867),(1921,13577312604387119996975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576148 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4045897d0ee9 0x25a403582850182 0x72467785250a42 0x211c21d81cd039e) (w 0x16d2060c8610472 0x7f62a1891b1326 0x156c43c8e21043e 0x1f941c08def03b6)) (q (w 0xa1415c816b0182 0x1494290896900d6 0x7340e781c919de 0x32e46f740c190e2) (w 0xaec01f88470b66 0x11ac3ce8de908a6 0x1c642ec86e713ce 0x149c1c685210182))) (q (q (w 0x7340e781c90a46 0xfea060c87110c2 0x6d415b416b824e 0xdf401880a10393) (w 0x262c2d741cd81be 0xc477741cf893e 0x4be01f80df025e 0x602010c0210ecd)) (q (w 0x180c4f7818f1b6e 0x222428486950d1e 0x2aac278856303a6 0x129403584eb0aba) (w 0x13402f806117de 0x28a403a83f3163e 0x1360608a9d0862 0x1340c0c1b51a75)))) (q (q (q (w 0xfcc54e8031088e 0x3c4169845d1452 0x4bc25480df06fa 0xdf46ad40318182) (w 0x13601881cd0182 0x13401881971451 0x4bc01c81c8825f 0x37c1be804d02c2)) (q (w 0x3041c940318062 0x4be06088d2809b 0x26720cbc0c114e5 0x30449841cd8182) (w 0xade06086ea8473 0x4a15cc0c1120d 0x30400440138182 0xaee06088908013))) (q (q (w 0x31821c0c0c11219 0x30420743898182 0xe460608590871b 0x28ea1c9c0c114f9) (w 0x30462843a18182 0xeee0608c9a876f 0x368a1e9c0c11b15 0x30453843d58182)) (q (w 0xfa606087b287b7 0x375a1f5c0c10c25 0x3044b743f78182 0x106e06086b0881f) (w 0x35da0e8c0c103a1 0x30471544578182 0x111e060844688b7 0x2fe224dc0c1163d))))) (q (q (q (q (w 0x30472744c98182 0x14160608d8c89c7 0x356a287c0c115c9 0x30405b45158182) (w 0x5de0608176816f 0x4ca1efc0c107bd 0x3045e641338182 0x3e060800e8a2f)) (q (w 0x4e209dc0c10275 0x3ec1f040c18182 0xf861858d808273 0x146641081070299) (w 0x14865ad80311ca1 0xeb2291c3591041 0x236c02645258b8a 0x65c07886668a4f))) (q (q (w 0x14c62d887f0832f 0x223c40e863b0a45 0x20d41ba837306e2 0xba40788825107a) (w 0xa644bb89cd0cf6 0xddc1b88a1e8a47 0x15c6290881c8a77 0x223c03a85151039)) (q (w 0x191c46a89cd04c6 0x2fcc0b1821f06da 0xa141b7837306e2 0x1484765896c8aff) (w 0x14ec40e883107e6 0x226c4ae84910a32 0x191c32789cd0cf6 0x20942bf876906da)))) (q (q (q (w 0x20d4142837306e2 0x14622bfc83d061a 0xdcc1b884910ae2 0x14ec418867b139a) (w 0x2d140da45719136 0xb9403a814d18b6 0x2f0410f826104c6 0x12dc2b8876914a2)) (q (w 0xdbc2c385ad0532 0x20d4142837506ee 0x1b0c33d88d5061a 0x53644d853b1062) (w 0x10845bc830f1039 0xdc40b1819900ea 0x296422842e586e6 0x14642b8881d096e))) (q (q (w 0x3c417287690922 0x15f449f82e903a6 0x232429d8831029a 0x25dc4e6867b1136) (w 0xd5c1b386470c96 0x20f4186857f0692 0x20d4142837306e2 0x1aa20a6c7bf100e)) (q (w 0xddc1b88b270852 0xe1a172c30d106a 0x20f42d585970a46 0x170c19f43678782) (w 0x87c14c8269070e 0x1b4c0e9826105ce 0x25dc46483670a82 0xdb4323864b11aa)))))) (q (q (q (q (q (w 0xc3417288310782 0x20d44038285107a 0xafa0a6c14d0f7e 0x223c41242e583de) (w 0xd9e3538673067f 0x3041e088310a76 0x1efc171837306e2 0x1fc42d8814d106a)) (q (w 0x5342984429829a 0x127425f882488a3 0x148e410837506e2 0x148c33f8963067d) (w 0xdcc1b88429107a 0xf041ef4429906a 0x114429d88310ae3 0x10a440e814d0f7e))) (q (q (w 0xd620a6c67f11f2 0x320a1acc37506e2 0xe822bfc3c11c7a 0x26c16983f302fe) (w 0x226c35b8a2f0dfa 0x20842bf88310a76 0x11440a6883d06b2 0x20d43df82e306de)) (q (w 0xd664128429103a 0xfcc1d0859d0aa1 0x53428c853b85a6 0x20741ac876908a2) (w 0xe820a6c36f0852 0xdbc16983f30aa2 0x165c477883c86b3 0xddc1b880e1075a)))) (q (q (q (w 0xd6425b88351062 0x10a62348a5708d2 0x105c15082d10c89 0xd6428b842905a6) (w 0x148a150c14d06de 0xdc441e8b2713a6 0xa84418883506ee 0x5341f98d308543)) (q (w 0xa8615084a50a62 0xdc441e8367164d 0x20d4418837706e6 0x2daa150c2a1103a) (w 0x2094186888f174e 0xdcc1b88807107a 0x5342d887f1106a 0x1914075839886b3))) (q (q (w 0x145c03788f50b3e 0xd6440e8ed707e6 0x16c43f882331daa 0x1be150814d06de) (w 0x293461f85051ad1 0x3ae1e08233095a 0xcfe1b98371067d 0xd662f4846b14ad)) (q (w 0xcfc40e8b330c8a 0x16c291867f12c6 0xf04075883d0182 0x1bc0a6883505c6) (w 0x3ac060406f8542 0xf0430f414d8782 0xcfe25f883c8543 0xdcc1b8843b132e))))) (q (q (q (q (w 0xfc40e436786ea 0x1bc3ec836706df 0xd9e41a8821104a 0x191430483f90c61) (w 0x20c45b783c10caa 0x19bc535883d164e 0xddc1b98371111e 0x20d4412806f0fb2)) (q (w 0x65a20bc36705a6 0x14fa0cbc4f10862 0x1d4322818d165e 0x1da40cb8c111592) (w 0x2c0c27881410426 0x1f641f9890314ae 0xd9c169882500de 0x95a0cbc417103a))) (q (q (w 0x191402387bf0506 0x12dc2578bdf08ce 0x67437e843d15a2 0xdcc1b8893d00ea) (w 0x1bc3ec8125100e 0x1bc3ec836f02a2 0x1bc01f87d8808f 0x10f40ce86fc8427)) (q (w 0xdd41b98371132e 0x84c40e80471042 0x13040cd87228427 0x209402388210426) (w 0x207457c8834808f 0x1f641b98371007e 0x1bf2109c33f00de 0x2974447843b00da)))) (q (q (q (w 0x1efc41a80751a4e 0x58c15980ef127a 0xfc2d8881d0fe2 0x1e3c414837306e2) (w 0x1bc3ec8197100e 0x11c3a382131042 0xd6c1fb4047904a 0x58c5588a511b9e)) (q (w 0x8440cb85b10fe2 0x49402382fb0602 0x1bc3ec82131042 0x3a843224047904a) (w 0x1ff43df805b07a2 0xfc2d8881d0fe2 0x1da41b9837101e2 0x129403787d9008e))) (q (q (w 0x23a441e406d832e 0xdc44b48563106a 0x1f6401f881d06ee 0x65c2d887f100de) (w 0x3cc14288348427 0x22c248867504af 0xfc40e82130f7e 0x11c3b4837306e2)) (q (w 0x209403787d9100e 0x1b40cb8831094a 0x148415d896c80db 0xdb43e2818e8427) (w 0x20d2141c8bd0c06 0xaee1b98371111e 0x22f43d3895506d5 0x9bc33a807504f2))))))) (q (q (q (q (q (q (w 0x7cc11982bb1232 0x11c3b4837306e2 0xfc40e8825100e 0x65c2d887f100da) (w 0x95a036c06f0fb2 0x1ff4045867501e2 0x207403687bf0922 0xdc40238769007e)) (q (w 0x1bc3ec880706e6 0xc640b281b2808f 0x1b60f8805b12d6 0x1be65c857b1681) (w 0x399c24283e515f1 0x1c014839b0cee 0x10ec2a1806e832f 0x64e2e9819280df))) (q (q (w 0x95e24684ff0b91 0x8cc68781d704dd 0x8ac40041d7894a 0xdac17986ba8577) (w 0xc0c32382f905fe 0x9e40c688c30bf2 0x8cc48c826f00ea 0x7cc4ef825b0436)) (q (w 0x17fc2a0872885f3 0x39b41ca8b630a7a 0x7cc17c8cc510aa 0xfc2d881870436) (w 0x24dc733431984b6 0xa445b1843f0bf2 0x38a442a8e8d1cda 0xf44057433f807e)))) (q (q (q (w 0xcfc036891903ae 0xaec18c84a500b6 0x2f401f85b1030e 0x1b4119891904de) (w 0x49c6ac8196815f 0x1c4733801f07f6 0xfc42a85b10576 0x129405780bd9bda)) (q (w 0x168c12640af830e 0x1a5403a80f1117a 0x86c5df8abb11f6 0x65e21d81f304b6) (w 0x17474c81190b19 0x399c0cb84b70cee 0x7cc17c88550576 0x2be01f85b1015e))) (q (q (w 0x10ec14284f30a8d 0x399c744874301b2 0x1fec3c38e8d00e2 0x27bc32380470b62) (w 0x38d40c685ff0bf2 0x16c40c38e2910aa 0x2be057806b007e 0x8dc11683d50369)) (q (w 0x119c08f83ba832f 0x15f431741d78dfe 0x3dc126c7bb0a0e 0x117402642bb8622) (w 0xc660b18b1485f3 0x48c049c0930331 0x24921b3c163067f 0x3a34733836f8046))))) (q (q (q (q (w 0x38a42d887430ff6 0x1be40cf8e97008e 0x2154744807d1c52 0x1c424b806b0cbe) (w 0x16c44d98cbb02de 0x2664739407d80ea 0x1be40fa819f1bda 0xdb413c829104ea)) (q (w 0x198c76f8e29067a 0x1fec03887430046 0x215474684970b62 0x16c43fc804705a2) (w 0x5bc03e88011366 0x1d42d889b31976 0x13ac61e816880fb 0x12941d5893885a3))) (q (q (w 0x324c23385590f12 0x13ec0e683db0b76 0x1c438d85b105a2 0xdce26f83da86e3) (w 0x12d40c1839515f1 0x1e2460c81a28307 0x21540c18467056e 0x399c2d88e891d1a)) (q (w 0xdc41f783e500e2 0x1f41b883f300fa 0xf7c53684a48307 0x16c40358e3507e6) (w 0x1f40c1837180ea 0x1a6c6388de28307 0x1b821bac0750f32 0x3abc0ff437789ca)))) (q (q (q (w 0x376a0ffc06b1232 0x22c47243bb9196 0x155c37043f7944e 0x12dc1fb81f70a72) (w 0x3954259803d09ca 0x324c60c83ab0086 0xdcc56c80750716 0x337c4dd8cc907de)) (q (w 0xfda021c07d07e6 0x12bc1da84b7025e 0x337c02182b7096a 0xdcc56c83751376) (w 0xdec1f9818307de 0xddc537404380fa 0x1ac119891903e2 0xdcc56c83750086))) (q (q (w 0x1d41bd83ef07e6 0x1292021c18300fa 0x24646388d3103ea 0xfdc4dd437392d6) (w 0x8e42598cdf096e 0x27fc2528acb06eb 0x28f41b9806b00fa 0xec03a81830086)) (q (w 0xe2e11c81a286ef 0x1de43be8eb306dd 0xdbe02387730eda 0x22c4258ec311f9) (w 0x159c2ae821f06de 0x337c4dd802d0716 0x74c01d837703ee 0x1f44ff83c5092e)))))) (q (q (q (q (q (w 0x10c51e837300d6 0xf21b7c0750306 0x8761da853d043a 0x16ec1d582f909cd) (w 0x2b2c2ac800b06ea 0x27fc1b7821d094a 0x28f41b9806b00fa 0x87603a81830086)) (q (w 0x22c3cc8ce71cbd 0x1ac10e81b90d36 0x60c0218a3d06e6 0x602021c07500fa) (w 0x24646f14181947a 0x1d434d81b30f32 0x87627e81a28307 0xfcc0c18ad9021a))) (q (q (w 0x1e620c0c0430302 0x25ac67387c10116 0x1d40c080150ed6 0x294c0da86e08303) (w 0x604092811d02c6 0x134415d41818086 0x1d9473984f11cce 0x47408684e91dbe)) (q (w 0x1e2423380db023e 0x10c0c085b11d1a 0x48c08b81a2823f 0x5640d141818086) (w 0x10c08f8123022e 0xaee2b583408307 0x6061ae8181023d 0x60415d85550dc1)))) (q (q (q (w 0x10c093800709d6 0x47c00581831a56 0x47c08b8123043a 0x8c64041818086) (w 0x3a247148e6704f2 0x3a3409384971a7a 0x16c403887430ff6 0xdc442a8047022e)) (q (w 0x48c01c8a290302 0xe603a8043023e 0x172c0e981431899 0xa3c2e782710fbe) (w 0xdb4121835104f2 0x21c7338023180a 0x38a419e8edf10aa 0x12944ec8a6d1d12))) (q (q (w 0x1d941b8823500b6 0xfe40258075092e 0x1fec3c38e8d0072 0x11c2d880710e86) (w 0x399c02e824c8087 0x39cc2788edf0622 0x44c5d4893d01e2 0x3a34021816100fa)) (q (w 0x10e01c80750b62 0xfe4021823717a9 0x30840e840398072 0x10e1198eaf1a22) (w 0x3a546cf8c970ab9 0x8b40b382d90ad2 0x12d41d181e080fb 0xfcc249411f88d2))))) (q (q (q (q (w 0x1b9402882c28303 0x18dc58e894505da 0x2a7a0c1c0470c06 0x24a458941d18c5e) (w 0x1b4c4118386843b 0xbac14c81d30782 0x8ce2eb88c905d2 0x270402680b71939)) (q (w 0xed416984b48487 0x90c22f84ae849b 0xb6a121c9c1016e 0x270430483eb1942) (w 0xf0412682431986 0x22404185ca8487 0x166c47b4089808e 0xf9462042718b32))) (q (q (w 0xb0e1ca89e08577 0x192217cc35b0685 0x38743d4431f863e 0x10a0d8c1ab0362) (w 0x251458e80750282 0x1ccc20881d086df 0x325443241d18fd2 0x155419a437189e2)) (q (w 0x2c8417e853c866b 0x2f4427683b503ee 0x90c74481cd15b2 0xef21b9c497106e) (w 0x1c2c18b874919aa 0xdd640b87791106 0xdd21bbcbd91d11 0x49407883770dbe)))) (q (q (q (w 0x46608c873305e2 0x138454482d314dd 0x46412182b50456 0x29fc2db84f685e3) (w 0x196417f80b50d0a 0x172421b84330692 0x1ccc2a982ab15a2 0x11bc2a4848d09b6)) (q (w 0xf941f7804d025e 0xe841ca803b10ca 0x12d463284b7039a 0x394c44187251542) (w 0x20dc437824305e2 0x46401f884b102e 0x3afc3bc40b5808e 0x26cc1db83a1072a))) (q (q (w 0x20dc1dc8aa1096a 0xd9c0d142f19096 0x31046138da506cf 0x18e425b8865066a) (w 0xfbc0268bc31832 0x46401f884b07ca 0xddc41b8e790072 0xcd605a8e890552)) (q (w 0xcd4275833b0ac1 0xe4178845d094a 0x2d401f81191d12 0x3cc1b38a5a85e3) (w 0x219460c8e2d0d2a 0x20dc27884fd039a 0xcd6115806b102e 0xbc41b983971641)))))))) (q (q (q (q (q (q (q (w 0xe408c803f066a 0x3a241bb88371cf2 0x1f417c42f1816a 0x7ac177838d032e) (w 0xacc73c82a905e2 0x2d47448377106e 0x87c340838a80fb 0x26cc3bc862104ce)) (q (w 0xe440b803b0066 0x74c0b6822b00d6 0x1f417d83030602 0x65e08c80b51d12) (w 0x65c0d9816503ad 0xddc115807d0602 0xfc08c80b51d12 0xed415f407d906e))) (q (q (w 0x3a2201bc24d006e 0x96c54440b582ca 0x46607080db000e 0x1c341f98b631095) (w 0x1d41398db316ce 0x8a432385f91c5e 0xb7410885050de6 0x205c17d83010606)) (q (w 0x65c08c806a832f 0x38406d8141075a 0x594400877901c6 0x3a240a9815d0eae) (w 0x104c60840e182ca 0x1c940f085171206 0x46607180db002a 0x162404080870325)))) (q (q (q (w 0x220c1b889031096 0x17f42fc89850d12 0x46442c8107163a 0x5043d680c700ea) (w 0x1fa40ae877901c6 0x54e02380b501c2 0xdc44818d451095 0x47c1f983a08327)) (q (w 0x220c0c9885903c2 0x54c0c685f90d12 0x38c06d8141002a 0x1fa443d815d0ef2) (w 0x3a242f480b501c2 0x22cc3dd40b582ca 0xc44278888310ca 0xeb42cb87331106))) (q (q (w 0x13a41f5810d01ba 0x335206dc46b016a 0x8543a440e18342 0x220c3f48817178a) (w 0x11ac05a84e909e2 0x1fa406d886510b2 0x21941e0801e81b7 0x36e06d8655000e)) (q (w 0x1c2328ab50899 0x11ac27780db002a 0x3a2406dc00d016a 0xdc4245869481c7) (w 0x2a844418ec710b2 0x1de440b87e9076e 0xab418780da823f 0xf6a0a9c0b501c6))))) (q (q (q (q (w 0x317c52280b511ce 0x3940068007002a 0x16fc618419381c6 0x67c76381d0832f) (w 0x21942788299023e 0x65c0358c0b0e1a 0x212c0c9885910ca 0x13bc27883e502a6)) (q (w 0x3940718a450566 0x3400a800718be 0x16fc1a040e3816a 0x47e07180b5148a) (w 0x1fa400f81ed0601 0x38c0038883178a 0xd24233885901be 0x9c4189897a81bf))) (q (q (w 0x9ec60d88831d16 0x269c425808916f2 0x13cc27a83990cb6 0x80443280df09e2) (w 0x8b41a487571c4a 0xd1c1a0816d1b9e 0x1ac43787ad018e 0x119c40b80e3181e)) (q (w 0x47c231804d077e 0x36c00a80b5152e 0x116454e40b5808e 0x2d474440c78a2a) (w 0x7cc39d40db81b6 0x38e08e824281bf 0x12ba08fc1db0271 0x11c0014139821a)))) (q (q (q (w 0x54e02385d08007 0x2cfa0c9c0470ba5 0x11c5dd4197808e 0x746023865a8367) (w 0x19720ebc047134d 0x11c1c141eb808e 0x84602385ca8403 0x2562116c04716b9)) (q (w 0x11c644424d808e 0x9ce0238d9284e3 0x27a2156c0470f29 0x11c3ef42dd808e) (w 0xbc6023853685df 0x17ca187c0471c15 0x11c0694335808e 0xd9e02387b681a7))) (q (q (w 0x921b9c0471409 0x11c5bf4025808e 0x826023820886eb 0x10d206cc04701b1) (w 0x11c2054377808e 0xe2e0238b528707 0xb7a1cbc0471a05 0x11c0bd42df808e)) (q (w 0x8e023802282f7 0x1b32023c15f02ed 0x1a1c1f5417781b6 0x231c028818a875b) (w 0x22f430185f10412 0x1ccc2838a170d2a 0x49c08b84f10fd2 0x21bc1f584e901e2)))))) (q (q (q (q (q (w 0x170425b82d30f5a 0x4d40ba850680a3 0x17f42fc85ef0d12 0xc2c07b86e317da) (w 0xad40938300822f 0x8261f783a082eb 0x1ccc60c830b825e 0x5040ac8757022e)) (q (w 0x219440b883700a2 0x5d43f485c1096e 0x1de2028c2d314de 0x1461e680510632) (w 0x1ccc14c834918b9 0x205c0898a5117e6 0x1b1c3f483ad01e2 0x1a1c06d86cd0c12))) (q (q (w 0x3c332411780a2 0xe543fe806b1842 0x2d24097870d0956 0x212c08b87790252) (w 0xf941fa84f10d8e 0x13a447380f10c12 0x1a1c1d686cd09de 0xb4c41b886500a2)) (q (w 0x8dc26c400f81b6 0x45e20c8d7080a3 0x35a023c005008d 0x61c772417581de) (w 0x4422381a48633 0x28c0b081570856 0x33744fb415787ea 0xfd4051842b02ae)))) (q (q (q (w 0x41c4c38b1c82af 0x28c0ab8388875b 0x1bda051c3f50022 0x55e3f487e11626) (w 0x1e603580790ee1 0x126a1dac0110a29 0x13ac0088213094a 0xf1a1edc3f50926)) (q (w 0x1de4378877703b6 0xf1e03587710ec6 0x31e06383cb1289 0x55c22282871801) (w 0x1ac06386f70fd2 0x18c41e385630052 0x13ac27880610aba 0x3424284ef08a6))) (q (q (w 0x1d404880a107b6 0xfd401f80a3076a 0x121431880790022 0x18405083db0052) (w 0xfd400683b50122 0x1a4a030c0a3007e 0x35ec252850f09f2 0xfd4008849b0aba)) (q (w 0x1e6030805f00ca 0x39aa048c2a305d9 0x18c4030816702c2 0xfd4030807900ca) (w 0x1e403286308147 0xe82032c06107ea 0x5040abc3ad08a6 0x28c21783951126))))) (q (q (q (q (w 0x17c1fa8a6d0052 0x3b7c008807900c2 0xfc030816700ca 0x17c1cc86ec80bf) (w 0x18661e805f0372 0xbea032c2d309d1 0x1e615a85dd0dba 0x141a051c30d171d)) (q (w 0x19ec4ae849f1aa6 0x1c9a143c6470c9e 0x173a151c84f0622 0xfcc03042ed8422) (w 0x2ac38042fb96ee 0xf042fd43b58132 0xde41c282b8878f 0xe160da81b90573))) (q (q (w 0x9b21e5c43b0911 0xde41be8a29183a 0x9b603a806b06f6 0x1adc3d08b0f1011) (w 0x1e64136826711aa 0x15642b1806b03b6 0xde61bd81b90d9a 0x30740a085db1849)) (q (w 0x76c1338a570c4e 0x87c3c2837904da 0x1ac1c286b506fa 0x6e40da837b16be) (w 0xe6c26088a484db 0xdf600f87a086f3 0x25ca136c38504da 0x31cc1edc97509fa)))) (q (q (q (w 0x207c4b5826d036a 0x9b21fac26d036a 0x255a1fbc1b512d6 0x2c6427884bf0d26) (w 0x158c36685430d22 0x1c6c482883f0f42 0xfd40da837b07ee 0x101a1c2c3850d6a)) (q (w 0x37f21fbc7330b12 0x47409d4235846a 0x2ea42dd82348277 0xb1c1e786ac87f7) (w 0x1a241b5836d177e 0x92c637440b8c8e 0x15341788ad48497 0xe3a209c28f0516))) (q (q (w 0x294c5fa438f821a 0x10a61d4804c882f 0x116a0eec46903b9 0x85e13a8277042e) (w 0x9d64e08aa10099 0x78213bc0310955 0xaf41a2410d821a 0x105e20b8a5083c3)) (q (w 0x1a220cbc1971619 0x10d654f864115d2 0x2ae2010c021101d 0x135c035443d8706) (w 0xcac0b980d4887f 0x11cc3018aa7031e 0x16b412887bb0db2 0x6c22986490b2e))))))) (q (q (q (q (q (q (w 0x1a3200dc0f9062e 0xdbc03540d58466 0x10e021806a81f3 0x127a128c36f1d6d) (w 0x23242eb89850146 0x3ae075806a8147 0x1aa226cb6b00d5 0x22845b544519a62)) (q (w 0x116e3368e7c88b3 0x15821b7c45906dd 0x5600a837b070a 0x99a22cc1050421) (w 0x31ba22fc1ad0356 0x1543ee4463842e 0x32544274055820e 0x26344a24469961a))) (q (q (w 0x7cc125846288df 0x118e26381ea8497 0x3c408382430051 0xc6c1a68c568913) (w 0xa2610881530512 0x122e1258d3513b1 0x23c72386570849 0x277c30f848b00ea)) (q (w 0x111449b408f83e6 0x14843fb448b8522 0x102c2ba448d896e 0x277c150440b8876) (w 0xcac60244ab83e6 0x3b24119818b0c96 0x87c2b4826889a3 0x74c0f682610a0a)))) (q (q (q (w 0x101c39044d78c2e 0xd4c1a882ec89b3 0x28b4267831b004e 0x17e44e6864f1c82) (w 0x1ec148848b02e2 0x317a03dc143028a 0x31bc6df8cb1046a 0x15cc1818e970ac6)) (q (w 0xa0a0b8c7f306da 0xa3c1b285cf08b2 0x7cc047802902e2 0x1a3c03588bd13de) (w 0x5cc58680d90d2a 0x51421d835306a2 0x1d0c03d86f90286 0x201440080af00e2))) (q (q (w 0x1ee3f987fb0f0e 0x193c011895d16ad 0x1d0c03d84cf0047 0x20143fd87f300e2) (w 0x20043fa87f90876 0x8e21d802280f7 0x84434a8087198d 0x5140a18b0d05de)) (q (w 0x1334187408f82e6 0x118a057c66711f6 0x19c455d83e7099a 0x23c05782ef0102) (w 0xd4414788b50b9e 0x23e602836d06a6 0xcf403887430046 0x1e1c3fd807b0faa))))) (q (q (q (q (w 0x1fd43fc843b100a 0x1adc205407b9002 0x1ee2d8807a815f 0xdcc1f2867519b1) (w 0x38d406cc285032a 0x10ec3c387fb030e 0x122406a8b5682e3 0x5343ea833d0052)) (q (w 0x10ec0b8806b0542 0x1fcc40287f91002 0x325206ac07b0782 0x2c720b8c54b08fa) (w 0x192c2fe8c050656 0x220c21d80d882e7 0x36604588770f6a 0x382108c5010835))) (q (q (w 0x5c447b40e1830e 0x10dc21988c90d12 0x63455d85fd0bf2 0x1ccc30286ab01c2) (w 0x22c29483170626 0x2dc1088029097e 0xf04565818707b6 0x9ec13f886f0f5a)) (q (w 0x236c69f882c81c3 0x50466a839109fa 0xf0456583db0caa 0xda41a5820a82e3) (w 0x10dc46486470b5e 0x63455d85fd0bf2 0x296c13d80e102e2 0x12fc7478e130f5a)))) (q (q (q (w 0x2b2c05b82110052 0xf04294818707b6 0x364255806b0116 0x1ec1e084ab00d6) (w 0x159436d40b781aa 0xe443ad89ab09fa 0x2ba070c141028e 0x29020b8c6471bf2)) (q (w 0x18141a5829b060a 0x104c145828f0d56 0x17e425c89ef02e2 0x2c7447d86670bfe) (w 0x364035805b01c2 0x1fb4441843b1596 0xf0429488770f6a 0x114c135405b9ae6))) (q (q (w 0x36c3f48ec7078e 0xf040608029097e 0x854602874081b3 0x5040a3832b117a) (w 0x268447d869508a6 0x12fc06c843b177e 0x30401486bd00b6 0x30401480550782)) (q (w 0x35403d83c1016e 0x21942558d7c80b7 0x8cc0b98028816f 0x1f8430080c10912) (w 0x35402d8869016e 0xac202dc07b0782 0xbd462f86d31446 0xf04121803705b6)))))) (q (q (q (q (q (w 0x3bfc0d08318816f 0x12ac035832b0652 0xe440d0816881ab 0x7446d88cd000a) (w 0x23544ae84d716ae 0x35426786470c9e 0x1954425884f030e 0xa456584ab00d6)) (q (w 0xf043fa8843016e 0x35603d805b103e 0x12fc06a801b0e4d 0x213c40f80b70052) (w 0x6e03d805b1086 0x122401484bf09a1 0x6c3ee8ec30182 0x1fd442788431096))) (q (q (w 0x6e03d83c100b6 0xdfc109405b807e 0x41c051407b845e 0x12fc64a868d1dbe) (w 0xfcc278807b0052 0x1ec03882d080f7 0x399c02f83f3030e 0x16e00d805b1d1a)) (q (w 0xf7c599835907e9 0x17c02d83c10c62 0x6e00d841907e6 0x74c702405b9c52) (w 0xe541988993057e 0x2d5c2ef8abb0d2a 0x2dc66f8029097e 0x1fbc40481870436)))) (q (q (q (w 0x205c4078e391036 0x1ee02d801b1016 0xcbc31b879b057d 0x2ae447d8695072a) (w 0x122401484bf16ae 0xf0403d87d70182 0x206c3f78e3900b6 0x1e3203dc01b101e)) (q (w 0xf7c1c48b6d0bd2 0x17c02d83c10166 0x6c404807b07e6 0x11842f483c68037) (w 0x109a02dc3c10976 0x220a03dc3a50892 0x2b5205bcc9508d2 0x63a06ac51b0a3a))) (q (q (w 0xfac01440d98206 0x6ac13087ac81c3 0x51c09584ea8207 0x5ac00f412b8282) (w 0x18a40e9858c82d3 0x1c08a8e35050a 0x61c05e801f00d6 0x10ec5aa871f0a86)) (q (w 0x2f640087ff0fea 0x2f43ea833d011d 0x10ec03887430046 0x1e1c3fd8e8d0fea) (w 0x872047c01b1002 0x27437c80bd8522 0xcf427884f90a1e 0x1564038803f05a2))))) (q (q (q (q (w 0x23c1ef805f07e6 0x61c1ed84a51002 0x23e73385b10036 0x113c2ba824904a5) (w 0x150c189831506ca 0x1cb438b873102d7 0x38a20b9c3170e66 0xc8c17f408f811e)) (q (w 0x6ae093801e8343 0x200400180871be9 0x50c0c0860b0fea 0xf943fc8743028a) (w 0xfac249821501e2 0x50e3c3814105a6 0x12fc21d8c2f0bbd 0xe6c40087f90303))) (q (q (w 0xa43ff803f0fea 0x6c04788050286 0xe2c10a87428417 0x386c0e786d908a6) (w 0x150c3fc8107097e 0x82c3ea833d1002 0x20143ff81430052 0x50e0a0808f0036)) (q (w 0xa1a0e7c1ab07d5 0x5041b58a110312 0x22f45a182fe8417 0x2bec1578675022a) (w 0x1b6c0f888691972 0x1594229806b0052 0x13f410a8e8f00ca 0x213c44183e507f2)))) (q (q (q (w 0x50443f812b0eb6 0x4ae01f832b028e 0x334c3ab839b0301 0x2682108c18713d6) (w 0x626667843b0312 0x14d4299831503bd 0x22f44b188f906d2 0x1854341867f0a22)) (q (w 0x9340a987810d3e 0x6243d6887b0b12 0x1c9a0c4c1490296 0xc0c18b81a1022a) (w 0x1ac145820a83bf 0xc4c18a81df037a 0x1e5c2a1815316b2 0x6244258849108a))) (q (q (w 0x854275845307ca 0x64014821109fa 0x50400f81cf0e0e 0xb8c0a4814b028e) (w 0xcc4195812b008a 0x50c047801b007e 0x3c408380e08257 0x38660987411482)) (q (w 0x19fc434896315f5 0x41c427839b0946 0x21fc44187ed07e6 0x10345ab414987ca) (w 0x22f43448c050297 0x12fc50986830cf6 0x1f820e7c3f30313 0x73c1f980551c76))))))))) (q (q (q (q (q (q (q (q (w 0x19422980290292 0x38427e821509d6 0x51c197832b0256 0x6c0c381410286) (w 0x5ac1b54065811e 0x25740cb40e18c8e 0x193c26384cd13de 0x150c6028b590c9a)) (q (w 0x111456f412b8876 0x2494359864a8287 0xbfc15582168293 0x65e09381f10dd2) (w 0x2b8468582ab1af1 0xa220e7c1f119e2 0xc8c10b407780ee 0xaac18041a18342))) (q (q (w 0xef20d0c3230342 0x95c13a41f190a6 0xd2416683ef0aa6 0x46460281cd0742) (w 0x3041f587251542 0x4661ed82d300ce 0x1fe2105c3cb0ff1 0x38d40358197003e)) (q (w 0xb4c400820b00ea 0x82e01f87f5030e 0x8c428886990c19 0x8460c685fd14d6) (w 0xc3fb80ff1311 0x21c01487870c16 0xa41cd82110102 0x20143ff87f50416)))) (q (q (q (w 0xf340cb4003807e 0x9d2040c045003e 0x6ac2698c190412 0x3b8c4dd8a27003e) (w 0x1f4040806b1d1e 0x65e01f818705a6 0x220c665843b0089 0x6342ff896310fe)) (q (w 0xebc07881a08413 0x2efc6d2887b012a 0x11400f870716ae 0x1a242fe8985007e) (w 0x3a2c24e40958bf2 0x336c1f284e708a6 0x1ac74783710b12 0xa401f8209012a))) (q (q (w 0x26140c383db032e 0x1a242ff89630bfa 0x3b22104c18d0bf2 0x11400f870703be) (w 0x213c4258ee300d6 0x82601f818d0412 0x73c1cd8ac30e6d 0x1a740d041cf90fe)) (q (w 0x11400f81cf012a 0x25603a808b00d6 0x1c1c07881df1ad5 0x213c02281a1003e) (w 0x3820d0c03f1096 0x3862ff85f913de 0x88431f89490665 0x18ac0de82a5069a))))) (q (q (q (q (w 0x3840c580ff05ba 0x1c1c5918313062a 0x1ac14289bb003e 0x212442287970342) (w 0x1d404a884f1096 0xb8c0cb80290412 0xc0c383db007e 0xe04780650036)) (q (w 0x1c1c64a889f0f01 0x5ec3ad4095803e 0x220c1e5886881c3 0xb4c1dc811882f7) (w 0x1fe41e588008233 0xc3408c80f103e2 0x6342fc864702f6 0x19c1698419030e))) (q (q (w 0x12dc27886ee832f 0x1cda0d0cbbf161a 0x3dc3928aa10616 0x1a54301818b01e2) (w 0xb4c44188690342 0x1fe40d08800837b 0x1a2408c80f103e2 0x61c1ed84190c8e)) (q (w 0x302208cc067061a 0x12d463283a10076 0x17e40c580f11542 0x22c03581bd0232) (w 0x19c060819700ea 0x10640c383db05a6 0x35cc21d8ef48233 0x2b5c2388869016e)))) (q (q (q (w 0x220c3f6839b075a 0xc00d887710fe 0x1a242ff89630832 0x65e032818b0bf2) (w 0x12fc1d78bbf10f5 0x26143448197008a 0x1540c585fd0bf2 0x6c20c81190052)) (q (w 0x466047800300ca 0x21dc27884fd01c1 0x2e2c75840e18f6a 0x184771806b0152) (w 0x65e481845307e6 0x65c25180751715 0x21a20cbc90308a6 0x17f44c2819701c2))) (q (q (w 0x14ec0148107163a 0x201444187ed109e 0x1c9a070c18707b6 0x3dc3928aa10616) (w 0xc343fa81f101e2 0xf6c16980670a76 0x1540f841cf830e 0x23c3ee87f51d86)) (q (w 0xdb416788b480ab 0x20043358e31180a 0x1fec3c387d5067a 0x17e432385fd1192) (w 0x13c464a87e083bf 0x17f44c287e9032e 0x65e0c585f90d12 0x77c0cb830d03e1)))))) (q (q (q (q (q (w 0x65e047801b0316 0x2d5c278843105f5 0x4cc22341df992a 0x1dc60885cd0dee) (w 0x22f4301818d00ea 0x1e0c3f081df0d2a 0x41c07f87d50fc6 0x1541f98197020a)) (q (w 0x46407081cf0052 0xf6c00180650036 0x1bca001c187011e 0x29940264055917a) (w 0x50412e4065825e 0x1a2c0c040778316 0x852070c80b0052 0x51c3a280e105a6))) (q (q (w 0x83a070c7ef0282 0x30425a850d072a 0x1ac0c5808101e2 0x1a2466f86031136) (w 0xb4c0d083cb0d2a 0x23c0708809030e 0x206c00d880b102e 0xe0c47d41058006)) (q (w 0x4140144119897e 0x205c71c80e10232 0x206c3c5808f1016 0xc407801b102a) (w 0x17340ee878c81c3 0xfcc02f813317fa 0x41605988090a2a 0xbc22983ad0fad)))) (q (q (q (w 0x1a4c1cc89030052 0xe54082844712a2 0x14545148c110282 0x20240c3805f07e6) (w 0xc04780e10166 0x27467040038036 0x109c2158395164e 0x264c22f8372805f)) (q (w 0x276147836c811f 0x272070cef10fe9 0x21c06c409d8612 0x180c59a818e810f) (w 0x36634489cd0d2a 0x10a2082c1f71c2d 0x46625784b308ba 0x1da099c1ef0a09))) (q (q (w 0xfcc0ef84bf11c2 0x51e571884e80ef 0xae20c0c12f0231 0x30ec61c418786fe) (w 0x11841d0418b885e 0x226c01784470892 0x17c1f981df0d12 0x114c27880c6805f)) (q (w 0x4bc13b8064818f 0x1404032c04d0746 0x51c5184197959a 0x212c424884f0546) (w 0x2c0088014828f 0xe6c06a8ef4802b 0x12f425c843b161a 0x5841fc848481ab))))) (q (q (q (q (w 0x119c09c41cf801a 0x68468380c08273 0xba4066832083bb 0x47a066c475026a) (w 0x29d209ac6830c6e 0x7c61f980ab05ae 0x2832104ca7500d5 0x1c9c15180fb053e)) (q (w 0x83e1cd843c8417 0xc4407d80cd1419 0x83c6ee873110fe 0x226c46481470362) (w 0x1a342f886370cf6 0x132c28586950d12 0xdec5dc40cd8052 0x1cca008c37f0022))) (q (q (w 0xfda08fc11f0a86 0x6e457541478a86 0x7ee12d81fa8363 0x1aa108c22900d5) (w 0x7d403540a98152 0x296052806a83eb 0x2b2058c25b0161 0x9bc03540ad84b6)) (q (w 0x7ce0f9806a8427 0x1aa04cc09900d5 0x7a403540ab8156 0x87614a806a83d3) (w 0x2dc2110ca8500d5 0x23d4035422984b6 0x8c6638806a845f 0x1aa119c25b18ed)))) (q (q (q (w 0x347c0354235988e 0x9366b7806a8493 0x1aa129c60f00d5 0x373403542579baa) (w 0x9ae6e3806a84bb 0x1aa137cd9700d5 0x96c4f842759ada 0xa0e12d83de84ef)) (q (w 0x1aa144c9bd00d5 0x36d4035428b9d26 0xa56616806a851f 0x1aa14dccaf00d5) (w 0x115c03542a19a1e 0x8ae115806a8547 0x1aa152c96900d5 0x352403542b185e6))) (q (q (w 0xb3620a806a8573 0x1c4a168ca0f00d5 0x79403542d784b6 0xb6e6f5806a83cb) (w 0x1aa09bc25b026d 0x2ec03542dd8932 0x11e023806a8177 0x1aa174cc8d00d5)) (q (w 0x348403542ed87a2 0x4c6098806a85e7 0x1aa17ac25b0805 0x3a4035417982f2) (w 0x316062806a81d3 0x1aa17dc25b0aed 0xd54035430b8646 0x27e04f806a8623))))))) (q (q (q (q (q (q (w 0x1aa106c20d00d5 0x5d403540ef81de 0x5360a6806a82eb 0x1aa036c06d00d5) (w 0xfec03540df81be 0x85e10b806a862b 0x1aa136c25b04d9 0xdbc0354319876a)) (q (w 0x5a60b4806a8637 0x15c2040c08100d5 0x92c035425b84b6 0x62e0c5806a8497) (w 0x1aa190c45b00d5 0x12ac03541f183e2 0x2860508d7a80d7 0x77a00ac37f0029))) (q (q (w 0xa470d86d712ba 0x1d9c3b8876b0a76 0x1de473587770a86 0x1b5a191c0030efa) (w 0xb162a185af058a 0x1bbc1a784fd0e71 0x12dc25f876f0256 0x39ac191876d058a)) (q (w 0x1dac3b987650ef2 0x1d9c3bb877d0ee2 0x4ae17180031d66 0xba2191c0031cd5) (w 0x16ec03080c30076 0x7c410485590442 0x129456683f30506 0x398c459850a8187)))) (q (q (q (w 0x32fc01d819b033a 0x191c344836d04f2 0x74c13c8cbe83e3 0x30e061812a8413) (w 0x50c739819f1cd9 0x20043fa85431332 0x38a418687f90ffe 0x3a34061812b0b62)) (q (w 0x14ec01780288187 0x30c0a186f9005f 0xcf43f787f90022 0x1ffc402854305c6) (w 0x5243f742218256 0x20142a182e3067a 0x884400414983b6 0x1bec25f8e5a8443))) (q (q (w 0x150c29d802f101a 0x206c4078817059a 0x4ac00880c3102a 0xe841ca8a62805f) (w 0x77c0bf8a290d12 0xa4166c4bf07e6 0x2ac00880c30a76 0xa2174c0450256)) (q (w 0x193c4ae853b03be 0xb32195c30d124a 0x17c01486cd014e 0x30c19580db0a76) (w 0xba4017812b0022 0x253456d86508657 0x219465988ab050a 0xbc18682e30656))))) (q (q (q (q (w 0xd8c2e442e985d2 0x111c287847f0e06 0x84401d8461197e 0x62c2e681cd0742) (w 0x5fc6088a29194e 0x2ac008853b07e6 0x4609580c305c6 0xd3c1ca8e871391)) (q (w 0x329c286875b0a66 0x2e141f982830d52 0x446f88883050a 0x88401782e910fe) (w 0x1092008c12b05c6 0x140c16981dd1a1a 0x67c10786fb101a 0x30d43c68707021e))) (q (q (w 0x150c4cc87210166 0x203c40b8e391016 0xbe171878b102a 0x2d540a184810e3d) (w 0x8863ff80e10a86 0x2d640a8834f0059 0xb4c11880ed05e6 0x8241b640ed98b6)) (q (w 0xc9c45e8637127e 0x12fc70d8b590db2 0x3b618680ed0052 0x5760ae846b0871) (w 0x2641248319119a 0x150c0a180ed00ea 0x168c45f4143861a 0x6841188a6f0d2a)))) (q (q (q (w 0x82600a8c5b05a6 0x66c34a80550ea9 0x30c10480cd074e 0x10ec09582e3013e) (w 0x1ad2124c0111092 0x92403a80a502ba 0x8840a188490876 0x54061802f061a)) (q (w 0x4ac00882e3013e 0x155c1d04143808a 0x48c5378aa10bca 0x200400a8aa30182) (w 0x1bcc3ab415d814a 0x1a0c33d88bd03e2 0x83c466819f028e 0x3b4383815d0052))) (q (q (w 0x21ec42586cd014a 0x200443287ad01b6 0x30c017830d0286 0x4ac171809f0022) (w 0x824066402f802a 0x11ac21c8075186a 0x10ec40d89cb0db6 0x27c4418869109e)) (q (w 0xb8c09580c30022 0x273411640ed805e 0x1bcc05e864709ea 0x66c0cf875b0e22) (w 0xe6c10784b9097a 0x2941048029019a 0x21dc3da881b01da 0x220c434884f0876)))))) (q (q (q (q (q (w 0x30c008809f10fe 0xbc40282e30256 0x68406a8028817b 0x27bc4ae850b019b) (w 0x191c326864f139a 0x1c443ad8291080a 0x2f450b819f0336 0x201400a812b0186)) (q (w 0x213c21d887f1036 0xbc44188690022 0x2f625f820e805f 0x150c0ed81dd101a) (w 0x203c40b8e391016 0xb8c3c58809102a 0x246c1968bf081db 0x235414281db0292))) (q (q (w 0xe9a0a1c9250c8e 0x20cc424843b0342 0x2494327895d0286 0x51e01780110186) (w 0x287c3ab80550d51 0x14341c9839502a2 0x170409184b51542 0x20041718aa30182)) (q (w 0xfda02ac0db0d9a 0x67c43d811f1302 0xe6c10788ed119a 0x1b3438380550052) (w 0x21ec06d87ad061a 0x15642582e31a36 0x124c4958bc50051 0x2ea41fc84f109fa)))) (q (q (q (w 0x51c400805502c2 0x30c076830d0256 0x219202ac02f0022 0xc3402a88630286) (w 0xbc00880c301da 0x1b040668bbe80ab 0x20145c286750d2a 0xa1443f884f107e)) (q (w 0x154434881b1106 0x460618011005e 0x287a017c4d300c9 0x25dc44d82eb01ea) (w 0x1a2c26c405583b6 0x249445e85b480cb 0x1d406340c18a86 0xfcc28a8a5709d6))) (q (q (w 0x31e58e81410187 0x2ac28a82db02dd 0x16c400d87f30eca 0x13c421a40ab8022) (w 0x39cc01484e901e2 0x4ec652828f0996 0xa54118816f033e 0xa4473680990516)) (q (w 0x1d0c011836d04f2 0x20043fa876500e2 0x1fe440287ef067a 0x26600d87fb0fe6) (w 0x29414d87cf197d 0xc540d88b4503ea 0x16c404c40cd8276 0x26600880ab05c6))))) (q (q (q (q (w 0xfcc2858e490051 0x8c3fa848d03be 0x257440287fb0ff2 0x3ec05140ab8c9e) (w 0x1c4055874281db 0x1fbc19e8801124a 0x16c4008809905c6 0x1c7c2548bfe8133)) (q (w 0x3c408983c700ba 0x2c2c171824301c6 0x4404c83c10036 0x67c096405d900a) (w 0x70c51182970512 0xc7c2fb80e5036e 0xa8418881e90a0a 0x2c2c0a683c1087e))) (q (q (w 0xb8c00886bd0036 0x3940df40ab8132 0x19241c38cbd0dea 0x15042cb84310452) (w 0x386c2d6850b0fea 0x1fdc464895d044a 0x174325864f0052 0xcf440087f9124a)) (q (w 0x1af400d8b0b0fde 0x2641e080ab05c6 0x38c09b405d8022 0x38e1e080370486) (w 0xe1c46d82991239 0x2b2c2cb8637009a 0x2efc46e869500b6 0x1af412d880b1c72)))) (q (q (q (w 0x203c25f83c1102e 0x2c2c05580e30052 0xb8c00880990036 0x26412d80aa81eb) (w 0x380417d40fb8022 0x13446d81d3033e 0x1a5402d8acb1326 0x2f6c07d880b177e)) (q (w 0x205c40784bf01ea 0x2ac07180290782 0x4435e801b1616 0xbda07ac09905c6) (w 0xa145f88327065a 0x100423e81b281f7 0x142c64a86f30b5a 0x25dc4ae86470d9e))) (q (q (w 0x33041c3411f8c6a 0x47c49f8299064e 0x3ec43788651d16 0x1341df88db03a6) (w 0xf0435e805b1596 0x2c2c05580e30052 0xb8c00880990036 0x17607a830d00ba)) (q (w 0x16c56581d30a4d 0x201417186bd01f6 0x4404c83c11106 0x99207ac81b0156) (w 0x74c4f981010112 0x5c446d88d512ee 0x16c5658ec3009a 0x21a414280f504b6)))))))) (q (q (q (q (q (w 0x206c3da88771106 0x1af4294805d100a 0x6c58580e30052 0x4404c80ab0782) (w 0x1504369401185c6 0x158c149401b83a6 0x1760e98ec480b7 0x40a04cc3950965)) (q (w 0xc02740ab835a 0x38e01f804f8022 0x3b7a07ac0030ec5 0x1ae443140fb8022) (w 0x1ec056410190ca 0xfcc03081cd02fe 0xe1a030c01500be 0x1ee36481b9036e))) (q (q (w 0x2b605381230701 0x204383820f0051 0x2c2c21d801f0eee 0x1d743b687790ee2) (w 0x44001877d0ec6 0x3d2040c32301c6 0x17420f40f58022 0xc3b3405d84ca)) (q (w 0x150c3838246823f 0x1db421d877d003e 0xa143bb877901c6 0xc3bc87711616) (w 0x20419180f5023e 0x5a467280cc8007 0x195c1d84081892e 0x14b4417816f0496)))) (q (q (q (w 0x73c03787ff0642 0x19dc42a830b01c2 0xa40718e8d0b62 0x3a2400180fb0102) (w 0x169c5df40819cce 0x8c34a86c1124a 0x1fec070874301e6 0x16c403888550072)) (q (w 0x20471482851d1a 0x3ec001812501c6 0x33607983c280e3 0x37b2070c0e310a9) (w 0xa4746867700de 0x30d207ac07101c2 0x1e2408fc19f0162 0x89474b80e3039e))) (q (q (w 0x14b407085b10cee 0x3ec040800301ea 0x1cca038ce2900e2 0x6740cf892b1676) (w 0x1c47444081902e 0xaac10b40719cce 0x484052824d0602 0x14003800b1b2a)) (q (w 0x1c40278003003e 0x14035804e800b 0x44033400580e2 0xb141818e3e8017) (w 0x38c405870705a6 0x7c092881b102a 0xc0c1128a26809f 0x1c9471f813d096e))))) (q (q (q (q (w 0x2c027812505a6 0x38c002800300e2 0x1f9c4cf820e809f 0x443c187dd081a) (w 0x13c014807101c6 0x205405e881a80d7 0x38c3c5880b1c72 0x67c46685a8817b)) (q (w 0x289c42484bf0a86 0x150c2d440e1909e 0x132c0cf8e6481eb 0x150c3da40fb897e) (w 0x33407d820f0b52 0x10ec14281210736 0x276c0cd817281f7 0x89445e89ef0c7e))) (q (q (w 0xe9c25f86950d1e 0x38421d80fb10fe 0x14038801f017a 0x1ac027802901c6) (w 0x494121404f8006 0x1c4001800b00d7 0x3bb40cc400b809e 0x3bb416440bd8a3e)) (q (w 0x2f4078812113fa 0x12fc1e080b30216 0xa4038804f1036 0x443eb88090016) (w 0xca413040bd8006 0x22f4369863f03a6 0x24dc34a854111aa 0x267c3f68bbf0b52)))) (q (q (q (w 0x443ea87dd081a 0x2c02780e300e2 0x38600280bd050a 0x2ea435f851f0361) (w 0x42c1fa40fb8782 0x37642b482691a82 0x185c1e080e31b86 0x494090851e824b)) (q (w 0x49600180710782 0x27f407d85bb1a81 0xf0408581870a3e 0x384001807101f7) (w 0xca474d412b809e 0x18fc05582c7069a 0x1a5428d88bd1326 0x8945df85a91d2e))) (q (q (w 0x10ec0958111055e 0xc00880e1024a 0x2c014804f0a52 0x2e00280bd050a) (w 0x2045c8823b01e5 0x38c4008817117a 0x13e00887e90242 0x11cc210808903ad)) (q (w 0x12741f28bb301a2 0x162404a83af016e 0x28d403e80291d16 0x13c33a86830d2a) (w 0x1eb4001887b003e 0x443f4884b10de 0x220c071800500e2 0x58016))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1523870),(2,15436562529),(4,98967590600839),(5,12483174497),(7,118210050277488),(8,1523767),(9,98967590600851),(10,195),(11,62265066808017147323080719),(13,127001244278823),(14,8523359645634908962930),(15,126456119214177),(16,819742003801514048),(17,97020761645101568966123549),(18,124836680667673518697365535),(20,1753174),(22,1277980),(23,64987400675173820775186546),(24,14161666199),(27,127008022519922),(28,14429347855),(31,1695927),(32,515036254908655006599934476423),(33,102814673125422),(34,1884256),(35,7158178961150933295150),(38,116561924391106),(40,127006143504498),(41,91284893901607603404111910),(42,1022603459960624828984276213807),(45,61149295034321960945753504327458455586),(46,6775072593529606585026371066912782),(47,1695883),(48,1040445323980357679),(50,6937153601552074652471112371798071),(51,118209714733110),(52,6899798436182070534208),(53,1040449723704795250),(54,1017916332405219374),(55,299616250293804031866558931023),(56,1523827),(59,7637497035402818871318),(60,846779546632380530),(61,1098958582689349746),(62,14429905008),(67,1288072927828500487),(70,119309226369078),(71,130869909614858717284786190),(72,11437499269896189689875),(73,716157013214765191),(76,118761685434439),(78,1441214007528054825),(79,1035927980524789806),(80,1035945575932223627),(81,1042382087327481035551121268758),(82,87420772081710),(84,113809051148334),(86,118211392823431),(87,68457675951880885720917222853313921058),(88,7600707155339020124207),(89,9597501504),(90,12550561904),(91,1585380325042389079),(92,102816283877533),(93,8486434621845811585070),(96,299616250293804014272225075238),(97,62569069195365333864996895),(98,102813934747694),(99,86445833928244161608605727),(100,968358042658750528),(101,86748065148960638346387478),(102,3712052363661472594808757591334926),(105,34456525915544701768908806),(106,7464798344880946989632405809848399),(107,69823362131476081516896302),(108,106695673542748772845740046),(109,1204336),(111,8523220008206661992494),(113,1695930),(115,7932942212246935855218),(116,8486344540505536135214),(117,127006143299630),(118,1042382087327481035551121268761),(119,118210050646062),(121,130872972157190267312922638),(122,299615645461932316531676946479),(124,10552379831124628979743),(125,1040432129908064370),(128,69521130518918395490476079),(129,1360122824748253219),(130,1044962121572868231),(132,127006882013353),(133,15167807602),(134,8486470661086244921458),(139,12323073621712031006734),(140,8523368657784516657302),(143,62265546463900408489230383),(151,977399330331181209),(152,1040434327991672878),(153,1040430481513177223),(154,103669853607938883508887577),(156,118761685459091),(157,127008022716563),(165,106393073004367394854592566),(167,12323352835543146250254),(169,1823976541990764550),(170,2398324453952106733582),(171,500188229320002914771466969114),(181,7464226349789276661827273373458466),(182,12550815901),(186,8523238029752802369582),(187,9262121072),(188,69823841746828046554710062),(189,945821897747324942),(190,87420772114478),(191,13893181582),(192,8523364148136903909526),(193,8782565635006407006921443971874822),(194,842266599142613106),(196,38219483505852614924393946868332634172),(197,69520872489714884996612142),(200,16624574865262352122691598),(201,1841990940500246534),(202,68311761801783068609339406),(203,8338896709049075834994),(212,1342132616232787978),(213,1035946124077359201),(215,247723820377620494),(216,1040438176349503622),(217,3689767695691845009436),(218,873792345753075846),(220,124804368777350),(222,532372854222696859203809828890),(224,873793445264703622),(226,7932942225441410826304),(228,932351785292611718),(230,14832697538),(231,117658415620211),(232,1824012830304206920),(234,86743637538542289527496718),(239,1585380876408856663),(240,465521978768795551508016021619),(241,10847144912192706764806),(242,842273746974556206),(243,1292589724481404966),(245,1837523629186318408),(249,127005875298350),(250,127004801294382),(252,69823362217041175029825670),(253,1035927981128998959),(254,20106906193156853304402915175497547814),(255,8486344547101800710190),(256,1769969634775760968),(258,102816619053134),(259,4665464295147507733390974425366575),(261,562208948047744981385957424722851297607735),(262,1040424983082360878),(264,11611234350),(265,96768433111086),(266,14094147738),(269,127005874454574),(270,97318121644078),(273,1342104577746755594),(274,34155733468823776118898735),(275,34155991682703462462791694),(277,102816619036718),(279,129755929600046),(281,8523413684433464639535),(282,1040428282355720238),(284,968386083359498375),(285,927820695592099855),(289,127008022642802),(290,7933032281490435760271),(295,842273745968218226),(296,86445095576586155345567766),(297,968376733282484270),(299,846779545893888046),(300,124829560836968210466332689),(302,8375664084310824402990),(304,11142342363015744405542),(309,7158178970498057330734),(310,770195809891303471),(311,932338592495231022),(312,255045873156951779398740230154),(313,15089589791726120427526),(314,842264399515279406),(315,8486470650642897723439),(323,11843503302996367433750),(326,8596691689091371565104),(329,61146921975065661993044060364001869858),(335,1022573837773095336522956595222),(336,15168020526),(337,842272097036230702),(338,129757540212782),(339,103669853657478479611355161),(342,411077715827796721407849408258558233034758),(343,10201276503),(344,58639802157850230848151598),(346,102816619585650),(347,968389932053258440),(348,842273746303639598),(349,7489814991473813872654),(350,819754100241612915),(351,127006881923186),(353,13208765039629923311654),(357,711652310518538270),(358,7637825822916910784599),(360,62569069307995462026018862),(361,14430134386),(363,69520134538887691735285807),(364,842273197487636595),(366,58639802027223300256448558),(367,2292159902540046377447467346436130),(368,8486322012607902048303),(370,1040440376916238450),(374,102814471741486),(375,14351814606019314769930),(376,490943492311810092),(378,69520835506133849342664751),(380,102815948423322),(382,576949881779781130929118003315),(387,123617129618052973334986786),(389,100616521916462),(391,15052993577442286829597),(397,56520492093217505175519263),(410,17530678889124769464139782),(411,102816619323506),(415,968361341395017863),(431,56523849616816649693028366),(432,103366643671179),(435,123623216985037856336748558),(440,1585388572990373975),(441,1072086299564922611997169934350),(442,123623216840922668260892686),(443,15053052125886106181711),(444,31133418915283601272807438),(446,1035928529408180358),(450,94018043199622),(454,98968060395688),(455,968358042658750560),(459,1072086300081508007805330931743),(462,100065759207481),(463,15053002578592818323462),(467,1585393527033741392),(475,115462144278682),(477,569514684466311547505743290383),(480,15504007282),(482,13557522589),(484,65289927304984464110731294),(485,7748141471047520346126),(489,842273747646120104),(490,6899911046515666509959),(491,34155733486838173420216342),(492,7416487435122425118868),(494,102816283836462),(496,23878683261842329021177881),(500,6899911046515666370695),(501,118207835979890),(502,13893214378),(504,120960037904523),(511,11437274089914821189654),(515,12618117929805699014681),(516,14094557277),(518,927841585306673206),(519,968390482010366106),(520,819738702582046743),(523,64986662652269243676156042),(529,2454456317570585903229726376779798),(534,69521167673662054769836182),(538,2454456317570733481689763971014678),(547,954878033860771985),(550,1441254689458290734),(551,13577348635934797389872),(552,124258371461166),(554,2332724718724998253256490438705158),(559,166029410197518),(562,7158178972145177116786),(565,14161174642),(566,963886882650996851),(567,3209985700643714883598),(572,124808731189362),(573,34155069282441685553725471),(575,12148154512),(577,127008760848519),(578,963881381267652723),(579,16443367538),(581,15200662114420499423249),(583,11806790008310522642478),(584,12322780866295170981919),(585,118211057238130),(586,1103499570611110003),(589,15168299147),(594,15436898419),(598,124257364779122),(610,7158178972147391709298),(612,1017930077911449794),(613,14362542169),(624,842273746773524594),(625,7933054828628583522439),(641,4169432588351825117201),(642,98967590600871),(648,23757471843),(649,124259109585010),(650,113812473856142),(655,1040455771018674311),(656,127008090284239),(658,995410979054829682),(661,118761685827698),(666,100949106358957323512569887),(669,118211393110130),(674,111063224967282),(677,931039717331005828323848421448),(679,15638249640),(700,120958829617266),(708,1035941171509780551),(709,1062970472500002995),(711,127008761127078),(722,56826413437437135541125235),(732,851283145856974962),(736,118761685311602),(743,14315123789751604543522),(747,3449143),(750,842274297670066290),(751,4169401058206027399182),(752,100616455241785),(753,34230582464975670898278034453320425494),(754,93469629595694),(755,86864707313694),(758,846779546565165170),(762,12550758446),(763,124256962101362),(764,3383583),(768,12214599737),(769,3547423),(771,14647165183078376472610),(773,26576044090),(776,3186983),(779,127005875413106),(780,3186987),(786,3481903),(790,124257096343666),(793,6936818044912748806259),(795,3547447),(799,1441214007528095791),(801,13872496542763753201720),(808,4169432579004432842800),(809,13097638680886774136866),(821,27381350458),(824,2951834876848101343246),(825,3514703),(829,3383639),(832,1679530),(837,1035945575864393792),(840,4169450606599229636687),(843,3252579),(845,711649014735487006),(848,102816619536498),(849,55009334895268109557686286),(850,257522661221303457866307723295),(855,851280397144834163),(867,842273747041992818),(870,80273610948720),(872,1896081971361808440),(873,127558852329586),(874,6899902026121064046707),(879,102816619257970),(880,6899902032168378056819),(882,11437373169657520111647),(887,990910679707304050),(900,1035894442332856384),(903,1017931725836279922),(906,711652308370792478),(914,118761685434482),(922,950359589014364275),(926,1445717610041311280),(927,91277921235013572783104045),(960,12618036865563303231567),(966,80273610948672),(968,102815478431790),(976,80273610948704),(983,113254932553775),(1078,604181234260745436961408819247),(1101,3383655),(1109,126451421356128),(1110,126454038577241),(1111,69518842983037269615321177),(1118,3547457),(1120,2941215),(1121,2398328957551734112270),(1124,3449209),(1126,13825605713),(1130,3383599),(1131,3247018815222519611406),(1133,127008761258150),(1134,4464634536726706651192),(1140,299615645646426784365235789894),(1144,6973639411135840378894),(1160,833266547921461360),(1165,11142297321521979711530),(1167,3023151),(1170,1441214007528063023),(1171,1734183115005848895502),(1186,1288077325875011598),(1187,1771099123350428139534),(1190,4169256925423617753102),(1191,1771099121151404851214),(1193,2398346971950243561486),(1198,3514721),(1201,3481935),(1202,24181431311148993462222862),(1211,3383607),(1212,36574286156372784414244886),(1215,11843201539279130247199),(1217,23878351220449002249248790),(1218,3449175),(1225,3547439),(1231,117659958714422),(1241,102815008735374),(1245,927828391099752463),(1252,2398346971951317434382),(1254,3383631),(1258,97318390079534),(1264,13208413754460270542886),(1265,2398328957551734079502),(1266,116560246309013),(1270,842274297670213779),(1271,3481969),(1277,1441187618644942865),(1278,7158160946752088260742),(1279,968387732895285383),(1284,963870386419859479),(1285,13872496542212319518776),(1288,2398346971951317467150),(1289,846820507706706249576388157522),(1291,83567246254135),(1292,1720459),(1295,13208332681418425950255),(1297,15167873163),(1299,69520835371000020790157359),(1300,13893157006),(1306,1585333595798102089),(1307,819742001720664094),(1314,120960373448851),(1318,15168135341),(1320,102816283967647),(1323,14094557338),(1328,10201014327),(1333,3449191),(1340,747680009636225049),(1349,1771099123350428106766),(1350,2914801762269296582678),(1355,1679514),(1358,13960339654),(1362,3247018815222519644182),(1364,56523849616824347482513439),(1367,2066283061724846407694),(1371,34155733486843123370377230),(1373,3579064711049407315982),(1381,1851597),(1386,13577312604388730871887),(1390,14765670539),(1392,100616656593031),(1400,927828392173494287),(1401,1288072927291629590),(1407,113813011087441),(1408,114363102478471),(1411,34156139369260888311283782),(1413,127004197142558),(1414,1585329197751697487),(1420,4169450606599229603919),(1422,1288077325875011610),(1425,36574175471422335386845231),(1428,100617193595030),(1435,14765670605),(1451,1585333595798167632),(1467,13960339591),(1472,120959836577951),(1473,127243907144476693860114454),(1480,9664077871),(1483,14764630091),(1488,4169432579004432842799),(1492,14765252747),(1503,1585329197751664719),(1504,102816283877515),(1508,127007485706375),(1512,14765482123),(1517,12215058489),(1518,1040450275608289415),(1519,118761685377159),(1523,842273746773524627),(1525,11142189240628413808657),(1528,34154552733074675485499430),(1529,103366643761311),(1535,571996609764109550677863374870),(1538,1441218405574606903),(1548,118210990121095),(1549,122105197422654854925770786),(1552,102816485294234),(1555,12550750365),(1557,31133418919791602235465802),(1562,87421443268750),(1574,2066283055127776673814),(1577,927828391167139870),(1578,12618009843414642122777),(1580,1950152650117210126),(1581,118208171499662),(1583,873796744135131270),(1586,8486470663288824971398),(1594,119309428031632),(1599,7261672152790878712977948169396254),(1600,1441251946517766192),(1602,15168299178),(1605,11031603344631304355874),(1608,34155733468823774910734358),(1612,127008760782983),(1615,4169256927622641041422),(1617,118210788769881),(1620,1040450275608043655),(1622,13556883499),(1624,1040432681274515591),(1625,1035927976296177703),(1628,34155954870290006558785615),(1643,3209985700644520189966),(1644,12322934001327489499150),(1647,927828388952268815),(1660,111063292403859),(1668,932332544376094855),(1677,1035927977369919527),(1685,118211795763354),(1686,111229661834623443360555056),(1696,15839543435),(1701,5313130711024602046502),(1707,7600878300365559554063),(1714,101167351849095),(1721,436896997912944662),(1728,23878351220449002249248793),(1729,6715326496793754263686),(1730,7600770212331275804806),(1731,7932924208287813410846),(1732,124806650757288),(1747,7158160953350030549130),(1748,12987219458760962072606),(1751,103366957998188231465033759),(1756,10551929466763308425241),(1760,62265509232592255197560846),(1761,69823804974949733793865862),(1762,968375087236694151),(1764,8486430102296889712670),(1767,102816485359770),(1769,1585386373430124623),(1773,8486430115490425069607),(1775,6973549339143292837902),(1784,1035927977906790439),(1786,34155733428288628411514894),(1793,2271889873847502041422045460684834),(1794,91281500151093737711550502),(1796,34156139261164601313984526),(1798,1441187618644992029),(1800,26296534905579585715617823),(1802,927844337978490958),(1804,96768432914478),(1807,927841584031473721),(1810,98967590600816),(1814,1585380328733417564),(1820,113256207884352),(1830,34155733468823776722804767),(1836,1855545175863590960),(1838,1040455771018895529),(1844,299615645461887276137289482254),(1852,7158178974346951868550),(1855,1040455771018821678),(1857,1040432681274703918),(1861,14362214489),(1871,968361341193633856),(1878,58639839069354975732777094),(1881,100066161795102),(1882,827014072463315075702471385119),(1885,819738700904136727),(1889,113261912113209),(1891,12214730809),(1904,1035941174193946680),(1908,126456119214144),(1909,299615645461855750389538013198),(1918,103366643630126),(1921,13577312604387119996975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576148 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x13e008806b0fd1 0x1b3471285691a81 0xf0428f8dc30c5a 0x36c00887e901c6) (w 0xc0388005009e 0x15a428240818016 0x7430b8d411b86 0x48436680898782)) (q (w 0x1c4002804f0102 0x4400587e901b6 0x114002c0e30006 0x4407d87e08017) (w 0x46c04487a0809f 0x2c035804f0242 0x1c400280110fc2 0x1412001c0e30006))) (q (q (w 0x74460d400583da 0x4619280028017 0xc3c301803906e9 0x1a4426686c10d16) (w 0x1e2c58c8ad5160e 0x1d14384880b1022 0x1d9c40d880f0fae 0x309c1f283f3102e)) (q (w 0x129415285610ac6 0x3962027c0030bea 0x14bc514889b1c72 0x14440e9803b04f2) (w 0x150c2f28e1903fe 0x203c40a80b30d2e 0x17d430588171036 0xee02780110006)))) (q (q (q (w 0x1adc34584b704b1 0x9e42ba82270a06 0x202c71c86fb00ea 0x9bc13a87910426) (w 0x20542a1801f0616 0x8ac3b3881b101e 0xee00185f50076 0x15bc2cd859905bd)) (q (w 0x23244f786431a5a 0x11342a1864b0c9a 0x213c3cb88451086 0xa942b18e1f1096) (w 0x3362027c003094a 0xe6c4e680290072 0x150c56a8b070d6e 0x9e401c88c280d7))) (q (q (w 0xc6c0a0826b0052 0x2d43bc8ec70dc2 0x1c600185f50fd2 0x1074321859906ed) (w 0x17e44e688c906ea 0xa4323864b0072 0x1d3c300831b089a 0x1f843b8885f0f3e)) (q (w 0x3e2035c00300d6 0xe4360885d0c06 0x10ec13c83cb0ae6 0x1df4434826b09ca) (w 0x13c03587ed01d2 0x15841f283f300e2 0x129461382a50ac6 0x13e001803b0bea))))) (q (q (q (q (w 0xc34035c0230899 0x212443180818eaa 0x13c3f3887f10d6 0x158461383f300e2) (w 0xc01d85f5094a 0x114405481b8809f 0x2ec1f9818b0a8a 0x7fa038c0030bea)) (q (w 0x17e41ba825300ea 0x113418d86471082 0x1f743b687970e96 0x1c600180711d86) (w 0xe6c25b852b0051 0x150c4748b19072a 0x3b1c18d88588113 0xc3f4800f0ef2))) (q (q (w 0xc34035802c812b 0x30aa035c00300ce 0xf940358029097e 0x10ec2b1851d045e) (w 0x3e2035c0030112 0x74c014839b03ce 0x3140a085e5037a 0x1ac3f680e90efa)) (q (w 0xc04a85f5184e 0x21fc435808080d7 0x254022806b0fce 0x19ac34b851100e2) (w 0xec2fa8c270c16 0x13e0088003009e 0x123c176830307d1 0x1b0402288bd003e)))) (q (q (q (w 0x158c150822b089e 0x1ae00184a5054a 0x218c424843b1c11 0x1d4062827900d6) (w 0x1e4410983e507e6 0xa9403685610ac6 0x8ac01d85f5094a 0x16e201dc003009e)) (q (w 0xec2f681e5056a 0xee00185f5009e 0x13f410a85550b15 0x5641ae83c502da) (w 0xaa4001404f8006 0x1b61ab800280d7 0xa038c2370005 0x119400140818bea))) (q (q (w 0x2560b380028113 0xa054c1650005 0x58c00140ab82b2 0x2ee0af8002816b) (w 0xa05ec33b0005 0xd0c00140c582b6 0x3861a2800281a3 0xa071c3410005)) (q (w 0xd1c00140e986ba 0x3ee008822281f3 0xa092c2b50005 0xd6c001412b8566) (w 0x4de19c8002825b 0xa09ec9ed0005 0x13840014143898a 0x5265e88002828f)))))) (q (q (q (q (q (w 0x19aa0a6c0110c15 0x151400141518022 0x56e117800282b3 0xa0aeca450005) (w 0x2fcc001415f830a 0x58e2d2800282c3 0xa0b2c7910005 0x2f9c0014167984e)) (q (w 0x5b61e9800282d3 0xa0b7c3d50005 0x44029417199f2 0x5ce1f4800280a7) (w 0xa0c2cdcf0005 0x12b4001418784ae 0x66e12e80028317 0xa0cec3370005))) (q (q (w 0x15e400141a184d6 0x6f60088334836f 0x34a0dfce150005 0x9dc00140d38022) (w 0x75e1f880028387 0xa0eecead0005 0x18cc00141e58d8e 0x7a677e800283cf)) (q (w 0xa0f6cbc10005 0xa8c00141f187ba 0x8265c0800283ff 0xa107c22b0005) (w 0xac40014215854a 0x88636a8002842f 0xa111c3610005 0x29340014205840a)))) (q (q (q (w 0x8a615c8002844f 0xa115c24f0005 0x2e4001422d8dc2 0x8be1af80028173) (w 0xa118c011054d 0xb6400142379552 0x9263878002848f 0xa125c2d70005)) (q (w 0xb74001405180a2 0x93e36f8002849b 0xa023c0470005 0x4c400141c5838a) (w 0x5e60bc80028263 0xa129cc210005 0x294400142578d42 0x96e2ee800284b3))) (q (q (w 0xa0d4c0110351 0x3bc00140e781ce 0x5d60ba800281df 0xa06bc0d70005) (w 0x3ac001406980d2 0x97673c800281d7 0xa134c9b30005 0x10c001426b878a)) (q (w 0x4600881828087 0xa0c1c2f90005 0x1e4001400f801e 0x946128800280f3) (w 0xa0f0c1e10005 0x36bc4274003882e 0x267c25f877d10fe 0x6ca137c0291426))))) (q (q (q (q (w 0x2efa0d9c1eb04e6 0x4b40c340d581aa 0x16f40f440138026 0xec25280b5042a) (w 0x9340528042830f 0xec0c380b5013e 0x61e1188406813f 0xec114801f0089)) (q (w 0x5f412e403b813e 0x10e02181f1014a 0x3b0a04fcda70331 0x18dc3728011010e) (w 0x19440d4011820e 0x8744ea816c80cb 0x205c6028882810f 0x8740d240a58fd2))) (q (q (w 0xec0748013046a 0x204116825303d2 0xda2009c03b01d6 0xc3423740e992fe) (w 0x11ac29281b682fb 0x2a40d8803a836f 0xa5a0f4c013012a 0x4c0d082470212)) (q (w 0x7d42f280350262 0x3ac0f4803b0102 0x397474140138076 0x4260f98e7f0b1e) (w 0x317c03185bd02b5 0x36240cd8b291aca 0x21c23f80d104aa 0x59404081790426)))) (q (q (q (w 0xec00981f30212 0x2334146853c80c7 0x361417f80350606 0x4ac1688063042e) (w 0x84c0bc8279010e 0x7cc10d808102ca 0xec0098109041e 0x3bc12380d68027)) (q (w 0xd601d80130102 0xd40af81ff0361 0x4c01d8081041a 0x18e0ba80ea806b) (w 0x4c01d80350396 0x84410681c0806b 0x4c06280bb0076 0xec01a80630103))) (q (q (w 0x20402140358026 0xd400980ef01ae 0x11c0fc40438076 0x37c0a384190452) (w 0xd40f98043040a 0x4e01d801301de 0xd62428c1904d9 0x26ec66f8189109d)) (q (w 0xee083894504a2 0x1d9a021cc19056d 0x22f4301863f0076 0xee014826f0d06) (w 0x10e233804304d9 0x1f9c4cf8cb90fb9 0x8201dc0290076 0xec01c8043193e))))))) (q (q (q (q (q (q (w 0x156427483f308a6 0x12942de85bf008a 0x87c1a48a9700e2 0xe413340218026) (w 0x191c07488d50052 0x346c05288171d8e 0xd2401087790fd2 0x2ada010c21f0026)) (q (w 0x160463f84bf0116 0x38141378df11bb6 0x1a244c9867b1136 0xa402280b70d2a) (w 0x5741f284f118ca 0x374003817114ae 0x4c07182bd0e6a 0x1d9a01dc021043e))) (q (q (w 0xa466f868b0d46 0x36c15e80e2808f 0xeea010c0210076 0xa1413082631236) (w 0x4bc04c89e08077 0x188c390802914d6 0x381407880f7020e 0x1f5c66f81db124e)) (q (w 0x4c3b388151036 0x22c39a817a80c7 0xd24761830d01c2 0x2354323863f124a) (w 0x2062528c850076 0x11ec50886c102d5 0x1fb43ee8d57072e 0x2043c187e30fce)))) (q (q (q (w 0x20614284a5190a 0x1df451b81db03f9 0xa1404087770ec6 0x4c642868100c6) (w 0x292040c4a50042 0x78446a83490c8e 0x346c06d8af104ce 0x840098c850102)) (q (w 0x10ec7754081894a 0x4bc259880f072a 0x260c390802901e2 0x1f5c0ed8d810d4a) (w 0x19c2043c5430026 0x3e202cc05900ae 0x202c40783cb0e6a 0x4c642876719be))) (q (q (w 0x218a04cc4a50042 0x15c0de886b0046 0x376c0ed81d901fa 0x24944a689e31186) (w 0x4c14281ad061a 0x27241a481e68047 0x129464280231be2 0x3842052c013050a)) (q (w 0x22c01480bb9d86 0x3214052803904be 0xa1404084a50042 0x112052c0130132) (w 0x150c3608575081a 0x1f9c3f68d5706e6 0x8464280a50fc6 0xa1404081ad094a))))) (q (q (q (q (w 0x302022c0130132 0x1d8c3be8a3703b6 0x4c04c80450eee 0x11406d822c808b) (w 0x322c02940218042 0x226c50f4045847e 0x24945f886470b06 0x322c0d4405383b6)) (q (w 0xc1417340818482 0x5ac3f64099853a 0x242052c7e30f06 0x3214011409181fa) (w 0x191c46a8263043e 0x21fc40a830d124a 0x2122060c87b0026 0x4c03a808b0a2a))) (q (q (w 0x2052060c7770182 0x4c060887b050a 0x12cc161881a8183 0x34640b8721025e) (w 0xfcc1d18aff0329 0xb541ec84b281af 0xd2036c06d01c2 0x1c40bd84670086)) (q (w 0x4bc06b8e1f00da 0xc0c18688830e6e 0x34ac02680d106da 0x41c53586470052) (w 0x188c46a80f101ee 0x76c54b8265129e 0x2ec40540358026 0xe404585150052)))) (q (q (q (w 0x76c252803500ea 0x3acc4a640358026 0x10e00981db0ece 0x3acc029406d8ef2) (w 0x14540148dc90ece 0x1de403680750072 0x840608013006a 0x103c0144035894a)) (q (w 0x203c0618447153a 0x1b61f984eb09f2 0x3ec02c8e39101d 0x186c036880b00c6) (w 0x2044140827d0c0e 0x2a5c16088170f16 0xe1202cc0131722 0x18e642849b09c6))) (q (q (w 0xeac01e80bf07c5 0x1354024804b0d9a 0x260c39980f105de 0x134031884b07c2) (w 0x3b1c0be80291a56 0x36c2e7854f1106 0x9fc13d87ad10de 0x7ec1608059050a)) (q (w 0x2a5c06081db038e 0x1eba01ec0131722 0xf403a808b0a2a 0xd400984a50042) (w 0xd600980350bce 0x33c0a2835304e1 0x251c5088a8b0e82 0x32141f9821f04d6)))))) (q (q (q (q (q (w 0x10343f0403d8fc6 0x1fa43f685430aea 0x2724052894c8093 0x23c3608049007a) (w 0xf63f487e30582 0x4c03a85151aad 0x4c01e87d68093 0x16414287d680b3)) (q (w 0x1f9c3b187e90092 0x4c01084a5006a 0x32144ff826c8043 0xd651180a907e6) (w 0x99c01a81db074d 0x2e443128689012e 0x6344a385ff0bf2 0x2ddc218821f0282))) (q (q (w 0x2540548c8504da 0xe540ab40358026 0xe4514817f0052 0x12941f9803500ea) (w 0x16c2ad40358282 0x87c011830506a6 0xec492863f050a 0x4c43d88150eaa)) (q (w 0x191c2ff862513de 0xa142c440238bf2 0x9942c280470946 0x6bc01181db0322) (w 0x129401a80ab0026 0x18942fe8985020e 0x5040148b1d0bfe 0x244156403b8042)))) (q (q (q (w 0x18fc142809d0132 0x337c6ed88450f2e 0xec045808515e2 0x17e42eb86250c8e) (w 0xa458e85fd0bfe 0x8401a81410026 0x3c409784b08077 0x3b1c1f08c4d0e66)) (q (w 0x2982024c013102e 0x206c3c680870472 0x12441ca8049050a 0x15841f284e50f5e) (w 0x76c1328267043e 0x18944b1845f0046 0xec01c818d0bfe 0x2ac0a080131596))) (q (q (w 0x8401a80950152 0x11431f4023894a 0xd6142809d04c2 0x158c48d891f0ae5) (w 0x2ddc2ac821f0862 0x1cf201dc3f3190a 0xa1413080350102 0x257435b80d4808b)) (q (w 0x11431388d50ce6 0xc24182877118a6 0x20c0148dc900a6 0xec3b680430072) (w 0x25434d8779050a 0x1ddc0ed87670152 0x4c011875d0ee6 0x8ba011c021094a))))) (q (q (q (q (w 0x1f9c252803d057a 0xee00987e9050a 0xa43f082cd0fd9 0xec03a80391aae) (w 0x8c3b180a90fae 0x1e2a010c0210026 0x36a2011c1ad0206 0x2b741e4403b896e)) (q (w 0xea425481cd076e 0x3c45c185410a7a 0x2574325803b0232 0x4c3b389250c9e) (w 0x1dc46298b56807b 0x1a0401e876f0087 0x23544ae8263043e 0x2534323864f03a6))) (q (q (w 0xa14759877d124a 0x4c01087670ef2 0x273402e403d8eda 0x2e84323854111aa) (w 0x3c0a022c285124a 0x23544f78263195a 0x12614286470c9a 0x1bc40248eb313f5)) (q (w 0x2ddc5148431012e 0xf41f980610766 0x1de401087670026 0x193c4ae8042807b) (w 0x1d9c759877d124a 0x4c3bc80390ede 0x2f240304043807a 0xf403a80430093)))) (q (q (q (w 0x157201ec0210026 0x602021c3f900e2 0x165c3684053952e 0x6342e484b70bfa) (w 0x1b340a081371952 0x13ec0eb8a970d02 0x1ccc06d81810ace 0x16e340818080b3)) (q (w 0x11ec21d821f0e56 0x3c407b8059008a 0xf3c70140598026 0xa744648b830b5a) (w 0x2abc2fe82850afa 0x1640c781af13c6 0x16a02cc0130a52 0x278c10f873701e2))) (q (q (w 0x220c142847b02aa 0x8da02cc01300b2 0x16e54b8681017a 0x12c11f80810525) (w 0x3c40d88a8b12a6 0x4bc0c08ca90272 0x21dc1b986c100b6 0xc1450b82850f6a)) (q (w 0x164763830d0612 0x14a02cc0130a52 0x3704393814101e2 0x1ebc76181551186) (w 0x8401e801300b2 0x16ac2618e0280b3 0x15f414e88830b5a 0x41c66b89e3124a)))))))) (q (q (q (q (q (q (q (w 0x17e432385fd1192 0x2bc4344063928a 0xa1431f8a8b047e 0x18c70f8ec7061a) (w 0x25140d785f90c8e 0x14a402c8029020e 0x166009803d0042 0x32a440786891ba5)) (q (w 0x2540c681b10bf2 0x1c8402981410152 0x18e40b80f101ee 0x74c2a0856d1d69) (w 0x7aa036c9831706 0x37d451a84c707fa 0xc1c40783d71922 0x1e2c009827d00da))) (q (q (w 0x17f440d88171022 0x17e434485ff12c6 0x10ec407406d831e 0x17f45c1854100ba) (w 0x63c2ff89630c4a 0x176010803d0026 0x5242788b0d101d 0x17453081810192)) (q (w 0x1b4545821f0d02 0x18c0c785f90d12 0x205c4058013007a 0x17601080591036) (w 0x1a244078e3916ad 0x17401489450bf2 0x16601e80591036 0x41c05184bf1085)))) (q (q (q (w 0xe41b680290c96 0x337c3d7884f1d86 0x4c01e80590116 0x16603a8048807b) (w 0x12413580970349 0x8401e83f300c2 0x12c07d403d8026 0x4e42e781b10c32)) (q (w 0xe74189823f1952 0x278c4a98a8b0406 0x16c08c80f1151a 0x3ea024c013050a) (w 0x184430c81e30002 0x80c189823f0b9e 0x2a344f189531516 0x78c0dd80fa8003))) (q (q (w 0x15c0a986150c3a 0xa1423d894d1186 0xa40a587e08097 0xa141b986950092) (w 0x1f8c3c1808d0fd2 0x4c3ee87ed0fae 0x843b180131aae 0x77c3f04049807a)) (q (w 0x4c14283730d2a 0x1f5c3f187830ec6 0x12429080290fda 0x1fa401e808d0042) (w 0x4c0248059007a 0x13c40a440218042 0x2f7406c81b1161a 0xf61e584670876))))) (q (q (q (q (w 0x137413983bf073d 0x9ac0298023005a 0x9c1f281411326 0x177c7268abb0d2a) (w 0x12dc2538c91177e 0x10ec1e5845d007a 0x9e01485290026 0xf60a485bb0085)) (q (w 0x49c5ee82fd0209 0x10e095825d03ee 0x8bc4058027101d 0xa403e80390086) (w 0x5c2013c03d0026 0x50427584850b7e 0x22c7268abb07ca 0x32c412e40498876))) (q (q (w 0x206c02282370606 0x10ec02484bf0996 0x12624b80130116 0xc0c18b8cb10e4d) (w 0x6cc46140539016 0x110422180531416 0x1b6400c80b716ae 0x8bc047825d0d2a)) (q (w 0x1ebc4058797108a 0x15e42784bf0026 0x2a92027c04f02cd 0x1154139819301fe) (w 0x13d4279844303d6 0x16625f80b716ae 0x14c1a481bf03b9 0x1a5445e89250c7e)))) (q (q (q (w 0x15c03f808500b2 0x21143cb880b109e 0x13c01680130092 0xbfc181804a8093) (w 0x640fb80f101fe 0x8bc142825d0002 0x26ec407886910be 0x4c02488430f3e)) (q (w 0x9c01e852905c6 0x178446140018042 0x166c46b8c1b01e2 0x17f4464854b0af6) (w 0x7441b382730d56 0x13d4279830f0402 0x21bc29480b7146a 0x220c40b884b0f5a))) (q (q (w 0x24442ab81828093 0x1ccc28f82ff090a 0x6346dc80f10282 0x12434a860315e6) (w 0x2194745801903ee 0x36c0bb8af11096 0x4c01384970002 0x84027802d007a)) (q (w 0x1140218d868003 0x1dc46298039007a 0x843b3876d0026 0x1a6a013c0010ef2) (w 0xc0c38a8cb1027a 0x1df425f8225007a 0x1d9c3bc876d0ee2 0x8400080270ede)))))) (q (q (q (q (q (w 0x5bc53c40018026 0x306477087210606 0x6ac1e5845d009a 0x202c40d880f003e) (w 0xdf457081a2804f 0x5b4009804f0386 0x2b2c1138027045e 0x42528039007a)) (q (w 0x8403e80210026 0xb625f806e804f 0x202c40d880f101a 0x21a2021c815102e) (w 0x13e443640458202 0x1141e5849508da 0xe34570808b0996 0x8dc035812b04ba))) (q (q (w 0x4c01e84a5044e 0x2c8c1818172808b 0x289c00f84bf022a 0x2124421884f1082) (w 0x12941138013008a 0xdc45cb401f8086 0x1a0c34a85350f02 0xc4c70640458cea)) (q (w 0x12460d83968093 0x63407f814502a6 0x11445e860315e6 0x21ec3ab81770032) (w 0x212c44188591d16 0x7c43787ad15e2 0x4c027803d0086 0x7e01380010042)))) (q (q (q (w 0x1a541ca8ca3177d 0x1a6c09380f3019a 0x1d9c14281c30072 0x1dbc016877c804f) (w 0x4c010803d004e 0x1de43b680010eee 0x7c3b8801f18a6 0x382000c021007e)) (q (w 0x6d4116401f8aae 0x2c462f81988043 0x23c407140278026 0x30d40d3402d84b2) (w 0x9c05880210172 0x205a013c0130002 0x1d4016403f80d2 0xc452b404381ca))) (q (q (w 0x88401040319a12 0x119c21640458002 0x12e000811d0276 0x3aec5ed829f11b9) (w 0x12fc3448027033e 0x1f5c71c881b16ae 0x9e0068001101e 0x213c3ee88c90415)) (q (w 0x320411286470c96 0x13614282af17b6 0x1caa006c00d023d 0x192c43487e101da) (w 0xa141578c81009a 0x400680db004e 0x12c01440278026 0x108a013c045004e))))) (q (q (q (q (w 0x43c01484cb17b6 0x1a40cc80f10246 0x203c3eb8e391036 0x4fa022c007102e) (w 0x4bc35789e502c6 0x34ac016802b034e 0xe40cc804f152e 0x40098123067e)) (q (w 0x122c380402b800e 0x98c4b288d5109e 0x43c466819900ea 0x114142804d033e) (w 0x3c415780a28097 0x1d43828199033e 0x192c46a826317d6 0x18043f089250c8e))) (q (q (w 0xf94025884310d2 0xa140158029090a 0x8b410f80450026 0x12e0008027000e) (w 0x4c19f8b910055 0xae0008027008a 0x13cc64080490015 0x35cc21a828709ea)) (q (w 0x1eb443784110e66 0x8ec4b2400b9106 0x2c0cf8b91119a 0x3a2c1f2804f0eae) (w 0x3b1c0158029090a 0x87c025884b10ca 0x1140038013045a 0x316a005c001004e)))) (q (q (q (w 0x17c0108e9f048a 0x3162013c00b0002 0x26c34a82591722 0x14540ef80e500ea) (w 0x84000801314ae 0x9c014800b00be 0x1452013c80f1036 0x40098a570086)) (q (w 0x17c01080db050a 0xc400580270026 0x405a80010016 0x61409680048017) (w 0x9740ee811b02d2 0x40e281cf13fa 0xb2002c00b1dd2 0x4c01c803d04ba))) (q (q (w 0x1d404f40218002 0x73c12e802d04b2 0x8600080130042 0xa1406d803d0d99) (w 0x1400580130042 0x37140278c74800b 0x2102010c03317be 0x1074285884f097e)) (q (w 0x582013c6750d2a 0x18fc1318349043e 0x53a015c8bd1326 0xf940158675004e) (w 0x34240038021090a 0x4840cc80750126 0x342404988cd1722 0x1c0908199007e))))))) (q (q (q (q (q (q (w 0x3a2c15d8484804f 0x233403a80070042 0x24c01388651096 0x140908d090332) (w 0x2d400580010026 0xffc39340018002 0x6dc00f40059bb6 0x28640948c5f0492)) (q (w 0x4169849307d6 0x90c1248128800f 0x9401d400b8782 0x17040a880f1000a) (w 0xa1400083eb00ce 0x257401189770026 0x2494323864f11aa 0x4c00380371dc2))) (q (q (w 0x16000800f17b6 0x2c6c182d318c9 0x2122002c0050002 0x144402a8777004a) (w 0x19c0a681510d2e 0x8c000801305a6 0xa14492864711aa 0x3c00280371dc2)) (q (w 0x160098bdb0002 0x180c0088d57031d 0x74c1ca84a10d06 0xf04585801d0466) (w 0x1e01480010026 0x2bc43f48d1b08dd 0xb8451382250ef2 0x213a005cbdb1dc2)))) (q (q (q (w 0x180c3678af30b5e 0xe5425086830cf6 0x7bc36982bf0a82 0x1c0c582270012) (w 0x132c00583c11616 0x4c00280291412 0x147a002cbdb0002 0x14408581b10906)) (q (w 0x96a003c0010782 0x2e7748ee10606 0x463b882cb0449 0x230c10f814103c9) (w 0x814008808b08f6 0x4600982850002 0x92c03c808b1bbd 0xa1400883030e2a))) (q (q (w 0x4600082050026 0x1ccc42c837910f5 0x3c3bc8af110ca 0x814009800b0022) (w 0x1600280070002 0x1c8440a813500c9 0xfac50c8e9e8017 0x400280b505a6)) (q (w 0xbac00d85ae8023 0x1a0c33d86370d9e 0xf045ff839518aa 0x2f6c40d800b0982) (w 0x203c00880291d76 0x1f5c39080130002 0x4605a822a8017 0x2d412c8da70455))))) (q (q (q (q (w 0x140f68001024a 0x4005801b824a 0x7627882088017 0x286409183850005) (w 0x2d416980e707d6 0x3e403a88f08007 0x7e009819901c6 0x8600080030009)) (q (w 0x22bc178873f0fd9 0x19444568477079e 0x38b421d82251a5a 0x27bc32388d5050a) (w 0x2494327895d0c9a 0xe00080028047 0x6c464c848304d1 0x41e080510216))) (q (q (w 0x16240c38882804b 0x289c01187e90e66 0x9400982e10002 0xa45ed800b000a) (w 0x16000801b0042 0x14005c0010a75 0x2cc06580c68037 0x1c843eb880f0982)) (q (w 0x81450480290ece 0x8600080050832 0xe9446d81330465 0x17dc28982270992) (w 0x106410280130782 0x114c20440238002 0x19ec4ae849f0a0e 0x9e01486470c9e)))) (q (q (q (w 0x24943bc80771105 0x282401482e1004e 0xecc17240278996 0x126c1138089071a) (w 0x41e080230316 0x845ed80268047 0x420c82050026 0x8600d80050046)) (q (w 0x12013c0b30a29 0x2d401340318046 0x29c0e440278002 0x2d41f9851502b2) (w 0x6c019c0a10002 0x1600280310042 0x6e6f880771965 0xe3c27885e30d35))) (q (q (w 0xa144a7402181e2 0x203c65989bb10ca 0x22c6ed40318ee2 0x287a01bce1113c6) (w 0x162443d89451182 0xf2a01cc77915e2 0x337c405804708a6 0xc14329403b8026)) (q (w 0x2a344c18511047a 0x41c4a281d5124e 0x212c68d886f0072 0x1de440b8af10f5a) (w 0x1bba01cc0130002 0x4c39285c10042 0x41698a19000a 0xc346f88a8c8043)))))) (q (q (q (q (q (w 0xec14280371d86 0xa400981070062 0x191c18280348063 0x17fc2fc8c4d0c4a) (w 0x21dc3da88830282 0x1dc06180c71036 0x34a01ac1070026 0x25e400c82cf00fe)) (q (w 0x3a42378bf1189a 0x21a443288ab0f42 0x6c01a880f0c02 0x56402f8013020e) (w 0x2c014800107e6 0x1df425f8b228033 0x3acc3b887770ef2 0x1040d2401b8ece))) (q (q (w 0x1b4c46d82190896 0x1cc0048c9903de 0x89c565818b0362 0x41e080510216) (w 0x13ec59b4035809e 0x3c0868021025e 0x3e002800105a6 0x8601480310071)) (q (w 0x355c142840d1cd1 0x1fb43f487dd0fce 0x6a018c7d70fc2 0x3c01480310042) (w 0x3d2007c013006a 0x1fa43f3899f0862 0x2c043eb87e10fda 0x121c00d807b0032)))) (q (q (q (w 0x2c0ac80290046 0x4c00783f300be 0xc74004400b8002 0x1c1be825b15c2) (w 0x93c002800104ae 0x1e000800b033a 0x2640b85431a95 0x45c28483e50039)) (q (w 0xa1401586750d2a 0x3e01280068017 0x66003819f0009 0x206c40581db0011) (w 0x1a004c7d7102a 0x22401640038006 0x3405a8001002e 0x157a006c013000a))) (q (q (w 0x2ea403884790b8e 0x7b41118a1907f2 0x1a545ab884e802f 0x9a403a802b0016) (w 0x4c00b800d021e 0x2e4400380050002 0xa417a8009119a 0x3c00c80130006)) (q (w 0x23340018029040e 0x3c00980191722 0x2601380068007 0x50c0dc80c5003d) (w 0x2b401783ed00e2 0x140008113032e 0x645c880090066 0x1c00780130006))))) (w 0xc08880108007 0x540028001000e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h55 h59 h61 h80 h95 h109 h117 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576148 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4061 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,Z970,(R u34 Z1916 34),Z3465⟩,⟨⟨Z315,(R Z4162 u120 120),Z315,Z315⟩,Z1189,(R u34 Z2137 34),Z3722⟩,⟨Z528,(R (R Z1393 u95 95) u123 123),(R u126 Z2375 126),Z3906⟩,⟨(R u80 Z709 80),(R u34 Z1723 34),(R u61 Z2929 61),Z3982⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4081,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1025,(R (R Z1984 u47 47) u55 55),Z3536⟩,⟨Z341,Z1248,(R (R Z2195 u47 47) u59 59),Z3784⟩,⟨Z555,(R (R Z1442 u96 96) u124 124),(R u98 (R u82 Z2577 82) 98),(R Z3925 u96 96)⟩,⟨(R u80 Z814 80),Z1770,(R u126 Z2998 126),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z172,Z4103,Z172,Z172⟩,(R u18 Z1083 18),Z2025,Z3596⟩,⟨(R u80 Z393 80),Z1288,Z2230,Z3832⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),Z2647,Z3944⟩,⟨(R u82 Z902 82),(R u34 Z1800 34),(R u126 Z3220 126),Z4021⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4134 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1151 u31 31) u55 55),(R u109 Z2096 109),Z3644⟩,⟨(R u65 Z449 65),(R u82 Z1334 82),(R u109 Z2309 109),Z3869⟩,⟨(R u109 Z659 109),(R u126 Z1546 126),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3963⟩,⟨Z940,(R u98 Z1841 98),Z3353,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4066 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z982 18),(R u34 Z1923 34),Z3491⟩,⟨Z319,Z1196,(R u98 Z2152 98),Z3758⟩,⟨Z539,Z1399,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3911⟩,⟨Z735,(R u98 Z1735 98),Z2946,Z3986⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4087,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u117 Z1053 117),(R Z2006 u111 111),Z3543⟩,⟨Z345,Z1262,Z2211,Z3792⟩,⟨Z559,(R u61 Z1456 61),Z2594,Z3929⟩,⟨Z830,Z1780,(R (R Z3092 u59 59) u64 64),Z4005⟩⟩,⟨⟨⟨Z185,Z4108,Z185,Z185⟩,(R u18 Z1094 18),Z2044,Z3615⟩,⟨(R u1 Z411 1),(R u18 Z1302 18),Z2236,Z3848⟩,⟨Z630,Z1500,Z2665,Z3948⟩,⟨(R u82 Z909 82),(R u34 Z1810 34),(R u126 (R Z3228 u125 125) 126),Z4026⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4139 u112 112) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1161,Z2106,Z3670⟩,⟨(R Z483 u2 2),(R (R Z1364 u31 31) u59 59),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3875⟩,⟨Z665,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u126 (R u117 Z2788 117) 126),Z3967⟩,⟨Z950,(R (R Z1877 u45 45) u53 53),Z3397,(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4071 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z998 82),(R u98 Z1937 98),Z3498⟩,⟨Z330,Z1202,(R u98 Z2160 98),Z3762⟩,⟨Z544,Z1404,(R Z2513 u53 53),(R Z3916 u124 124)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1742 98),(R (R Z2960 u123 123) u125 125),Z3990⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4091,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1063,Z2011,Z3575⟩,⟨Z349,Z1271,(R Z2220 u123 123),Z3816⟩,⟨Z565,(R u61 Z1467 61),(R (R Z2619 u55 55) u59 59),Z3934⟩,⟨(R u18 (R u1 Z840 1) 18),Z1790,(R u63 (R u61 Z3137 61) 63),Z4011⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4115 u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1108 82),(R (R Z2063 u112 112) u120 120),Z3619⟩,⟨(R u1 Z421 1),(R u82 Z1316 82),Z2242,Z3860⟩,⟨(R u109 Z648 109),Z1512,(R (R Z2699 u120 120) u124 124),Z3953⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1814 34),Z3325,Z4031⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4146 u120 120),(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1178 u119 119),(R u34 Z2119 34),Z3684⟩,⟨Z512,Z1370,Z2329,Z3897⟩,⟨Z680,(R u34 (R u1 Z1663 1) 34),(R (R Z2881 u55 55) u64 64),(R Z3972 u112 112)⟩,⟨Z960,(R u109 Z1887 109),Z3439,Z4051⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4076 u96 96),Z88,Z88⟩,(R u82 Z1009 82),Z1958,Z3517⟩,⟨Z334,Z1235,Z2174,Z3769⟩,⟨Z548,Z1415,(R u34 (R u18 Z2551 18) 34),Z3921⟩,⟨(R (R Z776 u95 95) u111 111),Z1752,Z2968,Z3994⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4097,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1070,Z2017,Z3582⟩,⟨(R Z378 u16 16),Z1280,Z2224,Z3828⟩,⟨(R u80 Z603 80),Z1481,(R (R Z2641 u119 119) u123 123),Z3940⟩,⟨(R u82 (R u65 Z866 65) 82),Z1795,(R u128 (R u126 Z3216 126) 128),Z4017⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4120 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1120 82),Z2080,Z3635⟩,⟨(R u65 Z441 65),(R u82 Z1325 82),(R (R Z2272 u112 112) u124 124),Z3864⟩,⟨(R u109 Z654 109),Z1534,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3958⟩,⟨Z934,(R u98 Z1829 98),Z3335,Z4036⟩⟩,⟨⟨⟨Z308,(R Z4150 u124 124),Z308,Z308⟩,Z1182,(R u34 Z2131 34),Z3706⟩,⟨Z519,(R (R Z1389 u95 95) u123 123),(R u126 (R u109 Z2361 109) 126),Z3902⟩,⟨(R Z692 u16 16),(R u98 (R u65 Z1689 65) 98),(R u61 Z2917 61),(R Z3977 u120 120)⟩,⟨Z964,(R u117 (R u109 Z1898 109) 117),Z3460,(R Z4056 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4062,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z972 18),(R u34 Z1917 34),Z3467⟩,⟨⟨Z316,(R (R Z4163 u120 120) u124 124),Z316,Z316⟩,Z1190,(R u98 Z2145 98),Z3724⟩,⟨Z529,Z1394,Z2446,Z3907⟩,⟨Z716,(R u34 (R Z1729 u2 2) 34),(R u61 Z2930 61),Z3983⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4082,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1048 u53 53),Z1985,Z3539⟩,⟨Z342,Z1251,(R (R Z2196 u47 47) u59 59),Z3787⟩,⟨Z556,(R (R Z1446 u96 96) u124 124),(R u98 (R u82 Z2583 82) 98),Z3926⟩,⟨(R (R (R u80 Z826 80) u96 96) u112 112),Z1777,(R u126 Z3010 126),Z4002⟩⟩,⟨⟨⟨Z174,(R Z4105 u112 112),Z174,Z174⟩,(R u18 Z1087 18),Z2028,Z3602⟩,⟨(R u80 Z399 80),(R u18 Z1290 18),Z2231,Z3833⟩,⟨Z619,(R (R Z1497 u95 95) u125 125),Z2652,Z3945⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),(R u126 Z3221 126),Z4022⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4135 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1153 u31 31) u55 55),(R u109 Z2097 109),Z3651⟩,⟨(R u65 Z450 65),Z1341,(R u109 Z2311 109),Z3870⟩,⟨(R u109 Z660 109),(R Z1547 u96 96),Z2753,Z3964⟩,⟨Z941,Z1850,Z3359,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4067 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z983 18),Z1929,Z3493⟩,⟨Z320,Z1197,(R u98 Z2154 98),Z3759⟩,⟨Z541,Z1400,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3912⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1736 98),Z2948,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4088,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1057,(R (R Z2008 u111 111) u119 119),Z3560⟩,⟨Z346,Z1265,(R (R Z2217 u111 111) u123 123),Z3794⟩,⟨Z560,(R u61 Z1457 61),Z2604,(R Z3931 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1781,(R (R Z3093 u59 59) u64 64),Z4006⟩⟩,⟨⟨⟨Z194,(R Z4110 u120 120),Z194,Z194⟩,(R u18 Z1095 18),(R (R Z2058 u112 112) u120 120),Z3616⟩,⟨(R u1 Z414 1),(R u18 Z1303 18),Z2239,Z3849⟩,⟨Z632,Z1501,Z2670,Z3949⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),Z3317,Z4027⟩⟩,⟨⟨⟨Z256,Z4141,Z256,Z256⟩,Z1167,(R u109 Z2109 109),Z3672⟩,⟨Z504,(R (R Z1366 u31 31) u59 59),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3881⟩,⟨Z671,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2872,Z3968⟩,⟨Z951,(R u109 Z1880 109),Z3399,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4072 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z999 82),(R u98 Z1942 98),Z3500⟩,⟨Z331,Z1211,(R u98 Z2161 98),Z3763⟩,⟨Z545,Z1407,(R u117 Z2525 117),Z3918⟩,⟨(R u80 Z751 80),(R u98 (R Z1745 u66 66) 98),(R (R Z2961 u123 123) u125 125),Z3991⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4092,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u117 Z1064 117),Z2013,Z3577⟩,⟨Z352,Z1273,(R (R Z2221 u111 111) u123 123),Z3817⟩,⟨Z585,(R Z1468 u31 31),(R (R Z2620 u55 55) u59 59),(R Z3936 u120 120)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1791,(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62),Z4012⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4116,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1109 82),Z2064,Z3620⟩,⟨(R u1 Z423 1),(R u82 Z1319 82),Z2253,Z3861⟩,⟨(R u109 Z651 109),Z1514,(R u117 Z2732 117),Z3954⟩,⟨Z917,(R u98 Z1826 98),Z3327,(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4147,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),Z3686⟩,⟨Z513,Z1375,Z2342,Z3899⟩,⟨Z681,(R u34 (R u1 Z1666 1) 34),(R (R Z2883 u55 55) u64 64),Z3973⟩,⟨Z961,(R u117 (R u109 Z1892 109) 117),Z3445,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4077 u96 96) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1011 82),(R (R Z1979 u47 47) u55 55),Z3521⟩,⟨Z335,Z1236,Z2179,Z3771⟩,⟨Z550,Z1418,(R u34 (R u18 Z2557 18) 34),Z3922⟩,⟨(R u80 Z804 80),Z1763,Z2969,Z3995⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4098,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,Z2019,Z3589⟩,⟨(R u80 Z381 80),Z1282,Z2226,Z3829⟩,⟨(R u80 Z604 80),Z1490,(R (R Z2642 u119 119) u123 123),Z3941⟩,⟨(R u18 Z890 18),Z1796,(R u128 (R u126 Z3217 126) 128),Z4018⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4121,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1129,(R Z2089 u45 45),Z3639⟩,⟨(R u65 Z443 65),(R u82 Z1328 82),(R (R Z2274 u112 112) u124 124),Z3865⟩,⟨Z656,(R u126 Z1535 126),(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3959 u124 124)⟩,⟨Z935,(R u98 Z1836 98),Z3337,Z4037⟩⟩,⟨⟨⟨Z309,(R Z4154 u120 120),Z309,Z309⟩,Z1184,(R u34 Z2132 34),Z3716⟩,⟨Z522,(R (R Z1390 u95 95) u123 123),(R u126 (R u109 Z2363 109) 126),(R Z3903 u96 96)⟩,⟨(R Z694 u16 16),(R u98 (R u65 Z1692 65) 98),(R u61 Z2918 61),Z3978⟩,⟨Z965,(R u34 Z1906 34),Z3462,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4063 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z973 18),(R u34 Z1918 34),Z3488⟩,⟨⟨Z317,(R Z4165 u124 124),Z317,Z317⟩,Z1191,(R u98 Z2148 98),Z3745⟩,⟨Z530,Z1395,(R (R Z2456 u47 47) u64 64),(R Z3909 u112 112)⟩,⟨Z722,(R u98 Z1730 98),(R u61 Z2931 61),Z3984⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4085 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,Z1997,Z3540⟩,⟨Z343,Z1259,Z2198,Z3789⟩,⟨Z557,Z1447,(R u98 (R u82 Z2586 82) 98),Z3927⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),Z1778,(R Z3015 u124 124),Z4003⟩⟩,⟨⟨⟨Z176,Z4106,Z176,Z176⟩,(R u18 Z1088 18),Z2031,Z3613⟩,⟨Z402,(R u18 Z1297 18),Z2233,Z3842⟩,⟨Z620,(R Z1498 u125 125),Z2654,(R Z3946 u96 96)⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R u126 Z3222 126),Z4023⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4137 u112 112) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1154 u31 31) u55 55),(R u109 Z2102 109),Z3661⟩,⟨(R u65 Z452 65),Z1355,(R u109 Z2320 109),Z3871⟩,⟨(R u109 Z663 109),Z1617,(R (R Z2778 u53 53) u62 62),Z3965⟩,⟨Z948,Z1852,Z3375,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4068 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),(R u98 Z1932 98),Z3495⟩,⟨Z328,Z1199,(R u98 Z2157 98),Z3760⟩,⟨Z542,Z1401,Z2488,(R Z3914 u120 120)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1737 98),Z2958,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4089,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u117 Z1058 117),(R (R Z2009 u111 111) u119 119),Z3561⟩,⟨Z347,Z1267,(R Z2218 u111 111),Z3800⟩,⟨Z562,(R u61 Z1465 61),(R (R Z2615 u55 55) u59 59),Z3932⟩,⟨(R u18 (R u1 Z836 1) 18),Z1782,(R (R Z3094 u59 59) u64 64),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4111,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1103 82),(R (R Z2061 u112 112) u120 120),Z3617⟩,⟨(R u1 Z415 1),(R u18 Z1305 18),Z2240,Z3854⟩,⟨(R Z643 u45 45),Z1502,Z2671,Z3950⟩,⟨(R u82 Z912 82),(R u34 Z1812 34),Z3318,Z4028⟩⟩,⟨⟨⟨Z262,Z4142,Z262,Z262⟩,(R Z1176 u95 95),Z2114,Z3680⟩,⟨(R Z510 u66 66),(R (R Z1367 u31 31) u59 59),(R (R u109 Z2327 109) u125 125),Z3895⟩,⟨Z677,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2878,Z3969⟩,⟨Z952,(R u117 Z1881 117),Z3420,(R Z4048 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4073 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1000 82),(R u98 Z1943 98),Z3505⟩,⟨Z332,Z1214,Z2166,Z3764⟩,⟨Z546,Z1412,Z2538,Z3919⟩,⟨(R u80 Z752 80),Z1746,(R (R Z2964 u123 123) u125 125),Z3992⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4095 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u117 Z1065 117),Z2014,Z3578⟩,⟨Z353,Z1274,(R (R Z2222 u111 111) u123 123),Z3823⟩,⟨(R Z588 u16 16),Z1478,Z2623,Z3937⟩,⟨(R u82 (R u65 Z862 65) 82),Z1792,(R u128 (R u126 Z3214 126) 128),(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4117,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1113 82),Z2067,Z3632⟩,⟨(R u1 Z424 1),(R u82 Z1322 82),Z2258,Z3862⟩,⟨Z652,(R Z1525 u62 62),(R u117 Z2736 117),Z3955⟩,⟨Z922,(R u98 Z1827 98),Z3328,Z4034⟩⟩,⟨⟨⟨Z300,Z4148,Z300,Z300⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),Z3688⟩,⟨Z516,Z1381,Z2344,Z3900⟩,⟨Z690,(R u34 (R u1 Z1668 1) 34),(R (R Z2884 u55 55) u64 64),Z3974⟩,⟨Z962,(R u109 Z1893 109),Z3449,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4079,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1012 82),(R (R Z1982 u47 47) u55 55),Z3524⟩,⟨Z336,Z1239,(R (R Z2191 u47 47) u59 59),Z3773⟩,⟨Z551,Z1423,(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨(R u80 Z805 80),Z1764,(R Z2990 u62 62),Z3996⟩⟩,⟨⟨⟨Z139,(R Z4099 u124 124),Z139,Z139⟩,(R u18 Z1077 18),Z2020,Z3593⟩,⟨(R u80 Z387 80),Z1285,Z2228,Z3830⟩,⟨(R u80 Z610 80),(R Z1494 u95 95),(R (R Z2645 u119 119) u123 123),Z3942⟩,⟨(R u18 (R Z900 u2 2) 18),Z1798,(R u128 (R u126 Z3218 126) 128),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4122 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1135,(R u109 Z2091 109),Z3641⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),(R (R Z2275 u112 112) u124 124),Z3866⟩,⟨(R u109 Z657 109),(R u126 Z1536 126),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3961⟩,⟨Z936,(R u98 Z1837 98),Z3339,Z4038⟩⟩,⟨⟨⟨Z310,Z4155,Z310,Z310⟩,Z1186,(R u34 Z2134 34),Z3719⟩,⟨Z524,(R Z1391 u123 123),(R u126 (R u109 Z2365 109) 126),Z3904⟩,⟨(R Z695 u16 16),(R u98 (R u65 Z1694 65) 98),(R u61 Z2919 61),(R Z3979 u124 124)⟩,⟨Z966,(R u34 Z1910 34),Z3463,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4065 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z981 18),(R u34 Z1922 34),Z3489⟩,⟨Z318,Z1192,(R u98 Z2151 98),Z3756⟩,⟨Z531,Z1398,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3910⟩,⟨Z724,(R u98 Z1732 98),(R Z2936 u59 59),Z3985⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4086 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1052,(R (R Z2005 u111 111) u119 119),Z3542⟩,⟨Z344,Z1260,Z2200,Z3791⟩,⟨Z558,(R u61 Z1454 61),(R u98 (R u82 Z2587 82) 98),Z3928⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),Z1779,Z3091,Z4004⟩⟩,⟨⟨⟨Z184,Z4107,Z184,Z184⟩,(R u18 Z1089 18),Z2041,Z3614⟩,⟨Z406,(R u18 Z1299 18),Z2235,Z3847⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),Z2664,Z3947⟩,⟨(R u82 Z907 82),(R u34 Z1803 34),(R u126 Z3223 126),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4138 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1155 u31 31) u55 55),(R u109 Z2103 109),Z3668⟩,⟨Z455,(R (R Z1363 u31 31) u59 59),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3872⟩,⟨(R u109 Z664 109),(R (R Z1628 u31 31) u64 64),(R u126 (R u117 Z2787 117) 126),(R Z3966 u96 96)⟩,⟨Z949,Z1856,Z3395,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4070 u96 96) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),(R u98 Z1936 98),Z3496⟩,⟨Z329,Z1200,(R u98 Z2158 98),Z3761⟩,⟨Z543,Z1403,(R Z2511 u53 53),Z3915⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),Z3989⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4090,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u117 Z1059 117),(R (R Z2010 u111 111) u119 119),Z3572⟩,⟨Z348,Z1268,(R (R Z2219 u111 111) u123 123),Z3813⟩,⟨Z564,(R u61 Z1466 61),(R (R Z2616 u55 55) u59 59),Z3933⟩,⟨(R u18 (R u1 Z838 1) 18),Z1789,(R (R Z3096 u59 59) u64 64),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4112 u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1107 82),(R (R Z2062 u112 112) u120 120),Z3618⟩,⟨(R u1 Z417 1),(R u18 Z1306 18),Z2241,Z3858⟩,⟨Z647,Z1503,(R (R Z2695 u120 120) u124 124),(R Z3952 u112 112)⟩,⟨(R u82 Z914 82),(R u34 Z1813 34),Z3321,(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4145 u120 120),(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1177 u95 95) u119 119),Z2117,Z3683⟩,⟨(R Z511 u66 66),Z1369,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3896⟩,⟨Z679,Z1659,(R (R Z2880 u55 55) u64 64),Z3970⟩,⟨Z953,(R u117 (R u109 Z1886 109) 117),Z3434,(R Z4050 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4075 u96 96) u120 120),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1007 82),(R u98 Z1948 98),Z3506⟩,⟨Z333,(R (R Z1234 u96 96) u120 120),Z2170,Z3765⟩,⟨Z547,Z1413,Z2541,Z3920⟩,⟨Z761,Z1751,Z2965,Z3993⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4096 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u117 Z1069 117),Z2016,Z3579⟩,⟨(R Z377 u16 16),Z1277,Z2223,Z3826⟩,⟨(R Z590 u16 16),Z1479,Z2636,(R Z3938 u124 124)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1794,(R u128 (R u126 Z3215 126) 128),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4118,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1115 82),Z2068,Z3633⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),(R (R Z2270 u112 112) u124 124),Z3863⟩,⟨(R u109 Z653 109),(R u126 Z1533 126),(R u117 Z2745 117),(R Z3957 u120 120)⟩,⟨Z924,(R u98 Z1828 98),Z3333,(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z302,(R Z4149 u124 124),Z302,Z302⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2128 34),Z3704⟩,⟨Z518,(R Z1388 u95 95),(R (R Z2354 u45 45) u62 62),Z3901⟩,⟨Z691,(R u34 (R u1 Z1669 1) 34),Z2912,Z3975⟩,⟨Z963,(R u117 Z1894 117),Z3452,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4080,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1023,(R (R Z1983 u47 47) u55 55),Z3525⟩,⟨Z340,Z1247,(R (R Z2193 u47 47) u59 59),Z3774⟩,⟨Z554,Z1428,(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨(R u80 Z808 80),Z1768,(R u126 Z2997 126),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4100 u124 124),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1081 18),Z2021,Z3594⟩,⟨(R u80 Z388 80),Z1286,Z2229,Z3831⟩,⟨Z615,(R (R Z1495 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3943⟩,⟨(R u82 Z901 82),Z1799,(R u128 (R u126 Z3219 126) 128),Z4020⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4133 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1141,Z2093,Z3642⟩,⟨(R u65 Z447 65),(R u82 Z1331 82),(R u109 Z2307 109),Z3868⟩,⟨Z658,(R u126 Z1545 126),(R (R u117 Z2751 117) u125 125),Z3962⟩,⟨Z938,(R u98 Z1839 98),Z3341,Z4039⟩⟩,⟨⟨⟨Z314,(R Z4156 u124 124),Z314,Z314⟩,Z1187,(R u34 Z2135 34),Z3721⟩,⟨Z525,(R (R Z1392 u95 95) u123 123),(R u126 Z2374 126),Z3905⟩,⟨(R u80 Z700 80),(R u98 (R u65 Z1695 65) 98),Z2922,Z3981⟩,⟨Z967,(R u34 Z1911 34),Z3464,Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
