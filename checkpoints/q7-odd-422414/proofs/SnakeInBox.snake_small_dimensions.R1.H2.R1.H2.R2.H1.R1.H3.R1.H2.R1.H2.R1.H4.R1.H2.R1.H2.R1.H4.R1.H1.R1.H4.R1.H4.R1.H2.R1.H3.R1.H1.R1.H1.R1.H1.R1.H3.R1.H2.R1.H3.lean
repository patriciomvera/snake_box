import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2575820 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (lf 35736342749213) (lf 33539064422427) (lf 9298167940976811344076)) (node (node (lf 112711552868493) (lf 105563585773596) (lf 112711552868493) (lf 112711552868493)) (lf 56628540203047) (lf 696393) (lf 132507057873069)) (node (node (lf 5570256915) (lf 119858445107246) (lf 5570256915) (lf 5570256915)) (lf 1360113478899417126) (lf 8707854109071898132620) (lf 2072819)) (node (node (lf 50029725442067) (lf 16241279043) (lf 50029725442067) (lf 50029725442067)) (lf 6863008549520194945170) (lf 1745107) (lf 3359023))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (lf 53330676293657) (lf 68723839311931) (lf 106994141352965631956762658)) (node (node (lf 43433863667727) (lf 102265185058846) (lf 43433863667727) (lf 43433863667727)) (lf 11342766217) (lf 12027628456416746422278) (lf 132506789224625)) (node (node (lf 46732801155093) (lf 12214640694) (lf 46732801155093) (lf 46732801155093)) (lf 26941189365777) (lf 53331750412365) (lf 1711436585662906428)) (node (node (lf 120407060603027) (lf 123159932829786) (lf 120407060603027) (lf 120407060603027)) (lf 12685090997) (lf 1843401) (lf 3522875))) (node (node (node (lf 84122371432583) (lf 123154966773776) (lf 84122371432583) (lf 84122371432583)) (lf 123708011454621) (lf 139101174472885) (lf 6912794663)) (node (node (lf 113811198697607) (lf 12215148598) (lf 113811198697607) (lf 113811198697607)) (lf 102816082665643) (lf 15638012041) (lf 134706483585203)) (node (node (lf 100615985504407) (lf 12483084346) (lf 100615985504407) (lf 100615985504407)) (lf 97318524526737) (lf 123709085573321) (lf 3547567)) (node (node (lf 85837127663781805736280076) (lf 138553498501216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 101167352135846) (lf 1558296054712647754) (lf 3342667))) (node (node (node (lf 13624254603) (lf 13087473688) (lf 13624254603) (lf 13624254603)) (lf 1859747) (lf 106115557105825) (lf 58830516477995)) (node (node (lf 114910844559501) (lf 1335398) (lf 114910844559501) (lf 114910844559501)) (lf 4094009357) (lf 8634058123378647646346) (lf 991347)) (node (node (lf 10330428900450345582600) (lf 133053792796736) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8855301943827497320616) (lf 1728595) (lf 3522845)) (node (node (lf 17044242358287) (lf 16643981414) (lf 17044242358287) (lf 17044242358287)) (lf 136901614297269) (lf 53332555767837) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (lf 53328528793625) (lf 1414162721943142426) (lf 9298167940976408625308)) (node (node (lf 1171471) (lf 123155772080156) (lf 1171471) (lf 1171471)) (lf 100617059377319) (lf 1745091) (lf 139104127393965)) (node (node (lf 12013707411) (lf 128654538260526) (lf 12013707411) (lf 12013707411)) (lf 97318524510375) (lf 1504246261309030414) (lf 1990891)) (node (node (lf 32437673615371) (lf 16912449603) (lf 32437673615371) (lf 32437673615371)) (lf 1482805) (lf 1745045) (lf 3506479))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (lf 106113677910173) (lf 68723839311925) (lf 827491)) (node (node (lf 113809185431691) (lf 119857371365406) (lf 113809185431691) (lf 113809185431691)) (lf 15637815465) (lf 13893165191) (lf 132506990543024)) (node (node (lf 117108525703317) (lf 131953610063926) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622097) (lf 53331750412305) (lf 1139544861982818492)) (node (node (lf 120407194820755) (lf 128657491050586) (lf 120407194820755) (lf 120407194820755)) (lf 16443220149) (lf 1646745) (lf 3408193))) (node (node (node (lf 900812294652559497) (lf 128652524994576) (lf 900812294652559497) (lf 900812294652559497)) (lf 123708011454609) (lf 139100905971869) (lf 62129454243913)) (node (node (lf 7600842263877932630150) (lf 12886237248) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 102816082649227) (lf 58829979607051) (lf 68727597867123)) (node (node (lf 12282175639) (lf 136351925076026) (lf 12282175639) (lf 12282175639)) (lf 132503030849705) (lf 123709085573265) (lf 3293449)) (node (node (lf 103914386186389) (lf 15705350250) (lf 103914386186389) (lf 103914386186389)) (lf 100617260679318) (lf 14832853203) (lf 3490127))) (node (node (node (lf 11476885643) (lf 15369175064) (lf 11476885643) (lf 11476885643)) (lf 1482915) (lf 106115490054304) (lf 1630361895557480490)) (node (node (lf 7674566190327676371080) (lf 16107462768) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992683) (lf 6241787981) (lf 942135)) (node (node (lf 12416393367) (lf 14630469699) (lf 12416393367) (lf 12416393367)) (lf 32439284441139) (lf 12470512450370236071954) (lf 3473695)) (node (node (lf 1288046537603203086) (lf 136355146301546) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 101717107875993) (lf 123709890978005) (lf 3539297)))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (lf 18143888220177) (lf 12550824107) (lf 193520556802080)) (node (node (lf 43431850270727) (lf 131951865233436) (lf 43431850270727) (lf 43431850270727)) (lf 819747502366670982) (lf 1745101) (lf 9298240007367613317292)) (node (node (lf 14161207443) (lf 138550143057966) (lf 14161207443) (lf 14161207443)) (lf 792729753094504590) (lf 114912858267791) (lf 1925307)) (node (node (lf 50031738707979) (lf 13825253454) (lf 50031738707979) (lf 50031738707979)) (lf 7852171315) (lf 1728711) (lf 3277107))) (node (node (node (lf 13355835527) (lf 10939924496) (lf 13355835527) (lf 13355835527)) (lf 123705863954585) (lf 106115557187765) (lf 1908965)) (node (node (lf 96217938927759) (lf 10604036126) (lf 96217938927759) (lf 96217938927759)) (lf 1400875) (lf 1646791) (lf 7852679267)) (node (node (lf 17044108140563) (lf 105565599039546) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446957) (lf 62127843418129) (lf 3227907)) (node (node (lf 6862900449933387776138) (lf 138553095848026) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 3825655847) (lf 16711852185) (lf 3522881))) (node (node (node (lf 1812062219) (lf 138548129792016) (lf 1812062219) (lf 1812062219)) (lf 8265006124671490523280) (lf 9298023808194401632412) (lf 136905372803273)) (node (node (lf 82209907429036952849072136) (lf 13825761358) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8633859947400709554314) (lf 120410416455883) (lf 139104933028083)) (node (node (lf 100615985488007) (lf 113262583201856) (lf 100615985488007) (lf 100615985488007)) (lf 106114751766673) (lf 132505178579089) (lf 3211543)) (node (node (lf 103914386137229) (lf 16242221170) (lf 103914386137229) (lf 103914386137229)) (lf 35737953542169) (lf 53332555817045) (lf 3342675))) (node (node (node (lf 9887797121270329483274) (lf 133051108442136) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1482925) (lf 581699) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 16644333688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686285) (lf 15906480331) (lf 8121131113)) (node (node (lf 12416458905) (lf 1876035) (lf 12416458905) (lf 12416458905)) (lf 92487031301390908245950482) (lf 133604958691475) (lf 3195173)) (node (node (lf 720663361889681550) (lf 138554572243056) (lf 720663361889681550) (lf 720663361889681550)) (lf 136902151184565) (lf 121510733389981) (lf 3359083)))) (node (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (lf 53328528777233) (lf 1548349) (lf 15101305041)) (node (node (lf 25840603750411) (lf 10603487262) (lf 25840603750411) (lf 25840603750411)) (lf 3825606697) (lf 1630279) (lf 1657386792527724592)) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 96768768655502) (lf 114363102478478) (lf 68727329235005)) (node (node (lf 87421711769739) (lf 131955220676686) (lf 87421711769739) (lf 87421711769739)) (lf 12416622771) (lf 14094483606) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 105562780467216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88521223381137) (lf 103916399665309) (lf 7047274567)) (node (node (lf 113810124955787) (lf 136350046027806) (lf 113810124955787) (lf 113810124955787)) (lf 32438747488267) (lf 15638077641) (lf 7718330451)) (node (node (lf 87421443301523) (lf 119859250413626) (lf 87421443301523) (lf 87421443301523)) (lf 62125695639569) (lf 62128917192721) (lf 3350935)) (node (node (lf 8043618172539877081226) (lf 128657893703776) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 101717107957927) (lf 16711753881) (lf 3293509))) (node (node (node (lf 5033385995) (lf 95667712540696) (lf 5033385995) (lf 5033385995)) (lf 811043) (lf 1441187618913452080) (lf 1117020815994978472)) (node (node (lf 97317584773263) (lf 15033720928) (lf 97317584773263) (lf 97317584773263)) (lf 4094009387) (lf 120410416439435) (lf 139104933028021)) (node (node (lf 1253401) (lf 15369502784) (lf 1253401) (lf 1253401)) (lf 132504104607913) (lf 132506252353681) (lf 3522841)) (node (node (lf 8117414157133615939724) (lf 16913309820) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 66524816023577) (lf 68725718605909) (lf 3490139))) (node (node (node (lf 95118293049483) (lf 10940022812) (lf 95118293049483) (lf 95118293049483)) (lf 1368103) (lf 1630403) (lf 68726792478765)) (node (node (lf 1812127763) (lf 102266258800686) (lf 1812127763) (lf 1812127763)) (lf 15906218125) (lf 14027432077) (lf 16712114409)) (node (node (lf 17044376608787) (lf 1597542) (lf 17044376608787) (lf 17044376608787)) (lf 133602810945683) (lf 8929206032956583854226) (lf 3162407)) (node (lf 87421510402190) (lf 9150449853405433594024) (lf 123709890863261) (lf 3539307))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3408241) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528793629) (lf 1414163272303001642) (lf 9298167940976811344028)) (node (node (lf 112711552966797) (lf 13087506460) (lf 112711552966797) (lf 112711552966797)) (lf 56628003266567) (lf 11953940565911115726914) (lf 139104396091597)) (node (node (lf 5570453523) (lf 123156980039726) (lf 5570453523) (lf 5570453523)) (lf 1360113478899417102) (lf 1695823) (lf 2072811)) (node (node (lf 50031738724379) (lf 16241942642) (lf 50031738724379) (lf 50031738724379)) (lf 8929043885775664726162) (lf 14832804051) (lf 3408175))) (node (node (node (lf 2617434119) (lf 3473789) (lf 2617434119) (lf 2617434119)) (lf 53330676293649) (lf 68723570860085) (lf 1053967672365564066)) (node (node (lf 81605370723237347941498886) (lf 105563719991326) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 15637749927) (lf 12027736542807803314182) (lf 132506990739664)) (node (node (lf 86321931657363) (lf 15369420854) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 53331750412361) (lf 1711436585126035516)) (node (node (lf 102814874558603) (lf 14630559834) (lf 102814874558603) (lf 102814874558603)) (lf 12416622741) (lf 2040033) (lf 3277117))) (node (node (node (lf 92919001391241) (lf 9664503824) (lf 92919001391241) (lf 92919001391241)) (lf 106113677861009) (lf 106115557073053) (lf 13208337187768711561254)) (node (node (lf 113811198828687) (lf 12482723875) (lf 113811198828687) (lf 113811198828687)) (lf 96218878664843) (lf 1663051) (lf 16309182643)) (node (node (lf 10671562903) (lf 128655343566906) (lf 10671562903) (lf 10671562903)) (lf 132503030849709) (lf 132505178595529) (lf 3383707)) (node (node (lf 103914654638235) (lf 835685) (lf 103914654638235) (lf 103914654638235)) (lf 101167352135830) (lf 1558296054712647706) (lf 3359055))) (node (node (node (lf 10403045515) (lf 113259898847256) (lf 10403045515) (lf 10403045515)) (lf 10773348927599370633250) (lf 106115288670369) (lf 1630362445917470794)) (node (node (lf 114910844559497) (lf 15704342563) (lf 114910844559497) (lf 114910844559497)) (lf 7315365933) (lf 8634058124478159274122) (lf 991335)) (node (node (lf 84122774184073) (lf 136352327729216) (lf 84122774184073) (lf 84122774184073)) (lf 8855234388183685070992) (lf 63228026200147) (lf 3359007)) (node (node (lf 1288047087694594070) (lf 16912449638) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 106115288719529) (lf 68725987057741) (lf 3473761)))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (lf 35736342749201) (lf 103916399648939) (lf 1843297)) (node (node (lf 17043571204107) (lf 15369207836) (lf 17043571204107) (lf 17043571204107)) (lf 100616656707719) (lf 1679561) (lf 9298240007368016167084)) (node (node (lf 14161191059) (lf 131953073193006) (lf 14161191059) (lf 14161191059)) (lf 97318524510351) (lf 1504245711217672206) (lf 1990875)) (node (node (lf 50029859659787) (lf 16913031292) (lf 50029859659787) (lf 50029859659787)) (lf 3825639475) (lf 16443482325) (lf 3522863))) (node (node (node (lf 13355786375) (lf 83572547584016) (lf 13355786375) (lf 13355786375)) (lf 123705863954589) (lf 68723839311917) (lf 893029)) (node (node (lf 87420906365063) (lf 123155906297886) (lf 87420906365063) (lf 87420906365063)) (lf 12416524425) (lf 927851487757353094) (lf 132506722107568)) (node (node (lf 954848893111279762) (lf 133053121708086) (lf 954848893111279762) (lf 954848893111279762)) (lf 62126769446959) (lf 62127843434513) (lf 3162371)) (node (node (lf 102815008776331) (lf 131956025983066) (lf 102815008776331) (lf 102815008776331)) (lf 9002857885867424759956) (lf 2039961) (lf 3440961))) (node (node (node (lf 1138699) (lf 131951059927056) (lf 1138699) (lf 1138699)) (lf 8264866511433774596240) (lf 139100905906333) (lf 62129454243881)) (node (node (lf 1187857) (lf 1335363) (lf 1187857) (lf 1187857)) (lf 129205167055019) (lf 99739700883462732043010058) (lf 68727597867093)) (node (node (lf 100615985488019) (lf 138550948364346) (lf 100615985488019) (lf 100615985488019)) (lf 106114751783057) (lf 132505178595473) (lf 3244301)) (node (node (lf 121506840682645) (lf 16107044965) (lf 121506840682645) (lf 121506840682645)) (lf 1515577) (lf 14698569883) (lf 3162451))) (node (node (node (lf 13624369291) (lf 10201382936) (lf 13624369291) (lf 13624369291)) (lf 1417385) (lf 106115489988768) (lf 15906726091)) (node (node (lf 7674638247921714299016) (lf 16241279011) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11611234445) (lf 7315496973) (lf 843831)) (node (node (lf 10805780629) (lf 14631329882) (lf 10805780629) (lf 10805780629)) (lf 32439284424723) (lf 14698586323) (lf 3490079)) (node (node (lf 88521357615247) (lf 138554169589866) (lf 88521357615247) (lf 88521357615247)) (lf 136901614297257) (lf 123709890977997) (lf 3309923)))) (node (node (node (node (lf 1335443) (lf 3342711) (lf 1335443) (lf 1335443)) (lf 35736342732825) (lf 12550824091) (lf 1585320401323032608)) (node (node (lf 25840603766799) (lf 133051376877596) (lf 25840603766799) (lf 25840603766799)) (lf 1384489) (lf 1876173) (lf 1974385)) (node (node (lf 12013756563) (lf 102266795671606) (lf 12013756563) (lf 12013756563)) (lf 96768768688294) (lf 113813078204559) (lf 1794235)) (node (node (lf 85231410240267290920763402) (lf 15369617486) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 4094107701) (lf 1728663) (lf 3309875))) (node (node (node (lf 11208417415) (lf 95667175669776) (lf 11208417415) (lf 11208417415)) (lf 106113677910161) (lf 106115557187757) (lf 1941733)) (node (node (lf 113810124972175) (lf 128653464518686) (lf 113810124972175) (lf 113810124972175)) (lf 32438747504683) (lf 15638012103) (lf 7852679251)) (node (node (lf 17044108140551) (lf 12482797626) (lf 17044108140551) (lf 17044108140551)) (lf 62125695672337) (lf 62128917192777) (lf 3260675)) (node (node (lf 8043618172539944263826) (lf 15033213024) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 3825655831) (lf 16711950537) (lf 3547567))) (node (node (node (lf 2885804043) (lf 85772107743256) (lf 2885804043) (lf 2885804043)) (lf 319523) (lf 9298010295745849426076) (lf 136905372803241)) (node (node (lf 79724190736521) (lf 14630469667) (lf 79724190736521) (lf 79724190736521)) (lf 8633913990596238000266) (lf 129206509478091) (lf 136905641320661)) (node (node (lf 10671546503) (lf 119859653066816) (lf 10671546503) (lf 10671546503)) (lf 132504104607917) (lf 132506252353737) (lf 3277079)) (node (node (lf 6936696433977169445004) (lf 16643981413) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 66524816023605) (lf 53332555817037) (lf 3359067))) (node (node (node (lf 86321394720907) (lf 136349643374616) (lf 86321394720907) (lf 86321394720907)) (lf 1876141) (lf 614467) (lf 68727060930667)) (node (node (lf 1204243) (lf 16912449571) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 13758980237) (lf 8121131065)) (node (node (lf 12416393353) (lf 1597541) (lf 12416393353) (lf 12416393353)) (lf 102816619602099) (lf 16309248211) (lf 3260709)) (node (node (lf 87971601793174) (lf 136355683172466) (lf 87971601793174) (lf 87971601793174)) (lf 106115288604825) (lf 139103322218709) (lf 3391851)))) (node (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (lf 53330676293661) (lf 35738222026805) (lf 15101304993)) (node (node (lf 43432789794827) (lf 10940039198) (lf 43432789794827) (lf 43432789794827)) (lf 3825541129) (lf 56630151028807) (lf 1657386792259289136)) (node (node (lf 15944596496403) (lf 113261912113206) (lf 15944596496403) (lf 15944596496403)) (lf 96218677297294) (lf 114363102445710) (lf 68726792364093)) (node (node (lf 102815008792731) (lf 133054732320846) (lf 102815008792731) (lf 102815008792731)) (lf 12685058227) (lf 1843413) (lf 3391803))) (node (node (node (lf 13745036271623) (lf 13087408144) (lf 13745036271623) (lf 13745036271623)) (lf 106113677893785) (lf 103916399599773) (lf 7047274535)) (node (node (lf 113811198697611) (lf 138549069316126) (lf 113811198697611) (lf 113811198697611)) (lf 58827831894059) (lf 14027399305) (lf 7718330419)) (node (node (lf 100615582834835) (lf 123157785346106) (lf 100615582834835) (lf 100615582834835)) (lf 62126769446929) (lf 123709085573325) (lf 3416479)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (lf 101717107957911) (lf 1117015867118911640) (lf 3342661))) (node (node (node (lf 9597722763) (lf 100065759117336) (lf 9597722763) (lf 9597722763)) (lf 1368227) (lf 1441187618913452064) (lf 1925227)) (node (node (lf 114909770817679) (lf 1335397) (lf 114909770817679) (lf 114909770817679)) (lf 3020251149) (lf 129206509461643) (lf 9150688575524852891828)) (node (node (lf 10330320810210796666888) (lf 12885737536) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 132503030800529) (lf 8855446076609906966728) (lf 3244315)) (node (node (lf 8117414155484147122316) (lf 15704342630) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 94300641405253634983526424) (lf 68725718605901) (lf 3539291))) (node (node (node (lf 112710479093899) (lf 95667980976156) (lf 112710479093899) (lf 112710479093899)) (lf 30239724216359) (lf 1663171) (lf 110016824881924623227781164)) (node (node (lf 3422740499) (lf 105564793733166) (lf 3422740499) (lf 3422740499)) (lf 8707709976289488486540) (lf 15906611405) (lf 16712114361)) (node (node (lf 17044376608779) (lf 15705071722) (lf 17044376608779) (lf 17044376608779)) (lf 102816619585683) (lf 1744981) (lf 3211559)) (node (lf 1318945) (lf 9150418326558640242840) (lf 139103322218653) (lf 3244397))))) (node (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (lf 18144022437905) (lf 1414163272303001626) (lf 9298167940976811278492)) (node (node (lf 918828891648401546) (lf 113260167282716) (lf 918828891648401546) (lf 918828891648401546)) (lf 88858040197222780681601030) (lf 1646787) (lf 139104396091565)) (node (node (lf 10134659219) (lf 15369355310) (lf 10134659219) (lf 10134659219)) (lf 1360113478899384334) (lf 1504246261309063238) (lf 2072795)) (node (node (lf 32437673615379) (lf 16643981379) (lf 32437673615379) (lf 32437673615379)) (lf 8929061900174174208146) (lf 1810645) (lf 3440943))) (node (node (node (lf 4764917767) (lf 3506557) (lf 4764917767) (lf 4764917767)) (lf 88521357631641) (lf 68723570860077) (lf 1089996469384528034)) (node (node (lf 87420906365067) (lf 13087522846) (lf 87420906365067) (lf 87420906365067)) (lf 12416589993) (lf 13893181639) (lf 132506990739632)) (node (node (lf 99516339626131) (lf 12214648886) (lf 99516339626131) (lf 99516339626131)) (lf 26941189333009) (lf 44535523123217) (lf 16980549821)) (node (node (lf 120407060603019) (lf 15369715802) (lf 120407060603019) (lf 120407060603019)) (lf 16443187381) (lf 1843353) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 15369109520) (lf 110511187435657) (lf 110511187435657)) (lf 123705863905425) (lf 139101174472877) (lf 1908841)) (node (node (lf 6420178585566483398790) (lf 12483584058) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 129204361732267) (lf 58829979623499) (lf 1099011914909499570)) (node (node (lf 100615582834823) (lf 131953878499386) (lf 100615582834823) (lf 100615582834823)) (lf 106114751783081) (lf 114912858284177) (lf 3178761)) (node (node (lf 121506840682651) (lf 1876070) (lf 121506840682651) (lf 121506840682651)) (lf 828762948696850582) (lf 1558296054712582170) (lf 3408207))) (node (node (node (lf 11476787339) (lf 119856968712216) (lf 11476787339) (lf 11476787339)) (lf 1384611) (lf 869298094524989600) (lf 1630362445917470762)) (node (node (lf 114910844690577) (lf 15704809578) (lf 114910844690577) (lf 114910844690577)) (lf 7315234829) (lf 1679437) (lf 991287)) (node (node (lf 10805780631) (lf 138551351017536) (lf 10805780631) (lf 10805780631)) (lf 8855301943827363070096) (lf 50033483997203) (lf 3408159)) (node (node (lf 1288047087694594062) (lf 131957099724906) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 106115288719513) (lf 53332555702301) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (lf 53328528793617) (lf 12685107379) (lf 193520556802128)) (node (node (lf 43431850270731) (lf 10469818396) (lf 43431850270731) (lf 43431850270731)) (lf 100617059360903) (lf 1745097) (lf 8855504637150434525356)) (node (node (lf 10403111059) (lf 133052584837166) (lf 10403111059) (lf 10403111059)) (lf 97318524477583) (lf 114912858300615) (lf 1990843)) (node (node (lf 50031738740763) (lf 119860592590926) (lf 50031738740763) (lf 50031738740763)) (lf 4094074931) (lf 14832803989) (lf 3211569))) (node (node (node (lf 10134610055) (lf 85771570872336) (lf 10134610055) (lf 10134610055)) (lf 88521357598865) (lf 68723839311901) (lf 958565)) (node (node (lf 96216999387271) (lf 10604027934) (lf 96216999387271) (lf 96216999387271)) (lf 15637881001) (lf 4899528713) (lf 1085497268139327664)) (node (node (lf 954862087250813074) (lf 136351656640566) (lf 954862087250813074) (lf 954862087250813074)) (lf 62125695688721) (lf 62128917192781) (lf 3187075)) (node (node (lf 120407194820747) (lf 133055537627226) (lf 120407194820747) (lf 120407194820747)) (lf 1499191) (lf 16711950549) (lf 3473729))) (node (node (node (lf 1812045835) (lf 133050571571216) (lf 1812045835) (lf 1812045835)) (lf 8265006124671624773784) (lf 9298023808194401697964) (lf 66528037642313)) (node (node (lf 44533509398541) (lf 1597603) (lf 44533509398541) (lf 44533509398541)) (lf 129204361715851) (lf 99740291179273090748661770) (lf 68727597867061)) (node (node (lf 10671546515) (lf 12885450816) (lf 10671546515) (lf 10671546515)) (lf 132504104607919) (lf 132506252353741) (lf 3244303)) (node (node (lf 103914654638221) (lf 16108003440) (lf 103914654638221) (lf 103914654638221)) (lf 35737953558553) (lf 990912328639266970) (lf 3277139))) (node (node (node (lf 13624500363) (lf 128653061865496) (lf 13624500363) (lf 13624500363)) (lf 1482921) (lf 106115221553312) (lf 15906726059)) (node (node (lf 7674638256168252850316) (lf 16241680498) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218155) (lf 14027432139) (lf 1684412238985478198)) (node (node (lf 101715094446217) (lf 15033172035) (lf 101715094446217) (lf 101715094446217)) (lf 63225878470707) (lf 16309199059) (lf 3522847)) (node (node (lf 88521357582479) (lf 133057014022256) (lf 88521357582479) (lf 88521357582479)) (lf 136901614297241) (lf 123709890977949) (lf 3342691)))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (lf 53328528777241) (lf 12550758555) (lf 193520556703776)) (node (node (lf 43432789811215) (lf 136349911810076) (lf 43432789811215) (lf 43432789811215)) (lf 3288670247) (lf 1876181) (lf 1657386792527921232)) (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (lf 792729753094504590) (lf 114363102478534) (lf 1135040162709586106)) (node (node (lf 85232590957988797898440714) (lf 13825261646) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 7852204085) (lf 1630359) (lf 3326259))) (node (node (node (lf 13355901063) (lf 100065222246416) (lf 13355901063) (lf 13355901063)) (lf 123705863954577) (lf 106115557187741) (lf 2007269)) (node (node (lf 113811198713999) (lf 131951999451166) (lf 113811198713999) (lf 113811198713999)) (lf 58827026571307) (lf 13490512009) (lf 7852679219)) (node (node (lf 30238650343447) (lf 13087752250) (lf 30238650343447) (lf 30238650343447)) (lf 35737416572945) (lf 53331750363153) (lf 3293443)) (node (node (lf 8043618172539944263818) (lf 15369764960) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 3691405351) (lf 15101141145) (lf 3178821))) (node (node (node (lf 5033287691) (lf 86871619387416) (lf 5033287691) (lf 5033287691)) (lf 352291) (lf 1581121) (lf 136904835670185)) (node (node (lf 88520417992845) (lf 14631067738) (lf 88520417992845) (lf 88520417992845)) (lf 1417261) (lf 113813212455051) (lf 136905641320629)) (node (node (lf 12282224791) (lf 123158187999296) (lf 12282224791) (lf 12282224791)) (lf 132503030833297) (lf 123709085524113) (lf 3375385)) (node (node (lf 8117288054694580748428) (lf 16644874360) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35737953443865) (lf 68725987057755) (lf 3391835))) (node (node (node (lf 95117487743115) (lf 138548666662936) (lf 95117487743115) (lf 95117487743115)) (lf 1876149) (lf 680003) (lf 62129722712141)) (node (node (lf 1812111379) (lf 16912769148) (lf 1812111379) (lf 1812111379)) (lf 12684992653) (lf 14832771277) (lf 8121032761)) (node (node (lf 6789122479188201341064) (lf 1876163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 100617462112403) (lf 14698569875) (lf 3309861)) (node (node (lf 87971601793166) (lf 138554706460786) (lf 87971601793166) (lf 87971601793166)) (lf 136902151184553) (lf 123709890928797) (lf 3457387)))) (node (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (lf 35736342700049) (lf 35738222026797) (lf 15101206689)) (node (node (lf 25840603750407) (lf 95668115193886) (lf 25840603750407) (lf 25840603750407)) (lf 11879653543) (lf 43435608825863) (lf 132507057856689)) (node (node (lf 46730922074131) (lf 119858981978166) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 113813011087502) (lf 1711436585663037532)) (node (node (lf 120407194837147) (lf 136353267253326) (lf 120407194837147) (lf 120407194837147)) (lf 12148170901) (lf 2040021) (lf 3473723))) (node (node (node (lf 40133852274697) (lf 113259361976336) (lf 40133852274697) (lf 40133852274697)) (lf 106113677893777) (lf 139100906021037) (lf 6913024071)) (node (node (lf 96217938911367) (lf 11678277678) (lf 96217938911367) (lf 96217938911367)) (lf 58827026554891) (lf 1908937) (lf 7718199347)) (node (node (lf 10268893331) (lf 12483076154) (lf 10268893331) (lf 10268893331)) (lf 91882494582086001678942224) (lf 132505178595533) (lf 3482023)) (node (node (lf 51131384569883) (lf 133055940280416) (lf 51131384569883) (lf 51131384569883)) (lf 101717107859607) (lf 1794139) (lf 3211591))) (node (node (node (lf 10403029131) (lf 102264782405656) (lf 10403029131) (lf 10403029131)) (lf 1400995) (lf 1441187618913386528) (lf 59930565173291)) (node (node (lf 114910844559503) (lf 1876131) (lf 114910844559503) (lf 114910844559503)) (lf 7315234859) (lf 8043708269824413548682) (lf 9298262528114529304756)) (node (node (lf 10330428900450345598996) (lf 128655746220096) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 132504104607889) (lf 8265082710607389065360) (lf 3277083)) (node (node (lf 8117414157133615890572) (lf 16107044966) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288719541) (lf 68725718605853) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 56628003282983) (lf 1728707) (lf 139104396091627)) (node (node (lf 5570224147) (lf 13087653934) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 14832738445) (lf 16712016057)) (node (node (lf 32437673631771) (lf 16107044931) (lf 32437673631771) (lf 32437673631771)) (lf 133603213631667) (lf 7852433491) (lf 3309863)) (node (lf 18144022470681) (lf 9150449853405299277976) (lf 139103053717661) (lf 3342701))))) (node (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 35736342749209) (lf 1414163272302936090) (lf 9298154428528259072156)) (node (node (lf 918828892453707914) (lf 119857237147676) (lf 918828892453707914) (lf 918828892453707914)) (lf 88859811120682653817520134) (lf 1679555) (lf 132507057627309)) (node (node (lf 10403094675) (lf 11677777966) (lf 10403094675) (lf 10403094675)) (lf 1360112928808026126) (lf 1504246261309063182) (lf 2072763)) (node (node (lf 50029859659795) (lf 16644595832) (lf 50029859659795) (lf 50029859659795)) (lf 8929061901273685835922) (lf 2007253) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (lf 88521357631633) (lf 68723570860061) (lf 1876069)) (node (node (lf 96216999387275) (lf 113260301500446) (lf 96216999387275) (lf 96216999387275)) (lf 11879653513) (lf 13490512007) (lf 1085497268139327664)) (node (node (lf 99516339658901) (lf 128655075131446) (lf 99516339658901) (lf 99516339658901)) (lf 62125695688745) (lf 62128917192783) (lf 139104664527037)) (node (node (lf 102815008776339) (lf 14630568026) (lf 102815008776339) (lf 102815008776339)) (lf 12685058197) (lf 2040009) (lf 3375425))) (node (node (node (lf 900812294652502150) (lf 9664512016) (lf 900812294652502150) (lf 900812294652502150)) (lf 123708011454617) (lf 139101174472861) (lf 66528037642343)) (node (node (lf 7600770206283894702214) (lf 12885426211) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 102815948431499) (lf 58829979639883) (lf 2007157)) (node (node (lf 10268893319) (lf 133053390143546) (lf 10268893319) (lf 10268893319)) (lf 97318524493969) (lf 132506252353743) (lf 3211529)) (node (node (lf 86322065875085) (lf 15704342629) (lf 86322065875085) (lf 86322065875085)) (lf 101167352037526) (lf 1558295504352788506) (lf 3457359))) (node (node (node (lf 13624270987) (lf 123155503644696) (lf 13624270987) (lf 13624270987)) (lf 1417379) (lf 106115490054320) (lf 1630362445917274154)) (node (node (lf 6493974569610265067656) (lf 16107044899) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686315) (lf 6241755211) (lf 942183)) (node (node (lf 101715094462601) (lf 13826023502) (lf 101715094462601) (lf 101715094462601)) (lf 1466419) (lf 63228026183699) (lf 3440927)) (node (node (lf 1288047087694561294) (lf 133056611369066) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 136902151184567) (lf 68725987057693) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3342709) (lf 1335435) (lf 1335435)) (lf 53330676293663) (lf 12685107371) (lf 1585320401323032608)) (node (node (lf 17043571204103) (lf 128653330300956) (lf 17043571204103) (lf 17043571204103)) (lf 783718705347707014) (lf 1876169) (lf 9298226494919463764140)) (node (node (lf 12013723795) (lf 136351119769646) (lf 12013723795) (lf 12013723795)) (lf 96218744414351) (lf 114912858300559) (lf 1925339)) (node (node (lf 50031738707987) (lf 123159127523406) (lf 50031738707987) (lf 50031738707987)) (lf 3557187605) (lf 16443416725) (lf 3162419))) (node (node (node (lf 11208351879) (lf 86871082516496) (lf 11208351879) (lf 11208351879)) (lf 106113677910169) (lf 95509714816837451367415836) (lf 1876195)) (node (node (lf 113809185431687) (lf 15369224222) (lf 113809185431687) (lf 113809185431687)) (lf 15637749897) (lf 14027399367) (lf 1990771)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (lf 35737416605713) (lf 53331750395921) (lf 3195139)) (node (node (lf 120409073901723) (lf 136354072559706) (lf 120409073901723) (lf 120409073901723)) (lf 3825655859) (lf 15101239449) (lf 3506497))) (node (node (node (lf 2885787659) (lf 136349106503696) (lf 2885787659) (lf 2885787659)) (lf 8265006124671624741008) (lf 9298023808194401697948) (lf 66528037642281)) (node (node (lf 82209907429036952849072140) (lf 13825064995) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8633913991695816810658) (lf 99740291233316286277107722) (lf 112434528969722038816768052)) (node (node (lf 12282159251) (lf 13087801408) (lf 12282159251) (lf 12282159251)) (lf 132503030849681) (lf 123709085556881) (lf 3522833)) (node (node (lf 121508719763613) (lf 16241279077) (lf 121508719763613) (lf 121508719763613)) (lf 66524816023607) (lf 1810525) (lf 3293523))) (node (node (node (lf 7453250302387237781643) (lf 131951596797976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1876137) (lf 1597507) (lf 1062978719843958954)) (node (node (lf 7674638256168252850312) (lf 16643981347) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685025453) (lf 14832738507) (lf 2039929)) (node (node (lf 12416393365) (lf 15033983072) (lf 12416393365) (lf 12416393365)) (lf 63225878437907) (lf 14295916691) (lf 3178789)) (node (node (lf 720663361889681550) (lf 136355548954736) (lf 720663361889681550) (lf 720663361889681550)) (lf 106115288703129) (lf 121510733455517) (lf 3359079)))) (node (node (node (node (lf 873787397950750854) (lf 3449251) (lf 873787397950750854) (lf 873787397950750854)) (lf 35736342732817) (lf 846779546229620890) (lf 1585320401323032608)) (node (node (lf 43433863553039) (lf 138548935098396) (lf 43433863553039) (lf 43433863553039)) (lf 3825541159) (lf 1026937276964864194) (lf 1657386792527921200)) (node (node (lf 14161436819) (lf 12214362166) (lf 14161436819) (lf 14161436819)) (lf 96768768688270) (lf 936862535504150670) (lf 2072701)) (node (node (lf 87421711769747) (lf 128656685744206) (lf 87421711769747) (lf 87421711769747)) (lf 4094074901) (lf 14161600663) (lf 3211577))) (node (node (node (lf 13356032135) (lf 102264245534736) (lf 13356032135) (lf 13356032135)) (lf 123708011454623) (lf 139101174472891) (lf 7047274595)) (node (node (lf 96217938911371) (lf 133051511095326) (lf 96217938911371) (lf 96217938911371)) (lf 58827831877675) (lf 1712329) (lf 64329148424243)) (node (node (lf 10256632912558071889926) (lf 113262180548666) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 62126769446953) (lf 62127843385361) (lf 3326211)) (node (node (lf 8043618171440365453450) (lf 15033221216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 3691405335) (lf 16711950489) (lf 3227973))) (node (node (node (lf 2885902347) (lf 10939990040) (lf 2885902347) (lf 2885902347)) (lf 417827) (lf 35738221944865) (lf 1080992018976014504)) (node (node (lf 97316511015049) (lf 15033172003) (lf 97316511015049) (lf 97316511015049)) (lf 3288703019) (lf 120410282221707) (lf 139104933028053)) (node (node (lf 12282159239) (lf 12885729344) (lf 12282159239) (lf 12282159239)) (lf 106114751733905) (lf 132505178546321) (lf 3424537)) (node (node (lf 8117414157133615939732) (lf 16912449637) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023593) (lf 53332555816989) (lf 3473755))) (node (node (node (lf 112709673787531) (lf 86871887822876) (lf 112709673787531) (lf 112709673787531)) (lf 1026919682631073954) (lf 811075) (lf 62129722712109)) (node (node (lf 3422724115) (lf 100067235512366) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 15906513101) (lf 1693419988130267192)) (node (node (lf 1269787) (lf 835651) (lf 1269787) (lf 1269787)) (lf 133602945179827) (lf 16309182611) (lf 3326245)) (node (node (lf 87971601760398) (lf 138555109113976) (lf 87971601760398) (lf 87971601760398)) (lf 136902151184537) (lf 139103322218701) (lf 3506539)))) (node (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (lf 53328528744465) (lf 35738222026781) (lf 123709823778976)) (node (node (lf 43432789794823) (lf 100066161770526) (lf 43432789794823) (lf 43432789794823)) (lf 12416524455) (lf 56630151012359) (lf 132507057660081)) (node (node (lf 46731190542357) (lf 123157516910646) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622125) (lf 1712209) (lf 1711436585663037500)) (node (node (lf 102814874558611) (lf 138552290541646) (lf 102814874558611) (lf 102814874558611)) (lf 16443154611) (lf 1745049) (lf 3506491))) (node (node (node (lf 9740205152083120300038) (lf 119856431841296) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 123705863938193) (lf 106115557138589) (lf 6913024039)) (node (node (lf 113810124955783) (lf 12214255651) (lf 113810124955783) (lf 113810124955783)) (lf 58827831861259) (lf 1646729) (lf 16443662515)) (node (node (lf 87421443301511) (lf 15369453626) (lf 87421443301511) (lf 87421443301511)) (lf 106114751783085) (lf 114912858316945) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 136354475212896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 100617327796375) (lf 51133398212635) (lf 3162443))) (node (node (node (lf 11476770955) (lf 105563317338136) (lf 11476770955) (lf 11476770955)) (lf 1466531) (lf 1441187618644951072) (lf 59930564976683)) (node (node (lf 97316510998665) (lf 835619) (lf 97316510998665) (lf 97316510998665)) (lf 4094042157) (lf 8634004080183119200394) (lf 9298276040562678857908)) (node (node (lf 10330428900450345598984) (lf 131954281152576) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 7084346957107568115856) (lf 8855446076609772716176) (lf 3391773)) (node (node (lf 1302559) (lf 16241279078) (lf 1302559) (lf 1302559)) (lf 101717107974297) (lf 68725987057749) (lf 3375457))) (node (node (node (lf 112710479126669) (lf 102265050841116) (lf 112710479126669) (lf 112710479126669)) (lf 30239724199943) (lf 1859779) (lf 132507057873101)) (node (node (lf 3422773267) (lf 113261375242286) (lf 3422773267) (lf 3422773267)) (lf 26941189349391) (lf 15906480269) (lf 136905574121656)) (node (node (lf 50029859676187) (lf 16107724912) (lf 50029859676187) (lf 50029859676187)) (lf 133602945163411) (lf 5704933397) (lf 3326247)) (node (lf 18144022470673) (lf 1531963) (lf 139103053652125) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27e6420832d1205 0x27ee196833b11f5 0x27ec419832b1071 0x27f625b849693f7) (w 0x27fe28e84af0a31 0x1d8a3f7c8290fdd 0x28063d387639052 0x1172501c8290f4d)) (q (w 0x6340f14a059402 0x22e44a4820f140f 0x14fc28c4a09935e 0x1ec2506c0b51417) (w 0x283e22f87b18e82 0x1dac22f873f0f5d 0x205640b88149423 0x16ea509c18d1275))) (q (q (w 0x16a424b4a15896e 0x28664148780942f 0x250250dc20f0c29 0x1f7a50ec9a7031a) (w 0x28860f38a1f8ec6 0x211a3ccc8290f31 0x20ba511c9dd0a72 0x1dd2512c8b50a72)) (q (w 0x120c13187b90fba 0x28a614f83c2944f 0xf0a3c0ca030f01 0x13b44fe4a2b8796) (w 0x2002516c51b13fb 0x151424b4a2f9052 0x1d043b645458a7e 0xb2e165831a8edb)))) (q (q (q (w 0x117a518ca191001 0x175c4484a338656 0x20243b44a359356 0x4bc1e14a378f0e) (w 0x14e410f86149473 0x28f60c681e49477 0x28b428e4a3f841e 0x1b8c3728924945b)) (q (w 0x24b437589e09483 0xaec1814a419482 0x83c10588409487 0x291e11a81f6948b) (w 0x1e3a524c6e3134d 0x98c1b8876f1032 0x292e0aa81f88f1f 0x1452526c4b30cb1))) (q (q (w 0x108422c4a4f89aa 0x1b7e1d286de94a3 0x294e36684230e3d 0x295635584f70d49) (w 0x295e193864f0d2d 0x125a52cc029008d 0x12be25784ab0a7a 0x79a52dca3703c9)) (q (w 0xe0252ec209026a 0x1e643d34a5f8732 0x298e11b81f694c3 0x299622e8a0103cd) (w 0x299e40f88210fc1 0x7da534c14303e5 0x29a444e4a6b8286 0x29be06181f494db))))) (q (q (q (q (w 0x1ebc538c7e70fc9 0x117453ac61314e7 0x1f1e40487c694ef 0x1f2253cc35908d9) (w 0x14243e4c7890fce 0x287c3094a7b860a 0x207c41087a894fb 0x2a0641487d294ff)) (q (w 0x1cfc3cf4a838fbe 0x2a1e410879a950b 0x2a143ec4a898eca 0x25ac46a8016950b) (w 0x2a2e540881c91ab 0x2a3647a898b002d 0x23264a788c9002d 0x236646c896f002d))) (q (q (w 0x231649a88c5002d 0x11a423682ef08a5 0x17dc2f98496951f 0x17de2cf8a168be7) (w 0x1e1a50bca7308b9 0x1eb418287878e7a 0x6d400681b29523 0x6d629d84968367)) (q (w 0x6c600880150361 0x237624b88dd002d 0x2a4e4ce86e51235 0x230648c88c1002d) (w 0xc5a3c5c7410f15 0xcfc2354a958586 0x2a66410881e952f 0x1bfa39fc73f0ed5)))) (q (q (q (w 0xf3c4df476b8552 0x7d254dc91f12aa 0x2a7e0d58a9d8172 0x120a550c0c3062d) (w 0x23d413b4aa38f6a 0x1b9445c48f593b2 0x1ce43bb4aa5913e 0x2dc0fa473984c6)) (q (w 0x2a9e09c81f28eef 0x28643ef4aa9834e 0x2e44644aab860a 0x96c12f83c8955b) (w 0x2ac605b81f8955f 0x2ab44a84ab38356 0x11e423e8598955b 0x2ade06181f8956b))) (q (q (w 0x2ae648a86e512c5 0x2aee48f86e5137d 0x185a55ec34d08cd 0x2a4422e461794ce) (w 0x2afe0d481f29523 0x1f7c560c8290f85 0x1f52562c5091587 0x1f1c3b44ac79042)) (q (w 0x11aa565c5091593 0x19c0624acd86a6 0x1ba567c51b0a2a 0x2b4627785eb0366) (w 0x2b4e210841f112d 0x2b564a0841f1119 0x2b5e449841f128d 0x5a56cca1103cd)))))) (q (q (q (q (q (w 0x5a56dc8bd11fa 0x5a557cab5155e 0xc5a468c96711a2 0x2b7e05d8add8592) (w 0x2b861828a3703cd 0x2b8e2ff844b03b5 0x1962572c25b051d 0x2b9e35486a50972)) (q (w 0x2ba61cf86bf0709 0x2bae14483450631 0x2504458817d1119 0x18c431a86fe95db) (w 0x2bc61bd83c295df 0x2bce25b84bd0d55 0x147425b84ed0abd 0x1cf44034af58a36))) (q (q (w 0x27042ee89a095ef 0x13dc3484af99112 0x12442af46918c66 0x20a43f84afb891a) (w 0x109c15d84069053 0x2bfe194845e95fb 0x199434b8a2f0fe1 0x1a9427b868e9603)) (q (w 0x2c0e13782ad0d56 0x50c582c22503e5 0x2c2650187f0960f 0x2c2e135827107f1) (w 0x2c363908a7f08b5 0x114a587c19703e5 0x53400b4b118742 0x18cc3474b1382a6)))) (q (q (q (w 0x116c5308404962b 0x2c6640c872a962f 0x2c6e13180030ede 0x1aa258ec2b5057a) (w 0xaec1834b1f863a 0x2c8e06b81749643 0x1e06181878108b9 0x1cae396872b0005)) (q (w 0x200a396c7f10ccd 0x1d0c39647f19532 0x1d0e01a851a8e5b 0x2362401c6c70e3d) (w 0xb9c1694b258352 0x2ca64108782964f 0xf3c4394b2b8f36 0x298420343cf879a))) (q (q (w 0x119a596c45b14c3 0x2cc61ac8b2f88a6 0x243a599c26b04da 0x125a59ac9490576) (w 0x1d043d04b378a86 0x1e8621388868e83 0x1896130862f0c49 0x7da59cc7991039)) (q (w 0x28bc3e14b3b817e 0x201c39e87ac8f87 0x201e40487f48e7b 0x28be17482ef062d) (w 0x199a59ec29d062d 0x20843f94b3f8576 0x2d0e34f868c9683 0x1cec20c879b080d))))) (q (q (q (q (w 0x1e6e3a084028e77 0x1fca518ca310605 0x20643e547f39652 0x20643df47cb8f6a) (w 0x120c26587b50f7f 0x2ca625f80f08997 0x2d1648583291095 0x2d125a3c2fd0656)) (q (w 0x19cc3914b4593f6 0x12942cd84969693 0x160424b4b4b8b32 0x1a625a6c5a11696) (w 0x28a45724b4f8ce6 0x2d462f584969453 0x16625a9c4271101 0x125a5aac033006e))) (q (q (w 0x13d425b8b578b0a 0x2d6e061851896b3 0x2d7601780370a2d 0x2ab25afc4a50a29) (w 0xc5a556c951017e 0x9c41b24b6180d2 0x1aa4154865896c7 0x161c24b4b658d46)) (q (w 0x166c2d0849696cf 0x2dae254859896d3 0x125a5b6c22b0c3d 0x19c458f45b38b66) (w 0x2dbe1b383c8963f 0x7e25b8c26b07f9 0xaec4984b738b96 0x2dde2c1849696eb)))) (q (q (q (w 0x6d22f4c5e916a1 0x30c28e41b58a82 0x2d462a385148a83 0xf225bcc29f15c9) (w 0x215c00b4b7b9452 0xe84235485790c2 0x2c643da4b7d88da 0xf401d84830006)) (q (w 0x5740af811f0236 0xe6c234403b8422 0x2c6a01eca5f0702 0x5a08fc36906d6) (w 0xa941fd415f84ca 0x125a132c46b08d2 0x2940fa43698aa6 0xe061be83c886d7))) (q (q (w 0xf021fdc3cb0781 0xa3e13683dd051e 0x154e23682ef08d1 0x7d23dac4b70c3d) (w 0x188a52fc0a5046a 0x285c30846238c5e 0x180c2488604942f 0x181629c86148c07)) (q (w 0x166258cc7e71015 0xd2c18b4b7f8962 0x2e0e50f86109703 0xdd41e14b8583c6) (w 0x2e264108764970f 0x10145c5ca8903c9 0x187a5c6c4210416 0x116a5c7c2490a9e))))))) (q (q (q (q (q (q (w 0x13ec3474b91885a 0x2e4e1ac86a48d1f 0x149c2838ac30c19 0x2e5e3398662972b) (w 0x12d601584b5008d 0x1f525ccc23b08d1 0x171450387d59712 0x16bc24b4b89831a)) (q (w 0x16b42d94b9b8b6a 0xda62a683688b67 0x2e76263817f0b89 0x1aac35182f30d1d) (w 0x1fd440487d6973f 0x1a9434384968feb 0x1c242bc480995e6 0x287c30a4ba18e1e))) (q (q (w 0x14a45d2c1e51747 0x5f40f14ba7812a 0x20ac0ff88529753 0x3b401380469757) (w 0x17542e24bad81e2 0x2cf659e831a975f 0x2ec628d802f159d 0x2ece03580630a31)) (q (w 0x170c5daca830c21 0x2ee611681f6976f 0x1a523f2cb190fc9 0x7ba58cc6490a66) (w 0x14120f7c0a5045a 0x78a5ddc6151586 0x149c34a4bbd9746 0x22740cc887a977f)))) (q (q (q (w 0x241a43dc209042a 0x2f0e4878bc18dc6 0x2b925e2c35708d9 0x111c2344bc7853a) (w 0x2f2e10488589793 0xfa614583e9078d 0x7e23ddc7bb0905 0x29fc3914bcd8172)) (q (w 0x2f463d88b90979f 0x90c2364bd38fd2 0x2f5e28f851497ab 0x2f6628c80310a29) (w 0x18325edc4270809 0x119a5eec6950fca 0xd41e34bdf86b2 0x149c34c4035806e))) (q (q (w 0xf0c0198ae497c3 0x1f843064be38782 0x184a40fc81f1042 0xa941e34be59506) (w 0x2fa61f183c097cf 0x120a5f5c1110785 0xbc28d47b78f6e 0x2fbe08185c297db)) (q (w 0x4f45e5cbcb1139 0x23f445e80171626 0x2c4e37d83c2917b 0xf1a5f8c18d0811) (w 0xa8c32b4bf387da 0x2fde0c685c497eb 0x2fe62cc81490b75 0x184a3dcc7b90905))))) (q (q (q (q (w 0x2545fdc5071586 0x120a5fec529041a 0x2b1430a44838f96 0x1f663f387d88f97) (w 0x18423e9ca030fa5 0x168c48747e797a6 0x2540f24a039782 0x2f4e1e6845e958b)) (q (w 0x2b2e04a8acb03c9 0x29625ffc47f0c49 0x11e43124a598542 0x188e13086228c4b) (w 0x1b6a1c2c25f0709 0x18d436e46db8c6a 0xe0e12f83828dbb 0xb3a2bcc47d0af1))) (q (q (w 0x97416942cf84ba 0xb4612e82d085a7 0xa4226ec47b09b9 0x97c1c3429184b6) (w 0x29363188a4c870f 0x1b7a255c4790955 0x11ec27046df8c6a 0x1a36319868c89c3)) (q (w 0x138a26fc47b09bd 0x11ec4fe44e388f6 0x195e318865693fb 0x1962345c6330d15) (w 0x97c57446598c62 0x2d1622a8b4495d3 0x2e82593c25d164d 0x11c42514ba188fa)))) (q (q (q (w 0x133e23984ce8947 0x1b3a266c4730999 0x95c1b846cf8c5a 0xa16129828486e3) (w 0x15a233dc62b0cf5 0x94c143456988ea 0x128623884a0850f 0x2b8a12cc2590c41)) (q (w 0x18cc5a146218106 0xfa60a283e895c7 0xf2257c479095d 0x95c3c7403d84be) (w 0xa3e134828e8f1f 0x2d2a568c5f915a1 0x95458e4b43956a 0x2d2e55a8b4c963b))) (q (q (w 0xa39ac7350005 0x1cbc00147378e6e 0x1cc639880028e5f 0x98a001c7330005) (w 0x1dc413147338ede 0x1dc63b982628edf 0x1bb2131c77504c5 0x20843af46ed9026)) (q (w 0x1d5e40b87568ebf 0x1d623a7c7b30e9d 0x1ecc3b047598f66 0x1dce40c87788ec3) (w 0x1dba397c81b0e5d 0x2044398476f9036 0x1dd640887b68e63 0x1dc2001c7ff0005)))))) (q (q (q (q (q (w 0x1f743a447718ffe 0x1de63ee87ce8e93 0x1ee239ac7dd0e69 0x1e943bf47b38fba) (w 0x1e563d287948eff 0x5a39bc7a50e6d 0x9a400b425b84b6 0x986130801684d3)) (q (w 0x5a12ec25d002d 0x99c00b425f84be 0x1e96465801684cf 0x5a3dbc8db002d) (w 0x238400b47b99136 0x1f7647680168f9f 0x5a3ffc8e9002d 0x23c400b481190f2))) (q (q (w 0x205e47280169027 0x9da00bc831002d 0x3c13b40098012 0x4e0098276801f) (w 0x96213bc8cd04ed 0x188a12cc62908ee 0xa8c526447788fe 0x98623f82609033)) (q (w 0x1eda3d2c46f0f49 0x25d413b47b792e6 0x206e27b8ae284ef 0x1f3a3dcc8a50f71) (w 0x260c3ee47cf92f2 0x1ffe4bf87fe8fbb 0x204a408c8831021 0x25ec40b4813930e)))) (q (q (q (w 0x5e41d8016902f 0x2e9a410c4fd15a1 0x2b1c3e24831841a 0x9ac32c86aa8f8b) (w 0x2d9443ccb1505e6 0x232e0c18bda9137 0x2b92466cb390e3d 0xbc1e448db8052)) (q (w 0x3c004825e91c3 0x23a620f845a91cb 0x1e4a476c4fb0d51 0x1de61b885690ef2) (w 0x2dea3c9cb790791 0x199a478c0070222 0x1cf434c49738802 0x2b462c983c2949b))) (q (q (w 0xf1a571c7d503c9 0x1a0c5b24b4d84f2 0x2f6e56481e4974f 0x5dc0fa4c018a16) (w 0x30162e28c038112 0x146c28a806709c1 0x1aac1798b14980f 0x1f542e34c098d46)) (q (w 0x303621587389817 0x60c3918a8b0b89 0x752607c4270bba 0x30460cc81f500b6) (w 0x2e72609c44308d5 0x2bdc34c4c158bba 0x4141d3812c982f 0x30660f981d503b2))))) (q (q (q (q (w 0x17e42a7823f0c3d 0x2936526845c847f 0x1e3a60dc17703b1 0x2e2c2034c1d8532) (w 0x4c0048ada9717 0x2f6c2834c1f801e 0x6da610c09517b7 0x14ac5ed4c23800e)) (q (w 0x52c1e14c25812a 0xd9c5154c2786fe 0x30a63398c0e9457 0x16640a7815715b5) (w 0x30b614e83c09857 0xc74617c41908d5 0x24424f85089863 0x30d60aa889c9867))) (q (q (w 0x1c8446586b70b85 0x78c500845a986f 0x1a543e185049873 0x243437389068f87) (w 0x30f6017825a9877 0x7da51cc3671471 0x8c45354c3f8156 0x11a417783628463)) (q (w 0x10cc2354c4188da 0x19cc34a4c4386a6 0x17740c18c36988b 0x311e35a871e986f) (w 0x31260bf85dd0b85 0x2e62478c11711e1 0xc742354c4b87ca 0x764083812c989b)))) (q (q (q (w 0xc42cc4c4f83ba 0x198c16e867a98a3 0x307e4828c1e8cc7 0x128a241c4830ad1) (w 0x29c430640218042 0x17f42ff84968947 0x17fe39c87fc8bfb 0x170a3fec22108b5)) (q (w 0xd742354c538ac2 0x315e3e6856898ab 0x316635484b90d49 0x120428380210a09) (w 0x1cbc3e687bd0ad2 0x7c2010c1010006 0xd7423644818286 0x51c5e54c5b847a))) (q (q (w 0x18420a3c8bd02a6 0x2f2e39088bd94ce 0x116c62eca730c21 0x318653e81e298bf) (w 0x187a631c1130785 0x319e2cd8c6586d2 0x31a63b28ac71891 0x203a635c37d0781)) (q (w 0x179c3094c6d8e72 0x17c42f7849698df 0x31c636386fe8bdf 0x2164052821f1065) (w 0x7cc53681f5028e 0x119a536c1fb113a 0x299c3914c7387ce 0x31d62f384270c26)))))))) (q (q (q (q (q (q (q (w 0xf241e383990709 0x27f62c089fc98ef 0x125a63cc651092d 0x125a63dc5a70b3a) (w 0x11b22dcc5b90b62 0x5f42034c7d87ee 0x32061fb846898ff 0x1172641c42108b5)) (q (w 0xf8437f4c858842 0xdec1e44c878db2 0x322e173835e9913 0x285a646c829172d) (w 0x2a0c2e24c8f8842 0x324e3848c3a9923 0x20ca64ac51f0d51 0x147c29486a906aa))) (q (q (w 0x149c3398bdc992f 0x63461a859897bb 0x2a0428285c50932 0x325c30687df1582) (w 0x1b141bb8c1f0d0e 0x2b4261ac70d11f2 0x23dc61acc350d86 0x31ec48386eb0c46)) (q (w 0x131c61d890511fa 0x242c32986f90dfa 0x24242ea864517ba 0x32343ef4c979786) (w 0x149c5ee860d0c6e 0x32361108c8e97bb 0xf9c60f86d51869 0x323447d835306b2)))) (q (q (q (w 0x1c3452a88f9063a 0x23f44828c7b1876 0x216448386eb11ee 0x242c2ea8bc30b56) (w 0x131c2ea890717ba 0x2f761aa86ac9787 0x188c5e14c1f8d0e 0x244464b890911fa)) (q (w 0x18525e1cc931206 0x1c0461d4c3594e6 0x184a5e1cbc3191b 0x4d40f14c978fca) (w 0x24043858c3a9933 0x1fda5e1cbc31937 0xbc40ee4c9d94e2 0x31162938c44993f))) (q (q (w 0x2f8a650c43308cd 0x7842e14ca386fa 0x2f0e5018bc2994b 0x7d261bc427186d) (w 0x1452653c0b3044e 0xaa432b4ca98986 0x32b633f84969957 0x21ec059814703ed)) (q (w 0x87c44e8a6d1066 0x1e320a3c1fb0412 0x2b6a19ec33d0ede 0x13323c6c0af0152) (w 0x2b92266caa30f7e 0x4941d547bf8ca6 0x20ce3f28698824b 0x1e3a43dc0650a31))))) (q (q (q (q (w 0x130c28c4a6d8716 0x191418e8696995f 0xf9c658c6ff08ce 0x23ec48386eb11ee) (w 0x19cc38688f90842 0x1f8c57b890f0832 0x2a6438e86c70e46 0x23ee48486730fc2)) (q (w 0x2442484c23d08d1 0xf9c23448fb91f6 0x51c2d588589967 0x32d64878bc311fe) (w 0x184265bc3f71731 0x240c64988fb196a 0x30ec380890b1876 0x242e2778b5691f7))) (q (q (w 0x281a47dcbc111f5 0x31b43674c938eda 0xdf4514838098db 0x282e2698a0a9453) (w 0x30aa65ac4f10d45 0x28f444e4a4f949e 0x135428c80890172 0xdfc58986c4913b)) (q (w 0x293c254859515b6 0x293e47e890518f6 0x15842c88ca90b81 0x2404311889d149e) (w 0x241463d870b0e12 0x23dc38688f911fa 0x1db454089070dd6 0x51c30887e90fbe)))) (q (q (q (w 0x16ac63d88590a7a 0x2f0c47f890511fa 0x51e47d8c3b1206 0x2cda311c4d30a29) (w 0x194460448598a7a 0x2d7a44ec4970a86 0x51c48748f98a86 0x129460341479782)) (q (w 0x21e6278887891f7 0x2d9247fccb51811 0x8a4235487990f2 0x301c2598c089203) (w 0x150c245870b0e12 0x13be2778b76920b 0x173244ec53d1139 0x326a289c5990a26))) (q (q (w 0x240c0a389110baa 0x240e2c08578828f 0x1a6a0a3cc8d028d 0x14e430289118fca) (w 0x51e5018146949f 0x101a501c14b03e5 0xd9c1e04adb950a 0x2cde3418c7a9627)) (q (w 0x1b725afc5a10be5 0x2f0637f8b778b0e 0x20ce29c88330c09 0x2f2a5e1c3a90dfd) (w 0x1852615c5e70432 0x5040fb4c3b9222 0x326e05981f6991b 0x170a654c4f30109)))))) (q (q (q (q (q (w 0x54c0fc4cb58306 0x323e2ea8c8e9973 0x1f9a65dc1971181 0x179c50b47e78bce) (w 0x29d46424cbd885a 0x109c3914cbf8baa 0x12a42c08a2c9983 0x66465d4cc396d6)) (q (w 0x2f3e5e78c849977 0x317a39ec73d169d 0x62439b4cc587b2 0x10a422d4cc7830a) (w 0x116c1ca87209993 0xc8c3994ccb8852 0x29846424ccd863e 0x62c39a4ccf8842))) (q (q (w 0x17d424b4cd1830e 0xf4422d4cd38bf2 0xc8c1314cd58836 0x3c4604cd7863e) (w 0x2eda66cc9230026 0x2466c4cdb8bae 0x33761a7831699b3 0x337e1118329197d)) (q (w 0x32460c68c910c19 0x1472670c343062d 0xa4418d4ce38176 0x40c3c74ce5967a) (w 0xc64593831a99cf 0xde61bc86c4964f 0x146a674c66d0d51 0x13b42704ceb8186)))) (q (q (q (w 0x184454185c099db 0x6ac0d388c099df 0x33ce561850699e3 0x11b266cc92319b1) (w 0xd446094cf587e6 0x33e621f846899ef 0x33ee221843f19b1 0x11b267ec2a30521)) (q (w 0xbbc3544cff8466 0x340e3ef86109a03 0x7540eb82f50109 0x34161968302810b) (w 0x3362683c18315f9 0x792684c3ef07e6 0x16ac4334d0b82fe 0x12254dc3cd1536))) (q (q (w 0x21da024c1730556 0x2ce45a44d0d8432 0x145a59cc42715fa 0x146a687c4a9015e) (w 0x2d22688c4a9015e 0x2b9a30bc5390c2e 0x28c2689c26b0686 0x1572518cb4f0576)) (q (w 0x298422e4d1589da 0x345e087825e94c3 0x2c9a676cced0a35 0x146a68cc31b00d2) (w 0x12a45b5854113fa 0x2afe0a68abe93fb 0x166468dc4b10955 0x2c6a68fc5751a3b))))) (q (q (q (q (w 0x1cf46424d2185b2 0x137c2e64d238676 0x97412d831a89bf 0x11e423d85409a4b) (w 0x30c0a989fc9a4f 0x34a60898b7a93fb 0x26e2695cb2b080d 0x2a6c48f4d2d8e12)) (q (w 0x34be2c08b6a9537 0x100a592c1ad1649 0x1fcc3334b2b9656 0x34c60a681f28fe7) (w 0x7d2699c14d10ad 0xe141e14d35835a 0x31dc572826d053e 0x34e648185989a6f))) (q (q (w 0x2c6e141827d1635 0x2ce264bcc97169d 0x2bbc4ea4d3b8bce 0x129427a855e9a7b) (w 0x28b269fc51d0a32 0x1462516c5810b22 0xd4c6504d4189aa 0x1cc43a580709a87)) (q (w 0x1d2e213889080e3 0x351617682f900dd 0x346e2cc80311a35 0x351e69b802f18ed) (w 0x23ea6a4cb2b060d 0x2dea47dc48b096e 0xca46424d4b86fe 0x32be28f8cae9a9b)))) (q (q (q (w 0xc0420182791625 0x345a589c78b0e82 0x353e1e383c102a2 0x150c60484b30a35) (w 0x9ac14e8b2e8967 0x544572826d0a87 0x32b2597c3c30782 0x9e45b74cad95e6)) (q (w 0x354617d800e96df 0x354e397877b050d 0x46e0c0811b037d 0x20ba0c0c6510d45) (w 0x20f26aac0970142 0x35566aa88a70126 0x256c6abc6eb1229 0x246c37589949ab3))) (q (q (w 0x247c37589b69ab7 0x357e295869a9abb 0x358649486eb13b9 0x149c679ccf30c29) (w 0x228c10688389ac7 0x66c0f94d6592aa 0x229c0be88849acf 0x179c3084d69926e)) (q (w 0x227c37588b09ad7 0x278c375892e9adb 0x35c629385069adf 0x35ce426834b12c1) (w 0x274400780090fb9 0xd1419f80089aeb 0xd1419f88e49aef 0x35ee17482d29af3))))))) (q (q (q (q (q (q (w 0x24fc00780091189 0x35fe05e81f69afb 0x30a26c0c1a9154d 0x96c1894c29898e) (w 0x9dc007800904ba 0xc4c0318c3c9b07 0x4c6be4c3d862e 0x105c38683829afb)) (q (w 0x360e0098d828707 0x22bc004800f0f71 0x23226c2c8af0026 0x2564004800f0026) (w 0x362605e88c89b0f 0x1a9435584f71629 0x103e20783129b17 0x363605b80bd04d1))) (q (q (w 0x7da6c4c0b71b11 0x6ac4644d8f82e2 0xa7c1894d91834e 0x8b461f4d93854a) (w 0x365608983c8845b 0x365e18d82c5164d 0x26626ccc6851a25 0x225a6cdc5290a72)) (q (w 0x23626cec5d50bae 0x367e49d81ab034e 0xff26c7c1411b1d 0x19626d0c2510b46) (w 0x173438a4da3897a 0xe42d380489b4b 0x24ec2eb887e8093 0x36a656085069b4f)))) (q (q (q (w 0xc4c05e829f0521 0x1fb412c4dab862e 0x131c2824dad8e72 0x36be0cb8d308a0b) (w 0x17e430f84f903b9 0x36ce2bb8d1c9b63 0x5a698c1a71a61 0x36d605e80b1016e)) (q (w 0x7e26dbc90316a9 0x2aba6dcc153017a 0xa341e44dbb82aa 0xfc41fa80089b7b) (w 0x2940558aae9b7f 0x240c68d4dc182aa 0x6bc55780bf1b87 0x17bc0ed4dc58356))) (q (q (w 0xc601881f89b8f 0xc26e4c0c903f1 0x12442dd403182a6 0x179c4d84dcb8916) (w 0x34e26cecd9d110e 0x10c42344d398e1a 0x105620a831a9b9b 0x2be26e7c34504ed)) (q (w 0xfd42364af99b3a 0x374610f88329b3b 0x15562a78555092d 0x374e1a483431b09) (w 0x3756337870917fd 0x375e37f84bd17e9 0x12442ae4dd996ee 0xc2618483c09bb7))))) (q (q (q (q (w 0x377605480af0f71 0xb4a6efc5270c25 0x9ac6c9831900ca 0x1a5a14fc2a5053e) (w 0xd6c6c24d938c8e 0x10dc2334de186aa 0x378e37388b0886f 0x22da6f2c6590d59)) (q (w 0x378c45b4de78dce 0x37ae26388a89bd3 0x283a6f6c4c70b89 0x1442034a0f863a) (w 0xaec50c87990606 0x37be15d866480a3 0x6e26f8c5d51151 0x2d428c4df380d6))) (q (q (w 0x9c42284df58a92 0xf9c650444f889e 0x17f4225872888a3 0x37e61f383c09bef) (w 0x37ee13982f715cd 0xf1a6fec3e308d9 0x36545014dff82aa 0x45c1c24e018296)) (q (w 0x38161cf86c11c07 0x12e432b86a1062d 0x381e26389ea8973 0x1732704c14f0f71) (w 0x119a705c5eb09ae 0xc4a706c33f088a 0x43c1c24e0f80ca 0x31ba708c3c70782)))) (q (q (q (w 0x8ec41788770a72 0xf1a637c1fb0486 0x385614e8e138292 0x385e221843f1b09) (w 0x3612707ce0f0631 0x361270cc35906a6 0x22c26c2c3f507e2 0x161c6564e1b8dc6)) (q (w 0xf02656cd8b0dfe 0x2aba70ece11081a 0x55452581ab034e 0x12ce24584b29c3f) (w 0x388624584e113fd 0x362a711c21b197d 0x7f464c4e258ca6 0x3c00988169933))) (q (q (w 0xfd41f889c91b7e 0x2bc60a58af09b7f 0x22aa713c0b715b9 0x2916522882f0446) (w 0x38a61ac835319b1 0x38ae49485271235 0x38b61a8835719b1 0x216a2f5c5eb16d1)) (q (w 0x28448d4e2f8b4a 0x38ce29386149c63 0x29de20f821b14ed 0x4e609c813f1181) (w 0x32a240dc2f31035 0x18cc3474ca980c2 0x2fd63188bf48d1f 0x34223c6c0b50f19)))))) (q (q (q (q (q (w 0x29146b24d0987ca 0x242e23d890a948b 0x3772277c47d09dd 0x50409c4d658166) (w 0x307e2a88c1e8273 0x8b2472c01311c9 0x9cc6cc422d827e 0x37761628ce09b33)) (q (w 0x2a6a6dec1571b79 0x2c2fb4a9b88aa 0x120e23a84829c6b 0x28b2266c4730999) (w 0x2bbc6eb4a2d88fa 0x32f610d8cbc9baf 0x346a6fbc2731bed 0x9ac7124e37805a))) (q (q (w 0x202613988089c4b 0x2c6a661c00b1985 0x5c46d04b1b84a6 0x239613b88e482e3) (w 0x344a69cc7131a71 0x8846624d1384e6 0x31be1178c6e998b 0x28a6d0c2ed0d19)) (q (w 0x35f2051c7310e9a 0xb4628474d927e 0x35f639f81e498a3 0xc4271cc28d18ed) (w 0xcc0fb4d7b9af6 0x308e0028c229c77 0x247a71ec03719f9 0x8cc11b88350a72)))) (q (q (q (w 0x390653886109c7f 0x11042334e438bce 0x391e6c18e4587ba 0x39264cf852910a1) (w 0xc4c70782ed05a5 0x39361ee84669c97 0x2e1a727c48b1629 0xe6c1e14b878296)) (q (w 0x394e08983849ca3 0x2b9272ac5611a39 0x387472bc385000e 0x18cc3524e598736) (w 0xb41e34e5b8c62 0x393e72786589cbb 0x1f8472fca991691 0x398e0cb8a029cc3))) (q (q (w 0x7e41e1839f1ca5 0x39966eb83c69ca7 0x30f2733c2151101 0x53c12e4e6980d2) (w 0x22ac124882e9cd7 0x278c32389f69cdb 0x52c6318a028c8f 0x39c60cc81f49cdf)) (q (w 0x5040f94e73816e 0x2f261148bc89ceb 0x33e201dc04b0075 0x351c5254e778452) (w 0xa3412d4e7982aa 0x5446924e7b9a9e 0x14ac4c74e7d8296 0x2c45234e7f9082))))) (q (q (q (q (w 0x30405d87b8948f 0x3a0e1ba83c09d03 0x3a1637f839f0785 0x3492743ce1708d1) (w 0x35dc0078e898026 0x3a2e19f834504ee 0x35dc00780130f9d 0x204a746c345067e)) (q (w 0x2754004800f0026 0xcfc1ee83e71d1f 0x36540fc4e91854a 0x318e0a58c629b2b) (w 0x30c73d8e7d156e 0x19cc4194e939a4e 0x3a5e0aa8ab49d2b 0x19a274cc4c70b8d))) (q (q (w 0x13fc6044669898e 0x17544b24e9b8d46 0x3a7e05b8a4a9d3b 0x92a260c4c1008d) (w 0x3aa750c54b0a8e 0x10c46c14ea3816a 0xd4c2284ea58866 0x3aa60a483c29d4f)) (q (w 0x31aa755c5f916d1 0x2762651cca3053a 0x3ab64ea89d10d92 0x204c54686c91ae9) (w 0x3ab4004800f0026 0x3ab62ee888c8d93 0x24007801304c1 0xdcc47242618c5e)))) (q (q (q (w 0x3abe009825a8c5f 0x3282758c277001e 0x17744d74ca1867e 0xa247524eb3912a) (w 0x3ade3b887a29d6b 0x3ae61fa834508cd 0x377a75dc0370a35 0x4cc39b4ebd9cc2)) (q (w 0x2d243f88b4e9d7f 0x10e41b984168fe3 0xd441ab862e9d83 0x3b160ab83c69d87) (w 0xf0a763c19f082d 0x18bc1e14ec9829e 0x2d3a765c0330516 0x36f47044ecd8fca))) (q (q (w 0x39760178e5c9c13 0x1b761be83730db9 0x3b22760c1a31d81 0x31bc4554ecf86f6) (w 0x3b46196882e98df 0x22e2727ce4f1b15 0x194c5e04ed38dc6 0x3b5e1be8de89dab)) (q (w 0xc0a76cc6cd04c5 0x54c6994d2b9a56 0x3c00988569db7 0x3b76434800910d2) (w 0x4c0078009102d 0x18e46af4edf9392 0x6343b48acb15ee 0x2b2e04a852b147a))))))))) (q (q (q (q (q (q (q (q (w 0x3b86009800904b9 0x4c007800911a1 0x1a7437f4ee39326 0x25c2638bfa9dcb) (w 0x23644688bfb8a52 0x2354350861b0a2a 0x1c142e786ff12f6 0x5c77287290e06)) (q (w 0x4400a847b11fa 0x23f60fd800b08f2 0x1f74773c6e70f9d 0x146404b89369dd3) (w 0xc1415d8089106e 0x60c2044eeb8602 0x22344ef82bb06da 0x1e0c54386eb1282))) (q (q (w 0x1b9c4924eeb9dd6 0x3bac777c92b1ddb 0x25c28c89949dd7 0x1e743c38a430112) (w 0x2c741b681830812 0x25dc42389df1386 0x9fc13d8941111a 0x9ee7758eef0502)) (q (w 0x26b4775c6e7134d 0x14d4266427b84f6 0x183c15c85630a52 0x29c42048cb50b8a) (w 0x1e0c3c48a87158e 0x14644cb45638306 0x158c1828089012e 0x279c4d4836d0502)))) (q (q (q (w 0x271c4a189271372 0x9ec447884913b6 0xeac0b5812a84f7 0x3ba41c380090257) (w 0x4c1c4827a86db 0x51c0fd836d01e6 0x4c3df8e8284f7 0x514125436d800e)) (q (w 0x221a0a2cd4f078e 0x79451e856382fa 0xd745aa81448c1f 0x9ec1b685791dd2) (w 0x1c143818701063a 0x17f448586a10b9e 0x1bfc328849709ca 0x23f42c286ef1a7a))) (q (q (w 0x186c5ef835d06a6 0x1c1c23384690e52 0x5541254145957a 0x4aa13dcd3702ca) (w 0x34007827b070e 0x186c2fe8145000a 0x161469e86ff0ca2 0x1bbc38387010e52)) (q (w 0xd741a9846911fa 0x4ae55e8bdf08ce 0x51615d87f31485 0x4ae2338ee50255) (w 0x96c37483c11c51 0x246ba835304ee 0x1b644728013001e 0x2f7c09586350da2))))) (q (q (q (q (w 0x31c2095c46706a6 0x1ba46ba427b8c8a 0x1bbc69e80130e02 0xdb60958441088a) (w 0x96c1b683c119b1 0x3c47280130012 0x111413b86ef1a7a 0x2e4a1b6c12b0882)) (q (w 0x4ac32986ff0e4e 0x1b4437f412b86da 0xe1e2d5824a86db 0x1c9e4c784c71341) (w 0x25023f9c6410a11 0x1b9c4ed48fd8dce 0x125a5c9c9e71217 0x158a5efc4b70aa2))) (q (q (w 0x131c5c44563831a 0x38a637587ce98e3 0x360a772c6eb1389 0xa447074ef19cb6) (w 0x3bd604b899a9de7 0x3bde37486eb13bd 0x4ac1f38eef9dde 0x1ba4492412b8e02)) (q (w 0xaec4934ef98dce 0x1b844094efb9226 0x4c00488d89dfb 0x8544154eff801e) (w 0x1ba44964f018432 0x1b944954f0393e6 0x26fa781cf030dc2 0x63443b4f058dc2)))) (q (q (q (w 0x5fc43f4f078306 0x81410488409e13 0xc0c51b8a3c9e17 0x3c3e00780169e1b) (w 0x3bfa788c15503ed 0x243e74eff936a 0x3c4e4e2800f0026 0x141a6bac0131ae9)) (q (w 0x2f8a3e4c3030f92 0x3c562348e599cb2 0xf0a78bc0931e19 0x3c6e1b38f1982aa) (w 0x6e278ec54b0d55 0x348278fc011002a 0x14e182830100a6 0x11aa64cc17d1931))) (q (q (w 0x161c36f4f218466 0x3c96195845c9e47 0x247a353c54b0d4d 0x2b82793c6eb02ae) (w 0x24c56c4f298142 0x1e544074f2b8652 0x1b3e1c883710d9e 0x1e56032805b1aa1)) (q (w 0x203e5a389fb12bd 0x290c493828113b5 0xa941b04281860a 0x27ee3398dee86c3) (w 0x2d1e49387091255 0x354643582071161 0x39ea796c34b08d5 0x3372578ce2715e2)))))) (q (q (q (q (q (w 0x9c45b84e278162 0x2b6e56d85c496e3 0x3cbe0c6809303c9 0x1eca798c2bb1e2d) (w 0x10a46064f338bbe 0x178c2ef87ba981b 0x3cce2f18f329e6b 0x3842595cb2b0601)) (q (w 0x7c1434f378d5e 0x185279cc3010606 0x3ccc38e4f3b8a66 0x329e0cd8ca69e7b) (w 0x178c2ef85270995 0x2d245a78f3b0baa 0x1ebc54c8af714e2 0x132e22e87a90f5a))) (q (q (w 0x2a9a79dc07303a5 0x1dcc79c4f3f832e 0x2c40fa4f418e66 0x3d1616683169e87) (w 0x184a56ec0a715b9 0x2ec18b4f478baa 0x30414683189e93 0x3d360cc836a9e97)) (q (w 0x2f2e5e586f318bd 0x2a462fc4d90a31 0x3d460c4872a9e9f 0x2c7e3918b1f08b9) (w 0x3d4e22d87d317ed 0x7e27aac23f1735 0x197c2e24f5782ee 0xac45c04f598e46)))) (q (q (q (w 0x10fc1f78b989703 0x7a654481e89eb7 0x11727a3c5391e8d 0x39043cf4f5d863a) (w 0x109c0be85e7080a 0x6342ea8c609ebf 0xe6c1cc8abc9ec3 0x3d8e17881d28733)) (q (w 0x33f27b2c7d51739 0x175c65a4f67805e 0x16b62d68c649ed3 0x1552632c5390d31) (w 0x10122d7c61f0b5e 0x206a7b5c45b075e 0x206e30f87290e06 0x390267ac22f19e9))) (q (q (w 0x2b127b6c79f0bae 0xed42014f6f8eda 0xed650c87990602 0x29441d783b11655) (w 0xebe21083b50f4e 0x1aa457984fb092d 0xed61ae8f1c8763 0x1c82528c1851ea1)) (q (w 0x17e42d94b2b8baa 0x26439a4f518c3e 0x16141d84f71813a 0x3dce2a386aa8763) (w 0x2fda51bca370605 0x132c3334f75898e 0x20a415d867300a2 0x1084195845d0f4e))))) (q (q (q (q (w 0x1aac3438c7880a3 0x31e65ef84cb8d52 0x2f8a7bbc2bb0805 0x3fc5364f7986ee) (w 0x3b27bdc4070806 0xe7c6ec4f7d80fa 0x28e42024f7f9bae 0x1d8c3cc8a071f03)) (q (w 0x3e0e0c6845d0f4e 0x3e1670782d30625 0x32ae1b684bd1955 0x321c7c3c4bd0cad) (w 0x17fe2ff867a990f 0xf0233dc6f50d2d 0x1a5a7c4c39b0742 0x28451e4f8b8de2))) (q (q (w 0x339e1c58ce69f1b 0x384259fc4c7167d 0x18dc34b4f8f8512 0x9e409783c69f23) (w 0xc127c9c30703ce 0x9142d74f958c76 0x16be15d8d2a848b 0x3cba695c07d03b9)) (q (w 0x1a927cbc5d51706 0xb940384cad995a 0x4c409984eb009e 0x2ea40e084070e46) (w 0x1db43b087411532 0x5f421387e90fc2 0xf9c1a68be2809f 0x27dc2ea89ae80e3)))) (q (q (q (w 0x13ae510861485cb 0x6527ccc2c10c5d 0x2b827cdc7310eb6 0xc640a34f9d8126) (w 0x3e8619487809f3f 0x27c275bceb7085d 0x2ec59e4fa38a72 0x3e9e02f81da9f4b)) (q (w 0xc6a7d4c09314c9 0xca47d44fab8182 0x20f4293884a9f53 0x14a44234d9b9b36) (w 0x2e127d7c9951f5b 0x2746684b8582fe 0x1b762c586dc9f63 0x18542ea85291319))) (q (q (w 0xd6c3554fb38c22 0xc5a7dac54b0ca6 0x3ee61608fb78682 0x79a718ce31113d) (w 0xa2418c4fbb8142 0x3c7704fbd868e 0xd6c4724ee184ee 0x175c5c24fbf86aa)) (q (w 0x35d64e88d74970b 0x3f0619480970f01 0x2f8260bcc170ed1 0x29c430a4be18656) (w 0x3f1612d83c09f87 0x2f865f087e51bbd 0x377a7e3c4c71801 0x20fa488c5271222))))))) (q (q (q (q (q (q (w 0x22ea7e4c8510baa 0x1bac4234df19be2 0x1b9448e4fcb906a 0x1b944974fcd935e) (w 0x3d946854fcf93ee 0x17942f087ba9ecb 0x179637288948bc3 0x337a7e8c76d1a15)) (q (w 0x20d44978fd38a52 0x26340c188849fab 0x9e41e583c69faf 0x2fca7ecc30508be) (w 0x1bac4a04bf38292 0xbfe17f84069fb7 0x3f763d7879f08ba 0x1cca2f2c5e510f9))) (q (q (w 0x3df214dc72b0536 0x18bc5f14f7d86aa 0x3f8672087889fbf 0x3c3e00480131e1d) (w 0x3f8e00280070371 0x5d27f2c18d1225 0xca47984fe7824e 0x3f1612f8fc49fd3)) (q (w 0x27827f5cb3513d1 0x1d4409b4fed8dce 0x3fc62ea8bca9fdf 0x3fce12a8253060d) (w 0x1d8c54387a71ed5 0xddc7544f6b8eca 0x1b944894ff587be 0xe561ca871e9fef)))) (q (q (q (w 0x26fc7fcc6e3136d 0x1cc43ad81929ff7 0x86c111882c8327 0x1d6e09d87b88e63) (w 0x3ff600880150f9d 0x3ffe4cb86731331 0x3c00480131021 0x400e70d88b8a003)) (q (w 0x1ffa0f7c19903dd 0x401600780090026 0x362a46dc2a111b5 0x26a2803c6a505ee) (w 0x752804c9eb0baa 0x1cd2805c44d05ea 0x1bfa806c18f0322 0x1b9c4b0500f8daa))) (q (q (w 0x1b8c4ad501192b6 0x220280ac9632027 0xaec5f850178406 0x40662eb888097e3) (w 0x1a925cec5d71739 0x68c464501b85ee 0x407e1738ee0a03b 0x1f6a810c17d03c9)) (q (w 0x2e765ce82031fa2 0x21227e8c7410811 0x408e4a188b31e5e 0x40964538f2f1079) (w 0x221c05082030c1d 0x409e49c898d1152 0xfcc68486e51d1d 0x29f4685502987de))))) (q (q (q (q (w 0xaec424502b8bae 0x834416502d906e 0x3b4445a502f8406 0x225468389ae9da3) (w 0x40c64a489e913ee 0x225445c817d15f9 0x409a819c94913ee 0x290c4cb50359a16)) (q (w 0xaec4f25037926e 0x28f445d5039928a 0xaec3cd503b9296 0x9c41b1479b8fd2) (w 0x3434417503d84da 0x2844504d0da05e 0xaec6a4503f926e 0x2664196883c9a93))) (q (q (w 0x410e1018ba8a083 0x183c81ad03510fd 0x40a61fb9028a08b 0x411e48986e51291) (w 0x119a565c9f91595 0x408c4d450499c2a 0x3e5e1068f96a047 0x1c8407b857f0d9d)) (q (w 0x6fc4658c49186e 0x1d7c5438ac71532 0x24c0ff8d0b0eca 0x8844af457f884e) (w 0x82442f46cf90de 0x88442a4c37841e 0x1b944f74c49841e 0x1bac435504b9252)))) (q (q (q (w 0x2446a504d90b6 0x2252827c013001e 0x214a828c9af170a 0x21da829c2090406) (w 0x41568298855042a 0x11a4233835d0495 0x40164e69004a0af 0x41664ca86e71335)) (q (w 0x416e41b8f8d107d 0xc1432782531aa5 0x26aa129c32d0d36 0x94a6a9c9451f1a) (w 0x269482742538dc6 0x4176373895aa09f 0x3c3a82fc3511e41 0x87c4165061908a))) (q (q (w 0x4002780cf0110a6 0x417a800cedd042a 0x40fc81a5063888a 0x179c44a50359142) (w 0x22142f3899ea0cb 0x18442ea8e48a0cf 0x179c44850698c2a 0x233c027506b93e2)) (q (w 0x1db47c68885133e 0xd7480248cf8fd2 0x41944fb506d86a2 0x41be75086a8a0cb) (w 0x3672838c6e11ae9 0x11b2839c357047a 0x334476c5075847a 0x4cc46189331292)))))) (q (q (q (q (q (w 0x18b40f381e5147a 0xaa46358bc09db3 0x31ae1f1826d053a 0x215283bc03f02b5) (w 0x20aa83cc20d043e 0x41ee83c882f0412 0x27a253cc3e314f1 0x185e42789ef0c2e)) (q (w 0x41f64f78c9713d1 0x400476e82151115 0x41fe7c48e10a003 0x42064ce86e31329) (w 0x420e4cf8fff0e45 0x42160f287d51bd9 0x74c0ec858d0259 0x421e5c18a068b1b))) (q (q (w 0xd4c6cd50898baa 0x34f4472508b86a2 0x8f41a88464a11b 0x304e11e8c12a11f) (w 0x4246221843f209d 0x422649b90891319 0x13aa849c23d18a9 0x3a5284acd551b36)) (q (w 0x3f2480489ab065a 0x242284bc7170baa 0xb41c04909888e 0x166401b8d1ca133) (w 0x2846b4509b878e 0x28c26b4c1e703c6 0x24c29c909d865a 0x119c1ab824aa13f)))) (q (q (q (w 0x9ac136845308d2 0x1bfc2d38656a143 0x409a852c3e72147 0x1fa43b69035140e) (w 0x2e22853caf90c22 0x413c47a874d0baa 0x429e30590a6a153 0x2a048228ca5204d)) (q (w 0x18443f487df0eda 0x32963058af9214e 0x3a3c853c6e31389 0x233c81350ab91ca) (w 0x11d43f4876d206a 0x1f457c8ca50c22 0x42b6065835101d6 0x3b8c76f84c72151))) (q (q (w 0x130c5c450afa09e 0x39247d9883ea163 0x76a7d9c61520d2 0x2be45c150698c02) (w 0x6345db50b38c16 0x32961048ca4a16b 0x23d43a685d52169 0x26c285ac209209e)) (q (w 0x118c7b1503ba076 0x28847d94f638886 0x42244cf50b79aaa 0x423e221908ea113) (w 0x11c402c825320f9 0x14242839097065a 0x79481d8d5320b6 0x1e2c3b68ac115ee))))) (q (q (q (q (w 0x1f7c3f181310266 0x3ecc85b90810fd2 0x94e1048d551b36 0x11c61a9901b08cd) (w 0x2840f38c132165 0x42dc84490af06a2 0x233c49a4c138412 0x32c63c846f12d6)) (q (w 0x110c57c824b0c22 0xd4c2ce846d08ce 0xddc35f908d214a 0x1bbc1f38aef17c6) (w 0x1c2c0ac860b05fa 0x4bc84d446f8412 0x2f8c1bb86c31826 0x354e384870b05fa))) (q (q (w 0x2bcc235823d04a5 0x4b42dd84431ec6 0x15842b68ca5216a 0x2dec0038fe316aa) (w 0x182c17e83ad0792 0xf74609812f02b2 0x1c2c384846f1aa6 0x409c23a88ce9ec7)) (q (w 0x1db457c8ca5206a 0xbe417b87e903b6 0x157457386150196 0x182c44d83530a3e) (w 0x156c856489b8412 0x1614472889b04a6 0x16ec24a84910b12 0x346c25a84a71fc6)))) (q (q (q (w 0x3d8c36185991a3a 0x354c1ee8c13025e 0x182c1d6870908de 0x94e104870b02b2) (w 0x4282237ce050dfd 0x426a253c35720ea 0x42dc09783c30d86 0x182c12983e3094e)) (q (w 0x94e385820902b2 0x156e2ea8209210d 0x18447e490971f45 0x2fc4424489b8c2a) (w 0x233e049883f106e 0x1fa43b6874103ce 0x6344d84c139136 0xbdc8374ca59296))) (q (q (w 0xd4c639846d0886 0xddc47286bf214a 0x354e17e8aef17c6 0x1d327b1c2091825) (w 0x3e8e82788f50ab6 0x78c57686e320a1 0x3e8c847901ba166 0x40d67b0874ca04f)) (q (w 0x147441f90b1106d 0x42cc0f380890126 0x41d6104860b15f2 0x11c2843c2fd17c5) (w 0x3e8c7b189050cb2 0x1c24843836706ee 0x56438582531aa6 0x13c43545097825e)))))))) (q (q (q (q (q (q (q (w 0x421c1bb9026a15b 0x8240ac8d53212e 0x354e097870b04a6 0x27ba813c32d192d) (w 0x18543028a230dc6 0x42be3088fc9212f 0xf1c57286c316d5 0x94c17e8d530786)) (q (w 0x42d413988589aa7 0x42c623e85610ada 0x42c4362858717f1 0x413a859c60b159e) (w 0x2ef281ac8f5206a 0xd4c5738d4502ee 0x1444286903504ce 0x1b7c2488c090a3e))) (q (q (w 0x11e42cb86c50c6a 0x241432c83b52166 0x55c09783dd0412 0xeec3848477029e) (w 0x13b4834463587ce 0x13d430050699be6 0x41a428e806303b6 0x1b1423e826700f2)) (q (w 0x40d436f812d0886 0x2b3c83a851f15f6 0x8240ac860b05fa 0x406e104901aa06b) (w 0x2ecc221807903b5 0x162c57d8fa304ce 0x165c36286df0b1e 0x4bc305903508f2)))) (q (q (q (w 0x1b7e11e8cf68b1f 0x18d480d858f1f46 0xeec0ab814f08ee 0xf7438582fd025e) (w 0x94c3848d5307ce 0x12a48588bb08b1f 0x18d61e48b7b16d6 0x1db43a088cf03c9)) (q (w 0x18546a287e902ee 0x147c288850d15ce 0x12444728c0906a6 0x2dac55785bb092a) (w 0xd9c1bf86c30b32 0x24146d183b50c6a 0x8240ac860b05fa 0xf9c2c782530e12))) (q (q (w 0x18d63858d5307ba 0x12a46978a151761 0x20fa467c3c916f6 0x63418189ab065a) (w 0x1e2c3a0840903c2 0x1b8c4a441e18576 0x408c0f08c099282 0x3d8c44d87e90eda)) (q (w 0x56430588cf06ce 0xbf4129870b0412 0x2bc71085ba83c3 0x233e5bd80051a5e) (w 0x276c5768b391119 0x1b8c4ee894113c6 0x18443f487412062 0x125447286df15f2))))) (q (q (q (q (w 0x1c2430588fb0b76 0x351625f804699ef 0x233a710c07501d5 0x163c31a81e119ee) (w 0x56430582fd0e12 0xf74129870b0412 0x28822c7cd5307ce 0x389457a889b0112)) (q (w 0x182c5f4829d0b2a 0x389231ac12f0e12 0xd9c60988cf86b2 0x18d609787090c6a) (w 0x2314546855b11a9 0x20dc7b088508ab7 0x1db40f38093107e 0x21e428f86150fd2))) (q (q (w 0x252c2ea89389443 0x1f7c30890091eee 0x79c3b28763150e 0xd9c510806f0112) (w 0x7340e182a317d2 0x11b42338d8b0832 0x42841378359120a 0xb3c30583e3094e)) (q (w 0x70e17e826b0e12 0x24c41f818d106d 0x1db4510c1e703c6 0x156c0e1889b0fd2) (w 0x4bc0ab814f0c6a 0x94c384870b0412 0x5642c783e3094e 0x1afc6eb41c38c16)))) (q (q (q (w 0x782129c709119e 0xa8c14e82531b16 0x129c0e183c3078e 0x9ac0ac860b0e12) (w 0x70e386858f07c6 0xd8c125843f1c99 0x2ce20f0c2711882 0x205c40885e702fa)) (q (w 0x94e4628a8d0ffe 0x42da2adc3e7210d 0x42941ae86a1159e 0xbf40ab85950e1e) (w 0x163e1f386ff025e 0xc0c30a85292059 0x1d8c3c387df206e 0x18d66aa81e70ed2))) (q (q (w 0x42941ae86a1159e 0xc742c781570b2a 0xe6c1cf8c730dfe 0xf9c2ad810f070a) (w 0x4bc0e1820905fa 0x2be45c181e68ab7 0x42dc8448c5b0142 0x2caa2c7c2090c16)) (q (w 0x23d482786c90832 0x1b2611e86df18aa 0x1f7c3648af90c21 0x79c3b287631532) (w 0x182c85b90890142 0x165456746c98412 0x1d8c3ef86150a3e 0x82417e8be99442)))))) (q (q (q (q (q (w 0x19ac47c4c13825e 0xed472d8ae70cb2 0x1c3c3648c1306ba 0x1b9c4f9466b825e) (w 0x304e8388e8e8d93 0x1f7c8574cf78dbe 0x28861048a210ec6 0x354e37086e313bd)) (q (w 0x3d8e60986df20a2 0xf74335870f1442 0x70c1048157210e 0x27a2335c55b025e) (w 0x149c4f64a21a066 0x184430a86e120ce 0x1d8c54387df1442 0x19627d1cd690eca))) (q (q (w 0xd4c355902395e6 0x1d8c3ef86150a3e 0x2134370884ea05b 0x40b4819c1e70126) (w 0x156c09782091826 0x40b684383dd0386 0x1d945438d531441 0x82460986df1ad2)) (q (w 0x408c1da5035825e 0x156c816835d206a 0x421c1ee81c30cd6 0x288c371884e876b) (w 0x1d8c3ef8615212e 0x40b609782092066 0x33de1048cf71f45 0x2ef457686e30d91)))) (q (q (q (w 0x145c25a80ea8d93 0x2a403a86c90a3e 0xd4436f825309b2 0x55c67b8c131ec6) (w 0xf741da902d029e 0x8240ac866b210e 0xed62ad812f0386 0xd743878be90b1d)) (q (w 0x163e097820905fa 0x419c30a852720d5 0x35a43b187df0c22 0x136c12f466b8412) (w 0x8f4335851908f6 0x163c0f080e501b2 0x56430582fd02ae 0x3e242348e4d025e))) (q (q (w 0x70c0878385077e 0x18d22c7c3b50776 0x173231ac12f0412 0x97c43c866b834a) (w 0x2b3c23c84a50b2e 0x184430a85cf0a3e 0x1db48194597821e 0x1c540ab85970fd2)) (q (w 0xbf482b835d0c6a 0x4bc10481590c16 0x393418e82750776 0x43c1c283bf1f12) (w 0x8247d145978386 0x18d462f901a8c6b 0x36411e815704a6 0x163c2cb81e101ca))))) (q (q (q (q (w 0xe147c48e4d08d2 0xed408783bb077e 0x182c17e812f0ab6 0x2f0206cc1c302b2) (w 0x21320f0c3e71d0a 0x3eba129c99b0a52 0x29c430a82530dce 0x2ec46aa83050f12)) (q (w 0x31cc18e835d0d42 0x1c01b83850736 0xed613c82fd0f7e 0xf0c1e381e11efe) (w 0x26320f0c3e715de 0x2caa2adc937204a 0x119c20c90911db2 0xc1418e83250642))) (q (q (w 0x411481d855b20b6 0x1f843c5876d1532 0x8246aa8fb30fd2 0x9d469788588ab7) (w 0x2c01b83851762 0xbf42ad8ae5000e 0xf0c10481c303c2 0x1c3c06c83c704f2)) (q (w 0x45c40c85988b1f 0xe6c472838508e2 0x163c1ae84671cb6 0xf1c10481c303c2) (w 0x3a6a2c7c0d90786 0x17342b58da3142a 0x5dc2e781db1952 0x1cfc53881e50c22)))) (q (q (q (w 0x415c18e83050f12 0x9c41cd839d1c9a 0xf1c13c83c30c16 0xbf42ad8e571aaa) (w 0xf0c0ac820903c2 0x163c06c83c704f2 0x351c661455b8386 0xbf413a837515ca)) (q (w 0xf0c1e382fd1cae 0x119c1cd8e568b1f 0xf1c2c7855b06ba 0x70c06c82fd0786) (w 0xd4c3408ae68ab7 0x12c42dd849511ca 0x31dc1e481170b32 0x7842ad83dd0c16))) (q (q (w 0x56410481c301b2 0xbec27c855c8b1f 0x110c1588c590d52 0x304c18383530d02) (w 0x1fa43c5876d208a 0x165e3058fb31aaa 0x1c5aa8d2f0af1 0x9e417e859715ca)) (q (w 0x2b9c34080088b2f 0x165c1ae8e5b15ca 0x78417e870f0b1e 0xf7410481c301b2) (w 0x14342e6458f8ab6 0x34746d186ab0e2a 0x161424a88e506a6 0x45c2cc84b10b76))))))) (q (q (q (q (q (q (w 0x31dc1e480070226 0xd4c2c088088a1b 0x2b946d18c1316aa 0xf742c7850d156a) (w 0x78430582fd0ab6 0x56410481c301b2 0x27dc7af88948a1b 0x163e6a9855b9292)) (q (w 0x27dc4d78f97109d 0x1b7c2cbcd531292 0xd9c609870f0b1e 0x78463b83c906ea) (w 0x18d610481c301b2 0x27dc832804f1129 0x8244a4898511de 0x2d542c08ba08d93))) (q (q (w 0xbf431a8ae5000e 0x224c2f3804e8b03 0x26044a388eb13ea 0x13e10486c90dc2) (w 0x213c4f4909f13dd 0x7846a9894913ee 0x16040e1820901b2 0xaec4f5450d8a1a)) (q (w 0x8f42c745819296 0x1c1c2839b08d2 0xf0c1e3836715ca 0x41922c7c2fd0412) (w 0x1b7c02786111aa6 0x32c2c783dd1826 0x82406c81e10a1a 0x3fb44f9404f8386)))) (q (q (q (w 0x3aec69b40d99aa6 0x165a0f0cc771a8e 0x2f046c5850d8e1e 0x9ac1368e110546) (w 0x182c0ac84a70386 0x163e02783e306b2 0x163c1378dd901b1 0xf8c0e1826d1c22)) (q (w 0x3a9c7ef404f809e 0x3642c7c3e715de 0x165e02781c305fa 0xdcc31acf871781) (w 0x364364c3e717c6 0x13c0e1859705fa 0xf8c1368ed48b2f 0x27725d0c0d9159f))) (q (q (w 0x2fa64f68bb18dce 0x179c654ce610c21 0x27d44f3889319ef 0x276c67b888c9ad3) (w 0x2fa46b486e713c6 0x31cc20c84350e22 0x165c06c8ba118d6 0x13e10481c3009e)) (q (w 0x70e3ef85291b51 0x23922cbc6e713c5 0x245bd4ba1a14e 0x31fc44a4cf791ca) (w 0x352263fc9491fd6 0x247574d698142 0x2ef26d4c00f04ee 0x4ac06c4c95992a))))) (q (q (q (q (w 0x3a6e0278e618e02 0x149c4c68b851109 0x6344c64a35946a 0x79c0f180a1207e) (w 0x166425885ba970b 0x1b463688dd68963 0x13a5aec4e116b9 0xa742334eaf8e02)) (q (w 0x185275dc3c117c6 0x1d8c3ef8611146a 0x28d684a8b851212 0x426c08b859d0af1) (w 0x1c1451a812f0786 0xf9c06c4a3581b2 0x13c1048a351db3 0xe1251aceaf1d36))) (q (q (w 0x3d8e5f190a50db2 0x3e8e14e872518e5 0x3d8c1368e111bae 0x3db47bb4f63829e) (w 0x251c4d688931edb 0x22347b689a69f5f 0x2e4c7d786e71282 0xa746398419088e)) (q (w 0x38145b58ae50e0a 0xf0c1e383671bae 0xbf410487031ec6 0x369e6d389389ec7) (w 0x28d476c8f6301b1 0x1c1c74d804f1d5e 0x390c3cf404f809e 0x385c7bb8877146b)))) (q (q (q (w 0xddc70c8c730832 0xf9c17e8be306ce 0x385a721c7091166 0x385e11e8cb320e6) (w 0x3a6e82a9079105e 0x22ec38488cf1c85 0x13c45088b11bce 0x3b44419882e919f)) (q (w 0x1e6c3084e43916a 0x21dc1b385e7084e 0x390c2538e1717c6 0x56430582fd0ce6) (w 0x22d41f388a11176 0x379a467c04f119e 0x22c446788b30e12 0x13c0ac8e9b009e))) (q (q (w 0x22e2467c04f2006 0x1c046f34e178dc2 0x233e467804f1162 0x37a26f3cacf0b1d) (w 0x13e02788cf0e1a 0x233e009825b1bf1 0x3c13b88e50012 0x3c3a721cf5b0886)) (q (w 0x83481788451eb6 0x18141968aaa9d37 0x114c2324eaf8126 0x21fc0bf89389da3) (w 0x2e642218c129e1f 0x33e476e4c139eb6 0x2bbc7218b989ec7 0x1d9439d84669c87)))))) (q (q (q (q (q (w 0x8347988f2f063a 0x15fa39dc18d0576 0x213c44a89af02fa 0x3e4a2bfc9f71292) (w 0x2bf27b6c20d0126 0x31ca7c9c765150e 0x21c27d7d03d0752 0x3fb63848fdf8dce)) (q (w 0x1e2c56087f30609 0x357c3f9c80d1002 0x3fb44354d5f865a 0xaa463e4fed809e) (w 0x31ca80dc23b1c86 0x16ac7f6502588a6 0x3d6c80d8bc0a05b 0x2bbc6ec8e10a037))) (q (q (w 0x40ce1cd8be2a05f 0x40d643986e310d5 0x11b281bc70901b1 0xdc5724e159c2a) (w 0x1432822c3c72077 0x410a286c709205a 0x414c4298f5f1472 0x423c2538f629473)) (q (w 0x42ac5f144a7847a 0x423c7ad846d06ae 0x114a7b1c2fd0486 0x11b42a983571ef2) (w 0xd5c768455388d2 0x154a768c26d04d6 0x90c81682fd1ec6 0x38422a9c50d1fda)))) (q (q (q (w 0x2f1472bcbe31cae 0x3c525e2c2431eb6 0x154c5e28f159da2 0x143417e8fed0486) (w 0x1cec38588648a1b 0x143442e886d1056 0x13c30584a7009e 0x28e40be8f92894f)) (q (w 0x129c7ef455390a6 0x21d4436886b0aa6 0x129e286804f10ba 0xddc5cc84432155) (w 0x143617e8e4317c6 0x1436286823b1c29 0xddc2a9cba12119 0x129a39dc2fd17c6))) (q (q (w 0x3d7c446450d8a1a 0x129a51cc94113c6 0x1b8c2ad4b998b56 0x2f8c1b38a391732) (w 0x28e62868d0d05fa 0x9b413584532091 0x14342538a391733 0x11b4177873a9473)) (q (w 0x90c768824308d2 0x1436253850d1472 0x5d239dd01b1825 0x3aa41c283bf0246) (w 0x1cec1368e110542 0xa8628684a70476 0x5941b183b5078d 0xe6c37f8e4d08d2))))) (q (q (q (q (w 0x2f8c72b839f04e2 0x143425382fd1732 0x143406c82a11a1a 0xd8c1218f1486c7) (w 0xbf4253850d0542 0xd8e29c8b4e8543 0x21541dac5ab1da5 0xa8615088b1009e)) (q (w 0xf94253c3e72069 0x40d2150c04f0542 0x1436150804f0256 0x3aba39dc7010541) (w 0x40f439d8e1104f2 0x119c48481fb1056 0x21bc42a82fd08d2 0xa842238c4b0a1a))) (q (q (w 0x111c62584a7009e 0x21aa253c2a1009e 0x13c39d88710dce 0x213c18e8bd48a1b) (w 0x1e1c39f8f6d0602 0x9e4204879d0f3e 0x52475483c706ce 0x5f417e87031fd6)) (q (w 0xf942d58949112a 0x1cee150850d094e 0x3db418e8bd5108d 0x1e7c3c3873f0602) (w 0xd9c20482790f3a 0x52475482bb078e 0x1c0c4a08aed13b6 0xa8428683e5094e)))) (q (q (q (w 0x293a150c73b0dc6 0x281c44344a7865a 0xed4286473b9752 0x3f7a150c2a11162) (w 0xa84027886b0e1a 0xf0c0b2846c809f 0xf9417e837d1946 0x384a1dac2a1009e)) (q (w 0x379c364826d1bb2 0xa841f282fd15de 0x13e02783b501b2 0x27ba1daca5b0605) (w 0xa82286c84f18ca 0x12c2027c04f0e0e 0xddc36188e5092a 0x2f8a150c1550786))) (q (q (w 0x11b422183590aa6 0xbf41148e7708d2 0x167455a889c8aa7 0x1b0c35481552136) (w 0x42341a98c7305ee 0x2cbc1bb86ef15de 0x13c17e87090aa6 0x39740db8a4a913b)) (q (w 0x15cc5728909800a 0x309c0aa909b078e 0x196423882a09473 0xbf444e8a39120a) (w 0xa8602785530c16 0xa8444ec26b1661 0xbf42a98b2f06ee 0x5540f942a1809e)))))))))) (q (q (q (q (q (q (w 0x11ec26c8fc48aa7 0x2e423c8fc4920b 0x241648285190a2a 0x39dc23683591cad) (w 0x2e1c4844a398452 0x5541e38e5715ca 0xbf43878a391666 0x2412484c2a1009e)) (q (w 0x2dca482c1e102a2 0x24140aa909b1a8e 0x2e1c37f86a10e2a 0x395c1cd8467073e) (w 0xbf451c8b2f1666 0x242415080d9009e 0x24163398dd08543 0xcb434d827b1855))) (q (q (w 0x2794424888f084e 0x427213dc94313d6 0x419c4168891012e 0x1d2a484cd9b0bce) (w 0x1d2e15d8b13169e 0x212c33c83250f1d 0x1c8c316839101fe 0x1c847bb84071692)) (q (w 0x1d2c18e84670832 0x1abc1d682bb1212 0x409a07fc7411b36 0x20dc43f89450bce) (w 0x341207fcd9b01fe 0x16044cf89f1012e 0x2a6413d80ff10a2 0x1f8c3f0878b15ee)))) (q (q (q (w 0x3fe6cd86150fd2 0x9ee41685391121 0x2a721c8cb491355 0xa746ff49098332) (w 0x13c114846d1882 0x2b9251cc2fd0542 0x375c7028b6b0a86 0xa8407f8155078e)) (q (w 0x28e459783771e02 0x3fe384804f05fa 0x179c21386e30c2d 0x1d2a13dca2304f6) (w 0x20b44478891065a 0x1d2e37189da8a87 0x179c21386171eee 0x1f8c3a08af70a86))) (q (q (w 0x9ee13d86150fd2 0x27dc2a1c6e313c5 0x251419689048c2f 0x9ec42e88371286) (w 0x3c0415080ff0c2e 0xbf451c8b2f06ce 0x119a07fc709009e 0x40bc597903d0736)) (q (w 0x129c4f8427b81b2 0x28e413d490590a2 0x13c17e82a101fe 0x66472e8fc481ff) (w 0x241213dc1f303ee 0x3f12150c9f10c8e 0x9ee613827b02a2 0x30fa323c0a51a69))))) (q (q (q (q (w 0x3704788490582a2 0x13c1198e6f1473 0x397455740ff81fe 0x7dc0318c27149f) (w 0x296e117814103e6 0x5040fb8e6f1a8d 0xbf407f8a5b045e 0x398c6dd40ff809e)) (q (w 0x154a52dc04f0452 0x11aa2a9c2290332 0x18040048443193e 0x16ec096848b091e) (w 0xf743058c510ada 0x398c1f183e707ca 0x5440fb81f3033a 0x3fc2a98a5b0452))) (q (q (w 0x1b8c4d74553809e 0x5540274a5b934e 0x27ac63a888e965f 0xdfc5574b319286) (w 0xf8c17e8ae50792 0x22125b9cb2f01fe 0x2e1e443888f167e 0x27ac4d88b3f133d)) (q (w 0x1f7c4148b871982 0x1ab25c3c7e11532 0x2e1c2b68671142a 0x368c7808d1d1f66) (w 0x3f425c3c60b15f2 0x184c59887e90576 0x2b9c28f81770ce2 0x2e43558a4b1cb6)))) (q (q (q (w 0x118c1f28f01170e 0xf8c6d1804f0e12 0x2cbc17e8b7b06ce 0xf9c5b9870b15f2) (w 0x30242a9860b01fe 0x3472231c0ff07ce 0x109c4464b318d86 0x1d0481884050dc6)) (q (w 0x5dc150889b0fd2 0x1c2459880b91496 0xf241b38c090e16 0x2cbc5b9846315ca) (w 0xf8c1f3804f05fa 0x3fc1f285531e02 0xbc36183c88543 0x6dc01881f90b32))) (q (q (w 0x1400381510e16 0xa862a9804f0542 0xf960038ae51c01 0x2abc231c57318a1) (w 0x7cc0fb8063036e 0xa8444dc3e502aa 0xf8c02782fd0aa6 0x6a450142a181fe)) (q (w 0x3b425d80468aa7 0xf9451c44bb81ce 0x13c17e82a10466 0x3fa150c0ff07c6) (w 0x2b3207fc2a11db2 0x351c0fb42a18886 0x28e21f2c15507ca 0x3bd44264acd9cc6)))))) (q (q (q (q (w 0xabe15784c0965f 0x203a260c0c31d01 0x50c76d480f85fa 0x2dce1ab906c9663) (w 0x3d325c3c9c51d19 0xf847424b99844e 0x2f160aa8e089743 0x2b3a038c65300e1)) (q (w 0x396c5734acf8256 0x2f561d08e5095cf 0x3caa609c20b1f51 0x18ac2ff4c2b8416) (w 0x312e1018f5e8bff 0x132a08fc257023d 0x9cc63c44cb84e6 0x31e61f38bc098cb))) (q (q (w 0x3dfa64fcaef1bb1 0x396c6564d0595de 0x29ae1178a6a995b 0x31921d8ce5b0761) (w 0x86c3f34c6586aa 0x3436101902a8fcf 0x376a69ac5290a0d 0x37140fb448d891a)) (q (w 0x119a6e2cd3103e6 0xf0c72e840d178e 0x37665258155078e 0x7ac0d78db71c3d) (w 0xf0c1bd8dd91b6f 0x2dea6ecc155078e 0x3b646ec4ddb86f6 0x376607f804f05fa)))) (q (w 0x37126f3c90318a1 0x13c0aa80ff1bb2 0x3b8207fc0ff0e1a 0x60c66d4dc585da) (w 0x110481e8e4c99b7 0x37f61ab8dfc9bb3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,3724379633863270596924870019535604986224394246),(24,109412078534791),(26,109413756493959),(29,381139348316306989192751896283731342835729),(30,7121280982050149761170),(36,616553988218233288327626342535),(39,869295344000442415),(40,20771479611373918284407259527203119136),(41,3367548648892260790728930442054176270729756678),(56,75264524651099022461124785),(66,544755278406032920444406988938),(81,1582191371073917348503010435743750),(108,2031858),(127,1135013221251162159),(141,703177750965524787600633831443),(143,2028404386284037923462673126735878),(146,73751411801025943633633427),(149,139104932995265),(156,716156463526002742),(162,32644945066125572801159182),(163,1425454),(175,873791246241448070),(184,58035265447549775629222032),(192,1121528814205796553),(201,1338782645162543749576811622776838),(216,878304192523108507),(217,981886983952629915),(218,8412728724089973891266),(225,13023838208638473871374),(240,599225850794533830431698239634),(244,1418650926796947470),(247,5866771764703841624203),(278,87421443252359),(280,123705729687694),(287,123708816728209),(290,8412728728487013326993),(297,8929151952371149709393),(300,194621209362531),(301,873790146729820294),(302,873792345753075846),(303,873796743799586950),(304,124806650757288),(305,14905419600110310195234),(306,74960522106096258303393944),(307,873793445264703622),(308,873797843311214726),(315,107214464712872),(317,601697498784172188944473235594),(320,91282533276818569756532750),(322,10846928735012546469894),(323,10847144912192706764806),(327,7121267470701444841606),(328,100066833784966),(333,16616688727486171559200521059907477510),(335,1053944579802652841),(336,1085473624679514269),(343,128103306305670),(357,1058448728514674830),(359,1053944579064430763),(360,1053937981860438154),(361,1053944578930204810),(370,9298276025712023183453),(383,94902890714776554564698127),(388,6789226075725338370219),(414,2271877479334687806636249575604240),(432,8855301948225745174700),(433,111225787599529899735777297),(436,8892357587952331268290),(437,720663361889640587),(438,1139547611231748280),(440,11289920813158069854226),(444,9003105606938620502163),(448,1094477526070509718),(449,56826413423925238221193362),(450,1089973376486105234),(451,9187487443545178210448),(456,940906973449409311594649436220),(458,14020088505350335438901),(460,1085473625216540847),(471,37781330205429361757511722),(472,1085489020191391920),(474,14508844018487257410519054),(487,1116976274834137143),(498,73146875099734885618942111),(500,100616656593031),(509,100617260679225),(519,851283145722814630),(522,842269348727054478),(539,1139516821147680944),(551,1135012671898730652),(552,9187347846252058771629),(561,133605360787591),(567,9187523499831867146419),(568,1085495066498629805),(571,1917155),(576,720663361889706126),(577,34458075586179676921987090),(582,1008923428546789520),(592,1468216364308684806),(593,235851754471504),(595,4169432588349073522705),(597,113263121064070),(599,8892357580805304279174),(600,9150593983438795243670),(601,9298244509316563935374),(602,109412682498185),(604,8597124086889448800398),(605,435805674616520401644369838214),(608,932341339932188702),(613,75264524556531677361733805),(614,262473514573395310948597170186),(615,12175328519691929477130),(622,981897982156300426),(623,579422437386256546727319519370),(624,1053962173263995018),(625,1053962173398212746),(629,3579028655864109252622),(631,1026942225236975816),(642,12322906976431257542726),(646,911198831169941729039459557424),(649,66499000698578620929720463),(672,932356186829086879),(673,16912449657),(674,8412670175645416308881),(681,986388934446801043),(682,8412728724089973784721),(685,5111781294600513032167596247744543),(689,981870484633411611),(692,1522279351851835410),(700,1089990970819895442),(703,343045836346201158007240103939156910399519),(704,9298212957725321977899),(710,465519862336850895076083253388),(711,75264524470951738831388840),(715,16912449651),(726,75264524628598618993475744),(727,32340979549718945017839630),(729,1121521666641985730),(732,1121521665232617625),(752,123314123386407213708361757),(754,136351656935452),(756,8412728729038447247554),(757,1026944424931451074),(759,8412710713539151020189),(761,9335079445721964413122),(763,125358017364121),(766,9335079443521531822237),(767,307042983687456028022492430370),(769,1135030266232520860),(770,1585329197751205905),(775,86446239585456102966550542),(779,16913465468),(784,9334975834338937225364),(785,1058460275534569670),(786,16242204871),(791,8412557571359201657000),(794,76171514204273408931692712),(803,986376289995858059),(811,131957033337000),(812,136355079848104),(817,7383693401798483610300883088785451),(820,13355924648408021327914),(821,8117553796212875042955),(829,13577348635934797013040),(837,1135039063399415980),(838,1080994218401956012),(839,1135037413930541228),(840,1135039063399211180),(851,8892393620597305114769),(868,5111783787408652459349597444489384),(871,8855301930079440609313),(872,9335174031211018780839),(877,1117027414004367540),(878,9298262516566905512115),(879,106114483200145),(886,1837534626316075062),(915,8265123242997524987979),(917,14351864145614343323654),(918,1860046026913169450),(919,14499438098204019736582),(920,702640713217089569),(921,14315123789751604543522),(922,14942159955973048975366),(923,15089733908562725388294),(924,15089887040847405711394),(925,86446239585456102966550550),(926,11843372707404541722672),(927,3514655),(928,3547451),(929,936862532081139847),(932,3318025),(933,15704465514),(934,837768498281513018),(935,3547409),(939,3449113),(940,3547417),(941,55314186107630342338822174),(943,3416349),(944,3547421),(945,3383583),(949,1121530459983323305),(950,3547423),(951,14499591230488700059682),(952,14794739135668052885538),(953,3186983),(954,14647165200672710262850),(955,788217906391629963),(956,34457485285849774059577362),(959,3350823),(960,19647258394225192691040270),(963,3481903),(965,3547439),(966,932325396946477102),(967,282280554095039643588122443794),(969,6826119563872555942022),(970,584376614251204040031361687691),(972,3383611),(973,13023883234188380749871),(976,8043483046404751335483),(978,80273610948675),(984,3547457),(985,14942313105852063088706),(986,123709823721632),(987,80273610948709),(988,711649014735487006),(989,15052993570294320398402),(991,9187564044322335940742),(993,34156139369251542462447686),(994,2842959),(995,3481935),(996,24181431311148993462222862),(997,3579028681705249832974),(999,80273610948710),(1001,2842945),(1002,2842911),(1004,3514715),(1006,1089951383434608754),(1010,3023201),(1011,563003284097794077),(1015,3383655),(1016,37783101309053563100954672),(1017,111527207249060129654824974),(1018,2974043),(1022,11806353092076122865689),(1023,1080944184179867760),(1025,1711502556964683836),(1027,3481963),(1028,8892375595202806939821),(1031,1080969473349263407),(1032,702641815480746012),(1033,1116972981198831736),(1034,3449209),(1035,1053922586415644778),(1036,136355079839911),(1037,76473561115164140616687776),(1039,209463475404880),(1040,557139818393957665187208216715),(1044,3383659),(1048,436892596644823057),(1049,4169450602747650113553),(1067,684627416971264024),(1068,8892357580805304344770),(1084,623996742093032376757084840136),(1085,936862535503929483),(1101,601695080895598943540172021916),(1102,623994624701744423106663227548),(1118,209463475404832),(1120,819735405792378934),(1122,837749804301860922),(1124,864771402066083904),(1125,11585118278274758623261),(1126,1418702609883955260),(1127,338959124386399942990484963506260068614278),(1128,927821796849270862),(1130,981864992377716826),(1132,1008886590141939808),(1133,11678310537),(1134,64080595611984007657504902),(1136,824256598411174023),(1138,1026919683100868776),(1140,11806208973589243494429),(1142,1085489020191482032),(1144,116010759078035),(1146,1135006073687965820),(1148,132505044336841),(1149,128657491878089),(1150,12483190842),(1151,9298244509318241714379),(1152,869298093987979421),(1153,133055538421906),(1154,824246703410520199),(1156,932333094467510411),(1157,15704416362),(1160,34155991763780352463994912),(1209,109411771653769707727052827),(1276,8264925050529462878257),(1277,109412398870107956040917039),(1278,1026934526239301767),(1279,113813011112078),(1280,2629919),(1281,824246703410593939),(1282,1292568831210160160),(1283,10551947470165694996502),(1284,5801383230797183359292692140400662),(1285,1058459725644046478),(1286,932357836364963985),(1287,1950155949793017888),(1288,1292568830941724704),(1289,8264979067335235330075),(1290,1117015867118985368),(1291,3579082717203525926944),(1292,3383599),(1293,1585320400517603359),(1294,981886980193509403),(1295,2892063),(1296,6369300612288459074867893543829551),(1297,1080943082252017745),(1298,8855148803293056737310),(1299,2028448957264014187371642338213922),(1300,8965959893570152480902),(1301,100615380738099),(1302,125358487232654),(1303,103915594293390),(1304,309519165923712734181814820878),(1305,11806425149669892284448),(1306,1418702608608264221),(1307,1292559484488859662),(1308,824246703410528401),(1309,1585329197751148561),(1310,10551947470165694996494),(1311,86441775180659589822799886),(1312,2031798),(1313,11142315338119512449038),(1314,1008911880251637793),(1315,1013406134097330321),(1316,14630723674),(1317,100615985512590),(1318,34156139261156903793066016),(1319,6789226060330094944394),(1320,117570471193471488694116358),(1321,14020088512500382261301),(1322,132506722082992),(1323,13577348635934796931113),(1324,109962371203209),(1325,16644784218),(1326,10551974489564368805902),(1327,1013397337668722827),(1328,19647258443765338347929626),(1329,1013416029701980302),(1330,19647258394216945615552526),(1331,3121505),(1332,87971601793177),(1333,106113543643278),(1334,282280554205729115229634494482),(1335,932341340871843994),(1336,3514721),(1337,2892097),(1338,1445708812874547232),(1339,29319845686888028321480733),(1340,1085473625350676640),(1341,24181431293134594952708110),(1342,1292586425543950368),(1343,3121473),(1344,3383643),(1345,2892123),(1346,2842939),(1347,3416379),(1348,2580767),(1349,3121499),(1350,1134987379708313724),(1351,76169447916704787734986908),(1352,19647258394225192422604814),(1353,136353267761230),(1354,792729753295634571),(1355,869298093920985248),(1356,3416445),(1357,1008906378532102201),(1358,932333094467485835),(1359,932347937941610635),(1360,932341891634380959),(1361,14315123807345938333762),(1362,136351656951838),(1363,720663361889706131),(1364,842261101920067731),(1365,1589797059895279630),(1366,7084265876919165763648),(1367,824241204979908742),(1368,788217356300238987),(1369,842269348257251467),(1370,1597590),(1371,932341340804694166),(1372,136352328237120),(1373,136354475720800),(1374,1085473625686343855),(1375,120407261962387),(1376,3383631),(1377,2892111),(1378,10551893412126692425745),(1379,3416411),(1380,2744607),(1381,2497920322691202856480934976412148076640460817),(1382,824246703410618513),(1383,9187568552321285021865),(1384,116010826260658),(1385,1134992872366907451),(1386,837755299443515453),(1387,8929061886975671803965),(1388,19647110820264355939139598),(1389,27808651491857247890653210),(1390,842269899086766219),(1391,932347939015483531),(1392,14508844000472858901004302),(1393,1562766664964194318),(1394,95668787273862),(1395,1117025214578163880),(1396,134702658117778),(1397,869295345141883022),(1398,837756402579324955),(1399,16711983288),(1400,58639802162356030908260511),(1401,16174882992),(1402,8855446075509857976462),(1403,3481969),(1404,1135030266030686301),(1405,1080987070167130256),(1406,94905289007684416478355482),(1407,11806208971939372072977),(1408,34156139382775536758947882),(1409,76171219020309195453202601),(1410,716158662750707862),(1411,87421711761561),(1412,2974017),(1413,1116998273120780461),(1414,37783211921949166198521888),(1415,720663362091008147),(1416,9298010295746184970396),(1417,1072111691360620170398830813226),(1418,1135037413930401964),(1419,19647258443769736931311642),(1420,13577312604388663763017),(1421,2089335797133173826439968242941962),(1422,2170465435547780508135207559380998),(1423,7708108003858232444792497196466208),(1424,11142315338119445266446),(1425,455615435328185125307208048783),(1426,8265127720761850642528),(1427,8633913992245169733770),(1428,7674750854956036792460),(1429,14020088509750865256508),(1430,19647258443769736394440730),(1431,8929151952371149299727),(1432,87421308977176),(1433,76171218835662161023672476),(1434,9150422825756194070571),(1435,9335174030111306186946),(1436,309519165923766777377276010522),(1437,932333094467453063),(1438,96218677321870),(1439,109411771653779054783848495),(1440,3416427),(1441,8412728722990328021142),(1442,1080959577744744497),(1443,100063209406518),(1444,14020088508102268911676),(1445,1026944423991804054),(1446,101167351906343),(1447,13577366650333239574576),(1448,1085491219147604166),(1449,7084252354570109820987),(1450,14094229639),(1451,1026942224767189186),(1452,125359158337730),(1453,936862535503962271),(1454,579421832517504857890245132423),(1455,1139536065151606978),(1456,792729752087675019),(1457,8855301946026721869968),(1458,9150670557827808493768),(1459,1103507266723184834),(1460,125359426732226),(1461,115462613680263),(1462,1013430876397363357),(1463,100615380688935),(1464,1116998273120706712),(1465,869293696008462448),(1466,7084387452663326171179),(1467,138554908754100),(1468,101716503879814),(1469,824256600021844102),(1470,106115020226720),(1471,14094508182),(1472,869290945081884715),(1473,157786428899360),(1474,5801308950768048777592174132060182),(1475,869293696008708198),(1476,27808651491856696322809878),(1477,18136064199188913963876366),(1478,309504657042854804172140847118),(1479,1013430876196315281),(1480,11806479192865420607517),(1481,16242262122),(1482,4169401060405050687502),(1483,13356005721448725102666),(1484,87421711687819),(1485,1026944423790395545),(1486,32342344752912628957028366),(1487,76171219020335037466517712),(1488,1121523862846480534),(1489,157786428801056),(1490,3579028655864109285390),(1491,76473708761178723719946440),(1492,10551803340134145040406),(1493,5756068777307792465944),(1494,515043509127709532471063355532),(1495,12765709902292852490266),(1496,16107069552),(1497,114363102093451),(1498,190771777732640),(1499,3579082731498653351962),(1500,716156463458951310),(1501,3579028681705518579744),(1502,3579028655864109285398),(1503,13577312604388730871887),(1504,9298280542513306992820),(1505,1121523863249158325),(1506,6752310067928769839134),(1507,97318457368710),(1508,1139516820946149533),(1509,37783396411922745173442592),(1510,932332544376094859),(1511,309517654212968340240143351840),(1512,15975443353523779272733),(1513,11806208971389683367961),(1514,103916131229846),(1515,113813011087441),(1516,114363102478471),(1517,24181431311140196295327758),(1518,8892393620597372199057),(1519,8892357580805304238225),(1520,279807093454708262015361998880),(1521,828762948696916136),(1522,1562802403186180128),(1523,824256049930616982),(1524,16242311280),(1525,950360688727310483),(1526,936862535235461255),(1527,12765561280203929632787),(1528,94904624852840169098043423),(1529,136901479940249),(1530,131957033336999),(1531,12765561280205473407007),(1532,74961665912330613857763511),(1533,264948488252807814148411097105),(1534,3579082724901046706193),(1535,1982691),(1536,23879015370781403396653070),(1537,87971600752655),(1538,104577987070891935062900751),(1539,8634058125577939419334),(1540,16644522042),(1541,1292583126337929242),(1542,123617277192009961460531234),(1543,4612172457219889520669),(1544,8117288055794293702795),(1545,2398346971400487747601),(1546,104576695564619044209549341),(1547,1292595222710714416),(1548,544757696257681158551681302668),(1549,8117414157133615824923),(1550,2312442300053332916468614301057042),(1551,1085495067303846033),(1552,24181431311140196295327761),(1553,981886983818403975),(1554,34155069322960886986653713),(1555,1094475876803010707),(1556,37783101309053013278023709),(1557,2398328957001978265617),(1558,828762948696940713),(1559,106114684551229),(1560,106113609998385),(1561,12322888955985366491143),(1562,176478126473248),(1563,864774697848676383),(1564,19647258430245742634549270),(1565,4169432588351288246304),(1566,7158129430352400441490),(1567,720663361621205127),(1568,72542670448848202592682128),(1569,1085473625619144864),(1570,111225787599529900205940815),(1571,14020088509201847386163),(1572,711652310518341665),(1573,4612122900030191558685),(1574,106115489857585),(1575,544757697290793403921059741836),(1576,14094033031),(1577,1558361475721682970),(1578,1085473625686147217),(1579,1801502528748806162),(1580,132506990485680),(1581,1085473625417687185),(1582,176478126571552),(1583,986402681496125579),(1584,29319845686869884500394006),(1585,828762947421692051),(1586,9187564032778806075537),(1587,8892357587952868016288),(1588,10588994098295986184221),(1589,76171513983567890065268905),(1590,2434178864865468816020628893401122),(1591,7139962835959599199243041569120286),(1592,264946977058585753522872246294),(1593,1121502422705299632),(1594,37782916796570231252451357),(1595,8929061901822569136274),(1596,76171514204269011489185972),(1597,136904500150466),(1598,1121502421899804825),(1599,6369290704535133481699118665924639),(1600,1121502422705111193),(1601,11806479192865622130720),(1602,11806479192865622065184),(1603,9335174029557926109352),(1604,842273746773524627),(1605,7084346957107501006992),(1606,824246703410585742),(1607,37782510941170765541015584),(1608,29319845736435871566487583),(1609,15975290227836303171606),(1610,596758432052601336326569279510),(1611,309519165923789313519569469472),(1612,10551803352778528759833),(1613,932333094467453073),(1614,2974049),(1615,76171514204273408931692711),(1616,869297544769167533),(1617,8965959894120512495790),(1618,9298140900131283918875),(1619,932347937874485393),(1620,37783101309056312685330464),(1621,9335174031211018780849),(1622,623997044324478254521815269548),(1623,113808983597131),(1624,911199133549191299056666550380),(1625,1121502422705299616),(1626,12765561280206010277917),(1627,1121502422705086617),(1628,87421510336647),(1629,6715331001493094449206),(1630,563003284097728541),(1631,309514329630138468605683433504),(1632,14020088505352482938909),(1633,1026934524561440903),(1634,4464548965583463874585),(1635,123615100291544634567647238),(1636,11806479192865420779552),(1637,114859759342597481028821024),(1638,117269494144196338226946082),(1639,37781330205425513064038426),(1640,122407096840658888262115334),(1641,8412728729037172129949),(1642,11806208973589042167833),(1643,122105197422654854925770786),(1644,819754099772031030),(1645,3579078222949680152605),(1646,1085463728873414798),(1647,309514329630138468605683425297),(1648,1085463729074946190),(1649,932356186829086859),(1650,819751350858530950),(1651,282280555164973319511150526504),(1652,1085496716772638891),(1653,936862535235526815),(1654,70730204160228680669446282),(1655,3579082731498653696032),(1656,6899902026121131114550),(1657,3579028681705518268430),(1658,869291496448450713),(1659,68915524037108442636550294),(1660,869295895300276381),(1661,7121294492848293650486),(1662,128105319817350),(1663,869295894964723857),(1664,1085497266528559277),(1665,226505905635360),(1666,76171514204273408931684519),(1667,94905289007702009469853725),(1668,869296444452053046),(1669,10551947455322220896270),(1670,3579078221848289452046),(1671,936862535503716487),(1672,114363102011527),(1673,1117025214578155693),(1674,8265082710607321956496),(1675,873796744135131270),(1676,8633913992245169840270),(1677,115462546571407),(1678,115462546571398),(1679,986401578159333510),(1680,16616688737389691836617105506075492358),(1681,309519165923712737481087778833),(1682,7158124910807975280774),(1683,113812541137055),(1684,6752292042535077044358),(1685,66497856833787026402869393),(1686,133605696028768),(1687,117111881121927),(1688,102815075917971),(1689,5866749245605387747352),(1690,12322861933837510909966),(1691,73146875099734884410867846),(1692,108864201736338),(1693,309519165923789295375412863002),(1694,15369437304),(1695,72543814313632103021019278),(1696,936862535705018507),(1697,1085473625619234989),(1698,92369178402950),(1699,73146875099734884410867855),(1700,32340979549720044529565710),(1701,8965941874222230036614),(1702,96718677547955175890878481),(1703,7158165463547197513866),(1704,711652310853885985),(1705,1982585),(1706,927828394320977935),(1707,105565330923584),(1708,12886392896),(1709,13825917006),(1710,15033876576),(1711,279805884750195533073965260814),(1712,16107618416),(1713,4169401053257889218574),(1714,932325396946477086),(1715,842261101920100502),(1716,264943046905883796468719206431),(1717,1585335794820972573),(1718,12215107614),(1719,16912924796),(1720,12322934001327489499150),(1721,8929021365024385925136),(1722,1089970077414260850),(1723,8412584591307564245127),(1724,564559297937638673671957897362),(1725,579413066993516285054074077322),(1726,1932061834408574990),(1727,788217906391597191),(1728,986376289995923603),(1729,8412526042313250930856),(1730,9187347845151808798750),(1731,864790096045736000),(1732,7084337941660231131200),(1733,9298244509318241452204),(1734,7158151948349799022735),(1735,833266547049046158),(1736,7084391984856363483200),(1737,13577348635934797389872),(1738,6752256015937081335950),(1739,6862977020473640075402),(1740,1139547061341249709),(1741,1080977169931051089),(1742,1121502421899878560),(1743,8264857502583775559738),(1744,1080994218401956011),(1745,16644907176),(1746,623994928445985477490598428826),(1747,8265123232005697019962),(1748,1026919682631073959),(1749,6826115059173484216479),(1750,282281160255261575416230772770),(1751,87971601817747),(1752,8301958174457740894356),(1753,1094487969216225414),(1754,788217355763310608),(1755,599219503048451557601918017682),(1756,96217939001479),(1757,824246152782233734),(1758,100617260753031),(1759,9187532497135450030186),(1760,824246152782291087),(1761,8929206029653954936975),(1762,1067478468093370536),(1763,4624931667823237017415489095368844),(1764,510083890325488161882828259462),(1765,136354475909272),(1766,869297544769216672),(1767,7195099482442733838508),(1768,4169450602747650056209),(1769,8892141388779454971934),(1770,129758144315562),(1771,1121530463741477031),(1772,76473413397076021429518480),(1773,6899906537966760255622),(1774,1085496714558021774),(1775,12987016787981905813536),(1776,8892141388778314014750),(1777,10604142622),(1778,74962293209714411527602344),(1779,1089990966390153351),(1780,16241639454),(1781,8043492043707663343646),(1782,12765628834750780792858),(1783,13355929156955920621615),(1784,9298140884736309698590),(1785,8043694749126906568850),(1786,1013423729169260689),(1787,76473561164692741804105885),(1788,1121502422369714342),(1789,9150670531985795293352),(1790,869295344739156113),(1792,824250002012627091),(1793,1089987120784113843),(1794,134704335896755),(1795,9298212923638247186507),(1797,8302021236950171861131),(1798,1139516820946280621),(1799,96768768655499),(1800,8929061902373466046630),(1803,136350045986846),(1804,8892199937224012447774),(1805,10604191774),(1806,8929075413172348158118),(1807,842273746303697030),(1808,62870636653077122505597064),(1809,309514329630138468605683433501),(1810,9298280541963685331113),(1811,1085463728873529489),(1812,80273610948663),(1813,8855364996965891448886),(1814,7121262966551994310710),(1815,123707272380440),(1816,7600878300365559554063),(1817,1585329197751590944),(1818,125358017028231),(1819,115462546514055),(1820,73146875099735434166681735),(1821,752189109372567687),(1822,128106460790951),(1823,58337386136415646721384502),(1824,235851754471456),(1826,1139516820879220912),(1827,626466575771387920914379538600),(1828,9298086833846011830353),(1829,8744810635517526139046),(1830,869298094457921712),(1831,623996742093045890852354097320),(1833,606663766124940578133015445646),(1834,113259765088339),(1835,73146875104243433854058664),(1836,73146985793715625323249832),(1837,16175112368),(1838,101167351849095),(1839,15385147569556775731260),(1840,16980517057),(1841,824246703410618515),(1842,9187577558970179969174),(1843,7084252339176946802713),(1844,7158129430351393734795),(1845,7158160953349493571718),(1846,7121168378859754864656),(1847,828762947488833683),(1848,720663362090942603),(1849,788217906391654539),(1850,824246703410593945),(1851,869295895300268189),(1852,73146875099734885014913170),(1853,58639691477383589835980938),(1854,58639654547857848767987850),(1855,8265069165717538734161),(1857,828762948898177171),(1859,58337459954917691727519774),(1860,4624869764775942602002249773301894),(1861,8412584591307564245134),(1863,1116991675178483832),(1864,7121276479000144109688),(1865,7637780809464249835658),(1866,37783101309056309732311057),(1867,13087727775),(1868,12765628834200420999194),(1869,477896845173195353846318374943),(1870,9298023757610624966720),(1871,824254949747802251),(1872,72845492303137862524829848),(1873,62871780364736984255660168),(1874,68915893012529460567990440),(1875,9187564022332975931565),(1876,101167352135833),(1877,1026944424931246237),(1878,702630268192399451),(1880,8412526040113757872262),(1881,9150566931049000927325),(1882,564558995558641344821335548071),(1883,2515266397298923014271456770277404),(1884,1121502422705234089),(1885,7121289990349184712878),(1886,309519165923789313519502458912),(1887,1012654900665982928595003260938),(1888,6899906541816393212043),(1889,68915893003520062491336849),(1890,101167352037511),(1891,6936818042713054355603),(1892,101167352135827),(1893,68915671629080378624761991),(1894,13023964328121953026096),(1895,102816686727315),(1898,76171514204273958687506601),(1899,842273747646005278),(1902,810742502202212376),(1903,1053941280395296874),(1904,1026919682631098536),(1905,927840490828922958),(1906,1876023),(1907,80273610948723),(1908,133050705985670),(1909,14630674522),(1910,12214755382),(1911,1982646),(1912,8892141388229699272872),(1913,6715407572583236853894),(1915,1982519),(1916,1491059),(1917,8633913996085943459883),(1918,1116972981198831731),(1919,1008905284121591904),(1921,16644980918),(1922,136354475171936),(1923,711654509138894875),(1924,6862891406993494630427),(1925,1008885483583037465),(1926,225322920576877649162462814222),(1927,8043618171433854951451),(1928,100616052662414),(1929,98967590600806),(1931,225322920576877649162462814225),(1932,101167352135839),(1933,101167351980083),(1934,1085495067438088337),(1935,981891933634019483),(1936,869298093987979409),(1937,138555110105273),(1938,11806425149670160719904),(1939,1008889338719428704),(1940,23878056036510077672480790),(1942,869298093920878737),(1943,86441553675605619815735313),(1944,264946673646399610962649014289),(1945,122408351372412926619615298),(1946,123315045737123898500644930),(1947,6863017558368784269427),(1948,747804643539490373091471999016),(1949,56825417187140972093513867),(1950,8215316761691995404733564278341698),(1951,720663362091032723),(1952,411078048925814595148352666896638757109794),(1953,788217906391629969),(1954,1058442681200525451),(1955,106390084321065885076029457),(1956,932341891634380939),(1957,932345739992227975),(1959,986402681496150155),(1960,75264044999732556069077149),(1961,1866207010990629628061817726304287),(1962,8412728714190879137937),(1963,87421241901083),(1964,7708172341677700124820318760296474),(1965,106115020071065),(1966,1441249191900184608),(1968,309514329630138465305336471574),(1970,264946977058585738679398146062),(1971,128105319817359),(1972,12765583798204147130397),(1973,86742825904327642453377050),(1975,15975236169797300600849),(1976,122406174417886809864421391),(1977,1085495068646301872),(1978,104576031414278396255363103),(1979,11585037196439035723823),(1981,52174511276858908223245567086349860904),(1982,72845455256526777952116878),(1984,94907466065759236446699543),(1985,3732416480631746550397719739105311),(1986,8633913992795529773222),(1987,16108036264),(1988,103916131229862),(1989,13577348638134156230704),(1990,86441553765684210439553055),(1991,73146875104243433854066857),(1992,13577312604388663779376),(1994,11142306355109513519118),(1995,37782510941167466200686609),(1996,68915671624574580175495336),(1997,1825580289944514897476308764278790),(1998,14508844000472858901004305),(1999,96768164479022),(2000,19647258389718843613388814),(2001,76473745672662026517029031),(2002,932341341543014539),(2003,66497856824778177679360139),(2005,932341341542989959),(2006,648574427944591439),(2007,616568195125877223662843969680),(2008,1002758937318736161087940681743),(2010,1121528812259319953),(2011,788225053955334286),(2012,842269349196734606),(2013,10551893420373096783894),(2014,824254950418817166),(2015,8892357563211104788625),(2016,23878683284360327426474001),(2017,235851754373152),(2018,7158165463545855164550),(2019,264946674384368444856428871694),(2020,9298140877039728304144),(2021,12214992912),(2022,136354073067610),(2023,138555109589116),(2025,309514329630133965006056054801),(2026,41874373622328765723465496250787741743),(2027,8043708243427744768027),(2028,6491118844266153468700924303376398),(2029,12482723895),(2030,1059696320886729280101571313679),(2032,166582521921568),(2033,981886983952621703),(2034,6863008500583537827867),(2035,55617266144289887205113992),(2036,264946673867810079443064709137),(2037,9150639005139001606187),(2039,14462490561363849658374),(2040,37783396411922195417628704),(2041,166029410197518),(2042,133602945179801),(2043,102266796187706),(2044,15033376864),(2045,16644833376),(2046,13087326310),(2047,8855491110951476633678),(2048,54408008319310178454085665),(2049,16644292638),(2050,1080962878159519856),(2051,9298244509318241558704),(2052,9298212975316300472413),(2053,41875144472763757057525538908229812372),(2054,122407096840672632358789126),(2055,1121529913448792245),(2056,16241918016),(2057,12885893184),(2058,16644571200),(2059,7084252339176946802719),(2060,7084252339178893434944),(2062,58035339130936131205513280),(2063,1026919682966642856),(2064,10551803340134145040398),(2065,1117025214376837288),(2066,5111783772597318875670584388583580),(2068,106115288629401),(2071,623997044361407767068206882996),(2073,6973698022811108753576),(2074,16644243480),(2075,2031851),(2076,8855491099955487432747),(2077,109413085282471),(2078,1080963428250927248),(2079,7600896314764337471503),(2080,8855364976073895190575),(2082,7342632904284829974678),(2083,136351925583930),(2085,136355549462640),(2086,12215058456),(2087,981883686357368922),(2090,711654513232846881),(2092,16242032718),(2094,12885844032),(2095,869298093786652817),(2096,810742502202146832),(2097,1139516820207952017),(2098,9298275991627162722397),(2103,596758433196655324194147631256),(2105,1121502421430018193),(2107,46528334586882875688620297865438298118),(2108,711652310518079505),(2109,711652313672720417),(2110,41210936227030990205996169460550336544),(2111,8929075414271926919334),(2112,16644685902),(2113,940910601039015841510602686524),(2114,264946977058585738679398121486),(2117,7600927850414807457873),(2118,6789212565475876470904),(2121,1085473625686122641),(2123,106394622792091009227685905),(2124,8965959893569615552647),(2125,945869183794995350),(2129,1121530463741477032),(2131,1876089),(2132,343040851092165006811980455114436275068950),(2134,1085481873164558512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575820,get4 s2575820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc6ffc70101b1 0x213c37188469c13 0xf0c701909a9c27 0x375c7d18e569c07) (w 0x5541f383c70e0e 0x1b44119812b1bb2 0x38241f3812b078e 0x13c0aa80ff05fa)) (q (w 0x351c1f18e6e9bb3 0x1c1c0aa81f707ca 0x18c7378a4e87cb 0x293e0aa81f303ee) (w 0x3fc6ec870107c9 0x26e2027c2fd009e 0x2e6446c43e58ce6 0x38260a88b3a9bb3))) (q (q (w 0x225a70ac43320bd 0x8144164e438306 0x2eae5d588549ca3 0x3a0645d81fd112d) (w 0x3a1645a81fd1121 0x3a3621984311ae9 0x3a3a757c1fd1751 0x7f47284ed1887e)) (q (w 0x3c4674e519756 0x31ac13b908d0012 0xf9c57786ef0862 0xaa463c48cf85de) (w 0x1c437f4c6b84da 0x1c61f3839b0752 0x36b26c9c6731b25 0x27ec52b8a530c52)))) (q (q (q (w 0x14ac5184dad8ce6 0x2ca65948bac9da7 0x2eb64468183134d 0x2e1a76cc37b04bd) (w 0x393c5734d939b26 0xd345be8ef095cf 0x31ba727ca79028e 0x30ba637c247045e)) (q (w 0x364c76f4c2f8696 0xc741a2833f087e 0x3b426c9c46d08d2 0x11b42348345067e) (w 0x2a5e2218a969da3 0x2af45998dfb15cd 0xa8c7c24dfb869a 0x110c76dcd8b15ce))) (q (q (w 0x51c1a68abd1bf6 0x21ba6fdc7090e1a 0x3a0443a4e859d0a 0x3bc638680d89d03) (w 0x3bd623c848917f1 0x289a780c0a70621 0x3e02513c64b0c92 0x26da78aceaf02fa)) (q (w 0x98c4468f330482 0x1064212842708d2 0x193c326871f0e3a 0x270c4bb88df0de2) (w 0x269a795ca530dc6 0x33042ee8f4d8e16 0x211c6e889b69ebf 0x8ec11e824110d6))))) (q (q (q (q (w 0x3d8e15d8b129ba3 0x10fc5c38f6d828e 0x22346e884690832 0x3cac34b880d1ebe) (w 0xc7433986e31282 0x1f3c097803a9e57 0xf0c764886b0a62 0xddc7fa88471b7a)) (q (w 0x3d8c0a38b870696 0x270c4bb88df084e 0x3db201dc759063a 0x37442348d930832) (w 0x2d3c37a803b111a 0x209c4118af70d2e 0x19cc4a0831d1e56 0x269a01dc6e313b6))) (q (q (w 0x90438589b70baa 0x19cc7af8b49111a 0x2bb47c08eae8a63 0x91c11b886b1162) (w 0x26da37ac88d1282 0x7ec44686f51ad6 0x211c30289b68deb 0x29c437a823d0482)) (q (w 0x209c412876d0e82 0x119c0fd84190a62 0x25044ed803b08da 0x36477886e313c6) (w 0x14c637189dc8077 0x341c7a6403b8076 0x1bd67af88270e82 0x269c8068bef0811)))) (q (q (q (w 0x25dc46f87190e16 0x1543f587350dee 0x20546f7866704b2 0x20044028a811052) (w 0x7c7a08a570c9e 0x1e2c3a08a430602 0x270c4bb88df0d5e 0x10943398a530576)) (q (w 0x1fe44068dac803f 0x237c3578425003e 0x101c2df8666803f 0x203440087411052) (w 0x1bc43858697134e 0x1b8c00f8b490e3e 0x1fb200fc2bb0ce6 0x295c12c8f390efe))) (q (q (w 0x1e2c4148af71bde 0x7c413881d1046 0x2e1c33981470576 0x1b8c4f1894113b6) (w 0x1abc77883ad063a 0xec1ee83cb01b2 0x3d7c5338d6a803f 0x193479e826280ab)) (q (w 0x2a6434a8a530de2 0xce43f187e115ee 0x211c51190970666 0x1544468dd1047a) (w 0x270c4bb88df136e 0xc5a02ac1fb0dc6 0x79420380890562 0x209c483876d0e82)))))) (q (q (q (q (q (w 0x2bb42138f5f0dea 0x90411b888d1162 0x1b8c4a081fb00aa 0x3c8c36240558ce6) (w 0x232c65a83670ac2 0x1c2c4d385dd04b3 0x209c40e87411502 0x3c4c221888d1ebe)) (q (w 0x276c339805508d6 0x7c37189e31282 0xf7406c8ef108ee 0x7e298803b07c6) (w 0x2254660870b1d65 0x15638589ae8077 0x7ec12089bf1e8e 0x3a3c36f884f13ee))) (q (q (w 0x101a199c3dd07c6 0x18422dfc3170562 0x22e2326c1fb20ca 0x19344df82371e2a) (w 0x27dc44a842710e6 0x156c4df464d9292 0x3aa41238c6f06ce 0x27bc4fb81fb0c9a)) (q (w 0x21cc108811a848f 0x213c3c78eb3135e 0xe243858ff5056e 0x101c202834b0c96) (w 0x5f463f869708a6 0x11b445c831d05de 0xeb41238a4f08d2 0x225421389d30d5e)))) (q (q (q (w 0x209c3a087610eda 0x2094538882315ee 0x27bc4f486730076 0x27ea123c9f71292) (w 0x3a4434b81470c6e 0x26ba2adc673063a 0x91c3858eb304b2 0x209c40e87411502)) (q (w 0x19cc4a488950076 0xee4fb89ef13d2 0x19cc123c31d1065 0x9664f7884f13ee) (w 0x19365a485d500a9 0x2094327ca710c09 0x96423384190c9a 0x90411e89bf109e))) (q (q (w 0x9664f789f703f6 0x1fe44068f9113f5 0x106418e81471ec6 0x964234846d1da2) (w 0x27dc4f786731292 0x170c2be87b284b3 0x17540c684c50e3a 0x108c4d78b9704c6)) (q (w 0x193438583390c6e 0x2a642868b190d2a 0x14e4540882915ee 0x22e43ef87e30fc2) (w 0x9041148333137e 0x19cc4e9898511de 0xb544fb89ef13d2 0xf8c74786df109e))))) (q (q (q (q (w 0x554531433387ba 0xce604480931172 0x28645a088010ab5 0x26fc19c8a430f06) (w 0xc747488147009e 0x1b7c427833308d6 0xf741f18e8f0886 0x25244f4803b04b2)) (q (w 0x7c4fb89ef13c2 0x7e778847701b2 0xee6ea830b0a31 0x3e3a12cc52b1abd) (w 0xcfc233430b84da 0x9047fc43338886 0x7e81b801e898b 0x2be2286c32d1da5))) (q (q (w 0x26e40be8b390e16 0x156e444893b1156 0x1936213817d0809 0x26ea34ac0930769) (w 0x33e22adc9c10ab6 0x13c7fc46f587ba 0xf8c44e46f7828e 0x24c685471984da)) (q (w 0x1fae49c887f106e 0x269c57e8a891e5d 0x25044468aed108e 0x1fb637189e313b6) (w 0x92411b81fb1c36 0x51c38486f70e16 0x13c26280d90e1a 0xce46be44c5828e)))) (q (q (q (w 0x22e4427817d0f3e 0x8dc12488951442 0x13144a489bf0482 0x51c027870903f6) (w 0x1fb219cc0d90e1a 0x2c42262ce1b1ca2 0x15642368de505ee 0x13143f6cc5506ba)) (q (w 0x51c37b85a10b4a 0xce453c889b0e16 0x36400f870d0e12 0x16843f6857e898b) (w 0x27dc4df88b91d66 0xeb444d870b098a 0x3643868147009e 0x131600f833914f2))) (q (q (w 0x1bd474786e31e25 0xce453c84c50542 0x41434339803e 0x95c3b7878f0ef6) (w 0x18a43158dee8003 0xb7c1c682950002 0x290c5f88407060e 0x2a1c5a087870576)) (q (w 0x60c687650ed2 0x1b1212bc3e30615 0x12dc24b856d0b0e 0xee455a8da30d56) (w 0x344c3438e4b077a 0x37ec23b8edb07c6 0xbf406c87090e1a 0x7c19c834d1cb6))))))) (q (q (q (q (q (q (w 0x11ec062851c803f 0x31600584790022 0x7a14acc2d17c5 0x844417401f9bfe) (w 0xce67288bab10ee 0x37b21c6c53113dd 0x60c2eb8ddf1506 0xef60c18dec8773)) (q (w 0x3e321f1c7eb1141 0x1f22262c0a10002 0x11f477a457f898e 0x287c51e4485890a) (w 0xa2470745879e8e 0x18ae1bf8ec88c53 0x228a37ac0a71e89 0x20e237bcc371892))) (q (q (w 0x734075477b843e 0x88c6da41cd81de 0x88442b47eb9b12 0x24c4110885c8fdb) (w 0x20561138a02900b 0x20ce7378b791c01 0x21ce1bd814f16f5 0x375428c82f30d21)) (q (w 0xb3426d80bb062e 0x22765388e329137 0x3314483c5d51e99 0x278c4ad886b0842) (w 0x36400f8c090dc6 0x1fac0fb49fb9de2 0x2aba50fc1fb0282 0x2c45dc4a218292)))) (q (q (q (w 0x175445e8b2a94a7 0xf2408b8c76917b 0x276c38789a694af 0x270c4f18051191e) (w 0xcac60486e312ee 0x1f3a531c01f2026 0x211c45888331732 0x88c10786e3111a)) (q (w 0x404c53181fb0436 0x298e7788147003e 0x108437189071795 0x50452949079812) (w 0x83c37188471162 0x241c2a14a838446 0x36453190131506 0x241e00f89fb1de2))) (q (q (w 0x14c24fdcb990ffd 0x349c6924531920e 0x298e0588250920f 0x4072541c2391e75) (w 0x228c1018881033e 0x68c43b4afd9b22 0x5043ad4b118356 0x69c0cd88108eb7)) (q (w 0x2e1e2eb8a7696f3 0x14625d5c6af1a6d 0x217a26dc0a909b6 0x39d41b5877b8ef6) (w 0x8e40ba4bb983f6 0x1c046a94bef8246 0x1d6c0f945318a62 0x217a3adc8570f72))))) (q (q (q (q (w 0x7dc4408141042a 0x30b603181fb0332 0x36ea637d0171145 0x5044294c7f8352) (w 0x15f42664cb58332 0x12c2662c5c50b86 0x15a409b857b02b2 0x1cdc00187d10ea6)) (q (w 0x281c51e801d01fa 0x2edc3f485610eda 0x15ee0c6860b0c22 0x74a3e8ca2110ad) (w 0x5641fe4a218472 0x1f447e2815f04d2 0x40644a94485890a 0x86c10788768fa3))) (q (q (w 0x83c4534c6f98de 0x83c4584cf992a2 0x1d6a685c6e312b6 0x83c3dc475b8442) (w 0x31bc57e819f1a27 0x344e68988c8833f 0x1fb64648a1f0fd9 0x27a22dfc7410b7d)) (q (w 0x27dc02880d90e12 0x101a50fc9d3130a 0x26743cc84db1fd6 0x14e429387a7109e) (w 0x60c53b845d0a3e 0x243c195841f0bae 0x18ec53d44db9292 0x37fc50f4a7b8c72)))) (q (q (q (w 0x243c00f89631292 0xd9c5bd4a1f93de 0x14c47788a1e9abf 0x3640a78d4a943f) (w 0xe561ca845a9a97 0x4bc3f4876d1411 0x2614477857b0c22 0x15ee45c89af1292)) (q (w 0x106c5134a098096 0x2bdc22e869b083a 0x35f638089f6944f 0x292c504ca090baa) (w 0x7c4b183ad0176 0x1b9c06c8ef1143e 0x364629889af13c2 0x4bc5408c531a39))) (q (q (w 0x149c6ef8c610fbe 0x1bc16689e89b27 0x15842e384c3098e 0x213c5408d1d00e6) (w 0x2ef441887df025e 0x1da26d1c99d0c2a 0x289e3b187a7144e 0x175c44a85271b45)) (q (w 0x36444ce818d1b26 0x252450f8e9f1172 0x14c44d789ef1de2 0x213c19d8a269b47) (w 0x368c04480a7147a 0x6346c985d30ba2 0x26bc6c8899d0a4e 0x27bc4e9898511de)))))) (q (q (q (q (q (w 0x252400f896313c2 0x287c74f88b91de2 0x289e06c870b0a62 0xff26c8c14b156d) (w 0x46414483a302de 0xdfc2bb862b0792 0x204c06c8119829e 0x14c400f8a1f144e)) (q (w 0xc5c18e8a76943f 0xee44ce8b5b0a3e 0x258c0cc889509b6 0x1a4031806b003e) (w 0x1b9c4f4857b1292 0x27bc50f89e1135e 0x7c4b18ef10096 0x36438483ad0a62))) (q (q (w 0x15ee3e2850489b7 0x17543e2cdff13ed 0x136e29889af09b6 0x136c513c70b01b1) (w 0x1b143808f2289b7 0x364c38484769b27 0x4540898ec901b2 0x14c450f84db1026)) (q (w 0x398c5cc881289b7 0x83c44a884f1172 0x136c0fd821b0446 0x136e00f853112c6) (w 0x370a298c2251ce9 0x3a7c0aa80b91452 0x21ea50fc00d1496 0x29c66e487b80da)))) (q (q (q (w 0x36b64818d1c9b47 0x278a5d3cba7092d 0x10845e54db58e02 0x256c6da8bcb8baa) (w 0x3bc400f8c090dc6 0xd243144db581b2 0x124c2788b648c53 0x301e60385150916)) (q (w 0x2e9a5ebc4c317ad 0x12125d3c4910a7a 0xc4a242c0d90232 0x29226e1c3490512) (w 0x45c5f54db59b6a 0x37464788d3697d7 0x1ca26daca271b69 0x283c3f44de58892))) (q (q (w 0x31fe0d68c7e941f 0x13726f7cd931d91 0x8844154dfb8a1e 0x5041b58e018446) (w 0x23225dcc1fb1772 0x280c0f98bb90eb6 0x361a3adc1fb03be 0x182c5228de1041e)) (q (w 0x6ac10d8b789773 0x88465a4afd95fa 0x18c61681f70436 0x34a45574b7983f6) (w 0x30b600f8b7902aa 0x67e63781a3033d 0x7c6da875b1a15 0x7c6858db4996b))))) (q (q (q (q (w 0x30b66da8cb5185a 0x674694c21b1021 0x154c3ad8b791192 0x20e22a9cd0b03f6) (w 0x1cc639888810432 0x4340cb81f70162 0x1fb60fd8b790fda 0x3ba5bcce691a25)) (q (w 0x167c2578173016a 0xd3c76485991a3a 0x206431986a6895f 0x166468e84af0792) (w 0x44c0868115069e 0x67c1a78f1f16f2 0x32d43f686f7148a 0x36d40fd860b003e))) (q (q (w 0x2562257c4db185a 0x154a353c8af041e 0x12be6da84af003e 0x12bc4098a1f1cf1) (w 0x25246478d7c8aa7 0x213c1948553143e 0x243c40989af0eb6 0x154e00f84af12c6)) (q (w 0x204c2a980a51495 0x12bc4098e9f095e 0xdfc3c98c268aa7 0x12142a9814b01b2) (w 0x7c3058553001a 0x152c7a74553944e 0x22e41078a088eb7 0xeb438689af0d5e)))) (q (q (q (w 0x204c00f89630aa6 0x36438580d9095e 0x10123c9cd4b0aa7 0x1ebc3cf845b1456) (w 0x7c30584848fdb 0x12163c98553001a 0x2c9a2a9c22b03ed 0x2daa3c9c28d0182)) (q (w 0x28260038d2f0af2 0x241a50fc0071bcd 0x2a5400749078186 0x15b45a14a2b9d16) (w 0x14520dac53b036a 0xff229dc47908f6 0x97c7e283c90282 0x2a56134815f04b6))) (q (q (w 0x21e643c863111fd 0x1a8a47fc3551c41 0x1aa25a1c6310c66 0x53c68f4b798d1e) (w 0x32d63a08406985b 0x229c442864d126d 0x3408684de9a17 0x1cb6158872c89bf)) (q (w 0x125a32ec65d0601 0x168c2d089d5130e 0x352e2958d229a3f 0x246c49388351226) (w 0x20aa6dac929125e 0x54c61f4de1842e 0x379e0a18a52987f 0x386e109821d1059)))))))) (q (q (q (q (q (q (q (w 0x21ba6f0cde110a5 0x2cea710c84b043a 0xcec3f84e51827e 0x397e72f87a88fe3) (w 0x5a73ac42d1691 0x39d44a54e79843a 0x39d643f8943128a 0x160e2c1858b0d89)) (q (w 0x20da2c5c4e10a39 0x30c45a74e8f8676 0x27344bf84969d23 0x42e085812c9d5f) (w 0x7e2768c1ab14bd 0x108456d4ed3817e 0x378670d8de09db7 0x412a77ac6e5124d))) (q (q (w 0xc5c0a38f158656 0x84c43f4f1f863a 0x109c7e74f2390ba 0x25c2bf4f2b8bca) (w 0x21444cf89b10b02 0x15ec6f6457f93d6 0x21f459c89288af7 0x26c259cc92f124e)) (q (w 0x3ce64f5899f1bda 0x244a721ce431361 0xbc41b24f3b9fb6 0xe461c889a89e7b) (w 0x3d1626382bb0f91 0x2b1c79c85c30721 0x392c3544f4d9532 0x1f3414c87709e9f)))) (q (q (q (w 0x321466582d70c5a 0x116c390857d0ad2 0x26a47c689969ebf 0x333c3d382bb0ec6) (w 0x30a44b24f6388ba 0x22044a9895d12a2 0x30a445a4f6d92be 0x22a445388b310ee)) (q (w 0x9540818f5e9ef3 0x2b4c2038f4d080a 0x1d8c3d38a99150e 0x158c30782558eca) (w 0x170c3d04f7f9ef2 0x23523d0cac71e9a 0x1ee440b88d118e2 0x2c7a7a6c12f02ae))) (q (q (w 0x1e9c3b28a9915a6 0x8044164b1f8ec6 0x30a44324f818416 0x7f4742886d10c6) (w 0x31c44e44c299ef2 0x27a2742c9a51326 0x4d44344f8f8dca 0xf3c22d4f939246)) (q (w 0x170a1e7c4211b6a 0x281c3ea8db5831a 0x3e8e2948cbe8fab 0x3ea648e86eb134d) (w 0x2b045408c050a15 0x3e3e7c78926980b 0x2de6150835d16f1 0x3c321d7c2bb075d))))) (q (q (q (q (w 0x386476f904f0576 0x22aa7d9c359063a 0x3c2e83d88671e16 0x3d6c70c8e9b1dfd) (w 0x276a70cc3591e16 0x263274dc9270dd6 0x263a7e8c98f1ec2 0x83c55c4cf999f2)) (q (w 0x83c4ae4abb9576 0x2aec6b64fdf9372 0x15ee0c6857a9577 0x239427a858311b9) (w 0x24130800f18b2 0x362c1568b790026 0x8f472d8b7d0d1e 0x1c041ae86df18b6))) (q (q (w 0x39fc69142618e12 0x160e4aa89bb1082 0x263c4a882231079 0x108473f87f096f3) (w 0x25544dd89b91082 0x20fc11189528fe3 0x3fae07d878e9adb 0xa64198838b0766)) (q (w 0x321422d8a07080a 0x209c3d8876d0e82 0x25440c684212106 0x229c4c88999131a) (w 0x2fdc5458b489fdb 0x26e439388ab0842 0x40364aa89bb1342 0x4bc809c7d90fd9)))) (q (q (q (w 0x3f7e7ef88b2a02f 0x51c04490411461 0x2e643bb8e711b36 0x265c4cc88d10332) (w 0x22428648d1931e 0x1ddc7388841028e 0x26e446c81991732 0x27ec6cd450d9376)) (q (w 0x2e040a349fb8a4e 0x28f47c686670112 0x30943b688071082 0x2fdc0c687db0fae) (w 0x26e439388ab0ce6 0x21ba518c9bb1342 0x7cc4258143043e 0x7ec3ff81991732))) (q (q (w 0x30966188b489703 0x19cc400881d0d32 0x39fc61781469863 0x20746188b3f1692) (w 0x2fdc3eb8a81100e 0x26e439388ab0ce6 0x11b2617c9bb1342 0x3d6c36f8b732052)) (q (w 0x824106886f1096 0x3d62437c1fb116a 0x1e9c3d48a811532 0xf647eb8b2d1906) (w 0x10844ce886319a6 0x25442d185a50b42 0x265c4cf8993131a 0x37b2738c5cf131e)))))) (q (q (q (q (q (w 0x2b0454085071806 0x2a046f64c03898e 0x32142f287a70306 0xec434e8b64a033) (w 0x168c2d08b43173e 0x406e38487010c32 0x301429282271081 0x1f34001849d0a0a)) (q (w 0x63c2be85690906 0x37b42e087210322 0x1ea45608a811532 0xec418e8c850f4e) (w 0x255427284f50842 0x27044d9896d11ae 0x131c80d86030c02 0x39c42c286af0b9e))) (q (q (w 0x2d920c7c7010e12 0x168c2d08b6909f6 0x26844d281918c32 0x27240c8418f831e) (w 0x63e0c787091372 0x2b140a3834f1071 0x321444088a31a0e 0x117224ecf07063a)) (q (w 0x127444b8965083e 0x1f6c3d8876d0e82 0x127618e8f071bda 0x2b140a3834f107d) (w 0x158c2108b1f1ec6 0xc7445489b112a6 0x51c1a788488ad3 0x108458f8f63158a)))) (q (q (q (w 0x127445989eb12ba 0x334c18e85691e0e 0x18642d08b430762 0x1ec4642449d8b9e) (w 0x2fdc1d887db063a 0x255439388ab09ea 0x18044e089a11372 0x16142e7818f093a)) (q (w 0x63e38087091ce2 0x2a040f981771bd9 0x321480c87a702aa 0x5340a98810893b) (w 0x5dc0c181f30eee 0xf3c0aa87ec8ad3 0x37b43ed87d90f62 0x12742108b450ad2))) (q (q (w 0x51c5278f14879f 0x3b407880b10556 0x127418e83cf1652 0x173c3038f6d09fa) (w 0x127653f8c82879f 0x19cc1ec84210e46 0x3abc68f895910d2 0x173c1e785f919a6)) (q (w 0x16942d186190b0a 0x37b21e7c61b0b42 0xf64721845b0fa6 0x27dc43a8cd315a6) (w 0x173c1e789d912ca 0xf3e2d085a50b46 0xf64443849d1981 0x26bc4328cd30ce6))))) (q (q (q (q (w 0x26944d889ab12a6 0x168c2e783cf093b 0x1de21e7c5a10b4a 0x1e8420286e50236) (w 0x1e9c3d487990ebe 0x320c0c186cd0d96 0x10841ec888f161a 0x25744f4886d19a6)) (q (w 0xf3c4e489eb1352 0x173c2d185a50b42 0x1c2438687010d5e 0xf2c5278a9a8237) (w 0x2d2441387b11906 0x25544dd82270842 0x180c4e089b90b06 0x1c2473885cf0236))) (q (q (w 0x406208dc18f0e02 0x1f6415887ed1e3e 0x2fdc56d8089025e 0x3c1c2108f7f18e2) (w 0xf3e2638f6d1ef2 0x4bc7c984212025 0x3a144ac818d17ee 0x173c1e78cd3115e)) (q (w 0xf647a943cf898e 0x21d445d8cd315a6 0xf3c4ec896513ee 0x173c24e85cf098e) (w 0x4640148aae879f 0x249c18d80e91042 0x51c42482b1025e 0x254596873b1932)))) (q (q (q (w 0x223c12a80890142 0x3dfc1ec84fd0366 0x2da466985630842 0x27ac4ae89e910da) (w 0x186c1e789c91166 0x18642d185a50b42 0x1c2438086af0b9e 0x40344e041198e1a)) (q (w 0x63c08d81190367 0x1c2438085cf1ce2 0x218c10988848233 0x25442d285a119a6) (w 0x179208dc98f1326 0x223a0c7cfcd077a 0x26d45b242558426 0x293c375891e877b))) (q (q (w 0x2e7c1de86fd136e 0x26d424584f509f6 0x1c24380901b0c02 0xef608c81fb0b0a) (w 0x2a0440e8b492095 0x19cc1958144879f 0x7d444881470112 0x5160bb81830ad2)) (q (w 0x51c5a48a471c41 0xf3c15d881d02aa 0x5146f68adb1502 0x51621081fb098e) (w 0x5144328213110d 0x12763728922828b 0x9d413783fd149e 0x5142fc8cd31a3e))))))) (q (q (q (q (q (q (w 0x16940fd85850b9e 0x225a0a2c5a30b42 0x276443a8cd30426 0x5162d085a5028a) (w 0x15a67b6895919a5 0x27244368cd304a9 0x16942d08569028a 0x5dc7a18146828b)) (q (w 0x2a044148ded167e 0x10843398b49103a 0x26e44aa89bb0fe2 0xef40a289c11342) (w 0x7ec38487010b9e 0x2b6a0a2c1190236 0x221a12ac4c71e0e 0x2b4c12a88a90402))) (q (q (w 0x217c0fe88a284ab 0xaec12a43bd9102 0x22cc100888e84ab 0xd3c0a383bd04aa) (w 0x2d0c1d88cd30672 0x173c30c85a50b42 0xd3c15d814684ab 0x10840c683b115b6)) (q (w 0x1c9c4558a4509ea 0x27044d089b912aa 0x16142e782550c02 0x81c429411b8236) (w 0x3a046148f7904ab 0x22bc10388688b07 0x16842b4858319a6 0x51408d81b30b4a)))) (q (q (q (w 0x1c2438085cf0232 0x60c2138ada8233 0xd6432c411b898e 0x16845a18b9f0762) (w 0x1c2438086190b46 0x3d6c37e85ba828b 0xd6477f81b39cee 0x122c27a8b9f0762)) (q (w 0x18044da82290542 0x1c2438081450c06 0x2a4a2b4c1190b0a 0x3cac1e74583803e) (w 0x63e00f818f079f 0x63e0c7801f1f9d 0x181e4f4801f1de9 0x12720c7c583031e))) (q (q (w 0x17e46698d1f003e 0x168c2d0818f093b 0x3c820c7c5850b9e 0x39fc0a384190696) (w 0x20746188b3f1692 0x263c3eb8a81100e 0x54c28645f98ce6 0x37b40bb81f3029a)) (q (w 0x26e44dd82290bf2 0x180c4e089a1131e 0x1c042e78569031e 0x4620c7c1190e12) (w 0x3dbc3ed4145828a 0x9845fb818d1082 0x263c4dc87271156 0x173c0a286031342))))) (q (q (q (q (w 0x63c08c87090e02 0xf3c6f68fcc828b 0xf3e7bc801f0ac6 0x31c409a801f125d) (w 0xf3c4d888751176 0x3e4a286c5830c0e 0x334c4578e85003e 0x168c2d285a10a1a)) (q (w 0x28c44c7450d8b9e 0x173c0a2850d1382 0x63c08c87090e02 0x334c1ae8338828b) (w 0x16942d08b430762 0x38641d843398c32 0x180413082a109ea 0x161438083390c06))) (q (q (w 0x30a4447433983f6 0x12742c18e81079e 0x173c2d185a50b42 0x30bc4c743cf8b0a) (w 0x7ec19c83cf1382 0x173c08c818f028a 0x2a4a08cc7090e02 0x218c77185ab1fea)) (q (w 0x323c5bc822106aa 0x182c4cf898d12a2 0x2ae20a2c31d0e02 0x426a0c7c5bb0a62) (w 0x256c375891502aa 0x5dc2b0818f0dfa 0x25742638ded0b82 0x1ec45408c8512a6)))) (q (q (q (w 0x173c30887e90fbe 0x124c5cf848b0c06 0x1614305860109ea 0x2b1c6f68952879f) (w 0x290c2d787830842 0x88c1168848893b 0x51c24e895d102e 0x5dc0cc81970fd6)) (q (w 0x50c0fb81f30112 0x8846ac449d83f6 0x1bf4527850da09a 0xf3c0fd849d0b76) (w 0x2e7c24586030b9e 0x182c30084f50926 0x16ac43a43cf8b0a 0x17fc1eb83d513ee))) (q (q (w 0x117c79c84010cce 0x106c3d88a811052 0x285c3f487df083a 0x15a647989eb0c22) (w 0x8b40a18b0f1519 0x88442888751732 0x131c2b481fb0446 0xf3c4f589b112ca)) (q (w 0xec418e82a9028a 0x1c242e78693173e 0x13d427284930c06 0x4642c2860b0c02) (w 0x65c46841458e02 0x218c598822d03e6 0x7ec5bc82211732 0x420c4128a710c22)))))) (q (q (q (q (q (w 0x182c4cf89510842 0x257c2938c96879f 0x19e463645af991e 0xa6447389cb0afa) (w 0x320c5a48b2b0e46 0x25ca2bec4211996 0x15f44af8b490ce6 0x37b426385c10b5e)) (q (w 0x20a454087e90f62 0x18443f08a990fbe 0x254c21083908afb 0x1bbc5e5818e8b5f) (w 0x182c6f6857d02ee 0x63e30887df1502 0x2124058822701d9 0xcac19d831d028e))) (q (q (w 0x63c4ae89e5191e 0x18443f08a990b5e 0x257c1168b44831f 0x65c5ca8b810fd6) (w 0x12740fb81f30112 0x1f7a24ec1fb0286 0x1b3c293860d1806 0x12760fd84c7093a)) (q (w 0x26ac2d78527103d 0x50c58788168bf3 0x21244368b99045a 0x12744ae82230442) (w 0x63e0c781fb0bf2 0x2144497833b17a5 0x8941138a4b10ea 0x1ec460181fb038a)))) (q (q (q (w 0x183404487e90fbe 0x25942638527172a 0x63c4f589b113e2 0x1abc2e78145079e) (w 0x13d424586030e12 0x1614305860109fa 0x323a0a2c7010232 0x267c4c6895119f2)) (q (w 0x3dd4451418f8c16 0x2a04642895312ba 0x18443f487df0f62 0x2ee47fa8aba838b) (w 0x291437b83550b56 0xaa43058709038a 0x716380831d031e 0x22ec263820f0ad1))) (q (q (w 0x7144f589b112ca 0x2e7c1d8831d031e 0x124c38485cf0d26 0x182c30084f509ca) (w 0x51438081190b0a 0x267c67c8fec831f 0x2fdc5e588a2838b 0x1f7c54084c70afa)) (q (w 0x3f47af43cf8c22 0x281c6da8421080e 0x22cc471895d031a 0x1d045408a99079e) (w 0x1f7c3f087b10eda 0x2d221e7c6110fd2 0x83c45a8527103e 0x149c648449d8842))))) (q (q (q (q (w 0x12744af88a30ad3 0x17e41e78fdf098e 0x131c2b443cf8c16 0x27ac4d889f11176) (w 0x63c0e283cf093b 0x1c0435785cf028a 0x51608c860b0e12 0x5c29480970f91)) (q (w 0x4c00784c70576 0x3b8c8278edf0012 0xc741a681470366 0x2e7c1d882a10552) (w 0x124c245870904c2 0x8a42c2860109ea 0x63e380860b0c06 0x1bc477183f11339))) (q (q (w 0xc7464b86972116 0x1064234846b054a 0x2bdc54c90830e3a 0x3ffc30887e30fc2) (w 0x7164cb8999133e 0x3b8a1e7c3f11ced 0x20f436f83cf20e6 0x160c2d58863043e)) (q (w 0x15a611485cf038a 0x7d4055814d13f5 0x300c0bb8d9b03e6 0x325a2beca811bda) (w 0xe442938419189a 0x160e114857d1356 0x17e600f8ef520f9 0x51c65980970501)))) (q (q (q (w 0x22f22ffca970886 0x11a437f84190d8e 0x2124221905e8c33 0x17e430c8dbf0bfe) (w 0x1e2c11489110c8a 0x279429386110fd2 0x40a46df85ba8bf3 0xc74236846b0886)) (q (w 0x2a642c189a90bf2 0x182c30887df0fc2 0x33d480245838452 0x17e636f8f5b16e6) (w 0x16ec1e790732009 0x149c6cd86df0bf2 0x3a441c845f98c16 0xe46114857d1356))) (q (q (w 0x212436f90731dbd 0x16ac1e7886d043e 0x1f7c2c183910c0e 0x1f8454c87e315ee) (w 0x26c21c8c5f90c1a 0x1f7c1c889eb0afa 0x63c2b485f90c1a 0x180c38485cf0452)) (q (w 0x46430586010916 0x63e0a285850e02 0xeac1bb8fe10501 0x1bf437c84690396) (w 0x3ecc21f8f5b0b76 0xd4c1a681471aaa 0x9845cf83b1063a 0x180c38485cf0672))))))))) (q (q (q (q (q (q (q (q (w 0x180427a84930916 0x161438081190c16 0x246a0e5c18f028a 0x1a6409a831d18e6) (w 0x16ec4318af71fa2 0x8f411d87e31b36 0x173c0e28611039e 0x182c300848b0c06)) (q (w 0x26644cf8fff0b0a 0x10c1ab80f0838b 0x218c36f8f5b1dc6 0x7ec1068209107a) (w 0x13d430188a7038a 0x1614305860109fa 0x2a947ba8fcc838b 0x3dd445a423b803e))) (q (q (w 0x25cc6f642619356 0xa064148a81098e 0x20fc48e809514b9 0x366c5a7831d18e6) (w 0x1fa43b681cf047a 0x3a420e7c7e315ee 0x22a443281cf0a4e 0x9843398b490502)) (q (w 0x1f7c540823b0b56 0x1f8454c87e315ee 0x3b20e7c5cf0c22 0x212411dc34b047a) (w 0x28f456281470112 0x22cc4d4818d1f1a 0x18443f4876d039e 0x30945a741cf8b9e)))) (q (q (q (w 0x1f8c3f08af71532 0x21bc293860d0503 0x16ac303439183f6 0xe44459820910da) (w 0x71424e85cf039e 0x13f40a2818f0396 0x182c301860109ea 0x1c2438085cf0232)) (q (w 0x24fc0c841198b0a 0x2f4441341458e1a 0x21fc1ec81451cea 0x334c4a4885d1e46) (w 0x173c2d185a50b42 0x1c044a5893f0e12 0x2c1c2dd41458e1a 0x30cc0468192831f))) (q (q (w 0x345a046c5291a6a 0x89c5cc81f302a6 0x2504362808d106e 0x4040c786f908ee) (w 0x2b0454085c502ee 0x184467787df0ac2 0x24cc46185850b9e 0x51449d81df098e)) (q (w 0x1c045cf81bb1286 0x1c3449f8b590e12 0x8b40cb88c4811b 0x50c41b81f303de) (w 0x24c40fd88050446 0x325c1138e8e8203 0x1f7c4a2857d0a4e 0x122c0808611011a))))) (q (q (q (q (w 0x51430186011276 0x250c49c85850b9e 0x252c49889370e12 0x23638687010232) (w 0xf6460a87d308bd 0x252442e8f2310fe 0x24fc2d185a519a6 0x52440c83c68203)) (q (w 0x51625e85bb17f2 0x42a40c7c343028d 0x1b140978377170a 0x51437c84772136) (w 0x1db4489845f0796 0x1fa42b08fdb0f62 0x24ec107861119de 0x12f4154831d0202))) (q (q (w 0x16142e78b9f0762 0x24e4263893f16b2 0x24c449b87091286 0x46445087011296) (w 0x3052080c70d011a 0x250c43f8e751516 0x1cb418b41459296 0x51c04487df063a)) (q (w 0x2f845ca8ddf192e 0x3aac49d820f0a4e 0x4044a28673028a 0x173c498808d1142) (w 0x131c380894b127e 0x24dc38489431272 0x2d92046c70d0232 0x2e7c080c4bd0b46)))) (q (q (q (w 0x1c24380870d127e 0x5140d98602828b 0xaa434e83530e9a 0x1c045cf83b1097a) (w 0x24fc5ac85850e12 0x300c61841458e1a 0x252400f8ff68323 0x149c0c841938b46)) (q (w 0x64c301893b0452 0x24e42e78145128a 0x1c344a187011296 0x1a7408041458e12) (w 0x24fc5ac8b9f0762 0x34d456186108203 0x254080893b0323 0xce41d8835d106e))) (q (q (w 0x24fc5ac87010b9e 0x1c244a18939098e 0x24dc04681451142 0x20da080c1190e1a) (w 0x40fc04a81470476 0x24ec27e8b950112 0x25140c986030c02 0x2340a288a10202)) (q (w 0x24dc4a18b59098e 0x161408c893f1272 0x1c3438487010b9e 0x406103894e811b) (w 0x55400f88a51e9a 0x230208cc0150022 0x169443081190dca 0x24d43008d1f0b46)))))) (q (q (q (q (q (w 0x4400a8487156a 0x1c34046800b0912 0x2362e787010e12 0x46a08cc74b13d1) (w 0x10847e041458576 0xaec7e041938576 0x25c0e186128367 0x87442041c38a52)) (q (w 0x36720e2ce0110ce 0xca42bf41cb86b2 0x73e1ff8e4910a2 0x8ee2948a7d1589) (w 0x20d219cc4f511d9 0x393a1c8ccfb2126 0x7c52043ab81fe 0x3c4c1ae8b7c8913))) (q (q (w 0xeac1c886eb108e 0x37b2150c1cb0542 0x209a1c8cb491516 0x2f945fb43ab996a) (w 0x36f40a3449d841e 0x956100825489eb 0x26ea27ed0a713a9 0x149c4d543e587ca)) (q (w 0x2b2c4204569931a 0x1b7c789457d847a 0x15fe42383cf20e6 0x2e5a130c26113c9) (w 0x3e344554583898e 0x168c30b45f99342 0x83c5da8bf68bff 0x107c37188948c0f)))) (q (q (q (w 0x107c56d461795aa 0x80445546198306 0x186e63789551112 0x400c80a820f1ff5) (w 0x19e61a783188cb3 0x51a30bc3ff0c2d 0x1dec4aa46cb859a 0x8f479646cd838a)) (q (w 0x1bc653887ec8d9f 0xd5c6ce472d8c22 0x215c768882a8e97 0x386a3afc213042e) (w 0x214c4088b1114be 0x21da3afc1df0ebe 0x37823bbc8550426 0x1d7c0a981f70156))) (q (q (w 0x9543bb475f9a62 0x31a41f14255877a 0x24e44a5887f1142 0xf8e53f8f24877b) (w 0x1d323bbcccb1999 0x16321adc35506b6 0x66c5834779849e 0x1e8629389e48ef7)) (q (w 0x20046ef8457169d 0x149c3fb882914e2 0x142426387a088af 0xf944e047a18a16) (w 0xf8e1f18b4887cb 0x9723e4c19b1971 0x1254300425d8592 0x85c41746018926))))) (q (q (q (q (w 0x83c45c47cd90ee 0x83c44f47eb937e 0x37ac45947f1923e 0x20662638bfc900b) (w 0x207e0f98a6303f1 0x2902410c2a51955 0x194c35148258b46 0x1f367c087cc90bb)) (q (w 0x218e1e48dbd1cd5 0x51a437c4c70ccd 0x22404b888f862e 0x194c1fa8bc0915f) (w 0x423245ec12b04da 0x2b4436248d186ee 0x2234213894091db 0x250c7b2887e9223))) (q (q (w 0x3962499c939126e 0xbc14849738b1e 0xfd41f88d8293b3 0xc4c7b3831687eb) (w 0x78c5038f0893f7 0x297604a81e69463 0x26b252fc09303cd 0x27d2531c9470e26)) (q (w 0x2a5e4d68a8b8e0a 0x2c5a54dc5d70bce 0x29721d9c3b70766 0x1c1c4fa43b78eda) (w 0x28f45008c82954b 0x251c56b8f829573 0x24ac3828707135a 0x168c06c4abb9dee)))) (q (q (q (w 0x2b4639f87ec9597 0x2b5a586c0a90a35 0x224c22d8b91154a 0x260c4e88c7a961f) (w 0xabc52c8ec49623 0x3ac6ba83e10b56 0x24ac58884ff0d0e 0x194c32886a91dee)) (q (w 0x76c1264b118d56 0x9a4639839d00c6 0x3a0c7c483c102aa 0x3b22126ce5d078e) (w 0x29c12d8b1f86ea 0x39746ba824d0f7e 0x16ac1d886fd18ca 0x3bdc49589830b3a))) (q (q (w 0x35435586531596 0xcac4b040d59622 0x26f477b892b009e 0x53c5d0424d9596) (w 0x20403b8d750fba 0xa3452c865701d6 0x279a594cfbd0632 0xc3c26386710cde)) (q (w 0xf244d68bff177e 0x1bb408b85750c72 0x4cc24c87370b32 0x7940f3850900b2) (w 0x1f8c3b68ac115ee 0x185426187e90fbe 0x149c6b180f3029e 0x2b445b899b0fba))))))) (q (q (q (q (q (q (w 0x22405880b5014e 0x31ec2d388711652 0x27b412681470b56 0x26044c189d101aa) (w 0x26f477b892b11d6 0x35637781fb1596 0x3e6208bcc2d1359 0xf1c63b831107d6)) (q (w 0x1c0ab828d1b7a 0x1d46a280ea8ddb 0x1bb41f083ed1aea 0x1bb64e88ef71256) (w 0x3032284c0a10a11 0x38346ba4b2987aa 0xf0c682839f165b 0x26f40278147078e))) (q (q (w 0x3bdc49583e71596 0x266c1db87e8967f 0x35cc1868af51476 0xe7c6398df90696) (w 0x258402781470752 0x8243498ef71256 0x16ac4388acb137a 0xedc5968b76876f)) (q (w 0x4bc0aa8595116e 0x169c32b86ff167e 0x2b2c4de804f028e 0x24ac4b083e70d26) (w 0x3c0412543b79dee 0x5540ab8d170816 0xf1c1e08165086a 0xd146ce830b1d72)))) (q (q (q (w 0x260c1f383b70512 0x24ac4b0804f028e 0xede56589bd1dee 0x3bdc495801f12c1) (w 0x2c421dbc3b70817 0x31ec0aa824b0aa2 0x10fc1cc83c31d52 0x274418782e91aea)) (q (w 0x3a3483f898308da 0x27b41a68c73117a 0x26f40278147076e 0x258420583e71596) (w 0x96a32bcef71256 0x3b240aa824b1b46 0x10fc1cc83c31d52 0x2cb6146834d08da))) (q (q (w 0x216412581ed1c05 0x1aa406d859d0b56 0x2cb46ba833305ee 0x3a3483f8657062e) (w 0xf9c45e8c7308da 0xedc4f6834d0816 0x27444b0804f028e 0x26f477b892b1306)) (q (w 0x55470143b79596 0x132a205c0c315e2 0x426c2cc859d0a22 0x1c4c6d6451197d6) (w 0x96c1c28adf0caf 0x35d414683c30a22 0x3bdc49583170512 0x94c30a45119306))))) (q (q (q (q (w 0x368c05d87df12c3 0x53c0f3825b0ec6 0x22dc1078511025e 0xedc56589bd0816) (w 0xc5c044828d1306 0x13aa205cef71256 0x22dc56589bd025e 0x5f40e9889289d7)) (q (w 0x251c2d58831049e 0xf0c1cd862f073a 0x2914129899b09d6 0x2ec02d88b7109a) (w 0x96c61e8d8d1b46 0x115456589bd13a2 0xa341448983076e 0x3bdc49583170112))) (q (q (w 0x102c58f840b04e2 0x1cb2205cef71256 0x224c56b8a9b02fa 0xe7463d833903b6) (w 0x260c4e883bf0736 0x83c4a38ef71256 0x144656589bd076e 0x1c540c686831929)) (q (w 0x164c19c85cd135a 0x251c4c189d118f6 0x2b2c4de83b7041e 0x22dc28883c3025e) (w 0x17c034806d1496 0x2c7c12d82c9059a 0x3bdc495828d1306 0x27d2288c40b061e)))) (q (q (q (w 0x76c39488931896 0x292c45b8b590df2 0x3b24089810906ce 0x1aa4352894704b6) (w 0xb0417582e90586 0xc3c2888d751b8a 0x2744144828d0816 0x3bdc4958acb137a)) (q (w 0x53c3ee440b9306 0x383c1e38e5d0a23 0x3bdc495840b0632 0x79c1298ba28817) (w 0x26f404480a70176 0x165428e472d9596 0x1cb418b806d1063 0x1bdc0ab814f0fba))) (q (q (w 0x2b2c4de83b708aa 0x4bc0aa88b70292 0x2a2a578cef71256 0x1e441b884030842) (w 0x26b40f3809f0006 0x6340c2876d0e82 0x149c50d8bbd0fd2 0x35d41c48af11336)) (q (w 0xac416482c3128e 0x26047078289062e 0x1f74396804b11d6 0x115437b8157029e) (w 0x52456589bd076e 0x3bdc4958155116e 0x1cb620589ed025e 0xe14545c39f1bad)))))) (q (q (q (q (q (w 0x1cb41e183c70816 0x2bc60068ef71256 0x2bc459fc7071a09 0x1cb41e383c30816) (w 0x40ba578cef71256 0x96c1ba8ecf0816 0x260c1e1828d15e2 0x3bdc495872d078e)) (q (w 0xcec3108aba96e7 0x274405a884d18f6 0xedc107840b13da 0x4240898acb137a) (w 0x2bc412d83751aea 0xa244c183c3051a 0x3bdc495872d078e 0xf0c1ba8e0316e6))) (q (q (w 0xa34578825b1d9e 0x3bdc495872d078e 0x380c4954abb9306 0x3a8c4264b739dee) (w 0x26f430a86050a3e 0x371c4d64b819596 0x1024201818d15ae 0x12d45c087e90e82)) (q (w 0x2dcc2cc85ab0b4e 0xc5c51782b105d6 0x4244a38d751576 0x3b3c5f5811306ea) (w 0x27441078af104b6 0x27b41db8acb137a 0xf1c14682890816 0x260c39683c306ce)))) (q (q (q (w 0x2ada205cef71256 0x12d674980c316c2 0x1f746d68c7f1d3d 0x22dc25a8d1d17d6) (w 0x1cb41e3828d0816 0x2e1a205cef71256 0x6645d988930a3e 0x31fc3ee89ad1b5a)) (q (w 0x387c525894718c6 0x26f41e3828d061a 0x3bdc49583b71596 0x3bdc4958155063a) (w 0x135463d44b58816 0x20c4396c98313a2 0x55c28848318176 0x3bdc49588310a23))) (q (q (w 0x3bdc288892a9063 0x2bc607a90769577 0x192413187350e92 0xe4c1ea809f05c6) (w 0x79c52e86990d36 0x1d6457b845d08be 0x1fa43f187b10eda 0x149c1078bbd1436)) (q (w 0xc744758981139e 0x26f41db88b70816 0x21c4025899b1596 0x4bc4188abb0292) (w 0x277c77b892b096a 0x94c04a84ea8d33 0x1a644f6834f109a 0x83c20588311336))))) (q (q (q (q (w 0x26f41db84b5116e 0x17f40ee44eb9596 0x321456b89f500f6 0xedc4c189d108ba) (w 0x1cb428c4699928e 0x1ebc538861504a6 0x16ac63d824f0d32 0xe743ee86510d42)) (q (w 0x18bc58f8ba10736 0x27441a783431aea 0x83c18e84551306 0x26f41db84b5116e) (w 0xa3414483c31596 0x13ac20583c7061a 0xf1a1cecef71256 0x24ac27583c31516))) (q (q (w 0xe1234cc39d1dee 0x1a641e1800d167e 0x24ac275839d078e 0x16ac127472d9dee) (w 0x44c0848ad703a6 0x1174396825b1d9e 0xbc44268539186a 0x1a646ba834105de)) (q (w 0xa24146839d13da 0x83c27583c70786 0x102c18e84b5116e 0x115456589bd1306) (w 0xe7677b892b076e 0x3bdc49585110791 0x12d637e86a48817 0x1ca458785cf18b9)))) (q (q (q (w 0x260c2d386fb1bee 0xfac1f08d750796 0xe741f688710442 0x24ac1db8acb137a) (w 0x1a2463d44eb9dee 0xfac1f08d7509d6 0x260c77b892b073a 0x193c3d744eb93a2)) (q (w 0x2a6c308464f909a 0x35d422588930442 0x1ebc53883eb07c2 0xfb443884190ffa) (w 0xe741e58ef71256 0x13ac1db8acb137a 0x117c32789ec89d7 0xc5c18e83430682))) (q (q (w 0xfac1f08d750796 0xe741f688710442 0x2b2c4de8ef71256 0x33844f6464f876e) (w 0xd0437646998a72 0x26f428f8699109a 0xf846ba82c31596 0x3bdc495839d07d6)) (q (w 0x1bb611086148d33 0x21c41db8acb137a 0x3bdc495839d07da 0xc7418b46998d32) (w 0x1a643f487b108be 0xfb443882210796 0xb0c1db8acb137a 0xe741f583e11aea)))))))) (q (q (q (q (q (w 0x163234ccef71256 0x2e4422d88930832 0x2b2c4de88710442 0x93c1298c35076e) (w 0x2ec031805b016e 0x11540068699014e 0x21c411083e10796 0x3bdc495839d07da)) (q (w 0x27d41db8acb137a 0x2b44b0469989d6 0x2b2c4de82210182 0x1cb63d78a71076e) (w 0x27b41a1859d0995 0x22dc50d86050a3e 0xfac1f08d751306 0xe741f688710442))) (q (q (w 0x2b2c4de8ef71256 0x21343d78a71076e 0x1ff46c889608ffb 0xe741f688710442) (w 0x2b2c4de8ef71256 0x1f743d78a71076e 0x18442ea81169063 0x2b2c4de8221016a)) (q (w 0x1f743d78a71076e 0x21c427589f50e5a 0x3bdc495839d07da 0x2be430941178d32) (w 0x30c0cb81a904a6 0x1f7408b87fd1062 0x8843d78a710e5a 0x24ac1ce83ed10e2)))) (q (q (q (w 0xedc56589bd1dee 0x3b1a08bc69909d6 0xbc189472d86f6 0x1064160872d0fba) (w 0x116c18e8893128e 0x45c22f8b911906 0xfac1f08d750796 0xe741f688710442)) (q (w 0x2b2c4de8ef71256 0x1a6427589f5076e 0x27b4129873c822f 0xc741a1834108be) (w 0xb2c18b8fab13ce 0xf846ba83cb0582 0xfb4438822107d6 0xedc56589bd073a))) (q (q (w 0xa3408b84eb13ea 0x102a165cef71256 0xa341ce83e1070a 0xb2c77b892b0fba) (w 0x193a165c6990fba 0x20244f6440b822e 0x35142ce86fd1702 0x22dc0c689ad185a)) (q (w 0x29c420381771496 0x320c3d387af0f32 0xb0417589470842 0x1c20582b105ce) (w 0x13ac4fa81170596 0xf846ba83cb1306 0xfb4438822107d6 0x26f477b892b073a))))) (q (q (q (q (w 0xc2a08bc3b71596 0x1bdc56c42cb854a 0x4bc0aa8149116e 0x2b2c4de8ef71256) (w 0x362173c3b708aa 0x28dc0f34117822e 0x32b21cec09305d7 0x194c1f586a5166e)) (q (w 0x504438440b84d6 0x24ac1078221116e 0xedc56589bd1dee 0x24ac0aa88b689d7) (w 0x149c5d1464f9dee 0x1cb614b83008d33 0x274429f8c7b01b1 0x2434050899b1306))) (q (q (w 0x3ada29fc64f022e 0x14c16c840102f2 0x11741808b4f0726 0x1ec43c58af708be) (w 0x1fa43f1863b0c96 0x5e630a8bbd1876 0x2743a48af11ee1 0x1ff655289468e7b)) (q (w 0xad433b8f910cc9 0x2242ca851a856b 0x45c48680a11336 0x335a29fc53f0c9e) (w 0x2a5a33bc15d072e 0x1f7c30885d10bbe 0x4bc29f81e70ec6 0x13ac56589bd0c9e)))) (q (w 0x299416c82ea9013 0xf441ea8cd704c6 0xb9c33b845a85d7 0xedc47589cf05d6) (w 0x5244388117121a 0x1d9c3ab8ef71256 0x14fc0f387630f4e 0xb9e32784eb025e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,16644579511),(16,3724379633863270596924870019535604986224394246),(24,109412078534791),(26,109413756493959),(29,71335294263840300300902575),(30,7121280982050149761170),(36,616553988218233288327626342535),(39,106115153797167),(40,20771479611373918284407259527203119136),(41,3367548648892260790728930442054176270729756678),(42,136355750281306),(56,75264524470952838343073969),(66,544755278406032920444406988938),(70,133605495619790),(81,1582191371073917348503010435743750),(98,932352336927637648),(106,616567287250844318682842021937),(108,2031858),(127,1135013221251162159),(128,878307482668359705),(133,954879131560116373),(139,16241778802),(140,16644915306),(141,309517351981630540618521722909),(143,2028404386284037923462673126735878),(146,73751411801025943633633427),(149,139104932995265),(156,716156463526002742),(162,309517351981630540618521763869),(163,1425454),(175,873791246241448070),(184,58035265447549775629222032),(188,692768060786613259783909778117066713849038899790519386118),(192,1121528814205796553),(199,132503030833198),(200,29319845682389374684241934),(201,309517351501898090115840081937),(207,58035339135439730027274273),(216,878304192523108507),(217,264943047090355745753244368913),(218,73450656270311162935525526),(225,29319845682389375690997777),(226,1008889889078911009),(229,1121528811319795872),(230,62871116281940435107168392),(231,41875428490876226608705872226968625199),(240,599225850794533830431698239634),(244,1418650926796947470),(247,5866771764703841624203),(278,87421443252359),(280,123705729687694),(285,29319845682366284873023505),(287,123708816728209),(290,8412728728487013326993),(291,6530656368231211859985),(294,1089933789570146351),(297,8929151952371149709393),(298,864778000343957537),(299,8929093428670369226921),(300,34155991790794801254899726),(301,873790146729820294),(302,7158178969948368552070),(303,873796743799586950),(304,7018308004812538888719964559761467),(305,14905419600110310195234),(306,74960522106096258303393944),(307,873793445264703622),(308,873797843311214726),(315,107214464712872),(317,601697498784172188944473235594),(320,874044004309795995606527475792),(322,10846928735012546469894),(323,10847144912192706764806),(327,7121267470701444841606),(328,100066833784966),(330,828762948696940718),(333,16616688727486171559200521059907477510),(335,1053944579802652841),(336,623997044324302595442837561360),(343,128103306305670),(346,911233280870161108712624087085),(357,8929061901823307538601),(359,1053944579064430763),(360,1053937981860438154),(361,1053944578930204810),(370,9298276025712023183453),(371,1819587300499267698),(383,94902890714776554564698127),(388,6789226075725338370219),(389,8929061902373466005673),(409,869295894897729693),(412,132505983885488),(414,2271877479334687806636249575604240),(429,8892168412026620747834),(432,8855301948225745174700),(433,111225787599529899735777297),(436,8892357587952331268290),(437,720663361889640587),(438,1139547611231748280),(440,11289920813158069854226),(444,9003105606938620502163),(448,1094477526070509718),(449,56826413423925238221193362),(450,1089973376486105234),(451,9187487443545178210448),(454,16644964464),(456,309519165923766794971609792538),(458,940931148534630622182609690656),(460,1085473625216540847),(462,14508844018487257410486289),(469,1715904447336759322),(471,37782879758955350617096239),(472,1085489020191391920),(473,19647258443769185967489047),(474,14508844018487257410519054),(475,16241279040),(476,279806791223248854758038175773),(478,41875103893079899000691297442077204512),(487,1121502422235340957),(497,309519165923766780676683456544),(498,9298240005718076661856),(500,100616656593031),(506,75264044855604722401665196),(509,100617260679225),(517,75264524628581574080069801),(519,851283145722814630),(522,842269348727054478),(539,1139516821147680944),(551,1135012671898730652),(552,9187347846252058771629),(555,7362824205291480153206371719323709),(561,133605360787591),(567,9187523499831867146419),(568,1085495066498629805),(571,1917155),(576,720663361889706126),(577,34458075586179676921987090),(578,1116993323237687393),(580,2031809),(582,1008923428546789520),(590,240188176272882659873069162527),(592,1468216364308684806),(593,235851754471504),(595,4169432588349073522705),(597,113263121064070),(599,1116993321895403617),(600,9150593983438795243670),(601,9298244509316563935374),(602,1121528814205608112),(604,8597124086889448800398),(605,435805674616520401644369838214),(608,932341339932188702),(610,18943669410329915909079727572120764447),(613,75264524556531677361733805),(614,262473514573395310948597170186),(615,12175328519691929477130),(621,1117024661265236065),(622,981897982156300426),(623,579422437386256546727319494803),(624,1053962173263995018),(625,1053962173398212746),(629,133051041333281),(631,1026942225236975816),(634,100617260425262),(638,2031845),(642,12322906976431257542726),(644,12322785372643577421855),(646,864791194214604833),(648,1089971725272170610),(649,66499000698578620929720463),(664,824246153520562329),(669,13960339651),(671,1089954132683276303),(672,932356186829086879),(673,16912449657),(674,8412670175645416308881),(681,1013397337870090382),(682,8412728724089973784721),(685,41875611087040486634792030763651694639),(689,981870484633411611),(692,8855419053355559501905),(700,1089990970819895442),(701,264946977058590268120166260767),(702,20463175181407580334991201212864981043367096090655),(703,9187347830857150545936),(704,9298212957725321977899),(705,109412398870107956041179215),(707,2535581004225145997741678519263246),(709,70730204160229230425260170),(710,465519862336850895076083253388),(711,75264524470951738831388840),(715,16912449651),(726,75264524628598618993475744),(727,7707909931336695836263705259753531),(729,1121521666641985730),(732,1121521665232617625),(735,130872714015405558066536474),(752,123314123386407213708361757),(754,136351656935452),(756,8412728729038447247554),(757,1026944424931451074),(759,8412710713539151020189),(761,9335079445721964413122),(763,125358017364121),(764,5801323809674264364125649811922976),(766,9335079443521531822237),(767,16913277052),(768,1135033015212941530),(769,1135030266232520860),(770,1585329197751205905),(771,29319845736432572427624479),(775,86446239585456102966550542),(779,1116978473857425467),(780,27808651491859996669722653),(781,1008911880251736097),(784,9334975834338937225364),(785,1058460275534569670),(786,16242204871),(788,1085468127255666827),(789,133603012305043),(791,8412557571359201657000),(794,76171514204273408931692712),(803,986376289995858059),(806,11585118260681968443421),(807,133051041333278),(811,8929151976013066027142),(812,1117015865776390177),(814,91277921253052160548397094),(817,7383693401798483610300883088785451),(820,13355924648408021327914),(821,8117553796212875042955),(828,1085463728604979342),(829,13577348635934797013040),(837,1135039063399415980),(838,1080994218401956012),(839,1135037413930541228),(840,1135039063399211180),(842,14508844018487257410519057),(844,1292595221972508704),(851,1031429878388105249),(868,5111783787408652459349597444489384),(869,129204093018158),(870,1008911879848984609),(871,869298093920854161),(872,9335174031211018780839),(877,1117027414004367540),(878,9298262516566905512115),(879,106114483200145),(886,1585320400517603353),(888,874040981626041832441477595162),(890,1058442681200550027),(891,864778000075071521),(908,76171218835662160956563612),(915,8265123242997524987979),(917,14351864145614343323654),(918,11142090152090762821673),(919,14499438098204019736582),(920,864776900026572833),(921,14315123789751604543522),(922,14942159955973048975366),(923,15089733908562725388294),(924,15089887040847405711394),(925,86446239585456102966550550),(926,303082556598505989421780068056383212529744752993763343),(927,3514655),(928,3547451),(929,936862532081139847),(932,3318025),(933,1121502421430042769),(934,837768498281513018),(935,3547409),(939,3449113),(940,3547417),(941,1085487920612253835),(943,557129540864162369318439886881),(944,3547421),(945,3383583),(949,1121530459983323305),(950,3547423),(951,14499591230488700059682),(952,14794739135668052885538),(953,3186983),(954,14647165200672710262850),(955,528181378281776867204016186337521666637856),(956,304924906046598412903152962284270470168716),(957,102815008792729),(959,3350823),(960,19647258394225192691040270),(963,3481903),(965,3547439),(966,932325396946477102),(967,282280554095039643588122443794),(969,70729798237272470224715911),(970,584376614251204040031361687691),(972,3383611),(973,13023883234188380749871),(976,827016490425324027076103684110),(978,80273610948675),(984,3547457),(985,14942313105852063088706),(986,123709823721632),(987,80273610948709),(988,711649014735487006),(989,15052993570294320398402),(991,9187564044322335940742),(993,34156139369251542462447686),(994,16644014200),(995,3481935),(996,842260552029945991),(997,3579028681705249832974),(998,711654512695713825),(999,80273610948710),(1000,8043645193034236928064),(1001,2842945),(1002,27808651527885493341773846),(1004,3514715),(1006,1089951383434608754),(1010,3023201),(1011,563003284097794077),(1013,9150593953745940783137),(1014,1059731987518848873676346228762),(1015,3383655),(1016,8264961087019841667105),(1017,111527207249060129654824974),(1018,2974043),(1022,133049229393978),(1023,1080944184179867760),(1025,1711502556964683836),(1026,8634058098081557733406),(1027,3481963),(1028,1089954132683276373),(1031,1080969473349263407),(1032,702641815480746012),(1033,1116972981198831736),(1034,6752224489640446550161),(1035,1053922586415644778),(1036,32342344757422828875407377),(1037,76473561115164140616687776),(1039,554655172496268449266531500182),(1040,9335174031211018723497),(1042,1843382),(1044,3383659),(1049,6752292045284460093574),(1067,684627416971264024),(1068,8892357580805304344770),(1070,1121528814205796521),(1073,58639654561377445085495434),(1079,13355929156955451023402),(1081,842273747310370950),(1084,76171477306278364961136840),(1085,114363102224523),(1095,96768432914478),(1101,9298240006266692165771),(1102,1932106369059119136),(1111,792726998207307791),(1118,1121529364297031849),(1120,819735405792378934),(1122,837749804301860922),(1124,864771402066083904),(1125,11585118278274758623261),(1126,1418702609883955260),(1127,76171513983568989845381297),(1128,73449032767664997121982584),(1130,981864992377716826),(1132,1008886590141939808),(1133,11678310537),(1134,64080595611984007657504902),(1136,824256598411174023),(1138,1026919683100868776),(1140,11806208973589243494429),(1142,9003105606936875688114),(1144,116010759078035),(1146,1135006073687965820),(1148,132505044336841),(1149,128657491878089),(1150,12483190842),(1151,72845455256518530608226440),(1152,869298093987979421),(1153,133055538421906),(1154,824246703410520199),(1155,7637740263871517638790),(1156,932333094467510411),(1157,15704416362),(1160,837755300987322429),(1177,38884340952089902338576044580126580750),(1209,5050919227133181985891273334440104),(1260,100066833784975),(1276,8264925050529462878257),(1277,1049438780548047018),(1278,1026934526239301767),(1279,113813011112078),(1280,2629919),(1281,824246703410593939),(1282,1292568831210160160),(1283,10551947470165694996502),(1284,1089990970483851399),(1285,1058459725644046478),(1286,932357836364963985),(1287,1589867979603378208),(1288,1292568830941724704),(1289,8264979067335235330075),(1290,1117015867118985368),(1291,3579082717203525926944),(1292,3383599),(1294,981886980193509403),(1295,133055537864839),(1296,56825306493165181198278796),(1297,1080943082252017745),(1298,8855148803293056737310),(1299,2031835),(1300,8965959893570152480902),(1301,68915892971990466314748043),(1302,125358487232654),(1303,103915594293390),(1304,86445058993852977741291542),(1305,11806425149669892284448),(1306,1418702608608264221),(1308,824246703410528401),(1309,1585329197751148561),(1310,10551947470165694996494),(1311,86441775180659589822799886),(1312,2031798),(1313,11142315338119512449038),(1314,1008911880251637793),(1315,1013406134097330321),(1316,14630723674),(1317,100615985512590),(1318,34156139261156903793066016),(1319,101167351988383),(1320,117570471193471488694116358),(1321,788217356233130129),(1322,132506722082992),(1323,8929174493463661822102),(1324,109962371203209),(1325,16644784218),(1326,10551893412126692392977),(1327,10551749296938616537105),(1328,19647258443765338347929626),(1329,133048558108730),(1331,3121505),(1332,87971601793177),(1333,106113543643278),(1334,282280554205729115229634494482),(1335,932341340871843994),(1336,3514721),(1337,2892097),(1338,1445708812874547232),(1339,29319845686888028321480733),(1340,1085473625350676640),(1341,31738103154494604124217358),(1342,1292586425543950368),(1343,3121473),(1344,3383643),(1345,56825306493165181198278795),(1346,2842939),(1347,3416379),(1348,2580767),(1349,9187559513785143550119),(1350,1134987379708313724),(1351,76169447916704787734986908),(1352,19647258394225192422604814),(1353,136353267761230),(1354,614076899472173896322188918918),(1356,3416445),(1358,932333094467485835),(1359,932347937941610635),(1360,932341891634380959),(1361,14315123807345938333762),(1362,133053457334386),(1363,720663361889706131),(1364,842261101920067731),(1365,1589797059895279630),(1366,7084265876919165763648),(1367,824241204979908742),(1368,788217356300238987),(1369,842269348257251467),(1370,1597590),(1371,932341340804694166),(1372,309512515282083774287235506190),(1374,1085473625686343855),(1375,120407261962387),(1376,3383631),(1377,2892111),(1378,10551893412126692425745),(1379,3416411),(1380,2744607),(1381,1982689),(1382,824246703410618513),(1383,9187568552321285021865),(1384,710632896440371636154793197594),(1385,1134992872366907451),(1386,837755299443515453),(1387,8929061886975671803965),(1389,27808651491857247890653210),(1390,842269899086766219),(1391,932347939015483531),(1392,14508844000472858901004302),(1393,1562766664964194318),(1394,95668787273862),(1395,76171477306278362813399208),(1396,134702658117778),(1397,869295345141883022),(1398,837756402579324955),(1399,16711983288),(1401,16174882992),(1402,8855446075509857976462),(1403,3481969),(1404,1135030266030686301),(1405,1080987070167130256),(1406,58035339139943329654644769),(1407,11806208971939372072977),(1408,34156139382775536758947882),(1409,76171219020309195453202601),(1410,716158662750707862),(1411,87421711761561),(1412,2974017),(1413,1116998273120780461),(1414,936862535235281035),(1416,616567288468473550982085722226),(1417,1072111691360620170398830813226),(1418,1135037413930401964),(1419,19647258443769736931311642),(1420,13577312604388663763017),(1421,2089335797133173826439968242941962),(1422,2170465435547780508135207559380998),(1423,101167352160403),(1424,11142315338119445266446),(1425,455615435328185125307208048783),(1426,8265127720761850642528),(1427,8633913992245169733770),(1428,1012672734756945604285812719641),(1429,14020088509750865256508),(1430,328069424030932021515256850062393193349287),(1431,8929151952371149299727),(1432,87421308977176),(1433,76171218835662161023672476),(1434,9150422825756194070571),(1435,9335174030111306186946),(1436,41875550224940676663520618621694238746),(1437,932333094467453063),(1438,96218677321870),(1440,3416427),(1441,16175112400),(1442,1080959577744744497),(1443,100063209406518),(1444,14020088508102268911676),(1445,1026944423991804054),(1446,101167351906343),(1447,13577366650333239574576),(1448,1085491219147604166),(1449,7084252354570109820987),(1450,14094229639),(1451,1026942224767189186),(1452,125359158337730),(1453,936862535503962271),(1454,579421832517504857890245132423),(1455,1139536065151606978),(1457,8855301946026721869968),(1458,9150670557827808493768),(1459,1103507266723184834),(1460,125359426732226),(1461,115462613680263),(1462,1013430876397363357),(1463,100615380688935),(1464,1116998273120706712),(1466,7084387452663326171179),(1467,138554908754100),(1468,8265069192107898028065),(1469,824256600021844102),(1470,106115020226720),(1471,14094508182),(1473,157786428899360),(1474,5801308950768048777592174132060182),(1476,27808651491856696322809878),(1477,18136064199188913963876366),(1478,309504657042854804172140847118),(1479,1013430876196315281),(1481,16242262122),(1484,87421711687819),(1485,1026944423790395545),(1486,32342344752912628957028366),(1488,1121523862846480534),(1490,3579028655864109285390),(1491,626472622171576104164045422786),(1492,10551803340134145040406),(1493,56221802904120042653270131),(1494,981870487519322139),(1495,12765709902292852490266),(1496,16107069552),(1497,114363102093451),(1499,3579082731498653351962),(1501,3579028681705518579744),(1502,3579028655864109285398),(1504,9298280542513306992820),(1505,1121523863249158325),(1506,6752310067928769839134),(1507,97318457368710),(1508,1139516820946149533),(1509,37783396411922195417620512),(1510,932332544376094859),(1511,309517654212968340240143351840),(1514,103916131229846),(1515,113812741693515),(1516,114363102478471),(1517,24181431311140196295327758),(1518,8892393620597372199057),(1519,8892357580805304238225),(1521,828762948696916136),(1522,1562802403186180128),(1523,824256049930616982),(1524,16242311280),(1525,116010826260627),(1526,936862535235461255),(1527,55616380669045303061651592),(1528,94904624852840169098043423),(1529,136901479940249),(1530,131957033336999),(1531,12765561280205473407007),(1533,264948488252807814148411097105),(1535,1982691),(1536,23879015370781403396653070),(1539,74962293200712710368125126),(1540,16644522042),(1541,1292583126337929242),(1542,123617277192009961460531234),(1543,4612172457219889520669),(1544,8117288055794293702795),(1545,2398346971400487747601),(1547,1292595222710714416),(1548,544757696257681158551681302668),(1549,8117414157133615824923),(1550,2312442300053332916468614301057042),(1551,1085495067303846033),(1552,24181431311140196295327761),(1553,981886983818403975),(1555,1094475876803010707),(1557,2398328957001978265617),(1558,986401580373926022),(1562,176478126473248),(1563,864774697848676383),(1564,19647258430245742634549270),(1565,4169432588351288246304),(1567,87971601719431),(1568,72542670448848202592682128),(1569,1085473625619144864),(1570,111225787599529900205940815),(1571,14020088509201847386163),(1572,711652310518341665),(1575,544757697290793403921059741836),(1576,14094033031),(1577,1558361475721682970),(1578,1085473625686147217),(1579,1801502528748806162),(1580,132506990485680),(1581,1085473625417687185),(1583,986402681496125579),(1584,29319845686869884500394006),(1585,828762947421692051),(1586,9187564032778806075537),(1587,8892357587952868016288),(1589,76171514204247570341306537),(1592,264946977058585753522872246294),(1593,1121502422705299632),(1594,37782916796570231252451357),(1595,8929061901822569136274),(1596,76171514204269011489185972),(1597,136904500150466),(1598,1121502421899804825),(1599,986388934379659398),(1600,1121502422705111193),(1601,11806479192865622130720),(1602,11806479192865622065184),(1603,9335174029557926109352),(1604,842273746773524627),(1605,7084346957107501006992),(1606,824246703410585742),(1607,37782510941170765541015584),(1609,15975290227836303171606),(1613,932333094467453073),(1614,2974049),(1615,76171514204273408931692711),(1616,869297544769167533),(1617,8965959894120512495790),(1618,9298140900131283918875),(1619,932347937874485393),(1620,37783101309056312685330464),(1621,9335174031211018780849),(1622,623997044324478254521815269548),(1623,113808983597131),(1624,911199133549191299056666550380),(1625,1121502422705299616),(1627,1121502422705086617),(1629,6715331001493094449206),(1630,563003284097728541),(1631,309514329630138468605683433504),(1632,14020088505352482938909),(1633,1026934524561440903),(1634,470970237928200221631537325737655631298570),(1635,123615100291544634567647238),(1636,11806479192865420779552),(1637,114859759342597481028821024),(1638,117269494144196338226946082),(1639,37781330205425513064038426),(1640,122407096840658888262115334),(1641,8412728729037172129949),(1642,11806208973589042167833),(1643,122105197422654854925770786),(1644,819754099772031030),(1645,3579078222949680152605),(1646,1085463728873414798),(1647,309514329630138468605683425297),(1648,1085463729074946190),(1649,932356186829086859),(1650,819751350858530950),(1651,282280555164973319511150526504),(1652,1085496716772638891),(1653,936862535235526815),(1654,70730204160228680669446282),(1655,3579082731498653696032),(1656,6899902026121131114550),(1657,3579028681705518268430),(1658,869291496448450713),(1659,68915524037108442636550294),(1661,7121294492848293650486),(1662,128105319817350),(1663,869295894964723857),(1664,1085497266528559277),(1665,226505905635360),(1666,76171514204273408931684519),(1667,94905289007702009469853725),(1668,869296444452053046),(1669,777488611213829415970521333810),(1670,3579078221848289452046),(1671,936862535503716487),(1672,114363102011527),(1673,58034269170230913495998497),(1674,8265082710607321956496),(1675,873796744135131270),(1676,8633913992245169840270),(1677,115462546571407),(1678,115462546571398),(1679,123709286875256),(1680,16616688737389691836617105506075492358),(1681,309519165923712737481087778833),(1682,7158124910807975280774),(1683,113812541137055),(1684,47153494035810483368894497),(1685,66497856833787026402869393),(1686,133605696028768),(1687,117111881121927),(1688,102815075917971),(1689,5866749245605387747352),(1690,12322861933837510909966),(1691,73146875099734884410867846),(1692,108864201736338),(1693,309519165923789295375412863002),(1694,15369437304),(1695,72543814313632103021019278),(1696,936862535705018507),(1697,1085473625619234989),(1698,92369178402950),(1699,73146875099734884410867855),(1700,32340979549720044529565710),(1701,309519165923708233881460408337),(1702,96718677547955175890878481),(1703,7158165463547197513866),(1704,711652310853885985),(1705,1982585),(1706,927828394320977935),(1707,105565330923584),(1709,13825917006),(1710,15033876576),(1711,824254399387844659),(1712,16107618416),(1714,932325396946477086),(1715,842261101920100502),(1716,264943046905883796468719206431),(1717,1585335794820972573),(1718,8043645186437167136801),(1719,16912924796),(1720,12322934001327489499150),(1722,1089970077414260850),(1723,8412584591307564245127),(1724,564559297937638673671957897362),(1725,579413066993516285054074077322),(1726,136355750314104),(1727,788217906391597191),(1728,986376289995923603),(1729,8412526042313250930856),(1730,9187347845151808798750),(1731,864790096045736000),(1732,7084337941660231131200),(1733,9298244509318241452204),(1735,833266547049046158),(1737,9150679559528296947890),(1738,6752256015937081335950),(1739,6862977020473640075402),(1740,1139547061341249709),(1741,1080977169931051089),(1743,8264857502583775559738),(1744,1080994218401956011),(1745,1085463728873414795),(1746,623994928445985477490598428826),(1747,8265123232005697019962),(1748,1026919682631073959),(1749,6826115059173484216479),(1750,8929206029653954936966),(1751,87971601817747),(1752,8301958174457740894356),(1753,1094487969216225414),(1754,12765561280206010277919),(1755,599219503048451557601918017682),(1756,96217939001479),(1757,824246152782233734),(1758,100617260753031),(1760,824246152782291087),(1761,1085468127255675049),(1762,1067478468093370536),(1764,510083890325488161882828259462),(1765,136354475909272),(1766,869297544769216672),(1767,7195099482442733838508),(1768,73147797450454318183530630),(1769,8892141388779454971934),(1770,129758144315562),(1771,1121530463741477031),(1772,67705712670180088998838368),(1773,6899906537966760255622),(1774,1085496714558021774),(1775,12987016787981905813536),(1776,702645114417717281),(1777,10604142622),(1778,9335151509363249029277),(1779,96217938993297),(1780,16241639454),(1782,12765628834750780792858),(1783,74962366951655808462897299),(1784,9298140884736309698590),(1785,8043694749126906568850),(1786,1013423729169260689),(1787,76473561164692741804105885),(1788,1121502422369714342),(1789,8043721780623295242378),(1790,869295344739156113),(1791,2072824),(1794,134704335896755),(1795,9298212923638247186507),(1796,932345738918355079),(1797,8302021236950171861131),(1798,1139516820946280621),(1799,96768768655499),(1800,8929061902373466046630),(1801,16644177936),(1802,869297544030838929),(1803,136350045986846),(1806,8929075413172348158118),(1807,842273746303697030),(1809,309514329630138468605683433501),(1810,9298280541963685331113),(1811,1085463728873529489),(1812,80273610948663),(1813,8855364996965891448886),(1814,7121262966551994310710),(1815,123707272380440),(1816,7600878300365559554063),(1817,1585329197751590944),(1818,125358017028231),(1819,115462546514055),(1820,73146875099735434166681735),(1821,752189109372567687),(1822,128106460790951),(1823,58337386136415646721384502),(1824,235851754471456),(1826,1139516820879220912),(1827,626466575771387920914379538600),(1828,9298086833846011830353),(1829,8744810635517526139046),(1830,869298094457921712),(1832,932333094467477639),(1833,606663766124940578133015445646),(1834,113259765088339),(1835,73146875104243433854058664),(1837,16175112368),(1838,101167351849095),(1839,11843372707404541820988),(1840,16980517057),(1841,824246703410618515),(1842,9187577558970179969174),(1843,7084252339176946802713),(1844,7158129430351393734795),(1846,7121168378859754864656),(1847,828762947488833683),(1849,788217906391654539),(1852,44131105699797613446176793),(1853,58639691477383589835980938),(1854,58639654547857848767987850),(1855,8265069165717538734161),(1857,828762948898177171),(1859,58337459954917691727519774),(1860,4624869764775942602002249773301894),(1861,8412584591307564245134),(1865,7637780809464249835658),(1866,37783101309056309732311057),(1867,13087727775),(1868,12765628834200420999194),(1869,15704965226),(1870,9298023757610624966720),(1871,824254949747802251),(1872,72845492303137862524829848),(1873,62871780364736984255660168),(1874,68915893012529460567990440),(1875,9187564022332975931565),(1876,101167352135833),(1877,1026944424931246237),(1878,702630268192399451),(1880,8412526040113757872262),(1881,9150566931049000927325),(1882,564558995558641344821335548071),(1883,2515266397298923014271456770277404),(1884,1121502422705234089),(1885,7121289990349184712878),(1886,309519165923789313519502458912),(1887,1012654900665982928595003260938),(1888,6899906541816393212043),(1889,68915893003520062491336849),(1892,101167352135827),(1893,68915671629080378624761991),(1894,13023964328121953026096),(1895,102816686727315),(1897,932332544376094855),(1898,76171514204273958687506601),(1899,842273747646005278),(1900,7158178974346951868550),(1901,309512818472836928721450778650),(1902,810742502202212376),(1904,1026919682631098536),(1905,927840490828922958),(1906,1876023),(1907,80273610948723),(1908,133050705985670),(1909,14630674522),(1910,12214755382),(1911,1982646),(1912,2031803),(1913,6715407572583236853894),(1915,1982519),(1916,1491059),(1917,8633913996085943459883),(1918,1116972981198831731),(1919,1008905284121591904),(1921,16644980918),(1922,136354475171936),(1923,711654509138894875),(1925,1008893188151312417),(1926,225322920576877649162462814222),(1927,8043618171433854951451),(1928,100616052662414),(1929,98967590600806),(1931,225322920576877649162462814225),(1932,101167352135839),(1933,101167351980083),(1934,1085495067438088337),(1936,869298093987979409),(1938,11806425149670160719904),(1939,1008889338719428704),(1940,23878056036510077672480790),(1943,86441553675605619815735313),(1944,264946673646399610962649014289),(1945,122408351372412926619615298),(1946,123315045737123898500644930),(1947,6863017558368784269427),(1949,12483739706),(1950,8855301943827094438029),(1951,720663362091032723),(1952,411078048925814595148352666896638757109794),(1954,264946674421302480245042307086),(1955,106390084321065885076029457),(1956,932341891634380939),(1957,932345739992227975),(1959,72846414644858892733243558),(1960,75264044999732556069077149),(1962,8412728714190879137937),(1963,87421241901083),(1964,7708172341677700124820318760296474),(1965,106115020071065),(1966,1441249191900184608),(1968,309514329630138465305336471574),(1972,12765583798204147130397),(1973,86742825904327642453377050),(1976,122406174417886809864421391),(1977,1085495068646301872),(1979,11585037196439035723823),(1981,52174511276858908223245567086349860904),(1982,72845455256526777952116878),(1985,3732416480631746550397719739105311),(1986,8633913992795529773222),(1987,16108036264),(1988,103916131229862),(1989,13577348638134156230704),(1990,86441553765684210439553055),(1991,136355146809450),(1994,11142306355109513519118),(1995,37782510941167466200686609),(1997,1825580289944514897476308764278790),(1998,14508844000472858901004305),(1999,96768164479022),(2000,19647258389718843613388814),(2001,2535541388330057441329611268161553),(2002,932341341543014539),(2003,66497856824778177679360139),(2004,14631223386),(2006,648574427944591439),(2007,616568195125877223662843969680),(2008,1002758937318736161087940681743),(2010,1121528812259319953),(2011,788225053955334286),(2012,842269349196734606),(2013,10551893420373096783894),(2014,824254950418817166),(2015,8892357563211104788625),(2016,23878683284360327426474001),(2017,235851754373152),(2018,7158165463545855164550),(2019,264946674384368444856428871694),(2020,9298140877039728304144),(2021,12214992912),(2022,136354073067610),(2023,138555109589116),(2025,309514329630133965006056054801),(2026,41874373622328765723465496250787741743),(2027,8043708243427744768027),(2028,6491118844266153468700924303376398),(2030,1059696320886729280101571313679),(2032,166582521921568),(2033,981886983952621703),(2034,6863008500583537827867),(2035,55617266144289887205113992),(2036,264946673867810079443064709137),(2037,282280554095039643588122443799),(2039,14462490561363849658374),(2040,37783396411922195417628704),(2041,166029410197518),(2042,133602945179801),(2044,15033376864),(2045,16644833376),(2046,13087326310),(2047,8855491110951476633678),(2048,54408008319310178454085665),(2049,16644292638),(2051,9298244509318241558704),(2052,9298212975316300472413),(2053,41875144472763757057525538908229812372),(2055,1121529913448792245),(2056,16241918016),(2057,859185701154617269142688104474),(2058,16644571200),(2059,859185698018648258062359674903),(2063,1026919682966642856),(2064,10551803340134145040398),(2065,1117025214376837288),(2066,5111783772597318875670584388583580),(2071,623997044361407767068206882996),(2073,6973698022811108753576),(2074,16644243480),(2075,2031851),(2076,8855491099955487432747),(2077,109413085282471),(2078,1080963428250927248),(2079,7600896314764337471503),(2082,7342632904284829974678),(2083,136351925583930),(2086,12215058456),(2087,981883686357368922),(2090,711654513232846881),(2092,16242032718),(2094,12885844032),(2095,869298093786652817),(2096,810742502202146832),(2097,1139516820207952017),(2103,596758433196655324194147631256),(2105,1121502421430018193),(2108,711652310518079505),(2111,8929075414271926919334),(2112,16644685902),(2114,264946977058585738679398121486),(2118,6789212565475876470904),(2124,8965959893569615552647),(2129,1121530463741477032),(2134,1085481873164558512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148c4cd85951619 0x13a440482e70f66 0x273c30a86110a3e 0x144456589bd1302) (w 0x1d8c3ef8ef71256 0x13ac097853f03ce 0x1c144d642e78c9e 0x1eec4fa82eb8ba2)) (q (w 0x185430885351e66 0x1ce456589bd1302 0x2b8414b839304c6 0xe7416c88eb1856) (w 0x273c1db8c130652 0x24c0f387630fbe 0x45c48682e7109a 0x144632784eb025e))) (q (q (w 0x1f7c288852f0c29 0x213404981e70ec6 0x4bc275864f05ce 0x45c4868acb137a) (w 0xb8400d829a85cf 0x3440f280f9009a 0xe4c04981e7019e 0x8c14b8d208037)) (q (w 0xc1418180f900ae 0x1db43c581e703ca 0x354c1ed404d8726 0x1dbc39587970262) (w 0x23ac4c089cf0e66 0x2d3418040cf9dee 0x243477b892b05b2 0x279a068c2e7022e)))) (q (q (q (w 0x411428d42978e06 0x45c77b892b0526 0x1ec422f83cb05ce 0x3344531429b876e) (w 0x98c5de82d994a2 0x34414d80cf0e66 0x28404c899b0a96 0x21340268089013a)) (q (w 0x11741e583930036 0x23ac4c089cf08be 0x1ec408b890d076e 0x1fa43a7876d0f16) (w 0x6e56589bd0c2a 0x21cc3ee80a91621 0x152c18e80d91a22 0x45c4868329109a))) (q (q (w 0xb8677b892b076e 0x3bc27885b9055d 0x146406a8f1d0d52 0x260c4e880d91a22) (w 0xca4426854b063a 0x3be1db8117121a 0x26b42ba83b10a25 0x79451f87dd02ee)) (q (w 0x3bc04480af0152 0x260c2a582e1128e 0xc741738acb137a 0x45c4868329109a) (w 0x12b401f42af876e 0xf4422d839702c2 0x1d146668753026e 0x9402c872b0006))))) (q (q (q (q (w 0x142428381e501f2 0xabc4cd80a11f76 0x2b0400d83290646 0x1f7c3d8876d0eb2) (w 0x26044e786150fd2 0x2b2c4de8ef711d6 0x6e08b890d076e 0xedc20d84290ff9)) (q (w 0x1844561850a804b 0x3adc1438f350c82 0x15c0bd8059060e 0x1e2c0508a510e6a) (w 0x1ce43b68fbb01f2 0xdec32b40598ee6 0xac42008947082e 0x16400c8023060e))) (q (q (w 0x10640128cd7199a 0x23ac4c089cf08b6 0x2841738ef71256 0x2b2c4de801b0a46) (w 0x5dc1db831f0646 0x24343b68fbb0f16 0xc1a012c99b022e 0x4cc39a8057169a)) (q (w 0x1dbc3cb8d5307b6 0x23ac4c089cf19ae 0xc8c1738ef71256 0x3e408b890d063e) (w 0x21c202cc3b70796 0xf4c1e889f30b56 0x1db47dd802500b2 0x243405083b70f16)))) (q (q (q (w 0x38d2012c99b022e 0xf446ba88710102 0x1661db89d10712 0xb9c77b83c71255) (w 0x224c03e8eca82f7 0x1ce452885e1128e 0xbc0758059199a 0x5ec57280290032)) (q (w 0x26044e789d10796 0x26f477b892b11d6 0x243418f83231596 0x194c18e83b7022e) (w 0x3ac03f8c7a8033 0x27445728029005e 0x5ea014c1171306 0xa601480598dfa))) (q (q (w 0x6422d81bd1126 0x6618e83b70ca6 0x274467b8c1f18f5 0x24ac5d081171306) (w 0x2dda0bdc2e71dee 0xfac37f8c7b0d06 0x643568ba102f6 0x3bdc495898313a2)) (q (w 0x184406c831d05ce 0x94c28f80250fd2 0x26f400d899b0a46 0x194c01440199596) (w 0x762012c31d0d5a 0x35d406a82f905ee 0x5ea014c31d0ca6 0x1b1c01486ff07d6)))))) (q (q (q (q (q (w 0xe2401286710e3e 0x35ac39c8c0d1126 0x23ac4c089cf1e6a 0xc7c1918ef71256) (w 0x173c1db8117121a 0x9656589bd0c22 0x944fa8b370d51 0x1ebc54c8a7101b2)) (q (w 0x27440bb80190f52 0x148c129851f1306 0x2b2c4de801b1336 0x274459b4019863a) (w 0x30341ca40259306 0x944fa8f350e72 0x23ac4c089cf0ce2 0x1aa41db8acb137a))) (q (q (w 0x45c486831f0646 0x2b2c4de8611076e 0x1e9c3ef80d9063a 0x7943b287631532) (w 0x2434050851f0032 0x6c4cd8523022e 0x1eea00ccacb137a 0x2b2c4de873905d6)) (q (w 0xedc22f845d0726 0x964e7898111d6 0xf5c43885b913e5 0xedc4c189d107aa) (w 0x107438389468053 0x117c22e8029004a 0x17440ca4025876e 0x1cdc3ae87bb0bc2)))) (q (q (q (w 0x8c02b80298006 0xc141818a4301f2 0x1d8c50c8fbb03ca 0x1a0c4f380250f4e) (w 0x23ac4c089cf0cfa 0x24340508acb137a 0x15c39b4025822e 0xc1418180f90046)) (q (w 0x1d8c50c8fbb03ca 0x1c4c4a340d58142 0x26b406a87a7190a 0x944fa8f350baa) (w 0xedc4758981139e 0x14842918117121a 0x2b2c4de801b1336 0xbc7be40258032))) (q (q (w 0xf0c11c8ae50c5e 0xa4c1ea8871078e 0x32146068893128e 0x23ac4e789d1197a) (w 0x2b2c4de8ef71256 0xf2c22e82e7022e 0x2ba20bdc3b708be 0x1aa41e18fbf06ea)) (q (w 0x3cd20cac7290e0e 0x10640ca89f502f6 0x274422f845d0796 0x3bdc4958981139e) (w 0xb9c1db8acb137a 0x290c14b417b8b9e 0x15c2e889f51f36 0x178479a80f90046))))) (q (q (q (q (w 0x79418283030f76 0x1d8c50c80d51f76 0x273c012817b0f4e 0x94c28f88eb1302) (w 0x148c08b890d0142 0x26f400d899b0a42 0x117a011c0191596 0x285c3f487b1009a)) (q (w 0x28400c80230c22 0x23ac4c089cf1336 0x24341db8acb137a 0xb640f14019822e) (w 0xa6c067873304c6 0x344044809d0132 0x117c1e58393009a 0x1e2c3b682af142e))) (q (q (w 0x273c30887e90f62 0x2b2c4de88eb1302 0x147c08b890d076e 0x1ca2011c0190036) (w 0x274459b86a30df2 0x298a012c0d91306 0x944fa85d5190a 0x2b2c4de845d0832)) (q (w 0x173c00d851f076e 0x3dda02bc8b70046 0x7844f380071abe 0x1c4c4a384210e1e) (w 0x3bdc49585d5135a 0x24341db8acb137a 0x5ee3cc82e7022e 0x35d20cac6851a01)))) (q (q (q (w 0x24ac351865317aa 0x2cdc0ca82e71dee 0x3640bd89f5004a 0x962e7898313a2) (w 0x6c28f80570f4e 0x8e45b80230032 0x102c3558ae500b1 0x3bc42680af01b2)) (q (w 0x64011831d0652 0x260c4e8801b0a3e 0x24341db8ef71256 0x78200cc8b7022e) (w 0x6e2c888f11a72 0x1ebc53880250c21 0x21644a38c830f4e 0x274406c859d1306))) (q (q (w 0x8e56589bd076e 0x376c70f80b90fb9 0xb9c08b8ef71256 0x353c3df86fe804b) (w 0x341ba83cb16ee 0x2dec01281e10046 0x274442c801b16d6 0x24ac17381171306)) (q (w 0x3642ce80191dee 0x23c468e401b8e2e 0x35ac4494023800e 0x15e43f6819d14e2) (w 0x31dc0fc8b5502ee 0x251c2108d371a8e 0x16741db8acb137a 0x6400d802301b2))))))) (q (q (q (q (q (q (w 0x3bdc495811705ce 0xf2c61a8afe804b 0x370472e884d04a6 0x24341db8acb137a) (w 0x3bdc4958019022e 0xf1c1e587e680af 0x7dc3e48db71126 0x2b2c4de805703f2)) (q (w 0x3bdc49582e7076e 0x12ac69c40198032 0x6c01180250032 0x3bdc49582e7022e) (w 0x34da00cc0d90b4e 0x24ac17381170e0e 0x64552401b9dee 0x2d543828578804b))) (q (q (w 0xb9c00d802518ee 0x3642ce8ef71256 0x395a00dc01913ea 0xdd435186530dfa) (w 0x376c0118b7b10b2 0x27d4341801b000e 0x3642ce8c7b0032 0xb9c08b898313a2)) (q (w 0x7ca00ccef71256 0x2a9200dc19b044e 0x1cb47a040258e36 0x24c31d8aaa80af) (w 0x117202cca3b094e 0x1363d8845f009a 0x1e24528873f03c5 0x10741808733019e)))) (q (q (q (w 0x23ac4c089cf0576 0x644f6824d076e 0x78a077c117121a 0x33c299817b8e7a) (w 0x200415a861504c6 0x2d043ab873f14e2 0x1e0c3c287891432 0x1644758981139e)) (q (w 0x644f6824d13be 0x26404e8acb137a 0xf541e88117121a 0x3cd475b4195876e) (w 0x1fa40f18611037a 0x56c3aa87590ec6 0x14cc3dd803f023a 0x98c067874902f2))) (q (q (w 0x65406880530e72 0xf541e3827901de 0x117c22e83cb07a2 0x24ac4758981139e) (w 0x139417383b71dee 0x282c4f38099013a 0x277c4388059109a 0x243400c89ed049a)) (q (w 0x31ec56589bd022e 0x22406c898313a2 0x98c067817a80a7 0x26044e783d107aa) (w 0x277c02c83b711d6 0x26f400c89ed049a 0x243404c809d1596 0x4840b040d1822e))))) (q (q (q (q (w 0x98c3a387bb007e 0x2747b8872f0e6e 0x3d40f1403f8132 0x1a5a077c13102ba) (w 0x9f425086430cba 0x1cbc01f87bd0c96 0x185429980d101de 0x1d5c57b8a71056a)) (q (w 0x1d8c50c87ef1052 0x1e9c3d587ad0f5e 0x213450589e700a6 0x273c02c809d0132) (w 0x2b2c4de88eb1302 0x243400c89ed049a 0x21c428189df022e 0x260c4e88c7b09ca))) (q (q (w 0x343a01fc08901b2 0x175c4d68c7f09a2 0x147c42682271126 0x24ac30a86110c0a) (w 0x27b456589bd1dee 0x2e841c240538032 0xf0c6318bf51b6e 0x1ec422f83cb078e)) (q (w 0x292c0fb80530fd2 0x24ac044803f116e 0x93417383b71dee 0x45c486801913da) (w 0x260c4e88c7b0b4e 0x1e2c7ec403f81b2 0x14c0fb40598f62 0x274463d80b31496)))) (q (q (q (w 0x181442680d91306 0x93401f80590fd2 0xedc08b890d05ce 0x644f68ef71256) (w 0x1a5a029cacb137a 0xc1422e80250c76 0xaec3c387a7128e 0x7941da87690ec6)) (q (w 0x644f6824d076e 0x964ef8117121a 0x10bc0998189019d 0x9e43d18f3515c2) (w 0x6f41e387710e72 0x11741e583d107aa 0x23ac4c089cf08be 0xad430a853310e2))) (q (q (w 0x279c01289df0ff2 0x260c4e88c7b1416 0x22dc302884d01b2 0x26f43f4861100a6) (w 0x93402c880d1596 0x2434173801913da 0x3bdc49583b7022e 0xaf401440cf807e)) (q (w 0xc0c52181330262 0x1e9c3b18a1903ce 0x282c4f38025019e 0x21c44758981139e) (w 0x260c4e88c7b09ca 0x14cc308880d01b2 0x1fa4302884d0c2a 0xb9c126803f00b2)))))) (q (q (q (q (q (w 0x24ac1db8117121a 0x26f400c89ed1dee 0xa602988b71596 0xae424184cd0b8d) (w 0x63478685d1004a 0x44c2898947135a 0x1f7407988f11bb6 0xa405480af16f6)) (q (w 0x173c4268053116e 0x185430886050a66 0x1643ed87e9101a 0x274463d84e5007e) (w 0x3bdc49589cf1306 0xb9c1db8acb137a 0x243400c89ed049a 0x16ac28180d9022e))) (q (q (w 0x1fa430a402581b2 0x22dc050804d0053 0xedc4758981139e 0x266c293890d049a) (w 0x644f689bd004a 0x2b5a01fcacb022e 0x7dc1e382271b6e 0x22459783cb1496)) (q (w 0x1ec402c845f08ba 0xfc01186150fd2 0x934012899b0a4e 0x3bdc495801913da) (w 0x24341db8acb137a 0x1f7200cc2e7022e 0x7bc2988197045a 0x22dc4388893109a)))) (q (q (q (w 0x83c110821b0446 0x26f41db82e70032 0x6677b892b1596 0x3c2012cb5903a9) (w 0x3840ee403f96b2 0x33e05b8ce080a7 0x752068c00d1cd1 0x47a077c0730332)) (q (w 0x1e1c5f8830704fe 0x1da41908325150e 0x24c7978f310eca 0xf3422d40f38576) (w 0x45e29387ca81eb 0x7ca08ec42d1e49 0x13b46fd411f845e 0x56e1158d668243))) (q (q (w 0x2dea0aec5d50b81 0x33b428e416191c2 0x5ee20a81f882f3 0x18443f18af71889) (w 0x6f637f8645032b 0x3c20f7cc9d0b05 0x3a22117c2ef05ea 0x377411cc00f0012)) (q (w 0x26e479888aa849b 0x5dc2e142539082 0x194c15286aa84ff 0x21ec05d806e852f) (w 0x101a14dc4d91766 0x187a157c2e305ba 0x37b215ac2350aaa 0x1b5c63242d98b9e))))) (q (q (q (q (w 0x28f216ec6851bee 0x101a170c18d1816 0x2e462f42e39512 0x26dc37389bc85cf) (w 0x1cec518893885d7 0xc963808eee8643 0x1efc01b80050b15 0x1c0a88c768727)) (q (w 0xe5e1628fb6872b 0x2bac1448e0f018d 0xed62a586a88763 0x18421c1c4350705) (w 0xe941fc43b78baa 0x369c49943cd8df6 0x25ac1dc881087a7 0x259c4b7897b126a))) (q (q (w 0x2f0a1dcc01512fe 0xfc480743d78742 0xc5c4ec831287f3 0x9142da85f28803) (w 0x10562eb85c48817 0x360a1b1c33b06c5 0x1052217c43b0872 0x2af448a44158306)) (q (w 0x10e665d81f2886b 0x308221dcf59080d 0x27944cc8d9b098e 0x1c345f444a19096) (w 0x12ae1f3801e894f 0x21dc4438bf710fd 0x26ac0c68944895b 0x139661b8954899b)))) (q (q (q (w 0x11b2275c32b0601 0x141e1f38cb3119e 0x7a2288ca890c99 0x12e20f4c64d02fa) (w 0x292c0618bb300d2 0x9b406183e11d26 0x14be25b855e8973 0x3e1a29ac6e70031)) (q (w 0x14fe81786ff04da 0x24c29c8c1703c9 0x162e11587b48aab 0x17860ba84bf16ad) (w 0x14a090c0670241 0x284285405381ca 0x17ce1058a5e8a17 0x2b12121c24301e1))) (q (q (w 0x3f12302c33b140a 0x29c774464d829e 0x51c07f82ea8c9f 0x350c38386c881ff) (w 0xdcc1be88e51942 0x3fa32bc3bb15de 0x3fe1be87070b46 0x3fc1a2840f1d71)) (q (w 0x93a07fc3bf0cae 0x103e01681650c9e 0x2ddc3b583bf1c1d 0x193e1dd837306fa) (w 0x18d61b9837d0c69 0x2bbc47246578776 0x193c32b83130686 0xb241df83bb06e6)))))))) (q (q (q (q (q (q (q (w 0xc4c1a188e48c9f 0x3ff232bc3731b86 0xdec12f837d0a6a 0x163e567858e8cbb) (w 0x22c44db820910d5 0x1ab6761846c8cef 0x219c455820709c9 0x3c2c35684e58dee)) (q (w 0x29fc59546ad83f6 0x311445d46c988ba 0x1b5e45988a7116a 0x197237bc23f0b65) (w 0xb2432b465d82ae 0x211c2168c128caf 0x1c6e4ad89e3111a 0x31ec2488c650a6a))) (q (q (w 0x239476b8011025e 0x163c0a38bc10ca6 0x197457786570e0e 0xdcc1df83bb06fa) (w 0x52463287788e5b 0x1e42d18c7b0922 0x23942098e1d0e5a 0x1c1c5e086530b1e)) (q (w 0x441b9837b06fa 0x19741dd8aef0cae 0x2bd22c7c155077e 0x197232bc51b0c3a) (w 0x16dc12a464f8c9e 0x1cde03d8c7a8e5b 0x440d18cd303b2 0x7ec57786550e5a)))) (q (q (q (w 0xdf43838bc10c6a 0x163c0aa865d06e6 0x19561dd81fb08d2 0x55432a81490d59) (w 0x223232ac3bb15de 0x2e4c4d388b1173a 0x6f44f146ad8a6a 0xbac29a8b9317d2)) (q (w 0x173c36e81bda0b2 0x1c1c2c783bb0caa 0x162409646dd86fa 0xdec0ed81d902d6) (w 0x68c39b816b86e6 0x197436e8aef0022 0x2ddc0de41a38776 0x19540d1871315f2))) (q (q (w 0x1c1c1b983bb0b1e 0x10342d1871106fa 0x6f66f888aa8347 0x1b767dd8ac90a15) (w 0x26ea353c6a71369 0x3b32396cd9b1cfe 0x256c4f186130656 0x14d45c98be9136e)) (q (w 0x195620686548e6f 0x92a283c7070a0d 0x304c423473d82ca 0x106429a895b1162) (w 0x1cda3a2c0a906fa 0x269c4db8a230baa 0x5aa39bc53513c6 0x1cdc38d85a119a6))))) (q (q (q (q (w 0x1d1438985351162 0x4bc031805b0152 0x1954577865d0022 0x55407f81470776) (w 0x193c0d1871106fa 0x269a0b5c58f0e0e 0xac4668806f09b2 0x211c7a0826300e6)) (q (w 0x2234214842b02ee 0x11740f185f3013a 0x1e2c3b6804d023a 0x19cc34b880d0f62) (w 0x25dc46f89c30656 0x2e4c4ad89e31162 0x18d4149853517d2 0x195432e812f075a))) (q (q (w 0xdcc1dd8bc10c8a 0xdf40aa80ff028e 0x1c1c32781a30e22 0x12ea07fc16b0b1e) (w 0x3b5203ac00500ea 0x1ab44db411d87d6 0x68e82c816b8a6a 0xfac08e8d05078d)) (q (w 0x3fc1b9837d11ca 0xdce2638bda823b 0x20621becb1f04d1 0x208470843bb8baa) (w 0x13c17544bb853a 0x3c2c7ce45f38da2 0x19560ef884113f2 0x21044dc80971a91)))) (q (q (q (w 0x514444465d9276 0x26844dc89c1131e 0x259a0a2caf91276 0x8d451c46ad8a76) (w 0x63400081e48e37 0x1cde1a081468003 0x1d161bb86d511d9 0x1be4476474787c2)) (q (w 0x29bc08681f68e93 0x3945d9474f8186 0x165432b475581a2 0x1d5e186834b0caf) (w 0xf0c65082890c5d 0x1afc6824759878e 0xa241cf908d1c1a 0x1bbc1e383c31cca))) (q (q (w 0x229a3aec01f07ce 0xc4404481ed03d2 0x7a60978367077e 0x554385873b114d) (w 0x1b1c38f88270eda 0x3ffc0f48df91bae 0x7ec20c82e90e12 0x119c817899f110a)) (q (w 0xcfc706833308da 0x4bc00f83e704e2 0x14d20f4c9370eba 0x375c4ca8ee30daa) (w 0x7a400f83e70512 0x1d9e1cf90a28e77 0xf9c57783451af2 0x7c6fc810f12ce)))))) (q (q (q (q (q (w 0x3d84385898c8ed7 0x904453898f1b36 0x267c229823d0452 0x41fc38081fb126e) (w 0x1dac23684671f12 0x7c1f381e90e76 0x3e120f4c75d025e 0x92a39dcd830512)) (q (w 0x2d400f81490b46 0xccc1748a2f1542 0x1c2423b87470e76 0xf9c233846d15de) (w 0xea4817476b803e 0x1dac83f8dd70e4a 0x1c9600f83e708ce 0x40bc1d486571965))) (q (q (w 0x7c1f38dd7061a 0xe7c29f46578696 0xf9c32b8df91c22 0x321c7084657803e) (w 0x3a2a3b5c01f07ce 0x1dac6eb830d0db2 0x7c1f38aef0cae 0x1b547454657868a)) (q (w 0x23446fc8dd7061a 0x1c941a2833f0cae 0x2bbc377875d03d2 0x14720f4c01f07ce) (w 0x146a32bc47908f6 0xa52276c51d09da 0xbaa392c01f07ce 0x41cc12484530da2)))) (q (q (q (w 0x22aa3aec46d04d6 0x26ec32a876b82aa 0x1d742d1812f028e 0x2f1c5f1846d02ca) (w 0x7c1f3828f1d76 0xcc13c8147009e 0x2b844554033877e 0x41fa147c9bb13f2)) (q (w 0xd5c1a88cb311a2 0xf9c3778cff0466 0xbbc46846559bf2 0x37f4659846d20fe) (w 0x1d766fc83e70dde 0x106483f8f771a59 0x234417547719276 0x31cc1ab83510f0b))) (q (q (w 0x2ea43b28a870ee2 0x8f4736893b1112 0x19543ae81fb0492 0x13c1f386ef0196) (w 0x7c6fc8367025e 0x209c4018cb086af 0xf942138b13101a 0x22ac11488891382)) (q (w 0x26ec4dc82bb073a 0x13c1f3893b1082 0x1e8e639831d03f6 0x7a288c5111751) (w 0x1c043d187ab8b46 0x31cc81e8e110e12 0xd5c00f812f07ce 0x1daa3d1c1470066))))) (q (q (q (q (w 0x27e44dc82bb073a 0x1eac49d88411376 0x7ec3d1907f0e12 0x7c097804f07ce) (w 0xe760a3803306ae 0x1dc44e083e51199 0x10646fc8367009e 0x7c1f3907f0e12)) (q (w 0x1bfc1b686c70b46 0x11b4620907f0552 0xcc1ab839d1966 0xce0a3801f07ce) (w 0x3102154c2ef2119 0x27021abc46d053a 0x2a1c3688403084e 0xaec18087830a6a))) (q (q (w 0x40ba1cec9b704f2 0xe744dc87030e12 0x8a44448dd7073e 0xd9c1e3835713f2) (w 0x7c1f380330786 0x13c3d589bb1276 0x8cc64d439d828e 0xaa21cec033073a)) (q (w 0x32cc2368dfd0736 0x4232154c3e70dde 0x156a1a8c29d06a2 0x42342228e570e12) (w 0x14d21cdc3c3028e 0xa8c22989b706da 0xd44233839b04d6 0x8f41ce83c70dde)))) (q (q (q (w 0xf9c01983c30552 0x51c02787ab003e 0xcc1e183c71516 0xbaa154c01f07ce) (w 0x1cfc79789a10e16 0x7ec04983050f12 0xaa41ab884113f2 0x24ec4dd839d1156)) (q (w 0xcc1e382790f56 0x51c027801f07ce 0xcc2d1898e8067 0x7c0f48147009e) (w 0x37e425e8bf48067 0x41ba0f4c37707f2 0xaa622182f702aa 0xd461ee8f8908d1))) (q (q (w 0xd4423683532119 0xd4c1548c7286a3 0x5941f386ef211a 0x1eac17542a9803e) (w 0xf1c1a882a906ee 0x13c37783e71bf2 0x782154c033003e 0xdd41bb8ba10d42)) (q (w 0x7861f38295077e 0xf9c0f0903318e5 0x1c2c29e839283c3 0x25cc3548e5d0e12) (w 0x423423882f70f7e 0xf9c3778c7317c6 0xd5c1a98da886af 0x7c0f083e715de))))))) (q (q (q (q (q (q (w 0x78601981470552 0xaa6572903b17d9 0x171425684271361 0x1d945438ac7080a) (w 0x38921abc5630c1e 0xd6400f88bd0e12 0x1a520f0c03303c2 0x4ac00f436d82fa)) (q (w 0x78601981e10727 0x3b8a1c9c3930065 0x32cc236807106a6 0x2f8a038c3e714f2) (w 0x1d945438d0b06ce 0x1c644538d552042 0x9241208237110a 0x7c1f3807103f6))) (q (q (w 0x51c0198393133e 0x263a11bc1e1126e 0x51c0f08237009e 0x36d435b8b2a83c3) (w 0x2b1c54c8405046f 0x28f40c68765150e 0x7b41e142498baa 0x10141588367062e)) (q (w 0x22147eb8a35080e 0x31821c9c1fb0452 0xe6428f83c3025e 0x22418b824d19d2) (w 0xe4c453818d0492 0x1c3c4cd898d0baa 0x263c4b38e5b0e12 0x7ec095899f07ce)))) (q (q (q (w 0x7c639841900e2 0x147c6864071869a 0x28bc44286a90112 0x1d1c6c1833305ee) (w 0x263c72d898d0e2a 0x1c423b8c730256 0xd3400f83e7126e 0x41621c9c03303c2)) (q (w 0x33a1c9c3930e16 0x309c6c18e7b05d2 0xe4c45390590e8e 0x259c72d807108ee) (w 0xd341f38c73126e 0x1c6019801f03c2 0x1c413586531959 0xd3400f83e70256))) (q (q (w 0x1eac4b3803303c2 0xe4e7068e4680e3 0x3a8412580b50a35 0xf0c25c81650b2a) (w 0x2af41cc83d7087e 0x7c1a684ab08da 0x235468688108737 0x25bc0d888a50b9a)) (q (w 0x16e4304847d002a 0x147c29e850f0b62 0x2ec06086a920de 0x28bc17b8aa10112) (w 0xe6c6c1833305d2 0x2af472d8393003e 0x6c61a684ab08da 0x1cec3848acf003d))))) (q (q (q (q (w 0x396c0d8826d04d6 0x19f439d41b1869a 0xd3472d826d0e32 0x19fc2d990228737) (w 0x151c3548f731cb6 0xe742d18ae6873b 0x1aa417b839b0726 0x6c42a382410d5a)) (q (w 0x1c42558abd08da 0xcc0f0834d1cb6 0x18d2038c7070067 0x31cc75d8ca318d6) (w 0xa8c63c41b187ce 0x10342188eff0782 0x1c3400f83e70866 0x6c60a3804f0362))) (q (q (w 0x7860198071003e 0x39340f4875720b1 0xa241468eb10862 0x32843ac811d0782) (w 0xf9c577850703c2 0x1eac0198071003e 0x3fe07f83c680e3 0xca0f0c3e71bf2)) (q (w 0x2af414a42418e1a 0x2b3c75884311c9a 0x3a9c08e8ecb0482 0xf9c577812b03c2) (w 0xce00f80710066 0x125a038c02f2131 0x134428b424195e6 0x3fe07f83c0852b)))) (q (q (q (w 0x37121c9c6530d55 0xcac81c439b8c66 0x228c0ff8838873b 0x347a1cfc7cd1102) (w 0x1c43943d78b36 0x10ce0cb881487bb 0x342222c0071859 0xb0c06740d18022)) (q (w 0x3be11380ee819f 0x46a238c2251e7d 0x9ac03a411b8bba 0x12ae283875c80eb) (w 0x3512256cb4316c9 0x77c5c242ab8556 0x12f600388328973 0x8ea088c11109bd))) (q (q (w 0x7ec3af423b841a 0x8e613b823889bf 0x1d2213bc0110ea9 0x18b4662450f8dfa) (w 0x16c656789728ab7 0x2af22aac32d0aa9 0x16540fb4609965a 0x15240598517046a)) (q (w 0x33840338dd4846b 0x12ba033c2c50d02 0x121c5d344af8dde 0x8e0a780228a93) (w 0xec212cc09704b1 0x4ac1504345868a 0xec61f385b08543 0x24c1948a0503c9)))))) (q (q (q (q (q (w 0x19f60ce8b048b63 0x79a34ac5451a21 0x2b1c16c46a1825e 0x290c28f87830c3e) (w 0xf9c25d42d99e8a 0xf0225dc26d003e 0x1bbc69e908d1b52 0x95a1e0c01f07ce)) (q (w 0xf9c70683c10e02 0x1c0470846ad803e 0x1ade00f81e107ce 0x114463984310781) (w 0x383472b4431803e 0x32ac25d8c870782 0x1ada228c01f07ce 0x39143d581470be6))) (q (q (w 0x10dc356801f07ce 0x114400f83e71c8a 0xefc2cc44378e0e 0x327c5f1903b0d82) (w 0x375c21b827104d6 0x3412228c01f07ce 0xf9c3778be311a2 0x114a25dc437003e)) (q (w 0x1c340fd893b0afa 0x11b446c8c271156 0xa741458c9f18e6 0xcc22884bb04da) (w 0x26dc4dd801f07ce 0x1eac21b8147009e 0x9b43858c9e8517 0x114600f83e7086e)))) (q (q (q (w 0xefc31a8e050b31 0x26842288be32076 0x7c1f38dd70516 0x1eac21b8147009e) (w 0xf1c7938d168517 0xf9c4db828b1bf2 0x51c027896f003e 0x2ba429f428b8f56)) (q (w 0x43c0f084370e12 0x7c1f38df9078e 0x40bc12b876688a3 0x37e4145843707ce) (w 0x31ca12bc01f03c2 0x11446bb84bb9af6 0xf9c3778d3d1cba 0xa2c12b81e903c2))) (q (q (w 0x78425d4451803e 0xcfc6e744bb803e 0x31c11e88108a7f 0x12ec0fd81ed18ea) (w 0x149c339853f08da 0x2a3446287ff102e 0x11443848fc511b2 0xf1c087825703d2)) (q (w 0xcc2818df903c2 0x1eac21b801f07ce 0xee432642578516 0xccc35f870b0786) (w 0xea40fd873b193e 0xc34639846d0862 0x140c21b86ef1a7a 0x375c14682890066))))) (q (q (q (q (w 0xa2c3d583e704ae 0x19cc63a43b9803e 0x31ca25dc52708a3 0x7a41e0833f145e) (w 0xa2c12b8289003e 0x3a5400b41e98772 0x236454687ff102e 0x7ec18e834b1d92)) (q (w 0x34141d48cb308ce 0x375c21b81e9193e 0xa3400f87ab07ce 0x3b220f4c28b04ae) (w 0x7a438484371a0a 0x3ba400f83e704ae 0x95c0f48709051a 0x38146eb41e98516))) (q (q (w 0xf0c1e38d1d04af 0xcc28181550517 0x7a4002801f07ce 0x1c9c0c68c20867f) (w 0x1c2c1dcc5031342 0x22ac29a87091372 0x210449d89b71cfe 0xcc28187ab1376)) (q (w 0x1c2c29a4467867e 0x269c0978f608a7f 0x140c29a8dad13c6 0x3400284370066) (w 0x140c2338d9b03d2 0x1f7c719457d8066 0x18d60198ac10be7 0xf9c01985030515)))) (q (q (q (w 0xa2e0f48005003e 0xa2c097869903cd 0x1936019809508ce 0x26ac26687090941) (w 0xcc23385030afa 0x19344ee853f0c9a 0x15f629f88468943 0x20fc7b0812f0515)) (q (w 0x366c25088510afa 0x10dc23380330a06 0x22cc31c85048517 0x2b0457b87090dae) (w 0x184c3ef87e30a6a 0xcc2818df11152 0x14fc45844a1886e 0xa2c45884a10a0b))) (q (q (w 0x140c2338d9b067e 0x131c49c428b8066 0x1c243858d711286 0x251423385350c6a) (w 0xcc41b80951282 0xa2e19f828b1142 0x327c147812f1451 0x51c7d7804f1aaa)) (q (w 0x10dc3d580330a06 0x375c13c81e9000a 0x7c1f3828b01fe 0xf04760873c851f) (w 0xb243ac8ca10512 0x7a43778d3d051e 0xa2c07f87ab0a0e 0x10c2147c01f07ce))))))))) (q (q (q (q (q (q (q (q (w 0x193c144841708c2 0x3fc21b8ab30592 0x6ac00f850707ce 0x1c3464f446783d2) (w 0x375c14784671f5e 0x7c1f3828b01fe 0x10dc0d8428b886e 0x10c20d8c01f0f56)) (q (w 0x3fc0d882890696 0x6c6145801f07ce 0xa24147c3a91455 0x29c3778d3d1bae) (w 0xf9c1a58c7303d2 0x114a1d4c28b003e 0xea47c483110586 0x29c639846d047a))) (q (q (w 0x10dc00f83e70696 0xc460d8828b03d2 0x8f473685111111 0x12ac32a8367025e) (w 0x7c1f38df9078e 0x40921a5c93b0196 0x2f1c136826b20e6 0x13c4e0834b15ca)) (q (w 0xa2c0d88311028e 0x1421b87ab003e 0xa7414741b183d2 0x34f46eb8bc7061a) (w 0x3c2a145c0050dde 0xa2c255833f0b56 0x7ec2838cb308da 0x1eac00f83e70362)))) (q (q (q (w 0x7ec1a541b183d2 0x78600f81e10956 0x22ac794831d1b15 0xcc17e87bf02aa) (w 0x3fc13c87111d96 0xf0c097850703f6 0x6c40958ea7023a 0x7c1f386ef1a7a)) (q (w 0xd3475a8abc823b 0x3fc0d886ef1a7a 0x4720f4c01f07ce 0x4760f48147009e) (w 0x31cc0d887090761 0x38945f141e9803e 0x7c1f381b10256 0x22ac6b4893a8517))) (q (q (w 0xd9c32e89b90466 0x11b417e80330516 0x7c639841907ce 0x7a408e8279009e) (w 0x3c6c465428b85fa 0x26842fc82291112 0x7ec1f380330e1e 0x7c0d8812b1382)) (q (w 0x1c92147c11d1276 0xbf41f386ef0f0a 0xa2c0d8835306b2 0x2342145c04f003e) (w 0xf9c377835306b2 0x1daa188c1b1003e 0x3ddc3cf873f1f76 0x31cc236841903f6))))) (q (q (q (q (w 0x4bc6fc83670622 0x47449d83e7078e 0xcc027828b003e 0xa3a188c04f05d6) (w 0x22f41a887690f3a 0x13c18889b90e12 0xa2c1f38df90362 0x1daa147c01f0dde)) (q (w 0x2c6c261856705c2 0xac415982b90cde 0xa3c3c383050606 0x26dc5ff869d03f6) (w 0x268437f83510712 0x22f470889bd063a 0x1c240f4870f15d2 0x210404b83111372))) (q (q (w 0x25b44e0893b03c2 0xf1c087804f1366 0xcc17e828b1bf2 0x7c09583e70dde) (w 0x3f12027c11d0362 0x25bc58f8609059a 0x2af4384907f051a 0x51c00f83e70362)) (q (w 0x3452087c11d009e 0x1aa433784dd0aa2 0x194434082c500ce 0xcc2818bc10782) (w 0x2ffc45e870f0256 0x51c0d8834d0e12 0x19e00f83e7009e 0x1d1429a410f821e)))) (q (q (q (w 0xf9c0878477136e 0xdfc6d241e1803e 0xf0c0f4c25b17d6 0x25bc0f680cf03d6) (w 0x345417483131cba 0x36c62c855d0672 0x28bc23682f70d52 0x43c71281e10782)) (q (w 0x7c1f38abd0256 0x51c1a680330a06 0xe1c0d8811d009e 0x28bc17b86a901b6) (w 0x38940f083c10666 0x11b455e812b021e 0x6c40278147069a 0xe1a087c01f07ce))) (q (q (w 0x28bc17b86a901b6 0xd342368abd0666 0x7c1f3804f028e 0x35ac40840db8362) (w 0x1d8c3ef8ec9151a 0x7ec0958bc503ce 0x13c0a3834d08da 0x3974044810f0362)) (q (w 0x7c1f383c3025e 0xf0c0b2824b014e 0x2af409584530732 0x13c0a3834d08da) (w 0x6c400f83e7023a 0xd141e041e181b6 0x39740f08c5b087e 0x51c55e80330a06)))))) (q (q (q (q (q (w 0x7c1f381b1009e 0x154407541e181b6 0x17e008805f18f6 0x1fa43b683211bd1) (w 0x1c243878af90c22 0x3514125805f05a6 0x10fc1e1812f02ca 0x2bac1468ee10732)) (q (w 0x36c0f08319062e 0x2af409586ef1a7a 0x51c1a6846d03f6 0xf9c0d8811d009e) (w 0x3c6202fc10f003e 0xc5c5178ee10732 0x2ccc55e86ef1a7a 0xd34236805f0452))) (q (q (w 0x4ac08e804f028e 0x36e0d8801f07ce 0x1574243833903d1 0xbdc3548c591a2a) (w 0xf1c1cc83c100ce 0x7b40f580b70786 0x8a459980db1cba 0x2af4236805f0466)) (q (w 0x4740278147069a 0x4ac1f380330a06 0x7c2d1801f0362 0xce0318074803f) (w 0x754019827b0371 0x125c2dc855d0b12 0x9cc5ac82f505de 0xbdc17783b50aa2)))) (q (q (q (w 0xcc5278a448067 0xeda019c01f03f6 0x25544ae89310f36 0x2102027c96512a6) (w 0x1e9c30a845d0652 0x17e3cf879914e2 0x21244dc8cdf1351 0x285a033cf7713d6)) (q (w 0x20dc49c83290baa 0x17c033893b1296 0x17c2ce8c6480bf 0x1c243858033009e) (w 0x1aa428f83670832 0x168c22782f705de 0x9c472b814706fe 0x194400f826b17c6))) (q (q (w 0x1754251879e8067 0x1c2c4bd896b1eee 0x262c4b789350cde 0x168c019847f08f6) (w 0x10641388e57028e 0x9ac5f1836705d2 0xbdc17786a90a3e 0xce1358be3081a)) (q (w 0xcc17b82ef0d49 0x10f43808e568067 0xce13582710066 0xba4189828d1a39) (w 0x2ec557404f85de 0xefc1bf86c3009e 0x1a9438484770a1e 0xba46708313051a))))) (q (q (q (q (w 0x13e17782f70066 0xa3402fcec91dd1 0x68a033c58f0626 0x2b7c06787130b46) (w 0xba4670808900ce 0xbbc139826b085e 0x19e02780330e22 0x19e033840d0785)) (q (w 0x31ec2a8853d018d 0xbdc3548ce104e6 0xbbc1748313051a 0xe1400680150066) (w 0x13c03382710786 0x1d455b8d1a80eb 0x2fac01982e919c2 0x19c13883850226))) (q (q (w 0x21203ac04f0786 0x1c3c0904085849e 0x7540b540db9baa 0x12347549059025a) (w 0x34405d8b59081e 0x17c008800d1b46 0xbd41398271003e 0xc4c1df8089051a)) (q (w 0x13c35480db00ea 0xba417b803319c2 0x1d40aa85a305de 0x4142f7808480bf) (w 0x113c00a813b021a 0xed405d87051dd2 0x1aa462c85470a7a 0x164c2e64085803e)))) (q (q (q (w 0x157468a80d10672 0x17bc0884105818e 0x29c2a88ee9002a 0x36c62c8273020a) (w 0xbdc67082ef0d52 0x4463d40db85d2 0x36c2a68559018e 0x1aa41398705089e)) (q (w 0xba417b8ce105de 0xc4c1468273010a 0xbbc027807500ce 0xba417b803319c2) (w 0x1d40aa801f00be 0x13e57185c28067 0x51a02fd00b03ad 0x32fc41f40679f72))) (q (q (w 0x1d641b883910a2 0x228445d8cbf1145 0x63474c40859152 0x183c78781e4818f) (w 0x41614e8be681b7 0x27ac087c4c705c1 0x267c45d89b11296 0x47670389b08223)) (q (w 0x6348408fc70231 0x4ee3f589628243 0x19a20b2c2b1115d 0x1d20b5c7651682) (w 0x1fe20d1c8411b36 0xcec41741b19926 0x21604288a3116a 0x267a09ec13d17dd))))))) (q (q (q (q (q (q (w 0x10b44a541b98baa 0x26320ebcad310fe 0x3a744a941b98372 0x7a6113890483c3) (w 0x12b20f5c421179d 0x6a446441ed8b42 0x85c4204233835a 0x92e398888912aa)) (q (w 0xa2e4af852712a1 0xe4a147c5271289 0x19fc42e429d8692 0x18542918f348567) (w 0x19ec22c42b98c22 0x209c41187b115ee 0xbd61d58722859b 0xbde2fd87b516cd))) (q (q (w 0x1b12181c23f16d1 0xc461bf862b0df6 0x20bc52282bb1f41 0x2242608d65028e) (w 0xc446f743219146 0xc461bf857708ee 0x1e0410e85a510a9 0x20bc15d83290642)) (q (w 0x2242608d65028e 0x228c45081d708aa 0x22cc00f870d0622 0x5e600281788643) (w 0x24e40bf8f0710fd 0x111c13243338ac6 0x82c3024265803e 0x24541058834867f)))) (q (q (q (w 0xd2e7f2891c868b 0x203c425820b0099 0x257c47389cb12fa 0x3dc1c78c1c86a3) (w 0x6fc22d845d05b6 0x3de3b087b10382 0x213a0dfc70b0119 0x36ca16dc9bf0446)) (q (w 0x7c7e54385800e 0xe3e1f88dcc870f 0x84c12585b71055 0x6ec42183ad01ee) (w 0x1ad47098fcb1072 0x1d0440e88cb0e42 0x60c6f687db1502 0x20e421685dd0236))) (q (q (w 0x82c2d840f7870e 0x219c10d885e8727 0x84c444439990a6 0x339401b81788753) (w 0x2db20bcc0c30636 0x2ecc5e643ab99a6 0xf0638690108763 0x2e921f3c6e112c5)) (q (w 0x103e0c682e117ae 0x21f2218c5b50bd1 0x10de00f885b196e 0x7821a2c345113d) (w 0x7c20f0c70b0e02 0x139209fc0ab027e 0x10f600f81fb1c12 0x228c227c1511da5))))) (q (q (q (q (w 0x114e00f8177031a 0x119e19480930099 0x223223fc1af089d 0x119a216c9e3085a) (w 0x211c4bb88df1386 0x24ea250c8b1091b 0x1444f1425384a6 0x25dc4e189b71282)) (q (w 0x320c5008a068947 0x13760038e388957 0xc82283c02d0e85 0xd9c57c83bd06ae) (w 0x3f8c09683c503aa 0x1c0438687470dfa 0x51c48184770d46 0x188c27884f3087a))) (q (q (w 0xbc12784c309a2 0x13bc04480bf0182 0x31ec2d585a70ac2 0x34bc6618d1117b2) (w 0x2d0c0ab84a916d6 0x168c00f800b000e 0x18541e58a0e8643 0x26d45778e5b087a)) (q (w 0x2c63d85ab12b2 0x14f428f85a3003e 0x394c37f43218642 0x2fc0a88d4f0da2) (w 0x123422f88b10796 0x185432287e90f62 0x2d1400580051876 0xc8451189dd05fa)))) (q (q (q (w 0x278c3d88d4c86af 0x250430a83570fd2 0xd5e1908a23108e 0x185423f84a10fd1) (w 0x2dac697870d0af2 0x1c511835702ae 0x18ec61d43578642 0x1fa43c58351060a)) (q (w 0x1b441e343518c2a 0x7c1a8809300ea 0x1c0404240758a6a 0xf0c5fa846e86a3) (w 0x1d41a88d4f077b 0x1fa43d8845f0796 0x7c00580050c2a 0x169c17e8321168a))) (q (q (w 0x1c340ab8b6b0ae6 0x2bd203ac3570a6a 0x12a419085a3017e 0x36c380805e86a3) (w 0x173c15480490112 0x1ebc3b18a710c22 0xfac22f812d0f4e 0x2d1400383cb07c2)) (q (w 0x93c69784a90642 0x3f8c2d1801f0b56 0x55c5b5857306a2 0xef41e340498e1a) (w 0x147c1a88a250092 0x55c5b585a700ea 0xbf419085350e1a 0x151414a404986ae)))))) (q (q (q (q (q (w 0x282429a89c518f6 0x2c0ab84a91a5e 0x3f0a03ac049015e 0x28cc68787af0a3e) (w 0x1424989cd09c2 0x34bc2b987090d2a 0xf2c03a815716d6 0x12602483210016)) (q (w 0x2dac1e382570785 0x34e203ac32102ae 0x1d4003803502ae 0x38c28d40498092) (w 0x55c2548af50072 0x168c060828d0632 0x2c2433340db8642 0xf941e582bb1906))) (q (q (w 0x1c0403a893b1382 0x130c26889030e1a 0x15145058d0f1372 0x2dac1908007015e) (w 0x26d463d81571a5e 0x168c06d81470092 0xd4412940758016 0x1c48189a10e1a)) (q (w 0x168c02489bb0656 0x2dac06d81470642 0x2bd2057c07502ae 0x1d42d184a90642) (w 0xac427b8dd481c7 0x2bc78b862309a6 0x1c342b9893b1342 0x38c05f88ab0a6a)))) (q (q (q (w 0x2dac63d80751082 0x26d400581570952 0x1244dd832b136e 0x36c0a383210b46) (w 0x175438089648093 0x24c44a98453176e 0x255429a870d0ae6 0x158400f895b0b46)) (q (w 0x126024815716d6 0x168c02485ab0879 0x1d61ef8fe68093 0x2be80180931c25) (w 0x20c17d84fb03b1 0x77417c872881b7 0x143c940e38896 0x95e0ab8b6a84a7))) (q (q (w 0xa3416083430625 0xaa62d28254852b 0xbee00f82f98c36 0x1ba100c2011021) (w 0x2ecc26a807710f6 0x80446443138152 0x2ebc01085c08403 0xc861368b628043)) (q (w 0xf6a1a8c6e11129 0x1cd43cb86e10266 0xe2c131876f0f1e 0x335409b435781f6) (w 0x1cac39787330ea2 0xcd448b88bf1242 0x389452043bd865e 0xc5448d8cc30522))))) (q (q (q (q (w 0xd5c5c68089012a 0x1c5c32d82b1057e 0x248421085b1028e 0x4bc48b88bf1246) (w 0xc561978335063a 0x216c19ac5ab1481 0x22c04783bd0262 0x1e6439f87a703ca)) (q (w 0x108418a84070f3e 0x1cbc1ea8fee8117 0x101404780fb06ae 0xadc3b1879903ca) (w 0x117466787a7057e 0x22fc49084210116 0x330c672408b922e 0x246c04482b11246))) (q (q (w 0x1e6456281e5080e 0x16c40a387a70ec6 0x24a2047c12f0842 0x321422d833b0116) (w 0x1002045c421011e 0x196c38b82b11c4a 0xc7419d89291482 0x2a1c3d38407190a)) (q (w 0x22c0f187650ec6 0x22e21085b1028e 0x22c7b583b303c5 0x1c2c00c408b8842) (w 0xc561d68a40811f 0x26da1abca731905 0x24401043b38b46 0x8542d5904c8043)))) (q (q (q (w 0x1bac1d983ad1482 0x23a048c3ad1482 0xebc4ad43b38dd2 0xd0c1a983bd828e) (w 0x3ca1a9c31d0dd6 0x3a6c4588147041a 0x1c247d480b90176 0x1c2c28c8fcb136e)) (q (w 0x14f426a83130b46 0xeb452086e90032 0x12c37589c312ee 0x1bac4bc89c518f6) (w 0x31ea079c3ad1482 0x22c21edc979138a 0x2fc2b09079081e 0x330c5b58fcb0112))) (q (q (w 0x27142838d110952 0xeb452085ab0dd6 0xde62bb8378881f 0x3c4c32982970dfd) (w 0xc741de429786f2 0x3c4c52a829d06b2 0x278c14b86d50df2 0x1c2423b8e9b0e02)) (q (w 0x1c2c7d4840f0f9e 0xf6c29e85a3136e 0xeb437480191482 0x132a079c6eb01e6) (w 0x278c29e897906a6 0x1c2474d84910e02 0x6452086eb07b6 0x3ce07983ad0dd2)))))))) (q (q (q (q (w 0x534458867718e1 0xa5e4ca8385025e 0x3f2c0c885290041 0x1054025888d1732) (w 0x54c5608a810f9e 0x31c430888b10fbe 0x278c2ea88df12ee 0xeb437480190e02)) (q (w 0x1bac0798995098e 0x15fc4464021825e 0xd4e10f86770a1a 0x1bac4db8a410122) (w 0x22c2048c3ad209a 0x2a045fb8ded1eae 0x184401087df1a36 0x3ea42ea84c7052e))) (q (q (w 0x2654384870b1d36 0x278c2d589b701e6 0x290437480190e02 0x16ac04886eb075a) (w 0x861d68a410b46 0x33bc26387091d35 0x17542b080f3132a 0x278c01085731f52)) (q (w 0x26dc37480190e02 0x1bac1d68a410b46 0x854150888c8043 0x840fd821f0a1a) (w 0x168c4db85ab209a 0x8637583ad1482 0x3d2048c3ad0669 0x8541a940f38842)))) (q (q (q (w 0x413437585a3136e 0x3d61d68a410b56 0x1ba414bc7010031 0x4d609a8a068543) (w 0x244448082470afd 0x2d244ad88b10832 0x1db454c80f3026a 0x18443f487e10f62)) (q (w 0x3d44db904d0baa 0x29041ff85a30b56 0x3a6c33983b31f52 0x278c37480190e12) (w 0x846b086eb0542 0x14446440f3875a 0x1ffc3db87a5102e 0x348c42040f5951a))) (q (q (w 0x3dc41641358e5a 0x8ac73140f7907e 0x5ec01b8d38848f 0xa862308ea482f7) (w 0x7dc0fc82291845 0x8a46d7433582a6 0xd6617489fa86a7 0x362c13582c10801)) (q (w 0xb041fa4379803e 0x38941508401157a 0x1c5c72d801f0912 0x310c1568d828543) (w 0xa8472d846d16fa 0x150c71706f2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,1982578),(13,842260552030011537),(15,1581239),(16,16173719607),(17,113261980008595),(18,564563831446265632590063108236),(20,237501021814816),(24,109412078534791),(25,9187564020133751349421),(26,109413756493959),(29,71335294263840300300902575),(30,7121280982050149761170),(31,564567458223796535720288551048),(36,136903090692231),(38,71946493676246668789299004826024402958),(39,27808651527870649867649038),(40,20771479611373918284407259527203119136),(41,66498631664601462463430801),(42,136355750281306),(43,411078048925822023393198867443441444667426),(44,1072111387911702669827462397966),(47,5111711971772808855189187672096916),(51,842268247806033966),(56,1094477526070321287),(58,55315034689386229911437448),(66,343044507118220237439298888728319677956126),(69,3691708065215589379378009461702673),(70,133605495619790),(71,1794162),(72,1253431),(81,1582191371073917348503010435743750),(87,1116979578670538767),(98,932352336927637648),(99,104576031409769848825667615),(103,1085463729074856075),(104,96768768565387),(106,8377647825138995449960361045000223),(108,2031858),(109,507612242114560930430376452250),(113,76473561092620302077370516),(119,8117283551094550700171),(121,483383),(122,343044507442738779007729504566237886537760),(123,539789010548616072404778049552),(127,1121499123901980838),(128,878307482668359705),(130,100617193595030),(133,954879131560116373),(135,264946674495089456538806640654),(136,41875428490876228158385511650449162254),(139,4169401053257620783118),(140,16644915306),(141,37782879876059936313393181),(142,9298212975317508284491),(143,869282149592932502),(144,5030616999907037155966800401522702),(146,73751411801025943633633427),(149,139104932995265),(154,326708294806515845435940535640251162910752),(156,716156463526002742),(157,9150593972440189042721),(158,6789108968389117878408),(159,5903674260600472608903),(162,5111746643766496111482519551737903),(163,1425454),(173,1013412731167154326),(174,12765709902292852555850),(175,873791246241448070),(176,824256600021844111),(178,792676968012324879),(181,10588913037351588585514),(184,58035265447549775629222032),(188,70730204160217134254080159),(189,56523739143564526183628935),(192,1121528814205796553),(199,132503030833198),(200,29319845682389374684241934),(201,309517351501898090115840081937),(202,309519165923820841466545692704),(207,58035339135439730027274273),(209,343044507239979073989135416893476788502544),(216,13392746057516965945366),(217,264943047090355745753244368913),(218,73450656270311162935525526),(220,9298140911124588765262),(222,9298167939323516395550),(223,16309264590),(225,29319845682389375690997777),(226,1008889889078911009),(229,1121528811319795872),(230,62871116281940435107168392),(231,41875428490876226608705872226968625199),(235,1135009371148263485),(240,1094480269077618752),(244,824246153520488583),(245,37782916774043986778521632),(246,1117025214578565328),(247,106692315775975040398090319),(256,58034195383254618657267743),(278,87421443252359),(279,7674696810111240904840),(280,123705729687694),(281,8080538682834816122944),(282,1013423729169129617),(283,517286689366230118061172669833153459150879),(284,8412526041763293757582),(285,3579082724898160984081),(287,123708816728209),(288,8892357580804968693936),(289,62871263855890825760309384),(290,8412728728487013326993),(291,1013410532143898771),(292,2535585955985303143781221217329166),(293,1008911880117420065),(294,596758131740044746872449204366),(297,8634008573885799587975),(298,864778000343957537),(299,115462613950599),(300,4169432591649756012561),(301,873790146729820294),(302,7158178969948368552070),(303,873796743799586950),(304,7018308004812538888719964559761467),(305,14905419600110310195234),(306,76473708544979550105477272),(307,873793445264703622),(308,873797843311214726),(315,7637740264971633303691),(317,601697498784172188944473235594),(319,1558330689396105298),(320,874044004309795995606527475792),(322,10846928735012546469894),(323,10847144912192706764806),(325,8855365002463449587776),(327,8855274878243026100282),(328,100066833784966),(330,8892172917275381571719),(331,2072690),(333,8080610766818475344011),(334,1121528812326477993),(335,1053944579802652841),(336,72846414577305448078499965),(340,1013415479879106593),(341,101715027239046),(343,1414190210337841178),(345,9187564045424129581225),(346,68917073743775511530954897),(348,1010265462141132823406800551968),(357,8929061901823307538601),(358,115154648939325402485588016),(359,1053944579064430763),(360,1053937981860438154),(361,1053944578930204810),(364,37387782831934017577006319188285014030),(365,9150593946049359388705),(366,626472924402904899882799308945),(368,27506087995559712257204238),(369,1292566082363932698),(370,9298276025712023183453),(371,986402681496264843),(373,16242180192),(378,37782916774041237999403034),(379,626471714997582534826827972765),(380,105563720744993),(381,100615918420001),(383,94902890714776554564698127),(385,1026944423119003793),(388,6789226075725338370219),(389,8929061902373466005673),(392,133606367748243),(393,936862535705043083),(394,2031671),(400,1080969475833340048),(402,2072758),(409,8043618172539943247899),(410,8043649713130699866247),(412,132505983885488),(414,2271877479334687806636249575604240),(415,34155069282443883503108113),(418,7084369466307731963937),(421,8043618185727237677083),(424,136349911769116),(425,106113543676051),(427,13023964301730452537376),(428,8597034018745594798253),(429,8892168412026620747834),(432,8855301948225745174700),(433,111225787599529899735916561),(436,8892357587952331268290),(437,720663361889640587),(438,146091433479693359695507202065),(440,11289920813158069854226),(441,264946674421302465400494309390),(446,7158165463548203974790),(448,1094477526070509718),(449,477901379161649354257208656018),(450,133604488429715),(451,12953190416),(454,16644964464),(455,1121502422638174368),(456,309519165923766794971609792538),(457,2398346971400487780369),(458,8929061901822569209991),(459,1058442131310518414),(460,8265006121922442043416),(461,130304208887976),(462,72544183090809514660061227),(463,864778000343892001),(468,8264843959344669401113),(469,68917073689725718932742301),(471,37782879758955350617096239),(472,936862532618076299),(473,1794103),(474,1085497266461343889),(475,1585335794821455904),(476,37222805712219426084036016719066816529),(477,37782879903088132489469969),(480,12886433856),(486,1103487474238668968),(487,1121502422235340957),(489,38884462676264130927638662805811617806),(491,15101165688),(494,102816619544723),(497,309519165923766780676683456544),(498,9298240005718076661856),(499,136352327688256),(500,100616656593031),(508,1121529913448865973),(509,100617260679225),(512,819751900950118568),(517,9335079445720152088721),(522,12765583798203610259485),(534,1134992874849968189),(535,68915745429563624255717533),(536,8412728729038447198361),(537,824246153520504977),(538,72844717436315521306329142),(539,9187347846793156329496),(540,55012028466727876987764790),(541,63145348290970494991996903881989120026),(546,120410349166739),(551,932345738851205255),(552,309519165923789306921090285597),(555,7362824205291480153206371719323709),(561,133605360787591),(563,8782530966338704681682979587874833),(568,87421711753363),(571,1917155),(576,720663361889706126),(577,34458075586179676921987090),(578,1116993323237687393),(580,2031809),(590,240188176272882659873069162527),(593,5111721873477040855380016698351648),(595,16107659376),(597,309512515282083774287235506198),(598,1117025214578426056),(599,100614307520609),(600,9150593983438795243670),(601,9298244509316563935374),(602,1121528814205608112),(604,708167596529302768272017711126),(605,309519165923789306371334471709),(606,824254400059138195),(608,932341339932188702),(610,18943669410329915909079727572120764447),(613,75264524556531677361733805),(614,8855419042361449373723),(615,12175328519691929477130),(621,1117024661265236065),(622,8929061901823173116039),(623,68008977151764571309482017),(624,1053962173263995018),(625,1053962173398212746),(626,1008911880251703329),(629,11142342363015744405542),(630,113813212414094),(634,100617260425262),(638,2031845),(642,14698135582),(644,12322785372643577421855),(645,12322780866295170981919),(647,9187573051525080473778),(649,66499000698578620929720463),(663,1080987069898653840),(664,824246153520562329),(669,13960339651),(671,1794151),(672,932356186829086879),(673,16912449657),(674,8412670175645416308881),(676,76473708761178723652837576),(681,1013397337870090382),(682,279807093454505574191325200401),(685,57491484122092335728539755907505143818),(692,8855419053355559501905),(700,1089990970819895442),(701,264946977058590268120166260767),(704,9298212957725321977899),(705,109412398870107956041179215),(707,2535581004225145997741678519263246),(709,1013430875927601309),(710,465519862336850895076083253388),(715,16912449651),(726,75264524628598618993475744),(727,7707909931336695836263705259753531),(728,19647258389713345988214801),(729,1121521666641985730),(735,130872714015405558066536474),(752,4624936620792319960538468557439124),(754,136351656935452),(757,1026944424931451074),(759,8412710713539151020189),(761,1855545175393820704),(763,125358017364121),(764,5801323809674264364125649811922976),(766,9335079443521531822237),(767,16913277052),(768,1135033015212941530),(769,1135030266232520860),(771,29319845736432572427624479),(779,1116978473857425467),(780,27808651491859996669722653),(781,1008911880251736097),(784,9334975834338937225364),(786,16242204871),(788,1085468127255666827),(789,133603012305043),(791,8412557571359201657000),(803,986376289995858059),(811,13893132430),(812,1117015865776390177),(817,7383693401798483610300883088785451),(820,13355924648408021327914),(821,8117553796212875042955),(828,1085463728604979342),(830,986375740105891990),(837,1135039063399415980),(838,1080994218401956012),(839,1135037413930541228),(840,1135039063399211180),(848,1288112508703596558),(851,1031447472856350753),(868,309520072249192106574746091552),(869,129204093018158),(870,1008911879848984609),(871,869298093920854161),(877,1117027414004367540),(878,23879015370789649801011222),(879,106114483200145),(886,1585320400517603353),(888,874040981626041832441477595162),(890,1058442681200550027),(891,9187505493130475708561),(909,1013410532143808657),(915,8265123242997524987979),(917,14351864145614343323654),(918,1080987069696835665),(922,14942159955973048975366),(923,97318390079534),(924,15089887040847405711394),(925,579424854020289055635369484460),(927,3514655),(928,3547451),(931,1121529913046130869),(933,1121502421430042769),(934,837768498281513018),(935,932341340871843987),(941,1085487920612253835),(944,3547421),(945,3383583),(950,3547423),(953,3186983),(954,14647165200672710262850),(955,528181378281776867204016186337521666637856),(956,304924906046598412903152962284270470168716),(957,102815008792729),(959,3350823),(960,19647258394225192691040270),(963,3481903),(965,3547439),(966,932325396946477102),(967,282280554095039643588122443794),(970,584376614251204040031361687691),(972,3383611),(976,827016490425324027076103684110),(984,3547457),(986,123709823721632),(987,80273610948709),(988,711649014735487006),(989,15052993570294320398402),(991,9187564044322335940742),(993,34156139369251542462447686),(994,16644014200),(995,3481935),(999,80273610948710),(1000,8043645193034236928064),(1001,2842945),(1002,27808651527885493341773846),(1004,3514715),(1010,3023201),(1014,1059731987518848873676346228762),(1015,3383655),(1016,8264961087019841667105),(1017,111527207249060129654824974),(1018,2974043),(1023,1080944184179867760),(1026,8634058098081557733406),(1027,3481963),(1031,1080969473349263407),(1032,702641815480746012),(1033,1116972981198831736),(1035,1053922586415644778),(1037,76473561115164140616687776),(1039,554655172496268449266531500182),(1042,1843382),(1044,3383659),(1067,684627416971264024),(1068,8892357580805304344770),(1073,58639654561377445085495434),(1079,13355929156955451023402),(1084,76171477306278364961136840),(1085,114363102224523),(1095,96768432914478),(1101,9298240006266692165771),(1102,1932106369059119136),(1120,819735405792378934),(1122,837749804301860922),(1124,864771402066083904),(1126,1418702609883955260),(1130,981864992377716826),(1132,1008886590141939808),(1133,11678310537),(1134,64080595611984007657504902),(1138,1026919683100868776),(1140,11806208973589243494429),(1146,1135006073687965820),(1148,132505044336841),(1149,128657491878089),(1150,12483190842),(1151,72845455256518530608226440),(1152,869298093987979421),(1153,133055538421906),(1154,824246703410520199),(1155,7637740263871517638790),(1156,932333094467510411),(1157,15704416362),(1277,1049438780548047018),(1278,1026934526239301767),(1279,113813011112078),(1281,824246703410593939),(1283,10551947470165694996502),(1284,1089990970483851399),(1286,932357836364963985),(1288,1292568830941724704),(1289,8264979067335235330075),(1290,1117015867118985368),(1291,3579082717203525926944),(1292,3383599),(1294,981886980193509403),(1295,133055537864839),(1296,56825306493165181198278796),(1297,1080943082252017745),(1298,8855148803293056737310),(1299,2031835),(1302,125358487232654),(1305,11806425149669892284448),(1306,1418702608608264221),(1308,824246703410528401),(1310,10551947470165694996494),(1311,86441775180659589822799886),(1312,2031798),(1313,11142315338119512449038),(1314,1008911880251637793),(1315,1013406134097330321),(1316,14630723674),(1317,100615985512590),(1318,34156139261156903793066016),(1319,101167351988383),(1320,117570471193471488694116358),(1321,788217356233130129),(1322,132506722082992),(1323,8929174493463661822102),(1324,109962371203209),(1325,16644784218),(1326,10551893412126692392977),(1328,19647258443765338347929626),(1331,3121505),(1332,87971601793177),(1333,106113543643278),(1334,282280554205729115229634494482),(1335,932341340871843994),(1336,3514721),(1338,1445708812874547232),(1339,29319845686888028321480733),(1341,31738103154494604124217358),(1342,1292586425543950368),(1344,3383643),(1345,56825306493165181198278795),(1346,2842939),(1347,3416379),(1350,1134987379708313724),(1351,76169447916704787734986908),(1352,19647258394225192422604814),(1353,136353267761230),(1354,614076899472173896322188918918),(1356,3416445),(1358,932333094467485835),(1359,932347937941610635),(1361,14315123807345938333762),(1363,720663361889706131),(1364,842261101920067731),(1366,7084265876919165763648),(1367,824241204979908742),(1368,788217356300238987),(1370,1597590),(1371,932341340804694166),(1372,309512515282083774287235506190),(1374,1085473625686343855),(1375,120407261962387),(1376,3383631),(1378,10551893412126692425745),(1379,3416411),(1382,824246703410618513),(1384,710632896440371636154793197594),(1386,837755299443515453),(1389,27808651491857247890653210),(1390,842269899086766219),(1391,932347939015483531),(1392,14508844000472858901004302),(1394,95668787273862),(1395,76171477306278362813399208),(1398,837756402579324955),(1399,16711983288),(1403,3481969),(1404,1135030266030686301),(1405,1080987070167130256),(1406,58035339139943329654644769),(1408,34156139382775536758947882),(1409,76171219020309195453202601),(1411,87421711761561),(1413,1116998273120780461),(1418,1135037413930401964),(1419,19647258443769736931311642),(1420,13577312604388663763017),(1421,2089335797133173826439968242941962),(1422,2170465435547780508135207559380998),(1423,101167352160403),(1424,11142315338119445266446),(1425,455615435328185125307208048783),(1426,8265127720761850642528),(1427,8633913992245169733770),(1428,1012672734756945604285812719641),(1432,87421308977176),(1433,76171218835662161023672476),(1434,9150422825756194070571),(1436,41875550224940676663520618621694238746),(1437,932333094467453063),(1438,96218677321870),(1440,3416427),(1443,100063209406518),(1444,14020088508102268911676),(1445,1026944423991804054),(1447,13577366650333239574576),(1448,1085491219147604166),(1449,7084252354570109820987),(1450,14094229639),(1452,125359158337730),(1453,936862535503962271),(1454,579421832517504857890245132423),(1455,1139536065151606978),(1459,1103507266723184834),(1460,125359426732226),(1463,100615380688935),(1464,1116998273120706712),(1466,7084387452663326171179),(1468,8265069192107898028065),(1469,824256600021844102),(1470,106115020226720),(1471,14094508182),(1473,157786428899360),(1476,27808651491856696322809878),(1477,18136064199188913963876366),(1479,1013430876196315281),(1484,87421711687819),(1485,1026944423790395545),(1488,1121523862846480534),(1490,3579028655864109285390),(1493,56221802904120042653270131),(1494,981870487519322139),(1495,12765709902292852490266),(1496,16107069552),(1497,114363102093451),(1499,3579082731498653351962),(1501,3579028681705518579744),(1504,9298280542513306992820),(1508,1139516820946149533),(1509,37783396411922195417620512),(1510,932332544376094859),(1517,24181431311140196295327758),(1518,8892393620597372199057),(1519,8892357580805304238225),(1522,1562802403186180128),(1525,116010826260627),(1528,94904624852840169098043423),(1529,136901479940249),(1530,131957033336999),(1533,264948488252807814148411097105),(1536,23879015370781403396653070),(1539,74962293200712710368125126),(1540,16644522042),(1541,1292583126337929242),(1542,123617277192009961460531234),(1543,4612172457219889520669),(1544,8117288055794293702795),(1548,544757696257681158551681302668),(1549,8117414157133615824923),(1552,24181431311140196295327761),(1553,981886983818403975),(1557,2398328957001978265617),(1564,19647258430245742634549270),(1565,4169432588351288246304),(1567,87971601719431),(1571,14020088509201847386163),(1572,711652310518341665),(1575,544757697290793403921059741836),(1576,14094033031),(1577,1558361475721682970),(1578,1085473625686147217),(1579,1801502528748806162),(1585,828762947421692051),(1586,9187564032778806075537),(1587,8892357587952868016288),(1592,264946977058585753522872246294),(1595,8929061901822569136274),(1597,136904500150466),(1598,1121502421899804825),(1599,986388934379659398),(1600,1121502422705111193),(1601,11806479192865622130720),(1602,11806479192865622065184),(1603,9335174029557926109352),(1604,842273746773524627),(1605,7084346957107501006992),(1606,824246703410585742),(1607,37782510941170765541015584),(1615,76171514204273408931692711),(1618,9298140900131283918875),(1619,932347937874485393),(1620,37783101309056312685330464),(1623,113808983597131),(1629,6715331001493094449206),(1631,309514329630138468605683433504),(1632,14020088505352482938909),(1633,1026934524561440903),(1635,123615100291544634567647238),(1636,11806479192865420779552),(1637,114859759342597481028821024),(1638,117269494144196338226946082),(1639,37781330205425513064038426),(1640,122407096840658888262115334),(1641,8412728729037172129949),(1642,11806208973589042167833),(1643,122105197422654854925770786),(1644,819754099772031030),(1645,3579078222949680152605),(1646,1085463728873414798),(1648,1085463729074946190),(1649,932356186829086859),(1650,819751350858530950),(1651,282280555164973319511150526504),(1653,936862535235526815),(1655,3579082731498653696032),(1656,6899902026121131114550),(1657,3579028681705518268430),(1658,869291496448450713),(1661,7121294492848293650486),(1662,128105319817350),(1663,869295894964723857),(1665,226505905635360),(1667,94905289007702009469853725),(1668,869296444452053046),(1673,58034269170230913495998497),(1676,8633913992245169840270),(1677,115462546571407),(1678,115462546571398),(1681,309519165923712737481087778833),(1682,7158124910807975280774),(1683,113812541137055),(1684,47153494035810483368894497),(1685,66497856833787026402869393),(1687,117111881121927),(1688,102815075917971),(1689,5866749245605387747352),(1690,12322861933837510909966),(1693,309519165923789295375412863002),(1695,72543814313632103021019278),(1696,936862535705018507),(1699,73146875099734884410867855),(1701,309519165923708233881460408337),(1702,96718677547955175890878481),(1704,711652310853885985),(1707,105565330923584),(1709,13825917006),(1710,15033876576),(1712,16107618416),(1718,8043645186437167136801),(1719,16912924796),(1720,12322934001327489499150),(1726,136355750314104),(1727,788217906391597191),(1728,986376289995923603),(1729,8412526042313250930856),(1730,9187347845151808798750),(1731,864790096045736000),(1732,7084337941660231131200),(1733,9298244509318241452204),(1735,833266547049046158),(1737,9150679559528296947890),(1738,6752256015937081335950),(1739,6862977020473640075402),(1740,1139547061341249709),(1743,8264857502583775559738),(1744,1080994218401956011),(1745,1085463728873414795),(1748,1026919682631073959),(1749,6826115059173484216479),(1750,8929206029653954936966),(1751,87971601817747),(1752,8301958174457740894356),(1754,12765561280206010277919),(1756,96217939001479),(1757,824246152782233734),(1758,100617260753031),(1760,824246152782291087),(1764,510083890325488161882828259462),(1765,136354475909272),(1768,73147797450454318183530630),(1769,8892141388779454971934),(1770,129758144315562),(1772,67705712670180088998838368),(1775,12987016787981905813536),(1776,702645114417717281),(1777,10604142622),(1778,9335151509363249029277),(1779,96217938993297),(1782,12765628834750780792858),(1784,9298140884736309698590),(1785,8043694749126906568850),(1786,1013423729169260689),(1787,76473561164692741804105885),(1791,2072824),(1797,8302021236950171861131),(1799,96768768655499),(1802,869297544030838929),(1803,136350045986846),(1809,309514329630138468605683433501),(1810,9298280541963685331113),(1811,1085463728873529489),(1812,80273610948663),(1813,8855364996965891448886),(1814,7121262966551994310710),(1815,123707272380440),(1816,7600878300365559554063),(1817,1585329197751590944),(1819,115462546514055),(1821,752189109372567687),(1822,128106460790951),(1823,58337386136415646721384502),(1824,235851754471456),(1828,9298086833846011830353),(1829,8744810635517526139046),(1832,932333094467477639),(1834,113259765088339),(1837,16175112368),(1839,11843372707404541820988),(1840,16980517057),(1841,824246703410618515),(1843,7084252339176946802713),(1847,828762947488833683),(1849,788217906391654539),(1852,44131105699797613446176793),(1853,58639691477383589835980938),(1854,58639654547857848767987850),(1857,828762948898177171),(1859,58337459954917691727519774),(1865,7637780809464249835658),(1867,13087727775),(1869,15704965226),(1871,824254949747802251),(1873,62871780364736984255660168),(1877,1026944424931246237),(1878,702630268192399451),(1881,9150566931049000927325),(1884,1121502422705234089),(1886,309519165923789313519502458912),(1887,1012654900665982928595003260938),(1888,6899906541816393212043),(1895,102816686727315),(1897,932332544376094855),(1900,7158178974346951868550),(1901,309512818472836928721450778650),(1902,810742502202212376),(1904,1026919682631098536),(1905,927840490828922958),(1906,1876023),(1907,80273610948723),(1909,14630674522),(1910,12214755382),(1912,2031803),(1913,6715407572583236853894),(1916,1491059),(1917,8633913996085943459883),(1918,1116972981198831731),(1919,1008905284121591904),(1921,16644980918),(1922,136354475171936),(1923,711654509138894875),(1925,1008893188151312417),(1926,225322920576877649162462814222),(1928,100616052662414),(1929,98967590600806),(1936,869298093987979409),(1938,11806425149670160719904),(1947,6863017558368784269427),(1949,12483739706),(1950,8855301943827094438029),(1954,264946674421302480245042307086),(1955,106390084321065885076029457),(1956,932341891634380939),(1957,932345739992227975),(1959,72846414644858892733243558),(1960,75264044999732556069077149),(1962,8412728714190879137937),(1964,7708172341677700124820318760296474),(1965,106115020071065),(1966,1441249191900184608),(1968,309514329630138465305336471574),(1972,12765583798204147130397),(1976,122406174417886809864421391),(1979,11585037196439035723823),(1981,52174511276858908223245567086349860904),(1985,3732416480631746550397719739105311),(1987,16108036264),(1989,13577348638134156230704),(1990,86441553765684210439553055),(1991,136355146809450),(1994,11142306355109513519118),(1995,37782510941167466200686609),(1999,96768164479022),(2001,2535541388330057441329611268161553),(2002,932341341543014539),(2003,66497856824778177679360139),(2004,14631223386),(2006,648574427944591439),(2008,1002758937318736161087940681743),(2010,1121528812259319953),(2013,10551893420373096783894),(2014,824254950418817166),(2015,8892357563211104788625),(2016,23878683284360327426474001),(2018,7158165463545855164550),(2020,9298140877039728304144),(2021,12214992912),(2022,136354073067610),(2023,138555109589116),(2025,309514329630133965006056054801),(2026,41874373622328765723465496250787741743),(2030,1059696320886729280101571313679),(2032,166582521921568),(2036,264946673867810079443064709137),(2037,282280554095039643588122443799),(2040,37783396411922195417628704),(2041,166029410197518),(2042,133602945179801),(2044,15033376864),(2045,16644833376),(2047,8855491110951476633678),(2048,54408008319310178454085665),(2049,16644292638),(2051,9298244509318241558704),(2052,9298212975316300472413),(2057,859185701154617269142688104474),(2058,16644571200),(2059,859185698018648258062359674903),(2063,1026919682966642856),(2064,10551803340134145040398),(2074,16644243480),(2075,2031851),(2076,8855491099955487432747),(2079,7600896314764337471503),(2083,136351925583930),(2086,12215058456),(2087,981883686357368922),(2090,711654513232846881),(2092,16242032718),(2094,12885844032),(2095,869298093786652817),(2096,810742502202146832),(2097,1139516820207952017),(2105,1121502421430018193),(2112,16644685902),(2114,264946977058585738679398121486),(2134,1085481873164558512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575820 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c57382a31c1d 0xa8400f89fb05d2 0xa8e38b8abd200e 0x100416980051de5) (w 0x401c1518e2506b2 0xa8400f8717157a 0x40c20242a18dfa 0x176c2ec8a870906)) (q (w 0x421417087650936 0x319c0fd8a3d0242 0x63428184c7011a 0xc4405d88128243) (w 0x4ec17290848547 0xab64d788b9137e 0xe4442783031d65 0xab409089ef067e))) (q (q (w 0x27dc4d7818d0842 0x1c34380870b1292 0x27544e989871172 0x27a44f0801f12c6) (w 0x27cc151899d0112 0x5541c288128243 0x27cc1518121016e 0x26bc105810e8243)) (q (w 0x213c4a4899d0ac2 0x30471b84631172 0x48405e80ad00e2 0x27cc00f89630112) (w 0xe04593407193d2 0x2b6002828d02ae 0x2cd418e8071062d 0x1e9c203845d0562)))) (q (q (q (w 0x27a43b28763150e 0x1c61ff801f12c6 0x15842b980c7135d 0x2b43f68d1d0fb2) (w 0x258c4ce80a1028e 0x2244f4801f1172 0x27bc2a58bb2815b 0x3d244878f25015e)) (q (w 0x258c22e831d00d2 0x35045b440af803e 0x2bc24289bf036a 0x261c20287990f4e) (w 0x43e097808913aa 0x43c1b38d930785 0xff41e1410f825e 0x101c1588b351f4a))) (q (q (w 0xe2466a87a70f32 0x1e4409b837102b2 0xd9c07d80030ea6 0x258c1d6898511de) (w 0x12c09783ff003e 0x130c2c885168243 0x15844df85c7036a 0x1c2c4d7810f090a)) (q (w 0x1e643ec87a7015e 0x204c09084050f3e 0x22435789d5130e 0xc44661812f003a) (w 0x78c044812f015a 0x2754357807103ca 0x3644f488b908ee 0x1560c6805480e3))))) (q (q (q (q (w 0x15403884211af9 0x15600f89631172 0x2c1a038c0bf0669 0x38f428d40ad833a) (w 0x1a7c34840af8632 0x1894381866f05e6 0x2eba087c54116b6 0x1aaa090cc850fa6)) (q (w 0x25455c40af815e 0x122c34184ac826f 0xa8e00f83c082b3 0x1f6c35487b11eb9) (w 0x303c0c185c50ce2 0x40d2156c4210bba 0x1c2400c42c18b46 0x1c7c57b8f8a85c3))) (q (q (w 0xb3622e82cd0f5a 0x3b6a172c01f2099 0x174c55143358baa 0x36bc42b43598ba2) (w 0x11541cc8b99187e 0x7ec0e288671892 0x7c1d9885a86e3 0x217a1bcc37110be)) (q (w 0x219a172c37105ca 0x25448d43818582 0x2fec47b4389906a 0x20d448d891f123a) (w 0xda47a84399924e 0x1c3400c43698bea 0xef668d81f88767 0x40821b6c1ff06d9)))) (q (q (q (w 0x24c0be81ff05c6 0xf6e2a3851882fb 0x11e423d8b5112cd 0xff65c78b6887eb) (w 0x217a1c2c3850031 0x81c415440f86e2 0x82c42a443d905e 0x1012105c43d043a)) (q (w 0x92221ec18d0842 0x29f452e44538842 0x1c1444d44558a52 0x118e101845088c3) (w 0x11be26c85ef0cd5 0x118c1bc8de71161 0x11bc4468451042a 0x25044f1846113b6))) (q (q (w 0x15142b587130e0a 0x26dc28c89ff0a3e 0x2a44e289791bea 0xde63ad89dd09b2) (w 0x277469d870f13b5 0x1c144f187131282 0x11842cd89b688c3 0xde61bc81470eb6)) (q (w 0x62230c5730031 0x1b1400c437786ee 0x11e635786da88c7 0x6223fc6af0af1) (w 0x15c400c44838ada 0x12363608018890b 0x1c52250c6c30031 0x1b4c00c44ad8d5e)))))) (q (q (q (q (q (w 0xdfe1bf801889df 0x351a27dc6af18ed 0x1abc64f45078d5e 0x14467fa80188a1b) (w 0x416206cc6af01b1 0x9ec00c45178d5e 0xc2e357830a84f7 0x6228dc6af1ba1)) (q (w 0x1abc50f45358c56 0x15363578a568a83 0x622acc6af1411 0x1abc6d641b5836a) (w 0x159e3578f028ac7 0xe52046c08d0031 0x1abc16543958d5e 0xfe61fc80188597))) (q (q (w 0x2f02175c6af05d5 0x1abc481456d8d5e 0x15ce3a380188ae3 0x62287c50f0031) (w 0xc4400c41bf837e 0x7860f080188623 0x137200cc0550031 0x1abc08740558d5e)) (q (w 0x10c62188244821f 0x228c4988bf112b9 0x52c6ca44dd92a6 0x1b9c1cb83108aef) (w 0x7dc0fc819704a2 0x4c4db801f0296 0x7e463183ed07c2 0x52c4da85770512)))) (q (q (q (w 0x26dc37383848aef 0x15de2bb80c30296 0x5ee0a9800702f5 0x9422bcc7f50ccd) (w 0x12fc01c457d8b56 0xe625885bb0b22 0x2c0a0bdc0bd02f5 0x38a467844b184d6)) (q (w 0x6ac0bd81a71b76 0x15fe37483b2897f 0xeca2c4cdbb1181 0x3ab42e0458f9df2) (w 0x278c54084c7085e 0x145c3d389a7138a 0x106422d86e71216 0xc3c2b084170e0e))) (q (q (w 0x11141e583bd061a 0x32241d987110512 0x163c76782a306f6 0x34c40fc8ab703f6) (w 0x5ec2bf8589029a 0x3a7c672414d897e 0x2dc164817b097e 0x109c21d414d829a)) (q (w 0x3a0bdc1830bba 0x2ac2151c3470682 0x16fc3f442c98332 0xd0650b8611063a) (w 0x36e455a8ab104b5 0x3440eb8f5c868f 0x1a47d3437b8332 0x35440d88666877b))))) (q (q (q (q (w 0x256c4a088b1098e 0x362a0d8c6e7134e 0x7c1a68e0f19fa 0x23342014417800a) (w 0x100a217c6bb0d62 0x20a43a0881d188e 0x108421786650ff2 0x1c4c382894113c6)) (q (w 0x1b9c77c801f12b6 0x6c40978562885f 0x1400680691d3e 0x145c16982cf0b56) (w 0x1c720d8c01f0562 0x26dc2ea85c10d66 0x6c438389e30b46 0x1fdc41487d9103a))) (q (q (w 0x10bc4d384c70cce 0xbb477c86e701b2 0x19c4158866d0a2e 0x40520d8c66d1216) (w 0x292c17c8f07199e 0x30243458ae7063a 0xe8434783a3077a 0xb3c14b829f0736)) (q (w 0xbb4169806900ca 0xac433681b10766 0x254408d8880885f 0x17742f2443b92ba) (w 0x7ec0fa82f8897f 0x1c8c41387b108b6 0x10bc21d81d7097e 0x1a3c1d183bd1812)))) (q (q (q (w 0xa5c14f839b0742 0xb4c0348065059e 0x19b40d883b305da 0x1a2c20b86710562) (w 0xbb416782d3052e 0x10be0d883b30cda 0x1ec417c88e912c9 0x3f3c3fc8a4b003e)) (q (w 0x267c08e88970cce 0x19c4217894b13d6 0x23c03280690562 0xa5c34783a3077a) (w 0xa7c1cd83a105a6 0xecc33682ed059e 0x23c524829f8362 0xddc18443a18362))) (q (q (w 0xb4c314839b15ce 0xa5c34583b3059e 0x2a4a184c2ed0cda 0x29021decf8f10de) (w 0xe860d883a10612 0x1c7c20c84210869 0x1bcc1de8829103a 0x19c437290471f9e)) (q (w 0x1a2c1d982cf0562 0xc24176866d052e 0x3f340d883a10796 0x23c1d083cb0612) (w 0xf2c14f43a18362 0x26bc010892d0612 0x19b434583a11292 0xecc047829705da))))))) (q (q (q (q (q (q (w 0x11dc2b9429f8362 0x20d41118fa28613 0x392c33c891f063a 0x105c14885a3122a) (w 0x14010892f1236 0xe6c18482d300ca 0x13dc1d982cf053a 0xa5c345829f162a)) (q (w 0x3cec33681b105da 0xb3c14e839b0612 0xa7c58a84f70766 0x6c417682970d16) (w 0x8448e43a18cda 0xe6c18483a11272 0x1a2c27b829f053a 0x23c14b82cf162a))) (q (q (w 0xbb433681b10766 0xc3c4318ef88043 0xb4c20883b3090e 0x21ec16884f10a32) (w 0x19b40108b150a7a 0x1b9c44641b185da 0x4463d80d8853f 0x1c1c14b868305a6)) (q (w 0xbb433686330362 0x1c1c43d82d28363 0x6c46d0868b09ee 0x8633682ed0042) (w 0x321a0d8c5ab01b1 0x1b9c14b42cf84da 0x37da168c705134e 0x8841b842ed8d12)))) (q (q (q (w 0xdc600f8ef8861f 0xbb666c82ed10f9 0xe6e6c3830f1dfd 0x21f21d0cc3f1bb1) (w 0xa5c17282150dd2 0x159a1dec01f0c16 0xef400f82970b56 0x2e6461f88c0877b)) (q (w 0x87c44f88351b5e 0x105e0fd84118412 0x6ec14b84370acd 0xef61de8417088e) (w 0x2e6411681390871 0x1fc441a887d082f 0x2454111830f0436 0xef630581fb077a))) (q (q (w 0x10be2238d2b1a11 0x84c41a8b8f1229 0x31ec2b344358422 0x230221cc9191246) (w 0x20d41168d810c8e 0x20d2243c89f10b6 0x13e460c44bf8816 0x187c2cd84f7892e)) (q (w 0x8ac0ce85ed0b16 0x216c64089148aff 0x31f2107c209041e 0x81441a458f83f6) (w 0x2da42d282c10a9e 0xa5a2dcc9191246 0x21f4223820f0ace 0x247c3f88203122a))))) (q (q (q (q (w 0x83e0fd889f0b72 0x30fc1a98b991181 0x245441a887d0acf 0x88410f8215113e) (w 0x247a2dcc1fb0412 0x216c2dc85bf96be 0x38b22dcc9191246 0x342467f84690882)) (q (w 0x12fc48f4441a0c6 0x248c10d8217097f 0x7fc25f42179232 0x12fe48c89230406) (w 0x110441a82190b7d 0x85c48a84bf113e 0x16e40fd89191246 0x24b437189248b7f))) (q (q (w 0x17f21fbc3f70b8b 0x21f449189190b52 0x90a2dcc5b90b7e 0x38b40b6807d041e) (w 0x11a41f7842f1a12 0x7ec3f88915088e 0x2464491840b0b72 0x90e1168cba841f)) (q (w 0x83e0fd8417041d 0x12fc48a8441113d 0x7ec107887d042e 0x24541fe891e841f) (w 0x248c43e8213042a 0x83c42d85b91232 0x1c0c27f868c842f 0xe941d1872903ba)))) (q (q (q (w 0x2f247908c551c5a 0x17121d1c44720c6 0x2454110891f0dee 0x7ec48c89230746) (w 0x85c107885b0b72 0xbdc40d846a8747 0x247c48a823f088e 0xe8c44f8209040e)) (q (w 0x248c107885b042e 0x83e2dc81fb1232 0x11a45cd816f1b61 0x834223885b123e) (w 0x248c44f8345040a 0x83c41a81fb1232 0xe940b78264842f 0x111c40d8db10df6))) (q (q (w 0xbb423c829684cb 0x246442d84371eb6 0x122c15284470376 0x99448f42ed8922) (w 0x16e40fd82ed043e 0x24045e4820f106a 0x206a132c217088e 0xbb622387b516ce)) (q (w 0x99417683bd123d 0x246449184471202 0x85e10b85b903f6 0x874132ce2f123d) (w 0x20d410b89150446 0x169448f4217841e 0x84410c826485db 0x83c41a821710fa)))))) (q (q (q (q (q (w 0x21f421a8e2e841f 0x8bc0b98a8e842f 0x83c0fd827120be 0x86441a821510b6) (w 0x8be43e8203113e 0x8bc6848b2319fd 0x47c0fb8aa9020e 0x7ec11681391182)) (q (w 0x86441a821510b6 0x21f448f8203113e 0x41c0528a6a820f 0x86441a8203113e) (w 0x85c48f821510b6 0x374535410790fa 0x47c2c78a40823f 0x86441a8203113e))) (q (q (w 0x41c43e821510b6 0x17da083c217123e 0x41c08fc9191246 0x247c2cd82b4842f) (w 0x248c10b885b042a 0x247a10bc87d1232 0x86442d822d9736 0x248c10b88350422)) (q (w 0x41e083887d1232 0x216c48f82451069 0x227c0fe820303fe 0x21f448c8923020e) (w 0x8641018486820f 0x7ec48f8603042a 0x41e43e8107041e 0x41c0fec5a30911)))) (q (q (q (w 0x247c1098e2e820f 0x21f408389150436 0x3a403f811e820f 0x1fc20ffc10703f6) (w 0x11944608915027e 0x7ec0e881c70246 0x47a09fc10700e6 0x10fc716411f89f2)) (q (w 0x1fc40778138838f 0x2d6402981c7122a 0x7ec48c892302ea 0x7ec2404053820e) (w 0x38b448a87f10486 0x39c7aa8053024e 0x246449181ff023e 0x2302029c10703f6))) (q (q (w 0x2452077c0a50156 0x48c07787f108da 0x41c7aa805301ba 0x376491891903f6) (w 0x18c086802d1181 0x47c06e802502ea 0x41c0fd89191246 0x4f4460402580a6)) (q (w 0x7ec0ba802d020e 0x3be40df402d80a6 0x1cc054806303aa 0x14c08381fb005a) (w 0x24542d287f0805b 0x2e6c09f40739c5a 0x246449180f100fe 0xb4012810703f6))))) (q (q (q (q (w 0x49c09180ef00e6 0x960838053005a 0x38b467d803f03b9 0x246449183ef07e6) (w 0xb60b7810703f6 0x39c0748bdf06c1 0xfc6d780ee807f 0x245458587f114a6)) (q (w 0x16ac2fb807f005a 0x246449185a50b3e 0x940b4810703f6 0xb6177844c804b) (w 0x23c091808d03a9 0x1b8448a87f101de 0xfe08381fb19f6 0x125c460806501b5))) (q (q (w 0x248c0e981290246 0x14e08381fb1232 0x24543f880b3007d 0x41c0298cfb007f) (w 0x10fc01f4053925a 0x14c66c81271442 0x119201fc92d020e 0x1fc448a8cfb02e6)) (q (w 0x41c0fd803f1976 0x35c0218041008a 0x2a9a01fc02501a6 0x24543f880ef1976) (w 0x41c0fd803f0b1e 0x3d5401280d70082 0xfe08389191246 0x248c08389191ea9)))) (q (q (q (w 0x1fc465d848080a7 0x41c0fd8cfb122a 0xfc01280430082 0x2a0c09c404380a6) (w 0x7ec65d81f102c6 0xfc0128041020e 0x59c23440418086 0x14c02087f1122a)) (q (w 0x196012804303f6 0x15140768f5b1c59 0xfc77c808d0b3e 0x1043f8891503f6) (w 0x248c08385ef00a6 0xfe48c8025008a 0x1fc03e8d090bc1 0x7ec48c8923007e))) (q (q (w 0x1043f88915020e 0x119201fc06500a6 0x7ec093816d1c5a 0x34242324045820e) (w 0xfc0ee807d01be 0x1043f88915008a 0x7ec01280530086 0x4e40ba4025820e)) (q (w 0xfe67a8c11054e 0x10644f820d05d9 0x7ec2348cfb007e 0xfe0128835020e) (w 0x240444f820d0459 0x110c0ee82f10106 0x2464491803f1a12 0x9441a810703f6)))))))) (q (q (q (q (q (q (q (w 0x245411182ec807f 0x9441a803f0087 0x1162da8cd2807f 0x394465d8a9d1181) (w 0x83444f847103f6 0x246401f8045123e 0x41c01288351246 0x1960cc8a6880a7)) (q (w 0x247c106889f03f6 0x2464083803f008a 0x1ce01288351246 0x4e433e8ef90119) (w 0x83444f805300e6 0x248c01f8045123e 0x9441a81071232 0x7241fb8468807f))) (q (q (w 0x4e40fd81f3007e 0x9441a8043020e 0x10408381fb00ca 0x187a012c025106a) (w 0x104448f403f83f6 0x216c08381fb104a 0x19c40f54025804a 0x155c5ee4041863a)) (q (w 0x11616d89628087 0x253c441821310c1 0xb74328804280a7 0xb0c7a440438d0a) (w 0x22540c189ae80e7 0x1a0c29e86a880fb 0x231451f84c081a7 0x22446488d511b2)))) (q (q (q (w 0x44689896e81af 0x30fc46440db8016 0xea206ecdaf1732 0x399c4aa40df8442) (w 0x259206fc40f01be 0x35b47e485d50446 0x3be69488c881cf 0x5c46c82231191)) (q (w 0x75c5a9896481e3 0x4365cc88dc820f 0x275208fc5a309f9 0x1b9c4e241238dc2) (w 0x4e677289228253 0x12ba09ec1290765 0x14fc4e2413f84a6 0x21141118cbf134a))) (q (q (w 0x396c28f831d069e 0x361c31986310d46 0x9bc47a811f136a 0x4f449f827504e6) (w 0x29c4376886882c7 0x1ba421c87af07da 0x48c57783cb08b2 0x108408f89b50926)) (q (w 0x9cc13788f51b0e 0x306c445412384ea 0x388c26382bb15b6 0x269430089c90baa) (w 0x26d4091808f05c2 0x23d46c38421023e 0x264c13a827304de 0xd7c2a580e501c2))))) (q (q (q (q (w 0x1a8c72d851f063a 0x24fc22686330c62 0x9d4139826f027a 0xa5a070c163028e) (w 0x38607080e58252 0x4182091c15700a9 0x88c353839b1bce 0x9cc13a826f1b0e)) (q (w 0x15620b1c11f136a 0x4a4170416782ae 0x17540b18ca882d3 0x47c4da808f134a) (w 0x23d421080e1139a 0x9d41378d8701ca 0x5a44e4893f04e6 0x241408641298252))) (q (q (w 0x248c44590611cc6 0x7ec10d82230d4e 0x51c1958051075e 0x23d40b489c90252) (w 0x124c247893f01ca 0x25d44b88627092a 0x9cc13a826f1b0e 0x3844e6811f136a)) (q (w 0x7c09c40e1827a 0xaec48540e181c2 0x39637389410e1e 0x436503818d1815) (w 0x41e08381d71261 0x3cea08fc6e90049 0x4e6460812981e6 0x14e45a787e51e8d)))) (q (q (q (w 0x3ea47e58d6f027b 0x58e6ae8d611d36 0x5a6170847708c5 0xc0a0b6c47f0119) (w 0x38463d417381c2 0x71e0708496837f 0x2d2a0e4c0e10bed 0x3845b441d181c2)) (q (w 0x75e07085b283a7 0x3a009c0e10025 0x384004400f81c2 0x7fe0708c668013) (w 0x27f2101c0e10bdd 0x3842fe420f81c2 0x8660708cc2842f 0x28b2111c0e111c9))) (q (q (w 0x38442c422d81c2 0x90e0708d82845f 0x1e52122c0e10c5d 0x384770426581c2) (w 0x9c6070854884df 0x3efa0dac0e10369 0x384755427381c2 0x936070824c84eb)) (q (w 0x8e216dc0e117bd 0x38415a423981c2 0xb76070901e856b 0x1cea176c0e10a89) (w 0x3846d442ef81c2 0xbde07083aa85e3 0x10c2181c0e10b59 0x384120434581c2)))))) (q (q (q (q (q (w 0xd8607083688483 0xa8a1b4c0e108dd 0x38427b42a381c2 0xe8e070857e8737) (w 0x3572070c0e10bd5 0x12c457343a5803e 0xeae606845a8753 0x57623a847302b9)) (q (w 0x4a21d7c6eb12ed 0x1b8c4bb4129875a 0xfbe5c181e4877b 0xeda1f9c6e31309) (w 0xef44c285ab061e 0x26240ae8a810fbe 0x245c00f894d052e 0x25b40478969075e))) (q (q (w 0x5764bb83f30b46 0x25da187c2e10621 0x7920aec15d0dce 0x3afa04dc09b0316) (w 0x19a21d7c15d0262 0x1f1c403850b0c7a 0x25521dec4c70fae 0xa5c4b28baf0b46)) (q (w 0x228c0c683bd202a 0x131c15d905d12b6 0x7a45cc88c8877b 0xfde82e829687e7) (w 0x17540e185ab0d99 0x168c1f989551072 0xbf428190150046 0xfce21983f287fb)))) (q (q (q (w 0xfdc4b283fd0875 0x131c15d865b0a06 0xb6c35443bd877a 0x256c1de8d5687ef) (w 0xff650881e4877b 0x2b32205c0ab03f1 0xba41374411844e 0xb8e17181e285d3)) (q (w 0x217c41c82051145 0x40443042058416 0x5406d4101914a 0x216512808481b7) (w 0x3722105c18d05c5 0x65c00680070866 0x2e6454644178296 0x78a217c43303d2))) (q (q (w 0x79e0ae81e71f62 0x132a218c08f1239 0x3a0c79b44358686 0x2a40e9852e886f) (w 0x2dea21cc51d0a2a 0x14fc4ee443b85fa 0x116c14c8f7a887f 0x11063d8874108ba)) (q (w 0x110e2ea8a751905 0x36ba223ca71076d 0xc3c6b0445983f6 0x198c334445b9762) (w 0x26c1d74463898e 0x57458e446583c6 0xe0ae800288df 0x1dd2238c15d0e69))))) (q (q (q (q (w 0x574551447382ba 0x11e60ae87ba88eb 0x334223fc15d0e55 0x574663448182ba) (w 0x123e0ae8b1a890f 0x3dc2028c15d00a1 0x574528449382ba 0x1360ae804c892b)) (q (w 0x28a06ac15d01a9 0x57415c40a382ba 0x119e0ae84668573 0x1ffa0aec15d06b1) (w 0x7c67d43598176 0x12be00f8e2c892f 0xbea199c1df0665 0x7c01e42fb83be))) (q (q (w 0x95e12b8e36807b 0x67a25fc01f1c7d 0x83422a419f95fa 0xfce00f83f288ab) (w 0x2a52181c3610605 0x8342aa4361803e 0x136e26d8ffa841b 0x25144a583e31285)) (q (w 0x16c44ae43e39262 0xa6a27bc8b31092 0x71c117851b00f6 0x141b485930ad6) (w 0x136447c808f0022 0x2ec1c9814689fb 0xb9c28c88b115da 0x167411742e789b2)))) (q (q (q (w 0x278c21084fd05ce 0x3644a0895b108e 0x23c00f80110dce 0x2982173c7130eb6) (w 0x228c450839381ca 0x6b40bb808f003e 0x16c41c9883689fb 0x203c27e8177011e)) (q (w 0x1c3c4ae4393803e 0x20e4440817d0576 0x203c27e83931262 0x5f600f810705ce) (w 0x242c4238d2313c5 0x417447e8bb10dce 0x51c14d889b0a3e 0x7c173808f02fa))) (q (q (w 0x1b9c1bc417d80ba 0x28344ff81c7053e 0x5dc04784d90022 0xcac667429b80c6) (w 0x2ec4072894113c6 0xb9c04781770dce 0x41740be829b028e 0x6b417c801f011e)) (q (w 0x16dc70b417d803e 0x7c0fa861b04aa 0xe7a14dc2fb03f6 0x7c14d80a90172) (w 0x3943c0429b811e 0x3941b6429f811e 0xa7c49888391102 0x203c6f1808f003e))))))) (q (q (q (q (q (q (w 0x2a405c80bb028e 0xa6c173808f0112 0x39600f810702fa 0x211c4588aed0b61) (w 0x41c82e86e71496 0xb2c1b2429f803e 0x16545d042cb803e 0x383c1778bf501b2)) (q (w 0x3d22165c2c30596 0xb2c0378b3d1e7a 0x7c26c8ce313fe 0x51a165c08f0e1e) (w 0xb9c04782cb053e 0xa6e0be80e50536 0xbb42b585850b99 0x5f407284d90a32))) (q (q (w 0xda2072c29b0022 0x2ec67189ff0b22 0x5f607284d90022 0xda424584a50871) (w 0x146a14dc4d90022 0x23c002829b0b26 0x1c4c17380e502fa 0x9ac14840e58e0a)) (q (w 0xa4677c808e82fb 0x244c4978d231069 0xa6e4948927122a 0x27044448cc11275) (w 0x394148429f87ca 0xb2e2588b3281cb 0x2c9a173c0c10431 0xa34250800518a2)))) (q (q (q (w 0xbee1708d6f1b7a 0x4462b084610221 0xd9608e8ca51801 0x392408e809719e5) (w 0x267c21782e110a2 0x284170811086d3 0x336c44b83691176 0x270443a89b10442)) (q (w 0x16ac2b08461028e 0x16644a582fb0b46 0x7c4b281570766 0x2eea088c049133e) (w 0x1a8c4e081c50a3e 0x23d41aa82f30b46 0xfb41f5811d14aa 0x259401a808f1742))) (q (q (w 0x6fc4cf8157003e 0x71624c898b0092 0x4440e286fd0069 0xd0c25a403585c2) (w 0x4461f083eb11ea 0x262c0888687037d 0x278c37189f71ade 0x1b8c4fb83eb11ea)) (q (w 0x902088cd6f13c6 0x3384132859d0d0e 0x3c16183430066 0x44429a8fc50c52) (w 0x35bc4c580350612 0xce4f186e313ee 0xd63f98a7b0d35 0x41a088c1fb03ed))))) (q (q (q (q (w 0xf0a0e2c1ab0332 0x15cc1b382a302e2 0x1b8c3cc89f7080a 0x4440fb837b0f4e) (w 0x25940cc894b02ee 0x2cf44f1801f038a 0x6b40d584ad01a2 0x55403480b708ee)) (q (w 0x2dc37382e0816f 0x29b205bcd6f13c6 0x8e2068c29905ae 0x5c618c83c7054a) (w 0x1c8a10cc1570431 0x2572120c425055e 0x38ec483426596ea 0xb5e2d18986855f))) (q (q (w 0x5f6169817d164d 0x572179c53f0f9d 0x634498415d8a66 0x1b8409d434392a6) (w 0xc54012413b8b56 0x36121b4c01f06ab 0x3a1a1b6cf0b0dbe 0x3c2c82a836d20e6)) (q (w 0x38541c7900086db 0xde60fd874b10fe 0x9bc3a6819b0705 0xde41e78daf0dbe) (w 0xda43a58215003e 0x3cc012421583f6 0x87c1c38215003e 0x7ec104836906da)))) (q (q (q (w 0x182c17242098c16 0x36bc1d042098412 0x82610483a4842b 0x34c46cf836b11b1) (w 0xc5210fcc3f07fe 0x7c137c0250b46 0x153c0e942098412 0x166c13a8c1885cb)) (q (w 0xda63728024862b 0x921b5c1290049 0x246104801f0122 0x2a043ef8fad0c19) (w 0x35b407385c30dc6 0x16ac0228ff90ac2 0x2de40f9817718a2 0x54c33e81fb017e))) (q (q (w 0x11604880ab0496 0x1234241816d01c5 0x95c1ca816f0012 0xd541e383e90792) (w 0x92c33e877b008a 0x2ac00380910b4a 0x54c2d580bf005e 0x13fc394400983f6)) (q (w 0x85c0ba83cd03ba 0x11409380750892 0x16a40e485a50496 0x2440fd800904da) (w 0x9c05581530016 0x9e2b885988013 0x54c0fd800903ed 0x66c26f83c08013)))))) (q (q (q (q (q (w 0x7ec61f81f30d9a 0xbe00481530122 0x254c4ae852b1e89 0x2ab4498883912be) (w 0x2122022c80f0112 0x20dc41e883f05b2 0x51c4078045043a 0x22405e82c103fe)) (q (w 0x2cec0fb86cd011a 0x1c04881fb187e 0xbc00481530016 0x168c06c402f82ee) (w 0x2405586cd008b 0x84444040098122 0x7da03acde11072 0x260a981fb0012))) (q (q (w 0x7ec170802f03e5 0x24047800902a6 0x74c11f82048013 0x2c055c5a5005f) (w 0x38e004809105f2 0x2912073c02f04a9 0x49e04882050b4a 0xc6418d82a505b9)) (q (w 0x13942d5865882db 0x24400480e302df 0x15d40d085cc8013 0x139409d808e81c7) (w 0x1694160413b8122 0x23243dc820702eb 0x4ea0cdc0090122 0x66c008802f0b4a)))) (q (q (q (w 0xd12017c13b0122 0x24412a839f0022 0x66c10087b88337 0x4ec0048091005e) (w 0x2ac04882a8805f 0x24409d802f002a 0x173423d83a2805f 0x378446440ab8bda)) (q (w 0x74c07082b51c16 0x14c55f80090b36 0x7ec0f981430156 0x84c0ba40538122) (w 0x6b40ce82331022 0x2afc004809100a6 0x31fc08f405383f6 0x2ae02984610012))) (q (q (w 0x20441098b3103e5 0x3860fd8abf0012 0x38453486471bc1 0x191c41c40e183f6) (w 0x232453482c10422 0x2404880e11102 0xbda070c1fb157e 0x29a42f6858b0736)) (q (w 0x11f42b580ab01c2 0x19f2029c1fb00a6 0x2324110840f1662 0x2afc004809111b2) (w 0x2ae017805303f6 0x2b40fd86470d99 0xbc02980910156 0x29407788d88157))))) (q (q (q (q (w 0x37c125814303e2 0x2afc00480910156 0x2ae017805303f6 0x6b40ce80ef1649) (w 0xbc55f80530156 0xbe004809103f6 0x1b841f3821b1129 0xe1404880df0b56)) (q (w 0x37c0a1824b0166 0x14e0178091036e 0x7da055c3bd12b9 0x37c0a181fb00a6) (w 0x50c08840538122 0x16ac7828384815b 0x6dc02980ad0166 0x37c0a1824b005e))) (q (q (w 0x50c0fd81f30122 0x1462029c09101be 0x2940fb40ad85da 0x37c125814300a6) (w 0x11a029c09103f6 0x38607480ed054e 0x3a655a8b7f038d 0x3b6029841106d5)) (q (w 0x244004845901e1 0x24436681fb00ca 0x34ca029c05301da 0x20ec55a85a5043a) (w 0x240488011129e 0x1d603a82c080cb 0x16940cc807b0629 0x3b473c88c881db)))) (q (q (q (w 0x7ec6d785a50582 0x1d2076c0090122 0x74a03ac5a50122 0x14c032807501da) (w 0x3b6713814680eb 0x3be0fd808d0c3d 0x9d41f3821306a1 0x168c0488015007e)) (q (w 0x242d180ef1dfa 0x38201fc5a50582 0x7ec2d081d309e6 0x2cc11a847b0012) (w 0xda201fc5a5007e 0x74c1eb80151472 0xbc0fd803f0a9e 0xfe03a8053005f))) (q (q (w 0x1d401f801105c9 0x1dc07040ef80a6 0x242d285a103a6 0x3bc0fd80a50022) (w 0xfe0298075007e 0x5ba029c17304a9 0x13bc0b440758122 0x51a052c48300ef)) (q (w 0x169432c40e1816a 0x14a077c03f0122 0x49c07784e50202 0x39a029c03f0122) (w 0x16ac27240e78202 0x14c048803f0b46 0x14e1a78146807f 0x24407385a500e9))))))))) (q (q (q (q (q (q (q (q (w 0x554137407580ea 0x7ec01f81ab03e6 0x8c476e40e780ea 0x9a40af8267043a) (w 0x53403280170192 0xfc03a8d311192 0x196004809103f6 0x39c032802f00e9)) (q (w 0x329c73c8b30805f 0xbc54f88c902b6 0x7ec01f80751a62 0x137a032c0090122) (w 0x2a7c46480650b4a 0x34c40048091005e 0xbe0fd803f00ea 0x50c10f819f03e5))) (q (q (w 0x2440fd80df0496 0xbc01f80750012 0x85411080dc8013 0x243bd840f0d9a) (w 0x24401f8075005e 0x34c4714400983f6 0x89c69884111182 0x6e5cc801b02a6)) (q (w 0x30fc6d784110271 0x6e00d8b99044e 0x3a6a017c22d0b31 0x120466b403f803e) (w 0x1d614a814680cb 0x51a048c357076d 0x284c4d040c9853a 0x37466789c081bb)))) (q (q (q (w 0x249c25d892881cf 0x3be48d891310fa 0x3c64a98f8d12a1 0x406183839d0609) (w 0x3f72001c00318ad 0x152c062411194e2 0x40a340c58a76 0x30606083588003)) (q (w 0x47e1e887390571 0x51a093c4371f89 0x175c30c405580aa 0x2a6411b843c8273) (w 0x1e9c3d487991502 0x4fc0a3413b8842 0x50e26981d0827f 0x247a0a9c18d14b5))) (q (q (w 0x8bc5d9415b904a 0xf1c1bb816c82bf 0x5a60ab828d1b7a 0x5b619580a10069) (w 0x150a0b4c169028d 0x620b7c7c51bfe 0x94c0a3401983be 0x321407d80d082eb)) (q (w 0x1e9c21e84071906 0x10843b28763150e 0x3fc47fc40d1831a 0x3d2c0a3419b8842) (w 0x68643c83da833f 0xf640b98137108d 0x18741568381111a 0x4de4bc81ff0b4a))))) (q (q (q (q (w 0x303c42381731119 0x4dc1c68673067e 0x108428184c7011a 0x4de37189a712f2) (w 0x1f3c04480bb0001 0x301c25284a90342 0x3492000c9a70a8e 0x94c6fa831700da)) (q (w 0xcac42381470f1a 0x19cc166831d0676 0x42041888001071a 0x269c0cd8ff1026e) (w 0x46400c86e312f2 0x54c21083ad0e2e 0x36481b816f1812 0x151c25981a08003))) (q (q (w 0x289c0008a408033 0x1d8c3ef83b68003 0xddc144822280db 0x2e2209bc3c3078e) (w 0x54e2ea8f61195e 0x600480012029 0x5be4cf80a106c9 0x5ce3c58ff30099)) (q (w 0x16ba0cdc28f126d 0x181a0d0c61314ce 0x1ae423141ad898e 0x7765638b41018e) (w 0x1d9423285ab10d5 0x11cc23c87fb03ba 0x270c46f81ad0ba2 0x63434986e71216)))) (q (q (q (w 0x37920d6c5210a46 0x337412180210db2 0x10c0a3834f1f7a 0x211c04480a1111a) (w 0x30845ed85cf0bae 0x242c4bc84c7093a 0x145c0d6818d0dce 0x438b870311fa)) (q (w 0x6b61f08b1e8087 0x12b412686f506f9 0x211c0a3830b0246 0x8ec050831d0796) (w 0x145c6428c8312f2 0x92409d80890dce 0x6342cb84210baa 0x90a021c04311fa))) (q (q (w 0x1dda0eec29d18ca 0x2a643d38ae108fe 0x1d943b18641093e 0x7320f8c4b90dba) (w 0x347468d85990056 0x4b403f856103b6 0xe142d581bf19de 0x62c0c381f1025e)) (q (w 0x40fc1e9908502ee 0xd6c26381dd028e 0x20dc17083091286 0x24f449a851f0a52) (w 0x175449b89411186 0xa5c2ce808d1296 0x127c032402b83be 0x40fc284804d03ca)))))) (q (q (q (q (q (w 0x24dc461893d03be 0xd3c0ee404d8eda 0x250c1dd883705b6 0x1340a382e10612) (w 0x1ec45608a991996 0x184c3f487df0fc2 0x250449a859d0056 0xa5c4a585d5126e)) (q (w 0x3e3431e816a8057 0xcc0a3858102de 0x1364f1899f13d6 0x10d2032c29705c2) (w 0x5ae14e90611076 0x3d3c55a83bf0a1d 0x5ac1a781dd0d56 0x90408f416b8612))) (q (q (w 0x2a1c54c87df07aa 0x16ac47189c710da 0x2ae484287650ec6 0x5ac0a380a11f1a) (w 0xb842ea818d0476 0xa7421a8ee282df 0x111c3cf418792ce 0xaec0e6c4070317)) (q (w 0x5bc4cb8187028e 0xb841848421031a 0x61e09786f082df 0x5bc28f8f610c26) (w 0x17542ce82e108ee 0xac0c680650842 0x3bac015c0010086 0x147c294816a8087)))) (q (q (q (w 0x5be16d816a80cb 0xe120edc96b107e 0x17c199414f829e 0x93c0968ba502ee) (w 0x1940ed80cb012a 0x418481df0b56 0x47c2d5886480bf 0xae2096c9a311a6)) (q (w 0x7945908283090e 0x320c3d387631432 0xc7c22087e9025a 0x28415d87810646) (w 0x16740a7805f028e 0x234c4d383ad011a 0x26c4210898d1346 0x26a423b8939052e))) (q (q (w 0xac000804305c2 0x10e38185968057 0x3e343b185f31761 0x377c0c38f6080bf) (w 0x17545d8812d8a4e 0x23f40c680430842 0x4bc72a41878a2e 0x1d8c5408a07018e)) (q (w 0x2ec448581db8be6 0x131c2ea849c83bb 0x145c0ee88fc83e3 0x17c28b41dd8246) (w 0x61c47e81dd028e 0xb8402fceeb0056 0x184c31b81ee830f 0xa5c4a585d5032a))))) (q (q (q (q (w 0x24dc4a2819b1286 0xbec0ed419b9282 0x31c20edc9eb13e2 0x77c4f28261202e) (w 0x10842ea812d031a 0x66c0c6829703b6 0x190426289da825b 0x1e1c3e381010f42)) (q (w 0x51c7c680a10ed2 0x4b60cd83ad025a 0x281c21e838b1fd5 0x1ec43b687411906) (w 0x7ac41383370662 0x6e42108fff1692 0x265c4cc8991133e 0x66c1d6812d052e))) (q (q (w 0x4b602f802b030e 0x61e1cb8fbd0471 0x11043f786610c85 0xa143e1880d1002) (w 0x1df4324849b1632 0x5b424a847108ea 0x6245268331066e 0x127c08b416d830a)) (q (w 0x47c4324117813e 0x1d8c56887df0292 0x268c46981e31872 0x22743f641498842) (w 0x45c0b68149025e 0x177c52683370662 0x10840d086730bc6 0x24e41d682971362)))) (q (q (q (w 0x268c2b4898d1356 0xb844d489a711a6 0xae015805f025a 0x17e01582eb05c1) (w 0xcf423c85250771 0x176415b8f830e72 0xf2c1e883d50bb6 0x235c2558c7105c6)) (q (w 0x45e21089a11366 0x344562816f1081 0xbf42d58867022e 0x26cc4b7893b075a) (w 0x1a4c4dc80dd1342 0xaec068820a822f 0x108408b81470bf2 0x77c2ce82971382))) (q (q (w 0x263c4d9893b075a 0x44dc84771342 0x10f419b8ce6822f 0xf2c15b8a871f06) (w 0x12ac171810d0eca 0x43621083ad140e 0x27c06380fd0005 0x1fb451e809b0fb2)) (q (w 0x1764086812f01a2 0xa5c4e084210722 0x263c4d988d7075a 0x45c4dd87271342) (w 0x37402f89b905d6 0x3be4001c02b1276 0x181a02fc2e10057 0x356c02684c70baa))))))) (q (q (q (q (q (q (w 0x3ea414b8f3b1d36 0x35bc71581f0809b 0xa5c0798e9b1ab6 0xac7d4804d1e76) (w 0xc6ae800300be 0x77c57683ee8007 0xd3c01083f68057 0x13642387cf1b46)) (q (w 0x347409784550dce 0x17e2e785850b92 0x7640ea83a70215 0x135c0d2807b0b9a) (w 0xac2f3888c8137 0x32c127809a813f 0x1f3c2ce804d038e 0x13404a809e8137))) (q (q (w 0x16740ef89e30136 0x16ac02f86e70002 0x1c142d384450246 0x3aa026c0010006) (w 0x17e28384fb11b6 0x55c13485930cd5 0x389402f8f1309e2 0xb6c03f8c6507ee)) (q (w 0x1e041018847063a 0xaec210809f1f82 0x1114373890b13c6 0x169c2ce81c70e1e) (w 0x402681470142 0x136001870511fa 0x8e202fc5a70405 0x164c7c382c31742)))) (q (q (q (w 0x135c7de83170b9a 0x29c0d2859d038e 0xc7402f807f8b4e 0x27c6918a4d108e) (w 0x1c144f184210ce6 0x1c3c4858bb10a4e 0x111437381230f9e 0x26e1f5830a80bf)) (q (w 0x22342e7831d00fd 0x19cc2288ebd149a 0x211c38289e30842 0x1c3c485805f012a) (w 0x23f400081230f9e 0x149c3738003088a 0x133a02fc04d1762 0x1f046ef818909ce))) (q (q (w 0x1fa40f28a431ae2 0x1d8c50c8ac101aa 0x28419585f302e6 0x270c46f805f028e) (w 0x23f42de86e71762 0x13628b8003009a 0x13402fc6e712f1 0x60402086aa809b)) (q (w 0x1062e782030ca2 0x136001804d011d 0x1fe001808f05d6 0x29e03f82910005) (w 0x23a063c4970d9d 0x12bc23540cb86e2 0x290411e846907e2 0x83417a88350832))))) (q (q (q (q (w 0x24bc2ea86731672 0x247c0a3803f0576 0x24a4065834b123a 0x4a41b88297003e) (w 0xc5c039817c81e7 0xe2466c831d05ce 0x3e1c06383f902c6 0x10642138eb910fa)) (q (w 0x22452089250dce 0xe94497806d147a 0x7c065891d01e6 0x356c1738ce4818f) (w 0x31c17a8ebd0562 0xd2c0368a3d0112 0x247407983a50baa 0xfc49786730196))) (q (q (w 0x78a063c01f1252 0x24bc063812f00da 0x32c1a5891d074a 0x24943738297003e) (w 0x31e0048129003e 0x31c079c37105c1 0x436047834a818f 0x843524117803e)) (q (w 0x389449784010542 0x7c0948a410256 0x2ba010c0c7069a 0x45a057c54b016a) (w 0x20d205ac3710252 0x2eba08bc1471f2e 0x146433884c30af2 0x224718854b076a)))) (q (q (q (w 0x40c264848e825b 0x1e1c2048baf1642 0xb7c2118a87158e 0x13c5c587650ed2) (w 0xd740968a3d1e1a 0x247449785d5022e 0x2d452082910256 0xaec09489251242)) (q (w 0x7c01f8021028e 0x357407980c703be 0x3cea010c009003e 0x860fe8021003e) (w 0x30c3a782af1a31 0x3d1c4f1404f94de 0x5e4034804e816b 0x60c59c404f94de))) (q (q (w 0x36bc460406990fa 0x24bc2ea80691212 0xb840278297028e 0x227c4898ef900e2) (w 0x1a600f891d0042 0x247a063c32d0279 0x341a034c01f00d2 0xedc43e87e90e82)) (q (w 0x2474489858906a6 0x7c010889f00e2 0x7d4052815e80e3 0x1c400680b9007a) (w 0xdc45208297125e 0x3cc01f804f028e 0x7c010889f123e 0x3609480cb00d2)))))) (q (q (q (q (q (w 0x7c1a68dab08d9 0x2df4174846a807b 0x3e5201ec34d007a 0x13e12c832d012e) (w 0x24742ea82811bbd 0x38ac14b892f011e 0x7c48d891f1252 0x1c67308069807e)) (q (w 0x3bec2b3811b10f9 0x72c01e81470732 0xa4448e85d50912 0xdc40348071125e) (w 0x247c48d80f3007e 0x34094889f1226 0x269a006c021003e 0xb2c200403d82f6))) (q (q (w 0xaec0a3834d003e 0xa240a3403f8562 0x1c6162814680d3 0x51a079c28d028d) (w 0xd240a340bd817a 0x46e17e835e822f 0x51a058c0b1028d 0x2ec0a3412b861a)) (q (w 0x30e06181468177 0x2b92096cadf028d 0x33940a3414985fa 0x57e17e8baa82af) (w 0x51a0b1c20f028d 0xbf4283416d9a4a 0x5ce693814682df 0x51a0bdcd99028d)))) (q (q (q (w 0x365c0a341819ba6 0x6266c48146830b 0x51a0cdc4c1028d 0x39ec0a341a1956e) (w 0x6e673e8146834b 0x1efa0e5ce93028d 0x33740a341d585fa 0x776675814683b7)) (q (w 0x51a0efcea3028d 0xec0a341ef948e 0x7c617e83dc8077 0x12f20fac2fd0a35) (w 0x226c0a341fd85fa 0x80e74f81468403 0x236a102c629028d 0x207c0a3420785fa))) (q (q (w 0x82e17e8c8a8413 0x8a0b0c2fd02c1 0x8e40a3402385fa 0x33e0678146841b) (w 0x51a107c277028d 0xbbc0a342119e92 0x85656e81468427 0x51a0bcc179028d)) (q (w 0x36e40a3421b9ce6 0x43e0878146843b 0x51a10fc25d028d 0xd040a34223868e) (w 0x8c61518146845b 0x51a039c073028d 0x15dc0a340d781ae 0x8de4838146846b))))) (q (q (q (q (w 0x51a0a6c14d028d 0x34640a342398592 0x8fe17e8416847b 0x51a05bc0b7028d) (w 0xbec0a340338066 0x5c60b881468483 0x51a0bec17d028d 0x1940a342439afe)) (q (w 0x31617e80c480cb 0x51a057c0af028d 0x61c0a340c18182 0x26e04d8146830f) (w 0x51a0b5c16b028d 0x48c0a34137826e 0x51e77c82e08247 0x936094801f124e))) (q (q (w 0x1142129c01f0649 0x8a443e8025097e 0x28d42034255803e 0x60c213865b007e) (w 0x954494822910fa 0x2464006824d125e 0x8444f891f004a 0x2474094801f1226)) (q (w 0x7c09482530196 0x865f28dec801b 0x3201fc08d03fd 0x1aa2006c4890b46) (w 0x19fc29e84d30076 0x23602980ae8077 0x1ac365810f0421 0x2be0d481a080d7)))) (q (q (q (w 0x21600680851155 0x32e061823d0341 0x132a087c22b0605 0xc840b841a9831e) (w 0x8dc079819f030a 0x7dc0068227032e 0x22aa0b8c1a10186 0x4a444f88b9027e)) (q (w 0x5c209fc00d0002 0x5d426d41718472 0x223a0c2d0371482 0x2246428071063a) (w 0x6b4124813b0026 0x269c3e784210baa 0x25044ad89e31162 0x1c0c04d800d0dce))) (q (q (w 0x1c0c100870f0092 0x1c61758ef9030a 0xfb41f0818704a1 0x7dc0b882010396) (w 0x30c77c81550e06 0x1c60c2800d00e2 0x77a0abc17d02ad 0x313c12782ed0e6e)) (q (w 0x11c24882170106 0x342d381bf0b56 0x112c167809b0092 0xac044822c8107) (w 0x20c56a888d0bae 0x26dc4588a1d1e26 0x1b9c4a0895b12f2 0x3416782d10e0a)))))))) (q (q (q (q (q (q (w 0xae0c28ef90136 0x2b428f8d23108d 0x16740df84d10a32 0x25044f184ad12f2) (w 0x348a041c00d12b6 0x20c07088471446 0x25044ad89e3136e 0xac4858bb10dce)) (q (w 0xae0388185001a 0x1cdc176808103bd 0x5c4248804704a2 0x6fc2d585a703ee) (w 0x5cc024800d02aa 0x26c06182cf041a 0x6e4057816c8107 0x2b60b980c301ca))) (q (q (w 0xac04180af895a 0x6140388ef90092 0xb82038c2970057 0x40c6da40838056) (w 0x1d0454080a3087a 0x209c40e82bf003a 0x3445a482f5147a 0xd2c0a985d50116)) (q (w 0x249c1488673123a 0x22fc01585030106 0x227c48f89291242 0x244c038892f0842) (w 0x76094800d122a 0xcec29c8cbf0861 0x24bc00e80e1106a 0x244c494891f00e2)))) (q (q (q (w 0xac094800d122a 0x1c61588f7a803b 0xc74118813d106d 0x1ce03982128147) (w 0x252c49d80a31271 0x225a051c943128a 0x93a0a9caf914ee 0x12742e781d90392)) (q (w 0x130c6f9806109aa 0x93c6274061801a 0x2bec2af84f90b56 0x1844ff85191a7e) (w 0x26c4428853902a6 0x18632b800d12ca 0x257441c813d12a5 0x26a41b1883e82a7))) (q (q (w 0x32143d68af7191e 0x214006806102a6 0x333c32f81ea80c3 0x27c426685d50242) (w 0x1844af89e51356 0xe02030c085001a 0x176423c8c39075e 0x14dc1e583ed09d2)) (q (w 0x10847c18a4d03d6 0xf944e080dd1082 0x26ec46b89b31342 0x214051806112aa) (w 0x1cc18e802d0462 0x34188816d0096 0x23c2b98657052e 0xac04184770092))))) (q (q (q (q (w 0x2312016c01d030a 0x161c00b40618622 0x30446a8a8d11b2 0xc4405d80e10112) (w 0x23c042808300c2 0xa5c01680e10176 0x614015801d0092 0xcc42208826802f)) (q (w 0x19cc2ea81eb0e46 0x2d1c158892f0842 0xb8448e8179052e 0x2484494891f011e) (w 0x4a400689151226 0x15f200ec0170056 0x8dc0fb8171041e 0x3418781551496))) (q (q (w 0x5c00e80490186 0x321200bc1850056 0x14e414d401d8276 0x4a4494800d106a) (w 0x5e00480168057 0x186170802d808a 0x5a041c0c31e21 0x48014085904a)) (q (w 0x3062d180a3801a 0xfec55c40dd802e 0x2a34464825f04b6 0xc4446a819b118a) (w 0xa5c0ba800d05ae 0x2ec044808f0dde 0x8dc0da83b08243 0x3740b9830f02aa)))) (q (q (q (w 0x5c0428175005a 0x434045401780c2 0x20d477c8297125e 0x3448a8017011a) (w 0x51c09489271226 0x21ec052822e805b 0x58c201815706ce 0x108448e89190316)) (q (w 0x3448a8913125e 0x5e40618a410562 0x227c77c8297011e 0x5c0a38129005a) (w 0x385a016c12902b6 0x6fa030c00d0002 0x18400b89350076 0xec32b81be810b))) (q (q (w 0x2294229896a8117 0x340df894f1316 0x224387803b0e06 0x21400b80610116) (w 0x2144b781be810b 0x21600b80610076 0xec04283f503ad 0xee00b850300c2)) (q (w 0x83426a81ad155d 0x13b40d485190b2a 0x5c0df859d0a7a 0x6fc030408582ea) (w 0x4ac37e8126811b 0x1a0c069853d0d46 0x5d404280bb011a 0x5c016809b0076)))))) (q (q (q (q (q (w 0x3b9a02fc05f00c2 0x17c25680e502ea 0x4a046c02d0076 0x124429e81a9035a) (w 0x18404d808d037e 0xbca030c02d002e 0x3940ba8061002a 0xb401d805f095a)) (q (w 0x17e0e482508077 0x7dc525820f0332 0x1860b980c302aa 0xf7c0cb81db04a1) (w 0x1840e5823705a6 0x7dc065806905e2 0x5c00681551496 0x23ec13881750186))) (q (q (w 0x5d4056801702f6 0x13842ca83b080c3 0x151c1ed81dd02b2 0x1c0c0ba80ad00c2) (w 0xec061802d002e 0x14c2a581de80c3 0x29645b88251010e 0x44c2cf81970792)) (q (w 0x68404181cb046e 0x55401784a5038e 0x1ac0b381730186 0x16ea041c1550342) (w 0x72c25284911b1e 0x5c006802f0106 0x684035870f0186 0xbe016803b02aa)))) (q (q (q (w 0x554017814307b5 0xec061802d002e 0xbc0ba80ae805f 0xbe01d802d00c2) (w 0xbc04d808b0109 0x5c01d80c302e6 0xc440cd402f805a 0x4170813f0032)) (q (w 0x5c0178297001a 0x63c039403b805a 0x18600b8205001e 0x1ae32b831102d9) (w 0x2b1c54c8f5905c5 0x344210818d0baa 0x232454688d50eca 0x35c3db88c511b2))) (q (q (w 0x4a400688170336 0x121403b4073852e 0x6a4064801280ef 0x541bf8077045e) (w 0x1ca03bc2e10612 0x18403580770242 0x124170808f0612 0xb400b802f0076)) (q (w 0x8e410782508077 0x554525851103ee 0x6403580610186 0xa5c00682e102ea) (w 0x182035c0c3002e 0x1dc17082370612 0xbc01d806b0092 0x5e004802d002e))))) (q (q (w 0x54420581e91845 0x10ec089815e805b 0x4052017c1551496 0xdfc21d403b801a) (w 0x3413240618296 0x66430b8a6080d7 0x5542c48bcd02ee 0x302419582bb061e)) (w 0x3640518129071a 0x40dc520803b0232 0x3b802e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136352328269855),(1,554663031657942712200563261471),(4,33),(6,1581242),(7,98967590600843),(9,98967590600851),(11,13893058606),(12,76171477306278366102020238),(13,10671595665),(14,20771520151431906729035836881958600735),(15,1581239),(16,264948488252807814700314394650),(17,113261979787311),(18,12214255649),(19,981893580485443699),(20,237501021814816),(21,623994323982922532391624646688),(22,8043618186284040855687),(23,56221802836561649390739503),(24,109412078534791),(25,9298244509310993186862),(26,34155954793723862473629710),(28,614085967153614203947693752455),(29,9150666038282443341856),(30,7708172398803540427423497400573981),(31,72846082648512558559133810),(32,338961284929582533215719160237662161821728),(33,15771598963),(34,1843315),(36,136903090692231),(38,4543769840549462106147125551431711),(39,11142342383908612857873),(40,2535581007247792759326507889188896),(41,132503030603822),(42,6863013036624194723886),(43,411078048925822023393198867443441444667426),(44,1072111387911702669827462397966),(47,67707373043805198912553104),(48,6752224484141545963567),(50,2776770848303277592021988637653565304860172334),(51,842268247806033966),(52,100616656707630),(53,1053944571681431595),(54,1292601819042373664),(56,52175667408880726763549023065208094760),(58,8892172917275247042606),(62,9150566931048664883227),(63,554659404363948011002140033055),(71,1794162),(72,37782510941170765541081120),(77,9187316318854703898670),(79,460560847333271871718129131534),(81,16644522142),(82,136903493304434),(83,67707446821770989517668383),(85,70729244407051112283594799),(88,87420906364974),(90,871585954152967016319761514513),(91,9297875170711846223918),(93,113809051181102),(94,87420772081710),(96,15101018270),(98,1085481322737287215),(99,309519165923789312967598931985),(103,1085462628623540270),(105,1139543210769096880),(106,1022662088029581465168818470943),(108,2031731),(109,1008913531800895521),(111,1008911880117485601),(112,113809185431598),(113,990912328102027411),(114,14698537099),(115,343041848662213785122819237991125008777247),(116,116562327077014),(118,1085460979356147758),(119,39881586467482248629499642078407606304),(120,5801308950768269715189291750260767),(121,100616522227758),(122,343044507442738779007729504566237886537760),(123,539789010548616072404778049552),(127,1121499123901980838),(128,747788327911460495553596801038),(130,100617193595030),(131,1135012671697158205),(133,954879131560116373),(135,9187564039925631541405),(136,874005314993922238866702680079),(139,132503030800430),(140,16644915306),(141,7084346956007787855919),(142,9298212975317508284491),(143,3925101312742167678799194081404364583195639833),(145,837770145065492526),(146,73751411801025943633633427),(148,1523767),(149,97317987409966),(150,932347939015188526),(154,326708294806515845435940535640251162910752),(155,6789226072424991047726),(156,29319808766378283138105373),(157,6510963002542203947807878729392159),(158,309519165923789312967666040849),(162,5111746643766496111482519551737903),(163,1925302),(164,92370185011247),(166,12550660142),(167,113261979787378),(173,12214599734),(174,117269973917192983598030929),(175,56221802796031451767660591),(176,824256598411173935),(178,792676968012324879),(180,824236806195003438),(181,338961285193271190433183330157796377608208),(183,56221802796031452371640367),(192,8892141388778313203742),(196,7084265876919165648942),(197,1418702608608747552),(200,29319845682389374684241934),(201,309517351501898090115840081937),(202,309519165923820841466545692704),(209,343044507239979073989135416893476788502544),(210,58639691477374792870477870),(212,75264524556531677361709102),(214,136901480063123),(216,1253491),(217,264943047090355745753244368913),(222,9298167939323516395550),(223,16711778498),(225,29319845682389375690997777),(226,9298023791699646570557),(230,309514329630048393313460158490),(231,41875428490876226608705872226968625199),(232,123708951330966),(233,15101165762),(234,9187564044321865908271),(240,864753807128240192),(243,1002817873374779577945752330262),(245,37782916774043986778521632),(246,1117025214578565328),(247,1013397337400287278),(248,102816619323439),(250,63777699997708313093365807),(254,824246703410536495),(257,824246153319112750),(258,1085468126852767790),(259,11208302639),(260,554655171905959127009297874990),(261,7084346955458032042031),(265,70729023460508926341382190),(266,842269897073451054),(268,113811735560327),(269,720663362090917934),(270,87421510279214),(271,7158178967747667476526),(273,6161928677632205013038),(279,1085484072456282306),(281,8080538682834816122944),(282,75263897236601840853581870),(284,716158662482157614),(285,3579082724898160984081),(286,8633913987296629211182),(287,7600882804521855770671),(288,9297996756905662234670),(289,720663361621123118),(290,842273747646120104),(291,1013410532143898771),(292,2535585955985303143781221217329166),(293,1008911880117420065),(305,14905419600110310195234),(313,1085466478256726161),(317,480376352582658813942683484274),(319,1558330689396105298),(323,10847144912192706764806),(325,8855365002463449587776),(331,2072690),(335,7707939643711617854771332781965404),(341,101715027239046),(345,9187564045424129581225),(348,123323420671525002857275424),(365,1085484072456175761),(368,1925234),(373,15033327712),(378,37782916774041237999403034),(383,94902890714776554564698127),(388,1121524962358108274),(391,12282126450),(392,128655142576242),(393,936862535705043083),(402,2072758),(409,981886983817388059),(410,309514329630111447007919161370),(412,132505983885488),(414,2271877479334687806636249575604240),(417,8043645209524696244251),(421,8043618185727237677083),(432,74960558977053760920043654),(441,264946674421302465400494309390),(443,100617462112370),(454,16644964464),(468,76171477306278363417411756),(469,8296297847301297351307029624668192),(471,15089589791725851959306),(472,936862532618076299),(473,1532018),(475,1585335794821455904),(477,37782879903088132489469969),(478,58032387354604975325405231),(497,41875550224943700084874300167228350496),(498,9298240005718076661856),(505,824246153520488512),(507,8892393609601316421777),(510,19647110820264355939172366),(519,1008911879848075288),(520,100615985537169),(522,12765583798203610259485),(534,1134992874849968189),(537,824246153520504977),(541,824256598411100207),(543,16107921520),(544,71946777714161043026866710741162213408),(545,309514329630138468605683499040),(546,120410349166739),(547,1932112966128984096),(551,932345738851205255),(555,7362824205291480153206371719323709),(557,16107331696),(563,1072086299564918101250582765585),(567,264949393471234821048244518918),(571,1917155),(572,1837523629186318408),(575,1751918947952836614),(576,14942272545964605792262),(577,14295916658),(583,255045873156951779398740230154),(585,14942074387581001416719),(593,5111721873477040855380016698351648),(595,16107659376),(598,1135035763589070963),(613,75264524556531677361733805),(614,8855419042361449373723),(622,6369256037378551627566080588136495),(625,1053962173398212746),(629,11142342363015744405542),(634,100617260425262),(635,4746559263987459479714847820873754),(637,6863013045421294633075),(642,14698135582),(646,76171514195235423082831987),(649,66499000698578620929720463),(651,13825368142),(664,824246153520562329),(671,1794151),(672,119856365101171),(678,7785363769252576936051),(681,1013397337870090382),(685,57491484122092335728539755907505143818),(689,8043708240133773901939),(694,9298280537012527595635),(696,119860928594035),(701,264946977058590268120166260767),(704,9298212957725321977899),(705,109412398870107956041179215),(708,716152614362857526),(710,465519862336850895076083253388),(761,1855545175393820704),(767,16913277052),(779,1116978473857425467),(784,9334975834338937225364),(848,1288112508703596558),(868,309520072249192106574746091552),(870,1008911879848984609),(909,1013410532143808657),(915,8265123242997524987979),(918,1080987069696835665),(924,15089887040847405711394),(927,3514655),(944,3547421),(945,3383583),(950,3547423),(953,3186983),(956,304924906046598412903152962284270470168716),(959,3350823),(960,19647258394225192691040270),(967,282280554095039643588122443794),(972,3383611),(984,3547457),(988,711649014735487006),(999,80273610948710),(1000,8043645193034236928064),(1002,27808651527885493341773846),(1004,3514715),(1014,1059731987518848873676346228762),(1026,8634058098081557733406),(1031,1080969473349263407),(1035,1053922586415644778),(1042,1843382),(1095,96768432914478),(1122,837749804301860922),(1124,864771402066083904),(1130,981864992377716826),(1132,1008886590141939808),(1150,12483190842),(1151,72845455256518530608226440),(1154,824246703410520199),(1157,15704416362),(1281,824246703410593939),(1283,10551947470165694996502),(1290,1117015867118985368),(1291,3579082717203525926944),(1292,3383599),(1294,981886980193509403),(1297,1080943082252017745),(1305,11806425149669892284448),(1312,2031798),(1317,100615985512590),(1319,101167351988383),(1322,132506722082992),(1328,19647258443765338347929626),(1332,87971601793177),(1336,3514721),(1344,3383643),(1346,2842939),(1347,3416379),(1350,1134987379708313724),(1352,19647258394225192422604814),(1356,3416445),(1367,824241204979908742),(1370,1597590),(1376,3383631),(1379,3416411),(1386,837755299443515453),(1404,1135030266030686301),(1408,34156139382775536758947882),(1419,19647258443769736931311642),(1424,11142315338119445266446),(1428,1012672734756945604285812719641),(1437,932333094467453063),(1450,14094229639),(1454,579421832517504857890245132423),(1463,100615380688935),(1477,18136064199188913963876366),(1484,87421711687819),(1494,981870487519322139),(1496,16107069552),(1499,3579082731498653351962),(1509,37783396411922195417620512),(1510,932332544376094859),(1525,116010826260627),(1528,94904624852840169098043423),(1529,136901479940249),(1540,16644522042),(1543,4612172457219889520669),(1553,981886983818403975),(1557,2398328957001978265617),(1565,4169432588351288246304),(1577,1558361475721682970),(1586,9187564032778806075537),(1599,986388934379659398),(1601,11806479192865622130720),(1602,11806479192865622065184),(1606,824246703410585742),(1607,37782510941170765541015584),(1618,9298140900131283918875),(1631,309514329630138468605683433504),(1636,11806479192865420779552),(1638,117269494144196338226946082),(1639,37781330205425513064038426),(1657,3579028681705518268430),(1665,226505905635360),(1667,94905289007702009469853725),(1677,115462546571407),(1678,115462546571398),(1687,117111881121927),(1690,12322861933837510909966),(1693,309519165923789295375412863002),(1696,936862535705018507),(1701,309519165923708233881460408337),(1702,96718677547955175890878481),(1752,8301958174457740894356),(1754,12765561280206010277919),(1757,824246152782233734),(1760,824246152782291087),(1765,136354475909272),(1770,129758144315562),(1775,12987016787981905813536),(1777,10604142622),(1782,12765628834750780792858),(1784,9298140884736309698590),(1813,8855364996965891448886),(1817,1585329197751590944),(1824,235851754471456),(1839,11843372707404541820988),(1841,824246703410618515),(1847,828762947488833683),(1867,13087727775),(1881,9150566931049000927325),(1886,309519165923789313519502458912),(1888,6899906541816393212043),(1897,932332544376094855),(1900,7158178974346951868550),(1910,12214755382),(1912,2031803),(1916,1491059),(1917,8633913996085943459883),(1922,136354475171936),(1926,225322920576877649162462814222),(1929,98967590600806),(1938,11806425149670160719904),(1972,12765583798204147130397),(1979,11585037196439035723823),(1981,52174511276858908223245567086349860904),(1995,37782510941167466200686609),(1999,96768164479022),(2010,1121528812259319953),(2013,10551893420373096783894),(2016,23878683284360327426474001),(2018,7158165463545855164550),(2025,309514329630133965006056054801),(2026,41874373622328765723465496250787741743),(2032,166582521921568),(2036,264946673867810079443064709137),(2045,16644833376),(2052,9298212975316300472413),(2057,859185701154617269142688104474),(2058,16644571200),(2075,2031851),(2076,8855491099955487432747),(2087,981883686357368922),(2094,12885844032),(2112,16644685902),(2134,1085481873164558512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575820 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x372c50a8b5d0071 0x23c0db82250456 0x2fc7698b3b1a5e 0xec002800702a2) (w 0x290481b80a301b2 0x2e6444440398012 0x17a01dc6cd11b2 0x640fb854b0a7a)) (q (w 0x2f3405c83b10332 0xc3c0aa8ab50b12 0x3481b80d9052e 0x28c52080390252) (w 0x6405f82188033 0x73200cc0a31482 0x23c210891d0696 0x24547768297125e))) (q (q (w 0x3bec0128913001a 0x56c0948147002e 0x417201cc129113e 0x175400e405f801a) (w 0x1b9c19589a713c6 0xbac00b870f1762 0x23f402f87031bc6 0x7600c85a305c2)) (q (w 0x72039c5a30031 0x1444f1401d8012 0x242c37384a280ef 0x7400b805f0e0a) (w 0x57430a4083887e 0x4c435e847f176e 0x1e645388a0717e2 0x2163d387af0ec6)))) (q (q (q (w 0x124c543836f17e1 0xf5402b82630f06 0x106c20e80851466 0x21ac530809d0132) (w 0x26dc4d38a1d1e1a 0xaec2d588df1386 0x2ec448586e70656 0x5c00e80190252)) (q (w 0x378c041805f11fa 0xa5a041c08f00af 0xc9c131408580ae 0x123c59083010926) (w 0x36d454284dc810f 0x254c49880fd01f6 0x2a1c26e408b801a 0x78c3ea87650206))) (q (q (w 0x254c1a189310116 0x3f84043408b801a 0xbd421284230116 0x2144b286730baa) (w 0x254c18888c90096 0x257403589550686 0x231c4ab895f12b6 0x64024800d1262)) (q (w 0x7402b8083002e 0x18fc580406b8072 0x22e19584eb0c76 0x23634b8e411015) (w 0x2a040f380fd0b85 0x27424084930ec6 0x98c6818a190202 0x10a4046863b0c96))))) (q (q (q (q (w 0x19cc2ea83e30856 0x24e419582971296 0x250c4a289411276 0x5c00688c3127a) (w 0x14b4540855a811b 0x6343d386c90a66 0x32142108cbf0096 0x27ac40b90091352)) (q (w 0x15946da40999372 0x1d9423c8ac70ba2 0x4c461d81e30a66 0x9f439c8bf310ea) (w 0x21c33a82790c76 0x23cc025808b09d6 0x12e19582bb13ae 0xf143c782930291))) (q (q (w 0xd9c09780fb0796 0x1e9c2048a071466 0x1e2450c8a870e7e 0x106c20e804b0f06) (w 0x32944eb89b114c2 0xcac00c80490252 0x268a025c0170576 0x144210862d0d92)) (q (w 0x12400680f50096 0xc4400b832b0032 0x12c4e180768097 0xc4404c82bb01ce) (w 0x5c281832b010a 0x1ac04680190092 0xe400e80570106 0x1de21081cc8097)))) (q (q (q (w 0x26ac266829713e2 0x23402589bb2072 0x7400b808300d6 0xa5c45d404b80ae) (w 0x22d445588b300a2 0x12c45088ad1146 0x5c00e800d00ae 0x12e07a88d8803b)) (q (w 0x7600480730039 0x4ec0c582ff1909 0x26dc4d385d50492 0x17c21086e7143a) (w 0x5c38788fd0086 0x2b541ba81248087 0x1be43e78f130832 0xc4c6328a610dfa))) (q (q (w 0x211c18e86a31f6a 0x3fa4069853d0d06 0x269c15d81bf0b3a 0x1b9c4858a1d12b6) (w 0x12400688fd0e0a 0x7400b80c50072 0x38a02bc0430032 0x1464044809f0082)) (q (w 0x1f3c0df853d09a2 0x25044f189b712b6 0x12400680e50dce 0x5c06280190072) (w 0x1da020c057003a 0x28744db89a70576 0x1b9c485894113c6 0x10c02b804100be)))))) (q (q (q (q (q (w 0x10e1708041802e 0x20dc23387e9076d 0x23140df853d0626 0x24ec4a589390622) (w 0x34461893d1262 0x31414b808f0092 0x640218041002e 0x214202bc039003a)) (q (w 0x2a344f58fe90626 0x20e2035c9651362 0x254c46483131f2e 0x6fc29e806b12aa) (w 0x31404780570622 0x7402082970086 0x5c00c80390092 0x24c3c04077801a))) (q (q (w 0xc4c265883f063a 0x26a446a904f0576 0x13da041c53d0922 0x1462042c8170626) (w 0x333c044831d215a 0x14f404282bb1716 0x11343bc40858842 0x1ec189826b0b56)) (q (w 0x63419988d50106 0x1dc210808502ee 0xc440df853d00d6 0x10c047830900ae) (w 0xe4024800d052e 0x7400b80c50032 0x10e6f180418082 0x2243c0405785c2)))) (q (q (q (w 0x135441785190652 0x6fc11787b90626 0x3ddc1b380a50622 0x23c21088a90316) (w 0xaec02182971176 0xe402480571166 0x6400e8017018a 0x22ac00688a31142)) (q (w 0x2400c85a30082 0x1645118028803b 0x55401780890166 0x2ec44db895b0656) (w 0x7400b800d0dce 0xa600c8ef90092 0xa5c497403985c2 0x24a449380510083))) (q (q (w 0x24544898921123e 0xa400b8129001a 0x34ec44040438072 0x20e45e683f302ee) (w 0x31c18781550b12 0x25544b2808f12a6 0x34498895f12ba 0x12400e80170252)) (q (w 0xe402182970032 0x17541f140518052 0x3945258939038a 0x24ec4a588c50172) (w 0x12400e8017001a 0xe402182970032 0x184414f40578052 0x10145388799103a))))) (q (q (q (q (w 0x7141b387ed15f2 0x292c21d81770332 0x7405c805102aa 0xa5c02b804b01ca) (w 0x10c02480390052 0x18400680170032 0x5c01480430092 0x3dea014c01d0032)) (q (w 0x323c14c831f0316 0x3be4047891d0122 0xc9449784211242 0x244c48f81471df6) (w 0x5c094800d122a 0x1aa41058dd48073 0x134c33f853d0566 0x3a5c01780b3037e))) (q (q (w 0xb840248017001a 0xe40148019003a 0x1884082811a8087 0x42408980d304a2) (w 0x7d407480b303fa 0x1674017815f0876 0x5c00681550b56 0x7414b80190092)) (q (w 0x942025c0290072 0x280c0df85130be2 0x36ec74b81f50166 0x5542d5802f18fe) (w 0x740248017001a 0xe425680e50032 0xec200bc0430096 0x3a5c2c481bf0a7a)))) (q (q (q (w 0x5c0248155061e 0x6400e80290072 0x5e00480730252 0x245444f808f0005) (w 0x2454053889e8007 0x6600b8129001a 0x5c006807f1bc5 0xa00cc05f0032)) (q (w 0xe00b8129001a 0x254a00ec01905c1 0x5c4a8834306e6 0x18e42bd4029801a) (w 0x23c4a985d5032a 0xa2c4ad829712ca 0x257c4a8895512ba 0x74006807f1262))) (q (q (w 0xe00c8003002e 0x108475e808f0379 0x22ac45982971176 0x228445188a7116a) (w 0x5c00e800d0006 0x6c07740038032 0x5c094892f0056 0x2fac11140198006)) (q (w 0x1fb464181770796 0x38cc3f48a710f62 0x1b9c4a089e30842 0x5c68e854d0a2e) (w 0x554091870300be 0x33ca00ecef90006 0x131c08a8a4b0112 0x55468e89a70ac6))))))) (q (q (q (q (q (q (w 0x111463f82228057 0xac485402f82aa 0x2c439685170dce 0xbc2b181151496) (w 0x5c00e8d1d0a9a 0x3be400181550246 0x13ec0178562803b 0xae00b812302aa)) (q (w 0xc77c801d08b6 0xac11a8f04803b 0xc00e8129123e 0x38cc56a8110803b) (w 0x5dc50c819d060a 0x292c2f98279004e 0x145c4a084fb006e 0x5c011815f02de))) (q (q (w 0xbe19586e702aa 0x3457c8107142d 0xbc02f40398656 0x2ec40018ef9003a) (w 0x5a46dd401d85d6 0x5c0a781890472 0x4a4006891502aa 0x292c0b48232805f)) (q (w 0x5c00e814f0312 0xc094800d122a 0x1f7c5408f688087 0x1f4468e8ddf0ac2) (w 0x220402189531846 0x53c0c48a4b005e 0x2544498800302aa 0x4a40068915002e)))) (q (q (q (w 0xa5c00c402f803a 0x5a200cc01d05c2 0x9fc1014043817a 0x55468e8aaf0ac2) (w 0x1f7c54080430097 0x252c49c85d51bbe 0x1461878017126e 0x29c40258ddf1319)) (q (w 0x5dc57c87ed0fb2 0x2abc1018239038a 0x15e0aa8017001a 0xd9c21083cb162d) (w 0x13d412081a502ee 0x14402b8005043a 0xbc187808f052e 0xc00e80191d2e))) (q (q (w 0x247465f80408033 0x244c715808f0656 0x5c094800d122a 0xef4170895c805f) (w 0x24c44a8808f12a6 0x7400c8017001a 0x263465f899e8083 0x269a028c017126e)) (q (w 0x16401a87e9016a 0x1cb40d18051012e 0x23c14b80390822 0xbc0aa80410656) (w 0x6400e8003001a 0x741704019802e 0x2a04002804a805f 0x184c1e587df034a))))) (q (q (q (q (w 0x1052002c5d50886 0x292c44881772026 0x1439680b10822 0xa5c26389f10842) (w 0x25fc0aa808f1356 0x344af899908b6 0x4a44948003128a 0xbc4f28017003a)) (q (w 0x203c65f40058032 0x344af80170e5a 0x160028019128a 0x1fb468e87d918a5) (w 0x224452581831846 0x175400284111b82 0x10840aa845b1356 0x24a4001829713e2))) (q (q (w 0x251400b801d0252 0x23c006801912be 0x104409a4005803a 0xf943938c0f1112) (w 0xa5c4e082e11372 0x24ec04789bb1342 0xc00b800d12aa 0x740948005123e)) (q (w 0xa002c5a30007 0x54402a4019808a 0xbe0608002803b 0xa2000c5a30001) (w 0x254441c895d012a 0xa600b800d1146 0x90a01ac019011d 0x91c10d836102a2)))) (q (q (q (w 0x6dc10e40398456 0x3da020ce9706c2 0xa5c05b404b9a96 0x46402082030096) (w 0x3a5c0f7803905c2 0xe346048155061e 0x345209081202a 0xbc00c8003002e)) (q (w 0x36ea002c005006a 0x20940014019843a 0x24c407888a2806b 0x13ea01cc017001a) (w 0x8c0138563006e 0x36c2025c01702aa 0x1694202810b0832 0x117c3d3879903a6))) (q (q (w 0x5dc1b383770906 0x7cc0b08d1b0796 0xc1158553149e 0x3640aa8c09002e) (w 0xe34195802f006a 0x1460069015000a 0x13e371804f109d 0x25c2028b6f1521)) (q (w 0x1e640278847175a 0x185c79287a71432 0x23c195871b00a2 0xe346048155061e) (w 0x3406c9081202a 0xbc00280170006 0x3a5c00185a3006a 0x3f12001c035005e)))))) (q (q (q (q (q (w 0x29a46468e6f00c6 0x88401d400587da 0x37c0dd843307e6 0x7ec4828005081e) (w 0x6940b7827a800b 0x6641f68141191a 0x92c3668e630a62 0x940fd800d000a)) (q (w 0x2400140058252 0x5c00680a68007 0xa416d816a805f 0x11dc03283430476) (w 0xb842ce808f03c2 0x24544aa895b0dce 0x5c094800d12a2 0x30401780030146))) (q (q (w 0x3429f895a8053 0x1b44a94035805e 0xa5c4b280350072 0xbc4ad89550dce) (w 0xa6060800d0052 0x110456081651a69 0x1f7c1ea83d1067a 0x110c65f82d50fd2)) (q (w 0x60410984210c26 0xcc6f880651152 0x23c23b88050612 0x1b9c17082970b3a) (w 0x22b444c88a10d26 0x5c453800d1146 0xc2d588551162 0xa40518129113e)))) (q (q (q (w 0xbc2d188aa805f 0x2152017c0290146 0xa428240338b56 0x108418f8a16806b) (w 0xc7433883f68073 0x35346428723105e 0x1fa43f087b11532 0x2441ea8039023e)) (q (w 0x37c421088ad1132 0x167445d80351152 0x228445586e7052e 0x5c453800d1146) (w 0xa401780331162 0x28c2d180030146 0x398c01540298012 0x2952017c0291df2))) (q (q (w 0x6a425b855d0dfa 0x15340098a4b0256 0x6b40cb8beb0ade 0x5c0aa802b1a3a) (w 0x43c77c801d0136 0xbc11380d90006 0x5540af402f8052 0xa477c8017047e)) (q (w 0x6740254033805e 0xcc0a8816f03f2 0x5c0178ef9047e 0x454104402f8052) (w 0x340aa802b1a3a 0xbc77c801d002e 0x7602281b10052 0x5bc5aa85cb1495))))) (q (q (q (q (w 0x554011815f09f6 0x3be400e80170096 0x8e047801d8052 0xd82015c01d052d) (w 0x55400e82390086 0x2f2c4d3402f8052 0x26ba019c6e313c6 0xcc42789f71fa6)) (q (w 0x405400b90810056 0xbc00d8c09001a 0x740148023061e 0x111c3f6402f9482) (w 0xcc4fb89af00fa 0x3fec01786170056 0x8c80a8c0902aa 0xbe0148a41001a))) (q (q (w 0x2a64371803d1119 0x1e9c3d48eb30f32 0x1fb464181eb0fb2 0xea40bb83cb063a) (w 0x33c1018671026e 0xc3c08c804103da 0x4054604861702aa 0x187414b85ff001a)) (q (w 0xb8400b803f0456 0xbc011801d0052 0x3dc0d98a410006 0x8ac30b82970bfe) (w 0xc3c38d8023007e 0x46484090151812 0x34520802f05c2 0x740148003002e)))) (q (q (q (w 0x131c2ea81c2805f 0x24e44a1894b106e 0x21040c989b88067 0x4e201ac98f1382) (w 0x225c4d8811d0b02 0x254405589528073 0xee00b800d1262 0x223a017c009005d)) (q (w 0xc7414c832f00e2 0x6442218cbf0112 0x62c00d88350a52 0x131c49785d50842) (w 0xa41708927052e 0x244c0068915003a 0x5c48d80251242 0x4a4011891d123e))) (q (q (w 0xa5c00d8fd4807b 0x3448a801d0052 0x247c00b891b1226 0xf40948023123a) (w 0xfe00e82e0807b 0x70430980cd1069 0x1d843ef80ed08ba 0x2a041588efb0f62)) (q (w 0x131c6f681390fb6 0x175c0c1803f124e 0x21f420f8023123a 0xa4001891f007a) (w 0x94489800d122a 0x209409480171236 0x1940bb8020804b 0x5542ce818903f2)))))))) (q (q (q (q (q (q (w 0x78423b8953061e 0x257400b8951011e 0x94017802905c2 0x860068003003a) (w 0x255401080230075 0x1400e82e1001a 0x8f2010c02f0052 0x162400c80bd01e6)) (q (w 0x9401482e10252 0x8e40a78019803a 0x9400e801702aa 0x6c019403b8052) (w 0x8c00282e1052e 0x24ec00e802f0052 0xf601d8017126e 0x263441e8329191d))) (q (q (w 0xec01581cf000a 0xbc01482e10046 0x8401e8017003a 0xd9c0b08a4a807f) (w 0x62c19a8f7702ee 0x3f04424883f098e 0x2122020c42102aa 0x10415d89a91fa6)) (q (w 0xb840e7803f0083 0xf40108005003a 0x6c01180170056 0xbc01d80250052) (w 0x74170801b006a 0xf4010802f000a 0xa400b803b0056 0x33c102800e8037)))) (q (q (q (w 0x741878018801f 0xb84184800f004a 0xa4012802f003a 0x5dc5db400f8006) (w 0x370468e8a4b0ac2 0x24dc49c8033005a 0xac0a28af9000a 0x5c170801b0046)) (q (w 0xa40aa801d061e 0x66017800f004a 0x26344cb818b1a0d 0xf1a019c885133e) (w 0x9cc07582ab040e 0x2abc21d8a4b00ba 0x1040168dc105b6 0x16ac00c80330072))) (q (q (w 0x140aa859d061e 0x3c0a283090042 0x6c011802b002e 0x94017802905c2) (w 0xbc2d18003003a 0x36c02688a48007 0x253c0948919002e 0x3a5c001896f001a)) (q (w 0x1600181291232 0x6002800d0001 0x2c0008dbb1149 0x4a448c80150022) (w 0xe1d980018006 0x2002c7070001 0x104c000400b8e22 0x3e0d78000801b))))) (q (q (q (q (w 0x2008c1ab0001 0x1c4c0004015834e 0x662068000802f 0x200dc2c70001) (w 0x914000401d825a 0x8e76080008043 0x2012c0670001 0x129c000402983e2)) (q (w 0xb607f80008057 0x2017c2150001 0x3bc4000403380ea 0xe610f8000806b) (w 0x201dc14d0001 0x3be400140019db2 0xfac034802c807b 0x3e7c2b88b54807f))) (q (q (w 0x82020c0070a82 0xcc27a8041022e 0x10b472f845c8043 0xe400e8023063a) (w 0x1241f081ad1f8a 0x7c4ad800513c6 0x8e0708024803b 0x8c423833b0279)) (q (w 0x256c2ea801d1e26 0x1b9c48589a713c6 0x14005803f003e 0x14f40d4401d8056) (w 0x14f46a040238922 0x963e780bb037e 0x6b40df80231e25 0x8c02480248047)))) (q (q (q (w 0x2401f801d0dce 0xbac00b803d006a 0x2a0435c85c0803b 0x377c22b87df0b06) (w 0x256c26385d51d7a 0x145c48589a713c6 0x7c01580050dce 0xf4005801d002e)) (q (w 0x20419c85008047 0x6fc00985510d0e 0xbc27187cf035a 0x278c1dd884700a6) (w 0x242c01088b1134e 0x8c00286e70a2e 0xd4005803f002e 0x24175801d007a))) (q (q (w 0x742009c03b0006 0x168c01a401d89aa 0x11bc18340138026 0x8e00f905c8043) (w 0x963b686a100b1 0xc7c191811f0755 0x2ca422e402b8572 0x1f7c015402f88be)) (q (w 0xaf4183402b8f4e 0x4cc3bf83af050e 0x1dcc14380208067 0x3322010c323199a) (w 0x1fa43d8802107a2 0x4cc19180330572 0x1d8c0f28fbb01f2 0xac50c80a10056)))))) (q (q (q (q (w 0x3543d3802e8043 0x8401287e90572 0x278c4db85ab10d6 0x242c37388df1386) (w 0x145c00583ad0142 0x4c00285a30046 0x2e6f180d91df2 0xb40a4826d0a19)) (q (w 0xedc4db40218796 0x278c3d78a710b46 0x940108a32804b 0x269c011800513ba) (w 0x4c01487cf01ca 0x2c77c80490dce 0x962a588fe8043 0x1634037801d049d))) (q (q (w 0x10ec446801900f2 0xff4097817702fe 0x9442383291856 0x6c07289a7003e) (w 0x6e02480290f9e 0x642c685a3049d 0x4bc0bf843b111a 0x211c1948c2b07fa)) (q (w 0x6c031805b0152 0xf841f68f13008e 0x269c00f83cb07d6 0x4c01487cf01ca) (w 0x9b42b640198092 0x6e01681d50292 0x2240498025108d 0xfb400c8f13008e)))) (q (q (q (w 0x1400d83eb07c2 0xa43e785a70042 0x12400986e70046 0x378c06c8ef90016) (w 0xc401340058012 0x158a003c00702a2 0x14009802902aa 0x5c0038ef9002e)) (q (w 0x12003c0051df2 0x4a004cef902aa 0x245e680010876 0x113c0038ef9000a) (w 0x600280071df2 0x9c01b800d0791 0xeb40088589001e 0x40028155002a))) (w 0xa000c0031df2 0x89790dce 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  intro h55 h59 h61 h95 h107 h108 h111 h115 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575820 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,Z780,Z1455,Z2376⟩,⟨⟨Z289,Z3946,Z289,Z289⟩,Z935,(R u34 Z1720 34),Z2783⟩,⟨⟨(R u1 Z424 1),Z4024,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1151 u31 31) u55 55),Z1955,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z625,Z4097,Z625,Z625⟩,Z1282,(R u108 (R u98 Z2145 98) 108),Z3536⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,Z796,Z1504,Z2512⟩,⟨⟨Z320,Z3965,Z320,Z320⟩,(R u82 Z999 82),(R Z1768 u43 43),Z2904⟩,⟨⟨Z475,Z4042,Z475,Z475⟩,Z1185,Z2013,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z651,Z4124,Z651,Z651⟩,(R u82 Z1325 82),(R u108 (R u107 Z2254 107) 108),Z3596⟩⟩,⟨⟨⟨Z172,Z3909,Z172,Z172⟩,Z819,Z1539,(R u59 Z2614 59)⟩,⟨⟨Z345,Z3984,Z345,Z345⟩,Z1051,(R u98 Z1841 98),Z2948⟩,⟨⟨Z544,(R Z4059 u115 115),Z544,Z544⟩,Z1211,Z2042,Z3339⟩,⟨⟨Z695,Z4140,Z695,Z695⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3670⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3927,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 (R u65 Z866 65) 82),Z1646,Z2719⟩,⟨⟨Z395,(R Z4006 u115 115),Z395,Z395⟩,(R u18 Z1093 18),Z1903,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R Z591 u44 44),Z4076,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1230,Z2064,Z3458⟩,⟨⟨Z735,(R Z4156 u115 115),Z735,Z735⟩,Z1424,Z2342,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,Z784,(R (R Z1473 u31 31) u61 61),Z2381⟩,⟨⟨Z300,Z3952,Z300,Z300⟩,Z948,(R u98 Z1732 98),Z2799⟩,⟨⟨(R u65 Z440 65),Z4029,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1156,(R (R Z1983 u47 47) u55 55),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z632,Z4101,Z632,Z632⟩,Z1288,(R u108 (R u98 Z2158 98) 108),Z3542⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,Z806,Z1513,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z330,Z3971,Z330,Z330⟩,(R u82 Z1009 82),(R u107 Z1790 107),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z498,Z4046,Z498,Z498⟩,Z1190,Z2020,(R Z3229 u128 128)⟩,⟨⟨Z657,Z4128,Z657,Z657⟩,(R u82 Z1332 82),(R u108 (R u107 Z2258 107) 108),Z3615⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3913,(R Z193 u66 66),(R Z193 u66 66)⟩,Z823,Z1545,Z2653⟩,⟨⟨Z349,Z3988,Z349,Z349⟩,Z1063,Z1872,Z2966⟩,⟨⟨(R u107 Z548 107),Z4063,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1215,Z2046,Z3357⟩,⟨⟨Z703,Z4144,Z703,Z703⟩,(R (R Z1393 u95 95) u123 123),(R u125 Z2308 125),Z3686⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3933,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z903 82),(R (R Z1655 u95 95) u128 128),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z401,Z4010,Z401,Z401⟩,(R u82 Z1107 82),(R u34 Z1916 34),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u108 Z601 108),Z4083,(R u108 Z601 108),(R u108 Z601 108)⟩,Z1236,(R Z2088 u43 43),Z3464⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4160,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1428,Z2356,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,Z788,(R u125 Z1491 125),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,⟨⟨Z307,Z3957,Z307,Z307⟩,(R Z967 u115 115),(R u98 Z1739 98),Z2805⟩,⟨⟨(R u65 Z447 65),Z4033,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1176 u95 95),Z1991,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z638,Z4106,Z638,Z638⟩,(R u18 Z1297 18),(R u108 (R u107 Z2198 107) 108),Z3559⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3899,(R u65 Z127 65),(R u65 Z127 65)⟩,Z810,Z1527,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z334,(R Z3975 u115 115),Z334,Z334⟩,Z1023,(R u108 (R u98 Z1827 98) 108),(R u59 Z2914 59)⟩,⟨⟨Z513,Z4050,Z513,Z513⟩,Z1197,Z2027,Z3321⟩,⟨⟨Z665,Z4132,Z665,Z665⟩,(R u59 Z1350 59),(R u108 Z2265 108),Z3619⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3917,(R u1 Z205 1),(R u1 Z205 1)⟩,Z829,Z1550,Z2690⟩,⟨⟨Z378,Z3994,Z378,Z378⟩,Z1072,Z1880,Z2992⟩,⟨⟨Z555,Z4067,Z555,Z555⟩,Z1222,Z2053,Z3424⟩,⟨⟨Z714,Z4148,Z714,Z714⟩,Z1406,Z2330,Z3706⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3937,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z910 82),(R u34 (R u1 Z1663 1) 34),Z2753⟩,⟨⟨Z405,Z4014,Z405,Z405⟩,(R u82 Z1114 82),(R u98 Z1937 98),(R u59 Z3073 59)⟩,⟨⟨(R u108 Z610 108),Z4088,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1259,Z2100,Z3489⟩,⟨⟨(R Z772 u111 111),Z4164,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1433,Z2364,Z3801⟩⟩⟩,⟨⟨⟨⟨Z88,Z3866,Z88,Z88⟩,Z792,Z1500,(R u108 Z2472 108)⟩,⟨⟨Z314,Z3961,Z314,Z314⟩,(R u18 Z981 18),Z1746,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z455,Z4037,Z455,Z455⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2008 u111 111) u119 119),Z3196⟩,⟨⟨Z646,Z4110,Z646,Z646⟩,(R u82 Z1316 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3589⟩⟩,⟨⟨⟨Z139,Z3903,Z139,Z139⟩,Z814,Z1532,(R u59 Z2602 59)⟩,⟨⟨Z341,Z3979,Z341,Z341⟩,Z1037,(R u98 Z1837 98),(R u59 Z2926 59)⟩,⟨⟨Z539,Z4055,Z539,Z539⟩,Z1201,Z2031,Z3328⟩,⟨⟨Z670,Z4136,Z670,Z670⟩,Z1369,(R u108 Z2269 108),Z3639⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3922,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 (R u1 Z840 1) 18),(R (R Z1628 u31 31) u64 64),(R Z2697 u115 115)⟩,⟨⟨Z387,Z4000,Z387,Z387⟩,(R u18 Z1081 18),Z1893,Z3004⟩,⟨⟨Z565,Z4072,Z565,Z565⟩,Z1226,Z2057,Z3439⟩,⟨⟨Z721,Z4152,Z721,Z721⟩,Z1413,Z2335,Z3739⟩⟩,⟨⟨⟨Z281,Z3942,Z281,Z281⟩,Z917,(R u98 (R u65 Z1689 65) 98),Z2762⟩,⟨⟨(R u1 Z417 1),Z4018,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1121 82),(R u98 Z1944 98),(R u108 Z3111 108)⟩,⟨⟨Z619,(R Z4092 u115 115),Z619,Z619⟩,Z1271,Z2115,Z3498⟩,⟨(R (R Z776 u95 95) u111 111),Z1442,Z2370,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3827,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z781,(R (R Z1469 u31 31) u61 61),Z2378⟩,⟨⟨Z293,Z3948,Z293,Z293⟩,Z936,(R u34 (R Z1729 u2 2) 34),Z2793⟩,⟨⟨(R u1 Z426 1),Z4025,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1153 u31 31) u55 55),Z1958,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z628,Z4098,Z628,Z628⟩,Z1285,(R u98 Z2148 98),Z3538⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R u1 Z102 1),(R u1 Z102 1)⟩,Z797,Z1507,(R Z2537 u115 115)⟩,⟨⟨Z323,Z3966,Z323,Z323⟩,(R u82 Z1000 82),(R Z1770 u43 43),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z486,Z4043,Z486,Z486⟩,Z1187,Z2016,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z652,Z4125,Z652,Z652⟩,(R u82 Z1328 82),(R u108 (R u107 Z2255 107) 108),Z3602⟩⟩,⟨⟨⟨Z184,Z3910,Z184,Z184⟩,Z820,Z1540,(R Z2617 u55 55)⟩,⟨⟨Z346,Z3985,Z346,Z346⟩,Z1052,Z1852,(R u125 Z2957 125)⟩,⟨⟨(R u107 Z545 107),Z4060,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1212,Z2043,Z3341⟩,⟨⟨Z700,(R Z4141 u115 115),Z700,Z700⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3680⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3928,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 (R Z900 u2 2) 18),Z1649,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z398,Z4007,Z398,Z398⟩,(R u18 Z1094 18),Z1904,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z593,Z4077,Z593,Z593⟩,Z1231,Z2070,Z3460⟩,⟨⟨(R (R Z747 u31 31) u47 47),(R Z4157 u115 115),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1425,Z2343,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,Z785,Z1478,Z2435⟩,⟨⟨Z302,Z3954,Z302,Z302⟩,Z951,(R u98 Z1735 98),Z2801⟩,⟨⟨(R u65 Z441 65),Z4030,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1158,(R (R Z1984 u47 47) u55 55),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z633,Z4102,Z633,Z633⟩,(R u18 Z1290 18),(R u98 Z2160 98),Z3543⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3895,(R u65 Z118 65),(R u65 Z118 65)⟩,Z807,Z1515,(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z331,Z3972,Z331,Z331⟩,(R u82 Z1010 82),(R Z1795 u115 115),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z507 u66 66),Z4047,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1191,Z2021,Z3317⟩,⟨⟨Z658,Z4129,Z658,Z658⟩,Z1337,(R u108 (R u107 Z2259 107) 108),Z3616⟩⟩,⟨⟨⟨Z194,Z3914,Z194,Z194⟩,Z825,Z1546,Z2654⟩,⟨⟨Z353,Z3991,Z353,Z353⟩,Z1064,Z1874,Z2977⟩,⟨⟨Z550,Z4064,Z550,Z550⟩,Z1216,Z2047,Z3375⟩,⟨⟨Z710,Z4145,Z710,Z710⟩,Z1394,(R u125 Z2321 125),Z3697⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3934 u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z906 82),(R (R Z1656 u95 95) u128 128),(R u125 Z2734 125)⟩,⟨⟨Z402,Z4011,Z402,Z402⟩,(R u82 Z1108 82),(R u34 Z1924 34),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R u108 Z604 108),Z4084,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1247,(R u107 Z2091 107),Z3465⟩,⟨⟨Z752,Z4161,Z752,Z752⟩,Z1429,Z2357,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3857,(R u65 Z31 65),(R u65 Z31 65)⟩,Z789,(R u125 Z1492 125),(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z308,Z3958,Z308,Z308⟩,Z970,(R u98 Z1740 98),Z2859⟩,⟨⟨(R u65 Z449 65),Z4034,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1177 u95 95) u119 119),Z1997,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z639,Z4107,Z639,Z639⟩,(R u18 Z1299 18),(R u108 (R u107 Z2200 107) 108),Z3560⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3900,(R u65 Z128 65),(R u65 Z128 65)⟩,Z811,Z1528,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z335,Z3976,Z335,Z335⟩,Z1025,(R u98 Z1828 98),(R u59 Z2915 59)⟩,⟨⟨Z517,Z4051,Z517,Z517⟩,Z1198,Z2028,Z3323⟩,⟨⟨Z667,Z4133,Z667,Z667⟩,(R u59 Z1351 59),(R u108 Z2266 108),Z3620⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3918,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 (R u1 Z833 1) 18),Z1551,Z2691⟩,⟨⟨Z380,Z3997,Z380,Z380⟩,Z1074,Z1881,Z2994⟩,⟨⟨(R u107 Z556 107),Z4069,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1223,Z2054,Z3427⟩,⟨⟨Z718,Z4149,Z718,Z718⟩,Z1407,Z2331,Z3733⟩⟩,⟨⟨⟨Z275,Z3938,Z275,Z275⟩,(R u82 Z912 82),(R u34 (R u1 Z1666 1) 34),Z2755⟩,⟨⟨Z406,Z4015,Z406,Z406⟩,(R u82 Z1115 82),(R u98 Z1938 98),(R u59 Z3075 59)⟩,⟨⟨(R u108 Z611 108),Z4089,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1262,(R u107 Z2102 107),Z3493⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z4165,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,Z1437,Z2367,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,Z793,Z1501,(R u108 Z2474 108)⟩,⟨⟨Z315,Z3962,Z315,Z315⟩,(R u18 Z984 18),Z1752,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z460,Z4038,Z460,Z460⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2009 u111 111) u119 119),Z3197⟩,⟨⟨Z647,Z4111,Z647,Z647⟩,(R u82 Z1319 82),(R u108 (R u107 Z2250 107) 108),Z3591⟩⟩,⟨⟨⟨Z146,Z3905,Z146,Z146⟩,Z815,Z1534,(R u59 Z2603 59)⟩,⟨⟨Z342,Z3980,Z342,Z342⟩,Z1038,(R u98 Z1838 98),(R u59 Z2927 59)⟩,⟨⟨Z541,Z4056,Z541,Z541⟩,Z1202,Z2039,Z3331⟩,⟨⟨Z671,Z4137,Z671,Z671⟩,Z1370,(R u108 Z2275 108),Z3641⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3923,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 (R u65 Z859 65) 82),(R (R Z1629 u31 31) u64 64),Z2700⟩,⟨⟨Z388,Z4003,Z388,Z388⟩,(R u18 Z1082 18),Z1894,Z3015⟩,⟨⟨(R Z587 u44 44),(R Z4073 u115 115),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1227,Z2058,Z3445⟩,⟨⟨Z722,(R Z4153 u115 115),Z722,Z722⟩,Z1418,Z2337,Z3741⟩⟩,⟨⟨⟨Z282,Z3943,Z282,Z282⟩,Z922,(R u98 (R u65 Z1692 65) 98),Z2779⟩,⟨⟨(R u1 Z420 1),Z4019,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1126,(R u98 Z1948 98),(R u108 Z3113 108)⟩,⟨⟨Z620,Z4094,Z620,Z620⟩,Z1273,Z2117,Z3500⟩,⟨Z777,Z1444,Z2371,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,Z782,(R (R Z1470 u31 31) u61 61),Z2379⟩,⟨⟨(R Z296 u66 66),Z3949,(R Z296 u66 66),(R Z296 u66 66)⟩,Z938,(R u98 Z1730 98),Z2794⟩,⟨⟨(R u65 Z434 65),Z4027,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z1979 u47 47) u55 55),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z630,Z4099,Z630,Z630⟩,Z1286,(R u108 (R u98 Z2154 98) 108),Z3539⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R u1 Z103 1),(R u1 Z103 1)⟩,Z804,Z1509,(R Z2538 u115 115)⟩,⟨⟨Z328,Z3968,Z328,Z328⟩,(R u82 Z1007 82),(R u107 Z1777 107),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z491,(R Z4044 u115 115),Z491,Z491⟩,Z1188,Z2018,(R u125 Z3210 125)⟩,⟨⟨Z653,Z4126,Z653,Z653⟩,(R u82 Z1329 82),(R u108 (R u107 Z2256 107) 108),Z3613⟩⟩,⟨⟨⟨Z185,Z3911,Z185,Z185⟩,Z821,Z1541,Z2647⟩,⟨⟨Z347,Z3986,Z347,Z347⟩,Z1053,Z1860,(R Z2962 u123 123)⟩,⟨⟨Z546,Z4061,Z546,Z546⟩,Z1213,Z2044,Z3351⟩,⟨⟨Z701,(R Z4142 u115 115),Z701,Z701⟩,(R Z1391 u123 123),(R (R Z2300 u47 47) u61 61),Z3682⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3930,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z901 82),(R Z1653 u95 95),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z399,Z4008,Z399,Z399⟩,(R u18 Z1095 18),Z1905,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u108 Z598 108),Z4078,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1234,Z2071,Z3462⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4158,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1426,Z2344,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,Z786,(R u125 Z1480 125),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨⟨Z304,(R Z3955 u115 115),Z304,Z304⟩,Z960,(R u98 Z1736 98),Z2802⟩,⟨⟨(R u65 Z443 65),Z4031,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1161,Z1985,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z634,Z4104,Z634,Z634⟩,(R u18 Z1293 18),(R u98 Z2161 98),Z3546⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3896,(R u65 Z125 65),(R u65 Z125 65)⟩,Z808,Z1516,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z332,Z3973,Z332,Z332⟩,(R u82 Z1011 82),(R u34 Z1803 34),(R Z2911 u128 128)⟩,⟨⟨(R Z509 u66 66),Z4048,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1192,Z2025,Z3318⟩,⟨⟨Z659,Z4130,Z659,Z659⟩,Z1341,(R u108 Z2261 108),Z3617⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3915,(R u1 Z199 1),(R u1 Z199 1)⟩,Z826,Z1548,Z2664⟩,⟨⟨Z369,Z3992,Z369,Z369⟩,Z1065,Z1875,Z2978⟩,⟨⟨(R u107 Z551 107),Z4065,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1217,Z2051,Z3385⟩,⟨⟨Z711,Z4146,Z711,Z711⟩,Z1400,(R Z2324 u111 111),Z3703⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3935,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z907 82),(R (R Z1657 u95 95) u128 128),(R u125 Z2735 125)⟩,⟨⟨Z403,Z4012,Z403,Z403⟩,(R u82 Z1109 82),(R u98 Z1932 98),(R u59 (R Z3042 u43 43) 59)⟩,⟨⟨Z605,Z4085,Z605,Z605⟩,Z1248,(R u107 Z2093 107),Z3467⟩,⟨⟨Z755,Z4162,Z755,Z755⟩,Z1430,Z2359,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,Z790,(R u125 Z1493 125),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,⟨⟨Z309,Z3959,Z309,Z309⟩,(R u18 Z971 18),(R u98 Z1742 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4035,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1178 u119 119),(R (R Z2005 u111 111) u119 119),(R u125 Z3175 125)⟩,⟨⟨Z643,(R Z4108 u115 115),Z643,Z643⟩,(R u18 Z1303 18),(R u108 (R u107 Z2205 107) 108),Z3561⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3901,(R u65 Z129 65),(R u65 Z129 65)⟩,Z812,Z1529,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z336,Z3977,Z336,Z336⟩,Z1027,(R u98 Z1829 98),(R u59 Z2916 59)⟩,⟨⟨Z518,Z4052,Z518,Z518⟩,Z1199,Z2029,Z3325⟩,⟨⟨Z668,Z4134,Z668,Z668⟩,(R u59 Z1356 59),(R u108 Z2267 108),Z3632⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3919,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 (R u1 Z836 1) 18),Z1606,Z2693⟩,⟨⟨Z381,Z3998,Z381,Z381⟩,Z1076,Z1882,Z2995⟩,⟨⟨(R u107 Z557 107),Z4070,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1224,Z2055,Z3432⟩,⟨⟨Z719,Z4150,Z719,Z719⟩,Z1411,Z2332,Z3735⟩⟩,⟨⟨⟨Z276,Z3939,Z276,Z276⟩,(R u82 Z914 82),(R u34 (R u1 Z1668 1) 34),Z2756⟩,⟨⟨(R u1 Z411 1),Z4016,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1119 82),(R u98 Z1942 98),(R u59 Z3080 59)⟩,⟨⟨Z612,Z4090,Z612,Z612⟩,Z1264,(R u107 Z2103 107),Z3495⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4166,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,Z1438,Z2368,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,Z794,Z1502,(R u108 Z2479 108)⟩,⟨⟨Z317,Z3963,Z317,Z317⟩,(R u82 Z997 82),Z1753,Z2898⟩,⟨⟨Z463,Z4040,Z463,Z463⟩,Z1182,(R (R Z2010 u111 111) u119 119),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z648,Z4112,Z648,Z648⟩,(R u82 Z1322 82),(R u108 (R u107 Z2252 107) 108),Z3594⟩⟩,⟨⟨⟨Z159,Z3906,Z159,Z159⟩,Z817,Z1535,(R u59 Z2608 59)⟩,⟨⟨Z343,Z3982,Z343,Z343⟩,Z1039,(R u108 (R u98 Z1839 98) 108),(R u59 Z2928 59)⟩,⟨⟨(R u107 Z542 107),Z4057,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1205,Z2040,Z3335⟩,⟨⟨Z681,Z4138,Z681,Z681⟩,Z1375,Z2276,Z3644⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3924,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 (R u65 Z862 65) 82),(R (R Z1630 u31 31) u64 64),Z2707⟩,⟨⟨Z389,Z4004,Z389,Z389⟩,(R u18 Z1083 18),Z1900,Z3016⟩,⟨⟨(R Z588 u44 44),Z4074,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1228,Z2059,Z3446⟩,⟨⟨Z723,(R Z4154 u115 115),Z723,Z723⟩,Z1421,Z2339,Z3756⟩⟩,⟨⟨⟨Z287,Z3944,Z287,Z287⟩,Z924,(R u98 (R u65 Z1694 65) 98),Z2781⟩,⟨⟨(R u1 Z421 1),Z4021,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1129,(R u98 Z1949 98),(R u108 Z3117 108)⟩,⟨⟨Z621,Z4095,Z621,Z621⟩,Z1274,(R u34 Z2125 34),Z3505⟩,⟨Z778,Z1446,Z2374,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,Z783,(R (R Z1471 u31 31) u61 61),Z2380⟩,⟨⟨(R Z298 u66 66),Z3951,(R Z298 u66 66),(R Z298 u66 66)⟩,Z941,(R u98 Z1731 98),Z2795⟩,⟨⟨(R u65 Z437 65),(R Z4028 u115 115),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z1982 u47 47) u55 55),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z631,Z4100,Z631,Z631⟩,Z1287,(R u108 (R u98 Z2157 98) 108),Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,Z805,Z1510,Z2541⟩,⟨⟨Z329,Z3969,Z329,Z329⟩,(R u82 Z1008 82),(R u107 Z1781 107),(R Z2908 u119 119)⟩,⟨⟨Z497,Z4045,Z497,Z497⟩,Z1189,Z2019,Z3221⟩,⟨⟨Z656,(R Z4127 u115 115),Z656,Z656⟩,(R u82 Z1331 82),(R u108 (R u107 Z2257 107) 108),Z3614⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3912 u115 115),(R Z191 u66 66),(R Z191 u66 66)⟩,Z822,Z1542,Z2652⟩,⟨⟨Z348,Z3987,Z348,Z348⟩,Z1057,Z1866,Z2965⟩,⟨⟨(R u107 Z547 107),Z4062,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1214,Z2045,Z3352⟩,⟨⟨Z702,Z4143,Z702,Z702⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3684⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3931,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z902 82),(R (R Z1654 u95 95) u128 128),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z400,Z4009,Z400,Z400⟩,(R u82 Z1103 82),(R u34 Z1910 34),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z599,Z4080,Z599,Z599⟩,Z1235,Z2083,Z3463⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4159,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1427,Z2345,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3849,(R u65 Z29 65),(R u65 Z29 65)⟩,Z787,(R u125 Z1482 125),(R (R Z2457 u44 44) u47 47)⟩,⟨⟨Z305,Z3956,Z305,Z305⟩,(R Z966 u115 115),(R u98 Z1737 98),Z2804⟩,⟨⟨(R u65 Z446 65),Z4032,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1167,Z1988,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z637,Z4105,Z637,Z637⟩,(R u18 Z1296 18),(R u98 Z2163 98),Z3553⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3897,(R u65 Z126 65),(R u65 Z126 65)⟩,Z809,Z1525,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z333,Z3974,Z333,Z333⟩,(R u82 Z1012 82),(R u98 Z1826 98),Z2912⟩,⟨⟨Z512,Z4049,Z512,Z512⟩,Z1196,Z2026,Z3319⟩,⟨⟨Z660,Z4131,Z660,Z660⟩,(R u59 Z1345 59),(R u108 Z2262 108),Z3618⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3916,(R u1 Z200 1),(R u1 Z200 1)⟩,Z828,Z1549,Z2665⟩,⟨⟨Z377,Z3993,Z377,Z377⟩,Z1071,Z1877,Z2989⟩,⟨⟨(R u107 Z554 107),Z4066,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1218,Z2052,Z3399⟩,⟨⟨Z713,Z4147,Z713,Z713⟩,Z1401,Z2329,Z3704⟩⟩,⟨⟨⟨Z244,Z3936,Z244,Z244⟩,(R u82 Z909 82),Z1659,(R Z2749 u119 119)⟩,⟨⟨Z404,Z4013,Z404,Z404⟩,(R u82 Z1113 82),(R u98 Z1936 98),Z3071⟩,⟨⟨(R u108 Z607 108),Z4086,(R u108 Z607 108),(R u108 Z607 108)⟩,Z1254,(R u107 Z2094 107),Z3488⟩,⟨⟨(R Z771 u95 95),Z4163,(R Z771 u95 95),(R Z771 u95 95)⟩,Z1432,Z2362,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3861,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z791,(R Z1494 u95 95),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z310,Z3960,Z310,Z310⟩,(R u18 Z972 18),(R u98 (R Z1745 u66 66) 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4036,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1179 u95 95) u119 119),(R Z2006 u111 111),Z3177⟩,⟨⟨Z645,Z4109,Z645,Z645⟩,(R u18 Z1305 18),(R u107 Z2211 107),Z3582⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3902,(R u65 Z130 65),(R u65 Z130 65)⟩,Z813,Z1530,(R u59 Z2596 59)⟩,⟨⟨Z340,Z3978,Z340,Z340⟩,Z1032,(R u108 (R u98 Z1836 98) 108),Z2922⟩,⟨⟨(R Z536 u43 43),Z4053,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1200,Z2030,Z3327⟩,⟨⟨Z669,(R Z4135 u115 115),Z669,Z669⟩,(R u59 Z1357 59),(R u108 Z2268 108),Z3635⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3921,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 (R u1 Z838 1) 18),Z1620,(R Z2696 u115 115)⟩,⟨⟨Z385,Z3999,Z385,Z385⟩,(R u18 Z1077 18),Z1887,Z3003⟩,⟨⟨(R u107 Z558 107),Z4071,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1225,Z2056,Z3434⟩,⟨⟨Z720,Z4151,Z720,Z720⟩,Z1412,Z2333,Z3738⟩⟩,⟨⟨⟨Z277,Z3940,Z277,Z277⟩,(R u82 (R Z916 u66 66) 82),(R u34 (R u1 Z1669 1) 34),Z2757⟩,⟨⟨(R u1 Z414 1),Z4017,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1120 82),(R u98 Z1943 98),(R (R Z3097 u44 44) u64 64)⟩,⟨⟨Z618,(R Z4091 u115 115),Z618,Z618⟩,Z1265,(R u107 Z2106 107),Z3496⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z4167,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,Z1439,Z2369,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,Z795,Z1503,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z318,Z3964,Z318,Z318⟩,(R u82 Z998 82),Z1765,Z2901⟩,⟨⟨Z472,Z4041,Z472,Z472⟩,Z1184,Z2011,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z650,Z4113,Z650,Z650⟩,(R u82 Z1323 82),(R u108 (R u107 Z2253 107) 108),Z3595⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3908,(R Z164 u2 2),(R Z164 u2 2)⟩,Z818,Z1538,(R u59 Z2609 59)⟩,⟨⟨Z344,Z3983,Z344,Z344⟩,Z1043,(R u108 (R u98 Z1840 98) 108),(R u125 Z2945 125)⟩,⟨⟨Z543,Z4058,Z543,Z543⟩,Z1210,Z2041,Z3337⟩,⟨⟨Z694,Z4139,Z694,Z694⟩,Z1381,Z2285,Z3661⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3925,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 (R u65 Z864 65) 82),(R (R Z1631 u31 31) u64 64),Z2710⟩,⟨⟨Z391,(R Z4005 u115 115),Z391,Z391⟩,(R u18 Z1087 18),Z1901,Z3017⟩,⟨⟨(R Z590 u44 44),Z4075,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1229,Z2063,Z3452⟩,⟨⟨Z724,(R Z4155 u115 115),Z724,Z724⟩,Z1423,Z2341,Z3758⟩⟩,⟨⟨⟨Z288,Z3945,Z288,Z288⟩,Z934,(R u98 (R u65 Z1695 65) 98),Z2782⟩,⟨⟨(R u1 Z423 1),Z4022,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1132,(R u98 Z1950 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z622,Z4096,Z622,Z622⟩,Z1277,(R u34 Z2126 34),Z3506⟩,⟨Z779,Z1447,Z2375,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
