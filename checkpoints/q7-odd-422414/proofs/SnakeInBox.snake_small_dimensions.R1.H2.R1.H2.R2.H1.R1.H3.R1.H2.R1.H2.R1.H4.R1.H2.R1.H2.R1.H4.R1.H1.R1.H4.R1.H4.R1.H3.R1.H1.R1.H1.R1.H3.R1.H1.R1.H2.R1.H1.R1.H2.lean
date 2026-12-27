import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2563521 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 12282405043) (lf 123709622509769) (lf 113259361976336)) (node (lf 14295474325) (lf 32989308665882) (lf 128658297356515) (lf 524323)) (node (lf 18144022470681) (lf 14564270279) (lf 876647) (lf 16241279040)) (node (lf 1400875) (lf 132506252353743) (lf 2040033) (lf 15436054630))) (node (node (lf 17043571204107) (lf 16443154611) (lf 50583642456090) (lf 10201071640)) (node (lf 3246879176145877778452) (lf 68723839311931) (lf 127558852821190) (lf 123156980039726)) (node (lf 53330676293649) (lf 129207314800843) (lf 16175145137) (lf 15369617486)) (node (lf 11611234445) (lf 120410953392339) (lf 3309861) (lf 11611234445))) (node (node (lf 79724190736521) (lf 101717107859607) (lf 68725987057749) (lf 102265050841116)) (node (lf 1269787) (lf 35738154893344) (lf 9150666052579048063144) (lf 12214640694)) (node (lf 1482925) (lf 14832738445) (lf 133605831098546) (lf 14362312790)) (node (lf 96218744414351) (lf 14832836821) (lf 3211591) (lf 96218744414351))) (node (node (lf 1237141) (lf 35737953443865) (lf 53332488683600) (lf 12482723870)) (node (lf 121508719730843) (lf 56630687948871) (lf 129207784521898) (lf 126456320278586)) (node (lf 3288670247) (lf 1712209) (lf 66528238960728) (lf 15033401440)) (node (lf 91882494582086001678942224) (lf 972895731106496662) (lf 3211631) (lf 91882494582086001678942224)))) (node (node (node (lf 92919001391241) (lf 16308936883) (lf 119311441666201) (lf 15369109520)) (node (lf 17044108140551) (lf 103916399648923) (lf 860261) (lf 15435874339)) (node (lf 18144022437905) (lf 15638077641) (lf 843823) (lf 14362001475)) (node (lf 129204361732267) (lf 132505178579089) (lf 3187075) (lf 15704490090))) (node (node (lf 43433863553039) (lf 12685058197) (lf 121510733373595) (lf 119856968712216)) (node (lf 119307817394327) (lf 68723839311925) (lf 127008761233574) (lf 128654538260526)) (node (lf 123705863905425) (lf 1679437) (lf 1990771) (lf 133054732320846)) (node (lf 15906250925) (lf 14698586323) (lf 3326251) (lf 15906250925))) (node (node (lf 97316511015049) (lf 828762948696850582) (lf 123709890977997) (lf 117658213859356)) (node (lf 32437673615371) (lf 614467) (lf 7315742819) (lf 131953610063926)) (node (lf 1368103) (lf 5436465227) (lf 68727329415253) (lf 126458467762266)) (node (lf 96218677297294) (lf 14832803989) (lf 3342667) (lf 96218677297294))) (node (node (lf 1269911) (lf 136901614297269) (lf 15101305049) (lf 14362001438)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 110016382146554406048989228) (lf 136351925076026)) (node (lf 7046897705) (lf 53331750412305) (lf 16712114393) (lf 15705350250)) (node (lf 132503030849705) (lf 1777753) (lf 3342703) (lf 132503030849705)))) (node (node (node (lf 5033287691) (lf 16308986035) (lf 123709622395033) (lf 133050571571216)) (node (lf 30238650327047) (lf 103366643826858) (lf 1941733) (lf 1015843)) (node (lf 53328528793617) (lf 15638012041) (lf 7584194609) (lf 15704342595)) (node (lf 128654538801323) (lf 8855446076609906966728) (lf 3326211) (lf 136355683172466))) (node (node (lf 43432789794823) (lf 1499191) (lf 990912328639266970) (lf 128653061865496)) (node (lf 119309428007061) (lf 103916399599773) (lf 66527500754985) (lf 11677958190)) (node (lf 352291) (lf 14027432139) (lf 63779392602162) (lf 123159664394326)) (node (lf 8707709976289488486540) (lf 16309215443) (lf 3309875) (lf 8707709976289488486540))) (node (node (lf 114910844559501) (lf 35737953558581) (lf 123709890928797) (lf 126454307012636)) (node (lf 14698127515) (lf 1679561) (lf 130307900334251) (lf 12482773050)) (node (lf 100617059377319) (lf 5302181903) (lf 136905641320661) (lf 136354072559706)) (node (lf 35737416622097) (lf 48384350765126) (lf 3162467) (lf 35737416622097))) (node (node (lf 1728667) (lf 136901614280857) (lf 15101206689) (lf 15435874334)) (node (lf 8117414155484147122316) (lf 126458200129735) (lf 132507057627309) (lf 14362001472)) (node (lf 15637749927) (lf 62128917192721) (lf 16712016057) (lf 16643981413)) (node (lf 1080961229026328744) (lf 53332287348761) (lf 3219847) (lf 1080961229026328744)))) (node (node (node (lf 112710479126669) (lf 4094074931) (lf 9150593986187708924056) (lf 10200793112)) (node (lf 14429659287) (lf 1548349) (lf 128108608643271) (lf 11677491246)) (node (lf 53330676293661) (lf 99740291179273090748661770) (lf 16175177961) (lf 117661569302606)) (node (lf 7315267629) (lf 63228026200147) (lf 3178789) (lf 7315267629))) (node (node (lf 13825605775) (lf 30790016876566) (lf 53332555817037) (lf 10201563160)) (node (lf 7969822190145161576596) (lf 103915929829532) (lf 132506789404841) (lf 113261912113206)) (node (lf 10773348927599370633250) (lf 14832771277) (lf 133605898215603) (lf 128657222615126)) (node (lf 3288719375) (lf 14564368595) (lf 3227973) (lf 3288719375))) (node (node (lf 7674566190327676371080) (lf 66524816023607) (lf 1008927827197264028) (lf 136349911810076)) (node (lf 1286173) (lf 1876173) (lf 129758144512170) (lf 119859250413626)) (node (lf 100067236446375) (lf 114363102478534) (lf 1103514964915290292) (lf 128657893703776)) (node (lf 62126769446957) (lf 119311441748167) (lf 3211625) (lf 62126769446957))) (node (node (lf 10537345173) (lf 1116994424628641944) (lf 106993846205060452603936802) (lf 16643981342)) (node (lf 17594266632206) (lf 5973352521) (lf 925803) (lf 1876032)) (node (lf 12416524425) (lf 114912858316945) (lf 68727262249020) (lf 128658296356966)) (node (lf 63225878454323) (lf 66526963769369) (lf 95667175669776) (lf 63225878454323))))) (node (node (node (node (lf 2617319431) (lf 133602945179827) (lf 136904298930391) (lf 117657408552976)) (node (lf 99516339658901) (lf 32989308600346) (lf 133056343867619) (lf 13825064995)) (node (lf 18144022470673) (lf 15638012103) (lf 876623) (lf 16643981376)) (node (lf 58827831894059) (lf 123709085573265) (lf 1974497) (lf 131957099724906))) (node (node (lf 17043571204103) (lf 12685090997) (lf 50583642390554) (lf 10201096216)) (node (lf 3246879176145877778440) (lf 68723570860085) (lf 127558852821158) (lf 11677769774)) (node (lf 88521223381137) (lf 119860593524939) (lf 132506789224625) (lf 126457662455886)) (node (lf 15906218155) (lf 133605092925651) (lf 3326245) (lf 15906218155))) (node (node (lf 97316511015053) (lf 828762948696850582) (lf 68725987057741) (lf 10469507100)) (node (lf 32437673631771) (lf 35738154827808) (lf 9150634525732254580904) (lf 15369420854)) (node (lf 1876141) (lf 15906480269) (lf 2007157) (lf 123159932829786)) (node (lf 96768768688294) (lf 16443449557) (lf 3162443) (lf 96768768688294))) (node (node (lf 1269909) (lf 66524816023593) (lf 53332488683552) (lf 524318)) (node (lf 121508719763613) (lf 98531217785703672605851654) (lf 1941613) (lf 128655343566906)) (node (lf 3825541159) (lf 53331750412365) (lf 66528238960696) (lf 15435874405)) (node (lf 97318524526737) (lf 118761685926038) (lf 3244399) (lf 97318524526737)))) (node (node (node (lf 110511187435657) (lf 12550856883) (lf 136903762043033) (lf 126453501706256)) (node (lf 30238650343447) (lf 103916399583387) (lf 893029) (lf 15704342563)) (node (lf 35736342749209) (lf 14027399305) (lf 647215) (lf 14630469699)) (node (lf 129205167038635) (lf 123709085524113) (lf 3195139) (lf 133057014022256))) (node (node (lf 25840603750411) (lf 16443220149) (lf 120960977617098) (lf 123155503644696)) (node (lf 101715094462601) (lf 68723839311917) (lf 1908841) (lf 131953073193006)) (node (lf 123156108116112) (lf 5436448843) (lf 64329148424243) (lf 136353267253326)) (node (lf 12684992653) (lf 16309199059) (lf 3211569) (lf 12684992653))) (node (node (lf 114908697059465) (lf 101167352037526) (lf 123709890977949) (lf 119857237147676)) (node (lf 50029859659787) (lf 680003) (lf 7315742795) (lf 133053121708086)) (node (lf 56628540153895) (lf 5436465223) (lf 68727329415221) (lf 128657491050586)) (node (lf 1450033) (lf 16443416725) (lf 3244369) (lf 1450033))) (node (node (lf 1466519) (lf 101717107875993) (lf 15101305041) (lf 14630469662)) (node (lf 8117288054694580748428) (lf 127008023109831) (lf 132507057873101) (lf 12483264570)) (node (lf 11879653543) (lf 62128917192781) (lf 16712114361) (lf 16107044965)) (node (lf 132503030849681) (lf 53332287348821) (lf 3309941) (lf 132503030849681)))) (node (node (node (lf 2885902347) (lf 1089973376620331187) (lf 136904298930329) (lf 136349106503696)) (node (lf 47830836371463) (lf 103366643826842) (lf 2007269) (lf 100067235512366)) (node (lf 53330676293663) (lf 8560262142083443769480) (lf 7584161841) (lf 16107044931)) (node (lf 128655344107691) (lf 8265082710607389065360) (lf 3350935) (lf 16241361010))) (node (node (lf 43433863667727) (lf 31339772796951) (lf 120410617757850) (lf 131951596797976)) (node (lf 119309428007049) (lf 103916332548268) (lf 108807456308923179341512744) (lf 102266795671606)) (node (lf 417827) (lf 14832738507) (lf 63228495937586) (lf 14362124374)) (node (lf 1433647) (lf 16309248211) (lf 3350935) (lf 1433647))) (node (node (lf 114910844559497) (lf 66524279136309) (lf 123709890863261) (lf 128653330300956)) (node (lf 120409073885339) (lf 1745097) (lf 130307900137643) (lf 12482797626)) (node (lf 127005338443943) (lf 114912858300615) (lf 136905641320629) (lf 14630748250)) (node (lf 62126769446959) (lf 48384350765078) (lf 3228003) (lf 62126769446959))) (node (node (lf 1728691) (lf 136901614182553) (lf 1013430876934635680) (lf 15704342558)) (node (lf 8117414157133615890572) (lf 126458200178887) (lf 1080994218402152620) (lf 14630469696)) (node (lf 12416589993) (lf 101553901283135817486237712) (lf 16711884985) (lf 16644874360)) (node (lf 1080961228892078224) (lf 66526426882073) (lf 83572547584016) (lf 1080961228892078224)))) (node (node (node (lf 112161729937549) (lf 7852171315) (lf 1794139) (lf 95667712540696)) (node (lf 118209782161559) (lf 35738222026805) (lf 128108608643239) (lf 113261375242286)) (node (lf 35736342700049) (lf 120410416455883) (lf 16175177937) (lf 119860592590926)) (node (lf 7315365933) (lf 63228026216531) (lf 3195173) (lf 7315365933))) (node (node (lf 113261375783055) (lf 30239925518358) (lf 68725987057755) (lf 10469228572)) (node (lf 7969822186296669536392) (lf 35738222010417) (lf 136904835915977) (lf 117659958689846)) (node (lf 1417385) (lf 15906513101) (lf 134156727894226) (lf 131955757547606)) (node (lf 3154436111) (lf 14832804051) (lf 3260741) (lf 3154436111))) (node (node (lf 7674638256168252850316) (lf 66524279136297) (lf 995415378645057692) (lf 10469998620)) (node (lf 33537319477275) (lf 125358554317000) (lf 1062978719843958954) (lf 123157785346106)) (node (lf 126455515512999) (lf 114363102478478) (lf 1117027413064843444) (lf 131956428636256)) (node (lf 35737416572945) (lf 119311441649815) (lf 3309929) (lf 35737416572945))) (node (node (lf 12147957909) (lf 1116994424494424216) (lf 106994141352965631956762658) (lf 1015838)) (node (lf 17594266599438) (lf 7047094345) (lf 925799) (lf 15435874368)) (node (lf 15637881001) (lf 123709085573321) (lf 68727262117948) (lf 131956831289446)) (node (lf 63225878470707) (lf 123709622509781) (lf 100065222246416) (lf 63225878470707))))) (node (node (node (node (lf 1543626759) (lf 12550840499) (lf 123709622509721) (lf 119856431841296)) (node (lf 117108525703317) (lf 32438948806682) (lf 133056612303075) (lf 14362001443)) (node (lf 35736342749213) (lf 13490512009) (lf 876591) (lf 1015872)) (node (lf 90068884478223274941366282) (lf 132505178595473) (lf 16644964576) (lf 133056611369066))) (node (node (lf 25840603766799) (lf 12416622741) (lf 50033282596890) (lf 113259898847256)) (node (lf 101715094462613) (lf 68723570860077) (lf 1044962122311188646) (lf 15369355310)) (node (lf 123705863938201) (lf 128656686547147) (lf 16174948529) (lf 128656685744206)) (node (lf 12685025453) (lf 14430150867) (lf 3162407) (lf 12685025453))) (node (node (lf 114908697059469) (lf 101167352135846) (lf 68725987057693) (lf 10469531676)) (node (lf 50029859676187) (lf 35737886392352) (lf 9150666052578913616040) (lf 126456051843126)) (node (lf 1876149) (lf 8707854109071898132620) (lf 68727597867123) (lf 14630559834)) (node (lf 96768768688270) (lf 14564368533) (lf 3195211) (lf 96768768688270))) (node (node (lf 1466517) (lf 66524816023577) (lf 53332488618016) (lf 548894)) (node (lf 121506572181645) (lf 118211393167559) (lf 68727060930667) (lf 131953878499386)) (node (lf 3825606697) (lf 53331750412361) (lf 66528238829624) (lf 15436914790)) (node (lf 132503030849709) (lf 118761685827734) (lf 3285391) (lf 132503030849709)))) (node (node (node (lf 109962438246537) (lf 133603213631667) (lf 123709622493337) (lf 128652524994576)) (node (lf 47830836387863) (lf 102816351084699) (lf 1876195) (lf 16107044899)) (node (lf 53328528793625) (lf 15638143177) (lf 13503521123394619293742) (lf 15033172035)) (node (lf 129205167055019) (lf 132505178546321) (lf 3285391) (lf 136355548954736))) (node (node (lf 43432789794827) (lf 16443154581) (lf 120960977617050) (lf 15369175064)) (node (lf 119307280507017) (lf 68723839311901) (lf 66528037642343) (lf 133052584837166)) (node (lf 123156108083344) (lf 6241787981) (lf 63779392733266) (lf 13825441870)) (node (lf 15906349229) (lf 133605361377491) (lf 3162419) (lf 15906349229))) (node (node (lf 97317584773263) (lf 100617260679318) (lf 121510733455517) (lf 123155772080156)) (node (lf 50031738740763) (lf 811075) (lf 7315742763) (lf 136351656640566)) (node (lf 56628540203047) (lf 5436465167) (lf 68727597867061) (lf 131956025983066)) (node (lf 35737416622125) (lf 9003002018649834406036) (lf 3162451) (lf 35737416622125))) (node (node (lf 1728663) (lf 136901614297257) (lf 15101272273) (lf 15033171998)) (node (lf 8117414157133615939732) (lf 117661570236615) (lf 132507057873069) (lf 548928)) (node (lf 12416524455) (lf 62128917192777) (lf 136905641238713) (lf 16108003440)) (node (lf 132503030833297) (lf 53332287348809) (lf 3252619) (lf 132503030833297)))) (node (node (node (lf 5033385995) (lf 1482805) (lf 136903761928345) (lf 9664692240)) (node (lf 47832447049751) (lf 103366643761306) (lf 1892455) (lf 102266258800686)) (node (lf 35736342732825) (lf 1663051) (lf 7583965233) (lf 16643981379)) (node (lf 1417261) (lf 8855446076609772716176) (lf 3178773) (lf 16644014200))) (node (node (lf 113811198713999) (lf 30790016974886) (lf 1810525) (lf 133051108442136)) (node (lf 6789122479188201341064) (lf 103916332548252) (lf 136905372803303) (lf 12214337590)) (node (lf 811043) (lf 15906480331) (lf 134706483716307) (lf 15369683030)) (node (lf 3288719403) (lf 1089990970954121427) (lf 3178821) (lf 3288719403))) (node (node (lf 114910844690577) (lf 35737953558569) (lf 1008927827197329612) (lf 131951865233436)) (node (lf 14698373275) (lf 1876169) (lf 129207851638955) (lf 113262180548666)) (node (lf 127005875314855) (lf 114912858300559) (lf 134706483601589) (lf 15369764960)) (node (lf 62125695688721) (lf 48384350666774) (lf 3309923) (lf 62125695688721))) (node (node (lf 945853788618670228) (lf 1116994424628740264) (lf 1859683) (lf 16107044894)) (node (lf 17044242358287) (lf 1646665) (lf 1067481769849749676) (lf 15033172032)) (node (lf 11879653513) (lf 123709085573325) (lf 1121530463204868280) (lf 1015909)) (node (lf 1466419) (lf 66526963769429) (lf 85771570872336) (lf 1466419)))) (node (node (node (lf 112161730035853) (lf 12416622771) (lf 51133398278171) (lf 100065759117336)) (node (lf 14429905047) (lf 35738222026797) (lf 128108608413863) (lf 117659421818926)) (node (lf 53328528744465) (lf 129206509478091) (lf 16175177905) (lf 123159127523406)) (node (lf 11879686315) (lf 12470404365078758056002) (lf 3227941) (lf 11879686315))) (node (node (lf 13825851535) (lf 101717107957927) (lf 53332555816989) (lf 95667980976156)) (node (lf 7969822190145161576584) (lf 35738222010401) (lf 136904835915945) (lf 119858981978166)) (node (lf 1482921) (lf 14027432077) (lf 134156727894194) (lf 133055269191766)) (node (lf 97318524510351) (lf 16443416787) (lf 3293509) (lf 97318524510351))) (node (node (lf 7674638256168252850312) (lf 66524279136281) (lf 1008927826794610844) (lf 11677319198)) (node (lf 103914386186389) (lf 1630279) (lf 129758144315562) (lf 12483076154)) (node (lf 126456052383911) (lf 114363102445710) (lf 2039929) (lf 133055940280416)) (node (lf 62126769446953) (lf 118211661586583) (lf 3244397) (lf 62126769446953))) (node (node (lf 14295441557) (lf 1531963) (lf 106994141370980030466244642) (lf 12214255651)) (node (lf 17044175241230) (lf 7047028745) (lf 925775) (lf 15704342592)) (node (lf 15637749897) (lf 132505178595529) (lf 68726725247036) (lf 133056342933606)) (node (lf 11289920815357093109794) (lf 136903762043093) (lf 102264245534736) (lf 11289920815357093109794))))) (node (node (node (node (lf 2617434119) (lf 133603213615283) (lf 136903762043081) (lf 123154966773776)) (node (lf 1237015) (lf 103916399648939) (lf 827491) (lf 14630469667)) (node (lf 53328528793629) (lf 14564335817) (lf 843855) (lf 13825065027)) (node (lf 102816082665643) (lf 123709085556881) (lf 3162371) (lf 136355146301546))) (node (node (lf 43432789811215) (lf 16443187381) (lf 121510733439179) (lf 117657945423896)) (node (lf 88520954929289) (lf 68723570860061) (lf 127558852591782) (lf 126455514972206)) (node (lf 123705863938193) (lf 128657491853515) (lf 1085497268139327664) (lf 131955220676686)) (node (lf 11879686285) (lf 133605361361107) (lf 3244331) (lf 11879686285))) (node (node (lf 88520417992841) (lf 101167352135830) (lf 123709890978005) (lf 113260167282716)) (node (lf 50031738724379) (lf 581699) (lf 1925227) (lf 128655075131446)) (node (lf 125356406571176) (lf 1695823) (lf 66528306159669) (lf 15369715802)) (node (lf 96768768655502) (lf 16443482325) (lf 3244363) (lf 96768768655502))) (node (node (lf 1728661) (lf 101717107974297) (lf 53332220182560) (lf 13825064990)) (node (lf 121508719730829) (lf 127007486189767) (lf 68726792478765) (lf 133053390143546)) (node (lf 7046832169) (lf 62128917192783) (lf 66527433523256) (lf 15704342629)) (node (lf 97318524493969) (lf 118211594469526) (lf 3309935) (lf 97318524493969)))) (node (node (node (lf 109962438312073) (lf 16308953267) (lf 136903762026649) (lf 131951059927056)) (node (lf 47832447000599) (lf 846779546229620890) (lf 1908965) (lf 16643981347)) (node (lf 35736342749201) (lf 14564270217) (lf 1974385) (lf 15435874371)) (node (lf 102266259734699) (lf 132506252353681) (lf 3293443) (lf 16107143280))) (node (node (lf 25840603750407) (lf 9002857885867424759956) (lf 120960977551514) (lf 126454038577176)) (node (lf 119307280490633) (lf 103916399665309) (lf 66527500755017) (lf 136351119769646)) (node (lf 319523) (lf 7315529805) (lf 63779392733234) (lf 119861129461846)) (node (lf 15906218125) (lf 14698602707) (lf 3277107) (lf 15906218125))) (node (node (lf 114908697043081) (lf 1515577) (lf 121510733389981) (lf 15369207836)) (node (lf 12550643867) (lf 11953940565911115726914) (lf 130307900334283) (lf 12214829110)) (node (lf 88859811084653856798556166) (lf 5302214671) (lf 112434676543674628493180980) (lf 133055537627226)) (node (lf 35737416622121) (lf 1761367) (lf 3318163) (lf 35737416622121))) (node (node (lf 1466523) (lf 136901614297241) (lf 15101272225) (lf 1875998)) (node (lf 8117414157133615939724) (lf 126457663258823) (lf 130307900154029) (lf 13825065024)) (node (lf 11342766217) (lf 53331750363153) (lf 16712016089) (lf 16242221170)) (node (lf 132503030800529) (lf 66526963769431) (lf 3187075) (lf 132503030800529)))) (node (node (node (lf 95118293082253) (lf 3825639475) (lf 9150593986187843240136) (lf 85772107743256)) (node (lf 12282175639) (lf 102816283967642) (lf 7047274595) (lf 11677466670)) (node (lf 35736342732817) (lf 58829979639883) (lf 62129722695729) (lf 1015875)) (node (lf 3288703019) (lf 1728595) (lf 3277077) (lf 3288703019))) (node (node (lf 11678122127) (lf 30790016974870) (lf 53332555817045) (lf 136349643374616)) (node (lf 7969714099905612644488) (lf 103916332482716) (lf 132506789404873) (lf 12214362166)) (node (lf 434217) (lf 13758980237) (lf 134706483585203) (lf 126458199326806)) (node (lf 3288719399) (lf 7852433429) (lf 3195205) (lf 3288719399))) (node (node (lf 6493974569610265067656) (lf 35737953558553) (lf 1008927827197329564) (lf 133051376877596)) (node (lf 119859250954395) (lf 1745101) (lf 129758144512202) (lf 117660227125306)) (node (lf 127005875364007) (lf 113813078204559) (lf 1117027414004498612) (lf 126458870415456)) (node (lf 35737416605713) (lf 47834259308566) (lf 3342691) (lf 35737416605713))) (node (node (lf 1243039680132513813) (lf 1116994424628740248) (lf 63229100089443) (lf 16241279006)) (node (lf 17594266632214) (lf 5436416071) (lf 1080994217999302828) (lf 827456)) (node (lf 15637815465) (lf 132505178595533) (lf 68727262249052) (lf 1876092)) (node (lf 63225610018867) (lf 66526963769417) (lf 9663922192) (lf 63225610018867)))) (node (node (node (lf 1171471) (lf 12685058227) (lf 50583642456138) (lf 102264782405656)) (node (lf 1253401) (lf 35738222026781) (lf 127008828350631) (lf 119858445107246)) (node (lf 53330676293657) (lf 129207314784459) (lf 16175145169) (lf 13825253454)) (node (lf 12684992683) (lf 12470512453668838203458) (lf 3260709) (lf 12684992683))) (node (node (lf 1187857) (lf 101717107957911) (lf 68725718605853) (lf 100066027552796)) (node (lf 7969822190145161560200) (lf 35738154893360) (lf 132506789159081) (lf 123157516910646)) (node (lf 1876137) (lf 15906611405) (lf 134156727763122) (lf 136353804124246)) (node (lf 97318524477583) (lf 14295916693) (lf 3342661) (lf 97318524477583))) (node (node (lf 7674638256168252833928) (lf 66524816023605) (lf 1843297) (lf 12214255646)) (node (lf 121506572230797) (lf 47834058006599) (lf 1062978719843958954) (lf 15369453626)) (node (lf 1384489) (lf 113813011087502) (lf 66528305946681) (lf 136354475212896)) (node (lf 62126769446929) (lf 118761685926086) (lf 3309933) (lf 62126769446929))) (node (node (lf 12147990677) (lf 32989308665898) (lf 133606435250403) (lf 12482723875)) (node (lf 1318945) (lf 14027399367) (lf 925743) (lf 16107044928)) (node (lf 8560118009301034123400) (lf 114912858284177) (lf 2040049) (lf 136354877866086)) (node (lf 102816619602099) (lf 119311441764505) (lf 9664200720) (lf 102816619602099))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a5a3cbc3ad07bd 0x17fa0eac1d503be 0x7560ea85f903a6 0x1e6627d84fd0e45) (w 0x13fc35380350c15 0xc1c16d479b89f6 0xd7c17f835a8f3b 0x1dec27f86a68f3f)) (q (w 0x13ec28486aa8f43 0x74416247a18f42 0x1e961fc862e8f47 0x18ca3d3c0cd01ed) (w 0x1ea63c6875b07f2 0xd6a3d5c0690525 0x1ebe01a87ad86f2 0x1e963bf87a50ead))) (q (q (w 0x1b6a3d8c2590ac5 0x11fc25047b3819a 0x1ede20482da8f6b 0xb12256c4ad0ac1) (w 0x9642b247b984ca 0x1ef608984668f77 0x1efe3a480cd0dc1 0x1f0633a83710bed)) (q (w 0x5623e1c16d048d 0x96411a47c5841e 0x1f26190842a8f8f 0x13123e5c24f048d) (w 0xeb421547cd82e2 0x1f46198879c8f9f 0x48423347d386ba 0xde41bf82da8fab)))) (q (q (q (w 0x25c10782468faf 0x1f6e24f824c8fb3 0xf423eec20f0a82 0x6340e447df85ba) (w 0x1f8e10682468fc3 0x1e9a3f2c1d30589 0x1fa608987e7812a 0x15923f5c29f0ca9)) (q (w 0x63433047ed87de 0xdfc1ae47ef8cba 0x1fce12785648fe3 0x1dea3fac4ab0ac1) (w 0x1fe627c87f78a02 0x44c3fdc0cd01f1 0x1f4e3e9835e8ffb 0x554253817b0489))) (q (q (w 0x44c08786068fff 0x200e1c1835c9003 0x130a2d6c5ef0b59 0xafa402c303093a) (w 0x89c2ad48078542 0x153415185789013 0xbfc18383e48547 0xbbc1bb82da9017)) (q (w 0x22c07d480d85fe 0xb02408c10d101f 0x205608988138542 0x194a40bc1250de9) (w 0x206632586470642 0x12d440dc1570945 0x1bfc34b86b50df6 0x494336481d8e06))))) (q (q (q (q (w 0x33c06886d8903f 0xb3c2c985be9043 0xdec16d48238b46 0x209e1758358904b) (w 0x1eda412c4491049 0xdd416d47b787fe 0x20ae37c86ef1053 0x1cfa416c1f50501)) (q (w 0x20be37886bb04b2 0x1b32418c1570499 0x20ce35f86bb07de 0x1afc37a82590ebd) (w 0x7f42c685ae906b 0x1cd40a3458d8b3e 0x16be2da82ce8b3f 0x199a2dac777028d))) (q (q (w 0x12ca41bc67509fa 0x1bba41cc4ff0a12 0x20f637f883b89fa 0x164e09c85930b45) (w 0x168e14a806f0521 0x124c29e483f830e 0xf8a421c48d1083 0x63426e4845875e)) (q (w 0x212623f84d8908f 0x129a425c47f0a81 0xd72426c1530972 0x13e4339484f806e) (w 0x722429c67510a3 0x141c333485582ae 0x140c33948578ce2 0xa7c32d48598cce)))) (q (q (q (w 0xab4358485b8542 0xab43c4485d8c7a 0x142c377485f8ca6 0x1cda431c69710c3) (w 0x14ea432c7190a0e 0x136a433c48d0926 0x136e18e818909de 0x13c61bb84f10a4d)) (q (w 0xffc434c3a507c5 0x140427d878290d7 0x21be105824690db 0x14143554871812e) (w 0x13e435448738f06 0x1aba439c87309fe 0x1d6243ac69d07de 0x21e635088778a0a))) (q (q (w 0x19343b0843f0e85 0xdf425b831290f7 0x67c0d684dc90fb 0x22062a2856490ff) (w 0x9da441c2ad0581 0x159213bc279027a 0x7ec140427987e6 0x4ec0a08274910b)) (q (w 0x22261fc8564910f 0x14ba445c4e50aed 0x7d4297488d83f6 0x22461b0835c911f) (w 0xa4a449c49109e9 0x19e244ac21d0446 0xc3c00648978a8a 0x1e1c12c86fc9133)))))) (q (q (q (q (q (w 0x225e44b867a9137 0x244ec2a70af5 0xbc22c3c5890b0e 0x974444458985fe) (w 0x227e2a2857a9113 0x8e2450c5450a61 0x16241ad48a384ba 0x604141458986be)) (q (w 0x6740c948a5838a 0x22a641782c0914f 0x8da455c1cb0585 0xa6416048ad83ea) (w 0x22c60a48238915f 0x22ce12b82590c6d 0x22d634982590d2d 0x15ea45bc25d0ac9))) (q (q (w 0xdf416d48b9888a 0x22f621a85769177 0xb12241c48d0905 0xa7c16048bf84b2) (w 0x230e0c681c49183 0x198a462c1fb0469 0x7ec29948c784b2 0x3541d784329193)) (q (w 0x233604582369197 0x2641f048cf84ba 0x35421643e18f6e 0x67c0d281c491a3) (w 0x23560b581c491a7 0x173246bc3a70855 0x17bc2e145cd8bde 0x23662a2872c8b87)))) (q (q (q (w 0x10ca412c4471049 0x12ac2b348db8642 0x237e457829291bb 0x75435581d10c1d) (w 0x238e038842e91c3 0x97438148e58856 0xf8c18082ee91cf 0xb941f248e987ce)) (q (w 0x1c41f348eb8802 0x23be113827a91db 0x56a478c3ad0865 0xbac1af47c38f86) (w 0x1bbc1bd882a91e7 0x23d617282da9057 0x10aa47bc44905b5 0xa9c32148f98892))) (q (q (w 0x23f61e082da91f7 0x202e19c880b07c6 0xf8a47fc2e506b1 0x240e216890180d2) (w 0x7ca482c30107c5 0x151444e49078282 0xfec20082da9213 0x97412586b49217)) (q (w 0x1c41f1490d849e 0x24462a2852c921f 0x10b2489c13b04f5 0x138c2bb49158666) (w 0x24661dd82da922f 0x158a48dc44711ed 0x7ec298491d8a8a 0x24862c086f4923f))))) (q (q (q (q (w 0x20a2491c1590945 0xe041ac437b86f6 0x24963e1824c9053 0x14fc493c5430ac9) (w 0x24ae115855a9253 0xa5a496c20d0499 0x208c09c492f841a 0x24c62a1857a9047)) (q (w 0x1202499c43f0af9 0xc041764481891a 0x115c16b8458926b 0x11661b8846688af) (w 0x14ea49bc3ad07c5 0xe9c2168939878e 0x24f619083589277 0x4e2482c90507cd))) (q (q (w 0xf0c2ad458d8b1a 0x3da49fc53f07c6 0x245421949418182 0x250e04680f6922b) (w 0x120a4a2c20d0a81 0x8041234947893e 0x252e15082809293 0xf8a4a6c39b0841)) (q (w 0xcfc27a494f8806 0x254626a829689eb 0x108a4a9c305001d 0x103416d4955819a) (w 0x8ac14849578822 0x9c07c49598442 0x257606180f692b7 0xf9a4afc00f00bd)))) (q (q (q (w 0x10ec211496185d6 0x235646a81c892c7 0x13b426c819d0a4d 0x138c26f875892cb) (w 0xa0c2bc81810306 0x14b436d84750542 0x1d7c43d8545019e 0x30435086f50ec2)) (q (w 0x1c1408980f88307 0xd6c00f81830876 0x15fc2128421062a 0x60e060839b0b06) (w 0xd6c26fc3150849 0x160c307838312cf 0x181c1c2818292d3 0x106c27f89690eb6))) (q (q (w 0x7c01280c10736 0x320c1c0c101f2 0x2dc05c896982f2 0x11b41c18471010a) (w 0xd6c3cf863d06f6 0x10942108315087e 0x3dc00f861b010e 0x1a8435880f91286)) (q (w 0x3041cd81830d4a 0x16442d985c88307 0x1eb2238c0010632 0x83429e45c98636) (w 0x51c27684c492d7 0xf524b6c5550aa2 0x31407b496f811e 0x25ce149869492e3))))))) (q (q (q (q (q (q (w 0xf52013c02701f5 0x25407b4975812a 0x55425c84a292ef 0xd961b2846692f3) (w 0x118a4bdc43b08c5 0x5ac0ad497d886a 0xa64078863c92ff 0x26062bb8579087e)) (q (w 0x118a4c1c43b0aed 0x141c3534985888a 0x26260608942930f 0x262e2a189830d61) (w 0x186a2dfc5bf059d 0x262c350498d8172 0x263e25686aa9317 0x2741f149918b06))) (q (q (w 0x186a4cac3c31327 0x83c29f49978136 0x44c4bd4995932a 0x266e03583e29333) (w 0x15441fe899d8a7e 0x150c2718982933f 0x160c3d049a18d62 0x26844d2c6a11347)) (q (w 0xa8408f82c0934f 0x1ac410886950d2e 0x1a4c1ff861b04ba 0x11924d4c9a70a7e) (w 0x26a44cd49ab86c2 0x267c35789a70a7e 0x26564d2869f132a 0x25434b811301f5)))) (q (q (q (w 0x1a4c34e801f0cba 0x14fc2c086a1041e 0x267e178835f0aa2 0x1ac44d3c43b08c1) (w 0x26b608884629353 0xd6443a83611351 0x1e824cfc99f05e2 0xbc44cf86a11052)) (q (w 0x1a6a4cac69f132a 0x1a9c4ca899f8a0e 0xf1c037853e932b 0x26564ca84330856) (w 0x268626789a10a75 0x268435089910d4d 0x1a7c2a886af0a86 0x26924c8c4cf0a76))) (q (q (w 0x14ec2a8899110ea 0x1bc2164991899e 0xf1c4cd89911343 0x133c29d85410786) (w 0x263c3534991932a 0xa9c0638280931f 0x252e066894a932b 0x21d24d2c36108c1)) (q (w 0x46423149a98afe 0x26c608982c0935f 0x128a4d9c3f3116d 0x11fc09d896d0f8a) (w 0x13dc2c1898a8f8b 0xb5c271869f0f8a 0x11fc29d85410d4a 0x1bc49d47c59322))))) (q (q (q (q (w 0x11fc2a087c512db 0xbbc1ef47c59322 0x264617883589317 0x1f1416d84eb0f41) (w 0x8440c749b58d4a 0x26d423f854109c2 0x1f1416d833509de 0xa8413f47c58d4a)) (q (w 0x26de0668420936b 0x18f24d2c43b1349 0xa6406080db01da 0xb841e840db81fe) (w 0x21d44d289910d36 0xb6c1d1869d0afe 0x1a943d084eb0d62 0x1a8435387c5072e))) (q (q (w 0x26e61d582da934b 0x26943e286a5066a 0x26ee1d9869e934b 0x186a4d2c7c5134a) (w 0xc5420f49bd8252 0x26964d189a4937f 0x153c2de85cf0bd5 0x5cc125454f859e)) (q (w 0x270643a84628bd7 0x128a4e1c06d048d 0x16e416749c582aa 0x271e17684a08b73) (w 0x1f3625087cd0951 0x1ac429e85431301 0xd0c038807300ce 0x138c35282db067e)))) (q (q (q (w 0x26064d2847f0f8a 0x26024d2c0cd0505 0x1f144dd87c50756 0x260621d841e8f8b) (w 0x3da4ddc26f0495 0xc7c47c49c98116 0xf9c04d841891f3 0x16f416749cb87be)) (q (w 0x1504110855a8b7b 0x45416049cd8a76 0x15fc3d049cf84ca 0x274e089865c93a3) (w 0xf8c4eac0990c35 0x118c4ebc3e907f2 0xddc4c8869713a6 0x1e8435282db063a))) (q (q (w 0x1a8421d89d10d5e 0x1e842c186a7133e 0x10ec232499f8d62 0x63c0a0893e93b3) (w 0x15fc06a806f00d2 0x1e843e284dd122a 0x1a7c35282db063e 0x1a5c08c89c1133e)) (q (w 0x113c224863d0d42 0x15fc18f842b086a 0xb6c3d0899f0d3e 0x2141e6493f8d4a) (w 0x27060898462933f 0x13744edc18104fd 0x277e08f897a93bb 0x21d434b89990cb9)))))) (q (q (q (q (q (w 0x1ac44e889a30d42 0x278619184d69333 0x118c4b180db0af5 0x277c34b40db8876) (w 0x26741f487b70c36 0x1a8449f82d70d4a 0x265a4cec9991346 0x265e34b88b504ca)) (q (w 0xf0c1f189d70aca 0x268c350899d0a86 0x26644e886af127e 0x277434a49998d62) (w 0x1374219885d051a 0x1a6c3e48321089a 0x14fc0fa86970a0e 0x1a7c353893f0f8a))) (q (q (w 0x261c34d499d9332 0x24fc4ce83c70f92 0x1f2249fc9990d3e 0x13541af4999888e) (w 0x4ec2628922933b 0x1544108818f041e 0x63a4e8c5410a76 0x27424eec287033e)) (q (w 0x27324e8c6a50b06 0x11fc35289d10b02 0x27463e2893f1092 0xc8c4b6c96d0a81) (w 0x21d406d49df85ae 0xf7a06dc53b0a86 0x1a7c06d89e385d6 0x154435889df0642)))) (q (q (q (w 0x14ec1e183cb078e 0x1f1423f84d7062a 0x36e4e886a1127e 0x1a6c4e8c4fd0d55) (w 0x277c2bf89cc93bf 0x1a9406d82db063a 0x1f1449f847f09ae 0x24fe13282c081b7)) (q (w 0x15624f2c2570589 0x123c40245598926 0x155e2498556900b 0x156a404c4931011) (w 0x1e6c3cc455b8926 0x130624784c08f37 0x13da262c48f0989 0x124427944f78922))) (q (q (w 0x130e24784c289e7 0x612495c3c71255 0x122425941858262 0xc6616483188967) (w 0x13a20fec13303f9 0xb2c1cf44e98916 0xe76165839c873f 0xb8a097c12f029d)) (q (w 0x4d423d414f858e 0x11e609a847885c7 0x20e209ac13508f9 0x264435447b8912) (w 0x20e6173887c88fb 0x11c2435c2651219 0xfc44b744718592 0x163e2c7800090fb))))) (q (q (q (q (w 0x22c8c5910001 0x166409c40018b16 0x16662cd81388b17 0x4e22cdc59d0271) (w 0x16dc16741398b42 0xb3e2dd82ce8b3b 0x14322d0c5e30a19 0x179c28645b78bc2)) (q (w 0x14362f4850c8b77 0x16922e8c5ef0ba1 0x17c42e245a58bde 0x62f880008b8b) (w 0x16722ccc5f10b31 0x17b42e9459d8be2 0x166e2f6859a8ba7 0xb3a2dcc5ed0b71))) (q (q (w 0x173c2c742cf8bca 0x16f62e785bc8b1f 0x16422d4c5b30b51 0xb3417145918b66) (w 0x11e6166847885c7 0xb8a09ac2cd0269 0x121c23c42e3890e 0x4d6243813488f3)) (q (w 0x2012242c48d0909 0x124c495448782e2 0x173e088895a8b67 0x36a2f0c2dd06b1) (w 0x1c414945e38762 0x156c0a0822b031e 0xb5c2c080730a7a 0x212406d86a51372)))) (q (q (q (w 0x17964d187c508fe 0x208a2f3c3a712d9 0x24922f4c4af0962 0x67c0c845ed80da) (w 0x1c42f7c2970526 0x201615082c28be3 0x1a9a2d8c58f0b61 0x3144bb48238a02)) (q (w 0x24ae1dd8938921b 0x24e629e83bd0a81 0xd624adc095046d 0xaac2c9496d864e) (w 0x268e2c1887292df 0x7544f3c85d0585 0x17962f289a293d3 0x1aa2499c2a71265))) (q (q (w 0x17c429f49eb8a06 0x186c0ea87b88be3 0x27b609281270f73 0xc5418b88270d35) (w 0x27c61cb853e93df 0x250a4f9c2650ac9 0x7d43e549f58216 0x27e604a80fa93ef)) (q (w 0x15ea4fdc3b107cd 0x1ac421a869710ba 0x1ac4356854508a2 0x1abc2f286a505b6) (w 0x27fe23a852c93fb 0x10824fec58113f9 0x2341e94a01818e 0x49430d865d07e6)))))))) (q (q (q (q (q (q (q (w 0x2816062894c9407 0xab42bd4a078cba 0x1514505c43f1413 0x15145058696941b) (w 0x3b2508c6af141f 0x99414c861b010a 0x43c0c182c50586 0x17e434b845f0cba)) (q (w 0x284431e84730706 0x11cc4ef838303aa 0x1aac4fe86a505b6 0x1abc2f286ad0d62) (w 0x18f421f8a068307 0xe6c35881831406 0x60e2f286ad0d5e 0x1ee609287b90d2d))) (q (q (w 0x1384501c1a309ed 0x120c508c4d7140f 0x284e1ef89e306a6 0x93c4cb82651319) (w 0x43c32e498d8d2e 0x284c1df898d058a 0x277c1c185f903aa 0x27f435282db08e6)) (q (w 0x1a5c0c1869d0d56 0x18f20c1c6af0bca 0x60c07f8a0f13da 0x1ab435786970d62) (w 0x60e43986ab0bca 0x1a5c35882651101 0x103430d83e90d5e 0x1ab435282db0306)))) (q (q (q (w 0x177a0c1c5830bca 0x66c0eac4e90b7a 0x177e2ec84b2877f 0xea4216498d8b32) (w 0x277e1cb83d0932f 0x1a6c1d487c910e5 0x27f435282db13a2 0x60e2c181830d3e)) (q (w 0xb124f6c43f1139 0x14b24fec2650236 0x23407d4a0f8736 0x2856060842c9427) (w 0x25da508c3211421 0x16040c14a178182 0x31421f84208307 0x17b603985ec9433))) (q (q (w 0x1ee609380ff0f71 0x3be079806301dd 0x286e20f834908c1 0x107a0b4c1690965) (w 0x15142bb4a1d872e 0xf9403683de943f 0x15ec0cd84e89443 0x12dc250419b8aee)) (q (w 0x11d429744e985d2 0x16e42ee819a9447 0x1a6435183630337 0x274c2a284650a06) (w 0xfdc1fa86970d62 0x5622eec4fd0d5e 0x11e42974a258136 0x1a5c4e98462944f))))) (q (q (q (q (w 0x12822eec5dd1453 0x10ec3584a2b890a 0x12822eec5dd145b 0x11fc2744a2f85d2) (w 0x91a519c9871463 0x178c3564a3584ce 0x1aa451985030d52 0x21d44e886ad0a06)) (q (w 0x274c34b45e38bba 0x28de23f89cc9467 0x1a943e282d3130e 0x286c1cb85dd0d5a) (w 0x1a9a51cc9eb0bc6 0xb444f0850708fe 0x1ab420d834701b6 0x28e44f58a1b072e))) (q (q (w 0x135a2eec5e30bba 0x28b42ee45e388fe 0xe7e1cf83d08bbb 0x286e3e284b70f69) (w 0xb4c16e89df1399 0x1a7435287c51436 0x140c354847f10ea 0xb6c1d380da9437)) (q (w 0xecc4e64a2d8d4a 0x178c18f8a2d05a6 0x1aa4352847f1436 0x5a42b24a1b8a06) (w 0x5a62ce85d90ac2 0xe5c2ecc0d10859 0x5a251cc3d1145b 0x1a643518a3905be)))) (q (q (q (w 0x143c43a869d086a 0x1abc35685450886 0x286c35884450c7a 0x177428386a70d3e) (w 0x286c22086b09437 0x8cc12386929437 0x93c043853103ea 0x286e50d89d08467)) (q (w 0x5a21cec39d0a59 0x28c406d4a398a8a 0x1edc4804a3b875a 0x1a94215842d063e) (w 0x13ac18f84d69203 0x17e41c48526947b 0x19740c785cf033a 0x137421780c101a6))) (q (q (w 0xe8416d84eb063e 0xbd42b084ab0bb2 0x110c2a2863d1472 0x1a6435186a5088a) (w 0x1aa451d86ad086a 0x1a9c27e86ab0a06 0x1ac4220869f0a0e 0x28e650d85dd0d5e)) (q (w 0x140c35483af1201 0xfe430d84350d3e 0x1abc51c85dd1436 0x240e1d689029203) (w 0x28da119c23307a5 0xb4c06d49df93be 0x28a250dc6a5146e 0xc341ef4a399202)))))) (q (q (q (q (q (w 0x28ee06d82e90f6a 0xca416d89ff09d1 0x275c1cb83a10336 0x1a6435186a5098e) (w 0x143c34f83f507ee 0x261c35689eb0a8a 0x66c1d689d68337 0x177434f88751202)) (q (w 0x66e35886af1472 0x27422eec5451115 0x240bf419b8336 0x68c16884f682ff) (w 0x11fc2f184e10f8a 0x240610885408f8b 0x261e25483030945 0x156a4ebc24f0581))) (q (q (w 0xccc4f049eb8456 0x23424ffc47f0bc6 0x84414b4a39875e 0x290603c8074947f) (w 0x112418f88e311f1 0x291603782469487 0x98c4034a4780d2 0x145c2b14a4983ba)) (q (w 0x292e18a8a1c8a2f 0x15ea50dc7c51436 0x160c350455f8abe 0x27a434b419b8336) (w 0x18f442e89ce93d3 0x1a5c08b89e8939f 0x26f24f4c5f90c7a 0x1ee434b89e9139e)))) (q (q (q (w 0x66e0cd89d0937b 0x1a943e28427146d 0x29361748a2093d3 0xf7a4dec9bd08e5) (w 0x8341224a4f8762 0x2f403080be94a3 0x27442bf819a94a7 0x113c22682da8337)) (q (w 0x138419f8a0293a3 0x169c0c24a0389ae 0xd9c23245a78b36 0x1f461dc87d094ab) (w 0xb6a52bc4eb09ad 0x1ef252cc40707fa 0x12ec2504a5b87d2 0x28be25d8a2e94bb))) (q (q (w 0x105620a840f05b5 0xe5c50aca1512ed 0xf0419c879c94bf 0x2986105824c8f3b) (w 0x2f2531c22b0ab1 0xb5c0c14a658012 0xecc2a04a6785a6 0xb6a535c20f14d3)) (q (w 0x8341494a6d8672 0x154c103853e94df 0x29ce039853c94e3 0x11fc5174a758a76) (w 0x4d42e8858a945f 0x107c18a85e0826b 0x280c47245e187a2 0x29e617584a094ef))))) (q (q (q (q (w 0xf4253dc10d0cb9 0xee43e44a7d8736 0x186c53d846294ff 0x2a0618d88e494f7) (w 0x2a0e35083e91451 0x16aa542c1a3031d 0xc620f0c1e10b32 0x14b22ccc5af0b86)) (q (w 0x11e41b685b90a92 0x171c2e285d30b6e 0x108419580150632 0x5634c86a3083e) (w 0xc661e383bd0f91 0x1e84195c2eb1441 0x15fc541819b0d36 0x274c00a846486db))) (q (q (w 0x1ac4263839b0336 0x15fc43984950d2e 0x1a7c1b6869d0f42 0x56356857f0d42) (w 0x279a1b6c32114ed 0x119428a88e513a2 0xc841ac89d305ce 0x1aac0cd869b0d4a)) (q (w 0x274c4d586970afe 0x54439836d0906 0x66c34d857f0d2e 0x8ac14940158d42) (w 0x16ae4e8842e8a93 0x209c18e87b714f5 0xfa40cd869b0d4a 0x170e1cd85e08b6f)))) (q (q (q (w 0x29fa2e2c2e51441 0xb9c1ac45c78782 0x1a6c2db832a8ba7 0x27541f245b78336) (w 0xd8423083e907f2 0x66c34d82eb0b6e 0x1e8400a86af0d42 0x28cc4d585b68bc3)) (q (w 0x1a8e18e8a568b6f 0x1a8c4d5c47d05b5 0xfa41fc85c50c36 0x28cc2db848308c6) (w 0x66c34d86a50bc2 0x16de00a86af0d42 0x178619088e30f91 0x16dc471c8751451))) (q (q (w 0x272a2dbc0150d42 0xc9c0ac82d7143a 0xcac41389ef061a 0xf94512861a9397) (w 0x25824e9c3e907f2 0x5641d089d5813a 0x209c186831b05b6 0x279e0b886a50656)) (q (w 0x1aa203ec07d00e9 0x12a453c81711396 0x1f324e5c69f05d6 0x272a4f7c51f0612) (w 0x29e425489ef13ce 0x1a6c47186a505d6 0x121400a86a10336 0x16dc35488230b6e))))))) (q (q (q (q (q (q (w 0x7640ee8592802b 0x272e17280da8b6f 0xb9c06dc9b901b5 0x12ec06d49e78d4a) (w 0x1f1418e89e70f6a 0x28a435040db8d4a 0x279e19988fc8f8b 0x14fa4f7c3b11475)) (q (w 0x36c43949a19342 0x36e0cd869b0d5e 0x14ea4c9c3b11325 0x272c1ef4a1d8aa2) (w 0xecc06a84329397 0x5406d87a0944b 0x21d44f7887281b7 0x543e287a10aba))) (q (q (w 0x1eb206dc0db0d42 0xec44e547ad863a 0x21d618e83588f8b 0x23fa45dc3771175) (w 0xec41f148ff86fa 0x27be28086a89397 0x36e06d857f0d5d 0x105a514c327104d)) (q (w 0x27ba519c2d105ae 0x1a6c19586a70f8a 0x157447146a78336 0x238e40482468f8b) (w 0x1a8454186a70f89 0x246200ac0db002a 0x286c3d040db8666 0x14ca3e2c8730d4f)))) (q (q (q (w 0x12d453c491983ea 0x12a425c89d293df 0x17824e9c2eb14f2 0x10ec34f8a1b886a) (w 0x66c34d86a1002a 0x295e35888731477 0x1abc53bc5450ac1 0x208c53c89ef0956)) (q (w 0x1a6c34e86a90d62 0x274c3574a7b8336 0x1a7453d882313de 0x1aa40cd869b0d42) (w 0x159451682328d53 0x1a7c222863d086a 0x1a8400a85450876 0x1214354857f0d5e))) (q (q (w 0x1ab452b86b11476 0x121435483cf1352 0x1ab43508a571476 0xecc21642338d62) (w 0x10d4411c0d10d53 0x10ec34f84450c7a 0x8cc35080150d62 0x8ce03689e2802b)) (q (w 0x1a86038806912c1 0x26a6250830d0f99 0x5624e9c2e714b9 0xcec16d4a2d82d6) (w 0x295e1cd83d29477 0x170a3efc39b0fbd 0x1a6c00a8a6706f6 0x3b252ec6a50336))))) (q (q (q (q (w 0x33c53dc29300ca 0x1a5614c82a10d2a 0x3aa353c6a712d9 0x1e4123801900de) (w 0x22d430d809712ae 0x49c352824f04ca 0x1a5416088b58d2e 0x160435786970d62)) (q (w 0x1a94533837b08e6 0x540cd869b024e 0x179444086ac8d2b 0x1974085861b0822) (w 0x16043578697116a 0x299c1bd847307d2 0x66c34d81270d4a 0x178443948b5802a))) (q (q (w 0x1ac445a869494ff 0xa6415089728d2b 0x2dc034806b0af6 0xfcc30d80790016) (w 0x15142e2869d14ba 0x54093819b0d36 0xb9452748b58d3e 0x293e108829292e7)) (q (w 0x1a5c45a87c50d59 0x10d42c086af0b06 0x1a7c229818308d2 0x1ac400a86950896) (w 0x1f164df83588d2b 0x21ca45ac08d14ad 0x242c4138a5d863a 0x66c34d8a6706f6)))) (q (q (q (w 0x2a0e00a85830d4a 0x1f341ac831d0909 0x1f7e29487df05a2 0x1f7c4ab89f30c35) (w 0xfa44c78a830d3a 0x66c34d8a6706f6 0x15142c186970d4a 0x1f7e00a85810d5e)) (q (w 0x54533837b0f89 0x1a7c352819b0d36 0x1a741cd87a105ce 0x10d422981830b8a) (w 0x299c1bd87df08e6 0x160c352819b0d36 0x186a3e2c69f002a 0x1794357841113fa))) (q (q (w 0xb4435347df802a 0x1a7c3ef8473086a 0x17e42c1869711c2 0x1ac43e286ad0bca) (w 0x1a94533837b0d2a 0x542c0819b0d36 0x17e417387a08bf3 0x1a6c3e286ad0bca)) (q (w 0x1ac400a85830336 0x1abc2c186ab0f72 0x29fa2fcc0150b02 0x542c185f90896) (w 0x15ea2fcc19b0d36 0x18f434f8695887e 0x15142fc869710ba 0x1ac400a85810d5e)))))) (q (q (q (q (q (w 0x1ac617384828d4f 0x11241ac8a030306 0x1a9c43985e10642 0x299c1bd85290b06) (w 0x1a940cd869b002a 0x1a9e4f487a08307 0x17e420889cf0c35 0x1a5c0c186ad0bca)) (q (w 0x186e00a85810d5e 0x299c1bd845b1379 0xb44352819b0d36 0x1aac0c186ad0bca) (w 0x542c086af0b06 0x17822f2c61b0bf2 0x16042c18a670d4e 0x60c35680150bca))) (q (q (w 0x160c439819b0d36 0xb941ef4015802a 0x66e1cd841e8307 0x179618681770989) (w 0x1f322fcc3370035 0x50427b461b88fe 0x25f4217469b8ab6 0x1b1c28186b88d4b)) (q (w 0x1aae4bd86ce8d4f 0xf92357c1130cbd 0x63451f47b9880a 0x1f7e22c86be8f8b) (w 0x1af242ec2650d99 0x63414b48e1941a 0x26f623f84e0931f 0x1ad24e7c28d0a7d)))) (q (q (q (w 0x22ac0e249e98236 0x27f60e982c29157 0xb02533c0c90b21 0x162a53fc25f0552) (w 0xf92541c1cd039e 0x187404c847d11ea 0x1b0c1f4883307f2 0x23d623186cd08be)) (q (w 0xb6a543c0cb0b1d 0x26ba544c45308a2 0x73c09c4a8b887a 0xc743d741cd839a) (w 0xa5410f82968f5f 0x2a3e3618146951b 0x13f4548c5830d91 0x197c4e086b49527))) (q (q (w 0x2a4c35f83e91383 0x13f42bf86c8952b 0x110c2208168952f 0x18720b4c4fd0a0e) (w 0x5a435f841113e6 0xfa436086b70d6a 0x1b342a28a9505ea 0x1ed436586cf152e)) (q (w 0x141c36285030d8e 0x28aa0b4c30d0602 0x1b1c28086c51046 0x1af431f83590642) (w 0xc04186843b088a 0x10d40b486b9060e 0xdc423042f58d9e 0x13fc34980350bf6))))) (q (q (q (q (w 0x28b60df8a2c93e7 0x2a5629384cf06b1 0x28b454a89f30d91 0x1b1425384a10d72) (w 0x1ae418383e906ba 0xc0418682f502d2 0x197c4d685fa93e7 0x1a4c4d6c7d3006a)) (q (w 0x1b0c4f986c70a0a 0x1ae418082d307d2 0x26b24f9c2f502d2 0xc0416983e90d86) (w 0x1a4c17a81690d72 0x1b2a17ac9f30a12 0x1b1432f87b5116a 0x1af42c186c909f6))) (q (q (w 0x26b635c83590642 0x27ce36384f91521 0x100430e86bb135a 0x5a417a86bf0822) (w 0xfa41868301060e 0xf0c1dc89a082d3 0xb6c17ac96d0782 0x12145168527066a)) (q (w 0x5a436184a1094e 0x140436284f90d92 0x140c35c835d06b2 0xec44b049a18d8e) (w 0x26b620c84170132 0xbd64d682d705e9 0x1b3c17a8a770d95 0x1ae40b483e90b06)))) (q (q (q (w 0x12d436684ab0a06 0x1b1427c86c91342 0x14ea17ac6c70a02 0xb6c25ac3c30772) (w 0xb6a4d0c47f147a 0x26b623f84b510ea 0x255c35d88b50c39 0x1f7c1f486c31216)) (q (w 0x13ec36289ad0d96 0x197c0b483e90d86 0x1f7e17a893d0d7a 0x1b3c35f843b11e9) (w 0x1f7c364857f0b06 0x1f7e17a893d0d7a 0x44430e89570d7d 0x197c36187df13d2))) (q (q (w 0x10ec35788f48fbf 0x160c36786b50d7e 0x1a4c27f86c90afe 0x1af43ef85fb006a) (w 0x1f7e17a893d06ba 0x1aae35a86af0d55 0x1b2445ac5830d7e 0x216c45c49ad89fa)) (q (w 0x344359863f13d3 0x1ad436781c5031a 0x2a6600f80f8952b 0x1b2c0608545152a) (w 0x26b435e89a1085a 0x5a41f486c303d6 0xee41e0865f05ea 0x142c34985070d8a))))))))) (q (q (q (q (q (q (q (q (w 0x1abc367857f0d9a 0x1b2435a85830d7e 0xb5c3ef86b909fa 0x2a564d686bc9343) (w 0x17ec2e780c1085a 0x1b242c186bf1342 0xee43ef86b909fa 0x197c1f482d70782)) (q (w 0x26b41d786bc8fbf 0x105c20c809907ce 0x1b242bf83e908be 0xb6c43a86b909fa) (w 0xbd436181690fbe 0x2a6e2c186be9343 0x1ae427e86c91342 0xbd43ef82db10ea))) (q (q (w 0x173a17ac1690d86 0x1f7e35e865f019a 0x197c35f87bd0d69 0xbd41b083e908da) (w 0x1ef60f581c485eb 0x20124d0c18d0529 0x11fc25a4a9d83a2 0x23540ae81c8953f)) (q (w 0xbac53e86ba9543 0x2a8e16e83e90d8a 0x1aaa552c529128d 0x10d44e046ab87d2) (w 0x1af419083e911ca 0x2a7c4ef46ab8d56 0x160416e83e90d86 0x13ec36282eb0d76)))) (q (q (q (w 0x1aac35f85830d92 0x13ec55149c185ea 0x1b2c17a85830d92 0x270635586bf1382) (w 0x11a44e085e10d79 0x15e2355c6ab0d7e 0xf0447b44cd899a 0x71c45381c891ef)) (q (w 0x270635589f2914f 0x23d24efc2230169 0x344357863f088a 0x15fc21686cf0d6a) (w 0x1b0c18d82db0772 0x1b1c27c86c902d2 0x23944e086bf0d56 0xf042bf841691eb))) (q (q (w 0x1b240b489c111ea 0x140436282eb09f2 0x23d617a86ab0d8e 0x13e436483e91169) (w 0x23d435e86ab0d8e 0x1aac54b86b88d57 0x23d60f581c6916b 0x1ad42fd83690fa9)) (q (w 0xadc11747d583d6 0x9dc06880d500de 0x128c3db8153151e 0x10ac21684cf138e) (w 0x149c27689ad0d7a 0x140c36383e90faa 0x13f436485070d8a 0x1aac35c850b0d26))))) (q (q (q (q (w 0xf0c1e283c1116a 0x1b0c0b482db0772 0x1ad41b08a5a82d3 0x54c251416982d2) (w 0x5a60b4865e84ef 0x1ad4435810d1025 0x1edc1ed861d0cbe 0x70c0c689350d66)) (q (w 0x1b3c0b487d5093a 0x1b1c17a83e90d86 0x1b2428386c50a06 0x1ae4285869309fa) (w 0x5a645a86cd0d56 0x149c24c8a3d1529 0x1b2427585070d8a 0x1f5428186c709fa))) (q (q (w 0x13f4364850b0d26 0x1acc21587de8fab 0xcc41c488470bf6 0x28cc1ec87d50f3a) (w 0x1b0c22f816909d6 0x140c36382f507d2 0x142c34984fd0d92 0x2a6c45a86ab0d72)) (q (w 0x1aac35c84fd0d92 0xbd6198832682d3 0xc8a215c36908cd 0x1384355c4d9066a) (w 0x1f7e06780ec8fab 0x16402d817512a5 0x1f7e03f87de90d7 0x281a45ac17102b9)))) (q (q (q (w 0x29a24a9c5e308fe 0x154c29e49ad8422 0x54c0e149c1840e 0x3b40d5801a93e7) (w 0xc5c2114a0781d6 0x29a617382da94b7 0x2a5616d83c10859 0xd6254bc2ad0c75)) (q (w 0x22c42544a9b86fa 0x23761f488dc9163 0x12d625a899b1271 0x694551c21f0571) (w 0x2aa612b8236954f 0x29b2555c06b0525 0x29b6219842f0776 0xbd41ae4aad85fe))) (q (q (w 0xd743e883e485eb 0x2abe1d788e88fa3 0x2a52558c3ad0a81 0xf9c1f189150602) (w 0x2a5648a8a949567 0x92a55ac1df1009 0x52411d4ab782ae 0x12a40b881589573)) (q (w 0x1e405c4abb8942 0x138454284d6957b 0x2afe17584a8950b 0xd6a560c305016d) (w 0xb6a556c35f155a 0xbac55d4ac385d2 0x27960e989e4958b 0x1d921cac3390729)))))) (q (q (q (q (q (w 0x2b1e246848f14f2 0xbac47987d112c1 0xee41ec87d28fa3 0x2b260d684f691e7) (w 0xf9c1f182e91529 0x2b361f487f49597 0x912567c3e907c9 0x2b4e1258ad180d6)) (q (w 0x228a56ac06d0a7d 0xc0c17848a3811e 0x2b6618082f095af 0x14ba3e5c7cb0581) (w 0xcd42704adb88ee 0xcc2fb4add89b2 0x9430040298052 0x3ea014c0290cce))) (q (q (w 0x25ec3794adf8066 0x2b8e04a83d295c3 0x1bd433181110bfd 0x199c061864695cb) (w 0x30c32a4ae78daa 0x1362574c6e50cea 0x2b2414a4aeb89da 0x198a564cadd09b2)) (q (w 0x27b2576c6ef0066 0x20fc0a349ed8a8a 0x227c33b4aef8cde 0x2bce337814695e3) (w 0x1be457ac187028d 0x2be637c814695ef 0x202257dc43f0aed 0x227a57ec53d1272)))) (q (q (q (w 0x2c063218aff888a 0x1bd2581c15d0385 0x8f413a4b058b06 0x119211ec16d043a) (w 0x261c1764b0786d2 0x2c2e21f889e9613 0x1bc2586c47f0951 0x128a587c6fb05c2)) (q (w 0x88c1484b1188fe 0x5cc0b681c29627 0x7240c488a6962b 0x61c4698294962f) (w 0x2c4e10e8b129633 0x2c6e21d843d0cb5 0x185a58ec6df028d 0xb8a58fc65907f2))) (q (q (w 0x23a2590c5930bae 0x24541924b238762 0x10ec21043258866 0x2c9e21d889e964b) (w 0x2c6c32584450ea5 0x236646c87289637 0x1592594cb1b08c5 0x5b40e34b2b87d2)) (q (w 0x2cbe1b889d8965b 0x1f52598c0cf0525 0x63427047d5831a 0x27c62a189f09667) (w 0x2cd616882d308b5 0xa4a43dcb1b10f5 0x2cde06a843300e6 0x14fa59cc8970ac9))))) (q (q (q (q (w 0x19ca59dca4f00e2 0xe2c16d4b3d89ca 0x7945794b3f870e 0x6245754b4183d2) (w 0x8040a384831687 0xb5c1c94b45841e 0x4ec0c98b14968f 0x2d2e00580b69693)) (q (w 0x19ca5a6c93905b5 0xe3416d4b4f8a02 0x2d4e069842c96a3 0x19aa5aac30d0989) (w 0xddc43a4b578876 0x13ec4b0867096b3 0x1ed25adc675106e 0x2a125aec30d0602))) (q (q (w 0x8445798b5f82a6 0x11fc29d85410aa6 0x54c27f865c96c3 0x1a8c25e86750946) (w 0x15442a982db15e6 0x11fc539847f0cde 0xc744dc465d85ce 0x19bc32e81a30bc6)) (q (w 0x2b744dc465d85ce 0xb9c23f866f0cba 0x26e625e84a28cbb 0x178c2778b6115e6) (w 0x15442a982db063a 0x11fc337865d0a76 0x2bec31d465d85ce 0xecc038866b01e2)))) (q (q (q (w 0x29d42a1855b0456 0xd0c33d89cd00ce 0xc742f184e3067e 0xd0e23f866f05ae) (w 0x2bcc25c8b5f0945 0x13844a981a30422 0x18ea539c47f0bc6 0x27740d080f1132a)) (q (w 0x265633081f5031e 0x2d0457984b90a4d 0x265626989951686 0x10ec4ca891709b1) (w 0x18ea4cac5830cda 0x24cc0d781ad01e2 0x277633d84e309ee 0x62457dc4c51245))) (q (q (w 0x5dc0e34b418276 0x2bcc0c781530946 0x26544ee88491682 0x844107806f0cc2) (w 0x19ec539835706a6 0x150c2aa83cb0cd6 0x24e41d5853b0f92 0x19741a182db1256)) (q (w 0xd0e23f866f05ce 0x261c25c8b5b05d9 0x2bcc0c781530946 0x273232ec34308fe) (w 0xbb4565832305ae 0x4ec0c489230606 0x83c037806b0cba 0x11fc33780730412))))))) (q (q (q (q (q (q (w 0x2782181c2110686 0xec417682d10766 0x11fc26983030a82 0xecc19143038686) (w 0xd0c33782d3139a 0x197623f830315ba 0x1bc0358acb05d9 0xb6c49c8343074e)) (q (w 0x19bc1818add0cba 0xc0c56e832308fe 0x29ca181c34308fe 0x24e41d1853b0aaa) (w 0x91a32ec47f05ae 0x19744e6499595fa 0xc0c23f866f0762 0x19b2181c34305da))) (q (q (w 0x91c32f465d8b06 0x2ec30c83f3116e 0x2024039806d00ce 0x19a453a8543139a) (w 0xb4c18082e9060a 0x11fc33786790606 0xd0c2bf88368607 0xb5c19143038606)) (q (w 0x13ac25b82da8687 0x1314168895293bb 0x154c53a4a7393ba 0x29d42aa8a7296bf) (w 0x68c2698af316be 0x11fc25481710cde 0x2aea539c3030f6a 0x27340368b61848e)))) (q (q (q (w 0x884113866f0aaa 0x11fc1818b5f14ea 0x18ec40f80ec96c7 0x107c06384350876) (w 0x19a44d98619084a 0xecc1d880710cd6 0x197c5b181b30fde 0x19ec1cb806d048e)) (q (w 0x8ac113822d139a 0x19e42a185550442 0x11fc3378b5f14ea 0x8b653985e3062a) (w 0x14dc2ad856d16c1 0x8b45798189077a 0x12a403687b502e2 0x1cc29e847f0606))) (q (q (w 0x83c55d43bd88fe 0x14dc1de85408a6f 0x5c41168af30312 0xc0c3da847f0952) (w 0xef60d98aba845b 0x277457982091271 0x12a40b8866f15d6 0x8b426c83030f6a)) (q (w 0x154430d453788fe 0x12ec16d456d85a6 0x1cc29d856d139a 0x2b7418187b50cde) (w 0x15b629b847f045a 0x24e416d84bb0d35 0x2b7429b856d0a7a 0xc0c3da822d09b2))))) (q (q (q (q (w 0xd6a116c66f08fe 0xd41ad43038642 0x50415b44bb8706 0xc2426242b5856a) (w 0xfbc1f9862a856f 0x18dc1f8875e8a6f 0xfe4313456d8a6e 0x15b62b6873f0e62)) (q (w 0x1d7221ec43d1401 0x150230dc63507e2 0xc2c006481f8902 0xe041c780289403) (w 0x29ce11686768053 0x2bae0bb8171038d 0x51a5afc1011391 0x2d86246848102a6))) (q (q (w 0x2d8e21a842d10f5 0x19b25b2c3050019 0x200640085f70242 0x13725b3c18d12b1) (w 0x30c1404b698676 0x20c05f4b6b854e 0x23de20088f696db 0x13d25b7c3c714c5)) (q (w 0x200457244f58922 0x1f7e15787de95cb 0x27324eec49113b9 0xb242cc486790ce) (w 0x273608c89848b33 0x17122f4c4890bd1 0x84459d4b71880e 0x2dce08f893e9677)))) (q (q (q (w 0x14f25bac429064d 0x12ea5bbc9390ab6 0x93c4414b798642 0x2dee17687b49107) (w 0x22d25bec3211559 0x29f43794b7f893a 0x2e0e19883229703 0x123416c849113c1)) (q (w 0x2e1e10f8246970b 0x2e2625189870989 0x16c5c5c3370039 0x46008858e971b) (w 0x227a5c7c18f09b1 0x160413d4b91886a 0x2e561cd84249727 0x2e5e26c8add09ed))) (q (q (w 0x12a25ccc773028d 0x15143a04b099612 0xe40e34b9b8e7a 0x2e7e0c481c2973b) (w 0xd725d0c3351125 0x10c25d1c1c7090e 0x26c1234ba58752 0x2ea61068afc974f)) (q (w 0x29445bb81550901 0x114c4854bab841a 0x1dbc2a28776975b 0x51a5d7c1470ee6) (w 0x7fc0a34bb1891a 0x11de23b85329767 0x2ed63c785450f15 0x2ede32c843f0ea1)))))) (q (q (q (q (q (w 0x168a5dcc5450d99 0xeb429d4bbb831a 0x2efe069842e977b 0xa5c14a82b11765) (w 0x2f0e10682909783 0xf8c1f3830111f9 0x55c034824c978b 0x2f261f98a56978f)) (q (w 0x70a5e5c069052d 0x6a426c4bcd834a 0x10fc2ee4bcf972e 0x2f4610582928bbb) (w 0x9125e9c09d048d 0x5545d94bd582ae 0x15ea5ebc2470496 0x19c24f8c42113e2))) (q (q (w 0x8b43394bd989f6 0x2c545d84bdb8cee 0x15244b54bdd9626 0x2f7e2c186328a93) (w 0x51a5f0c5451411 0x14143bc4be38e42 0x30c3254be58a12 0xc5c4aa4be7819a)) (q (w 0x2540458626862f 0x2fae0fd823697d3 0x2fb606380cd0c75 0x2fa430e808d0d75) (w 0x424086860697df 0x2fce3aa814697e3 0x51a230c3f908c1 0xeb45594bf58eca)))) (q (q (q (w 0x2fde035853e9567 0x25aa5fcc0950471 0x228a5fdcba90ad6 0x2f345ee48a3829a) (w 0x2ff61c28526979b 0x95c5ffc10b0581 0x136428e8bce9803 0xa0400981848a3b)) (q (w 0x2b54123418584fe 0x1ac56a4c03841e 0x283e23a8a0e95ab 0x247a602c02501f5) (w 0x12c006491f8736 0x14143924c078616 0x5cc0f84c098a16 0x1640ba81f09817))) (q (q (w 0x42c3384c0d80b6 0x83429f4c0f8c5e 0x266e039899a9823 0x16a489c1411225) (w 0x1fea0d7c1af0352 0x134c5fe4c13803e 0xd40e2835b1746 0x180c4328ba3870a)) (q (w 0x72c378849503b6 0x15142a68134982b 0xa845dd86d6826b 0x1bc43a08c178532) (w 0x110c0ea85789833 0x180c0eb81350af6 0x1ccc38488651746 0x306437887410d0a))))) (q (q (q (q (w 0xfdc1fa87390396 0x1cfc39d85830e62 0x142434e8495182a 0x159a60ac73b0e72) (w 0x1bc439f84b104c6 0x306e22085bc8963 0x180c0eb81350ac1 0x1ccc43284971746)) (q (w 0x1d0439f84950d0a 0x1a7425881cb0de2 0x1cec60a87390a12 0x180c09082c2892f) (w 0x1bc42c187311746 0x125443287391832 0x2012258c73b092e 0x63430186d70242))) (q (q (w 0x11d4258851d03d6 0x1d042c187310e72 0x125e24b873b0de2 0x1a72258c2a912dd) (w 0x125e27d84970a12 0x189a4b7c1130cd1 0x20bc1328c1590e2 0x6b42d14c1d849e)) (q (w 0x307e0c684d9172e 0x30862a1896b1735 0x2512611c96f0589 0x309e3f18c2580da) (w 0x1f8a24bc501092d 0x13ec39d47e380da 0x61224bc4970afe 0x11042df4185842e)))) (q (q (q (w 0x2fec3f142178886 0x2b4455b47e3928a 0x20bc615c1571853 0x1cdc4038c2d849e) (w 0x30be36b8581092e 0x164c0ca818f172d 0x30bc4038a4904be 0x11d434287330dae)) (q (w 0x125c23c85d70e72 0x160439f85830e76 0x30be27f869c900f 0x1ce423a8807183e) (w 0x912403c5830e76 0x2ea46134c3195fa 0xd961fb8364984f 0x201260dc4431835))) (q (q (w 0x30d63988c3392de 0x1aea61bc6d7100e 0x164c12a8261182a 0x93c16182a90556) (w 0x25bc34287331846 0x175c4038731186e 0x1a72130c49708f2 0x201e39d8c1f03a6)) (q (w 0x16dc4b781850581 0x1cc439d81d303b2 0x1a1439985810afe 0x1cea0c2c2a10b52) (w 0x4d412f82a30a2e 0x1cec52481d90b6e 0x61439f86850e66 0x125c23c85d704c2)))))))) (q (q (q (q (q (q (q (w 0x25bc61682c0826b 0x1a7409a85830e62 0x9840c282a10e6e 0x4d624b84790bae) (w 0x29fc2c1896f0e61 0x4d40e98a830e76 0x1a1439981850e7e 0x125c23c85d10bae)) (q (w 0x55c417413584c2 0x63460c81c30582 0x25bc53f8a830d3a 0x160c2bf87310e7e) (w 0x1ccc09a86d7100e 0x1ce439b84750d0a 0x72c24b84790ba2 0x83c618413584c2))) (q (q (w 0x125c39b847502ae 0x15fc27c873a830b 0x15142a68b2084bf 0x13940ec81dd0af2) (w 0x1cec27c813483b3 0x25bc0c288a883bb 0xb8c2e88a830d3a 0x1ccc5cd85450a9a)) (q (w 0x61639f84970d0a 0xb041278bd5105d 0x13242bc426192de 0x1cc46198185026a) (w 0xa840ee857f0b06 0x30842bc41858dae 0x1cfc23a82bf105e 0x4d4272818504be)))) (q (q (q (w 0x1a14399873b03b2 0x4d412f873f092e 0xa8e282869c83b3 0x189c1278871105d) (w 0xb8e4b78b730582 0x1cfc0ec85830e62 0x7660c2813504be 0xa4a12fc4b904ed)) (q (w 0x139606784c9840a 0x168c0c3825f0b3e 0xa8c24b873708ea 0xa64156864903ba) (w 0x4d609a818503b2 0x1d02003c007025d 0x2bac5c4412f826a 0x4bc37841358946))) (q (q (w 0x55c2b88ad2825f 0x1d0460b82c2830b 0x7662c0873112de 0x7640eec4f90e71) (w 0x2e240bd8c2883b3 0x1cda151c81b02ae 0x76428782a309f6 0x305c15f44978de2)) (q (w 0x764417874103ba 0x2b4a0ecc6f1092e 0x76461741dd849e 0x125e14c85a283b3) (w 0x201436b45178586 0x16a6034898e8a9b 0x15322e8c20b14c2 0x93c15f454d92de))))) (q (q (q (q (w 0x14bc0fa8245100f 0x1cc42c0873f1736 0x4bc3a082a10a9a 0x1cf427d873702ae) (w 0x11fc0ab85d10dae 0x153639c84fb0e6e 0x1a722e8c1570ba1 0x160461a454d8a9a)) (q (w 0x7ec2978b9b0e7e 0x22a63a0873d025e 0x1bc44b7818d0a2d 0xa4414c82be8a2f) (w 0x20bc5cd852f03ea 0x145c39885810e7e 0x4bc45486d7031a 0x11fc39e86bb0de2))) (q (q (w 0x1ce40ec84fb0e6e 0x1bc40ec854d0d3a 0x145e01a830283b3 0x1f922a6c0970c4d) (w 0x13fc0ec46bb849e 0x22a60ab8ad083b3 0xd720ecc4f903b1 0xecc4684a49803e)) (q (w 0x55c01a88a695a3 0xc5421d89549643 0x1cc450884d70e5e 0x267260ac7410b02) (w 0x13dc3348c15093e 0x7140c681890dae 0x1c6401a87af038e 0x143c27d84fd0e6e)))) (q (q (q (w 0x1a740ef86030396 0x1ce437881d903a6 0x2e6c104853c933b 0x12ec2b184d50a86) (w 0x20bc2cf873f0b0a 0x7140ab81530312 0x1cdc38c8035038e 0x143c27d851309fa)) (q (w 0x180c0e9869d0396 0x1ce437881d903be 0x153455b41d9933a 0x1cbc41186488a27) (w 0x153621a843b088a 0x29420ecc4f903b1 0x2676127882f02ae 0xab414980cf0c91))) (q (q (w 0x3343344c158532 0x30d260bc72f0846 0x1cec37887410b06 0x308c3784c1983b2) (w 0x76439d85830e62 0x15fc39f86f1183a 0x306436b81d90e76 0x160c2a687309833)) (q (w 0x5445a2454d8e82 0x2d1604b824b048e 0x75c2c9850d092a 0xd1c5d1860303b6) (w 0x15fc34287350e66 0x1ce40d9873b0de2 0x1ac55b450d8396 0x189c286886504c2)))))) (q (q (q (q (q (w 0xb045b9824f105e 0x30642bf873f14fe 0x1cc44b787410542 0x76439d86f10b06) (w 0x93c289882e8a1b 0x140439b82c116e6 0xa842bf873f0a1a 0x160c398896f0e82)) (q (w 0x1b5c0ec873b0de2 0xc541908c168a1b 0x1c6423f8a850a9a 0x142428587390e6e) (w 0x1cec34e86d70a0a 0x2a0a289c50d03b2 0x14bc1ce81f90b9a 0x2e6c44f843b0882))) (q (q (w 0x143434e85130e7a 0x1a1439986d70542 0x1d042c18731025e 0x1cec2bf873f0de2) (w 0x20ba0fccc1903b2 0x984313824f168a 0x1ce41088b730582 0x25bc2bf873f0e6a)) (q (w 0x160c39886f103f2 0xb02130c1d90e76 0x9842808737133a 0x1bc40fc896f0afe) (w 0x76439d85830e62 0x8441738b4c84c3 0x11fc61386a31576 0x142c39c87370e32)))) (q (q (q (w 0x1cd434e85050a12 0x84460a439d8afe 0xe7413086f10e82 0x9860fc81d90e76) (w 0x160c39882e303f1 0x1cec2bf873f0de2 0x223c60a42e383b2 0x15fc39f8b9b025e)) (q (w 0x7e43a082610e7a 0x76439d86f105c6 0x2c54589827a825f 0x7e626a843283b3) (w 0x161a130c2a11349 0x54c4dc42e38192 0x15ea286c47f073b 0xc7426e4513886a))) (q (q (w 0x43c55a44eb89d6 0x164e06682808a9b 0x2a02301c2591025 0x276c0e246278892) (w 0x1a7604885868d0b 0x162a399c00b1511 0x140439b45a58b4a 0x1e7c1ca835a8e6b)) (q (w 0x20be0e98804872b 0x44c432c2a113ad 0x25be18e835a911f 0x14ba4cec5090e6d) (w 0x175409c84790a8e 0x26965f786688a5f 0x26e621d80cd13e1 0x227a4edc2a1164d))))) (q (q (q (q (w 0x6d41614a838542 0x26e20dac2a104c2 0x1372130c0cd105a 0x6a426e482d8312) (w 0xe245a849b9833a 0x2d1604387a6964f 0x2d3600f818110a9 0x27125a8c01700b5)) (q (w 0x88c12249c582f6 0x28343244b9b843e 0x305601987fa9747 0x2da60bc15115a5) (w 0x151432d430b8616 0x21b43bc4c198cae 0x96416047f98ff2 0x1e14281872890db))) (q (q (w 0x2b865708704983b 0x7f2610c2590c7d 0x10ec3a845b18b62 0x27e433d4c238f2a) (w 0x25ec35e4c278d9e 0xa5c0cf82b89853 0x30642b24c2d8526 0xb1c16583d6985f)) (q (w 0x4ce09985b09863 0x214c33a822d17b1 0x30ce1f48ae28b63 0x137261ac43b0af5) (w 0xab432344ef89de 0x30e64bb86ce986f 0x8b642c822d10ad 0xb7e16f83ed07a9)))) (q (q (q (w 0x198c00a8aed01f5 0x30f627c874c9877 0x1c9a61fc01f13f1 0x32620c50309f2) (w 0x14243914c438622 0x141c3b24c458a16 0xb542478721138e 0x12f42534c47891a)) (q (w 0x312e0f181c49893 0x217430e4c4d830e 0x239c310485d9166 0x23c30c48e79166) (w 0x1b3a627c3cf17de 0x25ec3144c299852 0x79c0a881c698a3 0x2413980ba98a7))) (q (q (w 0x315e12c87e498ab 0x1b2262cc76f028d 0x13fc3934c5b93f2 0x9642fd4c5d8a16) (w 0x25dc3644c5f8c26 0x185421d860498c3 0x2d5e5ab867a98c7 0x319632a82ad0f1d)) (q (w 0x319e32a80c50e99 0x31a632f886d0cf1 0x1d0a635c9f902d1 0x1f9c3314c6d8fce) (w 0x30c4bb4c6f8de6 0x31ce5ed867098e3 0x1bca63ac15515a5 0x44c4bb4c778ff6))))))) (q (q (q (q (q (q (w 0x1cbc04a86bc98f3 0x15ec19783be98f7 0x7b45a843bf8aee 0x2d4608982c48aef) (w 0x44c63ec1b90589 0x3206486865898ff 0x3192641c3ef12f5 0x85a642c2c10fca)) (q (w 0x8840a34c878962 0x1e8423f88728443 0x322e00c80ea9913 0x3236226808501d5) (w 0x2d42647c0830169 0x9ac5324c9184b2 0x99c1018ba694cb 0x62c27681b09927))) (q (q (w 0xf2405b41b1802e 0xabc5794c958782 0xabc5f14c978562 0x308432c4c998c8e) (w 0x1ae412c872a9843 0x2a3c12c8b989937 0x103c04280b8993b 0x32861cd8532993f)) (q (w 0x10ec3a54ca383f6 0x6ac0754ca58f12 0x41c4864ca78566 0x32ae52b86f29953) (w 0x51a656c1070c85 0xee420b4caf833a 0x1bac3fd867a882f 0x32ce083895c9963)))) (q (q (q (w 0x188265ac9770cd9 0x186265bc113021a 0x51a65cc113023e 0xcc5094cbb8eda) (w 0x18941fc872a997b 0x33063a38146997f 0x1e52661c3f90dd1 0x187a662c63907f2)) (q (w 0x111432c4cc39986 0x191c222872c998f 0x331e66387949993 0x476088811d0c31) (w 0x4742fb810d0be5 0x332e1908a84823b 0x1d24666c97b0f01 0x33461078bd2999f))) (q (q (w 0x1d4a658ccb10ea5 0xf92669c6eb019a 0xce422a4cd59352 0x336616b841899af) (w 0x1ba43ca8b6b0cb1 0xbac5638cd499b7 0x3376256865099ab 0xbac56389a90465)) (q (w 0x125466a4233892a 0x337e24784a099ab 0x338604e820b1249 0xf92671c09d10dd) (w 0xf6c49a4ce585d6 0x33a60fa8b6a99cf 0x2522675c0d101d9 0x7d466d4949812e))))) (q (q (q (q (w 0x33b64c9856c99b7 0x192a0adc15b15a5 0x2cc2677c95d0f4e 0x193c0a34b31841a) (w 0x17d41b8865499e3 0x185c1f8864899e7 0x2dd61998b7499eb 0x313a272c2af09c9)) (q (w 0x1ac3d54c4f8462 0x15260ff85488f57 0x2e1a0d8c1ed0361 0x122c0ea4b878446) (w 0x122e10885f083ab 0x2eaa2f8c10f1809 0x11fc29d4bab827a 0x6c615881b0980b))) (q (q (w 0x2d1a67bc10712e1 0x2ed413c4b4785a6 0x9e6319878d0e76 0x195267cc1a3028d) (w 0x1c2267dc6750202 0x6b45cb4cfd9862 0x1b5c1f786da99ff 0x1dec28387268daf)) (q (w 0x295a3ccc7991a03 0xdb43cc4d0387de 0x1e14280877c9a0b 0x1e2428087809a0f) (w 0x1cd639a87389a13 0x342e68388811a11 0x34363ab85070e39 0x1622687c5070e59)))) (q (q (q (w 0x2392688c1c509a6 0x1d02689c57d086a 0x1b823a0c76107de 0x194a68ac6e30a02) (w 0x1d2a68bc6510a02 0x183268cc7490a02 0x2cbc2fe4d1b804a 0x34764bd874c965f)) (q (w 0x2b7a119c23319a9 0x2d3c3384cd5810e 0x347e2818722969f 0x1b82687cd0f0f01) (w 0x1d5a690c6e509f6 0x2fca691c75b09f6 0x34962cf8b9907de 0x1d6a693c4350f91))) (q (q (w 0x34a63c6873b07de 0x19aa36bc6d70dd1 0x1dfa695cbed17ce 0x2112696c78d09f6) (w 0x32e43314d2f813a 0xa8461a4d31996e 0x8343e1892c9a67 0x34d604e89248f87)) (q (w 0x1f2269bc0730499 0x117c2c24d3992fa 0x1e409180b49a77 0xfbc1f1812e9a7b) (w 0x32b43314d3f87d2 0x35060fa8284995b 0x3a26a1c09d14c1 0x82c14b4d458246)))))) (q (q (q (q (q (w 0x16226a4c18d1a8f 0x145416244df89be 0x44c31d451588ce 0x199a08cccad0232) (w 0x19c2656c6ef0226 0x2d26a5c6fb0226 0x46244cc0b91132 0x2c02c4d4d819e)) (q (w 0x841b984669a9f 0x16e42df85cb0b22 0x1e9c0028567095e 0x10dc21c82650ffa) (w 0x304c26f44af88c6 0x1edc2e282da89bf 0x2c413d459188fa 0x93403a8151044a))) (q (q (w 0x83c1d88cd11326 0x140437e40b1813a 0xfbc39e45c58df6 0x1cdc1f78cce8ffb) (w 0x1cde00a8ce10a12 0x1cd2667c97b1a11 0x3524667cccf07de 0xa645e84d518e6e)) (q (w 0x338c12785c50582 0x1cde39b8d491aa2 0x1a7e3a485090d3d 0x352468c4d518e6e) (w 0x1e0239bc7371aa2 0x1b843be8d5193b6 0x1cdc00a85090df6 0x542848ccc9aa7)))) (q (q (q (w 0x83c69a812f07de 0x276c6844d359aa6 0x355606684de9aa7 0xfbc6abc97b0dd5) (w 0x236469986ee9ab3 0x35545ab4d338e5a 0x141c699839b08c6 0x4bc6ac83ef1aab)) (q (w 0x354437d4d5b8e6e 0x4bc6ac8d5b1aa3 0x25ec3c94d5b8e6e 0x4bc1f78d5b1abb) (w 0x354e6a985c49ab7 0x11f42c888bb12dd 0x32c4257801f0c72 0x1a443bb87750a1e))) (q (q (w 0x34cc5ab84af8e2e 0x10ec3c087050a0e 0x35746ab8d5308c6 0x34ce39b8d5b1a76) (w 0x2c740f284ed0a4d 0x203428082670dc6 0x203636f86e11986 0x99c2c884db15f1)) (q (w 0x2c7637c86210dde 0x33141338b430b69 0x2c761fc8b1d13b6 0x354c58e85071aa1) (w 0x204c3c94b1d8906 0x93c69d8b1d0e02 0x2f4c0a88487101a 0xf941d280731a6e))))) (q (q (q (q (w 0x27469983e91a7e 0x34ec69a87371ab6 0x2c764bd8704901b 0x1e403a839709bd) (w 0x21ec4a18639012e 0x1cb433d80cd08c6 0x4bc22f850712f6 0x203439b8d57041e)) (q (w 0x2c409783ef199a 0x1d22058cd35101a 0x5440e144df8a12 0x305c0a3480d83d2) (w 0x48c00649438402 0xb4c1dc80b90176 0x90c03a8151076a 0x15ec43d80791286))) (q (q (w 0x93c1328629012e 0x1d4c2a282a10582 0x1b643a386f308be 0x5468c8b430e9e) (w 0x1cdc0588d3b09be 0x250c12343b98906 0x2743a382c1049e 0x1bcc36c87530542)) (q (w 0xee434f8d191686 0x1cdc0588d3b0906 0x9943ec86288773 0x1d4c15082c1049e) (w 0x2c41dc86d90de6 0x142434b40b18e6e 0xee637d85c51a92 0x10b4105806d0f95)))) (q (q (q (w 0x2c45e882990772 0x34bc39a43b992fa 0xee41f783e90162 0x33841f7899c89bf) (w 0x137c6a483b9002a 0x137e5f280148773 0x14242858ccb0e45 0xee426f80150906)) (q (w 0x34bc09744df8162 0x22f234fc3e907de 0x1cde26b842f09c6 0x171428386ef0642) (w 0x1c0438285450df6 0x1cc4e148bd8906 0x10d4127842d1287 0xa84231899d8582))) (q (q (w 0x1b524e1cd091a2a 0x2e2661c6e10a0e 0x267444f4cc58246 0x1cdc1908cc30542) (w 0x138c68947378a8a 0x141c394832109ae 0x1cdc373877d0542 0x1cde45e89c30906)) (q (w 0x13840e0806d1a6d 0x1cb41908aad0866 0x1cdc3c087770a0e 0x137c45e84831386) (w 0x2c434f80b10772 0xc0418280ba8773 0x1cde58786ee89bf 0xee605886a90771)))))))))) (q (q (q (q (w 0x2c6058869f12f9 0xee2354cd1f0ef1 0x22ec1ac40b18162 0x1dde0678b288773) (w 0x342c667824f17a5 0x1de6058806f1a32 0x22f603480711a7d 0x190a3bcc0b10ef2)) (q (w 0x27a24cec705088a 0x34542e28d170a8a 0x3540688d071a12 0x7123bcc0b10ef2) (w 0x147427083e706ae 0x6343ea806900e2 0xe6c592451d99c2 0x1bc45d1873c9387))) (q (q (w 0x1d041f7872f019e 0x1de422f851d0eee 0x2c406a80b10906 0x1e046aa87928a3b) (w 0x1cbe0978d5912f6 0x1d4c36c82a10f95 0x1bc39787778de6 0x1cbe058851d00d2)) (q (w 0x1e0437584af0cf5 0x1de469d8b1d12f6 0x1a439788e9068e 0x1ddc058851d00e2) (w 0x1474058806f00d2 0x2422257c0b1117a 0x1c043828643133a 0xab445c472f8da2)))) (q (q (w 0x191c693857a8eef 0x1944320850710b6 0x261460c47cb8eee 0x34e439647cb8f96) (w 0x1cbc3e587810a0e 0x12bc34f807101a2 0x12be05887790a3a 0x1aa428085070e49)) (w 0xa3b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950939722104838),(3,10847144907794660253719),(8,14942200505962955137030),(10,1425454),(19,355801964828868625),(20,1085491219280551951),(62,7859258829188887683222),(88,74961887142624317550632992),(109,1026942225236975816),(119,990895282853224588),(140,10469777441),(142,83572548182049),(151,1753174),(153,34456821090472030252384262),(154,74962256293718159898493070),(156,14905419600110310195234),(167,12027736546106405347334),(173,1035929081647317160),(180,14564114486),(191,70124486732194071539032209),(193,972895731106570441),(194,1121524415823536303),(205,517964540790104138),(215,8744693534779314937998),(216,8892389092256384262289),(218,37782289463144991374442527),(230,122105197422654854925770786),(234,277331515939597768003812868140),(236,9150427335406826897560),(238,12282282041),(240,2271877479334687806636249575604240),(252,8670992152169519866010),(254,1378164162030895155),(267,123315045737123898500644930),(272,1103507265045233832),(278,16309141534),(281,9150666051479267893455),(286,136351858450599),(303,1085494518957334697),(304,73446855664506345412321311),(315,1044962122311000233),(316,74962330121220252769321016),(337,9150666051479267631279),(346,12685099164),(347,1117024664621293736),(359,14794739153262386675778),(367,436896997912944662),(369,117570471193471488694116358),(378,8634058125027915120782),(385,1058466322915647630),(389,65289705903524282327285908),(395,3948017612972643278879),(396,1103511116020621519),(402,1053962723422486682),(405,127008090284239),(417,119861063303371),(434,544988886527975456),(438,1080993118353580239),(445,1026944424327389391),(458,72543814313632103021019278),(462,1121523315976298665),(463,102158438020457321854566470),(476,8892357580805170086086),(478,1040455772025569327),(479,20771540470983943131799324541116284994),(496,8412683686993852940441),(522,1121521666105114777),(523,9150593986187843231944),(533,436897547668422673),(542,436899197137412125),(555,123160135155868),(556,508960090112655377),(560,544988887400448025),(568,32039412254177977467748358),(571,517972787932577842),(572,194620672491619),(573,1621353595046060072),(574,14430150809),(576,15705358563),(577,16242229475),(578,16242262243),(579,136355079839911),(581,1099011915446182062),(587,12550750269),(598,544999334170386520),(599,74962330076167211984887840),(600,123617277192009961460531234),(601,13282160193960348811304),(602,1094498968695120082),(605,1013423729169260689),(608,1117024664621465768),(609,1117020816129196200),(610,1117024664621220008),(612,103366643851418),(614,563013732276863019),(621,8670987641972487217325),(623,7416487435122425118868),(626,12550840477),(628,1085494518957662409),(629,1085496716705767594),(631,1058458625931321514),(632,8892375592454766067885),(633,131957302050988),(634,130307833176236),(635,131957301805228),(646,9187573052624927580329),(649,121504424427580),(650,4169401058205087760416),(651,8670956117324985655441),(654,15705358542),(663,67128468243458542767206983551720685602),(667,1008889887535603799),(676,8966135536155247419546),(678,4612194960923368349713),(679,2515308503280075497729613917339700),(683,136355885498548),(684,134706416484532),(685,136355885252788),(687,4612231004565807792185),(694,1117015867252736089),(699,72845455256526777952116878),(707,1751936541212622854),(708,1035945575932575886),(709,14315123789751604543522),(710,282280554242613596177798856738),(711,1823994135250550790),(712,1026938926433665177),(713,409860555399381023),(716,262473514573395310948597170186),(717,14647165183078376472610),(718,14499591248083033849922),(719,963869287847886934),(720,14610325767817192390702),(721,12617998506),(722,10884029392041627942946),(723,2150183021712667094620374800023562),(724,1058448728716075159),(725,8412701696994047139994),(726,3186995),(727,14315123807345938333762),(728,16309420062),(729,136355885326525),(730,98967590600828),(731,123616834470152191827386402),(732,14647165200672710262850),(733,14905473672996545216558),(734,14942313105852063088706),(735,15052993570294320398402),(737,62871780089971773629202519),(738,15705358400),(739,1058466323519676623),(740,986402131606118542),(742,3187027),(743,436892596644823057),(744,1058472918575931567),(745,1040445877025063113),(748,120960977617053),(750,37783396492999086157029405),(751,14462751814677760114728),(752,129207382008015),(753,1094504467595583690),(754,1117024664621359281),(755,133605831172309),(756,2454431560583041301546289728946210),(757,824256049930616982),(758,126457998663854),(759,1053945129088696474),(760,292759816382890001),(764,111611974123661),(769,4612230989720387510304),(781,8929233021562488823895),(787,123709756661965),(814,16174022686),(834,6494042121949904592946),(842,563013731203121181),(845,9150688574425945243852),(846,117570471175457090184601610),(848,127008023109787),(849,1085496717980852429),(850,8080583716078418067488),(851,128656686366774),(853,8670987648019868508330),(855,819708462857895969),(856,1089995918286594247),(861,833228057832972320),(875,9150593984536695742522),(921,68917073748248871836983433),(922,128658297241686),(923,1035945575864393792),(928,1008923972597653593),(955,563013731605815325),(971,1094495120471548102),(972,16108011726),(973,126453434687504),(974,125359158403281),(975,113813011112078),(976,16108011694),(977,292764765259038737),(978,9150621011629736509529),(979,409860003831472150),(980,9150666047626010296409),(981,12617998487),(982,1058459725644046478),(983,1058459725644292241),(984,544999333566095415),(985,8264979067335235330075),(986,1094503917638443206),(987,1026940026482163865),(988,1013428126947156118),(989,544999332492353591),(990,1085463728873414798),(991,8486484160886587252763),(992,1080943081916342302),(993,8966153550553756844182),(994,1094503914618085530),(995,544971292731129894),(996,1058466873409683663),(998,74962256293719262832951494),(999,1094495670428688586),(1000,8523422700980246069390),(1001,8412692695292820635790),(1002,8670987648019868377263),(1003,1026937277300465809),(1004,133603012305049),(1005,8523418188582915293334),(1006,8966158066798841749654),(1007,990894734506721437),(1008,1058448728514674830),(1009,133605830910135),(1010,508942495779250208),(1011,3357699267022003896351),(1012,29319808824925078294028319),(1013,8855139778499468304443),(1014,544999333096513592),(1015,1058439924568932382),(1016,932355637073027214),(1017,101712946692184),(1018,128101225758808),(1019,131956831289451),(1020,16108044518),(1021,409860003831472142),(1022,8929187968523784953945),(1023,1040440377856114857),(1024,123154966519841),(1025,1013423728900579470),(1026,562985691509030944),(1027,101709188137008),(1028,136355885252793),(1029,8412710711340798976150),(1030,1085468127255675049),(1031,247715573772001294),(1032,436879402505281550),(1033,562985691509096480),(1034,4612122903329330626591),(1035,725165861937872960),(1036,7490080713748104462364),(1037,1044962122311065775),(1038,68308736531263476317208622),(1039,1094503367748239538),(1040,86322065391674),(1041,133605428519069),(1042,8412728729038447321295),(1043,1040449725382910154),(1044,1085491219147604166),(1045,1013426478417297472),(1046,1062978718233125037),(1047,4612194960923368480800),(1048,1040432131183337622),(1049,9150593984536427307062),(1050,1117015865104793657),(1051,16107814942),(1052,8892371093803075444872),(1053,13825351744),(1054,16107814976),(1055,103366643802285),(1056,133606032556210),(1057,16309330098),(1058,120411020517526),(1059,1062978718233223343),(1060,1094504467595583658),(1061,1094503917571162290),(1062,1085494517078286505),(1063,936862535235518608),(1064,15704399902),(1065,16108044318),(1066,1040432130981970062),(1067,15436726302),(1068,15705161758),(1069,85766269542459),(1070,1116992773347090489),(1071,1053928081825734717),(1072,13824950319),(1073,13825851456),(1074,833234654902837280),(1075,1117026313418997970),(1076,118761685950614),(1077,62871485144761566481203340),(1078,544971293066715168),(1079,102816686727318),(1080,102816686727321),(1081,16108044462),(1082,1058460275534569670),(1083,128657893621807),(1084,128657894260832),(1085,123159933321309),(1086,436896997308817433),(1087,129206173802669),(1088,563016481593032760),(1089,833234654902616093),(1090,517946946456313882),(1091,136351858475181),(1092,544999333096251417),(1093,563013732679901276),(1094,522480785270726711),(1095,6825858310556631916575),(1096,113812742193233),(1097,130307833036972),(1098,102816753819802),(1099,136347294523422),(1100,55616786528941771532173456),(1101,1117021357562339383),(1102,563013731270221853),(1103,563016481593065532),(1104,563016481592983602),(1105,4464575984431777832985),(1106,6494042121949904592922),(1107,1053944579131490446),(1108,1040432681274695831),(1109,6457126115804684189728),(1110,98410049232918),(1111,103908211359776),(1112,8523413684425008275478),(1113,1116976274834137143),(1114,128108541165735),(1115,544999332492271641),(1117,1085492868750647503),(1119,544971292731113504),(1120,292766415130460189),(1121,1058448728581857422),(1122,517946396499173414),(1123,66524279136286),(1124,517967838720778295),(1125,120410953302203),(1126,252231819058208793),(1127,544965794837291033),(1128,120960977617083),(1129,103915594293390),(1130,96218677321870),(1131,1094495670428672202),(1132,1089984367642452046),(1133,1058466323049865370),(1134,128107668250680),(1135,6899884008967802126368),(1136,539796867865449282692048142365),(1137,9150688559029158297750),(1138,14765744330),(1139,136349642858551),(1140,1035946125889749142),(1141,1013428127551529110),(1142,118210788810902),(1143,1117027410178801816),(1144,1094495120404332698),(1145,8412692696942356586638),(1146,1085463728604979342),(1147,8412728729038447386839),(1148,1058469622188753101),(1149,702630265642000443),(1150,1026942225639637192),(1151,1085485721589465289),(1152,133605831098555),(1153,1094495670428696791),(1154,118211594494102),(1155,1080963428250878096),(1156,4612231017210392829981),(1157,1026944424662982860),(1158,3357699264821437128733),(1159,118761685475478),(1160,563016481593114706),(1161,136351858401432),(1162,120410617782426),(1163,130300517449820),(1164,98414009008210),(1165,1026944424931451080),(1166,563016481593163832),(1167,4280162589091381600311),(1168,16710893632),(1169,8560329705972183711912),(1170,1035928531555958934),(1171,134698295296056),(1172,8966063473609245655096),(1173,133605831188693),(1174,1094477526070509718),(1175,1094477526070542490),(1176,134698563764284),(1177,563009333156601885),(1178,119311374598343),(1179,1094495120471548054),(1180,133605831123122),(1181,1094498968963555482),(1182,1058466322915647686),(1183,544971293066526745),(1184,85214298890262),(1185,14161477815),(1186,1094498968359362743),(1187,133056142303399),(1188,101167352160409),(1189,4612095881731566354463),(1190,517964540790104090),(1191,1121520016703504534),(1192,8670992143371883397274),(1193,8966198612941531087050),(1194,414381198463688735),(1195,1026944424662892697),(1196,134702725243050),(1197,391843957598208031),(1198,265729972281516054),(1199,515043509127709532471063355532),(1200,1040449725517127830),(1201,563003285842771994),(1202,8892389116998953074861),(1203,7674777857857472315418),(1204,109963579097225),(1205,1099011914909311159),(1206,8634058125577939419334),(1207,1058460275534569614),(1208,409845160357371926),(1209,1094493471136932041),(1210,396364600662482975),(1211,391843406298734618),(1212,1085494518957400233),(1213,563003285842886688),(1214,121502545149984),(1215,126455716888743),(1216,563003285842837578),(1217,563013732344275035),(1218,563003285641101341),(1219,127008761258150),(1220,698105773145972761),(1221,8486475169637500305608),(1222,2271889873848535090615370251567138),(1223,1058448728716075162),(1224,8486466158589753508040),(1225,133605160050871),(1226,9150679559526484951190),(1227,120960977641626),(1228,8670983144970466771151),(1229,14497276083),(1230,85768417288256),(1231,73752592536779443454320793),(1232,1058449279075868826),(1233,15705317550),(1234,963870386016665623),(1235,563003285842886736),(1236,74962256293719262833090758),(1237,1026938926232305817),(1238,133605831172283),(1239,436899747295928349),(1240,436884902009831455),(1241,544999332425162777),(1242,562985691509047338),(1243,414381199000559647),(1244,129206173704365),(1245,1121496923670519958),(1246,1094503917571096746),(1247,111606604980306),(1248,1121529913046163637),(1249,4612203985716957077530),(1250,1040455771153162409),(1251,8560329705974331457736),(1252,247715573772009497),(1253,133605160050838),(1254,563003285641371677),(1255,9003105598140983894171),(1256,1026942225773822109),(1257,1121523315976560841),(1258,1040449725517127863),(1259,101709188136992),(1260,563003285842821152),(1261,37783396492990288990052411),(1262,8892398125847945208020),(1263,57128423418805974448898184),(1264,8707921672962785788108),(1265,1040450275608510671),(1266,4169256924873861890073),(1267,1026942225639629000),(1269,136355885252797),(1270,4612231017210325721117),(1271,9187564043226314367183),(1272,73448811145479500027363354),(1273,1040428282691272873),(1274,391848903789723673),(1275,100615380738099),(1276,391843406298734606),(1277,133605092802710),(1278,508942496047685664),(1279,73450951463264434129682638),(1280,114910240571529),(1281,1080993118353596618),(1282,4243165518152532746269),(1283,66498447071048940483936400),(1284,563013731270271005),(1285,563013731203162141),(1286,4612231017210325770269),(1287,1022380894805778519),(1288,8855495625552529318092),(1289,391830761847857166),(1290,66499000698512643587309599),(1291,698105774689484831),(1292,562999986703556637),(1293,129207314800733),(1294,1121529913046376658),(1295,563016481593196636),(1296,14497276102),(1297,124802355322930),(1298,133605361270971),(1299,13060817284972170494002),(1300,70730683825120790760251596),(1301,1089999768255258822),(1302,100067437764751),(1303,9187573052624927908041),(1304,8966203116541158547657),(1305,1117015867454570701),(1306,824258249557745814),(1307,74962366992199753001500882),(1308,120960977658043),(1309,1067478470241165512),(1310,1085496717980950733),(1311,133603213525146),(1312,7748434238013682426006),(1313,129207717552333),(1314,101167351947414),(1315,12349530267),(1316,114363102445583),(1317,116012100583515),(1318,127008090284233),(1319,133603280773274),(1320,1094477526137757862),(1321,972878685320454280),(1322,508960090381475872),(1323,517963990832963606),(1324,1121521666105204940),(1325,481935743771074586),(1326,1080977723781374126),(1327,66499000144567690397483039),(1328,102816619479190),(1329,134706416484541),(1330,65288746528717261354746001),(1331,123615100291544634567647238),(1332,8523422699330979070151),(1333,133605831172279),(1334,8412701700842472407194),(1335,1094478076094898330),(1336,1121529911972421813),(1337,129208119345182),(1338,16376553698),(1339,563016481593163864),(1340,1044962122311327951),(1341,8117414171977224265882),(1342,517963990832963654),(1343,563016478237302816),(1344,120960977592525),(1345,4612231017210392879163),(1346,1058470170803519662),(1347,122407096840658888262115334),(1348,1026944424931295389),(1349,436899197540114461),(1350,102816485294234),(1351,819754099772031030),(1352,123707272855606),(1353,123707272585270),(1354,8412701705241055789210),(1355,702630265709109278),(1356,78617229123610),(1357,1085481323207401670),(1358,4611978784841914384401),(1359,1094503917571219669),(1360,1035927981598785678),(1361,103915862720668),(1362,124807925784691),(1363,103915862761628),(1364,292764215704494102),(1365,103366643630231),(1366,8412701699742960402574),(1367,1035948325248549014),(1368,1094498968963571890),(1369,8966144560948835467414),(1370,4612194960923368357905),(1371,1040432681274695830),(1372,91812912316438),(1373,1040455772025569454),(1374,7969822190145430036630),(1375,1040455773166624934),(1376,65289410746611903719719060),(1377,8523422700980582056135),(1378,8523413693780991590574),(1379,125908511481958),(1380,8855495625550381531290),(1381,69823878784448976383066262),(1382,128107668250740),(1383,118210788769881),(1384,133605428519099),(1385,12349530278),(1386,16376553623),(1387,128108541427911),(1388,126458401571015),(1389,522480785875066930),(1390,129207784546474),(1391,355810211233259542),(1392,981838050986819616),(1393,396364601467789343),(1394,15033565217),(1395,927843788289327131),(1396,1080966175620202523),(1397,128104850071694),(1398,113253993013263),(1399,6936818043812901617694),(1400,8928787148155472281630),(1401,98967590600734),(1402,8412557569709665771688),(1403,6899893027719043416128),(1404,98967590600768),(1405,614090803558139179633424580776),(1406,1117026313418776754),(1407,4612231017210728382493),(1408,47152719195987748541956156),(1409,8486322025807343861928),(1410,16174022720),(1411,436899746691678225),(1412,1040455773099507878),(1413,4612231017210325729309),(1414,1094503917571063974),(1416,1094503917638443174),(1417,102816753819818),(1418,101716571013289),(1419,837765749569536142),(1420,842269349196808334),(1421,119857237205085),(1422,436899197540106272),(1423,9150287705671201398812),(1424,70730683775565250262589585),(1425,1094501167718318230),(1426,563003285842837530),(1427,1085492868750647441),(1429,119305132736568),(1430,833262699832221838),(1431,460557220555862567430465732640),(1432,1094478076094898333),(1433,1058470170803527855),(1434,121510666248348),(1435,120410080772283),(1436,9150130059342674067486),(1437,134156727582907),(1438,1053911039865626654),(1439,1026944424327389329),(1440,5030631863957386563715866889134251),(1441,1085496717980590253),(1442,680093575471693855),(1443,1008923428546789520),(1444,1053944579802652841),(1445,65289410570967669760229521),(1446,1040432130980929551),(1447,15705358366),(1448,436884901741330463),(1449,990912328639144093),(1450,1117024664621359272),(1451,119853277749278),(1452,1085496716705767622),(1453,1080982122162995230),(1454,1094503917571219657),(1455,247715023881977881),(1456,8634098642579275219111),(1457,1008921775722152029),(1458,109412682432649),(1459,1103511113872875695),(1460,1058460825156141226),(1461,562982392370028573),(1462,65288783476248604570755208),(1463,134706416558269),(1464,136903627759817),(1465,544988885588344857),(1466,128657693171867),(1467,1117026313418735794),(1468,8670983144970063831185),(1469,73450914556265487358607560),(1470,8670996655768945770638),(1471,128106460790951),(1472,8043298378478862778432),(1473,119860794867915),(1474,129207985979598),(1475,103916131229846),(1476,9150666051479267508390),(1477,111611974221965),(1478,515044415822092257841722302606),(1479,8707921672960638042284),(1480,995364245246730300),(1481,1013411633064902808),(1482,517963990765748250),(1483,1080993118353195178),(1484,1116991675178483832),(1485,103916131229862),(1486,927838292006977680),(1487,1058442681200779430),(1488,130307833028780),(1490,990912328840593562),(1491,968375087236792473),(1492,9150679559526753444023),(1493,74962366987671961165291689),(1494,8412728729038313152669),(1495,9150675030637351862389),(1496,124806650757288),(1497,8412557571359201657000),(1498,1090003059340124272),(1499,9150566931049000927325),(1500,9150404784419448447030),(1501,129205234262191),(1502,1099011914909573335),(1503,990912328102273181),(1504,68915671624569631903293594),(1505,1094478076094898346),(1506,8412710711340798935190),(1507,1040432131183337627),(1508,4464630029828476837910),(1509,102816283967639),(1510,68613513974664914764382374),(1511,1080993118353236138),(1512,103366643867802),(1513,118209849516210),(1514,1040432681274720431),(1515,69823878640316744065187990),(1516,15435964446),(1517,127001244287006),(1518,8375664084311025746090),(1519,123705259589656),(1520,4612231017210392879133),(1521,927840490828922958),(1522,15705358383),(1523,981870484633411611),(1524,963853886832238615),(1525,517946396499173398),(1526,85768014356507),(1527,963870386016215063),(1528,1008885483583037465),(1529,1008905284121591904),(1530,1035926881885814886),(1531,134156727763095),(1532,391843957598109727),(1533,1094498966815842487),(1534,8892393620597305114769),(1535,292766964886265881),(1536,292766964819157017),(1537,134156727550135),(1538,1099011915513651410),(1539,114910240563337),(1540,15705161775),(1541,1080965627274182828),(1542,594274089419844137426158207116),(1543,1035911484024561697),(1544,1099011913835569335),(1545,644064778452729887),(1546,3357663238224448061471),(1547,101167352111273),(1548,1089956879851757596),(1549,122408351372412926619615298),(1550,133056612122738),(1551,1080993118353318063),(1552,9150404801458388541468),(1553,1117012562409168989),(1554,1094498966815826071),(1555,819723307741085710),(1556,8043600124601765904416),(1557,127005942538415),(1558,842272098311438490),(1559,8928926759743652298780),(1560,5839020054),(1561,977328953398583327),(1562,563013731606028348),(1563,7600761188634916823101),(1564,6715173337014974275610),(1565,927837185045168150),(1566,131956025942106),(1567,644062579161038879),(1568,16107815019),(1569,128104380104841),(1570,15436726319),(1571,15369683150),(1572,1121523314097201318),(1573,788225053955334286),(1574,842269349196734606),(1575,83568722632727),(1576,65892065542198983366279192),(1577,824254950418817166),(1578,75263602025642968384438417),(1579,4464621008333423632416),(1580,1089970077414260850),(1581,72542264296171569928200206),(1582,16107814959),(1583,9150404794861318774800),(1584,72542264296171569928200218),(1585,981863890114289680),(1586,1080949679992610877),(1587,8855419025868774957083),(1588,9150404751430273728542),(1589,8006706630953030377486),(1590,554663027599186068203928551455),(1591,8043172264493277700128),(1592,3209999211442194341917),(1593,62679277158430),(1594,127005942538409),(1595,8043068678951256973326),(1596,3579060199205053390874),(1597,8043744286519219970071),(1598,292764765259038735),(1599,3578961115064912044047),(1600,614065412020142039976609316895),(1601,4612231007314721300512),(1602,8855139752660340957216),(1603,20771215915288153484462613428554760226),(1604,133606770761902),(1605,66498483964537087903039633),(1606,66196547657538609962229900),(1607,55617266144289887205113992),(1608,4464548950739385712671),(1609,1094492919233421465),(1610,8154420235271450837128),(1611,851283145185796126),(1612,62266653421680964301078556),(1613,9150512902143969075257),(1614,74960116241692341310070841),(1615,75263491412736369298186390),(1616,517967839324987442),(1617,4243192539750297198647),(1618,1053962166686457949),(1619,544750745893543643508466991252),(1620,3579078225698190778397),(1621,8043298378478862729238),(1622,113256207859745),(1623,1026919682966642856),(1624,981886981669912590),(1625,436881601528569878),(1626,8264573738418553749530),(1627,83569393541151),(1628,83569393803297),(1629,1080962878159519856),(1630,3210089279036695240729),(1631,9150512885652569923662),(1632,981883686357368922),(1633,126457663143994),(1634,65288783368158364753363089),(1635,1116978477548707933),(1636,927827291655610446),(1637,8670987648569691291822),(1640,133605092688055),(1641,981886981669904411),(1642,680086977596620831),(1643,1008927827197329617),(1644,9150593986187239162008),(1645,9150422828507389165599),(1646,69518990556991509095972892),(1647,127008962789574),(1648,1035946124346056878),(1649,118210050850999),(1650,1040450275608486038),(1651,119310837670039),(1652,806213056735731741),(1653,8117553784115428565140),(1654,74962366942651907742826585),(1655,8043483010116975058966),(1656,810742502202245148),(1657,8855139796093801996316),(1658,7895909108658951888924),(1659,436899193714614294),(1660,1067478468093370536),(1661,1080949679992348697),(1662,14361845782),(1663,8855504637700055998634),(1664,131956832059504),(1665,4464630033127280664598),(1666,1080993118622073051),(1667,133056612319346),(1668,15705358460),(1670,126458871267424),(1671,15436726396),(1672,586854611499638767804115968142),(1673,986399377458036796),(1674,128658297012282),(1675,128658296766492),(1676,128658297274458),(1677,8633724803119682150415),(1678,72543592520305420429623328),(1680,131956831895610),(1681,131956832206944),(1682,74961665921321318558793817),(1684,9150666047630171045977),(1685,119857236893723),(1686,136355549855864),(1687,120411020517559),(1688,10201341985),(1691,116010759012502),(1693,16644964449),(1694,6789108968389319205000),(1695,945838393240854617),(1696,98410250453018),(1697,118210050842790),(1698,56825306493165181198278796),(1699,102816619511962),(1700,1058448729051619482),(1701,126450683093025),(1702,102814739865633),(1703,62871558931738411075223692),(1707,6862625694617493258272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563521,get4 s2563521 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563521 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150226fc4df05e1 0xc8a34fc06f00e2 0x150c3f946a986aa 0x1c429f82471a7e) (w 0x2c4257806f00d2 0x542848d4a8163 0x24ac22a44af8162 0x344456b85268e5f)) (q (w 0xe143d6835d0b22 0x141c3778591806a 0x2b940f586f90b8a 0x12bc6a58d3108be) (w 0x215a3bccd3b0162 0x44c3378b4f0b22 0x2b940f58d310ef2 0x2c469d84af08be))) (q (q (w 0x12be00582f08163 0x1be22c8c0350f79 0xd723bcc66f0226 0xa8413047bd870a) (w 0x22e604e8ab28f97 0x22f616089f70501 0x27a61908a6d1279 0x18924fbc20d0ffd)) (q (w 0x5cc57a4a6d8216 0x202256bc1c70392 0xcd44724b0f87f6 0x2abe04e8aae866b) (w 0x27ea4d4ccdf1351 0xc7c47249fb813a 0x2e8e4e28c749653 0x2faa666c1fb1141)))) (q (q (q (w 0xc6c4854ccf810e 0x342e0458bea99bf 0x2692688c31d1215 0xccc51449a5989e) (w 0xec44334a29904e 0x280a627c4811256 0x347e495886701b6 0x10b2693c3b11315)) (q (w 0x69c00e4d3380da 0x34e602c805d1a6b 0xd7a561cac30f2d 0x160c3b64d51864e) (w 0x35563b682da9aa7 0x1e0a473c8e70d69 0x1ba26accc4109fa 0xc5c3a94d5b917e))) (q (q (w 0xc5e33d87890e5a 0x357608781050be9 0x335a6afc397136d 0x20143314b47968e) (w 0x18ac5f8866c99af 0x96440a411d823a 0x32b6656871c97e3 0x35863ac81130df9)) (q (w 0x358e33581130de5 0x1e526b0cd610ce5 0x359640286cf117e 0x359e33581050c95) (w 0x190c31081010cc5 0x35a608586168203 0x116a12ec25d1161 0x27fc23f833f1256))))) (q (q (q (q (w 0x35ae04587a69163 0x35b616882d308a9 0x35be37785030df9 0x35c63a585030e35) (w 0x1d626b9c7cb0e39 0x35bc6b985030f96 0x157c4d84d73845a 0x358c3a1455f88c6)) (q (w 0x11fc19f872e9363 0x141c37d472f93fe 0x357c4c54d758dde 0x10d41168d730e5e) (w 0x157a6afc5831ada 0x1bcc6b187510542 0x357c6bbc7430cd6 0x357e2c184350afe))) (q (q (w 0x296e38e8a5b0eb1 0x1e0218bc435062d 0x160c18b872f0a0e 0x1c9218bcd5f0e5a) (w 0xc5c392cc411ab2 0x219c5258a029abf 0x10d43cc847f1256 0x2dda525cd5f062e)) (q (w 0x8e26bcc145091a 0x1c6a6bdc25b0296 0xc5c6bec74d09fa 0x12445444a4b9496) (w 0x27fc51788b10e5e 0xc5c3cc8a4b1abe 0x27fe21a8930862f 0x19d2517c1df0c15)))) (q (q (q (w 0x13f43964a4b967a 0x4146b44b3d8f1e 0x35a623483169abf 0x35dc6b4872f1ae5) (w 0x1c926b9cd69086a 0x35a43978d730afe 0x34343e588569ae7 0x358c23147cb9aea)) (q (w 0xfa421a87cb0e86 0x1f2e6b98d69062e 0x10d423181130cf5 0x1c1418b876107d2) (w 0x180218bcd690f96 0x1f2e3778667021e 0x123409f848f1245 0x1934082866c9247))) (q (q (w 0x1d626b4c1190dea 0x2ada6b9c71d0a06 0x26405b4d7793ae 0x21c07b4d7f80f2) (w 0x11fc1748aba9b03 0x361628187689b07 0x1fac37f4d878e42 0x36262c184568fd7)) (q (w 0x45630c81150c75 0x45254bca970cf5 0x1cb2080c1011abe 0x36243924115986e) (w 0x2cd44588d26986f 0x115e22b8469186e 0x22c632d81050e09 0x30de3238a190ccd)))))) (q (q (q (q (q (w 0x52103c20715e9 0x140c3714af59812 0x362608986609a4f 0xc5c693cd270da9) (w 0xa5410382929b17 0x81c1588c98840f 0x36606c84b9019e 0x13d45f181e90a4d)) (q (w 0x33c52782af0562 0x115c2c18b4701b2 0x2c1c30640d99b0e 0x10d46b980d90a06) (w 0x93206cc5831b16 0xec429f44f5813a 0x2fca583c9f3050e 0x2e6464b8af90abe))) (q (q (w 0x10d42d98b070b6a 0x293c15882af0532 0x3640f5857f019e 0x36622b8d8b0b06) (w 0x2c1c0a3877917e5 0xabc158857f0b66 0x2b940f580cf149e 0x115c2c18d8b01b2)) (q (w 0x157e10885ee81b3 0x1b6a06cc0d915e9 0x313a3bcc6d11b12 0x1b9206cc57f01b2) (w 0x2a2257ac6e309f2 0x293a583c469149a 0x3643924b47819e 0x31260a98c4881b3)))) (q (q (q (w 0xc5c06c872f1985 0x13f43724c4f8b06 0xc5c36a8c4f1933 0x125e24b82c0862f) (w 0x115c5a380e1147d 0x211a070c0d9031a 0x262a627c33f0666 0xc5a4c5c3bb0782)) (q (w 0x360c68f40e181c2 0x160c3cc847f1246 0x264a68fc0d901c2 0x347c1068d79175a) (w 0x5222bc31708ae 0x1cbc0708d1f988a 0x3862c080d908ae 0x115418b8c4f1a3d))) (q (q (w 0x35b406c872f1316 0x45c2fb40d981c2 0x1f9439340e18c76 0x1d7c0898678822f) (w 0x115635786be862f 0x1caa070cd5d01c1 0x140c3c3445791b2 0x140c3c446af8e56)) (q (w 0xd24232472f8e5a 0x30c07c48d98846 0x2fbc4d2865e9317 0x2fbe0848a12934b) (w 0x313e53a8553028d 0x5268fc1090bfd 0x2644e54d5d838e 0x35b604380fa9397))))) (q (q (q (q (w 0x1c6435c895b0ccd 0x22d645a81c29b07 0x1cb438d839b186d 0xc6c4134c378e32) (w 0x362652c832a9b0f 0x1d3a6c5c57f0f15 0x16043ae4d8d875e 0x364640986e69b1f)) (q (w 0x93c6c9cc2b0029 0x365e00f80fa9b2b 0x36664fe8d950581 0x70c58481890909) (w 0x20143c94d9b83c6 0x1e8e08d87a29b3b 0x29826cfc5830f15 0x8045e94da182ae))) (q (q (w 0x21a604e88689b47 0x305a55ec1231579 0x4841624da582e6 0x369e1b084668243) (w 0x1e426d4c3af12c1 0x10ec3c94dab8afe 0x12e4135817e9b5b 0x44c33b417f82aa)) (q (w 0x36c627f86ac9b5f 0x1c026d9c79d017d 0x1e7402f4daf9b5e 0x7c07e4db5816e) (w 0x36e6073805e9b6f 0x1ca2603cc07016d 0x3343a74dbb89fa 0x184408786769b7b)))) (q (q (q (w 0x1df26dfc7010c23 0x2a241ae82e709f6 0x37066d7875d0ede 0x37066e080351b61) (w 0x37026e1c079016d 0x19dc082865708d6 0x36bc3ae8dbf0e02 0x36bc3ae8d9f1b76)) (q (w 0xab407786569b7f 0xafe3c982bf0532 0x30326e0c0971a79 0x12455b80f3034a) (w 0x37066e080ad015e 0x371632b81050ced 0x3fc23985831b82 0x1e4412c86cb049e))) (q (q (w 0x36bc3ae8dbf0b02 0x13ec3c54dc18e02 0x37043be4dc78b06 0x3fc38082bf1b8e) (w 0x37066d7875d1b7e 0x37046e2c0191b89 0x36fc23989570e02 0x36bc3ae876f01fe)) (q (w 0x255c6e287009b83 0x37166d7875d0ede 0x245437385930e9d 0x21c433b81f500de) (w 0xaf436582471286 0x2b405982bf04b2 0x1c046e08dc500be 0x11cc4ab85810f22))))))) (q (q (q (q (q (q (w 0x1d743b78dbf01fe 0x1a407542bd9b5e 0x164e03480b6857f 0x2e41e682230aad) (w 0x13c079806900e2 0x2fa2c9c0850b26 0x3ac14c804f100e 0x164c042870101da)) (q (w 0x2cfc33b81050cae 0x1c0407f82bd08da 0x1d743b78dbf0b02 0x164c32b42bd9b5e) (w 0x11b459f8677020a 0x1d74380858101fe 0x164e3b78dbf1b5e 0x6402d80351b75))) (q (q (w 0x255c33b81050cae 0x72c07f859308e6 0x160c3c581d3002a 0x36bc3ae876f1b7e) (w 0x17a2c9c701057a 0x255c00c80eb015e 0x114596480788e6 0x5c05f822318b2)) (q (w 0x21407580ed009e 0x195c403846d167e 0x542c98677020a 0x1e2c15e81cb03a6) (w 0x1d7407f876f0b06 0x18446df87011b5e 0x42c33b40458e02 0x11638080450c6a)))) (q (q (q (w 0x27f215ec26718b1 0xcc43544593855a 0x13644a3835c8c23 0x1aa60c680350392) (w 0xc1e18383011279 0x1c0a4fec3e908c5 0x24861f983f11242 0x2f2a596c4ad0dfd)) (q (w 0x4243104daf8416 0xbd617a835e9b77 0x370606a806d0649 0x1c0a4f8c43f13e1) (w 0x6346d74dc58afe 0x372e05887029b93 0x2c2e3798b0b0c85 0x2a826e6c5450e09))) (q (q (w 0xb741eb4aa1831a 0x37462b5853e9b9f 0x91a6e9c15514c1 0x55c2544dd584da) (w 0x6940d5805e9baf 0x376e3f386b49bb3 0x239a6eec1fb12b5 0xa7c44248e790ba)) (q (w 0x377e44286b4853f 0x2faa6f0c1fb0509 0x9407c4de391ce 0x379e28087589bcb) (w 0x37a626b833113c1 0x12826f5c18d092d 0x51a4e3c9c705fe 0x326c3774ded8312))))) (q (q (q (q (w 0x1c9423f87989bdf 0x312e0c48c4a9be3 0x17a6f9c4531915 0x3aa1c4c0190712) (w 0x1c45384df580f2 0x37e61b884649bef 0xd6c1ae831b14d1 0xb9c49e4a698fae)) (q (w 0x8642c64dfb85b6 0x16360b3898c8433 0x51a4c6ca2d06b9 0x16fa516c2b1055e) (w 0xa0a2dfc3eb07da 0xcf40754dfd8542 0x3806150857c9bff 0xd6c1ae830113cd))) (q (q (w 0x380e07c86748603 0x91a702c1051181 0x1db45d98cbb0446 0x220c1234e0782a2) (w 0x1e3c1448675020a 0x381c15886550dfe 0x195408286748513 0x120c26c87f89107)) (q (w 0x6b40cf8289125e 0x2f44144c1571c0e 0x61c148806f1c0f 0x2ed45044e098512) (w 0x9a437f8b3b0f1a 0x21bc32a878f044e 0x32ec06a874d087e 0xa243c781511c12)))) (q (q (q (w 0xa2670380cf0caa 0x70c58a81a51975 0xa24530486f8446 0x99c1358cba8513) (w 0x1db46cb8ad69c0f 0x18cc33a810b010e 0x381c14482410dfe 0x42c4c488949c13)) (q (w 0x1bfc27a873b0cea 0xa2411f82411c12 0x2ffa4c4ce070c66 0x21bc1484e098532) (w 0x90411f8989030e 0x12044a2423f8512 0x634528815700da 0x8fc45487f890df))) (q (q (w 0x3724144423f8512 0x1ccc02e423f847e 0x108c3a64289900e 0x255c23984350896) (w 0x78c65d80831be6 0xd418a828903ce 0x18cc32a83830976 0x43c08581050c1e)) (q (w 0x1b92144c76d01fe 0x1d345b680cd112a 0x11cc544844b0016 0x19540418df312ae) (w 0x1bfc65d81050512 0x1d22144c3830cea 0x36fc0cd873389f6 0x2db4097822715aa)))))) (q (q (q (q (q (w 0x2c17382e5016e 0x11cc21a8a890896 0x51c0418df312ae 0xd41ae84bb062a) (w 0x7402c48078706 0x1d2454c3330016 0x8ba4c4c0b9043a 0xad44c480ab00d6)) (q (w 0x11f41788c050d52 0x2ae01a835d064e 0x16215acd670de5 0x51c00e80ab8156) (w 0x36c16d83c70792 0xc0445484f71236 0xe0c01a84bb0666 0x112193c289100e))) (q (q (w 0xe5c1cd80750412 0x16405780ad07a2 0x172419b8147056a 0xfa42028957025e) (w 0xa24403832708e6 0xd41ae82dd0976 0x220c37f40ad8706 0x255c58980b88513)) (q (w 0x1bf2193c7af031a 0x13e44298653020a 0x51c0318289064e 0x11ca2e4c0d700d2) (w 0x10a418d86a992ae 0xf5463d866a8853 0x964368480794fa 0x201c02249898dd2)))) (q (q (q (w 0x8ac4a480710a7e 0x16407980b3043e 0x10144ab812f0032 0xd7416e83e908d2) (w 0xe0c25d8429006a 0x353c5444dbf8106 0x36fc23980df81be 0x2b421485c9028e)) (q (w 0x2b601a84bb0706 0x35c0348063064d 0x11cc5ba814701be 0x37e1c180350976) (w 0xc9e33188bf0cf1 0x51c4a4816912ee 0xcdc02c812f0166 0x37c202841312ae))) (q (q (w 0xe0c01a84bb0182 0x25d419340df815a 0x2cc0a3894902d2 0x255c19b8059025e) (w 0x12ec1f484050826 0xe0c01a835d05ba 0xf240554327815a 0x116c00e80db078e)) (q (w 0x2ae19980351152 0xb14380819b0de5 0x4bc127822715aa 0x2c1728b6d016e) (w 0x13dc0558a890106 0x11cc21a8333028e 0x12ec18a80df064e 0x2b41c1803506ba))))) (q (q (q (q (w 0x72c0f381e303d6 0x112c454891a8157 0xe0c18d895708e6 0x12ec01a81e30156) (w 0x255c2c18a5c8157 0x4140da40ad8156 0x1bfc32a874d0dca 0x168c27f86750f1e)) (q (w 0x34d4606819d034a 0x5423983331512 0x2fc0d38c0a81bf 0x2cd4005807900b2) (w 0x160c055835701be 0x37e1c180ad08e6 0x2dc6058097110d 0x1e422d419d817e))) (q (q (w 0xd74024819d0792 0x11cc2c0833301be 0x2ac1c180ad0b06 0x2b419089a2815b) (w 0x1bc21940ad8156 0x25fc04b85ed049a 0x294c1738c0b110e 0x160c2c084691236)) (q (w 0xd6c1ac804911ca 0x37e05680ab0706 0x34f403c80691be5 0x255c1a281a91816) (w 0x1e40ce41a788e6 0x12402181a708d2 0xe0c2c0858306b6 0x21ca0d3c0ad0156)))) (q (q (q (w 0x18405e8c0b1372 0x160c2c08469033a 0x1e34506878a833b 0x1e3c37f86550e9a) (w 0x5ac251847f09fe 0xd140d481f109e6 0x10144ab85e515b2 0x10c00a819d08e6)) (q (w 0x16041ad83590092 0x2b405583830b06 0x1962024c1a701be 0x27e2055c703020a) (w 0x2b63658677008a 0x37e3a680cd0dc9 0x1d620ceccb70de9 0x14242808015131e))) (q (q (w 0x6a65b1889e834f 0x27ca193c4cd04fd 0xc7c2d5434583d2 0x116e1f784628853) (w 0x1cf2266c159094d 0x13fc00a44f38fa2 0x21c04a84f28b93 0x2541eb44f38ede)) (q (w 0x17b60918b4a8bcb 0x1f82454c3210f3d 0x25fe0c681c502d6 0xd44f984830fa9) (w 0x268e4bf818d03ce 0x23f252ec2571199 0xc3e05a80b9061e 0x11e05d80470171)))))))) (q (q (q (q (q (q (q (w 0xee59388bb0075 0x330247ec0cf01d1 0x91a56cc26b04ce 0x35725a5c26703fe) (w 0x51a5b6c1cb03a6 0x20340e18b7583ca 0x42c0ce4c0b83fe 0x34c4315866d033b)) (q (w 0x1c0465586f0981b 0x2da61988b689957 0x32de37f8c650585 0x4ba69acb570cd9) (w 0x63426c4d4f85d6 0x1bac59786d89b7f 0x1c8416d4b2f8dca 0x2cc26e4c38b0706))) (q (q (w 0x15fc3664e0b8562 0x20246ea8c4e9c1b 0x24e4249806d1286 0x2516106896b128a) (w 0x383e0b68895028d 0xd72708c97b0db5 0xa02198c35f0662 0x21c4ae4e1395d2)) (q (w 0x385e01a835c9c2b 0x8345bb80d50a91 0x29bc11189488a93 0x9ac5d54e1981aa) (w 0x29bc0cf8e191762 0x2c406a847f125e 0x152439585830e3a 0x382c32345498afe)))) (q (q (q (w 0x1bbc13589cd1762 0xfbc65684629757 0x10ec38e872b0e32 0x1c7439685490e36) (w 0x2dca2a4c57f0b06 0x27343238b310532 0xfbc2a486251c17 0x1cac2c1871d0e32)) (q (w 0x1526377872d0afe 0x382e37783f91c15 0x9345d5849f159d 0x324c5d3809b16ee) (w 0x15240588e0b0c4a 0x83438e872d0e56 0xb022a4c57f0b06 0x20fc6a482991a9a))) (q (q (w 0x9ac3e184811762 0x25c1278bfb04ce 0x1962567c7030fb2 0x33c2a18cc71412) (w 0x20c423f85ef0916 0x8343ec809717f6 0x2b3c5d5c7950e06 0x264c097856d07de)) (q (w 0x2eaa649c57f07d2 0x150c113827b0aca 0x91c6088155049e 0x8340348071049a) (w 0x188465c82c09757 0x20c45288097049e 0x29bc14c820d02ae 0x251623f89449973))))) (q (q (q (q (w 0x67c1068cb90bde 0x27ea65cc92f14de 0x2eac65c49fb85d6 0x18da649cc930afe) (w 0x15fc64980b1159e 0x21ec4988c10959f 0xac414c80d500e2 0x5b40a3883f131e)) (q (w 0x91c3e18b4b0902 0x8346bc8995049a 0x18ac3b080970afe 0x21ec5044c93959e) (w 0x33c06a85430c9a 0x265423f85ef0916 0x18ac64980971062 0x83456786f50ec2))) (q (q (w 0x89c5f9448b8afe 0x1f0c60881551226 0x1a4038824d048e 0x14243ab4acf841a) (w 0x29bc2af819f128a 0x157e00a8acf125e 0x20c43d58e090cd9 0x25163af8265041a)) (q (w 0x7620d3c069034d 0x26541238481031a 0x157c4a28757034e 0x15fc37a809f041a) (w 0x383c12641a78916 0x29ba0eccad51806 0xfe41328bab115e 0x8340ec455f823e)))) (q (q (q (w 0x766537892f033e 0x16cc61a8ad10ea1 0xa640ec89458a86 0x8346bc8bab14de) (w 0x157e2bf855f0f2a 0x16cc5688c350de5 0x29bc0ec82990a86 0x15b42af87051756)) (q (w 0x15fc1068d7913f6 0x157e0d3848b013e 0x7624a2c2991289 0x19620eccc1100e2) (w 0x25164a28b31139a 0x7644a283e919d9 0x2c43ca820d1af2 0x27c0d3855f1b96))) (q (q (w 0x119a0d3c57f0916 0x157e097848b87de 0x69e2c181a70a91 0x20c42e445498f32) (w 0x15240d38727041a 0x67c3d545498482 0x29b433349459b5e 0x74c16187d914db)) (q (w 0xa646d7886f002a 0x152412386ef0e4e 0x91c3d581a7041a 0x199a2a4c20d0a92) (w 0x1eac14c86ef17fe 0x67c5f1826b0c4a 0x93c3d582231b5e 0x15262a4892d14a2)))))) (q (q (q (q (q (w 0x383c420cbb11081 0x5b4106892f033e 0x127c6a84acf8446 0x14d446987c31096) (w 0x3540b682271762 0x202416b824d159e 0x91c24681d90ad6 0x3e43314535841a)) (q (w 0x301c23947c38582 0x14d400f87c301fe 0x18c2c288090786 0xa6456785b30182) (w 0x89c2b5827b049e 0x91c0b6848d03b2 0x322229ac20d049a 0x89c5d88535107e))) (q (q (w 0x91c0b6848d03b2 0x91c5fd820d049a 0x21bc6444535841a 0x2eae29a8c251b5e) (w 0x16244c88383006d 0x26460c8847f09aa 0x281c07f80fb0b61 0x264456b8035003e)) (q (w 0x156c2c282d305ae 0x2eac120856b0b66 0x1844a2822b185a 0x2740ec8daf00d2) (w 0x21c3d58c25091a 0x69c10685490a6a 0x9345678a6e834f 0x1c020ecc20d048e)))) (q (q (q (w 0x90637e86fb15b6 0x51a29ac49119f1 0x40c2ff45499082 0x40e07086430cc6) (w 0x210638281130ec1 0x6724a2c3471ab1 0xe1c6e4419d813e 0x252613389489323)) (q (w 0x37ca0bfc1ef02fd 0xcfc19a4acf824e 0x1260948048866b 0x169a56dc10b101d) (w 0x12242c641318262 0x16361e788068913 0x2fa058c55d0161 0x231c32f45a78256))) (q (q (w 0x231e52f8ae2900f 0x1e7e3cf8a3b06b5 0x111421788210c81 0x2362410c41b086a) (w 0x13dc4f04a3b818a 0x3fc076810094bf 0x2fee65380ec9757 0x27ca2d3c00d0b4d)) (q (w 0x19ea0bbc27702ee 0x1b525ffc66119ae 0x300e333871b019a 0x17aa480c3b11201) (w 0xc5c381416b82d6 0x17ae4038678862f 0x1e324c4c9890d65 0x301e36486ff04b2))))) (q (q (q (q (w 0x156a612c7a90ac9 0xa846004c938786 0x19d40ef85f6994f 0x2ffe5ff8cb98cc6) (w 0x35fa66bc0991a79 0x22c3104ced8f6e 0x33e633180fb0d6a 0x1c9a6a6c43b0e59)) (q (w 0x1d26a8c6750066 0x5740e34d598132 0x190415686ea9af3 0x353438d485b90b6) (w 0x2dd60f48b749a9b 0x36be39585070efd 0xc841bd882511ad 0x303458e48d7927a))) (q (q (w 0x1bcc37a899307d2 0x37262848014963b 0x13826f9c31d1666 0x1bca29ac4d70a6a) (w 0xfbc6e249d993b2 0x13e437f4dc588ce 0x1bfc27d86fa9c13 0x386627d87809c17)) (q (w 0x7ec3c94e1b8f1e 0x387614182850542 0x203a65ec10d1979 0x34446d4e1f803e) (w 0x388e4ba86b49c43 0x9fc00981970261 0x99433c40138502 0x6445e141318c32)))) (q (q (q (w 0x78c0f38af28323 0xa1c58a80b4832f 0x2bc2712c06b00ca 0x23445bb86791a6a) (w 0xcf43ce8b61082a 0x19bc02e8057038e 0x65c004867b0276 0x2bc601a885880af)) (q (w 0x34f405f806d00ae 0x33c4c780790012 0x5b45788ad680af 0x33c712898f00ae) (w 0x3fc6b480090cde 0x2eec57840578532 0x5b46d980ec96c3 0x19bc0e380cf00f2))) (q (q (w 0x2d840cb800900ba 0x15e07f8d6900ae 0x3894067898f10a1 0x2146004813b0572) (w 0x19d44288bbb10a5 0x15e07f80570b06 0x19450f84351755 0x33c5a382930cee)) (q (w 0x160452581010cf2 0x215a428c67b0b06 0x230c3f7803513e6 0x2d3a3f7c27d0366) (w 0xabc0cb87ef02a6 0x2bc40e34a1f992e 0x325c0cb87ef143e 0x30320cbc101055e))))))) (q (q (q (q (q (q (w 0x26823f7c19710a2 0x65c3f78851819e 0xd441b41978202 0x35a45798583189a) (w 0x287e2c188368fdf 0xe0c25d80351719 0x35a43f78141143e 0x31345c647ef81fe)) (q (w 0x287e1c184bb006a 0x15a525c5830ce9 0x20da02bc197027a 0x1fbc337804903d6) (w 0x65e02b81971ad2 0x2bba3f7c07911f9 0x15c0cb8c9709ca 0xec44fd881e80af))) (q (q (w 0x28243314197841e 0x19ec21a8581112e 0x19dc3378a890c76 0x207c2c185b0903f) (w 0x28be27d8a2e95df 0x108a578c4fb0ec9 0x89405b40c7818e 0x2fb432040bd817a)) (q (w 0x8965f386d9018a 0x17ea211c2f30625 0x1812579c6b5021e 0xf325a7c6f3021e) (w 0xf3604280b700da 0x2d86037806501d5 0x2e3632a8cdd0cb1 0x1bba5d5c2650c85)))) (q (q (q (w 0x21c45e4a6d94da 0x2eae5d5861697cf 0x1a7a5e3c20f178d 0xffc1f14c9788fe) (w 0xe8c25a4cdd8746 0x88c0d68bf2896b 0x32d665a86be9b67 0x38962e3830705b5)) (q (w 0x1c0c3108dcd1111 0xc741dc4e278d6a 0x339417587b707fe 0x543d78ae49c53) (w 0x1bbc22f8ae10a12 0x190c6b4898495c3 0x117c57087c9089e 0xee41ec87050dde))) (q (q (w 0xfa43db83ff063a 0x1bbc37c8e290df6 0x219e49d886695c3 0x344715c8db1ae9) (w 0x38aa716c4950766 0x1bba715c4950766 0x2b0448d4e2f8a0e 0x40446b88f912ae)) (q (w 0x1f2437c80ff1ad2 0x1a43688e2f1316 0x38ac1d980d500c6 0x198c00f8e2d0c86) (w 0x7d404a8ab891af 0x236c2a086b51612 0x11fc1d98c9714d6 0x198c1e788d70df6))))) (q (q (q (q (w 0x1ac64b8ab291af 0x1bc437c847f1562 0x112c08048f991ae 0x26407d8c0d1583) (w 0x7c559842d010e 0x1bc41d686630df2 0x22743824e2b91ae 0x23a42a187c9086a)) (q (w 0x1bc03486d10a7e 0x38ac068864301aa 0x23e446b86f1075a 0x235e3e28dc8913b) (w 0x235c36880cd01f9 0x1bcc00f80870cc6 0x36da47cc6fb113a 0x1b4444e86f3019a))) (q (q (w 0x160c59687029c57 0x150c58e894f929e 0x22c35a820f0a7e 0xfa437d86211c56) (w 0x22741d888f907c6 0x1bd45708e0a963b 0xd1c1f18b1d080a 0x23a61d888f911d2)) (q (w 0x198a47cc5090df5 0x235e37d88d711d2 0x253c3318ae501f1 0xf8c2a1803507d2) (w 0x1a4060853f1646 0x7c46b806f00e2 0x23e400a48d78df6 0x5f462148d791ae)))) (q (q (q (w 0x183c087867491d3 0x2bcc32f494f8dfe 0x26de1cd89b695c3 0x26a6250856f1351) (w 0x2a7e54f8b5d05b5 0xc6446d89cf09b9 0x273e2e283a70642 0x35022f3c4810bcd)) (q (w 0x137429f80c10302 0x179c190831911b6 0x179e1d389cf0da2 0x18824e7c03706bd) (w 0x1bcc23e843b08c2 0xd8417584830bce 0x1c0c2c186f50a36 0x1be445d87050afe))) (q (q (w 0x129c46b848288c3 0x11841af89cf0382 0x135c26e83850a3e 0x122c38144618a36) (w 0x1bd41b08ae50bcf 0x37124e7c57f0b06 0x2bce2c186f506c2 0x388a58ec3ef1b4d)) (q (w 0xfbc1e787371b96 0x1cde33186f50e06 0x1c0436885451119 0x1ad46b7847f1186) (w 0x1cdc4e3815708ea 0x160c381851f038e 0xf3c2bf85250e0a 0x1762292c9cf070a)))))) (q (q (q (q (q (w 0x137239bc3a913a2 0x35d46b784a70382 0x146c29287370c22 0x2c9c6b482ed0a3e) (w 0xe141e785830df2 0x15fc2f389cf071a 0xf3e1b085830dea 0x119421a85d91339)) (q (w 0x27641b086f5075e 0x160c1b086f50e0a 0x303228dc3cf0de2 0x2b94593851f88fa) (w 0x1be41e786f10a36 0xe1443143cf8b06 0x160c57283cf0a37 0x1f422f3caf30a4b))) (q (q (w 0x1bf437d846106aa 0x5437c85050a12 0xf3c4314461879e 0x1bc46b684608c23) (w 0x5401286110bce 0x198c2ff8525079e 0x1c0a1e7c3cf0a36 0x1092230c3ef1376)) (q (w 0x14961cd851b819a 0xf422f3cdbb01f5 0x2d3c335461187de 0x26760d987a0911b) (w 0x26ee30780250ce9 0x92c126817b1765 0x42c33c49c7891e 0x14407449cf8c6e)))) (q (q (q (w 0xc74542405180aa 0x2766282876880ab 0x323a579c0250c29 0x3546a34b2d84ce) (w 0x2ece6e98482969f 0x310e036806911b5 0x3e4022819b0569 0x11cc21a8b35103e)) (q (w 0x244c094801f12ae 0x1604427835d025e 0x414327481f8286 0x26aa647c6f90cde) (w 0x35a4081838b070e 0x1c924d5cc8f0202 0x251c50187f91452 0x160c3dc8073049a))) (q (q (w 0x26c48d83e301b6 0x10144d58c8f08e6 0x264c6b480ff0202 0x28a66b48101080a) (w 0xb9459a82e9155d 0x1ee420284731452 0x35a407f89ab0136 0x13042114a298202)) (q (w 0x21ca211c03d02ae 0x34e42118321006a 0x18c033824d0866 0x11cc05b8b3500ca) (w 0x1044005858114ca 0x35a407f82d10b06 0x108e51481030202 0x212c03a80c1103d))))) (q (q (q (q (w 0x129c3d044c1924a 0xf2405c84c1047a 0xccc01a82db12da 0xd64401831501b6) (w 0x160c26284731236 0x29944a481470846 0x160464781010206 0x36e5148d6901fe)) (q (w 0x21ca253c1f51141 0x13061ab80351406 0x6bc43981a109b1 0x251c260883100b6) (w 0x1141cd84a7049a 0x12409783bb0fba 0x160405585831162 0x51c239891b056a))) (q (q (w 0x40c5328d691292 0xbc4647810101fe 0x6be514842301b6 0x129c12689470981) (w 0x28a409780450736 0x130615a81031162 0x130410787db14e9 0xb6c2ad833306b6)) (q (w 0x2ac06d82f1035e 0x160c2c0891b1292 0x108c51480ff08e6 0x36e64781011ad2) (w 0xd0402f80b3048d 0x3fc10780db12ae 0x40c02480970706 0x6be64781011ad2)))) (q (q (q (w 0x129c03a887101ad 0x17c1cd80af0166 0xd041da80ab056a 0x255c20684131236) (w 0x4bc07f80db0846 0x12404b83831452 0x4046478d691162 0x35e0d780450206)) (q (w 0x1145408a7d0569 0x1f6c4ca41af825e 0xb7417881af041e 0x56a0d7c101012e) (w 0x2cc26287d91456 0xcdc01a805f0012 0x6bc1ac880310ea 0xfa44ab84130b06))) (q (q (w 0x12406d842301ae 0x323c08080ff012e 0x40c6b483831452 0x160c27e865481af) (w 0x301432840db9ad2 0xeec27c84fb0ca6 0x287c2e4415b878e 0x6be32389b70c82)) (q (w 0x246c1b686b11279 0x222c32981af1ace 0x1142c080ab1832 0x1241c1843501fe) (w 0x357c32780e11162 0x191c31d850f1ad2 0x744438a52835f 0x246c224800b00be))))))))) (q (q (q (q (q (q (q (q (w 0x193c024838308d2 0x2a044ab401d8b02 0x193c1c1801d08e6 0xd5c5aa84cc803b) (w 0x17c02d8009006a 0xb744ba42f1866e 0x13ec32882f106b2 0x1241c183e912ae)) (q (w 0x18fc287864f0c8e 0xccc25d85c885e3 0x11cc59a815b05b6 0x3fc2c0801d05e2) (w 0x357c32780e10706 0x191c31d8d6901ae 0x11cc2c082f0803b 0xe0c06b801d035e))) (q (q (w 0x3fc0708d5f1ad2 0x264a00ec6470c76 0x520adccd10ae6 0xa6442d81af907e) (w 0x1942178c2c1190a 0x13fc27d801502ae 0x25c67a8462866f 0x1604326824717a6)) (q (w 0x1ac19b824a8683 0x35a42bf86550682 0x291c4a1858116c6 0x190c402865a8683) (w 0x22141308656876b 0x1604326864b044a 0xa8413e83410c7e 0x24da112c6430cb6)))) (q (q (q (w 0x1922206c0990816 0x300430b840d12ee 0x196c15083410c7e 0x2062206c2250c86) (w 0x30421984fd09f2 0x15fc32a83b3081a 0x1a12112c2250836 0x195427e8647006a)) (q (w 0x190c32d82a10afe 0xd0431f865703f6 0x74c00a81cb044a 0x15fc32a81df0bea) (w 0x74e31d83b50c86 0x74a112c2dd10f9 0x33d20e9c5811ad2 0x28e403680670172))) (q (q (w 0x10d458d8b6307d2 0x4ac679846508ce 0x16046b4864d0afe 0x103627c8652876b) (w 0x1cc27f8015131e 0x16042bf865516c6 0x16046b4864d08ca 0x2682209c1d30c82)) (q (w 0x1034211c98f1546 0x15fc32a80351632 0x191c27f8015076a 0x19342bf865506ce) (w 0x74c32084130b02 0x19444b0812e83a7 0x13f427d80950c8e 0x15fc32a863f01ee))))) (q (q (q (q (w 0x30403480710682 0x160431d8d6903a6 0x190c2bf82f083a7 0x1032178c1d3049e) (w 0x15fc32a8b13031a 0x35a4178434183a6 0x387c56b42f18b02 0x9cc0b6863f0c2e)) (q (w 0xd041788cf104da 0x1604327863b1ad2 0x1aec0e942f183a6 0x195417880150c86) (w 0xbc62c08d690afe 0x190c42d89d703a5 0x74e2c08d6905e2 0x216a178c13d120d))) (q (q (w 0x128a1a0c299052a 0xecc43343b58a42 0x250c61044138d3e 0x15ea224c1d3049e) (w 0x196c4f5829310b6 0x150c0e983ab0d3e 0x129e32180730a7a 0x190c06dc0db0039)) (q (w 0xa4c42d82c10983 0x1a7c2c189eb0caa 0x74c1d886490756 0x190c22480730a7a) (w 0x74c20984a710f6 0x18fc2608976894f 0x1904107863b17da 0x1924209864b0422)))) (q (q (q (w 0x14ec0e9855b096a 0x195425385410412 0x190c42d8c348983 0x196c26085830c9a) (w 0x14ec2a085430422 0x74c209864b094e 0x128c0bd8b88894f 0xc440be84c48983)) (q (w 0x5bc058815c82fb 0x11fc27d86508623 0x133625384f90ca6 0x93c5d587d91841) (w 0x4ba29dc1d30cb2 0xfa41f78b1f1396 0xf9a2fac1d30cb2 0x1fb2327c3b10fba))) (q (q (w 0x27456a86490a86 0x2c429d820f1062 0x160c32681d30cb2 0x14ee26686550c86) (w 0x194c29d85050c79 0x74c32c80b108fe 0x19542c1864d094e 0x160c6b4453b899a)) (q (w 0x1334358c6550d0b 0x17d403889288d77 0x30842c1864d0cb2 0x195432181d30a76) (w 0x159432c47db899a 0x190c0e9853b1842 0x19023eec53f0a86 0x21ec21048199026)))))) (q (q (q (q (q (w 0x2b8c324481f8c96 0x160c40f83ad0c76 0x133432a853b0c7e 0x237a40fc3970182) (w 0x190c0e9853b1842 0x14ec610865b1032 0x1f6c35d864303a6 0x160c0378b628fb7)) (q (w 0x1f6c29c84cd0caa 0x14e469f8463094e 0x129c32c86bb0fb6 0x19540e985830c9a) (w 0x22b431f44a7899a 0x190c0e9853b1842 0x1f72253c4a7010e 0xa6442d8293103e))) (q (q (w 0x308416084a70c86 0x17d432181d30a76 0x19542c1864d0d76 0xa4c42d44a7899a) (w 0x21ec321857b0532 0x74c32c865b1832 0x133625383af00e2 0x13f4328832b0c8d)) (q (w 0x266c266453989f6 0x4bc04c8d3f08be 0x74c32c83ef163e 0x14e432a44cd87d2) (w 0x194c6f588188a77 0x308462b863d09f2 0x196c32a86430c7e 0x1964266864d0b06)))) (q (q (q (w 0x216c6bb45f583a6 0xcdc328863d14c2 0x17d404b84fb09fe 0xfcc30b86550c86) (w 0x19342c1853b0c92 0x74c32c83e9099a 0x160c06d8654866f 0x74c32c83ef0c9a)) (q (w 0x14e435840db866e 0xcdc1f480db025e 0x30b444a80b881b7 0x30b219bc07100ce) (w 0x1ee19b807500f6 0x195206dc0db0c85 0x30ba19bc58309fe 0x36c0e98659094e))) (q (q (w 0x160c60c8b8c899b 0x25c55b80b10c9a 0x13341278bab1842 0x36c25381d30cb2) (w 0x20bc32a44cd8c86 0x6a229cc5830cb6 0x74c32c865b10b6 0x91c03784a70cae)) (q (w 0x2eac1278449012e 0x14e40e98c210cb2 0x21c431e86430c82 0x19641278bab1842) (w 0x30bc266864303a6 0x36c0e98659094e 0xd46a788028353 0x18f427e8647003a))))) (q (q (q (q (w 0x306432a8b8d066e 0x6a46b481030b06 0x129c0e986590c86 0xdec6fd40db81b6) (w 0x11d429683971332 0x13620d4c62706da 0x14442be41d399fe 0x11262b48c04866f)) (q (w 0x129e30681df0df9 0x29e455f85231319 0x60414244cd85d6 0x148e19882da850b) (w 0xd7229cc10d1391 0x310c240453b9826 0xbac56385228beb 0xbac0e082f48a47))) (q (q (w 0x13e43c34617957e 0x3dc01182e28c4f 0xb0c380463d81f6 0x192603983248c8f) (w 0x1e4a358c3ef1309 0x1e1235dc657130a 0x142c35647db8a0a 0x10d42f087da8fbb)) (q (w 0x1c0408f86ad08c6 0x142c39447db87f2 0x1f6e31a86ad0fb6 0x1f6c3c88db11b15) (w 0x186c195873c8fb7 0x1df4231845f07d2 0x36b43ee87290a12 0x1c0431a811f0d5a)))) (q (q (q (w 0x1d7208fc7db0e9e 0x1f7608f87db8b06 0x1ab43ee87e50f15 0x363a3eec701008a) (w 0x1f741328791023e 0x367a08fc7010c6a 0x2fa3eec6ad09fe 0x264714481981ca)) (q (w 0x10d42f0874e903f 0xfbc022845b12f6 0x207c39e87dd0eba 0x1e443c9876f023e) (w 0x1e143be87290afe 0x1ab428285090a16 0x2f2a08fcdb10f16 0x2643fe46ad80d6))) (q (q (w 0x1e445b98635139a 0xabc2bf87930cae 0x61c62c87010532 0x1e2c12f8aab023e) (w 0x1e142428d0709f2 0x1ab6034811f0d5a 0x1ab42d4c06b0b51 0x16a408f46ad823e)) (q (w 0x1d7427c8d9e8b53 0x16a62d487850d5a 0x18d2356c0fb0ced 0x1d7423e82a116e6) (w 0x160c16d87010f22 0x1dbc3be84e90afe 0x1ab23eeca3d0f26 0x97c3c546ad810e))))))) (q (q (q (q (q (q (w 0x12143c28c5909f2 0x1ff608f818d030e 0x1e2c12f81e518b1 0x47c242878509f2) (w 0x219e1f789cc903f 0x8ba323c1cb0c8d 0x3e433b422f84e2 0x37f4380488b803e)) (q (w 0x222c27980f6915b 0x22b6456879289e7 0x91a117c083045d 0x9ac15e48b184de) (w 0x195c51686e6857b 0x237e3b780c5019a 0xa4c68382050ff9 0x241e08f8bbb052a))) (q (q (w 0x47c0c687fd1a0d 0x27cc10f8c588ffb 0x24a608f818d131e 0x18d436582bd156d) (w 0x47c043808d012a 0x25b645686e6857b 0x20c24c2c3ef1b55 0x37ac6c8498d843a)) (q (w 0x9644cac045023e 0x287e0ab80b09397 0x28a60e38b7f06b9 0x72c38080451b39) (w 0x26543c94a2b8dce 0x2a40538838932b 0x68407880e913a2 0x1d3c0c98079033e)))) (q (q (q (w 0x22b406180cd0cae 0x19dc3b785a90dce 0x13e43c58c1d1a0e 0x149a053c1810f0a) (w 0x1d3c4e884b706fa 0x68c0d080cd01e2 0x1b9c0c988ad033e 0x241a054c1810ede)) (q (w 0x1dbc03c80a9145a 0x13e43c5825f0cee 0x307468384850f0a 0x25dc39e40a9823e) (w 0x47c3a78617018a 0x30742428677008a 0x1ac439e40f19a0e 0x1b2c3c880f11b52))) (q (q (w 0x81441887930afe 0x13e43c580450ffa 0x307468380a70f0a 0x29e0548657023e) (w 0x29c37380c31159 0x60433b80a90cae 0x2a64c283d4814f 0x1b2a078c0451b4d)) (q (w 0xd740ab82dd10fa 0x18d460e811f038e 0x2340788d971a0e 0x19dc22f80450c36) (w 0x21c12e40f18c6a 0x375c3c88da90d96 0x1cf417589ef0c2e 0x1214053863501e2))))) (q (q (q (q (w 0x1e2c08f8c1d1a0e 0x1b9a053c78509f2 0x1d3c3fd88df0b46 0x2b4356873d1b52) (w 0x97c33b80451116 0x55c0e2801f090a 0x1e2c683811f0386 0x29c60e878509f2)) (q (w 0xd44054878a814f 0x1d3c5be872909fa 0x7c46186e7019a 0x1dbc04a8977015a) (w 0x29c33b8045023e 0x1f743a740a98d96 0x28843738947019a 0x3dc00f81c71186))) (q (q (w 0x125433b804501f6 0xcac39484fd0f16 0x25b2056c0a7023e 0x3c60e288c30302) (w 0x19dc08f801f01ea 0x185e0668d8c81eb 0x185c3738073131d 0x21c1f180f501f2)) (q (w 0x19dc022811f015a 0x2b6054873d014e 0x6b424d85270b09 0x24a40e18add16d2) (w 0x117c08f8bbb031a 0x10a43a740f5814e 0x1b9c06180cd0cae 0x1edc204840b01ea)))) (q (q (q (w 0x1dbc07c88110c6a 0x1b2c0538677008a 0x2a605680a90e7a 0x11407ac34d08cd) (w 0x2df46de84f28853 0x1ca230bc0450ede 0x230c37386170852 0x2b41f480a9003e)) (q (w 0x1b2c0538677023e 0x93c4ca87008153 0x47c05380a91856 0x1e2c0588daa8153) (w 0x2b6054877d09f6 0x36ac36589cb0f25 0x1df427d87010f16 0x29e05680a70152))) (q (q (w 0x222c054c0f1023d 0x29c06080451a0e 0x20c427986ca815b 0x19dc022806900de) (w 0x2b408f80a70182 0x307454c80a8815b 0x11405380c1015a 0x214432b40a78cee)) (q (w 0x1e4c40282ad0dce 0x72c02286470532 0x2a6053811f0e02 0x1aea056c2e71535) (w 0x341c40f8045055e 0x261426480a70152 0x225455b84cd0e7a 0x207c60e8485023e)))))) (q (q (q (q (q (w 0x13e43c580a71a0e 0x3c62d480a90f0a 0x6fe3e881bf157d 0xaf407b80c101e1) (w 0x1dbc2d481bf0e7a 0x121433b8045023e 0x341c40f8141183a 0x29c51580a9014e)) (q (w 0x2a61ba8874814f 0x1e12078c0a70fb5 0x3c6078878b09f2 0x36620dfc0a71b1d) (w 0x272c3654045808a 0x1e4c38082a1008a 0x1e2c0df87910dce 0x16044e58790808b))) (q (q (w 0x1e4c053875d0d96 0x6945ee41bf8e02 0x55c5e68ab6857b 0x307c0c685a9037e) (w 0x1145dd811f008a 0x29c3ae8583023e 0x371c3ae404581e2 0x116022877d014e)) (q (w 0x70c5ea82bd0521 0x310c63b40a782ae 0x78c2ff80390212 0x3ea078c663003e) (w 0x10c02680e90202 0xfcc65588db0072 0x89c5cd87030a7e 0x18840788af904d2)))) (q (q (q (w 0x25c03086630de2 0x7c034806d013a 0x55c42a81c3162a 0x21c5ea85d10da2) (w 0x7e458440439062 0x1b40ab84f511b6 0x10e418804300d2 0x32aa026c9210de1)) (q (w 0x21c021804d1096 0x1884036815709ea 0x672021c831012e 0x1bcc50984311582) (w 0x13540e38a57003e 0x9ec4e2816b162a 0x1bc039806b15a6 0x11402181570402))) (q (q (w 0x1574378808d013e 0x234655404d8cc6 0x13f437788db0cc6 0x6240e18b750dfe) (w 0x1cc569826d15f2 0x55c37c820100de 0x13438186f10086 0x1bca026c6f11242)) (q (w 0x13f437788db1942 0x9bc37f84c108ea 0x1bc0398ad316ea 0x7d40ab86f90402) (w 0x1bc434b80450086 0x3c634b804d0c42 0x70c10e826b1bd9 0x13431080f11856))))) (q (q (q (q (w 0x1a5c02181570df2 0x3c61078042809b 0x10c37c8201028d 0x1cc4b0883a823f) (w 0x47c0f286ff00d6 0x149a08fcda50086 0x134427e86ff079e 0x25844e2817b0dde)) (q (w 0x8740c48d37028e 0x47c61581c300d6 0x1be402180f1009a 0x2e02021c69702ae) (w 0x1bc437a84610866 0xb7455f858306ae 0x30ac0ab84c11bae 0x1214022827b1ade))) (q (q (w 0x1a5c615821d0086 0x2072026c07300de 0x8c4026855d09f2 0x10c24286fd092a) (w 0x10c2428ba300d6 0x1a5c0218157114e 0xa3455589c6809b 0x55c0268187050e)) (q (w 0x1a5c02184851036 0x2bdc5cd87aa809b 0x64c04b891281e3 0x2f544e280f1023f) (w 0x10c242804d1062 0x347a078c69702ae 0x2c240b5c0fb006a 0x71c00f84f50cc6)))) (q (q (q (w 0x9bc1348621195e 0x20c404381570df2 0x12140268bd5138a 0x13607886970086) (w 0x2c24310816b0cc5 0x7c0ab809d012e 0x21540218485010e 0x1bc2078c697009a)) (q (w 0x1bbc55f866317de 0x17fc137862109fa 0x2dd40f186ff0982 0x2adc418821d15f2) (w 0x70c0bb801f01e2 0x1be4242804d10aa 0x136021869702ae 0x20c404380970bcd))) (q (q (w 0x13434b8663041e 0x1a444a40f18bfe 0x229c528892d15ae 0x134021801f0df2) (w 0x3c634b815701e2 0x1bf434b81eb1c11 0x35ba0b5c0f10086 0x3c40b581c7006a)) (q (w 0x3c634b81570086 0x5ae29f856b11dd 0x143c27f80f11c15 0x67627e86328327) (w 0x13e45ef41bf8c4a 0x13ec31942bd8c62 0xc74413862f0b06 0x242c312837b057a)))))))) (q (q (q (q (q (q (q (w 0x67215ec3fb0c5a 0x31a15ec2bd0b06 0xeec29f40c7887e 0xcac3124375878e) (w 0xaf427d84fd0c5e 0x11215ec5830c66 0x107429843bb9326 0x15140fd889f110a)) (q (w 0xfce5868044879f 0x107621b84390b5d 0xde4198801910d5 0x10c655880448853) (w 0x112230ca9f1205 0x11642fd426184c2 0x18cc04786c888b3 0x133604582bc811f))) (q (q (w 0x1e3a110c4930441 0x150402244f396d6 0x150604a812e8a63 0x4ba266c4cd17d1) (w 0x2a6433c456b92ee 0x72c16187028b53 0x168c14c85a9038a 0x33c33c80ab0182)) (q (w 0x7c07d86788b53 0x1c0c14c88aa8ba3 0x82c14745e78ba2 0x72230bc5e70b52) (w 0x185c36685d11572 0x16a42f3828f03ea 0x1c0c08785d0851f 0x235401a86130cf2)))) (q (q (q (w 0x70c0f48d2c8ba3 0x1cc4b0873e8bcf 0x2adc3668297012a 0x2c542e880870bce) (w 0x1e1a2e8c5a90cf2 0x1edc6f985e78a02 0x22c39f86370176 0x8ec0328773012a)) (q (w 0x2c5414b81f500d6 0x1dfc0b781490cf2 0x16a451f81530906 0x17462e881510d9a) (w 0x258414780950e7d 0xac433c8b030156 0x1cc5cc86cd034a 0xa5c546820b00d6))) (q (q (w 0xa3e2e885a90b46 0x36ba2d4c3c313d5 0x126c29345d1851e 0x1e3443f8dbf1706) (w 0x6b40e184fd0d5e 0xa3c3958295034a 0x25fc58c8b98835b 0x1cfa30bc18d151a)) (q (w 0x19e456580ab13f2 0x55c03586cd00e6 0x69415881ad0386 0xa542e887731732) (w 0x7c0c68297151a 0x13f43c641ad8c2e 0x6b42e883450c2f 0x6b60c6828f0e56))))) (q (q (q (q (w 0xa3c2e8c6170e55 0x23643af4617831a 0x1e542c18bb70156 0x30406a80cf0ea2) (w 0x19e40c6828f0e56 0x1abc055c617035a 0x186e08787028c2f 0x112316c6130cf2)) (q (w 0x2c8c0224635947e 0x14fc2d487aa8c8f 0x8441d883df07ce 0x24e44f58a4e8caf) (w 0x19de108869f0a7a 0x69c366861b13f1 0x186e33c873f068e 0x120448046978c26))) (q (q (w 0x2ac00f869705d6 0x186a34bc617006a 0x184c00f86970cae 0x51a30dc617006a) (w 0x82c121826b04ce 0x25404686cd0c6e 0x1dfa121c0870ee6 0x90c39f8abf0a02)) (q (w 0x7040c386790f0e 0x186c2428617051e 0x18b407d40ab8156 0x185c01a80ab0cf2) (w 0x382437e40ab803e 0x7140d08b8a8487 0x12ec1c1804900b6 0x3fc6478103006a)))) (q (q (q (w 0x13fc27e80150dde 0x68637f8d690202 0x41406d46178d0a 0x18b62c08d688c37) (w 0x5f4262817b017d 0x36c08281a082f7 0x6866b485830b62 0x1b5232bc98f0029)) (q (w 0x142c396871b036a 0x182c08786fa8d0b 0x17dc08585f28d2f 0x46c08786188be7) (w 0x153436c411b8be6 0x19ac3a986050e9a 0x17ce15088848a9b 0x2ec2356cc13038d))) (q (q (w 0x155460246b1855e 0x94400946bb946e 0x1b2e0b281fb0027 0xd4607d835107a9) (w 0x2e7a373c08d07e2 0x212402246f183ca 0xeb61d680448df3 0x112101c2030089)) (q (w 0x154c02242098412 0x15562aa80448aa7 0x11229ec53d0089 0x11fc022453f8a7e) (w 0x1566294855888ff 0x1212108c2110089 0xe8c02244858a52 0xe9e1d380448747)))))) (q (q (q (q (q (w 0x1121d5c3ab0089 0xec402243b38766 0x83610680448763 0x84a2abc5290aad) (w 0x154402242138a52 0x83e10780448aa3 0x120a380c8f10089 0x24ec02244838a52)) (q (w 0x1cf649680448e53 0x11239fca370089 0x1ed4022474f9462 0x1dbe49580448ebb) (w 0x1123bec9390089 0x1e5c02245e38bc6 0x1e2e53a80448f0b 0x1123c8ca250089))) (q (q (w 0x208c022479392e6 0x1ed64a980448f2f 0x298a3edc9c10089 0x26b402247dd8a52) (w 0x20462948b6e8ffb 0x11240eca4f0089 0x2d74022481f9676 0x20e657e80449047)) (q (w 0x112424cba90089 0x2dec022484b96ee 0x21f65de804490a3 0x2eba445c5291769) (w 0x25ac02248ab8a52 0x237e5e18044915b 0x112477ca510089 0x29c402248f19822)))) (q (q (q (w 0x248649b8044920f 0x112494cab30089 0x26f4022492b95aa 0x24de5688044925b) (w 0x1123ecc7d90089 0x8b4022450d8a1a 0x16c62d88044845b 0x9e249ccc890089)) (q (w 0x301402242798a52 0x251e53580449277 0x1124a9ccd10089 0x1a7c02248b99172) (w 0x36606c80448d3f 0x1124b5cb470089 0x2cc402247cf8f9e 0x81e103804492db))) (q (q (w 0x115a4b9cac30089 0x24bc02244578a52 0x26166e88044925f 0x366a4c9cc4f0089) (w 0x37dc02249958a52 0x268e29489a2935b 0x112437c86f0089 0x29bc02249bd9622)) (q (w 0x69e0d380449383 0x112120c5290481 0x152402249c593e2 0x7660ec80448a93) (w 0x112421c8430089 0x287402249cb93f6 0x27c64fb804493df 0x112481c9030089))))) (q (q (q (q (w 0x14a470e41918322 0x65e0cb804493ef 0x112480c9010089 0x193c02249fb992e) (w 0x284e54f80448c9f 0x11244ec89d0089 0x14a45d94a1d97ee 0x1f163e280449443)) (q (w 0x11225ac4b50089 0x2f1c0224a2599ba 0x56e0ad80449457 0x1123f1c7e30089) (w 0x112402244138826 0x235e46b80448893 0x112026c5290099 0xdd4022416b82d6))) (q (q (w 0x1186230804486eb 0x112294c6770089 0x37c402241a18342 0x11635d80448cef) (w 0x1b9235dcc5f0bfd 0x2bc416d47eb8fd6 0x1e6429a831d1aaa 0x34743c74a318ff2)) (q (w 0x28fe52d8742946f 0x1d42523c3e90ae9 0x52527c74307de 0x30f43a54a518a0a) (w 0x1b1c27c86c894a7 0x224600f889094b7 0x1afa531c3e912f9 0xb4466c4a6588c6)))) (q (q (q (w 0x2426222890894d7 0x18fc35a81050cbd 0x255c40c847294df 0x29c622a86b49033) (w 0x29c453acacf12ad 0x2fc53786c300d2 0x29bc03c80ff016a 0x2a7e037853e9537)) (q (w 0x2a3e0b98223151d 0x394551cb3f08e5 0x26dc35940e5810a 0x2643d5892b025e) (w 0x10d4073844b0d7a 0x2dc59f880908e6 0x3fc3618a6f01ca 0xe0c27e86b8936f))) (q (q (w 0x1b244db845108e6 0x197c22a85810b06 0x2a6c53780ff0d6a 0x114415f49b782d2) (w 0x26dc22a8a6f01fe 0x17a15fca9b014a 0x2cfc6a28887151e 0x1b0c22a80690b02)) (q (w 0xafc0528a6f01fe 0x370c54d89b70d6a 0x296537816901fe 0x2a2415fc16908e5) (w 0x3fc361804b14e2 0x12e052800b14de 0x2e213ac22304e9 0x3fc02d846d00d2))))))) (q (q (q (q (w 0x1156038853e88a3 0x9d42288053057d 0x1604025800901ba 0x2940058a8901fe) (w 0x2a8a025c6c314de 0x2c5448085015e 0x6402786a880a7 0x3aa057c00b1512)) (q (w 0x14c05780f30096 0x29bc07f86c31512 0x2b8453880a50016 0x640b988188097) (w 0x14e004805900ba 0x644ab80e5016d 0x197c08586b4814b 0x204a025c04b0c3a))) (q (q (w 0x37602586b511ce 0x3960438ce51349 0xafe36284fb0d91 0x2a4c35c44518b06) (w 0x2e5400280108c3b 0x1acc3fd80cd0f4e 0x11d423c8c1f0baa 0x4bc35e839b0a5a)) (q (w 0x1b3c5dc832b0352 0x1b0c35b867d0b02 0x12540b4865f0096 0x13e452d861d08a2) (w 0x160c36484ff0d26 0x2e411e8838800b 0x1e9c00f8087026a 0x37409280790ff6)))) (q (q (w 0x11fc34984130d7a 0x13ec52d84ff0d8a 0x160c36486cf02d2 0x1acc002865f0096) (w 0x112c3cb40118b02 0x6a618f8bbe81bb 0x1a4c60f847f0d89 0x1b2427f8a5b09f6)) (q (w 0x114623f8c1e847b 0x1400885830479 0x28a45d085268023 0x11e601a838506b6) (w 0x1ba436d89890fd9 0xbab 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950939722104838),(2,123707272880182),(3,10847144907794660253719),(8,123707273224246),(9,144296340242930414832713970194536255045672),(10,1425454),(14,47152276320987249069269020),(19,355801964828868625),(20,1085491219280551951),(29,8892357580805304074383),(33,1058472918306521134),(34,74962071826278524663537778),(35,65288783350142316842197135),(36,8412728721339046895761),(37,12214255649),(38,1040432126954569774),(40,63173310847859545213141137),(41,4624946525520637617903571123183758),(42,8670987641972487307438),(43,842269347316768798),(61,534846620821112814623561818262),(62,7859258829188887683222),(71,8855256894083166822423),(82,4624946511013085029141205778276488),(83,69823841746828046554751146),(84,1058469621383405766),(85,1116995523670302840),(86,1085494517682487497),(87,564568665895151981096003018889),(88,126456119107681),(94,7969808679346279465096),(99,562999986166915101),(107,932345738648887327),(108,995415378846400626),(109,1277980),(110,123709756252274),(111,8855419042361449373723),(112,85771571175457),(114,8523368653384993406999),(119,990895282853224588),(120,127005874454574),(122,436897547668422671),(128,10470228001),(129,10470162465),(138,927827290380312637),(139,72543149586752627638919200),(140,10469777441),(141,83572547919905),(142,123155504037921),(143,74962034730104752700743831),(144,436884901741330449),(151,1753174),(152,1116976274834137118),(153,34456821090472030252384262),(154,74962256293718159898493070),(156,14905419600110310195234),(167,12027736546106405347334),(173,136903627563122),(180,14564114486),(181,7748465774756885626994),(187,1040455770481967273),(189,614090803631881119930512515220),(190,136355549880457),(191,8892371075658583056529),(193,972895731106570441),(194,1121524415823536303),(200,70729097265501268822294642),(201,12281847872),(203,1053960524197716082),(205,517964540790104138),(206,131951596527640),(208,10469916705),(211,102816619053134),(212,8670960626971792859293),(214,9150643509288452178040),(215,103366643785774),(216,8892389092256384262289),(218,37782289463144991374442527),(223,131955221004312),(230,122105197422654854925770786),(233,1080993118353334442),(234,277331515939597768003812868140),(236,842273745968218226),(238,12282282041),(240,2271877479334687806636249575604240),(252,8670992152169519866010),(254,1378164162030895155),(257,100617462112370),(259,68915708536074926610923634),(260,12148170866),(262,102816619585650),(263,12282388594),(264,12550824050),(265,837769598330101875),(267,123315045737123898500644930),(268,282280554353321082217820389410),(272,134702188298408),(274,896269657999597593),(278,13825359902),(279,75264635128894884081279129),(281,9150666051479267893455),(286,1080966727120863286),(287,1080966727188471920),(288,8634112118189757825074),(289,16108044352),(302,69823804902845401920643094),(303,1085494518957334697),(304,37783138157505163148353567),(314,1116996623853338792),(315,1044962122311000233),(316,74962256217116280275992632),(322,94012204007450),(324,131951865233441),(327,9150517408498885935224),(335,4243043903368260198426),(337,9150666051479267631279),(346,119857237147681),(347,1117024664621293736),(350,123709487775768),(351,131956831862838),(359,14794739153262386675778),(367,436896997912944662),(369,117570471193471488694116358),(376,131953543487632),(378,1053962173465280654),(384,8412710712440176369806),(385,1058466322915647630),(387,1058466323519627465),(389,65289705903524282327285908),(391,564567458592767445992035500180),(392,1035919732711039073),(395,136354475212833),(396,1103511116020621519),(402,1053962723422486682),(403,4612208494812061982770),(405,127008090284239),(408,113813212414094),(410,15906595021),(411,563012082002788401),(416,765697708895248445),(417,119861063303371),(418,1085494515534741673),(424,3247018813573319352342),(434,544988886527975456),(438,1080993118353580239),(442,121510330515570),(445,1026944424327389391),(452,72845344589573134576918664),(458,72543814313632103021019278),(462,1121523315976298665),(463,102158438020457321854566470),(465,118211795902578),(467,120410819158130),(469,14295916658),(470,120410953375858),(472,14430134386),(473,14698569842),(474,1085494518957351078),(476,8892357580805170086086),(477,118761685704818),(478,1040455772025569327),(479,20771540470983943131799324541116284994),(486,604181238061297173290005241992),(487,37783396492986988374745143),(496,8412683686993852940441),(505,1058472919313989746),(518,128653330358300),(521,136354610241650),(522,1121521666105114777),(523,9150593986187843231944),(526,117269494288334069109948482),(529,8670811983992618975386),(532,62569475050789542951002254),(533,436897547668422673),(536,1017933926738837618),(542,436899197137412125),(548,9187537021627946123378),(552,8855495628299160641650),(554,134152365236338),(555,1117005965138223182),(556,55011437963718945912832032),(557,544988887400505376),(560,581901642342917683977958031474),(568,32039412254177977467748358),(571,517972787932577842),(572,596757828733772546724802691217),(573,1621353595046060072),(574,14430150809),(575,129208120270962),(576,15705358563),(577,15436898419),(578,15705333875),(579,136355079839911),(580,277330306866150144393750085666),(581,544988887064903712),(587,842266593169178656),(595,1053921485226065969),(598,544999334170386520),(599,8486466153638326837385),(600,123617277192009961460531234),(601,13282160193960348811304),(602,124259244089458),(605,1013423729169260689),(608,9150666051479267647654),(609,1117020816129196200),(610,1117024664621220008),(612,103366643851418),(614,1013393482733314071),(621,8670987641972487217325),(623,69521130730622216419066004),(626,12550840477),(628,1085494518957662409),(629,1085496716705767594),(631,1058458625931321514),(632,8892375592454766067885),(633,8854941590977798987805),(634,118209782366374),(635,131957301805228),(646,9187537021625127215218),(649,121504424427580),(650,4169401058205087760416),(651,8670956117324985655441),(653,409872651033993247),(654,15705358542),(655,123159732461601),(657,69823399137573463825432678),(658,4243161012353009934367),(660,136354609979506),(663,67128468243458542767206983551720685602),(664,124258908258418),(666,1058470170803470504),(667,1008889887535603799),(668,436879402505289753),(669,62871780463769990797197343),(670,134155586650226),(671,134154512908402),(672,117651435413527),(676,810745801005662322),(678,8855419042363597340737),(679,2515308503280075497729613917339700),(680,136905641074802),(681,136905640812658),(682,134704470073458),(683,136355884990579),(684,134704402956403),(685,136355885252788),(687,963836847220981792),(693,963800558974787610),(694,1117015867252736089),(699,72845455256526777952116878),(707,1751936541212622854),(708,1035945575932575886),(709,14315123789751604543522),(710,8043600134497370824774),(711,1823994135250550790),(712,1085481321395208337),(713,4612194960922563051549),(716,262473514573395310948597170186),(717,14647165183078376472610),(718,14499591248083033849922),(719,963869287847886934),(720,14610325767817192390702),(721,12617998506),(722,10884029392041627942946),(723,4543794601768025598484034134114448),(724,136355885293757),(725,8412701696994047139994),(726,3186995),(727,14315123807345938333762),(728,16107061278),(729,136355885326525),(730,98967590600828),(731,123616834470152191827386402),(732,14647165200672710262850),(733,14905473672996545216558),(734,14942313105852063088706),(735,123314123386405015691821122),(737,62871780089971773629202519),(738,15705358400),(739,1058466323519676623),(740,1425521),(742,3187027),(743,436892596644823057),(744,136355549659256),(745,1040445877025063113),(746,74961665795221624745287738),(748,120960977617053),(750,37783396492999086157029405),(751,14462751814677760114728),(752,129207382008015),(753,1062978720179503218),(754,391858252256043039),(755,136355146301543),(756,2454431560583041301546289728946210),(757,136351656124446),(758,65289410557456870878118033),(759,1053945129088696474),(760,292759816382890001),(761,4612203968122623287322),(762,1035952723563503767),(764,111611974123661),(769,4612230989720387510304),(776,544988887064920134),(779,10469507105),(781,85766269313055),(787,136355146301553),(790,16711385121),(794,102815746965618),(798,963137300016918435932225585169),(803,1035946125620854898),(804,1053962723153830042),(807,1040449723704721522),(811,1058448728715903022),(814,16174022686),(827,131956630732914),(834,65894058065260926329946143),(842,563013731203121181),(843,1035907085977788447),(845,9150688574425945243852),(846,117570471175457090184601610),(847,15167873138),(848,127008023109787),(849,1085496717980852429),(850,8080583716078418067488),(851,128656686366774),(853,8670987648019868508330),(854,53199193171117051912388639),(855,136355147006072),(856,8375673092609590755485),(861,1116992772810154000),(869,19109802622433807865576990167013924910),(875,9150593984536695742522),(883,3579060206900091281433),(888,1085496714558021798),(892,1062978720179241074),(896,986406529451376754),(914,16108044494),(916,1017933926604423282),(919,15705161852),(921,126458467852378),(922,128658297241686),(923,1026941125859541149),(926,842273746773524594),(927,74962071826278524797993074),(928,1008923972597653593),(935,8892389116448459006066),(942,1058473471284658290),(951,124259646742642),(955,563013731605815325),(956,123157785034785),(958,124259109585010),(962,986407080079966322),(965,16376414322),(968,120410080764018),(969,972895730905194610),(971,120960977182834),(972,16108011726),(973,126453434687504),(974,125359158403281),(975,8744783628215493673102),(976,16108011694),(977,292764765258981393),(978,9150621011629736509529),(979,409860003831472150),(980,9150666047626010296409),(981,12617998487),(982,1058459725644046478),(983,1058459725644292241),(984,544999333566095415),(985,8264979067335235330075),(986,8855495628300301713522),(987,1026940026482163865),(988,1013428126947156118),(989,544999332492353591),(990,1085481322938507406),(991,8486484160886587252763),(992,1080943081916342302),(993,270246766115504142),(994,1058448728514576498),(995,544971292731129894),(996,1058466873409683663),(997,113259361976353),(998,74962256293719262832951494),(999,990912328974811250),(1000,8523422700980246069390),(1001,8412692695292820635790),(1002,8670987648019868377263),(1003,1026937277300465809),(1004,101167351930994),(1005,1121520564580032626),(1006,134704403030131),(1007,990894734506721437),(1008,1058448728514674830),(1009,124257364795506),(1010,508942495779250208),(1011,3357699267022003896351),(1012,29319808824925078294028319),(1013,1080966175620202557),(1014,544999333096513592),(1015,6936818032816577257612),(1016,932355637073027214),(1017,101712946692184),(1018,128101225758808),(1019,131956831289451),(1020,16108044518),(1021,409860003831472142),(1022,124259512311922),(1023,1040440377856114857),(1024,123154966519841),(1025,1013423728900579470),(1026,562985691509030944),(1027,100063678767134),(1028,136355885252793),(1029,8412710711340798976150),(1030,1085468127255675049),(1031,247715573772001294),(1032,134705007009907),(1033,562985691509096480),(1034,4612122903329330626591),(1035,725165861937872960),(1037,1044962122311065775),(1038,103366643630194),(1039,134153036587122),(1040,66196141946244982651985978),(1041,1058472920589344882),(1042,8412728729038447321295),(1043,1040449725382910154),(1044,1085491219147604166),(1045,1013426478417297472),(1046,1062978718233125037),(1047,4612194960923368480800),(1048,1040432131183337622),(1049,9150593984536427307062),(1050,1117015865104793657),(1051,16107814942),(1052,1117016964818419826),(1053,13825351744),(1054,16107814976),(1055,103366643802285),(1056,123153624080415),(1057,15369388146),(1058,120411020517526),(1059,1062978718233223343),(1060,9150602976892477169778),(1061,1117016964482875506),(1062,1085494517078286505),(1063,936862535235518608),(1064,71032952232058840738758770),(1065,16108044318),(1066,1040432130981970062),(1067,15436726302),(1068,15705161758),(1069,102265050898493),(1070,1116992773347090489),(1071,1053928081825734717),(1072,13824950319),(1073,13825851456),(1074,833234654902837280),(1075,4612231007314452684829),(1076,118761685950647),(1077,62871485144761566481203340),(1078,544971293066715168),(1079,56524071293057989585592434),(1080,102816686727321),(1081,16108044462),(1082,1058460275534569670),(1083,128657893621807),(1084,128657894260832),(1085,123159933321309),(1086,1099002568590942322),(1087,129206173802669),(1088,563016481593032760),(1089,1080949679992610849),(1090,517946946456313882),(1092,544999333096251417),(1093,1080930438875078768),(1094,119856431841313),(1095,6825858310556631916575),(1096,113812741693455),(1097,130307833036972),(1098,102816753819802),(1099,136347294523422),(1100,55616786528941771532173456),(1101,1117021357562339383),(1102,1058466318552809536),(1103,563016481593065532),(1104,563016481592983602),(1105,4464575984431777832985),(1106,6494042121949904592922),(1107,1053944579131490446),(1108,1058466322848489614),(1109,9150395803062139527283),(1110,1099002566443196530),(1111,103908211359776),(1112,1121496924475826326),(1113,1116976274834137143),(1114,8597218666330316988586),(1115,544999332492271641),(1116,8412701704139731845234),(1117,1085492868750647503),(1118,55313890563358362695893018),(1119,544971292731113504),(1120,292766415130460189),(1121,1058448728581857422),(1122,517946396499173414),(1123,66499000149073489048109087),(1124,517967838720778295),(1125,120410953302203),(1126,252231819058208793),(1127,544965794837291033),(1128,120960977617083),(1129,103915594293390),(1130,96218677321870),(1131,8671005660764881961024),(1132,3579082731498452025370),(1133,1058466323049865370),(1134,128107668250680),(1135,846779546565165170),(1136,539796867865449282692048142365),(1137,9150688559029158297750),(1138,14765744330),(1139,136351656902713),(1140,15637545097),(1141,1013428127551529110),(1142,118210788810902),(1143,842274297670320242),(1144,1098993770350174322),(1145,8412692696942356586638),(1146,1085463728604979342),(1147,8412728729038447386839),(1148,15435563055),(1149,702630265642000443),(1150,6936818032816577216652),(1151,1085485721589465289),(1152,124259243876466),(1153,990912329042026610),(1154,118211594494102),(1155,1121511768487010418),(1156,4612231017210728374301),(1157,1026944424662982860),(1158,3357699264821437128733),(1159,118761685475478),(1160,563016481593114706),(1161,136351858401432),(1162,120410617782426),(1163,130300517449820),(1164,98414009008210),(1165,1026944424931451080),(1166,563016481593163832),(1167,4280162589091381600311),(1168,986407080079573106),(1169,127008962429102),(1170,1035928531555958934),(1171,134698295296056),(1172,8412701704137785655410),(1173,16375799922),(1174,1058472919582457970),(1175,842273747041992818),(1176,134698563764284),(1177,563009333156601885),(1178,119311374598343),(1179,120960977428594),(1180,131956630470770),(1181,1099007517198532722),(1182,1058466322915647686),(1183,544971293066526745),(1184,85214298890262),(1185,14161477815),(1186,16108044367),(1187,124259512279154),(1188,12282405017),(1189,4612095881731566354463),(1190,517964540790104090),(1191,131951059927073),(1192,8670992143371883397274),(1193,118209849516146),(1194,414381198463688735),(1195,1026944424662892697),(1196,134702725243050),(1197,391843957598208031),(1198,265729972281516054),(1199,515043509127709532471063355532),(1200,1040449725517127830),(1201,563003285842771994),(1202,8892389116998953074861),(1203,7674777857857472315418),(1204,109963579097225),(1205,103366643654770),(1206,846779546565058674),(1207,1058460275534569614),(1208,409845160357371926),(1209,571997215002210520882378014834),(1210,396364600662482975),(1211,391843406298734618),(1212,1085494518957400233),(1213,563003285842886688),(1214,121502545149984),(1215,1058448728514699406),(1216,563003285842837578),(1217,563013732344275035),(1218,1121511768352768114),(1219,127008761258150),(1220,1116994974383554617),(1221,265729972281516046),(1222,8523229028602338467990),(1223,1058448728716075162),(1224,1013426478417846350),(1225,9187505493678755217522),(1226,571992983282041853086264336499),(1227,120960977641626),(1228,8670983144970466771151),(1229,14497276083),(1230,16108011567),(1231,73752592536779443454320793),(1232,1058449279075868826),(1233,71032435525044950306791539),(1234,117659959230487),(1235,563003285842886736),(1236,1080990919330308294),(1237,118211527016481),(1238,1121499123700424818),(1239,436899747295928349),(1240,123159932780577),(1241,544999332425162777),(1242,562985691509047338),(1244,129206173704365),(1245,1080943082922696719),(1246,1058473471284396146),(1247,111606604980306),(1248,846779546565034098),(1249,4612203985716957077530),(1250,53801811172329814988398618),(1251,8597025012095827361942),(1252,247715573772009497),(1253,1040449725315604594),(1254,563003285641371677),(1255,1116976278525190177),(1256,1026942225773822109),(1257,1121523315976560841),(1258,1040449725517127863),(1259,101709188136992),(1260,15705350191),(1261,37783396492990288990052411),(1262,8892398125847945208020),(1263,57128423418805974448898184),(1264,8707921672962785788108),(1265,1040450275608510671),(1266,4169256924873861890073),(1267,1026942225639629000),(1268,71032804604059206840533146),(1269,136355885252797),(1270,4612231017210325721117),(1271,1121520566325100658),(1272,8523287577596651708530),(1273,1040428282691272873),(1274,391848903789723673),(1275,4243043903368260304922),(1276,391843406298734606),(1277,129208119681138),(1278,119303521927200),(1279,134705006485564),(1280,114910240571529),(1281,1080993118353596618),(1282,4243165518152532746269),(1283,66498447071048940483936400),(1284,563013731270271005),(1285,563013731203162141),(1286,4612231017210325770269),(1287,1022380894805778519),(1288,8855495625552529318092),(1289,8671010171516301705330),(1290,66499000698512643587309599),(1291,698105774689484831),(1292,562999986703556637),(1293,129207314800733),(1294,134154512687218),(1295,824254950284402785),(1296,8375664083211111284851),(1297,124802355322930),(1298,968391028141899890),(1299,13060817284972170494002),(1301,1040432130981847154),(1302,1026924631440031901),(1303,1035907086716248113),(1304,72544035697081734317637800),(1305,1117015867454570701),(1306,824258249557745814),(1307,8855419001678512980000),(1308,120960977658043),(1309,29319845736435318991872029),(1310,1085496717980950733),(1311,70730425570698803507068954),(1312,7748434238013682426006),(1313,129207717552333),(1314,101167351947414),(1315,1121530463204606041),(1316,114363102445583),(1317,15100411934),(1318,127008090284233),(1319,9150593986729276547159),(1320,1425515),(1321,131957100593242),(1322,508960090381475872),(1323,517963990832963606),(1324,1121521666105204940),(1325,131957100298294),(1326,292764215704543257),(1327,72544220164525770350887084),(1328,102816619479190),(1329,121510598287392),(1330,8264961050737501454368),(1331,123615100291544634567647238),(1332,69823878784447326914224270),(1333,1117015867454496920),(1334,113259898847265),(1337,129208119345182),(1338,564568667998080806049184645265),(1339,563016481593163864),(1340,1044962122311327951),(1341,8117414171977224265882),(1342,517963990832963654),(1343,563016478237302816),(1344,120960977592525),(1345,4612231017210392879163),(1346,1058470170803519662),(1347,122407096840658888262115334),(1348,1026944424931295389),(1349,436899197540114461),(1350,102816485294234),(1352,123707272855606),(1353,123707272585270),(1354,8412701705241055789210),(1355,85766269542430),(1356,78617229123610),(1358,4611978784841914384401),(1359,134154512719986),(1360,8671005645374336917646),(1362,124807925784691),(1363,103915862761628),(1364,292764215704494102),(1366,8412701699742960402574),(1367,1035948325248549047),(1370,4612194960923368357905),(1371,1040432681274695830),(1373,1040455772025569454),(1374,7969822188495894134929),(1375,1040455773166624934),(1378,8523413693780991590574),(1379,125908511481958),(1380,8855495625550381531290),(1381,69823878784448976383066262),(1382,128107668250740),(1383,8301958157414907936913),(1385,12349530278),(1388,8043613682685285965914),(1389,292764214429425678),(1390,129207784546474),(1391,355810211233259542),(1393,396364601467789343),(1394,15033565217),(1395,927843788289327131),(1396,1080966175620202523),(1397,128104850071694),(1398,113253993013263),(1399,123709890822174),(1401,648586519216644111),(1402,131957100331066),(1404,98967590600768),(1405,614090803558139179633424580776),(1407,4612231017210728382493),(1408,47152719195987748541956156),(1409,8486322025807343861928),(1410,16174022720),(1411,8523422706478744264861),(1412,1040455773099507878),(1413,65892213116164768994426940),(1415,9150688566178265882809),(1417,102816753819818),(1418,101716571013289),(1419,837765749569536142),(1420,842269349196808334),(1422,941318849084186656),(1424,70730683775565250262589585),(1426,563003285842837530),(1427,1085492868750647441),(1428,129207382008013),(1429,119305132736568),(1430,55315034689386229911437448),(1431,72543592795042589885022240),(1433,1058470170803527855),(1435,120410080772283),(1436,9150130059342674067486),(1438,16107815036),(1439,1026944424327389329),(1440,5030631863957386563715866889134251),(1441,1085496717980590253),(1442,680093575471693855),(1444,1053944579802652841),(1445,842273747780182166),(1446,1040432130980929551),(1447,120409074098346),(1448,436884901741330463),(1449,990912328639144093),(1451,119853277749278),(1452,1085496716705767622),(1453,1080982122162995230),(1455,247715023881977881),(1456,990890335050899596),(1457,1008921775722152029),(1458,109412682432649),(1459,1103511113872875695),(1461,562982392370028573),(1462,747675611052908593),(1464,136903627759817),(1465,544988885588344857),(1466,1085492866602901679),(1468,8670983144970063831185),(1470,8670996655768945770638),(1474,129207985979598),(1475,103916131229846),(1476,9150666051479267508390),(1479,8707921672960638042284),(1480,995364245246730300),(1481,1013411633064902808),(1482,517963990765748250),(1483,1080993118353195178),(1484,1116991675178483832),(1485,103916131229862),(1486,927838292006977680),(1490,990912328840593562),(1491,968375087236792473),(1494,8412728729038313152669),(1496,124806650757288),(1500,9150404784419448447030),(1501,129205234262191),(1503,990912328102273181),(1504,68915671624569631903293594),(1506,8412710711340798935190),(1508,4464630029828476837910),(1511,1080993118353236138),(1512,103366643867802),(1513,118209849516210),(1514,1040432681274720431),(1515,69823878640316744065187990),(1516,15435964446),(1517,127001244287006),(1518,8375664084311025746090),(1520,4612231017210392879133),(1521,927840490828922958),(1522,15705358383),(1523,55310754594347282367463447),(1525,517946396499173398),(1528,37783396411907901363773471),(1529,1008905284121591904),(1530,1035926881885814886),(1532,391843957598109727),(1533,66497783078335928956305556),(1534,8892393620597305114769),(1535,1080966174814240798),(1536,292766964819157017),(1537,981897980947316763),(1539,1117024661197946937),(1540,15705161775),(1541,596756014607177867081553363110),(1542,15033630753),(1543,1035911484024561697),(1545,644064778452729887),(1546,3357663238224448061471),(1547,101167352111273),(1549,122408351372412926619615298),(1551,1080993118353318063),(1553,1117012562409168989),(1554,614090803299551452793926451256),(1555,819723307741085710),(1556,8043600124601765904416),(1557,127005942538415),(1560,5839020054),(1561,977328953398583327),(1562,563013731606028348),(1563,8043744299717789376590),(1564,6715173337014974275610),(1565,927837185045168150),(1567,644062579161038879),(1568,16107815019),(1569,129207314800791),(1570,15436726319),(1571,15369683150),(1572,1121523314097250473),(1573,1058442131310518414),(1574,842269349196734606),(1576,65892065542198983366279192),(1577,824254950418817166),(1578,75263602025642968384438417),(1579,4464621008333423632416),(1581,72542264296171569928200206),(1582,16107814959),(1584,72542264296171569928200218),(1585,981863890114289680),(1586,1080949679992610877),(1587,8855419025868774957083),(1588,9150404751430273728542),(1589,8006706630953030377486),(1590,554663027599186068203928551455),(1591,8043172264493277700128),(1592,3209999211442194341917),(1593,62679277158430),(1594,127005942538409),(1596,3579060199205053390874),(1597,8043744286519219970071),(1598,292764765259038735),(1599,3578961115064912044047),(1600,614065412020142039976609316895),(1601,4612231007314721300512),(1603,20771215915288153484462613428554760226),(1605,66498483964537087903039633),(1606,66196547657538609962229900),(1608,4464548950739385712671),(1609,136355885293748),(1610,8154420235271450837128),(1612,131953878229050),(1613,9150512902143969075257),(1614,74960116241692341310070841),(1615,75263491412736369298186390),(1616,517967839324987442),(1617,4243192539750297198647),(1618,1053962166686457949),(1619,4611978784842451247129),(1620,3579078225698190778397),(1622,123159127375905),(1623,1026919682966642856),(1624,981886981669912590),(1625,436881601528569878),(1626,8264961052936457420826),(1627,1080949679992471584),(1628,131951059410974),(1629,1080962878159519856),(1630,3579060206901097914393),(1631,9150512885652569923662),(1632,981883686357368922),(1633,126457663143994),(1634,65288783368158364753363089),(1635,1116978477548707933),(1636,927827291655610446),(1637,8670987648569691291822),(1638,4612231017209721741367),(1639,680106769611423799),(1641,981886981669904411),(1642,680086977596620831),(1643,7932928700348474990728),(1645,9150422828507389165599),(1647,68917073739274662092333259),(1648,1035946124346056878),(1649,118210050850999),(1650,1040450275608486038),(1651,119310837670039),(1652,806213056735731741),(1653,8117553784115428565140),(1654,68916704736807853516595336),(1655,8043483010116975058966),(1659,436899193714614294),(1660,819738699360370702),(1661,1080949679992348697),(1662,14361845782),(1664,131956832059504),(1665,4464630033127280664598),(1666,1080993118622073051),(1668,15705358460),(1669,4243016880121228550169),(1670,126458871267424),(1671,15436726396),(1672,71032804631086303169601739),(1673,986399377458036796),(1674,128658297012282),(1675,128658296766492),(1676,128658297274458),(1677,8633724803119682150415),(1680,131956831895610),(1681,131956832206944),(1682,74961665921321318558793817),(1683,128656686399546),(1684,9150666047630171045977),(1685,119857236893723),(1686,136355549855864),(1687,120411020517559),(1688,10201341985),(1689,120960977158295),(1690,123159932805150),(1691,116010759012502),(1693,16644964449),(1694,6789108968389319205000),(1695,945838393240854617),(1697,118210050842790),(1700,1058448729051619482),(1701,126450683093025),(1702,981897974974750798),(1704,1080977167783157775),(1705,15369773168),(1707,6862625694617493258272),(1708,7933045805483725889684),(1709,74960263297668294092652576),(1710,96768164479022),(1712,128657893703713),(1713,119853277724705),(1714,9150404751430206750752),(1716,15033663521),(1717,3357573164031870754841),(1718,83015275634702),(1719,15705161792),(1720,128657491869786),(1721,128657894522976),(1722,15436726336),(1723,69822218379288215059660832),(1724,8486322025807343845518),(1725,544992183451983894),(1726,131956026753114),(1727,7969961801733878521992),(1728,83015275634714),(1729,7896134305131719491634),(1730,15705350223),(1731,8523382168583667310797),(1732,9187519005580034957516),(1737,127005942538286),(1738,127005874397230),(1739,78617229123606),(1740,8523219982912391184416),(1744,1040434330542137494),(1745,118209849516213),(1746,100617193644201),(1747,114905475383328),(1748,1040451924875927702),(1751,136354878570616),(1753,8744765601171123798112),(1754,37887480728195765903539943364824760456),(1755,78617161973782),(1756,547232368480420023590592848008),(1759,1062978719843836079),(1760,1053962723153895575),(1764,1425511),(1765,1117019163706794048),(1766,66528306159680),(1767,109407246106646),(1770,1121496924475957398),(1771,1040455772025577647),(1772,7674696810111240904840),(1773,55009482491735398500532255),(1774,4243142982560129671199),(1775,6715132791975823499290),(1776,517946396431958042),(1777,74960116115560208347357206),(1778,211686776753045521),(1779,128657893679200),(1780,8707921672962785812686),(1781,8670811983985437507616),(1783,1117005969499996217),(1786,8117288054694580789388),(1788,508960090381090833),(1791,66498631741153310279942292),(1792,563009333223759931),(1793,1080925485367771150),(1794,292766415130451997),(1795,8855270421928506237040),(1796,16107003968),(1797,16108011584),(1798,132503365943350),(1799,8412557572458243481754),(1800,67706708650214640843178016),(1801,72542412068296288983539762),(1802,680075981473701917),(1803,936862535235526801),(1804,15436054641),(1805,16108011644),(1808,1058466323049865373),(1810,8670996655769617293516),(1811,9150404799262721056832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563521 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221230ec3610a4d 0x27e409746938182 0x4ec0c38b028d53 0x2e44b48c949033) (w 0x1c11a48878792 0x317400a4007846e 0x1a7c035892892d3 0x28a636189b78862)) (q (w 0x10b403481691241 0x23dc5324a6f875a 0x10d41f4804b0d86 0x278c2fa48f794de) (w 0x23dc4908a29075a 0x278e28386c48beb 0x17d423f8a658d72 0xa9c2894a719452))) (q (q (w 0xba436789d10c7e 0x23dc3c28a290902 0x2872153ca6f0d86 0xeb435982a70a86) (w 0x370453888f71242 0x17d447b892114e2 0x16bc2e6839e854f 0xe7c22086ce873f)) (q (w 0x116c1b28467065a 0x106c02586b70d82 0x1b3441982a7025e 0x1b2422f82a70afe) (w 0x13f4364432d89fa 0xcb454986be873f 0x8845a18aba865b 0xb6c1d3877d1276)))) (q (q (q (w 0x5c41cf8a3d096e 0x1b1423f83f30eba 0x1b0c19682dd05c2 0x51a110c2a7025e) (w 0x87c10942e195d6 0x1cb4641872a865b 0x1b5220dc71b0e3a 0xd244d345cd9932)) (q (w 0x247a1a4c39b083e 0xfbc35745f58a8a 0x13f43ad47859ae6 0x1d7a49dc71d11ef) (w 0x13e431849a79846 0xcdc3c44a1d8c66 0x2c2c3824a2989f2 0x216c47d870494df))) (q (q (w 0x124c246878a91f7 0x2a3e6df801494e3 0x123428085090ed2 0x13ec6a94a938922) (w 0x51409f8bf51537 0x13fc3b64aa38286 0x2a8c40d80150b06 0x1e2a551c48f091a)) (q (w 0x36fc36f823b03f6 0x2542488493091a 0x4fc0a281430b3e 0x1da427c8d529557) (w 0x2a8c3618a791556 0x123424784a30292 0x311c54d87651246 0x2e146c249239546))))) (q (q (q (q (w 0x248c54d8ac70e42 0x112c5a949238cde 0x1c8450887689537 0x12343b684fd09f2) (w 0x248e491858305b2 0x1244246832109ad 0x32744ad866e9423 0x210c0fa8af90afe)) (q (w 0x5140a1887d0b3e 0x124c45686c3027e 0x28443904843891a 0x54528850b0ed2) (w 0x206c5498bf4915b 0x123c24688ad1423 0x2a8e0a28143027e 0x1c8453c8d250ac9))) (q (q (w 0x1da454985030eca 0x1244247848d1b7e 0x210c45587731246 0x4fc0a28af9193a) (w 0x15fc45681431546 0x7ac09086089087 0x51409f8af90396 0x48649187550286)) (q (w 0x15945498ac71a49 0x4fc16c82d50726 0x1dcc4918143028a 0xe14281872085ab) (w 0x149c2bf88ab05aa 0x50c09f848f0242 0x12346df8769028a 0x15fc64e41218922)))) (q (q (q (w 0x4fc57c82310242 0x1b0a090c143028a 0x123c24681211422 0x4860a28143027e) (w 0x2b1c2cf8d2514f9 0x128416e850b0e42 0x4fc24681450eca 0x54491848f0286)) (q (w 0x210c3a3857f0a12 0x12343c58121002a 0x33433741218926 0xc54190874712c6) (w 0x141c3b487210a6a 0x248c3aa848d0a02 0x48436f8145027e 0x5140a1813f0b6a))) (q (q (w 0x545c789d885ab 0x12340a181210922 0x32744628a7085b3 0x52416c881b0d86) (w 0x15fc16a87650946 0x48436f848f091a 0x5140a1813f15f2 0x9641f785148243)) (q (w 0x1db427d8bf485ab 0x50c0a2813f0242 0x4842e4876c85b3 0x8ec04a866e8727) (w 0x13f43908ac70b3e 0xe4c40d86c303f6 0x123c24684a30292 0x4fc36f81210eda)))))) (q (q (q (q (q (w 0xb6424a81450286 0x50e27c8768827f 0x172209fc13f14e1 0x1db4248848d1b7e) (w 0x1db40a1813f0242 0x379c3ab41218242 0x50e27f86e4827f 0x51600a8a511a35)) (q (w 0xb661c1812908e5 0x1e521c9c1130dfd 0x216c368448d8e82 0x5345fc448f91f6) (w 0x1246399874c829b 0x1dfc3ab8c830f01 0x318c23244938e92 0x26fc27045358c0e))) (q (q (w 0x182627f86748b3f 0xb741ee83d7025d 0x198a1eec397010e 0xffc3e9466f98d2) (w 0x60a1edc12107b6 0x27ac29f418380da 0x159c2a2848c8d87 0x30a435f46df8ac6)) (q (w 0x1cce65284628e43 0x1eda16dc12105b5 0x48440547418242 0xf8609083e08e8f) (w 0x242a1bdc12106f5 0x4843e647558242 0x1da609087d28ecb 0x1cfa3b6c12112ad)))) (q (q (q (w 0x4840a3473f8242 0x1dce0908a58828f 0x27423cec1210f39 0x48420a47b78242) (w 0x1f3609087d0882b 0x2a523e8c1211559 0x48456547d38242 0x210e09088f29017)) (q (w 0x209242dc121167d 0x48445d48258242 0x22b609089e69157 0x2f1245dc1211781) (w 0x4845eb48f38242 0x242e090892891f7 0xee22d5c1210b55 0x48445c43b98242))) (q (q (w 0x248e09089e89173 0x3442494c12119bd 0x48410349578242 0x25ce0908972840f) (w 0x2eb248dc1211235 0x48454449d18242 0x279e0908b2693b3 0x264a4f4c1211b69)) (q (w 0x48451649938242 0xc0609083009423 0x32ba024c1210091 0x4841874a2d8242) (w 0x1f5e09087d6861f 0x383a52cc1211815 0x48401d4a718242 0x1e7e090879e8077))))) (q (q (q (q (w 0x29a253ec12116e9 0x4845be4a698242 0x284e0908a129513 0x389239bc1210e6d) (w 0x4842304a938242 0x2a560908b0688c3 0x3622022c1210089 0x48453a4aa38242)) (q (w 0x2be09080ae94eb 0x292029c12100a5 0x48467640a58242 0x26de09089b69557) (w 0x20e2090c12105c1 0x142463942e1843a 0x2002556c01514a2 0x15c070480180ae))) (q (q (w 0x1c2404a8cfc81c3 0xb2c16689109563 0x184438649118e2e 0x2546184ab38e2a) (w 0x15fc38a4ab98cca 0x2b0e28187069583 0xb2c16489810e15 0x2b2e2d9853e958f)) (q (w 0x35449b83b3103a 0x160c38b870d158e 0x1c52563c2110afe 0x2b462bf89119222) (w 0x1fec3854ac7958e 0xcc40898d87003e 0x10143a0870d06ee 0x2b6a56ac32b05d6)))) (q (q (q (w 0x2b543118ad7803e 0x2b1c3698ab90e12 0x1912570c6ed1586 0x4b406080c3140e) (w 0xf041e2838501ee 0x2b843b4833106ba 0x42c045832b05d6 0x2ae43848ad50c46)) (q (w 0x1bb45618ac70da6 0x4b44948828825b 0x42c04587a70e16 0x1b4c3768ad50c46) (w 0x1c2419582eb158e 0x4b63328ac31572 0x33aa1e2cab10cc9 0x204c36948298f6e))) (q (q (w 0x171c1dc49299bd6 0xb2c16688c88773 0xb2c164851a8b8f 0xb6c1e384608a37) (w 0x11fc3a78a3d10fa 0xcac17583b888c3 0x142c38343b98642 0x15fc2c18ab28e9f)) (q (w 0x21f638482cb058e 0x160c38689810e2d 0x232638582cb0592 0x4b4388847f136e) (w 0x2602096cad110fa 0x1a62164c2cb0592 0x1c5c37685091252 0x24a604c892090fb))))))) (q (q (q (q (q (q (w 0x1bb4332811310f9 0x1eda43ec5830e1a 0xeb419087c911fe 0x21f42808710947b) (w 0x1bb438a82590e1e 0x1842096c12d0afe 0x1992308c2cb058e 0x13fc34c451b8a36)) (q (w 0x2ae60968ab38e26 0x2b12201c4030655 0x13ec3874ac388fe 0x2b460968713158f) (w 0x1c2a56ac4fb0e25 0x2bae46d8ae18a36 0x199457583b11561 0x2b4427e870713f6))) (q (q (w 0x4b438984f90e22 0x1a841e245c78b8e 0x7d44c784fd0e0e 0xb3456884510a66) (w 0x1c4c27c87110596 0x2ae42e386d3025a 0x2a60548754825b 0x24521e2c2c90e2d)) (q (w 0x11fc4db45c780d2 0x2ac623f8946936f 0x380255cc12d0d6e 0x1c42568c5e309c6) (w 0x1c4a55ccab909f2 0x2b52575cab90b06 0x2b56575870f0b06 0x4b435b84fd034d)))) (q (q (q (w 0x1c4c55c8ac695d7 0x188c132887c9573 0x1c3c3b987410e2a 0x2ae42308903063e) (w 0x2aba43ec7cf0dda 0x21f40cb809d0c9e 0x19120cbc12d0d6e 0x22e406883e9135e)) (q (w 0x4b435b86ed0776 0x65c21a8ad50e1a 0x1c343088ac0832f 0x65c3848ab915aa) (w 0x1916276882c832f 0x1914270880d1761 0xb26164870c8c9f 0x2322416c1e9038d))) (q (q (w 0x2f74424487d832e 0x21f457587129173 0x2326107877c90fb 0x21f4369819715c1) (w 0x2adc2bf8ab2832f 0xfc438a862304de 0x33f41e88611010e 0x1adc16582c70e12)) (q (w 0x2c438a42c7825a 0x13ec389870d0afe 0xf4609686b70e1e 0x13fc38983b9058d) (w 0xf44386851b0e16 0x209a1f8c74f0da6 0x29c228dc32b0f3a 0x2f44530894310fe))))) (q (q (q (q (w 0xc8409686b711b6 0xfc4285870701aa 0xfc41e2870a87e3 0x44c56f43c58e1a) (w 0xfc638686ed0cca 0x1c2a164c2c90e2d 0xfc438382c91886 0x1c42164c3c5010e)) (q (w 0xb260d982c914a2 0x65c16582cd1231 0x20c404e82c68597 0x4b435b870d0596) (w 0x4b61e882c90d32 0xbac19583fb0ed1 0xb264ab8826858f 0x4b40cb85811221))) (q (q (w 0x65e06a8d48825b 0x1a6c26c81c106b9 0xb4c3da878b0646 0x160426282b705a2) (w 0xfcc3ae81710b06 0x212a0b8c47f1576 0x1f8c0c7820f0282 0xfcc0b8815708fe)) (q (w 0x1a6c3c542b78b02 0xadc37c8add13ba 0x1d740b888c90b02 0xb9c191417188fe) (w 0x11fc56e892d05b6 0x4ec57d42b782e2 0x160c27b8bcf038a 0x1be4107832306ae)))) (q (q (q (w 0xb4c0b88add125a 0x160423f82b70efa 0xb2e18e82da856f 0xec417642cd85ce) (w 0xb441e2c5810e7e 0x5c423f82cd13c2 0x48413b43d18bc6 0x8245a0818f028e)) (q (w 0xd5c1088581041e 0xb5c3be89e10b06 0x11fc2f183d105a6 0x1ed2090c2b702e2) (w 0x134c16b83d18b06 0x5c21f8c2b70242 0xf420b8c3f1078a 0xadc09084d305a2))) (q (q (w 0x4f42c0855a878b 0x70402a87e302b2 0x1e7c23f878b05b6 0x48426983c502e2) (w 0x156a0acc3f1056e 0x2e221e8c13d097a 0x1e2c25183d11326 0xb6c0b886a302b2)) (q (w 0x4840d183f1078a 0x3e2090c47f056e 0x1322016c02d0196 0x54c4164159855e) (w 0x68e358820682e3 0x7c64af81a503e1 0x1b9215bc267028d 0x151c24443c5847e)))))) (q (q (q (q (q (w 0x11ca1e8c5670aca 0x216c23943f18896 0x13260858704898b 0x51a269c42711e5) (w 0x6344bf8b19151a 0x178e1d883e28a8f 0xb5c2398383140d 0x156c64983cb0b66)) (q (w 0x156e19087008797 0x198a03ec3a500f9 0x46c31085ff0212 0x46e43d8a548213) (w 0x1e32308c97b0d7d 0x153a311c78709f2 0x153e0968439086e 0xb741758975025d))) (q (q (w 0xcac1868a788ccb 0x1a6604e8da8861b 0x1cfa264c4c90cf5 0x12d623f83b1096a) (w 0x12d42f183b10891 0x1bd459286f28893 0x1a6e04387cc896b 0x1d0443a8da70eb5)) (q (w 0x339417583e9080a 0x22c04a8633025e 0x31f407d86c9010e 0x267460381b310e6) (w 0x18cc08586748d63 0x1b4e04a8a568d6f 0x305a209c47f0825 0x224c29346ed84da)))) (q (q (q (w 0x151a380c13b03d2 0x27e44bb801f0182 0x1c2628580148e0f 0x1c2e195840b0465) (w 0x4946bf81790171 0x168a0bcc079080a 0xe2386c2b10316 0x52387c97f1346)) (q (w 0x36a43fc47119062 0x33ec4e447138e4a 0x25dc39d47158cea 0x195427986748e2f) (w 0x35406886e503f6 0x6e416144f38d92 0x195437286751316 0x1bfc44180d50fd6))) (q (q (w 0x38123a7c01501a2 0x1a437f8247049e 0x354372867500de 0x13823b4c0d10caa) (w 0x1fe43cc8321050a 0x35437281fb0182 0xa1624187690d92 0x2a4c3e483390605)) (q (w 0x10c449086470902 0x10c6038806f00d2 0x19d4060801f0e2e 0x3e414287690d92) (w 0xa140d086750182 0x318439d428581a2 0x27ec43987131062 0x19d403780690182))))) (q (q (q (q (w 0x20c42794647850a 0x1d3c142806f00d2 0xa1606882890c8e 0x17ba279c40b1241) (w 0x22dc3c64647847e 0x1e323a7c3e9080e 0x25cc3cc4769984a 0xf1c16d874f0f26)) (q (w 0x1ac319853f0a86 0x10b448a890b0132 0x1fe23c5c3b3050a 0x1c9c46d835d05ce) (w 0x2ba400f834d0f6e 0xd8433a897713f2 0x10b43ad843508ca 0x1e2c39d83b3050a))) (q (q (w 0x1d6a3c9c5810d92 0x19d4144844b0726 0xecc142842d0f26 0x1954144895c8f27) (w 0x19541448c708f3f 0x1ed633a86e50896 0x44c43682a10f1d 0x19d43da875b0dfe)) (q (w 0x1b941d98285085a 0x1e2e3c6878b0e76 0x116a3dac45b0f19 0xa8449847c9886a) (w 0xecc10786ff0a7e 0x1e4c3c5482d8f1e 0x20b4372478b8d92 0x1e2c142842d086a)))) (q (q (q (w 0x2544298478b8766 0xecc219878b0422 0x61c2a44793850a 0x241c2f786351892) (w 0x14fc1e382db05ce 0x12041928915085a 0x8441d985310f26 0x25aa2a4c2850f16)) (q (w 0x14fc21685490b66 0xecc3c58211050a 0x14fc1e3891508ba 0xa14216878b0422) (w 0x28243c745498766 0x10d42a48a9b0caa 0x1bfc216853f0a86 0xa141d9878b0422))) (q (q (w 0x1cec37386328a93 0x384a2d9c75b0226 0x1d6a373c6e50fd6 0xc3c225826f1a76) (w 0x1940918bfb089e 0x1e2e142820100d6 0x1e4e3cc8157162d 0x32ec7038c750f31)) (q (w 0x1b9c3c580390f26 0x1b9e4b4820103ea 0x3fc33a8095004d 0x1b24393860f1132) (w 0x48c4ae86548f17 0x20a43cf479381fe 0x1943c980b50016 0x19d404a867500d6)))))))) (q (q (q (q (q (q (q (w 0x1b9403580650f16 0x87409e832d0d92 0x1cec37385490426 0x23c55486fe8427) (w 0x18cc39d81f50d92 0x204c3c7408f8426 0x9ec0f18581023a 0x135458a81c31976)) (q (w 0x55c2198b09049e 0x1c9c4a28799156e 0x1cc03582850dfe 0x23c10082130dca) (w 0x202c3cc408f92d2 0xa14047807300d6 0x236c0358712811f 0x84e0398285011e))) (q (q (w 0x1cc10ec8db0ff1 0x15c4260432d850a 0x1b9e55b881b02ae 0x1c4e46d878314a2) (w 0x1ed23c5c79f0ce9 0x274c3ad86ff0226 0x1b943c587b70896 0x19d404a842d086a)) (q (w 0xcb439d87130d92 0x23c46d848500d6 0x84c2a48073050a 0x34a417283e0811f) (w 0x2a6c3db87690aca 0x24542a48be10caa 0x15744688435050a 0x2a6c3ad421384b2)))) (q (q (q (w 0xcb633a82890226 0x1e3c2a4888b0425 0x1e341ce87f88427 0x8143648cbb0426) (w 0x152410588db090a 0x1cc04786ff050a 0x342b880ba87c3 0x274c31984a1115a)) (q (w 0xd5c581878d14ba 0x2c640d28213006a 0xf8409d883f030e 0x1ac03281f50cea) (w 0x82c364843311a2 0xa1446d8485011e 0x21cc37f854900e6 0x84e142807311b6))) (q (q (w 0x2454468806b11e5 0xf86047828500e6 0x11741e089d70ae9 0x70c3c6849b0b02) (w 0x10d432a8aa717c2 0x120c14c86ff0f1e 0xc3c2d986748abb 0x2a6c38680e317ba)) (q (w 0x24544d08c1f0aba 0x27e22aec6ff065a 0x25a22b8c6751aa2 0x234403285490aba) (w 0x84c1f083250e4e 0xa140358073011e 0xf840c6896887c3 0xa140398213064a))))) (q (q (q (q (w 0x354462d43e1811e 0x251428586568abb 0x1da61c986748e27 0x120c1b685010f05) (w 0x1e7e2a487938ef6 0xdec1ae81c1130d 0xb6c16e89d31a52 0xe5c1d48ae307ae)) (q (w 0x1ed618d873b012a 0x872414c20b0c8d 0xd5c453421d850a 0x21cc416cdd702ae) (w 0x12142198829043a 0x8762a4828511b6 0x1cec43ec94f13f1 0x1fe243fc675075e))) (q (q (w 0x21fc01a8a8914d2 0x1f4243fc2850752 0x5242524883884e 0xb9c1ae823b0612) (w 0x220c217831b05b6 0x7c54484850ff2 0x2541d4854910fe 0xebc39d82850cea)) (q (w 0x1b9c23b877a894b 0x1b41cb84a50d92 0xa1454484850f06 0x1b9c3fb44778a92) (w 0x2a24242878300da 0x129600f8549050a 0xa5c28087b50ef5 0x1b240fd86e50dcf)))) (q (q (q (w 0x1cc1d78477094a 0x2a2424287830cea 0x10bc2a48285003e 0x1296142801f1106) (w 0x7ec37286e7085d 0x220c33a83af00e6 0xa1454484850f06 0x1fe223bc4770a92)) (q (w 0x2a2423b86c91062 0x11de036828500e6 0x1e4a373c88b0f19 0x1b403985491062) (w 0x1e0c43e86c88f07 0x19d42528477006a 0x21ca23bc3af0e76 0x11dc14280371512))) (q (q (w 0x1e0e61f8a88894b 0x2884501479390e6 0x2d3c2f0819f1976 0x191c5e88b870642) (w 0x1cc0368549050a 0x2b3c3b682d88c8f 0xa2435b875b0896 0x1bfc33a87930ed2)) (q (w 0xebc39d8067050a 0x129432386c908ee 0xde01b8a888c8f 0x380a3c9c47710e5) (w 0xb9c2d5828915d2 0x332c49e801f0906 0x1f5c3c983211512 0xea423b8647094a)))))) (q (q (q (q (q (w 0x10b223bc549050a 0x236c3fc89d30f6e 0x12145f58231180e 0x152404386e511b6) (w 0x342a252c28508ee 0x1e4319864784ae 0x152437f84a500ea 0x11dc04786750dca)) (q (w 0x2ba438a4075850a 0x1fe43858716894b 0x129431988db090a 0x19d403a828915d2) (w 0x1d62a4828508ee 0x1d436484770439 0x11dc19686fe80eb 0x1bfc160821d80ea))) (q (q (w 0xcb604c88f28513 0x6640f0803f0b4d 0xb6c1e48cb70afa 0x1e7c4e9839d0f6e) (w 0x18cc2c084150f1e 0x301c12a825104ae 0xa4c14c8289049e 0x1524242876b0d1a)) (q (w 0x1b244688435122a 0xa1423b88db1052 0x1bfc10e80750366 0x11dc46d88730426) (w 0xf1c2ac4075850a 0xf84039854911a2 0x84e1428293040a 0x1c4a10ec8110859)))) (q (q (q (w 0xa2603a8727050a 0xa24039821d07c1 0x84e2a482850426 0x23a10ec2d30e6d) (w 0x3174388408f8426 0x20c43cc42898f32 0x25a404b808f00ea 0x93c2c082788793)) (q (w 0x1d4680427997aa 0x42c56f801504f2 0x1d43938633011a 0x1cec04786750a92) (w 0x2bc05242798dfe 0x1d41e48278814b 0x2942fc842e84f3 0x112c07680eb0356))) (q (q (w 0x112c6998079024a 0x84c37282850f16 0x16046038d0a8357 0x2540d586330d92) (w 0x84c37282790d92 0x6ae39d86750a92 0x19d439385b30dfd 0x20140b1801284f3)) (q (w 0x1dac3c788130542 0x2ca41d482da8027 0x4a0b1c7b7085a 0x7ec3ad86ff0226) (w 0x31042a482130dca 0xf52009c07518ba 0x4c33a434b8696 0x7ec04a823b0356))))) (q (q (q (q (w 0x84c39d86750dca 0x22c469d40138a92 0x1b2404b82888477 0x1d40d582790026) (w 0x1b9c3a74013811e 0x1edc17483df080e 0x27431986c9094a 0x10b448a880b065a)) (q (w 0xa1400983af0f32 0x4e10980750a92 0x23e43981210f41 0x1bfc32a88c10789) (w 0x1e3444589b28357 0xc743fc42138b02 0xf8a13cc35b0f9a 0x1cec04c83b1080a))) (q (q (w 0x1adc01a8052850b 0xdec43686ff129e 0x51c1e5853f0756 0xac433b89390532) (w 0x8442728529103a 0x16043c686ff019e 0x174057805a80a7 0x1c92057c3830092)) (q (w 0x2ba196c7990242 0x3dc319894f1b6e 0x1b9406f82a11802 0xcb433a809500a6) (w 0x14e3c786ff0026 0x139440e83cb0a7d 0x8dc37281f5019e 0x19d4009874d0ff6)))) (q (q (q (w 0xf261188581180e 0x1fe455087a70dc9 0x541e4801f058e 0x18cc266810b0d62) (w 0x14c39d82850762 0x19d43a685810dfe 0x14e009832d0462 0xec465d82270a7d)) (q (w 0x93439d816d1226 0x19d4043808d048e 0x14fa113c633041e 0xec41dd8953161e) (w 0xf121e4c581041e 0x1bfc160808f0542 0x16043c6878f04ca 0x19d400986330216))) (q (q (w 0xf1602986c90dfe 0x1c40ec88130dc9 0x25c37f820f0a7e 0xf1402986c90f1e) (w 0xf862f682da8797 0x1c41d58acf14ea 0xf2c03c894f0a7e 0x1f641278097041e)) (q (w 0xf2e1e280530d92 0x11cc00683830659 0x324c16983c7016e 0x99c04b80791012) (w 0x1b243ec83cb04d6 0x9bc00983c500a6 0x14c36483c50fb2 0x9be14c8c0080a7))))))) (q (q (q (q (q (q (w 0x1cea196cca70dc9 0x19d407b808d0792 0x4c33a80df0c66 0xf16029812501fe) (w 0xf1411f8709034d 0x33c137881c878b 0xf1436486ff0c66 0x9be33a8053024a)) (q (w 0x1b241378d6b0dc9 0x3fc0928633078a 0x19d4009874d00a6 0x19d406f88bc80a7) (w 0x1bfc37282a10026 0x4c33a80df1b02 0x16045e4878c84df 0x1d3404380970c66))) (q (q (w 0x29c21e2c0530026 0x2f4453082470562 0x9bc1e2820b019e 0x381c15880ec878b) (w 0xf260678079024a 0x183a1e5c7df1725 0x18cc1e581270f46 0x55454a824f0792)) (q (w 0x2746a1892519c6 0x8fc00a83c50e76 0x9be37f826f0416 0x19d400a89bb01f1) (w 0x9be137878e878b 0xe0c16c80b31bb1 0x33c15982470512 0x1e407580ef00de)))) (q (q (q (w 0x252407f8097014a 0x1bfc33a810b0c66 0x17b2059c26f129e 0x253c05989d908d2) (w 0x42c319809700f2 0x2ce37f867504de 0x2cc3648c330ce9 0x4c3a680530736)) (q (w 0xa262358db884df 0xa2423983cd10b5 0x32ec00480bf02e6 0x23f216cc1250562) (w 0x49403c87ab014a 0x33c0ac855705b2 0x2962c0807900a6 0x29437280df0be5))) (q (q (w 0x2cc36486750026 0x29637f80530f1e 0x566202826f0e75 0x37fc23940a5814a) (w 0x6c47e426f88a6 0x15ec00a8299107e 0x1e3437f888b0be2 0x183c02986750b02)) (q (w 0x9bc50384350f1e 0x33c052807902b2 0x2cc3648095024a 0x301c5f5401b8cea) (w 0x25400d86e50b02 0x2cc36480530cea 0x3418287b88037 0x264137cd7f02f2))))) (q (q (q (q (w 0x56400d873b05b3 0x1fe200dc125014a 0x266c4c787250656 0xb0414c8a7a814b) (w 0x84c39d412593a2 0x1b24109805282b3 0x84e00d86330166 0x29400a86b118b9)) (q (w 0x33c09286750216 0x301c085878f065a 0x84c39d85810dfe 0x18cc05986c90cea) (w 0x33c05241258036 0x54237878f065a 0x133437f86330be2 0x183c05986c90036))) (q (q (w 0x29633a8125024e 0x562092cbeb0dc9 0x1b2400d8633014a 0x282200dc0530166) (w 0x160437f878d1116 0x19543a6878f087e 0x1b22029c0130036 0x27c60080f7044e)) (q (w 0x684009867518ce 0x6c632858100a6 0x20c449c409f8dfe 0x83c04b89491096) (w 0x93c0d58924814b 0x83c04b87d9014a 0x27c319828518c2 0x319c02985810342)))) (q (q (q (w 0x6e33a80130036 0x6c3ad820f0475 0x4c51b409f812e 0x1d6c33a86ff0226) (w 0xeec052c3e90036 0x2cc4fa873a8167 0x19d437f809f0c66 0x1b2463c86fe813f)) (q (w 0x1d6c33a80b38e76 0xdca093c09f0036 0x1a742e5802d0042 0x4b421b841d0b72) (w 0xd9413c8726805b 0x1a342338361005a 0xca4043874d0ed6 0xf8c3a080f9003e))) (q (q (w 0x22c31983b1010e 0x6c3ad878d01ee 0x27c36486750026 0x118c3ad402d824e) (w 0x19d41c9802d0036 0xf8a016c01b0eb6 0xfa43d481598132 0x49c1d8801b005a)) (q (w 0x18cc2058158805b 0x49c1d8802d0a72 0x1d6c33a809f0d92 0x4b42c7402d8036) (w 0x6ae09682ce824f 0x16ba109c12d0b79 0x4b42ce4227825a 0x9e609685868477)))))) (q (q (q (q (q (w 0x2a1a000c12d0001 0x4b45334285825a 0xca609685e8859f 0x306a0eac12d03a9) (w 0x4b410b4373825a 0xe4e096869c842f 0xefa171c12d05c5 0x4b409943bb825a)) (q (w 0xefe09685be8267 0x321a1e4c12d0c79 0x33c497412d825a 0xf363b4875a8797) (w 0x2582052c0a50bc5 0x1f1424044078762 0x1e8405280691202 0x11a62b4892a883b))) (q (q (w 0xcac234801b0b09 0x1c92052c0a5083a 0x29420ec79908a2 0x294384872688d3) (w 0x44401340a588d2 0x41e0838a3a8223 0x13c2234c58315c9 0x36940f9446b8986)) (q (w 0x11de6ef86d088df 0x3da252c97714b5 0x3dc42944c3934a 0x214c04a8a5a89e3) (w 0x13c609784f10a73 0x1b2435f8df90bf5 0x156628286728aaf 0x1c122c3c3ad0859)))) (q (q (q (w 0x13f43c7458f8226 0x169e420867a8b3b 0x11aa2d7c47d05b5 0x63c2bf813b1372) (w 0xb441bb84eb104e 0x30407c446b863a 0x1bac28581a689d7 0x16d40cf896c8b67)) (q (w 0xf2c438826704d6 0x1c1408581a10c72 0x16f62d980148b73 0x8342de8187014d) (w 0x16fe37588490902 0x1c1441888af0f55 0x69a2e5c481041a 0x16d40b6873d19aa))) (q (q (w 0x172c00a81910446 0x2124127867b0b7e 0x7c3e1416d8dd6 0x22e414c80c111a6) (w 0x540c68291131e 0x93c375820d0b66 0x9f42de416d82da 0x21bc4a0892e8323)) (q (w 0x6441068247010e 0x61c45782908b67 0x5b4134826d0b6a 0x83413e85b3049e) (w 0x5b633d81910e0a 0x5b60b685b90cf5 0x6460ab803511e9 0x492106c1cb0589))))) (q (q (q (q (w 0x4ba2d9c2570116 0x4944bb80870f9a 0x2214372412581be 0x2af430745b981be) (w 0x21c1c9840b0042 0x3e44bb80f7025e 0x954603858b0d1a 0x8c4346876b049e)) (q (w 0xa6c2d9863301be 0x1b942dc87eb053a 0x10e429584208b67 0x9e40d581fd0196) (w 0x1dc2ca85970b5a 0x28417e8003076e 0x8e410d810d0146 0x22c46688890ace))) (q (q (w 0x328c23f400387f2 0x10ec1a4407788ea 0x28e2c7867a8143 0x4361398415017d) (w 0x2e920d5c47d1a61 0x2846b180d10f6e 0xfbc0b88035195a 0x12e409780a3137a)) (q (w 0xc5c16981ab02a6 0x241c48085021a 0x34c457281e90232 0x32b2050c45f01fe) (w 0x2b9401a80a38a0e 0x2860508d4b08be 0x2402e83850145 0x3fc698845f15ca)))) (q (q (q (w 0xc8c05040a383d2 0x241c48035043a 0x34c457281e90232 0x352a050c45f01fe) (w 0x28605081710146 0xbcc58a84d104bd 0x12fc2938313017e 0x141c6a540a383d2)) (q (w 0x32b40518935109a 0x279c16d805d006a 0xe2405080791556 0x2b9469881190012) (w 0x28622f80ff03d2 0x36a051c0951a05 0x29ac549410d81a2 0x236437741198656))) (q (q (w 0x35320d5c2a1019a 0x7a66be843b0b3a 0xb120fec98d156d 0x233a10dc6ef1bde) (w 0x21b4537421d83f6 0xb14244856284e7 0xbce16286ee84f3 0xbf637980cd0da1)) (q (w 0xb6a189c1e315c9 0x22140254323810a 0xe261d78e208693 0xede10485530a7d) (w 0xfe600a80351895 0xf6e3e683db0655 0xb6a20acbd90ce9 0xec454f42e985d2))))))))) (q (q (q (q (q (q (q (q (w 0x14ae4538014897f 0x28b22c7cd4b0ead 0x16560e381c902e6 0x1edc2cbc00b1555) (w 0x87c5fd45ad889e 0xebc6ac85ad01da 0x35a460680ff00f2 0x87e6b480d115ca)) (q (w 0xebc080840502b1 0x56422585d882b3 0xd6a0acc21f075e 0xfa4195421f8fae) (w 0x16c0ba800e8b5b 0x15545fd400f80b2 0x1ac29f808100d2 0x216c3aa83a307c6))) (q (q (w 0xe1c0ac80ff01b2 0x11f453640599356 0x16402984fd1322 0x5e45004059871e) (w 0x101407f80991afe 0x2f6c087860c8103 0x424040810282f3 0x37d202cc0590103)) (q (w 0xb6a1c3c339067a 0x35a407f838710d2 0x16417f8071181a 0x140c6b0438f87b2) (w 0x15562818cac87b3 0x2d8412645bd80b2 0x16f46b08de9093e 0x1d1c3a0833d0676)))) (q (q (q (w 0x3fc04d838f07c6 0x1640ac8d69181a 0x112219dc2ff05de 0xc5c2818d61079e) (w 0x32b4606840b19ce 0xe3e2d382ff05de 0xf8c22483971999 0x12c3bc8c0d0132)) (q (w 0x26460645bd8b4e 0x1c41c345bf80b2 0x16fc1f1857f0722 0x303407f85bd062e) (w 0xe3c17f82ef1ad2 0xcec02585a70542 0x1643bc81591362 0xcee02c8cad07b2))) (q (q (w 0x2b944f384fd0799 0x16460683ff195a 0xe1c04c83e4870f 0xcee02c8c0d0676) (w 0xb6c19c890f01d5 0x3fc6bf85ed009e 0x3c2027c0790132 0xf6219cc4770a16)) (q (w 0xbbc19c838793f6 0x198c0ac82fd195a 0xa6407584090676 0x1d0419e879d01e6) (w 0x35a4606807901fe 0x3ac03883e700b2 0x13c3a0879d067a 0x303407f809900f2))))) (q (q (q (q (w 0x147c02c8ae51ad2 0x13ec3b4404f80b2 0x1d6a02cc32b0b1e 0xcac2c7805909f6) (w 0x2b941bc83850e82 0x20202cc04f181a 0x13e02c804f0706 0x276402cc18311d5)) (q (w 0x40c202808188e6 0x60e07f810915ca 0x2764177c61b0c2d 0x3fc239805915de) (w 0x164400a4339809e 0xcf63d785ae8677 0xde61278ba71069 0x35821c7c0350029))) (q (q (w 0x14242808015067a 0xce42c7804f0306 0xcf41688596867b 0x60c07f83391ad2) (w 0x37242c74339809e 0x161219ec339080a 0xcf401a805b03d6 0xffc16d801901fe)) (q (w 0x35a402781830812 0xaca02dc339080a 0xd40f8813d0276 0x114c00c842901de) (w 0x1d5404040ef85a2 0x3034080858301de 0x13c07f818300b6 0x2064e7870280b7)))) (q (q (q (w 0x1e620c1c9eb1255 0xace02d81f18b06 0xacc65685070b1d 0x1c4645405b80b6) (w 0x1e423e83e305b6 0x120c51842b38132 0x17b405c83b104e2 0x1e423e8c5507c6)) (q (w 0x2b94205857f0132 0x16c2c08c0d1ad2 0x13746b0405b81fe 0x88c0a3819f0a06) (w 0x2e4004807101d2 0x26407f8d7f07c6 0x149a138ccad00f2 0x16140f583e90fea))) (q (q (w 0x1c2418b85a70a8a 0x32b406c82710816 0x6419f83330a36 0x13c0ac89d905b6) (w 0x17b206cc05b08fa 0xe1c65641598812 0x54418834884e3 0x1de465682710a16)) (q (w 0x30403786a10532 0xacc07580f3080a 0x56416d80d90032 0x16c23e809901fe) (w 0x101413740d980f2 0x26407f80d915ca 0x11cc0828aee81b3 0x185c2028a4d01b6)))))) (q (q (q (q (q (w 0x13c07f80d91ad2 0xbbc57740d980b6 0x3fc2398a4d152a 0x5202dc05b009e) (w 0x13f400d40f383d6 0x3bc137ca6d02b3 0x42402d87550b06 0x13c06c8c0d0202)) (q (w 0xabc074404f81fe 0xb9416d405b8106 0x5c15887ee81b3 0x35a4606804f01fe) (w 0x5cc4f440ef95ca 0x3ac0a3800919ae 0x33c04c807900b6 0x35a4606804f01fe))) (q (q (w 0x1f202dc0ef15ca 0x2416d8147040a 0x33c04c80790bda 0x16c00c87411556) (w 0x30346b48ae501de 0x2762004c04f01fe 0x11cc05b807b0016 0x216c038807300ce)) (q (w 0x3fc04c847d07c6 0x16e0048405009e 0x101402d82d90205 0x11ca02dc00901fe) (w 0xec41d2885b1722 0x6f401e407b87c6 0x164182886b0512 0xa5c23989d901ce)))) (q (q (q (w 0xa6403d806d07be 0x13c067899b0526 0x160404082bd0992 0x404084800901fe) (w 0xe0c137405980b6 0x16c084858300b2 0x42c5ad40598012 0x2b3c03380610b06)) (q (w 0x13c06780590eaa 0x4240048101057a 0x258401e407b80b6 0x1ec12186fb131e) (w 0x18429f8545095a 0x2b3c007806700ca 0x1d542368c930032 0x6c02c83e90802))) (q (q (w 0x20426480cf09ca 0x42415e85810b06 0x13c07f805b0202 0x43c2f540098012) (w 0x210c1f3400f8d76 0x117c6b0401987ca 0x16660983da809f 0xefc1ea82f708cd)) (q (w 0x1fb202dc443042e 0x10d43cb40618a8a 0x24aa03dc4450ca6 0x27343a1407d924e) (w 0x20632586f30ea6 0x5205bc1e50029 0x2c6400a40ef830e 0x6f66248014830f))))) (q (q (q (q (w 0x1bd2137c7070029 0x204c3a942719c4e 0xace409867a8513 0x89623f822504b9) (w 0x5212ecdeb0029 0xac410342bd8a8e 0x37ac33041a38346 0x3d607a80fa85b3)) (q (w 0x1b62177c4510029 0x1a1443142f794ae 0x31f407d4333802a 0x2194397433984ae) (w 0xcfe12b8812867b 0x521a4c2a11b31 0x1ecc3a143879666 0xaee15d86ca8723))) (q (q (w 0x17ea1d2c01f09d5 0x1b521dfc6b90856 0x3d604a86d701ea 0x20121a5c34b0915) (w 0x1b5c17b43d98b6e 0x34a41f7862685ef 0x10061358b9887bf 0xb0a214c6030ea5)) (q (w 0x10ec150842b866e 0x294a229c6cf08a3 0x37bc6ee446d8fce 0x1b5c6ab44778d72) (w 0x145433a44ad8db2 0x1dfa264c6630bd6 0x1404363451f8bce 0x7960f288188a8f)))) (q (q (q (w 0x1b1c37e87e90dc5 0x1f9c37545918e96 0x18fa2cbc7530d9e 0xa844f688850022) (w 0xb6630182d88b5f 0x2ada206c40d0ca9 0x12b436d45b78b2a 0x1e3c27c87888b7b)) (q (w 0x172e27c87588b7f 0x4ac44c45d98eb6 0x47c10788308bc7 0xefe41983be823f) (w 0x1abc35386031a4d 0xa8463445e79ade 0x34452045e98cc6 0x17b61d9820f012e))) (q (q (w 0x88604a82210d71 0x52003c5a5000d 0x7f42db41c5838a 0x1ac41c45a582ae) (w 0x261c176847f0892 0x11fc0ab8c2b1bae 0xa844eb8c2a8b6f 0x1e522fcc7530db2)) (q (w 0x186e38186cd0be6 0x169231ec0871aed 0x2cac4cd46538072 0x1514615824f09ea) (w 0x1b6c37484ad0dd6 0x34dc69f44ad82ae 0x2362339c0870cab 0x195233bc75f134e))))))) (q (q (q (q (q (q (w 0x1e9c25646558136 0x1692342c50b002a 0x33434280871532 0x12b62858015095a) (w 0x1a166b98ca511b1 0xaa415583f704f1 0x151421d857b0aca 0x1b4437489890dd6)) (q (w 0x143c24a86db0cfe 0x23140b0800684f3 0x221414e829b058a 0x1dd436781fb04b2) (w 0x142c46c843b0d22 0x17cc35f4007819a 0x1e06680070ec2 0x1c1434ec43b11b1))) (q (q (w 0x33433b80070dea 0x1e24a84ad04f2 0x5fc6158995056d 0xd3c07e427982ae) (w 0x9e40258095084a 0x30343bc839b019a 0x1c004812f08d2 0x1e2858015068e)) (q (w 0xa8415bc63d0f4d 0x1096066861a869f 0x1cba003c583000d 0x3c42db8d27069e) (w 0x3d409744ad802a 0x26422440f58db6 0xc30f80f50c37 0x2624375843b020e)))) (q (q (q (w 0x19fc37486e30d66 0x12b428186db0dba 0x18f61a3850b000e 0x19de35f869d0d9d) (w 0x4ba34ec9c90c71 0x1ade04380950892 0x1b9e06686cb81ee 0x1b9c28183470d09)) (q (w 0x12b431e80cd0cee 0x160c1a3850b000e 0x70c2db811e895b 0x47e0f581571856) (w 0x9dc0a3806d0179 0x208c25b800b0e7e 0x2f623f8b4305a6 0xb8420b806d0171))) (q (q (w 0x12e40a380450106 0x11fc5a180bd10a2 0x2407f8c0d1ac2 0x12b423485830342) (w 0x542818347000e 0x24fc31440078a16 0x2b6456940bd8ea2 0x99440942e182ae)) (q (w 0x1bc43a982e10c52 0xb863a886d902ae 0x1b6417084290d79 0x160c4d842e18ea2) (w 0xa8443686bc882f 0x35c420b82e08853 0x142c00a80070de6 0xb241954007868e))))) (q (q (q (q (w 0x16b409742c98702 0x1ae4301872c85c3 0xe0637786d50e56 0x12b63958655197d) (w 0x5122d6cb450b49 0x32d20a2c01f0f7a 0x2c744b3463d87de 0x1b4c35f87fb003e)) (q (w 0x19561cd80cd0c7a 0xa841a788850d71 0x1b54601872d0666 0xfa470843338dde) (w 0x25ea33bc32b0592 0x1a162c186db0dae 0x2afc2de46778cee 0x1b8c52881570b06))) (q (q (w 0xccc3758677090a 0xd3c00a45bd800e 0x1c0c3ca8677836a 0xe1457980f88e0f) (w 0x2740fe85b48e27 0x55c426834f0de2 0x1c4c29d45b585d6 0x3342da8015036a)) (q (w 0xe5c4ea45b585d6 0x3342da8705096a 0x1c4c00a42c98592 0x7c04389670b4a) (w 0xfbc3fd8c8314ae 0x1d8225ac39b019a 0x2c1433b85b58b06 0xb26164812f096a)))) (q (q (q (w 0x12d637e86770f11 0x55c40d85210d59 0xb2424284b514a2 0x1c19985bd0e0e) (w 0x1ba4595832a8593 0x2542c182f68b7b 0x1bac2a285bd025e 0xccc37486b31312)) (q (w 0x21d217bc2c9000e 0x16f61ff87411156 0x16f431046ad8c72 0x5a410e86ad0be6) (w 0x30e22dec32b05d6 0x376c06686550b5e 0x29dc38245af825e 0x29e40a484ab0f8e))) (q (q (w 0x5a424281fb157e 0x16bc19585bd07d2 0xb2417b80cd084a 0x4ba164c0070666) (w 0x160c38e42f78fce 0x16be33b872c8667 0x1c36a83810dde 0xb9c25b875c8b7b)) (q (w 0x1a8c107877d05b6 0x160c36d465588fe 0x1c1e1f4897b0de3 0x1c4e2de86eb0656) (w 0x1c4c342c6850dd5 0x14ee175853a8e27 0x1c5616489cb0b79 0x153c11d81370bbd)))))) (q (q (q (q (q (w 0x122c21b843906de 0x1d842b2856708c6 0x4de3ba8795091a 0x4da0fec08703f9) (w 0x93c1a786150b06 0x6cc0c88c2b01e2 0x4de097850f092a 0x1c5409b8a510969)) (q (w 0xb242de86550e26 0x8ee38386ea826f 0x22ac1d18d8112c1 0xcac11d80cd0a76) (w 0x1b3a11dc5bd0592 0x146437c436f8dce 0xfcc3ae835d0382 0x11412f81468747))) (q (q (w 0xb9c16d80458756 0x11fc3518b430746 0xe8c02288aa8747 0x1b32022c47f1686) (w 0x20cc30843a38fce 0x30e41d1860307e7 0x15f21d1cddb019a 0x18fc21f80c70996)) (q (w 0x1f9c15086c70022 0xe8c6ed80c78b2e 0x1143428137025e 0x10fe16485bd0476) (w 0xdbe6ed81b506dd 0xe8c0638a510df9 0x8ec097868506de 0x4dc164843f002a)))) (q (q (q (w 0xffc01d8874818f 0xbac05e83db0e82 0x1045b0403b8656 0x25c69e8123048e) (w 0xb04127835d109e 0x259466041378542 0x2b4c55284871292 0x192c05e813718ea)) (q (w 0x1d0c44f84351212 0xa843a882c1049e 0x1d443a18b1d0db2 0x1b64150803b025e) (w 0x14143a5403b8b06 0x1d4c2fc80150076 0x1d2c2fc8a508077 0x1c38d803b0caa))) (q (q (w 0x29e201dc0c70de6 0x1b6209bc32b11ba 0xec35e82590512 0xee06386f30ea2) (w 0x1de2063c5831959 0x12ac36f423b8b06 0x13b40f68bfd0513 0x2e41278267028e)) (q (w 0x3aa0f6c09707d2 0x104519830f148a 0x1e404b80b50172 0x1e40f689670fe6) (w 0x4bc1cd838501fe 0x1514606817f0012 0x64443c83170b4e 0x44c11d80cd0b06))))) (q (q (q (q (w 0x31c06b8469082e 0x1bd2020c03b000e 0x160c004812f1386 0x105c02082fd0e0a) (w 0x160c43c40418076 0x11a40c881130caa 0x1c01d80c70082 0x7b628286fc81d7)) (q (w 0x5402080eb0caa 0xec06384690322 0x17d42d34041800e 0x240978779062e) (w 0x10402584170b06 0x8245fd40eb8076 0x1e4166876f0efa 0x11455d8a8513f6))) (q (q (w 0x15dc23c404588fe 0x21e40c8c03503d6 0xe1407f8c0d008a 0x160c02081130342) (w 0x11a400380c701d6 0xe140c840458076 0x199452480fc81d7 0x33402286f507de)) (q (w 0x2542c18779062e 0x31c1c280410096 0x240978469082e 0x1692003c0070076) (w 0xd3c2ce403b813a 0x1cb2020cc15002a 0x1732022c6b90be6 0x1042d74191800e)))) (q (q (q (w 0x1e3a020c0070322 0x173406686c90be6 0x11427e80070082 0x1c02085cd019a) (w 0x1b5a020c0071afa 0x30aa022c3e90656 0x11428a8191849e 0x1b9436d84ff002a)) (q (w 0x121426a88548593 0xb3625d82a3006a 0xc3e0ef81910589 0x13fc00a82cd0bfa) (w 0x10400386e50592 0xee01a803a8593 0x184a1a7c09d0f99 0xb140ef8b6d006a))) (q (q (w 0x540ab8ad3049e 0xada1b7c78d09fe 0x75c0ed859b0536 0x1684569824f058a) (w 0x55c1518485098e 0x1a341a384950366 0x33430783c50ed6 0xe8e01a85ac856f)) (q (w 0xbc21c84711729 0x34a43fd84630056 0x2944609834f025e 0x1a3415b83a3002a) (w 0xade06683470eb6 0xfa41f7832b025d 0x181c1e2c5150747 0x6460c882c503be)))))))) (q (q (q (q (q (q (w 0x21c52b80970a6d 0xd401d85a5025e 0xadc27f80150322 0xb24020800706de) (w 0x3ec33985148077 0x64600f8ad3049e 0x21540e3818908dd 0x6460ab874d0322)) (q (w 0x2e6c03f80c100a1 0x330407b8cef06b6 0x71c625808709aa 0xd42d2885518a6) (w 0x540ab82a30322 0x1d343a184ff14a6 0x104003803b0ea2 0xc3c30a403b8592))) (q (q (w 0x19dc27f8015059a 0x10401d82c90036 0x2ad43a94051800e 0x13fc00a82cd0c0a) (w 0xb2401d80510e9a 0x49201dc041000e 0x1b243728c071826 0x14601d8041000e)) (q (w 0x1144c485150db5 0xec028842500ff 0xcac2af41258082 0x20d435d816906e2) (w 0xb8428a419184b2 0x17ec30382d5038f 0x77e0ef82c4856f 0x33120c8c191056e)))) (q (q (q (w 0x21c3eb863f010a 0xe6c52b8967087a 0x5a41ed812f1066 0x93c12c885d106a) (w 0x333c0b44085819a 0x1afa15bc32b0f9a 0x4bc31e86d30a2a 0x64401a8085056e)) (q (w 0x5403f80cd024a 0xec020805109fe 0xb5412c81c6810b 0x1d443a687430d7a) (w 0xec0208007010a 0x4962668236810b 0x2a20c8c4250dd1 0x1792054c32b05d6))) (q (q (w 0xb1c16e812f0736 0x17f41c1803506ba 0x262462b801503be 0x21402881910d66) (w 0x12028c0410076 0x4920c8c19104b2 0xcac0b4840503f6 0x4bc4bb8004824b)) (q (w 0x1440668191024a 0x146042803b0082 0x2faa092c1df0e99 0x181401a82c718f6) (w 0x96462b8015024a 0x1b643a8874d0d7a 0x10401d808500a2 0x564393403b800e))))) (q (q (q (q (w 0xec08980070eb6 0x14627e86d48083 0xa8c23a84570a59 0xe6c27f84fd002a) (w 0xec004812f000e 0x2160038d7d0082 0x14427e8457123d 0x12c6be8009025e)) (q (w 0xec0038041010a 0x30ac13385948083 0x13fc00a8157006a 0x44c3ad8ae5181a) (w 0x12c41a8ddc80a3 0x1c3bc8051010b 0xec0048113025e 0x25c41840518082))) (q (q (w 0x42429981f5024b 0x5415182cd08ea 0x104003801b09fe 0x24097839b00a2) (w 0xd42e441918076 0x17f430f81c7815e 0x12c0078bea83bf 0xe0c01a8966801f)) (q (w 0x33427f8015001e 0x254029801d03be 0x1c1cd81910096 0x414087812f01fe) (w 0xd1c01d80090216 0x18a2007c0510082 0x1d3415a888d038e 0x42c0208051001e)))) (q (q (q (w 0x3e003803b01fe 0x4bc01dca9907b5 0x1ad410e86210146 0xbf437986f50326) (w 0xbda020c83b0da2 0x1ad427c86fd0152 0x1bcc41d80410326 0x64c37f40418da2)) (q (w 0x28e007800700a3 0x28c02585f50e09 0x1bfc0208009025e 0x3c37986d10e06) (w 0x37c016400f800e 0x28e00780070083 0xa8a0c8c5a50029 0x71e00a819388fe))) (q (q (w 0x28a0efc4ff0e4a 0x1b2c392421d89fa 0x77c10e8c030d72 0x28e003800f0146) (w 0x17220efcc13058d 0x360455b421d8326 0x1d641ef8515049e 0x17244e584f9025e)) (q (w 0x10410e8af5019a 0x106051800f000e 0x3c020812115e9 0x19dc2df42b7800e) (w 0x1c0208121056e 0x8743a64041801e 0x1c020800f14a6 0x1c03f86e48083)))))) (q (q (q (q (q (w 0x3c09080410146 0x1c37386c880ff 0x87603f800f0082 0x3c02086e70d99) (w 0x2af431f42b780fe 0x1e9c04384591516 0x20d430d883302d2 0x484127825910ba)) (q (w 0xadc10e807f0082 0x20cc28a42b7801e 0x33436582c78d7e 0x1fc10e8233056e) (w 0x3c003812108fe 0x2bd203fc0410146 0x101a10ec07f000e 0x1d6c05987a7010e))) (q (q (w 0x104051800f000e 0x2172059c21d019a 0x14542e5405980b2 0x16619583e900b2) (w 0x172a15bc25914b5 0xadc16382c985aa 0x2cc3138059025e 0x1fc02080a3000e)) (q (w 0x1f9c52d4059843a 0x87402c81df025e 0x104051800700fe 0x8cc16a812e80b3) (w 0x1d34090847f0e86 0x16435e8a530ea2 0x3c00380a30082 0x14600380510083)))) (q (q (q (w 0x1b44379800f0dcd 0x14602080510d6a 0x14402cc4f90df9 0x10600380410dfe) (w 0x44c09088f71959 0x10400780070e4a 0x261c191817a80a3 0x1fe509847f137a)) (q (w 0x4840c985c90eb5 0x104089800f000e 0x2ce27c8d608147 0x44c003817b8eb6) (w 0x18320efc0a30082 0x23a10ec10f09f2 0x77c00d821d1642 0x10400780070146))) (q (q (w 0x5245fc40a380a2 0x13fc00a87af00fe 0x3034572875b106a 0x68407f80070242) (w 0x12c0288113001e 0x104004812f0146 0x28e089817a80ff 0x18cc0578035011d)) (q (w 0x42c0d080ff129e 0x18c401a80ae8293 0x52427c808f02f2 0x42c028807f0146) (w 0x1040d080ff000e 0x1c41e4051801e 0x1e41f0407f80a2 0x15450988c9012e))))) (q (q (q (q (w 0x303423f81a10326 0x1d92051c12115ca 0x3f4332801f0fe2 0xfbc051804b012a) (w 0x48423f8ae50dea 0x1c0c00382fd001e 0x104004812f00a2 0x14437f805900fe)) (q (w 0x223c3ca4007800e 0x110c232400f9856 0x32344f3404186c6 0x14609180170aee) (w 0x2e42d5831f0e81 0x1b5a02cc0830016 0x93c2b283e91a5e 0x5437585451856))) (q (q (w 0x1c36a86e90a16 0x1a403681f880ff 0x3ec40d801f10aa 0x194c0438b9d0a42) (w 0x2a74396408382ae 0x54051c50b0c02 0x20e03f80070106 0x34ba007c00f0ebd)) (q (w 0x12241e886df07d2 0xd94162829d0536 0xa8439687610d22 0x30ac127800f0582) (w 0x1fc2878007092a 0x2f8c02c8b2c801f 0x24c01e812f00a2 0x1894093817f0246)))) (q (w 0x204c5b981cd049e 0x1a0c38f801514fe 0x32457380870542 0x6e407c80fb0182) (w 0x1cac38e872d100a 0x20c00780150a16 0x7c00700fe 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,216056316641286),(1,164713282907300581937537245383196120678425),(2,123707272880182),(3,1117019715812147231),(4,1761313),(7,2765620475870267221688959203920759197427564575),(8,123707273224246),(9,16107921520),(10,1425454),(12,968387732626915470),(13,16107970672),(14,47152276320987249069269020),(19,355801964828868625),(20,1085491219280551951),(22,131949046661146),(27,8670956116773015077008),(29,69823399115025767599431706),(32,563003285037490208),(33,1058472918306521134),(34,74961924220789191112073274),(35,65288783350142316842197135),(36,1013423727491358865),(37,12214255649),(38,1040432126954569774),(39,128649974784033),(41,131956495769712),(42,8670987641972487307438),(43,842269347316768798),(45,1010196854678518976518289621014),(48,4612231017210728603704),(58,131956093870192),(59,71032915320488666857955383),(61,70730240684372724202348637),(62,680110071837556792),(64,1008926173768138840),(66,5030592233853582091498050715656223),(71,1080987620258201714),(79,1080964523534188570),(80,8892389085659045568545),(81,7600707112452764327968),(82,1080982120619196528),(83,69823841746828046554751146),(84,1058472921126330575),(85,1116995523670302840),(86,1085494517682487497),(87,68009715026031669142495374),(88,126456119107681),(89,128657893761057),(91,132503030833198),(94,74961444281119771942420512),(99,132504976212001),(107,932345738648887327),(108,968390482010407111),(109,1277980),(110,123709756252274),(111,8855419042361449373723),(112,6899870499268431454238),(114,8523368653384993406999),(117,596757828733772546174040121489),(119,102815948431406),(120,127005874454574),(121,132503030603822),(122,5030592243528346361144522527997983),(128,10470228001),(129,10470162465),(131,3579082731498452017181),(132,10201727009),(134,14698111004),(136,436892596644790289),(138,927827290380312637),(139,72543149586752627638919200),(140,614089292400855664595276783768),(141,67707889381459041935024160),(142,123155504037921),(143,5030634338627616797504770621448306),(144,1058472921126355058),(146,1040432131183337625),(147,222653386407942),(150,2535548817784198423395765091368994),(151,1753174),(152,1116976274834137118),(153,4206118886174890213382),(154,74962256293718159898493070),(155,8523413693780991090744),(156,14905419600110310195234),(159,128658297323616),(161,131953878057007),(162,72846414640361890040242191),(163,12081004712),(166,3800421123141765816351),(167,12027736546106405347334),(172,16107970639),(173,136903627563122),(177,1058466322378367130),(180,14564114486),(181,7748465774756885626994),(182,102816619135090),(184,1085494515534733454),(187,1040455770481967273),(188,70730683491798886151364641),(190,136355549880457),(191,8892371075658583056529),(193,1117009268505239666),(194,1121524415823536303),(195,842268248410013742),(200,1040432129304018990),(203,1058466321506164911),(205,517964540790104138),(206,131951596527640),(208,10469916705),(209,68613440133636077340803186),(211,102816619053134),(212,8670960626971792859293),(213,4178485892681911188827283745144863),(214,9150643509288452178040),(215,103366643785774),(216,8892389092256384262289),(218,37782289463144991374442527),(222,1121523314097201198),(223,131955221004312),(226,96768432914478),(227,74962256311735307723489326),(230,122105197422654854925770786),(233,1080993118353334442),(234,33853944816845430664527916),(236,842273745968218226),(238,12282282041),(240,2271877479334687806636249575604240),(242,8892366574258851537069),(244,1080983771161567325),(246,15703998511),(248,15436882126),(254,1040432131384664087),(257,100617462112370),(259,6936818041063652671602),(260,12148170866),(262,97311141593120),(263,12282388594),(264,12550824050),(265,1824012830304206920),(267,15053106169082507141192),(268,282280554353321082217820389410),(269,9150512902143968935968),(271,954876934013198478),(272,581898014753630906328421752855),(274,4766938221730504733202942062174230),(275,1747451636638908488),(278,13825359902),(279,75264635128894884081279129),(281,9150666051479267893455),(285,132503633870881),(286,1080966727120863286),(287,1080966727188471920),(288,8634112118189757825074),(289,16108044352),(302,8670811923511693918240),(303,1085494518957334697),(304,37783138157505163148353567),(311,71031291376486438624559135),(312,9150593966942228209728),(313,65892213098147068259000352),(314,1116996623853338792),(315,1044962122311000233),(316,4888632707463334650054269482442867),(322,14942272545964605792262),(324,74961998007769329879113784),(327,9150517408498885935224),(335,4243043903368260198426),(337,9150666051479267631279),(339,986406528108871734),(345,292766415130460190),(346,119857237147681),(349,2332739577933814432211241909231662),(350,1058448727105191982),(351,131956831862838),(356,579423642696077408315296374816),(357,1058462474557808840),(359,15089702383366206349318),(364,4766799573655288700511583962660894),(365,14228750536),(367,436896997912944662),(369,14351832620417824284678),(372,1040449725651321031),(375,8855495628299160141870),(376,131953543487632),(377,927784407950295072),(378,1053962173465280654),(379,7895616323553063075871),(382,981886977643372571),(384,995414828620832910),(385,1058466322915647630),(387,1058466323519627465),(389,65289705903524282327285908),(390,1040455773166624969),(392,1035919732711039073),(393,1008903635055517729),(395,136354475212833),(396,1103511116020621519),(402,1053962723422486682),(403,4612208494812061982770),(404,299613227610234533879222730786),(405,127008090284239),(406,594267438519785069531676008473),(408,113813212414094),(409,132504976359502),(410,15906595021),(411,563012082002788401),(412,19647073922272608892690454),(413,1085481321059459118),(414,8634004069728496607264),(415,4611978784842451255321),(416,765697708895248445),(417,119861063303371),(418,1085494515534741673),(420,69822218154087892726013984),(421,36573585108057433454149654),(423,1040449725315604622),(424,3247018813573319352342),(438,1080993118353580239),(441,14942425704640249831496),(442,121510330515570),(444,74961665925823817398878265),(445,123709286916303),(448,9150512904349971759136),(451,1058470170803527726),(452,1058466323385409693),(455,113809185431598),(456,8265123232001669980187),(457,14351814606019314769930),(458,72543814313632103021019278),(462,1121523315976298665),(463,131953609793590),(465,1040445321497026649),(466,85221747982367),(467,120410819158130),(469,14295916658),(470,120410953375858),(472,14430134386),(473,14698569842),(474,1085494518957351078),(475,136903292002418),(476,8892389116448727556303),(477,2535588436399407120580972234022984),(478,1040455772025569327),(479,5030592243528346343177405837262880),(482,571990864525631769989467275296),(484,117570212826463366564462609),(485,842273747042017394),(486,131956428636193),(487,37783396492986988374745143),(492,8295815047059198594157581514850336),(493,1040449725315358862),(494,14161600663),(504,8302021240248908120221),(505,614085967227473222989202767904),(508,1058459723496562734),(512,74960226935671980765159544),(513,1121523315909517519),(518,131957100085276),(521,1117021915708088434),(522,16108011550),(523,132505781616673),(525,74961665939350005014446112),(526,1080977172817371250),(529,8670811983992618975386),(532,539796867865449268948152836128),(533,4612194975767178215456),(536,8486488680432690905202),(548,1058472920454709362),(552,37783101264017016064794656),(553,450644330033360746941298163744),(554,134152365236338),(555,1117005965138223182),(557,544988887400505376),(560,8892389116448727556210),(564,16174415905),(565,72846451569883784362279086),(566,594281949060602249502529945631),(571,614080525880391574373878161439),(572,596757828733772546724802691217),(573,1621353595046060072),(574,14430150809),(575,129208120270962),(576,15705358563),(577,15436898419),(578,15705333875),(581,544988887064903712),(582,1117015867252506713),(583,12483526717),(584,131956832157786),(585,74961887327307085369761824),(587,842266593169178656),(594,72544183072807209637503002),(595,1053921485226065969),(598,614083246849235711034225533006),(599,8486466153638326837385),(600,123617277192009961460531234),(601,13282160193960348811304),(607,134154848264306),(608,9150666051479267647654),(609,7896026202244900970522),(610,8302025743848803926161),(612,74962256072970853817778206),(614,1013393482733314071),(617,8154447287109207810198),(621,8670987641972487217325),(623,69521130730622216419066004),(626,12550840477),(628,1085494518957662409),(629,85214298890254),(631,1058458625931321514),(632,8855491115353347719194),(633,9187464955233519714418),(634,118209782366374),(635,131957301805228),(646,9187537021625127215218),(649,121504424427580),(651,8670956117324985655441),(653,1040453024387555530),(654,15705358542),(655,136355147202680),(657,69823399137573463825432678),(658,4243161012353009934367),(660,136354609979506),(661,1053944578527313966),(663,67128468243458542767206983551720685602),(664,124258908258418),(666,8265123208910852063248),(668,1080992565643894807),(670,134155586650226),(671,134154512908402),(672,117651435413527),(675,128655075106870),(676,131956093108336),(678,8855419042363597340737),(680,136905641074802),(681,136905640812658),(682,123159127613473),(683,72543814137957075554582560),(684,15703859230),(685,8670956121173276180594),(686,594273485251811979174529466399),(687,963836847220981792),(693,963800558974787610),(694,1117015867252736089),(696,72543149739887109530312736),(707,990912328974418034),(708,1035945575932575886),(709,14315123789751604543522),(710,8043600134497370824774),(711,126458870415393),(712,579421831705735474775572799519),(713,4612194960922563051549),(714,833264898855452814),(716,262473514573395310948597170186),(719,8670987621623938113618),(721,12617998506),(723,15033401377),(724,136355885293757),(725,986399382491603098),(728,16107061278),(729,39881261899389527615105452986928988191),(730,16174252128),(731,74962071826266428223643762),(732,594277112176858300195380060191),(733,14905473672996545216558),(735,16108044412),(737,62871780089971773629202519),(738,15705358400),(739,120410617782423),(740,1425521),(742,131955221282874),(743,436892596644823057),(744,136355549659256),(745,1040445877025063113),(746,74961665795221624745287738),(748,131957100642400),(750,37783396492999086157029405),(752,129207382008015),(753,554652754386361290527830343824),(755,74962034820177294936481824),(756,9150404784415555452958),(757,136351656124446),(758,986388934245425266),(759,1053945129088696474),(760,292759816382890001),(761,4612203968122623287322),(769,4612230989720387510304),(772,16106512414),(779,10469507105),(782,1085497268139065425),(785,136355549888632),(787,136355146301553),(790,16711385121),(794,102815746965618),(802,1085496716369977517),(803,4243043903368260214809),(804,1053962723153830042),(807,72846451511323793389117610),(811,1058448728715903022),(814,16174022686),(823,1116992767172804638),(827,571983611118188938019704406047),(841,698121168188039223),(842,563013731203121181),(843,1035907085977788447),(844,1040451924875927735),(845,1040449725315268631),(846,5608368675000215134234),(847,15167873138),(848,127008023109787),(849,1085496717980852429),(850,8080583716078418067488),(851,128656686366774),(852,963800558974787598),(853,8670987648019868508330),(854,596758131334310967687963967512),(855,136355147006072),(856,5030631855493097532009655514169375),(859,8671010108833265868823),(865,9150539939142346096754),(875,9150593984536695742522),(886,136901480013993),(888,132503634182202),(896,72846414752957380297089193),(900,1425487),(901,8855477611153751400601),(902,129205167038621),(903,71032435610619940699447411),(904,1040432131183132718),(912,8265123229802110042144),(914,16108044494),(916,1017933926604423282),(919,15705161852),(921,8634058069495463477280),(922,128658297241686),(923,120410819068061),(926,842273746773524594),(927,9150643533480191475826),(928,119311441690777),(938,123709622509772),(942,1058473471284658290),(948,131948912320545),(950,123709622419609),(953,136903762043084),(955,563013731605815325),(956,123157785034785),(958,124259109585010),(961,581898014790398278840720031775),(962,9150639026031869763671),(968,120410080764018),(971,120960977182834),(972,16108011726),(973,126453434687504),(976,16108011694),(978,9150621011629736509529),(979,409860003831472150),(981,12617998487),(982,1058459725644046478),(983,1058459725644292241),(984,544999333566095415),(987,121510733349021),(989,544999332492353591),(991,8486484160886587252763),(992,1080943081916342302),(994,1058448728514576498),(995,544971292731129894),(996,995362044612632608),(997,113259361976353),(999,990912328974811250),(1000,986402131404865678),(1001,986407629500252314),(1002,8670987648019868377263),(1003,116562259992721),(1004,101167351930994),(1005,1121520564580032626),(1006,134704403030131),(1008,1058448728514674830),(1009,124257364795506),(1010,508942495779250208),(1011,3357699267022003896351),(1014,544999333096513592),(1020,16108044518),(1021,409860003831472142),(1022,124259512311922),(1023,1040440377856114857),(1024,8264983614363827183646),(1025,1013423728900579470),(1026,562985691509030944),(1027,100063678767134),(1028,136355885252793),(1029,8523382168583801094294),(1030,1085468127255675049),(1031,247715573772001294),(1032,134705007009907),(1033,562985691509096480),(1034,4612122903329330626591),(1035,725165861937872960),(1037,1044962122311065775),(1038,103366643630194),(1039,134153036587122),(1040,66196141946244982651985978),(1042,1013431426891784399),(1043,1040449725382910154),(1045,1013426478417297472),(1046,579425762190501391540126408879),(1047,4612194960923368480800),(1048,1040432131183337622),(1050,1117015865104793657),(1051,16107814942),(1054,16107814976),(1058,120411020517526),(1059,1062978718233223343),(1060,9150602976892477169778),(1064,71032952232058840738758770),(1065,16108044318),(1066,1040432130981970062),(1067,15436726302),(1068,15705161758),(1069,123709286916241),(1070,1116992773347090489),(1071,1053928081825734717),(1072,13824950319),(1073,13825851456),(1074,833234654902837280),(1075,4612231007314452684829),(1078,544971293066715168),(1080,102816686727321),(1081,16108044462),(1083,128657893621807),(1084,128657894260832),(1085,123159933321309),(1088,563016481593032760),(1090,517946946456313882),(1091,547234787217611054777789235344),(1096,113812741693455),(1098,102816753819802),(1099,136347294523422),(1100,55616786528941771532173456),(1101,1117021357562339383),(1102,1058466318552809536),(1103,563016481593065532),(1104,563016481592983602),(1105,4464575984431777832985),(1106,6494042121949904592922),(1107,1053944579131490446),(1108,1058466322848489614),(1109,132505379938511),(1110,121510599155912),(1113,1116976274834137143),(1114,8597218666330316988586),(1117,6899906535768945041562),(1119,544971292731113504),(1121,1058448728581857422),(1122,517946396499173414),(1123,66499000149073489048109087),(1125,120410953302203),(1128,120960977617083),(1129,103915594293390),(1130,96218677321870),(1131,8671005660764881961024),(1133,1058466323049865370),(1135,846779546565165170),(1136,539796867865449282692048142365),(1137,9150688559029158297750),(1138,14765744330),(1139,136351656902713),(1140,15637545097),(1142,118210788810902),(1143,842274297670320242),(1144,1098993770350174322),(1145,995413729243398294),(1146,1085463728604979342),(1147,131956428505167),(1148,15435563055),(1149,8523238036351483216022),(1151,1085485721589465289),(1152,124259243876466),(1154,118211594494102),(1156,4612231017210728374301),(1158,3357699264821437128733),(1162,120410617782426),(1163,130300517449820),(1165,123709890977992),(1166,563016481593163832),(1167,4280162589091381600311),(1169,8670956116774760267930),(1171,134698295296056),(1172,986407080079597682),(1173,16375799922),(1174,1058472919582457970),(1175,842273747041992818),(1177,563009333156601885),(1179,120960977428594),(1181,131956429406304),(1182,1058466322915647686),(1184,85214298890262),(1187,124259512279154),(1188,12282405017),(1189,4612095881731566354463),(1190,517964540790104090),(1191,131951059927073),(1193,118209849516146),(1194,414381198463688735),(1196,134702725243050),(1197,391843957598208031),(1200,1040449725517127830),(1201,563003285842771994),(1205,103366643654770),(1207,1058460275534569614),(1208,409845160357371926),(1211,391843406298734618),(1212,1085494518957400233),(1213,563003285842886688),(1214,121502545149984),(1216,563003285842837578),(1217,563013732344275035),(1218,1121511768352768114),(1220,1116994974383554617),(1221,265729972281516046),(1225,1121520563573293170),(1226,571992983282041853086264336499),(1227,120960977641626),(1228,8670983144970466771151),(1229,14497276083),(1230,16108011567),(1231,73752592536779443454320793),(1232,1058449279075868826),(1234,117659959230487),(1235,1117015867520909405),(1236,1080990919330308294),(1238,1121499123700424818),(1240,123159932780577),(1242,562985691509047338),(1243,1058472920723677298),(1245,1080943082922696719),(1247,111606604980306),(1248,846779546565034098),(1250,53801811172329814988398618),(1251,8597025012095827361942),(1254,563003285641371677),(1257,1121523315976560841),(1261,37783396492990288990052411),(1263,57128423418805974448898184),(1265,126456051654710),(1266,4169256924873861890073),(1267,132505379938449),(1271,1121520566325100658),(1272,8523287577596651708530),(1273,1040428282691272873),(1275,4243043903368260304922),(1276,391843406298734606),(1277,129208119681138),(1278,119303521927200),(1279,134705006485564),(1282,4243165518152532746269),(1284,563013731270271005),(1285,563013731203162141),(1286,4612231017210325770269),(1287,1022380894805778519),(1288,103916399558813),(1289,1058472920589369458),(1290,66499000698512643587309599),(1291,698105774689484831),(1292,562999986703556637),(1293,129207314800733),(1294,131957100052504),(1295,824254950284402785),(1297,124802355322930),(1298,968391028141899890),(1299,13060817284972170494002),(1300,1053904441386172465),(1301,1040432130981847154),(1303,1035907086716248113),(1306,824258249557745814),(1308,120960977658043),(1310,72846451587902581052252274),(1311,70730425570698803507068954),(1313,129207717552333),(1315,1121530463204606041),(1317,15100411934),(1319,9150593986729276547159),(1320,1425515),(1321,131957100593242),(1323,517963990832963606),(1324,72844680538322124993282214),(1325,131957100298294),(1326,292764215704543257),(1327,72544220164525770350887084),(1328,102816619479190),(1329,121510598287392),(1330,126457663111222),(1332,8523382166934332252302),(1334,113259898847265),(1335,8043483044207405826108),(1336,842274846687944858),(1337,129208119345182),(1339,563016481593163864),(1340,1044962122311327951),(1342,132503232192687),(1343,563016478237302816),(1344,120960977592525),(1345,4612231017210392879163),(1348,1058466322848104590),(1350,102816485294234),(1351,1062978719843835950),(1352,123707272855606),(1353,1058466323519627468),(1355,85766269542430),(1356,78617229123610),(1360,8671005645374336917646),(1361,1121523315238363340),(1362,124807925784691),(1363,103915862761628),(1366,11677876254),(1368,1058472920723415154),(1371,1040432681274695830),(1375,1040455773166624934),(1377,71032915266509249380204658),(1378,8523413693780991590574),(1380,8855495625550381531290),(1381,9150580471538992431218),(1382,128107668250740),(1384,581901641383259092447845163067),(1385,12349530278),(1387,644050484533125145),(1389,292764214429425678),(1391,355810211233259542),(1394,15033565217),(1398,113253993013263),(1402,131957100331066),(1407,4612231017210728382493),(1408,47152719195987748541956156),(1410,16174022720),(1417,102816753819818),(1418,101716571013289),(1422,941318849084186656),(1424,70730683775565250262589585),(1431,72543592795042589885022240),(1435,120410080772283),(1436,9150130059342674067486),(1438,16107815036),(1444,1053944579802652841),(1445,842273747780182166),(1446,1040432130980929551),(1447,120409074098346),(1448,436884901741330463),(1451,119853277749278),(1452,1085496716705767622),(1455,247715023881977881),(1457,1008921775722152029),(1458,109412682432649),(1459,1103511113872875695),(1461,562982392370028573),(1464,136903627759817),(1468,8670983144970063831185),(1480,995364245246730300),(1482,517963990765748250),(1483,1080993118353195178),(1485,103916131229862),(1496,124806650757288),(1500,9150404784419448447030),(1501,129205234262191),(1503,990912328102273181),(1508,4464630029828476837910),(1512,103366643867802),(1513,118209849516210),(1514,1040432681274720431),(1516,15435964446),(1517,127001244287006),(1518,8375664084311025746090),(1520,4612231017210392879133),(1521,927840490828922958),(1522,15705358383),(1523,55310754594347282367463447),(1525,517946396499173398),(1528,37783396411907901363773471),(1529,1008905284121591904),(1533,66497783078335928956305556),(1535,1080966174814240798),(1539,1117024661197946937),(1540,15705161775),(1542,15033630753),(1543,1035911484024561697),(1551,1080993118353318063),(1555,819723307741085710),(1557,127005942538415),(1562,563013731606028348),(1563,8043744299717789376590),(1564,6715173337014974275610),(1565,927837185045168150),(1567,644062579161038879),(1569,129207314800791),(1570,15436726319),(1573,1058442131310518414),(1574,842269349196734606),(1576,65892065542198983366279192),(1577,824254950418817166),(1579,4464621008333423632416),(1582,16107814959),(1584,72542264296171569928200218),(1587,8855419025868774957083),(1589,8006706630953030377486),(1590,554663027599186068203928551455),(1591,8043172264493277700128),(1592,3209999211442194341917),(1594,127005942538409),(1597,8043744286519219970071),(1599,3578961115064912044047),(1600,614065412020142039976609316895),(1601,4612231007314721300512),(1608,4464548950739385712671),(1609,136355885293748),(1613,9150512902143969075257),(1615,75263491412736369298186390),(1616,517967839324987442),(1620,3579078225698190778397),(1622,123159127375905),(1624,981886981669912590),(1625,436881601528569878),(1628,131951059410974),(1630,3579060206901097914393),(1633,126457663143994),(1635,1116978477548707933),(1636,927827291655610446),(1637,8670987648569691291822),(1641,981886981669904411),(1645,9150422828507389165599),(1648,1035946124346056878),(1649,118210050850999),(1652,806213056735731741),(1659,436899193714614294),(1660,819738699360370702),(1666,1080993118622073051),(1668,15705358460),(1670,126458871267424),(1671,15436726396),(1673,986399377458036796),(1674,128658297012282),(1675,128658296766492),(1676,128658297274458),(1680,131956831895610),(1681,131956832206944),(1683,128656686399546),(1684,9150666047630171045977),(1685,119857236893723),(1686,136355549855864),(1690,123159932805150),(1691,116010759012502),(1695,945838393240854617),(1700,1058448729051619482),(1701,126450683093025),(1702,981897974974750798),(1709,74960263297668294092652576),(1710,96768164479022),(1712,128657893703713),(1714,9150404751430206750752),(1716,15033663521),(1718,83015275634702),(1719,15705161792),(1721,128657894522976),(1722,15436726336),(1723,69822218379288215059660832),(1724,8486322025807343845518),(1725,544992183451983894),(1726,131956026753114),(1729,7896134305131719491634),(1737,127005942538286),(1738,127005874397230),(1739,78617229123606),(1740,8523219982912391184416),(1744,1040434330542137494),(1745,118209849516213),(1746,100617193644201),(1747,114905475383328),(1748,1040451924875927702),(1751,136354878570616),(1753,8744765601171123798112),(1765,1117019163706794048),(1766,66528306159680),(1767,109407246106646),(1770,1121496924475957398),(1771,1040455772025577647),(1774,4243142982560129671199),(1776,517946396431958042),(1777,74960116115560208347357206),(1778,211686776753045521),(1783,1117005969499996217),(1792,563009333223759931),(1793,1080925485367771150),(1796,16107003968),(1797,16108011584),(1798,132503365943350),(1802,680075981473701917),(1803,936862535235526801),(1804,15436054641),(1805,16108011644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563521 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15941fb812d08c9 0x12cc1b985da807b 0x76c01e87b10af6 0x15142b283f7058a) (w 0x19fc36e84950dd6 0xda44c486b30dd2 0x143c2fe86db0daa 0x244093403d801e)) (q (w 0x1e5415d881480a3 0x173a02cc7710d9a 0x24429781270192 0x9640eb81db046e) (w 0x1a443ba861503f6 0xefa03fc4950d9e 0x17ec0138087108a 0x2fc4007800702d2))) (q (q (w 0xf46b2805900fe 0x142013c4c7001e 0x17cc5f585bb0192 0x1a0c35c8def0e5a) (w 0x143c2638495004e 0x1afa013c03d001e 0x1663b080518c06 0x28c013407f8ebe)) (q (w 0x9e007803d00fe 0x158a01ec21708c9 0xfc28781e102ce 0xaac154867f0dba) (w 0x356c160850b0dd6 0x1acc4c486eb0a8a 0x9c00786d50dd2 0x205426382ba8107)))) (q (q (q (w 0x1b343ca8771100a 0xf2051c72b0a16 0xc6018834d059e 0x5940f081990af1) (w 0x151453f88051026 0x1b0433e86cf0542 0x7840b088c4807b 0xfc287829d0536)) (q (w 0x21b43ba869104b2 0xf412c8815117e 0xfc04180a30a16 0xe04287800f004e) (w 0x3c041807f001e 0xfbc256812e801f 0x3c2c240278e56 0xf61518014801f))) (q (q (w 0x1aca01fc5b70e11 0x1c230803f01ea 0x1b5c233403f801e 0xfc3728367136e) (w 0xfe00780070db6 0x1fe171809301f5 0x20e0078ab1000d 0x1e5407d803112ed)) (q (w 0xb7c3b8868f0d9a 0xc41f783508063 0x118409780830442 0x161401f800f000e) (w 0x542db80508063 0xfc00787610a16 0x37ba018c0310ebe 0x1c39688131562))))) (q (q (q (q (w 0x3e00780310daa 0x310c3db8cdb0491 0xd642f082e7154a 0x30ac6658321070a) (w 0x379406080368063 0x30ac01880150c26 0x34dc03788da8063 0xc201bc1571062)) (q (w 0xc6374879510ca 0x239201fc7b70bc1 0xee409783ef12fa 0x2e4447240518642) (w 0x1443b086db0542 0x3c00383210062 0xde62180368063 0xd3c20483a51245))) (q (q (w 0x14608c832b05d6 0xdc00a84ff0025 0xc6003800f0062 0x1b3a01bca170d49) (w 0x4ba041c89f10da 0x3443c140939bba 0x4bc04a8cb30cb2 0x1b343af88e50a36)) (q (w 0x4ba051c3210dd2 0xc8421a851b08b6 0x146c04940c98bc2 0x1b6c35f883511ca) (w 0xc8401880a30192 0x236a018c007001e 0x3c01883b313f6 0x288c274400f800e)))) (q (q (q (w 0x15145b586430f6e 0x1b4435a81fb0e0a 0xc6381800711ca 0xde09783ef006d) (w 0x218402686b50062 0x3c37a8703000e 0x24e04c88448063 0x2541a540a38e82)) (q (w 0x9c4051812f07de 0xc7c430804d0d6a 0x1bd438180070062 0x25da018c00f0dde) (w 0x11041a6822700fe 0xb7c22d848b0082 0x218407886b50442 0xc42308705025e))) (q (q (w 0x1b4437b8681000e 0x3c37786f50e06 0x10627e86fe8063 0xc600786ef0062) (w 0x1fe1f7897d0bc1 0x1bd43818051025e 0x14600780070062 0x102449180c10075)) (q (w 0x9c401b832b05d6 0x1bd438180510d6a 0x1c0188321001e 0x22744fd87d0806f) (w 0x3c0188321006e 0xc62c1800f800e 0x13f47018b4d0505 0x36c061850b002a)))))) (q (q (q (q (q (w 0xdc6cc8726806f 0x2394003844b091e 0x1c00780310b9a 0xee01885cc806f) (w 0x1460188159001d 0x78c07d81fd17c5 0x70c00f80391b4a 0xa8c0ab84d510aa)) (q (w 0xdc02887270b92 0x123c43640378062 0x3261cf86b88147 0x21c26684051089) (w 0x3c002825917d6 0xc42e8803b000e 0x14423b4005806e 0xc4002812f0b9a))) (q (q (w 0xecc39f4005806e 0x1c00284128063 0x246c41285d2800b 0xd7a01bc32111ca) (w 0xdc002403b9532 0x102002c007001e 0x3c020c6ef0b06 0x1c0078037000a)) (q (w 0x303413c8708800b 0x14656800915ca 0x14656811311ee 0x243bc812f010a) (w 0xfa007c0050226 0xd62028c321015a 0x2392042c2e706fe 0x46604280f58f6e)))) (q (q (q (w 0x1c007812d8642 0x3e0028ae51ad2 0x1cfc2d3842715a1 0x1e5c6b48435089a) (w 0x146b48779000e 0x13f44a7400f801e 0x1cdc42d41498f96 0x112c3b684730716)) (q (w 0x5640ce8a6c82b3 0x160c08580ff0292 0x14521810501b6 0x112c2f0800f000e) (w 0x14007810501b6 0x245c293400f800e 0x12dc1c6886303d6 0x13f438287690a8a))) (q (q (w 0x1bd457284350f6e 0x2c4ef41498dde 0x58c5fd80ed00da 0x3fc0688079085a) (w 0x185c0a48ae5181a 0x1c002800f0e06 0x3c30b8007025a 0xc2005c00515ca)) (q (w 0x185c0038797089a 0x2e005800f000a 0x112c2f0800f0082 0x1c002800b0c2e) (w 0x38546bb4005801e 0x25c318400b8542 0x158c1278265156e 0x121440d84ab0a06))))) (q (q (q (q (w 0x9c2b0400f8a8a 0x12ac3978545001e 0x1abc242881b02ae 0x1cba007cc09002a) (w 0x3c3538259102a 0x143578d731a4e 0x4da007c0051ade 0x9e195816904b2)) (q (w 0x206c2558a770dd5 0x1ba4371804514a2 0x3d432c4031890a 0x20b417387950016) (w 0xc43c38a511bae 0x176c23d400b890a 0x122c2b082fb06e6 0xa842a2889f07de))) (q (q (w 0x30ac00a8a510f12 0x1a64097824f04c6 0x1a64144881a8083 0x29443c440f5890a) (w 0xc4020881301ea 0x21943ba40418016 0x1043b38a511856 0x93c48e40318062)) (q (w 0x206c61584ab0ec2 0x1214005803110f2 0x21c04c8de28017 0x184a018c6cd1b52) (w 0x72c0ca81d708f2 0x162c1e481e08083 0x1a3c3b8850f0082 0x1b341288255012a)))) (q (q (q (w 0x2fac3ca82a10586 0x2944018812f012a 0x1ba43c386cd0a0a 0x1c002800f0016) (w 0x262444086ea8063 0x14007800b008a 0x1b1a020c031000e 0xc141ae40459bba)) (q (w 0x3ec05d82db003e 0x2c74216806d0752 0x1e4068843502d2 0x128207ac9090c7e) (w 0x23a4242870116ca 0xdf439b88aa825b 0x2ec05c8123025a 0x5a403c80f5010e))) (q (q (w 0x242431f82a10106 0x20c21a8a810d9e 0x1b1c3678a510542 0x93c42e883504b2) (w 0x2c0208027025e 0x12140078031000e 0x377436740bb800a 0x4bc05d80f59026)) (q (w 0x12140188041004e 0x1c002800f0016 0x11427c8074804f 0x2bd4097862304b2) (w 0x2c0138a5b0466 0x1c0078005090a 0x35845908a508017 0x3ac528402795ca))))))) (q (q (q (q (q (q (w 0x3fc00780270063 0x146b08ae51ad2 0x13e43ad40278016 0x358408980270083) (w 0x132005c0050016 0x11637e80278a0a 0x4dc6d4809911cd 0xf242ff404d8e06)) (q (w 0x118c21a80ed0246 0xfbc14c82a50b16 0x94c12d80d1012a 0x1bdc638864300f2) (w 0x7ec19340bb8d02 0x2ec47340ed8a8a 0x3b44ad86b50e06 0x7ec026812f0e0a))) (q (q (w 0x3c24280450d6a 0x1bf438186d1000e 0x11600586f5000a 0x35a457280270061) (w 0x1bf4007804501fe 0x1bf4704800b000a 0x1aba005c0050016 0x4940b5400f800a)) (q (w 0x30ac5a483b3041e 0x1e1c0038a51004f 0x161a018c00b000a 0x25840438a631282) (w 0x116003832b075a 0xd72026c0951965 0x1b34173837d187e 0x2ec3db87968177)))) (q (q (q (w 0x114097804d0cb2 0x188c00386cd0dd2 0xc5c3af8031001e 0x349a007c00b000a) (w 0x47c00a4031800a 0x5419e8c2a808b 0xc601880051812 0xc4026c5551ac1)) (q (w 0x179c3974031800a 0x140268031000a 0x1e2403d845a8063 0x4bc002802714a2) (w 0x21e2026c0070d32 0x14003804d004e 0x9e018800f0016 0x9c60685ed1ad1))) (q (q (w 0x18fa013c0070016 0x116c21a84450f2e 0x13615386cf025e 0xeb41f4807d12c1) (w 0xfbc463407b8656 0x1ec097845b086a 0x9c018804d04b2 0x136003800b001e)) (q (w 0x9c02680590db5 0x1452d400f801e 0x3fc0758878809b 0x1040898ae51ad2) (w 0x9c0078d610226 0x7b2007c0050062 0x9e00780f1000a 0xc600780051add))))) (q (q (q (q (w 0xf9c04c88e700f5 0x9c01882eb075a 0x3c003800b0e06 0xecc3e48a148083) (w 0x1c0c0058041025e 0x3c01386b50dea 0x3ac3b4400b800e 0x35a45728a5109f2)) (q (w 0x9c018800b01fe 0x1400786fd0dea 0x3e2c187248017 0x3a013c5830015) (w 0x682007c00b000a 0xa8c439403181ba 0x1060028485004e 0x7c57a898b0819))) (q (q (w 0x209448d82e706ba 0x3c00580050896 0x35da02cc027000e 0x55c453801f1ada) (w 0x9c002848f10e6 0x1c02080590f2e 0x16600280270486 0x10402c80dd01ad)) (q (w 0x1060058007001e 0x13202cc03514d1 0x2bd2026c0270082 0x189a03dc005004e) (w 0x1ec5f58c0704b2 0x8cc097804d012a 0x3c0208485004e 0x180c2df400f800a)))) (q (q (q (w 0x134020caf50c46 0x13600580050b06 0x1437e80271c11 0x3c1214027809a) (w 0xc400580050b06 0x1e003800b004e 0xb02005c5470d89 0x546868a1f03ba)) (q (w 0x330c68782a1188a 0x141c43686c4801f 0x36bc00783810542 0x3e0038cc31a1e) (w 0xa8440281cb1149 0x1d4406687fb003e 0x344a013c6e90f2a 0x135c27183210542))) (q (q (w 0x5401380318642 0x1dfc37487950a12 0x1192013c0070906 0xfdc1fa850f0776) (w 0x2c44c4843b0aca 0x4ba026c5450dba 0x2f84320407b8baa 0x2c403d83891042)) (q (w 0x151402686d90642 0x9c26380070dd6 0x6044fb404d801e 0x1ee4aa831509c2) (w 0x76c30a80351af1 0xfdc109813902be 0x10e421b83290ace 0xa7445f81cb00f6)))))) (q (q (q (q (q (w 0x1b3c12c88850536 0x1a4428480150162 0x1d4c3c08cd30eea 0x3c01380070906) (w 0x276c214407b809a 0x9c003807b0162 0x1a4a03dc04d001e 0xebc1c488db091e)) (q (w 0x1f612c80f5025e 0x1b3c5dc82a10af1 0x135c27180b100fa 0x9c026807b0642) (w 0x9e00780070906 0x18ac1bc81f51295 0xea026c75f04ca 0x1e426f8525062a))) (q (q (w 0x18ac026812f012e 0x21ec007824f04ca 0xe442f986bf1506 0x1d7c3b080070e86) (w 0x1d8440980270db6 0x1d8401880270db6 0x120c00780270db6 0x276c248400f800e)) (q (w 0x386c68280071a5a 0x3c00384831a42 0x3e003800f1a46 0x147a013c0071a12) (w 0x2a018c007001e 0xc401dc0b10c06 0x1c0078d15004e 0x3e003800f027e)))) (q (q (q (w 0x1c70d80278b06 0x13622585e08063 0xd4057893301b5 0x20142888a2f0252) (w 0xdb427d84910c5e 0x34b4241826500a6 0x204c3fc87a10f32 0x3c01880271a42)) (q (w 0x9e382800f800e 0x372c47f86a90d69 0xc84321801f0b56 0x30417e80c31512) (w 0x17146ba8e0b0da2 0x752018c00f000e 0x1194231832f05f2 0x108415283991306))) (q (q (w 0x2c435a81fb0502 0x14042a286d10876 0x1ad203cc6fb09f6 0x13840c080b11bc2) (w 0xc403c86f30642 0x1c0c01386d10906 0x1c00785c51aea 0x3c0038e0b160a)) (q (w 0x9e0a587c6801f 0x16d2018c5830ead 0x2d7c00140798162 0x1ba433f86dd0c3e) (w 0x1f61018a3480f7 0x2666258c53028d 0x8da05dcbe70f4d 0x162a061cd7b0432))))) (q (q (q (q (w 0x2441c98133004e 0x12fa013c0cb0186 0x2c436d40c393fe 0xaac01340d78b06) (w 0x1b7436c82c114fe 0x1b8406b86b30cfe 0x236a013c6e91a42 0x30401380dd8766)) (q (w 0xb2a013cd151986 0x641ad80ed85ca 0x289445580f9003e 0x1bc403d80f7010e) (w 0x262401386b30ad6 0x34846618d1501ae 0x1c00786eb0dd2 0x15ec2a184be80f7))) (q (q (w 0x28f42ad848f1042 0x3d62b583210dd6 0x3d436d804d0145 0x2624013807b0db2) (w 0x345437580d70d66 0x1c3748d211986 0x278c6f74027801e 0x289406c407b84b2)) (q (w 0x3dc00f80870032 0xd6a051ccd31962 0x28c00f831d06ee 0x1e0427d878f1962) (w 0x4ba051cd0f1a12 0x334c34e80a31872 0x13ec3c780790d9e 0x1c00787950f02)))) (q (q (q (w 0x30454c843080f3 0x16d206bc55b0147 0x1e3c06b812f00fe 0x1e046878d0909f6) (w 0x3c003879500f2 0x35e150826080f3 0xb6a03dc07b1025 0x35c3a840d992de)) (q (w 0x9c03c800f0ebe 0x3d6432895281af 0xa8412c82610d79 0x22ac06c411f9026) (w 0x204a06cca2505ca 0x3d408f8125906a 0x3c013807901ae 0xee01d813e81eb))) (q (q (w 0x93c13287d90c55 0x10a208fc0b11026 0x47c09283ef12f6 0x9c03c800f01ae) (w 0x160c07a812f000e 0x3d630182be81af 0x3d406682a10175 0x1c06b84911a5a)) (q (w 0x2f4a05dc079004e 0x1bc25f83751012 0x35e190855b0f9e 0x92c1018151028d) (w 0x1f4200411f848e 0x21c0468637023e 0x191406b812f1282 0x15aa03ec0dd0642)))))))) (q (q (q (q (q (q (q (w 0x30403e86cd0146 0x36bc284801501ba 0x343203ec77f0a3e 0x2ec03e807b0162) (w 0x1c007802700f2 0x1b44a088da80f7 0x219408f40a3810e 0x35e19086450146)) (q (w 0xc842ad80c30f9d 0x204c03f88348187 0x1ec06b80c3025e 0x1e405d807d0542) (w 0x1ee003800f004e 0x310c097846b11e5 0x178421a845b0766 0x5462285090eae))) (q (q (w 0x3c05d807d00f6 0x1c03e803b000e 0x3c05d802700f2 0x1ee2c2803b8b06) (w 0x83c22388e30a7d 0xc8405188e50766 0x1fe4696807b01ea 0x1e405d803b0f32)) (q (w 0x9e0078007004e 0x22c00c80d90c41 0xbdc46b87a7010e 0x1b446ba80b10d6a) (w 0x1c3818b050de6 0x9c705800f004e 0x1c01385c5000e 0xc6425f85888033)))) (q (q (q (w 0xee44e8a890642 0x22ac3eb83950bc1 0x227419083030076 0x1c013800f1aea) (w 0xec41540798032 0x35d444e83470606 0x9c007800700f2 0x1c01385c50032)) (q (w 0x1742578e16801f 0x540f58385006a 0x2b942848d231a1a 0x3fc003858f181a) (w 0x6600781130012 0x37c20b80cd0475 0x3c00387bf09f6 0x2bc3cd877a804f))) (q (q (w 0x1a5c2c18651181e 0x7c4082810f01fe 0x13ec2c180528077 0x3c00380190076) (w 0x9c2c1802c80f3 0x1e400c803b09f6 0x5200cc00f000e 0x343428483850a2e)) (q (w 0x163c5728d23027e 0x1fe45bc894e804f 0xec2c184fb0f42 0x44c00c802703e2) (w 0x1bd200cc00f000e 0x23d42c1805d0622 0xe1400a803503d6 0x382c6ba850908d2))))) (q (q (q (q (w 0x3fc00c87030df6 0x15fc003c007001e 0x1ac1d88530801f 0x368a00cc47f0892) (w 0x61400a402784d2 0xd627c868a805b 0xba201dc9fb0859 0x1761f183e50742)) (q (w 0x1e607d889108cd 0x125419583fd0a45 0xeb42e3896080f7 0x7c50b8a8880fb) (w 0x1d0402e40a393f2 0x13fc047875a80bb 0x13fc03a40bb802a 0x35e6948a568187))) (q (q (w 0x24f408e80670615 0xb9c183808511b6 0xc8407f87b701a2 0x13c43c40679886) (w 0x25042ad404f94a2 0x3661e3853e810b 0x1e9206ec07f0cf1 0x1ea06fc3e90656)) (q (w 0x37c2b6407b96e2 0x3d60c4801481bf 0x5208ec18d0029 0x6cc0c7411f8386) (w 0x4a60e48014824b 0x52096c1570029 0x54c00a41338382 0x5260f38014826f)))) (q (q (q (w 0x520a5c1b310e5 0x234c00a415189b6 0x55e46a801482a7 0x520acc8470029) (w 0x6cc56241618f5e 0x5964f9801482c7 0x520b3cb150029 0x1f8400a416b8faa)) (q (w 0x6165ee801482f7 0x520c4c25f0029 0x6cc61d418d8a1a 0x64e6268014831f) (w 0x520ccc1b319c1 0x352400a419d901a 0x70e10380148383 0x17ba0e4c39d0029))) (q (q (w 0x22d400a41d58366 0x76e5dd801483af 0x520eec9a10029 0x8fc00a41df932a) (w 0x79e1a2801483c7 0x520f5c2770029 0x2f5400a41f19186 0x7f652c801483f3)) (q (w 0x5202bc0570029 0x5dc00a420394fa 0x81e5b3801482ef 0x52109c8f50029) (w 0x28ac00a42178f8a 0x87660f80148433 0x5202ac1b300a9 0x368400a42218846)))))) (q (q (q (q (q (w 0x6b60d68014844f 0x52053c0a70029 0xa3c00a40ab8156 0x8ee50f8014846f) (w 0x5209ac1350029 0x11e400a41e583ca 0x9260d98aac847f 0x52125c8010029)) (q (w 0x6cc56140e181c2 0x96e327801484a7 0x520cbc1970029 0x68c00a417182e2) (w 0x97e55080148347 0x52131c7010029 0x6cc04742658e1e 0x9de20e8014811f))) (q (q (w 0x52140c2d90029 0xc4c00a42838b2a 0x28605080148513 0x2ea027c1b3009d) (w 0x26400a40bb8366 0xa3e37680148133 0x520a2c1b30289 0x3ac00a41b384f2)) (q (w 0x16602c801481d7 0x4ba00acb210029 0x225c48f42798012 0xa841e7866a8537) (w 0x574109429d8cf6 0x2b9428480a1071e 0x19ec338866d0bd2 0x215c00386750cc2)))) (q (q (q (w 0x1c118867109f6 0x2845ec8a4a8143 0x204c3c040a1800e 0x20543c7415d9c16) (w 0x348c690815d09f6 0x10aa0aec4151c16 0x382c15084910876 0x5741b685b31c32)) (q (w 0x348c7058799082a 0x20120aecd210906 0x11443c042a3866e 0x44c20a42a589f6) (w 0x574153cd231c16 0x18ba0aec0a10b02 0x254045812f09e6 0x25043c142b7810e))) (q (q (w 0x13ec15b8085025e 0x16c43cc80a10026 0x984248408582ba 0x16c470d82a1010a) (w 0x5746908e0b1a46 0x20bc0da874c810b 0x2142c080a082bb 0x2160508581054e)) (q (w 0x212130c0a30cf5 0x1322042c0a10afe 0x4bc33c866d07de 0xfa4264866c8143) (w 0x1405042a78656 0x8c41538231010a 0x20da050c085000a 0x28404282a7800a))))) (q (q (q (q (w 0x21405482a68143 0xa6c33542a78142 0xade097804d809a 0xdc695829f0c75) (w 0x19843318837056e 0xa9c0508085000a 0x19e03385e08143 0x20dc033829d0cf1)) (q (w 0x198c33080a11ad2 0x9e214ec085000a 0xad2026c837009a 0x20dc02680370536) (w 0x2140028661053a 0xaca026c0a104f2 0x2861188679100e 0xfbc59c429b8cc6))) (q (q (w 0x201c336829b04f2 0x19842c182310cf2 0x1360268085000a 0xef214dc4ff0dfd) (w 0x24b214ec3d505ba 0x14539429f8d56 0x1632002c085009a 0xcac49d404d87d2)) (q (w 0x18ac00280850816 0x1b6c0fd86f514ba 0xad603b89b0854f 0x6fa15bc73705b5) (w 0x20dc41e86470126 0x143b98aa30b9a 0x1de405142bb810a 0x49426e40a38cc2)))) (q (q (q (w 0x2dac08641258642 0x9844da86630f06 0x19c6b4410d83f6 0x604051810d04c3) (w 0x436042832109ba 0xb0c0e58d970389 0x44c04a827f0302 0x20f441b82a103f6)) (q (w 0x43449d8b3d0b9a 0x49462e410d825e 0x13dc15d810d821a 0x432092c0050afe) (w 0x49418f88e50a36 0x102c049427f810a 0x20f441b8647037e 0x43400280938b9a))) (q (q (w 0x15fc092833504fe 0x10ec0cd410d800a 0x49636d86eb0db2 0x19ec3a98cd31729) (w 0x4940fd8c6f136a 0x4345cb8181025e 0x66e65087528303 0x6fe1ec805b0855)) (q (w 0x1a1c63d82c104a2 0x4bc3a687450cd6 0x1dc13fc2a10462 0x31b43364077825e) (w 0x4bc637819b00ee 0x60403bc47503f6 0x4bc18a8125010a 0x34d420f4181821a))))))) (q (q (q (q (q (q (w 0x26c41cd8b95019a 0x43418a81250302 0xdac2324181825e 0x25407b80cb0b32) (w 0xfac330819b868e 0x1b74263846307da 0x1bac36d843b0dca 0x214551812f0db2)) (q (w 0x4bc0928779000a 0xaee00280851546 0x135c15d82b500ed 0x14551812f0302) (w 0x1de27b810d010a 0x7a40d5842b0b71 0x24ec59e883d106e 0x4340c0c5cd1afa))) (q (q (w 0x44c41b41ab80ee 0xad649d883d03d3 0x1b6a03bc0770356 0xfa46d341ab965e) (w 0x2141958827054e 0x1d4c13f8742854f 0x4bc637827f8fce 0x6ac18e8bff054e)) (q (w 0x2b94086807702c2 0x24ea03bc07702c2 0xad40c041e983d2 0x1de0868077056b) (w 0x1e3c3a681b50ce9 0x50e0a184ff0dfe 0x50c0dac4ff0799 0x15fc08680770287)))) (q (q (q (w 0x3443214077800a 0x198c0fd878316d6 0x196a086c6d10e0a 0x1e0c04a80d11966) (w 0x1d82068ce010cf6 0x43405180d11c02 0x2a8c472812f086a 0xc8426e84ef09c6)) (q (w 0x1dc07a8005010a 0xc741538bfe8147 0x140428aa302c2 0x344637812e81a3) (w 0x66a086c0a30da2 0x118c09283ed07d6 0x5845518661025e 0x1bac36c81ab0876))) (q (q (w 0x131c36e86e50db6 0x4960518005010a 0x2ffa0cdc27f025d 0x43403b819b07f2) (w 0x28e05180d1024a 0x28c061c0c30285 0x24c051c0050afe 0x1a0c0df4093800a)) (q (w 0x94404a84fd0e3e 0x782068c2a10582 0x1dac39388050222 0x94412a80d10d1a) (w 0x20dc15080950582 0x2cf4049812f032a 0x28c2e6883d1276 0x6040518c5d00ee))))) (q (q (q (q (w 0x24e002857f0146 0x20f4051c08504c2 0x15fc051809303d2 0xe3c0e240a3800a) (w 0x3d4572828901a3 0x50a03bc09300ee 0x28c00280770afe 0x1dc05182b480ef)) (q (w 0x142c080050afe 0x24e1d589ee80ef 0xdb40d5816105b6 0x1dc23f800513a6) (w 0x28e37284ff010a 0x24c4c9815105b5 0x43623f89d3031a 0x21403b80050536))) (q (q (w 0x49627f878e8223 0x28c086811102ba 0x2f6c002847f06da 0x28e0428077098e) (w 0x10d440283370a91 0x2cf415083b30076 0x1dc05185cd107a 0x1e9c6be403b810a)) (q (w 0x28c2e686b70076 0x21403b84c717b6 0xb6a01dc0050b02 0x274c086809300aa) (w 0x1441e805588fe 0x24ea049c077010a 0x131c5ed80930226 0x214002807700aa)))) (q (q (q (w 0x15fc00285810076 0x1c44b4005800a 0x15600287f88077 0x1c2c4298a5d1439) (w 0x28a203bc4850e4a 0x1d641ec82c300b6 0x94401a84f90ece 0x1d42c082a10582)) (q (w 0x4bc29c87e714a6 0x8c4429800700ee 0x7ec2df872500aa 0xd6002824315ea) (w 0xf3202dc4450545 0x1a03bcd6109f2 0x1dc42980858b02 0xd600280350127))) (q (q (w 0x90a051c00515e9 0xf143ac4111800a 0x1c9431184f904b2 0x50e02a80050222) (w 0x50e0a180070ce9 0x1da0a8c40b0655 0x50e0a1815d800a 0x113420783a7133d)) (q (w 0x16fa02cc0590aa2 0xcfc3184161800a 0x63639281510303 0xe9c06d8ce90a7d) (w 0xe3c53480590aa2 0x164253880480b3 0x1540b084f90e4a 0xd405181430222)))))) (q (q (q (q (q (w 0x8c42c84059800a 0x6020cac4f9000a 0x634097819500b2 0x44402a816109f2) (w 0x16600280a30286 0x2f6a02dc2a100b5 0x15401a84f900b2 0x11b403a8724806b)) (q (w 0x1540a18151025e 0x1401a87250146 0x154196863280ab 0x19d401a81610222) (w 0x52c00285d9006a 0x2b5c1984035800a 0x2a8c17586390cf6 0x57401a405582a2))) (q (q (w 0x140208110806b 0x1404980350b02 0x10617382da806b 0x90202cc1b70589) (w 0x198a03ac7031b9a 0x1c05040a3800e 0x35a407588588143 0x44602780ff15ca)) (q (w 0x28c05080070cc1 0xd400282310222 0x15fc01a8583000e 0x1c20a4005806a) (w 0x19b46ca83c4806b 0x197c33a86790cc6 0x28601a8007000a 0x1532051c005057d)))) (q (q (q (w 0x44600f838f0ff6 0x91c07a8201028d 0x72c1278087038a 0x7c40288130f4e) (w 0x382c70d84910ff6 0xdb414784151a42 0x1fe405180a10906 0xa94066809e8287)) (q (w 0x34847058d230922 0x56c2c48321082a 0x1fe405180a10286 0xecc4c28246813f) (w 0x251a066c20f1886 0x382a066c0cd0902 0x3345ff8d210222 0xe3c05081430146))) (q (q (w 0x16c367409f813e 0x16e454803f0c7e 0x10d402d838f0aad 0x1afc364832111ca) (w 0x114c35e405b94b6 0x1acc36486bf00b6 0x47a02dc0050d6a 0x4b40a380f5041a)) (q (w 0x364c127826901e2 0x28404f805b051e 0x121401684a28147 0x16c09680a3005b) (w 0x14aa051c0a1013e 0x27c02d812d021a 0x1c42050c0a10146 0xe3c5ff820f1ada))))) (q (q (q (q (w 0x16c05180a1003e 0x252404c405b813e 0x12c5728c0d071e 0x27e3fc800500b6) (w 0xe3c04c82671b25 0x2b9204ccae5181a 0x140258099002a 0x16e02d809f002b)) (q (w 0x216002865f010a 0x26602d85810069 0x72c65c838f1ab9 0x198433d82a10586) (w 0x214078812d000e 0x21602d85810132 0x19ac01e803b141d 0x160400381c7006e))) (q (q (w 0x214025827900b6 0x21201bc099000a 0x197a01bc0370126 0x3e0028037001e) (w 0x197400386790162 0x15fc01dc037000e 0x3654159405b806e 0x16c00380f10cc2)) (q (w 0x3e01b857f001e 0xdc01d85830029 0x3e01b857f001e 0x1400ac5090d89) (w 0x2c40184037801e 0x3c284803b8efe 0x19c201ac037006a 0x286c33540378a12)))) (q (q (q (w 0x19ec150897b113e 0x198c539866d0746 0x1c01a86790cc2 0x3c27f8a4a80b7) (w 0x1c2ac805b000e 0x13fc007405b801e 0x19ac5ab85c2810b 0x19b41c280510746)) (q (w 0x9e433c8d6915ca 0x19d401a8a7300b6 0x19d42c18007010a 0x3c2ac8007010a) (w 0x13fc3644035800e 0x1604061800e80a3 0x3e01a857f006a 0x32201ac3b1076d))) (q (q (w 0x382a02dc00f000a 0x1732021c05b0086 0x4c00787990692 0x20dc3cc86771afa) (w 0x16c0218b3d0b9a 0x1c940078c5d001e 0x3c41b4043801e 0x16043ad405b800e)) (q (w 0x13f465640858ed2 0x16c0218085001e 0x215a021c05b0b02 0x3a202dc00f000e) (w 0x13d400b806f00ca 0x6cc1338147033e 0x8ec0798d93023e 0x197c0bf8679001e))))))))) (q (q (q (q (q (q (q (q (w 0x142c0218005000e 0x160c336800f0cce 0x5e021800700b6 0x5c00780070459) (w 0x4c41598660802f 0x24e003866300df 0x48c0494017802e 0xe40c84017802e)) (q (w 0x1432f800f0136 0x160c33683690abe 0x17dc00786670cf2 0x16c0038043002e) (w 0x5e003866300de 0x3c037c50b0ccd 0x5e00380170127 0x3c11689090cf5))) (q (q (w 0x5c31d86610cf2 0x1c021865d000e 0x10c2c18c0c802f 0x3c0d980448133) (w 0x26402d84690086 0x14003865f0086 0x1c04980170012 0x9f4002c0430afe)) (q (w 0x14241821c800f 0x1419087908013 0xc841c38483001f 0x85c0024017800a) (w 0x1400480d50087 0x1432482968013 0x16e0ff8004808b 0x12049c2050009)))) (q (q (q (w 0x62c0024099855e 0x27e08e80048137 0x12050c2110009 0x34c00240a381aa) (w 0x33614680048187 0x12067c0cf0009 0xa5400240d38522 0x3a6149800481ab)) (q (w 0x12078c2970009 0x82c00240ef81de 0x436143800481eb 0x12088c2b10009) (w 0x21c4002411d8516 0x56e39e80048287 0x120aec9590009 0x2344002415982b2))) (q (q (w 0x60631a800482c3 0x120c5c5a30009 0x1f6c002418d9592 0x6563fe80048323) (w 0x120cdc81d0009 0x207c002416b82d6 0x5ee0bd8004833f 0x120c3c1870009)) (q (w 0x225400241ab94c2 0x6de58980048367 0x120dfc8490009 0x237c00241c79176) (w 0x7a6477800483c3 0x120fdcb370009 0x23ec00241ff91e2 0x6be0d780048403))))) (q (q (q (q (w 0x120c2c1850009 0x24dc002420589ca 0x64e0c980048417 0x120d8c1b10009) (w 0x338c00241998332 0x7060e08004841b 0x12108cbd10009 0x125c002421792d6)) (q (w 0x70e0e18004845b 0x120eac1d50009 0x24bc0024231977e 0x76e0ed80048477) (w 0x120eec1dd0009 0x26b400242418cae 0x99e508800484c3 0x120f1c1e30009))) (q (q (w 0x2704002427d951e 0xa1e3d5800484ff 0x1212ec25d0009 0x69c00242899472) (w 0x7c60f88004834f 0x120fec1fd0009 0x764002428b94e2 0xa365a5800483b3)) (q (w 0x1202bc0570009 0x2404002429193e2 0x81e10380048527 0x1214ac9c70009) (w 0x8740024297969e 0x8861108004843b 0x12150c7e30009 0x6b40024227844e)))) (q (q (q (w 0xa8e2948004835b 0x12053c0a70009 0x2ac00242a5951a 0x8de11b80048157) (w 0x120f2c1e50009 0x6a4002423d847a 0x92e12580048353 0x12070c0e10009)) (q (w 0x65c00242a785de 0x68e0d18004832f 0x12157c3cb0009 0x97c00242b19196) (w 0xace15e800484bf 0x12137c26f0009 0x99400242b58e1a 0x5b60b6800484cb))) (q (q (w 0x12052c0a50009 0x1c001400584ee 0x1e0ab81468007 0x1fe20abc2a5030e) (w 0xecc29840098012 0x9de05180f0830f 0x2c2e2886d0a3d 0xaee0748299013e)) (q (w 0x345c2e285450eed 0x30c09f851f1a12 0x61c04f82bb057b 0x1820c3c09f0902) (w 0x2c28f8d0904b2 0x134c03a813f025e 0x1cc0fd8161122a 0x43406681f500d6)))))) (q (q (q (q (q (w 0x61c050809f030e 0x39c071805e80c3 0x1134110405f8572 0x47c0b7805f13ce) (w 0x1cc101814702c2 0xacc0ee82a50072 0x79413b80a300bf 0x1d600b80610012)) (q (w 0x98a071c0a104ed 0x10cc48a81d706aa 0x1cc1018147000e 0x79402282a501e2) (w 0x1d40308009057a 0x902030c06101c6 0x5c6b480c300be 0x5e00481e5013e))) (q (q (w 0x17e6b085010b1d 0x17a03ac0f3047d 0x2200bc061002e 0x4fa00bc0170afe) (w 0x65c02fc51f0162 0x2600b80090afe 0x5e241821d0ff1 0x34a030c25904b9)) (q (w 0x7c12f40e38142 0x43606080e781f2 0x10520b0c99b01d1 0x27c0c080c101ce) (w 0x382a073c7f9002e 0x198a089c0e70226 0x348c07381130496 0x1af403086f28227)))) (q (q (q (w 0x65e0308704830f 0x1b3a0ebc5451305 0x138c0c381d7032e 0x27c11b848309b2) (w 0x27c0868180830f 0x198a086c009030e 0x197c33d85eb0502 0x15fc04f8237021a)) (q (w 0x97437a410d8226 0x44c086857f106a 0x43419d8ae4821b 0x5aa086c09f0226) (w 0x1846ba41878906 0x15fc0868a651b5e 0x33c02140618226 0x4340c380611ad2))) (q (q (w 0x8140a340618012 0xfa40678160821b 0x159468b87350532 0x9645f087ed0af6) (w 0x34242a2843b0b8a 0x24030851f1a32 0x1cd2005c0610016 0x147c24083ef0526)) (q (w 0x5844bd8d1882c3 0x2c03080091a12 0x18409f81130afe 0x44c0f2807515ca) (w 0x2e030851d00c2 0x27c0b580b1046d 0x167c1cd873080c3 0x6746d9887b17a6))))) (q (q (q (q (w 0x3d406780d31a46 0x9f404f800b0382 0x18400487430906 0x18600580090906) (w 0x88c404834304b5 0x1a4038824703fe 0x8ec0f083470b0a 0x27c03081a7041e)) (q (w 0x2c02f800b0012 0x1862bf821c80bf 0x1fe2058c38f0325 0x17c2bf848300c2) (w 0x51c1348ad280c3 0x44e14780ef0266 0x69c04f82af0235 0xa8208dc57f03c6))) (q (q (w 0x2408d813f8902 0x46e005805f00c2 0x36c06082991389 0x9040f082af02da) (w 0x1d0c09f820f013e 0x2c03080090236 0xa8406781a28013 0xa3c03080091ad2)) (q (w 0x1fe2004c00b00be 0xe9c216400b8b06 0x160c10e405f888e 0x160c00b40618906) (w 0x2200bc0430012 0x5bc08f404380c2 0x160c073411b82ea 0x33c0d040e78012)))) (q (q (q (w 0x5c02180e7027f 0x69a005c0090016 0x2c004834700c2 0x1fe400485830f32) (w 0x4a2004c0090b06 0x90a005c0f9003e 0x4bc52d86230592 0x90424280090466)) (q (w 0x5e12080130166 0x294c12182c901ad 0x4bc52d86230a72 0x1dc12084850466) (w 0x5e1208009002e 0x10e121886d0c45 0x904074829914b6 0x384082801c80c3))) (q (q (w 0x4d41c7860c803b 0x214c27c8137021e 0x90c00e8205028e 0x121400d834701de) (w 0x5c03080090482 0x12140048233025e 0xecc56540178482 0xecc361401d8416)) (q (w 0xfec361406180be 0x90a059c32b0762 0x10c00840d790da 0x10e07482990482) (w 0x14e4070c97114a5 0x90402180db0b62 0x10e07480b3025e 0x5e4318838f015d))))))) (q (q (q (q (q (q (w 0x16c412184f90216 0x18402180ff0342 0x5c07485850036 0x90439282410012) (w 0x34a42b2401781e2 0x16fc16482590a8a 0x4bc52d86230486 0x10e04f84850466)) (q (w 0xb0425885d7144d 0x9642a2868b0ece 0x188c12185bf09f2 0x57c021801b14b6) (w 0x2424a8093028e 0x27c00b80ef03ea 0x42200dc09f0e4a 0x5f41c78043816a))) (q (q (w 0x4dc0f581350982 0x194049806b028e 0x27c24280ef0012 0x27c00d872501fe) (w 0x6e00b80a1002e 0x1bca030c86d0cc5 0x21b404a80fd018a 0x1ad447086ce815f)) (q (w 0x19ec44b8a0a8167 0x2cc05786630cd6 0x2ce14c826701b6 0x21b447388170169) (w 0x884008806112b6 0x2cc09d81670236 0x2584097858508be 0x7c0d681f511b6)))) (q (q (q (w 0x1cc0ee82990566 0x309a030c06b00ca 0x4bc2168435113e 0x4bc05780c88167) (w 0x127c1f380b30cde 0xad40d280db023e 0xacc00f81ad028e 0xa9403981dd0532)) (q (w 0x6c030821d00d6 0x592057c009002e 0xe405780b38292 0x5c00482b300c2) (w 0x35c52d40618036 0x6c11b80d50532 0x186030872500c2 0x51c1c781110205))) (q (q (w 0x18406a82a502ae 0x10443e940af8036 0x404082804714de 0x15c15a80db1ad2) (w 0x2ec4039806500d6 0xa9401c829904ea 0x6b415981dd043a 0x6c00b80af0e4a)) (q (w 0x1ac021404780c2 0x59c08d814900ca 0x18407f804702ca 0x60400d80170012) (w 0x22b414440178036 0x6e195830d0562 0x1bd2021c9f90cdd 0x21b4023c7051602))))) (q (q (q (q (w 0x4e4273857c80c3 0x8409382c104aa 0x331c30989f90046 0x1d7c38187950f0e) (w 0x8603087710d1e 0x198c33c88670cf5 0x1d406d80210cda 0x6240a38205042a)) (q (w 0xa64077809f090a 0x18fc57f86be8043 0x84011c6cd0d9e 0x12140c48147040a) (w 0x4bc14c80ef013e 0x27c242801b0b06 0xbd2010c009002e 0x27c1758abf0266))) (q (q (w 0x21ec041804680cb 0x11c6408750808f 0x51c10280230cde 0x4bc14c80ef0312) (w 0x160c04f848500ca 0x5c00480e90042 0x357424e82f48043 0x293c0404083813e)) (q (w 0x51c0498020815f 0x3bc00b80090312 0x1aba010c09f090a 0x26414c802300c2) (w 0x27c2428189028e 0x5c004858301de 0x452010c0e90042 0x2d6139885f0a06)))) (q (q (q (w 0x12140c48093028d 0x840778009002e 0x6240864021813e 0x121401085831ad2) (w 0x5c004809f01de 0x35a403080228043 0xa640a382b50b06 0x79c0d681dd054a)) (q (w 0x1860108009002e 0x19ec44b86950c75 0x10c01140c98cd6 0x6c088812f0b06) (w 0x55c14c8147003e 0x79c02280d5054a 0x160c023401b890a 0x51c05581110047))) (q (q (w 0x35415281570532 0x1af200dc01b03ce 0x5a021c6cf07e6 0x18401080090036) (w 0x3ac28180c68037 0x35846b4802195ca 0x18400d80ff0b06 0x16a429f401b802e)) (q (w 0xf4a022c3b10656 0xe5c44c89a501be 0x8a4095853f1256 0x51c13a81a30456) (w 0x11e09782a301de 0x1b3c35e8c830d7d 0x11c0b8801f13f2 0x27c03a8583092a)))))) (q (q (q (q (q (w 0x74022812f01de 0x68c65480da808f 0x1b343a8875f02e2 0xa8c2c180470156) (w 0x19bc00e8045025e 0x6c0cd80a10532 0x1aba00ec0170012 0xa646b786a710da)) (q (w 0x7600e809f01d2 0x3fc0d080211ac1 0x160c04f80a1003a 0x6c0c080170036) (w 0x2411984f0802f 0x5c060809f090a 0x90a00dc09f0e4a 0x33c06d8853020a))) (q (q (w 0x6e00b801b013e 0x19ba00ec0a3002d 0x10a010c663152e 0x160c010812f12ee) (w 0x3040048065019e 0x6c04f8485002e 0x27f451f4021803a 0x33c038887b07c6)) (q (w 0x5c060858300d2 0x8400e801b013e 0x1164bb86a68087 0x1142f587ed0cd9) (w 0x160c357872f0a8a 0x3040108043025e 0x8600d809f002e 0x160c021c0cf1ad1)))) (q (q (q (w 0x5c00d8021008b 0x8604f84a48037 0x198c3358a0b0cf5 0x36c09785430042) (w 0x85c05186a1033e 0x6c00b811d0182 0xab461a40218012 0x1b3c35e86b50d7e)) (q (w 0x198c504867a808f 0x4bc2a1804712ee 0x1a840cf80db10f6 0x842c182170146) (w 0x6c00b811d0182 0x6c00280218012 0x35cc3c289cc80c3 0x85a032cd6f0e5e))) (q (q (w 0x1d600d8017023a 0x2ac6b787bb0d4d 0x106409e85e30426 0xfa4649849f1012) (w 0xf8c1f385430786 0x1c4031819f120a 0x47403a80690d3e 0x160c010809f002e)) (q (w 0x35e004801b00c2 0x4bc03a806501b5 0x84030858301ae 0x85c0d04021813e) (w 0x5c08e801b0042 0x69417882b88037 0x86094811f071e 0x7c40a9880303e5))))) (q (q (q (q (w 0x8409b8aa51532 0xa640e985850192 0x2405180cf03b6 0x8600d80170182) (w 0x2a94030c06911d9 0x5ac06480c10016 0x5c00d80cf0042 0x30da005c01d0532)) (q (w 0x2c0978c6109fa 0x7406082990192 0x62c00b8021019e 0x177435e400b8036) (w 0x25dc36486c70d9e 0x4bc06780db10a6 0x30400482370466 0x2c242801b002e))) (q (q (w 0x2e0058725003a 0x76c010c2990045 0x5c11b80a3019e 0xe2011c01b0016) (w 0x2a94094811f01e6 0x2532030c16b00c2 0x4bc2c180af10f6 0x7406080cf00c2)) (q (w 0x6c00580170046 0x28c010818a8047 0x6c067800b046e 0x2d46b7400b802e) (w 0x71405586a7019e 0x2c011801b002e 0x22fc357401d803a 0x740e586a71ade)))) (q (q (q (w 0x342005c0230016 0x35a408081030092 0x2c00d8017019e 0x36c082883c803b) (w 0x5c067810300ae 0x2c022801d0016 0x200c2c2400b802e 0x8240ae853d093e)) (q (w 0x2c41c78129000e 0x214c54c81c4803b 0x2c15380170182 0xae2010c0090036) (w 0x8417880e3034a 0x6c00b80cf003a 0x2c00280090016 0x760058017027e))) (q (q (w 0x150c09789f9008d 0x127c29f83e70cde 0x1a403880db0532 0x62c00f869f0142) (w 0x28c08f81c5019e 0x2c004801d0b06 0x1152010c0170036 0x2dc0a3820902ba)) (q (w 0x2400e81e70042 0x4fc00b801b0016 0x29a005c0170016 0xf4242809f01ea) (w 0x60a00bc0090016 0x51c14882ed05a6 0x7a40ad827f0366 0x13d407781a7068e)))))))) (q (q (q (q (q (q (w 0x29c10c812d041e 0xf400b820f0037 0xa1a00bc0090016 0x128c0a382951736) (w 0x27c077848512f2 0x240058017025a 0x7e40c283b4803b 0x7408f81fd016e)) (q (w 0x240058017025a 0x364c00d81be802f 0x240058017041e 0x5e07d88528017) (w 0xb0a00dc09f0e49 0xea45b182431452 0x20c198801305b6 0x160425084a90266))) (q (q (w 0x24c0748299040a 0x274c07781c9028e 0x27c24280090016 0xb6c1808996803b) (w 0x12741a9831b0aea 0x860048d5d0fa2 0x15bc05f80e501f5 0x128c006812b10a6)) (q (w 0x8400f8133071e 0x6cc1028581013e 0x24c074822b0452 0x274c07781c9028e) (w 0x4ba006c0090016 0x14e400b4021809a 0x15d4041801f002f 0xbac097800d0042)))) (q (q (q (w 0x8ac0d9801d05ba 0x7240a3809301d2 0x24005809f090a 0x3604f872501de) (w 0x296c529890d0819 0xa641618242803b 0x7240a3809301d2 0x24005809f090a)) (q (w 0x3600681cb01de 0x51c2c082051ad1 0x2404f84850392 0x36006800b01de) (w 0x27c27886a10035 0x10c004800d0182 0x36005800d0b02 0x1cc00f88db002d))) (q (q (w 0x93c27e8d82802f 0x117424d83c10aea 0x2cc0a3826703be 0x5c1928039043a) (w 0x24544058811025e 0x4c0fa8073085a 0x3540ab858100d6 0x2400582a501e2)) (q (w 0x44406a4017801a 0xbac0de8021828e 0x1f7402685748047 0xd5c0ac84f705ae) (w 0x6140de84bd05ba 0xacc0ee82b504ce 0x99c06a4039843a 0x4bc01c848502ee))))) (q (q (q (q (w 0x34004800b0046 0x281435e4023802e 0xb0c331403984de 0x258409780391972) (w 0x1ac1c7829910f6 0x7742c080db00e6 0x2400582410566 0x26a201ec023002e)) (q (w 0x1214004832b05d6 0x4bc00e88528087 0x5c011803d0086 0x51a00ec00d054a) (w 0x82011c2b504ca 0x24011848502ee 0x8600e8017001a 0xf9c0978039106d))) (q (q (w 0x2a9c43d811f154a 0x1cc035858101b6 0x2c10e824103ba 0x8400e8017001a) (w 0x34152801d0e4a 0x19b43e08464802f 0x2c40a9801f01f2 0x28c2c082b910f6)) (q (w 0x3400580cf0316 0x13c200ec0170182 0x31ac2ba40218d42 0x7c408f801f0936) (w 0x126c52380808047 0x7cc1c7817b129a 0xe62c0887b043a 0xfa452b80230cd5)))) (q (q (q (w 0x126c2f18575134a 0xe40f8811f071e 0x8a403486a1025e 0x81c0ed81b70b02) (w 0x34004800b043a 0x33c0a0813d0182 0x8400b801d0146 0x7600b80c10012)) (q (w 0x41c156842b0e4d 0x20dc6be8b3d1276 0x160406d887b107a 0x5c00e80a3019e) (w 0x2cc0a340178016 0x16046b48ae5056a 0x2c41c78006803b 0x1c2c08ae4800f))) (q (q (w 0x5c00e87250016 0x1e004800b001a 0x1a00ec0cf0c59 0x5c00e800d054a) (w 0x5246ae40078016 0x30fc6ae400d871e 0x296c12182c30396 0xbac097829910a6)) (q (w 0xa9c00581bd026e 0x66c00d8009000e 0x6040778147000e 0x2e42614017800e) (w 0x4ac4c2856910a6 0x1a40388063033e 0x1604175800d042e 0x33409b811d0182)))))) (q (q (q (q (w 0x2c0de8007054e 0x51c00380050012 0xae2006c01701de 0x6e05080d3019e) (w 0x54c00f80f910a5 0x2400380c1054e 0x5c003801b035e 0x2c2c08077001a)) (q (w 0x360048007054e 0x15d41f4841f0101 0xbd410f8499062a 0xe5c1538553071e) (w 0xecc43d83ab0366 0x4f40d18581076e 0x2c003800d0322 0x269407040178012))) (q (q (w 0x6e095889910a6 0x1b400d80170009 0xa9c2c080350766 0x70c11481b3076e) (w 0x64409e81a301b6 0x24003800b001a 0x1c005800d04c2 0x303404c822e800b)) (q (w 0x8242a980050342 0x2c0038581001a 0x2a9a002c00b0afe 0xb412081dd038e) (w 0x44c11d828f023e 0x4b456982690506 0x1e00280090016 0x140038069044d)))) (q (q (q (w 0x1e4ce80058012 0x8d2004c50b0e55 0x162005c1f704a2 0xebc46d400d84b2) (w 0x162c155857a802f 0x32c01883930876 0x1d2407c80fb0016 0x344fc812f002e)) (q (w 0x1d8c3c08545188a 0x2e00285090d12 0x14d2006c5090009 0x5e1b08029070a) (w 0x3400dcd4b0061 0x862bf8006803b 0x1bec01088bf0efd 0x73c0dc800a8047))) (q (q (w 0x19c400380050046 0x1424010877f0df6 0x2f940028015000a 0x144ce801d000a) (w 0xc544b180308017 0xe14181835b0e92 0x13ac00f80250c16 0x1428587810e46)) (w 0x14284800b0182 0x144ce8005006e 0x17 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,216056316641286),(1,20106601917395090494755535584776912921),(2,46),(3,1966310),(4,136353267253295),(5,1058472368484016160),(6,103),(7,129207314800754),(8,123707273224246),(9,16107921520),(10,126456051449903),(11,596752993104393583565528498191),(12,129208120172658),(13,132506587021345),(19,136903627563189),(27,15435423774),(29,1117025214175567974),(31,1058466322848481437),(32,1040448076048335047),(37,12214255649),(39,128657893220385),(40,131953609588783),(41,131956495769712),(42,75264155635160447598469175),(45,12282405043),(46,8523382168583398432918),(47,1013430326977052786),(51,71032915307048244773888033),(55,13824811038),(60,62569216512607793287782422),(61,1121523315238363278),(62,8523382168583600185458),(63,71032472508575398627041312),(66,136905304703009),(71,1080987620257710127),(77,15772000427),(80,1466482),(81,1794203),(82,131955824672880),(84,1058472921126330575),(86,1085494517682487497),(93,1080983764987543599),(94,74961444281119771942420512),(97,14698127515),(99,132504976212001),(103,1286299),(108,995412629731557490),(109,1277980),(110,614089291958057178553781583902),(111,9150593980686123450457),(118,8670938105125499658439),(120,11946770586),(122,1499315),(132,10201727009),(136,12684992669),(138,927827290380312637),(139,72543149586752627638919200),(140,8523382164185217736849),(144,1058472921126355058),(146,16107143215),(151,1753174),(152,1116976274834137118),(161,12349530265),(162,72846414640361881517416463),(163,12081004712),(165,16108044335),(166,3800421123141765816351),(167,12027736546106405347334),(168,1121523315238363289),(177,8523413693780991590447),(180,14564114486),(191,8892371075658583056529),(198,1080993118353178778),(199,927776710764789782),(200,136904365744242),(202,15168397426),(204,126458267099183),(208,10469916705),(211,12281856078),(212,1058466873409642653),(213,12282282134),(216,1085496714423672977),(217,12416622746),(218,131956428103713),(230,122105197422654854925770786),(234,128654807089199),(236,100615649935474),(246,15703998511),(256,1040432681274671254),(258,1482909),(261,14765744242),(262,14429913271),(264,12617965722),(269,9150512902143968935968),(274,4766938221730504733202942062174230),(278,93462850895904),(280,120960977551517),(286,131953610080310),(292,7650795550),(297,71032915266509249379713071),(307,12684951709),(312,9150593966942228209728),(316,704545),(322,14942272545964605792262),(325,101716369662106),(326,100617461899414),(331,14698340522),(333,16106651695),(334,69823804830769668088520726),(335,71032915316054894205812850),(337,16644849778),(347,120410215088285),(365,14228750536),(377,927784407950295072),(385,1058466322915647630),(405,127008090284239),(408,113813212414094),(409,132504976359502),(412,19647073922272608892690454),(416,765697708895248445),(445,123709286916303),(467,120410819158130),(472,14430134386),(473,14698569842),(476,8892389116448727556303),(478,1040455772025569327),(493,1040449725315358862),(494,14161600663),(504,8302021240248908120221),(513,1121523315909517519),(523,132505781616673),(525,74961665939350005014446112),(555,1117005965138223182),(564,16174415905),(574,14430150809),(575,129208120270962),(578,15705333875),(582,1117015867252506713),(585,74961887327307085369761824),(610,8302025743848803926161),(649,121504424427580),(671,134154512908402),(672,117651435413527),(684,15703859230),(686,594273485251811979174529466399),(694,1117015867252736089),(696,72543149739887109530312736),(711,126458870415393),(713,4612194960922563051549),(723,15033401377),(725,986399382491603098),(757,136351656124446),(760,292759816382890001),(772,16106512414),(782,1085497268139065425),(843,1035907085977788447),(845,1040449725315268631),(848,127008023109787),(849,1085496717980852429),(852,963800558974787598),(854,596758131334310967687963967512),(856,5030631855493097532009655514169375),(912,8265123229802110042144),(916,1017933926604423282),(921,8634058069495463477280),(928,119311441690777),(938,123709622509772),(942,1058473471284658290),(950,123709622419609),(958,124259109585010),(982,1058459725644046478),(997,113259361976353),(1010,508942495779250208),(1023,1040440377856114857),(1029,8523382168583801094294),(1031,247715573772001294),(1051,16107814942),(1064,71032952232058840738758770),(1069,123709286916241),(1072,13824950319),(1083,128657893621807),(1085,123159933321309),(1088,563016481593032760),(1091,547234787217611054777789235344),(1099,136347294523422),(1101,1117021357562339383),(1102,1058466318552809536),(1103,563016481593065532),(1104,563016481592983602),(1105,4464575984431777832985),(1109,132505379938511),(1113,1116976274834137143),(1119,544971292731113504),(1138,14765744330),(1139,136351656902713),(1148,15435563055),(1171,134698295296056),(1172,986407080079597682),(1188,12282405017),(1211,391843406298734618),(1212,1085494518957400233),(1216,563003285842837578),(1228,8670983144970466771151),(1230,16108011567),(1234,117659959230487),(1235,1117015867520909405),(1245,1080943082922696719),(1247,111606604980306),(1254,563003285641371677),(1257,1121523315976560841),(1266,4169256924873861890073),(1271,1121520566325100658),(1276,391843406298734606),(1286,4612231017210325770269),(1289,1058472920589369458),(1292,562999986703556637),(1327,72544220164525770350887084),(1332,8523382166934332252302),(1337,129208119345182),(1340,1044962122311327951),(1348,1058466322848104590),(1352,123707272855606),(1353,1058466323519627468),(1361,1121523315238363340),(1382,128107668250740),(1389,292764214429425678),(1391,355810211233259542),(1394,15033565217),(1398,113253993013263),(1410,16174022720),(1436,9150130059342674067486),(1448,436884901741330463),(1452,1085496716705767622),(1508,4464630029828476837910),(1517,127001244287006),(1521,927840490828922958),(1522,15705358383),(1529,1008905284121591904),(1539,1117024661197946937),(1540,15705161775),(1542,15033630753),(1543,1035911484024561697),(1562,563013731606028348),(1569,129207314800791),(1570,15436726319),(1576,65892065542198983366279192),(1579,4464621008333423632416),(1582,16107814959),(1587,8855419025868774957083),(1594,127005942538409),(1599,3578961115064912044047),(1601,4612231007314721300512),(1608,4464548950739385712671),(1613,9150512902143969075257),(1615,75263491412736369298186390),(1630,3579060206901097914393),(1636,927827291655610446),(1659,436899193714614294),(1660,819738699360370702),(1695,945838393240854617),(1702,981897974974750798),(1716,15033663521),(1739,78617229123606),(1767,109407246106646),(1770,1121496924475957398),(1798,132503365943350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563521 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2f9200ec07f0d99 0x8e2005c0050016 0x12010c8b30376 0x3174002402395be) (w 0xb643080048053 0x16ac21781150a25 0x1cb402e82d1063e 0xaa40e682c48063)) (q (w 0x160c38e843b0af6 0x14018871b050a 0x115c39686830e3e 0x18942a080f90182) (w 0x3ec043808b0122 0x15fc016850b1936 0x1bc014800b000a 0x15fc62e402d800a))) (q (q (w 0x6e410d4031800a 0x1401680330062 0x12016c00500de 0x12016c02d1812) (w 0x2b6c3194035824a 0x1ac435486ff02a2 0xe600284ff0dfe 0xf6c010c02104e1)) (q (w 0xb400280a900f6 0xf5a01ec01f0016 0x10ec23183ed029e 0x1604000875b0b82) (w 0x1a34002802f0056 0x4c3a6839b012a 0x1bfc358807b025e 0xd1c24a800509fe)))) (q (q (q (w 0xb401c801f006a 0x33dc00140018016 0x1d843ca82570116 0x1dd435687050ea6) (w 0x220431b40038d22 0x9c445980fb0116 0xfa40018b590e82 0x2a4175832b0afe)) (q (w 0x2c01680010772 0x4ac54988868007 0xddc455806911ca 0xfc1818a89070a) (w 0x1aa2015c321015a 0x1a6c01e40038006 0xbe00f802d0016 0x142c1802b0041))) (q (q (w 0x8600f802d0016 0x1c143b08c910f29 0x1bd464187028057 0x32443a840358de6) (w 0x26fc1ad40398e86 0x5e012801f002e 0xe6c00b88bf134d 0x160c01580350072)) (q (w 0x4bc04a857f0042 0x1400181b9005e 0x2d42001c02d0002 0x21dc37e80179136) (w 0x25407d85050372 0x12142bf8163025e 0xc0008583000a 0x12000c00b005a))))) (q (q (q (q (w 0x8600080038c12 0x15fc33480dd0cd9 0x2c01683b90b06 0x1592015c0210002) (w 0xfa444b86790bd6 0xb4005832b0afe 0x19e2016c0210002 0x19ec3368c830afe)) (q (w 0x19ac01686690042 0x842c180010056 0x600280010ab2 0x14010c50b0d71) (w 0x144002402b8002 0x15fc00e402d8002 0x1afc0b4832b025e 0x1af46418e0c803b))) (q (q (w 0x4bc36786bf003a 0x762c181690656 0x74017c5050d8d 0x2c000802b005a) (w 0x93c1064001800a 0x7606782108017 0x26c24f80710319 0x15cc0a383e507c6)) (q (w 0x6ac10680271baa 0x31d2013c0f5013a 0x26c0a3402b84da 0x93407881b302aa) (w 0xe5c405402d848e 0xe601681f51142 0x15ea01ec50b0009 0x3ea01fc54b0552)))) (q (q (q (w 0x2c17940438372 0xb0c14c82108017 0x1437780430182 0x10e000803d01ee) (w 0xe639680390e55 0x6c41a08cc9113d 0x5fc1468be30136 0x1cb4377808d0c4a)) (q (w 0x9ac3124045810e 0x6c40448201028e 0x3140e680db050a 0x16c6a6871b007e) (w 0x114097802d0072 0x1cac341871f0182 0x74430080870e5a 0x3e2016c6ef000a))) (q (q (w 0xb6002802d0372 0x30c10081110421 0x273416280db049e 0x1bbc005871907de) (w 0x72005c72d0e56 0x283416180db0532 0x21c016800b0e36 0xc439586ef0086)) (q (w 0x4014803d0e5a 0xf419980051812 0x2e0028c450052 0x2e005806f0009) (w 0x76000857f004d 0x842013c1990009 0x10840608c6704ce 0x1d3421d873b0736)))))) (q (q (q (q (q (w 0x1e3c2c0875b0026 0x1427f814b003a 0x4e2bf80010056 0x14009857f1339) (w 0x1407a81d48027 0x1a840d9827a803b 0xae07a87ff041a 0x13fc00980530b09)) (q (w 0x1d04015402d800a 0x4c175832b16b2 0x9c0058001005a 0x151456640278002) (w 0x1e1c3c48a790656 0x2c013848517ca 0x9e00285050026 0x310c0d5828b048d))) (q (q (w 0x3d414b809b0146 0x51c04d822c8057 0x50c4a4824f04d6 0x269c23180df0e06) (w 0x1428480130ebe 0x2c015802d0b06 0xd438240318002 0x5cc30e8466806b)) (q (w 0x12e44bc824509a2 0x3c4088814702aa 0x21ec0678211040a 0x160c246876108c6) (w 0x93c0a1403981ea 0x151461a82c1017a 0x84406780da807b 0xf601e8299055a)))) (q (q (q (w 0x21c04b8bc90c55 0x4440a381550356 0x193406782050422 0xf43a1839b1432) (w 0x160c09780350072 0xb4009802b0062 0xec0058001004e 0xb400285090026)) (q (w 0x28c00e40318002 0x320c2c18876803b 0x1ce43c4801d0e96 0xb401380310f0e) (w 0x400280130a0a 0x1592001c0030027 0x2d641f487410262 0x7633c82eb0656))) (q (q (w 0x19a4641802b0cd5 0x19ec44b866d003a 0xc2bf85830cf2 0x2c00080130cc6) (w 0x60098005006e 0x400280130ab1 0x428580c68003 0x35a2001c0050052)) (q (w 0x19c000400b856e 0x40da80048027 0x1427f8052803b 0xb9c250401d803a) (w 0xc6c242800b096e 0xc23481190026 0x2e0008d69003a 0x133c25c81ef0a4d))))) (q (q (q (q (w 0x6c410283bd17e6 0xc544c0838506b2 0x105c1cd838506b2 0x13c2d38dcf04f2) (w 0x35a4002804b012a 0x105c1cd800308d2 0x413c801d0016 0x6c44a481468007)) (q (w 0x5fc0278c0d1ad2 0x11a400280030017 0xe0008c0d003a 0x1400185090035) (w 0x742c18001003a 0xfbc2f58b388007 0x9e400e857f0cf2 0x2c001866d0002))) (q (q (w 0x46068ae5000a 0xc0028037003a 0x42c1801c8003 0x1423f829c8003) (w 0x1572001c12f0002 0x11fc151400b8fca 0x21c06081d88027 0x69c0028adf01f2)) (q (w 0x69c00280330002 0x32f4310401b8002 0x4ba00ec6f50dde 0x95c35c400b8016) (w 0x7400580230c4a 0x26940978a73000a 0x15fc60680010032 0x760c780048017)))) (q (q (q (w 0x2694005856d0005 0x45a001c0010032 0x29cc002801d0046 0x284c262400b8002) (w 0x30c22581a90e52 0x11fc07f81a10212 0x2a00ec0010242 0x1604473801d0b06)) (q (w 0x400c89a50006 0x8e62280048007 0x142c0d340038006 0xa60008005004f) (w 0xe0028c090006 0xae000847f0329 0x51c16884bd10a1 0x11fc0c8809b14be))) (q (q (w 0x4a016c47f053e 0x3b41ae40138002 0xa6c002403186b6 0x1bec45187028067) (w 0x1e201bc6210d6a 0x188435a86f50116 0xbac1a381a70cc6 0x4001832b07d2)) (q (w 0x2b6c628862a8073 0x2a8c03e840300aa 0xfa403d801f0002 0xd1c0d387210656) (w 0x4551807d0806 0x197a01dc32b07d2 0x33e401d861913ca 0x1403d80a5003e))))))) (q (q (q (q (q (q (w 0x40018347034e 0x13fc19c86328077 0x14539803300a2 0xd1c0d3803b134a) (w 0x140a580010006 0xce4363403b8afe 0x1a01ec5050c62 0xcc201dc57f0076)) (q (w 0xbac01c87551b2e 0x69c35a808b0656 0x198c3108001068e 0x89458240398006) (w 0x141427f86fd0dfe 0x1c0c0028039025e 0x69c35a808b0076 0x18840008003068e))) (q (q (w 0xe600288f90cc6 0x2841de877d0081 0x41a381a7000a 0x514407403f8d46) (w 0x94c17586310d8e 0x14140008347034e 0x11fc01f4041800a 0x1ac402089a5007a)) (q (w 0x69c01d800509fe 0x401c8003068e 0xec2828bda8077 0xce201dc001000a) (w 0x1424362862f0116 0x69c01d8039000a 0xe60008003068e 0xee00082490009)))) (q (q (q (w 0x740f640398072 0xdc01c8c0d000a 0xd1c0d38279000a 0x30342c080010006) (w 0x141431840378072 0x42c6068005003a 0x303a00ec039006e 0x9e4002801d029a)) (q (w 0x30342c088e70096 0xc1a381a70072 0x1412480370002 0x15c400240038002) (w 0xde22781a8803b 0x4007802b0045 0xe600686fa8057 0x27ba00cc0010031))) (q (q (w 0xb6c1de8c9f07ba 0x2d443d68123049e 0x7c0dc89bb18ce 0x1427f89f912ee) (w 0x274c0978a730006 0x423f8019005a 0xa6c05d8001047a 0x26740158001000a)) (q (w 0x13fc052402d800a 0x1201ec001000a 0x1ac4005404189fe 0x1043648c07012a) (w 0x14019803d025e 0x2e0008a73005a 0x1a004cc570011 0x6c41b40078016))))) (q (q (q (q (w 0x400381a7068e 0x106a005c57f000f 0x64097809515be 0x84005802b000a) (w 0x423f803f000a 0x6e0118019800e 0x7c1c2847d0061 0xc2f880fb0c16)) (q (w 0x249a010c0050a12 0x2841d8853f1a7e 0x1d5c12c8021010e 0x400285090efe) (w 0x1c0028039002a 0x1e00d800b0032 0x1c097800d0925 0xec005802b0032))) (q (q (w 0x1e0008005004e 0x2600280090039 0xc00084051251 0x2bb435a86a9001b) (w 0x266200ac005000e 0x54181837b074e 0x560038001113a 0x2a42004c5830011)) (q (w 0x1b3c008863f0b26 0x4bc00780050012 0x1c0008015001a 0x23c00240098016) (w 0x1c00485830002 0x9c00080050492 0x212003c001000a 0x15fc003800509fe)))) (q (q (q (w 0x14242c740098026 0x2600380050012 0x1d743e585070d2d 0xfc418482ff10b6) (w 0x17c3b6832105b6 0x112c06180370462 0x684001800901fe 0x140478001000e)) (q (w 0x92400080090b06 0x12003c001000a 0x26003857f0296 0x141443b81b9002d) (w 0x3022005c09501f6 0x1d02006c005000e 0x4006832b00fa 0x7b400240038006))) (q (q (w 0xecc06c820a801f 0x43098a690142 0x96463f80048003 0x34007800110ee) (w 0x25407d801f004a 0x1c0028003025e 0x1c002802f0012 0x21dc28287328003)) (q (w 0x14006832b07d2 0xd2001c0070002 0x14001812f0016 0xbc00380010012) (w 0x12000c007000a 0xec000800717ca 0x1c002804f0052 0x142c1814a8003)))))) (w 0x1000e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h55 h59 h67 h69 h73 h79 h95 h96 h126 h128 h136
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2563521 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u73 Z1264 73),Z2254,Z3906⟩,⟨(R u73 Z492 73),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2537 u81 81) u97 97),(R Z3987 u96 96)⟩,⟨Z778,(R u98 Z1827 98),(R u63 (R u55 Z2817 55) 63),(R Z4076 u96 96)⟩,⟨Z1023,Z2045,(R u128 (R u127 Z3296 127) 128),(R Z4157 u126 126)⟩⟩,⟨⟨Z302,(R u82 Z1323 82),(R (R (R Z2299 u47 47) u61 61) u173 173),(R Z3925 u96 96)⟩,⟨(R Z588 u140 140),Z1504,(R (R Z2641 u119 119) u123 123),Z4025⟩,⟨Z797,Z1892,(R u128 Z2903 128),Z4107⟩,⟨(R u82 Z1108 82),Z2091,Z3495,(R u82 Z1108 82)⟩⟩,⟨⟨Z380,Z1375,Z2341,Z3945⟩,⟨Z618,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2695,Z4042⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),(R (R Z2964 u123 123) u125 125),(R Z4123 u126 126)⟩,⟨Z1167,(R u98 Z2154 98),Z3644,Z1167⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1411,(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3965 u79 79)⟩,⟨Z707,Z1763,(R (R Z2752 u119 119) u125 125),Z4059⟩,⟨(R u18 Z971 18),Z2011,(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4140 u126 126)⟩,⟨Z1205,(R Z2218 u111 111),Z3820,Z1205⟩⟩⟩,⟨⟨⟨Z184,(R u73 Z1271 73),Z2258,Z3911⟩,⟨Z517,Z1479,(R u34 (R u18 Z2557 18) 34),Z4005⟩,⟨Z782,(R u98 Z1837 98),(R u63 (R u55 Z2824 55) 63),Z4081⟩,⟨Z1053,Z2053,Z3318,(R Z4161 u126 126)⟩⟩,⟨⟨Z310,(R u82 Z1331 82),Z2311,Z3930⟩,⟨Z598,Z1513,(R (R Z2646 u119 119) u123 123),Z4029⟩,⟨Z821,Z1905,Z2912,Z4111⟩,⟨(R u82 Z1115 82),(R u73 Z2097 73),Z3525,(R u82 Z1115 82)⟩⟩,⟨⟨Z385,(R Z1391 u123 123),Z2357,Z3950⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),(R u55 Z2701 55),Z4046⟩,⟨Z917,(R u55 Z1961 55),Z2971,Z4127⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),Z3670,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1424,(R u128 Z2473 128),(R Z3970 u79 79)⟩,⟨Z718,Z1780,Z2776,Z4063⟩,⟨(R u18 Z985 18),Z2020,(R u128 Z3109 128),Z4144⟩,⟨Z1215,Z2223,Z3825,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u73 Z1280 73),Z2267,Z3915⟩,⟨Z529,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),(R Z4015 u126 126)⟩,⟨Z786,(R u98 Z1841 98),(R u55 Z2863 55),Z4093⟩,⟨(R (R Z1072 u69 69) u81 81),Z2058,Z3327,Z4165⟩⟩,⟨⟨Z318,Z1341,(R Z2327 u125 125),Z3935⟩,⟨Z607,Z1534,Z2656,(R Z4033 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4115⟩,⟨Z1126,(R u73 Z2106 73),Z3560,Z1126⟩⟩,⟨⟨Z395,Z1395,Z2368,Z3955⟩,⟨(R u73 Z651 73),(R u98 Z1735 98),Z2733,(R Z4050 u96 96)⟩,⟨Z948,(R u55 Z1977 55),Z2994,Z4131⟩,⟨Z1190,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3765,Z1190⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1436,(R u128 Z2481 128),(R Z3975 u79 79)⟩,⟨Z722,(R (R Z1796 u67 67) u97 97),Z2795,(R Z4068 u96 96)⟩,⟨(R u82 Z1000 82),Z2031,(R u128 Z3115 128),Z4149⟩,⟨(R Z1230 u96 96),Z2230,Z3868,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨Z288,(R u18 Z1293 18),Z2275,(R Z3919 u79 79)⟩,⟨(R u73 Z542 73),Z1500,Z2623,Z4020⟩,⟨Z793,Z1875,(R u128 Z2896 128),Z4103⟩,⟨(R u18 Z1089 18),Z2070,Z3488,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2331,(R Z3939 u126 126)⟩,⟨Z614,(R (R Z1552 u96 96) u126 126),Z2680,Z4038⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),Z2958,Z4119⟩,⟨(R u55 Z1139 55),(R u98 Z2145 98),Z3635,(R u55 Z1139 55)⟩⟩,⟨⟨Z401,Z1401,(R Z2379 u126 126),Z3959⟩,⟨Z671,(R u98 Z1740 98),(R (R Z2748 u119 119) u125 125),Z4055⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2005 u111 111) u119 119),(R Z3016 u126 126),Z4136⟩,⟨Z1197,Z2198,Z3794,Z1197⟩⟩,⟨⟨(R u73 Z486 73),(R Z1445 u96 96),Z2511,(R Z3979 u79 79)⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u34 Z1810 34),(R u63 (R u55 Z2808 55) 63),(R Z4072 u96 96)⟩,⟨(R u82 Z1010 82),Z2041,(R (R (R Z3199 u61 61) u64 64) u190 190),Z4153⟩,⟨Z1242,Z2242,Z3900,Z1242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1265,Z2255,Z3907⟩,⟨Z497,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2538 u81 81) u97 97),Z3993⟩,⟨Z779,(R u98 Z1828 98),(R u63 (R u55 Z2820 55) 63),(R Z4077 u96 96)⟩,⟨Z1038,Z2046,(R u128 (R u127 Z3298 127) 128),Z4158⟩⟩,⟨⟨Z305,(R u82 Z1325 82),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3926⟩,⟨(R Z590 u140 140),Z1507,(R (R Z2642 u119 119) u123 123),Z4026⟩,⟨Z814,(R (R Z1900 u69 69) u97 97),Z2904,Z4108⟩,⟨(R u82 Z1109 82),Z2093,Z3496,(R u82 Z1109 82)⟩⟩,⟨⟨Z382,(R Z1388 u95 95),Z2343,(R Z3946 u96 96)⟩,⟨Z621,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2697,Z4043⟩,⟨(R u82 Z912 82),(R u98 Z1950 98),Z2965,Z4124⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3661,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1412,(R (R (R Z2458 u47 47) u64 64) u176 176),(R (R Z3966 u79 79) u96 96)⟩,⟨Z713,Z1769,Z2753,Z4060⟩,⟨(R u18 Z972 18),Z2013,(R (R (R Z3093 u59 59) u64 64) u188 188),Z4141⟩,⟨Z1211,(R (R Z2219 u111 111) u123 123),Z3821,Z1211⟩⟩⟩,⟨⟨⟨Z185,(R u73 Z1273 73),Z2259,Z3912⟩,⟨Z518,Z1481,(R u34 (R u18 Z2560 18) 34),Z4007⟩,⟨Z783,(R u98 Z1838 98),(R u63 (R u55 Z2826 55) 63),Z4083⟩,⟨Z1058,Z2055,Z3319,Z4162⟩⟩,⟨⟨Z314,(R u82 Z1332 82),(R (R Z2323 u111 111) u125 125),Z3931⟩,⟨Z599,Z1515,Z2647,Z4030⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z1906 34),Z2922,Z4112⟩,⟨(R u82 Z1119 82),(R u73 Z2100 73),Z3546,(R u82 Z1119 82)⟩⟩,⟨⟨Z386,(R (R Z1392 u95 95) u123 123),Z2359,Z3951⟩,⟨Z633,(R u34 (R u1 Z1668 1) 34),(R u55 Z2703 55),Z4047⟩,⟨Z926,(R u55 Z1964 55),Z2972,Z4128⟩,⟨Z1182,(R u98 Z2163 98),Z3691,Z1182⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1428,(R u128 Z2475 128),(R Z3971 u79 79)⟩,⟨Z719,Z1789,Z2782,(R Z4064 u126 126)⟩,⟨(R u82 Z997 82),Z2025,(R u128 Z3110 128),Z4145⟩,⟨Z1218,Z2224,Z3848,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z1283 u81 81),Z2268,Z3916⟩,⟨Z530,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z4017⟩,⟨Z787,Z1850,(R u55 Z2866 55),Z4095⟩,⟨(R (R Z1074 u69 69) u81 81),Z2059,Z3328,(R Z4166 u126 126)⟩⟩,⟨⟨Z320,Z1344,(R (R Z2328 u111 111) u125 125),Z3936⟩,⟨Z611,(R (R Z1548 u96 96) u126 126),Z2670,Z4034⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1936 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4116⟩,⟨Z1129,(R u73 Z2109 73),Z3613,Z1129⟩⟩,⟨⟨Z398,Z1398,Z2370,Z3956⟩,⟨Z654,(R u98 Z1736 98),Z2736,Z4051⟩,⟨Z950,Z1985,Z2995,(R Z4132 u126 126)⟩,⟨Z1191,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3769,Z1191⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1440,(R Z2483 u111 111),(R Z3976 u79 79)⟩,⟨Z723,(R (R Z1798 u67 67) u97 97),(R Z2801 u126 126),(R Z4069 u96 96)⟩,⟨(R u82 Z1007 82),Z2034,(R u128 Z3116 128),Z4150⟩,⟨(R Z1234 u96 96),Z2233,Z3895,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u18 Z1297 18),Z2276,Z3922⟩,⟨Z548,Z1501,Z2624,Z4022⟩,⟨Z794,Z1880,(R u128 Z2899 128),Z4104⟩,⟨(R u18 Z1094 18),Z2076,Z3489,(R u18 Z1094 18)⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2332,(R Z3940 u79 79)⟩,⟨Z615,Z1617,Z2681,Z4039⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125),Z4120⟩,⟨(R u55 Z1148 55),(R u98 Z2148 98),Z3637,(R u55 Z1148 55)⟩⟩,⟨⟨Z403,Z1403,(R Z2380 u126 126),(R Z3960 u126 126)⟩,⟨Z674,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2749 u119 119),Z4056⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),(R Z3017 u126 126),Z4137⟩,⟨Z1199,Z2205,Z3799,Z1199⟩⟩,⟨⟨(R u73 Z488 73),(R Z1446 u96 96),Z2512,(R (R Z3980 u79 79) u126 126)⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u34 Z1811 34),(R u63 (R u55 Z2811 55) 63),(R Z4073 u96 96)⟩,⟨(R u82 Z1011 82),Z2042,(R (R (R Z3200 u61 61) u64 64) u190 190),Z4154⟩,⟨Z1248,Z2250,Z3901,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u73 Z1267 73),Z2256,Z3908⟩,⟨Z498,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z2539 u81 81) u97 97),Z3995⟩,⟨Z780,(R u98 Z1829 98),(R u63 (R u55 Z2821 55) 63),(R (R Z4078 u96 96) u126 126)⟩,⟨Z1046,Z2047,(R u128 (R (R Z3316 u96 96) u126 126) 128),Z4159⟩⟩,⟨⟨Z308,(R u82 Z1328 82),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3928⟩,⟨Z594,Z1509,(R Z2644 u123 123),Z4027⟩,⟨Z816,(R (R Z1901 u69 69) u97 97),(R u128 Z2905 128),Z4109⟩,⟨(R u82 Z1113 82),(R u73 Z2094 73),Z3498,(R u82 Z1113 82)⟩⟩,⟨⟨Z383,(R (R Z1389 u95 95) u123 123),Z2345,Z3947⟩,⟨Z622,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2699,Z4044⟩,⟨(R u82 Z914 82),Z1955,Z2966,Z4125⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2158 98),Z3663,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1413,(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z3967 u79 79)⟩,⟨Z715,Z1777,Z2755,Z4061⟩,⟨(R u18 Z981 18),Z2016,(R (R (R Z3094 u59 59) u64 64) u188 188),Z4142⟩,⟨Z1212,(R (R Z2221 u111 111) u123 123),Z3823,Z1212⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1274,Z2262,Z3913⟩,⟨Z519,Z1490,(R u98 (R u82 Z2577 82) 98),Z4009⟩,⟨Z784,(R u98 Z1839 98),(R u55 Z2829 55),Z4085⟩,⟨Z1064,Z2056,Z3324,Z4163⟩⟩,⟨⟨Z315,(R u82 Z1334 82),(R (R Z2325 u111 111) u125 125),Z3933⟩,⟨Z600,Z1516,Z2652,Z4031⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 Z1916 34),(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4113 u126 126)⟩,⟨(R u82 Z1120 82),Z2102,Z3553,(R u82 Z1120 82)⟩⟩,⟨⟨Z387,(R (R Z1393 u95 95) u123 123),Z2362,Z3952⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),(R u55 Z2704 55),Z4048⟩,⟨Z935,(R u55 Z1968 55),Z2978,Z4129⟩,⟨Z1184,Z2166,Z3697,Z1184⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1429,(R u128 Z2478 128),(R Z3972 u79 79)⟩,⟨Z720,(R (R Z1794 u67 67) u97 97),Z2783,(R Z4065 u96 96)⟩,⟨(R u82 Z998 82),Z2028,Z3112,Z4146⟩,⟨Z1224,Z2228,Z3854,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1288,Z2269,(R Z3917 u126 126)⟩,⟨Z531,(R (R Z1497 u95 95) u125 125),Z2594,Z4018⟩,⟨Z789,Z1852,(R u55 Z2869 55),Z4099⟩,⟨Z1076,Z2063,Z3412,(R Z4167 u126 126)⟩⟩,⟨⟨Z336,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2329,Z3937⟩,⟨Z612,(R (R Z1549 u96 96) u126 126),Z2678,(R Z4035 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1937 98),Z2946,Z4117⟩,⟨(R u55 Z1133 55),(R Z2111 u97 97),Z3632,(R u55 Z1133 55)⟩⟩,⟨⟨Z399,Z1399,(R Z2376 u126 126),Z3957⟩,⟨(R u73 Z663 73),(R u98 Z1737 98),Z2745,Z4053⟩,⟨Z952,Z1988,Z3001,Z4134⟩,⟨Z1192,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3773,Z1192⟩⟩,⟨⟨(R u73 Z455 73),(R Z1442 u96 96),Z2488,(R Z3977 u79 79)⟩,⟨Z735,Z1799,(R Z2804 u126 126),(R Z4070 u96 96)⟩,⟨(R u82 Z1008 82),Z2039,(R Z3121 u123 123),(R Z4151 u126 126)⟩,⟨Z1235,Z2235,Z3896,Z1235⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R u82 Z1316 82),Z2283,Z3923⟩,⟨(R u73 Z554 73),Z1502,Z2630,Z4023⟩,⟨Z795,Z1881,(R u128 Z2900 128),Z4105⟩,⟨(R u82 Z1103 82),(R Z2086 u9 9),Z3491,(R u82 Z1103 82)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z1369,Z2333,Z3943⟩,⟨Z616,Z1618,Z2682,Z4040⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),(R (R Z2960 u123 123) u125 125),Z4121⟩,⟨Z1158,(R u98 Z2151 98),Z3639,Z1158⟩⟩,⟨⟨Z404,Z1404,(R Z2381 u126 126),(R Z3963 u79 79)⟩,⟨Z703,Z1746,(R (R Z2750 u119 119) u125 125),Z4057⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2009 u111 111) u119 119),Z3071,Z4138⟩,⟨Z1200,Z2211,Z3813,Z1200⟩⟩,⟨⟨(R u73 Z489 73),Z1447,Z2513,Z3983⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u34 Z1815 34),(R u63 (R u55 Z2814 55) 63),(R Z4074 u96 96)⟩,⟨(R u82 Z1012 82),Z2043,(R (R (R Z3201 u61 61) u64 64) u190 190),Z4155⟩,⟨(R Z1260 u9 9),Z2252,Z3902,(R Z1260 u9 9)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1268,Z2257,Z3909⟩,⟨Z512,Z1478,(R u34 (R u18 Z2551 18) 34),Z3997⟩,⟨Z781,(R u98 Z1836 98),(R u63 (R u55 Z2823 55) 63),Z4079⟩,⟨Z1051,Z2052,Z3317,Z4160⟩⟩,⟨⟨Z309,(R u82 Z1329 82),Z2307,Z3929⟩,⟨Z596,Z1510,(R (R Z2645 u119 119) u123 123),Z4028⟩,⟨Z818,(R (R Z1903 u69 69) u97 97),(R Z2908 u119 119),Z4110⟩,⟨(R u82 Z1114 82),Z2096,Z3521,(R u82 Z1114 82)⟩⟩,⟨⟨Z384,(R (R Z1390 u95 95) u123 123),Z2356,Z3949⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),Z2700,Z4045⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1958,Z2969,Z4126⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),Z3665,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1423,(R (R (R Z2460 u47 47) u64 64) u176 176),(R Z3969 u79 79)⟩,⟨Z717,Z1778,Z2762,Z4062⟩,⟨(R u18 Z983 18),Z2019,(R (R (R Z3096 u59 59) u64 64) u188 188),Z4143⟩,⟨Z1214,(R (R Z2222 u111 111) u123 123),Z3824,Z1214⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u73 Z1277 73),Z2265,Z3914⟩,⟨Z522,(R Z1494 u95 95),(R u98 (R u82 Z2583 82) 98),Z4013⟩,⟨Z785,(R u98 Z1840 98),Z2859,Z4091⟩,⟨(R (R Z1070 u69 69) u81 81),Z2057,Z3325,(R Z4164 u126 126)⟩⟩,⟨⟨Z317,Z1337,(R (R Z2326 u111 111) u125 125),Z3934⟩,⟨Z606,Z1532,Z2655,Z4032⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1917 34),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4114⟩,⟨(R u82 Z1121 82),(R u73 Z2103 73),Z3559,(R u82 Z1121 82)⟩⟩,⟨⟨Z392,Z1394,Z2364,Z3954⟩,⟨(R u73 Z650 73),(R u34 (R Z1729 u2 2) 34),Z2732,(R Z4049 u126 126)⟩,⟨Z940,(R u55 Z1974 55),Z2990,Z4130⟩,⟨Z1187,Z2170,Z3756,Z1187⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1430,(R u128 Z2480 128),(R Z3974 u79 79)⟩,⟨Z721,(R (R Z1795 u67 67) u97 97),Z2789,(R Z4067 u96 96)⟩,⟨(R u82 Z999 82),Z2029,(R u128 Z3114 128),Z4148⟩,⟨Z1227,Z2229,Z3866,Z1227⟩⟩⟩,⟨⟨⟨Z287,(R u18 Z1290 18),Z2270,Z3918⟩,⟨(R u73 Z541 73),(R (R Z1499 u95 95) u125 125),(R u55 Z2595 55),(R Z4019 u96 96)⟩,⟨Z791,Z1866,Z2872,(R Z4101 u126 126)⟩,⟨(R u18 Z1077 18),Z2064,Z3417,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2330,Z3938⟩,⟨Z613,(R (R Z1550 u96 96) u126 126),Z2679,Z4036⟩,⟨(R u18 Z891 18),(R u98 Z1938 98),Z2948,Z4118⟩,⟨(R u55 Z1136 55),(R u34 Z2137 34),Z3633,(R u55 Z1136 55)⟩⟩,⟨⟨Z400,Z1400,(R Z2378 u126 126),Z3958⟩,⟨(R (R Z668 u69 69) u79 79),(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z4054⟩,⟨Z961,Z1997,(R Z3013 u126 126),Z4135⟩,⟨Z1196,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3774,Z1196⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z1443 u96 96),Z2499,(R Z3978 u79 79)⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u34 Z1800 34),(R Z2805 u126 126),(R Z4071 u96 96)⟩,⟨(R u82 Z1009 82),Z2040,(R (R (R Z3198 u61 61) u64 64) u190 190),(R Z4152 u126 126)⟩,⟨Z1239,Z2240,(R Z3897 u79 79),Z1239⟩⟩⟩,⟨⟨⟨Z300,(R u82 Z1319 82),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3924⟩,⟨Z565,Z1503,Z2636,Z4024⟩,⟨Z796,Z1886,(R u128 Z2902 128),Z4106⟩,⟨(R u82 Z1107 82),(R Z2089 u9 9),Z3493,(R u82 Z1107 82)⟩⟩,⟨⟨Z353,Z1370,Z2339,Z3944⟩,⟨Z617,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2692,Z4041⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125),Z4122⟩,⟨Z1161,(R u98 Z2152 98),Z3641,Z1161⟩⟩,⟨⟨Z405,Z1407,Z2435,(R Z3964 u79 79)⟩,⟨Z706,Z1751,(R Z2751 u125 125),Z4058⟩,⟨Z970,(R (R Z2010 u111 111) u119 119),Z3087,Z4139⟩,⟨Z1202,(R (R Z2217 u111 111) u123 123),Z3816,Z1202⟩⟩,⟨⟨(R u73 Z491 73),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2525,Z3985⟩,⟨Z777,(R u98 Z1826 98),(R u63 (R u55 Z2815 55) 63),(R Z4075 u96 96)⟩,⟨Z1021,Z2044,(R u128 (R u127 Z3295 127) 128),Z4156⟩,⟨Z1262,Z2253,(R Z3903 u96 96),Z1262⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
