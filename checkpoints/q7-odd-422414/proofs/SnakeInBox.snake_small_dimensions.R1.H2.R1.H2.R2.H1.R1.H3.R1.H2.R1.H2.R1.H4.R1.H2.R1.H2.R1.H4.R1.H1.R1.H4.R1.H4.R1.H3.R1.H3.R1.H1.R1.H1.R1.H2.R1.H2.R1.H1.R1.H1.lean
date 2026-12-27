import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2577435 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12685058227) (lf 138553297895628) (lf 102265050841116)) (node (lf 13892968591) (lf 139100906021037) (lf 139104396091565) (lf 868406)) (node (lf 1253521) (lf 5973286983) (lf 7986798647) (lf 14362083414)) (node (lf 4094009387) (lf 102158438002440724053245970) (lf 3309867) (lf 4094009387))) (node (node (lf 11208351879) (lf 35737953558581) (lf 63229100089443) (lf 11678277678)) (node (lf 14161436819) (lf 4228341807) (lf 110620845065368920025317422) (lf 133053390143546)) (node (lf 1417379) (lf 113813212455051) (lf 136904768684216) (lf 827488)) (node (lf 4058562945234340462606) (lf 16443449557) (lf 3285391) (lf 4058562945234340462606))) (node (node (lf 11476885643) (lf 136901614182553) (lf 128108608413863) (lf 16241680498)) (node (lf 14429659287) (lf 1630403) (lf 531488535422451762) (lf 138551351017536)) (node (lf 127005338443943) (lf 4058707078566841499662) (lf 16980353213) (lf 16912449637)) (node (lf 106114751783085) (lf 1777753) (lf 9664413712) (lf 106114751783085))) (node (node (lf 43431850270727) (lf 12550758555) (lf 136905372803241) (lf 11677810734)) (node (lf 10537361547) (lf 56630687948871) (lf 136905641320629) (lf 16241942642)) (node (lf 58827026571307) (lf 62127843434513) (lf 8658067569) (lf 138555109113976)) (node (lf 1466419) (lf 977398781112287384) (lf 10201096216) (lf 1466419)))) (node (node (node (lf 1597575) (lf 16443187381) (lf 6510338139) (lf 113260167282716)) (node (lf 14026940559) (lf 139101174472877) (lf 1080994217999302828) (lf 16912449590)) (node (lf 12953297049) (lf 14564270279) (lf 70926621122617) (lf 131955757547606)) (node (lf 12684992683) (lf 1089988771796639938) (lf 3260741) (lf 12684992683))) (node (node (lf 13356032135) (lf 66524816023607) (lf 958565) (lf 12885426211)) (node (lf 117110136348821) (lf 576496490592567352) (lf 62129722499121) (lf 13087801408)) (node (lf 1876137) (lf 14027432139) (lf 1990843) (lf 16107044960)) (node (lf 96218744414351) (lf 48934106587159) (lf 83572547584016) (lf 96218744414351))) (node (node (lf 15944059559947) (lf 1116994424494424216) (lf 1044962122311188646) (lf 11677384750)) (node (lf 963853893275631750) (lf 11953940565911115726914) (lf 16443662547) (lf 14362894422)) (node (lf 1035920284480454790) (lf 114912858300559) (lf 1056887) (lf 133056342933606)) (node (lf 132503030849705) (lf 53332287348761) (lf 126453501706256) (lf 132503030849705))) (node (node (lf 9731956875) (lf 35738222026797) (lf 61030211084387) (lf 138550143057966)) (node (lf 837755303000948874) (lf 98531217821732469624815622) (lf 139104664330421) (lf 16913031292)) (node (lf 58827831861259) (lf 62128917192721) (lf 8658034785) (lf 58827831861259)) (node (lf 102816485367955) (lf 423388948615282714) (lf 10201284632) (lf 102816485367955)))) (node (node (node (lf 1335443) (lf 9002857885867424759956) (lf 6376087631) (lf 15369207836)) (node (lf 5570256915) (lf 9298023808194401697964) (lf 7584211023) (lf 113262180548666)) (node (lf 352291) (lf 15638143177) (lf 4722911483302723125304) (lf 786522)) (node (lf 15906250925) (lf 1744981) (lf 3342667) (lf 15906250925))) (node (node (lf 900812294652559497) (lf 35737953443865) (lf 2007269) (lf 14362632278)) (node (lf 954862087519248530) (lf 12953559217) (lf 132506789224625) (lf 12885688384)) (node (lf 1026919682631073954) (lf 14832771277) (lf 576529479565672508) (lf 15435874405)) (node (lf 96768768655502) (lf 4353854987594686316566) (lf 95667175669776) (lf 96768768655502))) (node (node (lf 112711552966797) (lf 279256166205636650) (lf 66528037642343) (lf 13087653934)) (node (lf 12416393367) (lf 1745097) (lf 1099011914909499570) (lf 1597536)) (node (lf 11879653543) (lf 114363102478478) (lf 974959) (lf 16241279082)) (node (lf 132504104607917) (lf 66526963769369) (lf 136349106503696) (lf 132504104607917))) (node (node (lf 13892722831) (lf 68723570860061) (lf 495455339820105770) (lf 1597494)) (node (lf 8117414155484147122316) (lf 127008023109831) (lf 8121147507) (lf 15369617486)) (node (lf 96218878664843) (lf 132505178595473) (lf 8657838145) (lf 96218878664843)) (node (lf 1089973376486105250) (lf 53332555817045) (lf 10201415704) (lf 1089973376486105250)))) (node (node (node (lf 4764852231) (lf 4353710855362368126998) (lf 576514084926357584) (lf 133051376877596)) (node (lf 12013723795) (lf 4362592315) (lf 7449960495) (lf 15369453626)) (node (lf 1466531) (lf 58829174317131) (lf 136904835801273) (lf 16107044954)) (node (lf 26941189349391) (lf 14832804051) (lf 3178861) (lf 26941189349391))) (node (node (lf 13624254603) (lf 136901614280857) (lf 4353927054535982366758) (lf 1876131)) (node (lf 47832447000599) (lf 581699) (lf 132506722107568) (lf 12885770304)) (node (lf 30239724199943) (lf 8707854109071898132620) (lf 16980549853) (lf 16108003440)) (node (lf 62126769446959) (lf 118761685926086) (lf 9664225296) (lf 62126769446959))) (node (node (lf 1171471) (lf 12685107379) (lf 132506789404841) (lf 11677728814)) (node (lf 7969822186296669536392) (lf 1876181) (lf 112434528969722038816768052) (lf 868419)) (node (lf 15637815465) (lf 53331750412365) (lf 909375) (lf 136355548954736)) (node (lf 132504104607889) (lf 136903762043033) (lf 95667712540696) (lf 132504104607889))) (node (node (lf 113811198697611) (lf 106115557187741) (lf 68727060930667) (lf 786486)) (node (lf 10335993998) (lf 7896134315035445444742) (lf 7986896999) (lf 133054732320846)) (node (lf 783720904639398026) (lf 1080978823225868432) (lf 3326211) (lf 783720904639398026)) (node (lf 7852171315) (lf 68725718605853) (lf 138548666662936) (lf 7852171315))))) (node (node (node (node (lf 1138823) (lf 16443154611) (lf 121510263619740) (lf 105563585773596)) (node (lf 7600842263877932630150) (lf 106115557138589) (lf 132507057627309) (lf 16107044918)) (node (lf 1581209) (lf 5973352521) (lf 7986667575) (lf 15369683030)) (node (lf 3020251149) (lf 133605092925651) (lf 3326251) (lf 3020251149))) (node (node (lf 13355835527) (lf 31339772813337) (lf 1035953273856082082) (lf 442403)) (node (lf 7748434236364146507923) (lf 4228309039) (lf 1974385) (lf 136351925076026)) (node (lf 1482915) (lf 927853687049044106) (lf 1121530463204868280) (lf 1876064)) (node (lf 97318524510375) (lf 14564368533) (lf 3309941) (lf 97318524510375))) (node (node (lf 13624369291) (lf 864792845361676440) (lf 127008828350631) (lf 16643981347)) (node (lf 118207768879239) (lf 1663171) (lf 531488535422320690) (lf 13825065027)) (node (lf 127005338427527) (lf 4058707078566841466894) (lf 139104664527037) (lf 16913309820)) (node (lf 97318524526737) (lf 53332287348821) (lf 9664462864) (lf 97318524526737))) (node (node (lf 43433863553039) (lf 846779546229620890) (lf 8855486620552901755048) (lf 131953073193006)) (node (lf 12550643867) (lf 56630151012359) (lf 139104933028053) (lf 16643981379)) (node (lf 58827831877675) (lf 62128917192781) (lf 8658067553) (lf 58827831877675)) (node (lf 63225878470707) (lf 1117012018828214424) (lf 13087473688) (lf 63225878470707)))) (node (node (node (lf 1204363) (lf 12685058197) (lf 6510338135) (lf 117658213859356)) (node (lf 14027202705) (lf 139101174472861) (lf 1135037413527748780) (lf 105565599039546)) (node (lf 12953297041) (lf 15638012103) (lf 66528306077785) (lf 133055269191766)) (node (lf 15906218155) (lf 963886882651390098) (lf 3293509) (lf 15906218155))) (node (node (lf 7305658333200028598407) (lf 31339772715033) (lf 1876195) (lf 12886237248)) (node (lf 810733705035423890) (lf 576496490592567344) (lf 132507057856721) (lf 113262583201856)) (node (lf 1482925) (lf 14832738507) (lf 16913416378) (lf 16241279072)) (node (lf 792729753094504590) (lf 4353854988144777773126) (lf 85771570872336) (lf 792729753094504590))) (node (node (lf 24740957921293) (lf 1116998273120665752) (lf 127558852591782) (lf 102266258800686)) (node (lf 1253401) (lf 1679555) (lf 134706483716307) (lf 737347)) (node (lf 1035923583015338118) (lf 114912858267791) (lf 1056879) (lf 136354877866086)) (node (lf 106114751783057) (lf 66526426882073) (lf 9664544784) (lf 106114751783057))) (node (node (lf 96216999387275) (lf 35738222026781) (lf 61030211084363) (lf 12482723894)) (node (lf 414364153013288972) (lf 118211393167559) (lf 9298276040563618513108) (lf 117661569302606)) (node (lf 90067113590792198824411146) (lf 132505178595533) (lf 8658034753) (lf 90067113590792198824411146)) (node (lf 133602810945683) (lf 423388948615217178) (lf 10201333784) (lf 133602810945683)))) (node (node (node (lf 1597587) (lf 65424767508519) (lf 4722803383716721393744) (lf 126454307012636)) (node (lf 10134659219) (lf 9298023808194401697948) (lf 7584210991) (lf 117660227125306)) (node (lf 811043) (lf 14564270217) (lf 136905641238745) (lf 1876058)) (node (lf 15906349229) (lf 7852433491) (lf 3277139) (lf 15906349229))) (node (node (lf 1138699) (lf 66524816023577) (lf 1892455) (lf 1335386)) (node (lf 954862087519273109) (lf 12953526449) (lf 132506990739664) (lf 12885729344)) (node (lf 1368103) (lf 15906513101) (lf 576529479565541436) (lf 15436914790)) (node (lf 96218677297294) (lf 119311441748119) (lf 9664118800) (lf 96218677297294))) (node (node (lf 774704907479523466) (lf 279256166205636634) (lf 108807751488355205353373736) (lf 113261375242286)) (node (lf 14563877015) (lf 1876169) (lf 2007157) (lf 1876163)) (node (lf 12416524455) (lf 114363102445710) (lf 974943) (lf 16643981418)) (node (lf 132503030833297) (lf 136903762043093) (lf 138548129792016) (lf 132503030833297))) (node (node (lf 113811198713999) (lf 68723839311901) (lf 495455339819909162) (lf 13825065014)) (node (lf 1269911) (lf 118211393151111) (lf 8121147495) (lf 126457662455886)) (node (lf 102815948431499) (lf 132505178579089) (lf 3162371) (lf 102815948431499)) (node (lf 1089970077883973778) (lf 53332555817037) (lf 131951596797976) (lf 1089970077883973778)))) (node (node (node (lf 4764917767) (lf 4353710855362368028694) (lf 576514084926324816) (lf 136349911810076)) (node (lf 14161207443) (lf 4362592311) (lf 7449927759) (lf 126456320278586)) (node (lf 1859747) (lf 58829979639883) (lf 136905574121688) (lf 16241279066)) (node (lf 4058562945784431853606) (lf 16443416787) (lf 3309933) (lf 4058562945784431853606))) (node (node (lf 10403045515) (lf 106115288604825) (lf 4353927053985891008550) (lf 15436374118)) (node (lf 10268893331) (lf 614467) (lf 1990771) (lf 131954281152576)) (node (lf 56628540203047) (lf 1695823) (lf 16980549821) (lf 16242221170)) (node (lf 62125695688721) (lf 118761685926038) (lf 13087408144) (lf 62125695688721))) (node (node (lf 25839664226315) (lf 12685107371) (lf 136904835915977) (lf 11677769774)) (node (lf 1269787) (lf 1026937276964864194) (lf 112434676557187076642734132) (lf 1597546)) (node (lf 15637881001) (lf 53331750412361) (lf 778303) (lf 138554572243056)) (node (lf 7084346957107568115856) (lf 136903762026649) (lf 10200989720) (lf 7084346957107568115856))) (node (node (lf 11745222791) (lf 139101174472891) (lf 68726792478797) (lf 827446)) (node (lf 1286297) (lf 8486430125394151096454) (lf 7986896983) (lf 136353267253326)) (node (lf 837764100167843978) (lf 1728595) (lf 3350935) (lf 837764100167843978)) (node (lf 7852204085) (lf 68725987057693) (lf 10940022812) (lf 7852204085))))) (node (node (node (node (lf 1204359) (lf 12685090997) (lf 138553297895580) (lf 10469531676)) (node (lf 1187857) (lf 139101174472885) (lf 139104127393965) (lf 16241279030)) (node (lf 1581201) (lf 7047159881) (lf 2039929) (lf 126458199326806)) (node (lf 7315234859) (lf 118211795902611) (lf 3350935) (lf 7315234859))) (node (node (lf 11208417415) (lf 35737953558569) (lf 1089996469384528034) (lf 1335350)) (node (lf 99516339626131) (lf 1581121) (lf 62129856946225) (lf 138550948364346)) (node (lf 1417385) (lf 112163810721930) (lf 2072819) (lf 15435874400)) (node (lf 97318524510351) (lf 9003002018649834406036) (lf 3342709) (lf 97318524510351))) (node (node (lf 13624500363) (lf 1116998273120764072) (lf 127558852821190) (lf 16644333688)) (node (lf 14429642899) (lf 1728707) (lf 531487984525656114) (lf 13826023502)) (node (lf 783718705347707014) (lf 4058707078016750108686) (lf 139104127525053) (lf 15435907174)) (node (lf 132503030849709) (lf 53332287348809) (lf 9664503824) (lf 132503030849709))) (node (node (lf 43433863536651) (lf 1548349) (lf 9150634525732254580904) (lf 133052584837166)) (node (lf 12550627475) (lf 98530627489893313900199942) (lf 139104933028021) (lf 16644595832)) (node (lf 58827831894059) (lf 53331750395921) (lf 8658067521) (lf 58827831894059)) (node (lf 63225610002451) (lf 51133398278219) (lf 113259898847256) (lf 63225610002451)))) (node (node (node (lf 1335435) (lf 16443220149) (lf 6510338127) (lf 10469720092)) (node (lf 7674638247921714299016) (lf 139100905971869) (lf 7584211051) (lf 12482797626)) (node (lf 105563586494608) (lf 14564335817) (lf 4722911483303528562744) (lf 136353804124246)) (node (lf 12685025453) (lf 1089987672217763986) (lf 3342661) (lf 12685025453))) (node (node (lf 900812294115631238) (lf 66524279136281) (lf 1908965) (lf 1597603)) (node (lf 954848893111279762) (lf 576496490592534576) (lf 132507057856689) (lf 117660629778496)) (node (lf 1876141) (lf 15906480331) (lf 2072701) (lf 16643981408)) (node (lf 96768768688294) (lf 4353854988144777773078) (lf 9663963152) (lf 96768768688294))) (node (node (lf 42333143965709) (lf 1531963) (lf 127008761233574) (lf 105564793733166)) (node (lf 10268893333) (lf 1745091) (lf 16309313747) (lf 1597530)) (node (lf 1384489) (lf 113813078204559) (lf 1056863) (lf 138553901154406)) (node (lf 132504104607919) (lf 53332287332377) (lf 131951059927056) (lf 132504104607919))) (node (node (lf 113809185431691) (lf 68723839311931) (lf 59930565173323) (lf 12885426230)) (node (lf 12684861589) (lf 127007486189767) (lf 9150688575524852891828) (lf 13825163342)) (node (lf 90068884478223274941366282) (lf 114912858316945) (lf 8657969249) (lf 90068884478223274941366282)) (node (lf 133603213598867) (lf 423388398255423514) (lf 15369175064) (lf 133603213598867)))) (node (node (node (lf 873787397950750854) (lf 65424633258023) (lf 436900847076180048) (lf 10469851164)) (node (lf 14161191059) (lf 9298010295745849426076) (lf 7449960551) (lf 12482986042)) (node (lf 1368227) (lf 15638012041) (lf 136905641238713) (lf 15435874394)) (node (lf 8707709976289488486540) (lf 7852466261) (lf 3318163) (lf 8707709976289488486540))) (node (node (lf 2885787659) (lf 106115288703129) (lf 4353927054535982596166) (lf 786467)) (node (lf 1237015) (lf 106115490054320) (lf 132506990739632) (lf 15369502784)) (node (lf 30239724216359) (lf 15906611405) (lf 576529479028670524) (lf 868453)) (node (lf 1450033) (lf 119311441649815) (lf 102264245534736) (lf 1450033))) (node (node (lf 918820095555379338) (lf 279256166205571098) (lf 136905372803303) (lf 117659421818926)) (node (lf 14563877013) (lf 1745101) (lf 68727597867123) (lf 15435874371)) (node (lf 15637749927) (lf 113813011087502) (lf 974911) (lf 16912449642)) (node (lf 132504104607913) (lf 119311441764505) (lf 85772107743256) (lf 132504104607913))) (node (node (lf 11745222795) (lf 106115557187765) (lf 495454789460115498) (lf 14362001462)) (node (lf 1269903) (lf 127007486173319) (lf 8121147479) (lf 13825294414)) (node (lf 102816082649227) (lf 132505178546321) (lf 3187075) (lf 102816082649227)) (node (lf 1089973376418857106) (lf 68725987057755) (lf 133051108442136) (lf 1089973376418857106)))) (node (node (node (lf 4765048839) (lf 4353710854812276670486) (lf 576514084792107088) (lf 138548935098396)) (node (lf 12013756563) (lf 4362592303) (lf 7449927727) (lf 12483117114)) (node (lf 10773348927599370633250) (lf 58829174300683) (lf 136905574121656) (lf 16643981402)) (node (lf 4058562945784431853582) (lf 14295916693) (lf 3342701) (lf 4058562945784431853582))) (node (node (lf 11476787339) (lf 136902151184553) (lf 128108608643271) (lf 1335402)) (node (lf 118207768879251) (lf 680003) (lf 64329148424243) (lf 133053792796736)) (node (lf 56628003266567) (lf 44535523139599) (lf 16980484317) (lf 16643981413)) (node (lf 35737416605713) (lf 118761685827734) (lf 113259361976336) (lf 35737416605713))) (node (node (lf 43431850270731) (lf 12550824107) (lf 136904835915945) (lf 15369355310)) (node (lf 50031738724379) (lf 1630279) (lf 139104933028083) (lf 16107044931)) (node (lf 15637749897) (lf 62128917192783) (lf 576525630872207422) (lf 136355683172466)) (node (lf 8855234388183685070992) (lf 136903761928345) (lf 102264782405656) (lf 8855234388183685070992))) (node (node (lf 13892706439) (lf 103916399665309) (lf 110016824881924623227781164) (lf 1876022)) (node (lf 1286289) (lf 8486466154191170060422) (lf 7986896951) (lf 138552290541646)) (node (lf 837765199679471754) (lf 63228026216531) (lf 3178789) (lf 837765199679471754)) (node (lf 7852236853) (lf 139103053717661) (lf 95667980976156) (lf 7852236853))))) (node (node (node (node (lf 1335431) (lf 12416622741) (lf 138553297830044) (lf 13087506460)) (node (lf 97316511015053) (lf 106115557073053) (lf 1135039063399366828) (lf 16643981366)) (node (lf 10537345169) (lf 14027399367) (lf 66528440393785) (lf 14362165334)) (node (lf 11879686315) (lf 133605092909203) (lf 3178821) (lf 11879686315))) (node (node (lf 13355901063) (lf 35737953558553) (lf 893029) (lf 12483584058)) (node (lf 117108525703317) (lf 4722659250934311747632) (lf 62129856716849) (lf 12885450816)) (node (lf 1482921) (lf 1679437) (lf 2072763) (lf 868448)) (node (lf 97318524477583) (lf 1761367) (lf 3187075) (lf 97318524477583))) (node (node (lf 7453250302387237781643) (lf 1116998273120764056) (lf 127558852821158) (lf 16912769148)) (node (lf 14429642887) (lf 1859779) (lf 16443662563) (lf 14362001475)) (node (lf 1035923583082487970) (lf 114912858300615) (lf 1139544861982818492) (lf 131956831289446)) (node (lf 106114751783081) (lf 66526963769431) (lf 15369109520) (lf 106114751783081))) (node (node (lf 43433863536647) (lf 35738222026805) (lf 9150666052578913616040) (lf 136351119769646)) (node (lf 12550627467) (lf 98531217785703672605851654) (lf 136905641074869) (lf 16912449603)) (node (lf 58827026554891) (lf 53331750363153) (lf 8658034801) (lf 58827026554891)) (node (lf 63225878437907) (lf 423388948615282762) (lf 117657945423896) (lf 63225878437907)))) (node (node (node (lf 1597579) (lf 16443154581) (lf 6376087639) (lf 10469769244)) (node (lf 1204243) (lf 139100905906333) (lf 7584211047) (lf 13087752250)) (node (lf 319523) (lf 15638077641) (lf 4722911483303528431672) (lf 138552827412566)) (node (lf 11879686285) (lf 1089988771729391762) (lf 3162439) (lf 11879686285))) (node (node (lf 900812294652502150) (lf 35737953542169) (lf 1941733) (lf 13825761358)) (node (lf 954862087250813074) (lf 12953559225) (lf 132507057660081) (lf 12885639232)) (node (lf 1876149) (lf 13758980237) (lf 576529479565672540) (lf 16912449632)) (node (lf 96768768688270) (lf 4353854988144777674774) (lf 10939924496) (lf 96768768688270))) (node (node (lf 112710479093899) (lf 32439015923739) (lf 1908841) (lf 11677491246)) (node (lf 101715094462613) (lf 1679561) (lf 16309313715) (lf 786499)) (node (lf 7046766631) (lf 114363102478534) (lf 1056831) (lf 16107044970)) (node (lf 132503030849681) (lf 53332287234073) (lf 133050571571216) (lf 132503030849681))) (node (node (lf 11745239183) (lf 33539064438813) (lf 495455339820105802) (lf 548918)) (node (lf 14832345229) (lf 127008023060679) (lf 9298262528114529304756) (lf 13825212494)) (node (lf 102816082665643) (lf 132505178595529) (lf 8657969217) (lf 102816082665643)) (node (lf 837768498751226002) (lf 1810525) (lf 126454038577176) (lf 837768498751226002)))) (node (node (node (lf 1105927) (lf 4353710855362368127014) (lf 576514084926357592) (lf 131951865233436)) (node (lf 10403111059) (lf 9298023808193998979228) (lf 7449960527) (lf 12483035194)) (node (lf 1400995) (lf 1663051) (lf 136905641107641) (lf 868442)) (node (lf 1433647) (lf 14564368595) (lf 3309929) (lf 1433647))) (node (node (lf 11476770955) (lf 136902151184565) (lf 4353927054535982596134) (lf 1335392)) (node (lf 47830433718291) (lf 1597507) (lf 132506990543024) (lf 126456722931776)) (node (lf 56628003282983) (lf 15906480269) (lf 16980549869) (lf 1876074)) (node (lf 35737416622097) (lf 118211661586583) (lf 105562780467216) (lf 35737416622097))) (node (node (lf 918828892453732493) (lf 279255615845777434) (lf 132506789404873) (lf 11677679662)) (node (lf 14564139161) (lf 1876173) (lf 68727597867093) (lf 15436636262)) (node (lf 12416589993) (lf 1712209) (lf 909407) (lf 133057014022256)) (node (lf 132503030800529) (lf 136903762043081) (lf 10939990040) (lf 132503030800529))) (node (node (lf 13892706443) (lf 106115557187757) (lf 1941613) (lf 737334)) (node (lf 1237135) (lf 127008023044231) (lf 8121147447) (lf 131955220676686)) (node (lf 837765199746654370) (lf 941365585509941392) (lf 3293443) (lf 837765199746654370)) (node (lf 1482805) (lf 53332555816989) (lf 136349643374616) (lf 1482805)))) (node (node (node (lf 10134610055) (lf 1515577) (lf 1859683) (lf 11677319203)) (node (lf 14161240211) (lf 4228341815) (lf 7449731119) (lf 131953878499386)) (node (lf 1384611) (lf 99740291179273090748661770) (lf 136905573990584) (lf 16912449626)) (node (lf 4058562945784431820814) (lf 14832836821) (lf 3162479) (lf 4058562945784431820814))) (node (node (lf 13624270987) (lf 136902151184537) (lf 128108608643239) (lf 16107462768)) (node (lf 10268893319) (lf 811075) (lf 531488535422451794) (lf 136352327729216)) (node (lf 56628540137479) (lf 4058707078566841499718) (lf 16980484285) (lf 16644874360)) (node (lf 62126769446929) (lf 118211594469526) (lf 117657408552976) (lf 62126769446929))) (node (node (lf 25839664226311) (lf 12550824091) (lf 136905372803273) (lf 126455514972206)) (node (lf 10537361555) (lf 56630151028807) (lf 136905641320661) (lf 16107724912)) (node (lf 1400875) (lf 53331750412305) (lf 8658067577) (lf 138554706460786)) (node (lf 8855301943827363070096) (lf 1117012018962530504) (lf 105563317338136) (lf 8855301943827363070096))) (node (node (lf 113811198697607) (lf 103916399599773) (lf 139104396091597) (lf 15435874358)) (node (lf 1581213) (lf 5436416071) (lf 7986798679) (lf 14362034262)) (node (lf 1417261) (lf 63228026183699) (lf 3326245) (lf 1417261)) (node (lf 12416622771) (lf 139103053652125) (lf 10469425180) (lf 12416622771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8e2e181bb0cb1 0xd74248840d067d 0x43c08984368ecb 0x1d9e18682da8227) (w 0x1da61aa830706a1 0x10d23b5c2dd0771 0x124c32f476d89e6 0x1274331476f8e8e)) (q (w 0xab23b7c76f091e 0x4ec21d4771836e 0x1dd61e885ee8ee7 0xf442f9477788a2) (w 0x1c923bcc7590e52 0xab23bac74b0eea 0xf8a3bdc227037e 0xa6c324477d861a))) (q (q (w 0x8a410b477f853a 0x55423347818536 0x1e1600f83528f07 0xd4c3c3c3290ecd) (w 0x1e2e19082da8f13 0x66a3c6c2dd0755 0xd5c20d478f8276 0x1e4e0dc82ac8f23)) (q (w 0x1e5638c83f70c2d 0x106a3cbc26b0c2d 0xa84326479986d2 0xa6414d866a8f37) (w 0x123424a87468f3b 0x102420586fe8f3f 0x1c0420787108f43 0x140c34347a18f42)))) (q (q (q (w 0x13dc33a47a389ea 0xd523d1c7a30e1a 0x13dc33f47898f12 0x14043a547a589e6) (w 0x6723d2c7a50d0e 0xf1c20d47a782ca 0x1bfc17887148f53 0xc2c22084648f57)) (q (w 0xdac190834e8f5b 0xa9e13682a68f5f 0x1ec625c83330969 0x1ece183830d0779) (w 0xb6a3dac4510a21 0x1ede18382fb06d6 0xaa20f7c1ff03dd 0xf6429047b984da))) (q (q (w 0x1b2431880148f77 0x192404086728f7b 0x1f0603a80148f7f 0x1f0e32486710c4a) (w 0x191c37487c10cd1 0x1f1614c82aa8f83 0x1f1e34585710d2d 0x1aba3e4c5650e5d)) (q (w 0x523e5c7110ae2 0x52319c6cd0c66 0x523e6c6470dd2 0x52315c6a90c56) (w 0x5231bc6370da2 0xd3a313c68f0c4e 0x20437647cf85e2 0x1dc37747d18cae))))) (q (q (q (q (w 0x20432c47d38c6e 0x87c10d47d58dde 0xb6c31c80148faf 0x1c8c20487128c73) (w 0x1cbc204871e8fb3 0x1bec27b86728fb7 0x1ab4281866c8fbb 0x19c431280148fbf)) (q (w 0x1f860b881ae8c4b 0x1ab433a82290e19 0x19d41e386868fc7 0x8a439647e58cf2) (w 0x6ba3f3c6790d62 0x18c409847e98102 0x161c16446318e06 0x1d0c32381308fd7))) (q (q (w 0x4742bd857e8c8f 0x15fe26e851e8af7 0x1fb631b84090c65 0x1fbe32c81750c6d) (w 0x18ca3f8c0770c55 0x3e23f9c0e701ca 0x1fde07387f580ea 0xefa3f8c7f10d55)) (q (w 0x19323fcc2c1058a 0x19b404087fb8546 0xa6c3df47fd8d56 0x18923fec7fd053a) (w 0x19e23ffc62b0536 0x3e2400c6b10536 0x13dc35f48038102 0x13dc39648058cda)))) (q (q (q (w 0x73415a48078cf2 0x202e20584189013 0x1d6a406c37d07d1 0x146a407c669039a) (w 0x1154382481189ba 0x157c39648138e12 0x15b439648158ac6 0x15a435f45678ace)) (q (w 0x15ac39648178d62 0x1a1a40bc8170ae2 0xbf240cc6790ad2 0xdf438a481b8582) (w 0x9ac30e481d8e92 0x9ac350481f84da 0x5d40d948218c32 0x1abc1be86bc9047))) (q (q (w 0x9cc3aa48258a52 0xb1c22648278c2a 0x194400a48298582 0x18bc00a46218c42) (w 0x15a43a5462f8d8a 0x5d40d7482b8e4a 0x12e2417c079105b 0xa3c07848318f6e)) (q (w 0xc3c232483387fe 0x1d3a41ac4b7096a 0x1d6241bc495091e 0x159e2b387290ad2) (w 0x20e621684310a39 0x20ee18683110971 0xd54186832906f1 0x1264331483d86a6)))))) (q (q (q (q (q (w 0x1234330483f8e9e 0x199a41fc83f0926 0x1c9a420c655078e 0x211632c88438932) (w 0x183c39783f90e21 0xb4416a8378908f 0x212e26a850e9093 0xd4a426c0b90435)) (q (w 0x9cc154484f85ea 0x9c40b2825490a3 0x92c093824690a7 0x4940958248848f) (w 0x21560f182528497 0x122a42bc4770969 0x56c25c84b50666 0x4ac12248598252))) (q (q (w 0x14074485b824a 0x217e0ab81da90bb 0x143a015c2f30055 0x11e4297486187a2) (w 0x2196217848a90c7 0x9523dac54d0f69 0x9c429a486784e2 0x21ae0f1821c90d3)) (q (w 0x21b637784110e21 0x15f4437c5a70ae5 0x59c438c11d0002 0x113c286416182c2) (w 0x40c11685ea82cf 0x1ae2439c72d0fce 0x243ac7530452 0x206a2b9c5750ae6)))) (q (q (q (w 0x10842384575860e 0x21e6116886090ef 0x14ca43dc4790a69 0x9c1a9487d89aa) (w 0x2206116821a90ff 0xd42441c2270435 0x5ea2bac3550aea 0x6d41554885830e)) (q (w 0x2226099821a910f 0x17da445c1b50559 0x51a446c2270452 0xa5415a4147822a) (w 0x49409381d5111f 0x1a8c0b286669123 0x102420686ec9127 0x8b4287486d90da))) (q (q (w 0x225e1b782da912b 0x156c44cc1e304ad 0x227609d81a09137 0xab244fc0b501f1) (w 0x4ec10b48a18452 0x4cc0af81b29147 0x229e13582a8914b 0x1b92454c1e3042d)) (q (w 0x2272455c6a90452 0x13b244ec55b0aae 0x2d410d48ad8742 0x6240c681ae915f) (w 0x22ce0a881ae9163 0x1f8c11681030bcd 0x22de2578488916b 0x107245cc4570965))))) (q (q (q (q (w 0x102438a48bb86d2 0x102434b48bd8e4a 0x230607288bf8d2a 0x1c9c461c4090e2d) (w 0x231e05c8218918b 0x1732464c4d50df9 0x65c0dc8663036e 0x1ed62a987b49197)) (q (w 0x3e2466c22d0d7d 0x2ca467c07d004a 0x234605182070746 0x234e35884090d5d) (w 0x180a46ac2f106a9 0x114428648d784e2 0x9401483be91b3 0x23761cf82da91b7))) (q (q (w 0x237e19887b30776 0xd3a470c08106a1 0x1f43f848e385d6 0xa41de47f18d56) (w 0x4ac0ef48e5804a 0x12dc0ac846491cf 0xbcc1df48e98966 0x156c2a9888091d7)) (q (w 0x23be26a84be91db 0x146c290820909dd 0x23ce09d843691e3 0x23b247ac1e30985) (w 0x56c23148ed8276 0xd5247bc51b0a3e 0x175c00a48f98102 0x21bc2c345d78bc6)))) (q (q (q (w 0x522c3c2c90002 0x23b438e411f823e 0x21be32b85e90e2a 0x23ee37f80dd0c15) (w 0x11e447ec3f90a69 0x10ac21148ff8a9a 0x158c2b886c08847 0x240e18482f89203)) (q (w 0x101620282d5080d 0x101e28d815b0a3d 0x157243cc4f710f1 0x158c2ae490589e2) (w 0x159442849078812 0x24262b582a890a3 0x1572245c3350915 0x93c262490b8ade))) (q (q (w 0xed41d2424f88ea 0x75425a490d876e 0x24461ae8340921f 0x244e246847908dd) (w 0x12e248ac4550971 0xab428881b5089e 0x64424549178466 0x11d248cc4b90966)) (q (w 0x5c4098491b8636 0x24760a18141002a 0x20ec25a848305b5 0x11441e88510923f) (w 0x248e17883be9243 0x6ca492c3f507d5 0xec1a848b39166 0x1c41a949278086))))))) (q (q (q (q (q (q (w 0x24ae05c83ae9253 0x105a496c3f7082d 0xfd420b492f87a2 0x24ce1af841a9263) (w 0xb2249ac3fb082d 0x11443b6458d8b1a 0x1db632f86630ede 0x106249bc07701f1)) (q (w 0x12ac28d493986ae 0x24f61fa84129277 0x193249fc2e1067d 0x3741294917922e) (w 0x9c1dd494184e2 0x8c1a749438772 0xd5c209494586a2 0x252610f850c928f))) (q (q (w 0x12e24a5c3cb1129 0x75415a494d86ee 0x250c17d83b8929f 0xd3c4a282fc9287) (w 0x25161ae841885fb 0xf9a4a8c2e10755 0x210420b49538812 0x111c0a9852092ab)) (q (w 0xa417c495788ba 0x11324acc445088e 0x1e0c226495b85ea 0x115428d4783888a) (w 0x254e1fa895292bb 0x195a2c5c58b0591 0x8cc154495f87ea 0x10ec0a7845292c3)))) (q (q (q (w 0xfd420c414f886a 0x258e1e0841688a7 0xfaa4b2c2e10869 0xa7c325496781ba) (w 0x25ae0ad82b492d3 0x12ca4b6c2f10771 0x15842ae496f88aa 0x25ce119890892e3)) (q (w 0x108a4bac2270559 0x4540a244238236 0x52e08a814a828b 0xe2a275c43109d5) (w 0x10c4276438b858a 0x13be21884ee89db 0xbe2212c11b0849 0x4640f942f98582))) (q (q (w 0xe36162838c83e7 0x5ea0bbc11702ed 0x45c0bc417b822e 0xc8e161832282f3) (w 0xe3a1c4c2c50711 0x4540a4438f858a 0x7d608c81f48293 0xbea3d6c42d0f59)) (q (w 0x4640f842fb8582 0x5f608b817c83e3 0x1222192c2c30649 0xb0c3c34489885e) (w 0x118e21684628f0f 0x121a233c42d08cd 0x10b42324487885e 0x7be08c81ee88cb))))) (q (q (q (q (w 0x2212456c4311159 0xb044814885822e 0x5b6088816c9207 0xc7a174c2b905d1) (w 0x10a426d431f8576 0x136621484d889b7 0xe0223ec42708f9 0x4440b54381857a)) (q (w 0xb9e15c82e682d7 0x20ca172c2b905c9 0x15a443c405180a2 0x21e621788b69067) (w 0x1e6245bc4091249 0xb043db47998ada 0xa9e14c82a68f6f 0x237a45ac8b50e19))) (q (q (w 0x45c48e48df8ff2 0x249614f821c923b 0xeba0b0c11102c1 0x15c420b49778816) (w 0x25ee206841a92f3 0x104a4bec4091261 0x123c21a497f8ada 0x260620483e8891f)) (q (w 0x2482418c2c11061 0xf2449549218ad2 0x260e281855c9257 0x22ea4c2c2990f71) (w 0x15dc00048bb8ada 0x62bc80008aef 0xb2208ec57d0239 0x167c25042c98b12)))) (q (q (q (w 0x15e62d3858e8943 0xb22250c5a70941 0x16542bb42c98b42 0x15f62ca858a8aef) (w 0x22c1c5850b05 0x45400a40018b0a 0x48e0918014822b 0x5208dc11b0029)) (q (w 0x46400a4117822e 0x48609080148233 0x522c2c63b0029 0x18fc00a45898c82) (w 0x163e2fd80148b17 0x522cac6450029 0x16bc00a459f8c7a 0x1e0038130802b))) (q (q (w 0x4c2006c00d0261 0x18b409840118022 0x108e16384228263 0x1eb2212c42b0849) (w 0xb1c08d45a182aa 0x4c636981308237 0x16122d3c33310f1 0x1b842c445858dae)) (q (w 0x162e36f858a8b13 0x16522c7c6070b1d 0x1b6c2cf45958dca 0x562dd80148b3f) (w 0x1e02153c565054d 0xa8442945af89ee 0x17ee2b1897c8b77 0x2482316c40f1019)))))) (q (q (q (q (q (w 0x140c495463b89e6 0x18fe16e834e8c7b 0x190624a831b127d 0x1984322c4950ab9) (w 0x1e0614f86488da7 0x1b4a3d6c5250cd1 0xc6c1f3480d89e6 0x21e619a84b690a7)) (q (w 0x1f12490c5010ab9 0xc6c1f647c584da 0x24fe05c83ac9257 0x15724c3c4970ab9) (w 0xfc1924989907e 0x26361a9834f1317 0x12cc25c819110c9 0x23f613888fc931f))) (q (q (w 0xe2a4c8c4df12b9 0x222c25b49938136 0x440038620932b 0x36c1f64997801a) (w 0x266e22a89189333 0x267622a88870971 0xd0a4cfc0c5022d 0x268624d806105c6)) (q (w 0x197411b823d132d 0x12fc236852e9347 0x1e04325446d87ce 0x269606e83e88f03) (w 0xd4a4b2c49512c9 0x269e01f80031036 0x15724d4c2fd064a 0x8408a49ab8922)))) (q (q (q (w 0x25461be8950935b 0x11ba4d7c03f0c41 0x13c44d549b18842 0xb406c49ab8cce) (w 0x125c18d833e9367 0x26de4c38660936b 0x25624dcc4f90ab9 0x9ac15549bb88aa)) (q (w 0x26fe01183be937b 0x11d4237818508f9 0x265e32e89969383 0xba24e1c35f0829) (w 0xc6c4d840198032 0x271606083ba85d3 0x271e1fe83ff05b5 0x27261f3837b1389))) (q (q (w 0x27224e5c37b07cd 0x16724e4c6610636 0x93c1f649cd8af6 0x273e1bd83b8849f) (w 0x1d944e8c3e705ba 0xee404d838c8ecb 0x275617789d3877a 0x10641af81010b61)) (q (w 0x276622b844493af 0x275c2ec49db85de 0x275e20b866707a2 0x17641fb80fb0bf9) (w 0x27764eb866707a2 0x41c08589170bb1 0x106c1ab835f0b62 0xfdc2fe866709e2))))) (q (q (q (q (w 0x27744d5866313ae 0x245e1778444820f 0x176442083c11391 0xe024d5c66707a2) (w 0xc1c25943818122 0xc3c25a49c98616 0xe041f349d7896e 0x6419f4381916e)) (q (w 0x164c1c040198682 0x196c297847b0592 0x105a164c31b0c9e 0xfd43d643819356) (w 0x41e08386650702 0xc8a1c0c35d0835 0x41c32b4323865a 0x11341858446820f))) (q (q (w 0x164e17b83bc88f7 0xf441de80c10bb1 0x30c05e86208f5b 0xb4418389d2817b) (w 0x26ae16889d4916f 0x19624eac31b0681 0xfec20c4107820e 0x277e0da885693bb)) (q (w 0x26724f0c21f0551 0x31c2c9499d9272 0x1114014814493c7 0xe5c3c349e5888e) (w 0x27a610f851c93cf 0xb6a4f5c45f05b5 0x11124f6c3d707a6 0x116c48b49ef88b6)))) (q (q (q (w 0x11141848958922f 0xf741ed82da93e3 0xe7c198876693e7 0xb4422f88f08ecf) (w 0xb4418788f093eb 0xa34147899691e3 0x5a41bf800093ef 0x149c2c6864b049e)) (q (w 0x193c32d83f307e2 0x19224fcc4750c3e 0x26dc4fdc66509fa 0x27fe1e085fa93fb) (w 0x2542500c9f70a8d 0x255c4f2495189f2 0x28161e089309407 0x19a2503c26d1339))) (q (q (w 0x1962502c659140a 0x14945024a0992c6 0xc6c3b24a0593fa 0x19444a1476587ea) (w 0x117c1fa89cb0676 0x41c3b2866308aa 0x265a3b2c6610636 0x24c43344a0b8906)) (q (w 0xf3c1e682c89263 0xb261fa89fd0976 0x9044f284cb1389 0x197c49882c90bb2) (w 0x146c2698521074e 0x27f433086690eca 0x14043244107820e 0x140c3244107820e)))))))) (q (q (q (q (q (q (q (w 0x149408386550593 0x195c32c89fd140a 0x9dc15a4107936e 0x24c622f898e8ecb) (w 0xeac1f383170c7d 0x20fc22a865e8c7f 0x11124dbc661092a 0xdf41d549fd85e2)) (q (w 0xd3c18482fc940b 0x283e20b8658941b 0x197c508c4210869 0x284e1a787cf05ba) (w 0xef2273c4e70a3d 0x23da3c2c2f30f0a 0x192250ac2d109c6 0xe6c16d413f827e))) (q (q (w 0x13140fc84da942f 0x280c32f41f9897e 0x198421289b7092a 0x282432889fb0aba) (w 0x24fe1e4893e936f 0xd4a50cc3690831 0xbc43e78785135e 0xeac00d82e6935f)) (q (w 0x26c1de42e7875a 0x26be4b682f1135e 0x286e16882eb13a5 0x176250ec03d06a1) (w 0xf041e883bd017a 0x287e0108144817b 0xbc4226815506a6 0x2886328842513fa)))) (q (q (q (w 0x1962511c1070ca6 0x288e51183570826 0x288c05e80030289 0xbc44fe844d02aa) (w 0x10944db86670cb2 0x2f608386530ca2 0xdf4083863f0ca5 0x19544a384f10cae)) (q (w 0x196405e88410cca 0x197a05ec9b70cce 0x198405e863f8c8a 0x19944db866709e2) (w 0xa241428996817b 0x26de1688402928f 0x13662be85a309b1 0x85a46ec32b11b9))) (q (q (w 0xe5426c4a23843e 0xd8c29a852f03fa 0x198423c84190606 0x198c25d864f0cb6) (w 0x283c05e86590cd2 0x19220fec0bd0a4a 0x7f60fe898909ee 0x1f3c181c32d0965)) (q (w 0xf821b1c36b08aa 0xdac44b4395872e 0x25b426589fc89b3 0x24c2512c45512ba) (w 0xd42498c2db06de 0x238a513c32100ee 0xe1c1dd48e386de 0x13840ab8a0a9453))))) (q (q (q (q (w 0x148425984b9131e 0x18fa505c45512ba 0x199c1e08661144a 0x7ba515c1070ca6) (w 0x140451541ef8132 0xf04512865f0c92 0x289608386530cce 0xb243308a0b0c7d)) (q (w 0x199c1e08a250caa 0x2f432c8a0f1272 0x55c25c42c983fa 0x2f429282c89417) (w 0x1f3c4c583528593 0xb541ef498b85e2 0xe0c26c43df859e 0x1974328896d135e))) (q (q (w 0x283e175898c935f 0x194c4d7880d0cbd 0x14144aa480d820e 0xc0e181898e92ab) (w 0x25524d7c459121d 0x2f432c8a09101a 0x27f205ec2c903fa 0x257c33441fd88aa)) (q (w 0xe32164c0bd0cb2 0x26c4b6480d872e 0x16c24aac2f1077a 0x106c3cc83571252) (w 0x194c32a82f10cc6 0x25b2504c659020e 0xb6c2a3839b0742 0x27dc510836b0956)))) (q (q (q (w 0x113422289db02aa 0x19743288a09084a 0xfdc2fe82c907de 0xbc432c80bd0cae) (w 0x282632a81070ca6 0x288604f80971245 0x16741bf801d0001 0x93c0b48437086a)) (q (w 0x614325844f08fa 0x11bc23a85270966 0xd3c4c6831708fe 0xfcc296861f0c9e) (w 0x108424a84a30cae 0x1b4c32f40018cc2 0x5120c2c9fb1412 0x11141de8155004a))) (q (q (w 0x93e1e082f1089a 0x12fc1f2813f13f1 0x113c182851b09a6 0x1db421a843b0cce) (w 0xf0416480bd0cb2 0x4fe32f84950842 0x10dc22889cf03f1 0x15e42d182e5003a)) (q (w 0xb7418087eb0afa 0x193c32d8663027e 0xfc41f982c90a5a 0x41c32a8659017a) (w 0x197c24a84210782 0x101c49d8a00803b 0x1eb4333413f89c6 0xdac1b782db027e)))))) (q (q (q (q (q (w 0xfbc32e86510002 0xf0432b83f70bfa 0x12fc1f289c08003 0x165c2cd814f0a16) (w 0xb7421a83050afa 0x108400e84a30002 0x1094127865f092a 0x19544fd81850cc2)) (q (w 0x194c327865b0ca2 0xfcc164852d020e 0x2f432b866507e2 0xc443c140018cb2) (w 0x1e34222401d888a 0x2664078413f88aa 0x27dc2a384ed041e 0xb5423f8317065e))) (q (q (w 0x11144c6834f08b2 0x1e3432884250cae 0x4fc1fb85fd07de 0x194421280bd1312) (w 0x199427d865706fa 0x194c32c82c90002 0x18fc32c8791020e 0x199400084fb0cc2)) (q (w 0x280c22a8988820f 0x7e209fc651084a 0x4fc32f86610842 0x21041e2857d0b46) (w 0xdf408383c1078e 0xfc400083a709f6 0x193c32d865707e6 0xb2429680bd0cb2)))) (q (q (q (w 0xbb44f740018cca 0x41e0a88144817b 0xd3a09fc33305b5 0x1494000414f865a) (w 0xdf41d640018592 0x83e26a8894830b 0x93e16783091319 0x12cc15885130a8d)) (q (w 0x12b415a42c9896e 0x120429f89a30a3a 0xfbc20a42e58a6e 0x19a417283c10592) (w 0x19342b486670ac6 0xbb62b686630ae2 0x268c182c4e50a3d 0x265c2d8835f05da))) (q (q (w 0x12cc0ac81d103b2 0x15c432682e5096e 0x15b433185690cce 0x148a176c5630cd2) (w 0x7544d1899709ca 0xcbe25984b90902 0x146423089470569 0x13942a343e58962)) (q (w 0x243c0e88947132e 0x19443b383e5096a 0xdda1f2c2e50cba 0x151c198850b820a) (w 0x11844a382b50a2a 0x148e172830f0962 0x12d429081d11345 0xbb417283e50a46))))) (q (q (q (q (w 0x199c2b8864d0ca6 0x19a42b686630ad2 0x1472176c6590ac6 0x7544d1899709ca) (w 0xfdc1f5452383a2 0x165e06e862c8afb 0x22cdc37d07cd 0xb9416442ed85da)) (q (w 0xb6c19a84b28593 0xcac5098a0c8b3b 0x113c22a845f05b6 0x149417286650966) (w 0x1944164839f0cc2 0x19342a585490cba 0x19a42b486670ae2 0xf942b686630ac6))) (q (q (w 0x15a433385710c9a 0x15b433185630cd2 0x268c18289968593 0xb9423084b703a2) (w 0x251c2a3432f865e 0x862172c2e5080e 0x19521f2c8df016a 0x19240f183e50c5a)) (q (w 0x1994325821f01ba 0x197429285270a3e 0xff41cc85fd07de 0xdbc16d84e305ca) (w 0x19a4164832f06d6 0x158c32686670cc6 0x19442b885690ada 0x195c00085490cba)))) (q (q (q (w 0x1112000c65905da 0x8f429042c988aa 0xbb62bb85a285cb 0x2772197c5130965) (w 0xe8427743e586d2 0x14722d1c51d07fb 0xfec299461f841a 0x15542a7884a8c7f)) (q (w 0x194650c85b08c9b 0x194232dc54f082d 0x198c000854f020a 0x1964334895f0cb2) (w 0x9404d81148ca3 0x1a0424b86728cbb 0x1db61fa89788da7 0x18923c6c3f712f1))) (q (q (w 0xfec4bc479181be 0x21064ee85fe8f5b 0x176a119c2330d0d 0xfdc20c484b8182) (w 0x237e20d8678912b 0x212a4a3c3d10bf5 0x212e34387e507a2 0xbcc1de83970f11)) (q (w 0x3843c8495f91d6 0xf24205841a8f23 0x221e44381ae9313 0x8be133822f0551) (w 0x19f4008800d0c49 0x26661af85b284cf 0x41e01081a7020d 0x6b24e0c3871245))))))) (q (q (q (q (q (q (w 0x1efc1a949cf839a 0x1a0424b86730932 0x27de1fb898093df 0x237a133c00704cd) (w 0xd5c2ab854b0782 0x73c0d749ef93de 0x24f649e868893f3 0x10fc4fdc4b10361)) (q (w 0x28260e281ae9403 0x284e06380c50c49 0x1a02512ca050d09 0x24f2515c683091a) (w 0x19dc2ab854b0782 0x28962928a24927b 0x28b645981490365 0xf041a8835711bd))) (q (q (w 0x28be03c85570a96 0x6cc2208a25131d 0x1a0c33f82f10cea 0x19dc340848d092a) (w 0x28bc1a38321008a 0x155c2a883c100f2 0x1a02517c9ef05ba 0x28be51786490932)) (q (w 0x28c60d888850365 0x1342519c107088d 0x149c33541eb83d6 0x19fc17883de946b) (w 0xf7e4f78681092a 0x149c51bc17b0359 0x105c1fa86890902 0x152c1e084b90882)))) (q (q (q (w 0x12643248a2f0aae 0x125433f848d0d06 0x28e633b89ef0d02 0x14941a884251465) (w 0x28e40e284ad10ca 0x125433f8671064a 0x1264324848d0d06 0x2382519ca2f0d02)) (q (w 0x192451783df064a 0x24f21efc6810932 0xf04512867906ae 0x19d416e85570aa2) (w 0x1a0424a867f05e2 0x19e249ec67713de 0x19fc4b7847f1466 0x1a0c49e83df092a))) (q (q (w 0x23824f7c681091a 0x25bc4f7898f065a 0x19fc49e83df08aa 0x123424a86490d06) (w 0x6c21efc6810932 0x504223493d839e 0xf7e1ef86d293df 0x264a512c08106a5)) (q (w 0xca41924993872e 0x28ce1af897a945f 0x28e607380e50c49 0x522133c67d04cd) (w 0x3fc4204a3b82aa 0xd74206897e9083 0x28f642583bc92ff 0x99a51fc1410359))))) (q (q (q (q (w 0x19e2520c27704ea 0x12da521c5b306be 0x1bc4cc4a45831a 0x6124ccc6490f7e) (w 0x3742dd418589f6 0x1a0c1b085b2948f 0x292e18d83ea9493 0x14a526c16508e1)) (q (w 0x14e25b8339031e 0x7ca0c7c3c10839 0x19741de441d8406 0x59423a465d8772) (w 0x4940e28834949f 0x294e040886c94a3 0xaa252ac0ff0d61 0x9ac2ad854d044e))) (q (q (w 0x89c445882e94af 0x31433c85eb0c6e 0x156c2a680c70182 0x20341de4a5990da) (w 0x297617988eb14b7 0x3e446080e70c6e 0x294c29487a114b2 0x2966469869710da)) (q (w 0xde252fc0c70c6d 0x14a44d58a618642 0xbc441e88f906a6 0x1fbc4178a2d039a) (w 0x65c06380c50c6e 0x2964082869710da 0x29723f7c7a114a6 0x230407386370a52)))) (q (q (q (w 0x294c3d087ef01f2 0x4623f7c69710da 0x21ac39541198132 0x524092817a94b3) (w 0x104531ca31145a 0x28bc1a94a65945a 0x10ea533c8f9145f 0xbc45324a698842)) (q (w 0x9344368a6705e6 0x294c07c87a10fde 0x22cc178814894d7 0xc021804111f2) (w 0x3e43d0886d14d6 0x1045184a6b94a6 0x9345358a6d8366 0x29ae52980f90fde))) (q (q (w 0xd4c4f3c9e70779 0xbcc47588f914df 0x149443387da94e3 0x183c06e889b0e56) (w 0x57c33c87110ab6 0x219e52987ef0366 0x3fc44dc97511a5 0x15340d881b510ce)) (q (w 0x19e406085eb0ab6 0x219e5298a6b0f42 0x156c07f888311a5 0x3042f580b50aa6) (w 0x4cc53587a10cf2 0x23fc3ed4a7390ce 0x73439487270a4a 0x156c12a815f035e)))))) (q (q (q (q (q (w 0x17ac52b86b114a6 0x24940f1872b0182 0x219c0998553016a 0x1c44539860f01ba) (w 0x1e8453586790fde 0x1cbc2928a5891ff 0x154c2ad88ff04e2 0x4cc5358679016a)) (q (w 0x1fbc539860f10ce 0x219e18482fa8fdf 0x22ea47fc1bf0f89 0x135441948bb87a2) (w 0x294e099821c924b 0x295e08b81150365 0x296616082c311f1 0x29ae04080c714e1))) (q (q (w 0x10c3198a2114c5 0x29ac04080f90fe6 0x1024389840b0dfe 0x2992531c86d0fde) (w 0x298c47c82f10fe6 0x20407c871314d6 0x102c20486ff10da 0x7340864a638fde)) (q (w 0x52417888f894e3 0x6c40d78153008a 0x1145164a738102 0xd4c1a882f114eb) (w 0x29e6258851a94ef 0x91c12181df0412 0x29ee04582b302ae 0x17a42ad854d12e9)))) (q (q (q (w 0x1bfc53186770182 0x29f63f7840b0812 0x1c7411683d10f69 0x73438c84630a42) (w 0x29ec53e88d3038e 0x11447c82eb076a 0x17a445e8a2d02e2 0x29dc0da86770182)) (q (w 0x29ac53180c50c66 0x20420586ff0e26 0x1ed63f7840910da 0xc3c1dc84cd13f9) (w 0x7341bc883d116e 0xc840408a770116 0x18cc3da82f111f2 0x1bfc5358a63018a))) (q (q (w 0x1fbc20487130816 0x15340da889b10da 0x19dc06085e90ab6 0x102420586ff14c6) (w 0x156c44147b58fde 0x3042f480b50aa6 0x2040d881330cee 0x1bfc531886d0f6a)) (q (w 0x226e3f7840b0812 0x1c6a447c525111d 0x234c07f888f10d6 0xbc40a481271136) (w 0x4cc0b8804511f2 0x6c40d78a730d2a 0x154c2ad87b5105e 0x18cc33b80b50102))))) (q (q (q (q (w 0x1bfc5358a63018a 0x1fbc20487130816 0x31431947b590da 0x5540a247ef818e) (w 0x1f5a447c445089a 0x1c9a44dc5530ab6 0xdc42e14a6382ca 0x29ee0dc81b70e52)) (q (w 0x29f62a9855b0435 0x942531ca630d2d 0x3142eb4a7f84ca 0xbc42264a818bce) (w 0x10ee16e843a9507 0x29f2542c1650f1d 0xbc44474a7d8276 0x154c2ab8a68950f))) (q (q (w 0x195c38b8a698276 0x1eac33b87b50812 0x10c1d3835505ba 0xefa544c7ed0812) (w 0x4144694a8b94b6 0x2a360dd81b90b82 0x2a3e2dd85250fb5 0x102432b80db0e2e)) (q (w 0x1a54070860d0f6a 0x2a2438d80e70812 0x1ac2544c7ed0812 0x19643b181b9020a) (w 0x29a433c4a918f6a 0x2a4e3da86590e56 0x2a5609e813710e1 0x1f6e2928a470fb5)))) (q (q (q (w 0xd5416e87271526 0x183c34b88d5117a 0x39c54486590e22 0x1ed43f680e10086) (w 0x29a43ed872a9513 0x1c443da8659117a 0xb7433c87270c1e 0x1c6a3edc0f3077e)) (q (w 0x19dc4618a69151e 0x1f6c20486570c1a 0x27c45e83bf05ba 0x2a2451088c101be) (w 0x1f6e07980db0f6a 0x1f6c3fc87d912bd 0x14a434b47db81e6 0x1ed432c8727148e))) (q (q (w 0x230e476872c9183 0x66c0cf805f02c1 0x79439385570ab6 0x4ec54887210d9e) (w 0x17e33c87b50cb2 0x170c02f88c10e55 0x88c11386b1020a 0x4ec10d821d0456)) (q (w 0x2d406086790bd6 0x1ed432c85530ab6 0x1f6c07c87110c1e 0x1f6c07c405f8e5e) (w 0x196453e86788447 0x17a460c0b50f6a 0x230411386b101fe 0x3e433c80c10bd6))))))))) (q (q (q (q (q (q (q (q (w 0x20e439f405f8fb6 0x14bc23c87169183 0xda40c7851f09a6 0x41430685c107f6) (w 0x226c204854d01fe 0x3042f4897511a6 0x15342ad80b5151a 0xfec45d871d0812)) (q (w 0x3fc082860d0b82 0x17a409d897511a6 0x153432b8a8d0e3e 0x17c20487b50ab6) (w 0x63e3ed80f90182 0x19da2a6c1b912e9 0x63c02f889b8812 0x63e44d867880bf))) (q (q (w 0x1ed4461840910dd 0x28541c6486f8866 0x10ec1dc489b8766 0x108409d85530aae) (w 0xed41e987889177 0x226c45d48c3801e 0x234e21984a30e36 0x234c20488bb0e55)) (q (w 0x10cc25180c51136 0x226e02f818f0fb2 0x22ee2e184090b81 0x21bc46185251135) (w 0x2d402f87d90182 0x17a202fc8c5031e 0x195a437c5eb0812 0x17c44dc6590812)))) (q (q (q (w 0x1fb406087b510de 0x1f6c07c80c5018e 0x10b44fe873280bf 0x293c45f47db8856) (w 0xc5c2ab88c38a52 0x223c21288c5083e 0xb0c3da82f1018e 0x234e02f88bd11aa)) (q (w 0x248a44dc7b51135 0xd4c44d88d313ce 0x1f6c45e82f111aa 0x29bc491405f80be) (w 0x1c62469c2f111aa 0x1c6a476c7290812 0x1c724f3c72b0812 0x225a50ac8730812))) (q (q (w 0x1ebe00783530f5e 0xb6c44bc32106a1 0x1ebc17882eb0f6e 0x4ec21c47af801e) (w 0xb7417888bd0f6f 0x226c0c785530aae 0x78c53f4a21889e 0x14ac4f381650a8e)) (q (w 0xe0c1cd8399118a 0x28841a983b90956 0x226c0c7855b049a 0x31c06287ed0f5e) (w 0x1f6402f88ed0446 0x291e0e887649443 0x22f409d8421086d 0x231421289e7150e))))) (q (q (q (q (w 0x113c51088bf0a52 0x63c3da85530aae 0x3143f6800f1136 0x285221bc223018e) (w 0x285610f822d0a42 0x288638e84090e59 0x22f4225c2f10895 0x86c44d81330276)) (q (w 0x154c2ad8437142a 0x30443780b5031e 0x29f444d44378446 0xf4c510822d016a) (w 0x30443787d90f5e 0x31c06287ed031e 0x17c4768223086e 0x107c461842480bf))) (q (q (w 0x231402f88bd150e 0x10dc1da8355062e 0x3c44d87b50aae 0x88c06380c50fda) (w 0x88e0da897480bf 0x101c10282af0485 0x59412844378a3e 0x17e02f886c8f5f)) (q (w 0xefc1dd802310cd 0x84011844c8fdb 0x16444e818e90cf 0x21be45e889b00be) (w 0x227616787b3141d 0x231444d816510dd 0x154c2ab843a90df 0x12da21dc89b0276)))) (q (q (q (w 0x6ec476836b029e 0x67c0a7c89b036a 0xefc1de839705b6 0x10840c7813b0876) (w 0x21bc45f852913ce 0x22ec45e88c5113a 0x155c2ad87d91136 0x1c407b87f900b2)) (q (w 0xb6a0c7c05f10da 0x6ec0a788ed1076 0x226c3ec87f9036a 0xe5c43680711176) (w 0x17c07b83bd077e 0x11342668424829f 0x1fe40c782f11246 0x63e02f886d01ee))) (q (q (w 0x67c43682f1029d 0x4cc02c85570ab6 0x52c02f889b031e 0x21b403e818f0f6a) (w 0x2c064405f80be 0x4ec392414b8006 0x263c1858352829f 0x1154223418f86de)) (q (w 0x154e1b7881a8877 0x1e822abc4d510c1 0x2e4440405f80be 0x1ed603e884e8f43) (w 0x206a3ecc32b0649 0xc2440d48618616 0x124025887090db 0x12e21084c08093)))))) (q (q (q (q (q (w 0x19b2437c45f0965 0xe023fdc77f0ff6 0x17ec35743818ada 0x53e0a7867890e3) (w 0x1bfa440c503127d 0x15f244dc6770a06 0x15dc2c0457d8ab6 0x1c2c4416b82d6)) (q (w 0x1a2bbc73b001a 0x189a2c0c1c70382 0x227634c800d000e 0x22ee00680070c65) (w 0x22f6312829f0c4d 0x22fe34a829f0ced 0x6b2461c2a312d1 0x340038117022a))) (q (q (w 0x153c20c48c58262 0xfdc33b48ed8ab6 0x6b401d89ac92d3 0xdf44c049ad835e) (w 0x283e008889c93cf 0x7ca50ac31b0af9 0x2312510c2630a52 0xdf426148c58022)) (q (w 0x29be1cc838c94d3 0x18aa53ec36113a9 0x5d40038a7f8022 0x2362544c6b502de) (w 0x29fa46cc5550a9e 0x29fe35a8007001a 0x29f62ad855914f9 0xa4a546c07b0c55)))) (q (q (q (w 0xccc432429381f6 0x6b2547c4b50972 0x55c1488a9184b6 0x8143fd824510b6) (w 0xa4a148c52d0206 0x236426a86bd0a52 0x6340c988350d76 0x1afc148815314fe)) (q (w 0x1adc29686b5043e 0x22c2148c2050206 0x5240d6429380f6 0x29fc0c4818d0526) (w 0x81414882410ff6 0x29f435742918206 0x1643fe85b70d76 0x6b40d981c3038a))) (q (q (w 0x1a2c3fd8a7f1512 0x161a149c66d053e 0xc6418e82df09ae 0x24441a189a10a1a) (w 0x15642aa854f08a2 0x1aea16fc35f0ab6 0x23c35882df151e 0x1bc3fe81170b6e)) (q (w 0x6c40ba805900f6 0x1a9c354821f035a 0x1fec29686290d66 0x494336829f0d16) (w 0x90435f815b02ae 0x39407c42418206 0x1ada18cc0bb05bf 0x6ca120c1030482))))) (q (q (q (q (w 0xa7c345831d84c2 0x3e408187fb0cda 0x6cc0ba8123017e 0x1a2c12082930d52) (w 0x40c3fd866d053e 0x1d403d81228687 0x1fec354834308a3 0xd0e08182410526)) (q (w 0x1ff426bc4211235 0x14a407c86bd0d5e 0x2ec072826302be 0x90414981ff0686) (w 0x1564336829f0d16 0x90614881030d6e 0x45a148c0751519 0x6b40d8817100f6))) (q (q (w 0x14a43454293838a 0x1af41a1c66d053e 0x299c50a86aa8b0f 0x36c30186b10d5e) (w 0x1ec00180f901f6 0x1fec0a48029017e 0x90612081530206 0x18aa314c0dd1429)) (q (w 0x1a2c359c0e501ce 0x1fec3368143053e 0x23661af841890b7 0x1ac407c83fb0ffa) (w 0x40406886030b6e 0x216c2ad854f01f6 0x275242dc1030482 0x24462ad855906be)))) (q (q (q (w 0x1acc518879b0d15 0x3e449c87b5124e 0x156c2a786ab0ffa 0x1ac41fd88d907f6) (w 0x40406886030b6e 0x40c2ad854f01f6 0xbe2120c85b0482 0x2444357479b88f6)) (q (w 0x40c12086b890b7 0x55c0a981ac8483 0x268618d83449273 0x19b414f85270d15) (w 0x90608182410d82 0x1d5231fc4d50c7d 0x2a2638f86fd1222 0x3e2546c48114a1))) (q (q (w 0xfdc46c4a9380f6 0x2a6648885b2952f 0x26642ad854f1129 0x19dc120829b053a) (w 0xa6c07c80fb0bfe 0x90414d86790482 0x9843354a9b81a2 0x90414d8a9b0532)) (q (w 0x19744f38674953b 0x14a40d986850052 0x1ec073867101b6 0x1dfc40083f701ae) (w 0x38c2ff81031472 0x2a6c14c866b0cee 0x35e54e82410536 0x9060ab81530355))))))) (q (q (q (q (q (q (w 0x1dfe1af83690ded 0x2a6e1fa83f70c39 0x1a443008a150d29 0x36c0738a9d8d3a) (w 0x36c0728a9c953f 0x189c50a87f2953b 0x2a742cf862f0b1e 0x18da54ec0db153e)) (q (w 0x2a7e34b80e701ca 0x1982550c3f713cd 0x156c3cc4aa3942a 0x186c1e885d4954b) (w 0x1c741e885e8954f 0x156c2a789329553 0x27de06e89f69557 0x1a8c34b83d11555))) (q (q (w 0x2ab62ee86910b6a 0x1a42557c7990d3d 0x3a407c49339266 0x29fa559c07b1563) (w 0x19b255ac89d0532 0x2ade3ce868b053e 0x2ae603d80751179 0x6ac07f804101d1)) (q (w 0x2ae455b80f90566 0x227414f826681d3 0x22f406380e89577 0x2aec0e081ab02e2) (w 0x2adc11b823d1572 0x6ae0058a3081d3 0x1a043398a990cf1 0x1a7448885b49533)))) (q (q (q (w 0x2a6414f86910d2e 0x1a5c1fb8600957b 0x20455e88be957f 0x2adc08281ab00b2) (w 0xa7c34c40e981d2 0x2aaa0d5c01104ce 0xfa2555c3bb0782 0xdec45f80dd07ee)) (q (w 0x3fc2ff86791556 0x1efc0628ab70ab6 0x6bc03785b3053e 0x6ba560c29f032e) (w 0x70455ccac11572 0x8dc11e829f04ce 0x945584ac1956e 0x18a43394ab1822e))) (q (q (w 0x3140a488bf11a6 0x17fc33c8ab1000a 0x5c40d4868101fe 0x19f433882671582) (w 0x2adc11b823d053e 0x234c54e462981d2 0x14062814901f2 0x5c45584ac18d32)) (q (w 0x1a5c5608abb035e 0x1a3c07f823d046e 0x18a455b82b301d2 0xd7c44a88be81d3) (w 0x1a5c07480810d22 0x3fc08286010b6a 0x18a455b855b0a9e 0x1e04150866a81d3))))) (q (q (q (q (w 0x3a607486299186 0x17fc2a7892d117d 0x2adc33c83d101fe 0x35c2ed80e90d0e) (w 0x24ca558c55b053e 0x230c2ad854f0102 0xc0bd4ac187a2 0x6c2561c1530292)) (q (w 0x17741258ac31582 0x19ac46186a301ae 0x2ab60408aac9583 0x50c0bd8a731265) (w 0x153c5608aad0362 0x19ac461824b0ab6 0x3a435183d1010a 0x24ce06b8ab10bba))) (q (q (w 0x230c4998aad035d 0x2ac407480850cd6 0x734557493381ae 0x230c55b855b1266) (w 0x3a435183d10cd6 0x1a5c06b8ab10bba 0x4142da40e99562 0x3a655b8ab101d2)) (q (w 0x1ec03780750029 0xa6c082862a9187 0x98a499c625002a 0xacc12181ff040a) (w 0x5d4556c241035e 0x35c06380f31266 0x296a557c8c301d2 0x14a40d988db0052)))) (q (q (q (w 0x39c499826111b7 0x3a44618aaf01f2 0xf041fc84169267 0x149c1dd85d30b82) (w 0x156c2a782630142 0x234646883ba94b7 0x17041fc831b1396 0x156c293825d0ba6)) (q (w 0x272e2e585ab01ae 0x2abe2ad854f1259 0x16ac2e189cb14b5 0xa6c2db80ff055e) (w 0x20403785bd0b66 0x24cc07280c501f2 0x31c549493381d2 0x1cac48886f89397))) (q (q (w 0xd7c4764a5b8e36 0x35c12e88d091db 0x5d44e58117018a 0x18ec3a74a9381d2) (w 0x1d143a985f10e4e 0x153c3bf841a8c77 0x135c3884ab18ab6 0x2ac4560c6ef0e4a)) (q (w 0xf8c41d863b14b6 0x35c10f85590782 0x2b062ac8ac087c7 0x23b424787770df5) (w 0x2a9c3bc842107f6 0x2b045448ab10eea 0xb74418863b14b6 0x56c22383e3077a)))))) (q (q (q (q (q (w 0x87c2aa82490252 0xf8e074852701ae 0x4437889110e25 0x21406b810d047a) (w 0x1c8c11e8010891f 0x1cdc008463b9002 0x43431d823d091e 0x31404280d707c6)) (q (w 0x1ae414d868087c7 0x35c11b810c891f 0x2a6433b463b810a 0x17942ab86fa8eef) (w 0x87c2aa854f1222 0x211c429483181ae 0x20c62ad88310dde 0x17a438e89250e21))) (q (q (w 0x20c602c80d71062 0x296a476ca890e5d 0x1c9a418c0591062 0x17c43a884d51066) (w 0x1ddc47688310ea6 0x35c29383e30c76 0x5bc0af8933010a 0x694040805901d2)) (q (w 0xdec06280f90352 0x2a4c1c38425070a 0x3a40ba89cb022e 0x153c54b86d0834b) (w 0x296436286070ab6 0x69649981a50d9a 0x394315829b1471 0x3a413081a487c7)))) (q (q (q (w 0x1a0450a8672834b 0x181e33c85ff0cee 0x18ee07c80c50ffd 0x1ff442d829b0eed) (w 0x123c02c80851002 0x3fc4e5863b0102 0x5d449981a501c6 0xa6c3e1408581d2)) (q (w 0x6960cb807b0522 0xa4607380751559 0x98c07988db07c5 0x90412181ff040a) (w 0x3a40428291034a 0x7fc510424181ae 0xabc0d780f504c6 0x3a404282410566))) (q (q (w 0x1f5449686088483 0x2040cb855b0a9e 0xeec1e080ff01f2 0xabc13180c50142) (w 0x904074808501ca 0x2aac4d087268523 0x1642ad85590522 0xefc16e893301f2)) (q (w 0x31407282630142 0x9040748085055e 0x1f4455587108523 0xabc13180a10522) (w 0x3e40428933032e 0x90406280e901ca 0x1ff455588008523 0x3a407280f91266))))) (q (q (q (q (w 0xf8e1488241018a 0x98c10289390485 0x39414883e30142 0x3a406b80850482) (w 0x29fc14e8996810b 0xa4604287fa8483 0x8dc13382a31345 0x28451043e3847a)) (q (w 0x2a9434140a184c6 0x194415185b30cf2 0x27b429387b1091f 0x3a42ad83c10a32) (w 0xacc04283e3025a 0x18ee1628291020a 0xd3447b805305b5 0x13bc2028a1b0696))) (q (q (w 0x10942938083150e 0xe141c383bd01f2 0x14e1628005018a 0xef41a6c02301f1) (w 0x5cc0298117018e 0xb1409680a10316 0x17f4551865880a7 0x181a050c6570ca6)) (q (w 0xbcc050c0a10546 0x39c07283bd0242 0x18ec02980db01e6 0x2141f1823701d2) (w 0xb1414882af020a 0xd36063834c80a7 0x1fbc2c78aaf0c6d 0x31c1e08a2102e6)))) (q (q (q (w 0x14c1df83b9018a 0xa4411b83e3055e 0x2342303c0e9010a 0x5cc12e8117018a) (w 0x146448f848e84bb 0x3141dd83c107a6 0xb041a6825d1442 0x35c2ad85270c0e)) (q (w 0xf8c096823701d2 0xabc08282b3010a 0x28212ec0530522 0x3943fc812111d6) (w 0x97406d80f301ce 0xa441f180e900a6 0x14e14880ff010a 0x28632b82a30ced))) (q (q (w 0x19a433385570cc9 0x87c2aa854f0bb2 0xa8c33c425d81ae 0xfec49743e38cb2) (w 0x17fc3438689091f 0x156c2a782a30bb6 0x14a41f1825d01ae 0x14c04280e90a4e)) (q (w 0x1c7a029c29101fe 0x21654d860d07f6 0x193212ec8c90df1 0x14a4545429187a2) (w 0x15542a7820e8aaf 0xa8c331420f8796 0xa8c32a46078d06 0x264510463b8cea)))))))) (q (q (q (q (q (q (q (w 0x156c32d464d84c6 0x35c15185d90792 0x196e029863b07c6 0x196c331c3f70141) (w 0xf8c07f82a30bfa 0x198c20b465b8ff6 0xf242a780ff0bfe 0x1fec1f1865b0bb6)) (q (w 0x35c029863b0ab6 0x198e43e86868cb7 0x16c62d882a30b65 0x114a3bbc1e904c5) (w 0xa6c133445386d2 0xa6c30147c394fe 0xc6c23947d18bfe 0x25da3ffc5590fab))) (q (q (w 0xa6c35748318172 0xa6c34448338cee 0xa6c2db485b8d82 0x21442348c98b66) (w 0x156c2a7848e908f 0x23460a181b0891f 0x109422348db90ce 0x940d848eb8a52)) (q (w 0xb541bb48ed803e 0x6c401e817a924b 0x55c0a981251272 0x24ce22a84b4925b) (w 0x6ba49cc41113a9 0x17c4bc49a180b2 0x272e102851c92f3 0x14724eac57112e9)))) (q (q (q (w 0x272c2a34a15847a 0xdf449f49cb89ca 0xdd416d493f89f6 0x2a2627c843494b7) (w 0xe344e9800505f5 0x1db602f876c9517 0x14640ad831108cd 0x2a5e22e84469527)) (q (w 0x50422381590361 0x206c195898c9533 0x15a43b04aa385fa 0x1ac240ac8150e5e) (w 0x151a3e4c9010f92 0x22f2552c9c7051e 0x210434448bd8a4e 0x1a0c133836909ca))) (q (q (w 0x19e40e381cd0382 0xa52420c1050b66 0x3a428f820d0a76 0x14ee14f824d0cea) (w 0xad429d81891571 0x19d4074851f1082 0xf0407f86790792 0xa64336855b0a9e)) (q (w 0xa7c12682a10c92 0x14ee187846681d3 0x3a434383d10cf1 0x17aa074c29f0bb6) (w 0x1cb2420c3c70796 0x210642085f70792 0x2aae38083d10bcd 0xc3c23184b1035d))))) (q (q (q (q (w 0x2104555870c955b 0x2aae18d87549083 0x2abe2f283c90dd5 0x2ac61dc830b1285) (w 0x2ae639383c90be1 0x2b062fa83c90e55 0x2b0e0e082890569 0x218a562c03d0359)) (q (w 0xd2c17d486387ea 0x9340818ab6958f 0x1e453b40e981d2 0x2b1656281b094ef) (w 0x2b260ac81550361 0x63a565c0c514ad 0xc943b4418f859e 0x11845474acd859e))) (q (q (w 0x20b603a882c959f 0x2a72568c0e701f1 0x18dc52c80f901c6 0x93416f8ad1022a) (w 0x10b41f0851a85bf 0xb66169843105b2 0x2a7608a8a590c5d 0x2b4633a829b0d59)) (q (w 0x99a2c1c5830b21 0x19ca2c8c1d503a2 0x1e9a569c68306ba 0x2fc3124ad58932) (w 0xb541f04ad78176 0xb1c2124ad9859e 0x169e0c885a6884b 0x29ba4c9c3b31325)))) (q (q (q (w 0x10bc245409f813e 0x237616188dc8917 0x21ba537c5650f89 0x157c43e4adb86de) (w 0x2b7e2b0887a95bb 0x2a32570c40f0309 0x6943fd4a8d825a 0x6ae0d58aba834b)) (q (w 0x22da320c4110c81 0x10444a848b7861a 0x2aee1eb89aa92a3 0x28124fac2d313e9) (w 0xc341274a0589f6 0x194602f8650849f 0xe02117c299045d 0x15b44a24381881a))) (q (q (w 0x18f6205863c928b 0x29da539c00314e5 0x15bc47f4a778006 0x5ae088816a91ff) (w 0x2a922a6c29b0a99 0x140c4a54aa5825a 0x2b3e0928ace9297 0x247a482c55f1209)) (q (w 0x1584297491f825a 0x2b962b2853295c7 0xfb24b0c56912c1 0x103c1f34ae7881e) (w 0x2bae204841895d3 0x257a4bac29b12e9 0x43c54a495f8012 0x21ee2b6887a952b)))))) (q (q (q (q (q (w 0x106a576c48d12e1 0xa6c4ea4aef8ad2 0x1e4e14e879293ab 0x281a4cac56b1329) (w 0x102c44042998532 0x28162078a049103 0x25121ebc3d71435 0x1264526440d881a)) (q (w 0x1e36204878c928b 0x1532503c12d14a1 0x125c48d454d8ade 0x261e20889869437) (w 0x1f124eec56313b9 0x73429147c58ae2 0x29360408a668a47 0x166a322c4f90c89))) (q (q (w 0x15bc3c9440f881e 0xa662b882988b37 0x15723c9c5711339 0x62c244499d89f6) (w 0x294602183248913 0x26fa507c699141d 0x153c46f49bf803e 0x3a614f80e90ab6)) (q (w 0x28b246fc5190969 0x3744f34af185e2 0xc42e49e787ee 0x2bce12582b490bb) (w 0x6c40d980451109 0x2922442c35706a2 0x19cc0d881cb039a 0xa843248ab7110a)))) (q (q (q (w 0x2216074829f049a 0x93455b81051485 0x28ea521c0e9053e 0x19e2524c0290882) (w 0x2bd608285b306d2 0x2adc25c8af78d06 0x3a41ab83531492 0x93414f8a430ce6)) (q (w 0x73457b4885910a 0x19241268ab7110a 0x2216074829f0542 0x3a444289990cf1) (w 0x24d2074c29f0542 0xad214fc55b0a9e 0xd7c2e942a1850a 0xd7c30448858dfa))) (q (q (w 0x62c0bd4a438b56 0x6bc57cc04515ef 0x2bda57dc08111c2 0x219257bc1ad158a) (w 0x154c47c4afd859e 0x10bc25a455391c2 0x133c2124aff885a 0x2bf657e8464899f)) (q (w 0x2934580cacd1035 0x2c1602285749607 0x119a583c0411359 0x1472233c44708f6) (w 0xd84377447b88aa 0xdf45734b098b86 0x2c3603f887e9617 0x34587c01114ad))))) (q (q (q (q (w 0x7040e381310b02 0x3400885948b03 0x1132588c73f000e 0x2b84380479b8f36) (w 0x2c563958b138e22 0x2c5e38584d50e1d 0xd4a58cc39b0775 0x231258dc1b10b42)) (q (w 0x2b7258ec27704ea 0x13543a14b1f87f2 0x15da590c73f0e76 0x442ca87cd09aa) (w 0x2c865908007001a 0x46a02ac0550329 0x10ac003800d0022 0x2c9600881149647))) (q (q (w 0x13ba3b2c1c10ec9 0x108426244ef8736 0x18641fc871a964f 0x8f40e382b49653) (w 0x2cb605c8ae09657 0x2cbe2ad85550761 0x283650682c1069d 0x1032598c3f515bd)) (q (w 0xfec56f4b3387f6 0x156c2a78a18966b 0x28661398ade8ab7 0x105a59bc3c9053d) (w 0xe7c28f4b399082 0xc342904b3b89c6 0x2bf45474b3d861e 0x14741fe852095fb)))) (q (q (q (w 0x2c8a22ec23d08ba 0x285628e8a15046e 0x2a061d380c71501 0x167a58dc0811635) (w 0x1cdc008800d000e 0x440038116967f 0x34003862e9683 0x9525a1c6f10022)) (q (w 0x1404479425581d2 0x2d1624c88f38842 0x18ba5a3c4ad0a39 0xd3c02f86371386) (w 0x147428f84b10782 0x545a3854707de 0xb0400780130586 0x226431249c38012))) (q (q (w 0x18cc45e80dd02ca 0x22742c4858f0b3e 0x1a42310c1230c42 0x1642da835100c6) (w 0x22660cd819f02ca 0x3a444c489d8546 0x2a5244cc89d0cd6 0x2b54075805b04de)) (q (w 0x4dc09e804901d2 0x16cc33f80dd021e 0x17fc335866f0cf6 0x78c06e82568093) (w 0x1b543a4873102c2 0x4e409a869b0c26 0x226402482a30276 0x1c5447986768093))))))) (q (q (q (q (q (q (w 0x1bd2024c0490e36 0x67c02c806306a2 0x1a7434080e90276 0x12602485cb0e8a) (w 0x16e24e84990e89 0x1e0400040498092 0x84406a80ac821f 0x18840fa8007026b)) (q (w 0x440fb8048826f 0x17c0878137011e 0x113c1f78525036a 0x271c46e84550962) (w 0x1414460851d08be 0x7640e889c31676 0xad42a3851f129e 0x4d2024c8090a4e))) (q (q (w 0x124005800d03ea 0x147428f845f138e 0x14942a38b3b1182 0x7444e185050a4e) (w 0x1264a782b503b2 0x122047c0e915a9 0x2512024c2b5168e 0x11544f241358842)) (q (w 0x4dc0258584826f 0x2c8c2c884fd03c6 0x78c025413983a2 0x149c09c8626827b) (w 0x340038577167e 0x10c426e84e50022 0x253c404804909a6 0x1eba024c2b503a2)))) (q (q (q (w 0x9be0f1813981d2 0x2cfc13789cf132d 0x45c13d8a0f04ca 0x1c08a85250aee) (w 0x14144608011001a 0x12414282890262 0x124142828904ce 0x14742a1890e84df)) (q (w 0x126137804908c2 0x9be377831b0e21 0x137607482a30cd5 0x268a2a1c2b30969) (w 0x149c50788c5128a 0x12b422a85850842 0x1c2c48b3f08ee 0x10bc292800d0022))) (q (q (w 0x12411b823d0902 0x265c29181ac8c43 0x340038117022a 0x10bc24080110262) (w 0x1884024823d046e 0x4d42938a0e8a47 0x148c0cb89e50b0a 0x2cfc29285890c42)) (q (w 0x2c8c0068011000e 0x8dc21784770902 0x22a2291c049047a 0x188615185010276) (w 0x14942bb8527141e 0x99c10f85850e63 0x1e060248237047a 0x87c29286210aed))))) (q (q (q (q (w 0x12411b823d04ce 0x1ebc29386988f5f 0x8dc3c080070e66 0x1cca3c0c049047a) (w 0x87c3c0800d0e62 0x12411b823d04ce 0x1494310873a8e63 0x443998527141e)) (q (w 0x8dc133821f0e62 0x65c09b8049047a 0x12411b823d1646 0x73457f88c48e63) (w 0x8f411b8731132e 0x2041bb47318092 0x5240d880890f03 0x52456247af800a))) (q (q (w 0x1ef244ec1211133 0x18dc31283b9127e 0xb042f186330b12 0x52444e8ac5058a) (w 0x2a9455945e380be 0x178c001800911da 0xf2457045e393ae 0x1ebc2f148bd8172)) (q (w 0x149c2a3810f0662 0x12dc28a84550a32 0x8f411f84b513ae 0x14940e8805f0092) (w 0x178e29187310512 0x1d2202ac17d00a9 0x3c0be47af8a02 0x3be0778aa5032a)))) (q (q (q (w 0x1d2409d85010871 0x2844340417d8d0a 0x8620cac4f90f6e 0x19fc460c1e309fa) (w 0x13740be81950d36 0x19ac0b2868082fb 0x5f602d817c832b 0xee452880c901f1)) (q (w 0x2d41dd48f386aa 0x23cc16e881b02fa 0x154001800b00ee 0x100c1cc819706ee) (w 0x146407781050662 0x275c25b844f08aa 0x87c2938539096a 0x14940e88049047e))) (q (q (w 0x65c29187310512 0x145425a40558bc6 0x74414480550a8e 0x12602485230e62) (w 0x1d2a02ac5690831 0x2794077c6870c42 0x87c212875d0d46 0x100e2b4892e82fb)) (q (w 0x148e02f86970bba 0x1c943ba882b082d 0x100c2fa45e380be 0x17c2398c05f0e56) (w 0x1cc409a87270806 0x100e02f85230bc6 0x283c2bb81350b09 0x340088007167e)))))) (q (q (q (q (q (w 0x10944f28403046a 0x100e02f810f02fa 0x186430a81350c25 0x1c522f1cabf07ee) (w 0x1c5c38d8695026a 0x1cac09a87248e63 0x2afc2f188f38e4e 0x43c21289e50e62)) (q (w 0x1c31b45e380be 0x1a5a398c00d0022 0x4d42fa48f391e6 0xf4449fc5f10bba) (w 0x27944798aef0eea 0x100c0be85e30212 0x5f602f810f084a 0x1d7435186210d0d))) (q (q (w 0x100e3ba893f07a2 0x2bbc3ae80ef0d45 0x54c22388f30806 0x1094087817d0476) (w 0x22a2077c05f043e 0x1a1c0bec0e909fa 0x22a211dc75d0d46 0x2bbc11d440381d2)) (q (w 0x100a2f1c05f043e 0x17d42ed88a989e2 0x178c11d83d10bba 0x6ba11dc133043e) (w 0x178e001802102f6 0x1cac39688a90cf1 0x4cc11a823b0d2e 0x3bc4968af7118a)))) (q (q (q (w 0xd5c23b842f043e 0x150c24082b30972 0x3be29285270092 0x5211dc53f0969) (w 0x1c8c3984543801a 0x4400385848e63 0x1572454c733001a 0x2a14392493f8ad2)) (q (w 0x137433c86970e4e 0x23cc4ef84dd80b6 0x3bc11d82b491e7 0x65c4f288f281df) (w 0x23ce02f810f084a 0x23ca2bbc0110aed 0x7340ea85250a4e 0x4ec3a548f381de))) (q (q (w 0x1e940cd893f0d0e 0x17c24c816513ca 0x24bc2f8494581d2 0x18542b483f70206) (w 0x109402489450ea6 0x43c0ea81b50a4a 0x73429388f300be 0x148a497c0ff01de)) (q (w 0x24bc3518abf0206 0x148e07f85270092 0x126427880e9127d 0x1c5c38d86950e3a) (w 0x43c29280490a46 0x73429388f300be 0x3a44b840ef81de 0x94e07482528a47))))) (q (q (q (q (w 0x23ce3e484e5102d 0x157247ac37d11e9 0x140c385492f81d2 0x17c2ae493f89fa) (w 0x10c4216851a928b 0x1a0409d8744929f 0x1ae24d1c19f15aa 0x1bd24e1c755054e)) (q (w 0x1bfa4e7c49f0932 0x50c4ad49df87ea 0x111c564846692b7 0x148e24685229423) (w 0xaa202ac3f700a9 0x1ef2283c5330a0e 0x6d4537453381ca 0x29460a08a968f7b))) (q (q (w 0x1594542c0e90551 0x62c5474a9584da 0x7143184a979266 0x15944974ab38392) (w 0x2cee2b282a8925f 0x200a5a3c31b08dd 0x2d2e05a8b4981b6 0x29323c9c7930e11)) (q (w 0x28b40018b4d8052 0x8a454a4b4f8366 0x2d4e074894496a3 0x1c142808707092a) (w 0x2d5635685650cea 0x1c041fa8adf0f25 0x3a454a87e300be 0x1c1c37f86ad04da)))) (w 0x1c023c9c69316aa 0x1e4a1f2c05f07ca 0x21045774b558206 0x2d5e380805f0e1a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,6612337908430164117279736798462024),(14,74962256293719262833090758),(21,64987400504012844940984455),(36,139104932995265),(37,4353954082181329248306),(40,9334975834338937225364),(41,14429921343),(42,4464548966684720496669),(45,15435948079),(47,95),(66,138548934877277),(71,481917598943272974),(79,133055739748507),(80,11677679679),(94,1121523315976560841),(107,12416393279),(116,516155),(119,139104396050625),(131,11879637135),(135,102266259095598),(137,531485236149411875),(138,873790146729820294),(139,873792345753075846),(140,873796744135131270),(141,124804368777350),(142,14315123789751604543522),(143,873791246241448070),(144,873793445264703622),(145,873797843311214726),(152,107214464712872),(154,4243237584543737667631),(155,9187564043226314031272),(156,481918149437308975),(158,35667591841229449202196535),(159,8744783628215627874498),(162,95668787273862),(163,126455515512999),(164,126455112851590),(165,117657945956491),(167,126450280030247),(176,2170465435547780508135207559380998),(179,8596759265629327753272),(181,163425616307353245215308726278),(182,10994736874783114616842),(187,102266259734699),(188,95669055742090),(189,102266125508746),(190,517946396499173414),(194,4243174525351855054870),(199,1135039611141693582),(202,102258205646891),(210,105562915332159),(213,837768498281513023),(245,9003105606938620502163),(247,102266997989527),(248,133053390684339),(249,133052988022930),(250,133053390676114),(252,921064870356481043704182374482),(254,9187564043226314367183),(263,37783396492984789552783385),(273,6530723898583773798425),(279,576496490391183385),(281,1116928445541433369),(285,1139543212446687408),(288,7084360467906450227263),(291,136352328261784),(293,136351858401432),(295,14564319433),(297,32989308665882),(298,32989308600346),(302,9298248997517256466510),(307,98967590600758),(311,113256879095883),(328,37783396492990287110930457),(329,8892204438074592379026),(332,5050916748228279694519476251271227),(335,563003285641355293),(336,1139516820946329776),(339,562985691509096496),(356,1121528813870399686),(364,136904567341208),(367,56523739179593322934091839),(370,1121523865061171369),(371,6612357715470792692375182931247176),(372,34760676084064395415216207),(374,13761568335255637671942),(380,963883583378350214),(381,1035941177416278150),(382,69521130771167260737863874),(385,1135039612819472587),(386,1139547609419415733),(396,102814606057614),(398,842269348727054478),(399,12175328513094859710474),(401,130305953980554),(402,13691871370),(407,9187582063123053093072),(417,133603548201023),(422,118210855911559),(433,9187564043225576104141),(448,62128917250127),(452,133055269994707),(453,117661972979858),(454,133055135768722),(455,133055269986450),(458,977398781045178520),(491,1121529362552316105),(495,14563532854),(497,11677728831),(498,64682254278877612091875345),(510,1135041812513890484),(513,4353949547791953354790),(514,16913244316),(515,136905573990569),(518,62128917282895),(519,517964540790104138),(526,134706416214162),(529,1884387),(530,1982691),(539,1121530462130905240),(541,1121528813870399654),(549,1044962121573064870),(552,873797845257437327),(553,38690238422646651494293521),(558,76171514204268461733347497),(561,1080992019110232232),(562,1117020816129196200),(563,9150666051479267508390),(566,21270183525948022788615549289702842450),(573,1121530463808970936),(574,13429788193594314162220),(579,138554573168812),(580,131957301805227),(581,138554371711148),(583,4612231007312841777177),(592,117572168528153037779877934),(615,1859763),(619,34760676079558595959185450),(620,8892357580805304344770),(621,13724936103172250435636),(622,1035930175319441455),(627,1121515068766748853),(629,1135043461982863572),(630,1117027414004367540),(631,1135041812513841332),(643,316950433453568352311151411260),(645,941365585509941441),(657,4612217505313006010427),(665,7896048721899419648086),(669,1117024664621293736),(673,564555065922452710034360025104),(678,508942495712141337),(681,72846267097939447437975686),(683,968382784086392978),(685,508960090381344785),(691,16644964481),(697,14351864145614343323654),(698,8486466158039661658246),(699,8929251051358054056050),(700,3187015),(701,15089887040847405711394),(702,3579078218551902052378),(703,1139547611231617208),(704,8412584591307564245134),(705,2711851),(706,1035908187906162790),(707,105560767201343),(708,1089951383434608754),(709,1080944184179867760),(710,15052993570294320398402),(711,702641815480746012),(712,1085473625149415478),(713,1040450275608019079),(714,1116972981198831736),(715,4243165518152532975645),(717,62126769504303),(718,596757225045801650684908077250),(719,80273610948714),(720,136355079839911),(721,76171514204269013099806900),(723,15906513073),(727,544971292731129894),(728,95667175809040),(733,4612167936026263920666),(747,684627416971264024),(753,6862981525173181931655),(765,68725987041368),(771,131953073193023),(783,1121523863249158325),(784,4243215040154167599151),(786,80273610948662),(787,837749804301860922),(788,12483674175),(789,864771402066083904),(790,517964540790104090),(791,927821796849270862),(792,963869287847886934),(793,80273610948698),(795,80273610948704),(796,64080595611984007657504902),(797,117659421818943),(798,436896997308817433),(799,38690238458685344318980125),(800,3948067152569081397327),(802,4722884455657577889854),(803,1135006073687965820),(806,6936818043812565958807),(808,1135039060446134318),(813,12416565311),(814,7969961822627082592394),(817,74958123745603059991412790),(857,864793943195304000),(873,13825335350),(920,98967590600800),(945,783705507583754289),(946,869297544769167533),(947,1026942225639678146),(948,113813011112078),(949,118761685925959),(950,563003285842886721),(951,131956831797359),(952,4722659250934043238417),(953,35667370426252419142180911),(954,1117019161626460249),(955,6936818044362321772691),(956,1117024659184681049),(957,38689795484596856279998481),(958,1117012018828288152),(959,1080977166776803345),(960,7711657867097484165263),(961,74962256293719262832951494),(962,972895730972352647),(963,1026940026280878283),(964,68916778559838786648817806),(965,68916594069877852527411339),(966,436899197540114461),(967,33249260347934903160397866),(968,86322065752118),(969,963875885856825430),(970,1080949679992873053),(971,8855139778499468304443),(972,508960090515767313),(973,8523413693231168536710),(974,12482781247),(975,131956831281259),(976,36574359866791184122036249),(977,16644751479),(978,16644882551),(979,33249407921889691860066318),(980,4722911471757179936848),(981,932354531118497878),(982,4612122919274195460125),(983,1089997561647743031),(984,132506722082992),(985,118211527385238),(986,127007553347719),(987,35667370430758767548620847),(988,4722929468561355661368),(989,1121523864993988761),(990,97315168198715),(991,78620316319790),(992,9297816617319285096494),(993,864790096045735999),(994,563003284097818672),(995,105565599572026),(996,16913006721),(997,12885958746),(998,1134987379708313724),(999,1040449725382910154),(1000,105563585765404),(1001,657604169670852686),(1002,4058770143805837008938),(1003,6825826766117115576342),(1004,14832722058),(1005,125908511481958),(1006,136353267245134),(1007,117660630048832),(1008,792729753295634571),(1009,1117010368217661497),(1010,136353803870262),(1011,136352327532601),(1012,113811266068650),(1013,14315123807345938333762),(1014,8486470663288824971407),(1015,118207634554970),(1016,864771402401169472),(1017,102814740168794),(1018,96217603424395),(1019,102816082477195),(1020,14430003350),(1021,12886327359),(1022,105562713473087),(1023,3984978655114472972330),(1024,12885688383),(1025,113811198787734),(1026,136352327721024),(1027,16643973216),(1028,1085473625686343855),(1029,576514084792098896),(1030,133055471313042),(1031,9298028305192797995054),(1032,1139547611231748312),(1033,9187528005075795230806),(1034,16913465473),(1035,16644571265),(1036,16644055094),(1037,1035945575462789254),(1038,1089997560506671187),(1039,1134992872366907451),(1040,8929061886975671803965),(1041,842269348726947979),(1042,864793938631483456),(1043,1134992875118403645),(1044,15503745190),(1045,136354877939814),(1046,102816149790859),(1047,932347939015483531),(1048,35666890743346460969328665),(1049,12885639231),(1050,74962293209726508034556072),(1051,16107036775),(1052,16711983288),(1053,132505715417264),(1054,8855414550312466382990),(1055,16107552879),(1056,136353804386393),(1057,7449870383),(1058,11677851744),(1059,16912711773),(1060,131955691233424),(1061,1116975727226069046),(1062,35666521691354353029660697),(1063,1040445877024571527),(1064,562985691710423069),(1065,3948026620722459328591),(1066,4243030393119402549274),(1067,132506721845357),(1068,9298244482376448442537),(1069,138551351017535),(1070,102265051635847),(1071,7084382987553988771984),(1072,1049465171377447046),(1073,38690238436166247341891675),(1074,138554371571884),(1075,127008760782983),(1076,4722929492202868924445),(1077,35667554709024130031992854),(1078,1035947225669755014),(1079,1121528814205796553),(1080,864759854442152000),(1081,136345884762167),(1082,1116998267818156087),(1083,4243246592293017018410),(1084,1085489020191482032),(1085,4612194984015663169596),(1086,4722929499351238279228),(1087,936862532081139847),(1088,436896998114123801),(1089,35665710034614558912618518),(1090,9298086833846011830353),(1091,52896777140706607834316860),(1092,6161743979463638966294),(1093,797207507151339576),(1094,1116976274834137143),(1095,1040455772025503878),(1096,76171218835662161023672476),(1097,9150422825756194070571),(1098,4722803383716654219293),(1099,936862535705018507),(1100,8486295003659353809030),(1101,14362271834),(1102,569511057467568374968153686150),(1103,10335928343),(1104,4722911454162846146608),(1105,35667111987164711735410735),(1106,96216797241383),(1107,4722659250934244638749),(1108,1035926881885814886),(1109,1116999922856960055),(1110,1117027414004408500),(1111,5571448169104933314598),(1112,103915594293390),(1113,96218677321870),(1114,1117010361103884343),(1115,133055337078985),(1116,1085497268072218825),(1117,8412526040113757700186),(1118,4243188036150669795353),(1119,12482986047),(1120,4243030392569445408790),(1121,96217066496016),(1122,8412526042313250930856),(1123,35666521691354353029759001),(1124,105562780459024),(1125,1080943079768596527),(1126,9150449786876590481433),(1127,113810661916807),(1128,1040428282691043463),(1129,8523422700980246069390),(1130,1040449725315760270),(1131,7084252354570109820987),(1132,4722803383716721319953),(1133,1040455770549117063),(1134,1026942225639629000),(1135,9187564045974489211056),(1136,114363102478511),(1137,1085485721589465289),(1138,118761685573767),(1139,8855301946026721869968),(1140,74962293209726508034818248),(1141,1044962120163614886),(1142,96768768532615),(1143,4612231018861204095058),(1144,76171514204266814009647305),(1145,134703060787329),(1146,35667591841220652035432503),(1147,75264635363109006095352008),(1148,113813011087535),(1149,963856087936098331),(1150,4722929492202801815581),(1151,563012080190840849),(1152,138551351058529),(1153,977398780709625990),(1154,4612231017211601076286),(1155,4612217503663067455550),(1156,544971293200973880),(1157,4353940568632795340862),(1158,73752592532275843088703636),(1159,1085497268139204777),(1160,32342344752912631104413710),(1161,563012083009732682),(1162,1121528813870252208),(1163,1121523315976626377),(1164,9298244508218461757648),(1165,4058765635258407313450),(1166,571997214079711165617330774162),(1167,72846340898429289400500397),(1168,4722861935459813539895),(1169,1040449725517127830),(1170,959381633421082768),(1171,114363102093451),(1172,114363102445713),(1173,3948026620172099510298),(1174,102266997956777),(1175,4612217503662865915963),(1176,623997044324460250020454170818),(1177,1121528814205984944),(1178,4722929486155689426973),(1179,113809789468811),(1180,4058765631409378418702),(1181,9187577559523492823249),(1182,1085463728604979342),(1183,133055269232695),(1184,4612095880082298912797),(1185,69521204589670402503540930),(1186,70376663924798),(1187,563016480385097753),(1188,6825871834553210798184),(1189,4722911482202070376473),(1190,72846340848885295855566992),(1191,16711983320),(1192,4243215057748501389391),(1193,563003285842837578),(1194,1040450275608486035),(1195,1121523315976634537),(1196,70126220951341723301773506),(1197,1040455772629491847),(1198,1121530463808970968),(1199,8412683685340961161351),(1200,4464548950739855573017),(1201,977351494393905244),(1202,35667259750294327170621519),(1203,3468402267055859392541),(1204,53332555513885),(1205,1049444828667314345),(1206,1040450275608510671),(1207,1121528814205984976),(1208,4612217505313207337022),(1209,544971293200973849),(1210,576496490122706969),(1211,4353868498943659786262),(1212,53332488683585),(1213,576514084523606095),(1214,576529478290464856),(1215,508960090381549647),(1216,436899747497394202),(1217,4722861930511541452855),(1218,576529476142719032),(1219,4722897966455654572094),(1220,576514084456497177),(1221,1040449725382910156),(1222,114363102494918),(1223,1135039612819472588),(1224,9187573055923462799573),(1225,14564352151),(1226,72846488431799445993537592),(1227,810743601982406702),(1228,644068078464188462),(1229,76171514199764864455123152),(1230,4722884457306241294398),(1231,7932973744041195815046),(1232,96768768688143),(1233,69517293190793009358561294),(1234,3468402267056396263453),(1235,69521130771167260804972683),(1236,69521130771167260872081602),(1237,1089998117913944265),(1238,7158129430352400441490),(1239,1085497268072095913),(1240,4243246592293017018442),(1241,4381495706021261461097490666356870),(1242,3948026620171965292614),(1243,121509726724252),(1244,4722884457306845331518),(1245,616566985868164851538708725954),(1246,4722659250934244573213),(1247,118211594018951),(1248,8966158069548157419667),(1249,9298023762556145303600),(1250,118761685926041),(1251,9335079443521531822237),(1252,132506990485703),(1253,9335174027362191507637),(1254,13466573562360965169186),(1255,13825335343),(1256,65289926782530619156545607),(1257,1089989871509602502),(1258,436884901674221593),(1259,132506990485680),(1260,1085494518957547718),(1261,1085494518957662409),(1262,563003286044147741),(1263,963839046244343894),(1264,833236304170303548),(1265,127008090284167),(1266,1044962122310992040),(1267,4243188036150669828125),(1268,136905574121529),(1269,75264524651118265860980930),(1270,9187505488733838868674),(1271,1044962122311000233),(1272,70126220951343373106135234),(1273,9187505488733100589209),(1274,9298280542513911234761),(1275,436899197137412125),(1276,1085463728873414798),(1277,8892380097151891718286),(1278,1044962122311327951),(1279,119305401016411),(1280,72846377854976078946623630),(1281,9187523510829668040878),(1282,517963990832963654),(1283,9150670557827942441133),(1284,1085463729074946190),(1285,1085495067505270953),(1286,8486479672687237652682),(1287,837768498281513018),(1288,74962256293718159898493070),(1289,118207634554934),(1290,9187577554575019221164),(1291,9039931532844889342146),(1292,4612194984015327404061),(1293,481939042305957930),(1294,936862535503929483),(1295,95668787273871),(1296,6936818043812565958802),(1297,6825826766117115674662),(1298,114363102445743),(1299,114363102503051),(1300,1094493471136465043),(1301,16107036726),(1302,1035924132972314758),(1303,932356736584630410),(1304,837765749099577482),(1305,576514084523597841),(1306,16979017782),(1307,6862981525173181923466),(1308,102814740168758),(1309,128108541042822),(1310,74961370777929629404176438),(1311,1040428282691272873),(1312,869298644482064438),(1313,7600761199081552486428),(1314,1085497266528559277),(1315,1085473625619234989),(1316,15637995687),(1317,3948026620722459303962),(1318,113812742463626),(1319,4058765635257266298927),(1320,1121523315976298665),(1321,6161743979463571816470),(1322,10536878144),(1323,7158124910807975280774),(1324,13893132463),(1325,72846193301957052991029393),(1326,8929192519404828639367),(1327,968356942811578464),(1328,72543260848257297793810571),(1329,102261024219179),(1330,8486340039654755123334),(1331,932353986262057098),(1332,4353954082180255375410),(1333,1026938926433427591),(1334,837765749099683982),(1335,68723839295536),(1336,8892127876879786115216),(1337,7933032298534611050635),(1338,8486416600847547981958),(1339,968388282986913931),(1340,9187577559522083479729),(1341,7711671320714378879023),(1342,34156102417216049057505294),(1343,864790096045736000),(1344,968357492902936600),(1345,1040455773166624934),(1346,576496490458341432),(1347,8523413693780991524998),(1348,4243246590093725286470),(1349,599232500218713724553526886600),(1350,9335169526511208620205),(1351,1135039612819210412),(1352,851283145722814630),(1353,131957033476281),(1354,68723839295544),(1355,76171514199765414411894955),(1356,1040455770481959054),(1357,1134992874514653275),(1358,6457112607209724887118),(1359,85221144526906),(1360,4243188036150669582362),(1361,569519219118951960798557651078),(1362,76473561164692741804105885),(1363,9150287705671201398812),(1364,1116976276981891161),(1365,1134975281925840971),(1366,70428415436174596618125454),(1367,7896134288640320413774),(1368,70428415467721786926940354),(1369,8892294512816187367510),(1370,58035302341040122541260863),(1371,12886425663),(1372,83569997979735),(1373,1121529363626123465),(1374,7600896307069970800654),(1375,837755298839748666),(1376,1089954680358510679),(1377,1139516820946280621),(1378,96768768655499),(1379,8486443636193032790150),(1380,128104850071694),(1381,64986920929199874894807174),(1382,113812943519882),(1383,1135044011469701289),(1384,117660629778495),(1385,1080977166776803382),(1386,3947882487389555646478),(1387,84122774093878),(1388,119311374590104),(1389,1121528814205788361),(1390,563016481593065532),(1391,563012083009683516),(1392,517963990832963606),(1393,563013732679909468),(1394,563013731270271036),(1395,409875400350056474),(1396,414381199336292426),(1397,576514084792131664),(1398,4612217505313006010430),(1399,544988887534731344),(1400,64987400652645378418655366),(1401,9150454358653925695640),(1402,106110456045622),(1403,1067455378080784550),(1404,130305752514731),(1405,8744693553472757694639),(1406,623996742093045888653330841768),(1407,16175112368),(1408,69521130766659259036942470),(1409,69521130766646064897409158),(1410,69521130766643865874161798),(1411,7158129430351393734795),(1412,927820695659610193),(1413,517963990765748250),(1414,936862533691826311),(1415,4624869764775942602002249773301894),(1416,1116991675178483832),(1417,963833548619055126),(1418,1089988764011003926),(1419,9298249001915302977622),(1420,1103500670391722134),(1421,9150634513636217192623),(1422,68915893012529460567990440),(1423,4612231017210325729309),(1424,76171477310752275358351477),(1425,124806650757288),(1426,564559297457987292910505246854),(1427,4353949574183386759218),(1428,1089956880120168541),(1429,1121502422705234089),(1430,4243161012903638130713),(1431,391858252256108566),(1432,4612194984015663161404),(1433,563012082338488349),(1434,4612194984015662907421),(1435,4612122915424226746393),(1436,74961296707188075134697564),(1437,562985691710455864),(1438,136903225057464),(1439,98967590600810),(1440,68915929865476964667949194),(1441,927840490828922958),(1442,4243233079294842822703),(1443,4058770143806306869327),(1444,113811198754843),(1445,113811197747223),(1446,932341341341433991),(1447,1035941725494132878),(1448,563016478237351991),(1449,70376663924795),(1450,963872585107349590),(1451,1117010365533306960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577435,get4 s2577435 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577435 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d6627082370a3d 0xda43cc8b570782 0x16fc5aa805f0e02 0x71c0e086310396) (w 0x2d563c981cd0e12 0x25045abc0ff0c15 0x114a4a0c1e301d2 0x250437f44538ac2)) (q (w 0x19d45aa870b0f26 0x15841f249418d26 0x94e47d825287cb 0x1bac57dcafb096d) (w 0xf941ab835f0e12 0x182c2b183fb0832 0x3fc02f87010b7e 0xf964a08793020a))) (q (q (w 0x1e4e4f9899105b5 0x250610081ff1011 0x28ea5aac5710555 0x4cc0d64b5b8042) (w 0x15c44de4b5d82be 0x2d7e24a8704937b 0x222a5b0c5710e01 0x179c1138b6101d2)) (q (w 0xf94292870e9117 0x100e099840296c7 0x1c1a5b2c0810362 0x24fc5b286eb092e) (w 0x179c1138b630e16 0x19d435680fb1116 0x2d8c49f8b530d26 0x1a4c3568b610cea)))) (q (q (q (w 0x215607488548bcf 0x94e38581e304a5 0x182c135867516c6 0x179e35686930bce) (w 0x2a12129c52504a5 0x15437f488b84d6 0x17c38680ff0c16 0x72c2df870106d2)) (q (w 0x1562f381cd0e12 0x149457b84030e15 0xad445a82090a8e 0x94a201c693050a) (w 0x179c34982650516 0x94e33a83e50e1e 0xad4081892d0491 0x1c3c33a840304a6))) (q (q (w 0x1543d185e707ca 0x15a40818b3880ab 0x1c342f3805f0e02 0x1c1a02ac05507de) (w 0x15740248709091a 0x1c2449f856d01d2 0x17c38085250092 0x1c3c2f380550cea)) (q (w 0x29ba02ac69307ca 0x277c14c42538372 0x124c24e87090e0a 0x100e1ab896e87cb) (w 0x8560cd821504a1 0x9b42b280e913c1 0x14841d0891e8bcf 0x1c24409847b151e))))) (q (q (q (q (w 0x85245ac7050d92 0x9b459d421581d2 0x277e34980e90e1e 0x277a4f0c92f0e1d) (w 0x19524efc6ad0fc6 0x140449743e587ca 0x9b410a492f8e0a 0xdd43c98242842b)) (q (w 0x2a3c25c83330256 0x204c2df8933159e 0x6e40db88b50e12 0x1c1c0b28215036a) (w 0x24bc21989e1127e 0x17c38089df07ca 0x19d434986c90e06 0x1ab438780550caa))) (q (q (w 0x20ec19a82da836f 0x3a41284375896e 0x1c1a1f2c1e304a3 0x3fc47d47938932) (w 0x1c1a409c1b70d26 0x204c07f860b0b76 0x1c3c02a86550d26 0x16ee29281b7836e)) (q (w 0x1362409c47f05b5 0x1e4c2ae48b589c6 0x15432a80e911f7 0x149449f88fa925f) (w 0x1c042b8805f01d2 0x195433a86930d5a 0x16fa47dc1b700aa 0x24bc34949df820a)))) (q (q (q (w 0x1c342b487a300be 0x24fc2ae492f8e02 0x19d434980e90b76 0x15432a849300be) (w 0x24bc02487090ada 0x15638088fb036e 0x21520dbc39f06e9 0x120c4f5437584ca)) (q (w 0x296a241c4b70972 0x16ee241837386e6 0x191247dc0e91371 0x2b1451b492f81d2) (w 0x278629284249373 0x9524e6c9cd08f9 0x20dc3a249eb84da 0x125c37c48378f3e))) (q (q (w 0x21c43604a378ea2 0x296e11485fe90e3 0xf1c37d835f1015 0xfd438e480b882e) (w 0x17ec33b4a858ec2 0x2cee24c899c9673 0xec2534c4d514d1 0x23425b0c2b9057a)) (q (w 0xf0459c48d180fe 0x2d9603c88b296c7 0x2b925b3c2730c11 0x6344994ae589a6) (w 0xfd43574b698326 0x2db603f81b296d7 0x17425b7c48d0e31 0x202e4058417078e)))))) (q (q (q (q (q (w 0x2dc624b848d0ded 0x2dce30d8a430f51 0xfec3b088850f51 0x1a0a3d4c80b16e6) (w 0xb2405c67f08aa 0xd742e64315862a 0x1ca23bfc77f0b7a 0x13fc33f45618ac2)) (q (w 0xd7c3764b738a06 0x105c20d83f516eb 0x11840eb84b896ef 0x70c0d741d786e2) (w 0x8cc2ed41c382de 0x23342ef4233911a 0x125c2f8488d911a 0x345a048cd8bca))) (q (q (w 0x8e428f4b418262 0x5444f24b7989ca 0x15de39d857696f7 0x1c9a4b1c3ef12c5) (w 0x124c37b4b7d930e 0x8a42d94b7f893e 0x1141914b818ba2 0x1aac03185b68647)) (q (w 0x2bae1fa8aea9707 0x2e162e983f50b81 0x2e1e30b82730eb5 0x1ab22ccc5730b31) (w 0x15ca5c4c7010ae2 0xcf41f583e70122 0x1eda032c06700ca 0x374304406785c2)))) (q (q (q (w 0x1e34376433d8dda 0x54425a45738c12 0x2e2e22a85208f6f 0x2e3616382c10889) (w 0x18625c7c425088d 0x150a5c8c71b07ee 0x1d4a2a1c0070022 0x9bc39348939126)) (q (w 0x182418d86149727 0x2b8e23c8ae2972b 0x2e5e37a84790ded 0x1bea52dca5b0c35) (w 0x19d25ccc6730452 0x1c165b987050a02 0xaaa5b9c3f70819 0x442c54b9b853a))) (q (q (w 0x2a3a5cec00d000e 0x1c5a5cfc4b50326 0x1c425d0c75507ea 0x2c9a5bec6ef16fa) (w 0x2c9e1be81e309f6 0x1aea5d1c4e10a39 0xfdc3014ba595c6 0x4427e8588974f)) (q (w 0x2ea61338007001a 0x2eae27e84f90cfd 0x1ebe5d587af0d09 0x1d543a780490ea5) (w 0x2ebe0e88b22975b 0x2ec638e84f70ced 0x2ece14482851621 0x2ed62b685630eb5))))) (q (q (q (q (w 0x2ede34f81650e9d 0x2ee634484f70ec1 0x1bbc2e1806315a9 0x2eee27c874495ab) (w 0x2ef633584f70d45 0xad25dfc36b096d 0x14042f74bc183a2 0x4445d4bc38bb6)) (q (w 0x2e7639c8b9c9177 0x2f162f283d10df5 0x1a8a45dc7131175 0xf442d44bc787a2) (w 0x10645e2835f0ba2 0x171c2a14bc9882e 0x17e41e887608a87 0x2f1e5e385dc9797))) (q (q (w 0x2f3630483fb0df9 0x106c20b83f51109 0x1d6c1fd8616979f 0x2f241fa8bca97a3) (w 0x17e41e4870e97a7 0x2f3e5e98bce97ab 0x14d25e9c84715b9 0x1b025cbc6fd172e)) (q (w 0xfd42064b6b96d6 0x1c7c5548b7697af 0x2dde5e48bcf170a 0x1d225c2c3310801) (w 0x1d72279c4f109e6 0xd7c2e74bd989f2 0x5943aa4bdb8df2 0x26ac3c14bdd8d4a)))) (q (q (q (w 0x10cc17887db003a 0x13cc5ec874a803b 0x1bcc27c86f889e7 0x2f6617883bc9357) (w 0x9525e0c2891781 0x1c5924bdf82ca 0x1e22592c00d0262 0xbc446a87898586)) (q (w 0x2f8e55f869497c3 0x2c664568b1909d9 0x7545f2c459151d 0xed44814be7824a) (w 0x1e241aa4903804e 0x2fa61fb871a8f13 0x290a5f5c39d01b1 0x1c225f6c88507f6))) (q (q (w 0x1c1a5f7c5f30792 0xf243494ab99572 0xf243054bf18bba 0xfec56e45d58baa) (w 0x2a060608a8097e7 0x95a5fac1030ff5 0x10444da425781d2 0x1176093845c936b)) (q (w 0x1dc2229c40908a5 0x2bfc41a4771853a 0x23c616988f0906b 0x8525fbc4f70f41) (w 0x126c03342158aa2 0x109e21389cc80cf 0x143a4b2c4ff12c9 0x127c0ce49cd8ad2))))))) (q (q (q (q (q (q (w 0x268e07489a2893f 0x22825fcc55f0a19 0x4b42414bfb8536 0x16ee09685ba8907) (w 0x22720c2c4090309 0x125c4b84409824a 0x141e2a48506913b 0x2b52205c40b0f51)) (q (w 0x104403247a981d2 0x230607488c080cb 0x23c2208c4111495 0x140c47a48f1861a) (w 0x19e27f806691eb 0x268a27fc0e91379 0x15ac5fd497180b6 0x6de57f81b69347))) (q (q (w 0x141a2ddc1d30b75 0xb4449245078aaa 0x26f60c58b40924b 0x23a525c481096d) (w 0x61c0bc408f8376 0x2b5623c87268377 0x18025fdc27104a9 0x2c425fec69507f2)) (q (w 0x1c525ffc27704ea 0xa52600c61301ba 0xf1c34b429581fe 0x9dc4cb46938d26) (w 0x1d22601c10f04ea 0x1d323a4c751092a 0x1c1a602c755092a 0x2bf441a4b5f96be)))) (q (q (q (w 0x301e0aa89b895fb 0x302634e84950d35 0x302e30984950c29 0x303638a84950e2d) (w 0x183a3b1c7630e51 0x70415a4aa7954e 0x125c3794287850e 0x304634986a2981f)) (q (w 0x1042609c3f70e39 0x123c2ec4c1581ba 0x2a2616e8a88982f 0x180a60cc5fb0d29) (w 0x296452b4c1b9542 0x394071858e983b 0x3942c5458f81ce 0x129c1564c1f81ce))) (q (q (w 0x2e9c35744a78836 0x129e253855c974f 0x1ae4357892b0d55 0x39407385948abb) (w 0x15e1b580569257 0x308635b84950d71 0x27e250ec0451439 0x12542cf406b80d6)) (q (w 0x191435c49f98b0a 0x23a2611c6b70d7a 0xd3c16782d7065a 0x17ec3524c25931a) (w 0x30a61358254984f 0xd3a607cc0f0e89 0x126c37a4c2b89b2 0x1702607cc0f092a))))) (q (q (q (q (w 0xec2ba4b7596ea 0x1452e403b8086 0x30760408c1c94bb 0x32616c03f06a5) (w 0xd3a2c0c5810fc2 0xee21a7c2c10586 0x12ca3f0c2c50582 0xbea617c42d085e)) (q (w 0x14f44c742fb8616 0x46c5414c31866a 0x255617889550cba 0x262e3e7832b1315) (w 0x1a242d988ff0cd5 0x23e031808e9867 0x30d607b84cd1245 0xc92514c0c51451))) (q (q (w 0x149c02a4c378006 0xcf619e82549873 0x146a572cae50a35 0x11544f84c3b8a72) (w 0x30fe0a88ace987b 0x310609b8455088e 0x28b2621c13302f9 0xc941aa4c4582ea)) (q (w 0x31261368ade988f 0x23523dcc2270f71 0x1f407c4c4b80ee 0x1a02627c0c7189b) (w 0x22343364c5189ee 0x2dc4248874e911b 0x127e0b2849e98a7 0xef262acaf7096d)))) (q (q (q (w 0xaa262bc023003e 0x23fc3574c598466 0x1f1262dc5c10e32 0xcc419a84b7036a) (w 0xa6455883990802 0x9b44b086fb15ca 0xfbc37786ab0bca 0x258602f80e90a4a)) (q (w 0x1afc2ef89470d61 0x251c1368c58928f 0x25e24a3c7c901d2 0x251c38886af1552) (w 0x17c42949478a4a 0x1c9c3e286b890a7 0x1c52572c8530f8b 0x6d457286771242))) (q (q (w 0xe642008335096e 0x117c607894306f6 0x30bc48c89471336 0x25843e480e907de) (w 0x149420280ff01f6 0x24945c2433580be 0x149420280fd066a 0xc6c4e889b4866b)) (q (w 0xfbc442891980be 0x1c7c37e87550e5e 0x1494202833501fa 0x1aac1368b96866b) (w 0x23fc2e149218f92 0x25863588729128f 0x25864b0877f1231 0x1d3c2e581bf0f89)))))) (q (q (q (q (q (w 0x3f462d89610d72 0x312439347c59242 0x2462490c6b10e52 0xfbc3e2496186ba) (w 0x1f162928335080a 0x1bf438f89610eb5 0xfbc3e2872f0eaa 0x101219ac3350a4a)) (q (w 0xcd43e2c52501fe 0x24661af8918866b 0xfbc48c80fd0b69 0x1a743488695080a) (w 0x14a429283350d2e 0xcc43de81b6866b 0xe7c200872f0d62 0x1cba202c525066a))) (q (q (w 0x101429283ef1242 0x246602f8966880b 0x1aaa202c7c50809 0x24044b149218eda) (w 0x1494202833500be 0x240602f8416880b 0x10124b0cc510ea5 0x31c08c44058f8a)) (q (w 0xfbc20b869692c7 0x1a2c2b283350782 0x14a429284050d4a 0x100219ac7c500be) (w 0x149419a82cd0596 0x15941198984859b 0x100602f88d8866b 0x16da202c4e112b9)))) (q (q (q (w 0x125c35c47c581fa 0x125c37648d98d56 0xcc443c49858e2e 0x1bbc20887268663) (w 0x266e280867690f3 0x27465b88c530de9 0x2b963a285010d01 0x1a0a47bc94f11ed)) (q (w 0x16ca3a3c7470a02 0x17c20c4b718a02 0x2b5656a87288833 0x1a224cdc99b0e29) (w 0x17c1f44b858a02 0x1c44554841687d3 0x3054307441780be 0x183c1378966972f))) (q (q (w 0x1c9a4b3c05f0e4e 0x26da60ac6ef092e 0x2e5c37749b7859e 0x1aea5cbc7270e22) (w 0x286a624c56d0ae2 0x15a437d4a1b82ca 0x15a45884c518dde 0x15a43934c538e62)) (q (w 0x93408781651126 0x15a43884c5980be 0x8a44ca4c5b8e3a 0x1e5e3cb86ba98bb) (w 0x2f925b3cb670df9 0x17c5bb4be5824a 0xf9e02f83e696ef 0x317e37785630df9))))) (q (q (q (q (w 0x318617b81430899 0x1a5a631cad50e5d 0x2b7c3604c65881a 0x426084824898cf) (w 0x1cba634c175022d 0x17ba2b0cbb50ac2 0x97437d4bb593aa 0x13dc27e875c84bb)) (q (w 0x1a14278868698d7 0x125c3a94c6d98d6 0x125c3aa4c6f8df6 0x17c1d54c718dfa) (w 0x106e02f841a8757 0xfaa3ccc05f0f31 0x17c20a43eb80be 0x104e02f8412882b))) (q (q (w 0xec21d7c05f075d 0x17c1d643b180be 0xfb602f83ec875b 0xcfa1a0c05f0681) (w 0x17c1a2433f80be 0x241602f8904868b 0x624c1c05f1305 0x17c14c401980be)) (q (w 0x277602f89dc8533 0x247dc05f11f5 0x17c173400180be 0x1eb602f87ac85cf) (w 0x2bb24d2c05f1349 0x17c3224aed80be 0x2bbe02f8aee8c8b 0x43a4cec05f1339)))) (q (q (q (w 0x17c44e410f80be 0x148e02f8522913b 0x2252497c05f125d 0x17c59d489580be) (w 0x2d8602f8b609677 0x2f3a5e4c05f1791 0x17c4854bcf80be 0x24d602f89349217)) (q (w 0x11b2601c05f1805 0x17c611446d80be 0x157602f855c9847 0x1d7a02fc05f094d) (w 0x15b42b187570092 0xb9623082e4894f 0xb92273c23709cd 0x49c230823d0b46))) (q (q (w 0x15241d645a38092 0x31d60e6800098e7 0x31de16482c11879 0xc6c63cc3f91231) (w 0xbf400187d898f7 0x2e463947d99546 0x8601081489547 0x31ce11e82371189)) (q (w 0x2d6e0d68b5b035d 0x1c5437f80670ced 0xdf418d8ae880cf 0x153c2a5819c98fb) (w 0x12e43d8850a98ff 0x4dc55d81fd039a 0x1ebc2d18455084a 0x28ba285c93f18d6)))))))) (q (q (q (q (q (q (q (w 0x24fc1788a5d003e 0x223a55dc0030f5e 0xf4c3c38425144a 0xbc4635873b1903) (w 0x320e55d87af127e 0x3040d782230be9 0x1141de85550a92 0x1094178888f007e)) (q (w 0x2aec3708c8312aa 0x2552111c93f0f5e 0xbc4370873b1902 0x320e27385809903) (w 0x27b416d888f14a2 0x3204190803f084a 0x2aec11186bd07ae 0xbc463586e10e76))) (q (q (w 0x312c111c7af127e 0x255255dc93f0f5e 0x1e642e74c4b98ae 0x1cac615836d0eae) (w 0x1cec1e083d313da 0x1f3c1788c6b0dc2 0xdb649f87af0446 0x23541b68abb1895)) (q (w 0x1ebc49f86e10446 0xd7c5f484188447 0x186408085cf0e56 0x88c37c854901f6) (w 0x2aee1fa871a86db 0x24cc0e28425026d 0x138c5d482db090a 0x1b8439d895d09ca)))) (q (q (q (w 0x90a242c7af18d6 0x3f42e74ba98412 0x21441568619037e 0x17d42aa8549044e) (w 0x15243bd485186da 0xfd4200477b8aaa 0x18645b986f89897 0x1c6c395822301fe)) (q (w 0x149c07e882098af 0x152415488510ebe 0x1dec2e782270aaa 0xdb42fa8c570d7a) (w 0xdb4285875686db 0x1bc0e18a8e8a17 0x4dc20085cf039e 0xfd414c86a1084a))) (q (q (w 0x115411186f90a92 0x1ebc635836d0eae 0x1c6c3af850b0d7a 0x25ec23f84028387) (w 0x100e2a483c113da 0x70c21289db090a 0x88c37c86e10e76 0x31ac1b687570f5e)) (q (w 0x100c4ab41c3927e 0x1be4370873b084a 0xdb43ab87af0446 0x88e0e1893f18d6) (w 0x100e22a8c3f11d5 0x100c3508abb0531 0x1af40e182230ebe 0x1d5c63586e10a16))))) (q (q (q (q (w 0x1a1439587af06da 0x1b603683528387 0x148428f845f142d 0xdb61ab84188447) (w 0x2352242cabb0831 0xd5c20d450b808a 0x173c07e8b908ef7 0x25e65f4897890a3)) (q (w 0x257250bc4811489 0x12143af4a4589c6 0x25bc0c88914890b 0x2aee0e189448323) (w 0x2e4605f80bb0b11 0x2c1a5f4c0751411 0xa744854b078016 0xbe189802e9217))) (q (q (w 0x2aea189c5fb0e35 0x124c4854c3f81d2 0x15a4253875c9217 0x36c0718c1a894f) (w 0x315e1708b2e9837 0x2d407c80db0ab9 0x31ae02c83448abb 0xc6c19d85590aba)) (q (w 0xec22aecc5705c2 0xb745334c5786fa 0x9946334b2f965e 0xd4402b804698cf) (w 0x1abc58f8602808f 0xdf42ae86b880af 0xe9c35b8b030d56 0xec22aec6af0ff6)))) (q (q (q (w 0xdf45974b0385ba 0x24cc35d4b1f8d5e 0x68c239847708f2 0x2c7c355879b0636) (w 0x1b04131815f0d72 0x29441218527040a 0x1fec1d385590aba 0x1abc12380e90d16)) (q (w 0x2d429486bd084a 0x264072800b000a 0x3a434580f70176 0x177c59b86b0963f) (w 0x22cc53f827d0c06 0x149c12d88b10d82 0x2cbe074868b0ff6 0x11b4640c3f50d61))) (q (q (w 0x294453f821109a6 0x1574360820f0d7e 0x109429388250d7a 0x2cbc131852902de) (w 0x3dc58f86af0d72 0x2ec33687fb0bbe 0x2c07280990126 0x1a2c2aa854f000a)) (q (w 0x31f435c420f81d2 0x15760af891a88db 0x1abc640846d0b0d 0x18ac0138a4d0d56) (w 0x1b02236c7fb041e 0x1a2c23685878a4e 0x134c5d2446d81d2 0x1afc0a4851f1716)))))) (q (q (q (q (q (w 0xf1c0d988b30d82 0xd0c35e81850a4e 0x34c30186b107ee 0x5d40a580d701f6) (w 0xe9c357846d0006 0x83c0d287fb016a 0x69635c80e90d16 0xb7a107c3c11409)) (q (w 0xc7407c42df8286 0x293216fc2df0687 0x306c345446d85ea 0x209635886af01d2) (w 0x2c7e35789110d71 0x1aac03785b700b2 0x69441288030d62 0x69441280f90ff6))) (q (q (w 0x20960148a66834b 0x14a435e4b2f863a 0x696074868b034a 0x18aa5d2c08b06f1) (w 0x1ab4315c0c7018a 0x2b7435f4c1b834a 0x1afc446829095bb 0x1aaa148c5df0d62)) (q (w 0x2924045840d00da 0x11ec28e86bb03be 0x52409583f50522 0x10740f986c10d5e) (w 0x6bc0d988b30d7a 0x1fec0ba85290a4e 0x31406080f712c6 0x1ab402986a9018e)))) (q (q (q (w 0x1ac4074868b034a 0x16dc58f86b080db 0x1fec02c87fd00de 0xa4412f80f88523) (w 0x1b603680e90d16 0x1abc47c83170af9 0x1acc07182f30c06 0x1ac4074868b01b6)) (q (w 0x97e0d286ad0ff6 0x22c3e1827d0219 0x20bc53b8263031a 0x30460d817516ca) (w 0x1aac3fe825f01f2 0x1b43fd80e90d16 0x161a12fc1a50d5a 0x1ac42a784011902))) (q (q (w 0x1a2c07e85b704be 0x149c633458781d2 0x5d403582630d76 0x3e40608c1b021a) (w 0x161c30183f70522 0x3a434586b90d5e 0x1ab403687fb0d62 0x104412f406d834a)) (q (w 0x38c30183f701b6 0x3a4345806d0d5e 0x2822036c6b90d62 0xfbc1f341a580b2) (w 0xa462cc847c84bf 0x11f60068007161d 0x2c22c3c3571369 0x271406080d9012a))))) (q (q (q (q (w 0x2541dd40b1821a 0x37c00880c500a2 0x14423e81da8b33 0xe341dd80f701e6) (w 0x2c407d8599015e 0x1cc2028c7e10f92 0x142057ca7f0ae2 0x1e1416d802d11e6)) (q (w 0x147c26c845f08c2 0x1f244a7857f0a42 0x23cc057402d8fc2 0x117c028c4810a36) (w 0x28c2058c7c915b6 0x5242ccca770102 0xd8c3c2885f0a4e 0x1f240ab80b105b6))) (q (q (w 0xb43f0894f09b2 0x1644b845b7902e 0xcac3e386b386a2 0x7142a385270002) (w 0x6d42a785b7142e 0x11fc259851506c6 0x1f240ab80b105b6 0xb43f0894f09b2)) (q (w 0x117c409402d902e 0x136401684b9096e 0x1f843e48817129e 0x1ca42b786b0805b) (w 0xb601685b79892 0x2aa2a0c5410f91 0xeec1d280cf0126 0x15c453d84dc8157)))) (q (q (q (w 0x1af4310866c819f 0x406784dd8d6e 0x153c1a581af019f 0x102406747c38f8e) (w 0x87c2a782430186 0x1f0c1de87c7015e 0x6242a080ab070a 0x2a9450b8281031a)) (q (w 0xb4410280af0902 0x147c10f84070fc2 0x205c522852509c6 0x2ae3e4802d0b6e) (w 0x1c9439586210cf1 0x30c2b884dc8187 0x2b14067c0010187 0x1e143e381230292))) (q (q (w 0x12b42558527015e 0xe141cc85470902 0x101c28d87e10a9e 0x1494271851f043e) (w 0x1f242db8817148a 0x1af4460866c8503 0x1cac460867889bb 0x1f1a26ec4dd0ae2)) (q (w 0x1f2426e85418a4e 0xeec05a851f043e 0x138c29280ab0502 0xb63e4802d102e) (w 0x2ba055ca1703b5 0x13760978129025a 0x20453283b501f1 0x1aca3e1ca6b144a))))))) (q (q (q (q (q (q (w 0x76c50b85470656 0x144c23087c30002 0xd8c25b84b3036a 0x153c4f684d908fe) (w 0x13742db83d30f92 0x1aa2016c24d005a 0x1f22195c6d10ae2 0xb43e346b38a4e)) (q (w 0xb640b832b0d66 0x1f0e351856b0d15 0x12c426c84e30a35 0x2874293817a8ffb) (w 0x61e0c387c91027 0x1f2426e832b0ff9 0x61e40b81870b6e 0x15c439585970c1d))) (q (q (w 0x180c2cb86bc8ffb 0x14943e387fd0b2f 0x258e1f787c90d66 0x5ec00180791609) (w 0x271c4b1497182ee 0x1f2c0168b8906de 0x1f240c38aff0656 0x15c435b49638b6e)) (q (w 0x6242a34a658e4a 0x149c4b84a7b8902 0x138c522896314f6 0x16dc57f832b09b2) (w 0x61c40b802d0f92 0x117c19282fc92c7 0x12e41a78a1d08fe 0x1af2582c915096e)))) (q (q (q (w 0x16da2b7c7570ade 0x1f240c38963160a 0x1ae20c3c817005a 0x180a4b1c7270ae2) (w 0x2c1635886bd13ce 0x3743f48bdf0001 0x2a9458285710c1e 0x149428f8205015e)) (q (w 0x12d435984610f8e 0xb45c481870a9e 0xb6c2718a790f96 0xdbc3e4832b06d6) (w 0x9944b1881709ba 0xdac16d84e31276 0x205c19584dd06de 0x271c3fe41878f92))) (q (q (w 0x14942a387c707de 0xb6c271893b0d66 0xdbc3e4832b06d6 0xfbc4e3859709ba) (w 0x1acc29285470f8e 0xb45c481871276 0xdac16d84e30f96 0x205c19584dd06de)) (q (w 0x118450541878f92 0x11fc22f89a88b2f 0xd3c25b89150972 0x285c10280ae8ffb) (w 0x1f642a3493b8f92 0x117c22a84ad0a2a 0x12ca3ecc7fd069e 0xb449d87d900a2))))) (q (q (q (q (w 0x205c0c385970f92 0x26a6256852080a3 0x89411084270269 0x15c431a872b0cf2) (w 0x1af4593866c826b 0x71400080c3026a 0x1f1c27280af02fe 0x258c53285270a3e)) (q (w 0xc941938b890f96 0x12cc17e8461134e 0x15fc4d48adb12de 0x61c1a787fd00a2) (w 0x1f24296854f0946 0x1462db8817005a 0x33a09ac5970a41 0x87c2a787c7125a))) (q (q (w 0x1cac2b886bc82ff 0x205c2cb893a830f 0x15fe1278050884f 0x2a8a4d4c1b30001) (w 0x69c5c74a0b86fa 0xe8423d885f0a4a 0x25bc0c8847f05b6 0xbf41a887fd08aa)) (q (w 0x15fc26e88170656 0xbf63e4802d00a2 0x285e22a89e10889 0x61a53cc5250f91) (w 0x285c16e8a79140a 0x1f2c0168b890782 0x19e250bc0510f92 0x1fa400080c3044e)))) (q (q (q (w 0x2a8e58285710bd6 0x2a94359818d0f8e 0x153c2408a7b0a8e 0x2e24195857f0f92) (w 0x1441d087cb005a 0x6e00d82ec94f7 0xa343e389711545 0x12c405785470d66)) (q (w 0x153c28e84610956 0x8ea176cb890f92 0x1f2410280af02ae 0x2bdc01081ae8d67) (w 0x1f1c4b880cf125a 0x1acc2a384af0a4e 0x29ec176821f0a32 0x27cc3b387cb0a9e))) (q (q (w 0xcac26c83a106d6 0x14426e82fd142e 0x149440b87c9005a 0x1a2a17ec5b70f92) (w 0x15bc2108527149e 0xc5c3e4854b0a4a 0x2ac2a3456f85fa 0x1ff4259851308c2)) (q (w 0xb43e4836b08fe 0x149417640ab80a2 0x27cc35787c910be 0xe840168325134e) (w 0x1ad446e80ab05b6 0x14417e82c30afe 0xa3c00684610476 0xe43e480f1051a)))))) (q (q (q (q (q (w 0xc94001802d0076 0x65c05582db0746 0xb0c2bf86b511ba 0x27cc086805105fa) (w 0x1adc161856f0156 0x14417e86b511ba 0xee40b81970afe 0x21b457380271691)) (q (w 0x14940c3837d144a 0x1ab418b87c90477 0x14417e86af005a 0x153c35c803b0002) (w 0xc940018a7485db 0x16dc176836b0692 0x1ae401d800105fa 0x2dc00d403b8a9e))) (q (q (w 0xdf45708a0503f2 0xcc29281870842 0xe441ed83250bd6 0x14b42a4878706d6) (w 0x205c2b583c10f92 0x1f2c0168b890b6e 0xbf431a86cf14ca 0x15c426e872700a2)) (q (w 0x8ec055401b8076 0x237400d89a7064a 0x16dc26e8b890f96 0x14401687c9102e) (w 0x6e17e83170afe 0x6c40b8a170b6d 0x6c1b885b68037 0x147c10f80c2805b)))) (q (q (q (w 0x440b87c712de 0x14f429c84b7039e 0x1494293801b0a9e 0xce2db802d0f92) (w 0x23cc28f84270a8d 0x1f2425b81d3015e 0xb4019881703ae 0xe9201dc5b70036)) (q (w 0x147c3ec82070502 0x14dc05782db0a36 0xec240847f0a7e 0xcc40b81d70162) (w 0xb41a787c90036 0x2e22019c5b709ba 0x26344f682dd140a 0x1374016834f08fe))) (q (q (w 0x61c3e580330782 0x16dc40b87c90a4a 0x21b461b8a0c8077 0x1461a7898d13da) (w 0xc5c19c808706a1 0x10840b2805108ea 0x25bc0e78a650002 0x258c0c3803b096e)) (q (w 0x153c2a588170f8e 0x1f2429285270036 0xcc2db84dd005a 0x402c87a68077) (w 0x73c1a887c712c6 0xec0db88dd036a 0x16dc26e8033049e 0x6c0168527069e))))) (q (q (q (q (w 0x6e3e4854f0a96 0x6c35585710ddd 0x152c2a48434805b 0x79c26240338842) (w 0xa4201dc54906fe 0xec48d816902c6 0xb8c089852d0a96 0x152c2a480330572)) (q (w 0xb42db84a30f92 0x12cc227846f0842 0x2e244f6832708fe 0x1f242a5842112a2) (w 0xcac26e85b70782 0xce016831b102e 0xcc01dc525030d 0x29944b187c90f96))) (q (q (w 0x27c2019c7c90a82 0x25bc23f89ed13c2 0x6c3e4803308aa 0xcac26e85b7102e) (w 0x10842a58b468067 0x2e0c2b885c280a3 0x21e016801b00c6 0xb42a7849f12c5)) (q (w 0x2c661e8a648157 0xb42a589390f95 0x2de019896306ae 0xb41e089510161) (w 0x6c3e583d31712 0xcac1b98525030e 0x205c26e85b70066 0x29e421240b18f92)))) (q (q (q (w 0x2dc04380b18162 0x272c0e280ae816f 0x1f2422a893314a2 0x2ba061c5b7102e) (w 0x12c40e281c91396 0x44e2db88170f92 0x152c0d780590681 0x1f2c18d855d02d3)) (q (w 0x299408989630842 0xccc0c384250186 0x405883770a4a 0xd5c3b3830d016e) (w 0x1374195802d0066 0x6c3e4854f0a96 0x2c62a584d68067 0xc6c058815f02d1))) (q (q (w 0x2de22a8b8c8163 0x5a62ef80b90cd9 0x21520dbc2331119 0xb741a241d384d6) (w 0x1a1c2b5866c83af 0x5a60b48ae083cf 0x146a0fcc4d311e9 0x1f8436442338a6e)) (q (w 0x2574558851a8477 0x11540618a02849f 0x14dc29c89c91286 0xee400d87c9049e) (w 0x6dc46040c38066 0x2d406181e70f86 0x15421289c50776 0xcc3e485270476))))))))) (q (q (q (q (q (q (q (q (w 0xdf425d837b0b6e 0x79e2a087c88187 0x30c01dc03b0f91 0xcc61d40c38f96) (w 0x21a127c7c9102e 0x258c271849f06e6 0x4293851b0f8e 0x12cc25a81b50226)) (q (w 0xcc3e4854f049e 0xcac26e88170b6e 0xa065458388849f 0xd5c25880b1019d) (w 0x88c2a3821f1276 0x258c14082d509c6 0x6c2a785270f8e 0x1f2c19584dd0066))) (q (q (w 0x1154532846108be 0x14940c385b7049e 0xa02058c7c9102e 0x115405883990a4a) (w 0x6c3e4824f08be 0x2c640b85b70066 0x299453c89b1030d 0x205c2db854b08aa)) (q (w 0x61a067c9630636 0x205c019881100a2 0xbbc1c440518f92 0x2994522844505b6) (w 0x33c408842500a2 0x2c423b847f12c6 0x205c2db80330f92 0x1463e5832b09ba)))) (q (q (q (w 0x79a058c53712b9 0x21c0da8963093e 0x55c05781c50002 0x257427284550a42) (w 0x25bc1b9854f1266 0x205c522832b0162 0x13742db80330f92 0x2ac44b28b888163)) (q (w 0xcc00d84b3089e 0x29944b184210656 0x16dc028803b0162 0x2ac43208b88819f) (w 0x299419580330036 0x16ec04380aa8037 0x44c05784e30002 0x12d44e5851b036a))) (q (q (w 0x153c29387c70036 0x205c2db80330f92 0x1f2c06783570656 0x6e02880b112c6) (w 0x1f24293817f0a41 0x6c23088170066 0x205c01d84bb0162 0x258c18d825f0b6e)) (q (w 0x258a00dc7cb0186 0x299400d847705d2 0x152c3e5803b0162 0xce5c689588037) (w 0x10944ab403b88aa 0xd02028c4611022 0x27407c408786ae 0x188449680008157))))) (q (q (q (q (w 0xb2057c21f049a 0x1dc4329401b8036 0x16ec49985bd038a 0x6c3558b430902) (w 0x14422a8b8d148a 0x2e2c10f895d09ca 0x11fc05e8638805b 0x2c8c008800d000e)) (q (w 0xb426c819112de 0x2e34028843109ca 0xb64ae8a4508aa 0x12ca058c2411289) (w 0x231405840c38466 0x27e4292857709f2 0x4400680071152 0x30bc00d8481095a))) (q (q (w 0x2ad2058c0c308c2 0x15dc27c89450a4e 0x1c45489f90a4a 0x30bc00d8011001a) (w 0x2512003c0c308c2 0x16c3d780118036 0x14940e287fb0002 0x1e05884b7000e)) (q (w 0x10d409d84210d09 0x2ed433f40b18872 0x1a02067c7250d6e 0x2c621c813b0162) (w 0x44e000805b1289 0x5fe0918927126d 0x26341d2890d070a 0x12b4103853d0ffa)))) (q (q (q (w 0x30bc22f847f05b6 0x30c00384e50a3e 0x33c16e80b0830f 0x43c038805b06a6) (w 0x12dc0da859903b6 0x1f643c28149030e 0x2de40958461089e 0x139428f82050f5e)) (q (w 0x149429380c3000e 0x183a003c34f005a 0x6c3588697114e 0x2c621888b480e3) (w 0x30e06e831707d5 0x2067c4950e4d 0x16c00841878ff6 0x14943d78527156e))) (q (q (w 0x29240018a668023 0x146c25881b11476 0x61c0408a590162 0x1e01680070022) (w 0x1a4460788fb0df1 0x6c37985270a4a 0x1112008c02d000e 0x1aaa016c959060e)) (q (w 0x160c0b640b19732 0x1fc597416d863e 0x79e22c84b883b7 0x8ce38385030d01) (w 0x146a120c2050c3d 0x84c0cd424f887a 0x15442aa8549055a 0x97e11b8ba28427)))))) (q (q (q (q (q (w 0x18c2148c02305f1 0x24fa171c27504ee 0xba602a86750a52 0xbb628d8ba90a41) (w 0x2512177c2370569 0x2b444a242fd85d2 0x840d6431f85d2 0xfdc5ab4021835e)) (q (w 0x277c1b4856d0832 0x18ec17e43278dfe 0xcae246894485fb 0x1c0219cc14316d9) (w 0xba41954327864e 0x1c1c1938ad10036 0x12e41a58448864f 0x11640a0832b8362))) (q (q (w 0x111a1b9c6311566 0xc1c148437f895a 0x5040f381b10892 0x2d7c4a241e788b2) (w 0x98c07385328523 0x9040ff8a8f0346 0xd2c0d743858256 0x2acc1b9891502de)) (q (w 0xdce3868455088a 0x14744ae89f1070a 0x111c22280290d92 0x26ea1c2c70d08aa) (w 0x145c10489f506e6 0xd421b9c70d0d92 0x13645478303020e 0x27c41fe83a10256)))) (q (q (q (w 0x1541c283731716 0x111c61c87030d92 0xc9c384870d08aa 0x7344d186ac8607) (w 0x1c2433a8373836a 0x1f8c2864385864e 0xe262af850505d2 0xe4617189491011)) (q (w 0x1c3c2af82e90712 0xe26193870900aa 0x12e4222834b0059 0x6bc51f8389089e) (w 0xdcc19387090d92 0xdce19387090cea 0x2040d885a11499 0x2a3c0ba85050713))) (q (q (w 0x1540b783270e12 0x125c1c8831e87fb 0x2a3c22783fd0dd6 0xdcc0b7838517ca) (w 0xc0c2af8b170e0e 0xc9c384805505d2 0x2a3a181cc390e1e 0x1c3c2af816f02ce)) (q (w 0x4945474373839a 0xe160e6802116b6 0x9e43058bf30e01 0xdcc10f82b504ca) (w 0x15417481cd070a 0x9e638783270e12 0x1c3c2af8b5f063d 0xc0c61c870b04f2))))) (q (q (q (q (w 0xc7e567802084f3 0xba400d8ad10521 0xad2174c3030523 0x5bc5678c7305c6) (w 0xb8e1c281cd0e06 0x15413c870d05d2 0xc0c61c83270e12 0x1c24171805484f3)) (q (w 0x13543868291064e 0x30e418182790e1e 0x242213cc4250e16 0x9e417e42918452) (w 0x9e613c86550f26 0x2512171c10706a5 0x158c38042e98932 0x1c342b4870085fb))) (q (q (w 0x1c2417e870f0092 0x14a413c801b064e 0x11ac1f5427980aa 0x136424142fd8a6a) (w 0xc9e24e878e8607 0x19e21b9c2351011 0x1a1434486870c7e 0x23121c2c8150bfe)) (q (w 0xad213fc27f04fa 0xf142c643918cb6 0x158c49a43c38786 0xff60248688878b) (w 0x30a2213c3f71231 0xfe4208443581ba 0x10f620886808873 0x14d2224c35f15dd)))) (q (q (q (w 0xd9c3f5446b84da 0xdec1f3436786ca 0x1d541fc8614893f 0x1a8c114868a89af) (w 0x14ce20786ae89bb 0x23542588045035d 0x14e603a8a7713fa 0x15060c985450915)) (q (w 0x151609284811069 0xc50e8a3b13f5 0x3141a1455d8102 0x12c4512886102f6) (w 0x296451d81170362 0x5ea2afc55d0102 0x28945868a490686 0x2924623456b8102))) (q (q (w 0x15ac1b584b10362 0x1576040855d0abe 0x6cc5568a491449 0x49c04084550aba) (w 0x52c401455d8256 0xc341bc455f8082 0xafc23786d88ad7 0x2bb43af456f8576)) (q (w 0x160e1e389008aff 0x2e2a2c6c49916a5 0x8a42fa875d13e6 0x1b8439d821f044e) (w 0x12441a04599855a 0x16de1148ad68b43 0x16a22ddc76f1289 0x13ec0e145bd8792))))))) (q (q (q (q (q (q (w 0x18d651783548c3f 0x1c5a31cc8471201 0x1b2025c71b0096 0x2f54397429d853a) (w 0x194e03b88228c7f 0xeba32acbef0e51 0xdf4025461f8c3e 0x2c24394404b8986)) (q (w 0x73457f46ad8efe 0x1c060c287188d67 0x1a5a043c31b010d 0x1c3e423870d972e) (w 0x224c62c85690d2d 0x31440248c5e8edf 0x1e3e05b86de8f0f 0x2e2c1d0883b07c1))) (q (q (w 0x1fbc40143a188f6 0xbcc51687f302ea 0x20c2179c08105e2 0x17a417982790792) (w 0x3a434a81030e22 0xb7414d806d0aaa 0x106434b42f391f2 0x153c07480ff17c6)) (q (w 0x23841ab829b00da 0x5d4578814a8f27 0x22542ea47a7804e 0x295c062827912ee) (w 0x153c05a80270f4e 0xb740408a590aaa 0xa6c036810301fe 0x1f0e42384188f5f)))) (q (q (q (w 0x295c3e3c0290639 0x1ebc07c87f701ca 0xd5c47c808114b2 0x2a7a3d7c2f311c2) (w 0x23e404080e90f8e 0x1f2663982b48f8f 0x1f2e0d78b1d02de 0x9e42948c570e55)) (q (w 0x9c3d38a57018a 0x1ebc3e38803016a 0xb7417987930206 0xa6c036855511f2) (w 0x1c42179c08114b2 0x149c3958847081e 0xc5c13c80ff0a52 0x1e4e14d806d018a))) (q (q (w 0x14a40e688b706f1 0x324416832114ee 0xde60408a5914ae 0xde4001802714cd) (w 0xde608181050102 0x1e4e14d806d0f26 0x6c441788ed1539 0x2cdc38f47af8102)) (q (w 0x18623e3c60d0bd2 0x103c2fa875f166e 0x14a429388470f8e 0xa6c036810301fe) (w 0x1e4c1bc80c504f2 0xde614d806d062e 0x295a3c9c40f0e55 0x3e43fb80e503b6))))) (q (q (q (q (w 0xde60408a5906f2 0x10623e3c0ff10b9 0x1a5c1b4854f17c6 0x3fc07485b50d3e) (w 0xa6c03681cb039a 0x36c2be86948fb3 0x2fc420d457d81d2 0x15f62be8803018a)) (q (w 0x6c40748b4d0c4d 0x2043ec81af008a 0x1a7c52484b88fc7 0x15f41ab836906a6) (w 0x3fc08185b50c02 0x6c43f18697020a 0xbcc18b83790fb2 0x1b42a780e90102))) (q (q (w 0x2f3420c42f38536 0x3a4348854f0a4e 0x1bbc082877f01fe 0x1bf21bcc29b00da) (w 0x2f14293854f126a 0x40c37780ff0c12 0x3a4348829b00da 0x2e40c286ec8afb)) (q (w 0x14a413c8aaf0df2 0x2b3c58e880900a6 0x1bbc378857d0092 0x1b40e681030bca) (w 0xde407486910536 0x123c33342f385e6 0xdb460184b908c2 0xa8c5fa85d90a9e)))) (q (q (q (w 0xe441fd829b00da 0xa8c32c80ff0bfa 0x305a1bcc29b00da 0x196407f85fd17ea) (w 0xa8c334829b00da 0x113c54489d28723 0xf2429084e70c76 0x197c210829f0782)) (q (w 0x265c2128665026e 0x74415981d50a52 0xe44333865106f2 0x2fd42ec85590cd2) (w 0x192c32c80ff0bfa 0x198414d806d01d2 0x149c32543798546 0xa8c179837901d2))) (q (q (w 0xde616e8c5685e7 0xa721c8c2f30c91 0x2bd43e1448f8206 0xad42c886830a4e) (w 0x1a0a2bec67901fe 0x168c344884710f6 0x15f41328a4104f6 0x19ac2a781ed03d2)) (q (w 0x1a0407f867901d2 0x168c56f868283db 0x17fc1fd82651482 0xad22ecc67901fe) (w 0x14a42ec82630376 0xa740f685270d12 0x1a0400580e90cd6 0x6ec3bb41ed8cb6)))))) (q (q (q (q (q (w 0x19ac2a782b50afa 0x1a120ddc00b01d2 0x176643e857d8a52 0x99413d868907f6) (w 0x153c0f686870376 0x196c07f85ff0cf2 0xa7417980e90cd6 0x2cd42ff41bb8722)) (q (w 0x1a1a0f6c67901fe 0x7b43038acf0bb2 0xac413d868907f6 0x19e42a782651482) (w 0x1a0414e80ff0bfe 0x28d20f6c0e90cd6 0x156c33c45d981d2 0x98a2fec1050b66))) (q (q (w 0xd5c28f8a1d0406 0x24d420c83c11096 0x19ac4b489370a9e 0x17f4303859101d2) (w 0x7b415a85d90d12 0x17fc31289690cb6 0x6ec14e867901fe 0x6ee17983910ce6)) (q (w 0x14a433b81850d09 0x2d406386750792 0x19ac0dd807d01f2 0x19cc24785db01d2) (w 0x6ee1c882f30cf2 0x257c3428aa10ce9 0x19f4074866b0a52 0xa7433c80ff0bfe)))) (q (q (q (w 0x28e407a80f30cee 0x19ac33981bb01b6 0x6ee17980e90722 0xdf40c28b4b1301) (w 0x14e453041ed8792 0x28b447c808b116e 0x1ebc0ba87a714ee 0x28e440180c50c4a)) (q (w 0x32c0f6827914d6 0x1a140cb87bf0cfa 0x1a241fa8529084a 0x19cc0dd86770a4e) (w 0x32e17980e90cd6 0x200c3fb81db1471 0x98c45881de83b7 0x28b4459841d1716))) (q (q (w 0x34c3d781750a3e 0x9cc1c28ad7017e 0x3ec18c866d0bfe 0x176c08180d70202) (w 0x14a40cb87bf0196 0x76c07985270d12 0x6ec074866b0ce6 0x32e179867905e6)) (q (w 0x6ee16082c306a9 0x76e1aa832906a5 0x8441d180930159 0x7b62728285060a) (w 0xa762e185690ba1 0x1d4a179c1d11685 0x118425c43299142 0xcec4f68006870b))))) (q (q (q (q (w 0xe4621789bc800f 0x6a20ec3c71399 0x12400844a7894e 0x16463c3801a8023) (w 0x2fa22fec00f160d 0xa8c193460782e2 0x18ee3f0865c864f 0x100a325c9110195)) (q (w 0x30bc47444038a4e 0x19663f089428ca3 0x32a32dc7ff0195 0x1b4611465d94fa) (w 0xb65c6802c8cbf 0x88a098c13108f9 0x13ec1d74223858a 0x19862b4893488fb))) (q (q (w 0x17a0f3c1c903cd 0x8dc0f6405f8ae2 0x2be07480ae83db 0x15c6152801b0555) (w 0x197a201c0b70805 0x1594235465f8036 0x6d43f4800088d7 0x19e22b2c2ad0b36)) (q (w 0x2f8431d459b8702 0x2a0c43382f10006 0x4fc1a8463b950e 0x132c1dc413f8ed2) (w 0x19d613282508ccf 0xfb23b4c0dd0c1d 0x149c2b043ed81ba 0x1e1e320869a8eff)))) (q (q (q (w 0x106c5ea89dd0ba9 0x106c5f689008bab 0x130c025881c8f4f 0x2f541fa85e88097) (w 0xe9c20d84190792 0x5140a88be48987 0x11643db8446828b 0x1ede27b89448f5f)) (q (w 0x1c7a2e4cb710b91 0x158c5c947c39556 0x1f0e2b085910f86 0x1d323ecc56116f9) (w 0x137433547e1970a 0x1aec114875889bb 0xd5c0c847e38d06 0x19ac280869a8ffb))) (q (q (w 0x205e1fa86fc8fff 0x207c30082730d49 0x205e40b86ec903b 0x200a40fc8410759) (w 0x2ca43af40d381a6 0x72c11b82a09047 0xe7c3b3859c8543 0x1aec1ae86aa873f)) (q (w 0x20be1ae84128b3b 0x106a1c2c1c90709 0x30b447148318d5a 0x7d241ac2eb09b2) (w 0x30c425940998132 0x59e0b384b890bf 0x218634f848d0d39 0xca635c83290d01)))))))) (q (q (q (q (q (q (q (w 0x1852436c01b0559 0x2cfa43dc609092e 0x54c15a487d892e 0x168618d85a0911b) (w 0x1f3c1a9803f12a9 0xfdc5ba47858f0a 0x224e480841b1486 0x17440328c751229)) (q (w 0xd6c1e683d10fd6 0x1064480835706b2 0x16a42d685c50b72 0xfec20685cc80cb) (w 0x172448343598b86 0x125c2b1835900ca 0x27d2032c5c307f6 0x1dac1a2435b8976))) (q (q (w 0x24041e083c90b7e 0x158c1f3837b00ca 0xc6c2e183fb092e 0x2022032c1030b52) (w 0xf2458e85bf00a6 0xd5c5e78901070a 0x73408185a90832 0x19407485b10b6a)) (q (w 0x158c296833b0b8e 0x1961ac85c307f6 0x173a1acc16f1411 0x16d42d984fd0a52) (w 0x232400d898718f6 0xccc48a43cd80ca 0xda44ee45a99266 0x17e44ea86888b5b)))) (q (q (q (w 0x16fe5f38bae8b73 0x8560b282151289 0xc9a2e2c081169d 0x6dc10d45c782ca) (w 0x24cc0a881368ed7 0x57418a41518876 0x177c1e88aee82bb 0x2daa18ac6bf0182)) (q (w 0x169426d48a18a4a 0x16961e38aee89b7 0xeaa089c1c50225 0x309c34a48a7878e) (w 0x7e00f887e916b 0x309243fc07d12bd 0x158c5d648dd89b2 0x3112471c01b0ad2))) (q (q (w 0x30aa474c00300f2 0xee4111839b0642 0x2b12476c00f1072 0x5ec54780031476) (w 0x73456780210312 0x12a423548f39012 0x16aa235ca6f0832 0x49c47344a98802)) (q (w 0x158c252853491cf 0x31c0628594894b 0x23e60db8a948a6b 0x1d4c213c31b084d) (w 0x14ea47dcbb109ee 0x2a1c53b8ac90a72 0x2f22484c0c713fa 0x23ec30d80fb01fa))))) (q (q (q (q (w 0x23ee27b85490df6 0x23ec178836d06a5 0x1e942928a850a92 0x140c13c84fd0386) (w 0x14a4351436d89ee 0x13f40e184f706da 0x1534000436d900e 0x13f429281c28a9b)) (q (w 0x14d44e0859491f7 0x26fa486c07d00ee 0x70c1b68867099a 0x1e94281827909fa) (w 0x1524542840090cf 0xdb448686fb100e 0x9e427e81c30f4a 0x244647d84f70a06))) (q (q (w 0x16541c381d7077d 0x24442e880690a6a 0xc6c02c855110ce 0x1e941b6890d0df6) (w 0x140c13c84fd0386 0x1a65d884f70ea6 0x75e2e581bf0d71 0x154425186ad0681)) (q (w 0x3f430143418676 0x73c000821518f6 0x15442aa854903b2 0x107c50d436d836a) (w 0x1ac445084128a6b 0xa9c27e81c30a92 0x11bc23b896f06ae 0x734263847b043e)))) (q (q (q (w 0xf0427e81c30aa2 0x104e20f831b036a 0x155420985350001 0x38406f81148827) (w 0x240c0e680f9021a 0x111462081070052 0x2dc1b68413088e 0x9e41ec833b08aa)) (q (w 0x221420d436d8a06 0x16e436044138a92 0xdb4397841303b2 0x14940da83d90782) (w 0x9e427e81c30676 0x1ae20ecc0690a06 0x2cfa1b6c7270eda 0xdb45f3825f03a2))) (q (q (w 0xf0429281d90eaa 0x13f40e1806908aa 0x6d453786ae83b3 0x97c0e888ba86db) (w 0x149438f836d17ce 0x70c034845503b2 0x97c17941d989fa 0x1bf4490845517ce)) (q (w 0xf0437786ed0a4a 0xd8c3ed89ec85e7 0x16a44f6436d816e 0x2dc17986f10827) (w 0x76457f841285e7 0x9e4280836d05e6 0x2dc27e81c30a06 0x131c4ed41d980d2)))))) (q (q (q (q (q (w 0xbce05b85a905b6 0xb6c183866713b5 0x27141764307931e 0x10144ae85bf0996) (w 0x2e2c0ab84551022 0x31040e28b2486db 0x2e2c0ab836d088e 0x253c22a8811080a)) (q (w 0x26444ae894f05e6 0x140c13c806903b2 0xc1a0ecc4fd0386 0x27b44c8895d1022) (w 0x115405b8aff0b52 0x2c94591843a85e7 0x2a0c25882e2860f 0x257a171c2f113fa))) (q (q (w 0x2a0c5438a1f004a 0x104e0ed82da86db 0x11be00082150d6d 0x15542a481c503a2) (w 0x6d40ec85010aa2 0x147c0f784d08a6b 0x16e61b58a2683df 0xe0c26f81ef0775)) (q (w 0x4421189310ccf 0x9e42dc876d93da 0x93427e81c30a06 0x1e9428086d70e66) (w 0x1db22dcc33b03b2 0x1db636b87330676 0x1404399801f10fd 0x7aa408c50304f2)))) (q (q (q (w 0x165c28e41eb870e 0x7ae0f588a908c2 0xe140ea81b508dd 0x138428988a90f62) (w 0x15442aa854903d6 0x108c57285250e9a 0x1db41b588110b0a 0x13f40e1824d0f4a)) (q (w 0x16e40ec850304f2 0x14d4241446f8a02 0x14943a6836b0dae 0x14043b68ae505aa) (w 0x140c13c824d0f4a 0x120e0ec84fd0386 0x22a409ac4610269 0x120c0f5846f09c2))) (q (q (w 0xdac21188110b0a 0x9e428085b90eda 0x93427e81c30a06 0x30020f5c1d90f4a) (w 0x266c1fa83e901f6 0x1c941ec89c506f6 0x14943a6850304f2 0x140427e81c30f4a)) (q (w 0x15243dc43e983b2 0x70c292874d0aaa 0xfa45e1850109fa 0x104457243e983b2) (w 0x1c940f586f307ea 0x13f40e185250e9a 0x30020f5c1d90a02 0xfa435b81eb01fe))))) (q (q (q (q (w 0x7ae0ec85011336 0x14943a68bd70e49 0x1bcc4cd81eb0e8e 0xfa627e81c30a02) (w 0x15241e0897d0e49 0x140447d874d1336 0xbac187898c88df 0x11bc47b851b059e)) (q (w 0x1e940f5850304f2 0x218c39242eb87d2 0x266c0f587470a92 0xbac26988fb0e9a) (w 0x1062175cae50a02 0x31449143e98a92 0x20431d84cd0236 0x1f6c3c4807d00ee))) (q (q (w 0x152431c411b85e2 0xf042a4883088df 0x14041e9811b020a 0x70c17581eb00d2) (w 0x46e281827909fa 0x1e545d383810ae5 0xf040f585491202 0x30d45f0411b8236)) (q (w 0x3f441844838856 0xf0429ac1eb0a92 0x1a41e984830236 0x70c281827905d6) (w 0x2045f0411b89fa 0x14d423745558fb6 0x70c28085550a4a 0xf4c1e082eb09fa)))) (q (q (q (w 0x14d6281827900d2 0x11be1e080fd08dd 0x11ba2b9c7db0c75 0x20c427e81c30a4a) (w 0x152408d85350ae6 0xf0417581eb0a02 0x140c13c806907a6 0x170c47f8a548237)) (q (w 0x318c47e860f01fa 0x152438885250e5e 0x7ac39484fd0386 0x1494397411b8236) (w 0x211c07e894688df 0x1c4439486ef10a6 0x14d417881da8a6b 0x11bc39386b105b6))) (q (q (w 0x1f6c20945358e46 0x3f42e0441385e2 0x2cc447f89dd0c1a 0x18522cbc26d06ba) (w 0xc6c1a045b993ee 0x295c319805900de 0x21407f88a08683 0x13f40e18597081a)) (q (w 0x29dc42484128b2f 0x205c07e895500f2 0x18222e0c9e3010a 0x29dc35680fd10d2) (w 0x7ac28182790a92 0x230c52b463986ae 0x17041f483690c72 0x7ac28084790b2e))))))) (q (q (q (q (w 0x46c51489e30476 0x70c1758069122e 0xfa6281827909fa 0x11e64b683830825) (w 0xbb40b884410365 0x271427085810262 0x29441dd83b903de 0x16020f7c075129e)) (q (w 0x127c0f7458196b2 0x1d423c86f70636 0xfa438c858b07ea 0x278c11d81eb0a02) (w 0x70c12689171452 0xbac281827909fa 0x3c21f4c0690236 0x10dc1218597840e))) (q (q (w 0x38402780fb01fe 0x1bf428f8b730c3a 0x7bc23c84c9059a 0x1d6c38f87cd0f82) (w 0x278c0f5850107d2 0xb6c52881971452 0x245c4a7824d0cce 0x46c11d82eb00d2)) (q (w 0x13f40e1850304f2 0x11e420686f4809f 0x1d3c5d0859f00ea 0x278c5148501009e) (w 0x70c48b81eb0476 0xbac281827909fa 0x14d2027c0690236 0x29440f580750b02)))) (q (q (q (w 0x245c4a7824d0cce 0x70c1bd804f0476 0xbac281827909fa 0x18ba166c11b00d2) (w 0x25541a0c59f0682 0x8ec4f18a29059a 0x13f40e182eb0236 0x7ac394850304f2)) (q (w 0xd042c5404f809e 0x28a4027896d03de 0x1a408d823b13c6 0x70c12682eb03d6) (w 0x13e281827909fa 0x1334263824f0771 0xbac0348525009e 0x9e427e81c30236))) (q (w 0x15f455b404f8a06 0x19e20f7c06d0536 0x16403788c90c96 0x1b414d87fb0d02) (w 0x93e55b87fb05be 0x9c0ba899f0f35 0xbb2166c44d0366 0x16fc4451206)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677450286),(3,5132066196709630052102306700738752),(6,1026919682631073931),(8,1139547611097399374),(10,657604719695413264),(12,807170154837630486127003123784),(13,1572993),(14,74962330121229603585056975),(15,114363102060679),(16,1035924683063902376),(21,64987400504012844940984455),(22,8560329705974331482318),(23,977373488317800582),(25,8560329705974331457736),(29,75264524642109967228846280),(35,40047192331988312521137636160897663115),(36,139104932995265),(37,73148498120447506885828658),(39,96215253868599),(40,9335174030110903435433),(41,14429921343),(42,14362820694),(43,58034195288669679358836796),(45,15435948079),(47,35667481079689765741641784),(50,477888381105830866381948821520),(51,8486466101407296118831),(52,16643973175),(53,1085463728873414795),(54,12885426239),(56,7084387479603508658232),(66,138548934877277),(67,7711234477599582969870),(71,4169446089253156413457),(76,133053390676119),(79,133055739748507),(80,11677679679),(85,98416358219918),(87,6826056478838391005239),(88,1117005970171084857),(91,136905372786883),(94,1121523315976560841),(97,914281307998478365),(101,639039),(103,7449927776),(105,977394930338185369),(107,12416393279),(116,516155),(119,139104396050625),(131,11879637135),(132,9150454357004926648477),(135,12483674158),(137,72846266931287564561072190),(138,873790146729820294),(139,873792345753075846),(140,873796744135131270),(141,119304998051895),(142,14315123789751604543522),(143,873791246241448070),(144,873793445264703622),(145,873797843311214726),(152,8412526041763293757582),(154,1121528812863619241),(155,9187564043226314031272),(156,481918149437308975),(158,35667591841229449202196535),(159,71637267482341324170477710),(162,9298244507665081622662),(163,126455515512999),(164,126455112851590),(165,117657945956491),(167,126450280030247),(168,9187564045975429071022),(174,128102769434758),(176,2170465435547780508135207559380998),(179,596749969572003694444901466168),(180,58034047669664598922551360),(181,163425616307353245215308726278),(182,262466865186225998015146319882),(187,102266259734699),(188,95669055742090),(189,102266125508746),(190,517946396499173414),(191,62871780445805076418805894),(194,4243188036150737166358),(195,12886327342),(199,1135039611141693582),(200,1121528813870252205),(202,102258205646891),(210,1085463729074946063),(213,837768498281513023),(219,136352327991353),(221,13893132430),(225,16241320050),(233,4243043903368260198426),(235,864770300876505137),(236,1085494511775735863),(237,113813212414094),(243,72846304045474638944657577),(245,132499137585207),(246,626472922631931891616528400535),(247,12885835839),(248,133053390684339),(249,133052988022930),(250,133053390676114),(252,9039422560108445917239),(254,9187564043226314367183),(263,977344347165614150),(265,4390617853758443741226),(266,21270183506138260232078243377550065711),(273,75264524628593670587252920),(279,576496490391183385),(281,14362271850),(285,14497112150),(288,136904768463029),(291,136352328261784),(293,136351858401432),(295,1040437077105926207),(296,32989308665898),(297,563012080190840879),(298,32989308600346),(299,32438948806682),(302,9298276038911934242894),(303,1121529913448865973),(307,98967590600758),(311,113256879095883),(316,1753174),(319,68915745429563624255717533),(320,73148498561853053369696456),(323,869295894897729693),(328,544971293200973879),(329,8892204438074592379026),(330,9298028311794029068460),(332,616566985867709923647262564411),(334,136349106577424),(335,563003285641355293),(336,9335174003719268589713),(339,562985691509096496),(356,1121528813870399686),(358,4685796229608130748939419981635726),(364,136904567341208),(367,5050894465311299290923657950593175),(369,8892371099301170503857),(370,1121528812863496361),(371,807172572689278726433099333704),(372,576525630670618671),(373,126451823632439),(374,9187523502581048737944),(375,1121502422705283248),(377,9187573055923462791344),(380,963883583378350214),(381,1049465170840576134),(382,316950433084579427643176747034),(385,616566985757421332852572029101),(386,1139547609419415733),(387,75264524642111064458494120),(393,1089939836951601240),(394,74961333780832852032225344),(396,102814606057614),(398,842269348727054478),(399,76171514199764311209271466),(401,130305953980587),(402,13691871370),(403,463901001410535466),(404,9150449822064250961968),(405,596757225156504630374375481510),(407,9187582063123053093072),(408,132505983885488),(410,1116976278860734523),(412,1040445325121503367),(414,7600761162795185561642),(415,495439944778072134),(417,842269348727013518),(418,495439394686681102),(422,118210855911559),(423,13960339651),(428,1085470326278955150),(429,9298280541962477576307),(433,9187564043225576104141),(435,117269494288329120636485649),(438,69823878815974173573497000),(441,8892199941622327533721),(442,851243555451494426),(444,7342335629320457478166),(447,8892398123648451748006),(448,62128917250127),(450,1121528812326477993),(452,9150634513084380995722),(453,117661972979858),(454,133055135768722),(455,133055269986450),(456,130304208887976),(458,977398781045178520),(463,72846340947973834647601346),(464,75264524642103368145567896),(469,531473140380483654),(470,531473140380483606),(471,531473140380385302),(472,531472590289027094),(481,123314123386405015691821122),(482,68725987016733),(486,43525941674080270886871056),(491,1121529362552316105),(495,14563532854),(497,11677728831),(498,517946946456313898),(499,50583642456138),(501,50583642390554),(502,409872651033993245),(510,1121528811319427126),(512,576514084792033297),(513,1121528813870080169),(514,9187573055923462799541),(515,136905573990569),(516,69520392757271530147299462),(517,623996740801408964641623384151),(518,62128917282895),(519,517964540790104138),(520,481935743771074586),(521,571993285735001815661434486886),(522,53332488683600),(523,1116976279062282330),(524,70375254491216),(525,70375254458448),(526,4464643554371925893176),(529,1884387),(530,1982691),(531,3948040130970780131357),(538,409863304178384925),(539,1121530462130905240),(540,4612167953620597448730),(541,1121528813870399654),(542,414381198799192090),(548,544988887132004369),(549,1044962121573064870),(552,873797845257437327),(553,563012082338586641),(558,9298280542513239957673),(561,1080992019110232232),(562,1117020816129196200),(563,9150666051479267508390),(565,38690238422646651359862843),(566,1040445325121241223),(567,16308469856),(573,1121530463808970936),(574,517962341498273814),(577,73450766959787203031105743),(578,9298248954635833057360),(579,138554573168812),(580,131957301805227),(581,138554371711148),(583,10268172335),(591,116004651491402),(592,117572168528153037779877934),(594,37783101327070711194812465),(595,133049564938337),(596,47153420203777850956439580),(609,9297843630668228780112),(615,1859763),(619,1134992875118633051),(620,8892357580805304344770),(621,15053101676479338151988),(622,1116998273186873401),(627,1121515068766822581),(629,1135043461982863572),(630,1117027414004367540),(631,1135041812513841332),(633,136355684073591),(639,436884901942657053),(643,4612231019409416134716),(645,8523364149784627757195),(657,563014832191529019),(665,7084067688844989382720),(668,72846304045475188767580299),(669,1117024664621293736),(672,15906611389),(673,810742502202146832),(674,9335169526511208628397),(678,6419975880147105931289),(681,72846267097939447437975686),(682,69823472938063306794852454),(683,968382784086392978),(685,508960090381344785),(686,9187564044324550647983),(687,7896138804889298075787),(688,16913399937),(690,62568183634565000111571000),(691,16644964481),(693,1080983221607956624),(695,7382859843),(696,35738289143856),(697,69823804979456633566773350),(698,8486466158039661658246),(699,1089970077414260850),(700,3187015),(701,15089887040847405711394),(703,76171255391340749206151230),(705,576527279267217495),(706,1035908187906162790),(707,941311152100073542),(708,1089951383434608754),(709,1080944184179867760),(710,576525630670594095),(711,102814740168732),(712,132504976629838),(713,1040450275608019079),(714,1116972981198831736),(715,66497856887841766803456140),(716,40214035505198143297438296917800312880),(717,62128313196598),(718,8855365002463449587776),(719,80273610948714),(720,4169446095851635728398),(721,1121529364297031849),(722,66526963753040),(723,15906513073),(724,1121528813870227632),(726,563012082338078737),(727,544971292731129894),(728,95667175809040),(731,5645383805973278761017),(732,5755861585890302902331),(733,8855473078960982507582),(734,5608458770086332391440),(735,76171219006821487456190641),(738,126457730162858),(739,3948067134974747607087),(740,126453501845520),(746,76170222544830299038818384),(747,684627416971264024),(748,16979058742),(753,6862981525173181931655),(755,101713214709819),(765,68725987041368),(766,96768768565387),(771,132502896615563),(783,1089919494174326806),(784,4243215040154167599151),(786,80273610948662),(787,837749804301860922),(788,12483674175),(789,968379483135492160),(790,517964540790104090),(791,927821796849270862),(792,963869287847886934),(793,80273610948698),(794,113812742193290),(795,80273610948704),(797,69823878815974173909311662),(798,436896997308817433),(799,1135024764043100249),(800,3948067152569081397327),(802,576523981403512894),(803,1135006073687965820),(805,3948040130969706045454),(806,6936818043812565958807),(808,9150670557827942711496),(809,932347938948300939),(810,1080981568514555993),(812,8486475169637500305608),(813,486447589735522346),(814,4169446095850494369806),(815,133056343572544),(816,563016480385073181),(817,74958123745603059991412790),(826,103907808657450),(841,963872582959571002),(854,131955220938833),(857,132506520658095),(873,13825335350),(896,72539792432471194164977686),(898,15436791927),(902,927843788289474652),(903,1135020368278552672),(920,98967590600800),(931,131956831346800),(932,133056342933615),(945,1080959577744998449),(946,869297544769167533),(947,1026942225639678146),(948,702614324535320603),(949,614076293533231775802636681238),(951,1116994973847265323),(952,576496490189807633),(953,35667370426252419142180911),(954,1117019161626460249),(955,6936818044362321772691),(956,1117024659184681049),(957,114907555831896),(958,1117012018828288152),(959,16107659393),(960,7711657867097484165263),(961,74962256293719262832951494),(962,69823436044572960352682178),(963,569508637069900113884280905786),(964,8412692695292820635790),(965,68916594069877852527411339),(966,436899197540114461),(967,136904701403248),(968,86322065752118),(969,8928656527823293046858),(970,1080949679992873053),(971,8855301932278463569979),(972,62128917250065),(973,8523413693231168536710),(974,12482781247),(975,131956831281259),(976,36574359866791184122036249),(977,16644751479),(978,16644882551),(979,76169927396920721639481432),(980,62264992854384571494826031),(981,932354531118497878),(982,563003285641371677),(983,1085497268072366249),(984,132506722082992),(985,118211527385238),(986,127007553347719),(987,576527280139386935),(989,1121523864993988761),(990,97315168198715),(991,78620316319790),(992,9297816617319285096494),(993,138552290582603),(994,105563652882448),(995,106115355598983),(996,75264044855606371669106860),(997,616563055457122893113695993998),(998,1134987379708313724),(999,1040449725382910154),(1000,105563585765404),(1001,657604169670852686),(1002,4058770143805837008938),(1003,6825826766117115576342),(1004,9298239990317800226878),(1005,125908511481958),(1006,136353267245134),(1007,117660630048832),(1008,138553901154423),(1009,1117024661869035577),(1010,136353803870262),(1011,136352327532601),(1012,113811266068650),(1013,14315123807345938333762),(1014,8486470663288824971407),(1015,118207634554970),(1016,864771402401169472),(1017,102814740168794),(1018,96217603424395),(1019,102816082477195),(1020,14430003350),(1021,12886327359),(1022,1121528813869965393),(1023,126456320417850),(1024,12885688383),(1025,113811198787734),(1026,136352327721024),(1027,16643973216),(1028,1085473625686343855),(1029,1121524407836917814),(1030,133055471313042),(1031,9298028305192797995054),(1033,1139525068826968235),(1034,16913465473),(1036,16644055094),(1037,1035945575462789254),(1038,1135009371148263485),(1039,74961296707182576905371670),(1040,8929061886975671803965),(1041,1135040157474242653),(1042,7637740268269295714439),(1043,1134992875118403645),(1044,15503745190),(1045,136354877939814),(1046,102816149790859),(1047,4722875442960026763343),(1049,12885639231),(1050,596756015640326154993389813899),(1051,16108011631),(1052,16711983288),(1053,132505715417264),(1054,8855414550312466382990),(1055,16107552879),(1056,136353804386393),(1057,7449870383),(1058,11677851744),(1059,16912711773),(1060,131955691233424),(1061,1116975727226069046),(1062,35666521691354353029660697),(1063,1040445877024571527),(1064,1089933788496764944),(1065,481935743771099215),(1066,517946946456313882),(1067,132506721845357),(1068,9298244482376448442537),(1069,138551351017535),(1070,102265051635847),(1071,132506722214096),(1072,131953878491194),(1074,138554371571884),(1077,35667554709024130031992854),(1078,864726866744246320),(1079,1121528814205796553),(1080,1135012665723912256),(1081,136345884762167),(1082,1116998267818156087),(1083,4243246592293017018410),(1084,927794305971216410),(1085,113260167553052),(1086,810742502201876559),(1088,436896998114123801),(1089,35665710034614558912618518),(1091,52896777140706607834316860),(1092,6161743979463638966294),(1093,576496490391207965),(1094,869298093988061351),(1095,1040455772025503878),(1096,76171218835662161023672476),(1097,7600761199083632992344),(1098,576514084724932637),(1099,936862535705018507),(1100,8486295003659353809030),(1101,14362271834),(1102,4612217505313005887550),(1103,10335928343),(1105,35667111987164711735410735),(1106,96216797241383),(1107,4464643543925894299718),(1108,1035926881885814886),(1109,1116999922856960055),(1110,1117027414004408500),(1111,5571448169104933314598),(1112,103915594293390),(1113,96218677321870),(1114,1135009367189028922),(1115,133055337078985),(1116,1085497268072218825),(1118,4243188036150669795353),(1119,12482986047),(1120,517946396499173398),(1122,8412526042313250930856),(1123,35666521691354353029759001),(1124,105562780459024),(1125,1080943079768596527),(1126,113259899117592),(1127,113810661916807),(1128,1040445325188653191),(1129,8523422700980246069390),(1130,1040449725315760270),(1131,7084252354570109820987),(1132,113262583472192),(1133,1040455770549117063),(1134,614091105752709608941301579970),(1135,9187564045974489211056),(1136,114363102478511),(1137,70926017052769),(1138,118761685573767),(1139,1080969475833340048),(1140,1035941726299480203),(1141,1044962120163614886),(1142,5050926654774266365506549070626955),(1143,4612231018861204095058),(1144,1135044011537080521),(1145,623997044324469246772938997935),(1146,4280162589091381600311),(1148,9150449835259665588283),(1149,16979517495),(1150,4722929492202801815581),(1152,70375254491224),(1154,563016481593212990),(1155,4612217503663067455550),(1156,614088083290528070230994960523),(1157,64878769872943),(1159,1085497268139204777),(1161,563012083009732682),(1162,1121528813870252208),(1163,1121523315976626377),(1164,414381198463688733),(1166,571997214079711165617330774162),(1167,72846340898429289400500397),(1170,117112015798416),(1172,114363102445713),(1173,1116995522328051832),(1174,102266997956777),(1175,576523981403512891),(1176,623997044324460250020454170818),(1177,1121528814205984944),(1179,113809789468811),(1180,4058765631409378418702),(1182,1085463728604979342),(1184,1085473625216540847),(1186,70376663924798),(1189,4722911482202070376473),(1190,72846340848885295855566992),(1191,16711983320),(1193,563003285842837578),(1194,69823436044572409723961478),(1197,1040455772629491847),(1198,1121530463808970968),(1199,8412683685340961161351),(1200,16643973226),(1203,7600761172692937957435),(1204,53332555513885),(1205,1049444828667314345),(1206,1040450275608510671),(1207,1121528814205984976),(1209,544971293200973849),(1210,576496490122706969),(1211,4353868498943659786262),(1212,8928737595365163278365),(1213,576514084523606095),(1215,508960090381549647),(1217,576521231281930295),(1218,13825335386),(1219,4722897966455654572094),(1220,576514084456497177),(1221,1040453024387563727),(1222,114363102494918),(1223,1135039612819472588),(1224,9187573055923462799573),(1225,14564352151),(1226,72846488431799445993537592),(1228,644068078464188462),(1229,15436013658),(1230,576523981604708414),(1232,96768768688143),(1233,66524816007216),(1234,414381199000559645),(1236,765703205648056366),(1237,1089997567486255182),(1238,7158129430352400441490),(1239,1085497268072095913),(1241,4381495706021261461097490666356870),(1242,481935193277063238),(1243,14832705692),(1244,837766299459616934),(1249,9298023762556145303600),(1250,118761685926041),(1251,9335079443521531822237),(1252,132506990485703),(1253,9335174027362191507637),(1254,4464643554371925901368),(1255,13825335343),(1256,16107815023),(1257,1089989871509602502),(1258,436884901674221593),(1259,132506990485680),(1260,1085494518957547718),(1261,1085494518957662409),(1262,68725986951197),(1264,2072803),(1265,127008090284167),(1266,1044962122310992040),(1267,4243188036150669828125),(1268,136905574121529),(1269,562985691508981786),(1270,9187505488733838868674),(1271,1044962122311000233),(1273,9187505488733100589209),(1275,436899197137412125),(1278,1044962122311327951),(1279,119305401016411),(1280,72846377854976078946623630),(1281,9187523510829668040878),(1282,517963990832963654),(1283,9150670557827942441133),(1284,1085463729074946190),(1285,38992100843584694522404889),(1287,837768498281513018),(1288,74962256293718159898493070),(1289,118207634554934),(1290,9187577554575019221164),(1292,4612194984015327404061),(1294,114363102224523),(1296,6936818043812565958802),(1297,6825826766117115674662),(1298,114363102445743),(1300,133605160050835),(1301,16107036726),(1302,1035924132972314758),(1303,932356736584630410),(1304,837765749099577482),(1305,576514084523597841),(1307,133054732320879),(1309,128108541042822),(1310,74961370777929629404176438),(1315,1085473625619234989),(1316,15637995687),(1317,1139543210835968173),(1318,113812742463626),(1319,4058765635257266298927),(1320,1121523315976298665),(1321,6161743979463571816470),(1323,7158124910807975280774),(1324,13893132463),(1325,1116978473857392668),(1326,1089989321216409735),(1327,968356942811578464),(1329,102261024219179),(1331,932353986262057098),(1332,37783396506510983476994098),(1333,1026938926433427591),(1334,837765749099683982),(1335,68723839295536),(1336,8892127876879786115216),(1337,7933032298534611050635),(1339,968388282986913931),(1343,864790096045736000),(1344,118207634554904),(1345,1040455773166624934),(1347,8523413693780991524998),(1350,9335169526511208620205),(1351,1135039612819210412),(1352,851283145722814630),(1353,131957033476281),(1354,68723839295544),(1355,76171514199765414411894955),(1356,1040455770481959054),(1357,1134992874514653275),(1358,6457112607209724887118),(1359,85221144526906),(1362,76473561164692741804105885),(1363,1116978479696125980),(1364,1116976276981891161),(1367,7896134288640320413774),(1371,12886425663),(1372,117657945587801),(1373,1089941486219149374),(1374,7600896307069970800654),(1375,837755298839748666),(1376,1089954680358510679),(1377,1139516820946280621),(1378,96768768655499),(1379,8486443636193032790150),(1380,128104850071694),(1381,64986920929199874894807174),(1382,113812943519882),(1383,1135044011469701289),(1385,1080977166776803382),(1386,131949784834144),(1388,119311374590104),(1390,74960484928844494814052412),(1391,563012083009683516),(1393,563013732679901276),(1394,15436013674),(1396,414381199336292426),(1397,576529478290464848),(1398,563014832191529022),(1399,66526963761232),(1401,9150454358653925695640),(1403,1067455378080784550),(1404,130305752514731),(1405,8892267506062434107567),(1406,76171477306276163790143656),(1407,16175112368),(1408,69521130766659259036942470),(1409,896281202871910422),(1413,517963990765748250),(1416,1116991675178483832),(1417,963833548619055126),(1418,1089988764011003926),(1420,9150688575523980214422),(1421,9150634513636217192623),(1422,68915893012529460567990440),(1424,76171477310752275358351477),(1426,1026919682631073959),(1429,1121502422705234089),(1430,4243161012903638130713),(1432,4612194984015663161404),(1433,563012082338488349),(1435,4612122915424226746393),(1436,68725987016758),(1437,4722884455656503885871),(1438,136903225057464),(1439,98967590600810),(1440,1026919682631098536),(1441,927840490828922958),(1442,4243233079294842822703),(1448,563016478237351991),(1449,70376663924795),(1450,436884902144081968),(1452,1121529912375124149),(1453,1049465168827113642),(1454,96768767647783),(1456,64877025058838),(1457,119305401016374),(1459,9298086840439994327101),(1460,1121528813870096557),(1462,932341341542989959),(1463,131948845293658),(1465,508960090314367005),(1467,76171477148607293730848865),(1469,8560329705971848167591),(1470,927811899902132286),(1471,131955220668463),(1472,1116971876787626000),(1475,9298239962829606625341),(1477,1121528813870317752),(1480,1089955232597753970),(1482,927827291252809756),(1484,1117005962520567865),(1485,576496490458251311),(1486,1080962878159519856),(1487,1135039612819316912),(1488,138545579434077),(1490,1080978823225868465),(1491,864776896872423488),(1493,15436013683),(1494,869262905857409130),(1496,16643973210),(1497,9335169500120178032760),(1499,1080966172666880043),(1500,138555109113975),(1501,126451824091242),(1502,136351925067834),(1503,1085497266461581488),(1504,1139543209829400749),(1506,9150512885652569923662),(1507,9150422813660022513722),(1508,74961001559291693955293276),(1509,9298275989428407902297),(1511,623996740801390950243113902171),(1512,9298239962829606887517),(1513,9297861643419081662524),(1514,9298122867041077305433),(1516,1040450275608486038),(1517,8929151952371149709393),(1518,1135009369000632363),(1521,102265051127866),(1522,1135039612752101545),(1523,1135039612752240809),(1525,65289853522526062416937096),(1527,8855401009271242760281),(1528,7896044216647773003834),(1531,4464503913093844484121),(1532,4612231018861271253048),(1533,562982391833141274),(1534,837755300987248698),(1535,9150454359204419666040),(1536,1035913683047768091),(1538,138553901154415),(1539,8597020504648110669993),(1540,126456320352314),(1541,126454307086364),(1542,15435948122),(1543,15436726383),(1544,1117010367815032890),(1545,1116958684795871261),(1546,13825335392),(1548,837738256677929018),(1550,932341339932147846),(1551,1080966725309087856),(1552,126456723005504),(1554,9150670554527931424966),(1557,72846193301955953345216706),(1561,9297996761852725960758),(1567,1089941486219149371),(1568,9298280541963484414126),(1569,752164363649351735),(1570,8486344543253510054022),(1571,932357286340444298),(1573,4722929486155488026641),(1574,113809789468807),(1575,118211392782471),(1577,1116991675178483841),(1578,8892267494516890919078),(1581,16644055130),(1582,72846488431799445993537591),(1583,138552290582606),(1584,1040455773166362759),(1585,138554572120160),(1586,837731659272544314),(1588,7158178969948368552070),(1589,644075225155715142),(1590,16644980855),(1591,136353267253359),(1592,138552290541679),(1593,75264044855604722401665196),(1595,75264524642109967430238414),(1596,562999986166915101),(1597,4612167953620597694493),(1599,580990743364321294),(1600,864759854173741120),(1601,5050884557257033510424541899374731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577435 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7c4058b310cf1 0x10cc2a780c10cc6 0x1a043e8827307f2 0x93c07b82cd0282) (w 0x19c40f784bb084a 0xcec55b806d0536 0x9e2127c7fb0196 0x1a0418d824f081e)) (q (w 0x32c0f787d107f2 0x23220f7c06d0536 0x153c07e88011896 0x7be0f7824f8196) (w 0xb842ac8c6b01f1 0x32a16fc0cb0636 0x93c3e883f9087a 0xd06036829b01b6))) (q (q (w 0xb7c13c849f0fd9 0xd04340831b01f2 0x7bc33f80cb0676 0x1f441fc806d0536) (w 0xc62242df849e 0x284c13c434181ee 0xc6c2948685081e 0xfe416f83410d02)) (q (w 0x1b414d80cb0fa2 0x1b43ce824f03de 0x10042d841ef8ff6 0x3fc08283e3108e) (w 0x7bc065852d0a9e 0xb7e1588b1c849f 0xd0606387c701f1 0x2d6a1f1c0530295)))) (q (q (q (w 0xf321f4c18916d2 0x414320860106be 0x1a7c22a869b01fe 0x9e434e80cb12fe) (w 0x1a5c5f883f503de 0xfe602980e901ae 0x4140c581a51579 0x704065833b096a)) (q (w 0x694417869e834b 0x1a5c1fa8bf107f2 0x14c06b82370356 0x3a4127854f047a) (w 0x1a5a06bc1ef0196 0x2ff408283cd0ab6 0x93c06582870c02 0x3a434e80d703de))) (q (q (w 0x6ac14a8b2a834b 0xfe612082b4852b 0xfe40e5855b0799 0x3fc300869d0196) (w 0x93c06b81a5052a 0x1a5c07481ef0a5a 0x3a407f8bfd01d2 0x2e7c40441a583de)) (q (w 0x14b40d2869f039a 0x35c0f7824f01d2 0x72e22a88f2834b 0x1a7c07f8bfd18c9) (w 0x32c06b81a50396 0x3a412781ef0a5a 0x18045e3829e81af 0x3a407f81030d2e))))) (q (q (q (q (w 0xfaa06bc0d703de 0x1740b583e70122 0x197432d818100c2 0x170c367831b15be) (w 0x65c074872715aa 0x128c07f8847049e 0x7bc29680cb020a 0x32c07f8847081a)) (q (w 0x172a02ec1ef0a5a 0x7bc08280cb00ca 0x211c065854f0802 0x12a40f7852d01fe) (w 0x211c08280cb0a9e 0x1860f7852d01fe 0x3fc42385290f25 0x18406587270636))) (q (q (w 0x1960f7852d01ae 0xb7c048c1551521 0x14c5238809151e 0x1ca40e6806504f2) (w 0x35c12780610e46 0x17602e81ef0a5a 0x23c4164834b06ed 0x845048529084a)) (q (w 0x92a030c12502de 0x282404480610206 0x2a3c199816f0eca 0x2312030c4b50972) (w 0x19657f82df06e6 0x2df20b5c52d179d 0x20b41c4816b100e 0x14b4030805d102a)))) (q (q (q (w 0x5bc639416b8206 0x115416f80211012 0x18457f816b159e 0x2b12030c1050a5a) (w 0x6240bd8afd02aa 0x2fdc396416b96b6 0x9e420c86790bd6 0x3dc492877d077a)) (q (w 0x181c09981030712 0x6b452488470112 0x6240c984b706ae 0x2e7c40a82871162) (w 0x22602e852d1012 0x10645bb83571635 0x157c48489368303 0x1fa41c48a010bfa))) (q (q (w 0x20540c041938102 0x2c6a0c0c52d108e 0x259c34b41938326 0x41408181930302) (w 0x2244628283108e 0x18457f816b17ce 0x2262968809173e 0x840bd80031131)) (q (w 0x224567845507d2 0x1842968809173e 0x14b42b185d48113 0xd04423870d02d7) (w 0x60629680ff149a 0x6020d2c56315d5 0x24b452481490352 0xd5c0b8823f00c2)))))) (q (q (q (q (q (w 0x11545ad818b096e 0x6060448aff18e6 0x1a5c3778c7b0c1d 0xbec1de816b0e4e) (w 0x1ec07f808101ee 0x12dc1ab81811462 0x14645ad81710316 0x2bfc22a823f18e6)) (q (w 0x1d4a044c08900c2 0x16520b5c6a30a46 0x261c37c407980f2 0x6ca0b8c71b0386) (w 0x16220c0c14300f6 0x1743af41cb81ca 0x3a435085270e36 0x162211fcabb03df))) (q (q (w 0x129c395424f85ea 0x199424c8750850f 0xd0214ac287047e 0x129c11f429f80fa) (w 0x1d5c49e85ce8593 0xa5437c83811466 0x1dec00f42fb894e 0x943858ac105f6)) (q (w 0x129c14a807b018e 0x24f453840259722 0xc4c3af42fb8362 0xd5c16e8a248627) (w 0x2d414a841b0c3e 0x3143858ac1094e 0xd065c880250b12 0x1be44808a3310a1)))) (q (q (q (w 0x3143858ac10682 0x129c5c880250b12 0xd065c5875c804b 0xd02189c5270625) (w 0x1c2c0a583c701a2 0x1d2424687570a72 0xa543a884250782 0x129c0f781c3128a)) (q (w 0x15fa189c0250626 0x1d5c0f781c30a4e 0x2f6c29384848683 0x129c3a8834100d6) (w 0xc4c14a802502ea 0xaae15586bc804b 0x11640a081c90655 0x1860e680608627))) (q (q (w 0x1caa195c1a3151d 0x7bc0b84025804a 0x7142bb41718ea2 0x28dc24687570626) (w 0xc4e14a84250ea2 0x1caa155c1cd0555 0xa521a0c35713ba 0x6d4155438195f6)) (q (w 0x7bc3ab83410702 0x18641388287052a 0x2462155c75f0d42 0xd4418b871b1046) (w 0xd0630c82950102 0x5b21c0c0dd0e35 0xfac0c18035009a 0x65c38d80eb04aa))))) (q (q (q (q (w 0x208c14a83810676 0x12341a0808b0b9e 0x18641388287047e 0xe0412a40358ebe) (w 0xaac01a81af02be 0x186413882950102 0x5c201ac75f0d42 0xa5201ac035050e)) (q (w 0x3fc01a404d8102 0x27ac35e852d049a 0x1d242208a24806b 0xa5425c8c55146e) (w 0x1c2c285895481d7 0x1d743a483c711a2 0xcec0268011035e 0x28dc1e082950dc2))) (q (q (w 0x1cac07583570836 0x271c2748546809b 0x1a12075c36f09b2 0x3ac51b416d8b32) (w 0x15dc370873b095e 0x3ae14a81c9038a 0x13943ae8c5d0d09 0x1d220b8c1ef0a8e)) (q (w 0x1cec0b889c71172 0x15dc0e686bd0dc2 0x5c614a81c9038a 0x5c423f816d0e91) (w 0x73435e882101d6 0x954132804d036a 0x1d7c126829503de 0x271c2a34035806a)))) (q (q (q (w 0xa1c01a8c3e809b 0x5b60928c0681d7 0xf1c3ae82391715 0xb20b8c3c11582) (w 0x299a0c1c19108aa 0x2b3211fc355008a 0xa1e40d8575008a 0xd4a155c455152d)) (q (w 0x25e21a0c1b11492 0xb8c35e870b02e2 0x12341898757039a 0x10943a88a370e92) (w 0x1af20b8c2c9052a 0x1d5c0e6868512ea 0x129c14a8751091a 0x3ec2fa81b50592))) (q (q (w 0x299a0b8c1710c32 0x20440180e5049e 0x943fb8a370e92 0x3aa127c2c9052a) (w 0xa543f4815f0702 0x72c40142e38c32 0x9614a8025105a 0x1af20e5c3410971)) (q (w 0x36c44f80ff1106 0x9435080eb05c6 0x123446887570d0a 0x6c409987510e92) (w 0x70c3f4808102be 0x5c4164829503de 0x961648a370bea 0x1fa43ab815f0069))))))) (q (q (q (q (q (q (w 0xa543a88a37091a 0x1a840b882c9094e 0x93c3508381049e 0x9601280fb0c32) (w 0x245422a834b0889 0x96012872a806b 0x7345cf8af3151d 0x5c6168883481d7)) (q (w 0x9420e1c2f10f09 0x7be0f1817d16ba 0x93e1f883f30fd5 0x15b42fb80490be5) (w 0xa562b185f90ad2 0x19e2164c7990b65 0x17aa171c6830ada 0x8dc1084295852a))) (q (q (w 0x1c642b687108627 0x17cc05c86828683 0x17a41e5871c8697 0xb741d783b106fa) (w 0x17ac05c8b148703 0x1ca41a58700875f 0x2edc2b68a628797 0xf36087876f0092)) (q (w 0xfce393856d11c5 0xf3434b856317b9 0xfcc0b281970036 0x1cc42b18646879b) (w 0x103e294802487f3 0x1d3223cc77f0799 0x1b3a242c7250ac6 0x6c02486e70ac6)))) (q (q (q (w 0x1d042b18720893f 0x115405b88ea894f 0x2054099813b090a 0x14a421244a988f2) (w 0x170a257c8151882 0xfe2285c5d30ac6 0x158c1fe451984ea 0xff600d86791032)) (q (w 0x14d61e685271029 0xf322adca230569 0x9642ad455f8a52 0x78400d854f0a92) (w 0x109462084850276 0x1241e6819707fa 0x156e00d84790a6a 0x156a2bbc8a30909))) (q (q (w 0x14622adc3cd0a52 0x155a28cc01b04ee 0x146413180e501e6 0xb7417082790b46) (w 0x18c1a2801b0092 0x142c2a58c5f0f86 0x10946208485020a 0x1242ad81970abe)) (q (w 0xf3400d84790a6a 0xa5400d42e182be 0x9445e871e852b 0x40c14a83fd0abe) (w 0x11e429a80490ac6 0x53c3eb457d8036 0x109428c8c41056a 0x153c2a4855f159e))))) (q (q (q (q (w 0x40c14a80b9079a 0xff400d85350092 0x15fe2be819708f2 0x98c0b08017153d) (w 0x87411581e103ca 0x7dc29480250436 0x7540e884a907f2 0x153c2a4857f0562)) (q (w 0x2e4253849f079a 0x14d40248103052a 0x59423c83fd0036 0x5e2be815f07e6) (w 0x18c0da84a9033d 0x153c2a58c5f05c2 0x41428583cd07fa 0x6c23c85350092))) (q (q (w 0x3cc0158a9e82c3 0x113c5a2402b81ea 0xfe4101851d033f 0x6c02482b303a2) (w 0xac131855b03cb 0x310428c8485028e 0x9421285a30062 0xff40b0852907ae)) (q (w 0x65c0af83f302ca 0x1240828103079a 0x6c00b827908f2 0x794012402b8a6a) (w 0x12141e6855b0a52 0xff400d85350092 0xfaa018c3f308f2 0x39c3e68a5d0f86)))) (q (q (q (w 0x14a406d80e501e6 0x211c00b827904c6 0xf340af871f01fe 0x14d4024802b0ac6) (w 0xc200bc01b08f2 0x11e400d855b03aa 0x14642af85a28057 0x6c23c8049079a)) (q (w 0x12bc01540318a6a 0x14d40248031002e 0x65c00d8479079a 0x19e42b18688802f) (w 0x11ec24283270057 0x20541fc82370406 0x6c0e881d5036a 0x153c2a5819a8063))) (q (q (w 0x2640554147836a 0x67402c852503ea 0x149c00b854f0a96 0x5c01880ab836a) (w 0x5860da8c7e8063 0xc605580310ac1 0x7c2055c19f1055 0xad429281ff0a4e)) (q (w 0x15da0cec0310036 0x87c015854f0a92 0x78400d8031056a 0x133c6204031833a) (w 0x20542b081970062 0x15a43514031833a 0x158c352419d8d2e 0x14940f8419f8d2e)))))) (q (q (q (q (q (w 0x80400d856104f6 0x124128819c83cb 0x6c13281e104f6 0x2f9c5b483f883e3) (w 0x67a0fbc8150036 0x96413281e104a2 0x5c01881e503e2 0x20540ea8ace8063)) (q (w 0x214c38f41e58036 0x7c662f870f0ac6 0x80626483950a3d 0x18c62f81bb0605) (w 0x6860d0881500b2 0x134427084df07f2 0x5c2a7854b0402 0x108c015813b0062))) (q (q (w 0x2e7c22f88390866 0xc0c32c4201902a 0x132428983f90476 0x205422f84e109be) (w 0x152c0d04203874e 0x68628580170a9e 0x7c642381f107e5 0x7c414f84d902fd)) (q (w 0xdec1c381a107f2 0x13441d98397058a 0x2e7c10082030a3e 0x4ec40a80311072) (w 0x146421984230056 0x3fc15782b103ca 0x5fe00d81050a16 0x5c0bf83e50049)))) (q (q (q (w 0x14640cf802b04ca 0x5fe00d810303ca 0x121422a824103ed 0x10920bfc81502fe) (w 0x7c622a8c4104be 0x65c0f883270909 0x205411b82b5036a 0xac00b801b02fe)) (q (w 0xe0c426827883ef 0x153c2a484d10342 0x6c0e8802b0062 0xc45a280248063) (w 0x40c10f8515052a 0x4ec0e88105056a 0x1184211848507f2 0xfcc227842d08aa))) (q (q (w 0x5fc00d802b102a 0x215c23841a183ee 0x1084100c3f30a96 0x31041fc848503a2) (w 0x65c25d84250b46 0x6c40a83f3002e 0xeea101c1a103ee 0x2d405c82790992)) (q (w 0xc428b821b0056 0xad4081821f052a 0xfe409681d1020a 0x10cc09d81e50846) (w 0xac40a854f0a92 0x940fb817f0036 0x107c10040318406 0xc42428c410b7e))))) (q (q (q (q (w 0x6c40a8017032e 0x14aa018c1a103ee 0x10b4077417f8976 0x4245e041a18036) (w 0x426024812b024a 0x79636885690dc9 0x3ba0fbc6750569 0x7da100c01b08b2)) (q (w 0x6c0ea81e3015e 0x7de2928024815f 0x6c0248819015e 0x80e293819c815f) (w 0x5c100882b015e 0x2be00d80310092 0x1194185836f1849 0x124057859101de))) (q (q (w 0x2062100c01b0062 0x210450241f983f2 0x151c25682b5046a 0x9e4024871d03f2) (w 0x74452541f98036 0x223c16e81f918a6 0x940248bb30f6a 0x6841b680ef0a4a)) (q (w 0x13a412441f98036 0x12ac15a85470206 0x3bc0fc84b109b2 0x1245d981a103ca) (w 0x80429284250036 0x1240cb8527033a 0x2bc2c8801b0062 0xb4418588dc83f3)))) (q (q (q (w 0x2104505420188ca 0x8ae13c8819052a 0x6a11ac28518a5 0xa2411a423b8206) (w 0xdb411542358036 0x1c4401284250402 0x15a411d852501de 0x65c0d080af03f2)) (q (w 0xc402481e50b22 0x51c15a40af8036 0x20ac09d8621043e 0x5c0cb829f150e) (w 0x206412682350b22 0x109400d80310092 0x8ac62d413b8976 0x8ec00d80490276))) (q (q (w 0x1494018413b8062 0x9409d8202828f 0xc400d8049028e 0x243c4d780aa8277) (w 0x2ae00d80491032 0x75422c888d088d 0x21dc41541478036 0x152c23b8541028e)) (q (w 0x9400d804907e6 0x2bc09d8525084a 0x9405580170062 0xc41f9813b0a4a) (w 0x18c082829c8157 0x152c23940af8036 0x4ec18d8c5a8277 0x1241f980ab002e)))))))) (q (q (q (q (q (q (q (w 0x58209dc0310036 0x12405580af002e 0x316a0a3c01b0062 0x2bc2a584b7010e) (w 0x11dc0a3801b0092 0x2ac01883f30276 0x7544b580ee8063 0x15b434b40878036)) (q (w 0x15b430740ab8d3e 0x15b439840af8c2e 0x2dec223413b973a 0x1bbc2b686f6828f) (w 0x68606e834082c3 0x95a0eac0dd04ad 0x3fc0fcc0af0342 0x5c292802503c6))) (q (q (w 0x149c05580310036 0x158401882e30062 0x7fc15a40178062 0x80e11b813a8063) (w 0x8ae38f85630e21 0x96636885630dd1 0x6c11e823707f1 0x6c11e82028513)) (q (w 0x4140c989248407 0x8242a3833105b6 0x12dc57f880906e6 0x21c25a89d708ca) (w 0x42b381cd03ca 0x79600d854f002e 0x21c0f2823b0491 0x5c00085671012)))) (q (q (q (w 0x92043c01b0a9e 0x14940ce8af71886 0x73410f88190a4e 0x400d80871012) (w 0x21e2b3854f002e 0x6a0f2c2370609 0x310c0d6423d81fe 0x124561821f05c6)) (q (w 0x153c00b80010382 0x2ac01280870036 0x149400d80870092 0x78c11e81f88383) (w 0x6c043804905c6 0x7040af8525004a 0x6c04380490156 0xb744da81608383))) (q (q (w 0x155404a86ad077e 0x7b41d183e1015a 0xa84024823d0626 0x153c00b80010036) (w 0x2b6219808709ca 0x164356893902c1 0x7d404e80f91006 0xc4423180ad0132)) (q (w 0x794081851d0682 0x4ec15084e50a4a 0x2cac2a581c10406 0xfcc2a780170002) (w 0x149c00d80870092 0x26647a8278810f 0x27600d82b1010d 0x14240fd857b09b5))))) (q (q (q (q (w 0x4440b183930852 0x152412884c50982 0x108404382650a5a 0xfcc13281e303de) (w 0x2bdc0a0882b029a 0x9ec2b3816d096a 0x5c000809d0036 0x7dc04382350a9e)) (q (w 0x14941ba8024813b 0x12405781a1010e 0x6c043828b013a 0x206402482e2813b) (w 0x2aa04ec09d0036 0x21c13d809d0092 0x9ec04e819d0036 0x2054043c01b010e))) (q (q (w 0x2ae0e68560813b 0x6c2a780170002 0xf0423e40ad810e 0x4460438560815f) (w 0x146c14484c70305 0x23c441d8b3d0f66 0x11542d4891506ee 0x1fa418f809d010e)) (q (w 0x4440d7810501ee 0x153c00b8001015a 0x4ee04e80870036 0x6c5ac82e507f1) (w 0x53604e8111010e 0x7340438acf0a31 0x153c00b80010036 0xf940cf4161813a)))) (q (q (q (w 0x534012816382c2 0x4ec0af82650312 0x53608880870056 0x8ec14a8549118d) (w 0x5bc0cf81e3043e 0x53440482890056 0x5c00080870036 0x274088813b0a9e)) (q (w 0x6c40118ac68307 0x85c05a8133077a 0x78c0c182791182 0x12dc10f802b0a92) (w 0x5bc0cf893313ae 0x8dc1c880870512 0x20240e6813b1656 0x5c0008111029a))) (q (q (w 0x8e04e801b0a9e 0x28a414988e50811 0xa24011802504b2 0x8dc1c88933010e) (w 0x4ec0a68b2b1012 0x153c00b8001039a 0x8e04e81110036 0x1cbc0118bd50829)) (q (w 0xd5c11588470112 0x8dc1c884b7096a 0x3fc0a688091656 0x6c08881cd0476) (w 0x21c2a780170002 0x2022011c13b013a 0x6c0c4818b11be 0x2742a780170002)))))) (q (q (q (q (q (w 0x23ca011c0230276 0xa2415a83a102c2 0x153c00b80010046 0x158404e80870036) (w 0x2b605680870476 0xbcc294828911e5 0x2b42b081cd0046 0x6c2a780170002)) (q (w 0x58a056c09d010e 0xa2401582b504ca 0x274043801b0046 0x2b4012813b02be) (w 0x5c00080ab0222 0x5e043801b0a9e 0xce4495401b928a 0xcec06588868047))) (q (q (w 0x5c5ff86bf04ca 0x12543a9402b8102 0x294c0d940878e96 0x1a1c19d80cb0102) (w 0xae015826303c2 0x1fe03f882516d9 0x3944d681a714cd 0xac01480030dca)) (q (w 0x26b40d38023145a 0x8e372802b01ca 0x8c5b680790365 0x22ca011c02b01ca) (w 0x2d4011402b8102 0x394015808101f2 0x1fe03f859480f3 0x11141a984b10a75)))) (q (q (q (w 0x8c05a87f6813b 0x8e03c807f0056 0x8e011852918d9 0x164396864b0e39) (w 0xae03785d10ea6 0x1a1c03489870e39 0x20437d802b0ea6 0x5c4c3402b802e)) (q (w 0x644202830680f3 0x2ae00b82fc80ff 0x2d4a056c0d70d49 0x5c3db40d7802e) (w 0x4ee21289e48223 0x920a6c4e10049 0x12ec275416189a2 0x60e25d84ec82c7))) (q (q (w 0x920cec4bb0849 0x132c012419f899a 0x70600b82ac8343 0xe320f9c4bb03e5) (w 0x5c20d41f98976 0x80e00b890083f7 0x1442115c0170a1d 0x5c2864235802e)) (q (w 0x8ee1c18024846f 0x9211ec4bb071d 0x5c2974259870e 0xa2600b853084f7) (w 0x7d2149c0170831 0x137c01241f58976 0xa7600b82a8852b 0x25ea14fc4bb1159))))) (q (q (q (q (w 0x5c4c142a1802e 0xab625d89d28553 0x252a157c9910049 0x5c47e42e1802e) (w 0xb9625d88f085c7 0xf5a17ec4bb116d 0x5c11743038976 0xc1600b8974845f)) (q (w 0x191204fc4bb013d 0x5c4ce430b802e 0xc7e25d8b208627 0x24ba193c4bb08b9) (w 0x5c44a4331802e 0xd0600b8b3a8673 0x102a1b7c0170ee1 0x5c5e44375802e))) (q (q (w 0xe1e00b8b9a8707 0x721c6c4bb09e5 0x12ec58c401d8976 0xe4e25d89aa871f) (w 0x197a1cac01716ed 0x12ec52e43cd8976 0xfae25d8c6c87af 0x105a1f9c0170801)) (q (w 0x101401243f9802e 0x1006514802487fb 0xa0212ec4bb04b9 0x2d6401242818976) (w 0x102625d84ee880b 0x2622205c0171115 0x97c0124415802e 0x105e00b858284bf)))) (q (q (q (w 0x175220cc0170985 0x5c2b2441b802e 0x108625d880c883f 0x224a212c0170f4d) (w 0x5c0b34429802e 0x117600b858c82cf 0x44a194c0170651 0x120c0124113802e)) (q (w 0x1186237802488bf 0x11aa231c0170b75 0x12ec025446b802e 0xba600b82e88097) (w 0x852179c2f30049 0x5c5194215802e 0xebe25d83ae802f 0x4ea012c07f0049))) (q (q (w 0x1e5c34f407f8976 0x33e06787248277 0x1c940ec840f0d2d 0x204469446f8a02) (w 0x1bbc03c872688e3 0x11ce397871100ba 0x141a180290aad 0x211c1014479818e)) (q (w 0x20cc02e885a8907 0x1c4402e872e890b 0x1c42253c395093f 0x1ec23c44a990f2) (w 0x1b614d806c88f3 0x6a14dcc130e59 0x1b400d44af981e 0x2c740488b9e8977))))))) (q (q (q (q (q (q (w 0x2162048c1cd15fe 0xb943c044c1824a 0x12d407583330f96 0x40c0828aff0972) (w 0x73404888090982 0x31cc0b78b5a8987 0x13160e68aff08aa 0x6c4c2806118e1)) (q (w 0x130c26283eb0712 0x2444048053081e 0x24629381cd105a 0xe2633b805d0d11) (w 0xfac261c8370035 0x200c4748aca898f 0x132623c8a590102 0x24426484a7098d))) (q (q (w 0x103c08181050a4e 0x211c1498472894f 0xfac253801d0d5a 0x3fc082840f033a) (w 0x1fba239c5270122 0x274400d44a7834a 0x13f41498678898f 0x131c149849e8997)) (q (w 0x1ab407f88470996 0x132e0488527020a 0x133638b805d0ea9 0x320a265c4cb081d) (w 0x295c3ed8413107a 0x10cc48b832705e2 0x1324062819d020a 0x29640408803081e)))) (q (q (q (w 0x24429384730996 0x10e43e6409188f2 0x167c60e862f0a4e 0x394073858f0fe6) (w 0x11e4048847381b6 0x132627e801a8123 0x6a239c47908e5 0x133e03684cb892e)) (q (w 0x11e460e862f0122 0x12ea268c4790b3e 0x82c05944db8122 0x28c06a83a301da) (w 0x1b425740b38776 0x11cc06288030122 0x41c3d8894c81ab 0x1bc401801311d6))) (q (q (w 0x276c23980c501f2 0x8da076c40f033a 0x1ae4015822909aa 0x113c22a87550122) (w 0x35426d89d101da 0x200c07c840f0a4e 0x35623984d1018a 0x6c4e88455181d)) (q (w 0x97411b410780da 0xac26586ab1732 0x200c036844f020e 0x314293840f01f2) (w 0x303a083c09108e6 0x31440189d101da 0x244036801b08e6 0x35626880d5020e))))) (q (q (q (q (w 0x103a059c2590165 0x35606a80ed89fa 0x1a22083c3f30cf1 0x41c33c83f50a4e) (w 0x65c3df806f0b66 0x31433b847301f2 0x35623c80d50c4a 0x41e1828b550bd5)) (q (w 0x147c30183c10789 0x22c4592820d04fa 0x86c0f0821f04c6 0x1ac46408add043a) (w 0x41c35a86af0d82 0x1fdc06080b509fa 0x149c242840f1166 0x20b40da84730122))) (q (q (w 0x1d40ba81b30266 0x15c4336410781aa 0x2442938485020e 0x41e06a882d036a) (w 0x16cc29c83f30ce5 0xfd42ff80fd11ce 0x19dc344867904e6 0x20b429380910cda)) (q (w 0x67423c8075145a 0x41c1328a21081e 0x3540ba800b08e6 0x82c27e821c8417) (w 0x41c132826303c2 0x149c0d984850266 0x1d43fb80b5081e 0x24423980d502ea)))) (q (q (q (w 0x41e55b801a8123 0x1fd2105c3570525 0x1143f440e181c2 0x97604088d5183a) (w 0x9ce34884970d39 0x17f41e2c8af0fe9 0x13f403681c1036a 0xbf45d244738266)) (q (w 0x28940ed825d0a72 0x1d4005800305e2 0x2b140da81c088f3 0x19e2239c06d08e6) (w 0x16cc07e85ff1666 0xaac19a44cb837e 0x6bc33984cb0d06 0x2c00181b504ba))) (q (q (w 0x244335868900ea 0x2adc3fa80c10ae2 0x244335868904da 0x11e219ac2a50a5a) (w 0xcd434481f7033a 0x11e61f5801a866b 0x41e04882a5020d 0x26d400c830103f5)) (q (w 0x15e407e86ad0cf2 0x9a4135811d0bfe 0x70411785710462 0x19cc34086770636) (w 0x19ec33583350bb6 0xe9c2a884fd0c46 0x2441528ab70866 0x41a08ec7f50182)))))) (q (q (q (q (q (w 0x30411385f30922 0x11cc11385e50fea 0x41e3fa80c1054a 0x2d4060886b0bb9) (w 0x131a117c4fd00da 0x8c627e82a500da 0x43400d87bb18dd 0x384020823100d6)) (q (w 0x89c099822f01f2 0x111c4fe821f0452 0xa94036807508e6 0x41a035c09109fa) (w 0x4cc0d98a830082 0x1ac0f18455043a 0x6dc2eb85dd00ea 0x31405a8c61044e))) (q (q (w 0x2443ce82a50182 0x2304313406b89fa 0x2d4630806b08e6 0x1ae04882a5018a) (w 0x2572083c0790ce5 0x19cc03c83eb13da 0x169c53b421d91aa 0x52403c81b10ce6)) (q (w 0x4bc093821d1756 0xc4a093c6810006 0x9e411e83a507be 0x19ac33b80e9024e) (w 0x32c00d41278016 0x8be1c98c0f043b 0xad402e82a3101d 0x2443fd80a10712)))) (q (q (q (w 0x1c52050c52700a6 0x57c23b87d510ee 0x2b1451d8a8e8463 0x8c2134c003039a) (w 0x1962117c22f181e 0x133400d42318502 0xa066078bbb0a4e 0x44629384cd0221)) (q (w 0x1a72140c22f0501 0x8bc5dd828101ae 0x1ac340422f981e 0x104117819d0fea) (w 0xa06293818b02ee 0x52c06680d10421 0x1e6c0fa891d0fea 0x8bc0ce842f0502))) (q (q (w 0x10400580030db6 0x149c0bb85370a7e 0x75430a40cd8316 0x1a040f1871701fe) (w 0x149c34e80cd0d72 0x4443a940cd82be 0x273c0ce86811882 0x121c26681750002)) (q (w 0x8bc0c580cd02fe 0x29605280f0819b 0x12b446d80d50f35 0x149c243819d088e) (w 0x3340c5817902f6 0x135c13d40d5845e 0xe443a984d5014a 0x5040a181150556))))) (q (q (q (q (w 0x1d5419b80d50346 0x96c2458865090e 0x5ec0bc852704c2 0x62c23b8717019a) (w 0xaaa066c6db045e 0x111a06ac43b0346 0x78c2d741118656 0xdcc1f187f483ab)) (q (w 0x1a5434580791012 0x5f4093427b8d22 0x115c10f820705b6 0xc8c21780ef1012) (w 0x5dc01e800f045e 0x14dc29e853f0316 0x1aaa093c17f08fe 0x3a409386af00f2))) (q (q (w 0x10bc099891d04f6 0x104005800f019a 0x5dc117817f0a7e 0xdfc57b41278316) (w 0x1c740ea867684f7 0x3c2140c3eb00f2 0x2e640be40a98152 0x1a52152c2810ce6)) (q (w 0xa94180c69100f2 0x3341f581270f3a 0x5dc0ce827b0266 0xb2093c22f0316) (w 0x115448a895d13da 0x11fc13d81a3024e 0x3c117819d085e 0x5fc29b818b02ee)))) (q (q (q (w 0x49e1da87f4805b 0x14dc02084450a36 0x62c0bb822f033a 0x166c405427b82fe) (w 0x7ec35842a58ce6 0x23435682a500d6 0x2a4c1ec802f056a 0x292415683bf0782)) (q (w 0xdc001843304f6 0x7e4199853f007a 0x5fc016848905aa 0x8bc0ce8a510016) (w 0xbe0c581770346 0x2ada046c1070ced 0xbc02a83130f92 0x62c0bb842f0346))) (q (q (w 0xb44e8817f0a7e 0x3fc08181ec805f 0x7920f6cab70fea 0xbc3cd844d024e) (w 0x67452883910006 0x62c0bb817f045e 0x47433641278082 0x7b4093801b09fa)) (q (w 0x2bdc3cd81b503ea 0x6745288391005e 0x5dc0208003045e 0x5fc01689d10316) (w 0xa04357402f8016 0x2c40be411d8dda 0xfac08e80790ce6 0x87c0be808c823b))))))))) (q (q (q (q (q (q (q (q (w 0xfac180811d056a 0x2adc02982b4811b 0x4cc0d182f9011a 0xb3c0178a110f06) (w 0x674217802d0912 0xf400180cd045e 0x5fc29f818b02ee 0x44e7801a805b)) (q (w 0x5141f5879b0142 0xc117819d1882 0x121c251817504b6 0xb60c5802d0a4e) (w 0xbe42083951625 0x14e2ac84990001 0x19a4000805d0cad 0x4760d4879a811b))) (q (q (w 0x6740bc80d508f1 0x5ec2938487045e 0x2fe2093c18b005a 0x125c63784d50162) (w 0xfac066812718e2 0x5e4088844f01aa 0x149c243822f033a 0x3360c5802d02f6)) (q (w 0x31c463784d502cd 0x33415a821f0036 0x12b406a83eb0666 0x8bc0ce81790222) (w 0x96c2938865090e 0x3360c5802d02f6 0x41413c8375093d 0x29406680a1090a)))) (q (q (q (w 0x12b41c888db022e 0x128c06a811108b2 0x219424382cb066e 0x149c130825b0916) (w 0x8bc016817b02f2 0x1a52016c18b033a 0xf9a050c0e9015a 0x6a052c9a5172a)) (q (w 0x7dc05089851762 0x1a02056c02d081e 0xa9c35540cd820e 0x41e4e180790dfa) (w 0x28408383010d39 0x25843ea87dc820f 0xa9c46c41118aa2 0xf1208bc1b5039a))) (q (q (w 0x45c0bb41278266 0x103c139818b090e 0x45e01681f718e2 0x33408b81271589) (w 0x57c23b81110036 0x62c0bd804102ee 0xb420781f70142 0x1e435c40ad815a)) (q (w 0x1e419e40b18162 0x135c05241178602 0x5841bd81170d3a 0x10fc4a0820d0506) (w 0x2a3c0b68a3b0722 0x121c0bb815f158a 0x9940c5817b0006 0xb420781f70142))))) (q (q (q (q (w 0x8a40588809039a 0x62c2438177019a 0x87c20781f70142 0x11dc088802d015a) (w 0x40c2f440a582be 0x19dc114822d0d5e 0x1a1a052c0ad014a 0x1a8c38e807903d6)) (q (w 0x121c05286fb0ea6 0x103c0fb80a10316 0x9042cb40a5805a 0x2bda056c45508f6) (w 0x9a40a4866d0f7a 0x19cc63d85ff015a 0x122c0f586890d02 0x5ec01b80410006))) (q (q (w 0x5dc1c28391029a 0x2944328333081e 0xb40c581f7090e 0xf042fd8696815b) (w 0x2b43ff86a507fa 0x103c0bb83850722 0x121c05288650666 0x2b6016818b03ee)) (q (w 0x28540da821f020d 0x35422a82ab08f6 0xe141c880ad029a 0x294432833302ee) (w 0x103c0fb818b090e 0x27a408340b1805a 0x52457b81b5095a 0xc05680b104d2)))) (q (q (q (w 0xe141c8814d02f6 0x2194199840f02ee 0x62c0fb8487014a 0x7ac00d40a5805a) (w 0x2944c286950cee 0x103c0fb84870142 0x5e2016c18b005a 0xcb450e83510102)) (q (w 0xb40c5886506d6 0x19dc13583e4814b 0x2b634a860d0d5e 0x2c639689f70c35) (w 0xfdc20b40cd8d46 0x44606e81d2820f 0x41c34b86b10cf2 0x17fc0ea8602822f))) (q (q (w 0xdf406681170c02 0x3341078010819b 0x247402a80a9015a 0x7dc19d815f11aa) (w 0x104005853d0a7e 0x3c217813f006e 0x2be401e835505ba 0x2b1409984ab01de)) (q (w 0x5ec0168a1d0b4e 0x62c052852702ee 0x1a5c21a860e8153 0x18541858612815b) (w 0x2b61e680ad0672 0x19fa066c21b0d01 0x2d4066830b0436 0xe7405383bb036e)))))) (q (q (q (q (q (w 0x29e1c680f10746 0x2b438b830b0f55 0x15d41d38007014e 0x3bc56281330152) (w 0x4fc1ab84ab0b4e 0xdc01e8a1d06aa 0x2be4001800f0082 0x14f423f817b02ee)) (q (w 0x29429381f70a7e 0x32c0c5815f085e 0x204a003c02d0676 0x1c24484870666) (w 0x1c5a003c18b005a 0x13240fb402d96de 0x149c34a80e9005a 0x2d1433540378cee))) (q (q (w 0x80a020c69d0d36 0x16ca052c69717c6 0xf7c23c40a7802e 0x2b61fb82028153) (w 0x80a066c5d90711 0x17fc33c83c112d2 0x49e1898278822f 0x151a09fc3df0035)) (q (w 0x7ac5de4145865e 0x26141fb887a82cf 0x5de422801a82db 0x151a0bcc0db10a9) (w 0xa3c188830d10be 0x4ac14f8481154a 0x1b5c09e868e8317 0x23ec251878f0db6)))) (q (q (q (w 0x1c9c2e38724827b 0x61c03f81fb0d2e 0x247c1ab81b5038a 0x4941e08513028a) (w 0x134c09e84e30092 0x12040fb85270a8e 0x4f617e823080ff 0x78c34e87870d29)) (q (w 0xcec09e82790096 0x71409b404b86ae 0x10209ec1251266 0x9e40c3806711ea) (w 0x12cc11881c5089e 0x4f4025886f096e 0x67403f80110676 0x149c2a384d309c6))) (q (q (w 0x12040fb804911f6 0xcec2574041851e 0x67409e404b8022 0x12040fb88fb0096) (w 0x1b42025c04900da 0xfbc1ab87670526 0x1fe10186d080cf 0x27cc13c8203075d)) (q (w 0x12c1e0807f13da 0x7dc02083ef07fe 0xfbc03f4041825a 0xf040c5829f0a8e) (w 0x10414784810256 0x223c03c8a9c8097 0x4c36686db1052 0x23ec00482c1001e))))) (q (q (q (q (w 0x4e4e489d8801f 0x1b4096800f138d 0x12040ce80130212 0x236411488c0801f) (w 0x4e05a896d0976 0x1a7434885871329 0x1b4009868b09ba 0x261400d401392da)) (q (w 0x1b41dd896d0026 0x1a5c60889cc8027 0x149c47d88f509ba 0x151c02084d30212) (w 0xe9c240828f001e 0x8a420e871080ff 0x42447d807f0d5e 0xa3c007854709a6))) (q (q (w 0xb74009407f8902 0x23ec03f82790772 0xe6c02581090a4e 0x151c020812b0306) (w 0x4e240828f001e 0x1b44b68c6f0035 0x4c38e86a30132 0x151c26981830736)) (q (w 0x149c47d812b001e 0x10414781090902 0x171c3a5400f8096 0x171c35b40138d46) (w 0xca400989a30d16 0x2a342a28187036a 0x149c084806d001e 0x922007c1f70082)))) (q (q (q (w 0x1245e080138206 0xeea020c1250256 0x12e2c9815d17d6 0x7e404a815d01b1) (w 0x3044e289e30096 0xf040fd80708097 0x12dc25a83570096 0x1b400784810a8a)) (q (w 0x10409282450a4e 0x1c203fc1f70256 0x1d9c328898b0852 0x26ca04cc9b70782) (w 0x7e404a809f069a 0x2644e283bd0732 0x1fc0c68547136e 0x404060838f0ff2))) (q (q (w 0x1b40078481025a 0x4ac12281f70a4e 0x29203fc041024a 0x186a04ac6a30d26) (w 0x2e9c1ab840b132a 0x1c7204cc20303f6 0x2641e383a90162 0x1b403880951182)) (q (w 0x104007848104f2 0x1c603f81f70a4e 0xd5c02583c103f5 0x71450384b7096a) (w 0x4ac12281f70902 0x61a025c041024a 0x23ec025807f88ba 0x149c26e81010082))))))) (q (q (q (q (q (q (w 0x10403888750fce 0x169414d861a8097 0x71425b83570526 0x12c13c845d030e) (w 0x1c426e87e710ea 0x10400788fb0902 0x23ec25d404b8a4e 0x102c30440718082)) (q (w 0x12d40c9827311b2 0x125c02981c5140e 0x149c007848100e2 0x1c6020804b036e) (w 0x185435c840b0d39 0x3c02581b700e2 0x8d2025c5270082 0x71403f4071889e))) (q (q (w 0x1ae4088869c812b 0x10400787170c2a 0x151a04cc1f70a4e 0x133c008851300ce) (w 0x10447d812d07d2 0x12d425b80990096 0x10447d807f0902 0x10447d80950132)) (q (w 0xce434b40678132 0x1a5408984b706ae 0x12c09e80670c02 0x120429381f7033a) (w 0x104036800f11f6 0x4940b78020801f 0x19e3b487108097 0x1fe30d80dd0e39)))) (q (q (q (w 0x105204ac47f177d 0x1574454409986ae 0x7ec1ab83850972 0x14c392867f001e) (w 0x125c00883c1181e 0x89c33f409f8e8a 0x70441b80490d6e 0x1adc04f81b50ab2)) (q (w 0x132058c8370092 0x1c543c68613051a 0xf744f9872508fe 0x22a427280b10bde) (w 0xf0404f81c9038a 0x1ccc02480110d6e 0x14c24b88370dae 0x31452f404d8e8a))) (q (q (w 0x2c61ab81fa813f 0x13ec1f589ed04f1 0xb9a06cc67d0ce2 0x33400d410986fa) (w 0x4fa066c0d907be 0x9e41f084fb091e 0x33432482d5059e 0x25bc5d5813e81b3)) (q (w 0x19e41ae868308fe 0x2eaa088c357019a 0x67409f84f90ae6 0x19cc31480cd05aa) (w 0x36431480a90222 0x19e41e081fb0d12 0x19e2054c6890a4e 0x19e2054c0a916c6))))) (q (q (q (q (w 0x29a06cc6891672 0xf04535867301fa 0x45c05486790cfa 0x3e41da8a24814f) (w 0x5c1ab89990ce6 0xf0407e85b303f6 0x1e4405481970cf2 0xf82053c117014e)) (q (w 0xb3c08b80a701f6 0x4c2053c0cd05aa 0x2fbc1e540a99592 0x44624f87d8819b) (w 0x44e169842d0065 0x9ca08bc9d10625 0xa8c1c4413d82fa 0x5162488682827f))) (q (q (w 0x57609188ab0c49 0x60e34f89f70c2d 0x31ba089c42b0225 0x1bba0c5cc15078e) (w 0x16f42e1418d955e 0xd5c48a86ac8327 0x2574104830683ab 0x7960e481c51716)) (q (w 0x1e6a08bc11704f1 0x2d0a0f6ca110102 0x27440e481f590fa 0x167c18d862e83f3) (w 0x36c07287f31616 0x8b6236892a841f 0x13ec52683790e39 0x8b611680f9016a)))) (q (q (q (w 0x6a117c3811499 0x209c5c38231891a 0x14ca11ac4fb0ae2 0x238418b8235108e) (w 0x32c0ef80fd0116 0x8b211ac1b50676 0x111c0ac823508aa 0x67404086530362)) (q (w 0xc6405a876a82b3 0x8c4958c6901f2 0x32c0408a590d0e 0xbb2011c4fb0676) (w 0x3e405a8141015e 0xb7404080e50632 0x34429040af8882 0x1fdc073814b01a6))) (q (q (w 0x110401180af183a 0x564099819d12b6 0x12c404588e68047 0x2a45338a25105a) (w 0x6740118445085a 0x13ec11740238102 0x2d428283190117 0x20407280f90016)) (q (w 0x256a054c2790046 0x11044c740af833a 0x11c04e8321068e 0x40407d819d03be) (w 0x1fdc07388b30296 0x30746348653105a 0x8c28280a9015e 0x8e13c808114b2)))))) (q (q (q (q (q (w 0x11e3fb81030295 0xad404582d918e5 0x18fa045c04704f2 0x11f455c865515c6) (w 0xb645a0821109a6 0x7340d182b308ce 0x8fc16e808b038e 0x2d418c827904b6)) (q (w 0x3e40ce80930232 0x3fc42380e514b2 0x8c02380af183a 0xac4131408b8102) (w 0x3e408c808b035e 0x11c0578c1d01ca 0x8e52c80810046 0x240a182cd0685))) (q (q (w 0x83c07c408b833a 0x3cc3bb80c88153 0x1e6c59281a30152 0x71c13c80470226) (w 0xac4045819d0206 0x442045c5270046 0x9e427d86ad0832 0x2be0118103020a)) (q (w 0xaac0328105005d 0x50c05480b5015e 0x22c0d881af0282 0x9e402385270046) (w 0x250408e8262805f 0x3d40ce8be5118a 0x73457f807b0046 0x11c5f38b1c808f)))) (q (q (q (w 0x7b2023c1cd15fe 0x1ec1938141033a 0x2cfc2d0871280cb 0x2d0c2a18b9d06c2) (w 0x1640118065118a 0xac413a804700de 0x98a023c527005e 0x69c59280f50062)) (q (w 0x44c3cd81410352 0xbc023807b033a 0x18ca017c5270046 0x1e6a018c7c114d2) (w 0x149c03d8023033a 0x7840f48030808f 0xc627d820f04c6 0x4542cf889d0f1d))) (q (q (w 0xac0f487c10c5e 0x1214107803104c6 0x13ec0d4807500f6 0x121408b403184f2) (w 0x166102820d08f6 0x1a2202bc0570d81 0x15c2428bd30522 0x99413f80590056)) (q (w 0x69c0898b250062 0x149c01180470282 0xc640ae4031805e 0xa7402b4047836e) (w 0x1afa02bc48504ca 0x12140238057053a 0x9940d8882d0286 0x15c446c405784fa))))) (q (q (q (q (w 0x99402b81b5024e 0x17b202bc023090a 0x29fc588813112e6 0x6c40fc801a80b3) (w 0xa5c07d80590282 0x13ec011826500ae 0xc4a02bc48504f2 0xdf44c24059890a)) (q (w 0x135423484fb097e 0x13541448c6f18e2 0x8aa032cc6f18e2 0x31bc26a84fb0316) (w 0x31c4032868110ea 0x16613c802300b2 0x196099821b0c49 0x113c11b821b0d0d))) (q (q (w 0x134c0b182d10066 0x7a404982470422 0x11c05a80650632 0x121413c84fb0152) (w 0xce0a18133033a 0x261460a818b0309 0xcc3fb80b50036 0xce242827909f6)) (q (w 0x6da023c485024d 0x125c5b340658b6e 0x1940e0406f904e 0x236403780e301f2) (w 0x5d40da804718de 0x121401981b30362 0x27440f381f48067 0x191c4828b1080cb)))) (q (q (q (w 0x16401980651532 0xc40118057033a 0xc6293802f090a 0x274401d8c7706b5) (w 0x8c018819d008e 0x149c046802f0a4e 0x1a5c22485b48047 0x235c360402f820a)) (q (w 0x1acc39c4033903a 0x1742938742808f 0x15e07486990e26 0x69202cc4950035) (w 0x10bc21684b306ae 0x4a4323872300bb 0x196389812f025a 0xe1a037c0530e6d))) (q (q (w 0x29fc0008aff036a 0x15c096812f0252 0x13e43ed870280f7 0x73c1bb801b09f6) (w 0xb4c03d84b315fe 0x15c217842d05ae 0xf0415086f080f7 0x1c0c399895d0fb6)) (q (w 0x13c427d84f90e7e 0x217c1ab801b0862 0x10c403d82650a8e 0x1c8c02b842f085a) (w 0x1ee03281f700ca 0x17b407d84ff0c21 0x111431882dd0c7a 0x1cdc24a87330fb6)))))))) (q (q (q (q (q (q (w 0x1a6403781cf06ee 0x29fc16b82d30856 0x1c8c096812f0252 0x6d4217842d0966) (w 0x1be33e807b15fe 0x196037852700c9 0x1be11483c700bd 0x1cdc24680d70d31)) (q (w 0x19f203dc0650e72 0x7dc03d808b89fa 0x1c8c598871280f7 0x191c13680650e72) (w 0x4bc0948a7f00f6 0x1ee39b8699025a 0x1ee03d808b081d 0x1ce402b82310e6d))) (q (q (w 0x1cda02bc07b00ca 0x10b40778739091a 0x149c0d5801b00ae 0x23ec094812f025a) (w 0xf044bf40658cfa 0x253c37883f50e72 0x1f6c34c871303b2 0x103c381873f0e66)) (q (w 0x13f428184f70a02 0x4a403286470cfa 0x6ac00d812f025a 0x1ee097812d0252) (w 0x1ec246804700a5 0x1c4a023c0570e6e 0x4a4032864700ba 0x253a02bc12f025a)))) (q (q (q (w 0x1ce4571831f13fe 0x1c4c39b83f500ae 0x1943238047081e 0x1c8c097812d0252) (w 0x5c43c58c2a808f 0x20743454057808e 0x211c14940338066 0x19617587fe80bb)) (q (w 0x1b0203dc1f70fc1 0x22e30186b113ba 0xc9200ac36f0029 0xe9c0a5838b05aa) (w 0x32c20f40938136 0x29cc00040a98676 0x88c28d84b106de 0xdc42e1833b0196))) (q (q (w 0x125423c40af808e 0x223a069c7270e4a 0x67405780d300d6 0x15c1a9839b0476) (w 0xc8402280a90e52 0xecc1db809f0fa6 0x89c0498279018e 0x32c33c86b10bd6)) (q (w 0x24e04d82c50676 0x2a6063806b150d 0xdec05a881f04f1 0x16c09989a8815f) (w 0xc94022801b0436 0xcec065836b0692 0xfc00a40d380d2 0x28941a989290002))))) (q (q (q (q (w 0x67405480d3007f 0x26c05a833b0196 0x1a405783b7018e 0x24a400a80008153) (w 0x8ec26c8057144a 0x2bc06383b70152 0xb1419d80cb00d2 0xfa00ac0470136)) (q (w 0x17201fc33b0196 0x10c01c820501e2 0x88c20383250486 0xdac1ce839b0732) (w 0x4401f835709b2 0xcec06383b3076e 0x24c00a809b058a 0x9c5174015808e))) (q (q (w 0xe6064814b00fa 0x1a2200ac09b002a 0x7ec1fa884b0022 0xd4c33b835707ce) (w 0xecc1db862500ee 0x26c1bd833b018e 0x2c400f403f862e 0xfc13c80c90792)) (q (w 0x24c04d80150bb6 0x7e04d8038802b 0x23b431282270bad 0x31c1d983b70a3e) (w 0x5410f81b7003e 0x308448340158136 0x32c008895d0d82 0xe6c11d84fd062a)))) (q (q (q (w 0xd4c02b83570d5e 0xb141d983b70c56 0x26c19d87f10126 0x9e201cc0150cda) (w 0x177c33680391102 0x56049837b002a 0x2a0460e854d0c49 0xcec065858b0c56)) (q (w 0x130a01cc0c70136 0x97201fc33b0196 0x27f4543830f174a 0x1740ce819e80bb) (w 0xb1401f805d8386 0xfe1d980c70136 0x1ea02ec2c500b9 0x1ee5d585c908a6))) (q (q (w 0x3f40fb8a9b07cd 0x1d1c03d8bab1336 0xc8401f805d1336 0xdec06383b30072) (w 0x5404983170136 0xe618285f8802b 0xfe00a814b0649 0xfc02ec2d50715)) (q (w 0x1a5a00ac09b002a 0xfe388860f07da 0x1ee07f82e30c1d 0x1a5c397805715aa) (w 0x7dc1628711013e 0xecc1db82ad081e 0x3dc105835280af 0x15c07f8847076e)))))) (w 0xecc1db82ad03ee 0x98a02bc015003e 0x139c21b817f03e6 0x938092))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11677450286),(3,1941675),(6,1026919682631073931),(7,139104395567159),(8,1139547611097399374),(9,1116998822876577960),(10,7785458355841612841111),(11,53332220174353),(12,807170154837630486127003123784),(13,7919747134),(14,74962256293718162583183475),(15,7896156836882141085847),(16,1035924683063902376),(17,8523359635189950996526),(18,616566985868173859837609050226),(21,136351187067000),(22,16107036762),(23,7121280948508937543738),(24,614088082847680094081622368302),(25,1135012671697158205),(26,75264524642109966758838415),(27,16980508762),(28,9297843628467057778736),(29,75264524642109967228846280),(31,837755299041001546),(32,139104395731117),(35,229),(36,139104932995265),(37,1035930730445004973),(38,1139547610358341734),(39,96215253868599),(40,9335174030110903435433),(41,11677851755),(42,14362820694),(43,7822369860587302879383),(44,64878367531070),(45,15435948079),(46,117661905821842),(47,35667481079689765741641784),(48,8892199941072168656987),(50,126456320417847),(51,85768349900827),(52,16643973175),(53,571996610391542078202509271095),(54,12885418039),(55,299617156988141715741573890103),(56,1049405241550372920),(60,531483586009358398),(61,7121006221785379332155),(63,1116978477548396571),(66,138548934877277),(67,136354877866095),(68,616566985941803188153041789019),(69,1135012669683269696),(70,16912859182),(71,4169446089253156413457),(72,14429937839),(73,338961783795721718503089634955488360808563),(74,1139543210769096880),(76,114905475375129),(78,614088083290492036487918715022),(79,118207634554976),(80,16912957503),(82,102265051086906),(83,14563565622),(85,37783027522077269000945690),(86,53332421574685),(89,64986736475271586485788786),(91,136905372786883),(94,1121523315976560841),(97,914281307998478365),(101,639039),(102,72543445067951670966362199),(103,15435948128),(106,76171514199764864320528555),(107,7919747131),(108,16912154678),(112,96217804750987),(116,516155),(117,76171477306277264442646680),(118,12550332471),(131,544988887333396509),(132,6612357719400096767539256075337800),(135,12483674158),(136,1135039061318090848),(141,119304998051895),(143,873791246241448070),(144,873793445264703622),(145,873797843311214726),(154,1121528812863619241),(155,9187564043226314031272),(156,481918149437308975),(157,8855301948774091194429),(158,62266542416923806252064806),(159,16911949871),(162,131948845064246),(163,1044962122311016622),(164,126455112851590),(165,117657945956491),(166,136905640812658),(167,126450280030247),(168,9187564045975429071022),(176,1099002567986659442),(179,1117025211222253623),(180,58034047669664598922551360),(181,9150422798818159280241),(182,927827292595167325),(187,95665431248958),(188,698121168188039223),(189,102266125508746),(190,517946396499173414),(191,16912957555),(192,127005338452103),(193,72542412068296291466829906),(195,12886327342),(197,1117005964735357015),(198,963883580156223566),(199,1135039611141693582),(200,1121528813870252205),(201,684626314170916880),(202,102258205646891),(206,1859699),(207,15235440754),(208,134705409843314),(210,68725987041360),(219,136352327991353),(221,13893132430),(224,35738289111088),(229,8892267506061763010702),(233,4243043903368260198426),(234,9187518993482789290065),(235,864770300876505137),(237,113813212414094),(242,75264524642111066874454191),(245,132499137585207),(247,53199192941416428486459447),(248,76171514199764862105985198),(251,2072690),(253,6510280784),(254,9187564043226314367183),(256,614091105863399089378906620072),(257,6510313560),(261,14026547292),(265,4390617853758443741226),(266,2535573579606265617330413064552495),(270,7919747150),(277,545000433883217976),(280,64878770217022),(281,14362271850),(285,118211795902578),(286,117661905338483),(287,932353986262294670),(293,136351858401432),(295,117269494288334069109948482),(296,32989308665898),(297,563012080190840879),(298,32989308600346),(299,32438948806682),(300,118211661160562),(302,69823399115038421580660870),(303,1121523863517569138),(307,98967590600758),(311,113256879095883),(313,113262180819002),(316,1753174),(323,69521130766659260983132294),(328,544971293200973879),(329,6510313552),(330,136905641074802),(332,616566985867709923647262564411),(333,136347495669789),(340,60478978506807),(341,9298280541963484004523),(343,9187564043225643262066),(356,648580475258601526),(367,8412584596256037658792),(368,544999332425162777),(370,1135044009322422387),(372,64878367195183),(374,9187523502581048737944),(375,1121502422705283248),(377,9187564043225575850098),(381,8892118864732729049230),(385,1121514518608420979),(386,35737819283481),(387,75264524642111064458494120),(389,63229100089406),(393,63229301284926),(398,842269348727054478),(402,13691871370),(403,9298280536463375671411),(408,63229100089403),(412,53332421509149),(415,495439944778072134),(416,517972786858672175),(418,495439394686681102),(421,1080947480969535511),(422,118210855911559),(423,13960339651),(428,1085470326278955150),(433,9187564043225576104141),(435,117269494288329120636485649),(438,69823878815974173573497000),(439,35737886384145),(442,76171477148609492753850455),(449,9150512885655724105820),(450,1121528812326477993),(452,16911949878),(453,117661972979858),(454,136354877857907),(456,130304208887976),(458,9298276019117101285473),(463,72846340947973834647601346),(464,75264524642103368145567896),(469,531473140380483654),(470,531473140380483606),(472,531472590289027094),(481,123314123386405015691821122),(485,8855121765753380601943),(491,968387729405567091),(499,50583642456138),(501,16643973235),(505,53332488609809),(508,136349643145306),(510,9187564043225642999922),(512,118761685409906),(513,1121528813870080169),(514,1121515067424546930),(516,1135041810433212531),(517,35738087784477),(518,62128917282895),(519,1532018),(520,481935743771074586),(521,571993285735001815661434486886),(524,1134990675491348560),(525,9298122869241979609168),(528,119311172780147),(529,1884387),(530,9298086840444423774296),(531,3948040130970780131357),(540,4612167953620597448730),(542,414381198799192090),(549,1044962121573064870),(552,873797845257437327),(553,563012082338586641),(558,64878367170607),(559,69823841881953629843873906),(560,8322433120),(561,1080990366084022334),(562,1117020816129196200),(565,4612194978517769265211),(567,1085432938789339191),(568,8523422700980246274198),(572,136347160264766),(573,1121530463808970936),(577,138548934877272),(591,16912220223),(592,117572168528153037779877934),(594,37783101327070711194812465),(595,7932780071113531859024),(596,113256140865562),(608,1135039609665093801),(610,75264524651099022729617583),(611,131955220725822),(612,63229301080119),(620,8892357580805304344770),(643,4612231019409416134716),(657,563014832191529019),(681,72846267097939447437975686),(686,9187564044324550647983),(693,1080983221607956624),(695,7382859843),(700,3187015),(701,15089887040847405711394),(706,1035908187906162790),(709,1080944184179867760),(711,102814740168732),(718,8855365002463449587776),(719,80273610948714),(722,66526963753040),(724,1121528813870227632),(726,563012082338078737),(727,544971292731129894),(732,5755861585890302902331),(735,76171219006821487456190641),(738,126457730162858),(753,6862981525173181931655),(755,101713214709819),(765,68725987041368),(766,96768768565387),(786,80273610948662),(788,12483674175),(790,517964540790104090),(791,927821796849270862),(794,113812742193290),(795,80273610948704),(797,69823878815974173909311662),(798,436896997308817433),(803,1135006073687965820),(806,6936818043812565958807),(810,1080981568514555993),(816,563016480385073181),(854,131955220938833),(873,13825335350),(898,15436791927),(945,1080959577744998449),(953,35667370426252419142180911),(954,1117019161626460249),(956,1117024659184681049),(964,8412692695292820635790),(966,436899197540114461),(967,136904701403248),(968,86322065752118),(970,1080949679992873053),(975,131956831281259),(976,36574359866791184122036249),(977,16644751479),(978,16644882551),(980,62264992854384571494826031),(982,563003285641371677),(983,1085497268072366249),(994,105563652882448),(998,1134987379708313724),(999,1040449725382910154),(1007,117660630048832),(1009,1117024661869035577),(1010,136353803870262),(1011,136352327532601),(1012,113811266068650),(1017,102814740168794),(1018,96217603424395),(1022,1121528813869965393),(1025,113811198787734),(1026,136352327721024),(1027,16643973216),(1028,1085473625686343855),(1051,16108011631),(1055,16107552879),(1056,136353804386393),(1057,7449870383),(1058,11677851744),(1059,16912711773),(1060,131955691233424),(1063,1040445877024571527),(1066,517946946456313882),(1070,102265051635847),(1072,131953878491194),(1078,864726866744246320),(1080,1135012665723912256),(1081,136345884762167),(1082,1116998267818156087),(1092,6161743979463638966294),(1095,1040455772025503878),(1096,76171218835662161023672476),(1099,936862535705018507),(1101,14362271834),(1103,10335928343),(1106,96216797241383),(1107,4464643543925894299718),(1112,103915594293390),(1113,96218677321870),(1114,1135009367189028922),(1119,12482986047),(1120,517946396499173398),(1122,8412526042313250930856),(1125,1080943079768596527),(1126,113259899117592),(1127,113810661916807),(1128,1040445325188653191),(1129,8523422700980246069390),(1130,1040449725315760270),(1132,113262583472192),(1136,114363102478511),(1140,1035941726299480203),(1143,4612231018861204095058),(1148,9150449835259665588283),(1157,64878769872943),(1161,563012083009732682),(1162,1121528813870252208),(1174,102266997956777),(1176,623997044324460250020454170818),(1177,1121528814205984944),(1184,1085473625216540847),(1193,563003285842837578),(1197,1040455772629491847),(1198,1121530463808970968),(1199,8412683685340961161351),(1206,1040450275608510671),(1207,1121528814205984976),(1211,4353868498943659786262),(1218,13825335386),(1222,114363102494918),(1223,1135039612819472588),(1225,14564352151),(1232,96768768688143),(1233,66524816007216),(1238,7158129430352400441490),(1242,481935193277063238),(1244,837766299459616934),(1250,118761685926041),(1253,9335174027362191507637),(1255,13825335343),(1256,16107815023),(1258,436884901674221593),(1262,68725986951197),(1264,2072803),(1267,4243188036150669828125),(1270,9187505488733838868674),(1271,1044962122311000233),(1273,9187505488733100589209),(1275,436899197137412125),(1278,1044962122311327951),(1281,9187523510829668040878),(1282,517963990832963654),(1283,9150670557827942441133),(1284,1085463729074946190),(1287,837768498281513018),(1292,4612194984015327404061),(1294,114363102224523),(1296,6936818043812565958802),(1298,114363102445743),(1301,16107036726),(1302,1035924132972314758),(1304,837765749099577482),(1310,74961370777929629404176438),(1315,1085473625619234989),(1316,15637995687),(1318,113812742463626),(1319,4058765635257266298927),(1320,1121523315976298665),(1324,13893132463),(1325,1116978473857392668),(1331,932353986262057098),(1333,1026938926433427591),(1334,837765749099683982),(1335,68723839295536),(1337,7933032298534611050635),(1339,968388282986913931),(1345,1040455773166624934),(1347,8523413693780991524998),(1351,1135039612819210412),(1354,68723839295544),(1359,85221144526906),(1363,1116978479696125980),(1364,1116976276981891161),(1371,12886425663),(1372,117657945587801),(1375,837755298839748666),(1378,96768768655499),(1383,1135044011469701289),(1385,1080977166776803382),(1388,119311374590104),(1391,563012083009683516),(1394,15436013674),(1396,414381199336292426),(1398,563014832191529022),(1399,66526963761232),(1406,76171477306276163790143656),(1408,69521130766659259036942470),(1409,896281202871910422),(1426,1026919682631073959),(1430,4243161012903638130713),(1432,4612194984015663161404),(1433,563012082338488349),(1435,4612122915424226746393),(1439,98967590600810),(1440,1026919682631098536),(1448,563016478237351991),(1456,64877025058838),(1457,119305401016374),(1460,1121528813870096557),(1465,508960090314367005),(1471,131955220668463),(1472,1116971876787626000),(1477,1121528813870317752),(1488,138545579434077),(1493,15436013683),(1494,869262905857409130),(1500,138555109113975),(1506,9150512885652569923662),(1507,9150422813660022513722),(1509,9298275989428407902297),(1512,9298239962829606887517),(1516,1040450275608486038),(1518,1135009369000632363),(1523,1135039612752240809),(1527,8855401009271242760281),(1531,4464503913093844484121),(1533,562982391833141274),(1536,1035913683047768091),(1538,138553901154415),(1540,126456320352314),(1541,126454307086364),(1542,15435948122),(1543,15436726383),(1544,1117010367815032890),(1546,13825335392),(1548,837738256677929018),(1551,1080966725309087856),(1552,126456723005504),(1561,9297996761852725960758),(1568,9298280541963484414126),(1569,752164363649351735),(1571,932357286340444298),(1574,113809789468807),(1575,118211392782471),(1585,138554572120160),(1591,136353267253359),(1592,138552290541679),(1593,75264044855604722401665196),(1596,562999986166915101),(1597,4612167953620597694493)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577435 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2a9a054c3e707f1 0xfc0fd8aa907ee 0x24c05488470a4e 0x263201fc35306ae) (w 0x41407f803f1092 0xc9403b8043008a 0x15c16a839b0476 0x5418b809b06f6)) (q (w 0x5600f83b70766 0x28b4000805b0035 0x1dc19d80cb0e0a 0x87200fc325008a) (w 0x147c3d1403f8676 0x2ba44c7802c8087 0x67c04e83471492 0xdec0fb851f108e))) (q (q (w 0x1dc45981b3062e 0xe6c19280450fd2 0x1854083875280af 0x211402982af0e2e) (w 0x10c01f8057107e 0x2fc07d80d1003e 0xe6c11e899304f2 0x54060805d0716)) (q (w 0xec413c40158136 0xdec05a82dd076e 0x1dc1058350803f 0x19e4344862507ea) (w 0x7c44d850303ee 0xedc0138279047a 0xd5200fc0150136 0x5600a801f01ee)))) (q (q (q (w 0x7e2c2830b0b3d 0x11c1da83d50f11 0x10e2118160807f 0x3202bc04705b5) (w 0x11c498400d808e 0x24e02389ec80bb 0x29aa04dc04713e5 0x11c4af409d808e)) (q (w 0x2be02388d28153 0x2312058c04709b1 0x11c5a040d1808e 0x3be0238c7281a7) (w 0x18ea078c0471649 0x11c1cf40f3808e 0x456023836c8227 0xb7a08bc047060d))) (q (q (w 0x11c1004119808e 0x960238024823b 0x792093c04708e1 0x7340bb4047808e) (w 0x1a5c33c81eb01d2 0x7ac07481768253 0x7ac06b412d8cf2 0x1fa2098c679025f)) (q (w 0x125460a87250556 0x1c9c020824b0262 0x29cc0644041825a 0x178c00585fd0fea) (w 0x2043f481b102f6 0xf444f88888193 0x50e0bd85fd158a 0x1e84051825904f1))))) (q (q (q (q (w 0x114407b80f502fa 0x50c0d681af0266 0x3bc4a082070e5a 0x40c2f5804101a2) (w 0x3a4368821f125a 0x1a5c096867903d6 0x2cc13c40418252 0x86c10b80b903c2)) (q (w 0x9940f580e903de 0x2a3c22a80208147 0x28c4398049159e 0x1d407b80f50c6e) (w 0x6b40d781330bc6 0x40c2f582b50cf2 0x1a5c094812d0082 0x2b3c155814880eb))) (q (q (w 0x21cc10d40a38092 0xf444f81330146 0x5ec00185fd158a 0x19e40f580e900ea) (w 0xf60948697025a 0x6243f48c150261 0x4b402082b5007a 0x6a01ec6970252)) (q (w 0x1ca42468679009e 0x1a5c0748727007a 0x1c4403d84608083 0x9e4048869709fa) (w 0x11bc63186790a06 0x1d633c84fd03ee 0x123419d80cb0036 0x10203dc7270e52)))) (q (q (q (w 0x18438840418a4e 0x1cbc03d80b3807a 0x2cc088407b8082 0x10403d80750e5e) (w 0x1d62608afc8083 0x1ee15e82bf11dd 0x13dc20785270dce 0x4dc03086ca8167)) (q (w 0x1b9c5f3840f033a 0x2ce05986e30092 0xaec0878053149d 0x1b3a068c68d057e) (w 0x6c405186e3114e 0xaf415c80810fd2 0x3d634681eb039a 0x564b6801517b1))) (q (q (w 0x3de09380c504b9 0x73446880f50d8e 0x57c4d0834481eb 0x1b0c24b810f88ea) (w 0x2cc06881cd01ea 0x2ce15f82bb0572 0xafc15d82b9021d 0x25bc37140f5892e)) (q (w 0x43e1ab84771346 0xaec15c833f0ade 0x6d424b80b30d4e 0x664087411181ea) (w 0x11d41a2833f0ade 0x1a9c15f82bb0572 0x2cc0888187092e 0x24c00a410f8d86)))))) (q (q (q (q (q (w 0x1b1c094c3630223 0xadc27b85030dc6 0x1ee03d86e2825b 0xe9c04083590045) (w 0x4c60cb840f021e 0x4c436381fd00f5 0x43c09685270dce 0x45203dc40f033a)) (q (w 0xf1c36741318f5e 0xeac1e0895d0dc6 0x15bc23b81310d8e 0x1ec02984bf09a6) (w 0xafc15c840f033a 0x1ee087812d057a 0x181436789f70d95 0xaf405c85e101f6))) (q (q (w 0x4b45b0807b0d1a 0xc142f0412d821e 0x3dc09381b50182 0x34409686c7013a) (w 0x43c05986a700f6 0xaec4a9407b8db2 0x1dcc32740b3857a 0x178459b860481a3)) (q (w 0x3fc36786c70dce 0x43e04885270206 0x3d2096c1f70dcd 0x16207ac6d9039a) (w 0x1b5428080f500da 0x6a02cc6d900f6 0x1b5436c84950a02 0x34402c80cb00f6)))) (q (q (q (w 0x1b5428086d9092a 0x16615f82b900f6 0x1b7415f82bb1225 0xa8c264812d00b2) (w 0x1b6402c86dd0926 0x43c036407b8c9e 0x1ee074868d00f6 0x16436e82310db1)) (q (w 0x2cc373405980f6 0x1b2c02c84fd03ee 0x7240d840598d9e 0x2ce1fa850680f7) (w 0x1ea02cc0590cdd 0x3143e6407b8282 0xbc06540d1818e 0x1240818bc70d46))) (q (q (w 0x284074869701d2 0x149c0e68ace805f 0xdd402040a1805e 0x149c065833b0142) (w 0x24413c80ff020a 0xc420740a1805e 0x2440cb824b00ea 0x103c17283768063)) (q (w 0x131402584b90b52 0x464404803101de 0xbc29381050142 0x32c19d81cd0206) (w 0xc609f808c805f 0xbc3148527005e 0x1a5c55f840c805f 0x3a434f88bf01fe))))) (q (q (q (q (w 0x149c025c02f0196 0x1d4048803080eb 0x106424f40318096 0x1d408281030d5a) (w 0x32c19d803104f2 0xc655b802f805e 0x12e04885270119 0xbc03685270711)) (q (w 0xc600d802f8062 0xd7c0c9406d981e 0x86203ac41b084a 0xf04038408d805e) (w 0x28624e80308123 0x140c08d84010e11 0x3a641b80308197 0x2742077c02f0551))) (q (q (w 0xbc00d883f1006 0x45bf801a81eb 0x2ec07a410f805e 0x3d634187090a06) (w 0x1ca435687950525 0x2ec401810101f6 0x1002087c10f0233 0x4b603484fd07b2)) (q (w 0x4b405d8bd908c5 0xdba098c02f0d06 0x173409883d90fc6 0x4096810f0202) (w 0x1aec34180f50232 0x1ca207ac02f0206 0x43e07a80df0f2a 0x1002077c83f01dd)))) (q (q (q (w 0x4ec10183c110aa 0x307c34f80db0206 0x37c394810f000a 0x466341870901ea) (w 0xa4c1ab80c311c1 0x307c34f871901de 0x4643418617000a 0x3d4087872901be)) (q (w 0x215406584c68187 0x1a0c06181030276 0x36c60f80df0d3e 0x30e017800501ea) (w 0x1ca43848bef12ed 0xb7417887090696 0x30c00589d1149a 0x30e41f88370aa2))) (q (q (w 0x1a0c01884fd0195 0x3b400d40cb8186 0xbc065869f0186 0xbc148401b8d06) (w 0x32e017819a8187 0x86a06fc02f0381 0xbc03c40ed805e 0x6017800080f3)) (q (w 0xc4a077c02f15d9 0xbc5fb40f5805e 0x4660178340821f 0xf0a02fc02f00bd) (w 0x1641b3412d80b2 0x4ee017886c8263 0xba209fc02f0429 0x1641274143805e))))))) (q (q (q (q (q (q (w 0x7e017801e80b3 0x1ba0acc02f08f1 0xbc264406f805e 0x5764e88030805f) (w 0x7c20b1c5bf0845 0x13d403741718092 0x5d602d803080df 0x3a20a4c1250291)) (q (w 0x30cc33641779756 0x123430a41858d06 0x2b145248a8e830f 0x1a745a887528313) (w 0x64e3aa86810d72 0x1a220ccc4c11121 0x6542ff866b17f6 0x1c603884b8832b))) (q (q (w 0x8a411584bd0119 0x66e0da80de811b 0x18220cfc9cf0061 0x68e02984970fd2) (w 0x5260bd81491461 0x25720d3c5010ce1 0x2e2a0d4c5a90126 0x6ae05b85a90126)) (q (w 0x6ac05b82090351 0x16bc45282568357 0x3b4099844a835b 0x6c6034803081db) (w 0x52065c14f0195 0xefa01fc0af007e 0xc2057c3bd0842 0x2eac018414f80ca)))) (q (q (q (w 0x70651880008367 0x10a0b5c16b0ec1 0x2021c23b052a 0x8cc01841c3839e) (w 0x73e19c8716838f 0x149c3aa80610e2d 0x35401a81ae80c3 0x5b410141d9839a)) (q (w 0x10cc0ad811c82db 0x73402484b91012 0xda4098874f0942 0xfc4145810b0b96) (w 0x65c36d87351742 0x80c1ab86f50e2e 0x1852085c1fb0062 0x42e38b810b015a))) (q (q (w 0x42c19d816d0061 0xe44010410b81fe 0x2241798405096a 0x2b3c0308bad02fe) (w 0x1c5c25181cd0092 0x3fc30a40218ea6 0x2261ae81cf00c3 0xf44010874f0dea)) (q (w 0xf040818ab90be2 0x54074411d8216 0x2ae41e88021023a 0x40c2f8810b0782) (w 0x103c027869c8043 0x86340802109fa 0xf4c079819d08bd 0x2085c021002a))))) (q (q (q (q (w 0x42c572802102ea 0x245208ec1c70217 0x31040b881630132 0x47441f805b0092) (w 0x42c38380210002 0x1a7204cc1030be2 0x1a0427e81eb081e 0x42c044874e8217)) (q (w 0x273c01880990dea 0x8601080010132 0x1d4c1e880ad0e2d 0x40c2f880610042) (w 0x37c0da80708043 0x17c3a781fb06ae 0x18627e80210d72 0x2038c48d0061))) (q (q (w 0x5bc0004089838a 0x2b62f38b8a8133 0xeb206fc0f504f1 0x15e402c408d811a) (w 0x7ec50282ff0212 0x282400041098406 0x4761c280008217 0x1a02098c06f0e31)) (q (w 0x1e4388415b892a 0x279c13c41638dde 0x5be0c3861682db 0x5c63ad848d0ea9) (w 0x19cc2ff8b330d05 0x61e0d7800082eb 0x2ee413680b3100d 0x1cba059c8050d0e)))) (q (q (q (w 0x2444fe41af952a 0x546084091802a 0x5402a41c58782 0x73e1e083c7038f) (w 0x1174000405f80be 0x29bc4d1868883bf 0x30e01980c283cb 0x1520a2c1450ce5)) (q (w 0x12343ac41e781ea 0x28ac07a41e98ea6 0x1f8c114816a83db 0x1b0429186ba83df) (w 0x1c9a0f8c68b0d72 0x19fa0f9c7170b72 0x1e94018415b82b6 0x7e63f38a9483eb))) (q (q (w 0x1472012c1350049 0x15a09ac14d0472 0x10241dd405789c6 0x5362d481a90126) (w 0x8e4499848104cd 0x1445c5804705da 0x1a220d4c455014e 0x104a056c0a7015a)) (q (w 0x6ec219801507a6 0x35e06b866a8377 0x15aa0fdc0411089 0x5446a87cf00e6) (w 0x80613880aa83fb 0x1240ce81d91881 0x2de05b812883b3 0x53a094c0210e4d)))))) (q (q (q (q (q (w 0x1cc0e54205906e 0x1040ef407386e2 0x29c27d81c683bf 0x662bc8018840f) (w 0x82638c8c7b0c2d 0x82e1e080150ee9 0x2106c3030375 0x256c2c5420f91c2)) (q (w 0x741e580548423 0x33402a42158ef2 0x12340408215041a 0xc40ce883f0f3e) (w 0x336081812909fa 0x4a406681df0d2d 0x33627e815d09fa 0x7da0efc8370361))) (q (q (w 0x23c304420d819a 0x46c02780150002 0x140c02a86010b56 0x1a942d685b4842b) (w 0x1bf45b9871e842f 0x46c00a86ad13ba 0x140c02a8215042e 0x53c08280ff0062)) (q (w 0x1bda10ac129041a 0x2f4408d801507e6 0x15410a869f0b9a 0x41407f80310a06) (w 0x5c2106c20d029e 0x7dc0b780dd0402 0x218407f802d0f2a 0x4a4066820d091a)))) (q (q (q (w 0x140c08d81c6819b 0x59406587a90062 0x7ec08280010ec6 0x4a406686970082) (w 0x32e04082fa8083 0x1d621280750319 0x72a066c1cd0fd1 0x215208dc1cd0102)) (q (w 0x32440482651802 0x12540298c09039a 0x3fc0818129029e 0x5960fb8041001e) (w 0x119208dc11b0001 0x2040758199031e 0x217446740eb839a 0x32c06680eb0146))) (q (q (w 0x5940a78053039a 0x4a4020810301fe 0x2a9c00b86088147 0xfec1c140178b56) (w 0x5e21280171796 0x19603280a300d9 0x28e02080490361 0x4f2065c20b1081)) (q (w 0xa14404821f0192 0x26e4099814101e2 0x7dc0518053039a 0x3c03281290206) (w 0x32c24140a38082 0x40c03280a30866 0x1ff414940c981fe 0x115412f8085022e))))) (q (q (q (q (w 0x28c5f380c903b2 0x21607f80650082 0x97c17981d1022d 0xc428184fd00aa) (w 0x2f9c042801708aa 0x40c03280410146 0x31ba00bc0ff020a 0x3266388bc50cc2)) (q (w 0x182406481d513b9 0x14c0e6808518e2 0x41407f8017092e 0x4a403280a30206) (w 0x5e020803d0082 0x201ec1970105 0x20400040418392 0x1960cb81dc80a7))) (q (q (w 0x2040c197107d 0x65c50140839162 0x28e5168000810b 0x2064ca770001) (w 0x2934000409d813a 0x33650380008197 0x2a1a075c197111d 0x296400040f1832e)) (q (w 0x50618e8000827b 0x20b2c9ad0001 0x2894000418d9006 0x6662a98000831f) (w 0x310209bc197026d 0x294400041c7832e 0x72e53380008393 0x20e6c55d0001)))) (q (q (q (w 0x65c07941d193de 0x5460cb815081e7 0x208ac1970229 0x1714000404f809e) (w 0x766474800083ab 0x20a3c197028d 0xac0004197847e 0x11e02380008057)) (q (w 0x2093c1270001 0x1ac00041dd92b6 0x35606a800080d7 0x20c0c1810001) (w 0x29b400040e181c2 0x8064dc800083f7 0x207bc0f70001 0x624000407b80f6))) (q (q (w 0x5260a480008313 0x2039c0730001 0x7f4000420b8422 0x6a60d4800083fb) (w 0x147a000c1ad0001 0x1a0202bc45b00ae 0x12434341ad802e 0x80c1b483d10d06)) (q (w 0x19e433b83f70672 0x4142d980ff0bfe 0x12600b81030bb6 0x6541ab811b0d05) (w 0x9c40d689dd15be 0x19e4024868907f6 0x3fc2ff867701ba 0x1042024c0170cd6)))))))) (q (q (q (q (q (q (q (w 0x109c33b411b87ee 0x17fc0d680490ce6 0x5c335867901fe 0x2d406d818c802f) (w 0x29ba000c8c10002 0x19542fd4049894a 0x1ce0e18072832b 0x1c720d6c1b50609)) (q (w 0x52c07041318262 0x4c6098871081c3 0x60c4fb806f0c35 0x4c613c813106fa) (w 0x4c4307806703a5 0x1c7403f862c80cf 0x26c02b852080ff 0x44416181fc80af))) (q (q (w 0x60e05a8b028263 0x3a20e1c3f50531 0x1c435c41d389fa 0x1c627e80170d76) (w 0x1be246806f0e4d 0x19c0fec0fb01c1 0x2184037801b0416 0x67400e827903d2)) (q (w 0xbc03881d313a2 0x2f402981ba80cf 0x2cb2037c19d13a2 0x7cc07d85f11572) (w 0x5ba038c27906fa 0x82c0fe886113ee 0x1c424687290036 0x27440ce803706fa)))) (q (q (q (w 0x2184033806f04f2 0x1ae200dc1d3005e 0x122033c6bb091a 0x6c0bf404987f6) (w 0x1be04080308037 0x7dc00dc4fd0036 0xbc40ed813080e3 0x2cc434a40bd80a6)) (q (w 0x6fc113813a8263 0x3f407d85b50bba 0x1a2c34b81310066 0x1a7c03886a5002e) (w 0xf0460c40338d3a 0xb5422f80f28263 0x21c2079c111002a 0x44635886bf039e))) (q (q (w 0x17c0d7413b802e 0xb202fc06902d6 0x1d640d881cf0bf6 0x7bc02f875b0e52) (w 0x1a403880330276 0x1a40ae81df002e 0x5c033814e80bf 0x5c03881f080d3)) (q (w 0x22a09dc033009e 0x1aac2ce808f0f8a 0x1a401887df01e6 0x1aa402f80330036) (w 0x1c403386b90d76 0x19e09d80170d62 0x1a603881710061 0xc12024c26d0091))))) (q (q (q (q (w 0x3ec2f880fd03ae 0x5c246804902de 0xc403480670066 0x2f4406e80aa8093) (w 0x652045c26d0c2e 0x2f4016808b01f6 0xc44e880490e9e 0x17c038803300d2)) (q (w 0xcc027820500ce 0x1cbc02780ee805b 0xcc01687290e4e 0x126037802d80e2) (w 0x6e40388bdd0425 0x29bc024802d00ce 0xb403380330372 0x17c00d80f28093))) (q (q (w 0x3f4104401b8dbe 0x140c13c801b0dee 0x1d3c09f88cb0062 0xcc10280490eb6) (w 0xb4040806700e2 0x14c0fd818c8037 0xfc0b68602805b 0x9e2019c05301f6)) (q (w 0xcc0db809102d2 0x308446c81cf0d5e 0x1afc34581670362 0x1ac40ce801b002e) (w 0x1ae40a181f7002e 0xce00b801b02ce 0x180413c81070d29 0x14c34b80fb007e)))) (q (q (q (w 0x13e03581268093 0x17e0bd81ad030d 0x13c13c80b90119 0x9cc0e280490bba) (w 0x6c0b381b11812 0x126351819d0066 0x14c11481e30001 0x1240198087181e)) (q (w 0x310c1004001805e 0x8a4024801b001e 0xcc114819b0066 0x186c14d807e80cf) (w 0x7f430d406981f6 0x6dc2fb840b00be 0x14c027827900d2 0x5c000806718de))) (q (q (w 0x674019801b001e 0x60fb802f0092 0x1d4c43a806103ed 0x273c4218753039e) (w 0x5c0d8805b0932 0x18f413c40018002 0x6d450782dd0356 0x6744ea81c9088a)) (q (w 0x115407d81f70bba 0x1a2c000800f029e 0xce00d8697002e 0xf0450784e512b9) (w 0x7dc0ce80a50392 0x6c0078033029e 0x24c1d040338002 0x11fc028815300ae)))))) (q (q (q (q (q (w 0x111c0a88137028e 0x53c4f0804988aa 0x400d868f0066 0x5f410f847a8067) (w 0x111c08b813309ca 0x1154007819d0392 0x6c0978032809f 0x4cc05a802c8067)) (q (w 0x302402d817d1182 0x2cfa028c1f7181e 0xdac02084b3039a 0x17c404d847f012a) (w 0x4436d8051044e 0x134607849b092a 0x3c00b8c2100b6 0xce01980010036))) (q (q (w 0x13c34b863d0bb9 0x272c23f809304f2 0x11ec18482390226 0xb7408b84e512ba) (w 0x674024844503a2 0x1154251878f001e 0xcc0fb801b0002 0x454a8c048003)) (q (w 0x3e60480171842 0x3032019c1bd14dd 0xd5c107831718f2 0x3ec60583fb0526) (w 0x302400782270be2 0x460280171842 0x632020cc0f00b6 0x1142c2404d82f2)))) (q (q (q (w 0x2fc05d81990146 0x12542f7804d0182 0x3c11380530082 0x16c6048c0f04da) (w 0x53c60280cf1842 0x3e000801b002e 0x46028b51010d 0x53c60480171842)) (q (w 0x10c05880c88083 0x63401382870292 0x95412880db03c2 0x30240008c0504da) (w 0x57c09e80171842 0x303c02981d5032e 0x10400d814f00b6 0x4c4023400f801e))) (q (q (w 0x9e4352869705e6 0x4018850303d6 0xbc00d81b1001e 0x6844e28242805f) (w 0x2e2c4ae83fd02ae 0x1a9434b813105e6 0xc428181eb04f2 0xbc0e3819d002e)) (q (w 0x6c400780010036 0x408888d8805f 0x10600b802f001e 0x1a5c0e280011169) (w 0x116017800f04e6 0x3dc01f81b50071 0x30a01cc053013a 0x11e000801701f6))))) (q (q (q (q (w 0x4cc016814b0381 0x9e402385f9021e 0x31c43b080530072 0x104017800f0002) (w 0x6dc25880ec805b 0x3dc01f80b5031e 0x14c09382f1013a 0x2d4463740398aa2)) (q (w 0xd944ee40398072 0x4b4019857a807f 0x1cf4321803f0f5a 0x8841128a5b1702) (w 0x3ec0808a950452 0xb401c827911f2 0x3c0178041008a 0xb40fc80170036))) (q (q (w 0xb600b8041008a 0x401684990325 0x2b62016c017005e 0x4744c78117026a) (w 0x9622a8191004a 0x305413981c31309 0x5fa019cc7111b2 0x110c0e040398002)) (q (w 0xfe029800f0196 0x58401f80e10219 0xe5c23d824303fe 0x2c4157829507b6) (w 0x1cc03d8039004a 0x400b80b700a6 0xb400d84a30f1e 0x400b8033001e)))) (q (q (q (w 0x6c007802d005e 0x1d540e18716804b 0x126442186b90d3a 0xbc0008017004a) (w 0x6007801b005a 0x1a2433b83f508d5 0x19b433586830cf2 0x3a2007c001002e)) (q (w 0x7dc007401b871a 0x19da00dc01b004b 0x9e43f2802d8212 0x7433d867907d6) (w 0x10cc19d8001033a 0x7dc06c401d8036 0x7433c8687039e 0x28a00dc0010036))) (q (q (w 0x5dc0fb401d8292 0x40f6400f801e 0x3c00d80bd00aa 0x400b8184801f) (w 0x3e00780248037 0x19aa017cb010395 0x433f86810662 0x5ec0da81888067)) (q (w 0x19b434380cd03ca 0xe6000866b002e 0x78450e80430161 0x1c1404e8251003a) (w 0x9b40ad86710062 0x5c336866b0d12 0x65c003803902be 0xcc0fb81d500a6))))))) (q (q (q (q (q (q (w 0x632003c00f0002 0x7f43c880cb0306 0x19dc1be89f70bfe 0x5402a82070cf2) (w 0x433581dd014e 0x19da00ec19d000e 0x73c2fd40398386 0x434386890cf2)) (q (w 0x19dc34486790386 0x19ac003801d03ee 0x3c00080170cda 0x19fc24e81f4800f) (w 0x152007c0070002 0x29c1038015005a 0x73c33d84330676 0x3e0008687001e))) (q (q (w 0x2ca00ac143000d 0x3c00a867703ee 0x5c33586790d02 0x31c054400f8002) (w 0x7dc344401580fa 0x19b4335868304a6 0xcc0038001002e 0x1a2410381f6803b)) (q (w 0x19ac34182531216 0x7400080170cda 0x1c14050401d800e 0x29c0fb402d8cfe) (w 0x4007833b0022 0x17405888968023 0x2eac09c81e10086 0x126433880770062)))) (q (q (q (w 0x2dc344826d0d02 0x6cc5b18400807f 0x2dc00a803f0c4a 0x5634486810932) (w 0x1a2400a80390059 0x19b433586790022 0x740038001002e 0x51406b4007801e)) (q (w 0x162007c001000e 0x176c1e782930032 0x2dcc18d85ff01f6 0xe9c00386730cf6) (w 0x3f40ba40118002 0x1c00086890036 0x17fc07e82c8802b 0x5401b8b730022))) (q (q (w 0x1a04339800f09f2 0x1a0c003814515a6 0x40a281e70002 0x433c400f800e) (w 0x19b2007c025001e 0x6a2008c001002e 0x560078001002e 0x3c00080ad0cd5)) (q (w 0x1e3200ac0150022 0x19dc2ed85ff07a2 0x40407e86790d0e 0x152008c0110002) (w 0x169457782dd147a 0x19dc1af8681136a 0x19cc34380a70b66 0x4400380010cf2))))) (q (q (q (q (w 0x4400a81b28023 0x440038015181e 0x11540ce8084802b 0xcc0078001014e) (w 0x16ca007c011002a 0x1a241fa80fd07e6 0x1c339800f03ee 0x3e00086770cf2)) (q (w 0x19dc1fb80dd0879 0x19ac33c800f0bfe 0x600080070ce6 0x149c0004007849a) (w 0x4613a8000801f 0x200ac0e70001 0x394000401781c6 0x6e20780008033))) (q (q (w 0x200ec0990001 0x5cc000402584ee 0xce3f98000805b 0x2003c007153d) (w 0x193400040378282 0xfe51080008073 0x2020ca470001 0x100c00040438b1e)) (q (w 0x11e0ec8000808b 0x2025c04b0001 0xdc0c640018046 0x32c0178029004e) (w 0x8e0258053008e 0x10c01984390c5d 0xa600c801501b6 0x1bfc375811b0c15)))) (q (q (q (w 0x1b2017c0f50e0e 0x8e02587050046 0x31c460a818b0f59 0x25c0b2403391b2) (w 0xd401d814d0072 0x2da4044810b05ca 0x35402281170322 0x8c007801b033a)) (q (w 0x6340418038806b 0x604090403780a6 0x6400a8023003a 0x9e427d815c8073) (w 0x4ac00e8039006e 0x6c011804b0002 0x49400980408077 0x4e01d812b006a))) (q (q (w 0xcc07d81a30c29 0x31c426a82e1119a 0x3c13c80df0da6 0x42c015812b006e) (w 0x12c000801d0112 0x4ac01c80350026 0xec02580230002 0x4417740018036)) (q (w 0x27f40aa81148023 0xbdc05740139506 0x1a041fd8a18803b 0x19b42ff86890d06) (w 0x3f401884fd0cf2 0x129c0684023801e 0x401e80f9013e 0x16cc22986768057)))))) (q (q (q (q (q (w 0x13f433c86890d06 0x8e011800f0062 0x8a018c0c707ad 0x71a011c0010102) (w 0x6cc019c0010092 0xd60ac8023033a 0x14063834d015d 0x31340138634800b)) (q (w 0x72001c00300fa 0x12a200ec0c70032 0xdac6234027805e 0xd2017c84f05ea) (w 0x16a01bc001139e 0xd4000819d01e2 0xf1c0304039806e 0x1a0401988750ea6))) (q (q (w 0x9e40ce805b1086 0xd424c80230072 0xe01b80030002 0xe600c80150b3d) (w 0xe403e802f00b5 0x126401b8003002a 0xe0118001006a 0xc9c032801101a5)) (q (w 0x9401f4023805a 0x4400640258256 0xc9c011802500ca 0x414356802b02b2) (w 0xc00089cf001e 0x9bc0318344801b 0x4141ca86ef0b86 0x3ac019800f05ba)))) (q (q (q (w 0x44e7819d001a 0x3600181030252 0x465d5819f0001 0x41401e400d801a) (w 0x3400580c501f2 0x273c06f80030002 0x58a002c0050002 0x40c07f812900ea)) (q (w 0x3c13c84fb020a 0x82002c003000a 0x48400786470052 0xc003811f0246) (w 0x1e0028019002a 0x1c002801d0021 0x211c4e78026800f 0x36c00b8007001e))) (q (q (w 0x4a2002c001000a 0x6740788bab0286 0xc0028c4f0002 0x6400a801e800f) (w 0x1c018819d0026 0x4a2002c0050002 0x1413c80010232 0xb1c000c01b0006)) (q (w 0x1600480008007 0x2003c2c10001 0x13ec00d4009834e 0x1b6c03c86cc8017) (w 0x1ba2006c0010d8a 0x3ac36b400f801e 0x1c00180050012 0x32001c00d0002))))) (q (w 0xc02586c90016 0x69400740038002 0x1600086d10d9a 0xc0028357069d) (w 0x2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  intro h79 h80 h91 h95 h109 h111 h112 h117 h119 h123 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u61 := (R u125 Z3124 125)
  have u142 := (R Z3452 u207 207)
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
  have good : Claims4 f s2577435 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1319 82),(R (R Z2376 u109 109) u112 112),Z3945⟩,⟨(R u79 Z346 79),Z1535,Z2794,(R (R Z4045 u91 91) u117 117)⟩,⟨(R u80 (R u79 Z808 79) 80),(R u34 Z1801 34),(R u63 Z3036 63),(R Z4115 u112 112)⟩,⟨(R u18 Z1081 18),Z2088,Z3524,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1395,Z2499,Z3982⟩,⟨(R u65 Z452 65),(R u63 Z1568 63),Z2829,Z4062⟩,⟨(R u82 Z902 82),Z1882,(R (R Z3122 u123 123) u128 128),(R Z4133 u112 112)⟩,⟨(R Z1155 u151 151),(R u98 Z2157 98),Z3823,(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z237 65),Z1440,Z2630,Z4012⟩,⟨(R u79 Z545 79),(R u98 (R u65 Z1689 65) 98),(R (R Z2934 u61 61) u185 185),Z4078⟩,⟨Z950,(R Z1982 u167 167),(R u125 Z3213 125),Z4151⟩,⟨Z1210,Z2223,(R Z3908 u109 109),Z1210⟩⟩,⟨⟨Z307,(R u125 Z1493 125),Z2691,(R Z4029 u117 117)⟩,⟨(R u79 Z646 79),Z1763,Z2995,Z4098⟩,⟨Z1027,Z2021,(R u63 Z3266 63),Z4167⟩,⟨Z1235,(R Z2271 u112 112),Z3926,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1329 82),(R u63 Z2385 63),Z3949⟩,⟨(R u80 Z388 80),Z1541,(R Z2802 u117 117),(R Z4049 u91 91)⟩,⟨(R u80 Z815 80),(R u98 Z1827 98),Z3084,Z4120⟩,⟨(R u82 Z1107 82),(R Z2111 u109 109),Z3637,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1401,(R u34 (R u18 Z2561 18) 34),Z3987⟩,⟨Z504,(R (R Z1629 u16 16) u160 160),Z2875,Z4066⟩,⟨(R u82 Z909 82),(R u98 Z1932 98),(R u127 (R u125 Z3163 125) 127),(R Z4137 u112 112)⟩,⟨Z1167,Z2174,Z3895,Z1167⟩⟩,⟨⟨Z249,(R Z1444 u91 91),(R Z2643 u119 119),(R Z4017 u91 91)⟩,⟨(R Z562 u91 91),(R u34 (R Z1729 u2 2) 34),(R u125 Z2944 125),Z4082⟩,⟨(R Z967 u91 91),Z1988,(R u63 Z3233 63),Z4155⟩,⟨Z1215,Z2230,Z3912,Z1215⟩⟩,⟨⟨(R u79 Z328 79),Z1502,Z2701,Z4033⟩,⟨(R Z669 u109 109),Z1770,Z3010,Z4102⟩,⟨Z1043,Z2031,(R u63 Z3270 63),Z1043⟩,⟨Z1267,(R (R Z2299 u61 61) u173 173),(R Z3930 u109 109),Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1337,(R u63 Z2396 63),Z3954⟩,⟨(R u1 Z424 1),Z1548,(R u63 Z2814 63),Z4053⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),(R Z3096 u188 188),(R (R Z4124 u109 109) u112 112)⟩,⟨(R u82 Z1115 82),Z2117,Z3670,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1411,(R u98 (R u82 Z2587 82) 98),Z3996⟩,⟨(R Z510 u66 66),(R u80 Z1646 80),Z2904,(R Z4070 u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1942 98),(R (R Z3199 u61 61) u190 190),Z4141⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2196 u171 171),Z3900,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z293,(R (R Z1469 u61 61) u157 157),Z2652,Z4021⟩,⟨(R u80 Z597 80),(R u98 Z1736 98),(R Z2962 u123 123),(R Z4086 u112 112)⟩,⟨(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3241 63),(R Z4159 u117 117)⟩,⟨Z1223,Z2242,Z3916,Z1223⟩⟩,⟨⟨(R u79 Z335 79),Z1510,(R (R Z2722 u61 61) u181 181),(R Z4037 u91 91)⟩,⟨Z722,Z1789,(R u63 Z3019 63),Z4107⟩,⟨Z1052,Z2047,(R u63 Z3274 63),Z1052⟩,⟨(R Z1283 u91 91),Z2330,(R Z3935 u117 117),(R Z1283 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1364 u155 155),(R (R Z2459 u16 16) u176 176),Z3958⟩,⟨(R u65 Z446 65),(R u63 Z1557 63),(R u63 Z2821 63),Z4058⟩,⟨(R u82 (R u65 Z864 65) 82),Z1855,Z3117,(R Z4129 u109 109)⟩,⟨Z1132,(R u98 Z2148 98),Z3810,Z1132⟩⟩,⟨⟨(R u65 Z227 65),Z1436,(R Z2619 u179 179),Z4004⟩,⟨Z522,(R u34 (R u1 Z1663 1) 34),(R (R Z2910 u119 119) u128 128),(R Z4074 u117 117)⟩,⟨Z934,Z1955,(R u125 Z3209 125),Z4146⟩,⟨Z1191,(R (R Z2217 u111 111) u123 123),Z3904,Z1191⟩⟩,⟨⟨Z300,(R u125 Z1480 125),Z2680,(R Z4025 u112 112)⟩,⟨Z615,(R u98 Z1742 98),Z2989,(R Z4093 u117 117)⟩,⟨(R u82 Z1009 82),Z2013,(R u63 Z3245 63),Z4163⟩,⟨Z1228,Z2259,Z3922,Z1228⟩⟩,⟨⟨Z342,Z1529,Z2755,(R (R Z4041 u91 91) u112 112)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1794,(R u63 Z3029 63),Z4111⟩,⟨(R Z1072 u117 117),(R Z2063 u112 112),Z3327,(R Z1072 u117 117)⟩,⟨(R u18 Z1297 18),Z2339,Z3939,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1323 82),(R (R Z2377 u109 109) u112 112),Z3946⟩,⟨Z349,Z1538,Z2795,(R Z4046 u91 91)⟩,⟨(R u80 (R u79 Z809 79) 80),(R u34 Z1810 34),(R u63 Z3037 63),Z4117⟩,⟨(R u18 Z1082 18),Z2093,Z3525,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1397,(R Z2537 u117 117),(R Z3983 u91 91)⟩,⟨Z455,(R u63 Z1571 63),Z2859,Z4063⟩,⟨(R u82 Z903 82),(R Z1900 u109 109),(R Z3123 u128 128),(R Z4134 u112 112)⟩,⟨Z1156,(R u98 Z2158 98),Z3848,Z1156⟩⟩,⟨⟨(R u65 Z238 65),(R Z1441 u91 91),Z2636,Z4013⟩,⟨Z547,(R u98 (R u65 Z1692 65) 98),(R (R Z2935 u61 61) u185 185),Z4079⟩,⟨Z962,(R Z1983 u167 167),Z3221,Z4152⟩,⟨Z1211,Z2224,(R Z3909 u112 112),Z1211⟩⟩,⟨⟨Z310,(R Z1494 u95 95),Z2696,Z4030⟩,⟨(R u79 Z647 79),Z1765,Z3003,Z4099⟩,⟨Z1032,Z2025,(R u63 Z3267 63),Z1032⟩,⟨Z1248,(R Z2275 u112 112),Z3927,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1331 82),(R u63 Z2388 63),Z3950⟩,⟨(R u80 Z399 80),Z1542,(R Z2804 u117 117),Z4050⟩,⟨(R u80 Z817 80),(R u98 Z1828 98),Z3085,Z4121⟩,⟨(R u82 Z1109 82),(R Z2112 u109 109),Z3639,(R u82 Z1109 82)⟩⟩,⟨⟨Z139,Z1402,(R u98 (R u82 Z2577 82) 98),Z3988⟩,⟨(R Z506 u66 66),(R (R Z1630 u16 16) u160 160),Z2897,Z4067⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R u125 (R (R Z3175 u109 109) u117 117) 125),(R Z4138 u112 112)⟩,⟨(R Z1176 u95 95),(R Z2191 u171 171),Z3896,(R Z1176 u95 95)⟩⟩,⟨⟨Z261,(R Z1445 u91 91),(R (R Z2645 u119 119) u123 123),Z4018⟩,⟨Z565,(R u98 Z1731 98),Z2946,(R Z4083 u109 109)⟩,⟨(R Z969 u91 91),Z1991,(R u63 Z3234 63),Z4156⟩,⟨Z1216,Z2233,(R Z3913 u117 117),Z1216⟩⟩,⟨⟨Z329,Z1503,Z2703,(R Z4034 u91 91)⟩,⟨(R (R Z695 u16 16) u142 142),Z1777,Z3012,Z4103⟩,⟨Z1044,Z2040,(R u63 Z3271 63),Z1044⟩,⟨Z1271,(R (R Z2300 u61 61) u173 173),(R Z3931 u112 112),Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1350,(R Z2456 u176 176),Z3955⟩,⟨(R u65 Z434 65),Z1549,(R u63 Z2815 63),Z4054⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),Z3111,(R Z4126 u109 109)⟩,⟨(R u82 Z1120 82),(R u34 Z2125 34),Z3703,(R u82 Z1120 82)⟩⟩,⟨⟨Z194,Z1413,Z2594,(R Z3998 u109 109)⟩,⟨(R Z511 u66 66),(R u80 Z1649 80),(R (R Z2906 u119 119) u128 128),Z4071⟩,⟨Z917,(R u98 Z1943 98),(R (R Z3200 u61 61) u190 190),Z4142⟩,⟨(R (R Z1181 u95 95) u119 119),Z2200,(R Z3901 u91 91),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1470 u61 61) u157 157),Z2673,Z4022⟩,⟨(R u80 Z598 80),(R u98 Z1737 98),Z2965,Z4090⟩,⟨(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3242 63),(R Z4160 u117 117)⟩,⟨Z1224,Z2252,Z3917,Z1224⟩⟩,⟨⟨Z336,Z1516,(R (R Z2724 u61 61) u181 181),(R Z4038 u91 91)⟩,⟨(R u80 (R u79 Z751 79) 80),Z1790,(R u63 Z3023 63),Z4108⟩,⟨Z1057,Z2053,Z3317,Z1057⟩,⟨(R Z1285 u91 91),Z2331,Z3936,(R Z1285 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1366 u155 155),(R (R Z2460 u16 16) u176 176),Z3959⟩,⟨(R u65 Z447 65),(R u63 Z1560 63),(R u63 Z2823 63),Z4059⟩,⟨(R u82 (R u65 Z866 65) 82),Z1866,(R (R Z3118 u123 123) u128 128),(R Z4130 u109 109)⟩,⟨(R Z1151 u151 151),(R u98 Z2151 98),Z3816,(R Z1151 u151 151)⟩⟩,⟨⟨(R u65 Z231 65),Z1437,(R Z2620 u179 179),Z4006⟩,⟨(R u79 Z539 79),(R u34 (R u1 Z1666 1) 34),Z2912,Z4075⟩,⟨Z935,Z1958,(R u125 Z3210 125),Z4148⟩,⟨Z1192,(R (R Z2219 u111 111) u123 123),Z3905,Z1192⟩⟩,⟨⟨Z303,(R u125 Z1482 125),Z2681,Z4026⟩,⟨Z618,(R u98 (R Z1745 u66 66) 98),Z2991,(R Z4094 u117 117)⟩,⟨(R u82 Z1011 82),Z2016,(R u63 Z3246 63),Z4164⟩,⟨Z1229,Z2265,(R Z3923 u91 91),Z1229⟩⟩,⟨⟨(R u79 Z343 79),Z1530,Z2761,(R Z4042 u91 91)⟩,⟨(R u80 (R u79 Z804 79) 80),Z1795,(R u63 Z3030 63),Z4112⟩,⟨(R Z1074 u117 117),Z2064,Z3328,(R Z1074 u117 117)⟩,⟨(R u18 Z1303 18),Z2345,Z3942,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1325 82),(R (R Z2378 u109 109) u112 112),Z3947⟩,⟨Z353,Z1539,Z2799,(R Z4047 u91 91)⟩,⟨(R u80 (R u79 Z811 79) 80),(R u34 Z1813 34),Z3071,Z4118⟩,⟨(R u18 Z1083 18),Z2094,Z3613,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1399,(R Z2539 u117 117),(R Z3984 u91 91)⟩,⟨Z491,Z1606,Z2863,Z4064⟩,⟨(R u82 Z906 82),(R (R Z1903 u109 109) u117 117),(R u127 (R u125 Z3151 125) 127),(R Z4135 u112 112)⟩,⟨Z1158,Z2166,Z3849,Z1158⟩⟩,⟨⟨(R u65 Z239 65),(R Z1442 u91 91),(R (R Z2641 u119 119) u123 123),Z4014⟩,⟨(R u79 Z551 79),(R u98 (R u65 Z1694 65) 98),(R (R Z2938 u61 61) u185 185),Z4080⟩,⟨(R Z964 u91 91),(R Z1984 u167 167),Z3223,(R Z4153 u117 117)⟩,⟨Z1212,Z2228,Z3910,Z1212⟩⟩,⟨⟨Z316,Z1500,Z2697,Z4031⟩,⟨(R u79 Z656 79),Z1768,Z3004,Z4100⟩,⟨Z1038,Z2026,(R u63 Z3268 63),Z1038⟩,⟨Z1251,Z2281,Z3928,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1332 82),(R u63 Z2390 63),(R Z3951 u109 109)⟩,⟨Z402,Z1545,(R u63 Z2808 63),Z4051⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 Z1836 98),(R Z3093 u188 188),Z4122⟩,⟨(R u82 Z1113 82),(R Z2115 u109 109),Z3641,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1404,(R u98 (R u82 Z2583 82) 98),Z3992⟩,⟨(R Z507 u66 66),(R (R Z1631 u16 16) u160 160),Z2898,Z4068⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),Z3177,(R Z4139 u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2193 u171 171),Z3898,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z262,Z1447,(R (R Z2646 u119 119) u123 123),Z4019⟩,⟨(R u80 Z592 80),(R u98 Z1732 98),(R u125 Z2955 125),(R Z4084 u109 109)⟩,⟨Z970,Z1997,(R u63 Z3235 63),Z4157⟩,⟨Z1217,Z2236,Z3914,Z1217⟩⟩,⟨⟨Z330,Z1504,Z2706,(R Z4035 u91 91)⟩,⟨(R u80 Z709 80),Z1778,Z3015,(R Z4104 u109 109)⟩,⟨Z1046,Z2041,(R u63 Z3272 63),Z1046⟩,⟨Z1280,(R (R Z2302 u61 61) u173 173),Z3933,Z1280⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1356,(R (R Z2457 u16 16) u176 176),(R Z3956 u117 117)⟩,⟨(R u65 Z441 65),Z1551,(R u63 Z2817 63),(R Z4055 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),Z3112,(R Z4127 u109 109)⟩,⟨Z1126,(R u34 Z2131 34),Z3756,Z1126⟩⟩,⟨⟨(R u1 Z200 1),Z1432,(R Z2615 u179 179),(R Z3999 u112 112)⟩,⟨Z512,(R (R Z1654 u95 95) u128 128),(R (R Z2907 u119 119) u128 128),Z4072⟩,⟨Z922,(R u98 Z1948 98),(R (R Z3201 u61 61) u190 190),(R Z4143 u117 117)⟩,⟨Z1182,Z2205,Z3902,Z1182⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1471 u61 61) u157 157),Z2678,Z4023⟩,⟨(R u80 Z604 80),(R u98 Z1739 98),Z2966,Z4091⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3243 63),(R Z4161 u117 117)⟩,⟨Z1226,Z2253,Z3918,Z1226⟩⟩,⟨⟨(R u79 Z340 79),Z1527,(R (R Z2726 u61 61) u181 181),(R Z4039 u91 91)⟩,⟨(R u80 (R u79 Z752 79) 80),Z1791,(R u63 Z3024 63),(R Z4109 u117 117)⟩,⟨Z1063,Z2056,Z3318,Z1063⟩,⟨(R Z1287 u91 91),Z2332,Z3937,(R Z1287 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1367 u155 155),(R (R Z2461 u16 16) u176 176),Z3960⟩,⟨(R u65 Z449 65),(R u63 Z1562 63),(R u63 Z2824 63),(R Z4060 u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1868,(R (R Z3119 u123 123) u128 128),(R Z4131 u109 109)⟩,⟨(R Z1153 u151 151),(R u98 Z2152 98),Z3817,(R Z1153 u151 151)⟩⟩,⟨⟨(R u65 Z232 65),Z1438,Z2623,(R Z4008 u117 117)⟩,⟨Z542,(R u34 (R u1 Z1668 1) 34),Z2922,Z4076⟩,⟨Z936,Z1962,(R u125 Z3211 125),Z4149⟩,⟨Z1196,(R (R Z2221 u111 111) u123 123),Z3906,Z1196⟩⟩,⟨⟨Z304,(R u125 Z1491 125),Z2682,Z4027⟩,⟨Z628,Z1746,Z2992,Z4095⟩,⟨(R u82 Z1012 82),Z2019,(R (R u63 (R Z3247 u61 61) 63) u191 191),Z4165⟩,⟨Z1231,Z2269,Z3924,Z1231⟩⟩,⟨⟨(R u79 Z344 79),Z1532,Z2779,(R Z4043 u91 91)⟩,⟨(R u80 (R u79 Z805 79) 80),Z1796,(R u63 Z3031 63),Z4113⟩,⟨(R Z1075 u117 117),Z2076,Z3488,(R Z1075 u117 117)⟩,⟨(R u18 Z1306 18),Z2374,Z3943,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1328 82),(R (R Z2379 u109 109) u112 112),Z3948⟩,⟨Z382,Z1540,(R Z2801 u117 117),(R Z4048 u91 91)⟩,⟨(R u80 Z814 80),(R u98 Z1826 98),Z3075,(R Z4119 u117 117)⟩,⟨(R u82 Z1103 82),Z2106,Z3632,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1400,(R u34 (R u18 Z2560 18) 34),Z3986⟩,⟨Z498,(R Z1628 u160 160),Z2869,Z4065⟩,⟨(R u82 Z907 82),Z1905,(R u127 (R u125 Z3154 125) 127),(R (R Z4136 u112 112) u117 117)⟩,⟨Z1161,Z2170,Z3866,Z1161⟩⟩,⟨⟨Z244,(R Z1443 u91 91),(R (R Z2642 u119 119) u123 123),Z4016⟩,⟨(R u79 Z556 79),(R u98 (R u65 Z1695 65) 98),(R u125 Z2943 125),Z4081⟩,⟨(R Z965 u91 91),Z1985,(R Z3229 u128 128),Z4154⟩,⟨Z1213,Z2229,Z3911,Z1213⟩⟩,⟨⟨Z319,Z1501,Z2699,Z4032⟩,⟨(R u79 Z658 79),Z1769,Z3007,Z4101⟩,⟨Z1039,Z2029,(R u63 Z3269 63),Z1039⟩,⟨Z1254,(R (R Z2297 u61 61) u173 173),Z3929,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1334 82),(R u63 Z2394 63),(R Z3952 u112 112)⟩,⟨Z406,Z1546,(R u63 Z2811 63),Z4052⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),(R Z3094 u188 188),Z4123⟩,⟨(R u82 Z1114 82),(R Z2116 u109 109),Z3642,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1406,(R u98 (R u82 Z2586 82) 98),Z3994⟩,⟨(R Z509 u66 66),(R u80 Z1644 80),Z2901,(R Z4069 u109 109)⟩,⟨(R u82 Z914 82),(R u98 Z1938 98),(R (R Z3198 u61 61) u190 190),(R Z4140 u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2195 u171 171),Z3899,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z282,Z1464,Z2647,Z4020⟩,⟨Z594,(R u98 Z1735 98),(R u125 Z2956 125),(R Z4085 u112 112)⟩,⟨(R u18 Z974 18),(R (R Z2005 u111 111) u119 119),(R u63 Z3236 63),(R Z4158 u117 117)⟩,⟨Z1218,Z2241,Z3915,Z1218⟩⟩,⟨⟨(R u79 Z334 79),Z1508,(R (R Z2721 u61 61) u181 181),(R Z4036 u91 91)⟩,⟨(R u80 Z712 80),Z1780,Z3016,(R Z4105 u112 112)⟩,⟨Z1051,Z2043,(R u63 Z3273 63),Z1051⟩,⟨(R Z1282 u91 91),Z2329,Z3934,(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨Z88,(R Z1363 u155 155),(R (R Z2458 u16 16) u176 176),Z3957⟩,⟨(R u65 Z443 65),Z1552,(R u63 Z2820 63),(R Z4056 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z3113,(R (R Z4128 u109 109) u117 117)⟩,⟨Z1129,(R u98 Z2145 98),Z3799,Z1129⟩⟩,⟨⟨(R u65 Z226 65),Z1433,(R Z2616 u179 179),(R Z4000 u112 112)⟩,⟨Z516,Z1659,(R (R Z2909 u119 119) u128 128),Z4073⟩,⟨Z924,(R u98 Z1950 98),(R u125 Z3208 125),(R Z4144 u117 117)⟩,⟨Z1190,Z2211,Z3903,Z1190⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1473 u61 61) u157 157),Z2679,(R Z4024 u109 109)⟩,⟨(R u80 Z610 80),(R u98 Z1740 98),Z2977,Z4092⟩,⟨(R u82 Z1007 82),Z2011,(R u63 Z3244 63),Z4162⟩,⟨Z1227,Z2257,Z3921,Z1227⟩⟩,⟨⟨(R u79 Z341 79),Z1528,Z2753,(R (R Z4040 u91 91) u109 109)⟩,⟨(R u80 (R u79 Z755 79) 80),Z1792,(R u63 Z3025 63),Z4110⟩,⟨(R Z1071 u117 117),(R Z2059 u112 112),Z3325,(R Z1071 u117 117)⟩,⟨Z1288,Z2333,Z3938,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1394,Z2488,Z3981⟩,⟨(R u65 Z450 65),(R u63 Z1566 63),(R u63 Z2826 63),Z4061⟩,⟨(R u82 Z901 82),Z1875,(R (R Z3120 u123 123) u128 128),(R Z4132 u109 109)⟩,⟨(R Z1154 u151 151),(R u98 Z2154 98),Z3818,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z233 65),Z1439,Z2624,Z4010⟩,⟨(R u79 Z543 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2933 u61 61) u185 185),Z4077⟩,⟨Z937,(R Z1979 u167 167),(R u125 Z3212 125),Z4150⟩,⟨Z1202,(R (R Z2222 u111 111) u123 123),Z3907,Z1202⟩⟩,⟨⟨Z306,(R u125 Z1492 125),Z2690,Z4028⟩,⟨(R u79 Z645 79),Z1752,Z2994,Z4096⟩,⟨Z1023,Z2020,(R u63 Z3265 63),Z4166⟩,⟨Z1234,(R Z2270 u112 112),Z3925,Z1234⟩⟩,⟨⟨Z345,Z1534,Z2793,(R Z4044 u91 91)⟩,⟨(R u80 (R u79 Z806 79) 80),(R u34 Z1800 34),(R u63 Z3035 63),(R Z4114 u109 109)⟩,⟨Z1076,Z2083,Z3496,Z1076⟩,⟨(R u82 Z1316 82),Z2375,(R Z3944 u91 91),(R u82 Z1316 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
