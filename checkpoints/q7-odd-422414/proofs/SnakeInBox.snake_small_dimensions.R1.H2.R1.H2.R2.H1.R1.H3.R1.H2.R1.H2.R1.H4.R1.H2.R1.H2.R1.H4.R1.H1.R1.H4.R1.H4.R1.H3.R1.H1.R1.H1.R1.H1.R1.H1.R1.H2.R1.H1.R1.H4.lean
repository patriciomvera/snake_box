import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1702069 : Store4 := (node (node (node (node (node (lf 1138823) (lf 53332488683600) (lf 1138823) (lf 1138823)) (node (lf 53328528793625) (lf 66528238829624) (lf 53328528793625) (lf 53328528793625)) (node (lf 1515577) (lf 126455514972206) (lf 1515577) (lf 1515577)) (lf 14027432139)) (node (node (lf 11476885643) (lf 127008828350631) (lf 11476885643) (lf 11476885643)) (node (lf 1008911880453062808) (lf 95667175669776) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953559227) (lf 117660227125306) (lf 12953559227) (lf 12953559227)) (lf 132506252353743)) (node (node (lf 12013756563) (lf 129758144512202) (lf 12013756563) (lf 12013756563)) (node (lf 1548465) (lf 136349643374616) (lf 1548465) (lf 1548465)) (node (lf 385055) (lf 136352327729216) (lf 385055) (lf 385055)) (lf 972895731106496662)) (node (node (lf 50031738724379) (lf 63779392733234) (lf 50031738724379) (lf 50031738724379)) (node (lf 16174817457) (lf 15435874334) (lf 16174817457) (lf 16174817457)) (lf 116561924391106) (lf 50583642456090))) (node (node (node (lf 1597579) (lf 15101304993) (lf 1597579) (lf 1597579)) (node (lf 53328528777233) (lf 136904768684216) (lf 53328528777233) (lf 53328528777233)) (node (lf 136351858475160) (lf 136351119769646) (lf 136351858475160) (lf 136351858475160)) (lf 43985767317574)) (node (node (lf 43432789811215) (lf 127008761233574) (lf 43432789811215) (lf 43432789811215)) (node (lf 127005875298439) (lf 113259361976336) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953559197) (lf 128655343566906) (lf 12953559197) (lf 12953559197)) (lf 132505178546321)) (node (node (lf 47830836387863) (lf 1941613) (lf 47830836387863) (lf 47830836387863)) (node (lf 1062952877965000844) (lf 102265050841116) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 106115490054304) (lf 131956428636256) (lf 106115490054304) (lf 106115490054304)) (lf 53332287348761)) (node (node (lf 85772310036618) (lf 134156727894226) (lf 85772310036618) (lf 85772310036618)) (node (lf 133603213631667) (lf 16643981342) (lf 133603213631667) (lf 133603213631667)) (lf 8486466157489704943750) (lf 53332555816989))) (node (node (node (lf 10134610055) (lf 63229100089443) (lf 10134610055) (lf 10134610055)) (node (lf 53330676293649) (lf 16376496316) (lf 53330676293649) (lf 53330676293649)) (node (lf 102816351084699) (lf 113261912113206) (lf 102816351084699) (lf 102816351084699)) (lf 114912858267791)) (node (node (lf 113811198697611) (lf 132506789404873) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550758539) (lf 10200793112) (lf 12550758539) (lf 12550758539)) (node (lf 532535) (lf 113262583201856) (lf 532535) (lf 532535)) (lf 1089987672217763986)) (node (node (lf 100615582834823) (lf 1941709) (lf 100615582834823) (lf 100615582834823)) (node (lf 96218677297294) (lf 12214255646) (lf 96218677297294) (lf 96218677297294)) (lf 1630403) (lf 136903762043093)) (node (node (lf 144132232251097102) (lf 2007157) (lf 144132232251097102) (lf 144132232251097102)) (node (lf 101717107957927) (lf 105564793733166) (lf 101717107957927) (lf 101717107957927)) (lf 13490512009) (lf 14832803997))) (node (node (node (lf 83572548509830) (lf 133056343859394) (lf 83572548509830) (lf 83572548509830)) (node (lf 106113677861009) (lf 3318163) (lf 106113677861009) (lf 106113677861009)) (node (lf 103366643761306) (lf 128655075131446) (lf 103366643761306) (lf 103366643761306)) (lf 62128917192783)) (node (node (lf 7674638256168252833928) (lf 136355080093896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1053944579064422538) (lf 105563317338136) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 483375) (lf 126456722931776) (lf 483375) (lf 483375)) (lf 16443482325)) (node (node (lf 819738705199775878) (lf 132506990739632) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16174686383) (lf 13825064990) (lf 16174686383) (lf 16174686383)) (lf 11953940565911115726914) (lf 136903761928345)) (node (node (lf 35736342749213) (lf 16712114389) (lf 35736342749213) (lf 35736342749213)) (node (lf 101167352135846) (lf 117659421818926) (lf 101167352135846) (lf 101167352135846)) (lf 58829979639883) (lf 1843407)))) (node (node (node (node (lf 1204359) (lf 53332488683552) (lf 1204359) (lf 1204359)) (node (lf 53328528793617) (lf 66527433523256) (lf 53328528793617) (lf 53328528793617)) (node (lf 106115288719513) (lf 128654538260526) (lf 106115288719513) (lf 106115288719513)) (lf 14832738507)) (node (node (lf 13624369291) (lf 127558852821190) (lf 13624369291) (lf 13624369291)) (node (lf 811043) (lf 100065222246416) (lf 811043) (lf 811043)) (node (lf 12685107357) (lf 12482986042) (lf 12685107357) (lf 12685107357)) (lf 132505178595473)) (node (node (lf 14161240211) (lf 129758144512170) (lf 14161240211) (lf 14161240211)) (node (lf 1941681) (lf 10469228572) (lf 1941681) (lf 1941681)) (node (lf 106115557171361) (lf 131955220676686) (lf 106115557171361) (lf 106115557171361)) (lf 1777753)) (node (node (lf 50031738740763) (lf 134706483716307) (lf 50031738740763) (lf 50031738740763)) (node (lf 132504104607889) (lf 15704342558) (lf 132504104607889) (lf 132504104607889)) (lf 56630687948871) (lf 50583642390554))) (node (node (node (lf 1597587) (lf 15101272225) (lf 1597587) (lf 1597587)) (node (lf 53330676293661) (lf 16443613405) (lf 53330676293661) (lf 53330676293661)) (node (lf 136352328261784) (lf 102266795671606) (lf 136352328261784) (lf 136352328261784)) (lf 43985767317518)) (node (node (lf 96216999387275) (lf 1908841) (lf 96216999387275) (lf 96216999387275)) (node (lf 126456052375686) (lf 123154966773776) (lf 126456052375686) (lf 126456052375686)) (node (lf 1581245) (lf 131953878499386) (lf 1581245) (lf 1581245)) (lf 1728595)) (node (node (lf 47832447000599) (lf 1941739) (lf 47832447000599) (lf 47832447000599)) (node (lf 96768768688294) (lf 105563585773596) (lf 96768768688294) (lf 96768768688294)) (node (lf 106115489988768) (lf 136354475212896) (lf 106115489988768) (lf 106115489988768)) (lf 66526426882121)) (node (node (lf 121506840682651) (lf 134156727894194) (lf 121506840682651) (lf 121506840682651)) (node (lf 133602945163411) (lf 11677319203) (lf 133602945163411) (lf 133602945163411)) (lf 14027399367) (lf 15101305045))) (node (node (node (lf 11208351879) (lf 106994141370980030466244642) (lf 11208351879) (lf 11208351879)) (node (lf 106113677893785) (lf 16376365244) (lf 106113677893785) (lf 106113677893785)) (node (lf 846779546229620890) (lf 117659958689846) (lf 846779546229620890) (lf 846779546229620890)) (lf 14027448463)) (node (node (lf 113811198697607) (lf 136904835915977) (lf 113811198697607) (lf 113811198697607)) (node (lf 15772115115) (lf 95667712540696) (lf 15772115115) (lf 15772115115)) (node (lf 532527) (lf 117660629778496) (lf 532527) (lf 532527)) (lf 14832804051)) (node (node (lf 118209782161559) (lf 62129655578704) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 12482723870) (lf 1450033) (lf 1450033)) (lf 1663171) (lf 136903762043081)) (node (node (lf 1318945) (lf 16712114419) (lf 1318945) (lf 1318945)) (node (lf 101717107957911) (lf 11677491246) (lf 101717107957911) (lf 101717107957911)) (lf 15638077641) (lf 14832738461))) (node (node (node (lf 109961364447366) (lf 133056612294850) (lf 109961364447366) (lf 109961364447366)) (node (lf 123708011454617) (lf 3309923) (lf 123708011454617) (lf 123708011454617)) (node (lf 102816283967642) (lf 105565599039546) (lf 102816283967642) (lf 102816283967642)) (lf 53331750412305)) (node (node (lf 10403111059) (lf 136355549880520) (lf 10403111059) (lf 10403111059)) (node (lf 1450155) (lf 117657945423896) (lf 1450155) (lf 1450155)) (node (lf 483359) (lf 128655746220096) (lf 483359) (lf 483359)) (lf 1761367)) (node (node (lf 963853893275631750) (lf 132506990543024) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106114751783057) (lf 14362001438) (lf 106114751783057) (lf 106114751783057)) (lf 1679561) (lf 9150593986187843240088)) (node (node (lf 53328528793629) (lf 136355885498580) (lf 53328528793629) (lf 53328528793629)) (node (lf 101167352135830) (lf 11677679662) (lf 101167352135830) (lf 101167352135830)) (lf 129206509478091) (lf 1761487)))) (node (node (node (node (lf 1597575) (lf 53332488618016) (lf 1597575) (lf 1597575)) (node (lf 53330676293663) (lf 136905641107641) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184567) (lf 131953073193006) (lf 136902151184567) (lf 136902151184567)) (lf 14832771277)) (node (node (lf 13624500363) (lf 127558852821158) (lf 13624500363) (lf 13624500363)) (node (lf 100617059360903) (lf 102264245534736) (lf 100617059360903) (lf 100617059360903)) (node (lf 1548475) (lf 123157785346106) (lf 1548475) (lf 1548475)) (lf 132506252353741)) (node (node (lf 1237015) (lf 129758144315562) (lf 1237015) (lf 1237015)) (node (lf 1548429) (lf 95667980976156) (lf 1548429) (lf 1548429)) (node (lf 106115288670369) (lf 123159664394326) (lf 106115288670369) (lf 106115288670369)) (lf 66526426882133)) (node (node (lf 102814874558611) (lf 134706483716275) (lf 102814874558611) (lf 102814874558611)) (node (lf 1466419) (lf 16107044894) (lf 1466419) (lf 1466419)) (lf 127008023060679) (lf 50033282596890))) (node (node (node (lf 106662426919046) (lf 15101206689) (lf 106662426919046) (lf 106662426919046)) (node (lf 53328528744465) (lf 16443482301) (lf 53328528744465) (lf 53328528744465)) (node (lf 1531963) (lf 105565330604086) (lf 1531963) (lf 1531963)) (lf 43985767284750)) (node (node (lf 96216999387271) (lf 66528037642343) (lf 96216999387271) (lf 96216999387271)) (node (lf 12550791339) (lf 131951059927056) (lf 12550791339) (lf 12550791339)) (node (lf 12953559197) (lf 136351925076026) (lf 12953559197) (lf 12953559197)) (lf 63228026216531)) (node (node (lf 47832447049751) (lf 16175177933) (lf 47832447049751) (lf 47832447049751)) (node (lf 96768768688270) (lf 123155772080156) (lf 96768768688270) (lf 96768768688270)) (node (lf 106115221553312) (lf 136355548954736) (lf 106115221553312) (lf 106115221553312)) (lf 66526426882073)) (node (node (lf 121506572230797) (lf 134156727763122) (lf 121506572230797) (lf 121506572230797)) (node (lf 133603213598867) (lf 100067235512366) (lf 133603213598867) (lf 133603213598867)) (lf 14564270279) (lf 15101305037))) (node (node (node (lf 13355835527) (lf 133606435250403) (lf 13355835527) (lf 13355835527)) (node (lf 106113677893777) (lf 15839494332) (lf 106113677893777) (lf 106113677893777)) (node (lf 103366643826858) (lf 12214550582) (lf 103366643826858) (lf 103366643826858)) (lf 13893165199)) (node (node (lf 927820697673220230) (lf 136905372803273) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816082649227) (lf 100065759117336) (lf 102816082649227) (lf 102816082649227)) (node (lf 532511) (lf 12885639232) (lf 532511) (lf 532511)) (lf 16443416787)) (node (node (lf 118209782145171) (lf 62129386946608) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953460911) (lf 12885426206) (lf 12953460911) (lf 12953460911)) (lf 1728707) (lf 136904298930389)) (node (node (lf 18144022470681) (lf 136905641320661) (lf 18144022470681) (lf 18144022470681)) (node (lf 101717107859607) (lf 13087653934) (lf 101717107859607) (lf 101717107859607)) (lf 8560262142083443769480) (lf 1008927826794610844))) (node (node (node (lf 10403045515) (lf 827491) (lf 10403045515) (lf 10403045515)) (node (lf 123708011454609) (lf 83572547584016) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953559227) (lf 13087752250) (lf 12953559227) (lf 12953559227)) (lf 62127843434513)) (node (node (lf 12013723795) (lf 1925227) (lf 12013723795) (lf 12013723795)) (node (lf 1548459) (lf 123155503644696) (lf 1548459) (lf 1548459)) (node (lf 450607) (lf 131954281152576) (lf 450607) (lf 450607)) (lf 48384350765078)) (node (node (lf 1269787) (lf 132506722107568) (lf 1269787) (lf 1269787)) (node (lf 132504104607919) (lf 737310) (lf 132504104607919) (lf 132504104607919)) (lf 1745097) (lf 9150593986187843141784)) (node (node (lf 18144022437905) (lf 66528238960728) (lf 18144022437905) (lf 18144022437905)) (node (lf 101167352037526) (lf 123156980039726) (lf 101167352037526) (lf 101167352037526)) (lf 927853687049044106) (lf 15034138830)))) (node (node (node (node (lf 1204363) (lf 53332220182560) (lf 1204363) (lf 1204363)) (node (lf 35736342732825) (lf 136905573990584) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614297241) (lf 133052584837166) (lf 136901614297241) (lf 136901614297241)) (lf 15906611405)) (node (node (lf 1171471) (lf 127558852591782) (lf 1171471) (lf 1171471)) (node (lf 127005875364007) (lf 105562780467216) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685107357) (lf 126456320278586) (lf 12685107357) (lf 12685107357)) (lf 132506252353737)) (node (node (lf 30238650343447) (lf 129207784521898) (lf 30238650343447) (lf 30238650343447)) (node (lf 1941693) (lf 100066027552796) (lf 1941693) (lf 1941693)) (node (lf 106115490054320) (lf 136353804124246) (lf 106115490054320) (lf 106115490054320)) (lf 66526963769431)) (node (node (lf 102814874558603) (lf 134706483585203) (lf 102814874558603) (lf 102814874558603)) (node (lf 102816619585683) (lf 16241279006) (lf 102816619585683) (lf 102816619585683)) (lf 8486430125394151096454) (lf 1810525))) (node (node (node (lf 13355786375) (lf 1859683) (lf 13355786375) (lf 13355786375)) (node (lf 53330676293657) (lf 16376496348) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399648939) (lf 13087719478) (lf 103916399648939) (lf 103916399648939)) (lf 43435675926542)) (node (node (lf 113811198713999) (lf 136905372803303) (lf 113811198713999) (lf 113811198713999)) (node (lf 15772016811) (lf 85772107743256) (lf 15772016811) (lf 15772016811)) (node (lf 532539) (lf 13087801408) (lf 532539) (lf 532539)) (lf 133605092909203)) (node (node (lf 100615582834835) (lf 1974509) (lf 100615582834835) (lf 100615582834835)) (node (lf 96768768655502) (lf 11677319198) (lf 96768768655502) (lf 96768768655502)) (lf 811075) (lf 66526963769369)) (node (node (lf 121508719763613) (lf 133605831098546) (lf 121508719763613) (lf 121508719763613)) (node (lf 1499191) (lf 102266258800686) (lf 1499191) (lf 1499191)) (lf 15638012103) (lf 15101304989))) (node (node (node (lf 11208417415) (lf 128658297348290) (lf 11208417415) (lf 11208417415)) (node (lf 123708011454621) (lf 3293509) (lf 123708011454621) (lf 123708011454621)) (node (lf 103366643826842) (lf 123157516910646) (lf 103366643826842) (lf 103366643826842)) (lf 1712209)) (node (node (lf 114909770817679) (lf 136355549880550) (lf 114909770817679) (lf 114909770817679)) (node (lf 129205167055019) (lf 102264782405656) (lf 129205167055019) (lf 129205167055019)) (node (lf 483383) (lf 123158187999296) (lf 483383) (lf 483383)) (lf 14832836821)) (node (node (lf 118209782145159) (lf 132506990739664) (lf 118209782145159) (lf 118209782145159)) (node (lf 11879702673) (lf 1597470) (lf 11879702673) (lf 11879702673)) (lf 1859779) (lf 136904298930377)) (node (node (lf 18144022470673) (lf 16443662549) (lf 18144022470673) (lf 18144022470673)) (node (lf 100617327796375) (lf 113261375242286) (lf 100617327796375) (lf 100617327796375)) (lf 1663051) (lf 1843415))) (node (node (node (lf 11476787339) (lf 57181517660230) (lf 11476787339) (lf 11476787339)) (node (lf 1008894837687255184) (lf 9663922192) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 106115557187741) (lf 113262180548666) (lf 106115557187741) (lf 106115557187741)) (lf 62128917192721)) (node (node (lf 14161207443) (lf 59380809351242) (lf 14161207443) (lf 14161207443)) (node (lf 1941675) (lf 131951596797976) (lf 1941675) (lf 1941675)) (node (lf 450591) (lf 133053792796736) (lf 450591) (lf 450591)) (lf 48384350666774)) (node (node (lf 50029859676187) (lf 1990771) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953460881) (lf 15033171998) (lf 12953460881) (lf 12953460881)) (lf 1745101) (lf 9150593986187708924056)) (node (node (lf 35736342749209) (lf 66528238960696) (lf 35736342749209) (lf 35736342749209)) (node (lf 100617260679318) (lf 11677769774) (lf 100617260679318) (lf 100617260679318)) (lf 1679437) (lf 1843297)))))
set_option maxRecDepth 65536 in
private def p1702069 : Prog := (q (q (q (q (q (q (q (q (w 0xd341a481cf057d 0x14405280fc857f 0xd260cb820680a3 0xc36186813f05a9) (w 0xa0a076c0ed0019 0x2fc148434d845a 0x4dc169434f817a 0xd46197800c826f)) (q (w 0x5821a9c31d0019 0xd5e0f6835583d6 0x4ac14a80c30295 0x4bc09d82d486b3) (w 0xd76187800c86b7 0x4ac1afc0d50295 0x2d401880d086c3 0xd9600e80d086c7))) (q (q (w 0x45402080f1001a 0xb421b3c0ad0232 0x2ec08a41318262 0x4521b4c11d028e) (w 0x9121b5c1170042 0x3740a3436d816e 0xdc610a824286df 0xdce09580e10295)) (q (w 0xdd60a480c10299 0xdde167813b05dd 0xddc0a0813905a5 0xde605382268273) (w 0xb3a1bdc0a701a1 0xbc2099c2d50266 0x4ce09981350282 0xdf60a881570451)))) (q (q (q (w 0x4621bfc0bf0195 0xb8a1b2c0b506ca 0x332108c2e70422 0x8e21c0c031016a) (w 0xe0e12d825902e6 0xe1617c81c70611 0xe1e05e80c70489 0x2e408e80bb028d)) (q (w 0xe260dc81f48173 0xe2e05e80c10199 0xa521c6c23104ad 0x8ac141438f8372) (w 0xe4e116827e8723 0x58211cc23904ad 0x83c11f425783ae 0xe5e1388280872b))) (q (q (w 0x69c0b0439984da 0xe7607480fe8737 0x81a1cfc11d0231 0x72410143a1833e) (w 0xe96074826e8747 0x9f20f0c1ad03c1 0x5c400d43a784e2 0x24c0a4400f801e)) (q (w 0x5c60ea82568037 0x78a0d2c1a50735 0xa0a12bc17900be 0xea6116839b839e) (w 0x94a135c0e904d5 0x66c0c542538332 0x7a410143ab8052 0x85413b8268875b))))) (q (q (q (q (w 0xec60e78202875f 0x6fa1d9c07b0589 0x49c16241bf82c6 0xece1d98202876b) (w 0xbb2096c12d0035 0x8b410f43b7827e 0x94a1dcc301060a 0x83c1dc4253845a)) (q (w 0x6260b181888777 0xef61dc816305ed 0x8121dfc09b0291 0x48409c43c180f6) (w 0x41407e43c38266 0xf1e0f38200878b 0xe1a1e4c273051d 0x9cc1e482910306))) (q (q (w 0xf2e17a81610496 0x9a21e6c29702b1 0xe9c13443cf841e 0xc14180822d041e) (w 0xee617b81630772 0x3ea13ec22d04f9 0xa521e8c0530206 0xf4415943c7878e)) (q (w 0xf1c17681cf01d2 0xf0c09c8133027e 0xbf416782f70332 0xc1418481f703f6) (w 0x9b4087829085db 0x5ec1228139074e 0xc041c283b9045a 0xbb417c8309060a)))) (q (q (q (w 0xa6c109821e821f 0x7140ac82970532 0xa3c138827d0396 0x7e417b816306ae) (w 0xbac179810f05fa 0x5fc11e825f05fe 0xc041828309045a 0x5841e582ed05f2)) (q (w 0x80a087c24b05ea 0xed417741598102 0xa52031c06300be 0xf2c11c81850786) (w 0x43c17a81610496 0xbc407182a0821f 0x78a071c0850106 0xe1c177817700c2))) (q (q (w 0x79c0f882c5024a 0x9d412583c90522 0x4ca030c2fb021e 0xedc167417b8136) (w 0x7ae0f5828e843f 0xc040b183bb04d1 0x8040f3828e84d3 0xe141348239032e)) (q (w 0xc2417b81eb05fa 0x7c41d9420185f2 0xbf41c2828f03ce 0x18410081f9059e) (w 0x43c13b824b021e 0x79c1e082c48403 0xc140cc828f03e2 0x38e071838284d3)))))) (q (q (q (q (q (w 0x38c14781e70409 0xb3c1348239032e 0x7ec17e82f704ee 0x43c030820103ee) (w 0xd5c14740618496 0x43e1d7806081c7 0xdc4100c0bd0529 0xbd408781610306)) (q (w 0x18412582150482 0x43e082828680c3 0x5a210cc1570431 0x5540d8416982a2) (w 0x54e0a9817c8363 0x84a0a8c15102cd 0xa641e640a38146 0x8740a780a282cf))) (q (q (w 0x53e0ab82168147 0x320bec1570019 0x6d4071421385ae 0xbd4125806102c2) (w 0x92c17a80e2836b 0x72c0e2816681c7 0xbe40fc83bc82cf 0x28a0e2c30103ee)) (q (w 0x9f40b381c50536 0xbe417982ff060a 0x8e4184830103ee 0x98c120818104e6) (w 0x8f412f80e304e2 0x1840da817f0496 0x54c0c1820080c3 0xdc4120802503f2)))) (q (q (q (w 0x961258061042a 0x96a030c1790311 0x93411c40a3830e 0x59e010806881c7) (w 0x2f408b417f822e 0x6ac1e741818236 0x18c12481e5047e 0xd5c13b829303d6)) (q (w 0x5e416782f502c2 0xc0c17d81f905ee 0x9241ca4025804a 0x7b4128829480c7) (w 0x6ae08580fa8313 0x9601283c30311 0xd520c4c1f705f1 0x1240de41b585ea))) (q (q (w 0xd6409941c5839a 0x5ec0e282b28397 0xc240da82cf0396 0x6240128307035a) (w 0x5ee009800c804b 0x1c2012c02505f5 0x6d6014818980be 0x43a0e2c11d0295)) (q (w 0x5840ea813304f2 0x96012821f05ea 0x72e0f881f302c1 0x5960b282310445) (w 0x9620eac20f04c1 0x8920b9c25b02e6 0xa520b7c22902de 0x4620f5c24b024a))))) (q (q (q (q (w 0x7c608e81ed8166 0xa0a0f9c0e901f1 0x5e40c542018202 0x83e0cc82048317) (w 0x58210ac105028d 0x3fa0e8c1d303a2 0x57c012421781ce 0x3a408b415f82ba)) (q (w 0x88e1278290843b 0x812118c11d028d 0x7d2044c19f0112 0x4140a4423982ba) (w 0x8fe06f814a847b 0xa420f1c1e903c5 0x40c10f42418186 0x97e06c80cc849b))) (q (q (w 0x96a131c24f04b5 0x49c08c4269818e 0x76c0ae81dc84eb 0x464020811482bb) (w 0x76e06c83828083 0x7d20eec03d0019 0x9de1498291030e 0x9f600980150451)) (q (w 0x952141c27304d5 0x4f41684255833a 0x32c099413d8282 0x4de09b82d0851f) (w 0x4c00e80410425 0x2b408c80cd0196 0x32c00e817a852f 0xc3c056817b819a)))) (q (q (q (w 0x4640568041027e 0x40c08e80ad052e 0x40c09e824c8533 0x4ec185424d8532) (w 0x4de09b8299827e 0x93606a8103049a 0x93409ec13d043d 0x1040bd421f8206)) (q (w 0x4d4098424d8232 0x6cc0d84131861a 0xa440dc827a8363 0x3a4175c2950537) (w 0x2ec06080c3022a 0x4941b342ed85a6 0xbb406580a505df 0xd6c16980ad05ae))) (q (q (w 0x87c09881070266 0xbbc0ea827c85db 0x4041c9833901a2 0x3c407281070682) (w 0x454074833f065e 0xd6c18d8133015a 0x87c17681350262 0x9c4120828e820f)) (q (w 0x2b408a80f1020e 0x4d418d81330262 0x41e10f835b05da 0xcf40eac0d902f5) (w 0x49408380410232 0xd6c18d80ad065e 0x87c17681350266 0x32c0788112820f))))))) (q (q (q (q (q (q (w 0x62e0cd818a843f 0x90619c81630665 0x494125829b03d5 0x9ee1c7827a84fb) (w 0xd0a0edc24f03b5 0x6320cdc19b033e 0x29407f416382c6 0x67e1398290831b)) (q (w 0xa3e1ae813f0425 0xa6e16f813f062d 0x4f406a81c50261 0x7dc16f41c58262) (w 0x5c06742ed85b6 0x3e40ee82ef8022 0xd5c0fa42f181fa 0xbce0dc81cb030a))) (q (q (w 0xbfe05f80c30195 0xbce14882f30529 0x38416a80910409 0xa7c0d382df032e) (w 0xa540f381730352 0x3040b94091849e 0xb4a048c24f0122 0x5ce095812506b6)) (q (w 0xb5c127809105e6 0x69e10882608123 0x8c2048c09104b5 0x43409b4205820a) (w 0x71c0e682bc8423 0xb040e4834a838f 0x73c15d41c7838e 0x71e0e38347068a)))) (q (q (q (w 0x98606a812b028d 0x98200fc01f0195 0x73c17482c1820a 0xdba179c2b105be) (w 0x9841ad430b8256 0xc5e0538382861b 0xce605e80c70196 0xba40e681f705b5)) (q (w 0xac4179830d020a 0x4e4108813b06b6 0x41c13042f3821a 0x4bc09d82d505e6) (w 0x33a097c10d0272 0x4fc171401f803e 0x51c056821e85e7 0x86e0ab821a843f))) (q (q (w 0x6c214cc1c50531 0x15c0c641b18086 0x4260848230831b 0xbc6109800b05e1) (w 0xe0a0cbc19704c5 0x33405f838b042a 0x58a186c0cf014e 0x4e41868027032e)) (q (w 0x58e108835b021a 0xd40a5803704b5 0x32c00f80bd017e 0x58c17080bd814e) (w 0x4e409d830d05b2 0x58e108835b021a 0x96c10d81910451 0x3fc05780bf01d6))))) (q (q (q (q (w 0x84c0ed80a70196 0xc3416d81630062 0xd6c08681390276 0x76c09c41638422) (w 0x58c0fd80bd021a 0xd6c0868139061a 0xe4412c40bd8422 0x2940b1c0cb017e)) (q (w 0x404174812f017a 0x43410881390276 0x58e07a8162817b 0x8440978101017a) (w 0x4ec174810d0272 0x64600880fc817b 0x65e067801f05e2 0x84405e8339028d))) (q (q (w 0x2f6086813906b6 0x4e405e81050615 0x2f6108810d06b6 0x852114c10d0271) (w 0xbc6108835b0256 0x5be112816f0475 0x541bc839105d1 0x2bc10d80eb001a)) (q (w 0x3f407f810102de 0xbc405e812f0276 0x7c065821106fa 0x4bc1cc4225819e) (w 0x86c178813b05d2 0xfc080816f015e 0x440ee800d01f2 0x33c065801f044a)))) (q (q (q (w 0xbc405e821106fa 0xba41a682e0807f 0x2f4097813b05ca 0x4ec0cb810105e2) (w 0x98201fc211007e 0xba4116812f0402 0xfc05382e105e2 0xd6c09d80bd05ca)) (q (w 0xfe08681390422 0x2be01980310425 0xd6c01f80d50451 0x2f606e8230807f) (w 0xc05681d50231 0xe5c149410d800a 0x2461278090825f 0xec034419781ba))) (q (q (w 0x37408e821e83ab 0xcb408081628403 0x374094821506de 0xadc02a83210392) (w 0xec100803f009e 0x29c0df832682c7 0xdc0d180cf063e 0x9a41b740cf807e)) (q (w 0x96c1bf80dd01ea 0x58c04f80cf0347 0xc8406e83250392 0xec02a8201056e) (w 0x13e01f804f008a 0xc32067c0dd0345 0x27406e81a1006a 0x374177804f019e)))))) (q (q (q (q (q (w 0x50c08b4007800e 0xf401d8137017a 0x41c1184007800e 0x41419c403d81ba) (w 0x3740a6814b0532 0x7c0568352809f 0xbbc01f80f50196 0x13c003826101ba)) (q (w 0x17c18a40bd832e 0xa8c163802900e2 0xe0404c80930622 0x2f409b835d00b2) (w 0x37402282ef000e 0x65c0278073027e 0xf601e8136800f 0x16609b811d0219))) (q (q (w 0x462038c0ad026d 0xe7a049c137003a 0x47c049828f00ca 0x3740668059026e) (w 0xbc0fc809e8127 0x4dc00e839e817b 0x33e06e8071019a 0x974055822f0211)) (q (w 0x2f40678035006e 0x1c406580cd0126 0x4dc0cb804f01ba 0xc5a01bc059007a) (w 0xdc0658205049e 0x76a01ec0ad01ba 0xdc0538261020a 0xe6c106832480b3)))) (q (q (q (w 0x2fc12c825b0456 0x9840808107056e 0x65c027803f065a 0x37402c80cb007a) (w 0x1c01b8059078a 0x4f40708204800f 0x98a01bc0070272 0x50417a815f034a)) (q (w 0xd241c8825c807b 0x1cc01e82fd039e 0x50415983090202 0x38401b8007020e) (w 0x384048403d86e6 0x1c09c8231007a 0x9ec111400781c2 0x2fc08a403d849e))) (q (q (w 0xe0018068809f 0x8c202cc0a702dd 0xbcc18c407181aa 0xb0c09f82c68123) (w 0xb7409f83148127 0x46401180688157 0x4fc16c40bd8082 0x4740a440cf8622)) (q (w 0x22c16a807301bb 0x3d6044829e81c3 0x3ea084c0e90229 0x43607481f3002e) (w 0xdec113801506cd 0x47e053837d015a 0x35c14f80d304a9 0xb4c05680a70196))))) (q (q (q (q (w 0xec08940d3807e 0x2be05780e7042e 0x47c11580d305b2 0x32c06c80c105ca) (w 0xb4c05680a706f6 0x30405740d3807e 0x2be05680cb01a2 0x70416e806105b5)) (q (w 0xa5414881b1050a 0x5407e81070216 0x90c01a82e30022 0xa7c0ce8109003a) (w 0x34408c801585b2 0x4ca030c0ad015e 0x4ca07ec00701b2 0x44e01f82d3015a))) (q (q (w 0xa4c104839b05bd 0x30c0a5827f04e2 0x5bc170822d05d6 0x41c15881010436) (w 0x414174800705ca 0x47408a80f10212 0x41413e803f05a6 0xfc169811d0212)) (q (w 0x7340e782ec823f 0x9c41a7414d8562 0xba40a681010502 0x47e08f8107020a) (w 0x474059810904f9 0x47c0898114829b 0xb920afc03f05a6 0x3f406180d7002a)))) (q (q (q (w 0x464057829701a2 0xfc1698133015a 0x3c406982e10432 0x49408f813301d2) (w 0x4940af803f05a6 0x4f200ac03f05a6 0x7140a18145052e 0xfc16980150262)) (q (w 0x2be0f78068802b 0x5409882610279 0x14004821281a7 0x9e40db828681fb) (w 0x85406f80f4823f 0xdec117813305ca 0x3d606980150512 0xb9c07a81a705c1))) (q (q (w 0xb4c07280d30212 0x70c1d640f5807e 0xa44138824501ea 0x1a40c380e1003a) (w 0x58416180bd05ba 0x10407e81150396 0xfc169811903ce 0xb72070c015023e)) (q (w 0xb9c0e982db03c2 0x46402e80d30212 0x3840f3803f05a6 0x35c052806081eb) (w 0x84c0a480c90266 0xb4c033806b00da 0x7d40698015007e 0xa1c11a828b05ca)))))))) (q (q (q (q (q (q (q (w 0xb8410c80f50512 0xb4c08c81090082 0x54069811f007e 0x186070815b03fe) (w 0x85403580df013d 0x7641bc81330292 0x184119828902da 0x34c00a81ff01c2)) (q (w 0x18601f82d30232 0xa2c1708245034d 0xa24143823304e2 0xd5c0f780bd03ae) (w 0xb9c00a806105be 0x45407280d30212 0xfc169804101fa 0xb9c12581a680c3))) (q (q (w 0x45407280d30212 0x18414a829304e2 0x1b6170803f05a6 0xa7a009c0130321) (w 0xb9403980df0742 0x4cc0038149042a 0x5c40b682df06f2 0x58411982890386)) (q (w 0x1b412880d3002a 0x184149829504f2 0xfc169804101fa 0x18601f82d3024a) (w 0x7608d801d0715 0x4c036c0a501a1 0x7600e81148027 0x3ea00fc0c1003d)))) (q (q (q (w 0x5405ec11b0076 0xfc16980d301ce 0x38606182ea8193 0x18408480150462) (w 0xfc16980d302e6 0x4cc070817a81cb 0x46406480fd01ca 0x34c0b980610212)) (q (w 0x84a030c03f05a6 0x3e407d80170076 0xfc16980210222 0x5e03080d3002a) (w 0x3ea064c11300c1 0x5cc08b40d380aa 0x5e01f82d3002e 0x5405681f10171))) (q (q (w 0x5c03081110192 0x184058803f05a6 0x10200ac03f05a6 0x48408a4017815a) (w 0x13402382ba8083 0xc941d882b6808f 0xb4c0248320809b 0x1241894061856e)) (q (w 0xaaa023c047056a 0x422024c07d0102 0x304065407d8166 0x2e609a80148167) (w 0xc7a064c1410029 0x2e4198803f0242 0x36e06d814a81cb 0x3c406540f5813a))))) (q (q (q (q (w 0x2b406a80f9822a 0xcc417b80e500e2 0xc7c05c80c9019e 0x3a413640e5807e) (w 0x44605382fe81fb 0xb6a00ec0b50039 0x30c1224113808e 0x4ac11f411f8176)) (q (w 0x31c05f8118826b 0x50e02f81e08283 0xab20a2c03301a1 0x5260cd82a90332) (w 0x57e11880bb073d 0x1be037806b022d 0x45e05680d70199 0x6ec023804b0561))) (q (q (w 0x58e092836a8097 0x1f2027c125009d 0x4940f6416d824a 0x6000800282e3) (w 0xe03380b104e9 0xf2033c07b0595 0x41c06e403d8256 0x62c17d407b8272)) (q (w 0xbdc18182a10052 0x26400a80c905fa 0xe2203dc13300f6 0x47c14a82910306) (w 0x51c00d807b0186 0x4cc09e81030786 0xc9409d82de8037 0x4240a1830680f7)))) (q (q (q (w 0xddc16782c505f6 0xa540f380bb0192 0x4b409581470186 0x266099813d0206) (w 0x7ec04c80c905f1 0x73c196401b8036 0x2c603582948133 0xac204cc099056d)) (q (w 0xa72041c083011a 0x206041829f0102 0xd4a03ec11d00f9 0x7e40724083807e) (w 0x12e077804a811b 0x52a01bc0370079 0xf609081090176 0x38205dc12906bd))) (q (q (w 0x376090814b007a 0x32a070c0e701a5 0x34a072c0f1015a 0x23c15b40d381d6) (w 0x2e418d408f8636 0x19c16a40ef807e 0x4a602a821680cf 0xb0a096c0e70235)) (q (w 0x19e033808b010a 0xcc2045c0e302c1 0x2b406840e38482 0x3ac0d7826e8277) (w 0x50e00c817481d7 0xb7a025c04b0225 0x12604082bd0092 0xb2c15c807505a9)))))) (q (q (q (q (q (w 0x1fe03f82ae80eb 0x1fa040c1850145 0x1e416f407f80f2 0x19e0338337059a) (w 0x4441a780b30521 0x29c02c80ff04ca 0x14e0fb801b00a6 0x12202cc15b0471)) (q (w 0x982024c07301b6 0x21c16140798206 0x1d603a807f0562 0xc8c0f3825705a5) (w 0xfc1648329063e 0x21e032800c80ff 0xe72051c0ed0301 0x21a02bc0a900ae))) (q (q (w 0x86084821d0042 0x136192808f0099 0x21e0d981b901f9 0x102047c20f0655) (w 0x99c020c12102fe 0x35412640a9835e 0x36e09080b70167 0x36c0f181790121)) (q (w 0x33c00a829b00be 0x7dc04980ab027a 0xeaa02fc1370262 0x2dc18c82a302f2) (w 0x5414d839f027e 0x254055813d019e 0x71402f81ef00d6 0xe3202fc1370262)))) (q (q (q (w 0x18e0d4816500c6 0x18c02681db0035 0xcb416983ab054a 0x21404783250652) (w 0xca40bc831b05a6 0x1fc0f781cb064a 0xfc0f38323063e 0x8740b38108809b)) (q (w 0x18e075826b051a 0x58c08580d30019 0x22c02b80d90036 0x7dc04380e90102) (w 0x3a40b1406b830a 0x20607481aa80ff 0x28c040805500d1 0x14e02b805300fe))) (q (q (w 0x1ac029814f00c5 0x21c0fb805903ea 0x42a029c05f009a 0x840c6810d0036) (w 0x3a402981ef024e 0x17a010c05f009a 0x8601080ef02da 0x1e415b809902b1)) (q (w 0xc9416980c906ee 0x17c01081e703ee 0x77c0e0404d807e 0x85c081814f0442) (w 0x2a4070805501d6 0x3a413b80590082 0xf2020c121010e 0x840fb804100de))))) (q (q (q (q (w 0x1f402f804d01d2 0x8602f8021009a 0xa0c02b807f02f9 0xf613980fd035e) (w 0xa0c01e816d029d 0x61c095819e807b 0xf4077810f03a2 0x8602f802104e6)) (q (w 0x2c18e83a5051d 0x55c00281550012 0x1b2002c03f0042 0x7c1b240098022) (w 0x7e02e81e48023 0x86023804b05a1 0xefa01ec1690285 0xe8c15c40418206))) (q (q (w 0x11e0f480fb020e 0x7ec00b80350715 0xc6c19780a5001a 0x12e0988133007e) (w 0x29400680ad0259 0x4cc01f831b065e 0x5ac01c404d8262 0x9340508151018a)) (q (w 0x70400781f703f6 0x35c02680650086 0x41c05380ad0096 0x4cc052800d01c2) (w 0xfc18d8131065e 0xeb419b400f8386 0xcd4165807503ee 0x1340708065020e)))) (q (q (q (w 0xc6c197800d001e 0x4c409980a5007e 0x4440848218801f 0x2dc1b68247018e) (w 0xe60bb81790676 0x5c00680a50289 0xe05680030246 0x85c00680330275)) (q (w 0xcbc0014033816a 0x4c4099803f0636 0xa9c01c83aa8087 0x440688351005a) (w 0xcc409882d50252 0xc6c09980ad03f6 0xac08b402d807e 0xe400783ab054e))) (q (q (w 0x4cc16a803f0636 0xb40fd83310262 0x3dc00e800c801f 0xb4052800f00aa) (w 0x4cc01f831b065e 0x75408d400f8262 0xe0568003003a 0xfc18d832f01ee)) (q (w 0xcdc19a800f03fa 0xa9a015c1310266 0x97c08b833d0112 0xfc18d80b50062) (w 0x10c16581e90266 0x340738046805b 0x10c1658067005a 0xc6c19780a50056))))))) (q (q (q (q (q (w 0xccc0988133007e 0xcdc19a800f03fa 0x514018800c8057 0x3610b80330276) (w 0xae40d681c90379 0x7740748051067e 0xfc18d832f01e6 0x3c19981310266)) (q (w 0x3419a8003008a 0xfc18d81330262 0x7f40158363065e 0xfc18d8335001e) (w 0x2f2001c3370266 0xe40c7400d81ce 0xc6c00880a701c6 0x2340988133007e))) (q (q (w 0xc19a81f703f2 0x3c0098350801f 0xfc18d80ad001a 0xa9a006c1310266) (w 0x340138029022e 0x4cc16a803f0636 0x16a006c003011a 0x3c400e40098012)) (q (w 0x6b400f400f8022 0xe74060833f0232 0xe41a880a50196 0x7dc199808d0012) (w 0x2b40838003066a 0x4cc098800d001e 0x5a001c03f0636 0xfc18d8003024a)))) (q (q (q (w 0x60c0a940038266 0xe05c80028013 0x7ac0b880230011 0x3740014009823e) (w 0x13c14a819f0412 0xa006c0e9024a 0x49402782eb020a 0x3e0c0803b01f6)) (q (w 0x58c02780af0529 0x604006800f024a 0x7bc04b8358801f 0x4e11e80dc8023) (w 0xf412880c90049 0x83410581f9046e 0x3c410d820502de 0x2740fb80c3028e))) (q (q (w 0x82414a81410002 0x49402080110026 0xa54061814701ca 0x3c00680130412) (w 0x25c05d4001824a 0x3e03b81b4801b 0x7dc030809b06c1 0xa9404e81348023)) (q (w 0x341648011001e 0x5401f81390646 0x92c000400d811a 0x1c1b08209052a) (w 0x622007c00d0242 0x26c01482c70042 0xa8c0558073012e 0x48407a800f038a))))) (q (q (q (q (w 0x23400a813f03ee 0x2410a400f801a 0x4f40908001029a 0x3400381f9001e) (w 0x2b408e80b28003 0x2b408e80f8800f 0x27a004c07101aa 0x8c41ba80c30162)) (q (w 0xc02006c12502be 0xbf415983050752 0x5bc064801b0612 0x3c4082827d0436) (w 0x3a401b80090202 0x8c406f800c801f 0x36004801b001e 0x3e006810506d1))) (q (q (w 0xa42008c00d06d1 0xacc18481cf072e 0x45405f80c905fa 0x4040818009023a) (w 0x26006800f0022 0x80a002c1fb0009 0x40c00281c70092 0xa540f3827b04c2)) (q (w 0x81a002c12b0522 0xea415b400d857e 0x524006803f064e 0x984080824f0062) (w 0x35405f80cd00e6 0x72c097400d86c2 0x71c0ba80830016 0x7ec0c9819502ba)))) (q (q (w 0x6404f800d006a 0x93c11b82610202 0xd8406a80bf019a 0xcac129831e8017) (w 0x2c017803f064e 0x2fc08180a5019a 0x35417f824f0222 0x14124812b04c2)) (q (w 0xfc19640058012 0x1ec16080050012 0x400481390012 0x1609b80030003) (w 0x4187813f05ad 0xc000813d000e 0xa 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1702069 : (runProg 5 (evenMask 217) (s1702069,get4 s1702069 0) p1702069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h79 h84 h86 h95 h109 h119 h123 h125 h126 h128 h136
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have good : Claims4 f s1702069 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z2456 u47 47) u64 64) u176 176),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z784,(R (R (R Z3094 u59 59) u64 64) u188 188),Z784,Z784⟩,⟨Z1394,Z4028,Z1394,Z1394⟩,(R u98 Z1932 98)⟩,⟨⟨(R u65 Z237 65),Z2636,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z826 u79 79),Z3900,(R Z826 u79 79),(R Z826 u79 79)⟩,⟨(R u126 Z1530 126),Z4054,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2045⟩,⟨⟨(R u65 Z449 65),(R (R Z2747 u119 119) u125 125),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z3938,(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R u63 (R u31 Z1573 31) 63),Z4077,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩,(R Z2220 u123 123)⟩,⟨⟨Z628,(R (R (R Z2934 u59 59) u61 61) u185 185),Z628,Z628⟩,⟨(R u86 Z1223 86),(R Z3975 u79 79),(R u86 Z1223 86),(R u86 Z1223 86)⟩,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R (R Z2299 u47 47) u61 61) u173 173)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u111 Z2465 111),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z792,(R (R Z3122 u123 123) u128 128),Z792,Z792⟩,⟨(R (R Z1444 u84 84) u90 90),Z4032,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R (R (R Z1979 u47 47) u55 55) u167 167)⟩,⟨⟨Z309,(R (R Z2646 u119 119) u123 123),Z309,Z309⟩,⟨Z963,Z3906,Z963,Z963⟩,⟨(R u86 Z1540 86),Z4060,(R u86 Z1540 86),(R u86 Z1540 86)⟩,Z2056⟩,⟨⟨Z519,Z2753,Z519,Z519⟩,⟨(R u86 Z1126 86),Z3945,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R (R Z1655 u95 95) u128 128),Z4137,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,Z2230⟩,⟨⟨(R (R Z666 u79 79) u109 109),(R (R Z2959 u123 123) u125 125),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨Z1274,(R Z3979 u79 79),Z1274,Z1274⟩,Z1798,Z2333⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2499,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z797,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z797,Z797⟩,⟨Z1490,Z4038,Z1490,Z1490⟩,Z1991⟩,⟨⟨Z342,Z2679,Z342,Z342⟩,⟨(R u86 Z1057 86),(R Z3919 u79 79),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z4067,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,(R Z2115 u109 109)⟩,⟨⟨Z546,(R u126 (R u86 Z2799 86) 126),Z546,Z546⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z3964 u79 79),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,(R u98 (R u65 Z1689 65) 98),Z2252⟩,⟨⟨(R (R Z746 u47 47) u143 143),Z2965,(R (R Z746 u47 47) u143 143),(R (R Z746 u47 47) u143 143)⟩,⟨Z1369,Z4019,Z1369,Z1369⟩,(R u98 Z1829 98),(R u126 Z2374 126)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z2538 u81 81) u114 114),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z820,Z3756,Z820,Z820⟩,⟨(R (R Z1497 u95 95) u125 125),Z4045,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2019⟩,⟨⟨Z405,(R (R Z2697 u84 84) u114 114),Z405,Z405⟩,⟨(R Z1075 u81 81),Z3925,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z4073,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,(R u98 Z2160 98)⟩,⟨⟨(R Z559 u79 79),(R (R Z2907 u119 119) u128 128),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u86 Z1212 86),(R Z3969 u79 79),(R u86 Z1212 86),(R u86 Z1212 86)⟩,(R u34 (R Z1729 u2 2) 34),Z2269⟩,⟨⟨Z780,(R u126 Z3003 126),Z780,Z780⟩,⟨(R (R Z1389 u95 95) u123 123),Z4023,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,Z1866,(R u127 (R u111 Z2416 111) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z2458 u47 47) u64 64) u176 176),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z786,(R (R (R Z3096 u59 59) u64 64) u188 188),Z786,Z786⟩,⟨Z1426,Z4029,Z1426,Z1426⟩,(R u98 Z1936 98)⟩,⟨⟨(R u65 Z238 65),(R (R Z2641 u119 119) u123 123),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z3901,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u86 Z1534 86),(R Z4055 u109 109),(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2047⟩,⟨⟨(R u65 Z450 65),(R (R Z2748 u119 119) u125 125),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R Z3940 u79 79),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1644,Z4110,Z1644,Z1644⟩,Z2223⟩,⟨⟨Z634,Z2946,Z634,Z634⟩,⟨Z1228,(R Z3976 u79 79),Z1228,Z1228⟩,Z1763,(R (R (R Z2300 u47 47) u61 61) u173 173)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u111 Z2468 111),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z793,(R u126 Z3220 126),Z793,Z793⟩,⟨(R (R Z1446 u84 84) u90 90),Z4034,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R (R (R Z1982 u47 47) u55 55) u167 167)⟩,⟨⟨Z329,Z2647,Z329,Z329⟩,⟨(R (R Z967 u81 81) u84 84),Z3909,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u126 (R u86 Z1541 86) 126),Z4061,(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,Z2064⟩,⟨⟨Z522,(R u126 (R u86 Z2788 86) 126),Z522,Z522⟩,⟨(R (R Z1177 u95 95) u119 119),Z3946,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1656 u95 95) u128 128),Z4139,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,Z2231⟩,⟨⟨Z701,(R (R Z2960 u123 123) u125 125),Z701,Z701⟩,⟨Z1277,Z3981,Z1277,Z1277⟩,(R u98 Z1826 98),(R u126 Z2367 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2513,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z815,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z815,Z815⟩,⟨(R Z1494 u95 95),Z4039,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u111 Z1993 111)⟩,⟨⟨Z345,Z2681,Z345,Z345⟩,⟨(R u86 Z1058 86),Z3922,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z4068,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,(R u98 Z2148 98)⟩,⟨⟨Z548,(R (R (R Z2880 u55 55) u64 64) u184 184),Z548,Z548⟩,⟨Z1182,(R Z3965 u79 79),Z1182,Z1182⟩,(R u98 (R u65 Z1692 65) 98),Z2257⟩,⟨⟨Z777,(R u126 Z2992 126),Z777,Z777⟩,⟨Z1370,Z4020,Z1370,Z1370⟩,(R u98 Z1837 98),(R u126 Z2375 126)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z2539 u81 81) u114 114),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z822,Z3773,Z822,Z822⟩,⟨(R (R Z1499 u95 95) u125 125),Z4050,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2020⟩,⟨⟨(R u65 Z443 65),(R (R Z2699 u84 84) u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z3929,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z4074,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,Z2170⟩,⟨⟨(R Z560 u79 79),(R (R Z2909 u119 119) u128 128),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1216,(R Z3970 u79 79),Z1216,Z1216⟩,(R u98 Z1735 98),Z2272⟩,⟨⟨Z781,(R (R Z3015 u90 90) u114 114),Z781,Z781⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z4024 u109 109),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,Z1881,(R u127 (R u111 Z2425 111) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z2459 u47 47) u64 64) u176 176),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z787,Z3113,Z787,Z787⟩,⟨Z1427,Z4030,Z1427,Z1427⟩,(R u98 Z1942 98)⟩,⟨⟨(R u65 Z239 65),(R (R Z2642 u119 119) u123 123),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z960,Z3902,Z960,Z960⟩,⟨(R u126 (R u86 Z1535 86) 126),Z4056,(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,Z2051⟩,⟨⟨Z512,(R (R Z2750 u119 119) u125 125),Z512,Z512⟩,⟨(R u86 (R u82 Z1119 82) 86),Z3943,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1649,Z4115,Z1649,Z1649⟩,Z2226⟩,⟨⟨Z650,Z2947,Z650,Z650⟩,⟨Z1235,(R Z3977 u79 79),Z1235,Z1235⟩,Z1780,(R (R (R Z2302 u47 47) u61 61) u173 173)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u111 Z2470 111),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z795,(R u126 Z3222 126),Z795,Z795⟩,⟨Z1447,Z4035,Z1447,Z1447⟩,(R (R (R Z1983 u47 47) u55 55) u167 167)⟩,⟨⟨Z332,Z2652,Z332,Z332⟩,⟨(R u86 Z1051 86),Z3914,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u126 Z1542 126),Z4063,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2076⟩,⟨⟨Z531,(R u126 Z2793 126),Z531,Z531⟩,⟨(R (R Z1179 u95 95) u119 119),Z3952,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1657 u95 95) u128 128),Z4163,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,Z2233⟩,⟨⟨Z706,(R (R Z2961 u123 123) u125 125),Z706,Z706⟩,⟨Z1280,Z4017,Z1280,Z1280⟩,(R u98 Z1827 98),(R u126 Z2369 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2525,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z817,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z817,Z817⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z4040 u109 109),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u111 Z2002 111)⟩,⟨⟨(R Z348 u79 79),Z2690,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1063,Z3923,Z1063,Z1063⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z4069 u109 109),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,(R u98 Z2151 98)⟩,⟨⟨Z554,(R (R (R Z2884 u55 55) u64 64) u184 184),Z554,Z554⟩,⟨(R u86 Z1210 86),(R Z3966 u79 79),(R u86 Z1210 86),(R u86 Z1210 86)⟩,(R u98 (R u65 Z1694 65) 98),Z2261⟩,⟨⟨Z778,Z2994,Z778,Z778⟩,⟨Z1375,Z4021,Z1375,Z1375⟩,Z1850,(R Z2377 u109 109)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u34 (R u18 Z2551 18) 34),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z823,Z3895,Z823,Z823⟩,⟨(R u86 Z1528 86),Z4052,(R u86 Z1528 86),(R u86 Z1528 86)⟩,Z2021⟩,⟨⟨(R u65 Z446 65),Z2700,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z3931,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z4075,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,(R (R (R Z2193 u47 47) u59 59) u171 171)⟩,⟨⟨Z618,(R (R Z2910 u119 119) u128 128),Z618,Z618⟩,⟨Z1217,(R (R Z3971 u79 79) u109 109),Z1217,Z1217⟩,(R u98 Z1736 98),Z2274⟩,⟨⟨Z782,(R (R (R Z3092 u59 59) u64 64) u188 188),Z782,Z782⟩,⟨(R (R Z1392 u95 95) u123 123),Z4025,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R Z1900 u109 109),(R u111 (R (R Z2430 u79 79) u109 109) 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z2460 u47 47) u64 64) u176 176),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z789,(R (R Z3120 u123 123) u128 128),Z789,Z789⟩,⟨Z1430,Z4031,Z1430,Z1430⟩,(R u98 Z1948 98)⟩,⟨⟨Z300,(R (R Z2645 u119 119) u123 123),Z300,Z300⟩,⟨Z961,Z3903,Z961,Z961⟩,⟨(R u126 Z1536 126),Z4059,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2054⟩,⟨⟨Z518,(R (R Z2752 u119 119) u125 125),Z518,Z518⟩,⟨(R u86 (R u82 Z1120 82) 86),Z3944,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z1654 u95 95) u128 128),Z4122,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,Z2229⟩,⟨⟨Z652,Z2948,Z652,Z652⟩,⟨Z1273,(R Z3978 u79 79),Z1273,Z1273⟩,Z1795,Z2329⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2488,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z796,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z796,Z796⟩,⟨Z1478,Z4037,Z1478,Z1478⟩,(R (R (R Z1984 u47 47) u55 55) u167 167)⟩,⟨⟨Z336,Z2678,Z336,Z336⟩,⟨(R u86 Z1053 86),Z3918,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z4066,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,Z2106⟩,⟨⟨Z541,(R u126 (R u86 Z2794 86) 126),Z541,Z541⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z3963 u79 79),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,(R u34 (R u1 Z1669 1) 34),Z2242⟩,⟨⟨Z713,(R (R Z2964 u123 123) u125 125),Z713,Z713⟩,⟨Z1341,Z4018,Z1341,Z1341⟩,(R u98 Z1828 98),(R u126 Z2371 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2537 u81 81) u114 114),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z819,Z3639,Z819,Z819⟩,⟨(R (R Z1496 u95 95) u125 125),Z4041,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2011⟩,⟨⟨Z388,(R (R Z2695 u84 84) u114 114),Z388,Z388⟩,⟨Z1064,Z3924,Z1064,Z1064⟩,⟨(R u63 (R u31 Z1566 31) 63),Z4070,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,(R u98 Z2154 98)⟩,⟨⟨Z558,(R (R Z2906 u119 119) u128 128),Z558,Z558⟩,⟨(R u86 Z1211 86),(R Z3968 u79 79),(R u86 Z1211 86),(R u86 Z1211 86)⟩,(R u98 (R u65 Z1695 65) 98),Z2266⟩,⟨⟨Z779,(R u126 Z2997 126),Z779,Z779⟩,⟨Z1381,Z4022,Z1381,Z1381⟩,Z1852,(R u127 (R u111 Z2414 111) 127)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z2615 u55 55) u59 59) u179 179),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z825 u79 79),(R Z3897 u79 79),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨Z1529,Z4053,Z1529,Z1529⟩,Z2031⟩,⟨⟨(R u65 Z447 65),(R (R (R Z2721 u55 55) u61 61) u181 181),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z3936,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z4076,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,(R (R (R Z2195 u47 47) u59 59) u171 171)⟩,⟨⟨Z622,Z2912,Z622,Z622⟩,⟨(R u86 Z1222 86),(R Z3972 u79 79),(R u86 Z1222 86),(R u86 Z1222 86)⟩,(R u98 Z1739 98),Z2275⟩,⟨⟨Z783,(R (R (R Z3093 u59 59) u64 64) u188 188),Z783,Z783⟩,⟨(R (R Z1393 u95 95) u123 123),Z4026,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z1905,Z2435⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1702069 ok1702069)
