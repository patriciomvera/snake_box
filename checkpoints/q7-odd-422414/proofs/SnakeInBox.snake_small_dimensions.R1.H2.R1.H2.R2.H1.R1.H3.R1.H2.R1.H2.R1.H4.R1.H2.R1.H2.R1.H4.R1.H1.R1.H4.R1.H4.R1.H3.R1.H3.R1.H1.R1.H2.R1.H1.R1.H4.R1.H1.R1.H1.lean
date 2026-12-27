import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2400117 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 32439284424723) (lf 136903762026649) (lf 3342675)) (node (lf 7674638247921714299016) (lf 136902151184537) (lf 15638257831) (lf 131951865233436)) (node (lf 14832345237) (lf 1876173) (lf 132507057856721) (lf 827450)) (node (lf 12416524425) (lf 62128917192783) (lf 8255332459) (lf 15436914790))) (node (node (lf 10134610055) (lf 12685058227) (lf 53332555702301) (lf 3187075)) (node (lf 30238247673875) (lf 35738221977629) (lf 136904835670185) (lf 1335392)) (node (lf 12953264273) (lf 7047028807) (lf 2007157) (lf 131954281152576)) (node (lf 12684992683) (lf 12470512450370236071954) (lf 139104597409980) (lf 131957099724906))) (node (node (lf 9597722763) (lf 101717107859607) (lf 436900847076180048) (lf 133050571571216)) (node (lf 118209782145171) (lf 4362592311) (lf 1941613) (lf 113261375242286)) (node (lf 1482925) (lf 12175328511995280900106) (lf 9298262528114529304756) (lf 16241279043)) (node (lf 97318524477583) (lf 14832836821) (lf 8658067569) (lf 97318524477583))) (node (node (lf 43433863553039) (lf 66524279136297) (lf 893029) (lf 131951596797976)) (node (lf 119309428007049) (lf 581699) (lf 1974507) (lf 117659958689846)) (node (lf 127005875364007) (lf 14832738445) (lf 4722911483303528562776) (lf 14362124374)) (node (lf 106114751783085) (lf 118211594469526) (lf 3178789) (lf 106114751783085)))) (node (node (node (lf 1597575) (lf 100617462112403) (lf 1117012018828214424) (lf 3260771)) (node (lf 12013707411) (lf 9150449853405299277976) (lf 127008828350631) (lf 11677319203)) (node (lf 1269903) (lf 47834058006599) (lf 4501537042520553046098) (lf 16107044922)) (node (lf 32438747504683) (lf 62128917192721) (lf 68727732084829) (lf 16108003440))) (node (node (lf 13355901063) (lf 12416622741) (lf 16980353229) (lf 10939924496)) (node (lf 47832446984199) (lf 68723570745373) (lf 9150666052578913616040) (lf 15704809578)) (node (lf 811043) (lf 15638012103) (lf 112434676543674628493180980) (lf 13825065027)) (node (lf 11879686285) (lf 16309215443) (lf 1056891) (lf 133057014022256))) (node (node (lf 13624270987) (lf 101167352135830) (lf 576514084792107088) (lf 10939990040)) (node (lf 118209782145159) (lf 4228309039) (lf 110016824881924623227781164) (lf 15369355310)) (node (lf 1368103) (lf 15772278987) (lf 8121147479) (lf 16912449603)) (node (lf 11745419407) (lf 1761367) (lf 8658034785) (lf 11745419407))) (node (node (lf 9731956871) (lf 106115288719541) (lf 1941733) (lf 10940022812)) (node (lf 32437539397643) (lf 1630403) (lf 1925351) (lf 126456051843126)) (node (lf 8486285992611741450374) (lf 423382350740144198) (lf 136905641238745) (lf 131955757547606)) (node (lf 132504104607919) (lf 66526963769431) (lf 3162419) (lf 132504104607919)))) (node (node (node (lf 1335443) (lf 1089971177462849698) (lf 14765670602) (lf 3342701)) (node (lf 12013756563) (lf 4501284810151336230938) (lf 66528037642343) (lf 1335354)) (node (lf 1286289) (lf 113812943986823) (lf 134706483716275) (lf 12885450816)) (node (lf 783720904639398026) (lf 132505178546321) (lf 4722929499901061333052) (lf 16644874360))) (node (node (lf 84122371432583) (lf 31339772796967) (lf 139103053652125) (lf 105562780467216)) (node (lf 10268893319) (lf 139101174472861) (lf 549498535348355114) (lf 16644333688)) (node (lf 1859747) (lf 14027399305) (lf 136905641320629) (lf 786499)) (node (lf 15906218125) (lf 8929188018558074372242) (lf 1007735) (lf 138554706460786))) (node (node (lf 7453250302387237781643) (lf 1515577) (lf 106994141352965631956762658) (lf 105563317338136)) (node (lf 396347555212066824) (lf 576496490592567352) (lf 139104127639725) (lf 133052584837166)) (node (lf 56628003266567) (lf 1679437) (lf 7986896951) (lf 15369617486)) (node (lf 62125695688749) (lf 4353854987594686316566) (lf 8657838145) (lf 62125695688749))) (node (node (lf 11745222795) (lf 106115288719513) (lf 65427854647335) (lf 105563585773596)) (node (lf 1286299) (lf 11953940565911115726914) (lf 1892527) (lf 136351656640566)) (node (lf 3825606697) (lf 114912858300559) (lf 136905574121688) (lf 827488)) (node (lf 106114751733905) (lf 53332287332377) (lf 3195205) (lf 106114751733905)))) (node (node (node (lf 2617368583) (lf 7852204085) (lf 1810525) (lf 3309941)) (node (lf 29139004497941) (lf 35738222026781) (lf 136904835915945) (lf 13825761358)) (node (lf 1581201) (lf 118211393151111) (lf 134156727894194) (lf 12885688384)) (node (lf 1053937981793255562) (lf 1080978823360086160) (lf 139104664527037) (lf 131956831289446))) (node (node (lf 900812294652559497) (lf 4353710855362368028694) (lf 6376054863) (lf 9664462864)) (node (lf 118207768879239) (lf 1135012671898681500) (lf 15906726059) (lf 11677417518)) (node (lf 1482915) (lf 8560262142083443769480) (lf 139104933028021) (lf 15704342595)) (node (lf 279249568330498086) (lf 14564368595) (lf 974911) (lf 279249568330498086))) (node (node (lf 918820095555379338) (lf 35737953558569) (lf 8929260084949279064226) (lf 10201333784)) (node (lf 119309428007061) (lf 12953559225) (lf 132507057627309) (lf 105565330604086)) (node (lf 96218610196615) (lf 15906480331) (lf 113038991888536552793096246) (lf 133054732320846)) (node (lf 62126769446959) (lf 118211661586583) (lf 3326211) (lf 62126769446959))) (node (node (lf 13892968591) (lf 136901614297241) (lf 531481387455791142) (lf 10469769244)) (node (lf 1269899) (lf 1679561) (lf 16175177961) (lf 1597498)) (node (lf 15637749927) (lf 13893165199) (lf 1121530463204868280) (lf 16107044960)) (node (lf 8855234388183685070992) (lf 119311441764505) (lf 3211591) (lf 8855234388183685070992))))) (node (node (node (node (lf 1138823) (lf 63225878470707) (lf 136903761928345) (lf 3318163)) (node (lf 5570224147) (lf 136901614182553) (lf 128108608413863) (lf 133051376877596)) (node (lf 14832607389) (lf 1876181) (lf 1085497268139327664) (lf 1876026)) (node (lf 15637881001) (lf 53331750412305) (lf 8255332411) (lf 15704342629))) (node (node (lf 11208351879) (lf 12148170901) (lf 68725987057693) (lf 3219847)) (node (lf 30238247673863) (lf 35738221912093) (lf 9150666052579048063144) (lf 1876003)) (node (lf 105563586494608) (lf 5973352521) (lf 68727597867123) (lf 133053792796736)) (node (lf 11611234445) (lf 14430150867) (lf 139104597278908) (lf 133056611369066))) (node (node (lf 11476770955) (lf 100617327796375) (lf 576514084926357592) (lf 136349106503696)) (node (lf 12282159239) (lf 4362592303) (lf 68727060930667) (lf 117659421818926)) (node (lf 1876141) (lf 13893214411) (lf 9298276040562678857908) (lf 16241942642)) (node (lf 11879702695) (lf 16443449557) (lf 8658067553) (lf 11879702695))) (node (node (lf 9731956875) (lf 66524279136281) (lf 958565) (lf 133051108442136)) (node (lf 7969822186296669536392) (lf 614467) (lf 1974503) (lf 12214599734)) (node (lf 127005338427527) (lf 8707854109071898132620) (lf 4722911483303528562744) (lf 15369683030)) (node (lf 97318524526737) (lf 1777753) (lf 3309861) (lf 97318524526737)))) (node (node (node (lf 1204363) (lf 133602945179827) (lf 14832787659) (lf 3309923)) (node (lf 10403111059) (lf 67624059232307) (lf 15503777959) (lf 11678277678)) (node (lf 1237135) (lf 56630687948871) (lf 4501537042520553046066) (lf 16241279034)) (node (lf 58827831894059) (lf 114912858316945) (lf 68727732084797) (lf 16241279077))) (node (node (lf 13356032135) (lf 16443187381) (lf 14832738461) (lf 95667175669776)) (node (lf 10256777027746147745798) (lf 139101174472885) (lf 1925227) (lf 16107044899)) (node (lf 1368227) (lf 13490512009) (lf 112434676557187076642734132) (lf 13826023502)) (node (lf 15906250925) (lf 14430134419) (lf 1056887) (lf 136355548954736))) (node (node (lf 11476885643) (lf 828762948696850582) (lf 1859683) (lf 95667712540696)) (node (lf 7896026202252887867526) (lf 11732417495893935570990) (lf 139104396091627) (lf 126455514972206)) (node (lf 56628003282983) (lf 13893197963) (lf 8121147447) (lf 16913031292)) (node (lf 792729753094504590) (lf 4353854988144777773126) (lf 8658034753) (lf 792729753094504590))) (node (node (lf 113809185431687) (lf 101717107974297) (lf 2007269) (lf 95667980976156)) (node (lf 1270030489893355530) (lf 1663171) (lf 1925327) (lf 128655075131446)) (node (lf 8486322021408760414342) (lf 423382350740144142) (lf 136905641238713) (lf 133055269191766)) (node (lf 106114751766673) (lf 53332287348761) (lf 3162431) (lf 106114751766673)))) (node (node (node (lf 1597587) (lf 1089970077883973778) (lf 14765670554) (lf 3285391)) (node (lf 14161240211) (lf 4501284810151336165402) (lf 108807751488355205353373736) (lf 12885426211)) (node (lf 1581213) (lf 127008023060679) (lf 134706483585203) (lf 13087801408)) (node (lf 1053937981860438178) (lf 1080978823360118984) (lf 4722929499901061201980) (lf 16912449637))) (node (node (lf 110511187370119) (lf 65424633258023) (lf 1135028616360984732) (lf 13087408144)) (node (lf 12282175639) (lf 139100905971869) (lf 549497984988561450) (lf 16912449571)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 139104664576213) (lf 1597536)) (node (lf 8707709976289488486540) (lf 6241820755) (lf 1007711) (lf 138555109113976))) (node (node (lf 95117487743115) (lf 35737953558581) (lf 106994141370980030466244642) (lf 13087473688)) (node (lf 10268893333) (lf 576496490592567344) (lf 130307900154029) (lf 136351119769646)) (node (lf 56628540137479) (lf 6241755211) (lf 7986798679) (lf 126457662455886)) (node (lf 35737416622121) (lf 119311441748167) (lf 3162371) (lf 35737416622121))) (node (node (lf 13892706443) (lf 136902151184567) (lf 531481937547378758) (lf 13087506460)) (node (lf 10537361555) (lf 1646787) (lf 1695919) (lf 138550679928886)) (node (lf 11879653543) (lf 13893198023) (lf 136905574121656) (lf 1876064)) (node (lf 132504104607913) (lf 53332287234073) (lf 3260741) (lf 132504104607913)))) (node (node (node (lf 4764917767) (lf 7852236853) (lf 68725987057749) (lf 3342709)) (node (lf 954862087250813074) (lf 68723839311931) (lf 136905372803273) (lf 14362001443)) (node (lf 10537345169) (lf 127008023044231) (lf 134156727763122) (lf 15369502784)) (node (lf 1417261) (lf 1080978823225868432) (lf 139104664395965) (lf 133056342933606))) (node (node (lf 1138699) (lf 4353710854812276670486) (lf 1576312652513853518) (lf 126453501706256)) (node (lf 118209782161559) (lf 1135012671898615964) (lf 130307900334283) (lf 105564793733166)) (node (lf 1417385) (lf 1663051) (lf 139104664330421) (lf 15705071722)) (node (lf 279249568330498062) (lf 14832804051) (lf 778303) (lf 279249568330498062))) (node (node (lf 918828892453732493) (lf 35737953558553) (lf 1876069) (lf 15369175064)) (node (lf 12416393353) (lf 12953559217) (lf 139104127393965) (lf 12214362166)) (node (lf 100616656707719) (lf 14832771277) (lf 2039929) (lf 136353267253326)) (node (lf 62125695688721) (lf 118761685926086) (lf 3350935) (lf 62125695688721))) (node (node (lf 7600842263877932630150) (lf 136902151184565) (lf 15638257891) (lf 15369207836)) (node (lf 1286173) (lf 1745097) (lf 16175177937) (lf 13825065018)) (node (lf 12416589993) (lf 936862535504150670) (lf 8389615731) (lf 16241279072)) (node (lf 1466419) (lf 136903762043081) (lf 3162443) (lf 1466419))))) (node (node (node (node (lf 1204359) (lf 63225878437907) (lf 1117012018962530504) (lf 3342687)) (node (lf 3422773267) (lf 7084382990303170461848) (lf 15504007367) (lf 136349911810076)) (node (lf 8117414155484147122316) (lf 1026937276964864194) (lf 1990771) (lf 15435874362)) (node (lf 8560118009301034123400) (lf 62127843434513) (lf 8255266875) (lf 15705350250))) (node (node (lf 13355835527) (lf 16443154611) (lf 16980353237) (lf 83572547584016)) (node (lf 47832447000599) (lf 68723839311901) (lf 8855486620552901755048) (lf 15436374118)) (node (lf 319523) (lf 14027399367) (lf 64329148440629) (lf 136352327729216)) (node (lf 15906218155) (lf 133605092925651) (lf 139104060407996) (lf 136355146301546))) (node (node (lf 13624254603) (lf 828762948696850582) (lf 576514084926357584) (lf 138548129792016)) (node (lf 14429642887) (lf 4228341815) (lf 68727060930637) (lf 11677728814)) (node (lf 1876149) (lf 15772262603) (lf 8121147507) (lf 16643981379)) (node (lf 11879702671) (lf 16443482325) (lf 8658067521) (lf 11879702671))) (node (node (lf 96216999387275) (lf 66524816023577) (lf 1876195) (lf 136349643374616)) (node (lf 1269787) (lf 680003) (lf 1974479) (lf 12214640694)) (node (lf 127005875298439) (lf 1695823) (lf 4722911483303528431672) (lf 126458199326806)) (node (lf 106114751783081) (lf 53332287348821) (lf 3326245) (lf 106114751783081)))) (node (node (node (lf 1335435) (lf 133602945163411) (lf 14832787611) (lf 3342691)) (node (lf 12013723795) (lf 67624059232299) (lf 1044962122311188646) (lf 12215148598)) (node (lf 10335993998) (lf 98530627489893313900199942) (lf 4501537042520552914994) (lf 16643981370)) (node (lf 96218878664843) (lf 114912858284177) (lf 68727329366109) (lf 16242221170))) (node (node (lf 7305658333200028598407) (lf 16443220149) (lf 16980353181) (lf 100065222246416)) (node (lf 10268893331) (lf 106115557073053) (lf 549498535348551754) (lf 16107462768)) (node (lf 1400995) (lf 14564335817) (lf 139104933028083) (lf 14362001475)) (node (lf 12684992653) (lf 133605092909203) (lf 1056863) (lf 138554572243056))) (node (node (lf 13624369291) (lf 101167352037526) (lf 63229100089443) (lf 100065759117336)) (node (lf 1253401) (lf 1581121) (lf 132507057873101) (lf 128654538260526)) (node (lf 30239724199943) (lf 15772246155) (lf 7986896999) (lf 117661569302606)) (node (lf 1450033) (lf 4353854988144777773078) (lf 8657969249) (lf 1450033))) (node (node (lf 11745239183) (lf 136901614297269) (lf 1892455) (lf 100066027552796)) (node (lf 10537361555) (lf 1728707) (lf 1925295) (lf 131953610063926)) (node (lf 8486322024707295297670) (lf 423382350740111374) (lf 136905641107641) (lf 136353804124246)) (node (lf 132504104607917) (lf 66526426882073) (lf 3350935) (lf 132504104607917)))) (node (node (node (lf 873787397950750854) (lf 3825639475) (lf 14765605018) (lf 3178869)) (node (lf 14161436819) (lf 4501284809600976371738) (lf 136905372803303) (lf 12886237248)) (node (lf 1253521) (lf 118210990497927) (lf 133605898215603) (lf 113262583201856)) (node (lf 8633859947400709554314) (lf 941365585509941392) (lf 4722929499900524331068) (lf 16913309820))) (node (node (lf 900812294115631238) (lf 4353710855362368127014) (lf 6510338135) (lf 113259361976336)) (node (lf 14429659287) (lf 139100905906333) (lf 15906726115) (lf 16912769148)) (node (lf 1384611) (lf 14564270217) (lf 139104664576181) (lf 1876163)) (node (lf 1433647) (lf 7852433491) (lf 1007679) (lf 1433647))) (node (node (lf 112711552868493) (lf 31339772813337) (lf 133606435250403) (lf 113259898847256)) (node (lf 12416393367) (lf 576496490592534576) (lf 139104396091597) (lf 138550143057966)) (node (lf 88859811120682653817520134) (lf 14027432139) (lf 7986798647) (lf 128656685744206)) (node (lf 26941189333009) (lf 119311441748119) (lf 3187075) (lf 26941189333009))) (node (node (lf 11745222791) (lf 101717107875993) (lf 531481937547378726) (lf 113260167282716)) (node (lf 10537361547) (lf 1679555) (lf 1080992568866095278) (lf 12885426234)) (node (lf 12416524455) (lf 113813078204559) (lf 136905573990584) (lf 15435874400)) (node (lf 132503030800529) (lf 66526963769369) (lf 3293509) (lf 132503030800529)))) (node (node (node (lf 11208302727) (lf 4279914871868140961812) (lf 53332555767837) (lf 3277175)) (node (lf 954862087519248530) (lf 33539064504349) (lf 136905372803241) (lf 14362632278)) (node (lf 12953297049) (lf 8486430125394151096454) (lf 1099011914909499570) (lf 126456722931776)) (node (lf 4094042157) (lf 1728595) (lf 139104127525053) (lf 136354877866086))) (node (node (lf 5033287691) (lf 101717107957927) (lf 53332555800657) (lf 128652524994576)) (node (lf 12282159251) (lf 1135011022027194524) (lf 15772442827) (lf 11677491246)) (node (lf 1482921) (lf 58829174317131) (lf 9298276040563618513076) (lf 16107044931)) (node (lf 279249568330465294) (lf 16443416787) (lf 576527830432333886) (lf 279249568330465294))) (node (node (lf 1171471) (lf 66524816023607) (lf 827491) (lf 126454038577176)) (node (lf 14563877001) (lf 12953526449) (lf 8855504637150434525356) (lf 13087719478)) (node (lf 127005875314855) (lf 15906513101) (lf 66528440164409) (lf 138552290541646)) (node (lf 35737416572945) (lf 118761685926038) (lf 3162391) (lf 35737416572945))) (node (node (lf 360314359609671688) (lf 136901614280857) (lf 128108608643271) (lf 126454307012636)) (node (lf 10537361557) (lf 1876169) (lf 16175177905) (lf 14362001466)) (node (lf 11879653513) (lf 1712209) (lf 8389615723) (lf 16643981408)) (node (lf 32439284441139) (lf 119311441666201) (lf 3162451) (lf 32439284441139))))) (node (node (node (node (lf 1335431) (lf 92487031301390908245950482) (lf 977398781112287384) (lf 3162467)) (node (lf 5570453523) (lf 9150449853405433594024) (lf 15504007335) (lf 138548935098396)) (node (lf 1269911) (lf 1630279) (lf 64329148424243) (lf 15704342586)) (node (lf 1400875) (lf 62128917192781) (lf 2072701) (lf 16107044965))) (node (node (lf 11208417415) (lf 12685090997) (lf 14832803997) (lf 85771570872336)) (node (lf 47832446984211) (lf 68723570810909) (lf 9150634525732254580904) (lf 15704342563)) (node (lf 417827) (lf 14564270279) (lf 112434528969722038816768052) (lf 138551351017536)) (node (lf 12685025453) (lf 16309199059) (lf 1139544861982818492) (lf 138554169589866))) (node (node (lf 11476787339) (lf 101167352135846) (lf 576514084926324816) (lf 85772107743256)) (node (lf 14429905047) (lf 4228341807) (lf 68727060930605) (lf 11677769774)) (node (lf 1026919682631073954) (lf 13758980235) (lf 8121147495) (lf 16644595832)) (node (lf 11745452199) (lf 16443416725) (lf 8658034801) (lf 11745452199))) (node (node (lf 113809185431691) (lf 66524279021593) (lf 1908965) (lf 138548666662936)) (node (lf 32437539397651) (lf 811075) (lf 1974447) (lf 15369420854)) (node (lf 8486322024707362447522) (lf 52232104501263) (lf 4722911483302723125304) (lf 128657222615126)) (node (lf 106114751783057) (lf 53332287348809) (lf 3326247) (lf 106114751783057)))) (node (node (node (lf 1597579) (lf 819754100241744018) (lf 14161633435) (lf 3342697)) (node (lf 14161207443) (lf 4501284810151336230954) (lf 1908841) (lf 475171)) (node (lf 1286297) (lf 118211393167559) (lf 4501537041969656250418) (lf 16912449594)) (node (lf 129204227498123) (lf 132505178579089) (lf 4722929499901061333084) (lf 16643981413))) (node (node (lf 40133852274697) (lf 1499191) (lf 139103053717661) (lf 9664151568)) (node (lf 100615582834835) (lf 139101174472877) (lf 549498535348551722) (lf 16241680498)) (node (lf 1466531) (lf 15638077641) (lf 136905641320661) (lf 14362894422)) (node (lf 15906349229) (lf 16309182611) (lf 1056831) (lf 136355683172466))) (node (node (lf 13624500363) (lf 100617260679318) (lf 106993846205060452603936802) (lf 10201022488)) (node (lf 48932092846089) (lf 4722659250934311747632) (lf 139104127639757) (lf 131953073193006)) (node (lf 56628540203047) (lf 8634004080183119200394) (lf 7986896983) (lf 13825212494)) (node (lf 35737416622125) (lf 4353854988144777674774) (lf 8657969217) (lf 35737416622125))) (node (node (lf 13892722831) (lf 106115288719529) (lf 56631493189671) (lf 10469457948)) (node (lf 10537361547) (lf 1859779) (lf 1892559) (lf 133053121708086)) (node (lf 3825541159) (lf 14027448523) (lf 136904835801273) (lf 138552827412566)) (node (lf 132503030833297) (lf 66526963769429) (lf 3178821) (lf 132503030833297)))) (node (node (node (lf 1543626759) (lf 7852171315) (lf 14094516378) (lf 3277173)) (node (lf 7748434236364146507923) (lf 1548349) (lf 136904835915977) (lf 1597603)) (node (lf 1581209) (lf 127008023109831) (lf 134156727894226) (lf 117660629778496)) (node (lf 1053936882281627786) (lf 1080978823360118928) (lf 139104664527069) (lf 128658296356966))) (node (node (lf 900812294652502150) (lf 4353710855362368126998) (lf 6510338127) (lf 117657408552976)) (node (lf 100615582834823) (lf 864795044384964764) (lf 15906726091) (lf 100067235512366)) (node (lf 1417379) (lf 15638012041) (lf 139104933028053) (lf 15436636262)) (node (lf 26941189349415) (lf 7852466261) (lf 974943) (lf 26941189349415))) (node (node (lf 112711552966797) (lf 66524279136309) (lf 8634112179769926238370) (lf 117657945423896)) (node (lf 14563877015) (lf 576496490458316848) (lf 139104396091565) (lf 12214288438)) (node (lf 100617059377319) (lf 14832738507) (lf 7986667575) (lf 131955220676686)) (node (lf 35737416622097) (lf 119311441649815) (lf 3293443) (lf 35737416622097))) (node (node (lf 13892706439) (lf 136901614297257) (lf 531481937547149350) (lf 117658213859356)) (node (lf 1269907) (lf 1745091) (lf 1974385) (lf 548922)) (node (lf 11342766217) (lf 13893197967) (lf 136904768684216) (lf 15704342624)) (node (lf 132504104607889) (lf 136903762043093) (lf 3342661) (lf 132504104607889)))) (node (node (node (lf 13355786375) (lf 12416622771) (lf 68725987057741) (lf 3342711)) (node (lf 1237015) (lf 68723570860061) (lf 132506789159081) (lf 786467)) (node (lf 12953297041) (lf 8486466154191170060422) (lf 133605831098546) (lf 128655746220096)) (node (lf 11879686315) (lf 12470386349580669698066) (lf 139104597410012) (lf 138553901154406))) (node (node (lf 5033385995) (lf 101717107957911) (lf 4722803383716721393744) (lf 131951059927056)) (node (lf 14429642899) (lf 4362592315) (lf 1062978719843958954) (lf 13087653934)) (node (lf 1876137) (lf 58829174300683) (lf 9150688575524852891828) (lf 16107724912)) (node (lf 279249018239107086) (lf 14295916693) (lf 8658067577) (lf 279249018239107086))) (node (node (lf 25839664226311) (lf 31339772715033) (lf 860261) (lf 128653061865496)) (node (lf 14564139161) (lf 106115490054320) (lf 9298226494919463764140) (lf 113261912113206)) (node (lf 100617059360903) (lf 15906611405) (lf 70926621122649) (lf 14362083414)) (node (lf 62126769446929) (lf 118761685827734) (lf 3293467) (lf 62126769446929))) (node (node (lf 14026940553) (lf 136902151184553) (lf 15638257863) (lf 128653330300956)) (node (lf 12684861595) (lf 1745101) (lf 16175145137) (lf 786490)) (node (lf 15637815465) (lf 53331750412361) (lf 8389615675) (lf 16912449632)) (node (lf 63225878454323) (lf 136903762043033) (lf 3277139) (lf 63225878454323))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b123dac3a907b5 0x1aea3dbc63903b6 0x18c23dcc1db03be 0x1eee3dc862b03b2) (w 0x1ef61c0843706d1 0x11ca3dfc32d0609 0x12443be47c18a8e 0xfd432e47c38eea)) (q (w 0x1de41fa86608f8b 0x1f143ba47c78f56 0xff418247c58f3a 0x12442a3856087fb) (w 0x1e641c4863a8f93 0x1f362a385bc8f97 0x1f3e160825d0469 0x91c3e8c14908e9))) (q (q (w 0x1f561a484108fa7 0xc123ebc2510491 0x6e23ecc38b071a 0x76416a47db829e) (w 0x1f7e14c86808fbb 0x1b5a3f0c389088d 0x1d923f1c2bf0582 0x1db23f2c5470a92)) (q (w 0x1f9e3f2879d0aa6 0x1fa636985490d85 0x1fae2a485570de1 0x1fac3b6854b0dc1) (w 0x151c2a586e88fd7 0x1bc42aa879c8fdb 0x62c0dd47ed8fda 0xb0c15f86b88fdf)))) (q (q (q (w 0x1fce1f484468fe3 0x81c2f086210bd1 0x31c08642078266 0x1fd611585428bd3) (w 0xf7a3fbc1d90371 0x11da3fcc325065a 0x159a3fdc5470922 0x151c2df87fd8922)) (q (w 0x200624583de8fff 0x1682401c21f041d 0xb42402c1a1034a 0x14b428d48078536) (w 0x1c3c15886f49013 0x1cbc34e80149017 0x1adc03c86de901b 0x204615f82d2901f))) (q (q (w 0x204e37a85d10dfd 0x5240ac5c50efd 0x5240bc6b50e96 0x5240cc7130d2a) (w 0x52350c6a10e66 0x1c52348c6f90d22 0xd0c20a481b8696 0xfe41fe481d8852)) (q (w 0x11ac15b85a087f3 0xff60a1814508d2 0x207e35080730e9d 0x208621b84390ebd) (w 0x208e3a780790d89 0x1c5a412c2510471 0x1b12413c719086a 0x1aea414c6c3086a))))) (q (q (q (q (w 0x52415c71509e6 0x1042416c0f701f2 0x167a417c2eb05da 0x52418c46908d6) (w 0x1db2346c6dd0d1a 0x20ce38b86e104ba 0x1bc241ac4290609 0x20de37186e107d2)) (q (w 0x1b8c38c825d0ef9 0x1d7c2a4877c9073 0x1b540f081469077 0x1b5241ec7950d6a) (w 0x51a41ec83d03ca 0xbc234ec7630d3a 0x11ac2d0483f8bde 0x1ad40a3484188d2))) (q (q (w 0x176c2f246b58f2a 0x14b42ba45db8266 0x119423585188bcb 0x1bfc21a86fc9087) (w 0x211e1d583dc908b 0xeac424c0731031 0x1c4360484b8e2a 0x4bc127484d80e6)) (q (w 0x1c4086484f8256 0x2126424871490a3 0x214e17482ed07c1 0x215639285450e45) (w 0x215e371854b0ef9 0x146242cc1e905bd 0x3dc00a485b8a5a 0x1b540f487ac90bb)))) (q (q (q (w 0x2186296857090bf 0x16fe2e185bf0ef9 0x218e2e385cd0ef9 0x219638c85c90e49) (w 0x21942e885cb0ef9 0x1b8c2e486f090cb 0xc7e174831e90cf 0x1a1a434c34b0821)) (q (w 0x16f2343c29b0532 0xa6433e486b8af6 0xa64385486d8e0a 0xa9436a486f8d06) (w 0x1afc00a48718cd6 0x213c00a48738d16 0x1a6400a484f90a6 0x88c04e46998e56))) (q (q (w 0x1dd42e4879c8447 0x1194235851690eb 0x10c415a810490ef 0x21ee095816890f3) (w 0x21f62a9854d0ed5 0x218c3bc85c90f55 0x119c235857290c7 0x1b0c1f486d290ff)) (q (w 0x220e29185649103 0xa4a442c0f10219 0x222614f88878316 0xa42445c3ed0ac9) (w 0x1a1c168488d8406 0x22460ba8166911f 0x1422449c3190059 0xfd42b24895873a)))))) (q (q (q (q (q (w 0x2266261858e912f 0x142a44dc3a30609 0xd6c219489d8406 0x22860e681ba913f) (w 0x228e06280bf0029 0xa4a452c5ad0ff9 0xa7c2ca48a7853e 0x22ae0c381be9153)) (q (w 0x16ec456c18b037d 0x22c62dd8234915f 0x42f086210ba5 0x52423c48b38266) (w 0x45c1318658916b 0x20e6117877d1072 0x1c5445bc1170ca9 0x22ee08b86569173))) (q (q (w 0x174e2ea85d30001 0x175606180bd0029 0x165244bc263112d 0x14842c848bd8986) (w 0x23063ed8774917f 0x8e2461c0f70d41 0x16b440848c584c6 0x23261dd8432918f)) (q (w 0x232e2dd85ad100d 0x1992466c1cd05a9 0x12ca467c25b04ba 0x4ac0b348d1889a) (w 0x224c198803882cf 0xaf416f48d382ce 0x4f446bc1f311ab 0x62c36948d98276)))) (q (q (q (w 0x10dc3ac48db8e1a 0x10dc36f48dd8ef6 0x10dc3ad48df8dc6 0x10dc3bf48e18efa) (w 0x53c11c48e38eba 0x16cc101829491cb 0x53c0df48e78b76 0x23ae14f859291d3)) (q (w 0x1166098846508b1 0x23b63a784350e99 0xb52477c14f0379 0x53c11a48f184ba) (w 0x23d6290859e91e7 0x16b447bc29905a1 0x5f444948f98b76 0x80c11a417d82e6))) (q (q (w 0x148414b85a291f7 0x23fe0c388e691fb 0x6e2480c4cb0b3d 0x80c287490383b6) (w 0x241e3db81ba920b 0x20d2484c1db0375 0x2436208890b884a 0x1caa487c82d082d)) (q (w 0x23b2488c733086e 0x16ec47448219042 0x244e1e1853e91db 0x22ba48ac203046d) (w 0x8942d14917829e 0x246e48286fe9233 0x23d628484c111e9 0x242a48ec09f0471))))) (q (q (q (q (w 0x62c473491f861e 0x167c116853e91cf 0x10dc34c49218b4a 0xe7428749238d42) (w 0x20cc13188ba924b 0xef41d848bb845e 0x24a613782de924f 0x1122495c4c10b49)) (q (w 0x16ec0dd492d8712 0x1bec21b86fe925f 0x24ce1e285a49263 0x24d617582ed082d) (w 0x24de3ba84370ea5 0x97413184371171 0x24da45cc8e11072 0x18842fe4939922e))) (q (q (w 0x17ee31085fa8bfb 0x21ca42ec74710b9 0x1a4249dc07700f2 0x75c31f493d81ee) (w 0x24fe0da81d90d9e 0x22f2452c5b71149 0x14842b14941853e 0x24c07c88189287)) (q (w 0x1c524a2c411082a 0x62c0dc494789d6 0x252e3dd86f51293 0x1c9a4a6c7bb1291) (w 0xa5c14f84c10b4a 0x5b24a7c2930962 0x20624a8c4f309de 0xf824a9c0c10696)))) (q (q (q (w 0x5408683ab06ea 0x1c541a58953105a 0x1c6434a8713086e 0x103c0864953904e) (w 0x9c01583e112ab 0x254e41389530046 0x1c7c182838b1295 0x139427587f90e42)) (q (w 0x1c6c38985bb06f6 0x1aec01189530292 0xf7c1f083b902be 0x252e01388270056) (w 0x1c544abc4370e31 0x105a4a5c94b12b3 0x212c20b495b8752 0x1c4c425c82d021a))) (q (q (w 0x255c4a589530d2a 0x19c24a5c827018e 0x12442b14953853e 0x9c01583e092bb) (w 0x25861e0830492bf 0x1a54389895f121d 0xac1bd490f904e 0x1dc42449638046)) (q (w 0xe2c4a648498e2a 0x20ac18287210e3e 0x1fe427284f309d6 0x1c4c2dd802712c6) (w 0xe8c38a81490e36 0x209c4878719086e 0x10dc38a89510dea 0x243e4a586950e32))))))) (q (q (q (q (q (q (w 0x1c924a6c0f70219 0x254629085230ae2 0x1c842bb87fb0e49 0xc9c19484e702ea) (w 0x1c7418e816d02d6 0x1a54389848b06e6 0xc1c487894b0292 0x2fc1f0416d8056)) (q (w 0x540b688270756 0x206a0b6c7130d2a 0x5b438c848b886e 0x2554487416d921e) (w 0x5b44af80270046 0x16cc4a7416d904e 0x16cc45347fb8b76 0xf84413481b8b76))) (q (q (w 0xdcc1a7490f881e 0x1fea1b9c04d0e26 0x1c7c487837306ae 0x19c437a80e50676) (w 0x1fee1a4895886e7 0x13438984f3069d 0x69c15b490f8ff6 0x167c2d2822d0396)) (q (w 0x1aec487835706b2 0x5b41b981870316 0xdce37a87fb0e3e 0x2562443c8870d75) (w 0x243c443494b8686 0xdcc393829f1296 0x3942dd85b30ce2 0xdce37a87fb0e3e)))) (q (q (q (w 0xdca3fdc31907c1 0x23121b9c10d01e2 0xdca443c5bb0b6e 0xeac424437386ee) (w 0x4ec144490f87c2 0xd5e1ab84129297 0x48a1b9c37312b1 0x3c4449838b01ba)) (q (w 0x1fe420a8945060a 0xeac38a884906f6 0xf841ef84370746 0x1c6c38988270e32) (w 0xc1206ec37302da 0xd6c1f087f90776 0x37606e871b0e26 0x1c5406e890f06f5))) (q (q (w 0x376413895706e6 0x15c42bb822b0a81 0x206e0c5881a82db 0x72a424c221056d) (w 0x1840dd490f8342 0x1a5418c884a929f 0x10dc38a83730e26 0x37641380dd0e32)) (q (w 0x1c921b9c0c51289 0x1c9c0b68951112e 0xcbc1c68123085a 0xeec1bd835b060a) (w 0x16dc2d683d907aa 0x1cc06386d90e36 0x256c39180b50ca2 0x228c245837301f2))))) (q (q (q (q (w 0x10dc38a86950e26 0x3e420b80dd0e32 0x1c4c38c88a30916 0x11d206ec0dd0d2a) (w 0x122e2478373829e 0x1a562ba8251046d 0x221a425c8f50959 0x87c1424887829e)) (q (w 0x15d40c184a4912f 0x16dc23b48a38ae2 0x37606e882691eb 0x21ea413c5bb0fdd) (w 0x2516127824902ea 0x192632986490029 0x146c329c5210ac9 0x13c4276845692a3))) (q (q (w 0x7f410088b292ab 0x16dc248837292af 0x2566072829286e7 0x5b209ac1350029) (w 0x91a4b2c57108d6 0x5a609e826902d2 0x1b824b3c3ed1149 0xf0c2cf4969849e)) (q (w 0x1b0421c86c292d7 0x25be296859e92db 0x8ea4b8c14f0475 0x25ce0a785b70b76) (w 0x1dda22bc46508ad 0x1b124bac755086e 0x32a4bbc6c1086e 0x25e620b895b011e)))) (q (q (q (w 0x25ee2e185d10e4d 0x10524bec3a907b9 0x20424bfc429068a 0xfac22149818532) (w 0x15d24c1c5b30b52 0xf724c2c5710306 0x1ea24c3c3e1064e 0x105a4c4c5830752)) (q (w 0x824124435786ae 0x1044026834e9317 0x144c29f498d8826 0x172c168498f844a) (w 0x137e1af84de9323 0x15824c9c5cf0b79 0xe041b549958a42 0x15f426184ac932f))) (q (q (w 0x7c19580369333 0xfd42b3499b8302 0xbac44d499d8922 0x268618b83e0933f) (w 0xf3a4d1c0a5079d 0xe0c1b549a5813e 0x26a61fa8442934f 0x111a4d5c48f08e5)) (q (w 0x106422149ad8706 0x26c618583ce935f 0x9324d9c4230885 0xbc24dac15b04ea) (w 0x15fc2de45f78bee 0x26e63e486ce936f 0x1ff24ddc0730219 0x12d428b49bd8a8e)))))) (q (q (q (q (q (w 0x270614f8290937f 0x20b24dcc9b90d95 0x26da416c6bf0d16 0xf724e1c6b9058a) (w 0x15d24e2c3db0052 0xf144df49c784f2 0x104a4dfc4b70822 0x7cc16f49c9935e)) (q (w 0x271418e83da9397 0x273e290858e939b 0x21ea4e8c3e3087d 0x274e1238249004e) (w 0x27561af83590821 0x1b2435f89bf060a 0x275e1c0843e937f 0x192a4ecc29b051d))) (q (q (w 0xc2c1e549db84f2 0x277e21a83ca93bb 0x182c2bb84531355 0x17d40a386030506) (w 0x228c32582f10a62 0xf8c1f383eb07ca 0x13ac360830b13be 0x1b1c34586890d7a)) (q (w 0xe7425585050d92 0x134c3658553137e 0x1b141d486c306a2 0x26fc1d38305099a) (w 0x1ae2266c6c90d7e 0x13ac360460b8afe 0x133444089dd1357 0xea43618553086a)))) (q (q (q (w 0x1b2c4df839d0d8a 0x181c31085ee899b 0x9bc12345ef85e2 0x277e0478248937f) (w 0x1462266c4e90999 0x1ada4f0c5310416 0x276e2ab83eb13b6 0x27324f1c4950ae1)) (q (w 0x25ba4e8c38113a2 0x25dc4e849e5935e 0x104420c84eb0d82 0x1b2435f8305068a) (w 0x1b124e8c6c50d9e 0x10d421f49e78b9a 0x182c2de49e98702 0x154c21a89c28c17))) (q (q (w 0x1b1435b86cb0d86 0x270e36789e713a2 0x1b544f5c90b12dd 0x133436486bf1386) (w 0x27b60bc84a49387 0x45c20349ef8aee 0x9cc12689ed0aee 0x3e43f885d50d76)) (q (w 0x1afc18283570d16 0x1b2c2a9860b0d92 0x279c4e886c3086a 0x175636289c30d9e) (w 0x13ac36289e90d81 0x25bc451841907c6 0x1b242ea86d50a5a 0x1b3c4f389d10d86))))) (q (q (q (q (w 0x17d417845d5899a 0xe042e3843e8beb 0x270e1a284108d17 0x27341f1868b0832) (w 0x1b1427586c112ee 0x1b3c36486bf060a 0x1f024e8c5d50da6 0x220434549e78616)) (q (w 0x13ac36286c112da 0x27441a284110832 0x1b3c36486bf060a 0xb422eac5d50da6) (w 0x171c2b0468b84ca 0x17524b6c4910a8e 0xf0420845d589c2 0x138425e88a313a3))) (q (q (w 0x27c618587bc93d3 0x14bc28b86c913d1 0xc2c23949e98baa 0x27d627086ce93e7) (w 0x1b0c18589f78f7a 0xcec1a486c1139a 0xf0c36586bf0822 0x27e636285d5078a)) (q (w 0xf0428b84bd0821 0x1ae22eac9f90baa 0x12444f349fb858a 0x1b044e686cf0d86) (w 0x1b2c35f84eb09c2 0x145c22589e90da6 0x1b122eac5d513f2 0x106422249e78b92)))) (q (q (q (w 0x27e60fd828e93d3 0x10424fec881088d 0x13a42ea49ff86b6 0x280618b83da8bab) (w 0x2772501c5c10b79 0x26e43694a058aa6 0x281e183836c9373 0x15d2504c25b05a9)) (q (w 0xbbc22c4a0b84e6 0x88e044822288b3 0x84a22bc13108ad 0x11ac29f4213825e) (w 0x150623585408a7f 0x64a0c8c12d0321 0x4b40cb4193825a 0x6560968194832f))) (q (q (w 0x5aa1d8c2ed0761 0xba418e416b8256 0x14f6235853c863b 0x83a108c12f0421) (w 0x11ac3fa420f825e 0x150e23585428feb 0x13720ccc12d0331 0xbac1a744dd88d2)) (q (w 0x128e23384a2869f 0x12a2252c4670949 0x119c25344a988ce 0x200e0978802894f) (w 0x224249dc0731275 0xbb449348918256 0x244e2358912924f 0x263a4aac13112a9)))))))) (q (q (q (q (q (q (q (w 0x118c294498f88d6 0xd0617183408a53 0x14aa22fc45f0925 0x118c293449388c6) (w 0x132623084c888c7 0xe7a1d0c2e50741 0x4940aa42e585ca 0xc36170830c82ab)) (q (w 0x113a1cfc12908a1 0x4a4229444f8252 0x114602b88788253 0x1f82229c0b71369) (w 0x22ec3b645278b9a 0x2176358885c8a57 0x1f22103c127040d 0x15fc44447c98b96))) (q (q (w 0x5a609c816890f3 0x110a444c435079d 0x10dc22348bb8ba2 0x28362e6843e936b) (w 0x2672435c5c510d5 0xfac4d1499d8b92 0x24b62e6892c9347 0x22ebc5d70001)) (q (w 0x178409940018bb2 0x4ce2f181328bb3 0xbc2165c5eb0595 0x17cc17845e18be2) (w 0x10ee302843a85e3 0x15622f1c61d0ab1 0x188430345598c3e 0x177631085dc8bd7)))) (q (q (q (w 0x1782165c6210595 0x184c30445e18c46 0xbc630982f08be3 0x175a2efc6030bbd) (w 0x180c2fa45d78c06 0x179e2f685e68be7 0x52000c5ed0001 0x4e400a412b8256)) (q (w 0x4c609880148273 0x52096c12d0029 0x4dc00a412f825e 0x17b63528014826f) (w 0x522fac6af0029 0x19a400a46038d5a 0x181e35880148c0b 0x52304c6a90029))) (q (q (w 0x1c0a340158c52 0x360068146800f 0x51a008c011028d 0xb9c1cf41478d2e) (w 0x113e173844e873f 0xe7a094c2e70251 0x1174227439f88ba 0x4a622e8128889f)) (q (w 0x255222ec2ef08ad 0xef44c7461388ca 0x4c617781308c3b 0x17b20a3c735028d) (w 0x1d0c2fa45ed8e6e 0x180e39f86028beb 0x181a302c6730c09 0x1cec30446078e8e))))) (q (q (q (q (w 0x5631980148c13 0x21e230fc54b0f9d 0x10dc4cb4621858e 0x18a62a3899c8c47) (w 0x2812319c5571345 0x9cc35b46698872 0x200a339c2c50d76 0x8c1274697847e)) (q (w 0x34003812e8d4b 0x1ab62b582de8d53 0x1abe002808f1289 0x2042358c5550b79) (w 0xd1c20a47358536 0x21e605283cc8f9f 0x255628c83bd0a3d 0x16f24c7c4ef0d81))) (q (q (w 0x6bc26e47e98fd2 0x138c36749978b46 0x440038872933b 0x2f412449a3801a) (w 0x21ca507c20d140b 0xdaa508c24702ca 0x16142de4a138676 0x21ca50bc6b9142b)) (q (w 0x91a50cc0c10192 0xc6c1f04a1b82e6 0x287e2268508943b 0x1b2413d827f1345) (w 0x1ae43f886729443 0x288e1de85a28ce7 0x1b2a512c5210a11 0x13bc3654a2789d2)))) (q (q (q (w 0x28ae1ce83ca9453 0x1b34516c5810b79 0x28c612882d4945f 0x104c045804d10e5) (w 0x28ce1ee89c50822 0x16f251ac5830b79 0x28e63658a378a9a 0x14dc51dc9970b3d)) (q (w 0x28fe29b859e947b 0x15d2517c4eb145d 0x1aea520c2510a42 0xa641694a4391ee) (w 0x1abe04a86ae948b 0x167c2d2822d0a7d 0x29262998516948f 0x11024d1c6c91345))) (q (q (w 0x275c3674a4b8706 0x293e05a83dc949b 0x10be21784310609 0x25aa218c5db0c21) (w 0x2d41ef46118782 0x14cc1d2851692d7 0x294e05d83de94a3 0x252ac5350a31)) (q (w 0xdb41b4803d002e 0xf3c04183a10c02 0xef452340838796 0x3c420943a18b3e) (w 0x142404382e48c03 0xf41a040878a16 0x287201ec36d06d2 0x104c41682e58192)))))) (q (q (q (q (q (w 0x1b2c35b86d10752 0x16f42a3854b0a8a 0xd063f484190da6 0x28ca3f4c30707bd) (w 0x3d42194a1d8752 0x138c3654a3392b6 0x16f41a08a4d0a8e 0xbec51943418da6)) (q (w 0xea42ea834d05f2 0x29360d081909467 0x226201dc03b0ba5 0x3d44ad48998a46) (w 0x296605d897c94af 0x152c2a286b70da2 0x22041fa864b0b7a 0xd06369834107c6))) (q (q (w 0x1b3252dc34d0829 0x160c35c4a5d89c2 0x29861a086d114bf 0x43420a805d1425) (w 0x28361c08a0c9427 0xe042234a638d9e 0x1b342c286b894cb 0x27da533c34109d2)) (q (w 0x161436684110676 0x299c365830b0d72 0x22044d783410d86 0x299c365830b1456) (w 0x220436183410b62 0x299e53286ce93ef 0x21ca534c31b07bd 0xf840458a6b818a)))) (q (q (q (w 0x161436685d5064e 0x104c208804d0d72 0xd0453083a9143a 0x161452e4a6193ee) (w 0xf7405a864a94bb 0xe0421f83e307ea 0x1b441d48a5d0d9e 0x111252ec4190b06)) (q (w 0x98c3144a6d8702 0x298452e86b894df 0xd064fb83410da6 0x10524fbc0910491) (w 0xec40058093069e 0x250c2d04a5d931a 0xd061a086c494c3 0x19ac538c4230889))) (q (q (w 0x10ac213830494e7 0x10ae0628a68884f 0x29d618a80c507bd 0x29de36884e91471) (w 0xf601e85fb107d 0x284a2fdc38113e9 0x9cc16f49f581e2 0x31c4fa8a7294f3)) (q (w 0x153c2a886c30d6e 0x138c36783810b7a 0x163425649f58daa 0x163643586d4895b) (w 0x18ac2c681190d75 0x14222c6c54d0706 0x10541ce833b095a 0x108c33580f10826))))) (q (q (q (q (w 0x12b42c68444895b 0x27d4365854d089a 0x1b1436886d50d9a 0x13542cf44ad94ee) (w 0xe74290898d0b1b 0x212a435c50f0a16 0x104c20a839d0676 0x4641288a429097)) (q (w 0x80c35b80c30492 0x19ac425882d0d72 0x113443581fb0222 0x18ac27186cb0a9a) (w 0x1afc1c083830d9e 0x84a435c6cd06ca 0x27d6127824d043e 0x3dc521c0c302ca))) (q (q (w 0x1adc0638a13105a 0x16f42a785510d86 0xc2c3614a138da2 0x524015847907be) (w 0x80c35b80c3049e 0x142a539c54d03f6 0x1ae4539829111fa 0x111c072882d07c6)) (q (w 0x1b2c2a6844d1096 0x1b34368886b1426 0x12b653b86c5095a 0x28e44f483811339) (w 0xc4c1fd83de90d7 0x1b4443584ac91fb 0x17450344ad8d8a 0x12b2435c10d07be)))) (q (q (q (w 0xc12256c6d114be 0x642503c3fb07ee 0x3245344a138096 0x106c1f2843e9473) (w 0x100c20083048837 0xf041ad87be8803 0x297e11389a28f7f 0x104a534c2810aed)) (q (w 0x9b42b94a7381e6 0x18cc35b4a778a72 0x268c14182770c96 0x29ee27484588c67) (w 0x29f617d832f02d9 0x15d253fc54d143d 0x8b42a04a8184da 0x2a1613b89a29507))) (q (q (w 0x1502543c2770aed 0x268a544c4a5027a 0x289a545c2b3056a 0x1752513c6c30aa6) (w 0x154c36183fb0752 0xd0425684e90d96 0x2a3e19483da951b 0x14c454045d58baa)) (q (w 0x17561d485d49503 0x1b2c50c85550d6d 0xea451984e907ba 0xebc28f4a19943a) (w 0x2a3450c8a269467 0x13344f54a19895a 0x1b2a266c6c90d7e 0x289a546c6c30aa6))))))) (q (q (q (q (q (q (w 0x125c5464a2787f6 0x133451385710baa 0xd042568a190a5a 0x13640f785028bab) (w 0x28660d785a289b3 0x145c367849508ad 0xf8c35f8569141a 0x145c2718456944f)) (q (w 0x7d426c89a2951b 0xdf41c185030c56 0x1b3c5468531087e 0x27541f18a27141a) (w 0x1afc3648341140e 0x25ba513c4ad0752 0x12545314a8d8852 0x26741f18a0c94c7))) (q (q (w 0x289c36185530d96 0x1802506c6c50baa 0x17bc1cf46018752 0xc261b489990612) (w 0x1b141c083e3088d 0x1b0c2a986cb133a 0x1b54211866b0c02 0x283420c86c5095a)) (q (w 0xea44ea8a06873f 0xf8c24a8a668bdf 0x29dc54285729333 0x154c35b86cb1332) (w 0x6bc2f786c30aae 0xe7c296896f0b46 0x1b2435f8a0d0832 0xe7e25686c50682)))) (q (q (q (w 0x1b3c28b84c3139d 0xca44e6849508fa 0x1b5436683650d7e 0x15c223ec3db0832) (w 0x130c50e8419139e 0xd6c18249cf8daa 0x147c11f86b6941b 0x138c36584570aaa)) (q (w 0x11f44e786cf0aee 0x1afc50e83a907ba 0x192a23ec6cd0b62 0x163c1f58521138e) (w 0x125436784c314c6 0xcec20c8410938f 0x1b1c4e3841f0612 0x106c25685050d7a))) (q (q (w 0xd0424a86cf0702 0xfac22343098d96 0x284220dc2790c96 0x34c124441f81ea) (w 0xa5c20f81050136 0x15d429085130b22 0x1064211866b00ae 0x126454089c71346)) (q (w 0x125c1d38305075e 0x130c20d86bf0d92 0xc2424a86cf0702 0x15e36584ad0682) (w 0xe042bb841b0681 0x154c2ab86b700ae 0xd04256847d0d86 0x26742d886cd0daa))))) (q (q (q (q (w 0x11f436185530d96 0x242a02bc341095a 0x1afc50e83a9151e 0x28644b7409b8d92) (w 0x2a0424b89a31216 0x155c2a986b70d96 0x15c44c2809b0d86 0x17541cf80570a5a)) (q (w 0xd0425686c90d7e 0x28ac28b40578d8a 0x26e36584570616 0x34e36a80570c15) (w 0x1afc50384cf13c9 0xd041f186c50d92 0x18ca082c4ad01a6 0x25bc2d184d1044e))) (q (q (w 0x1b2c185843f0832 0xccc2fd857309d2 0x1b1408286c3099a 0x34c1a0852d07c6) (w 0x17bc5464105895a 0x110c3624309940e 0x1aea20dc3e3073f 0x15cc1288a2105a2)) (q (w 0x168c14b81af1332 0x1b1420d841912de 0xd0425680d30a5a 0x41418486c30136) (w 0x1afc1f180d30a5a 0x15c1a084ad0d92 0x26e53686c480af 0x25ba082c4d70b41)))) (q (q (q (w 0xe9c485830509aa 0x138422b85170837 0x26c36784950936 0x14b42b886c90d7e) (w 0xd04256805701a6 0x168c0d78a5e8137 0x15d404d841912de 0x15c069852d130a)) (q (w 0x19aa02bc341095a 0x15c4d5409b8226 0xd060bf84a481a7 0x107e17d85371145) (w 0x142428782170925 0x11f629b8304842f 0x28a2256c4d10b41 0x133602b86c10a9a))) (q (q (w 0x17561e283bd0fa9 0x263a2f7c3eb10f1 0x28f418245fb80ae 0x242c51f83048c67) (w 0x263e1c4844490f3 0x15c36084cd145d 0x17842fc44cd8da2 0xabc15589a28bc3)) (q (w 0x81e10a82068bf3 0x8562f9861908c5 0xd0c205899712dd 0x24420944638a5a) (w 0x86c1db8214932f 0xeb406083dc842b 0xede29785168437 0x8542c74999874a)))))) (q (q (q (q (q (w 0x111419183870b2a 0x16c427586cd0986 0x1b3c28286bd0d8e 0x15c36086d50c16) (w 0x8561cf84cd0d8a 0x146435b823f07bd 0x228c22b85550652 0x276c36185fb0d96)) (q (w 0x15d436286c90d7e 0x133410a852d0ae2 0x34c369839f07c6 0x85606986cd142e) (w 0x1b2c35b831714a5 0x1b52191c5470a96 0xfd432583230c16 0x1b041f1855b1102))) (q (q (w 0x854362839f00ae 0x1ed448f8a1c8647 0x220419186c90d7e 0xe7c1f182150ab6) (w 0x133436280570d82 0xc8e1d683dc842b 0x85402b84e50d81 0xe1e110820e842b)) (q (w 0x21a1cfc57b146d 0xe7c51446bd889a 0x1b5436880570d82 0x19ac20c8600873f) (w 0x85436a839f0846 0xebc539439f8d8a 0x1b2c2a9860a8c03 0x1b541cf86c30bf6)))) (q (q (q (w 0x24c04589a0873f 0x247e290850c8c17 0x267617f84d5148d 0xa0e24c82830aed) (w 0x15ca4d5c35d0609 0x26e24e3c49904ee 0x13724dcc5210a5a 0x182c53549cf85fe)) (q (w 0x3141f0460b9342 0x1024048830f10e6 0x182c22b8a510a3e 0x104c3ea834307f2) (w 0xea4184841110d2 0x106436486bf143a 0x1b041cf84cd042a 0x149c315460b80ae))) (q (q (w 0xa040d782b68fab 0x192c2d18a8b04fa 0x14b44b789850aea 0x1b0c1f1888107d6) (w 0x1ae42c282909103 0x7ec26e881d01ca 0x168c28c8297035e 0x1b3402b86c10b3e)) (q (w 0x34c22b84e51372 0x133430585fb1102 0x15c36086bf073e 0x15e10a84190d8a) (w 0x16f2069c3f912d5 0x7ec12342158fce 0x115e29c8574873f 0xc142fc835f0b41))))) (q (q (q (q (w 0x1afc199849d0ad2 0x11f2266c3c10d92 0x17e42d285a309aa 0x1b2435f849b093a) (w 0x16841e2830488fb 0x127423e85f906b6 0x1b2435f832f0a02 0x17ee2cc82de8a03)) (q (w 0x13fc2fc86ad0b41 0x15ca305c49d09f2 0x7cc51089a30a72 0x17ec2b946ad83da) (w 0x140c35684d71442 0x11f623e85fb8d5a 0x1aec23e84cd0bf5 0x1b3c2e486d30ba2))) (q (q (w 0x11f62e186d50b9a 0x132c18283b91319 0xe7450f44cd89aa 0x148420886cb0d9a) (w 0xd5427184e10da2 0x133443c896f0b3e 0x1b5423e832d0f7e 0x17342e186d30d9e)) (q (w 0x16a436486bf0b92 0x11f636280570b56 0x1b142e684e50d9d 0x1b4a23ec47d00ae) (w 0x182c2fd44cd93ce 0x1aec36986cf0daa 0x17442e485cd0b86 0x1b122fdc0570d8a)))) (q (q (q (w 0x182e02b86d50b86 0x16942fc827f0aed 0x135c51085768bf3 0xf6a2fcc5010bf2) (w 0x1ab63688325112a 0x1ab436183eb0881 0x1b2c36686d1089a 0x138c27085210a5a)) (q (w 0x16a453485710c96 0x1064280837d0b56 0x174435d85f91216 0x1afc364860b08fa) (w 0x15c2e686cf0bf6 0x15e02b84cd0d8a 0x29c223ec1ab0b41 0xf0c2a044cd8712))) (q (q (w 0x111a2fcc5730a03 0x2f410945fb8b5e 0x164a305c247049a 0x16bc44145938846) (w 0x16bc2b346bf8b72 0x263c31548818b72 0x25ae2d784429107 0x15c2d781191105)) (q (w 0x26a441c6c50d9e 0x1b1436a88830846 0x9c047812a8137 0x26e618c83de9107) (w 0x105a4edc9af0829 0x22ea4f2c349075e 0x29c433649e78846 0xf841ba84169423))))))))) (q (q (q (q (q (q (q (q (w 0x2d43264a178756 0x288622386e2943b 0x2872513c0f10cd9 0x2876378883707ea) (w 0x289a514c3f50a4d 0x10d42234a278846 0x15f445e4a2b87d6 0x28be0ec82d2917b)) (q (w 0x28de0e781d30bb1 0x28f60e781d30265 0x1a3251ac54d1469 0x1c3738011001a) (w 0xf0c1dc8516947f 0x3dc056810c94a7 0x298e14b829294bf 0x26d2533c2210b45))) (q (q (w 0x10e40414a6b8706 0x28fe3738a3e94e7 0x1bb2508c1131421 0x24260c582c71212) (w 0xd3c1ba83710671 0x104c4858429082e 0x3840c0803886e3 0x60653185a481c3)) (q (w 0x12ba1bac5b30b76 0x1ac1bd4a638316 0x242c209406b8632 0x2a1622584b29503) (w 0x228a545c08b082d 0x22f20b6c16d1512 0x15c2544c29f0846 0x123c23a4a25944a)))) (q (q (q (w 0xf6c44183de951b 0x2a3e1e084129107 0x8da548c18b0965 0x6f2549c5b70b76) (w 0x1f7406e4a958b76 0x2a66512877c952f 0xc121aac3550729 0x2fc4a64a8f951e)) (q (w 0x19e40898718929b 0x2a7612d82d09537 0x4ba54fc5bb0b5a 0xeec5064aa1811a) (w 0x83a506c417082a 0x2a8e28f8517044a 0x48a552c44d08f1 0x372553c27905ba))) (q (q (w 0xa6454e4aa99412 0x2ab6193831c9557 0xeac557c3e107ba 0x1d408589231563) (w 0x13cc41084f100e2 0x15dc3e184769567 0x16dc0a4816b02ea 0x20e43e18a6088ef)) (q (w 0x7842bb84dd11c2 0x44c21982db05ba 0x13b427885b70b5a 0x2aa427984e70ef2) (w 0x13c23b81cb039a 0xbec19484170826 0xc741ec83d705f2 0x24dc2dd85ad060e))))) (q (q (q (q (w 0x1964273877909e2 0x43406388df016a 0x2acc4a6892301f2 0x246a23bc4f31042) (w 0x31c46f85b30b6e 0x11344108ab3021a 0x13c449b84ed12ea 0xf6c46e839d09e6)) (q (w 0x253449180f90f6a 0x11dc27988211566 0x238441c88a488ef 0xf8c1ea8357140e) (w 0x43406388df08ee 0x1ccc3b9892301f2 0x139c3bc84f1126e 0x13cc4108ab3129a))) (q (q (w 0x246e1d4851e88ef 0x29860fd82030ef6 0xea428b82250a3d 0x168c18a890a9553) (w 0x142c1ce852107c2 0x147a55ac44d0a1e 0x2ade1d48aa9041e 0x2ae62d985bb1381)) (q (w 0x69c16d8539056d 0x2754490859f0b4a 0x2434485834f05fe 0x72c18a8ab911c6) (w 0xc3b9895f07c2 0x2984078867901ca 0x4341178ab70dfe 0x2acc4a68477018a)))) (q (q (q (w 0x13b439986131042 0x2374226892509e6 0x16dc1178a61156e 0x24dc39986130b66) (w 0x2534276897509e2 0x13cc55988210dfe 0xb7447c80dc924b 0x57c12681cb04a2)) (q (w 0x19e437f892511be 0x11dc062810d01e2 0x24962798ab31042 0x15b418a80df0811) (w 0x145c1f083dd0786 0x93c12682130752 0x298414a4ab9818a 0x65c0a08ab911be))) (q (q (w 0x1bfc4928187038e 0xc062810d01ca 0x2084559894d08ee 0x1ccc279861309da) (w 0x1d7223bc5b30b76 0x16dc14b829f156a 0x1bec48887510b66 0x31408680f10cea)) (q (w 0x10dc03a84350e9a 0x2374101829108ee 0x13b455b893712ea 0x39437d861309e2) (w 0x1403a80c5021a 0x10dc3a685b30b76 0x8bc4888477086a 0xd5c50385748523)))))) (q (q (q (q (q (w 0x94445c839d0a42 0x16ec11b850f0a16 0x27c48885b30b6e 0x253434c80f9021a) (w 0x25d422682911566 0x1d34278893709da 0x11dc21b8751086a 0x11dc21b86fb0406)) (q (w 0x77c39a492591ba 0x2ad61938a8e94c3 0x2aee0058613156d 0x2fc1f08ab507b9) (w 0x1d441ab8abb1246 0xa4449283a9045e 0x10d421b874d1222 0x3dc491492588ee))) (q (q (w 0xd5c5474ab581f2 0xa4455a8924951f 0x24961fa892c8523 0x93c126821f1571) (w 0x43455a815f125b 0x24443098ab3129a 0x1d3414888df018e 0xa4623b8435086e)) (q (w 0xa4223bc1610499 0x16ec412429189e6 0x25243bb4ab38b6e 0x2af60c587769577) (w 0xf7a55fc4eb0eed 0x2b0618c87fb0772 0x2b0e2db85bb0471 0x230a562c33b0965)))) (q (q (q (w 0x2af437f48c381f2 0x80c12788de957b 0x24e44ba4ac783f6 0x84a49cc4e109c6) (w 0x2b26127824d04d2 0x1de449b87b711dd 0x1b142dd84e109d2 0x25c449b48ef8522)) (q (w 0x2b2e473897492e3 0x2b3632b80bf0c91 0x2b0a567c30708f1 0xc4c1824ad1829e) (w 0x13ac473860895a7 0x2adc2fa884f0d1a 0x20b40988691109e 0x20b607280f901ee))) (q (q (w 0x2a960a785b71549 0x5d456ac2130491 0x2b5e4fa887b027a 0x1c6256cc11901b9) (w 0x1b143db81d90232 0x1f6c3714adb8522 0x5440a588b295bb 0x54622584788297)) (q (w 0x20b608382911059 0x1b5a459ca1f0e15 0x16ec14981b9029e 0x62c4594adf8b66) (w 0x76c2d985b715be 0x1c1c44687a29167 0x2b7e2d985bb0dd6 0x1902570ca1f0da1))))) (q (q (q (q (w 0x2b7c57088b3143e 0x14842b682130492 0x167c4908297045a 0xc141c5835d0b4a) (w 0x13ac2d985b71062 0x45c08c80389167 0x5040b382bb1126 0x4ec46942bb827a)) (q (w 0xae415e81170232 0x223c06e42b98576 0x94406f840904e6 0x1fe42dd85ad0492) (w 0x223e0ec88108577 0x206c33d48938d0e 0xe2c18287850f2a 0x19ee2d688928717))) (q (q (w 0x27b410982250ae5 0x10244fa82bb04e6 0xb7a15dc7f9022e 0xae4469817d04fe) (w 0x37408b84090576 0xe2c1cd83010cf6 0x22cc27784e509d6 0x1034207837b0ff2)) (q (w 0x1fec1ce80f10752 0x14560831907be 0x3940838853105a 0x76c317417d8522) (w 0x1c3c21184488573 0xf8c2d6817d0cde 0xdec3fc88b306fa 0x3c41d4840d081e)))) (q (q (q (w 0xc641ef87fb073a 0x214c41680051582 0x5f614880e5020e 0x1b5435c8a890d99) (w 0x16b4459817d0cd6 0x1442980e50522 0x3c41ef839d1582 0x1fe4275840d0752)) (q (w 0xc643fd840f06f6 0x1e7a0bec107105a 0x62c1ae86210302 0x1c143cb867d060a) (w 0x16ec0be86cb0f02 0x214c07282910b66 0x13ac20680f11582 0x103c1bd87f909de))) (q (q (w 0x41c41683190ff6 0xdd431087ac82fb 0x1c24182818b06ba 0x1e243d086cf0d02) (w 0x13941bd87f902fa 0x3c4207840d09d6 0x2b0442980e50522 0x41c41683190ff6)) (q (w 0x206c39a8a9a82fb 0xa443628adb0b5a 0x1fe44d583748303 0x1dfc207840d06f6) (w 0x39437f818b0302 0x1b1418c87fb1582 0x1de427587770522 0x41c429877309ca))))))) (q (q (q (q (q (q (w 0x4340bec17d105a 0xaee45f85748303 0x131c15d83d5082d 0x97c12a85db0552) (w 0x31435086590696 0x20e40c080bf016a 0x5f42d985ad04a2 0x10ec3bf869f0ee2)) (q (w 0x2b0a0c0c3c906ca 0x53c0c0810d013e 0x19e414886c502fa 0x17a456886e28303) (w 0x27c14886c502fa 0x1c64089818084ab 0x2d432c825504b6 0x4340be85e90dc6))) (q (q (w 0x21fc3c8418182fa 0xb842f0830c84ab 0x23d423084c500be 0x1484247858f152a) (w 0xfcc1f885750aee 0x17e2d985ad07c6 0x53c56882510892 0x1ae212fc3890b5a)) (q (w 0x1b342618595053e 0x16cc2d6825f0577 0x97e27583650792 0x13ac12f81db0575) (w 0x27c14885b30b5a 0x3743dc8a0884bf 0x16ec2d6866b0226 0x1124412805e8577)))) (q (q (q (w 0x97c15d814f03b6 0x16dc2dd85ad0712 0x27c1b283c90522 0x12bc0c5862e80bf) (w 0x256c2618641089a 0x54275834b0c7a 0x764504425f8232 0x16b412f80dd0577)) (q (w 0x2a7a186c5b30b76 0x46408880dd10e2 0xa4402f830d0c56 0x193a02fc0c5017e) (w 0x16ec2d68a2f0536 0x94454685768633 0x1124568844d07c6 0x97c27583890cbe))) (q (q (w 0x256c331831901ba 0x2b34325834b029e 0x16cc2db85ad00be 0x2fc04f83c90522) (w 0x282202fc0c5016a 0x16ec2d6830d03b6 0x181408980dd10e6 0x108c20a834b0c92)) (q (w 0x604148805f0832 0x43406280b5017e 0x227c1bd405f82fa 0x97e20b83d90746) (w 0x105415d80dd0226 0x1b54333830d8696 0xa442dd85ad102e 0x43406280b5017e))))) (q (q (q (q (w 0xc34369438b82fa 0x16ec2d686070cca 0x31405a80bf0522 0xe2c02f817d021a) (w 0x97e12f8414861b 0xd2c43988870c91 0x27c148811304be 0x43406280b5017e)) (q (w 0x21ca21dc30d02fa 0xaec18c44618fba 0x1b3218cc5bb0b5a 0x106418c86d11132) (w 0x11841a5895b082a 0x10ec06e88cf09d6 0x3141c5805f061a 0x16b408680bf016a))) (q (q (w 0x5f414885b30b76 0xfd413287fe80bf 0xdec53e816c861b 0x105c1ea83d90746) (w 0x11b427b830d0de2 0x1bcc1a5895b0dce 0x374089825e861b 0x1a34326834b061a)) (q (w 0x60405f80b5018a 0x4340be85e900be 0x2894377405f82fa 0x60450e84488303) (w 0x11341bd837d065e 0x242c1ce83d507b2 0x105420b86ef0832 0x13ac1a586eb12b6)))) (q (q (q (w 0x43405f80c50d1a 0x16b436e86e70dc6 0x5f42f485b30b6e 0x80c386418180be) (w 0x97e44387af12e6 0x15da186c44d1449 0xcbc0a7825f1566 0xaec06e81190736)) (q (w 0x97e27b85bb0b5a 0xcbc51283730cc9 0x197c331890b089a 0x16cc2db825f0cb6) (w 0x1484356425f903a 0x18ac49286d30ae2 0x242c226832f071a 0x1b2432586d10d9a))) (q (q (w 0xa442d985b704be 0x97e20c80b5013e 0x221c226832f1531 0x19643bd87771216) (w 0x13ac12f87730d8a 0xe741ea83d906f6 0xd2c4ad8415082e 0x5f414885b30b6e)) (q (w 0x2d404f818100be 0x80c4b9405f801e 0x4c455b86910bea 0x2fc062805f10e6) (w 0x5f42f48291013e 0x17e0be810d0302 0x2a4a0c0c4ef0f01 0x15dc3ce425f8406)))))) (q (q (q (q (q (w 0x1e6a18cc25104c6 0x8942d0425f84be 0xc6412f870486e7 0xf641bd8a0d065e) (w 0xd2c4ad841707aa 0x17b439b86e90cba 0x27c05a80c509de 0x5f42f4810d129a)) (q (w 0x6e202fc05f0302 0x1f1c2244181839a 0xdf4506832f061a 0xe741ea83d906f6) (w 0x105420b87a90832 0x180c3d0834b12b6 0x13943bc87890f32 0x16cc2db85ad126a))) (q (q (w 0x2fc06284ef016a 0x4340be805f09d6 0x10dc3b9405f82fa 0xca41ef417d8ea2) (w 0x16b4522425f8666 0x19e437f830d8b76 0x23bc4ba431981e2 0x1842dd81bb0316)) (q (w 0x17c4bb874f0c72 0xc6c49b438b8522 0x25dc0a4814f005a 0xe2a1cdc29100be) (w 0x2b6c18c80dd0232 0x237218cc10d0dfe 0x24e44bb438b956e 0x25dc03086ff0522)))) (q (q (q (w 0x196221dc74f0522 0x46408a80dd1556 0x16ec2d6843b0c72 0x10ee07886790dfe) (w 0x1de2224c4e112e9 0x17c08683190876 0x11341b384788633 0x257c1d488dd115e)) (q (w 0xa444bb85b70292 0x25d422e892d06cf 0x1bfc271893709c2 0x274221dcab50e9e) (w 0x9cc2048461897a 0xc5406f845d01ba 0xf741728ab911f2 0xea4105825107c2))) (q (q (w 0x13164fa824f049a 0x168c263c9c111c5 0x7ec1098221044a 0x165637f85b30b76) (w 0x16ec2d68269152d 0x1786128829112ee 0x238232dc0610379 0x238a33dc251114a)) (q (w 0x374269859f1196 0x19ec1398a070ada 0x92412885e1000e 0x56c3bc817d0b2a) (w 0xac44183e3126e 0x5944af83a91222 0x25d2269c6ff098a 0x24dc20684d306ce))))) (q (q (q (q (w 0x10ec262816512be 0x1d3c33c831911be 0x3c455a80e50dfe 0xc6602f810d01f2) (w 0x238a1b3c29109e9 0x12e40d085a5114e 0xa442d985bb0322 0x12e621188a88877)) (q (w 0x299a269c5b30b5a 0x281c2f082490c3a 0x165626884cf000e 0x12fc26084d30eba) (w 0x220c0ad817d0876 0xd9c3ab89110056 0x5944af83a908b2 0x10ee21b86fb098a))) (q (q (w 0x134e0be89110b29 0x130426984b911c5 0xd9c21d8187097e 0x56c2d985ad0eae) (w 0x1164488802b1106 0x13140b2895f0752 0x12ba21dc4370df6 0x188447144b98b66)) (q (w 0x113425c84c106ea 0x10ec27089750316 0x103c20683a911ba 0x13140b2895f126e) (w 0x2ad4072829112ee 0x10dc33a86fb01f2 0x17c08680f10632 0xa44473897686eb)))) (q (q (q (w 0x10ee1d488dd0892 0x25d422e8aa50715 0xc1c18d893709c2 0xa444bb843b07c2) (w 0xe2e46f84370df6 0x10ee47088b91149 0x27541a288ff097d 0x237422c843b140e)) (q (w 0xf8c37d817d1222 0x2ada224c05f126e 0xd9c1cd844902a2 0xc1c18d801f126e) (w 0x1d5c2db83e107ba 0x2ad41ba88df0716 0xc6421b810d01ca 0x133c25f401f80be))) (q (q (w 0x4ec2b981910a82 0x22440b389ed027a 0x133c263415188b2 0xe20b3c5b30b76) (w 0x68c09d836300fe 0xb40b384bf0322 0x281c1ff83fb02a2 0x5f4488829107a6)) (q (w 0xe8c206840f01f2 0xe2c1b388dd0406 0x19d455a837511be 0xc6421b86fb01e2) (w 0xea422c810d01ca 0x12fa01cc05f003e 0x5b40b385a5149a 0xe41ef8315060a)))))))) (q (q (q (q (q (q (q (w 0xe8c206817d1222 0xea422c88dd0406 0x19d455a838b06ce 0x7c20780e501e2) (w 0x10dc37d837511be 0x17c08680f90632 0x22dc06e40398522 0x22e421d88f907ea)) (q (w 0x19d4236803911c2 0x2ad4078838b0eae 0xc6421b86fb01ca 0x17c1ba88df021a) (w 0x25dc2748aca8073 0x237401c89370522 0xdd446f801f0752 0x39418c84370df6))) (q (q (w 0x7e4a6805f021a 0x31c2d98a85156d 0xa444bb818b0676 0x41c20b834d12ea) (w 0x7c05f80c51246 0xf1434a403980be 0x16dc2dd8313060a 0x237c46e8203013e)) (q (w 0x281c1ed801f018e 0x25c402f891102fa 0xa444bb85b70b76 0x237c46e8203013e) (w 0x1fe02f801f018e 0x1fc0a8c8b9046d 0x16ec01c88dd0406 0x31c46f809f0b6e)))) (q (q (q (w 0x7c08383570826 0xe602f893100be 0xa3a03fc59b1505 0x6c402841678316) (w 0x16ec0a8416d834a 0x24c4101809f0b6e 0x31c46f83a911ba 0x54602f8039003e)) (q (w 0x16ec11b8a410a19 0x80c0a885b30b6e 0xf541d488dd1262 0x237c04f8039073a) (w 0x7e02f801f018e 0xe63bc84370ead 0x44c33a84370cf1 0x17e14d829f01ba))) (q (q (w 0x62c2d985bb051d 0x17e02f829112ee 0x7ec56380231289 0x7c085829100be) (w 0x17c47688de80bf 0x25dc00f805d0316 0x2ab202fc9370522 0x961f083dd004a)) (q (w 0x238c46e805f1261 0x10541af84be80bf 0x97c4b24151868a 0x25d40a88305140e) (w 0x4241d4845900be 0x214c01283a302fa 0x8d202fc01f0216 0x53c10181519172))))) (q (q (q (q (w 0xa444bb85b70b76 0x2b5c01189f48323 0x644455805e8363 0x24c40d888df029e) (w 0xa444bb805d0b76 0xea446e83ab126e 0x17e00f810b004a 0x53c2db85bb02a1)) (q (w 0x237c1018977126e 0x237414883ab0362 0x7c08580250752 0x16dc45841519262) (w 0x80c4bb8937029e 0xa441d581b111be 0x42c01283a911ba 0x15da0c8c931003e))) (q (q (w 0x214c1828a0704be 0x25fc48b89748633 0x5440c882510632 0x17449881b111be) (w 0x5f414889770212 0xea41d583a3126e 0x17c00f810b004a 0x546023819880bf)) (q (w 0x18d20c8c4e300bd 0x2a3a18cc639086e 0x214c1f083dd0626 0x6ec0c5893086cf) (w 0x1742dd84e912ea 0xa444bb81db00be 0x64401c80630632 0x13a44ba4375803e)))) (q (q (q (w 0x76c02e892f0316 0xeac49180690632 0x42c0be805f06ce 0xe400f83750212) (w 0x24c414889770322 0x17b448b86908073 0x213c49d868d0c12 0x17427584ef142e)) (q (w 0x1dc039810b0212 0x2b3a00fc01f0072 0xa444144039829e 0x13ac3b3405f803e) (w 0x105a0bec82700ef 0x16941e2852d0762 0x201400580f90696 0x6460c981990342))) (q (q (w 0xc6607b808f0219 0x5f60ed843502f9 0xdd6078842d0829 0x7c410817d1089) (w 0x2f4406417d80be 0x764186438b8186 0x37433b86fd00be 0x5f431b81190222)) (q (w 0x11720bec435003e 0x13bc410430d89de 0x2b6431b439b803e 0x1db221dc1db03b2) (w 0xb7c1398449924a 0x10cc02d82af0352 0x45c32b811306c2 0x7c21a81190c6e)))))) (q (q (q (q (q (w 0x644224405b8832 0x6444a0876e8323 0x16c028819302da 0x105c20a84190776) (w 0x16cc2d6838b0696 0x19dc42288210522 0x18dc08b86570226 0x43400f84350232)) (q (w 0x16e255817d00ba 0x1b841cd87db0ec9 0x21142dd818b00b6 0x17c00f84350876) (w 0x7c21a882100ee 0x5240a7896880b7 0x16ec14a81fb0372 0x1d940c584350b66))) (q (q (w 0x41c03b843509de 0x2114410805b01ca 0x7c02f84350876 0x3c44c0867680b7) (w 0x10d421d88450b5a 0x16c06e801f00be 0x6461c5810c80ef 0x1b820c9c8c701b9)) (q (w 0x195c1a581910576 0x19dc3b7810f06ea 0x1dc0c982990536 0x10ec422805b01ba) (w 0x16b421a817d00ba 0x17c00f88210b76 0x249c1bb831880b7 0x9943be84630b46)))) (q (q (q (w 0x13dc2dd85ad05aa 0xd2402d877f15b6 0x1964209801f1042 0x3c4087842d06ea) (w 0xa6414d86790efe 0x6e203bc29700b6 0x5b426e417d8292 0x105c30e816d8b42)) (q (w 0x2f440e812f0696 0x91c08581070186 0x20e4371817d049a 0x156c1f688a504a2) (w 0x1ccc27b805f0b76 0x45c32c875f15b6 0x2084277877509d6 0x5b20c8c05b003e))) (q (q (w 0x10541dd83b10a5a 0x2074097834b082e 0x42c08380c3017a 0x5b6275824d048e) (w 0x1684124852d0425 0x5040d580050186 0x5b40b981f910f6 0x13bc08c827305be)) (q (w 0x62c0c8877d15ba 0x13ac27787770eea 0x44c33c829f0efe 0x16ec14b807701ba) (w 0x13dc02f88210522 0x7c02d8adb0e66 0x16ec27788c080ef 0x7c4108adb00be))))) (q (q (q (q (w 0x13ac3bb818b00b6 0x16c00f805f1042 0x20420b6c05b0dc6 0x16b403b805b15b6) (w 0x20840c58abe8327 0x6a602d805f003e 0x16c56d892f00bd 0x6443be42958352)) (q (w 0x16c16c82730fea 0xb7c2cd82bc8323 0x91c43d813b02e6 0x7ec0b485190322) (w 0x374089816d0522 0x13bc22e81a90326 0xa3c00f882109d6 0x105420b83bb0762))) (q (q (w 0x16ec08380c3017a 0x6a40b680770b66 0x25640864169803e 0x1dc2d985bb02d2) (w 0x1de14a805d0352 0x6e41478149073d 0x91c0618aa082d3 0x16ec0be8191849a)) (q (w 0x16c56d873300be 0x1dc1a581a902da 0x1df202fc01f1042 0x17c128827312ce) (w 0x45c32c84ef0eea 0x1d7c410819301ba 0x16e0b6801f00b6 0x211202fc3bb0761)))) (q (q (q (w 0x1de202dc01f00b6 0x16c00f8769086a 0x1de0a7877480b7 0x16c00f84e51041) (w 0xc141d38a80803f 0x10945118a8080b7 0x235206ec93505f6 0x4f40b6c13b02e6)) (q (w 0x92412380c310f6 0x6a605288c48327 0x32148c329063d 0xc9c18f42958366) (w 0xd86226850a863f 0xdde26783870b41 0xc1419988030ae5 0x145c04a837705da))) (q (q (w 0xdde529852d0a32 0x2541bb8145041d 0xdde29685190a2e 0x2541bb88030ae9) (w 0xdde29685190a2e 0xdb21cdc5c1136d 0xe0431a439f8616 0x11262e68a648877)) (q (w 0x8ea03bc0770dc5 0x155c2f74463814a 0x13161d485168973 0x1c8a263c57f13b1) (w 0x17d2269c64103ce 0x14363c6800d000e 0x16560f281e1000d 0x16b60f281e10d51))))))) (q (q (q (q (q (w 0x1a422d9c1a1032d 0x16de381800d000e 0x178634682c50d21 0x5aa2f7c2c913f5) (w 0x14fa0b5c1cb09e2 0x18862d285a1078a 0x257233dc0111031 0x19ea34ac5b90b5e)) (q (w 0x19ee38d8007001a 0x1a7e0af80b7049d 0x1ab628c89550fe9 0x1bd2364c0751031) (w 0x1bd2366c6bb058e 0x1b223b8c6d9058a 0x133431846c980e2 0x1c8408781150ce2))) (q (q (w 0x1bd416386bb09ce 0x293a3cac5bb0b5e 0x1e5438c47b981be 0x57c35d4795822e) (w 0x3e437a8819058e 0x1ffe0598a5f021a 0x111240dc3e90e2d 0xc2c38b48218706)) (q (w 0x13b436648258e3a 0xe0c3f94827822e 0xd5c03c834e9053 0x24cc29f482d882e) (w 0xd7c27384dc9073 0x20142d185a1032a 0x211650c859e832b 0x145a438c61d081a)))) (q (q (q (w 0x27d412788711286 0x16bc08480f70ffe 0x1e5439382510b72 0x19ec38986130166) (w 0x1c84248826b04ea 0x1aec278871d09ce 0x1b6413c8725058e 0x1ffe08b86f5058a)) (q (w 0xdc2438c091049d 0x1b240e4824f012a 0x43406f80db00e2 0x13c427384a30ffe) (w 0x1aec13c82750166 0x1bd416282c70db2 0x1c4c3ca8727104e 0x1bf206dc1170e36))) (q (q (w 0x293c37d83830fe6 0x37c03c862f0dfe 0x16ec2d7810d022a 0x1fc415f82790e1a) (w 0x93c04a837181b6 0x1fce3f880da8f2b 0x1c1a34ac5230d29 0x124423a844d09da)) (q (w 0xebc38584e70e12 0xafc382870d0b72 0x5243f9816106e2 0xdc613c80db0f2a) (w 0x1a823cac0750219 0x54427880d1052 0x1b449d86990c0e 0x16bc086807500e2))))) (q (q (q (q (w 0x9e406d82c30b76 0x16bc4fe47f386e2 0xe0c2dd886b0b76 0x18ac49d86c10d8a) (w 0xdc413c80df022a 0x4343f980db0586 0x36c15f82c10dae 0x5d40e540d581aa)) (q (w 0x1f8c06d40df82f6 0x14f641c853c86e3 0x1fce1c183890ead 0x106429085a70e1d) (w 0xb5c2228563054a 0x19bc37f84910712 0x1c3438487050c5e 0x69c0d581e3021e))) (q (q (w 0x139c0e584f1039a 0x16ec2dc85af02be 0x9e406d82bf04a2 0x3e449e41e386e2) (w 0xafc07c869085af 0x78c16b47ff81ee 0x78e06a80db057e 0x1c434880f701a9)) (q (w 0x36c15f81e300ea 0x209e26d85a083c7 0x78e06d81e30fe1 0x20a62db87030021) (w 0x9ac06d82bf03c6 0x111a0f1c37104ea 0x1bec1f4862f070a 0x1c2427986ff022a)))) (w 0x1c343f886fd09ce 0x9e415f85bb0b5e 0x41cc0db06e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,95),(18,8486470663288824971407),(28,7342335622723857211439),(29,14352192925980401221638),(30,17614299417868618262716115117912145986),(43,95663820357678),(45,76473524235177996792119450),(47,1089992620221554834),(53,7933036814230610911367),(59,1035927976296177703),(63,1103514964445528253),(65,160632220592387296293308930691800809095202),(67,836884343148369394202361643092),(77,9298239983174732726318),(105,8412683683694915371161),(106,101715161587775),(109,101715093749823),(110,1139536064346030234),(111,833262149740863630),(112,977391082718494857),(130,1139544862318100653),(148,194621209395299),(149,873790146729820294),(150,873792345753075846),(151,873796743799586950),(152,124804368777350),(153,14905419600110310195234),(154,873791246241448070),(155,873793445264703622),(156,873797843311214726),(163,107214464712872),(165,17115838850114959986196219847254360074),(168,128654538793103),(170,10847144912192706764806),(179,36876185380734129878220847),(180,3732416490000810971946653585891370),(181,55012618834602977764950150),(182,76169447907695388718850204),(190,752135225852944426),(192,797171222059499558),(200,873799495061913738),(201,623991300155731475127288053916),(202,9335151508261589835914),(203,128654404575370),(204,128654538793098),(212,36574359866791184122036249),(216,73148498413213370851410063),(241,101716235329599),(259,282280554205729115229634494482),(263,100067639189650),(264,133053122248883),(265,133052988022930),(266,74961887282221612415041598),(267,7545363418564829420328417107804242),(269,1094493471136735379),(273,116560246309013),(298,15369437304),(303,128107534688406),(321,1121523315305160857),(328,1049465171377447046),(330,4787213223945863495938016134922379),(348,648580472641036335),(349,38689795484596856280178713),(357,14351855154360691900462),(363,10402971706),(370,1040449725516931207),(376,14794739153262386675778),(388,76473745663674070997852354),(390,15705333967),(396,14161174670),(398,1035941177416278150),(399,1035947225669755014),(401,1094493471136465043),(416,1080992019110232241),(423,1053955576194228362),(426,941365585442832528),(427,14094540954),(432,36876591452328371157786674),(435,8523422700980447428758),(440,101717040635967),(441,1139540460714762419),(442,16980197533),(443,9335174031210683580598),(451,103916064104594),(453,963870935705796694),(461,4612217505312133333051),(463,3800452665383265624078),(464,9335169527061367455955),(472,1089988771796639890),(475,1121529913046376658),(508,8412692696941886718105),(510,139103590416540),(512,9187505488733100589209),(525,626472924476876542456607867074),(527,76473745650164372365574357),(531,1026942224498704541),(533,127008090284167),(535,9335079443521531822237),(536,13466573562360965169186),(541,7600707138843593809936),(548,508960090515767375),(551,194620672491619),(552,9334975834338937225364),(553,100616656593031),(555,1139547609419415733),(556,16242229475),(558,15705358563),(559,13282196226605859799080),(560,1058470721566187730),(561,35666521691353802938302489),(571,1040432681274695830),(574,1139544858761240749),(581,8596714219736106721327),(585,13724936103172250435636),(593,1117024664621465768),(594,1080992019110232232),(595,1117020816129196200),(596,1117024664621220008),(598,1139544861915447469),(604,3579091736498885025817),(610,134156727894231),(611,4611978786491987279914),(612,13429788193594314162220),(614,38690238422646651493785617),(617,8929021365024385925136),(620,8892375593004521857169),(622,1080994218401956012),(623,9298226494919463903404),(640,1135041812513890484),(646,8929034874177625145458),(659,508960090515767313),(660,13724936101522781667380),(661,1117010361103884343),(670,9150688575525389566132),(671,1117027414004367540),(672,1135041812513849524),(673,1135043461982617780),(684,123314861355260900778098742),(710,1139544862318362829),(713,38690238463189493702164509),(714,8412584591307564245127),(726,564559297937638673671957897362),(729,128655545426058),(731,810742502202163258),(735,16644055165),(745,14351864145614343323654),(746,134705946730703),(747,14942159955973048975366),(748,14315123789751604543522),(749,15089887040847405711394),(750,3186967),(751,3318043),(752,819735405792378943),(753,120897009716031642428686390),(754,1139547611231617208),(755,3350823),(756,118209782169742),(757,3187043),(758,1035908187906162790),(759,11677458487),(760,3285347),(761,14942313105852063088706),(762,1089951383434608754),(763,15052993570294320398402),(764,76171514204269013099806900),(765,436900846807679039),(766,3187027),(768,133605428011155),(769,1080944184179867760),(770,702641815480746012),(771,1116972981198831736),(772,1053922586415644778),(773,1089972277175812262),(776,139104060383445),(777,15235301551),(782,136355885244595),(783,544971292731129894),(784,9335169527061367193780),(785,508960089509019662),(788,4464621029226963206169),(793,5132066196407620016681475903127746),(804,684627416971264024),(809,9039481123398356762680),(813,2914864813214439620625),(820,463919145969926223),(825,1121498023718281262),(829,864790096045736000),(835,1134992872366907451),(837,4722911454162846187545),(838,819735405792378934),(840,80273610948666),(842,37783396492999085888364600),(843,101716839293074),(844,927821796849270862),(846,963869287847886934),(847,824256600088977543),(848,80273610948704),(850,824256598411174023),(852,68915929865480813025755282),(854,9298276039463032791218),(855,1035943925054292115),(856,4722915978655341985847),(858,1135006073687965820),(862,6855756539071442077310695523401812),(863,4612231017210124427320),(868,864787345521631296),(870,105564793733183),(922,576529476142719024),(952,105565330604095),(970,96217603424391),(986,133605160050886),(987,783705507583754289),(988,118211594363033),(989,864786795631353905),(990,508960089509019718),(991,1026942225639678146),(992,544992736429490246),(993,1117019159009239136),(994,1117019161626460249),(995,1117024659184681049),(996,4464634545523806371905),(997,8855473062466563088465),(998,4722915988551550877758),(999,120960037634187),(1000,752166015937077346),(1001,55617340012309531570528354),(1002,52593586324489687966351406),(1003,100617260548153),(1004,8412670175645416308881),(1005,3800308532600855978026),(1006,4722875425365827190831),(1007,8855139778499468304443),(1008,4722875442960160981009),(1009,12214345791),(1010,126458199482487),(1011,136354878636151),(1012,118761685434439),(1013,136353804632183),(1014,136354878374007),(1015,3947882487389555646478),(1016,11677474879),(1017,1080977166776803345),(1018,1135043461982617785),(1019,4169256928722152669222),(1020,118211527385238),(1021,968389382498336903),(1022,38690090871220856651710520),(1023,85221144272959),(1024,1040450275608158358),(1025,101717040849042),(1026,139104596893867),(1027,4722929468561355661368),(1028,1139547611231568050),(1029,851266649557827642),(1030,963850593868234838),(1031,819733752497750062),(1032,576496490458341424),(1033,12885958714),(1034,138547122929729),(1035,1134987379708313724),(1036,864771402066083904),(1037,7896071221203106996288),(1038,139102114128026),(1039,657604169670852686),(1040,4722803383716721319953),(1041,78621524475950),(1042,8486466149785069477952),(1043,1139544859902181549),(1044,98967590600762),(1045,105558351282222),(1046,8634022078635421327498),(1047,1802435),(1048,16980418780),(1049,9150548936445525671993),(1050,9335079443522337177794),(1051,1117010367546597430),(1052,117660160565311),(1053,136353804116064),(1054,9298028306845622304814),(1055,14315123807345938333762),(1056,16980418748),(1057,16309330098),(1058,139104597278893),(1059,118761685434515),(1060,864795044317855900),(1061,626464156480627902439551230050),(1062,78624410157102),(1063,7932924192900087103622),(1064,96217603424395),(1065,14430003350),(1066,1117025761380720704),(1067,136351656632416),(1068,1085473625686343855),(1069,1139547611231699122),(1070,1116977929001156728),(1071,9298028305192797995054),(1072,1139547611231748312),(1073,16644964481),(1074,16644571265),(1075,136351656714294),(1076,120960373612683),(1078,1035913683047817277),(1079,1089956879381569597),(1080,824250001677009043),(1082,136354877939814),(1083,16309330130),(1084,76473745632148872733720770),(1085,1035923583082487942),(1086,133055269232743),(1087,16711983288),(1088,544992735422570552),(1089,7969961822627082592394),(1090,10537320590),(1092,4353868498943659786262),(1093,38690090871222504845148185),(1094,36876480528639309231087642),(1095,4722875425365692997679),(1098,7785075503138941591650),(1099,7084382990303103352984),(1101,8412683687543608770754),(1102,36876591452328370553446455),(1104,797171222059499534),(1105,75264635363109006095352008),(1110,3947882487389488463886),(1114,752166015869927494),(1117,436900847076180033),(1118,4722929494952654897212),(1119,9039481125597648617532),(1121,10402971744),(1124,1135028616293875868),(1126,797207507151339576),(1128,4501523526773063106602),(1131,623994624701735413707848360092),(1132,9298244486775031799964),(1133,1116988373153439787),(1138,35667111987164711735386134),(1140,3800308532600788828174),(1141,38690238463189493366611997),(1144,4722911454162846146608),(1145,35667111987164711735410735),(1147,4722659250934244638749),(1149,35667554709024130099240998),(1150,1121523315238314134),(1152,1139544862318485724),(1153,4169243409676597772305),(1154,36876591447815424003498039),(1155,430846659170215002625785806862),(1156,594266228929643971420855869454),(1157,1139536064882999490),(1158,9335079437474352136386),(1159,6973661989615506342030),(1161,1117027414004408500),(1162,35667554709024130099240982),(1164,1139531664621740211),(1165,133605831139506),(1166,5571448169104933314598),(1167,9039454100151123722290),(1171,1103514963975757970),(1172,869298094457880745),(1173,139102986403949),(1178,1597594),(1181,113809252540462),(1182,85221413273658),(1183,1080943079768596527),(1186,8486326530506415587462),(1187,129205501804608),(1188,3947882487389555646502),(1189,9150449853405299318936),(1190,14429610126),(1191,2914864813214439653393),(1192,601702334265841999153923293240),(1193,7084252354570109820987),(1195,16616688732438838669006218255830958086),(1197,133605092835482),(1199,118211594215559),(1200,8412710712439907877058),(1201,936862535503896711),(1205,436900847076180031),(1206,544999334170386520),(1207,1139547611231781084),(1212,73449696845934305800806534),(1213,138551351058529),(1214,133605160050838),(1215,139103993176218),(1216,576496490391142429),(1217,553996086655246361),(1218,136905573990569),(1219,118211594494102),(1220,8855405545307201470523),(1221,828762948898046099),(1222,8634067133876638679234),(1223,4722875442960161013777),(1224,544971293200973880),(1225,4501537040869876047934),(1226,9039481123398356893784),(1227,120960373383315),(1228,1121529913046393045),(1229,109413823348873),(1230,9335169527061703000269),(1231,8412683687543608795336),(1232,1040449725517127830),(1233,810743601982406702),(1234,5571448186699267104838),(1235,3579091732100301332494),(1236,4722911471757179977753),(1238,4722803383716452884497),(1239,995365892903387224),(1240,35667112131297494145032214),(1241,4722929486155689426973),(1242,576514084523606095),(1243,4722929497700561305659),(1244,972895730904776839),(1245,113809789468811),(1246,4722911480553876947000),(1247,869295345343209638),(1249,129207381934285),(1250,118761685926023),(1251,1121530463137489065),(1252,7748326135675881242712),(1253,1085473625686343849),(1254,69521204589670402503540930),(1255,1080994218402029740),(1257,8486331036855090659496),(1258,15906521293),(1259,38689795628729639025442895),(1261,7453178230496528416856),(1262,35667112131297494145056847),(1263,950360688727310483),(1264,1121529913046130869),(1265,1121530463808970968),(1266,1094503915960090771),(1267,4612122919274195460125),(1268,995365892903387216),(1269,76473745663678469782438082),(1270,8855486620552901755047),(1271,616566683599825468032359530663),(1272,4169428084752130891850),(1273,4353900032388126924879),(1274,1089971726278901906),(1275,828762947153215635),(1276,6604483851631446155306),(1279,115462748348618),(1280,1040450275608510671),(1281,4612235522460697215038),(1282,101167352135827),(1283,9187505488733838868674),(1285,1121530462130938039),(1286,8412656660997773738138),(1287,133603012305043),(1288,477899866011878737894200442934),(1289,95669055742107),(1290,4722897966455855759419),(1293,828762948696940713),(1295,36876591452328371157786706),(1296,6715191355265532952630),(1299,6715312969498506272822),(1300,4464621025928226742289),(1301,576514084456497177),(1302,4722897970854774947902),(1303,4722875425365827223599),(1304,833236304170303536),(1305,133605830836371),(1306,4722884453457950392379),(1307,117269494144196338226946082),(1308,1040450275608289415),(1309,9335151511563212128460),(1310,122105197422654854925770786),(1311,819754099772031030),(1313,1089998115698786439),(1314,4722659250934244573213),(1315,9335169527061367455956),(1316,1139544311555858642),(1317,3579091739248066945041),(1318,103915527168138),(1319,118761685926041),(1320,1139544311555875029),(1321,133605831155925),(1322,1139544311555596466),(1323,1094492920508293259),(1324,1094493471136735385),(1325,129207381475467),(1326,599233709292102788172415074498),(1328,4722929494949836054545),(1329,4501492001575335845935),(1330,4722875442960160981071),(1331,1139544860908757171),(1332,1121523865061171353),(1333,576514084523597841),(1334,4722875442960161013839),(1335,4464621029226963197977),(1336,4722929486155689361437),(1337,19608425350426069565976366481379180578),(1338,118761685852295),(1339,1139547610493149365),(1340,1121502422705299632),(1341,16242270435),(1343,4501528034771005661266),(1344,9335079437474217869466),(1347,1121523865061089449),(1349,115462278144147),(1350,1049403591276380198),(1352,4501487493026295537711),(1358,4722659250934311739417),(1360,873796744135131270),(1361,1094498968359321746),(1363,9187311815255613735056),(1364,133605831139509),(1367,8486470663288824971398),(1368,8486470661086043594886),(1371,1094498968694866066),(1373,70725702501573574665822246),(1374,128649303285803),(1375,13892403296),(1376,968391031765778567),(1378,914297801746956330),(1380,8929093427019960729746),(1385,69823878766432928203858114),(1386,8929052894624253919378),(1387,73148498413213370851410054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400117,get4 s2400117 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400117 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7c10983a90f71 0x1ee2135c26b000a 0x1fc4135884f0126 0x2cc0f1804b1072) (w 0x35606d80d506e2 0x111a06dc6290e41 0x16ec2d785270876 0x1c242dd852683c7)) (q (w 0x3dc42743718c5e 0x184c28c443b818e 0x1a141fa86468d3f 0x1b363f886cc9073) (w 0x9221dc0f90875 0x213c03c886b8756 0x10ec2f480c700e2 0x129e12f84a690e7))) (q (q (w 0x26b2443c38506d9 0x21ca448c5bb0b5e 0xfd4448487389e2 0x18bc38686ff1127) (w 0x84a44cc64f0df6 0x213244fc0950752 0x192c31586c51126 0x1ec44c82c70da6)) (q (w 0xf7c44f8945062e 0x2682426c0c707ba 0x224e163893b0756 0x1b1431588910d81) (w 0x18a43674899858e 0xde61bc83e0913f 0x24ec4498945012a 0x224e06382c71132)))) (q (q (q (w 0x9400583a90361 0x18a438484e500f6 0x226638680c70e0a 0x138c452c5270e11) (w 0x193c31786ff1132 0x46442683e31126 0x21cc366827304d2 0x9442dd843b0bd2)) (q (w 0x138c254484d81aa 0x1454246818304be 0x594172831b049e 0x21ce00280c71486) (w 0xa240af821f049d 0x1bea449c0d50d9a 0x16ec2d784e5135a 0x193c38686ff07ea))) (q (q (w 0x1bfc31786290e12 0x31c12888930232 0x1c1438680d50c9e 0x65a44cc84d10e6) (w 0x1b3403a81cb09da 0x4ec137817b02ea 0xc5420448a78006 0x145c1ee83e10786)) (q (w 0x22a642986130752 0xea43fd8a6b0d81 0x1b4c325862b07ea 0x46416388a90d8a) (w 0x2b2406a85af1132 0x1406388a71126 0x227c36248a9909a 0x1b2e369864b0d96))))) (q (q (q (q (w 0x29c244fc6290e11 0x1b0436a88ab8706 0x103448984e50b46 0x19ac31586c50d96) (w 0x46416c82c70752 0x220c08688990226 0x57c015802312be 0x21cc44982691152)) (q (w 0x35412885bb0b5e 0x229c00180c710a6 0xfec07046cb909a 0x145a070c3df005a) (w 0xea4439c3dd0ada 0x1b340af89f50c26 0x213400286cb04e6 0x146a365c0c710a6))) (q (q (w 0x200c1d483dd0ada 0x1f8c3b8484d8d96 0xa7c51388bc8ee3 0x1bac37986e30cda) (w 0x1f8e2d782c50dda 0x226631788a50dfd 0xb640e581950fc6 0x43407882dd0232)) (q (w 0x16ec55780250006 0x139c27886cb0ee2 0x1782012c4f309da 0x920cac07500e2) (w 0x961f1856d07a6 0xe8c20685a50a81 0x50c01283dd1146 0x139c2768197034a)))) (q (q (q (w 0x72c16c827b09e2 0x178418a877105ba 0x1b2c0ca810d01f2 0x72c025812d01c2) (w 0x213408682dd0232 0x9636581950ee2 0x3862db82c5147d 0x178400480c50049)) (q (w 0x3840f081cb031a 0x1dc413d827f032a 0x13cc55740258d96 0x43404981a589e2) (w 0x1c0a1e9c0bf000a 0x16de0088a3f058a 0xf4c03c84f110d5 0x2242012c025017e))) (q (q (w 0xf4e1d583dd07c6 0xb1440780bf0dc6 0x140b5806d0c5a 0x1f8a2f0c2c5036a) (w 0xb642b68a07104e 0x13b408683df0226 0x5ac013802b09ce 0x1b9c01285e1032a)) (q (w 0xb1451f81e10dba 0x1b2c3b8827b04fe 0x149a3f1c025038e 0x139c38483df07c6) (w 0x5ac015862f0b76 0x9fc08c86ff038e 0x1b2c3b882dd004a 0x71c0b580270fc6)))))) (q (q (q (q (q (w 0x1dc416e802504fe 0xf4c37d40258d96 0x9403c81950216 0x1dc408c862f0dfe) (w 0x1b5a012c6cb0fc6 0x942f78673058e 0x18a437640258d96 0x1b8c27884e70dd2)) (q (w 0xb1c32686f10d6e 0x1b2c06a8251058a 0xeb45574027804a 0x1c2431486fe87a7) (w 0x94427884e70e0a 0x9438680d50c9e 0x1b2c01386d70bde 0x9e08c862e804b))) (q (q (w 0x17be20b8357069d 0xda23cac0c50f29 0x31c42747e3870a 0x209e0af824e901f) (w 0x31c0318069109d 0x21ae03d810c909b 0x108c4d448a39542 0x16e42d785649153)) (q (w 0x1afe1fa86be915f 0x22c627084e308b9 0xdb2459c52d0b41 0x16ec4b548b780c2) (w 0x230622686e89173 0x51a462c35f09b9 0x106445c48c783ca 0x232e05288889173)))) (q (q (q (w 0x168a467c44b095d 0x22a2462c5a1118a 0x1692469c5bb0b5e 0xccc4f648d59216) (w 0x27ba46ec5730aea 0x23742a083c305f6 0xd3407a84148a83 0xe5c17c839891bf)) (q (w 0xe6617f8394872f 0x22ea470c5d10b79 0x174416848e3803e 0x23b626585a091cf) (w 0x168a477c3910609 0xccc25448f58566 0x1eca254c56f0306 0x15be2df877f0b92))) (q (q (w 0x16fe4bd88150e31 0x205621782b50b4d 0x129247cc273048d 0x193a47fc4e509de) (w 0x1bca488c70d07da 0x28fc1c485391422 0x7940f481e10dda 0x7a608c862d0dc6)) (q (w 0xbc437585ff0d79 0xc14377835109da 0x128420f852d0dd2 0x28fc15e849d0932) (w 0x1b7437385b90b6a 0xb1c35b86e50db6 0x15d411685770a42 0xd4616286e1004a))))) (q (q (q (q (w 0x72c001802b1105 0x6842f0819502d6 0x7a416f83510276 0xfc437080250aea) (w 0x44c37183eb07e6 0x1b642dd85af07c6 0xb1c35b86dd057e 0xfd4371416b858a)) (q (w 0xb14326816b0de2 0x7a6139857682d7 0x19621a8c12b0321 0x1df22f0c3e907da) (w 0x17862f0866507d6 0x17fe3af83f50cad 0x144c35ec0950425 0x3e408646db844a))) (q (q (w 0x3dc07c812a9107 0x1c5c1f58718922f 0x17a2490c2bf0ca2 0x57c364884f01f2) (w 0xf74124824d012a 0xf8c49080c70d96 0x1db2490c16b057e 0x1d322ffc5e10bfe)) (q (w 0x91a491c65507d6 0x1b6c1244925844a 0x213c406492d87ba 0x94139876c925f) (w 0x3e4497815f049a 0xfd41f5810701ee 0x9cc2f086569263 0x19240af824d004a)))) (q (q (q (w 0x24ce08380f701f2 0x9413985e10ebd 0x41c461815f049a 0x24840b589331262) (w 0x24ce0e182de9263 0x24de1ed83291399 0x93403883ab0255 0x214c2f4879507ba)) (q (w 0x1b2e06386cb1273 0x25063bb83eb0cbd 0x250e33183eb0ef5 0x1d3c3bc830b0fc5) (w 0x19823f1c6390eea 0xfac491865d13e2 0x29c23f1c5bb0fc6 0x19dc31b876f0fe6))) (q (q (w 0x14419d87e30ebe 0x4ac00682af035a 0x43416f80bd045a 0x7240e181c7126a) (w 0x5840af84f309ce 0x44c2dd85af02ae 0x17fc43f8a0b0232 0xf8c0b589310d96)) (q (w 0x14bc21940519242 0x84c20983570a5a 0x91c05e82250db6 0x282c0898051049a) (w 0x248449886cb0bfe 0x17fc13983e302d6 0x24840b583e30d96 0x31c49c40519262))))))) (q (q (q (q (q (q (w 0xb6c48782bc838f 0x7840a385ac8d97 0x14b436582df03ca 0x1f8e12182250426) (w 0xb7a487c45d0a3d 0x24b2490c1e1055e 0x1b0c3398a0b018e 0x1b141fa83eb0da6)) (q (w 0x5ac02886cd0c96 0x1b32028c2c707c6 0x34c38b416b822e 0xcac2bb872507d2) (w 0x57c01a82f9066e 0x1c6c1f1824d02ae 0x1c9201ac0b30e26 0xf1c52785751036))) (q (q (w 0xd40718223077e 0x9241f18115021e 0x3543b887190166 0x14415f816b022e) (w 0x18f429387a0806b 0xf8c2bb85fe80a3 0x119c203857082d7 0x88e17e846b0606)) (q (w 0x1b7a1dfc4190825 0x1a321e3c6ed0702 0x101a056c0ad0162 0x184a339c2f905fe) (w 0xf1403f461385de 0x137e23484de80ff 0xe2a40dc46713d9 0x2cc056438b818e)))) (q (q (q (w 0x24b62e28734815b 0x1aa226cc38f09b1 0x170445e46a98022 0x209e0648826917b) (w 0x26a070c5b701c1 0x10dc224409b803e 0x16de2e68a6c8893 0x2632498c58514c5)) (q (w 0xc0c20f4939905e 0x25560028a42883f 0x298220dc2ed0835 0x24d450649598b9e) (w 0xaee16082ba92bb 0x237206ec30301b9 0x50c40a48dd90fe 0x25962e0858e902b))) (q (q (w 0x164a345c5c90d15 0xb0c0dd45938b86 0x131e15f84c692cf 0xf2a0a5c1250295) (w 0x172422349698872 0x25c64178a5c92d7 0x5a24b9c2c30fb9 0x16044254169858e)) (q (w 0x1aa60a386a89097 0x16da25cc4350971 0x173c15d4437886e 0x16de2e18a708577) (w 0x280a39ac5d10e69 0x153451649758afa 0x25ce2e7897292ef 0x22da4bdc55314e5))))) (q (q (q (q (w 0x10d621a830b0706 0x288245bc15f13e9 0xb1401a85bb0b5e 0x16ce2d981ca931b) (w 0x1bb41c281190c59 0x1dc427986df09ce 0x263416282c70d6e 0x1b141c186c0858b)) (q (w 0x1ade27384e50c56 0x1dc62dd85af1365 0x263613482ab05bd 0x20624d4c26905bd) (w 0x262a4d5c00f0026 0x139c366498b817a 0x20b6416810c935b 0x27062dd85b9079d))) (q (q (w 0x46431588910d89 0x1d7c2db876e8c57 0x25455749d18cee 0x27660128249109e) (w 0x27b613782691345 0x17ea4f7c0910425 0x21ea2fdc0350b76 0x25a24fdc213000a)) (q (w 0xc2c3cf49698616 0xd431549fd8eba 0x18ae4d684e50d82 0x2372501c2c709ce) (w 0xc2c4434a0982c2 0x92411289ee910f 0x42c12649ef821a 0x283616282730392)))) (q (q (q (w 0x4643eac7d50d89 0x16ec50686cf1423 0x104a506c035058e 0x31c08380bd124e) (w 0xb1413989ef00fe 0x78c3f9863e80ff 0x78e2dd85af088e 0x1d3c3ba89690ebd)) (q (w 0x90c28f839d03c6 0xb1401a85b9018e 0x4340f188c2924f 0x13cc309815f124e) (w 0x14b404d86cb09e2 0xd4163822d00fe 0x44c08c8a0d058a 0x182c529840680ff))) (q (q (w 0x1294126813d018e 0xccc27886131412 0x1f5436746cb8ae6 0x46403f8a0b0d96) (w 0xd416385bb022e 0x280c53c82c504e6 0x244416407f858a 0x20b6504824c8fab)) (q (w 0x1b2403880950fa9 0x249e1c089b48fab 0x1c8401a85af0e32 0x1fc163882b1406) (w 0x229c449407f857e 0x240af80c30322 0xafc07c80f71032 0x2692449c6cd058a)))))) (q (q (q (q (q (w 0xc2c01a85bb0b72 0x20ac36684f10e3a 0x93a453c2bf058e 0x229c08681c90faa) (w 0x1b3427682c51126 0x224c08647d5857e 0x94063824d0392 0x1b3416287d50e2e)) (q (w 0x1ff20e4c07f057e 0x1d7a3eac5b90b5e 0x16ec31c8823110e 0x22423fec05d058e) (w 0x1de431f8823806a 0x13cc3ab81c90232 0x16e44d848879406 0x78c3be48938b76))) (q (q (w 0x1fc50180350faa 0x1fc0f1877480ff 0x13cc2788a03006a 0x7241288119110e) (w 0xb7c08585b280ff 0x724162807f049a 0xd40f1407f89da 0x26c43af41e39406)) (q (w 0x16e40f1874f0fab 0x10520f1c0350b76 0x78c01a87751172 0x13c08685e9013e) (w 0x1fc03881cb0096 0x13c40e482c50232 0xd4440407f89e6 0x22064c5801083c7)))) (q (q (q (w 0x18e41c284f30e9d 0x262e0e481191173 0xe244d2c4f30c69 0x72408c898b0702) (w 0x18fc27987f29317 0x464501898b0ef2 0x245c2f4498b8392 0x31c42989d900e2)) (q (w 0x17ec3af816102be 0x13cc4c582c500fe 0x27c461810c9363 0x1d3c3fe830b1382) (w 0x26c41e485fb0eea 0x1fc0af8161006a 0x13cc443898b058a 0x1f3a03fc1c90232))) (q (q (w 0x17ee007805b1216 0x1f3e01a85bb1421 0x1fc50186cf0392 0x121c28c407f858e) (w 0x18ae163862a8393 0x1b3c15f87cf0d75 0x4aa315c2c70c56 0x20aa3e7c19102be)) (q (w 0x26923fec2bf058e 0xe241c087fd03ce 0x18aa3fec62b00fe 0x1c62443c7fd1172) (w 0x1fc15f888703ce 0x15ca3fec7fd0c56 0xe143a74887845a 0x89412448b98c72))))) (q (q (q (q (w 0x442f6498b8ae6 0x7940f08595001a 0x26963c0871d04d2 0x1c00680110c0d) (w 0x9a413989b18f22 0x163a4e0c17b03c2 0x25ec1e583b50766 0xc2c38f87270986)) (q (w 0x20ac27685051166 0x20640af80c313ea 0x16ec2dc85b50b5e 0x1ff41628035058e) (w 0x6ac0d387110d26 0xb1e15f862b00fe 0x163e38b88a70219 0xb1c07c82bf004a))) (q (q (w 0x18ac36484f1134a 0x5ec162826d0cf6 0xafc012871700fe 0x1a4e438810c858f) (w 0x18ac05e81c50386 0x1c9416382c500fe 0x1fc16282bf1382 0x2f44fb41c58c56)) (q (w 0x245c05e810c858f 0x26ac0c8812b0382 0x1400487ce8383 0x17a42c741c18382) (w 0x18ac03882c501f2 0xb1415f81c1057e 0x7060e2862b00fe 0x91c3f186cb1415)))) (q (q (q (w 0x2cc00584f70386 0x95408982c5021a 0x704315807101f2 0x1df22c7c1c500fe) (w 0x16ec2d7858f088e 0x181a2c7c7fd006a 0x1e4444087cf0012 0x17bc083824c8d97)) (q (w 0xbb427981c309da 0x1b2c43f88810f9e 0x7840e282c50b1e 0x1fc31581c103ca) (w 0x20341c588528383 0x70c12641c58012 0x163e315807f058a 0x1c72365c07f05ba))) (q (q (w 0x87c248824f02c2 0x3540bd828903c6 0xafc365858f04a2 0x156c315807f058a) (w 0x1f543ba41c18382 0x16e42d784470e9e 0xd427884f30b76 0x31c04f87fd0c56)) (q (w 0x43201ac2c50382 0x9412441c1813e 0x1d5c411877883c7 0x1c840f3863f09e6) (w 0x139c01a807f057e 0xfd445740358c56 0xafe21685a280ff 0x1dc2162c3bd07b9)))))))) (q (q (q (q (q (q (q (w 0x242c2d1458f87d2 0x1b2e0f989288c57 0x412388c0bb0491 0x6ca3b8c4d70a7a) (w 0x44098405980b2 0x1f562328007001a 0x1d623f1c0110255 0xd823fec641070a)) (q (w 0xb7a1b0c5b90b6a 0x2712411c27f03ca 0x108c21b482b8752 0x229e29084c490e3) (w 0x16ee2dd85af131d 0x12fa457c15b0489 0xc9c4b0492994f6 0x25861ee83e110a6))) (q (q (w 0x231431089cf0a7d 0x8c010824c92f7 0xcbc19685768047 0x25ec0d58620934b) (w 0x25ee06082488c43 0x7a24d5c39d077d 0xc2c04145f98bf2 0x27061f484428107)) (q (w 0x1f524ecc27f0ae5 0x27662b989d904f6 0x27de13682770fa9 0x280e05e80c30c91) (w 0x4400680070c11 0x1c0964a0d8f0a 0x1c34c412d8022 0x1d463a88011001a)))) (q (q (q (w 0x28463a9814f0dbd 0x1ae250bc0350525 0x287602b8a19806a 0x24c2510c0350fdd) (w 0x292c3504a23889a 0x340038751002a 0x14e41f1801f0022 0x9542b985770832)) (q (w 0x13fc27284fd0b4a 0x272c16f81f703da 0x59c50649cb8ab6 0xd427384e11346) (w 0x59a512c2030b06 0xa5c5124167806a 0x1aa442d850d1052 0x156c12a80110faa))) (q (q (w 0x28964e582ab055e 0x4ac5128247147d 0x343548011000e 0xabc0a3855b04aa) (w 0x15ca512c9cb0556 0x4fc4ae4a278a5a 0x29062c28292945b 0x290e2a68581143d)) (q (w 0x1b5a525ca410e16 0x1c1252ec0350592 0xe745208a5d1496 0x1c12520ca5d0822) (w 0x29040c5870b1486 0x2232520c411073a 0x1c1c375888d8b06 0x27bc52e8a410f46))))) (q (q (q (q (w 0x28b407281070212 0x139c4d28355143a 0x166c2cc84e30a06 0xa5c27285730a42) (w 0x289c0f989cb09c2 0x46400f8a25093a 0x268e27389a28213 0x42413f827b09ae)) (q (w 0x17b451188289397 0x216c2fa89cb09c6 0x1aa40088007141a 0x132c26b87d5001a) (w 0x9fc13d84690982 0x53c47d49cb8212 0x20a4512c2c90aaa 0x4bc2f6885b0a1a))) (q (q (w 0x1f541398a3f04a2 0x42413d827f028e 0x216c512850c945b 0x28fc1288a419006) (w 0x9ec13f87d504e6 0x1c3c087030212 0x42413f827b145a 0x1e045208828945b)) (q (w 0x28fc1288a2d001a 0x9ec13f87d504e6 0x13143c64a2d8212 0x9cc51f8251144a) (w 0xc0c20387810faa 0xa0417e84670ae2 0x28b4008846b1052 0x138c084827b04fe)))) (q (q (q (w 0x42413f827b1346 0x28b62738a1c9347 0x66402c4a3f803e 0x2906030875880b3) (w 0x290e2c185810e0d 0x239438289150f35 0x24562aa879a91cb 0x29fa472c8e50aa2)) (q (w 0x1bac37786e90b06 0x27c1ce88e50dae 0x114472c10d082e 0x2392525ca5d0082) (w 0x292c0d98151009e 0x3e42718a5d036a 0x6d408c811300b2 0x13840f6850306b6))) (q (q (w 0x9442d085210ad6 0xabc459810904e6 0x54651f89cb1346 0xd6e1018551046d) (w 0x239636b818b0dd5 0x268c15781510b49 0x1c35041519396 0x23ea4d1c00d0022)) (q (w 0x23ea4e5c0350aa2 0x1dcc4d148fb806a 0x4400385ec9347 0x16f2525c781001a) (w 0x442864a5f8b92 0xd5c4b084128a1b 0xccc3da4a618752 0xd41cd4a638652)))))) (q (q (q (q (q (w 0xa5c0ec82ce8737 0x6a60a781a894e7 0x29ee306812908e9 0x29f62df853910c9) (w 0x19da53fc0350b79 0x1daa15fc76f057e 0x16f2541c5510aae 0x119c2b84a85803e)) (q (w 0x10414a446788d6 0x1eec3904041808e 0x13b45094047927e 0x5044a54295897e) (w 0x24fe0c481b88f77 0x6e40dd801902a9 0x98412b85da8033 0x95e14b82ce82ab))) (q (q (w 0x147a130c25112e5 0x15ca4a5c20d13be 0xd41684a13892a 0x2a3e2bf8a7e9513) (w 0x22ac33b45c58b8a 0x22f645e87689157 0x2a4e00f84cd0ebd 0x2a56298827b0ae9)) (q (w 0x2a4a54bc5ff0ac9 0x139c3b44a938b82 0x18dc33b8a931533 0x1da2549c1190226) (w 0x195a54dc4e712b2 0x2a6c31b4a9d953a 0x239a54fc717022a 0xd454f865704b6)))) (q (q (q (w 0x1d7c38b829b0dc2 0x1a72549ca930dfa 0xb4a54fc2b3056a 0x17445224aa58ba2) (w 0xed61da8492948b 0x1a7a249c1af1091 0x43c54e48498a5a 0x1c5c37086fd006a)) (q (w 0x2ab62e8875e9557 0x2a5a555c7171556 0x1484296876d0fd6 0x2a5e549876f0b46) (w 0x160c559c0351509 0x2a5c3b58a83156b 0x1b84087865704b6 0x1c5c5558297155a))) (q (q (w 0xd44464a978dfa 0xa640ef8810911b 0x2ab62c287669557 0x2a5c33b8aab1531) (w 0x45431b87170dfa 0x2124249896e9557 0xd45558a9c8927 0x2a5c33b82990dc2)) (q (w 0x168a424c7170dfa 0x173c54c4a978a5a 0x212642487171533 0x1da42798a6d0e99) (w 0x106400f875f09ce 0x212638b8a991092 0x149a536c5970ae1 0x46408b86370bfe))))) (q (q (q (q (w 0x139c3b4875f003e 0x160c3b54a999092 0x263e4c78636953b 0x2a0c3b28499144d) (w 0x54c11d4aab8aaa 0x427880a30eca 0x80c44680e901ce 0x10842f285f70ed6)) (q (w 0x11141f183f307e2 0x1a6c3b0872d088e 0x18dc1c48aab006a 0x45c13f81190cae) (w 0xabc158869d0cee 0x1da42e682970556 0x173453f40a382a2 0x5443b48a831557))) (q (q (w 0x28c54b876b0b06 0x2a64370801f0ebe 0x1bf4549876f1092 0x2ae6157869c8147) (w 0x1d9c3b584d11165 0x263a561c5850b06 0x7c3af85cd0232 0x28c20c81510ed2)) (q (w 0x2a4c3b788491532 0x1ac601a86b08147 0xa3a424c1d91259 0x1da2119c1b90466) (w 0x2a4e3b2898f89c6 0x4a2119c0350465 0x6c0df84790316 0x17ac2ee80ab002e)))) (q (q (q (w 0x23ec0fe8201146e 0xd40a782350472 0x6e2e2876e802f 0x11d423c832108bd) (w 0x1d942aa85c48157 0x8e626089308403 0x1b843b784e90401 0xa6c2bf82328643)) (q (w 0x8cc0ec8a928467 0x6c19087670316 0x1bf400f820108da 0x1dbc05186c30dc2) (w 0xd411a401b8e2e 0xc8601a828e8403 0x7c4db445f8406 0x1bf401a875f0b86))) (q (q (w 0x22f43b344798ede 0xa7c21184e909c6 0x15543b281130cee 0x1d7c00d86fd0dc2) (w 0xb3a00dc4790ede 0x174401a868b002e 0x1d843b688330aaa 0x1b8438b875f0d36)) (q (w 0x1d9c0fd8166802f 0x17161bb885b08f3 0x15cc24784750896 0x1b842aa814f0a5a) (w 0x22f627087688bbb 0x1d7c2e8801f0d61 0x76445e46b18dc2 0x100426789ea946f))))))) (q (q (q (q (q (q (w 0x96c2f286570806 0x1dac51b82cf04a2 0x1ac42c285830ece 0xd43978763002e) (w 0x28c36186e10dfa 0x1d7c38b85d10036 0x1bf401a88e6802f 0x6dc16746b18ebe)) (q (w 0x1c5c41986b0836f 0x6e40ec898e9067 0xd422a87670316 0x1d9a2e2c7650b8a) (w 0x1ac4118816709d2 0x6c3b285c50dc2 0x8c637e80a30d86 0xed628583b50a1d))) (q (q (w 0x176c2f5861b089e 0x94e12c82530bb2 0x62412981b70469 0x2a0c1018167051e) (w 0x1a6c3b082310ed6 0x1b0c37086fd006a 0x174400d85870146 0xdda0dbc55b0ebe)) (q (w 0x1d9c3b5823188aa 0x20cc0db85850b06 0x6c37e80170eca 0x174453f40178e2e) (w 0x1d7c38b87eb036f 0x187a129c6fd003e 0x13a43b24259829e 0xa2c3b38259089f)))) (q (q (q (w 0x1b843b682530b0a 0x1bf400b80a30d86 0x10b454b42538e2e 0x17ae216892a8b8b) (w 0x171430dca830b79 0x1d7c2e8801f006a 0x187e14c8677052e 0x160c15f852d0ed5)) (q (w 0xa5c14c82530c3e 0x1b8437e8717002e 0x22f200bc01b0b0e 0x4a423a82538922) (w 0x17407281c0857f 0x187e1558ab88383 0x1fac00f8a7f0df9 0x1ac63af876d0b92))) (q (q (w 0x14a20e8c1d11179 0x4a41f785f10c2e 0x172423a85630ace 0x7f40a7876d0b0e) (w 0x160c3b382530a56 0x6c3af87eb0b0a 0x1db437e80a30d86 0x1fac10041298dc2)) (q (w 0x28c36186e1029e 0x4a635881290dfa 0x7440fec15514f5 0xd434d87610372) (w 0x7f20e8c14f0ece 0x94c09481d10312 0x1b8434d8761029e 0x1fac3b680a30d86))))) (q (q (q (q (w 0x1ac42c185850ece 0x188c3a641298dfa 0x1d9c094844e8313 0x4a635886fd0b0a) (w 0x22cc42d84d108b9 0x8d430f869d03f6 0x1774128827b04fe 0x1b842aa814f08da)) (q (w 0xd240c441d1806a 0x167416f41898676 0x7340c48929082a 0x9443b38187037a) (w 0xa3c11d80e50382 0x80c44688fb02ce 0x15540a781d10ed6 0x5443b486e1006a))) (q (q (w 0x70624c89d88313 0x22ca0e8c2af0c3e 0x74622581d10472 0x1d9c296876510b6) (w 0x74629681d083fb 0x1bf400d823108f1 0x8c40fe80a30d86 0x1d7c00b81890eca)) (q (w 0x1bf405186c30036 0x1bf401a861b0252 0x1da42e6801f0dc2 0x5c00d812902a2) (w 0x2b0c34e41898ebe 0x7f613d827f0c3e 0x53c0fe8a8d144d 0xddc118844b0eca)))) (q (q (q (w 0x16142c187670ed6 0x1bf409481890b62 0x6c05186c30dc2 0x67449f4129802e) (w 0x12ac15f4189806a 0x297c3b642018a0a 0x2541074239806a 0x216c28b814104a7)) (q (w 0x17342de42bf89ba 0x155411c81510ed2 0x6c37086fd006a 0x8e600b875f003e) (w 0x1d9c1af81d1057d 0x8c429688b3152e 0xa5c05186c30dfa 0x5c00d81510252))) (q (q (w 0x74611c87650d62 0x1da400f8aab0df9 0x5c00d86b102a2 0x74454142398ebe) (w 0x8020e8c6e10472 0x62411a81550c1a 0xd434d8761029e 0x113c3b587670dc2)) (q (w 0xa2c2d880a30d86 0x160c2c287670252 0x242a051c6fd03a2 0x2a5c2f28a270666) (w 0x1dac051876d03fa 0x4a414b81d10b06 0x1bf43978763002e 0xebc10740178036)))))) (q (q (q (q (q (w 0xa5c446401b8a2e 0x9b413b869c8147 0x55617885e28253 0x6262e8829b111d) (w 0x1da20e8c38f11dd 0x21410341fd911e 0xb4401a8293051e 0x62c49681d3039e)) (q (w 0x139c27086c30ece 0x174411780350ec2 0x1dbc14d857f0ebe 0x80600b85050dfa) (w 0x2742103c8490d85 0x1d3431b83810222 0x1d7c00f84f31536 0x8043b486fd0ede))) (q (q (w 0x1da437e876f040e 0x28d43b242018402 0x8d601a8a34840f 0x13c410342398ba2) (w 0x1d7c2e8801f006a 0x8e43b242078ed6 0x1d7c00f876909c6 0x81c36188490ed6)) (q (w 0x1c5c100876f0dfa 0x237411285408403 0x8ac11385a0840f 0xa2e43e85bc8473) (w 0x2032147c5450ed5 0xd410a40af815e 0x1bf42c285d10527 0xd7e2c28a7e857f)))) (q (q (q (w 0x179451383330681 0x2a5c199842e8683 0x18aa1f7c5e5144e 0x28d43b5444f892e) (w 0x1294199857488f3 0x2312294ca770a72 0x14ae0a085390442 0x11542eec20b14a9)) (q (w 0x10c621884c88bc7 0x1d7c2e8801f0525 0xfbc08281288993 0x17c639787630a5a) (w 0xa5c14c86770516 0x161400b80351022 0xd423c428b8dfa 0xa6433b85c508f3))) (q (q (w 0x1da40ec87651022 0x183629c88c48b8b 0x15da30dc17d0c15 0x187e13c84970806) (w 0x1694311c4b706e9 0xa5c14c84190cee 0x174401a82d3086e 0x1da427686c303b2)) (q (w 0x1bf4275874d09c2 0x1b0c27882be8d3b 0x7f627181fc8d63 0x174437e86b1057e) (w 0x195c08d8636857f 0xb543f7826500c2 0x132208dc6fd006a 0x46a264c6fd0b0a))))) (q (q (q (q (w 0x13bc3b4874d03b2 0x19dc35884c909c6 0x1bf43b682bf0532 0x1d7c34e87670ba2) (w 0xf8c224411b803e 0x55c30585e5057f 0x5c54f82b304ee 0x16140db44c98ed2)) (q (w 0x7c34e86fd0ece 0x195e3af82010e2e 0x124c358c419086d 0x1cbc264865710fa) (w 0x13c4279874d0eca 0x1c5c3af82010236 0x11e2249c4e70ed2 0x11e63b286fd0ba2))) (q (q (w 0x124c23c86b1152d 0x13c427987690e9a 0x46c00f875f09ce 0x216a23cc7170402) (w 0x124e14b803513f2 0x52c2ed860f0155 0x59c19f820503fe 0x1dac43e844d11a2)) (q (w 0x1da4272874d0926 0x20440ec81d3039e 0x1d84396876508ba 0x156c2c285d10d36) (w 0x11e4361818b0236 0x80434e87670dfa 0x7f414b87170ebe 0x11e436185d1052e)))) (q (q (q (w 0x2ae38b875f0dfa 0x1dac22685eb1261 0x52e37e80170be2 0x41427c8129144d) (w 0x24c2094c52d1166 0x59c19e81ff0862 0x4a43b5844d11a2 0x73c0a586770532)) (q (w 0x1394145874d03a6 0x1d843b285c509ee 0x16142c380170d36 0x4a63b386fd0316) (w 0x7642d185390c35 0x94433b83ef0d62 0x76416987dd0532 0x138c27787690e9a))) (q (q (w 0x1b0c0c580ab0252 0x1a743b3811b08f2 0x1bf401a872f0ec6 0x1d7c2e8801f002e) (w 0x91a055c2010e2e 0x28ca08dc221044e 0x55c3054129841a 0x6f40a4860a8297)) (q (w 0x7f62c28214839f 0x1eba100c06112cd 0x23c2102c5490a9e 0xc1c1bd428b83ae) (w 0x15f42bd87a28863 0xc14250857688f3 0x18d41c0863e8927 0x108c2dd44c98fe6))))))))) (q (q (q (q (q (q (q (q (w 0x17162e087788b77 0x17ae2ab85530dd1 0x111422183831245 0xf0419984068be3) (w 0x1c52307c5750ae6 0x34096461b8892 0x11a42d0412d828e 0x14e413e85748caf)) (q (w 0x1a6e4d785a484fb 0x7d60f781f50d51 0x1e3234ec25d0fb9 0x16043ac46c390ee) (w 0x1e34286472d8eaa 0x1cbe26484468a1b 0x75c100476187c6 0x1c5403086308403))) (q (q (w 0x108420e85f68fd7 0x1d7c2e88716883b 0x20360ae860a8fe7 0x932419c9b30cdd) (w 0x6f416a814904a2 0x1f762e887dc911b 0x6ca447c4230d05 0x15fc38448bd852e)) (q (w 0x160c3ac48d18f5a 0x23ee4db870891df 0x236c3d2492b8f5a 0x1a762e5869c91b7) (w 0x1db249fc18b02d1 0x4c2102c205051e 0x2592147c45d02ca 0xfa42b349658986)))) (q (q (q (w 0x1d5a4b3c5d104ba 0x1b824c7c7550986 0x1b862f587650aaa 0x21f43b2854f0f35) (w 0x26de16182d290fb 0x3400380110c05 0x20c1d983ca93a3 0xc2c1f4838113ae)) (q (w 0xece20f84928107 0x16f220fc5310ae5 0x14442b944938d9a 0x14c62c186f48a23) (w 0x1ba2096c19f0259 0x1bba4ebc5510a9a 0x283248ac9d7122a 0x1e8a4ecc8290b0a))) (q (q (w 0x27e6521870b0b0a 0x1e9a519c2af0ee1 0x22ac3b745818b02 0x5443d246378c6e) (w 0x18f2455c7a70f42 0x18ba51ac797086a 0x161451bc705086a 0x16143aa4a35946a)) (q (w 0xaac3ea4a5f8df6 0x62c3d24a7b855e 0x16143d24a8d8e1a 0xaac4624a938e1a) (w 0x1c1a54dc1411533 0x15f43874a9f8afe 0x170c3d64aab8b0a 0x16143754ab98b9a))))) (q (q (q (q (w 0x62c3d04ac38dae 0x18dc3a64ac78e12 0x18e403087ee8c6f 0x2cc12647ef8e9e) (w 0x4f40a081f89593 0xae615c87089597 0x18d63ab81db0c69 0x2b36414857f0d69)) (q (w 0x2b3e2c1857f0f61 0x2b3c387857b0e15 0x2b462a4875a959f 0x2b660a085351189) (w 0xb7a56dc0d70499 0x1e244e84add83da 0x2b7e185879893a3 0x1d6a570c2050b79))) (q (q (w 0x1c32571c65507ea 0xfd43124ae587ea 0x111457183830c86 0x9b422b46258886) (w 0x199c1fa87b295cf 0x2b96572864e95d3 0x1d72575c4230d09 0x1a02576c6750846)) (q (w 0x1dba577c7ad0846 0x1eca578c66707d6 0xe043e34aeb95d6 0x2bce221844515c6) (w 0x1e7a568cad10e99 0x197257ac76f0aa6 0x46c3054af787d6 0x2bee12a86a895f3)))) (q (q (q (w 0x216a54fcaab153d 0xaac53d8afd8d52 0x2bfe2968a97108a 0x289c2f2833311fd) (w 0x294c250840691ff 0x294a580ca270bca 0xccc54b840714f6 0x14b451385e50c1e)) (q (w 0x1e842c2870894f7 0x28ce0a08a329607 0x11e623c85810f61 0x16065558a9f0f4d) (w 0x2a7e38285850f2d 0x9341f0802b155d 0x23e4243851e960b 0x144623d8510960f))) (q (q (w 0x11fe0f4847f0f69 0x15a412183d70919 0x2c1c28884c508fe 0xf0c4e645118752) (w 0x24e2583c7f505f6 0xf163fa82ff078a 0x150a3fac5d50fe9 0xf0c28e45438baa)) (q (w 0x1c142a3870c8a3b 0x266c19a83de8bab 0xbfc2044037806e 0x266e243845c866b) (w 0x2c262a285470f35 0x1eba447c88f0f61 0x15341cd4b0b8a9a 0x9cc4c585f8961b)))))) (q (q (q (q (q (w 0x1d641c186409317 0x111c1c08aec961f 0x62c3d34b118886 0x2c343d54b138e1e) (w 0x1c343d987af0f3a 0x2c56532875a961b 0x1abc4fa802b15ad 0x2c661ee83df162f)) (q (w 0x4f44064b1b87c6 0x2c762708478901b 0x2c2e5848b0b0f39 0x2c7e4e88a650ea1) (w 0x16f2590cb0b0b79 0x15143d5447988f2 0x2c962a687989647 0x2c9e3a9854d0eb1))) (q (q (w 0x2b72594c31707bd 0x2ab437e4add855e 0x140c3fc88d4955b 0x251246ac4d703da) (w 0x2352595c6a9000e 0x22c42ee8b2b055e 0x138c0a884a710a6 0x23560c58a16894f)) (q (w 0x1f8a596c3a91609 0x1f8e0068147000e 0x93248cc2ab1231 0x12642408a7b0a22) (w 0x11f44624511944e 0x12b615784ac88fb 0xf741f083270811 0x231629688dc8813)))) (q (q (q (w 0x227e386889f0e09 0x294652883a90811 0x84a597c8010499 0x14f425649199232) (w 0x84a29ec2af09a2 0x5e443d89d3000a 0x7a42ba85390c16 0x244c162853e83d3)) (q (w 0x2cc61398510858b 0x7e20bec18b02f9 0x2b3c2de4b338356 0x2b2c1168a78966b) (w 0x6f4238836c966f 0x182a238c1db0b7a 0x1e7a59cc87f0a82 0x1eb43d9875d0106))) (q (q (w 0x20e2bf86b30e92 0x182a359c02b10f5 0x18f23a4c9d313f6 0x1e5a4fdc62f02ce) (w 0x2b6a59dc70502ce 0x2b6e13885e5118a 0x145c176890b15fd 0x2b6c24c849708f6)) (q (w 0x2b6e1388a270a5a 0x212a57fca9d0df9 0x42456d4b3d889a 0x232420b410984e2) (w 0x154c3b348c9882a 0x31c5964adb8f2e 0x17c421a8aec967f 0x2cfc59d89fb0c6e))))) (q (q (q (q (w 0x29e414b81fb09ca 0x82c2ad8afb03da 0x13842c081130326 0x8522f8c4e3036a) (w 0x138c2f884e5167e 0x235a2f8c4e10b02 0xfac44846378276 0x139459f86fb0dfa)) (q (w 0x193c01a862f006a 0x82c31b85f1006a 0x6d427181130326 0x2c16388a28be3) (w 0xd2c1a842c78426 0x151444742eb85d6 0x234c386463795d6 0xd4327870f0cde))) (q (q (w 0x89427f8572911f 0x23643a4822105be 0x22460da81130326 0x223c469cb0b1669) (w 0x138c2f881131122 0x223e277872e8be3 0x224633083eb0ed1 0x1b6c08383bf0889)) (q (w 0x5ac2408247049a 0x1cbc1f1857508fe 0x5ae2f884ef0992 0xefe31383890d01) (w 0x2cba23fc9410ecd 0x1cbc1f185ff018e 0x5ae2f8816b09de 0x18bc33784cd0e11)))) (q (q (q (w 0x1da2266c0350e1e 0x19da46bc7990aa6 0x1bea46cc67d0aa6 0x1cba4a0c6fd146e) (w 0x23624fdc5f109d6 0xfac37e4a3794e2 0x28dc2de4a718c9e 0x27ec5788a710afe)) (q (w 0x13ac59f85f10992 0x25024fdc16b0226 0x2cfc4fd8a37806a 0x13d24fdc4eb02d6) (w 0x26cc1df4aeb836a 0x1f843d64aed888e 0x229431747e18c8a 0x1f8657687e0914b))) (q (q (w 0xefe21e88eb077d 0x10f632383eb0ced 0x14841df84450846 0xf8c5788a710aea) (w 0x21ea1dfc5810fc2 0x237436d87fb02da 0x2bac1df80c7049a 0x44c0c9820b0be2)) (q (w 0x5ae4fd816b036a 0x1eb20b6c5ff0fc1 0xefe3228b131206 0x2bb4323c3e312f9) (w 0x31c1268149077e 0x44c2f8816b02da 0x17c408984cd13f6 0x2b2c11082de82d7))))))) (q (q (q (q (q (q (w 0xefe5908b390326 0x13362fc8b370ae5 0x18bc33785bb0e11 0x182a2ddc0350e1e) (w 0xf8c2ba8b370902 0x44c0da84cd0fc2 0x25aa266c16b0be2 0x19143d987ad0712)) (q (w 0xc5c31245f995da 0x17fc21180c707be 0x17e41f18ae91072 0xefc2f88113099a) (w 0x5ac56781130b76 0x6420b5c1b50be2 0x5aa1dfc35102ca 0x193a0b5c1170232))) (q (q (w 0x117435644cd913e 0x5ac13984e109c6 0x17fc08987e08b77 0x17c60b5827304e2) (w 0x8fc2ff85bb0fc1 0x9c40898273018e 0x122428e45bb82d6 0x1812244c3e10812)) (q (w 0x192430388171152 0x138c43d824f041a 0x44c1378273036a 0x14762dd816b04e2) (w 0x86c12784891289 0x17c4427820d075a 0x9cc13881b50a3a 0x16f2244c5bb02d6)))) (q (q (q (w 0x1c3a28ec4e10b02 0x1f9c28e80351066 0x44c13985ff09c6 0x2c1a28ec16b04e2) (w 0x117426283a909ca 0x147427185f989c2 0x5ac1398489001e 0x3e443b8a608a3b)) (q (w 0x16ec2f886778752 0x1232244c51d0912 0xc6c17284a90a2a 0x93c27185f11472) (w 0x1224061816b02ca 0x1f9c51b85bc891b 0x13842c084e50bf2 0x118452944a98012))) (q (q (w 0x11861d4882b0812 0x1fec1e2451d8186 0x147422e83a9098a 0x30c24684a902da) (w 0x5ac13982710912 0x1c320b6c1190226 0x193c387870b0d7e 0x18dc31243c5806a)) (q (w 0xf1456784ef0b7a 0x9cc0b6811304a2 0x2cd2244c16b04e2 0x2c2c1288271078a) (w 0x5ac139816d0912 0x1843ad416d8232 0x290432043c58c86 0x78e06381e28913))))) (q (q (q (q (w 0x280a023c1b5008d 0xd4165448d8166 0x71600781c48597 0x28ca1cfc439073d) (w 0x50429e443982a2 0x14762a4888a8953 0x1dc229ec54b12cd 0x16140b345bb8282)) (q (w 0xa2e161828a82cf 0x15922f8c2c90d39 0xb0447845658b92 0x49e09389568bf3) (w 0x150231bc5470acd 0x21fc103454190fe 0x1a7601a87ee840f 0xd6a0e2c0130389))) (q (q (w 0x172c145435b806a 0x1ab601a8a448517 0xa522e5c5cb0bf1 0xbec1cc4295899e) (w 0x17e601285bc8733 0x18821dfc00d077d 0x13944b846219596 0x135422184190d7f)) (q (w 0x6d431080dd0d36 0xb7c08b85ff0232 0x14fc2d1462182da 0x37622180dd0832) (w 0xb7c31084e11596 0x17fc08c816d036a 0x13741d0453f822e 0x104c22384c9103a)))) (q (q (q (w 0x1d921d0c4430832 0x27c1e68767167a 0x1abc587815b15ae 0xe7427184e50c16) (w 0x110c22384190826 0xabc1d08205036a 0x45c2ff853f0556 0x17b2310c16d0232)) (q (w 0x440068007089a 0x110c20c88311096 0x18842868a0d09c6 0x17fc08c82050742) (w 0x14fc15782ab022e 0xd24397400d82da 0x13842218419082a 0xdc601a83708023))) (q (q (w 0x3721d0c5bb1051 0x44006826905b2 0x45c2ff811902da 0x84c4578134801b) (w 0x3e407b8419105e 0x274a06ec13d0886 0x1064264891909de 0x374221844701ee)) (q (w 0x17fc08c816d036a 0x3760068107022e 0x1eba29fc4eb163d 0x16f22ddc931089a) (w 0x8144fc837186e2 0x188608b85ff0232 0x9a431084a90a7d 0x17fc0b680dd04de)))))) (q (q (q (q (q (w 0x3dc56a40dd822e 0x34083813d0a7f 0x106441880068c43 0x84c122844310f6) (w 0x267429d86be848b 0xaac22184190b46 0x17fc07b84e3048a 0x13840068107022e)) (q (w 0x5b406e8add036a 0x29fc1d0400d8c42 0x34137826905b2 0x5b406e84e113f2) (w 0x1abc175400d840a 0x13d448b84150826 0x29e4203859b05e6 0x7a40b9815b0a6e))) (q (q (w 0x4f4406860b11ba 0x3760a8811704e6 0x51e0a38881077d 0x1d240a88119111d) (w 0x3413981b501ba 0x252423f420582da 0x7341028a71006a 0x5240a382af05be)) (q (w 0x9cc43f860b0e92 0x5b400680dd022e 0x2b2c4d440dd836a 0x1d840f441478556) (w 0x51c06e84e909d6 0x54413981b50232 0x2292006c16d001a 0x46408b85ff0526)))) (q (q (q (w 0x3742c2805081bb 0x45c2ff8119114a 0x45c2ff8119111e 0x3760ed8a2080a3) (w 0x16145568a350ea9 0x138c27289410526 0x1cba028c0510232 0x17fc02884eb09c2)) (q (w 0x1172028c1170232 0x183c580896f096a 0x7a6288852d14f6 0x3408b805104e6) (w 0x2c2c1b8400d82da 0x228a028c9f90232 0x2c04880951342 0x223c02842058426))) (q (q (w 0x200412740518232 0xf7458b8955040a 0x31c02883e307be 0x4640a383c9038a) (w 0x1460da816d001a 0x45c063845d14a1 0x223c0b6800d00a2 0x31c02886470232)) (q (w 0x9bc29f4051801a 0x51c2758b1f0022 0x12a40da80c70232 0x2c6c0b6800d00a2) (w 0x34063805109d2 0x11845574011836a 0x13ac27480110752 0x45c00680c700a2))))) (q (q (q (q (w 0x92435e8b048023 0xb6432b8b2a80a3 0x816162805104de 0x26a412484fd06e5) (w 0x10e410282690556 0x1174528824589ca 0x31c00884e1022e 0x138c0da816d001a)) (q (w 0xde445140118022 0x2c04880950bd2 0xf240e28213000a 0x51c06382730492) (w 0x2312162c11902a2 0x54412682c50a22 0x6d408b801104e6 0x3600680c702da))) (q (q (w 0xe7a008ca7f0dfd 0x22e43ba816d80c2 0x13ac27482c58e9e 0x18e41af877705d7) (w 0x138450a877686e3 0x1bfc01a83710ef2 0x3408c875f1076 0x1c1418586fa86e3)) (q (w 0xde62c1862e86e7 0x160c32743a18c82 0x193a230c663077f 0x1de227ec65f0b0a) (w 0x7ec3db819309c6 0xa7c0c5816702d2 0x44c08c86790dfe 0x1dfc2bd837104e6)))) (q (q (q (w 0x343bb81b50ef6 0x13a416287788327 0x3431c84e109d6 0x343af81930232) (w 0x182c01a817c8327 0x51c13987770dfe 0x64c0a887790f6e 0xbac00681b506e2)) (q (w 0x5443bc875f0c72 0x46400683710326 0x1bfc547877e8327 0x4240f442c5801a) (w 0x9cc43f8193058a 0x1edc0b4419386e2 0x19e4271829f0ef2 0x1ddc0c581130232))) (q (q (w 0x9cc0da86ff09d2 0x42459841e98efe 0x154c3bd877503d2 0x1d7c0c985b10a9e) (w 0xdc4139887f001a 0x64e17685168213 0x62c56381db0c79 0xb1648886fc83d3)) (q (w 0xbae4e8839b1051 0xdc63b383ed0cbd 0x1c321f6c10b0395 0x14463d7879d046a) (w 0x1bfa29dc0351131 0x14ec29fc6fd07d2 0x163c337457b806a 0xd437e870f0dfe)))))))) (q (q (q (q (q (q (q (w 0x1764133807e8b1f 0x1b1c34486c50a46 0x1fe15382a90da2 0x1c32133c3e912d9) (w 0x13b42c042a794fe 0x112427986fa8553 0xb1401a87090dfe 0x16f40848a1d006a)) (q (w 0x1f9c0848a1d0552 0xd42c7870c8c43 0x1f9c310811d0b7a 0x13c40848a1d0552) (w 0x20f22c7c109143a 0x42451642eb85d6 0x7ec3e9458f8b1e 0x1244291844d06c2))) (q (q (w 0x18863db877886c3 0x33c2b046478232 0x1f61c2807d0ac6 0x33e30581730e91) (w 0x7840f281b505d5 0x1c1c1b0870485d7 0xd4387870b0e12 0x144458585810b7a)) (q (w 0x1c2434a870486c3 0x16f401a870f0e16 0xd841288b0b0b02 0x3437f4361961a) (w 0x1bea288c035143a 0x229c2c845618892 0xbac16f82970b23 0x130c1b0858108ba)))) (q (q (q (w 0x144401a870f0e0e 0xd8422e8aa90b1e 0xbae2c085bd0b1e 0x1dd22c8c29f0b21) (w 0x47c32e863b1452 0x1c142c8867d023a 0x117408fc4c30a8e 0x151c3cf85470f2e)) (q (w 0xd842c0858f05d6 0x48427984c885d7 0x108c36787c7088a 0x1eb43bc816b1366) (w 0x5ae17581130d02 0x124412888a70ac5 0x5ac1b0845d0b1e 0x5ac53f870482d7))) (q (q (w 0x47c3cb416b8b02 0x163c0b585470f3e 0x47e1b0858108ba 0x1e64384854714fd) (w 0x1a1208fc581023e 0x1c342c0858f0b22 0x1ecc3d587a50986 0x11741b0811f0226)) (q (w 0x5ae56580ce823f 0x1dd2175c4eb167d 0x3437f839b0a8e 0x1de408f84ed143a) (w 0x47c2768a1d001a 0x13b450e800d0efe 0x28a43174361823e 0x52a261c64f0dfe))))) (q (q (q (q (w 0x78416f414b827a 0x151c1cd42ad855a 0x2874006877c8ac7 0xd8408f84ed0b23) (w 0xd86137880c823f 0x1bfc3bb84ef0d39 0x104232bc1190c8e 0x13a432b46898752)) (q (w 0x47c32bca1d001a 0x1dda08fc11f09e2 0x47a34ac6ff0d3a 0x2254582469b89ca) (w 0x13843bb844d018e 0x148c34d85f90eea 0x2c2c58e800d0ef6 0x164a2fcc58f023e))) (q (q (w 0x192c165852300fe 0x15c33586d10d8a 0xb3411781170bf2 0x1dfa03fc11f163a) (w 0x1fc165c6d5001a 0x47c27185910226 0x59c0fd891a80ff 0xb2c33c8777053e)) (q (w 0x2874006845d0dfe 0x1fc08f858f09c2 0x734510407f8226 0x47c271807e8597) (w 0x52a03fc11f09ce 0x34008411f84de 0x4658589f9143a 0x5ae16e811902d5)))) (q (q (q (w 0x26a4102c0c70409 0x4427584a902d6 0x5ae03f8a1d0212 0x4427584a90409) (w 0x5ac1558a1d0212 0x151c50a401180fe 0x1bfc3ba877d0eee 0x81650d89d282d7)) (q (w 0x2874006851102d5 0x287408482eb02d7 0x148403e40118022 0x1f0c2a384ad00c2) (w 0x1d3c32c89a30c72 0x191c3bc87750efa 0x9a4138826f0232 0x340b584eb0022))) (q (q (w 0x59a008c07f143a 0x15ec386407d83f6 0x4642de816b806a 0x4427689f90fce) (w 0xbae08c872e85bb 0x72c14b81870641 0x26fc03882df03f6 0x1f3c2c281e502ae)) (q (w 0x1bfc39987771346 0x248408b85ff05d6 0x11742ee84f3141e 0x1fc16e801109da) (w 0x1bfc0fe8776830f 0x5ac27684f30e5e 0x9c400881190bfe 0x160c286416b830e)))))) (q (q (q (q (q (w 0x160c38241879052 0x1dea16ec79b03fb 0x1c22254c6ff0b06 0x163e3d485118b06) (w 0x1eac3b483e90ef1 0x164e2c1870c8b23 0x2a7429f45f98f5e 0x191e25485f907d2)) (q (w 0xdc229fc53f0e19 0xdc61628a930b0a 0x18a20f3c1e70a75 0x1bfc414892104a2) (w 0x192e327870d0e0a 0x20a432582711241 0x1fc01a81e7131a 0x79e5908011023e))) (q (q (w 0x1e643d482350e11 0x4427689f903ce 0xd42b086fe83cf 0x158600884f30b7a) (w 0x1bfc325c5850eed 0x131424889948cd7 0x11742b08a93153e 0x440f3816b09da)) (q (w 0x13cc532875283cf 0x151c58a45618022 0x79c00884f30ac2 0x1dd42a3877c8ac3) (w 0x1de20f3c1e70ac2 0x4427981e705d6 0xc1c22687c083cf 0x45c1ef86630cbe)))) (q (q (q (w 0xfd41f18491018e 0x187454c8a4a85d7 0x9c438883dd1242 0xf8c17587c50176) (w 0x5ac276811f03ce 0xf7a175c07f0022 0x11342398307018e 0x1dd43bb87c30ef6)) (q (w 0x2c2c0f383e305d6 0xbae008816b09da 0x111430b842105e1 0xe241f883f3042e) (w 0x190c3428665073a 0x464089811707ba 0x1e3c3a283e3018e 0x1ebc3d2877d089a))) (q (q (w 0x2c2c4fc82eb0f3a 0x440b584ed0b0e 0x1aa2175c1e700fe 0x298c19585ad030a) (w 0x90c18e82e91242 0x1ed443b83dd047e 0x17741d4891b1056 0x117417584f30436)) (q (w 0x1fc008816b09da 0x1ea2175c1e707c6 0x55c4bb89d10bba 0x2ec1388921049a) (w 0x1e8438487c7006a 0x79c175845d0f32 0x1fc008816b09da 0x92414b807c8023))))) (q (q (q (q (w 0x914253826f0d96 0x1ddc37f8773018e 0x4403f810909c2 0x442738a1d001a) (w 0x4427886570023 0x1f42008c01109c6 0x130c384407f8896 0x8344bd41098e1a)) (q (w 0x146c1e1840882d7 0xeb410d820d0182 0x916132897283cf 0xbae40c86030c92) (w 0xbc61a580f90829 0x19ba18ec6cd1669 0x4241e1c9b30222 0x2b842ff80350e1e))) (q (q (w 0x9943144109959e 0x1c24382864f08e7 0x129e00880350dea 0x15862c084eb1621) (w 0x276c1a6834b09e9 0x15842de46178bfe 0x185c2ff87e701ea 0x3d63f384a71256)) (q (w 0x21ea2b0c3af1391 0x1fd42a1824b027a 0x158404580f31622 0xebc28d851f08ba) (w 0x24ac07a82eb041a 0x4242538011143a 0x1a2a07ac7e70bfe 0xaa42de41098536)))) (q (q (q (w 0x3d63f384a701ea 0x11e2218c37d0861 0xf0c26144799616 0xd4387870915ca) (w 0x13b4585831c8787 0xc7600883c308f2 0x104c208804d05d5 0x110c20c83a903ce)) (q (w 0x287407a831d0022 0x1c74084865c81eb 0x16f42ea85470f3e 0x129c00880f50552) (w 0x2ba42b187c681eb 0x3d607a8ae50f8a 0x124a084c5891175 0x2b3c175cb0b0022))) (q (q (w 0x1ffc1f181c6863b 0x148c08a87c90af6 0x1c3c38487050e16 0x234c01a80d50dea) (w 0xc7600880f5063a 0xf0e127809513e9 0x14ea23cc4ed0f41 0x158c37a44a7822a)) (q (w 0x1e7a261c71d0e4e 0x16f42ea85470312 0x62650e80110986 0x15fc084896d0e09) (w 0x2ac27580828213 0x16042d880110176 0x2cb405545238e1e 0x141400884eb0106))))))) (q (q (q (q (w 0x22ea041c5810b62 0x148c041453b8832 0x424387897304a2 0x62450e84c30a0a) (w 0x3d418e8011094e 0x4263e6871c8107 0x1f9405d83a90349 0x129c04182a90b7a)) (q (w 0x23ea041c0f5063a 0x20c3d687990a8e 0x2aa041c0f5094e 0x20c1f183e914b2) (w 0x20e00880f5063a 0x1332036c06d0245 0x129c01a864f04ca 0x3d600880350dea))) (q (q (w 0x14fc06a87ff038d 0x3d401a83e315ca 0xd400886cd0dea 0x2be05d80ae81eb) (w 0x13ac38a88251111 0x1bd43e685850e3e 0x31c055809f0e3a 0x13f420c8a5a8313)) (q (w 0x25cc13287cd1176 0x106452d8a9e838f 0x6240e388bb1326 0x4406387e70bfe) (w 0x62605980f500ae 0x12426489e90829 0x71e086806300e6 0xc762de855d12e5)))) (w 0x71a253c8ef0df5 0x2ec42341898312 0xfa41fa80ab0ca2 0x1c787c6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,7121267441558950232111),(8,1116998822741934174),(10,657604719695413264),(11,14362787926),(12,727939572995843260595935985704),(13,9003105606936741445811),(15,95),(17,101167351849095),(18,14429921343),(19,12952485904),(26,516155),(27,64986588856281901023961222),(28,7342335622723857211439),(29,14352192925980401221638),(30,17614299417868618262716115117912145986),(32,584376614251204040031361687691),(35,1080969473349263407),(40,599232500181779688614419398806),(43,95663820357678),(44,39216972464638634777536187064275566730),(45,76473524235177996792119450),(47,1089992620221554834),(53,7933036814230610911367),(54,864787346192793743),(59,1035927976296177703),(62,806203161198420015),(63,1022408932553719911),(65,41875712499087294454457318150903701598),(67,836884343148369394202361643092),(77,1135039060446134318),(81,851243555451494426),(85,14362869846),(86,84122774093878),(87,6752197464743073595478),(103,73148498417721920294625454),(105,8412683683694915371161),(106,12416393279),(109,594269251760900024081905549337),(110,4169446078257234583566),(111,833262149740863630),(112,819754099772031039),(122,41210936217144999832746000980766343231),(130,1139544862318100653),(132,569510451233532417204929691710),(141,103916131229862),(143,1089977224978096297),(147,2028404386284037923462673126735878),(148,133605830877331),(149,873790146729820294),(150,1026919682966642856),(151,873796743799586950),(152,124804368777350),(153,14905419600110310195234),(154,873791246241448070),(155,873793445264703622),(156,873797843311214726),(163,76473413397076021429518480),(165,1089972277175771305),(168,139104932995265),(170,163355310700935027896652610293898863460406),(179,481918149437308975),(180,455617247314543112849207975978),(181,1094492919300546707),(182,3800421136337515962385),(190,6161694439867939160111),(192,797171222059499558),(195,1089970077414260859),(196,22655951781143006094121664112799504470667315388510),(200,873799495061913738),(201,134156727894211),(202,819751349247926335),(203,128654404575370),(204,128654538793098),(210,968389380350853254),(212,299617156619161784526542594073),(216,73148498413213370851410063),(219,4501537032073783025723),(224,75264635322574957832405161),(226,13087727702),(227,58035191511928850269020224),(228,1099011915244781735),(231,599218596354145338991917260814),(232,8892357580805304238225),(241,118209782366271),(243,9150679553479170785427),(244,72544182901655031775617067),(250,8892357563211104788625),(254,126452092526694),(256,355820107844632593),(258,8486331036855090684078),(259,623997044361407791257462661287),(263,100067639189650),(264,133053122248883),(265,133052988022930),(266,74961887282221612415041598),(267,7545363418564829420328417107804242),(269,1094493471136735379),(273,136904567341208),(280,9335174031210683621558),(281,309520977762821076142776508458),(282,576523981135003707),(284,139104060121269),(290,544997681681260569),(297,116010692018355),(298,15369437304),(299,6973445756352803045424),(300,4464575972337149952047),(303,128107534688406),(304,101712409403439),(307,4464634545523806445655),(309,7932933218243229982855),(318,1139547609419391129),(321,1121523315305160857),(325,544971292731105297),(327,8634098644228005576842),(328,1049465171377447046),(329,74961887282221612415041595),(330,76473229078266168074403995),(339,9150161588390504349790),(340,16912867451),(342,869295894897729693),(348,1080943079298834479),(349,508942495712141337),(351,119304595710031),(354,1117010365533331514),(355,40213325529248409982196393638733414534),(357,797195961876471822),(363,10402971706),(366,133056343007334),(370,1040449725516931207),(373,614091407983961829719340433502),(376,14765645963),(388,76473745663674070997852354),(390,15705333967),(396,14161174670),(398,2596450523211174877942812047294511),(399,1035947225669755014),(400,549472143847866410),(401,1094493471136465043),(410,1117012018358452376),(416,76473745663680668939780273),(423,1053955576194228362),(424,7158165463545855164550),(426,941365585442832528),(427,14094540954),(429,517946396499173398),(431,576525630670880827),(432,1089998116370178217),(435,8523422700980447428758),(440,9150639020530688024665),(441,1035941169831927866),(442,16980197533),(443,9335174031210683580598),(444,79173092532240),(451,103916064104594),(453,100615448510550),(459,131955422773392),(460,117112015798416),(461,563014832191422523),(463,463918595744325646),(464,133050571644944),(472,1089988771796639890),(473,42041886280970014250817021570335572137),(474,7545363418564829420328417107542066),(475,1121529913046376658),(479,83571139043352),(481,1089987120582672534),(482,9150512881256066572303),(483,8855364996965891448886),(489,73450730012249808406995078),(502,792729753094504599),(503,626472924476817976968210743453),(508,8412692696941886718105),(510,139103590416540),(512,9187505488733100589209),(516,9150553451042148909206),(525,76473745663681218561597640),(526,123314123386407213708361757),(527,1121529913448792245),(531,1026942224498704541),(533,127008090284167),(535,9335079443521531822237),(536,932356183070220359),(538,3800466176182080364561),(539,62128917282895),(540,1139543762806513837),(541,118209782177926),(542,7895909108658951888924),(548,62128917250127),(551,626472924513734003457416249532),(552,9334975834338937225364),(553,100616656593031),(555,1139547609419415733),(556,16242229475),(558,15705358563),(559,4501523500931586908202),(560,133051108515864),(561,35666521691353802938302489),(563,16711983320),(568,174244844882623542533749724119440925270030),(569,4464621029226963279897),(571,1040432681274695830),(572,131953140301930),(574,9335151511563211866289),(575,1053959970750283865),(580,8929151952371149299727),(581,8596714219736106721327),(582,100615448510488),(585,7084333421016562712670),(593,1117024664621465768),(594,1080992019110232232),(595,133054732394574),(596,16241352800),(598,1139544861915488429),(604,436896998114123801),(610,134156727894231),(611,562985691509047338),(612,1080977169931051089),(617,8929021365024385925136),(620,1085495067303846033),(622,1080994218401956012),(623,1135037413930541228),(638,128653062004760),(640,1135041812513890484),(646,1089970077414260850),(648,131949650665584),(654,4722911482202070384665),(659,508960090515767313),(660,626472924366146514227314466984),(661,9335174029561348661427),(664,105561371598912),(669,995348850271780929),(670,4464580493531110973495),(671,136353803870266),(672,623997044361407791257462669479),(684,123314861355260900778098742),(690,4464643554371925901368),(695,16913465473),(704,16913350779),(710,1139544862318362829),(711,133057014095984),(712,1117024663345430617),(713,136347697217651),(714,8412584591307564245127),(726,564559297937638673671957897362),(729,70729134109445421756694666),(731,563003286044147741),(733,614091403925340326695868522543),(735,16913006721),(738,131950053400672),(741,66524816007216),(745,14351864145614343323654),(746,136354877857850),(747,14942159955973048975366),(748,14315123789751604543522),(749,15089887040847405711394),(750,1139544311555612853),(751,3318043),(752,136349643120727),(753,9335147005214604058805),(754,1139547611231617208),(755,3350823),(756,118209782169742),(757,126456051982423),(758,1035908187906162790),(759,1053957775351300234),(760,544997681681326127),(761,14942313105852063088706),(762,1089951383434608754),(763,15052993570294320398402),(764,136355683197048),(765,9335147001364232749195),(766,3187027),(767,136353804386393),(768,133605428011155),(769,1080944184179867760),(770,702641815480746012),(771,1116972981198831736),(772,1053922586415644778),(773,1089972277175812262),(774,76473745650166568704188588),(775,9187577548526832779416),(776,139104060383445),(777,1859759),(781,7600923311625707651136),(782,136355885244595),(783,1121523314298642585),(784,1080959577744998449),(785,139104127639709),(786,614080524773717556881762533468),(788,4464621029226963206169),(789,9335151504963860447420),(793,5132066196407620016681475903127746),(794,8855364976073895190575),(795,4722911475606074622008),(803,1117025762857148505),(804,684627416971264024),(805,128651115626555),(809,9039481123398356762680),(813,2914864813214439620625),(820,463919145969926223),(821,15704481888),(825,119311374590104),(827,133605092409483),(829,864790096045736000),(835,1134992872366907451),(836,133605428486346),(837,4464548950739855573017),(838,819735405792378934),(840,80273610948666),(841,824250001341440142),(842,8634004047190588522543),(843,101716839293074),(844,927821796849270862),(846,62264992854384571494826031),(847,1099011912761753775),(848,80273610948704),(850,824256598411174023),(852,1026919683100868776),(854,436884901942657053),(855,1035943925054292115),(856,121503618965583),(857,1035937327380496551),(858,1135006073687965820),(859,132500815487022),(865,15369650290),(868,864787345521631296),(869,1085473625686335657),(870,12886327359),(877,16443400371),(880,126458199982199),(918,1089999766509543502),(922,563003284097818672),(932,73148498417721920294600872),(936,927840490828922958),(970,118209245298823),(986,133605160050886),(987,783705507583754289),(988,118211594363033),(989,1116998273120706712),(990,508960089509019718),(991,1026942225639678146),(994,1117019161626460249),(995,1117024659184681049),(997,8855473062466563088465),(998,4722915988551550877758),(999,7158165463547801387146),(1002,124806650757288),(1003,100617260548153),(1004,8412670175645416308881),(1005,3800308532600855978026),(1006,4169401045560502714415),(1007,8855139778499468304443),(1009,1026919682631073959),(1010,126458199482487),(1011,136354878636151),(1012,118761685434439),(1013,7600923328665922953231),(1014,136354878374007),(1016,11677474879),(1017,117660630130774),(1019,4169256928722152669222),(1020,118211527385238),(1021,968389382498336903),(1022,8929151952371149840465),(1025,101717040849042),(1026,139104596893867),(1027,4722929468561355661368),(1028,1139547611231568050),(1029,851266649557827642),(1031,968374534997622918),(1032,576496490458341424),(1033,12885958714),(1034,76473561164692741804105885),(1035,1134987379708313724),(1036,864771402066083904),(1037,1080992019110232231),(1039,657604169670852686),(1040,4722803383716721319953),(1041,1121502422705234089),(1043,968374537145409671),(1044,98967590600762),(1045,133605160050823),(1046,75264635363083714307678358),(1047,1802435),(1048,16980418780),(1050,9335079443522337177794),(1051,1117010367546597430),(1055,14315123807345938333762),(1056,16980418748),(1057,16309330098),(1058,139104597278893),(1060,563012080190840879),(1062,968374534997680271),(1063,7932924192900087103622),(1064,96217603424395),(1065,14430003350),(1066,1117025761380720704),(1067,136351656632416),(1068,1085473625686343855),(1069,1139547611231699122),(1070,1116977929001156728),(1071,9298028305192797995054),(1072,1139547611231748312),(1073,16644964481),(1074,16644571265),(1075,136351656714294),(1076,120960373612683),(1077,62266099870727869073277062),(1078,1035913683047817277),(1079,1089956879381569597),(1080,563012082338488349),(1081,75264598406562216347639958),(1082,136354877939814),(1083,16309330130),(1084,76473745632148872733720770),(1086,133056343752823),(1087,16711983288),(1089,10067493003),(1090,10537320590),(1091,1121523863249158325),(1094,453131393819343980140637315086),(1096,8855401009271242760281),(1097,3800425643785434161174),(1099,7084382990303103352984),(1101,8412683687543608770754),(1102,36876591452328370553446455),(1104,797171222059499534),(1109,8633945489401927565418),(1110,3947882487389488463886),(1112,1974499),(1113,1139547611231781052),(1114,752166015869927494),(1115,8929048386624566739079),(1116,927820695659610193),(1118,8707655931444491026493),(1119,9039481125597648617532),(1120,8486321992267675230262),(1121,10402971744),(1122,76473745663680668939780263),(1123,7195099482442733838508),(1124,1135019269840666778),(1125,35666890743346460969328665),(1126,797207507151339576),(1127,1022384192871030826),(1128,138554572234864),(1130,4501487472134567878682),(1131,1080990368768385136),(1132,1035945572509343772),(1133,1117021362126258219),(1134,9187577558973266985127),(1135,129207381500043),(1136,4501537032073783025726),(1137,53332488683585),(1138,1053942371987087403),(1139,436884902144081976),(1140,3800308532600788828174),(1142,1139544862318485692),(1145,35667111987164711735410735),(1146,1139544860908757149),(1147,4722659250934244638749),(1148,1121502422369714342),(1150,1121523315238314134),(1151,9335174031208804188328),(1152,1139544862318485724),(1154,36876591447815424003498039),(1155,430846659170215002625785806862),(1156,594266228929643971420855869454),(1157,1139536064882999490),(1158,9335079437474352136386),(1159,1094503367748239538),(1161,1117027414004408500),(1162,133056343490679),(1163,106663836344454),(1165,133605831139506),(1166,5571448169104933314598),(1167,9039454100151123722290),(1168,1139516820946280621),(1169,7896134288640320413774),(1170,1103483076057931942),(1171,576522881220673615),(1172,1090000867967975594),(1174,68723839295536),(1175,6752183951195412414550),(1177,869298094524981415),(1178,1597594),(1179,70428415467721786926940354),(1180,1053963273178300620),(1181,113809252540462),(1182,85221413273658),(1183,455617247314754782582188408879),(1185,1089954680358510679),(1186,8486326530506415587462),(1187,129205501804608),(1189,1094498966614499475),(1190,14429610126),(1191,2914864813214439653393),(1192,601702334265841999153923293240),(1193,7084252354570109820987),(1194,133056410607751),(1196,563012080190840849),(1197,133605092835482),(1198,1026935627563204762),(1199,118211594215559),(1200,8412710711340798935190),(1201,936862535503896711),(1202,4612235521361185693788),(1204,4353895520541424107599),(1205,544988887534731344),(1207,1139547611231781084),(1208,73148646153821141134328012),(1209,62126769504303),(1210,4612217505313006010430),(1212,73449696845934305800806534),(1214,133605160050838),(1215,139103993176218),(1216,576496490391142429),(1217,553996086655246361),(1218,136905573990569),(1219,118211594494102),(1220,8855405545307201470523),(1221,76171514204269011489185942),(1222,1139516820879220912),(1223,8855491110951476633678),(1224,544971293200973880),(1225,4501537040869876047934),(1227,120960373383315),(1228,1121529913046393045),(1229,15705333927),(1230,9335169527061703000269),(1231,8412683687543608795336),(1233,98967590600800),(1234,136903225057464),(1235,3579091732100301332494),(1236,869298094457921712),(1237,10335526995),(1238,16174809151),(1239,995365892903387224),(1240,1116991675178483832),(1241,4722929486155689426973),(1242,576514084523606095),(1243,576496490458251311),(1244,972895730904776839),(1245,113809789468811),(1246,4722911480553876947000),(1247,869295345343209638),(1248,4722911471757179977815),(1249,129207381934285),(1250,118761685926023),(1251,1121530463137489065),(1253,517946396499173414),(1254,69521204589670402503540930),(1255,1080994218402029740),(1256,1080962878159519856),(1257,8486331036855090659496),(1258,15906521293),(1259,126456051982451),(1260,1053941280395296891),(1261,7453178230496528416856),(1262,35667112131297494145056847),(1263,950360688727310483),(1264,1121529913046130869),(1265,1121530463808970968),(1266,1094503915960090771),(1267,4612122919274195460125),(1269,76473745663678469782438082),(1270,7121276478999942758446),(1271,9039994568394855858318),(1272,4169428084752130891850),(1273,4353900032388126924879),(1274,1089971726278901906),(1275,1121521114201645228),(1276,16242262139),(1278,9298194954321929101383),(1279,115462748348618),(1280,1040450275608510671),(1282,101167352135827),(1283,9187505488733838868674),(1284,75264635363083714307678375),(1285,1121530462130938039),(1287,133603012305043),(1288,8486430115490425069607),(1289,1121530463808970936),(1291,549472143847800858),(1292,11677458478),(1294,11677712430),(1295,36876591452328371157786706),(1296,481917598943272974),(1297,4243237584543737667631),(1298,4243215040154167599151),(1299,1139547611231748280),(1301,576514084456497177),(1303,4722875425365827223599),(1304,833236304170303536),(1309,9335151511563212128460),(1310,122105197422654854925770786),(1311,1974318),(1313,15704481907),(1315,9335169527061367455956),(1316,1139544311555858642),(1317,1035926881885814886),(1318,103915527168138),(1319,118761685926041),(1321,133605831155925),(1322,1139544311555596466),(1323,1094492920508293259),(1324,1094493471136735385),(1325,129207381475467),(1326,12214329391),(1327,128656685883470),(1328,1094500068206264470),(1329,133606300901577),(1331,1139544860908757171),(1332,1121523865061171353),(1333,576514084523597841),(1334,9335174027911947329752),(1335,4464621029226963197977),(1336,963853889651286074),(1337,57126467852216594332057647),(1338,118761685852295),(1339,1139547610493149365),(1340,1121502422705299632),(1342,134703060787329),(1344,9335079437474217869466),(1345,133055269232695),(1346,70376932425790),(1347,1121523865061089449),(1348,576496490458341432),(1349,115462278144147),(1350,1117021358501781547),(1352,4501487493026295537711),(1353,136355146326136),(1354,1121529912375124149),(1355,1139547611231649980),(1357,9335151511563211907253),(1359,128658296496230),(1360,873796744135131270),(1361,1094498968359321746),(1362,436884902144081968),(1363,9187311815255613735056),(1365,16912441451),(1366,128657222754390),(1367,8486470663288824971398),(1368,8486470661086043594886),(1369,70376932425787),(1370,70376663965755),(1371,1094498968694866066),(1372,138554572284001),(1373,70725702501573574665822246),(1374,128649303285803),(1375,13892403296),(1376,968391031765778567),(1377,128655075270710),(1378,914297801746956330),(1379,1080992560945946667),(1380,101167352037529),(1381,1080963428250927248),(1382,1135006073687965819),(1383,16913416315),(1384,1117010369157455950),(1385,69823878766432928203858114),(1387,73148498413213370851410054),(1388,9335147007963584495797),(1389,1053968771004162154),(1390,1139543209829400749),(1391,8855473044873370263623),(1393,9150512885652569923662),(1394,1116976276981882938),(1395,1139547609419407541),(1399,9298239962829606887517),(1400,9298122867041077305433),(1401,614090802635468669987398074460),(1402,1135033564296872055),(1403,8486186877131357364311),(1404,1089975026022015142),(1405,6789212565475876470904),(1406,626472924476817994559859818664),(1407,133055269265494),(1408,626472924476808980763803721880),(1409,131957099815024),(1410,69521167673662056447795350),(1412,133056342990967),(1413,136355684073591),(1415,8929151952371149709393),(1417,1135035757279698987),(1420,73148498561854700757827734),(1421,73148498557333508340236377),(1424,74962330076136975482208318),(1425,1117024656970113136),(1426,1080990362393010288),(1427,1089997567486255182),(1428,1040450275608486038),(1433,8855504605810728960144),(1436,623997044361407791257462694068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400117 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160c38f89e50e45 0x71c30d87cd0b0a 0x1c7400888190dea 0x71e0c480f50022) (w 0x2ac1c5821b109d 0xe82261c3e307d2 0x1952266c015141e 0x434266806f022a)) (q (w 0x9441328381091a 0x1be4b98527088e 0x1184266c3ab149d 0x130c055838b125e) (w 0x1bc1f183e907ea 0x4ac125406f8f9a 0x1bc02b424b825e 0xebc590406f8022))) (q (q (w 0x2aa261c53b0826 0xf8c1f487c5099a 0x2aa261c0110986 0x14ec1f183e90436) (w 0x160c3cd83af0826 0x1bc38285ed0986 0x3d40e381890022 0x111c1c0894680df)) (q (w 0x2ac52c86508313 0x6241f183e907ea 0x16142c1871f0e46 0x2aa0c4c6f50212) (w 0x71e1f183e907ba 0x1ba261c0f71031 0x22c4a244cd81f2 0x1bc3e685ed0122)))) (q (q (q (w 0x1cea291c4cd01ea 0x92c34c835f09d6 0x12342d880f70d22 0x111c12882650702) (w 0x1922125c05712e6 0x17d2057c08b015e 0x24c1d486910b06 0xfd405580af038e)) (q (w 0x1334291824b07d2 0x4407a806f0312 0x10542c889ae80df 0x1e843d4834d12b6) (w 0x3d43e685850b06 0x3e403787990e12 0x147c25e8416815f 0x1e843d4820d075e))) (q (q (w 0x1c243e685850b06 0x1f5c4c841898c06 0x3cc34082990497 0x180c0c480910116) (w 0x4439080f5015e 0x1be03787990e12 0x10b432e886d0d15 0xea453084130176)) (q (w 0x1f9458485470f02 0x2be00881090b7a 0x10541a6834b14bd 0x111c22183810832) (w 0x62627684fc8213 0xea4266c4ed13f1 0x2ac0c480bb038e 0x2bc08483e907ea))))) (q (q (q (q (w 0x1bc07a80830022 0x2be1d2851a8107 0x1c12041c0f90105 0x36404b40bb8526) (w 0xeb410d816b03ce 0x3042de8b09041a 0x3d43e685ed0176 0x13b430440bb8106)) (q (w 0x27e2084c6910b0a 0x1bea0c4c45d0252 0x13b40c441c78b06 0x20c03780bb0212) (w 0x79e3e685ec8177 0x1f3438e87e711c1 0x24c0d2801101ea 0x1bc07a81e70116))) (q (q (w 0x147a0f3c0bb0106 0x1244266824f00fe 0x21b4125407f8b62 0x24c03f871d01e6) (w 0x79c08480910116 0x3d400880830176 0x10b4209407f80de 0x1e6407a87cc8107)) (q (w 0x161423c40bb80fe 0x1fc03780bb0e12 0x1c9416185bc80df 0x298203fc6d30022) (w 0x1fc3f38b0b018e 0xa9a03fc06f0f22 0x1c42f440bb80de 0x2ee03f80bb0fce)))) (q (q (q (w 0x3d603782930e19 0x55c11480d90511 0x5ac10d824f012e 0x2c84060820d075a) (w 0xd405d860701ea 0x1bc008807f0e1a 0x76427686d280ff 0x105421686850d5a)) (q (w 0x2a4c2bf834d0f66 0x1d6a04bc7250e1a 0x105c20c8349086e 0x2a4c2fc83af0826) (w 0x1bc3d580970c0e 0x3e403fc07f0022 0x1be03f806f10ba 0x2b5a03fc09513bd))) (q (q (w 0x89453340978d5e 0xc9c19580e28177 0x3d614c8a1681b3 0x42603784e705d5) (w 0x2ac1d480c707b9 0x79e22183e307d2 0x1b3420983a90429 0x79a10ac0110212)) (q (w 0x4408482150832 0x27e2084c06f09ce 0x42403781e789c2 0x27042f480aa842b) (w 0x147c20c812f0092 0x117449a8413082e 0x277452f42298312 0x2ac4ed85b10696)))))) (q (q (q (q (q (w 0x4454f839d0752 0x4dc09a89d88497 0xea405583e90496 0x24d400881890452) (w 0x85408485810bba 0x15fc1b9410988ba 0x1384084418993fa 0x108c338410980de)) (q (w 0xd449e42158e4e 0x2c2c08480f90b7a 0x288c391422993f2 0x92e38f871d0dea) (w 0x8a603784e10451 0x3e430485850d21 0x443f384928527 0x147a149c1090526))) (q (q (w 0xa4a049c0910126 0x8a422e80930876 0x42603784e70212 0x1ba114c57f0eb9) (w 0x2982084c10909c2 0x144fa42938182 0xbae00288b6854f 0x3e44dd43278192)) (q (w 0x2be29980ae86e7 0xf6a23cc3470821 0x17a2174c2ed05d2 0x30455844938122) (w 0x11e623c89388a47 0x1bcc31689590dad 0x37603080dc8a77 0xc8a2a1c9730f11)))) (q (q (q (w 0x3e452d4323817e 0x1ed41748ad28abb 0x261444b85188ac3 0x13ac22e45638aea) (w 0x162614b88d48af7 0x2a8a2c8c0a506b5 0x16f617782ed0026 0x1c322fcc54b0dd5)) (q (w 0xd440345cb8b96 0xe6e00f839a8c2f 0x1e92221c01f0885 0x7c41045f98bf2) (w 0x195e24e8a868c37 0x1a6e39285470e39 0x1af63a985550dbd 0x1afe3cb85550dd5))) (q (q (w 0x1bb234bc08d0d2d 0x1112363c7990aaa 0x151c3cc4445803e 0xa642a386848d9b) (w 0x7c57946cf90da 0x2a8c046851e8dab 0x1b343d546fd87ba 0x6de00f81b68d9b)) (q (w 0x1c462e685d10e41 0x1cbe3a785c90eb5 0x62c46d85c90eed 0x1c8239dc01f143a) (w 0x70422e47458fbe 0x1dc61618a2e8ec3 0x1e3e3a785c30eb9 0x1e6e3cc814f0dd9))))) (q (q (q (q (w 0x171655c85c50efd 0xd02036c06d0219 0x1f5457e417b82f6 0x152c2a887ae8f83) (w 0x1bbc2a286f08f87 0x7c1e547c58f86 0x111e00f84468797 0x1102293c01f0a4d)) (q (w 0x7c21f4441803e 0xf3e00f83ce887f 0xf321e8c01f07a1 0x7c1b543cd803e) (w 0xdb600f836c86d7 0x16da1b4c01f06d1 0x7c01e45b7803e 0x8d600f8234807b))) (q (q (w 0x279a02bc01f00ad 0x7c4ba47c9803e 0x1f4e00f896a8fa3 0x28721afc01f06bd) (w 0x7c31247d7803e 0x1f7e00f89928c4b 0x323e6c01f0f99 0x7c238400d803e)) (q (w 0x1f8600f89a688e3 0x423f2c01f1365 0x7c0844011803e 0x1be00f806e8213) (w 0x276a18ec01f0639 0x5443d8401f803e 0x1fbe2e685c30f52 0x64a3faca210e15)))) (q (q (q (w 0x1354182819385de 0x1ffe418896f0a5a 0x2bea400c4e108b9 0xe741e548078416) (w 0x20761ce83cc901b 0xdaa410c52f1309 0xc2c1e7436b8676 0x20ce2d781ba904b)) (q (w 0x245241cc4f10949 0xdb241dc22f09de 0xf7c3fe8489060e 0x20ec3ac80b5022a) (w 0x1ea43e18a8307fe 0x245427886d109c6 0xfcc2fb43ff845e 0x185c38545f787e2))) (q (q (w 0x1f0e11582848c2f 0x198c08c82bb0e45 0x245427886d107fe 0x13c402b47fd845e) (w 0x16e43fe8489107b 0x1ff641d822f122a 0x13c436881db0fe9 0x46432084e90f46)) (q (w 0x1e8e3fe822f122a 0x24542dc82bb1079 0x198c3d18723045e 0x138c48a42bb87fe) (w 0xaee15d87a9045e 0xffe13689250ae9 0x28c23d1c9730da1 0x1fd60ef85b90b56))))))) (q (q (q (q (q (q (w 0x52436884890379 0x77c3fa824d08ee 0x190415d86ef0b72 0x1ff627187a88feb) (w 0x16ac00681d90e45 0x20ee3bd82bb0dde 0x72c0408241006d 0x9e4286818d00a6)) (q (w 0xaec377832704da 0xc9e06489b8806f 0x934423c81b0aed 0x2176490850c9097) (w 0x11dc1248207044a 0x16ac0068057049a 0x1bbc13985b90ef6 0x13c443e42078576))) (q (q (w 0x16ac006883c90db 0x1bbc39185b90ef6 0x149c269483d8576 0x3402b822d14f2) (w 0xaec37785ab0e46 0x134e1f1877b0b72 0x15cc269885d0a01 0x20f443e83fb094a)) (q (w 0x1dec2d5800d00ae 0x1c8c13984f70b72 0x81a269c2bb0dde 0x3402b824d02ae) (w 0x9cc2dc877b0b56 0x13dc06382bb0dde 0xaec37787231416 0x16ac006805710da)))) (q (q (q (w 0x1bbc39185b90ef6 0x31c12642078576 0x20f40ab887d0a03 0x15c139820709a6) (w 0x1bbc2d58723001a 0x81e2dc877b0576 0x1bbc2d580110e45 0x1ea2103c2070576)) (q (w 0x3402b820709ce 0x1bbc2dc85ab0e46 0x17d2103c77b0576 0x31c43e44d38182) (w 0x20f615d86ef09e2 0x139c109822511b9 0x13c441e8249049a 0x217600582bb0dde))) (q (q (w 0x2174095807f0349 0x1d0c278887d02be 0xaec377883d049a 0x134e06484d2834b) (w 0x1d0c3c68a0707b9 0x69411f823d0786 0x20f643682bb0dde 0x20f4228886f11cd)) (q (w 0x16e410980910112 0x143412882070ef6 0x1bbc0d2827704da 0x134c43644518576) (w 0x134e15d86ef049e 0x148a12fc25f0949 0x57c095887d09e6 0x1d0c22884d302c2))))) (q (q (q (q (w 0x239a228c2bb0dde 0x1fe41c944d3852e 0x72c0d9835d0482 0x19040328053006e) (w 0x1ea416a81cd03be 0x9442dc85ab09ce 0x1434228818d040e 0x1bbc0d2827704da)) (q (w 0x13cc278887d0576 0x69412885b909a6 0x185a01bc2070ef6 0x81c0d282510b56) (w 0x2c2a01bc0370f62 0x1d6201bc03709e2 0x16ac223838109de 0x250c43e80538ef6))) (q (q (w 0x1bbc05980c70ed6 0x31c43e87fd0576 0x552032c2bb0dde 0x21f20aac3f507e2) (w 0x1bbc03280371632 0xf8c0c6c4e30576 0x143578aae834b 0x3c43f286828483)) (q (w 0x1dec2d581b1021a 0x21f42728241034a 0xaec377803700ca 0x19401b8ad6834b) (w 0x27ba1c9c2bb0dde 0x257c206858d0ada 0xe4c0d889f5021a 0xaec3778065006e)))) (q (q (q (w 0x6343c68b0b140e 0x6943d8887d0e86 0x6342728240831b 0x1bbc032803710fa) (w 0x1daa0c6c4e30576 0x21bc4db41a59652 0x20ec10385ab021e 0xdc368818d0f52)) (q (w 0x149c1f181a51286 0x19043d480650ef6 0xc7422341a5831a 0xc762d885b90b56) (w 0x1ea40d280650fe9 0x1ea20d2c207031a 0x10da029c18d00a6 0x198c1f981550842))) (q (q (w 0xf2408881150d06 0x69423687410f16 0x6343d4877b00a6 0x4544a141558576) (w 0x6940aa83938ed6 0x2ca41c9415580a6 0x14c1f181550eb2 0x1bba029c065034a)) (q (w 0xdc03282bb1636 0x212a0aac05310fa 0x1bbc1ef830f04c2 0xdc36882070576) (w 0x2c2c0c687a900ca 0x1aa0d2c05310fa 0xdf4320843b0686 0x1bbc2d584470a4e)))))) (q (q (q (q (q (w 0x6343d4877b0576 0x17a40aa805310fa 0x281c15d86ef00ba 0x1d0c43e878d034a) (w 0x16ac44680531616 0x81c15d86ef0b72 0x6343d4883b00ca 0x9320aac0370da2)) (q (w 0xf7c2bb83291036 0x1ea4368820704c2 0x634029887d1616 0xaec377803700ca) (w 0xdc1f18446806f 0x1ea40aa87590702 0xde3bd85ab031a 0x11243bd4053950a))) (q (q (w 0xd243ac84e10f52 0xf8c56789f906ea 0x55616187de80cb 0x6361c085cf088d) (w 0x6962e487ef0f5d 0xf42103c6a51289 0x148428e42bb813e 0xe4e18485e4861f)) (q (w 0x1422228c0350de9 0xec2269c5ab0b52 0x17444d143198632 0x173c38c45098cf6) (w 0x1394286c7110ef2 0x1c8c51286d88a4f 0x289437146178e3a 0x185a341c7750ef6)))) (q (q (q (w 0x142230bc6830ba2 0x1a0e0a2813f0286 0x1a9639985d10e25 0x1c463ba85d10e39) (w 0x1d063bb85d10e3d 0x92c22685d10ef5 0x62c38885a9095e 0x1b62125c8130e82)) (q (w 0x29b2257c6e30ba2 0x1744391478b8936 0x9b428447df8ef6 0x134a3f7c61704ee) (w 0x17443a744d3889a 0x25c23fac5270e2a 0x200a2cbc52d0b2e 0x87c04a850904ee))) (q (q (w 0x21942df885b0a2e 0x21942b982510fde 0x139c02b88b109c6 0x1fbe40985af0a1a) (w 0x149c2df84d70b2e 0x165e28684e110ca 0x22cc3fcc1a70fdd 0x165c281824b0a5a)) (q (w 0xbe417d833307f6 0x138427188650b7e 0x16bc28684e700ae 0x211427c87ee8497) (w 0x14342df890b0b3e 0x1f7a27cc6a50d06 0x204c27c852d1446 0x138c38888650b7e))))) (q (q (q (q (w 0x139c02b84e10e82 0x92e12585af0a1a 0x15a419988350b3d 0x1a9434188650a06) (w 0x92c26086110a1a 0x1fe42d044f98b7e 0x13fe28684ff0b7e 0x15a62d585a91139)) (q (w 0x204c2b480cf095d 0x15b438887df089a 0x13843a085210a5a 0x14e428684e309ce) (w 0x92c26084f909fe 0x24e2067c5bf10ca 0xe3c1dc824b89c2 0x1efc286852703a2))) (q (q (w 0xe3e34186a5019e 0x1d041ce8521143d 0x16a427084110b3e 0xe541ae83550b56) (w 0x149c1cc87ff0fbe 0xd5643285bf0a1a 0x138450b818b0e81 0x204c28685a9052e)) (q (w 0x138c1aa871086bb 0x1a943df850d071e 0x33e067832d0d06 0x10e021804f06c5) (w 0x1172196c0ff056d 0x13b402b436388f6 0x13541ae85a4871f 0x39429384e11272)))) (q (q (q (w 0x24e21aec5bf0826 0x15a1cac4d50996 0xd762d784e706ba 0x1140d981ef154d) (w 0x48a022c34f009e 0xac00e83390722 0x3e409b80c3054e 0x1424022841701ee)) (q (w 0x94430b865704f2 0x15dc02b85390b36 0x138c27084e70ae2 0x10b421485270b5e) (w 0xd74485849b10c2 0x16fc06786a50d06 0x8e42bc401d9026 0x11606785bf14fa))) (q (q (w 0x14341ce801d10c9 0xd74485849b14da 0xe7443286830d4a 0x13e28680cf0b7e) (w 0x16fc43280cf0f15 0x1a0c1ae890b003a 0x16fc432850d0d4a 0x1c4429084d2803b)) (q (w 0x1f7c3a084e30ae2 0x132c43280cf10c2 0x27cc3f941b38b7e 0x1c441d187df089a) (w 0x126c24a83050836 0x132c3a081b3091e 0x13c28685ab09aa 0x16fc352868310ca)))))))) (q (q (q (q (q (q (q (w 0x287c3a041b3803a 0x163427087df0a42 0x21e4485841b0e22 0x16ac2d4849b092a) (w 0x16fc352868310ca 0x1c441aa850283df 0x13642d284e3034e 0xa9e2df82f90852)) (q (w 0x15dc06980c70509 0x1384192897107be 0x149c2d281a70a06 0x4ec02280cf10c2) (w 0x16fc153887905f6 0x34e34186a510ca 0x81a142c59b0ae1 0x1abc1d885e9018e))) (q (q (w 0x15dc02b82510c2e 0x21842d784e309ce 0x81e2df8865019e 0x103414285a10db6) (w 0xa9c43c82fb01a6 0x219406786a50d06 0x81a069c8130b7e 0x8444098425081a)) (q (w 0x218406985090cae 0x21942df8045019e 0x81c48f859e840f 0x142432b84af0406) (w 0x16ac2d4881301a6 0x7bc43087df008a 0x1434027801d0366 0x762df8865019e)))) (q (q (q (w 0x1ec4a280910219 0x11605e800b000a 0x2a1400ec01d0fe9 0x1bfc47b8678809f) (w 0x1bea067c01d0e32 0x94408282971512 0x195c57387510aea 0x1d6455a86fa81a7)) (q (w 0x1c54069852d164e 0x34e272801d09c6 0x145c28c827d04a5 0x416069852d0ac6) (w 0x1af438a82c11509 0x138c27280d30dbe 0x41439640d3803a 0x139406984e108ba))) (q (q (w 0x102c25f40d389c6 0x1d442688805108a 0x145c1bb826d0306 0x4162f288610a5a) (w 0x11d20c1ca5f094e 0x16c426889f71422 0x22ca0d9c44b0ea6 0x740ec81b304ae)) (q (w 0x94422c85b50e2a 0x184c36041b3891e 0x11642f288610366 0x34c3ab8a5f0306) (w 0x129c22a810481a7 0x2a12069c0d314be 0x154c54241058586 0x6ce20c88e28307))))) (q (q (q (q (w 0x11120f7c227110d 0x9ec20f42078712 0x15c43e1857684af 0xa9e5298820850b) (w 0x81a1a7c5c11509 0x14842b242078b9a 0xd7620085e486ab 0x15921c8c1410c19)) (q (w 0x9744c8439984c6 0x6fc0f482b88763 0x170c3f241bd837a 0xae607b868c83d3) (w 0xee606080c90c05 0x1bbc39185f10f5d 0x11d61d48914883f 0x12560d7859d09bd))) (q (q (w 0x742b7843910c5 0x12be12889ca8873 0x193a25fc5511565 0xda26cc6ff1456) (w 0xccc25244df8a9a 0x13fe1f4844289f3 0xa36169828d0fb5 0x1d0c182897f13f1)) (q (w 0x1122169cacf0f1a 0x10bc209450987d2 0x1122286c7430f1a 0x1d6425b88790c8e) (w 0x27e448083490f52 0xef41ba82ff0ef6 0x1e34217850d05a6 0xcc07142d38e86)))) (q (q (q (w 0x20c53a899e85ff 0xd14032878d01e2 0x20a032c9f906ea 0x1942fa80f30756) (w 0x4443f0864080cb 0x1d6418c805d0ef6 0x19404182d305f6 0xdd419d89f90692)) (q (w 0x1dc4384406581e2 0x16a4276805709c2 0x202c14b89f90b6a 0x169403285830b0e) (w 0x1964fc8623085a 0x2a12079c3e9088d 0x26ac1e642d389be 0x153c01b43198886))) (q (q (w 0x10be1618450877b 0x2a1225bcaf10efd 0x1de2286c01d085e 0x22e43bc45279122) (w 0x172400645638992 0x9a44d189b113da 0x15fc3cf456984de 0x21c433745798e0a)) (q (w 0x5cc0bd860a8b2f 0x1ddc03088ac82f7 0x1bfa2dfc6ff0c72 0x17c646d873b0b92) (w 0x17d639781510f1d 0x1bea306c3eb1195 0xb2435c84f3006a 0xd437f4611806a)))))) (q (q (q (q (q (w 0x10bc2d7800d0c2f 0x184401a8a190dae 0x10be01a86fb09e6 0xd3a18fc3d7063d) (w 0x2abc3ae874d0aa6 0xaa427987570ea6 0x89436d8afb1242 0x20b423b815702be)) (q (w 0x156c217824d0492 0xfb21a7c01104e6 0x22fc50443d78486 0x13b44c783d711f2) (w 0xaa43ae82970342 0x9cc0f0892105be 0x26a2154c34f0022 0x28243a8822d0386))) (q (q (w 0xaa4008827302ae 0x15cc19988388387 0x7942d683ff044a 0x234395827310fe) (w 0xc621ebc01111f2 0xea43a689230aa6 0x3fc081874f0826 0x207207fc2bd023a)) (q (w 0x1d341f185170aa6 0x3fc1c985e50a5a 0x46c57c84ed08ba 0xf5c27882df0ea6) (w 0x21fc39582a90386 0xd3c04f801104e6 0x1edc55d40ff89e6 0x46402b86ff0ef2)))) (q (q (q (w 0x52402b800d09d6 0xa5c0b38abe8207 0x14b423e411b8dfe 0x1dfc14f8168823b) (w 0x16140c581130cf2 0x3413986ff0eee 0x13ac08e8a79039a 0x9cc53c8acb0c16)) (q (w 0x15c08181190022 0x23e40fd800d0236 0x40e02b81030022 0x15c081800d0e9d) (w 0x29e207fc42f01fe 0x22b2081c2af03d6 0x27bc37f877700ba 0x46e12680570292))) (q (q (w 0x231408d84eb0e9d 0x9340ab815d11ba 0x3fc2e6826f085e 0x1bfc49f87768237) (w 0xa5c3a784eb0f6e 0x55c0b9805705be 0x9bc08c85a9085e 0x101a0b4c0ff0b9a)) (q (w 0x13ac22e8393054e 0x12642968193027e 0x289c2f280d70666 0x5a4305874f0387) (w 0x4f407f85cd0236 0x70c305411b84de 0x5a6137813d049a 0x2f439f82f106a1))))) (q (q (q (q (w 0x70c03e82488387 0xb7c46e82970b36 0x56c0b9815d00ae 0x13ac3d0816902ae) (w 0x10bc08d87570e12 0x171407f411b84de 0x46e07f88630236 0x29e20aec86301fd)) (q (w 0x27443a482af0682 0x13cc27785c5028e 0x46c08c80ff0eae 0x1d220b4c15d04e6) (w 0x51c0e1c4ef11fe 0x46c08c874f04e6 0x3fc0b485cd02ba 0xa7e29c8a9a82d3))) (q (q (w 0x13cc13989210ea2 0x57408d816909da 0x23e4199881a8237 0x5761058a9504ae) (w 0x3fe07f811b0b89 0x15bc008411b89ca 0x18e42e4864282d3 0x1d3c2fa800c84af)) (q (w 0x3fc21780570236 0x206a07fc0ff09ce 0x10bc542411b8906 0xeb406083e0854f) (w 0x9143ad42a9862e 0xc5e1ac85a4857b 0xbfe13c840105fd 0x242c4ce889b1271)))) (q (q (q (w 0xbec29b862a8633 0xf5e1f48564869f 0x5440bc848109f1 0x9cc47c85e5144e) (w 0x266c42d43ed8022 0x1c7a23bc58113f2 0x72223ec6f50b0a 0x99406380ab061e)) (q (w 0x16a42c083ed08fa 0x2a4c12480b309fa 0x7264fc824708ee 0x72422e830f0a31) (w 0x13f423b8a9304ca 0x92406380b30156 0x16041f6847d048e 0x29520e4c5a913f2))) (q (q (w 0xfb40ba82891336 0x7242d489f90b02 0x2542187c0cd0ab6 0x9442d883cd073a) (w 0x93c06380ab0392 0x27e42c083ed061e 0xdd4091430f8b52 0x245c086804900c6)) (q (w 0x11741d78165051e 0x14d452a81930a36 0xfb412781750512 0x7242d489f90b02) (w 0x31c1b8830e82eb 0x156c0668175013e 0xfa4325853e819b 0x213a0bac55b0156))))))) (q (q (q (q (q (q (w 0x19dc1d4821b138a 0x2cc4fc83e302ea 0xa3e32985188437 0x2cc1278251090e) (w 0xc3c22e828e861f 0x16c406684fd0436 0x16a44fc858107da 0x33a066c1c904a2)) (q (w 0xf32067c5b51306 0x27c43080ab07c6 0x93c23d839d0752 0x14b423b845d0a36) (w 0xfb40668a9310b6 0x16044fc85b10b52 0x7262d883cc819b 0x86e42284971215))) (q (q (w 0x146a147c2ab15b1 0x18f2187c533074e 0x27e21f6c62f0b0a 0x19fa187c581061e) (w 0x7223bc66f0b0a 0x14b428b41a5834a 0x121e2fa801c8907 0x148a299c4291339)) (q (w 0x173c3b84523800a 0x16b616487da8a7f 0xd3a2b4c2730ad1 0xd445643038606) (w 0x4262e48108869f 0x1fda23cc86908f1 0xba44e645cf8586 0x184617489368beb)))) (q (q (q (w 0xa52311c893085d 0x17342234295868a 0xf3e2a783ce8c97 0x1dc2329c5531049) (w 0x171c2b345d18ba2 0xbce17982fe8acf 0xa3217fc38508e1 0xb0c446428d8586)) (q (w 0xc7e014831e8587 0x422181c2f70605 0xb2447441098ab6 0xe1613685288593) (w 0xbca120c0c10481 0x18417f42f3816e 0xa362d4828c85ff 0xe7428e85210a35))) (q (q (w 0x147624c845c88e3 0x14a62da85a91199 0x72a2e3c28b07d9 0x15a0acc07502b2) (w 0x4541f681590516 0x16d409d81970a52 0x2b0c549825d0006 0x4542e34159819a)) (q (w 0x26f458145299526 0xb40b18a9f09ce 0x5d4071840501b2 0x16a403a810f013a) (w 0x2a4c05880050792 0xb42948056805b 0xb342da8159050e 0x2b0c549825d061e))))) (q (q (q (q (w 0x139c581402d819a 0xa2c16a805703be 0x16a4016803107da 0x334561825d0b6a) (w 0x1a7c02b402d9526 0xc142c68b0312e6 0x97400485b51216 0x14d40a280cd1586)) (q (w 0x2a7a018c58113f2 0x16c41e5830b09c6 0x297c1e482cd02ea 0xbe40a084dd09ca) (w 0x1064221866a81b3 0x27e429a85a90b3e 0x146c1ce803101b2 0xc3c0ba802d0a6a))) (q (q (w 0xf242c089f91526 0x100c4f1402d859a 0x297a018c52d0836 0xc4581818d061a) (w 0x14b428d885b08ba 0xc64fc85811086 0x2184141821b0fa9 0x19ac01883e304fa)) (q (w 0x216c296884308ba 0x242c089f9005a 0xc625c84fc805b 0x146c335839d1586) (w 0xb42c089f90a5a 0x11c41e640d9819a 0x2944fc85b10b52 0x33456184fd04b6)))) (q (q (q (w 0xb406c83711526 0xec2ec402d8792 0x36634786910077 0x1614353803b0c11) (w 0x4541f6403b81b2 0x11da0acc1dd01b3 0x1c020b1c2a1021e 0x7220c6c7830b0a)) (q (w 0x161437b41c987d2 0x56401d41dd8e72 0x16a416882d5033a 0xee0ee818d0b6a) (w 0x13f401d816305a1 0x72405280a70152 0x16d42d4839d075e 0x146a01dc25d13f2))) (q (q (w 0x16c41f4803b06aa 0x2a4c12e802d13f2 0xee33580cd1586 0x218420080310cd5) (w 0x3e42fd82f9092e 0x11741ce83af0262 0x14b42de88430a36 0x27e4016803b10b6)) (q (w 0xb60668ac30b02 0xc606684b91585 0x2a4c28d826306a9 0x33456189f90b62) (w 0xe74404839d07d6 0xc62c089f90062 0x11f4018811709f9 0x272016c66b005a)))))) (q (q (q (q (q (w 0x13bc49c403181fa 0x27618d81308077 0x24341a3808b0261 0x117418985611502) (w 0x20ac3da82e907ba 0x160405783a91236 0x33401680171086 0x3dc04e40a793f2)) (q (w 0xea433b8a6107c2 0x22c0628130813b 0x2a62cd84790826 0xea434483170075) (w 0x19ac1cc84fc8077 0x2a401d842907f2 0x1484561848507c2 0x146c177845d07c6))) (q (q (w 0x16c41d4891b014e 0xb400b88430b02 0x2a4a01dc9f9019a 0x5c2c083a91012) (w 0xec4fc80cd005a 0xee03081be805b 0x1ddc269855f0795 0x1d7c3ba830b0b56)) (q (w 0x268a053c5c90ef6 0x2a626b85990d96 0x169416c82bb0491 0xe742d585130152) (w 0x3fc27187750616 0x7ec14b8320815f 0x17c405785190b46 0x16a405385dd09ce)))) (q (q (q (w 0x17243af839d0dfe 0x15bc270845d01fe 0x812053c4e30022 0x187413489a910b2) (w 0x16942d183950152 0x2a627180ff06ca 0xf6427d81770671 0x2be424f8a4707aa)) (q (w 0x29c18c83a300a2 0x3fc1b285331272 0xb6441784e31062 0x2a415582af1346) (w 0x29a057c8630b92 0x56c0c840a78752 0x29c20984791186 0x268c16c882f015e))) (q (q (w 0x172405482ab055e 0x4443184e110c6 0x16ec38640a782d2 0xea421a876c8153) (w 0xb7c24a89390152 0x130426a84d70ad2 0x13843d284e30f3a 0xd9427386d30efa)) (q (w 0x2a60b4864301fe 0x59c0a481fb137d 0x26c416f8297037e 0x1e9439d85af0ad2) (w 0xf14008870d09c2 0x3fc1b284e70da6 0x1102057c169131a 0x10407c85e90bfe))))) (q (q (q (q (w 0x1064214842d00b2 0xabc56e85a504e2 0x1e4427384e10276 0x1df407f86430706) (w 0x2bc0548169131a 0x3fc1b283c51142 0x1c3439d86d30b5e 0x46427384e10022)) (q (w 0x2be43180108153 0x17c40dd40a98152 0x18e403081cd09c2 0x3fc0b4898d03ee) (w 0x2a42e484e700ae 0x33605780110b5e 0xe743af85ff12d1 0x220a07ec51f1236))) (q (q (w 0x8fc08c80590082 0x3fc214842d01fa 0x135c0f687750b56 0x138c22e8439055e) (w 0x1dcc27384e1014e 0x17244d18add04e2 0x5a406680a90022 0x5242df4041815e)) (q (w 0x140c19881d1030a 0x1254212890b093e 0x10413786cb03e6 0x1ccc273805709c2) (w 0x5a42d785c90ee6 0x2a405380af0022 0x288442f401181fe 0x17343bf4041839a)))) (q (q (q (w 0x9cc0bd40598b82 0x268a053c13d0022 0x22e41cf40a9870a 0x4642e680ff06ca) (w 0x12645138360815f 0x9cc4d18775019b 0x9cc06640fd8022 0x173407e40cd8022)) (q (w 0x2bec3f1824681fb 0x44139855b04aa 0x13a44e785a682b3 0x9cc090860f080e) (w 0x13c40a341218022 0xaac1c284970242 0x4f429c8a7708ae 0xf24008827301fa))) (q (q (w 0x29e06680a681fb 0x16605780fd00b1 0x734057c8b3039d 0x248416f80571666) (w 0x5042d78103055e 0x4413980590276 0x1662e085cd0efe 0xb1a07ec3290235)) (q (w 0x6ac459805112aa 0x3fc1b281411242 0x4413980c70492 0x7e40b080a88237) (w 0x1ccc16d81730236 0x9cc063824d0232 0x11456b40a98022 0x3340ad8157118a))))))))) (q (q (q (q (q (q (q (q (w 0x29e44c682af15f6 0x31c124824d0152 0x156c07f83650232 0x17143af801104e6) (w 0x16602c80458b9a 0x24840d580af00ad 0x16bc00882730282 0x18431c40a9839a)) (q (w 0x3fc490810300ae 0x47a057c01104e6 0x9cc066845d1602 0xa7c0ac411b8022) (w 0x18436284ed0236 0x2bc08b81190c72 0x16bc00880ff0efe 0x17042e680450792))) (q (q (w 0x18431f404580b2 0x55c280811a80b3 0x2742057c01104e6 0x248427680af053e) (w 0x3fc0308057022e 0x18fa057c01104e6 0x2be2d780af0232 0x35c1998393080d)) (q (w 0x17945138a53049a 0x33408f815708ba 0x95449084ed02b2 0x46e00882730ab6) (w 0x27aa090c3931601 0xccc27a8121096a 0xd9430585e5144e 0x9cc2ad825501fe)))) (q (q (q (w 0x1da2090c0cd0022 0x3fc04f80c7104a 0x265a0a3c3e30b56 0x51c1248ad7012e) (w 0x56c0bc859b150e 0x9cc09088dd118a 0x3343cc873f0236 0x440ac80a714f2)) (q (w 0xb7a04bc045022e 0x9cc04b82af0152 0x25e02280af0022 0x115c15583330c55) (w 0x95404b853914ee 0x1cfc00882730ab6 0x22ca022c5c5008a 0x40c30582df1666))) (q (q (w 0x50409d82af1242 0x48204bc01104e6 0x14b42f2819301ae 0x9cc126860b02b2) (w 0xe1204bc011012e 0x2a6008813d09e2 0x2be08d852d0325 0xe140ac89210e91)) (q (w 0x441398341014e 0x2484054815881af 0x18e43db865a8153 0x12a401a82d28207) (w 0x3446286ff0eea 0x33402287d7012e 0x263453c82af02b2 0x52a066c01104e6))))) (q (q (q (q (w 0xabc0ac80cd015e 0x441398a79131a 0x4413980a8815f 0x113a053c0af014e) (w 0x95429c8a770556 0x35c00882730ab6 0x1f5c0068733015e 0x1dda054c045014e)) (q (w 0x2a4274809702fa 0x1f5c00686ff006a 0x73402280d7014e 0x154c1cd4097815e) (w 0x29e1f086ff0ebe 0x92422e84bd1515 0x1a84106807f0252 0x25c09e815b0a82))) (q (q (w 0x29a054c01104e6 0x274c35982430db6 0x4413988dd0152 0x343ba877f0ef2) (w 0x64402280970136 0x34399801104e6 0x29e04b80450136 0x1ccc00882730321)) (q (w 0x25c022809b001a 0x1d7c1de839a8153 0x262c37f80fd07c2 0x1dfc3bc8243041a) (w 0x25c022809b001a 0x2814008827300fe 0x29c05481650d42 0x44139809b001a)))) (q (q (q (w 0x13b403fc097008a 0xffc27c8572814f 0x9cc59c811f044a 0x23e403f84f1012e) (w 0x16cc53c40a98022 0x8c0538595015f 0x574139855b04aa 0x4403f84f10152)) (q (w 0x29e05780108047 0x29a057c1e1118d 0x13b41a880af0216 0x234054815d0046) (w 0x4413988f9049a 0x252a011c07f09e2 0x1812053c01104e6 0x1a8440b860310e2))) (q (q (w 0x5740ac82ad014e 0x25c008827301fe 0x1174011815f02ae 0x24ca053c07f09e2) (w 0x29c2a088dd045a 0x25c011807f09e2 0x1fc276801104e6 0x1fe36d88dc8047)) (q (w 0x31c124824d155e 0x4413980ff06ca 0x10f2011c0230006 0x45c2238af10b6e) (w 0xd9404b80450992 0x60a053c02301fe 0x1dd43af80350afe 0x114053877f0dfe)))))) (q (q (q (q (q (w 0x8e0898023012e 0x29e3bf857f0dfd 0x1a52011c1190045 0x1de408c87b709d2) (w 0x3fc1b2809b001a 0x13c40118097008a 0x46432240238046 0x1384011404580c2)) (q (w 0x25c1a787a6812f 0x8c0a8870f008a 0x3204dc01101fe 0x4642df400d8b86) (w 0x3437f803501fe 0x26e04b81490136 0x2be416f80450081 0x1c3c13980ff09ee))) (q (q (w 0x8c0a8800d0f4e 0x7cc40340418022 0x44139855b03da 0xa5c0b340a98046) (w 0x104054c0a914f2 0x3438780970f4e 0x23e40fd802302a2 0x2a2006c0110136)) (q (w 0x4437f88f903f6 0xb7a020c00d0136 0x9cc0208af90596 0x46431c80610dfe) (w 0x3fc006809b0022 0x4404b87768023 0x360118a3f001a 0x1c32008c6970a35)))) (q (q (q (w 0x2a12011c64f04ca 0x1cd432240418a96 0x1aa204bc62f0c62 0x216c54b896f035e) (w 0x1c9406d86508137 0x1de2054c7190e3a 0x155438240af92e6 0x6bc4b740cd8dae)) (q (w 0x25c31c40d7952e 0x36e496877e812f 0x3f63ab82bd0ca9 0x1a1c33782a50e1d) (w 0x42e29a88f481ff 0x17e20a805f082d 0xf3208dc0f90985 0x2b7c3ab411f8bfe))) (q (q (w 0x61c13f82b68243 0x160c3774141844e 0x50c0c341478dae 0x12a20a5c145027e) (w 0x16a40f387a9124e 0xafc384415987c6 0x160c4fc84a909c2 0x237c032415982b2)) (q (w 0x19656789f9085a 0x133c2d28a4d1251 0x13ac253415d868a 0x5720acc9f902b2) (w 0x10a44bf804b09da 0xd1456784cf1252 0x160c3a1404b93f2 0x10dc2c7415d8df2))))) (q (q (q (q (w 0x12a420c84eb094e 0x115c11385a311da 0x2b3c29c815913f2 0x13440a0857482c7) (w 0xc1443c85370606 0x5640a58acf13f2 0x196032815d0096 0x102c1ed89f115fd)) (q (w 0x201442289290676 0x2b3c4fc84d102b2 0xeac06281368283 0x5c0b4c61104be) (w 0xcec1a6874913e2 0x12a42c7815d1252 0x13b426884a705ba 0x5ce56789f9030e))) (q (q (w 0x27e40c7815d02d1 0x18404083a082d3 0x2bfc040c39f00ba 0x5cc09681a302d2) (w 0xe0402b81410ad6 0x13ac0c384a709da 0xca419b84a105ba 0x12a40328497065e)) (q (w 0x5640a589f90b6a 0x1832032c58f02c6 0x1ac4254412d8b62 0x1694253858f0283) (w 0x58c0c384d10342 0x27e42758acf13f2 0x5ce27489f882d3 0x69c0d685630101)))) (q (q (q (w 0x50414285a5022a 0x129c032858f02b2 0x16d4276805705ba 0xd2457f832b064a) (w 0x21e40b981691252 0x27e40b1818709a2 0x52c0ae804b159e 0x118409684a88103)) (q (w 0x56457f808114d2 0x206183814700ca 0x4dc1d5891d07b9 0x5642d88081062a) (w 0x52c0ae804b10f2 0x13440b48929069a 0x27e42768057029e 0x16d40b18187159e))) (q (q (w 0x12e0b982dd028e 0x4dc15780b90509 0xf6c20583ab0b4a 0x27c4254408187be) (w 0x27e41a484a70676 0xb74025808115fe 0x163c0ae815902e6 0x5a4494834d00ca)) (q (w 0x2b3c0b1818709a2 0x1c8a025c25113f2 0x1692040c6f50b06 0x16d42d4814114e6) (w 0x13b402b8081159e 0x163c2da804b001a 0x5a44948349094e 0x2b3c0b1818709a2))))))) (q (q (q (q (q (q (w 0x5642bb825113f2 0x1f7402b404b80ca 0x163c25485b5099a 0x12c13f808104a2) (w 0x13840ac80650aee 0x260c556404b93f2 0x100c1fd866b09fa 0x1064025886109c2)) (q (w 0x15fc39340658936 0x2e627085808103 0x3400b406580ca 0x119426240ab8156) (w 0xff4485412d9216 0x14b40a88193085a 0x19602580650172 0x210412a8281056d))) (q (q (w 0x4b40a281430446 0x64c2ad842d1216 0x178c118412d8a5a 0x50609e81ef094a) (w 0x12a0a5c44b0915 0x87c3ea412d825a 0x27ca0acc4831012 0x10dc3ba415d8b62)) (q (w 0xddc225815d0f32 0x1f0454a826d01a6 0x298c24b80ab09d6 0x21842f28985091e) (w 0x57617e804b0a5a 0x58e2d4801f0e9d 0xf3437480a50cb9 0x10340b1816992d2)))) (q (q (q (w 0x29dc0ac839d0816 0x56602585b1027a 0x1f0413b84b506ed 0x13ac055860f02b2) (w 0x13a420183fb0666 0x1064268815d07c6 0xbf4025852d00ca 0xea44b04159825a)) (q (w 0x106434b89830156 0x4b417c802d05fa 0x12c45981590cd6 0x289c531860e82bb) (w 0x4b427e815d0a5a 0x57602588b302b2 0x125c1d7845d0905 0xd7413c8861041e))) (q (q (w 0xb41c8815d0806 0x14b40c9806502b2 0x22cc09682fd05f2 0x10b415b41598096) (w 0x12c3e0827f02bb 0x33a0b1c59d0472 0x33e1fd80ab04a2 0xabc06782d10ca1)) (q (w 0x16a42018163056a 0x4b417e84190b6a 0x33e0ac8251052e 0x11f4275843701a5) (w 0x34e20c87210e32 0x12c016845d0035 0x16a416880d28037 0x94414b80650b6a))))) (q (q (q (q (w 0x33c4c287c1055e 0xbf42ce82390a5a 0x33e0ac804b025a 0x289c069c3330bc9) (w 0x33e025812d019e 0x4b6333857f0c9d 0x5663c9857f0e01 0x58e39083810e29)) (q (w 0x62405583fb0f69 0x1604025830709d2 0x5ee1a68a5682e7 0x1c220bec2290df5) (w 0x1eb20c1c419086e 0x10640c1857f086e 0x5f405380cf00ca 0x33c2c084eb019e))) (q (q (w 0x33e275858080cb 0x60e3a5857f0df1 0xc1c0c487b50155 0x61e49388d0830b) (w 0x51409f81431599 0x63e1c088d08313 0xf8c2d484e1030d 0x160427580a702fa)) (q (w 0x18bc2bf8644830f 0x22c098851e8323 0xd341ee84131542 0x67634483a9138a) (w 0x63a0d0c4bd0b01 0xcec1b480a70172 0x2e62c0834902fa 0x2e2018c03105e5)))) (q (q (q (w 0xedc05cc30502e6 0x12c0c181890342 0x5ce2c08349068a 0x2e20c7c33701c5) (w 0x60c0c48173074e 0x16041a483450096 0x16c440684108173 0x2ac05383eb0172)) (q (w 0x16040c18187033a 0x5ce096804b00ca 0x61627484eb0309 0x12c2c0818702e6) (w 0x16040c3818482e7 0xb8c01e41858096 0xe0c222836906a6 0x64405383e707ca))) (q (q (w 0x16c42d483cb022a 0x67405581591556 0x6142c08183030e 0x19405c8411073a) (w 0x5cc067817d0096 0x3419684148173 0x1264319801b06b2 0x25bc5138333093a)) (q (w 0x2ec3548985152e 0x19441880d7005a 0x12c05c852d0326 0x200c30082b68037) (w 0x1aa400d827f04ee 0x2a5c06b802d0176 0x2e403288310096 0xddc25d83748037)))))) (q (q (q (q (q (w 0x35c13f8277056e 0x25bc00d813d152e 0x33e05c80650096 0x281c06784b51601) (w 0x64c41889850802 0x25bc00d84cf0a5a 0x33e032804b0172 0x89c0f780d30281)) (q (w 0x6c26580cf0f82 0x35c4b78a971062 0x6e02580650172 0x12e3ab839f0f31) (w 0x2aa032c4910acd 0x2e61f183e91056 0x243a067c9f91509 0x34e10683ad0552))) (q (q (w 0x1c520a0c52d1309 0xf4a0acc6750532 0x4443214173800a 0x89c3e041838d0a) (w 0x2a5c2f2814108ce 0x62c1198a848283 0x35c15b8a96830b 0x113438241878bba)) (q (w 0x230437541a18e0e 0x69e20c82068347 0x20620d5c18b0b59 0x20437a41ad8092) (w 0x7434d8a848103 0x35c0a041af88a2 0x14b41ae860e8283 0x7407987248393)))) (q (q (q (w 0x3ce00e80f2839f 0x1c5a0f0c3f50fa5 0x13bc38e40f381e6 0x3438b800d0aa6) (w 0x7be1f487d283cf 0x11f400e8365054d 0x79e0f384eb001a 0xa40fbc9630499)) (q (w 0x840fb41f986f6 0x91432c41f783f2 0x13e006804e83f3 0xc14219810105e5) (w 0x2dc12641018012 0x27fc182420584f2 0x21fc004836f134a 0x86c1a181f68437))) (q (q (w 0x8940e185410a5e 0x59427288dd0db6 0x8140ad80b70492 0x104a10dc27909e6) (w 0x86c18280310202 0x8940e185410a5e 0x92443f88dd0db6 0x8140b2815b09ca)) (q (w 0x1400480b704f2 0x21243cf403189e6 0x2ac46b85530e0a 0x1de4424877e816f) (w 0x10bc02741018dfe 0x2bda027c01b06ca 0xf8c19380ab0062 0x3400e844709de))))) (q (q (q (q (w 0x56e27784e50f96 0x2ac06483a90ff5 0x56e0ad855309be 0x10bc0ad801b1509) (w 0x56e006801d06ca 0x1394027897311ad 0x22f20b2c25109de 0xd6416a82d1039a)) (q (w 0x281c3ec805500d6 0x13ac0cc8543000e 0x59419380c91582 0x10bc128826d04ee) (w 0x74004800306ca 0x56c0da84e5001a 0x93403f8248800f 0x139427780c90ff6))) (q (q (w 0x1fe003887e80ab 0x2c042ee860f0135 0x13c43e80b70a5a 0x117403f80550062) (w 0x1394277800709d6 0xea44fc82d2800f 0x1dd4006801d09d6 0x13cc02b800709de)) (q (w 0x3243fd8365085e 0x1d7c2a9804e8063 0x15c00387750062 0x13bc2798365085e) (w 0xe240358630800f 0x74223834306fa 0xf8c38c84e50e42 0x3438d8327140e)))) (q (q (q (w 0x1e00381e70012 0x2762018c9731605 0x2922027c13f0286 0x15602d8305081e) (w 0x1c1f1832706e1 0x16c427e82650ace 0x2a4c248800d08fa 0x16e2728b03000e)) (q (w 0x27642778a9f08a6 0x1ae4fc802d0416 0x16e02d84ef153d 0xce18880330671) (w 0x15c006803108f9 0x13941b2842f09e6 0x5d4325403184a2 0x1fe581837d0cd6))) (q (q (w 0xcc0fb834300a9 0x24006832700fe 0x13bc09d84a308ba 0xc427280071526) (w 0x1604035814300b6 0x102c422403393f2 0x148413340558a2e 0xfe433580ab00aa)) (q (w 0x2a7c00481f70686 0x139458180071526 0x1ac0a1805b0062 0x11744fc80330b02) (w 0x192c335403189de 0xcc1f1803106fa 0x1fea018c4e51606 0x13ac01840338192)))))))) (q (q (q (q (q (q (w 0x161427586088063 0x13bc08440558d22 0x6c0188a930cd6 0x170c455403189d6) (w 0x41202dc01d0b92 0x2fc303406b863a 0x3dc55b407f818a 0x215a05bca61013a)) (q (w 0x2d42d584e30daa 0x105c1a584130832 0x2dc03f80f90752 0xdc3f6854b0f22) (w 0x8bc2ab80170aa2 0xea440086fc80ff 0xf8c2218774820b 0x138c2aa85ab020a))) (q (q (w 0x8bc2ab80170832 0x15d2082c551006e 0xe9429783dd0022 0x147c04681728023) (w 0x270c22e413b9546 0x13942a880370276 0x5c39b8781140e 0x8bc3f681050aae)) (q (w 0x11720adc55509c6 0xea40ad813b033a 0x154401b8557002e 0x15542718737045e) (w 0x17d2082c4e5020a 0x56e17d83f7074a 0xd143448419087d 0x1e042d583e3140e)))) (q (q (q (w 0x15543a983810e6e 0x4ec22e81050d8e 0x154401b87ed0752 0x5961178557002e) (w 0x10cc0bd83230bd9 0x17d430882f910c2 0x11740b2882b033a 0xea439b87ed0276)) (q (w 0xdc1178557002e 0x4ee2aa87750aa2 0x5961d4857b0df9 0x1a2421381e90cf9) (w 0x281c18483430f3e 0x4ec0b283e307f6 0x5c39b87810fda 0x154401b822f0aae))) (q (q (w 0x266209dc5550eea 0x1fb409d815b0af6 0xdc1178557002e 0x3e4098413b8aa2) (w 0x2dc1ab80c5017e 0x281c0b2c4650752 0x4ec03f82ef08ca 0x155c00b8551006e)) (q (w 0x212440c4175845e 0xd9a0bdc8170c06 0x2adc07b8877017e 0xdc0ba813b0752) (w 0x8bc2ab80170aa2 0x666278813a82eb 0x1f5a0e1caf70ee9 0xd438541e794ba))))) (q (q (q (q (w 0x2a12029c05303ef 0xf7a102c77b034a 0xc1c20a876b020e 0xcec1f189430832) (w 0x1f84535844506da 0x45c3208b0f0912 0x69436883650232 0x13ac3ac41078ef6)) (q (w 0x7dc1024107820e 0x41e083803713f2 0x1e8a102c1f71509 0x86e083872304ca) (w 0x1ec2111c01d00a5 0x148414b858b11da 0x88c4fc85650d16 0x9941fa821b0f52))) (q (q (w 0x1c8c33181f7006e 0x74102421b820e 0x1ebc00d8037020e 0x105a102c77b0436) (w 0x454102421b86d6 0xc424482c28447 0x81400e841f0166 0x41c391864103ae)) (q (w 0x1ea4542801b0da2 0x740fb803709c2 0x7406781070446 0xde01b81f7020e) (w 0x922029c1a500a5 0x57c08440cf84f2 0x422083c4f1049a 0x14a0d2c15f02c2)))) (q (q (q (w 0xde3bd8037099a 0x14e00684f10d75 0xda0fbc95b006d 0x54433042059236) (w 0x199c2e485cd0cca 0x173437142238b86 0x88c32c42278dda 0x1d3c3db894e8447)) (q (w 0x8a602b86390ef2 0x1dd431c816d0e9d 0x1bb20b6c5630d8a 0x2af2116c661014a) (w 0x17c40a88ac70b9a 0x173402d42338fae 0x170c589405b8eee 0x6d400e82330dfe))) (q (q (w 0x12a119c05b0316 0x12e1b2863f00c2 0x8e64d185c30d69 0x90e3ba85c30f3d) (w 0x91632285c30c71 0x72123c8f310e9 0x170c37942238446 0x92600e800d0dc6)) (q (w 0x92212ac1170445 0x89450982430b5a 0x7342b7823904f6 0x7b600e81ed03e6) (w 0x7ce0e685af0371 0x53c112c4e310e9 0x7b40a8886703e6 0x7b600e800d0466)))))) (q (q (q (q (w 0x17120e6c1cd1065 0xe4410841f383da 0x740068863023a 0x91a08ec1f303da) (w 0x219c2d785ab09c6 0x7ec0a8801d001a 0x47400e82df04a2 0x254467848283db)) (q (w 0x16a445984c11006 0x74431800d00b6 0x8cc00681ed0422 0x47400e82df043e) (w 0x184272878e823b 0x7408c82450b8a 0x16bc0df41ed823a 0x8e6271824283e7))) (q (q (w 0x9240f681f3029e 0x47608e82330b8a 0x7b637f85c90e19 0x7ce37f85c30e1d) (w 0x120c22e81c10fa9 0xe1c10880950a5a 0x3443185c5055e 0x7b204ac221003a)) (q (w 0x7ec2d481510642 0x7ca0e0c01d052e 0xa5c0fd85a90642 0x8cc08e80950382) (w 0x1e3c01d8244823b 0x8cc2d784e50232 0x8e4124814f003a 0x70627284868077)))) (q (q (q (w 0x6fc030811904ad 0x53c0e082330b5e 0x3401d815110ce 0x16a425841bf803a) (w 0x5440df82248383 0x73201dc01d0076 0x9fc43141bf8466 0x73600e82df0076)) (q (w 0x6d42d785cd120d 0x7ce00e81190466 0x20fa108c2331065 0x34410e802f0a4a) (w 0x17dc01b829d0132 0x174c00080b70266 0x3419f833d0bae 0x28400b87e1003a))) (q (q (w 0x16ac11b809f045a 0x7400682270b5e 0x1cf43c386ab0446 0x13040e040018ef2) (w 0x49c01b833f1166 0x13bc31a80010406 0x2104119814d0f36 0x34113805b04a2)) (q (w 0x1cf43c382df0502 0xe440e689d10336 0xec31f81d510c6 0x8440de801d0232) (w 0x4640f986810e12 0x44c00e803b0b5e 0x1803a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76473192013625286996647950),(3,136903090692231),(6,1581239),(8,1121529912375304405),(10,657604719695413264),(11,14362787926),(12,727939572995843260595935985704),(13,2039931),(14,1572993),(15,909811795714908248),(17,1116976274834145337),(18,14429921343),(19,12952485904),(22,15704932475),(24,13893034107),(25,968389382498607239),(26,516155),(27,1982578),(28,7342335622723857211439),(29,132506855677999),(30,2150183031385328187778551494787138),(32,576527830633398327),(33,8707854109071897878667),(34,9298028276052719427599),(35,1080969473349263407),(37,594280737404777117349866758191),(39,128658229854331),(40,599232500181779688614419398806),(41,127005874454574),(42,932325396476641403),(43,11677450286),(44,8855085735304879267855),(45,15704531050),(47,1089988771125084306),(50,4464643552723061112888),(53,316949526759176622491291885615),(54,7084337940011500634262),(55,74962256289190918019350625),(59,1035927976296177703),(62,806203161198420015),(63,16643973175),(64,138551351009344),(65,139102315061402),(67,836884343148369394202361643092),(73,133605830647955),(74,1080992566114410625),(75,1135012668877701136),(77,626472924476817994562544238760),(78,8966158076696325709974),(81,851243555451494426),(83,16912441440),(84,74962256289195867029110840),(85,1753174),(86,84122774093878),(87,1080916691489587247),(92,1094448934606872665),(93,139102986346675),(102,126456051982394),(103,1121496924475826326),(105,8966171580347039801491),(106,12416393279),(107,1139547611231649965),(108,128653129113616),(109,1134959887018057776),(110,4169446089253156413457),(111,833262149740863630),(112,819754099772031039),(121,7896071221203106922560),(122,4501298320399321505818),(126,74962256181087480773615663),(127,138548934615101),(128,1135039053935681583),(129,430846659170215011972641316902),(130,16174211127),(131,6789226074074258546785),(132,1035928528602734689),(133,1139544311152943261),(141,105563519238208),(142,128654873993263),(143,74961296707182576905371670),(144,8855473096552094556231),(148,133605830877331),(149,873790146729820294),(150,138548666654744),(151,873796743799586950),(152,124804368777350),(154,873791246241448070),(155,873793445264703622),(156,873797843311214726),(157,15436013623),(160,1139547611231650008),(163,133053121781814),(165,8597205120342162858031),(168,139104932995265),(170,549504033309073455),(172,7600923335263932358715),(173,9187573049875075080398),(174,9335047902380483313836),(177,8855365002463449587776),(178,8966158076145764507830),(179,481918149437308975),(180,569507429804409063629130448975),(181,1094492919300546707),(182,72544035606988847290515543),(185,8966153565948462940307),(186,14563598391),(189,623994322433215862025000280111),(190,138552290533454),(192,797171222059499558),(193,136347495137296),(194,21270183535848821174927369975129047087),(195,626472924476808984062875590812),(196,16913309819),(198,15704481893),(199,70427898891316682393043092),(200,138548129783824),(201,16376553667),(202,819751349247926335),(203,128654404575370),(204,11745026103),(206,8966176086696050483394),(208,1053968764360220730),(209,8634112154473641828406),(210,824254950284402785),(211,121503618965521),(212,299617156619161784526542594073),(213,3948067134974747607087),(214,7490242865328479584320),(215,1117019164310978624),(216,73148498413213370851410063),(217,121502545150017),(219,549504032235331643),(223,1053939628241182734),(225,1035911484024758359),(226,13087727702),(227,113257952993358),(228,5132066197314092988935067343012024),(231,9150449805020545810496),(232,8892357580805304238225),(238,15704481859),(240,66526963695641),(241,118209782366271),(243,12215238719),(244,68725987016733),(246,16644055098),(247,66526963753040),(250,8892357563211104788625),(251,118211057238130),(252,5608355196091465474095),(254,126452092526694),(256,355820107844632593),(258,124259243802738),(259,62128917282833),(263,100067639189650),(265,133052988022930),(266,9298023790046486437952),(267,7545363418564829420328417107804242),(269,945840589512499214),(273,10201604120),(275,131953610203190),(276,72543150019141625260261418),(280,9335174031210683621558),(281,128651517878315),(282,70376462540859),(288,8486470661088258408595),(293,1085488470569894092),(297,116010692018355),(298,12953067544),(300,4464575972337149952047),(304,101712409403439),(309,7932933218243229982855),(326,37178269275195446353330223),(327,9335147007963584536757),(328,1049465171377447046),(329,8966144558747664728211),(330,9335110971468037849243),(335,9335174029561348759733),(348,819740353594703926),(351,119304595710031),(353,55313890847087887261229070),(354,1117010365533331514),(356,463901001343385614),(363,10402971706),(370,1040449725516931207),(373,1089971726882881671),(376,14765645963),(383,316949526463983671418852597777),(388,76473745663674070997852354),(399,126458401448087),(400,549472143847866410),(401,133605160050835),(410,1117012018358452376),(427,14094540954),(429,517946396499173398),(430,626472924476817982466171535513),(431,70376663900219),(433,15705383139),(435,8523422700980447428758),(436,43985767317574),(438,43985767284750),(441,13892763787),(442,16980197533),(443,9335174031210683580598),(444,79173092532240),(450,76473745650164369345388712),(453,100615448510550),(455,15771090990),(456,9335174029561348718773),(458,9335137999114122969294),(459,131955422773392),(461,68727396507707),(472,544971293200973879),(473,42041886280970014250817021570335572137),(474,7545363418564829420328417107542066),(475,1121529913046376658),(476,8855405529915917942896),(479,83571139043352),(481,1089987120582672534),(482,9150512881256066572303),(483,8855364996965891448886),(487,517962341498273814),(488,531472590289027094),(491,4464643554371925893176),(502,128652525133840),(503,626472924476817976968210743453),(516,9150553451042148909206),(526,123314123386407213708361757),(533,127008090284167),(535,639039),(536,932356183070220359),(539,62128917282895),(541,118209782177926),(545,70375254491224),(546,70375254491216),(547,70375254458448),(548,62128917250127),(552,12885426239),(555,1139547609419415733),(556,16242229475),(558,15705358563),(559,4501523500931586908202),(561,35666521691353802938302489),(569,4464621029226963279897),(570,1035946125956661367),(571,128653330440220),(574,128655746359360),(575,1053959970750283865),(577,1139547611231699154),(582,100615448510488),(585,968374537212289166),(594,1080992019110232232),(596,16241352800),(598,1139544861915488429),(599,833229156942012454),(603,1135024764043100249),(604,436896998114123801),(607,576527830230720567),(610,134156727894231),(611,562985691509047338),(620,684617517943619642),(638,128653062004760),(639,576527279267217495),(644,544997683829071951),(646,105561304514607),(648,131949650665584),(654,1121524965713928361),(657,1035946125621125267),(659,1080981568514555993),(661,9335174029561348661427),(664,105561371598912),(669,9297978747454216478774),(670,4464580493531110973495),(671,62126769537071),(684,123314861355260900778098742),(686,15772385419),(688,73450766964290252902662348),(689,131955220938833),(700,138553901146214),(704,16913350779),(708,6973418757844581605402),(710,1139544862318362829),(712,4243142982560129671193),(713,136347697217651),(715,5755947163079718592570),(726,463901001410535466),(731,68725986951197),(734,16309051574),(738,16913399937),(741,1116928445608550448),(743,508942495175229478),(744,508960088569380911),(745,14351864145614343323654),(746,136354877857850),(749,15089887040847405711394),(751,3318043),(752,136349643120727),(754,1139547611231617208),(755,3350823),(756,118209782169742),(757,126456051982423),(758,1035908187906162790),(759,1053957775351300234),(761,14942313105852063088706),(764,1117021362663121002),(766,3187027),(767,136353804386393),(769,1080944184179867760),(772,1053922586415644778),(775,9187577548526832779416),(776,8597218685024632193230),(777,1859759),(779,786495),(781,576514084792033297),(783,1121523314298642585),(784,1080959577744998449),(785,463919145969770518),(786,74961001559291693955293276),(788,4464621029226963206169),(795,4722911475606074622008),(803,1117025762857148505),(804,684627416971264024),(805,62128917250128),(809,463919145969901590),(820,463919145969926223),(821,15704481888),(825,119311374590104),(827,133605092409483),(829,864790096045736000),(836,133605428486346),(837,4464548950739855573017),(838,819735405792378934),(840,80273610948666),(841,824250001341440142),(844,927821796849270862),(845,1117019164310954048),(846,62264992854384571494826031),(847,1099011912761753775),(848,80273610948704),(854,436884901942657053),(856,121503618965583),(858,1135006073687965820),(859,132500815487022),(863,1053968768856678506),(865,15369650290),(867,1080990366620901488),(868,864787345521631296),(870,1117024664419229808),(871,74961887021007882399752251),(874,74962256181087484129321052),(880,126458199982199),(922,563003284097818672),(930,8855301932278463569979),(932,73148498417721920294600872),(944,75264635336085756714516649),(970,118209245298823),(973,8855473083357954695207),(986,133605160050886),(987,783705507583754289),(988,118211594363033),(989,1116998273120706712),(990,508960089509019718),(992,76473745663674068514472104),(994,136355683680375),(995,1117024659184681049),(996,563003285641371677),(998,576527830633734206),(999,7158165463547801387146),(1000,563014832191529022),(1003,1425454),(1004,8412670175645416308881),(1011,136354878636151),(1012,118761685434439),(1013,7600923328665922953231),(1014,136354878374007),(1016,11677474879),(1021,968389382498336903),(1025,101717040849042),(1028,1139547611231568050),(1031,968374534997622918),(1032,576496490458341424),(1034,76473561164692741804105885),(1035,1134987379708313724),(1036,864771402066083904),(1039,657604169670852686),(1041,1121502422705234089),(1043,968374537145409671),(1044,98967590600762),(1045,133605160050823),(1046,75264635363083714307678358),(1047,1802435),(1048,16980418780),(1051,1117010367546597430),(1055,14315123807345938333762),(1056,16980418748),(1057,16309330098),(1059,75264487744112721684529319),(1060,563012080190840879),(1062,968374534997680271),(1064,96217603424395),(1065,14430003350),(1066,1117025761380720704),(1069,1139547611231699122),(1072,1139547611231748312),(1073,16644964481),(1075,136351656714294),(1077,62266099870727869073277062),(1080,563012082338488349),(1081,75264598406562216347639958),(1086,133056343752823),(1087,16711983288),(1089,10067493003),(1090,10537320590),(1112,1974499),(1113,1139547611231781052),(1114,752166015869927494),(1124,1135019269840666778),(1128,138554572234864),(1130,4501487472134567878682),(1131,1080990368768385136),(1132,1035945572509343772),(1138,1053942371987087403),(1150,1121523315238314134),(1154,36876591447815424003498039),(1156,594266228929643971420855869454),(1157,1139536064882999490),(1158,9335079437474352136386),(1161,1117027414004408500),(1168,1139516820946280621),(1169,7896134288640320413774),(1172,1090000867967975594),(1174,68723839295536),(1180,1053963273178300620),(1181,113809252540462),(1186,8486326530506415587462),(1190,14429610126),(1193,7084252354570109820987),(1194,133056410607751),(1196,563012080190840849),(1198,1026935627563204762),(1199,118211594215559),(1202,4612235521361185693788),(1209,62126769504303),(1212,73449696845934305800806534),(1214,133605160050838),(1215,139103993176218),(1216,576496490391142429),(1217,553996086655246361),(1218,136905573990569),(1219,118211594494102),(1220,8855405545307201470523),(1233,98967590600800),(1238,16174809151),(1242,576514084523606095),(1243,576496490458251311),(1245,113809789468811),(1249,129207381934285),(1250,118761685926023),(1251,1121530463137489065),(1253,517946396499173414),(1256,1080962878159519856),(1258,15906521293),(1259,126456051982451),(1264,1121529913046130869),(1269,76473745663678469782438082),(1271,9039994568394855858318),(1274,1089971726278901906),(1280,1040450275608510671),(1283,9187505488733838868674),(1287,133603012305043),(1291,549472143847800858),(1296,481917598943272974),(1298,4243215040154167599151),(1299,1139547611231748280),(1301,576514084456497177),(1309,9335151511563212128460),(1310,122105197422654854925770786),(1311,1974318),(1313,15704481907),(1317,1035926881885814886),(1327,128656685883470),(1328,1094500068206264470),(1333,576514084523597841),(1335,4464621029226963197977),(1336,963853889651286074),(1344,9335079437474217869466),(1346,70376932425790),(1350,1117021358501781547),(1352,4501487493026295537711),(1353,136355146326136),(1355,1139547611231649980),(1359,128658296496230),(1361,1094498968359321746),(1362,436884902144081968),(1367,8486470663288824971398),(1369,70376932425787),(1370,70376663965755),(1371,1094498968694866066),(1377,128655075270710),(1378,914297801746956330),(1379,1080992560945946667),(1380,101167352037529),(1384,1117010369157455950),(1387,73148498413213370851410054),(1389,1053968771004162154),(1393,9150512885652569923662),(1394,1116976276981882938),(1395,1139547609419407541),(1399,9298239962829606887517),(1400,9298122867041077305433),(1402,1135033564296872055),(1408,626472924476808980763803721880),(1409,131957099815024),(1410,69521167673662056447795350),(1413,136355684073591),(1425,1117024656970113136),(1426,1080990362393010288),(1427,1089997567486255182),(1428,1040450275608486038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400117 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe38485cd0dfd 0x26634085cd0cf1 0xec2e281bf0001 0x28601d85c48003) (w 0xdc42d8363144d 0x268a05bc3210406 0x2da068c9d10b9a 0x89c01780d104fe)) (q (w 0x474119800d0b52 0xaac15782970076 0x600e80010142 0x4050c03b10c5) (w 0x7ac0f880d08003 0x46400e40b7803a 0xdc5128708824f 0x13bc22e879910b6))) (q (q (w 0x4ce31f80610eae 0x1d3c27785ad0ee9 0x17343db863900c2 0x89c0008233036a) (w 0xec00e8127001a 0xb7c1288132829b 0x341138001023a 0x742e2814d024e)) (q (w 0xba099c03b0142 0x16a4099829708be 0xdc00682270466 0x13bc08e845d10b6) (w 0x49c31f80610eae 0x4050801d0b8a 0x1e6c0c0814d0076 0x18fc030875709de)))) (q (q (q (w 0x16bc0008127029a 0xec119801d001a 0x1dd42e687988003 0x14b43b087c08077) (w 0x173439940a190b6 0x164400b411d8e7e 0x4ce13d80d0824f 0x20a6c809006d)) (q (w 0x9fc099418189c2 0x5fc0684133803a 0x281c0bfc4570aee 0x11a426884cf0266) (w 0x60408e85c50002 0x4cc0bf85c48337 0xdc4e5802e82ff 0x94409984ad0a5a))) (q (q (w 0xec0a785c505be 0x604113800109d2 0x25fa0dec01d001a 0x281c1d941bf852a) (w 0x27ac22c41c190fe 0x70417c84cf037e 0xaac09980d110fe 0x4742e2801d055e)) (q (w 0x6fe00084e90302 0x271403d894d026d 0x67c494840b069a 0x242c05b83fb02fe) (w 0x16842d288b30a72 0x6fc42081bd0336 0x171408e81b509d6 0x1d5a03dc0010302))))) (q (q (q (q (w 0x158c0b685cd0096 0x5c0c081b503d6 0x12e00e800d00f6 0x13ac02584af05bd) (w 0x34113803b029e 0x12b42968037005e 0x171400e82af0002 0x12e00084e90302)) (q (w 0xddc513814b0075 0x89c00085ab0462 0x4cc00e85c5001a 0x88a025c1810096) (w 0x16ac00b811708c6 0x12c01b82030b5e 0xec0a7807b005e 0x740068181044e))) (q (q (w 0x218a025c00109d2 0x6000804b09c2 0x402b84e710c5 0x13c401d404b8b5e) (w 0x16a4290850b089a 0x16bc00080570b56 0x340a882270406 0x17343a7407b803a)) (q (w 0x2941e7830b0242 0xec26d8a07002e 0x3411384f10b42 0x50c0258151023a) (w 0x742d7800100ae 0x13cc08b822307c6 0x742d7800100ae 0xe741ed8126816f)))) (q (q (q (w 0x129422683290a1e 0x2dc2b884f10076 0x16a401b820300f6 0xbc02d82270b56) (w 0x45c111892104a2 0x12c006882302a2 0x742d7800100ae 0x145c1d7880280f7)) (q (w 0x1ec29686130d3e 0x12c0a8811d001a 0x16bc00080571242 0xe44068407b803a) (w 0x402b882300f6 0x7402581510b5e 0x16bc000805709da 0x2de12a801c80f7))) (q (q (w 0x4862d78001071d 0x4fc05080a3006d 0x54404a82af01a2 0x48403d82ab0096) (w 0x18541da40a3803a 0x16a409281530ba6 0x80c2ad85870b56 0x15c278803b089a)) (q (w 0xdc02d85af0002 0xabc068813f0142 0x3a409082ab012a 0x54404c80a301ce) (w 0x7403d82b10096 0x16bc10185ab0476 0x25409f80a1006e 0x34405b80a50242)))))) (q (q (q (q (q (w 0xaac157804b02a2 0x1cc204cc01d00f6 0xd6a073c73d0b9a 0x28401b80990432) (w 0x39c0908095027e 0x54406880b7014a 0x1ec15582af0096 0x16ac2d4850b003a)) (q (w 0x13c401d844d0406 0x16c2d7800100ae 0x34409f80a1006e 0x12c0a88095055e) (w 0x74090807b0556 0xeac1a381348077 0x1e542148357082a 0x39401d80170382))) (q (q (w 0x47406884f10146 0x3402581510266 0xabc2d7800100ae 0xee00e807b0556) (w 0x344338151044d 0xba01dc03b003a 0x7b400e803b02a2 0x15c27385c50076)) (q (w 0x2a14000c5af0002 0xbe0b98036803b 0x9a01dc001097d 0x1d5a013c6fb00c2) (w 0x455a404b80b2 0x106000804080b3 0x84a02dc3a9006d 0x82c01b407b8a0a)))) (q (q (q (w 0x26628c8036812b 0xda050c455006d 0x416a40a38a2a 0x34600082ce816f) (w 0x110a073c001088d 0x14b401b40e98002 0x4861d38036823b 0x1112092c3af006d)) (q (w 0x83401b41278002 0x52e00082d08267 0x21520a7c0011021 0x141448941538a0a) (w 0x5ce4bc803682db 0xda0bfc0011369 0x45594181941e 0x67e3da80368337))) (q (q (w 0xda0dec50512a9 0x411a41bf8612 0x75655b8036839b 0x27d20f5c50515ad) (w 0x44c041ed8a0a 0x6c628281b083e3 0xda0f9c873006d 0x41af420390b6)) (q (w 0x83641580368417 0x27ba108c4c5006d 0x289c01b42138a0a 0x87655180368433) (w 0xda110ca61006d 0x179401b4223952e 0x89e1f78036844b 0x1892116c9e1006d))))) (q (q (q (q (w 0x436a42318002 0x8d600089b68467 0x18da11cc50510f9 0x43e6423b8002) (w 0x9162828b0a8487 0x142123c5050e91 0x141459340518a0a 0x95600082fe8493)) (q (w 0xda12bcb01006d 0x1414254425b8cee 0x1be000806e84bf 0x7a094c129006d) (w 0x5ac01b401f8002 0x99e28283c282d7 0x191a134c293006d 0x24c01b426d8a0a))) (q (q (w 0x9be28287c48127 0xda138c0010c35 0x158401b42738d12 0x9f62de803684f7) (w 0xb0a13fc323006d 0x120c01b42818002 0x64e0c980368507 0xda142c861006d)) (q (w 0x426c428786ba 0xa4e0008a2a8517 0xda14ac00109fd 0x210c01b409d813a) (w 0xa961db8036853b 0xda02fc50500bd 0x1f0401b40d781ae 0x6760ce8036854f)))) (q (q (q (w 0xda085c10b006d 0x14140a3409b8136 0x2e605c8036828f 0xda069c0d3006d) (w 0x403541c98392 0xaa628282ea80d7 0xda0a0c141006d 0x25f401b40118022)) (q (w 0x61600081848557 0x29aa0c3c187006d 0x56c01b40018002 0x5960b2803682b7) (w 0x1c2201bc28f006d 0x139c423428f8e8a 0x15da156c23d02c2 0xab4123823d0902))) (q (q (w 0x23404480e302ee 0x38e11e82090266 0x63a080c1010e31 0x15dc03d80e30112) (w 0x1a4a03dc27915ce 0x153400e4089817a 0x185c05e810d0126 0x6c276845d0eea)) (q (w 0x1d7a044c08902c2 0x1dd42a9854d005e 0x22403c80bd09e2 0x1e600d86ff0336) (w 0x1dfa044c2c108a1 0x154400e40e3824e 0x63e407868c82ef 0x66e07b83ab06cd))))))) (q (q (q (q (q (q (w 0x4aa11ec2710e29 0x4ae3ca885310a2 0x72137c26f0039 0x4f41c242ad885e) (w 0xabe26d8814827b 0x1b8a158c4490dfd 0xbe419a42b581d2 0xaee02c86d6856f)) (q (w 0xab215ec6ad0cd9 0x82c38642ad86ca 0x138452142c18f4a 0xb1e00d801c8587) (w 0x39a11ec23d0c61 0x23411042cb87c6 0x2360ea82050126 0x138437641d58dce))) (q (q (w 0x1174371817f0702 0xf843fd831b0dbe 0x8341f181d500b6 0x104c02682b9018a) (w 0xad20bfc05b04e6 0x5fe0bf841907c6 0x7dc04580f90d19 0xaac242845d097a)) (q (w 0x7540bf820d033e 0x5b62b6816c8117 0xa020bfc9230e9d 0x259425b419f80c2) (w 0x10ba0eac47f0a4e 0x254c39341f78892 0xd4381420d81fe 0x1e0215ac01d04e7)))) (q (q (q (w 0x94406842b989e2 0xb3e2a9801c81a3 0x19ec42082971549 0x9cc0a18145027e) (w 0x13b402b81d90ee6 0x50c0a2813f0cf6 0x6260c4878904e6 0x13e0c48145009d)) (q (w 0x514420815d1061 0x13843c2415d8286 0x13c0ae86b50afa 0x13e0a18145027e) (w 0x94c3614189856a 0xa7215ac145053a 0x4fc33d829b00fa 0x91a03ec143028a))) (q (q (w 0x50c139867b01a2 0x131a068c145027e 0x1b9c068829d03f6 0x19ec14d804f030a) (w 0x62c0a18145027e 0x34613980570e06 0x3aa03ec07d0e05 0x28f446485df01f6)) (q (w 0x7fc072833b007e 0x59c46a84b3010a 0x62c068807d089a 0x138427187851496) (w 0x1c0c14d84e700ae 0x1a8c22d83010d6a 0x50c0a2813f0cf6 0xfe0ae804f04e6))))) (q (q (q (q (w 0xae2027c0c90551 0x1cd43b9407d8a9a 0x7640ae86b50e06 0x4fc33d827300ae) (w 0xfc3c48143028a 0x154c1088762807f 0xfc03e84f11496 0x11ac09f8465028a)) (q (w 0xad201fc1890286 0xfc006870300b2 0x1f42a882b480fb 0xfe01f800d0dce) (w 0x19241c583eb003d 0x17416480ad0d1a 0x7e49d80730042 0x62c00f84ef1495))) (q (q (w 0x4d441484eb0c12 0x24ec40f81370272 0xbb4010836500e6 0x80a00fc40b011e) (w 0x1bc22e8225047e 0x19c3ec837a8043 0x1f60fc877880cf 0x1c62033c03f00cd)) (q (w 0x3fc37a4085839e 0x113448240ad841a 0x34630485ed0d22 0x1c9a075c0c70155) (w 0x3ee33887190b6e 0x48c1ba81270201 0xbc44ae8419071a 0xdbc01f837d01f2)))) (q (q (q (w 0x13cc02b80b3001a 0x192a07fc365085e 0x1234350860307d6 0x3fc07580c3011e) (w 0x75407440ff86fa 0xa4401085710a42 0x17c1bd8419063e 0x1bc1a580f905e2)) (q (w 0xc406180b309de 0x13ac04780c700e6 0x2b141bd402181fe 0xf440dc830708de) (w 0x62c27787750aa6 0x1de43bb86ff03b2 0x13ac03980210e32 0xc4006839d013e))) (q (q (w 0x10bc279805701d6 0x17b2010c0ff06ca 0xd9421784ef059e 0x30c04780210062) (w 0x5a010c4e501d6 0x841ce809f023e 0x8427786e080bf 0x1cc163805e80e7)) (q (w 0x34202fc365085e 0x290c277868d13ae 0x23c1ce805b0696 0xd2402f80c50042) (w 0x1824105869080bf 0xd2c34685570692 0x2d400b808f0162 0x5202fc02100be)))))) (q (q (q (q (q (w 0x4543508603040e 0x5ca00ac08f0162 0xe74346805501a2 0x1562778021011e) (w 0x1bfc3bc81db0355 0x1b8c3bb86390eea 0xdf43ec8073824e 0x5402a802906f6)) (q (w 0x10541dd84190042 0x10bc02b84e509de 0x13ac02f84f306ca 0x1b8200ac03f05da) (w 0x13bc00a802988ea 0xdf403940158042 0xbb41ec837b00ce 0x841dd841900be))) (q (q (w 0xf44218807280ab 0x15400b80cb022a 0x15c01480150006 0x13ac27984ef09ca) (w 0xe7404f8365085e 0x105420c8021011e 0x17c20a801f00be 0x160405d820e802b)) (q (w 0x13bc01482ad005a 0x1034010808f09d6 0xfc1824015802a 0x8601f890a803f) (w 0x6fa014c03f140d 0xfc4864055807e 0x19e01f8a8080bf 0x882039c03f06cd)))) (q (q (q (w 0xfc113408f807e 0x2ee01f82688163 0x9ea065c03f03e9 0xfc0e840d1807e) (w 0x3fe01f828681d7 0xa9a04ec03f0139 0xfc04d4101807e 0x47e01f81c88137)) (q (w 0x232091c03f0335 0x19ac00e403f807e 0x343718105006a 0x66400e408d8dfe) (w 0xd4335800d0dc6 0x10640a041358dfe 0x2a443eb413787c6 0x12ac0ee82e705c6))) (q (q (w 0x5459441398dee 0xb843de413f9402 0x4e439c414385c6 0x1ce42798138828b) (w 0x1cc40a1872909d6 0x31c12d41398e7a 0x138427381448287 0x75c14041398272)) (q (w 0x5761368448828b 0x4320b3c4331271 0x25cc298406980d2 0x14c431781150046) (w 0x71c013851100c2 0x16d402b84eb0586 0x13b42c1801b1486 0xf0420440279486))))) (q (q (q (q (w 0x29bc384405787ba 0x1b5c327870d0e0a 0x8620b9c0350dfe 0x21aa0c2c2570a3a) (w 0x3b400580050222 0x17c2c040ed817a 0x24418d812f009a 0x16c047898707c2)) (q (w 0x1432026c853005a 0x1c2202fc2cd0fda 0x139c0f34189806a 0x340f3419b801a) (w 0x1c2415f86fe8357 0x6fe01a819b085e 0x6540e58043032d 0x166c0bc86110756))) (q (q (w 0x7040f288230b32 0x3840df89850aee 0xe5c0b984ed053e 0x24842788119022e) (w 0x6ac0cd842f06ca 0x9401a86f9001a 0x44c2cb86fe8087 0x1c3c0cd8709085e)) (q (w 0xa2a021c0350086 0x10bc1b281190ac6 0x3401a80170336 0x188a021c1170086) (w 0x87c14440e1858a 0x26b20b9c24f01aa 0x16e445a41798086 0x1920cac42f0616)))) (q (q (q (w 0x16e401a870d0046 0x622011c04308a2 0xd421781790562 0x63c07c812a8337) (w 0xaa40288209049a 0xd9406381e3004a 0x22401a86d7085e 0x14602184510fe2)) (q (w 0x6840ca82670bdd 0x10bc382836509da 0x2ac15482d710a2 0x1b5c22887f100a2) (w 0x65602180350112 0x6540598a710dfd 0xd436b80510336 0x2b22028c0430112))) (q (q (w 0x29c40fb419584f2 0x139c384419b806a 0xd422887f10336 0x1b5c0ca819b8086) (w 0xd437f80430112 0x31c012824c8343 0x22401a86d70342 0x50c0c741a18086)) (q (w 0x1b5c028802502d6 0x50e0218089006a 0x1c40af82d70219 0x14437c81810f9e) (w 0x1fc404480350dae 0x66a028c04308a2 0x57c0a180510166 0xd436b84510fe2)))))))) (q (q (q (q (q (q (q (w 0x66a028c0430112 0x57c0a1805101aa 0x1b5c22887f10342 0xd437f80430112) (w 0x11440d287f080a3 0x1bfc02180890dae 0x1c601a80510e1a 0x93206ac0c30211)) (q (w 0x1c3403880d502e6 0xd436b86ff00a2 0x1fc2028c0430112 0x144038c45109e2) (w 0x10c03840518086 0x31c0cd86fe80e3 0x55c0ca8277049a 0x1fc404486d700a2))) (q (q (w 0x35601a804308a2 0x2cc06380e10155 0x1440ab824d013e 0x11443f880890dae) (w 0xd438280350086 0x5e4011818881c3 0x38413a8025058a 0x144038870501aa)) (q (w 0x10c04480350dae 0x1d92012c01d0047 0x7bc3ad40358386 0x14601182368087) (w 0x8c390828f0295 0x2260da894480e3 0x35601185110039 0x1da41d583b900e5)))) (q (q (q (w 0x1b1c59280ba80e7 0x1bb205dc0f711ae 0x2c2a8854f00e6 0x1da2039c0bb01ee) (w 0x3862ab817504fe 0x4a405084ef0bdd 0x2c09280e10dda 0x2e03980bb01ee)) (q (w 0x1ce07b80bf011d 0x8c00d800b0039 0x104c20c8294803b 0x1eac3b4812501ee) (w 0x7600e80730ef2 0x1ce3bc852701d1 0x352050c1cd0f31 0xa4a005c01d0016))) (q (q (w 0x13ac069401d8ac6 0x34e02e82808177 0xec2070c0230351 0x8c0dd40f78046) (w 0x55e01181b88287 0x52a05bc023016d 0x4e42f9414b8046 0x5ce09c883e82d7)) (q (w 0x1a2a01ec1390079 0x8c3e841798046 0x6601180188303 0x90a09cc1390839) (w 0x8c12a41898046 0x40e0118102832b 0x8a2020c0230081 0x8c137419b8046))))) (q (q (q (q (w 0x5de01181768343 0x142011c023058d 0x8ac0b6405183f6 0x6962a483d682db) (w 0x3820c3c00d030d 0x17ac0b440e18a8e 0x6a62a7802482d3 0x3e41b98015082d)) (q (w 0x235c01240158696 0x6e612280248357 0x6ee376853b0db1 0x920dfca430049) (w 0xfc37041c18b02 0x16c20941c393ae 0x117405182e4838f 0x726128814a8147))) (q (q (w 0x1e9a0e5c05b0435 0x74638785530416 0xf9401e835301c5 0xc2c1b4879307ce) (w 0x74425580e70ede 0x1f5a01ec76f0706 0x2ec01740e389da 0xc401241d1817a)) (q (w 0x2fe05f812283ab 0x1f5a091c5450049 0x48c3be41d789e2 0x461fb80108247) (w 0x55a0edc07f0049 0x4bc10241dd80ee 0x1de03b810283c7 0x132081c13b0049)))) (q (q (q (w 0x261c00f404d89d2 0xf8c3f4401f90a6 0x1c540b1844906da 0x14401641e58e32) (w 0x13bc35f802480a3 0x1e820f3c01b001a 0x194c224879709c6 0x1bac3b3847f014a)) (q (w 0x1d5408b865f001a 0x59406841e783ce 0xfc008855102ea 0x8c2a886bf0023) (w 0x34600686eb03ce 0x1bac06880410f49 0x24c10e41e7801a 0x134047805b08ba))) (q (q (w 0x2943b381e71486 0x197c00686eb013e 0x98c0284093822e 0x17e4049802500a3) (w 0x45c32f80d10f4a 0x55a049c00d0dd6 0x82068c17102de 0x5060a08285092e)) (q (w 0x9940bc858b0349 0xa920abc549004a 0x21c437641218242 0x920b7c6df0cda) (w 0x4fc05541718cd6 0x77e0ef80b6834b 0x92042c0850155 0x16437f41e78b26)))))) (q (q (q (q (q (w 0xf601e864483eb 0x4220fbc5310049 0xcc0f140c98192 0xce094801500b6) (w 0x672094c4f30fad 0x112421b83e30832 0x3260648106833b 0xe7405583e90cd1)) (q (w 0x20e2168083038e 0x41e386857f0f65 0x8d20f1c39b0e4d 0x6a405541f98536) (w 0x7fe15981008353 0x92017c0c1005d 0x502060c01b13ae 0x80431d4205857e))) (q (q (w 0xa0c276845c840f 0x82e0f98b048413 0x47402a86110ae1 0x27542cf405580b6) (w 0x143c290839d1476 0x24c335420d8a16 0x6860a381a0841f 0x83e0128585041d)) (q (w 0x70a049c0930eed 0x3427781c388ba 0x7d62a881f48423 0x2d449c84190465) (w 0x16c22e809d02ca 0x4dc093409d807e 0x13a44eb40b58892 0x59627181c2826f)))) (q (q (q (w 0x59e2f780f102cd 0x7f210cca4302ed 0x164c1df8a6f09d2 0x45c0bb801b0a22) (w 0x290c106417783ea 0x5de0bb821883eb 0x193c3868a6f0e09 0x17fc417819c83fb)) (q (w 0x49c073841915c6 0x13ac08c8563022e 0x1f1c000420d82ee 0x46410687570c7e) (w 0x83601184eb022e 0x83610684e90275 0x13ac3eb80770e9d 0x1de400684e909da))) (q (q (w 0x17fa03bc20d0232 0x83c0fe420d807e 0x1fe08b807700fe 0x1fc58180410f55) (w 0x2742ff404180ee 0x464277856301ce 0x1dc0bb800d022e 0x94c14140418082)) (q (w 0xb2c142407f8406 0x13bc08c856308f6 0x3401b807f08ba 0xde0bb804100ee) (w 0x4fc3eb80dd0ce9 0x19bc31381750332 0x72a04ec5570156 0x1d7440b804501f2))))) (q (q (q (q (w 0x9fc3eb85630b6e 0x5d40cc813f0856 0x942ab80ab013a 0xdc08181190226) (w 0x1dc04980410036 0x9c43ab404582ee 0x18fc5778175027e 0x942ab80ab008a)) (q (w 0xdc08181190226 0x69201bc0410036 0x1a740b8855702ea 0x1f5c310818b03ba) (w 0xdc37f81350232 0xde00680770126 0x6c081404189c2 0x1de2728036808b))) (q (q (w 0x18bc37d8ae50001 0xdc0a8803b013b 0xee03b81170232 0x3e625c81690ca9) (w 0x169407285890d6d 0x3e41ce83950826 0x834073803f0156 0x8c420c809d0076)) (q (w 0x1dc22e8093001a 0x54408c81170082 0x294055403b806e 0x2a4c27e8051007e) (w 0x340a8803b1486 0x10422e813b006e 0x10409d81c1022e 0x23201dc03709c6)))) (q (q (q (w 0xde01b803b09c2 0xee07084910cc1 0x1f5a020c15f0fad 0x5843eb405180ea) (w 0x1de0da81ea80eb 0x1f5a046c1b50361 0x9ac3eb40938d92 0x29606f87d6813b)) (q (w 0x1f5a06fc8270fad 0x20b43eb40e18f9e 0x1b603687d681f3 0x66a09ac1b50481) (w 0x4ac3eb413f836a 0x1e603c87d68257 0x1f5a076c1b501d9 0x8243eb40c98192))) (q (q (w 0x13e02787d682bf 0xe0c08b81e10c99 0x46431684eb0dbe 0x58600680370dc6) (w 0x54437481950dd9 0x584378801b09d2 0x18b407184eb0dbe 0xdc00686eb0232)) (q (w 0x13ac13886de82c3 0x1b8c0b086f30846 0x46431681130cda 0x58601b800d0dd6) (w 0x1b5c2c282110049 0x584255800d006e 0x7d4283808682d3 0x18642fe81a3042e))))))) (q (q (q (q (q (q (w 0x5ac0b9808b02a2 0x106421080170de2 0xfc41f983eb07ea 0x1b940e18001024e) (w 0x45c32681130cda 0x58425586d70b0a 0x18b40b486df0706 0x3401b86e30232)) (q (w 0x18448440018b0e 0x400681d709c6 0x5a436f81610dae 0x3401b81190c5a) (w 0x42db86f28003 0x1b7c1c181130cda 0x1b8c08c862d02d2 0x1b5a000c00d006e))) (q (q (w 0x5a006c6e9039a 0x40fb40378a7a 0x4541bc40878276 0x9453781df077e) (w 0x4ec37f87050e12 0x4ec02c808704ba 0x21e270813b03ce 0x58c38a819d01e5)) (q (w 0x438987190e42 0x44e4b980e281e7 0x3141f0844b0071 0x1c241178989007e) (w 0x1e6201cc00b0c06 0x8ec2b181150076 0x2e401c801701ce 0x2c12e813b0c06)))) (q (q (q (w 0x3da01cc22f0f32 0xe42ae842d0e8a 0x97400081130e12 0x13ac04380f300be) (w 0x974057822f01c6 0x38c275808701e6 0x8bc146805e8073 0x1eac0ec879d0e1a)) (q (w 0x38c01c80010e4a 0x78c390403989c2 0xe409d80010dea 0x4b408a81908077) (w 0x23442bc862903be 0xec12e8103014e 0x41c012403b8072 0x138401c813b0076))) (q (q (w 0xee00080808073 0x8f201cc0450071 0x17e0878115042a 0x1c52040c1110c61) (w 0x1c9438c87210a12 0xe62748038810f 0x14ac03f40af8432 0xe4117807f8406)) (q (w 0xfc01b40c5815e 0x2bc54f845d0922 0xe454987090dea 0x75c000801b045e) (w 0x33201bc6ff004a 0xde117803703ae 0x172a01fc0f1038d 0x1bd4384803703b2))))) (q (q (q (q (w 0x1ac411140f38002 0x1bec07bc53f052e 0x3cc062845d09de 0x437a8039015e) (w 0x3ce37f80370e12 0x10dc0568419007d 0x5c27786fb0ba2 0x1c3c0c08557019a)) (q (w 0x2bc11786ff01e6 0x437a80390e0e 0x11da01bc0370e12 0x18f40a582990222) (w 0x2c0c2c2825d03be 0xe40ed847d1526 0x50201bc001006e 0x9f400d802502ea))) (q (q (w 0x31422e80af045e 0x3ea01fc039006e 0x40a040c0dd0102 0x31601c803f0b02) (w 0x942ab8011002d 0x1604057822f018a 0x4601c8037007e 0xe423e81050049)) (q (w 0x4200bc0010022 0x96454f4037947e 0xb40fd8037002e 0x138c00840178072) (w 0xe416081db002e 0x138c0228011020a 0x6243be40118022 0x4400640178eea)))) (q (q (q (w 0x4400081ba801b 0xde01881b8805b 0x17a4044809100ed 0x4cc0444039818e) (w 0x2b0c286403f817a 0x4a400080110fda 0xde01b804589d6 0x1140188001035d)) (q (w 0x2460ea80448113 0x26ec07786cf029d 0x76405d80c7031e 0x24436685d50fce) (w 0x11404480370022 0xcc3f340898252 0xdc0448009004a 0x11401884eb08ba))) (q (q (w 0x1bca018c4ef09ca 0x8c01840339092 0x4cc092814c806f 0x4c40978098808b) (w 0x64c0038015008a 0x2b429f4045823a 0x271c15781fe8113 0x47405880ff0c3e)) (q (w 0x304018409184f2 0x31c0698038815f 0x2c9411c871d03b2 0x4a400080370a9a) (w 0xde01880af000e 0x4436b80330dd9 0x212403f86f28067 0x436c86d70dda)))))) (q (q (q (q (q (w 0xdc01881290022 0xc201cc4eb08ba 0x543484045808a 0x1fe01c8031000e) (w 0x403f801502f5 0x11401880070252 0x1c01f80370072 0xc409480370072)) (q (w 0x682003c4ef09ca 0x30c0f640158022 0x75c03780050082 0x4415d4015802a) (w 0xb4088816e8063 0xb600380110de6 0xc601881d713ad 0xde37d87350eb9))) (q (q (w 0x31c291843b0255 0x1c55782670073 0x75c01880c7009e 0x5600a801b0352) (w 0x31c0f680750071 0x48a018c007009e 0x44371803100f2 0x5412f81a904be)) (q (w 0x51c09b8024802b 0x44415e40318022 0xc447282010c5a 0x540ec86df0dae) (w 0x1bb400086d9000e 0x45432840318022 0x1c9422487eb07ea 0x54000871503ca)))) (q (q (q (w 0xe601880c7000e 0x76401280270501 0xc406380150072 0x7b4249824e804f) (w 0x173c0a1814900ba 0x9140ec84e9151a 0x4013854502a6 0x9e01880c7002a)) (q (w 0xeac0d640398046 0x842f48067082a 0x41e481c50236 0x18c201fc0c711fa) (w 0x2064426855d034e 0x408d80bf0bd2 0x20438f4041837a 0x1c740de803f0082))) (q (q (w 0x437a871502c6 0x9c0188007002a 0xf7a013c0390a9a 0x9240f6802b057e) (w 0x31c003813500ee 0xeac024818e807f 0x1060108067082a 0x76421d80d30bd1)) (q (w 0xe4013803f037a 0x9e01880c7002a 0x437d8159029d 0x40444039800e) (w 0x1ec0878214807f 0x9e405980cf049a 0x49c1f183eb0ca2 0x1c540b18449010e))))) (q (q (q (q (w 0x2ac01880070002 0x4542b14045804e 0x1c00a804301fa 0x10e02280270156) (w 0x153c021815d0049 0x153c01180270156 0x1982013c0270156 0x44408a874502f2)) (q (w 0x2c8c02c40438e42 0x1c22022c0270e12 0x1eb2024c0270142 0x2134020804703f2) (w 0x1cfc008843b0bd2 0x2c38480010e42 0x12e02582808083 0x1240de88fd0081))) (q (q (w 0x1140138015018e 0x153c06a40318062 0x9e01380310156 0x7643a7819f0c71) (w 0x7c433c40318ef2 0x10408880308083 0x1b8c00386ff018e 0x438c81d90022)) (q (w 0x6a400a80270ef2 0x2a200ac02704be 0x1bc0648251013a 0x436c80530e4a) (w 0x3c410a40278022 0x1c5400a80b5024e 0x9c000800702c6 0x1c01780930bd2)))) (q (q (q (w 0x4400086d900a6 0x2d402f4027802a 0xfa41f587250ca2 0x58c01380ab01ce) (w 0x5400380010e2a 0x4400a808a804f 0x116008808a805f 0x1eec14481970149)) (q (w 0x37c0708095013a 0x1bc001805101c6 0xf240e2800103a2 0x28c06f404983ae) (w 0x2c1455781f301c6 0x31c003804f80b6 0x75c00a802f0092 0x60405a86f2805f))) (q (q (w 0x75c37040518de2 0x38c37581ef00a2 0x1c00886df078e 0x14601780ab002a) (w 0x11cc27e81df01b1 0x38c0128a9f1526 0x1400480e104a2 0x9c03787e70006)) (q (w 0xe0eb8051005e 0x26c216840d00d9 0x47407c827904ee 0x614307809a800b) (w 0x26400280b3047e 0x47409e815f08ba 0x8c001400581c6 0x2364088863a80a7))))))))) (q (q (q (q (q (q (w 0x1d4c1c085b712b2 0x14c2a98af50e0a 0x140558027000e 0x5401780510006) (w 0x1bca001c1d70002 0x2c12013c73501ee 0x2e402d806504a2 0x1c94000871d000e)) (q (w 0x1bc06380010d36 0x16c1308b04805f 0x54022802f018e 0xaaa017c0070006) (w 0x1c38a80c7057e 0x54028c0450002 0x11740d989c280a7 0x2c140f9801f07c6))) (q (q (w 0x56c063805b0556 0x1c01b401f800e 0xfc0888097033e 0xbc02981d900aa) (w 0xf2402280c7038a 0x1c00180150002 0xcc07b8836805f 0x1b6436f83c701ce)) (q (w 0x5400380110002 0x73a019c02f0006 0xde003800102c6 0xfa408a85630c95) (w 0xf1201fc75b01fa 0x39c1f485ff022a 0xe040ec80c30502 0xc0378037007e)))) (q (q (q (w 0xcc01780ab000e 0x85408786508067 0x39c05a812707d6 0x54000871502c6) (w 0xcc01780ab000e 0x1d4c2a98024806f 0x1c1201fc01b000e 0x942a98af5125a)) (q (w 0xdc0ec803f01ee 0xbc05580330036 0x10ea017c003002a 0xce02d808f05ca) (w 0x1ac2b181110071 0x1340ec80070eb6 0xc0288045018e 0x25ca01bc02f002a))) (q (q (w 0x2a342f3801901a2 0xe04012806b0ab2 0x31c02684e9006e 0x4402881d9008a) (w 0xbc2368003002a 0x31c01940198792 0x4400086d90067 0x1b7c07b802c806f)) (q (w 0xdc00c80070022 0x6600a8003005e 0x35c08589c70201 0xe4424875d023a) (w 0xb60ec80070df6 0x5401780330031 0x1c0b180850033 0x1c4c10240378002))))) (q (q (q (q (w 0x54274871f0102 0x1c5437a802f0006 0xdc000800702c6 0x1b7c41b8448806f) (w 0xfe00c80070022 0x13a40038a5f02a9 0x1c32022c00715a2 0x1141c080ab03de)) (q (w 0xc0178019006e 0x60c07280f4809b 0x2884100805d021a 0x7640f78a8d0f4a) (w 0x7bc54940518702 0xe0405584e900a2 0xbc00c8037008a 0x1122026c04d0006))) (q (q (w 0x11402680b30bc2 0x64055802f007e 0x1b7a01fc003006e 0x1c00886d7004e) (w 0xc01b81d9002a 0x5fc0744027807e 0xe401680910832 0x1bec39588490eba)) (q (w 0x6400a802f000e 0xfc001803703b2 0x43c327402d804e 0x42e880ad0526) (w 0x2bc2017c0f70702 0x2cc22480399092 0x9c016802f01ee 0x640558037007e)))) (q (q (q (w 0x25a022c0150006 0xe41408061022a 0xbc07b81d90002 0xdc01f8027005a) (w 0x5400180190156 0xe0168449008a 0x2ac0f780430ac5 0x1c00087ab0092)) (q (w 0xc3768709002a 0x31c02740198022 0x4437681ab004f 0x1c00c801b002a) (w 0x12a00cc1d70006 0x1c84021802d808e 0x30c00387090002 0x1bc017c0110dda))) (q (q (w 0x1eac00c80110dda 0xcc37640378006 0x18c44140338022 0x158c01786030073) (w 0x1eac003800b03de 0x6401b80330156 0x158a017c003002a 0x9940f780710222)) (q (w 0x2ac01780b30cc2 0x543d580370066 0xc37680010e42 0x1c82017c0070022) (w 0xc3768001003e 0x6ac01780150022 0x7e017801b0006 0x1bb4000802d0e41)))))) (q (q (q (q (q (w 0xc00c80070022 0x3943a28a16805b 0xe430180690222 0x1c2400084e9158e) (w 0x6c00c80030016 0x2e016801f005e 0x19cc51d841900e5 0x13a4059811d0282)) (q (w 0x1cfc017801f0066 0x44376800b002a 0x1f243d640198006 0x439086810032) (w 0xcc00580b30a4e 0x5400886ed003e 0x198400e81110006 0xcc055800b0166))) (q (q (w 0x4400186ed003e 0x19aa001c015000e 0x38c3bb400b81c6 0x142a9877f0302) (w 0x5c3ba80010156 0x4437180150016 0x5c01380030ef2 0xc37180070016)) (q (w 0xc2002c0150022 0x438c807d022a 0x1400886e3000e 0x1f2005c0030efa) (w 0x1b8c3be800b0166 0x400187190022 0x15406d400b800a 0x5400387330dfe)))) (q (q (q (w 0x1c643bc800503b2 0x1600580010006 0x2aa005c0230015 0x1dd40058553000a) (w 0x2e0eb80058006 0x62c09f81110081 0x1de40ec84e90eee 0x438c80050016)) (q (w 0xe00380030dfe 0x28fc001400589c6 0x5627080028017 0x138c00a8245037d) (w 0x1840a240178006 0x16002800c8033 0xc06384e300ed 0x194a00ec00701da))) (q (q (w 0x1a6432485ed07d6 0x7400d81a8803f 0x760058005002e 0x6f4061808d1109) (w 0x2c00280ed003a 0x5b41094005800e 0x9e0118016803b 0x742c681e90f3d)) (q (w 0xf7c20683e30052 0x234015895f0bd2 0x19f43ba807703da 0x8e42a680c7026a) (w 0x140018007004e 0x138c00680170016 0x138456140058006 0x1b643718003036e))))) (q (q (q (q (w 0x1fb400886d70002 0x19ac0418a9e801b 0x13840128a5f1526 0x3c40028003000e) (w 0x76063808e802f 0x15e40ab81110079 0x5f408380a7025a 0x1c00b80250076)) (q (w 0x43c002801d0156 0x1f9a00bc00d01e2 0x340788017003a 0xadc1254017800a) (w 0x16c58287b900ae 0x3400180c70556 0x260a00ec005000e 0x176c0f7837f0272))) (q (q (w 0xa6405b868f03a6 0x9940bc82a30542 0x641f6811509fa 0x63433581090186) (w 0x11dc23e8a5f1526 0xc0008a3f09c2 0x2ac00b8007001a 0x2c1200cc025003a)) (q (w 0x1b3c063805b0392 0x6434d85d50fce 0x140038001002e 0x3600184e3001a) (w 0x6c00a8165036d 0x436c800d0006 0x5600886e30dae 0x5e063805b0415)))) (q (q (q (w 0x154c00cc0230019 0x22c438e80170156 0xc003800109c6 0x600a8005001a) (w 0x6e3a98111040d 0x9dc28184d70201 0x84065811f0936 0x8b40c382030852)) (q (w 0x7a200ec12101d6 0x7457a8115006a 0x6c46c82010c76 0x1c143a987750316) (w 0x2ac00c8adb0aa6 0x28fc27188b1002e 0x1400a84e1000e 0x6000800d0006))) (q (q (w 0x1c04f80b3003d 0x3c009880f0156 0x400886dd0012 0x1dc1418166800b) (w 0x4243a384e1000a 0xbb400482ef0006 0xbd4009800f05ee 0x1b74003800b0e66)) (w 0xc27180110002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h79 h80 h93 h95 h109 h111 h112 h123 h125 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2400117 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1247,Z2265,Z3706⟩,⟨Z402,Z1439,(R u119 Z2627 119),Z3957⟩,⟨(R u80 Z710 80),(R u98 Z1740 98),Z2897,(R Z4057 u93 93)⟩,⟨(R u82 Z1010 82),Z2019,(R u63 Z3135 63),Z4142⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1319 82),Z2344,Z3866⟩,⟨Z515,Z1512,Z2693,(R Z4000 u112 112)⟩,⟨(R u80 Z820 80),(R u34 Z1802 34),Z2965,Z4075⟩,⟨(R u82 Z1107 82),(R Z2089 u45 45),(R (R Z3225 u125 125) u128 128),Z4158⟩⟩,⟨⟨(R u65 Z221 65),Z1375,(R (R Z2457 u16 16) u176 176),Z3915⟩,⟨Z554,(R u63 Z1560 63),Z2753,Z4022⟩,⟨(R u82 Z910 82),(R Z1877 u45 45),Z3016,Z4097⟩,⟨Z1161,(R u98 Z2154 98),(R u63 Z3266 63),Z1161⟩⟩,⟨⟨Z310,Z1403,(R u34 (R u18 Z2560 18) 34),Z3936⟩,⟨Z611,(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2834 119) 127),Z4039⟩,⟨Z961,(R u98 Z1949 98),(R Z3092 u188 188),Z4116⟩,⟨Z1210,(R (R Z2222 u111 111) u123 123),Z3488,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1264,(R Z2275 u112 112),Z3771⟩,⟨(R u65 Z440 65),Z1446,Z2636,Z3981⟩,⟨(R u80 (R u79 Z752 79) 80),Z1751,(R Z2933 u185 185),(R Z4061 u93 93)⟩,⟨Z1025,Z2031,Z3183,Z4146⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1328 82),(R u109 Z2363 109),Z3899⟩,⟨Z532,Z1520,Z2699,Z4008⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z2990,Z4079⟩,⟨(R u82 Z1114 82),(R u109 Z2102 109),(R u63 Z3232 63),Z4162⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1390 u95 95) u123 123),(R (R Z2461 u16 16) u176 176),Z3921⟩,⟨Z558,(R u63 Z1571 63),Z2779,Z4027⟩,⟨Z917,(R u109 Z1892 109),(R u63 Z3024 63),Z4101⟩,⟨(R u119 Z1174 119),Z2170,(R u63 Z3270 63),(R u119 Z1174 119)⟩⟩,⟨⟨(R u79 Z331 79),Z1421,(R u98 (R u82 Z2586 82) 98),Z3942⟩,⟨Z626,(R u98 (R u65 Z1689 65) 98),(R u127 (R u119 Z2843 119) 127),Z4044⟩,⟨Z966,(R (R Z1979 u55 55) u167 167),Z3111,Z4120⟩,⟨Z1217,Z2229,Z3553,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1283 u93 93),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3817⟩,⟨(R u65 Z449 65),(R Z1470 u157 157),Z2652,(R Z3986 u93 93)⟩,⟨(R u80 (R u79 Z805 79) 80),Z1779,Z2947,Z4065⟩,⟨(R Z1070 u93 93),Z2056,(R Z3199 u190 190),Z4150⟩⟩,⟨⟨Z172,Z1343,Z2375,Z3903⟩,⟨(R u79 Z543 79),Z1542,(R (R Z2724 u55 55) u181 181),Z4014⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1838 98),Z2995,(R Z4085 u112 112)⟩,⟨(R u82 Z1121 82),Z2114,(R u63 Z3237 63),Z4166⟩⟩,⟨⟨Z244,Z1394,Z2512,Z3925⟩,⟨(R (R Z591 u16 16) u140 140),(R (R Z1629 u16 16) u160 160),Z2788,Z4031⟩,⟨Z936,Z1905,(R u63 Z3031 63),Z4107⟩,⟨Z1186,(R Z2196 u171 171),(R u63 Z3274 63),Z1186⟩⟩,⟨⟨(R u79 Z340 79),Z1426,Z2614,Z3946⟩,⟨(R u109 (R u79 Z648 79) 109),(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2850 119) 127),Z4048⟩,⟨(R u18 Z981 18),Z1988,(R (R Z3118 u123 123) u128 128),(R Z4133 u112 112)⟩,⟨Z1225,Z2236,Z3633,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1303 18),Z2329,Z3848⟩,⟨Z471,Z1503,Z2682,Z3994⟩,⟨(R u80 (R u79 Z811 79) 80),Z1790,(R (R Z2960 u123 123) u125 125),(R Z4070 u112 112)⟩,⟨(R Z1075 u93 93),(R Z2062 u112 112),Z3221,Z4154⟩⟩,⟨⟨(R Z193 u66 66),(R Z1366 u155 155),(R u63 Z2399 63),(R Z3909 u112 112)⟩,⟨Z547,(R Z1549 u93 93),(R u119 Z2730 119),(R Z4018 u93 93)⟩,⟨(R u82 Z903 82),Z1850,Z3004,Z4093⟩,⟨(R (R Z1151 u55 55) u151 151),(R u98 Z2145 98),(R u63 Z3243 63),(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨(R Z295 u66 66),Z1399,Z2538,(R Z3931 u112 112)⟩,⟨Z607,(R u80 Z1644 80),Z2795,Z4035⟩,⟨Z949,(R u98 Z1937 98),Z3042,Z4111⟩,⟨Z1191,Z2211,Z3327,Z1191⟩⟩,⟨⟨(R u79 Z346 79),Z1430,(R (R Z2620 u55 55) u179 179),(R Z3952 u112 112)⟩,⟨(R u109 (R u79 Z659 79) 109),(R u98 Z1735 98),(R u119 Z2886 119),(R Z4052 u93 93)⟩,⟨(R u82 Z1000 82),(R u119 Z2003 119),(R Z3123 u128 128),(R Z4137 u112 112)⟩,⟨Z1231,Z2253,Z3644,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1248,Z2269,Z3756⟩,⟨(R u1 Z421 1),Z1440,Z2630,Z3958⟩,⟨(R u80 Z713 80),(R u98 Z1742 98),(R Z2911 u128 128),(R Z4058 u93 93)⟩,⟨(R u82 Z1011 82),Z2020,(R u63 Z3137 63),Z4143⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1322 82),Z2345,Z3868⟩,⟨Z520,Z1514,Z2695,Z4002⟩,⟨(R (R u80 Z829 80) u112 112),(R u34 Z1810 34),Z2966,Z4076⟩,⟨(R u82 Z1108 82),(R u109 Z2091 109),(R (R Z3226 u125 125) u128 128),Z4159⟩⟩,⟨⟨(R u65 Z226 65),Z1381,(R (R Z2458 u16 16) u176 176),Z3916⟩,⟨(R u79 Z555 79),(R u63 Z1562 63),Z2755,Z4023⟩,⟨(R u82 Z912 82),(R u109 Z1880 109),Z3017,Z4098⟩,⟨(R u119 Z1162 119),(R u98 Z2157 98),(R u63 Z3267 63),(R u119 Z1162 119)⟩⟩,⟨⟨(R u79 Z328 79),Z1404,(R u34 (R u18 Z2561 18) 34),Z3937⟩,⟨Z615,(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2837 119) 127),(R Z4041 u112 112)⟩,⟨Z962,Z1955,(R Z3093 u188 188),Z4117⟩,⟨Z1211,Z2223,Z3495,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1265,(R u109 Z2307 109),Z3773⟩,⟨(R u65 Z443 65),Z1454,(R u119 Z2639 119),Z3982⟩,⟨(R u80 (R u79 Z755 79) 80),Z1763,(R Z2934 u185 185),(R Z4062 u93 93)⟩,⟨Z1038,Z2041,Z3184,Z4147⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1329 82),(R u109 Z2364 109),Z3900⟩,⟨(R Z534 u15 15),Z1539,Z2700,Z4009⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),Z2991,Z4080⟩,⟨(R u82 Z1115 82),(R u109 Z2103 109),(R u63 Z3233 63),Z4163⟩⟩,⟨⟨(R u65 Z237 65),(R Z1391 u123 123),Z2488,Z3922⟩,⟨Z562,(R Z1574 u15 15),Z2781,Z4028⟩,⟨Z924,(R u109 Z1893 109),(R u63 Z3025 63),Z4102⟩,⟨(R Z1176 u95 95),(R Z2191 u171 171),(R u63 Z3271 63),(R Z1176 u95 95)⟩⟩,⟨⟨Z333,Z1423,(R u98 (R u82 Z2587 82) 98),Z3943⟩,⟨(R (R Z640 u15 15) u45 45),(R u98 (R u65 Z1692 65) 98),(R u127 (R u119 Z2846 119) 127),Z4045⟩,⟨Z967,(R (R Z1982 u55 55) u167 167),Z3112,Z4121⟩,⟨Z1222,Z2230,Z3606,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1286 u93 93),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3823⟩,⟨(R u65 Z450 65),(R Z1471 u157 157),Z2673,Z3987⟩,⟨(R u80 (R u79 Z806 79) 80),Z1780,Z2948,Z4066⟩,⟨(R Z1071 u93 93),(R Z2058 u112 112),(R Z3200 u190 190),Z4151⟩⟩,⟨⟨Z176,Z1356,(R Z2381 u112 112),Z3905⟩,⟨(R u79 Z544 79),Z1545,(R (R Z2726 u55 55) u181 181),Z4015⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z2997,(R Z4086 u112 112)⟩,⟨Z1126,(R u34 Z2122 34),(R u63 Z3239 63),Z4167⟩⟩,⟨⟨Z276,Z1395,Z2513,Z3927⟩,⟨(R u80 Z592 80),(R (R Z1630 u16 16) u160 160),Z2789,Z4032⟩,⟨Z937,(R u34 Z1910 34),(R u63 Z3035 63),Z4108⟩,⟨Z1187,Z2198,Z3317,Z1187⟩⟩,⟨⟨(R u79 Z341 79),Z1427,(R (R Z2615 u55 55) u179 179),Z3948⟩,⟨(R u109 Z651 109),(R u98 Z1730 98),(R u127 (R u119 Z2852 119) 127),Z4049⟩,⟨(R u82 Z997 82),(R u119 Z1996 119),(R (R Z3119 u123 123) u128 128),(R Z4134 u112 112)⟩,⟨Z1226,Z2241,Z3637,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1306 18),Z2341,Z3849⟩,⟨(R Z509 u66 66),Z1504,Z2690,Z3995⟩,⟨(R u80 Z814 80),Z1792,(R (R Z2961 u123 123) u125 125),Z4072⟩,⟨Z1076,(R Z2063 u112 112),Z3222,Z4155⟩⟩,⟨⟨Z194,(R Z1367 u155 155),(R (R Z2404 u15 15) u45 45),Z3912⟩,⟨Z548,(R Z1550 u93 93),Z2732,Z4019⟩,⟨(R u82 Z906 82),Z1852,Z3010,Z4094⟩,⟨(R (R Z1153 u55 55) u151 151),(R u98 Z2148 98),(R u63 Z3246 63),(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨(R Z299 u66 66),Z1400,Z2541,Z3933⟩,⟨(R u80 Z608 80),(R u80 Z1646 80),Z2799,Z4036⟩,⟨Z951,(R u98 Z1942 98),Z3071,Z4112⟩,⟨Z1192,(R (R Z2217 u111 111) u123 123),Z3328,Z1192⟩⟩,⟨⟨Z349,Z1433,(R u119 Z2621 119),Z3954⟩,⟨Z671,(R u98 Z1736 98),(R u119 Z2888 119),(R Z4053 u93 93)⟩,⟨(R u82 Z1007 82),(R Z2006 u111 111),(R u63 Z3125 63),(R Z4138 u112 112)⟩,⟨Z1235,Z2257,Z3661,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1254,(R Z2270 u112 112),Z3757⟩,⟨(R u1 Z423 1),Z1441,(R u119 Z2632 119),Z3959⟩,⟨Z722,(R u98 (R Z1745 u66 66) 98),Z2912,(R Z4059 u93 93)⟩,⟨Z1021,Z2021,(R u63 Z3139 63),Z4144⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1323 82),(R u109 Z2361 109),Z3895⟩,⟨Z522,Z1516,Z2696,Z4006⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),Z2975,Z4077⟩,⟨(R u82 Z1109 82),Z2093,(R (R Z3227 u125 125) u128 128),Z4160⟩⟩,⟨⟨(R u65 Z227 65),(R Z1388 u95 95),(R (R Z2459 u16 16) u176 176),Z3917⟩,⟨(R u79 Z556 79),(R u63 Z1566 63),Z2767,(R Z4025 u112 112)⟩,⟨(R u82 Z914 82),(R u109 Z1886 109),(R u63 Z3019 63),Z4099⟩,⟨(R u119 Z1165 119),(R u98 Z2160 98),(R u63 Z3268 63),(R u119 Z1165 119)⟩⟩,⟨⟨Z329,Z1413,(R u98 (R u82 Z2577 82) 98),Z3938⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2840 119) 127),Z4042⟩,⟨Z963,Z1958,(R Z3094 u188 188),Z4118⟩,⟨Z1213,Z2224,Z3496,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1277,(R u109 Z2309 109),Z3774⟩,⟨(R u65 Z446 65),Z1456,(R Z2644 u123 123),Z3984⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1768,(R Z2935 u185 185),(R Z4063 u93 93)⟩,⟨Z1052,Z2044,Z3194,Z4148⟩⟩,⟨⟨Z139,(R u82 Z1332 82),(R u109 Z2365 109),Z3901⟩,⟨(R u79 Z539 79),Z1540,(R (R Z2721 u55 55) u181 181),Z4010⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),Z2992,Z4081⟩,⟨(R u82 Z1119 82),Z2106,(R u63 Z3235 63),Z4164⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1392 u95 95) u123 123),Z2499,Z3923⟩,⟨Z565,Z1606,Z2782,Z4029⟩,⟨Z934,(R u109 Z1898 109),(R u63 Z3029 63),Z4103⟩,⟨Z1182,(R Z2193 u171 171),(R u63 Z3272 63),Z1182⟩⟩,⟨⟨(R u79 Z334 79),Z1424,Z2594,Z3944⟩,⟨(R u79 Z645 79),(R u98 (R u65 Z1694 65) 98),(R u127 (R u119 Z2847 119) 127),Z4046⟩,⟨Z969,(R (R Z1983 u55 55) u167 167),Z3113,Z4122⟩,⟨Z1223,Z2233,Z3613,Z1223⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u18 Z1290 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3842⟩,⟨(R u65 Z452 65),(R Z1473 u157 157),Z2678,Z3988⟩,⟨(R u80 (R u79 Z808 79) 80),Z1781,Z2958,Z4067⟩,⟨Z1072,(R Z2059 u112 112),(R Z3201 u190 190),Z4152⟩⟩,⟨⟨(R Z190 u66 66),(R Z1363 u155 155),(R u63 Z2388 63),Z3906⟩,⟨(R u79 Z545 79),Z1546,(R u119 Z2727 119),Z4016⟩,⟨(R u82 Z901 82),(R u98 Z1840 98),Z2998,Z4090⟩,⟨Z1129,(R u34 Z2125 34),(R u63 Z3240 63),Z1129⟩⟩,⟨⟨Z289,Z1397,Z2525,Z3928⟩,⟨(R u80 Z597 80),(R (R Z1631 u16 16) u160 160),Z2793,Z4033⟩,⟨Z941,(R u98 Z1932 98),(R u63 Z3036 63),Z4109⟩,⟨Z1188,Z2200,Z3318,Z1188⟩⟩,⟨⟨(R u79 Z343 79),Z1428,(R (R Z2616 u55 55) u179 179),Z3949⟩,⟨(R u109 Z653 109),(R u98 Z1731 98),(R u119 Z2855 119),(R Z4050 u93 93)⟩,⟨(R u82 Z998 82),Z1997,(R (R Z3120 u123 123) u128 128),(R Z4135 u112 112)⟩,⟨Z1227,Z2242,Z3639,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1311 u154 154),Z2342,Z3855⟩,⟨(R Z510 u66 66),Z1506,Z2691,Z3996⟩,⟨(R u80 Z815 80),Z1795,(R Z2962 u123 123),Z4073⟩,⟨(R u18 Z1087 18),Z2064,Z3223,Z4156⟩⟩,⟨⟨(R u1 Z207 1),Z1369,Z2446,Z3913⟩,⟨(R u79 Z550 79),(R Z1551 u93 93),(R u119 Z2738 119),Z4020⟩,⟨(R u82 Z907 82),Z1855,Z3013,Z4095⟩,⟨(R (R Z1154 u55 55) u151 151),(R u98 Z2151 98),(R (R u63 (R Z3247 u55 55) 63) u191 191),(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨Z300,Z1401,(R u34 (R u18 Z2551 18) 34),Z3934⟩,⟨(R u80 Z609 80),(R u80 Z1649 80),Z2802,Z4037⟩,⟨Z952,(R u98 Z1943 98),Z3081,Z4113⟩,⟨Z1199,(R (R Z2219 u111 111) u123 123),Z3422,Z1199⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z1436,Z2623,Z3955⟩,⟨(R u80 Z698 80),(R u98 Z1737 98),(R u119 Z2889 119),(R Z4054 u93 93)⟩,⟨(R u82 Z1008 82),Z2011,(R u63 Z3126 63),(R Z4139 u112 112)⟩,⟨Z1236,Z2258,Z3697,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1259,(R Z2271 u112 112),Z3765⟩,⟨(R u1 Z426 1),Z1442,(R u119 Z2633 119),Z3960⟩,⟨(R u80 (R u79 Z751 79) 80),Z1746,Z2922,(R Z4060 u93 93)⟩,⟨Z1023,Z2025,Z3177,Z4145⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1325 82),(R u109 Z2362 109),Z3896⟩,⟨Z528,Z1519,Z2697,Z4007⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z2989,Z4078⟩,⟨(R u82 Z1113 82),(R u109 Z2096 109),(R Z3229 u128 128),Z4161⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1389 u95 95) u123 123),(R (R Z2460 u16 16) u176 176),Z3918⟩,⟨(R u79 Z557 79),(R u63 Z1568 63),Z2768,Z4026⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z1887 109),(R u63 Z3023 63),Z4100⟩,⟨(R u119 Z1168 119),(R u98 Z2163 98),(R u63 Z3269 63),(R u119 Z1168 119)⟩⟩,⟨⟨Z330,Z1414,(R u98 (R u82 Z2583 82) 98),Z3939⟩,⟨Z624,(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2841 119) 127),Z4043⟩,⟨Z965,Z1976,(R Z3096 u188 188),Z4119⟩,⟨Z1216,Z2228,Z3506,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1282 u93 93),(R u109 Z2320 109),Z3800⟩,⟨(R u65 Z447 65),(R Z1469 u157 157),Z2647,(R Z3985 u93 93)⟩,⟨(R u80 (R u79 Z804 79) 80),Z1777,(R Z2938 u185 185),(R Z4064 u93 93)⟩,⟨Z1059,Z2053,(R Z3198 u190 190),Z4149⟩⟩,⟨⟨Z159,Z1341,Z2374,(R Z3902 u93 93)⟩,⟨Z541,Z1541,(R (R Z2722 u55 55) u181 181),Z4012⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),Z2994,Z4082⟩,⟨(R u82 Z1120 82),(R u109 Z2109 109),(R u63 Z3236 63),Z4165⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1393 u95 95) u123 123),Z2511,(R Z3924 u93 93)⟩,⟨Z585,(R Z1628 u160 160),Z2787,Z4030⟩,⟨Z935,Z1901,(R u63 Z3030 63),(R Z4105 u112 112)⟩,⟨Z1184,(R Z2195 u171 171),(R u63 Z3273 63),Z1184⟩⟩,⟨⟨(R u79 Z335 79),Z1425,Z2610,(R Z3945 u93 93)⟩,⟨(R u79 Z646 79),(R u98 (R u65 Z1695 65) 98),(R u127 (R u119 Z2849 119) 127),Z4047⟩,⟨(R u18 Z972 18),(R u119 Z1987 119),Z3117,Z4123⟩,⟨Z1224,Z2235,Z3632,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1297 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3847⟩,⟨Z455,Z1500,Z2681,Z3992⟩,⟨(R u80 (R u79 Z809 79) 80),Z1789,(R (R Z2959 u123 123) u125 125),Z4068⟩,⟨(R Z1074 u93 93),(R Z2061 u112 112),Z3220,Z4153⟩⟩,⟨⟨(R Z191 u66 66),(R Z1364 u155 155),(R u63 Z2390 63),Z3907⟩,⟨Z546,(R Z1547 u93 93),(R u119 Z2729 119),Z4017⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),Z3003,Z4092⟩,⟨Z1130,(R u34 Z2131 34),(R u63 Z3242 63),Z1130⟩⟩,⟨⟨Z293,Z1398,Z2537,Z3929⟩,⟨(R u80 Z598 80),(R (R Z1632 u16 16) u160 160),Z2794,(R Z4034 u93 93)⟩,⟨Z948,(R u98 Z1936 98),(R u63 Z3037 63),Z4110⟩,⟨Z1190,Z2205,Z3325,Z1190⟩⟩,⟨⟨(R u79 Z344 79),Z1429,(R (R Z2619 u55 55) u179 179),Z3950⟩,⟨(R u109 (R u79 Z657 79) 109),(R u98 Z1732 98),Z2859,(R Z4051 u93 93)⟩,⟨(R u82 Z999 82),(R u119 Z2000 119),(R (R Z3122 u123 123) u128 128),(R Z4136 u112 112)⟩,⟨Z1228,Z2252,Z3641,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1316 82),Z2343,Z3857⟩,⟨Z512,Z1510,Z2692,(R Z3999 u112 112)⟩,⟨(R u80 Z817 80),Z1796,(R (R Z2964 u123 123) u125 125),Z4074⟩,⟨(R u82 Z1103 82),(R Z2086 u45 45),(R (R Z3224 u125 125) u128 128),Z4157⟩⟩,⟨⟨(R u1 Z212 1),Z1370,(R Z2456 u176 176),Z3914⟩,⟨(R u79 Z551 79),(R u63 Z1557 63),(R Z2751 u125 125),Z4021⟩,⟨(R u82 Z909 82),Z1868,Z3015,Z4096⟩,⟨(R (R Z1155 u55 55) u151 151),(R u98 Z2152 98),(R u63 Z3265 63),(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨Z306,Z1402,(R u34 (R u18 Z2557 18) 34),Z3935⟩,⟨(R u80 Z610 80),(R (R Z1654 u95 95) u128 128),Z2804,Z4038⟩,⟨Z960,(R u98 Z1948 98),Z3083,(R Z4115 u112 112)⟩,⟨Z1202,(R (R Z2221 u111 111) u123 123),Z3447,Z1202⟩⟩,⟨⟨(R u80 Z397 80),Z1438,(R u119 Z2626 119),Z3956⟩,⟨(R u80 Z700 80),(R u98 Z1739 98),(R u119 Z2892 119),(R (R Z4056 u93 93) u112 112)⟩,⟨(R u82 Z1009 82),Z2016,(R u63 Z3128 63),(R Z4140 u112 112)⟩,⟨Z1242,Z2259,Z3703,Z1242⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
