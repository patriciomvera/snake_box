import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2574537 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16644333688) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 12322848423588720590862) (lf 1693423836756508760)) (node (node (lf 25840603750407) (lf 15704342595) (lf 25840603750407) (lf 25840603750407)) (lf 106114751783081) (lf 16443416725) (lf 3506479)) (node (lf 47832446984211) (lf 16711688361) (lf 6376087631) (lf 3539307)) (node (lf 10671562897) (lf 56630151012359) (lf 15772442795) (lf 126454038577176))) (node (node (node (lf 4764852231) (lf 105565330604086) (lf 4764852231) (lf 4764852231)) (lf 1417261) (lf 5436448785) (lf 16980484285)) (node (node (lf 96217938911367) (lf 131955220676686) (lf 96217938911367) (lf 96217938911367)) (lf 63225610002451) (lf 118761685926038) (lf 3375425)) (node (lf 118208171532423) (lf 1548349) (lf 827491) (lf 3252619)) (node (lf 417827) (lf 1646665) (lf 9298226494919463764140) (lf 128653330300956))) (node (node (node (lf 5033287691) (lf 14362820694) (lf 5033287691) (lf 5033287691)) (lf 1433647) (lf 63227757764691) (lf 3326211)) (node (node (lf 3422724115) (lf 15704342618) (lf 3422724115) (lf 3422724115)) (lf 4094074901) (lf 119311441764505) (lf 3408207)) (node (lf 17044376608787) (lf 139100905906333) (lf 1044962122311188646) (lf 85771570872336)) (node (lf 1876149) (lf 15638012041) (lf 132506990543024) (lf 126454441230366))) (node (node (node (lf 112709673787531) (lf 126456722931776) (lf 112709673787531) (lf 112709673787531)) (lf 96218677297294) (lf 5973385299) (lf 3408159)) (node (node (lf 10182981059645553156114) (lf 128658296356966) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12282388631) (lf 6241869909) (lf 3244381)) (node (lf 14832345229) (lf 1728707) (lf 136904835915977) (lf 136349106503696)) (node (lf 127005875298439) (lf 7315529805) (lf 13724904574675183108148) (lf 13825761358)))) (node (node (node (node (lf 1597575) (lf 105564793733166) (lf 1597575) (lf 1597575)) (lf 10994736873683535806474) (lf 114363102478534) (lf 16712016089)) (node (node (lf 87420906365067) (lf 16241279043) (lf 87420906365067) (lf 87420906365067)) (lf 132504104607919) (lf 48934106587159) (lf 3277107)) (node (lf 87421443301523) (lf 1116998272919437480) (lf 6375989279) (lf 3342701)) (node (lf 12953297049) (lf 98531217821732469624815622) (lf 62129722712109) (lf 136349643374616))) (node (node (node (lf 10134610055) (lf 12214550582) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 101553901283135817486237712) (lf 8658034801)) (node (node (lf 6420178585566483398790) (lf 14362034262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 133602945179827) (lf 1777753) (lf 3522881)) (node (lf 7895918115861830975622) (lf 106115557187765) (lf 1876195) (lf 3506553)) (node (lf 1466531) (lf 5973352521) (lf 62129722499121) (lf 16912711708))) (node (node (node (lf 9597722763) (lf 15436562534) (lf 9597722763) (lf 9597722763)) (lf 25841409253391) (lf 50033618214931) (lf 3514795)) (node (node (lf 3422773267) (lf 2064474) (lf 3422773267) (lf 3422773267)) (lf 1548469) (lf 136903762026649) (lf 3539279)) (node (lf 50029859659787) (lf 175930450911292) (lf 66528037642343) (lf 95667175669776)) (node (lf 56628540153895) (lf 58829979623499) (lf 64329148424243) (lf 136350046027806))) (node (node (node (lf 918820095555379338) (lf 136352327729216) (lf 918820095555379338) (lf 918820095555379338)) (lf 26941189333009) (lf 7852466261) (lf 3522847)) (node (node (lf 117110136348821) (lf 16913317990) (lf 117110136348821) (lf 117110136348821)) (lf 12282405017) (lf 6241755165) (lf 3490145)) (node (lf 10551960965571011592206) (lf 1679555) (lf 8855486620552901755048) (lf 10200834072)) (node (lf 8486322024707295297670) (lf 15906480331) (lf 134706483601589) (lf 1335386)))) (node (node (node (node (lf 1335443) (lf 11677679662) (lf 1335443) (lf 1335443)) (lf 102815948431499) (lf 113813011087502) (lf 2072763)) (node (node (lf 96216999387271) (lf 2064451) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607913) (lf 12617996333166656798742) (lf 3408183)) (node (lf 100615985504407) (lf 1116998272785121432) (lf 1585337443887579216) (lf 3482023)) (node (lf 86871888822416) (lf 127008023060679) (lf 132507057873069) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 128655075131446) (lf 13355901063) (lf 13355901063)) (lf 12684992683) (lf 114912858284177) (lf 8657969217)) (node (node (lf 11879456911) (lf 128657222615126) (lf 11879456911) (lf 11879456911)) (lf 133602945163411) (lf 5973401625) (lf 3227973)) (node (lf 7896026205551422750854) (lf 103916399599773) (lf 1892455) (lf 3359103)) (node (lf 1384611) (lf 14027399367) (lf 13577380161131920359472) (lf 12483543070))) (node (node (node (lf 11476787339) (lf 16644522104) (lf 11476787339) (lf 11476787339)) (lf 97318524510375) (lf 133605092925651) (lf 3178773)) (node (node (lf 10403111059) (lf 15705350250) (lf 10403111059) (lf 10403111059)) (lf 16443220149) (lf 51133398278171) (lf 3359063)) (node (lf 102815008792731) (lf 12953559217) (lf 66527500754985) (lf 13087408144)) (node (lf 56628540137479) (lf 113813212455051) (lf 16443662563) (lf 12215148598))) (node (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (lf 62126769446957) (lf 14564368595) (lf 3309861)) (node (node (lf 30238247673875) (lf 16913350762) (lf 30238247673875) (lf 30238247673875)) (lf 16711688375) (lf 121510263619740) (lf 3457383)) (node (lf 10671579287) (lf 1876169) (lf 1630362445917470794) (lf 105563317338136)) (node (lf 11879653543) (lf 14027432077) (lf 9298276040563618513076) (lf 15435874339)))) (node (node (node (node (lf 1006706695) (lf 131953073193006) (lf 1006706695) (lf 1006706695)) (lf 8633913991695816810658) (lf 7583965263) (lf 138554707361978)) (node (node (lf 113811198713999) (lf 13825253454) (lf 113811198713999) (lf 113811198713999)) (lf 8855301943827363070096) (lf 119311441649815) (lf 3522871)) (node (lf 100615985488019) (lf 12550824107) (lf 133606435250403) (lf 3506547)) (node (lf 105563586494608) (lf 127008023044231) (lf 139104127393965) (lf 113260167282716))) (node (node (node (lf 900812294652502150) (lf 12886425664) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906250925) (lf 1080978823360118984) (lf 3195139)) (node (node (lf 14027202705) (lf 16913186902) (lf 14027202705) (lf 14027202705)) (lf 8929061900174174208146) (lf 8120901705) (lf 3162439)) (node (lf 1253527) (lf 106115557073053) (lf 1612345298024710182) (lf 3473791)) (node (lf 1482921) (lf 14564335817) (lf 132506789224625) (lf 117658348077086))) (node (node (node (lf 13624500363) (lf 117660629778496) (lf 13624500363) (lf 13624500363)) (lf 792729753094504590) (lf 1089988771796639938) (lf 3490073)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 170427993702422) (lf 12765570287955625000986) (lf 3539287)) (node (lf 102815008776331) (lf 680003) (lf 108807751488355205353373736) (lf 126453501706256)) (node (lf 127005875314855) (lf 5436448843) (lf 1099011914909499570) (lf 12886237248))) (node (node (node (lf 43432789811215) (lf 1597541) (lf 43432789811215) (lf 43432789811215)) (lf 91882494649641645356941328) (lf 14832836821) (lf 3244331)) (node (node (lf 47830836387863) (lf 136355683172466) (lf 47830836387863) (lf 47830836387863)) (lf 12953493657) (lf 778327) (lf 3342697)) (node (lf 87421510402190) (lf 1026937276964864194) (lf 15906726115) (lf 117657945423896)) (node (lf 15637815465) (lf 1695823) (lf 2039929) (lf 16107044899))))) (node (node (node (node (node (lf 1138823) (lf 2064419) (lf 1138823) (lf 1138823)) (lf 58827026571307) (lf 12322848423038629232654) (lf 136905641238745)) (node (node (lf 43432789794823) (lf 15705071722) (lf 43432789794823) (lf 43432789794823)) (lf 97318524493969) (lf 9003002018649834406036) (lf 3522863)) (node (lf 30238650327047) (lf 16711688345) (lf 6376087583) (lf 3178861)) (node (lf 12953313433) (lf 56630687883271) (lf 1062978719843958954) (lf 128653061865496))) (node (node (node (lf 4764917767) (lf 13087719478) (lf 4764917767) (lf 4764917767)) (lf 3288703019) (lf 7583965257) (lf 1139544861982818492)) (node (node (lf 113810124955783) (lf 133054732320846) (lf 113810124955783) (lf 113810124955783)) (lf 11289650596080848748562) (lf 972895731106496662) (lf 3440961)) (node (lf 118209782210711) (lf 35738221977629) (lf 860261) (lf 3375481)) (node (lf 811043) (lf 5436416071) (lf 9298240007367613317292) (lf 131951865233436))) (node (node (node (lf 2885902347) (lf 1523802) (lf 2885902347) (lf 2885902347)) (lf 26941189349415) (lf 63228026200147) (lf 3350935)) (node (node (lf 1812127763) (lf 16107044954) (lf 1812127763) (lf 1812127763)) (lf 7852236853) (lf 136903762043081) (lf 3440975)) (node (lf 17044376608779) (lf 9298023808194401697964) (lf 127558852591782) (lf 86871082516496)) (node (lf 1026919682631073954) (lf 8560262142083443769480) (lf 132506722107568) (lf 128653464518686))) (node (node (node (lf 95118293049483) (lf 128655746220096) (lf 95118293049483) (lf 95118293049483)) (lf 1450033) (lf 6241820755) (lf 3440927)) (node (node (lf 99516339626131) (lf 131956831289446) (lf 99516339626131) (lf 99516339626131)) (lf 12282290327) (lf 6241869901) (lf 3318163)) (node (lf 8117414155484147122316) (lf 1859779) (lf 136904835915945) (lf 16912613392)) (node (lf 6715398561535624495238) (lf 7315628109) (lf 13724918087123332661300) (lf 14362001443)))) (node (node (node (node (lf 1204363) (lf 13087653934) (lf 1204363) (lf 1204363)) (lf 102816082665643) (lf 936862535504150670) (lf 136905574121688)) (node (node (lf 96216999387275) (lf 16241942642) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849681) (lf 48934106488855) (lf 3309875)) (node (lf 100615582834835) (lf 1116998272919437464) (lf 6241853521) (lf 3285391)) (node (lf 12953297041) (lf 118211393167559) (lf 13429720636300764741676) (lf 16912678936))) (node (node (node (lf 11208351879) (lf 12214640694) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 132505178595533) (lf 1056889)) (node (node (lf 7600770206283894702214) (lf 14362124374) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 102816485367955) (lf 5973401685) (lf 3547567)) (node (lf 7896026205551489900690) (lf 106115557187757) (lf 1908965) (lf 3187075)) (node (lf 1859747) (lf 7047094345) (lf 62129454063665) (lf 10603487262))) (node (node (node (lf 11476770955) (lf 15704997994) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417126) (lf 63227757748243) (lf 3547567)) (node (node (lf 5570256915) (lf 15435874405) (lf 5570256915) (lf 5570256915)) (lf 1482901) (lf 136903761928345) (lf 3244369)) (node (lf 10404368996933625331722) (lf 1441222253865304112) (lf 62129454243913) (lf 100065222246416)) (node (lf 30239724199943) (lf 58829979639883) (lf 1666395641519816786) (lf 16912728094))) (node (node (node (lf 918828891648401546) (lf 16913006656) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416622097) (lf 7852499029) (lf 3178789)) (node (node (lf 954862087250813074) (lf 131957099724906) (lf 954862087250813074) (lf 954862087250813074)) (lf 16711606453) (lf 12839352759550854397980) (lf 3514795)) (node (lf 1288081172555055126) (lf 1745091) (lf 9150634525732254580904) (lf 10939990040)) (node (lf 1384489) (lf 13758980237) (lf 139104933028053) (lf 1876003)))) (node (node (node (node (lf 1597587) (lf 15369355310) (lf 1597587) (lf 1597587)) (lf 102816082649227) (lf 1712209) (lf 1990891)) (node (node (lf 113809185431687) (lf 2064579) (lf 113809185431687) (lf 113809185431687)) (lf 132503030800529) (lf 12617996332616565440534) (lf 3424567)) (node (lf 118208171548823) (lf 12685107379) (lf 1585337443887546448) (lf 3539313)) (node (lf 105563720745112) (lf 127008023109831) (lf 139104396091597) (lf 12483526684))) (node (node (node (lf 13356032135) (lf 131953610063926) (lf 13356032135) (lf 13356032135)) (lf 15906218155) (lf 132505178595473) (lf 1056833)) (node (node (lf 14026940559) (lf 131955757547606) (lf 14026940559) (lf 14026940559)) (lf 6863008549520194945170) (lf 66526426882073) (lf 3260741)) (node (lf 1253401) (lf 139100906021037) (lf 1612345848116297798) (lf 3383707)) (node (lf 1417379) (lf 14564270279) (lf 132507057856721) (lf 105563719991326))) (node (node (node (lf 13624270987) (lf 2064570) (lf 13624270987) (lf 13624270987)) (lf 97318524510351) (lf 118211795902611) (lf 3277077)) (node (node (lf 12013723795) (lf 16108003440) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 51133398212635) (lf 3408215)) (node (lf 102814874558611) (lf 1581233) (lf 57731273269289) (lf 113259361976336)) (node (lf 88858040197222780681601030) (lf 129206509461643) (lf 134706483716307) (lf 1523747))) (node (node (node (lf 25839664226315) (lf 737347) (lf 25839664226315) (lf 25839664226315)) (lf 35737416572945) (lf 14832804051) (lf 3326245)) (node (node (lf 47830433718291) (lf 133057014022256) (lf 47830433718291) (lf 47830433718291)) (lf 12282306713) (lf 138553297895580) (lf 3539303)) (node (lf 10671579279) (lf 1745101) (lf 1630362445917470762) (lf 10201096216)) (node (lf 1384615) (lf 15906611405) (lf 9150688575524852891828) (lf 15436374118)))) (node (node (node (node (lf 2617319431) (lf 133052584837166) (lf 2617319431) (lf 2617319431)) (lf 8633859947400709554314) (lf 5436465169) (lf 16980549869)) (node (node (lf 96217938911371) (lf 15369617486) (lf 96217938911371) (lf 96217938911371)) (lf 1466419) (lf 118211661586583) (lf 3277117)) (node (lf 118208171532435) (lf 12550824091) (lf 8634112179769926238370) (lf 3277173)) (node (lf 1335331) (lf 7896134315035445444742) (lf 9298240007368016167116) (lf 117658213859356))) (node (node (node (lf 1138699) (lf 1523779) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 941365585509941392) (lf 3227907)) (node (node (lf 7674638247921714299016) (lf 827482) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 5973286937) (lf 3211591)) (node (lf 1253513) (lf 139101174472877) (lf 128108608413863) (lf 3506559)) (node (lf 1876137) (lf 15638077641) (lf 132506990739664) (lf 10603937822))) (node (node (node (lf 7453250302387237781643) (lf 12885639232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96768768688294) (lf 963886882651390098) (lf 3522841)) (node (node (lf 14161436819) (lf 16644874360) (lf 14161436819) (lf 14161436819)) (lf 170427993604118) (lf 12765570287955624935450) (lf 3359067)) (node (lf 711654513434574986) (lf 811075) (lf 136905372803303) (lf 128652524994576)) (node (lf 100617059360903) (lf 6241755211) (lf 2007157) (lf 1597475))) (node (node (node (lf 43433863553039) (lf 1876163) (lf 43433863553039) (lf 43433863553039)) (lf 106114751783085) (lf 16443449557) (lf 3309867)) (node (node (lf 47832447000599) (lf 16913416306) (lf 47832447000599) (lf 47832447000599)) (lf 16711688373) (lf 778319) (lf 3391851)) (node (lf 10671595673) (lf 1630279) (lf 130307900334251) (lf 10201284632)) (node (lf 1384585) (lf 43435743043599) (lf 13872528070710125199448) (lf 16107462768))))) (node (node (node (node (node (lf 1204359) (lf 2064547) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 114912858300615) (lf 16712114409)) (node (node (lf 43433863667727) (lf 16107044931) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849705) (lf 1761367) (lf 3178801)) (node (lf 47830836371463) (lf 16711491737) (lf 6376054863) (lf 3244397)) (node (lf 12953313425) (lf 98530627489893313900199942) (lf 1941613) (lf 131951596797976))) (node (node (node (lf 4765048839) (lf 113261912113206) (lf 4765048839) (lf 4765048839)) (lf 4094009387) (lf 5436416017) (lf 1056863)) (node (node (lf 113811198697607) (lf 136353267253326) (lf 113811198697607) (lf 113811198697607)) (lf 11289920812058490978322) (lf 118761685827734) (lf 3473729)) (node (lf 118209782145159) (lf 35738221912093) (lf 893029) (lf 3424633)) (node (lf 1368227) (lf 5973286983) (lf 1974385) (lf 133051376877596))) (node (node (node (lf 5033385995) (lf 1523813) (lf 5033385995) (lf 5033385995)) (lf 26941189349391) (lf 63227623530515) (lf 3449251)) (node (node (lf 3422740499) (lf 16241279066) (lf 3422740499) (lf 3422740499)) (lf 1482931) (lf 119311441666201) (lf 3457359)) (node (lf 50029859676187) (lf 9298023808193998979228) (lf 127008761233574) (lf 9663963152)) (node (lf 1368103) (lf 1663051) (lf 1085497268139327664) (lf 131951999451166))) (node (node (node (lf 112711552868493) (lf 131954281152576) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622125) (lf 7852433491) (lf 3473695)) (node (node (lf 99516339658901) (lf 133056342933606) (lf 99516339658901) (lf 99516339658901)) (lf 100617260679318) (lf 6241869853) (lf 3375457)) (node (lf 1302559) (lf 11953940565911115726914) (lf 136905372803273) (lf 85772107743256)) (node (lf 8486285992611741450374) (lf 14027432139) (lf 139104933028083) (lf 14362632278)))) (node (node (node (node (lf 1335435) (lf 113261375242286) (lf 1335435) (lf 1335435)) (lf 96218878664843) (lf 114363102478478) (lf 2072819)) (node (node (lf 113809185431691) (lf 16643981379) (lf 113809185431691) (lf 113809185431691)) (lf 132504104607917) (lf 12617996333166656897094) (lf 3326259)) (node (lf 118207768879251) (lf 1116992775226982552) (lf 1585318752055656528) (lf 3375473)) (node (lf 12953264273) (lf 127007486189767) (lf 13429734148748914294828) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 15369420854) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 114912858316945) (lf 8658034753)) (node (node (lf 7600842263877932630150) (lf 15369683030) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 102816619585683) (lf 5973401673) (lf 3178821)) (node (lf 7896026202252887867526) (lf 106115557187741) (lf 1941733) (lf 3219847)) (node (lf 434211) (lf 5436416009) (lf 13577380161132188991568) (lf 10940039198))) (node (node (node (lf 13624254603) (lf 16107651184) (lf 13624254603) (lf 13624254603)) (lf 1360113478899384334) (lf 63228026183699) (lf 3383707)) (node (node (lf 5570453523) (lf 15436914790) (lf 5570453523) (lf 5570453523)) (lf 2007221) (lf 977398781112287384) (lf 3162451)) (node (lf 87421711769747) (lf 175930450911280) (lf 62129454243881) (lf 12483428368)) (node (lf 56628540203047) (lf 58829174300683) (lf 1666395641519816754) (lf 11678277678))) (node (node (node (lf 918828892453707914) (lf 13826023502) (lf 918828892453707914) (lf 918828892453707914)) (lf 62126769446959) (lf 6241820693) (lf 3195173)) (node (node (lf 1237015) (lf 133056611369066) (lf 1237015) (lf 1237015)) (lf 12953510057) (lf 139103053717661) (lf 3539297)) (node (lf 1288081172555055118) (lf 1679561) (lf 9150666052578913616040) (lf 100065759117336)) (node (lf 3288670217) (lf 14832771277) (lf 139104933028021) (lf 1335397)))) (node (node (node (node (lf 873787397950750854) (lf 126455514972206) (lf 873787397950750854) (lf 873787397950750854)) (lf 129205167055019) (lf 5436465229) (lf 1990843)) (node (node (lf 96217938927759) (lf 117661569302606) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607889) (lf 119311441748167) (lf 3473719)) (node (lf 100615582834823) (lf 12685107371) (lf 1859683) (lf 3391859)) (node (lf 105563720745104) (lf 118211393151111) (lf 139104396091565) (lf 105563585773596))) (node (node (node (lf 7305658333200028598407) (lf 136351656640566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 132505178579089) (lf 3162371)) (node (node (lf 14026940557) (lf 133055269191766) (lf 14026940557) (lf 14026940557)) (lf 8929061901273753084066) (lf 8120901717) (lf 3293509)) (node (lf 1261056275853262868) (lf 139100906021021) (lf 1612345848116297766) (lf 3408255)) (node (lf 1482915) (lf 15638012103) (lf 132507057856689) (lf 13087522846))) (node (node (node (lf 11476885643) (lf 13087801408) (lf 11476885643) (lf 11476885643)) (lf 97318524477583) (lf 133604958691475) (lf 3375385)) (node (node (lf 14161207443) (lf 16241279077) (lf 14161207443) (lf 14161207443)) (lf 30239992635415) (lf 50033349713947) (lf 3424599)) (node (lf 102814874558603) (lf 1597507) (lf 108807456308923179341512744) (lf 117657408552976)) (node (lf 100617059377319) (lf 1053954476615417994) (lf 16309313747) (lf 1523875))) (node (node (node (lf 25839664226311) (lf 1597530) (lf 25839664226311) (lf 25839664226311)) (lf 62126769446953) (lf 16443416787) (lf 3326247)) (node (node (lf 17044108140551) (lf 136355548954736) (lf 17044108140551) (lf 17044108140551)) (lf 16711606441) (lf 138553297830044) (lf 3178857)) (node (lf 10671546511) (lf 1876173) (lf 1630362445917274154) (lf 13087473688)) (node (lf 15637749927) (lf 15906480269) (lf 9298262528114529304756) (lf 15704342563)))) (node (node (node (node (lf 1543626759) (lf 16912859182) (lf 1543626759) (lf 1543626759)) (lf 8633913990596238000266) (lf 62127843434513) (lf 16980549853)) (node (node (lf 113810124955787) (lf 126457662455886) (lf 113810124955787) (lf 113810124955787)) (lf 63225610018867) (lf 118761685926086) (lf 3326269)) (node (lf 118209782145171) (lf 12550758555) (lf 8929260084949279064226) (lf 3309941)) (node (lf 319523) (lf 8486430125394151096454) (lf 9298240007368016167084) (lf 15369207836))) (node (node (node (lf 1812062219) (lf 1597626) (lf 1812062219) (lf 1812062219)) (lf 15906218125) (lf 1080978823225868432) (lf 3260675)) (node (node (lf 1204243) (lf 1876058) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 8120901657) (lf 3342663)) (node (lf 1777817) (lf 139101174472861) (lf 127558852821190) (lf 3539327)) (node (lf 1482925) (lf 15638143177) (lf 132506990739632) (lf 10604027934))) (node (node (node (lf 86321394720907) (lf 12885729344) (lf 86321394720907) (lf 86321394720907)) (lf 96768768688270) (lf 1089987672217763986) (lf 3244315)) (node (node (lf 7748434236364146507923) (lf 2064485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146124410372118) (lf 12765570287405265141786) (lf 3391835)) (node (lf 837755303000948874) (lf 1630403) (lf 132506789404873) (lf 131951059927056)) (node (lf 127005875364007) (lf 7315497035) (lf 66528306159701) (lf 1597603))) (node (node (node (lf 25840603750411) (lf 15435874371) (lf 25840603750411) (lf 25840603750411)) (lf 97318524526737) (lf 14564368533) (lf 3440943)) (node (node (lf 30238650327059) (lf 16913465464) (lf 30238650327059) (lf 30238650327059)) (lf 16711590041) (lf 778271) (lf 3441003)) (node (lf 10671595665) (lf 56630687899719) (lf 15906726059) (lf 10201374744)) (node (lf 1908905) (lf 12322848423588720623686) (lf 1693423836756607080) (lf 16241680498))))) (node (node (node (node (node (lf 1335431) (lf 12483674158) (lf 1335431) (lf 1335431)) (lf 10994466657705893576714) (lf 114912858267791) (lf 16712114393)) (node (node (lf 81605370723237347941498886) (lf 16107724912) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 106114751783057) (lf 48934106587207) (lf 3162419)) (node (lf 47832447049751) (lf 864791196094234776) (lf 6376054815) (lf 3309933)) (node (lf 10537345169) (lf 98531217785703672605851654) (lf 62129722712141) (lf 133051108442136))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 7315234859) (lf 7583965201) (lf 25636634718)) (node (node (lf 113811198828687) (lf 16913121358) (lf 113811198828687) (lf 113811198828687)) (lf 102816619602099) (lf 118211594469526) (lf 3506497)) (node (lf 6715326495144419672198) (lf 1423171020843745308) (lf 958565) (lf 3449251)) (node (lf 1400995) (lf 7047028807) (lf 62129722695729) (lf 136349911810076))) (node (node (node (lf 5033517067) (lf 1876154) (lf 5033517067) (lf 5033517067)) (lf 26941189316623) (lf 63228026216531) (lf 3482023)) (node (node (lf 5570224147) (lf 16643981402) (lf 5570224147) (lf 5570224147)) (lf 12148170901) (lf 136903762043033) (lf 3490127)) (node (lf 50029859659795) (lf 1581121) (lf 1908841) (lf 10939924496)) (node (lf 30239724216359) (lf 50033081294923) (lf 1990771) (lf 133051511095326))) (node (node (node (lf 112711552966797) (lf 133053792796736) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622121) (lf 6241853525) (lf 3490079)) (node (node (lf 117108525703317) (lf 136354877866086) (lf 117108525703317) (lf 117108525703317)) (lf 12953510069) (lf 6241820701) (lf 3440993)) (node (lf 17044242358287) (lf 1646787) (lf 136905372803241) (lf 86871619387416)) (node (lf 8486322021408760414342) (lf 14832738507) (lf 136905641320661) (lf 737315)))) (node (node (node (node (lf 1597579) (lf 117659421818926) (lf 1597579) (lf 1597579)) (lf 129204361732267) (lf 114363102445710) (lf 2072811)) (node (node (lf 87420906365063) (lf 16644595832) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833297) (lf 12617996333166656897046) (lf 3359031)) (node (lf 87421443301511) (lf 1116998272919339160) (lf 1585337443887579224) (lf 3457393)) (node (lf 864778000343957648) (lf 113812943986823) (lf 139104396091627) (lf 95667980976156))) (node (node (node (lf 11208417415) (lf 126456051843126) (lf 11208417415) (lf 11208417415)) (lf 11879686315) (lf 132505178595529) (lf 1056881)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 133603213631667) (lf 8120901719) (lf 3195205)) (node (lf 7896026205551489900678) (lf 103916399665309) (lf 2007269) (lf 3416479)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 13577380161132188794928) (lf 100066161770526))) (node (node (node (lf 10403045515) (lf 16241868914) (lf 10403045515) (lf 10403045515)) (lf 1360112928808026126) (lf 102157552558725185994768402) (lf 3244303)) (node (node (lf 12013707411) (lf 15704342629) (lf 12013707411) (lf 12013707411)) (lf 12685058197) (lf 1117012018828214424) (lf 3277139)) (node (lf 87421711769739) (lf 1581245) (lf 66527500755017) (lf 105562780467216)) (node (lf 56628003266567) (lf 58829979607051) (lf 1666395090623021106) (lf 12214255651))) (node (node (node (lf 918828892453732493) (lf 14362001475) (lf 918828892453732493) (lf 918828892453732493)) (lf 62125695688721) (lf 7852433429) (lf 3260709)) (node (node (lf 17044108140563) (lf 136355146301546) (lf 17044108140563) (lf 17044108140563)) (lf 12953510041) (lf 139103053652125) (lf 3424615)) (node (lf 1288081172555022350) (lf 1745097) (lf 1925227) (lf 12483493912)) (node (lf 7046832169) (lf 15906513101) (lf 136905641074869) (lf 1876131)))) (node (node (node (node (lf 1105927) (lf 128654538260526) (lf 1105927) (lf 1105927)) (lf 129204361715851) (lf 5436465225) (lf 1925307)) (node (node (lf 113810124972175) (lf 13825163342) (lf 113810124972175) (lf 113810124972175)) (lf 7084346957107568115856) (lf 119311441748119) (lf 3506487)) (node (lf 118209782161559) (lf 102816351084699) (lf 63229100089443) (lf 3424627)) (node (lf 105563720712336) (lf 127007486173319) (lf 132507057627309) (lf 13087506460))) (node (node (node (lf 84122371432583) (lf 16912924726) (lf 84122371432583) (lf 84122371432583)) (lf 11879686285) (lf 132505178546321) (lf 3187075)) (node (node (lf 114910844559497) (lf 136353804124246) (lf 114910844559497) (lf 114910844559497)) (lf 8929043885775664726162) (lf 5973385241) (lf 3342661)) (node (lf 1261056275853262856) (lf 139101174472885) (lf 1612345848116068390) (lf 3441023)) (node (lf 1417385) (lf 13490512009) (lf 132507057660081) (lf 113260301500446))) (node (node (node (lf 13624369291) (lf 113262583201856) (lf 13624369291) (lf 13624369291)) (lf 96218744414351) (lf 133605092909203) (lf 3424537)) (node (node (lf 12013756563) (lf 16242221170) (lf 12013756563) (lf 12013756563)) (lf 170427993702438) (lf 12765570287955625001034) (lf 3490135)) (node (lf 102815008776339) (lf 581699) (lf 108807751456828358694338600) (lf 9664413712)) (node (lf 127005338443943) (lf 1053955576127045770) (lf 16309313715) (lf 12885426211))) (node (node (node (lf 25840603766799) (lf 1876035) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446929) (lf 14295916693) (lf 3162411)) (node (node (lf 30238650343447) (lf 16913399920) (lf 30238650343447) (lf 30238650343447)) (lf 16711606425) (lf 778331) (lf 3211625)) (node (lf 87421577519247) (lf 1876181) (lf 1630361895557480490) (lf 113259898847256)) (node (lf 1450153) (lf 8707854109071898132620) (lf 9298276040562678857908) (lf 15704809578)))) (node (node (node (node (lf 2617368583) (lf 12483739702) (lf 2617368583) (lf 2617368583)) (lf 8633913991695749628042) (lf 7583965261) (lf 16980484317)) (node (node (lf 113811198697611) (lf 128656685744206) (lf 113811198697611) (lf 113811198697611)) (lf 63225475784723) (lf 972895731106496662) (lf 3350935)) (node (lf 100615985488007) (lf 846779546229620890) (lf 8929278099347788546210) (lf 3342709)) (node (lf 352291) (lf 8486466154191170060422) (lf 8855504637150434525356) (lf 126454307012636))) (node (node (node (lf 2885804043) (lf 13825949774) (lf 2885804043) (lf 2885804043)) (lf 8707709976289488486540) (lf 1728595) (lf 3293443)) (node (node (lf 1812111379) (lf 15435874394) (lf 1812111379) (lf 1812111379)) (lf 7852171315) (lf 136903762043093) (lf 3359055)) (node (lf 1269787) (lf 139100905971869) (lf 127558852821158) (lf 83572547584016)) (node (lf 1876141) (lf 14564270217) (lf 1085497268139327664) (lf 15369224222))) (node (node (node (lf 95117487743115) (lf 15369502784) (lf 95117487743115) (lf 95117487743115)) (lf 96768768655502) (lf 1089988771729391762) (lf 3359007)) (node (node (lf 1220629) (lf 2064613) (lf 1220629) (lf 1220629)) (lf 12282388647) (lf 1810525) (lf 3490139)) (node (lf 1286173) (lf 1663171) (lf 132506789404841) (lf 133050571571216)) (node (lf 127005338427527) (lf 6241787981) (lf 66528306159669) (lf 13825064995))) (node (node (node (lf 43432789794827) (lf 15436636262) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849709) (lf 16443482325) (lf 3457327)) (node (lf 47830836371475) (lf 12953395353) (lf 6376087639) (lf 3457387)) (node (lf 12953313437) (lf 56630687948871) (lf 130307900137643) (lf 15369175064)) (node (lf 15637749897) (lf 12322848423588720623630) (lf 1693423836756607064) (lf 16643981347))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23fe13782771011 0x23fc3a4826d0e9d 0x23fe27d83fc8e93 0x68c29a49018832) (w 0xee41bc4903833a 0x10441d8840c920b 0x24261bd8532920f 0x1a8432fc7330cbd)) (q (w 0x19f6393867c9217 0x12f43c0490d8dde 0x244639986a0921f 0x244e47a84bd0f09) (w 0xd34354c64b0d51 0x243e48788e6922b 0x199c1a686490d4d 0x24663938724922f))) (q (q (w 0xd342fe891b8d46 0x13162628378923b 0x1c9448fc7270dcd 0x17fc490c5130e4b) (w 0x249627e85129247 0x189a493c65f0dc9 0x1c8a326c64d0e62 0x1ccc39849298e66)) (q (w 0x24b631386e51257 0x1b8c338492f8a26 0x24c61b281af0d6a 0x14e4499c6470de1) (w 0x24ae4958722926b 0x15b2494c9290d1d 0xa4207493783ea 0x24ee1f289049273)))) (q (q (q (w 0x1ccc386493d881e 0x10b42188378927f 0x250e32586689283 0x162c35887210e09) (w 0x854130458b86ca 0x251e0e6824a928b 0x1e8a4a4c26d0699 0x189a4a5c8c309ca)) (q (w 0x192c39e494d8e76 0x1992334c6690c4e 0x103a4a7c67f0e22 0x109c289495186f6) (w 0x24f649e841092a7 0x22fa4aac6a10699 0x1a1a4abc8a90726 0x48c0bc46878e56))) (q (q (w 0xed429d856a92b3 0x17de16685f692b7 0x25762e183ef0b79 0x257e1d883b90949) (w 0xec41ce842b06f1 0x258e07b816e92c3 0x16ea159c2c50565 0x156c2de49658b1e)) (q (w 0x25a60ee853e92cf 0x202441088610ab6 0x5ba4b5c86910ca 0x214a4b6c34b1216) (w 0x20e24b7c86b065a 0x25be4b7833d066a 0x25c643887e50029 0x224c40e809b0029))))) (q (q (q (q (w 0x1bac3744973900a 0x1b124bac6a70dd3 0x1bac36346c58e22 0x191632286928d8f) (w 0x1b6a4bbc9270a21 0x20e236dc6e50e66 0x1fa400a49798c66 0x54c0aa87e990ea)) (q (w 0x224c00a497b9086 0x1f6400a4893900a 0x1f5400a497d90aa 0xe4c20447d5907a) (w 0x1cde39b862692ff 0x19fa262c4c10989 0x1fbc00a49818c8e 0x13dc46447ef86f2))) (q (q (w 0x1a3e399868e9307 0x1a5a4c2c2db0d42 0x261e33382db0c92 0x198c4c4c7270da9) (w 0x1b424c6c4911317 0x191433146d18e66 0x208c3e88014931f 0x19fc38887388fa3)) (q (w 0x208e126867f8c4e 0x1b0a325c64b0d05 0x83412e46839312 0x26460ee82e48d87) (w 0x264e41384af1069 0x199a4cac6d10dc9 0x29c12e46498c92 0x22b43f281c28ccf)))) (q (q (q (w 0x22b635683648fcb 0x201646f88050385 0x190c33949978c22 0x25d41a54643835e) (w 0x25d604e897c8ce7 0x26660d281a905c9 0x266e0ac81570fd1 0x5644cec09b02f1)) (q (w 0x25d64ba8856933f 0x26861ae8361094d 0x268e0ac81570029 0x1afa4d2c0a702f1) (w 0x26a637289a78e66 0x1b4c36ec72f0db9 0x182a4d5c4d90da7 0x1b1433245e58bca))) (q (q (w 0x75c2af85428ccb 0x26be3158834935b 0x2a233ec67d0d25 0x1a4e207840900a6) (w 0x5ba4d8c35d073d 0x7742a1498d931a 0x26d60ee82609367 0x103c206839f00b2)) (q (w 0x244439849b7813e 0x219a488c6270696 0x214a4dcc85b088e 0xd8c2a249bb8c1e) (w 0x152429b49bd86ba 0x245e48b816e937f 0x1f363e6880b0029 0x26664d089990029)))))) (q (q (q (q (q (w 0x1f8643687e10029 0x1f1c436c5170f85 0x270e109825c9383 0x253c0b749c5813e) (w 0x25842e149c7849a 0x10ac2cb85be9393 0x25842cb85ba8b7f 0x114c25049cb86f2)) (q (w 0x7924e7c4c1139b 0xeec2b541e5834a 0x97a4e8c5c10b7a 0x1cea4e9c1d50502) (w 0x19a40b7473b8dd6 0x18bc31588f493ab 0xee41de85c293af 0xee41f2843c93b3))) (q (q (w 0xf0a4edc40f0822 0x168a1e1c42f0aba 0x10f22d1c52d07de 0x103a4eec36f06e6) (w 0x6e418549df872e 0x6f4186430b861e 0x9ac1a6430f836e 0x1c5e393871693c3)) (q (w 0x16824f1c5850b79 0x7f42e185bd07de 0x7dc14b49e58376 0xd741b0849e93cf) (w 0x27a63918600893f 0xb5a4f5c52d0b41 0x18d233ec24f0cfa 0x433589ed8e56)))) (q (q (q (w 0x80c10289ef835e 0x27ce2ee85fe93e3 0x1c524fac4bd0bfd 0x18d400047158e5e) (w 0xec44d846358c6e 0x27de018840e8c6f 0x24a616d89290c01 0x18de20886370819)) (q (w 0xde24fcc22f0439 0x73429c49fb885e 0x6ac294851c93fb 0x27fe32386948a3b) (w 0x1a9235fc93f0d7d 0x16c2323c70f0c8e 0x11ec2f946a5884e 0x1bfe38886fe8e1f))) (q (q (w 0x8c6118823504b9 0x1bc2388c1f104b9 0x1cbc37d46f193fe 0x1cbe217840e8df7) (w 0x15c22dbc5b70b3d 0x13dc421493f8b0a 0x1b3639586cc93ff 0x9b440c826b0eb9)) (q (w 0x1c9c37748198482 0x28060f981e48ddf 0x1032501c3930821 0xcc2534a05809e) (w 0x29c2064a07805e 0x215c05189749413 0x282e0de829892eb 0x16ec2e081f90ad5))))) (q (q (q (q (w 0x283e1ca84a6941b 0xc42508c29b05c9 0x11cc1bc4a13836e 0x182c16685f4942b) (w 0x286630a8838942f 0x20e250dc60f10d5 0x1f6642a87d91346 0x268e430851710c5)) (q (w 0x1bc629b86f105b5 0x287630581fd0ad1 0x15d250fc21704c1 0x29c2084a218dfe) (w 0x289650082e49447 0x1dae3ba876b0029 0xd9400089ed0d59 0x6c60d880148d5b))) (q (q (w 0x27b6305852f142d 0x146a513c2af05c9 0x18cc435451b8a52 0x28ae1d9839a9453) (w 0x13d2339c6730a1d 0x19ca279c4f306e6 0x7f430544f58c66 0x28b6493850e8ce7)) (q (w 0x3e40b54a2f82d6 0x24ac2ff4a318a0e 0x24b4287492b8c4e 0x28d636e87349467) (w 0x150a51bc62709ae 0x5ba51cc3bb0762 0x16824c7c2d9131e 0x126424145a187e6)))) (q (q (q (w 0xedc01c4a3b8936 0x7ee0fd8027804e 0x170a1dbc55b0b85 0x18041318a3d8a8e) (w 0x51426d4a3f869a 0x8340e14a418796 0x290e0ef81d7002a 0x152425e89210c01)) (q (w 0x29161c984a69243 0x1a4a388c71104c1 0x2812523c40f0056 0x1b6c2874a0580ae) (w 0x247c28746db89b2 0x262c0b746d58daa 0x10642d6491f891e 0x7642af853e9317))) (q (q (w 0x292e20b85129493 0x1cee313873b0dad 0x1cd43134a4d8922 0x207419a878e8e6b) (w 0x1adc1b2478f89ca 0x293e2d9860a8d6f 0x1cc439986e50a21 0x1bac36b47318c4e)) (q (w 0x1cce0838a4c8daf 0x1a62526c4df1465 0xb6439e86998d56 0xc42504a518c4e) (w 0x104c2044a53893a 0x1034016840894ab 0x294c1ce849c94af 0x296e20c851094b3))))))) (q (q (q (q (q (q (w 0xe7e2048a57073d 0x14ca52ec10702d5 0x7cc29f4a5f8a92 0x76429f4a618ac6) (w 0xd92532c56314c7 0xcc1cd46b18d62 0x1512533c53d0a7e 0x24dc2a24a69872e)) (q (w 0x156c30549378a7a 0x29b6015840e94d7 0x12742538117099d 0x1ad635a836494df) (w 0x1b7a538c22b0b15 0x28d426c46df8dd6 0xdfc1fe4a358c4e 0x24061bf890094e7))) (q (q (w 0x16ea53ac3930939 0x1e40b64a778ab6 0x29ee1bd840094f3 0x146a28ec3630a39) (w 0x6a415c451b8356 0x78e0d281e28573 0x116a0f4c1a503d1 0x14bc2f9445b86c2)) (q (w 0x17d629785f48be7 0xe6a28fc1ab0a3d 0x6a415b439b86ba 0x11761b0845c856f) (w 0x87210cc1a70431 0x69c10d421d834e 0x11661b084588437 0x79a22fc36108bd)))) (q (q (q (w 0x14ac4ad41e7834a 0xe761ae839c92b7 0xad22f8c52f0be1 0x14bc2fb42b58352) (w 0x87e0d3821e8bef 0x167a1eac35f07a9 0xd7c1eb459f8a5a 0x24ee1af893a87af)) (q (w 0x15b22b4c52b0ad1 0x14b42cd456d8a56 0x1676296859c8b37 0xaca2b5c52b0ad5) (w 0x14bc38742b38352 0x27e60d389f88e1f 0x1552515c35d1455 0x149c2f045558a46))) (q (q (w 0x249631989248bc3 0x8221c4c3570711 0x148c2ab4209833e 0x156629185588aaf) (w 0xa922f1c5270bc5 0x68415142a58342 0x74e0ce81d28547 0x113a2c6c5250b19)) (q (w 0x67c103444f86b2 0xe1e1ab8386840f 0x258a1c2c3570709 0x4344e7496389fa) (w 0xf0e1c683c2821b 0x16da4e7c62b13e9 0x26c50f45b78a5a 0x254e317895293eb))))) (q (q (q (q (w 0x290a4b0c35d12c1 0x3c4db4a1f834e 0x27c60cf89f0936f 0x272236dc4f70db5) (w 0x18ac49049c986ba 0x290e31689549243 0x24e5c1bf1395 0x1904000463f8c7e)) (q (w 0x18e631c80008c83 0x231dc63b0001 0x19ac0d740018c7a 0x19ae33681ae8c7b) (w 0x6ba336c66f035d 0x1abc1b241af8ce2 0xd9635983648cdf 0x189a338c73d0c4d))) (q (q (w 0x1c9c32b46278e72 0x196637586588caf 0x1ae232dc6ab0cb5 0x1cac33b46ab8e56) (w 0x18e639686388cef 0x19ba335c72d0cd5 0x1c8431d466f8e5a 0x1abe39086b08c77)) (q (w 0x19b2000c70b0001 0x1c2c1b2466d8e16 0x18fe371863e86cb 0x19d2358c6e30d69) (w 0x1a7c34646758d3e 0x1a7634f869c8d1b 0x52320c69f0c81 0x6d400a41a5834a)))) (q (q (q (w 0x6ae0d58014836b 0x520cdc19b0029 0x6a400a41a7834e 0x6ce0d980148353) (w 0x5234fc7ed0029 0x1fcc00a46b38f5a 0x1ae63fe80148d6b 0x52371c7fb0029)) (q (w 0x200400a46eb8f1a 0x1c863fb80148e17 0x70a00ac7470029 0x340e14007800e) (w 0x4600881c2801b 0x146a0e1c7dd0385 0x14a428f451b86c6 0x1c9e0fa895a8a3f))) (q (q (w 0x66a0d5c3630355 0x21e434f419b8fb6 0x70e43d81c28d3f 0x1aca2dbc3ef0b6d) (w 0x21fc35a46b38f6a 0x1ae644586b88d6b 0x1baa371c8870dc5 0x223c38546eb8f2e)) (q (w 0x1c8644187208e17 0x297200ac7510029 0xc4db472b8a0e 0x1cce28387328e5b) (w 0x29ca39cc35d1395 0x1b74360473d8796 0x6dc2b585c28d83 0x28343a3c9eb0472)))))) (q (q (q (q (q (w 0x1e3601582e48ea3 0x1e5e00680070351 0x17023d6c3cb146d 0x154449847dd87e6) (w 0x35451247ed8a9e 0x193435047f3800a 0x1a2e31f868a8fef 0x28323fdc1450e55)) (q (w 0x19940b647fd8b26 0x14c1ea46658806 0x21ee20784091003 0x16ec2e1823913d5) (w 0x41407f864090ff 0x179c535488782de 0x256e3fb834c911f 0x246e1a6891b0c01))) (q (q (w 0x17042dd82630a8e 0x4400387cc936f 0x19a40b547cd801a 0x576002815c9397) (w 0x69a51bc1451461 0x1b0426b4a5d8236 0x29f63fb834894e7 0x14c00189b1081d)) (q (w 0x2a061cf83d514ff 0x123a541c0ed0949 0xac0d24a8581f6 0x2a262ed85ca950f) (w 0x155633586f70aa9 0x19ae248807112a1 0x201a4a8c0710821 0xe1a40ec81d0c22)))) (q (q (q (w 0x1282545c6410d7a 0x191c2d84a8d887e 0x36c3f94647869a 0x2a3e01684a68fe7) (w 0x2a462b882270b19 0xe223e6c8130f99 0x44c25048138042 0x13b427783789527)) (q (w 0x13be321870889db 0x1c261bd843f0939 0x129424e80d508b9 0x2a5e2ae853c952b) (w 0x20c3204a998722 0x2a7607684a09537 0x16ea54fc3910a79 0x16f2550c3b50762))) (q (q (w 0xff2551c5c10776 0x170a409c3ff1026 0xf6c1fe4aa5852a 0x743204aa787be) (w 0x2aa620083fd0082 0x13ae35786e109d5 0x113a370c419125d 0x3362e685cb019a)) (q (w 0x29c2555c4190a25 0x15242d685b107c6 0x2ab61bd84a494e3 0x2abe1f183db0ae1) (w 0x14fa558c6430df1 0x1292559c545076a 0xef44b24ab58732 0xdfc24649658772))))) (q (q (q (q (w 0xdbc1d88a94956f 0xdbc1c88a949573 0x2af60768a8c9577 0x14fc29e803303c5) (w 0xb9416282b8957f 0x2b0e08f81e11583 0xe461c884c30949 0x5e4252807114f5)) (q (w 0x24ee238893a958b 0xde2563c56506f1 0x14f2564c4c3097e 0x158454f4acb8ac2) (w 0x2a7e0928ab48ac3 0x2b3629e83b314cd 0x132626584c906f1 0x156c535847f142d))) (q (q (w 0x11e41f6890488ff 0xdbc2b28a168997 0xdbc1dd8a16920b 0x1cdc38b85ca959f) (w 0x2b4e15682e495a3 0x182c56ac5470a6d 0xb4616885f495af 0x163c2b381f70b79)) (q (w 0x15a40dc85f495b3 0x2b7620985c295b7 0x1cec55bc447156d 0x2b7e20985c08e77) (w 0x2b862cb828f0b89 0x14f2571c5190ac1 0xecc1cf4ae58726 0x145c2994ae78812)))) (q (q (q (w 0xe5449c84a495d3 0xdbc2f58a1c9273 0x159c2ad81e495d7 0x173c15f85e295db) (w 0x12c45424aef8b96 0x12340118386950b 0xe2c54a4af1891e 0x4745224af386de)) (q (w 0x1c96392850e95eb 0x190a57bc66f0d75 0x14d257cc27104ea 0x5ba2a8c5510392) (w 0xac0f14afb820e 0x115c08e84a095fb 0x2c061f485ba95ff 0x2c0e215855b12fe))) (q (q (w 0x170a4fdc42b13f5 0x20042074b0583ee 0x21ea400c39312fe 0xfa43a34b078716) (w 0x2c06580887e8e8f 0x21fa3a3c7471419 0xdb4309887b076a 0x1c943004b09885e)) (q (w 0x2c2e25785128e4b 0x29a2586c3ab0a65 0xe5c2a14b0f83c2 0x11c422e4b1183c2) (w 0x129406a8a749627 0x3445224b158726 0x183c1ea4b1781b2 0x14f41de89369633)))))))) (q (q (q (q (q (q (q (w 0x1c6636b87189637 0x78a565c38d1595 0xfbc1bc4b1d83e2 0x74e2a681d2963f) (w 0x144c30085ab0699 0x193437489190d42 0x123a590c94d0e6e 0x111c2464b23888e)) (q (w 0x3e4223891e964b 0x135c3698492923f 0xecc4b2887a8da7 0x1a3435b496586da) (w 0x3dc4c7468d8546 0xf2c539873c931f 0xde41f985ba94e7 0x2c9e2ad853c87e7))) (q (q (w 0x692301c6030b75 0x1292594c02f01aa 0x12f43b64b2b872a 0x29ec2524b2d906a) (w 0x104421683d494f7 0x1294238893c885b 0x28ca597ca0f072a 0x99c31e4b31897a)) (q (w 0x52431f4b3384ca 0xf842c64b35828e 0x99413381ae966f 0x4400687d09673) (w 0x95458e4b3b905a 0x1c59d4b1d8056 0x2cf630788369677 0x97259fc28b04b9)))) (q (q (q (w 0x27c2084b4184fe 0x1c440f382609687 0x2c9422389aa968b 0x97c4fc82609357) (w 0x2d1e308881e93f3 0x8725a4c21d04b5 0x3e44c64b4b8c22 0x2d36145825e931b)) (q (w 0x103a5a7c1d70a7d 0xf941ea4b51814e 0x5640ab87d096a7 0x2d5e4d483fe96ab) (w 0x2532416c82d1675 0x152448d4b3b8c66 0x7d40f3491b84da 0x2d6e0eb825a96b3))) (q (q (w 0x2d760a2850302d9 0x102a5afc4750be5 0x103a5b0c3950126 0x28725b1c3950126) (w 0x102250bca1715b6 0x2ca42524adb885e 0x7144944b29893a 0x24a629e85450a8e)) (q (w 0x2d960db827f13a1 0x12924c2c9850699 0xe545078b679626 0x2dae06981a896d3) (w 0x288c5a9cb53081d 0x98402a89f896db 0x103c49d84a496df 0x2dc61d9839c9277))))) (q (q (q (q (w 0x9825b9c4a70942 0x288a5bac1a7034a 0x210a511c35d06be 0x7d40f14b779336) (w 0x12925bcc53d0a8a 0x283e1ca8a0f08e2 0x2de25bdc3930a89 0x28045604b7d8726)) (q (w 0x2e065b384a696ff 0x160a205c3c50815 0xe1228ec6130a3a 0x26122c1c35715ee) (w 0xfb421e498584da 0x92e325824a95ef 0x14a42958ae51199 0x280c49d8a449707))) (q (q (w 0x125449e493b8726 0x14844f74b8588e2 0x18444ff435b86b6 0xed425249839306) (w 0xd3c18349ff877a 0x2dc25c3c6730592 0x2dc625384a1005a 0x2e265bf802b1581)) (q (w 0x1512556c4a91559 0x12825c5c02b005a 0x4644b84b8d899e 0x2c0964b8f823e) (w 0x2e3c0bc4b918006 0x1cbe1c7872e9727 0x10bc43f83b5081d 0x2e5e2ad853e972b)))) (q (q (q (w 0x277a5ccc4131479 0x7145084b9b8146 0x2e761f383d49423 0x9825cfc3b31361) (w 0x15942dd4ba1863a 0x1ec04287429747 0x1edc03b8752974b 0xdfc2004ba5974a)) (q (w 0x2ea620e85b0974f 0x144a5d5c08513a9 0x2d5e317841916ae 0x2aaa5d6c107091d) (w 0x10641ff4aab8c5e 0x262e317898a975f 0x2ec642b80850f65 0x2ece103863f0cf5))) (q (q (w 0x235c00680070d71 0xa0413d80068d73 0x3400387d4976b 0x69412d4bb7908e) (w 0x70c0068007034e 0x96c0278a869773 0x185415b4a8784ba 0x445dc4bbb863e)) (q (w 0x1c00686b29773 0x1efe3df80110f7e 0x1c006801112f9 0xfbc4f54bbd90be) (w 0x216a5dfc5bd0b86 0x55c0bc4bc18796 0x2840d34bc38212 0x9fc12d825f041a)))))) (q (q (q (q (q (w 0x55c0ac897c978b 0x2f261cb8034978f 0x15125e5cab30735 0xdfc42c45198a32) (w 0xdec2a24bcd90c2 0x2f46239845a979f 0x2f4e130820f13f1 0x20da5eac59516c9)) (q (w 0x109c4504bd78c22 0x13943d44bd98836 0x2f76423801097b7 0x1d925efc471099d) (w 0x1dea5f0c7a7097a 0x15aa5f1c8c7097a 0x109c4904be593fe 0x2f9e27287929243))) (q (q (w 0x96c05081f303cd 0xf2c1fe4be984ba 0x281c0198b6697d7 0x2fbe4f1857297db) (w 0xb925f8c1231331 0x2fb44cc4bf383b6 0x23c4cc4bed82b2 0x5e25fac1230112)) (q (w 0x2b40bc4bf7805a 0x2fda5fdcb6b17f3 0x11745c64bf78242 0x23225c6c36d06e6) (w 0x1fb44744bdb97b6 0x2ff629185df1006 0x2eea5c0c6151701 0x2c8a5ffc31f01a6)))) (q (q (q (w 0x145c41746d58daa 0x300e155831e9803 0x30165c581df04bd 0x185c30a851f0a7d) (w 0xa4017825e980f 0xa1413f87be9813 0x30361b9843a9817 0xff6246868307f9)) (q (w 0x188a341c6110f61 0x136a607c5ed0592 0x10dc1bc4c118796 0x304e1318914886f) (w 0x117454a80050739 0x7f41de856c982b 0x158c29f43bd8c12 0xe6c002845a982f))) (q (q (w 0x26c41f3887a9833 0x18ac47e4c1b873e 0x28dc493850c983b 0x1896258862509ca) (w 0x249e27683410c45 0x189a51bc63312b5 0x1b4a49ac517126a 0xeec2b646d3888e)) (q (w 0x12bc2588788983f 0x22dc25e87789843 0xf2c4784c219842 0x1ddc25888949847) (w 0x309e4cc8970984b 0x30a624e83b514b1 0x96a615c4b10f05 0x12bc3dc4c2d80a2))))) (q (q (q (q (w 0x30c608b87b8985f 0x1f2a616cc2d04bd 0x1c642e746838d06 0x97a38cc4471646) (w 0x2dd2619c1f903ea 0x55c6134c358236 0x30de091895902b2 0x241a5cac36d1729)) (q (w 0x2efa61cc36d07aa 0x26c4e14c3b8ace 0x14ac266860a987b 0x30fe1b8852f06ee) (w 0x1902036c04d00d9 0x147a620c6b700fa 0x8e42db451f86c6 0x168629685a08b6f))) (q (q (w 0x2b825c7c123171d 0x443cb4ae1886a 0x310e2178ba28f2f 0x2c8a5d6c5071759) (w 0x6fc5ea4b2389fe 0x31161078b4097ab 0x2eda5f9c12517e5 0x14045204bb797ba)) (q (w 0x1cf6280873c9483 0x2ae253cc50914f1 0x140455b4ab98772 0x2f762618aba956f) (w 0x2592482c3711209 0x141c57d49658772 0x2cee27e8b3a95f7 0xd6a5c9c9591725)))) (q (q (q (w 0x18bc52d435b8346 0x311e319834894b7 0x2b0a575c37715d5 0x140439d4ac3800a) (w 0x2ece0cf8bb28e77 0x249a5c2c3611709 0x6dc61d4927837e 0x247e281891e9877)) (q (w 0x1fb2597c009165d 0x141c4c647ed8a46 0xff628283fc931b 0x221a2eec5dd17f9) (w 0x18b44db45078a0e 0x26de27d8aaa910f 0x4ba51fc62d147d 0x1e5a095c12b000a))) (q (q (w 0x13e4542412f8386 0x2a1627f8b248f2f 0x2eba555c4c315e5 0x13ec52d4af389f6) (w 0x2c9627d8b5694b7 0x25225abc1bf16c9 0x14043d64b658c62 0x26ae27f89aa8f5b)) (q (w 0x2db2539c50514e5 0x13fc3694b6d814e 0x261631889848da7 0x29c248dc6311235) (w 0x8cc2cf4a718c52 0x106c03d84008b3f 0x21a5d7c4f906fe 0xf52043c63b0c9e))))))) (q (q (q (q (q (q (w 0xa4547464f80ae 0x2ff60ed8ac0951f 0x572624c5170a69 0x14ec5ac415d8006) (w 0x106c3b14c4b8066 0x106c3cc4c4d914e 0x8cc10e4c4f8e82 0x15fe2bf805918a3)) (q (w 0x314612d8c2d18a1 0x2efa629c36d13d5 0x14b42de4c558a8e 0x175c28f4c578a56) (w 0x316e203854498b3 0x2e2a62ec39d0949 0x7544e84c5f8bae 0x314c2b54c6183ba))) (q (q (w 0x318e15882e498a7 0x30e44d84c658232 0x2a1a633cb6d1873 0x160428f4c6980aa) (w 0x14fc559856c98d7 0x23a42a488fc8adb 0x31be272875698db 0x26aa638c0a30e5d)) (q (w 0x47c5ba49ab97b6 0x27c3594c738232 0x445ba4c75814a 0x70c5da800d18ef) (w 0x1c2a5dac27b0502 0x236c003800d0022 0x2f2e5e5854491b7 0x31e600183d30c6d)))) (q (q (q (w 0x244b88b8f1341 0x31f61e584dc98f7 0x176263fc3cb0aed 0x11d425045e98bd2) (w 0x320e107825a9903 0x6421e0c3c10071 0x26405d4c858866 0xcac1948bb8990f)) (q (w 0x322e30b851e9913 0x172a618cc310ecd 0x1a411f4c8d888e 0x6aa647c59b00d3) (w 0x14a4003800d0022 0x324e0ee856c9923 0x69264ac2a7025d 0x11d42fa4c978022))) (q (q (w 0x19b6336869a8beb 0x102234dc51714bd 0x17f2573cae706ba 0xcc2074c998a92) (w 0x50c0a086409937 0x50e07a86408283 0x327619782a7063d 0x327e1968153063d)) (q (w 0x1512650caf90d6d 0x18443e54ca39916 0x329e02786b2994b 0x1702654c6150f61) (w 0x55464e4cab8b2e 0x329e0148ca6993b 0x1d0a656c1170ecd 0x314c5df4caf84de))))) (q (q (q (q (w 0x14402c840c98a7 0x32ce1408b5a9963 0xbd46484cb5842a 0x1b1c2014cb785d6) (w 0x1c3904cb9929a 0x23464688011001a 0x32ee0088007034d 0x4400680070fc1)) (q (w 0x734412489b9136 0x156c55f4cbd913a 0x330630887d4997f 0x16f2661c517117d) (w 0x18445db4cc586a6 0xbec1808595198f 0xbec1808cc69993 0x332e3088846998f))) (q (q (w 0x2cc21d80a70321 0x4c0f3892704be 0x26542864ccd800a 0x143607d84b11646) (w 0x28560048a1514a5 0x28540f38c2d0fa9 0x207c421850d1082 0xfb4666884f0ede)) (q (w 0x1844311880709be 0x18142ad86090826 0xbc42de8aa30b82 0x6fc4c183010606) (w 0x331c19d860d051a 0x87c0344a159992 0x41c07b877880d3 0x87e007821e94a7)))) (q (q (q (w 0x1e1c45a86250e61 0x18964c187a5118a 0x1dbc42189830a19 0x111c539450d9082) (w 0x20a44178827104a 0x1f1a286c50d1062 0x11cc52c850d0c4a 0x62c21984f106d6)) (q (w 0x14361f6841309be 0x584493821f047d 0x87e0e686f082c3 0x5e2312c849103e) (w 0x104424e864f025a 0x26c454e86248c9f 0x2c04e864f06f6 0x10ec0c880690006))) (q (q (w 0xfb427884730482 0x1a40c2850c80d3 0x151c2ad860902c2 0x18742de8aa30b82) (w 0xc0c17886110c1e 0x331c19d860d051a 0x1a650a82411992 0x1a431186050b79)) (q (w 0x3324663828d0676 0x586315873080d3 0x260c3b7862b1661 0x13c417c8bb689e3) (w 0x13943f444f190a2 0x44003850d8dd6 0x2f9c421461d801a 0x193e315892e8c4b)))))) (q (q (q (q (q (w 0x62432784bd0edd 0x260c27888510c4a 0x1dbc25e885089e3 0x1bac32788508dd7) (w 0x13c64c184f105fe 0x18ac378c983125d 0xac10e825c942b 0x5143c94a738006)) (q (w 0x1ec407c8840953b 0x3e44134b318ede 0x1e02413ca530eda 0x13c2529c1cd01ee) (w 0x16541a985c30826 0x13c63088069198a 0x3400880070d69 0x4435c48cd919a))) (q (q (w 0x92e12586708d73 0x1992662c4330b85 0x41c16d46658a12 0x17de23d85f6998f) (w 0x182a664c08502dd 0x2192666c52f0a56 0x2cfa3a4c8190e92 0x6f45094819812a)) (q (w 0x1c7e57c871e9427 0x29a2525c4b91495 0x30cc2b64a6983be 0x54c4b84af98a7e) (w 0x334604989de999f 0x270a2c5c3e30b15 0x1bfc2b949c38116 0x335604f825c99a7)))) (q (q (q (w 0x27e266bcb8b1795 0x76c12f4cd9814a 0x75c60b4cdb814a 0x259c1198bbe982f) (w 0x13f627e8a7c99bb 0x223a4f1c54713c5 0x106c3aa4a7d8952 0x33860e2825899bf)) (q (w 0x18d2671cc211465 0x107c6504ce58206 0x339e0158b589943 0x2bde4838af70819) (w 0x156253cc66914f1 0x33a629a8539074e 0x3392662c2951989 0x17ac4fd4ce581fa))) (q (q (w 0x33b62c785c099d7 0x13f2677c8270f71 0x165c56344fd8c66 0x10da563c5c10b86) (w 0x145c2e74437886a 0x2d266168b4899e3 0x298a679c10b12e1 0x11a42f04a6383fa)) (q (w 0x16322f0c5fd0c02 0x1bec2bb44ef89de 0x33a267ac5170e6a 0x33e63218cf78df2) (w 0x20b2345c68b0549 0x52a416c32f0662 0x93a0a5c63b0cba 0x97a32ec16f129e))))) (q (q (q (q (w 0x97c40e494f814a 0x684064868a99f7 0x9ce139834c8d17 0xaf4336c66d064d) (w 0x33fe21388f699fb 0x25b2680c09f0e21 0x8d44b3496d80ee 0x2941304d038476)) (q (w 0x25b6135896c9a0b 0x2c2e47e8c4d1615 0x2f643a984190eb9 0x2f6620d87588ebb) (w 0x150a517c145145d 0x1e44ea45638ac6 0x342620d88969a0f 0x10cc2b382930b85))) (q (q (w 0x82c13e825c9a17 0x209c07d87669a1b 0x106c3ab4d0f890a 0x70c0068cba9a23) (w 0x1fec2728a2c9977 0x44006815a945b 0x208e0e688229a27 0x11841ec80811881)) (q (w 0x136426d8b5d089a 0x28cc36e83a91286 0x139439a87310ce2 0x22d645a8461828a) (w 0x31061478293025d 0x233c44087f508c1 0x28ba440c8ed0f42 0x134424748cf89ca)))) (q (q (q (w 0x253451989cb0dae 0x7341bf893491db 0x1ae646b86b8945f 0x345642b807b0e9d) (w 0x203440d8ab71029 0xfb421d480d9022 0x13a427386b6956f 0x13a628386b689cf)) (q (w 0x17ee29385230bf5 0x345e45481071051 0x14f268cc64916b9 0x136a1b1c36306ba) (w 0x1cd439886dd07b2 0x7845e44d1b89c6 0x2f2601b81150126 0x2522667c155199d))) (q (q (w 0x22d43cd49498fee 0x21bc45587e31152 0x1abc36584288fc7 0x1b2e1bf85388853) (w 0x1efe198832f0f7d 0xcfe1a0833f176d 0x1b8a45ac7050b19 0x347600680070022)) (q (w 0x22ec3f388731261 0x16f411d8bbe90e7 0x110622086ac9263 0x29da68fc4e50f29) (w 0x13945204d218b26 0x5241e784dc9a47 0x349e1178cba9a4b 0x348e4258d230f25))))))))) (q (q (q (q (q (q (q (q (w 0x23ba694c1cd1891 0x34ae47888eb00d2 0x21244268c9910a1 0x34b61468c909933) (w 0x25de272897716b9 0xcde19d833711b5 0x9340b68caf0f89 0x210a657c64b1286)) (q (w 0x18bc47b4d2f96ba 0x20fc04287b09a63 0x34d620c89769a67 0x23b2697cd2f0f25) (w 0x1fa2476c4b101f2 0x34de008800d000e 0x34e646388cf0f4d 0x229268ec8d31a39))) (q (q (w 0x34d269dc777097a 0x22f469b4d35810a 0x1d8425e873e917b 0x143c2888d3b0836) (w 0x34f603b874c9a6f 0x34fe3c584bd11f9 0x22e26a0cc4d0a25 0x35026a1c78b0962)) (q (w 0x32142e04d459a7e 0x34ec20c89129a8f 0x1e026a4c50f0a22 0x2f6c5194d4b8962) (w 0x27544c4866a9a9b 0x2eac453466b8e6e 0x19aa6a8c0f91a9f 0x3e4335c92f0826)))) (q (q (q (w 0x12c407c8bab107e 0x152448c86009aa7 0x19ac6a84d558e6e 0x354c30880f90962) (w 0x11ee23d84a08cd7 0x35460b78085107d 0x5ba67fccff0ec5 0xfa42e04d539a7a)) (q (w 0x1d8a400c80112fe 0x2c6c2524d5780ee 0xce403181629ab3 0xce60c58d4c80c7) (w 0xe40fd83bf0949 0x17e02f80ba877f 0x356e08e81250355 0x20126aec61510a5))) (q (q (w 0xe2c51d856b0e72 0x37c20984df0d26 0x1b9409a85130a1e 0x3b4331865f0cae) (w 0x1a4e3348d528caf 0x1ce628f8b7b1171 0x23da6afc0270175 0x358645385130832)) (q (w 0x291c252847113f5 0x14c452283931706 0x10644534a479342 0x2c960428b249ac7) (w 0x35661c98b831ab1 0x23dc49784270ec5 0x246463686009acb 0x23f46b3c8f70e6e))))) (q (q (q (q (w 0x2c6c55d89369ad3 0x35ae29883931706 0x35b656081e1184d 0x2dfa6acc5311ab1) (w 0x2e265608b891936 0xce464dc92d1a89 0x1ce26b7c13305e2 0x357430b866b05c6)) (q (w 0x291c5bd473990a6 0x35bc19c87391172 0x185c28f866b0482 0x353a39cc8531aba) (w 0x2b743274a4781da 0x20145f2828d11fa 0x19ac52382e71172 0x5ba523c73905e2))) (q (q (w 0xce409286571aae 0x19ac45c824101da 0x170a19ccd5d0be2 0x201419c8be5051a) (w 0x24bc20982e71172 0x19ac39c82f1148e 0x195e171856c8673 0x1ce619c892d1ac1)) (q (w 0x22e2496c52b0a79 0x291e30b851f1ad6 0x185c28f8d591171 0xbc452387389a9f) (w 0xce44298d5d0cd6 0x1ce41788d688e73 0x34fa19cc2ed0672 0xce619c813305e2)))) (q (q (q (w 0x289239cc3930949 0x325a523c12f000e 0x325e00681c3000e 0x27a26b0c06910a1) (w 0x151c6b089e98c9a 0xce4308833909e2 0x184403486ea9ad3 0x35a619c81331ad2)) (q (w 0x32ba592c3cb1649 0x18c657c6ed027e 0x1d740c88ba50a26 0x1e7c46788be80c7) (w 0x231c69a87a6919f 0x133a69ac8a511ea 0x35be25084a70766 0x212442689210e99))) (q (q (w 0x183419c492190a2 0x24f61af893c9ae3 0x147c17882ed0cad 0x35c46b483390c1e) (w 0x12541de853c8caf 0x1c43348d2e9ae7 0x18c334c18b0176 0xcec311823d0472)) (q (w 0xddc23b8473001a 0x35b45c6845d0872 0x347459288d080c7 0x188a44dc89b117a) (w 0x114c1bc8599149a 0xcec0df89a100c6 0x2aec5af860f1136 0xefc0e282e71ae6)))))) (q (q (q (q (q (w 0x147c178856d03c2 0x58a031c2ed0c1e 0x6445d28513195e 0x8f411c86690eba) (w 0x11f423c84390c46 0x35bc1d9870f06e6 0xcec03184a1094e 0x7140f083bf1136)) (q (w 0xb9c307851f0ada 0x4cc42082ed05e2 0xce46b88d690cd6 0x356442040638cae) (w 0x19ac32b806305e2 0xce43078d710a3e 0xbc437540639ad2 0x2272031c0630266))) (q (q (w 0x252c4f480850a92 0x1d740c58d351a5e 0x25344978a330c92 0x1b1c53d43b385e2) (w 0x2eac20c894d01da 0x244c6108d3b010a 0x4cc1d982f10952 0x17ca1d9c0631ad2)) (q (w 0x233a1dfc70f1902 0x28cc69c894b1aaa 0x189221cc6930316 0x289406b80cf02c6) (w 0x2e245238005047a 0x8f626f86230a5a 0x1fac43b84610f39 0x291c35c88bd0bf6)))) (q (q (q (w 0x8f419e833b066e 0x104c21c80ed077e 0x19344978a330e46 0xbb417382411082) (w 0xecc17886eb05e2 0x19ac0998d7100c6 0xce43088d690672 0x8f62af8bbe80c7)) (q (w 0x1ec219bc1b70522 0x18c3e5433980c6 0x28aa031c3390c22 0x1dba19cc0310932) (w 0x24f4208433d80c6 0x10e636b8b228767 0x195e3c981451085 0x2144334c4af1081))) (q (q (w 0x1a4e0c6876e8cd7 0xcf23cec03303c9 0x1834429433d8312 0x21de0c6874c8fd7) (w 0x1e4c42784611085 0x1fac3e988451076 0x1e2a19ec7b1067a 0x1184464406380c6)) (q (w 0x224446e88fb0f52 0x18c30a81891006 0x12bc45c4063867a 0xcf430880629137) (w 0x18e19e86110f96 0x22ca19ecc4d125d 0x1e8a467c7850962 0x22c23d1c741084e))))) (q (q (q (q (w 0x12c4420493d9856 0x12c43cd4a2b8ede 0x24843b74a478eca 0x104c51e86009243) (w 0x1934497872311fa 0xb8c4de81b2947b 0x2740bc4a4d8232 0x60c1788ce294f7)) (q (w 0x2c96031817f17b6 0x12a425283931935 0x2f6c59281231466 0x18c0c182f102fe) (w 0x7fe0ff83c096bf 0x31d21e0c60d1611 0x9043a44b09814e 0x5de0bb8ca68e93))) (q (q (w 0xcfa5c4c2d31a1d 0x3c63d4335866a 0x30ae2428c36867f 0x2faa5d3c505174d) (w 0x140c6924beb8a02 0x13ee27d8a4a8a07 0x2b3a4e8cc5713a1 0x14942c54a4b86e2)) (q (w 0x28b627b8a2c8b17 0x2932277c52509dd 0x315c4e44a4d823e 0x248e31589229393) (w 0x2eaa563c1bf158d 0x13dc36a4acf8a12 0x14162828a2e8dab 0x32e24bbc4f712ed)))) (q (q (q (w 0x142453c4a2f8a02 0x13e627c8b0a8a13 0x5da230c4f708c1 0x4c19f417781a2) (w 0x13de31584fa867f 0x292a27dc5011821 0x13fc38c43b98772 0x1406316895a89ff)) (q (w 0x1c66031818516bd 0x2e9a4adc41b07fd 0xdbc6064a4b8836 0x2f9456e873094f3) (w 0x48c5ed82ed06a6 0xbc438c817f164a 0x4640d3471980c6 0x30846b24add823e))) (q (q (w 0x21ea585c183030a 0x2a144374b5f93ba 0x2fb21abc3571112 0x8fc402486f8246) (w 0x2fdc613804900a2 0x12145c68b810b36 0x289211fc9590246 0x2c15680ad1a9e)) (q (w 0x8fc2428241000a 0xb9c176812312b2 0x323c402423f85e2 0x21bc5c682e5062e) (w 0x48c11f815902ae 0xbb40c1818502fe 0xd3c178835305ce 0x1c6442980630c2e))))))) (q (q (q (q (q (q (w 0xb45b3423f964a 0x185411f4317951e 0x13943a0423f90a6 0x8cc65d459b8eae) (w 0x1e8c2138c6e8e33 0x1d06519892f1296 0x28ca3d1c611047d 0x5fc0c18c210c4a)) (q (w 0x17023d1c7a300c6 0xbc43d1486f8b2a 0x2226117821a8f47 0x35c06d8a4517f5) (w 0x1d0215cc2b90016 0x1bac031818502fe 0x18c11f86110306 0x13c41768be48e83))) (q (q (w 0x1e8c03181230e82 0x2f7c253492f847e 0xae41728727094a 0x13c456189ff05ce) (w 0x1d04308892f0c1a 0xcfc091823f0482 0x60c0c287a3090a 0x6ba031c2f100c6)) (q (w 0xa6c18f423f8b12 0xcfe21c894c8573 0x2d7221cc2ad193d 0x1d8c46487a900ee) (w 0xdfc45f47418f96 0x6a23d1c4911646 0xc7c1b4892f855a 0x26c0b980a1191e)))) (q (q (q (w 0x359a547c20b04ba 0x3e436a4b259842 0x22dc3e48789118e 0x30845ed8b2511f2) (w 0x62c6b24b2585de 0x2c2c1778c21164a 0xbb428f8c931617 0x96a592c063103a)) (q (w 0x15b42c0c58106a6 0x20745928b0b03ba 0x2012585c2ed00c6 0x214a592c3290656) (w 0x5cc18f4b678c2e 0x8cc12d825d05be 0xb9c4e88c571772 0x20745c6c2ed0512))) (q (q (w 0x151c5ed87249757 0x2ee468680b30b86 0x64414482e718ae 0xbb40318bab103a) (w 0x2f7e47e8c211616 0x222c3ba891f0f69 0xc7c543897b199e 0x76c16f80710872)) (q (w 0x8cc12d825d17be 0xb9c4e88c571772 0xbb45d5881d0512 0x18c58582ef1842) (w 0xa246108a3c9117 0x2c2c177888b100e 0x82c5dc488b80c6 0xa24173825b18ae))))) (q (q (q (q (w 0x18c176881d03ba 0x2f2a48fcb0b1116 0x2e2c2e08545080e 0x315c5dc823318d6) (w 0xa24173825b04be 0x222c48f880703ba 0xd3c585806305da 0x247e62989d09117)) (q (w 0x28f645c84af11f9 0x222a585c09f18f1 0x7d45a4488b9aba 0x2f125d5cbbf123e) (w 0xb925e2cadd18c6 0x77412f8c0918be 0x1c944284bdf8512 0x2fb6031881c8e4b))) (q (q (w 0x160e29a80250b05 0x2fee471826f0eb1 0xd4c1a78a8f1009 0x5fc0c282e705da) (w 0xdac5374a8f97da 0xb8c613436b86ba 0x29be4e280a504b6 0x5bc541c37b1505)) (q (w 0x1f2c03885170a66 0x23dc47888e918da 0x82c13d825d11f6 0x222c6b384a9100a) (w 0x19c44a18a8f17da 0xbb417387370dde 0x2a3e30b861511fa 0x214a031c063100d)))) (q (q (q (w 0x62c4904a8f951e 0x30261768c929243 0x2a3c30b851f17da 0x160428f4c0d80c6) (w 0xbb460681dd1926 0x18540314581951e 0x356c1724c0d8b02 0xd4c6498c2d0bae)) (q (w 0x160460681dd05da 0x2a322c0ca8f1116 0x2c1c2b545d78952 0x351c2e1891f0b2e) (w 0x32245c64a8d990a 0x2a3e1448c5705da 0x2324583c1450f51 0x2a3404c89d2971b))) (q (q (w 0x274e54786170512 0x253436f84fb114d 0xbbc0c889d311e2 0x2f6c3e588c9171a) (w 0x222c5f68a8f0c2e 0x55418f49d38b02 0x76c16f8a6f0156 0x62c12d825d0872)) (q (w 0xb9c4e889d30e32 0xa2462b834f05da 0x12142c08bed151e 0xb9c5dc44399116) (w 0x274462b86190b22 0x2fb4144843905da 0x11ec2ec44398b02 0x170c4af837908a2)))))) (q (q (q (q (q (w 0xb8c16f89a117ca 0xbb45ab859718a2 0x184c30a851b1756 0xa2462b888b0872) (w 0x2bd221cc58117da 0x69c055847b88ae 0x2cc30c8bdf178a 0x1c64105820f0b82)) (q (w 0x30b417682e71772 0x77412d89bd04be 0x2fb41448c570872 0x1844107c88b0b02) (w 0x236a031c0630873 0x22ca2c0c7e5095e 0x1c923f2c8f5095e 0x21242a489210c4a))) (q (q (w 0x1c9621c82ef10a2 0x1fb2445c4e5118d 0x1c9442647ed8bbe 0xbbc3b747258872) (w 0xdec0e289be91b7 0x1c9425e88da9243 0x284429c47258872 0x129421f837b0b9e)) (q (w 0x1c9442848db8942 0xbb45dc44398872 0xa245ea8c5705ce 0x10e6107843900c6) (w 0x18c306851f1811 0x1c9610784390c1e 0xb9406d8a791add 0x2cc203839b023a)))) (q (q (q (w 0x21bc01681b305de 0x26f42a28c2d04be 0xa240ee82e71772 0x147c295855d00c6) (w 0x1c9430684f105da 0x18e10784390c1e 0x83e1b3836106d5 0xb9e2a486a50ec5)) (q (w 0x30b2176c51711b5 0x10645d342ef83aa 0x2ec02e819286cf 0xdae5008a2680bb) (w 0x10e6156811d1449 0x168a352cd3f1acd 0x97428e840d0472 0x147610b83d3013e))) (q (q (w 0xbb22d1c117184d 0x226c47882ed822e 0x12a430b88e911f6 0x1cdc37787350e2a) (w 0x214c30a86a51ace 0xb9406d8ac08d4b 0x21be30886a48e4b 0x2dd24dec4e50da9)) (q (w 0x2540cc49d39446 0x2f1c04481789403 0x1dec23087869423 0x1da43b987670eca) (w 0x118447247678efa 0x232c3e0879f117e 0x1d5a230c7f110fa 0xcfe3af8755067e))))) (q (q (q (q (w 0x1ee243ec11719e5 0x61c3ac47e38fc6 0x12bc250884094df 0x21bc4264a8d8952) (w 0x2a3e6aa884890df 0x178257ac1170dd5 0xd241a682c30e3e 0x148456085c70bfa)) (q (w 0x240c4df8a5f038a 0x12941bd88490a92 0x12a4257884115ea 0x1c8c350800b151e) (w 0x20e439b86ef0c9a 0x1786352861100c6 0x1c7e07689cb1861 0x1c92481c11d15a5))) (q (q (w 0x2bfc54684a51242 0x168c3b54921823a 0x12f442089210b47 0x1bbc6aa84a9095e) (w 0x1a9430888490e6e 0x4cc18845e18bc2 0x83c2d181b1036a 0x347c42d420f890a)) (q (w 0x216c63e88568d4b 0x1784437476b90c6 0x21be30888fc8bc3 0x17862f0892190a2) (w 0x13624dfc09b12b1 0x253436f8a330bae 0x17da2ebc9cb01da 0x1c2a2fbc5d90c1a)))) (q (q (q (w 0x2032547c15702b2 0x1d3c04e8975175e 0x5e44cf89a70da2 0x143c07686e51422) (w 0x218400584e5137a 0xc7a406c85b10ce 0x3b427f829b12de 0x27431b817900b2)) (q (w 0x106c1e583fc92df 0x145c4b78857179a 0x1d3c42c844710c2 0x1e5430b886302fa) (w 0x216c42c84af101a 0x246451f43fd90ce 0x10cc37686e70d52 0x44461081990a1e))) (q (q (w 0x1b9e031809d02f2 0x308444a818119bd 0x1b9c0b08a33095e 0x1e563088bda8dcf) (w 0x1e3c15c46e78dce 0x203c28b86d509fe 0xae640a881b102e 0xcfc27fc6a913c1)) (q (w 0x3b461082b90ce2 0x18dc0bc805902f6 0x350215cc17d013a 0xcfe32686e50c22) (w 0x340413f8c9d132d 0x18dc15c8c3d00b2 0x18541fe86e7013a 0x5f419f85e100c6)))))))) (q (q (q (q (q (q (q (w 0xff4373817b1842 0x185c2f080630c2a 0x1e3e3fb89e08573 0x1c4464e827f1179) (w 0x2036109809b187a 0x1d5c406878f1021 0xff4373817d0572 0x329430a85e100c6)) (q (w 0xdbc2388c5c8573 0xdac5b883fd88ba 0x25644df8123013a 0x32b446d436b8016) (w 0x1bbc38b84a9097a 0x1f1c4e087371466 0x3292373c7c10c2e 0x173a15cc2b906d6))) (q (q (w 0x19041b5c1a10346 0x41407f837d0d6e 0x20362238b23150a 0x2034407c61111f5) (w 0x24642fd87170dae 0x143c27184e10e6e 0x1ab2406c94d0dd2 0x2a1408280ff0746)) (q (w 0x20343f888e51646 0x24642fd864f0dae 0x143c27184e10e6e 0x22e2406c94d0dd2) (w 0x1b5c1ab880d0c22 0x184444d480d929a 0x23a2406c03b101a 0x185440648118c22)))) (q (q (q (w 0x1844464480d8572 0x1e92406c80d102b 0x12f40a2876705da 0x1e5451985d70952) (w 0x118444086ef0e2e 0x11860b2881d0e6e 0x1e82037c42b00dd 0x1d943cf87a505da)) (q (w 0x175c25484bd028a 0x1bbc38b87951466 0x203415c86170e6e 0x1d96308886a85db) (w 0x103c206838b0e8d 0x237c3b1808d0ecf 0x1abc10188b48f2b 0xf2c27b85710aee))) (q (q (w 0x18444488795114e 0x253437485a50a2e 0x23c23cac7350df6 0x1e5440847a58c22) (w 0x1d943c787a5101e 0x17ec27084e30826 0x1cdc48c8a330c9e 0x1d9a3cac063103a)) (q (w 0x1cfc0388d3b0866 0x45c4ea8acf0efe 0x1bbc28b88db01da 0x1e3c25487370e2e) (w 0x1d9e30884bd11e2 0x1d7e3af81870f0d 0x1d7c3b38a6f121d 0x1e5425e87650f1e))))) (q (q (q (q (w 0xae42f08063103a 0x2cfa3afc2ed101a 0x24d446847678116 0x103c13f81c506f6) (w 0x27c4e28d0104c2 0x104c4078811067e 0x84c3b38c9d0c9e 0x1e5613f800c867f)) (q (w 0x1c4130825d03aa 0x3b408b89d50efe 0x271468087948eff 0x11741b78377073a) (w 0x12f43bf84a1094a 0x2c2f0833f0952 0x84c64e880d0572 0x185430b82ed0ebe))) (q (q (w 0x226c51942b9902a 0x10e410742ed97b6 0xe8c2ef868c867f 0x123405e8ad10b9e) (w 0x23a44498517088e 0x138c47888b911f6 0x193c1ab85fb09c2 0x24644a686d71466)) (q (w 0xdde44d87370e2e 0x111c678468d85a6 0xcfc308868c8ebf 0x1a3630b82b900c6) (w 0xae430b861106ed 0x8a41a4477f85a6 0x23ec44885dd069a 0x27a449586a109c6)))) (q (q (q (w 0x1776435864d1466 0x2184433893510c5 0xd3413189c88f2b 0x114c1bd87950fee) (w 0x177425484a1094a 0x184408e8ad3038a 0x47456981d517ca 0x1a3430b877f041e)) (q (w 0x185415c85e100c6 0x28fc41c42b9902a 0x193435087371232 0x1784031864f0826) (w 0xff61fe8b728bbb 0xbba327c7fd06f1 0x2bd446d42ef850a 0x1bbc2ee84a90cd6))) (q (q (w 0x212c28b87370e2e 0xae42eec84f1092 0x26ea346c2b90fd6 0x283215cc68d0572) (w 0x10241b6837507d2 0xf1452a468d90f6 0xdcc215864e8eff 0xa140ea825a8c9f)) (q (w 0x1ff60ba8c728fef 0x215a406c5171091 0x27ec204480f979a 0x1f8c38f84a09023) (w 0x28cc25484af097a 0x5640aa8bdb103a 0x54c6a6471f827e 0xbb240ac8930fc7)))))) (q (q (q (q (q (w 0xcfc40a84af199e 0x2322176c2b900c6 0x2f6c22f86e708c2 0x2c0ac81550e3e) (w 0xbb642982b905da 0x21aa19ec6370679 0x1ba419e86e71676 0x5543b38bdb0a1e)) (q (w 0x15c027805502b2 0x178417682b900c6 0xcf61bb88c885db 0xbb419e87e3041d) (w 0x83e15c806305a6 0x226c25081171a7d 0x2322176c20f0952 0x2f6c3738bdb0bae))) (q (q (w 0x117c2d1815902aa 0x12bc25e82ed01b2 0x186415c813f041e 0x1844107c8530c2e) (w 0xbb668487568573 0x1bb215cc2b90bb9 0x183c15c433d9826 0x13c31b420f841e)) (q (w 0x185410742b980ae 0xcfc3f5820e867f 0xcfe28b8c7e841f 0x24821bbc433081d) (w 0x112c2204461841e 0x112e0fb82988883 0x2da22d1c1db19b1 0x1418b45d7800a)))) (q (q (q (w 0x17761de8542862f 0x32373c0a713a5 0x17a2361cbb50d86 0x3ac0b142a98552) (w 0xd741af84088bd3 0xd841ae849c8e3f 0xb9408883108ecf 0x6d40d881a50352)) (q (w 0x1f8e30888408353 0x1d1e3a3852b1601 0x1d4643f852b0ea1 0x16ea02fc28f00bd) (w 0x2c6a3f5c52b0a5a 0x6ac5bd4815925a 0x205e1c98b151652 0x33ba40dc26304b5))) (q (q (w 0xc1ea48819712 0x22f65c88178916b 0x236e0d281b10ad9 0x30ea46fc55b1599) (w 0x156c29f88e583e2 0x293c311492d997e 0x265e14e89ee92df 0x10424dec2131689)) (q (w 0x9b432349c187aa 0x274e05181789393 0x18a447b49e18242 0x229c27d88c89423) (w 0x31442e04a5591e2 0x2b3603c876294df 0x93a57ac17d0e99 0x19fe4c181cd0cfe))))) (q (q (q (q (w 0x28723eec3ed0fb9 0x260c3984a1d999a 0x225c20c88c28e63 0x2c6e4c18a32962b) (w 0x28ce4c18be31465 0x14a40dd852b157d 0x260c4c3816a957f 0x2d5e31588a4967f)) (q (w 0x28ce463862b1465 0x2442287c9830a1d 0x29043e549119306 0x290645387a911e2) (w 0x2da63ac81cd0e95 0x23aa11ec1b70479 0x75c2b14b898832 0xe640ef85448ac7))) (q (q (w 0x10041e58b888733 0x1f825c4c9830806 0xc325d3c15502a6 0x84c0d34bab8312) (w 0x73452987c0975f 0x25264c1894894a7 0x2f1647181cd1065 0x2f1e4c189871991)) (q (w 0x5e251ac9831469 0x4740d34a019402 0x5aa5eac2e517e6 0x260c0b7416b9306) (w 0x12364c1848c82df 0x5b2289c9830a25 0x260c0b4416d9306 0x254e4c1895282d3)))) (q (q (q (w 0x136226dc98309b5 0x260c26b44d99306 0x14464c1851089af 0x124a248c9830921) (w 0x260c24744939306 0x13764c184dc891f 0x10021ffc98307fd 0x260c20144019306)) (q (w 0x27564c189d48807 0x245a4e3c983138d 0x260c27a49179306 0x29464c18a5089eb) (w 0x24aa326c9830c99 0x260c338492b9306 0x1cde4c187368ce3 0x253239ac9830e69))) (q (q (w 0x260c313494d9306 0x204e4c188128c4f 0x272a554c9831551 0x260c55349cb9306) (w 0x2b164c18ac4954f 0x24d2578c98315e1 0x260c56849359306 0x248e4c1892295a3)) (q (w 0x140251bc983146d 0x260c0b045019306 0x2f7e4c18cf482c3 0x208a125c9830495) (w 0x260c68d48239306 0x25b64c1896c97cb 0x34da5f6c9831a0d 0x260c6a44c099306))))))) (q (q (q (q (q (q (w 0x23b64c188ec981b 0x359a4c7c983131d 0x260c6aa4c119306 0x19764c1865c9827) (w 0x256a3d1c9830f45 0x260c6a9495b9306 0x30c64c18d44984f 0x35424f4c98313d1)) (q (w 0x260c0314c379306 0x83e4c1820e80c7 0x1e523c7c9830f1d 0x260c3b547959306) (w 0x17864c185e08ed7 0x2c82370c9830dc1 0x260c6644b219306 0x11864c1846098a7))) (q (q (w 0x25324c1cd191299 0x18444274c5d8dbe 0x1242631c8fb18bf 0x22043d74c6b8dae) (w 0xd7446f47af904e 0xc5ce4827964e 0x79a440cc1b073e 0xbec5dc402b8056)) (q (w 0x339c12e48df8602 0x2a740b54c6f84b6 0x31d603c816e953b 0x100218bc029062d) (w 0xb342fa4a839506 0x12ec35b4c7994d6 0xb341834c7b896e 0x185c4728c0698fb)))) (q (q (q (w 0xe5c65148e58ab6 0x2342074c8183c2 0x273608e89cc990b 0x1c3428883e30b5d) (w 0x2caa20fc41f0dca 0x2142004b2b824a 0x10542718510991f 0x27fe4ff85689937)) (q (w 0x144a64ec0ef0c81 0x2c0944c9f8dd2 0x32c3564ca38006 0x2fc35640cb88c6) (w 0x17ac535446388da 0x29dc11c83b688db 0x143f98b728473 0x32962c889668fe7))) (q (q (w 0x5aa653c64902d5 0x2fe0778135017e 0x19c2657c37b0921 0x2c6344cb99286) (w 0x332634c8cc698d3 0xc7a667c6a90ce1 0x26a42004cd98402 0x331a4d4c4190a26)) (q (w 0x289266fc6630c8a 0x76c4a2478d8f1a 0x1b0636083fe99c7 0x95c673cb530821) (w 0x1034037805a99df 0x33c6368849080df 0x5e2679c1dd0a89 0xcc6734cf59742))))) (q (q (q (q (w 0x10f605c843c9a03 0x341e090811b12f9 0x2a12684c4471469 0x111c26e4d0f8dae) (w 0x346e28b88ee9a33 0x31da574c93315d1 0x311463bc00d000e 0x28a43088978988b)) (q (w 0x28a6493819892f3 0x32ea5a5ccb11695 0x2a02182c30505fa 0xedc2e185930aca) (w 0x2a0638f8ced0b82 0x1814311860f1101 0x1c7c2b2855b0b6a 0x22d457346059502))) (q (q (w 0x1c7c43d8ac9173e 0x22d6381858c9103 0xd8a573c6110569 0x186c3054d1d8ab6) (w 0x21c63b388708c37 0x220a60acc1508b1 0x184441e48838c1e 0x34961b18a669a3f)) (q (w 0x15942e14d358ab6 0x298456c851e9a6f 0x212a530c5670bca 0x184441f4ad98c22) (w 0x164c56587ee9a73 0x3244008800d000e 0x34e44fd823914ee 0xd8c530852f0bda)))) (q (q (q (w 0x1fbe535846d0ab6 0x16ea4aac64d12a9 0x90c1a6461b8c36 0x1bbc37d85350ae6) (w 0x193439b87350d42 0x1ae428b8bb90f9a 0x23445de88cd0c1a 0x16142ca858f0b6a)) (q (w 0x159c2a387eb12f2 0x1dc0b646b98c36 0x29864aa88388f9b 0x2b2e4bc85c104c6) (w 0x136235cc6110d72 0x2340cb44d9888e 0x350402e81969a83 0x114c0da8a0514f6))) (q (q (w 0x2a0443d84831476 0xde42da82cb0c3e 0x163c3f585650b26 0x1ae417e81ff0bda) (w 0x25e4530405d8c36 0x17456541ff84c6 0x1ae416486051272 0x124a02ec6110c36)) (q (w 0x9ac4114565888e 0x1ad44be87d1002a 0x1fbc02e460592f2 0x140c283405d8e3e) (w 0x12b436e86490d6e 0x275427084e30912 0x1cc43788735129a 0x21c4208807110ea)))))) (q (q (q (q (q (w 0xd541ae84131106 0x1ed443c87db06be 0x25e4398435592f2 0x140e02e84130913) (w 0x33aa283ca9d1085 0xccc312452f8a5e 0x333c1a443338c3a 0xccc1a08bbd0c37)) (q (w 0xb24339832112f2 0x137c1aa852f12de 0x25e41a486a48667 0x140c666833286ab) (w 0x2544302433380ba 0xd74007801306be 0x1431b45038012 0x18763c780148c0b))) (q (q (w 0x25e40088007177a 0x2edc1a083548d73 0x25e432686a10912 0x6cc35c43558642) (w 0x104c16483548913 0x137c39843558c22 0x14bc339835512de 0x10cc20989790a06)) (q (w 0x140e0018ce686ab 0x16e412f8b591896 0x29c511852f0c16 0xd563078355103a) (w 0x270235cca291771 0x1ed657680330006 0x1f6e002811f1581 0xf5431b89cd17e1)))) (q (q (q (w 0x21d4514800c90eb 0x182c17a87b50fb6 0x12223dac2f705d6 0x28a409744898232) (w 0x27405184890f1a 0x27ec35c88070f6a 0x1844215842f0866 0xbd4666860d0c1e)) (q (w 0xbac30585b9149e 0x1bc2217c35505ee 0x10bc43887750962 0xd54209897905ee) (w 0x288c30e880a86ab 0x24007801310aa 0x10cc19983550a5e 0x1763f7897900ba))) (q (q (w 0xec429e43559a72 0x329c34b442f94ce 0xe0c13b80868913 0x2d941a68149028e) (w 0x3e4518849302de 0x1ae636b84928c3b 0x25343bac64902d9 0xfec249478d810a)) (q (w 0x17020b4c4dd02d2 0x288431347b58866 0x1fbe2af85c28fb7 0x189a405cc7d0c15) (w 0xac12d48718dfe 0x1394398402b84ba 0x21e632686e490eb 0xada3f1c7e31171))))) (q (q (q (q (w 0x109c288488381b6 0x25be0ef8d0492a3 0x97c2e184070a81 0x15560f785548a83) (w 0x29c5b6872704bd 0x2706363894c8e4f 0x16ec13185471239 0x2c74207491d8b82)) (q (w 0x28a604b840e9443 0x5023edc3cb0fb5 0x5060b6816f0206 0x28c6198832f1771) (w 0x21824dcc9b90ed5 0x12b435b4a3b94be 0x270439e4a4f8956 0x1a843918a3e8e7b))) (q (q (w 0x29860348836947f 0x12c428989951645 0x2a06635894c94cf 0xb044f74a9d86fe) (w 0x4d40f680190452 0x5bc09b834d017e 0x7b630888f6817f 0x26d2160c26312a9)) (q (w 0x2fc1a449ef9716 0xd26259898c817f 0x263608e81250dc5 0x2132565c9790e69) (w 0x21c42bb41ed83da 0x124468b87ba8aef 0x25543d94871950a 0x1b4c42d4aed92f2)))) (q (q (q (w 0x6dc2ca89d08da7 0x2c761428b5a93a3 0x1dbc42780fb14cd 0x45443e484f9086) (w 0x299e042840290fb 0x4ba5accaf3114d 0x1fdc12d8c6b84fe 0xc6413042a7854e)) (q (w 0x22743af889498fb 0x228e44b88a3113e 0x1592653c4b10e7d 0xfac036456586fe) (w 0x1d6454e875480db 0x2741098260999f 0x34e620986f099d7 0x11726a0c9791299))) (q (q (w 0x9b44354d4588ea 0xf4c28f4d4991ee 0x1f2a6a6cb7b1406 0xbdc61f4d4f93aa) (w 0x35460c68780987f 0x354e46784191849 0x27526aac0f902dd 0x18ac4284d5981f2)) (q (w 0x2d5c03488a69acb 0x2d940b587c496af 0x10026b3c6a91286 0x206c40e441d883a) (w 0x12c407d84909037 0x97410588de9ad3 0x35c630888a69adb 0x31cc58582171369)))))))))) (q (q (q (q (q (q (q (w 0x85e0538a230246 0x281215cc0030571 0x2e7a585cc690172 0x7545a44d738932) (w 0xbc403141d59772 0xd741af84109aeb 0x10441f2840e86bb 0xf96317884c86bf)) (q (w 0x1e745364d759aea 0x2cc40b741e583ca 0x29b660e80628f3b 0x214c0348d6500c5) (w 0x29b2031c6111aea 0x1eca031c06305e2 0xbc64a18d6702d6 0x2164433875f10b5))) (q (q (w 0x143a433c86310c2 0x159c2e14a6d895e 0xfe4564805c9acf 0x35d6049872e80bb) (w 0x213238cc52d0e31 0x1a41aa4d7784da 0x2d5e5ab897886ab 0x31a221cc0050871)) (q (w 0x18bc4a84c69801e 0x2ca63b38b2892a3 0x107a107c62b041d 0x1844472441f8c5e) (w 0x35e6316827291cb 0x2962506c7eb1419 0x1c7c1cf4a598ece 0x30a238fca7f073f)))) (q (q (q (w 0xd8c2174a7f8ece 0x70e0e18c7686c7 0x1552217c0db0941 0x3c58545558a46) (w 0x30a60538c669617 0x32a323c6310c8d 0x121443840cb86b2 0xd661ac844090e3)) (q (w 0x2c82220cccd142d 0x18c44e446338c66 0xb9e31582e68c63 0x24724e4ca111821) (w 0x25e41a5462d8c5a 0x197c350834b868e 0x85412e491d82de 0x285e0188d729423))) (q (q (w 0x2392107c5f9041d 0x18a460948e59a3a 0x1e564bc87948c53 0x10ba4d4c62f1351) (w 0x18bc370442f81a6 0x193e1b4864e8dc3 0x17723f9c11d0fe5 0x17e44e445dd8726)) (q (w 0x2c86042881c9393 0xf52608c37b0925 0x6043a64c1387d2 0x31de4fd85c298cf) (w 0x1032666c94116c5 0x1272483c907163e 0x18446b245d38ba6 0x317e3068c5e963f))))) (q (q (q (q (w 0x1f2a360c6c109b5 0x18441f24acd959a 0x1bc26bdcd311ae7 0x31343784d7d9a86) (w 0x12146a185129aff 0x49408e81b29b03 0x1dec07b88289b07 0x290652088c89b0b)) (q (w 0x8f243cc8791819 0x2d6a0f1c1e303e2 0x2aa5a7cb4f03f2 0x23226c3c0050016) (w 0x34c45ab8c239846 0x23dc6118b5896af 0x106c3984b59914e 0x362e08b81969b13))) (q (q (w 0x1d0a6c6c27712a9 0x24426c7c7c504ee 0x3dc5e34d9184ee 0x364e0388962978f) (w 0x1232635c28518d5 0x358c2d8448d86fe 0x2ec0c380268b63 0x11e426583f29b2b)) (q (w 0x219420c885687e7 0x359e1428d6688f3 0x1f1a656c1231959 0x180c31147c79952) (w 0x1762654c5930c07 0x17dc57f82b10c0e 0xac422b847b0a36 0x363c488445795fe)))) (q (q (q (w 0x156c1f9847e8bef 0x365e1a6886288ff 0x100a360c07b0d81 0xffa6ccc6270d8a) (w 0xdfc34d4d9b8796 0x25e462e89b88d37 0x25e42fb87b29373 0x2d7457d87908bef)) (q (w 0x23ac3af88e298bb 0x367645988f31186 0x2304454869b117d 0x14c40b4d9f918e) (w 0x24e649c897f081e 0x3722c1c5830a65 0x74429c4da18256 0x139417641d18706))) (q (q (w 0xbb658d86f1189e 0x15c21c1c5c71209 0xeda1ecc3d907c2 0x34da1f0c96707de) (w 0x34b2482c37913f6 0x20344254c4f866e 0x30066008830901b 0x140a696c4af0de1)) (q (w 0x29c1308b450066 0x34de1d684628a07 0x15626d1ca0514f5 0x1b1c2014da58df2) (w 0x25e45e68d989b4f 0x19ee33d8208979b 0x216c43183cb1799 0x10c1c086ac979b)))))) (q (q (q (q (q (w 0xe8c226844318fe 0x145c27d840307b2 0x1b141e58d9b0f5a 0x253436f86270dfe) (w 0x36665f687b28d5b 0x44c3b884bd1429 0x318412f4da990d2 0x36ae20d86f098c3)) (q (w 0x524271816709d1 0x137426b8493095a 0x2422274c447150a 0x18c41c49098a8e) (w 0x36be08f89d29b5b 0x36b2671c0a519c5 0x18c3b24db18c2e 0x28526d6cdad0ecb))) (q (q (w 0x232247ac8f50fca 0x18546404db3888e 0xe3c1dd887a9903 0xf522b4c56906da) (w 0xe3c56d8db58c2e 0xf521c7c00306da 0xc52b85c10b2e 0x1ba46c0875495b7)) (q (w 0x36de209894d0f1e 0x36dc66dccdb1039 0x185c00382c115b6 0xe3c2b582f705d6) (w 0x14ac6d6806312f2 0x15a21c7cc8103fa 0x32040fe838f0c2e 0x3234455438f8c22)))) (q (q (q (w 0x149c29088bb11aa 0x22ae68c88c88ad3 0x18c4bc874912a9 0x112a646cdad11ab) (w 0x76c682825f0416 0x18c646881d014a 0x1d643af875a8897 0x1eec3af87c2991b)) (q (w 0x25e469c47c38f82 0x13fc3b04d0580c6 0x19c46d68d05095e 0x1d52682c06312f2) (w 0x25e43388d0509fe 0x36da27fcdad00c6 0x25e427f861105ee 0x36d227fcdad00c6))) (q (q (w 0x13fc52b85bb07d2 0x112c1c78003103a 0xc463e82e4871f 0x2940ed8ce319ce) (w 0x32521c7c003071e 0x112e29582e503fa 0x25e42098c210de1 0x11ac3f644ff80c6)) (q (w 0x23cc44287f90452 0x246c62389550bfe 0x1c8c33886a90c02 0x1bc458d83df0c9a) (w 0x1f240be87a68fdb 0x231c442c8ed09ca 0xe3c6d687ed116e 0x1fb603189791636))))) (q (q (q (q (w 0x1fb43c486330f09 0x238a3f6cc211b5a 0x30843f688e70c66 0x1fb630a881d1b5a) (w 0xdf41ef84e10851 0x308454286f11636 0x1dcc3c38d410dae 0x1dec3bc877d0f02)) (q (w 0x2bc031897907f2 0x28fa057c5a5071e 0x177c439437d8c9a 0xeac1ef822904ce) (w 0x255449589e908d6 0x231458d8a150c36 0x25e4610837c8853 0x2c6a1becdad00c6))) (q (q (w 0xdf445b88c7110a 0x13fc3f680af1842 0x18541c7806312f2 0x2a1425584e8815f) (w 0x2cec32486d70dbe 0x23e446387ff0f92 0xdf645b88d9111a 0x235c47d864f1631)) (q (w 0x350436b84af150a 0x103c1bd83c506fa 0x295c39780630866 0xe3c0c080930866) (w 0x10a2235c0031b5a 0x18c4bc846b095e 0xdec52b83c506fa 0x6040498433081e)))) (q (q (q (w 0x22e21becdad071e 0x28341f483d50b1e 0xc3978a5706fa 0x2bc30a881d0126) (w 0xd321bec38f0866 0x19c43548dad04c6 0x11ae03189790853 0x295a036c06d14ad)) (q (w 0x1b4032861707aa 0xc0c3846b0176 0x2bc1c78093006e 0x1aa45b288f4806f) (w 0x104c03189790ce2 0x20746d6837d006e 0xdc5e484fe806f 0x24c01b89df071e))) (q (q (w 0x10a412f4037871e 0xdc0ed806312f2 0x349a01bc38f0126 0xbdc01b406d85d2) (w 0x185c6208ada815f 0x185c6ce437d8866 0x19c4354829b16ca 0x18c4bc87350e2a)) (q (w 0x36b41be881d055e 0xbd41758007071e 0x164456d42af806e 0xdf6219828f0f6a) (w 0x714178811f05c9 0xa8c67480c901e6 0x2ccc32186870df2 0x367447582bd0a2e))))))) (q (q (q (w 0x24cc338861b05a6 0x1c542b482670c4e 0x22cc47988e30e6a 0x25e44aa826d0ff2) (w 0x9b43c2861700c6 0xabc1be861512aa 0x25e417580070442 0xbd42fc8dad00c6)) (q (w 0xe3c01b80af103a 0x32630a8c8a815f 0xda057cc81015d 0x97a01bc0af187e) (w 0x24c01b81db0582 0x36b40318979071e 0x2f4c61f8006806f 0x2940ed8003006e))) (w 0x2940ed825f03ee 0x785d6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,9187442432839349821575),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(19,109412682498185),(21,8486322025807343861928),(27,963884132261617799),(46,5132066196709630052102306700738752),(47,72845455256518530608226440),(49,1581239),(52,139104932995265),(54,8412539553661620387993),(55,40047192331988312521137636160897663115),(67,1582191371073917348503010435743750),(95,29233222134318968871025431756740193178861325959178),(100,1859771),(101,2028471242300489109506482273075206),(102,916177787583101432530488442964),(134,118211795427475),(149,963870386419859607),(151,1026919683100868776),(160,1012721392766761445256419581966),(161,1012654900665982928595003260938),(165,222849155601896803509655912454),(174,102265051635847),(176,8120926288),(180,57496048109911269118111202800784588822),(181,157232243359766),(182,157232243359758),(183,157232243326990),(187,85222285762590),(205,80273610948643),(210,873790146729820294),(211,873792345753075846),(212,614076899472173896322188918918),(213,124804368777350),(215,14905419600110310195234),(216,873791246241448070),(217,873793445264703622),(218,873797843311214726),(225,8412526041763293757582),(232,13208332681419566800903),(233,727942899128487870845396770822),(234,579424854020289055635369484460),(241,623994626214580098034163835014),(242,8486439136440018600103),(243,1035927981128999046),(244,1035927981531652230),(246,1966192),(253,13355909257),(255,12886425777),(259,1342097980676988938),(260,1342130966025822218),(263,126456119214201),(267,8670902060383414247575),(268,1053944579064430763),(269,1053937981860438154),(270,1053944578930204810),(271,3837386676579804241942),(280,103915594293390),(284,1121528813870252205),(286,9298244509318174343337),(287,1000289707918863523600560095266),(293,576487143736950822),(313,1441222253865148433),(337,1378131176279400466),(338,1378164161628233746),(339,596756014607177867081553363110),(340,8966135550450710536373),(345,102266796662930),(346,1089973376620331187),(347,1089971177462849682),(348,1035945575932190859),(352,11879317569),(360,1135041812513849533),(371,111230473212143908065959984),(374,927827294810013784),(375,1085468127255666827),(386,1121521663084945561),(389,136352328237208),(391,136351657074840),(395,133055336538247),(409,626472924402976964624937893966),(410,139100905865373),(411,9298244509318174482601),(412,119310837670039),(414,194075681620033),(415,109412029908202684592807978),(420,4464503917490280275982),(421,175926223011888),(426,1139547611097399374),(427,12618662935181008764995),(428,2332724718724998253256490438705158),(429,29922832695026112912244742),(430,13893132430),(431,113813212414094),(433,8560329705974331482318),(434,14794739153262386675778),(435,12322934004626561294350),(437,203417369329699),(443,1085481322938507406),(449,9298280541962477576307),(450,12027664488512367419398),(451,12027736546106405347334),(452,12027736550504451858438),(456,1121523315238314134),(460,1040455773166362759),(461,963883583378350214),(462,1035941177416278150),(463,8486466158589753508040),(473,8412692695292820635790),(475,1121528813870252208),(476,1135044011537080521),(478,16108036313),(479,9150688575523980214422),(480,133606837706953),(481,8892371093803075444872),(490,128656552321162),(491,128656686538890),(492,1630361895557537869),(496,1121528813870227632),(498,16107651201),(505,72846340947973834647601346),(510,73148498557346151113310342),(511,1504246261309063182),(512,1504246261309030414),(513,1504245711217672206),(517,936862535235256395),(526,12322933991431280402446),(527,226506979254320),(534,70729872118832601561677962),(535,118761685672083),(539,8892357580805304238225),(540,8486470650642897944723),(542,1080978823225868465),(544,623997044361407791259610415304),(549,8597025012095827361942),(551,12470404365078758055954),(555,8966171580347039801491),(556,133055269994707),(557,117661972979858),(558,133055135768722),(559,133055269986450),(560,1117019163707097216),(561,16617236399593237087901235419493253126),(566,9335174030110903435477),(572,1080977173152145472),(573,8966158069548157690003),(575,5111783787408689523997073242390722),(580,170976138706966),(582,12618036865563303231567),(583,1540279456911474710),(584,1540279456911376406),(585,1540278906820018198),(591,118761685803158),(610,8412692696941886718105),(612,9187505488733100589209),(613,1026942225639678146),(619,1558296054712647754),(620,12765664863547799822362),(621,1558296054712582170),(622,1558295504352788506),(627,15052993575241854238749),(629,247616118703174372530829410332),(630,9335079443521531822237),(631,33853944681719847509622818),(632,139104396050625),(633,16913244316),(634,414379548592275504),(635,193522167308361),(636,106394770402106483938426967),(637,12765628834750780792858),(638,4362567711),(640,8120705072),(641,70730646882074903283318943),(642,316947410622438421332469669935),(643,1288131758478581782),(644,576504185093308433),(646,702641815480746077),(647,193522637176920),(648,193522637176912),(649,193522637144144),(652,1094503917571063974),(653,15705358563),(654,76171182131349388753494155),(655,16242262243),(663,76473745672688416541237442),(672,596757225156504630374375481510),(680,13208413748962376736809),(682,277330306866150144393750085666),(683,13282196222757367775272),(684,13282196226605859799080),(688,1121523315976626377),(689,1121523314097250473),(690,103367400792108542871592982),(692,203425893236837),(693,1117020816129196200),(694,9150666051479267508390),(699,576519582752784426),(703,130305752514731),(704,9150548929847785488473),(705,59485062437019639940397353020015870024),(709,32947139713123221101887532),(710,1639371844329504812),(717,85771571404816),(718,1135039063399415980),(719,1080994218401956011),(720,1135037413930541228),(721,70729798237272470224715911),(728,111230473491370933253636144),(731,130307833077937),(735,8892375592454766067885),(745,9039999095636198351046),(747,1089989321216409735),(750,8855477606205949075622),(752,9150666050926625734784),(753,1675405039931916340),(754,1139547611231748312),(756,4462655056206179551408873255616652),(760,1135043461982863540),(761,1117027414004367540),(762,1135041812513841332),(763,8855301933380122673182),(765,1693423836756484184),(769,626472924403067043765989015740),(770,8486466158039661699214),(781,8590467132),(782,2096693378458565422175678352261156432077299289422429413401),(786,12483526749),(787,3473536),(788,66528037625944),(790,8892393607397393727553),(792,508963937866752047),(793,66528037503041),(794,14351864145614343323654),(795,8486466158039661658246),(796,14499438098204019736582),(797,14647012050793696149510),(798,14315123789751604543522),(799,14942159955973048975366),(800,15089733908562725388294),(801,15089887040847405711394),(802,3449143),(803,508963937866752048),(804,3514655),(805,3547439),(806,3383424),(811,102265050619931),(812,3514649),(813,3547417),(814,1734183115005848895502),(815,3383583),(818,2914918868503522131982),(819,932341891634380959),(820,117660227412057),(821,136353804664921),(822,30225396227354094496661532),(823,14499591248083033849922),(824,3539072),(825,136905573990569),(826,3350823),(827,3186987),(829,1819512526527094794),(830,2029367053930761338894),(831,4722830383870988599310),(833,1294366),(835,3186995),(837,34456821063449881121734662),(838,74962293200719307437891782),(839,3383607),(841,106115355516952),(844,3547447),(845,886401642377635721902182555727),(846,3350845),(847,80273610948709),(850,105563586011200),(852,3547457),(853,3187015),(854,174243681686432774924282416076835116040206),(855,14647165200672710262850),(856,14942313105852063088706),(857,711649014735487006),(858,1035908187906162790),(859,15052993570294320398402),(860,1932092074401251350),(863,3023183),(864,227808473242741080244338507793),(865,68915892971990466314748043),(866,3481935),(867,3514703),(869,13208332681419566997542),(870,3187027),(872,3383639),(873,475403735097492709566803607574),(874,38689869393186286190911510),(875,3514711),(877,4722780864069048614938),(878,3416411),(879,3514715),(880,7584022607),(881,1080944184179867760),(883,7637740263871517638790),(884,3514721),(885,136351925338201),(887,3449191),(888,8590655568),(893,3416427),(895,3481963),(900,118761684885575),(901,1116972981198831736),(903,1117027414004408500),(904,96218677321870),(906,3416435),(907,3449203),(908,130304208887976),(911,8486466158589753491595),(912,1053922586415644778),(914,8929174493463661822102),(915,614088990243111152396971270282),(917,1288077325875011610),(918,64685206127272410331078795),(919,1085481323139809415),(920,8590688336),(921,4722762847470307696671),(922,3408000),(923,3440768),(924,1040450275608486038),(925,38689869442725882091987023),(926,38689574294820702671994959),(928,10552672604139849646127),(931,623996742093032377856596467912),(932,1080969473349263407),(936,623996742093032377856596476104),(942,131955220938833),(943,111829881547431942942285874),(946,12550856768),(947,14497276099),(949,104580717400739001540280346),(954,235847324745742),(959,113812741693515),(966,576504186167091226),(967,70373106638865),(970,73148646198845033249505318),(971,1540278906819895321),(974,86446092146665935989891086),(977,103371643597287042329468950),(978,15705006186),(982,4722848418613416312911),(983,963870386419859479),(986,1085497266461343889),(991,6973711525362110013470),(993,916146359717842765107347996702),(995,10604134430),(998,1288055334031802385),(1000,819735405792378934),(1002,102264380407942),(1004,864778550032515136),(1005,4722852930459380867114),(1006,132505983885488),(1008,927821796849270862),(1009,1753174),(1010,1117024663345430617),(1012,80273610948698),(1013,16175112400),(1015,1085494517749383337),(1017,8486470661088258408595),(1019,1085468127255675049),(1021,10551947485560401289245),(1022,7158160955549053804682),(1024,72846414748457629229113520),(1026,138550546104488),(1029,75264192533143952200892568),(1030,1053968769125081187),(1031,8486466157489234174016),(1032,72846193301955953345216706),(1033,827042477460455760500823244872),(1034,9150666051479267909830),(1035,69823436044572409723961478),(1036,1085463728873529489),(1037,93469628833838),(1038,1425454),(1041,4722830383871055749134),(1043,75264524642109967430238414),(1046,6973711533059362496566),(1063,73146874960098002966544439),(1075,916148777717380260561416618034),(1078,8633787858466026315806),(1079,16644530296),(1080,103369872903525593663594566),(1082,70374851739677),(1083,106115355582480),(1084,9150666037730405777500),(1085,1053956675907190982),(1086,824242854582894678),(1087,9298244509318241714380),(1088,616564870211096046638890344652),(1089,1089987120515678387),(1091,8892393607397393498177),(1092,1053939631262097546),(1093,136347495669789),(1095,9187573055923462799573),(1097,138548264124550),(1101,138552827387993),(1105,916148777717380260562356256818),(1109,12766281869340864757786),(1110,14315123807345938333762),(1114,1747458235386396716),(1118,64684246680382504472526987),(1126,1035926881885814886),(1127,1080981568514555993),(1128,1053941280395296874),(1130,1080964525547069487),(1133,614090803558139176332473483398),(1135,9187505475537081852076),(1138,1121528813870080169),(1142,576510785921212441),(1151,1504246261309063238),(1152,12322934004626561294410),(1153,968376736504135827),(1154,616566985757421332853243265200),(1155,71637267482341324170477710),(1156,1612416773058781282),(1157,2629919),(1158,2941231),(1159,1117019161626460249),(1160,70373106745392),(1161,1117024659184681049),(1162,238052857880624),(1163,4722659243235783917582),(1164,3449209),(1166,2398346971950243561486),(1167,623996742093032377854448730280),(1168,2031736),(1169,66528238829648),(1170,1585315452715278367),(1171,76473561164692741804105885),(1172,571996609764141094019411664918),(1173,70376865300568),(1174,623997044324487282064853745838),(1175,7158178974346951868550),(1176,9298244509318241558704),(1177,3481959),(1178,4722884455657577693222),(1179,74962256293719262832951494),(1180,69823436044572960352682178),(1181,8523422700980246069390),(1182,1053959970750283865),(1183,1630433364417462346),(1184,8412670175645416308881),(1185,3547423),(1186,1058448728514674830),(1187,11142297321521979711530),(1188,70376328011823),(1189,131951865233501),(1190,3506304),(1191,932341891634348167),(1192,193521630543889),(1193,193521630511121),(1194,8590467120),(1195,932354531118497878),(1196,968374535870169230),(1197,1504245711217238030),(1198,132506722082992),(1199,118211527385238),(1200,72846267160992591470190726),(1201,1288059732078305294),(1202,1139543211440201929),(1203,1121528814205984944),(1204,1044962122311065775),(1205,559606930624056423382736355374),(1206,38688024574639534078345233),(1207,1040445325121503367),(1208,963850593868234838),(1209,9297875165764312416302),(1210,7084265876919165763648),(1211,4722776354418281652238),(1212,1572993),(1213,86322065752154),(1214,864771402066083904),(1215,1040449725382910154),(1216,3481903),(1217,576510782163099662),(1218,4169256924873861939222),(1219,157783609884694),(1220,3449175),(1221,1657386792527921231),(1222,8855405529915917942896),(1223,247725469376651278),(1224,1040432131183337622),(1225,1117010367546597430),(1226,2892119),(1227,156546505472354227302322950545310788698118),(1228,7932924192900087103622),(1229,842260551895662682),(1230,788217356300238987),(1231,842269348257251467),(1232,14430003350),(1233,8634112159971199967296),(1234,932341340804694166),(1235,3383631),(1236,508955141706661902),(1237,623968932149957641990610403354),(1238,1085494517078286505),(1239,136351656714294),(1240,1035945575462789254),(1241,1044962120432017583),(1242,1040432130981970062),(1243,193521630511183),(1244,73148646090758643333464090),(1245,1925306),(1246,69520134529876093897367686),(1247,7932924206644854997131),(1248,2744448),(1249,842269899086766219),(1250,932347939015483531),(1251,1771099121151404851214),(1252,1135039062928728152),(1253,70370824765462),(1254,972895731307700371),(1255,206716307144729),(1256,9335169526511208628397),(1257,932332544376094855),(1258,70370824732686),(1259,16644964481),(1260,132505715417264),(1261,8855414550312466382990),(1262,131955691233424),(1263,1040445877024571527),(1264,968387730009702535),(1265,132502963200105),(1266,9298244509314483323049),(1267,864788446912544912),(1268,70376865202264),(1269,1135037413930401964),(1270,9298280542513307254996),(1271,8523413676186657964167),(1272,2170465435547780508135207559380998),(1273,13872528070710057959509),(1274,1058442130840871051),(1275,936862532081139847),(1276,8633913992245169733770),(1277,8892357580805304344770),(1278,13208332681418425950255),(1279,8855486620552029077654),(1280,58034896418086111723847830),(1281,1040449725315760270),(1282,114363102093451),(1283,118211594215559),(1284,936862535503962271),(1285,8855301946026721869968),(1286,9150670557827942711496),(1287,968391031765778567),(1288,1058448728581857422),(1289,136352328163480),(1290,8120893520),(1291,126458401448087),(1292,16309026880),(1293,15772155968),(1294,9187577558973267247304),(1295,571997214079711165617330774162),(1296,7674777888649905578151),(1297,113812541137055),(1298,8486326530506415587462),(1299,1094477526070509718),(1300,936862535235395729),(1301,117660227666009),(1302,38688983931454148384645149),(1303,4722776353871411855374),(1304,68915745429563624255717533),(1305,136349643145306),(1306,576511335945879578),(1307,532528),(1308,127007620407462),(1309,886434588447054839993682411584),(1310,138555109851225),(1312,104581381609634146332934236),(1313,226507516026928),(1314,1040449725517127830),(1315,963856092365529116),(1316,1085494518957400233),(1317,12322888959833657188366),(1318,8523220015904048996490),(1319,15052993573043837698114),(1320,70372435574806),(1321,69519064483545852848431127),(1322,12766281934769792712730),(1323,114363102478471),(1324,8486475169637500305608),(1325,193521630543951),(1326,64986920911189875035816070),(1327,13208413754460270772294),(1328,1121528811319902262),(1329,127008761110697),(1330,1121523315976364201),(1331,12322780866295170981919),(1332,1040455772629491847),(1333,1121530463808970968),(1334,1585337445699518551),(1335,72846414644858892733243558),(1336,500915750973232424705161973518060919259202),(1337,70729023428980979902242951),(1338,1040450275608510671),(1339,1121528814205984976),(1340,117112015798416),(1341,932332544376094859),(1342,9187573055923462774873),(1343,8597218685024632193230),(1344,576509136654090262),(1345,100953275899579284265820174),(1346,12618090910408166268998),(1347,7158129430352400441490),(1348,1666466560019808338),(1349,2068998919981883390543564107759622),(1350,945858186396508249),(1351,9150427321111833264248),(1352,901329760518984575619112189995),(1353,972895731106177177),(1354,1089989871509602502),(1355,1085494518957547718),(1356,1085494518957662409),(1357,1012658830855501810954313785354),(1358,4722830402015615115286),(1359,1040450275608289415),(1360,132506990485703),(1361,132506990485680),(1362,1085495067505336465),(1363,1504253408134668358),(1364,8296332496021207130562548075782162),(1365,1121529362552316105),(1366,118207567044679),(1367,1630361895557636173),(1368,13318999609771288756258),(1369,127008761258150),(1370,1040450275608019079),(1371,995410430440046736),(1372,133055337078985),(1373,1089998117913944265),(1374,118761684885527),(1375,127008962429102),(1376,8929061901822569136274),(1377,8929264565456209174663),(1378,827009236169709322316370542671),(1379,75264524556531677361733805),(1380,9187505488733838868674),(1381,3408064),(1382,1134993977180282895),(1383,576504186167091222),(1384,576524531696156754),(1385,842273746773524627),(1386,1612416766616059942),(1387,108208048433055081739894822),(1388,16980459626),(1390,7158160953350030549130),(1391,132506990280785),(1392,1085495067303846033),(1393,9187573052624927908041),(1394,1044962122311327951),(1395,1139543758846984371),(1396,15680250435441118732358),(1397,9335174029561080512725),(1398,105563719860254),(1399,112443752355270242096283730),(1400,846849518089030855946956030024),(1401,1504264403250921486),(1402,102265252978704),(1403,8855432564711244300430),(1404,74962256293718159898493070),(1405,1288077325875011598),(1406,819750800968704143),(1407,1094493471136735379),(1408,9298244509318241714379),(1409,9187564043225576104141),(1410,132506722107561),(1411,1134992874111492123),(1412,932341339932188702),(1413,932341340536184971),(1414,13208332681419164295238),(1415,1040455772629557383),(1416,1044962121035997319),(1417,133055471313042),(1418,131955220496465),(1419,1040449725315375251),(1421,8590688344),(1422,1085494515534741673),(1423,16980574337),(1424,95662813470735),(1425,12618090910408166268950),(1426,1135013221654552744),(1427,1121528813870399686),(1428,972895730300936330),(1429,972895730905047175),(1430,1116992773347287094),(1431,8412683685340961161351),(1432,963872585443115031),(1434,122407096840658888262115334),(1435,1639371844329545772),(1436,122105197422654854925770786),(1437,28723126303),(1438,15772074038),(1439,247718872306892822),(1440,1085463729074946190),(1441,932356186829086859),(1442,8486322025257252274310),(1443,16980033590),(1444,8633913992795529773222),(1445,9335106457972940046507),(1446,1085463728604979342),(1447,1040455770481967273),(1448,936862535235526815),(1449,8634008583232654786698),(1450,6899902026121131114550),(1451,1135035762783297611),(1452,12323560080301178339342),(1453,1040428282691272873),(1454,1288079523287638030),(1455,72544183212484780327747728),(1456,7933036814230610911367),(1457,968388282986668167),(1458,175929444278319),(1459,2064619),(1460,8486322008206566809616),(1461,873796744135131270),(1462,8634008580482332352650),(1463,8633913992245169840270),(1464,8486470663288824971407),(1465,8486470663288824971398),(1466,7158124910807975280774),(1467,87421577379930),(1468,8523413684433464967302),(1469,1040455773166624934),(1470,69823804979453883109982342),(1471,599232499111764944048062873734),(1472,968382784086392978),(1473,125908511481958),(1474,8412692696942356586638),(1475,9187577545776375971992),(1476,100954161428869262558674958),(1477,127008760782983),(1478,138548934336539),(1479,824246153117778006),(1480,963870386017198219),(1481,6752224487990373728342),(1482,9298244509316563935374),(1483,1121528813870399654),(1484,132502963167313),(1485,1040445877024710791),(1486,128657693171850),(1487,1035947225669755014),(1488,842269348727054478),(1489,1121528814205796553),(1490,927828394320977935),(1491,7600900817820719300686),(1492,111225898279992691517685777),(1493,9150454355355659206813),(1494,12617969311018801094687),(1495,7158178969948368552070),(1496,7600923336362504347663),(1497,19948973322278186973741062),(1498,8412584591307564245134),(1499,102266662387880),(1500,8412526042313250930856),(1501,56826413423925238221193362),(1502,864790096045736000),(1503,9298244509318241452204),(1504,864749957629435968),(1505,842260551761551502),(1506,8855473083357954695207),(1507,2914833287466688176153),(1509,8523413693231168536710),(1510,70730646913605591789731854),(1511,127008760971335),(1512,121510397894802),(1513,6862977020473640075402),(1514,532372856547274895651708911754),(1515,12550848566),(1516,1035907085978181711),(1517,16912711773),(1518,1121529363626123465),(1519,4722884455657577725994),(1520,1116978479696125980),(1521,136349643128921),(1522,70374851715098),(1523,102265051127899),(1524,8486322025807343861919),(1525,12322906976431257542726),(1526,576504185093275665),(1527,109416679050699346069438506),(1528,7932924197847889428614),(1529,968374537145409671),(1530,7932924197847889485967),(1531,968383331963191431),(1532,510083890325488161882828259462),(1533,8855473062466562695215),(1534,73146875099735434166681735),(1535,56826413423925238221193367),(1536,8634112154473641828406),(1537,6936818044362321772691),(1538,1040455770549117063),(1539,1044962120163614886),(1540,106394622638973023098503260),(1541,8892141388779454971934),(1542,106394622792125097779920988),(1543,1139547610761887925),(1544,1540340479806816278),(1545,130307833028746),(1546,73148498561853053369696456),(1547,1121523315976298665),(1548,7896161342680993431751),(1549,4746653366473609831164455358578822),(1550,16913465473),(1551,1117024664621293736),(1552,136353804386393),(1553,138554169221195),(1554,963883580156223566),(1555,10552375358860546007062),(1556,579425459516324614718828396678),(1557,7932942225441410891910),(1558,96768768655499),(1559,963857189796782110),(1560,106394770402106484475428992),(1561,128104850071694),(1562,532372856252041408883350126726),(1563,10552465453942837600278),(1564,579425459516324627911827079302),(1565,9298280541963685331113),(1566,842269899086880907),(1568,8892357563211104788625),(1569,1121528814205788361),(1570,596758131740044746872449204366),(1571,21475369020),(1572,13208386729564038815782),(1573,128106460790951),(1574,138552290705489),(1575,623994626214580122774450634929),(1576,8744810635517526139046),(1577,1288072927291629590),(1578,9298244509314483322985),(1579,16175112368),(1580,15705333939),(1581,8523413690482456576143),(1582,86444911419900391755866126),(1583,2072690),(1584,614091105974070521880817033358),(1585,1982578),(1586,1094475325906346131),(1587,102265252945936),(1588,96768768565387),(1589,8892357563211104788655),(1590,1135043460975173737),(1591,8597218666330316988586),(1592,1085481323139948679),(1593,58639654547857848767987850),(1594,1288072926217814033),(1595,72846340947968886174138544),(1596,76171514204273961841918163),(1597,15052993573043099418649),(1599,13355924648408021327914),(1601,1058442681200779430),(1602,936862535235281035),(1603,62871780364736984255660168),(1604,68915893012529460567990440),(1606,7505070978808051422927532427984912),(1607,12322785372643577421855),(1608,124806650757288),(1609,74962256293718160435437736),(1610,8412557571359201657000),(1611,1026919682631073959),(1612,113648177709826069249392756),(1613,1585337443686146125),(1614,1012654900665982928595003195398),(1615,235853834813520),(1616,18777373889420711876228171802628988962),(1617,963857191877664907),(1618,9187564045425672847533),(1619,684626314170916880),(1620,626472924402994984522079641788),(1621,1085481873164337325),(1622,968374535332282392),(1623,1540340479873966102),(1624,114363102224523),(1625,1040437628540108969),(1626,8671010152272834715817),(1627,136904432869548),(1628,2351232),(1629,1026919682631098536),(1630,8486430115490425069607),(1631,75264524642109965081100456),(1632,139098019938438),(1633,1035891143395270746),(1634,1085495067438227601),(1635,1396163716931960863),(1636,1950106471098531871),(1637,2072805),(1638,68916704772862491541774471),(1639,569517100915863111478911614992),(1640,1040445877024596103),(1641,1914089222441812010),(1642,932341891634380939),(1643,8523413693231168536719),(1644,846779546229489707),(1645,932345739991900206),(1646,623997044324487282614945054891),(1647,1292580925502439455),(1648,792729753094307879),(1650,117570471175457090184601610),(1651,1053956125546889354),(1652,891425031574052344718489354278),(1653,7637794315864481456267),(1654,1139543212648169648),(1655,70729798291311267438452874),(1656,1860035030454681622),(1657,1040455772025577647),(1658,6899870504772298784910),(1659,1010267275345448851108805279782),(1660,487304290122605574901487157182466651111458),(1661,96768164479022),(1662,30225396222850494869291036),(1663,138554572406865),(1664,8634008563437687357575),(1665,1121528813870096557),(1667,7932964730244871307328),(1668,4722884447410435317786),(1669,1121528812259319953),(1670,842269349196734606),(1671,15827824379233628250182),(1672,79170877661263),(1673,68915413320611903885770907),(1674,7600923328665922953231),(1675,963870381855465495),(1676,12765664862997775466522),(1677,9150638968851158327395),(1678,136905372786883),(1679,2072771),(1680,9335174030110903369933),(1681,104580717310647218387673119),(1682,8560329705974331457736),(1683,1026919682966642856),(1684,108203104088588605979025455),(1685,1053948423730757738),(1686,70376865062992),(1687,1288131758478581774),(1688,16913399937),(1689,927843788423290895),(1690,75264524642109967228846280),(1691,136128400686889749762659555718424179056646),(1693,1117005967486820430),(1694,837748698682482703),(1695,138555109343321),(1696,3506368),(1697,138552827641945),(1698,134706416476306),(1699,72846488427326089177825432),(1700,1135039060378001455),(1701,1035911484024758359),(1702,73148535450834849361936523),(1703,1134993976106074126),(1704,1035934026898915352),(1705,8855401038960740999249),(1706,1288077324264349710),(1707,1134986274088935439),(1708,576508583139811342),(1709,1022435325195247754),(1710,2064627),(1711,515043206896254624415253381260),(1712,1139543209829417080),(1713,138552290451537),(1714,16644522113),(1715,1121528812326477993),(1716,1540278906014588953),(1717,74962330121229603585056975),(1718,75264044855605821913292942),(1719,9150553451042148909206),(1720,13825957966),(1721,16980508801),(1722,1085481323139833991),(1723,1080966169512779823),(1724,1441218405574451217),(1725,1966209),(1726,1135024764043133008),(1727,1135020365459751000),(1728,12987642818569096061008),(1729,7932973750639742083210),(1730,819738701105192983),(1731,927828394523099279),(1732,70374918840337),(1733,7932964743439480709264),(1734,70376328011793),(1735,8855148803290908991518),(1736,576522879072960529),(1737,1288108112200589337),(1738,515043206896254627164032450700),(1739,11806970155048624799792),(1740,58034269089133679912075281),(1741,12322906976431257542670),(1742,916148777938759212642010529842),(1743,7261716727097430473952728799985743),(1744,4340955645010649875449451178524819),(1745,936862532618076299),(1746,15053083657681976754216),(1747,1932087675817869326),(1748,74961333780837253702615104),(1749,70374650404881),(1750,1499200),(1751,932345738851205255),(1752,15772082240),(1753,138546183331923)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574537,get4 s2574537 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574537 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1704620878f0e99 0x35dc4aa409392f2 0x36b440e806312f2 0x2c42057c037000e) (w 0x177455a40f38ab6 0x2c3c0f080031ab6 0x25e446786f083c3 0x3cc0f082f700c6)) (q (w 0x2c442a38646855f 0x1c40e8dad04da 0x277a136c0f303c2 0x1ec2178c26d0826) (w 0x197c17880710f3a 0x104c5cd8b650d42 0x20746d6803704da 0x3cc0f082f7000e))) (q (q (w 0x104c5cd87c484db 0x1e1446182af11da 0x18c4bc82f704da 0x3cc0f080371082) (w 0x7860028bfc81e7 0x24a136c02913ed 0x2b0417286131826 0x18c17582f503ca)) (q (w 0x146d687eb01e6 0x1c40e80370006 0x65a049c26d14ae 0x2cbc5b184c70146) (w 0x1fac0498b2b024a 0xcf4289409380c6 0x12a4564885f18ae 0x18c4bc80091656)))) (q (q (q (w 0x3ce049842b0826 0xdc17b8a2b0de1 0x25e4049841301e6 0x3ce46a809380c6) (w 0x24c05781250bad 0x2be04980ae83cb 0x2d843538413193d 0xdd446983d516ca)) (q (w 0x12a43098ccd0006 0x2bc5958125141e 0x18c4bc800903ca 0x103a057c0f30126) (w 0xe544ed8035016e 0x97c0038b2b024a 0x1e04980a503b6 0x36b400380af1039))) (q (q (w 0xd64fd868c800f 0x34aa049c0030b45 0x26f2057c9790c56 0x96a05bc003013e) (w 0x3ce0ed820b04fe 0xf440308cb100b5 0x282a02dc08d140a 0x7f42b640618372)) (q (w 0x9dc43141e58a7e 0x174c54c42af8eb6 0x2b8c43f83790762 0x223c53585e506f2) (w 0x347462b83e11592 0x32445cb42f18ab6 0x16e4510433d992e 0xdd61c98ae516f6))))) (q (q (q (q (w 0x2df457e802f165d 0xd7c1bc437d96f6 0xec62b38b04871f 0xe3a214c17f17b5) (w 0x11441c7c3931706 0x33d4561446b94ea 0x33cc5e5802d0062 0x29745e544ab83ba)) (q (w 0x151413080310426 0xce619c880a89d3 0x322227fc20f10a1 0x1afc5d4458f86a2) (w 0x68c63f87f48b23 0xbe45dc45a3833e 0xe4c67745d398ae 0x105c35b45dd96f6))) (q (q (w 0x31ec58d86f109c2 0x193e4a686e91936 0x137235fc26712a9 0x1b7c0a389cb018e) (w 0x12f431946f9929a 0x75c14285408ee7 0x17bc24145418abe 0x112407f81688ef3)) (q (w 0x1126245840082d3 0xd8a3bec6e10832 0x26423c3c2390ab6 0x164673479d858a) (w 0x327463d47eb8822 0x1fd62ad8cdc8fdb 0x83a439c1dd15a5 0x103a442c1db03ba)))) (q (q (q (w 0x22362e1825f1896 0xedc2ad84070a79 0x22ce038891c911f 0x2832462c0a71795) (w 0x1702467c36d0b26 0x7740f28cf3080e 0x1b1456f840091a7 0x79446988570c4e)) (q (w 0x33cc1bd81dd12f2 0x20246d8851f00e2 0x2f0420148d380c6 0xdec6d8886310ae) (w 0x2356031880919e6 0x2dec3d98d5510b1 0x250c36288d5014e 0xbdc3b886710c4e))) (q (q (w 0x1c40ee897911a6 0x18c4048db10a3e 0x36c40ee825318a2 0x1eca469c0631012) (w 0x19c44ac894318ea 0x1d3c20688571796 0x15b414585b911ab 0x16456080ed05d6)) (q (w 0x349c001800b00aa 0x298c469825f13f2 0x25a40ee885f12f2 0x18c4048db10a3e) (w 0x42c50948d38632 0x235e031821d0366 0xa2c2dc805111a9 0x79446b8c2d00b2)))))) (q (q (q (q (q (w 0x3b44b4885512f2 0x234c4c880310eca 0x7746d8851f19e6 0x1eca46ac0631012) (w 0x293403888f393aa 0x349c5de825f185a 0x77442f897905d6 0x234c531899101da)) (q (w 0x18c4048db10a3e 0x235c02a88d491eb 0x2644018876511ea 0x147c679885511a6) (w 0x1d9603188091b62 0x27c04d8d9910ad 0x1d3c07689b512f2 0x147c5a7856d0516))) (q (q (w 0x7743b2825b1b62 0x1eca469c0631012 0x46442c87710692 0x234c0da811d0216) (w 0x21a42b6827f177a 0x96c679837b10aa 0x147c4f78b4f03ba 0x1d944da80711b62)) (q (w 0x23ca08ec0631012 0x1c403189790232 0x164420e434981da 0x22c42b874f083b) (w 0x25ac1a4897d013e 0x25e4169811d0bf2 0xdec4b485470a62 0x36c428f89ef19e6)))) (q (q (q (w 0x96c13189b500e2 0x18c40481dd0eca 0x1ecc6ac8858823b 0x107442b80a716f6) (w 0x7943a782f70ee2 0x2ef4635827d10ca 0x98c08e8991058a 0x26d412d8b4f00e2)) (q (w 0x33cc2a3837b0eca 0x217c4bc851f12d2 0x18c6d8880903ba 0xd0a08ec0631432) (w 0x11142e743439a06 0x1c1431a86af053e 0x169c2c684ef0e06 0x104010822b03de))) (q (q (w 0x3124127824b074e 0x189c49986710c96 0x15dc1ee87350e2a 0x184c631422b8a2e) (w 0xd2630a8c62853f 0x18c144830f177d 0x111626983fe883b 0x2faa2c6c3931271)) (q (w 0x2a0c63a45919382 0x1464631461380f2 0x138427188ac8a33 0x1e2403487848e0b) (w 0x1d963c5862b0c5e 0x231a3c2c62b0a25 0x124c223877b0966 0x166c28744b38922))))) (q (q (q (q (w 0x34f44ea459b92a6 0x359403483e49013 0x2be31780ae87cb 0xf964bc83e510a5) (w 0x27c2317c68f0ca9 0x71c0e582a1053a 0x30720e3c2db05b2 0x1a3e1f281cb8c22)) (q (w 0x21564bc80691121 0x318a42fc6111121 0x1a446e80af038e 0x18540e3c9791af6) (w 0x72e42f81cb0c8a 0xf9403b816f0cc6 0x72e0e583e490bf 0x154c3ab8c8d0709))) (q (q (w 0x151c6748539198a 0x24b44748d290a2e 0x318c28f86f50d7a 0x24cc38a86350c82) (w 0x1a4405e86150536 0xb6c5dd831f0d2a 0x904031834f05f6 0x2bc1028201033e)) (q (w 0x21542fc89790b4a 0x4fc4538d7b183a 0x5bc0b580810492 0x18440e5866318a6) (w 0x26ba0e5c3e510be 0x9264bc806314c2 0x30744bc83030f15 0x72c07b8611069f)))) (q (q (q (w 0x72e1f28d7b0492 0xf9229ccb7102f1 0x182463b45538c2a 0x4c2508539097e) (w 0xbec15b888317fe 0x24b418d831318ae 0x90403185530a3e 0x1a43e583e50402)) (q (w 0x72c4bc8d7b0d1e 0x18d437a8ce88aa7 0x1c412681d104d2 0x2f40bc89811266) (w 0xb5c15b8bff0d2a 0x25e4031831305f6 0x73418d829b0bf2 0x147c49688e90a2e))) (q (q (w 0x1694102819f18c6 0x90410080af0492 0x6143b1885507ca 0x1a3c03481cb0f96) (w 0x18c2a987e31af6 0x2f61f2861512f2 0x25e20e8cb2512f1 0x1a640e345538eca)) (q (w 0x18546318b230db2 0x3ec42a83e51192 0x12146a182490aa6 0x1a3c03487cb0306) (w 0x71e4bc81cb1af6 0x2f4124c35312f1 0x31345ab86c0817b 0x56444985d7114e))))))) (q (q (q (q (q (q (w 0x185409f815702e2 0x1f8c0c28763063e 0x23240bf8bdb038e 0x72c3e583e50402) (w 0x25e46bd868f00d2 0xf9418081d0838f 0x1a3c4bc8d7b00d2 0x72c05e81c68397)) (q (w 0x251c4868d28817b 0x25e40318836838f 0x74617d88048397 0x25e41468291183a) (w 0x18ac6b089788523 0xa4614883538c22 0xbec15a43e59a62 0x18c4eb860d0c22))) (q (q (w 0xa461f2829112f2 0xb144bc806315cd 0xdec20542b58c1a 0x1614474821f0aea) (w 0x1ed437f83b70a8e 0x1d8c34a8433198a 0x21403b82d9114e 0x25e44c780f700e2)) (q (w 0x87e0e58c1d1a62 0x18541ea800b0565 0xdec631835f0822 0x18c2a385371a52) (w 0xb5c34a893312f2 0xaca1f2c29b039a 0x182c30a8ac90c0a 0xf1428b8c630bce)))) (q (q (q (w 0x24142c285750ae6 0x1bfc1f285bf0b7a 0x23a40e682d70d2a 0x20140df81cb00c6) (w 0x34c41ae82c50602 0x6143b1807b114e 0xc0c2a9821f0f96 0x25e414880af183a)) (q (w 0x1c415a80bd0536 0xa4662c892c843f 0x34c41208063043e 0x87e15a8979183a) (w 0x19f40e6829111d1 0x34c460e81cb043e 0x2f4120897900c6 0x201210fc2b50536))) (q (q (w 0xa5468587b50476 0x21403b88a70ec6 0xa464bc8c1d0f96 0xace4bc82fb1839) (w 0x1cc07881a1132d 0xb6c16b807380ea 0x1bcc3258699049e 0x318c0e38d2904d2)) (q (w 0x21540c185531aba 0x73411081850ec6 0x156c2b388e9100a 0x307405780bd0a8e) (w 0xacc4bc81cb11ba 0x3c65f780ae80eb 0xb6c16b826900e5 0x192c34c8947049e))))) (q (q (q (q (w 0x60c2a980f10e02 0x73428b876310aa 0x23a4110828d030a 0x147c180892d100a) (w 0x2f412080630b8e 0x30740e588dd015e 0x1ce03a82b312f2 0x1ce0398d5d18c5)) (q (w 0xdec1bc8a7d0921 0x1d60e285431472 0x1d8c18f87190f69 0x2cfc4538077027e) (w 0x214c07b8bc70cba 0x2f417d83030aa6 0x73403987cb043e 0x25e460e83010396))) (q (q (w 0x271c07b834e81e3 0x1f2c3b180770396 0x3c4131829500e6 0x3c60e58979039a) (w 0x1a644c48075198d 0x1f8c3d787010dfa 0x161417883030ae6 0x170c28a851f07c2)) (q (w 0xbec6278abf0b7a 0x18c2ad892d1a3a 0xa4432e407592f2 0x1d447480f1039a) (w 0x90405e80af183a 0x1f2c0e5855301ee 0xca442941c780e6 0x23a407881c712f2)))) (q (q (q (w 0x72c03987cb00ea 0x90405e80af183a 0x1cc099834e80e7 0x1d62ea851e80e7) (w 0x18c0de81b71755 0xd4c03940af80d2 0xdbc1da803480e7 0x1cc6b940358ad6)) (q (w 0x2d9c039c0731a62 0x74205ec97900d2 0x34c2078c9790602 0x2f603980bd0c1e) (w 0x2f4039860f1839 0x25e40348d7280e7 0x184442140bd963e 0x3c42e887868267))) (q (q (w 0xee44ec895f0c16 0x156c1f083b70876 0x199c5f4868f017a 0x9743e5818502ea) (w 0x207403182491af6 0x71e05e897900e6 0x154c07b898702dd 0x7140e3868f0606)) (q (w 0xa2412e807104b6 0x72c4bc8073103a 0x71e05e8d31017a 0x1cc40e820b10a5) (w 0x3c2039c1c7017a 0x1ce039868f017a 0x15c5a140bd9972 0x2f605e872a81e3)))))) (q (q (q (q (q (w 0x71e039807113a9 0x14f420785b9183d 0x1abc58685908397 0x81c5d986790702) (w 0x1cdc37783cb0aee 0x1cc28441d180e6 0x88603989d4843f 0x9263d98d8f15d9)) (q (w 0x5a2134c0730f19 0x28ec4324169828e 0xa5613f8c828523 0x17ca159c5d918c5) (w 0x171c28f42b58b8e 0xd3e2ea8c6285e3 0xada1a6c0730699 0x171c22e42b78b8e))) (q (q (w 0xed6039851286a7 0x17fa1f2c0730a1d 0x1cc300440b80e6 0x124603985fc88bb) (w 0x318a228c45118c5 0x171c22c445588aa 0x117e2e3845e88b3 0x16b2284c0730b5d)) (q (w 0x1cc288450f80e6 0x144e2e386188a23 0x318a28fc5c70be1 0xac463145438bce) (w 0x154e03989168563 0x27ca2b5c5c70e1d 0x171c4f645ad80e6 0x16fe0398b1a8b5f)))) (q (q (q (w 0x318a2e8c07314a1 0x1cc36d45d5944e 0x179e03987328bb3 0x19322f8c5c71529) (w 0x1cc49545f380e6 0x17fe03986708bfb 0x1cd2300c0730e6d 0x1cc4a6460580e6)) (q (w 0x185603986268c1b 0x272a30cc0730f59 0x171c55d462780e6 0x19362e38ac28c57) (w 0x2ae21dcc5c70771 0x2bfc631465d8b8e 0x19f62e38bdc8ce3 0x2aaa347c0730e75))) (q (q (w 0xf0463146918b8e 0x1a562e38b7e8783 0x1bc2357c5c71581 0x171c22046c180e6) (w 0xb462e382d08883 0x24d236dc0731251 0x1cc56846f180e6 0x1bd603987308de7)) (q (w 0x244237ec073145d 0x1cc5ef470180e6 0x92e039824a8e1f 0x17ea398c0731459) (w 0x1cc41145fb80e6 0x1cd60398ace8e67 0x9ca39bc07317c9 0x1cc36a427380e6))))) (q (q (q (q (w 0x1cee039896c8dab 0x13e23b2c07317d9 0x1cc28244f980e6 0x1e360398c088a0b) (w 0x23b23d6c0731819 0x1cc64c47b580e6 0x215603989769047 0xefa42fc5c71ad5)) (q (w 0x1cc61843bf8b8e 0xd5e2e3835691a7 0x1e3a46ac07313d1 0x171c3ca478f80e6) (w 0x178603985e08f2b 0x1c9218bc5c7062d 0x171c2eb47258b8e 0xff62e383fc8baf))) (q (q (w 0x318a230c07308c1 0x1cc33f42a98552 0x235e0398a348cff 0x326a476c5c718f1) (w 0x1cc48a48f380e6 0x23e60398d0891eb 0x318a47dc5c71829 0x171c2fa45e58bca)) (q (w 0x1cc2e3884e8beb 0x2fe03980be909f 0x1872482c0731539 0x1cc4c1461d80e6) (w 0x15de0398576921b 0x1cf23edc0730fb5 0x1cc536473d80e6 0x24560398a809223)))) (q (q (q (w 0x360248bc073199d 0x171c433491b80e6 0x228e2e388a290cf 0x353a494c0731af9) (w 0x171c589492b80e6 0x24e60398d7e926b 0x35124a6c5c71a99 0x11ec63149558b8e)) (q (w 0x25ae2e38d9c88f7 0x26e2176c07305d9 0x1cc43c496d8b8e 0x25de0398d9090f3) (w 0x363230dc0730c35 0x115c631497980e6 0x16c603985b088af 0xb024c1c0731b2d))) (q (q (w 0x1cc35f42c180e6 0x11fe2e3847e8d7f 0x1ab24a4c0731291 0x1cc6c446ad80e6) (w 0x15a62e38568930f 0x782327c0730c9d 0x171c25541e18b8e 0x11ae2358c628957)) (q (w 0x36aa2e3c5c71105 0x3194631488380e6 0x1be603986f8932f 0x34b243ac07310e9) (w 0x1cc11549af80e6 0x164603985908457 0x166a4dcc0731381 0x1cc404459b80e6)))))))) (q (q (q (q (q (q (q (w 0x2026053893a80e7 0x2e024dec6450c01 0x4840028cf50066 0x6dc4f249c18142) (w 0xee4053843a938f 0x16f420e83ef1ada 0x60c0c28c570b86 0x31ba20ec6170512)) (q (w 0x18c2ad88df0416 0x1e324e5c28918ae 0x2f6c39385f30dca 0x60c1a4841d1396) (w 0x30f430b817f030a 0x30d220ec6110512 0x288c05389a5016e 0x2f6c43c47279382))) (q (q (w 0x184420e80630e4e 0x1bd23c6c18302fe 0x272e3ae887997b6 0xd24178878d10be) (w 0x107430b817f030a 0x5fc43c478d8c22 0x107430881850eba 0x2e0c17d86c2883b)) (q (w 0x46c298830116ea 0x288c05389a50e4e 0x18c4e0878d083a 0x1b0e3088892883b) (w 0x1c9e0ab89c102b2 0x1b74302441d883a 0x1b0e4e086c28f1b 0x1d8a4e0c6170f49)))) (q (q (q (w 0x256e4538c2312b6 0x1c44eac60d0d8e 0x18442b7811b02f2 0x46c0bc8095134a) (w 0x1b0e36189c10e4e 0x21aa4e0cbf10fa1 0x98c20e86110e02 0x2f5a20ec6c3187a)) (q (w 0x26fe3618727137e 0xa6c4df89bd05b9 0x71420e8321063e 0x26c4cf80ed04c2) (w 0x107639386c30426 0x1b0e141827d0019 0x2672393c4130a21 0x16433349bf829e))) (q (q (w 0x199e0538a030dce 0xb6a4ebc2c11859 0x267407689bd937a 0x71451b826318d2) (w 0x46c1cc87d513ae 0x145c669499d883a 0x227444f89d78c2a 0x1f6c661857293b7)) (q (w 0x231a2b9c6150dfe 0x16142b949df895e 0x8042be89db0402 0x23ec52c49e58b0a) (w 0x15f44f287a491f7 0x27962be89e51096 0x15f4478857d15b1 0x27b6071816293d3))))) (q (q (q (q (w 0x27be5cb82510fe9 0x1f6e41f87db1085 0x27ce4f482010b0a 0x1b02074c0e902c5) (w 0x365446949f78952 0x16fa072c16301ca 0x1b7c5204a058952 0x662505cbdb0c1a)) (q (w 0x28145058a931abe 0x1844072835317b6 0x234a072c60d0dd2 0x39417c80270176) (w 0x16d438c860d0dd2 0x2de429f8bcb0abe 0x2794178892d03c6 0x12c02a800b0006))) (q (q (w 0x1684109831500a2 0x16744f583ef06e6 0x8cc2be89f30c22 0x29241748718804f) (w 0x16744f282f1004e 0x8cc2be89f30c22 0x16d405d82ec81cb 0x292401c8d251842)) (q (w 0x30ac0c940bb85e2 0x12c07280630176 0x1c6417583ef00a2 0x27ac1b680271492) (w 0x27cc11986110b3a 0x15f417889e50006 0x39637488d28177 0x1c6405d82cb02c5)))) (q (q (q (w 0x16842ce80271492 0x12c4f98611062a 0x15f4178823300aa 0x95c5e5402793ca) (w 0x18446118d708177 0x161430a86ff0aea 0x9c10e89e90402 0x27ca013c2330afa)) (q (w 0x1852013c0270692 0xdec460895715d2 0x1e7c5ae87c08327 0x21b448687a093cb) (w 0x24cc4f285330a2e 0x27b42ff86151286 0xfd42d08d670e32 0xc740d3807106f6))) (q (q (w 0x12140c980a7062a 0x151c1b68a571362 0x86c2068253177e 0x10ac658821d0692) (w 0x14b41b983e91022 0x9c11989eb06d2 0x7f401a41938afa 0x2efc1b4852d0326)) (q (w 0x86c1f4840d04a6 0x9c4f5842b1962 0x317201ac2330afa 0x5bc3cd80ed1322) (w 0x12bc542419396ba 0x64c33189891172 0x345a0c9c3490f96 0x23220fec0ed1322)))))) (q (q (q (q (q (w 0x21bc38c89ed0326 0xd42ee89ef047a 0xc5418c80a705e2 0x94c0d3831d0692) (w 0x87410d837b00e2 0x32c4408840d14ae 0xda421583e907ea 0x14b42d089eb06e6)) (q (w 0xd601382330afa 0x12bc48889951509 0x64e428879309ca 0xd54264884f103d) (w 0x210407488430326 0xfe450181dd143e 0x164c30f862118be 0x241c02580550016))) (q (q (w 0xdec209800f0a5a 0x30b42bf80510822 0x8740138cb10b6e 0x8cc01a86110432) (w 0x1bc43cf41938afa 0x21220d3c8750f42 0x4d21b4c84b0de2 0xb6c25e83f58c5e)) (q (w 0x132647788310f06 0x1e0448783f505b5 0x3b426486f1105e 0x11f423b80e70942) (w 0x3a40b181d501be 0x2304378895681bf 0x121402e80df034e 0x30b40e281930c6e)))) (q (q (q (w 0x16cc2db837b09e2 0x32c420889070826 0x3c02a804b00a2 0x87410c857f0006) (w 0x317c310861f0b26 0x15f429680350c22 0x2d2a01ac0270466 0xd42cf859d07de)) (q (w 0xd62be8233004e 0x183202ac5491891 0x34a440f40df8dae 0x1bbc073c84b1092) (w 0x201c62f860f0c02 0x8ac4eb41938c22 0x1534080829d13e2 0x212440f875f039a))) (q (q (w 0x64c42587d3109a 0x1c5c2b48357100e 0x123c54280230c02 0x111c307860d0dae) (w 0x21042548c5f0266 0x3c45b641938c22 0x2eb441f87b1134a 0xdec424881f0d1e)) (q (w 0x111c24780ed150a 0x4cc30686d70326 0x1844420860f0952 0x9dc1a640f198be) (w 0x3e43e180950eb2 0x27e4172829b0f02 0x3b4357800b0c1e 0x1f0a07cc61118be))))) (q (q (q (q (w 0x227c3c1861d134a 0x183c07c85170d1e 0x68c30886af01ae 0x3b4172829b0b9e) (w 0x35e62f8447091e 0x219c06b8949100d 0xbdc172829b12d6 0x123c07680f100c6)) (q (w 0x1b5c38b86a906ae 0x183430085ff0c92 0x184442084470952 0xbc41de853f0266) (w 0x328206bc60f18be 0x166449340f18846 0x201c4a4884c81f3 0xc8426f862318a2))) (q (q (w 0x28dc30d85bf04c6 0x1844303860f0952 0x2f9c07c8bb68327 0xde42df830105f6) (w 0x12a4423883d1072 0x64c30384bf0986 0x35e308813301ae 0x20fa07cc6250b7d)) (q (w 0x20ca0c9c84d0dc2 0x2d1c41b41a78dc2 0x87606f8b228433 0x5240b680411a31) (w 0x16fc1d187050c6a 0x87407f8105142a 0x8ce30686df0c92 0x1bd21abc6e50769)))) (q (q (q (w 0x104c36043ef8c4a 0x1654254860307eb 0x132632e88fa88fb 0x212c421873d1091) (w 0x104c1fc84c90fc6 0x259c13f8cbe8993 0x39c40e44f1836e 0x16ec377827f0a8e)) (q (w 0x13c426486010b82 0x17ac178847d06aa 0xb4c30886230c1e 0x11f61a0859518be) (w 0x18445d1883d09d9 0x132623e8595037e 0x132420984df0de9 0x137c2df447d88fa))) (q (q (w 0x12a42b586230993 0x11f41a08595037a 0x15365508a968a5b 0x15340df8d1f09d9) (w 0x15362ca860f05e2 0x20fc31684130b21 0x210c53a88391096 0x104c33589228ad7)) (q (w 0x2bc30888390c5a 0x1534311847d0bb6 0x15f624285950682 0x1f8c24e837b0ad5) (w 0x2bc30786110afa 0xad423a85db0a5a 0x1534311847d037a 0x184442885950682))))))) (q (q (q (q (q (q (w 0x140441c434188fa 0xd044e8826310a2 0x2be23e8611015e 0x317a1a0c0770e65) (w 0x1f7431140af815e 0x6fc0de82b506f2 0x1ec215ac5951546 0x1e4c42186690e62)) (q (w 0xad223ec8510fc6 0x127c250862308e6 0x60c09c847d077e 0x184462f830d027a) (w 0xb4c034833b051a 0x2bc2ca81b7037a 0x170420983ee856b 0x26bc44587a68677))) (q (q (w 0x7fc19d43bf8dea 0xad430880af0b2a 0x7fe1068cd4815f 0xaa106c26719f1) (w 0x2f32015c1b70416 0x2bc20dbc8571a2a 0x1aa45b242b5888e 0x70a19dc9b70dda)) (q (w 0x11c422c43ef9866 0xdc42958d2488fb 0x1bd46a985be86e3 0x69e0d38824893b) (w 0x127e07d821d1191 0xbc222cc47308b1 0x2514178452d842a 0x14a629483708a9b)))) (q (q (q (w 0x15ae05081df04c1 0x15f620983b70eb9 0x9fc53582cd0679 0x2f6c24e457f850a) (w 0x16662238796893b 0x1f822cec8c515f1 0x266c68c87210796 0x167e3c6813f02ae)) (q (w 0x1686547839716d9 0x111c24988f50db1 0x3b45b688c706f6 0x1b4a249c5a102f2) (w 0x28241e28a3717b6 0x98c14c817d0172 0x156c24988688b43 0x55c0bc80ed0b42))) (q (q (w 0x2dd413181f906f6 0x33ac12f853f0a8a 0xbc453480a71446 0x202c254891483f3) (w 0x1ae4306449383ae 0x5e407684928b43 0xdec05381571786 0x4e45c844938a76)) (q (w 0x21bc24986e7133e 0x7e60fc82f114d2 0x30f42dc80b900c1 0x14ac1f78ce716a2) (w 0x29c17881f90a7a 0x21cc5d741f98c2e 0xdc4da8ceb15ba 0xfbe0538a2303ba))))) (q (q (q (q (w 0x2db41bd80df0965 0x185c07685f91786 0x29c0ab81790016 0x37e1f787e303f2) (w 0x124e4b7852d14d1 0xf44202853b10fd 0xbc414c806f0396 0x2e4430b818102f6)) (q (w 0x30f44cf81590e22 0x124c3738baf19d6 0x288c0fc85f901be 0x1be1f787e3014e) (w 0x37e4cf81831721 0x1fac1bd8d431229 0x185c0768bc30fc6 0x124c373815702f2))) (q (q (w 0x29c03783ef01be 0x9741a8831e83f3 0x55c0bc8b6b03f2 0x1bc06f84930dce) (w 0x1be51180a707de 0x240ef84e919e9 0x5e20fcc61705e2 0x300c09643ef8b3e)) (q (w 0x325c12883ef02e2 0x1f8c06f85291796 0xbc40c1828100c6 0x1bc1a8861703f2) (w 0x1d7449441718c22 0x7e60378183030a 0x1ca422e86d5118d 0x2efc2a380e517b6)))) (q (q (q (w 0x174c0bf81851842 0xfbc07681f90fea 0x284412e81d703be 0x1844037817104be) (w 0x37e03187e301be 0x2ee416280bb063d 0x5cc30b82f1047a 0xa2462b80a100de)) (q (w 0x322465a83368177 0x2ee1448c570176 0x32d40eb82f10b39 0xdc20b8c0a10602) (w 0x1bc0b88bb91922 0x37c1a883290176 0x185c17840bb8c22 0x5cc162831e82e3))) (q (q (w 0x2f2c0eb8257192e 0x2ec05081710a52 0x2ee308806f01be 0x184403781711795) (w 0xaac4b940df8142 0x28430b859f063e 0x5c63f182570136 0xc840b9c61b10d5)) (q (w 0x14a464b817103f3 0x184403780df03ae 0x26f43e840df8176 0x2f0c1854171838a) (w 0x1f8c1f780ed02e2 0x13e20b8c1df0c2e 0x2e440c085f30dca 0x5c63f18171133e)))))) (q (q (q (q (q (w 0x8f65e1810f1125 0x8f46108bcf1229 0x84c30b82f10fc6 0xf2c463423d84c2) (w 0x260c28088ab114e 0x1b740bc813f12da 0xa062ff86a90c0a 0x1f8c14080ed0479)) (q (w 0x5c412f82630c2e 0x184405d80df00de 0x6040be849c82e3 0x1bc12f8b970532) (w 0xfba11ec2f1182e 0x20da140c1df133e 0x209c1c1430b85b6 0x191418543519a6a))) (q (q (w 0xa0407681c50c02 0x185c03787e3047a 0x37c05d861102e2 0x7742a684aa8177) (w 0x184403780df0176 0x104c37a406f903a 0x37e09281e08177 0x3c437a41718bc2)) (q (w 0x8f609285d681e3 0x6fc0dd8ccb1009 0x9bc1a041bb8382 0x7060318d8a837f) (w 0x354584878f1039 0x9be03187b30e86 0x1ec4140c45f0691 0xb8c4a6430b81aa)))) (q (q (q (w 0xdc60468341943a 0xd021f7c7730f91 0x1f141f7837104de 0x11d40318cad0f66) (w 0x2cac359836f08a2 0x9be185849701aa 0x32121a0c1c10615 0x1acc24d83410866)) (q (w 0x35418584971656 0xd4c3e3426f84de 0x1042137c0d504de 0x11aa185c0ed038e) (w 0xd06298894d1472 0x10cc40e89491319 0x18c4be840f16ea 0x35424b8b2b06c2))) (q (q (w 0x70413780ed038e 0x21344a4883886a7 0x11d450e846086e3 0x250421984310682) (w 0x125c5958361081e 0xd4c0e0808d05c6 0x195c313408d8376 0x2624610848e8383)) (q (w 0x1c01b88410c02 0x35421f80ed0252 0xbdc2c04129811a 0x10fc3008989091e) (w 0xd840da81b30362 0x3b4094811510fa 0x98208ac08d01aa 0x454029805905c6))))) (q (q (q (q (w 0x1b7426e88428253 0xd0628386570cc2 0xc843a6873b1071 0x20741a08163030e) (w 0xf1402680570252 0x328c031843f01da 0x116c23b8bd104de 0x35404681150502)) (q (w 0x1ce039881c8253 0x4a40e081871686 0x45465180ed0502 0x23606a826f011a) (w 0x210208aca631925 0x10fc07682810b42 0x4a624d80d506f6 0x26bc434408d811a))) (q (q (w 0x104414f83d48383 0x4c401480310006 0x116c1b9845f011a 0x183c5b3402981aa) (w 0x9be0e3840e8263 0x9821a0c6170fa9 0x1fac5a243538fd6 0xf54185868287df)) (q (w 0x125c24d85f106e6 0x49a185c1310052 0x35418580030272 0x10161a4830b811a) (w 0x2072137c0ed04dd 0x19240388c2707de 0xfbe001860d0442 0xe3c1dd834f15c9)))) (q (q (q (w 0x25041f78531013e 0x1cc0dd845106c2 0x3b4202826f1282 0xc2c22886830262) (w 0x2341b080290936 0x1c467340738376 0x4c424d80ed0442 0xa601480730d06)) (q (w 0x214a039c61b1071 0x48c140808d98be 0x48c22f802901aa 0xd5a137c02901aa) (w 0x1e3c00a42818da2 0xa062098280802b 0x4b4610826d091e 0x35421f80ed0fc6))) (q (q (w 0x58c5f0430b84de 0x14441908be309ca 0x1a843728c47076a 0xf5402b804d0be6) (w 0x27ec215847708e6 0xd3e0dd83610826 0x28a440e80530029 0xd3c00acb51081e)) (q (w 0xc2c24d812101aa 0x58c43c40538052 0xc1c02b804d0592 0x11d4239867307aa) (w 0x104c4fd842b08ee 0x125c24d8355002a 0x3541b083f90242 0x6ec029826f0052))))))))) (q (q (q (q (q (q (q (q (w 0x28c0188b52802b 0x35400a812d1722 0x21aa00ac26f0052 0x103c2098da906aa) (w 0xfe44ba84970936 0x13600a802901aa 0x12c43cb828104d9 0x208402687e3025a)) (q (w 0x35421f80150ee2 0x117c14f401584de 0x14e00a804d81aa 0xf4c02981210681) (w 0x5601480d5002a 0x1ad440e81cd1309 0x341c40b86e70fa2 0x3541b080ed0dc6))) (q (q (w 0x125c014812104de 0x9b607682da80a7 0x7345e28b6510c1 0x2524419428184da) (w 0x180432282811042 0x2072140c5f30d42 0x9bc140834f968a 0xa4029809d0242)) (q (w 0xeec21e86668503 0x163403a8ae516fa 0x9bc06a83610502 0x16401484970242) (w 0x5402983d307a2 0x6ec23883b280a7 0x14c5c883d480eb 0xdcc22d428184de)))) (q (q (q (w 0x11d450e830a86af 0x117c22d851906de 0xc41ab828100ea 0x14c096802f0146) (w 0x9bc01480d5002a 0xd5c02683d4802b 0xbe13780d51722 0x20a43c884e512a1)) (q (w 0x103a026c8330e96 0x126c01481750176 0x17c462f817f17b6 0x5401784970936) (w 0xadc18f40538052 0x1a417d8b870a26 0xa0626b8a3280eb 0x1b045f184e517c1))) (q (q (w 0x103c20980750502 0x5fc5af860d0dbe 0x27402b8059030a 0xdcc23a845107aa) (w 0x9bc06a843f00a6 0x125c0148015078a 0xd0200ac02f0936 0xbc090801507a6)) (q (w 0x5609c802901aa 0x5409481750821 0x73437840158052 0xa63e886b50e42) (w 0x6ec24c84c10765 0xa7c28d82b2805f 0x15e51e845c80a7 0x20da03ac28d1955))))) (q (q (q (q (w 0xde206ac78b093e 0x6ec4b041298376 0x9be0dd84c48273 0x42140c1bb126d) (w 0x6ec00640118376 0xa360dd8ac8801b 0x13b2159c1bb0995 0x6ec597430b8376)) (q (w 0xd5e0dd893a8683 0x2e12097c1bb025d 0x6ec4fd43618376 0xece0dd8bb486f3) (w 0x32221ddc1bb1929 0x6ec68943d38376 0x10160dd8cba87df 0xc12208c1bb1889))) (q (q (w 0x6ec21b43058376 0x70e0dd81c28863 0x220221bc1bb11bd 0x6ec518443d8376) (w 0x116e0dd8d2688a3 0x752235c1bb1281 0x6ec64b41d58376 0xa9e0dd82a688e7)) (q (w 0xfca02ec1bb00b9 0x6ec63543f38376 0x11de0dd847e88eb 0xcf21bec1bb06f9) (w 0x6ec2c7433d8376 0x124e0dd8c6088ff 0x2022036c1bb00d9 0x6ec36144978376)))) (q (q (q (w 0x6ee0dd857e8933 0x4da24ec9c7123d 0x127e1ef81351a6e 0x130644886111075) (w 0x25fc2e083e904dd 0x5439c426f8b1a 0x132e14684c594ea 0x24cc30a44d79606)) (q (w 0x13a6052834089bb 0x25fa188c13d0621 0x3062159c4c50566 0x5240b64495892a) (w 0x3bc0a144ed80fe 0x51c54d40ef8982 0x13b4077816b0442 0x1f5c42e87710c9e))) (q (q (w 0x13042ff89430f66 0x15bc4d1857681df 0x14664b688588287 0x173c1bd843f0945) (w 0x242c1a644a38a66 0x1054288452982da 0x23e04781788a57 0x14b6090811b1125)) (q (w 0x1f843598b751641 0x10cc5b1454d80e2 0x32e065848e8adf 0x17cc3728cff0769) (w 0x139426080f08aff 0x3c613882750cda 0xdec1c985e70fc5 0x140be8bf88b03)))))) (q (q (q (q (q (w 0x163608c814d0016 0x1afc13282bd0c85 0x28dc32785d10c36 0x10c672458f8982) (w 0x2a2a2cec4c104d2 0x12b401e81470042 0x87411086270b42 0xb622cfc4c1088e)) (q (w 0x15c41138bb30206 0x145c2e484d50aee 0x180432286050df6 0x135626081470292) (w 0x20722d9c4471085 0x1b2c3f8441d883a 0x22ba0d1c19d0346 0x106c65345b79a96))) (q (q (w 0x1e122ddc9291272 0x12c41da45d3895e 0x1c122f3c41b0bbb 0x192420b84ed19ca) (w 0x130430686c10b7e 0x1c141d285908c07 0xb62303c4c10a16 0x252c1f244898912)) (q (w 0x187e0c6875c8c3b 0x217a310c3931029 0x3502316c4c5098e 0x23aa317cc8f0d8e) (w 0x17cc37246578a2e 0x199e0ee89968cbb 0x192c1908cd9049d 0x31fa334c5ff0c36)))) (q (q (q (w 0x27c2339c3cb1522 0x130431d46b98982 0x626080008c77 0x190231fc4c10c7d) (w 0x130453846418982 0x13ae26084ea8d7f 0x1ac21b2c4c106c9 0x130445646b18982)) (q (w 0x1ade26086b68d87 0x18d2337c4c10cdd 0x130431c46358982 0x1b2e2608aa88c73) (w 0x2eca369c4c11669 0x130467246d58982 0x162e260858a8db3 0x52a273c4c109cd))) (q (q (w 0x1304345414b8982 0x1b8e2608c7a8d17 0x502231c4c108c5 0x130405f41418982) (w 0x1c662608a4e817f 0x1ab2043c4c1010d 0x130432746ad8982 0x8ae260822a8c9f)) (q (w 0x1c120e8c4c103a1 0x13043f647058982 0x8ce26082328e63 0x17224fc4c1093d) (w 0x29cc5a4405d80d2 0x6a603181a88983 0x29120f1c1e303d1 0x20720f4c4c5126a))))) (q (q (q (q (w 0x98c38041e183c2 0x1cee08385a08e73 0x1d322bac57511c1 0x207430686490f9a) (w 0x1dce15082dc8e87 0x105c16182290aa9 0x17f446a84fd146e 0x18d43614555935e)) (q (w 0xb642d682a10bfb 0x1e0e4dc8b588b5b 0x1b523c2caad0801 0xf2c63f8571044e) (w 0x137626e8c488f1b 0x26e447f86171845 0x214c45c837f0836 0x1e5e55387188c2f))) (q (q (w 0x406080848b0d96 0x102e20585c905b1 0x1e7e0ee828b14dd 0x70a3d0c0911699) (w 0xd023d3c25f03ee 0x138c2314341824a 0xf941da83ad0032 0x19643748137026a)) (q (w 0xb64244803d0d2e 0x127a16cc0f7131e 0xf941da80190292 0x1ba409b816b12c6) (w 0x6607b86590c92 0x52427185c90bb1 0x1a1c31a8365054a 0x11bc07086510ca6)))) (q (q (q (w 0x4d41d7801b0182 0x1a2a00dc2bf026e 0x7c27183ab0b5a 0x258c1f283b50292) (w 0x196c32f86ed02d6 0xb6c15f801b0caa 0x1ca434b89cf08ba 0x12f407b82d90032)) (q (w 0x30623e80dc8037 0x275a070ccc11125 0x369c30641358456 0x4c070413786fe) (w 0xd32115cbd517e6 0xa3453542a58d42 0x347416682bf87c2 0x1adc1e7864085b3))) (q (q (w 0x1cdc26d801d089a 0x514486862711ae 0x1bd200ec60d0dbe 0x1b1c20a83ff07b6) (w 0xa4c3f741458c1a 0x1a740d683268527 0x3d427186e30e62 0xf1c35586c2835b)) (q (w 0x269c20083ff0712 0x9c40d685110dca 0x5bc07a834d188e 0x12dc354894309da) (w 0x3d620c88550976 0x9c42ab858b1315 0x5b432f82a504ea 0x144433784d30dee))))))) (q (q (q (q (q (q (w 0x1c4c1ff8d9b11e6 0x12dc07a86c90dda 0x311a07ac4190976 0x20720d6c2a3057a) (w 0xe0420142719366 0x2c5420042a38106 0x11140b042a59712 0xe9431a870482c3)) (q (w 0x134c47f83ff0042 0x16fa193c4ed028e 0x1b0a1d5c6c3096a 0x13b436c8603096a) (w 0xb5a1d6c60d0c92 0x18e435d43af839a 0xd5c01784c4878f 0x129449a84a6805f))) (q (q (w 0xf6e4fc881c879f 0x97c13081f708b5 0x98c2e0874883ef 0x105640c881c8807) (w 0x1e740ee84991859 0x96612c881c888b 0x2072029c54300a5 0xa2c40e445d8132)) (q (w 0x11e43c286e088c7 0x11be30686c710ae 0xd862528361094d 0xc66883970859) (w 0x189c55e88d6872f 0x11f63d2884a885b 0x12263608b9911a9 0x1bc224cc1470c4d)))) (q (q (q (w 0x15da00fc01f0042 0xb7224fc043008a 0x122c36544b7820e 0x9fc40e44bb81fe) (w 0x82e105881c89c7 0x2072079c0f31039 0x2c8c46345438ac6 0x20a4347882e8aaf)) (q (w 0xdec6794563904a 0x16b61318b488b17 0x19144c4840b091d 0x8cc687440b9232) (w 0xf7c06542339676 0x1b5c1d18021007a 0x245431382210b7e 0x1f9c45d86c10c1a))) (q (q (w 0x1aac3824021843a 0x1b5c54283a3056a 0x32e30685bf0d82 0x1f043db868f0f75) (w 0x98c1db42b58f72 0x1e8c44b448f8826 0x3ec4c4821d843a 0x20722b1c5630c02)) (q (w 0x359c40e45c99682 0x5b402281368bb3 0x105c246835900fe 0x250c4c486c5154e) (w 0x18542df86c1020a 0xdfc48285ff0c02 0x26242058556826f 0x1f2431987c48817))))) (q (q (q (q (w 0x41432044178f66 0x1cdc38c80ff091b 0x34422abc0cb0b3e 0x9fc01546518d1e) (w 0x168455383588057 0x236452d837f0106 0x1b943f288a50ffe 0x12bc30686c70be6)) (q (w 0x884313803d095a 0x227437088e284ff 0x12ec3cb8a5a8ca7 0x1ffc46c84190916) (w 0x1b943f2827f114a 0x12bc30686c70be6 0x107e20f835884ff 0x93a211c4230d81))) (q (q (w 0x167a0cec19f033a 0x1c541b5881f020e 0x12ee3f184470c0a 0x2bea1acc3590b41) (w 0x97440e465599be 0x197e14d82d68cb7 0x7da2fdc5fb11b1 0x1d32337c1dd0f3a)) (q (w 0x1644209841b0f3e 0x1c433746879096 0x1924313816d01da 0x162c343468b8c1a) (w 0x210c429860f05e2 0x12d404185fc8b17 0x98c1d684890442 0x1f4c4288a3709ee)))) (q (q (q (w 0x51c40f88f3108a 0x192427686e91072 0x13dc1d646878c1a 0x23cc4228851103e) (w 0x189c1d6c60d0dd2 0x1bec343860f0b46 0x162e429858b1596 0x210a309c4a90c25)) (q (w 0x8c37e458b8b16 0xf2c15d86b90d0f 0x16544258bb70fb6 0x170467687ef0b0a) (w 0x104c429884507f2 0x23d40b0826304ce 0x30dc41c814710a2 0x1b1c32483f904d2))) (q (q (w 0x162c40e80850c1a 0x214c62f88430bfe 0x45c3928a8c82c3 0x1a5e0b0883e8b17) (w 0x183436b866b1509 0x33cc5bd837b1082 0x2c40e5469d83ba 0x72e21983931002)) (q (w 0x72c420866b0465 0x20e4428878f0e9a 0x207452488450fa6 0x183c17886970d3a) (w 0x12a41fa88008397 0x14c425d84c506ea 0x72c307883f05e2 0x34ea0b0c85302c2)))))) (q (q (q (q (q (w 0x2dea0e5c8a50b16 0x58462f458b834a 0x27c3f589b482c3 0x214a34bc0930faa) (w 0x11ec34b416182c2 0x584421447b8726 0x2074193868a82c3 0x252437a86490d8e)) (q (w 0x213420c86e10c1a 0x210c42287d3107e 0x9a4345881c8d2f 0x1a5e0b086968d3b) (w 0x186c2e8829d01e1 0x213425a8501075a 0x64c41f8851103e 0x18f2365c8450fa6))) (q (q (w 0x584365463d8db2 0x290a34bc8430d2e 0x1bac05f46cb84ee 0x1c4420802f0ede) (w 0xfe429882210b3e 0x192432c87d3108a 0xbe2ff86a90c1a 0x252440e80990cdd)) (q (w 0x1d340a4802f01da 0xbe42885f30d96 0x1f41ab85571081 0x5b440e80ed00e2) (w 0x1924017868b0c4e 0x21141fc85310c1a 0x1314335402f8fa6 0xbc42640bf8952)))) (q (q (q (w 0xbe34b81611086 0x12a425784c51081 0x213232cc6330aaf 0x18cc428468b82c2) (w 0x12ec26284a90db3 0xbc34b83f90a62 0x2fc36c402f8d16 0x231c32c88c2817f)) (q (w 0x20e434b8161005e 0x19be337881c805f 0xc9a34bc70917d5 0x1b8437a89430d8e) (w 0x106434e85ff0c1a 0x1a7641f88450fa6 0x45c3ab84450fd1 0x210440e8a9f0ce2))) (q (q (w 0x25242548be312f2 0x231c44b86e1135e 0x3c208bc69d162a 0x186c2e884b5057a) (w 0x211437083ad0a02 0x45c40f88510fa6 0x20fc0b0802f0d16 0x1884262402f9086)) (q (w 0x58405f884c822f 0x184a017c839005e 0x183436089430d8e 0x72c42040bf8bfe) (w 0x77431988a5095e 0x20720b0c8a51142 0x33cc40e4115822a 0x111624d87248397))))) (q (q (q (q (w 0x184e4da805913f1 0x262a05fc41b017d 0x5ba310c5230a4a 0x11243b2416f8206) (w 0x1b1c41f874d00f2 0x124c40e40798c1a 0x210c691883e8893 0x5c31a87028927)) (q (w 0x13b410786730df2 0x207c40688f30796 0x1f4c41f88511096 0x19242f986e51086) (w 0x15cc4ed46718c1a 0x2b2c37d86708d17 0x19c62d2802f0c1e 0x124e30686df0925))) (q (q (w 0x15442e8822319f9 0xeb42808c47067e 0x21444258849101a 0x210c42287d3107e) (w 0x1bbc2f986a105a6 0xbc56586fb0c02 0x14aa249c49302be 0x6bc32186b109ce)) (q (w 0xaf42e6452b8646 0x124a34ec66d0bbe 0xf52249c6710c1e 0x15bc6ba839f119e) (w 0x20743c7874d0866 0x214410780030126 0x189400e87928adf 0x7642187d3108a)))) (q (q (q (w 0x12e400e815f0d39 0x98c1148489096a 0x207c2808551188e 0x1f4c42284930ade) (w 0x1aa440688491096 0x1c5c37788510bfe 0x76017860f0c02 0x2072249c341041d)) (q (w 0x177c078456f99c2 0x14046238823096a 0x12d435f46718db2 0x10643708a5b09ee) (w 0x19c4421469d8c42 0x21143e98851109a 0x742f987230d42 0xd4c40e401d805e))) (q (q (w 0x185e30b876286a7 0x143a00ec01d10a5 0x1c1a287c3d90b0e 0xea459b84b50d62) (w 0xea637a85bf07b2 0x207200ec01d1071 0xde420743d984c2 0x61e0c3876e8ce3)) (q (w 0x232092c125041d 0x9dc323401d803a 0x104c5064427884e 0x174e10785d30e5e) (w 0x2072274c4e91039 0x24440e40938126 0x29e44fb85ae8123 0xeda323c55b0826)))))))) (q (q (q (q (q (q (q (w 0x183c32386b18582 0x2d40b14647803a 0x189c2838343027e 0x29ac07682cd0902) (w 0x192425f88ed0942 0xee423b84310c1a 0x172a05ac01d1a3a 0x1c5c53585db0b66)) (q (w 0xd8c28a89f70c02 0x1ac420980b51082 0x742ad86470c1e 0xa342368128816b) (w 0xbdc0cb42cd9a3a 0x7c4607847309e2 0xf84690859307da 0x2e5c0b28561059a))) (q (q (w 0x6ec4f341f1803a 0xd8c3c38827076e 0x7c428942cd8ab6 0x7405a82f1059a) (w 0xa2c1758cbe83e3 0x8e41db8293067a 0xd8c25f846c8517 0x34742ad828b0862)) (q (w 0xbc40f885130517 0x2d6046801d016a 0x1d3203cc0790d81 0x7c64268547084e) (w 0xabc3ab8beb0ea5 0x183451b89790d8e 0x2102149c5f106f6 0x182c2f5829300f2)))) (q (q (q (w 0x1d74307884d03e2 0x1d744fb801d016a 0x20fa03cc853016a 0x2d40f8c84d0832) (w 0xbc466b81f68527 0xabe175860f03ba 0x154a06bc1dd01ad 0x12840768d830b5a)) (q (w 0x151422280710116 0x183c0ee82f103ee 0x3d419d43438ece 0x214422884d0ede) (w 0xbdc24285310bf2 0x18c445040f59086 0x2d9442640f581ea 0x323c364833b8d52))) (q (q (w 0x17ac2f8837b107e 0x207407a85470c16 0x1bb207ac2eb0686 0x207425489250676) (w 0x20fa06bc0f501ae 0x1b1c360848b191e 0x21043068649186e 0x3d4157881c81eb)) (q (w 0x3dc0c340d781ae 0x1b1c5f3832702d6 0x64c30686f50c92 0x21143e98843103e) (w 0x7403c829301ae 0xd3203cc83f016a 0x1e442940b584ea 0x20c0b74079811a))))) (q (q (q (q (w 0x81c1c08a668107 0x89c38186770c6a 0x23cc27685710ce6 0x192436385770df6) (w 0xf2c56586f90dca 0x203442585f30c1a 0x183c3e98849107e 0x1e404688530b4a)) (q (w 0x13b431a40d79086 0x192430383810df2 0x1b042c886f50796 0x20fc0f8884b0c1a) (w 0x3d642287d31092 0x210c06b80791376 0xa342fa84a080f3 0x151206bc3e1057e))) (q (q (w 0x151c26e416f888a 0x81e2618382830f 0x88209bc719026d 0x89e30686c70efa) (w 0xa2a13aca7f0c15 0x2a22145c60f05e2 0xa4e52c8a1d087e 0x19043a6864f0d25)) (q (w 0x1f4c422849918ea 0xabe306864909da 0xabc07b83030edd 0x1924421883f0106) (w 0x1c141d542af8c1a 0x13b41d684990c6a 0x20fc27b88f30106 0x21143e988511086)))) (q (q (q (w 0x18343728649055e 0x207a157c0630be6 0x58a157c2af00c6 0x10942fe42bf87d6) (w 0x210c3a6814909c2 0xdac08180fd0132 0x291421f86010e2e 0x5b436085bf07be)) (q (w 0xd5c038860d0c92 0x210426284a901da 0x2a2181c2af020e 0x17ec69783030316) (w 0x183400587230c92 0x5940f485d70be6 0xd5c03884c50952 0xabc07681071082))) (q (q (w 0xc0e0d5858a8153 0x12a4193c3f5081d 0xc9a19dc4c50726 0xe4c193c22100e2) (w 0xd0e15784c50952 0xabc3358581064d 0x1dba054c0a90686 0x3dc42084c5098e)) (q (w 0x12ec4214343820e 0xd0c11080710676 0xabc1fc853100c6 0x12fc1c740a98152) (w 0xabe1ae8531098a 0x23403180a9103d 0xde413784ce8153 0x276452289a108e2)))))) (q (q (q (q (q (w 0x347426b426f898a 0x1734232844e8677 0x12d42c143438b9e 0x2bac2fa8a1c86af) (w 0xd8e1b782fb0942 0x275a1c7c4b90845 0x26444643ab93c6 0xdec1b040998866)) (q (w 0x10041d284e686c3 0x7c40c98a5b0296 0x1b94422883f01ea 0x213430686c70be6) (w 0x3f4081864102ce 0x212c406849f103e 0xe9c1c243ad8fa6 0x212c42483691892))) (q (q (w 0x173c26a834287bf 0xfe41ef82d50b9a 0x18e436786bb075a 0x41c08180fd0002) (w 0x1bbc40f88490fa6 0x203424f86010e2e 0x4cc42942d59096 0x2bba07ac0a901ea)) (q (w 0x134427087050972 0x21c31a895312a2 0x210c36984990e3a 0x88400f80f507f2) (w 0x2114406849f05aa 0x1b9442588490fa6 0x18c30087170be6 0x234120884d0152)))) (q (q (q (w 0x20fc10f887681eb 0x3d431380f70ede 0xda210fc063103e 0x18fc11f42d586c2) (w 0x80401d82bb13ae 0x97c13089f90766 0x87c16a81c50392 0x212c42487d3108a)) (q (w 0x3f408180ed109a 0x207c39588410c4e 0x192407a816d00e2 0x23405480630c1a) (w 0x3f41e3838481eb 0x1ae20e4c1070206 0xb7404082a1053a 0x87e30086450442))) (q (q (w 0x6fc3a680f70d25 0x18c40f80a91092 0xb6c42680f5103a 0x212407a881d039a) (w 0x18c3008645103e 0x5243a140f58152 0x1f4c1fc8cc50392 0x366a11fc063103e)) (q (w 0x34cc30186ad0a16 0x21140b2823f107e 0x1834363884b0fa6 0xe9c2a3824101ea) (w 0x212440f81cd06d2 0x18c30086ef01ce 0x1d0a11fc0a9011a 0xfe466281c9093e))))) (q (q (q (q (w 0x904406884b0fa6 0x7341b483a70a8e 0x1bbc0738849103e 0x98605480630c02) (w 0x1a1413c84e7130d 0x16740f7814b0c82 0x19fc399849f0406 0x98441f8d3304d2)) (q (w 0x39c1b483a7047e 0x21140b28347039a 0x1bbc42588490fa6 0x203407a85a50c02) (w 0x3f408180a9011a 0x214a0a5c063103e 0x190211fcb49015e 0x275c2b884e7008e))) (q (q (w 0x16f420985850dea 0x31241d385470b86 0x1e4c11f81c506d2 0x52c40e82890312) (w 0x40c07b80fd0ede 0x207c42487d3108a 0x1bec30086ef1096 0x203407a80630c0a)) (q (w 0x1d32023c0a9011a 0x34cc03b8547198a 0x2a40b2806301ce 0x8041d58c488297) (w 0xa2412f825d038a 0x884038814b103a 0x212c424808d008e 0x3d405486010dde)))) (q (q (q (w 0x88c31f867a808f 0x59c33f87330086 0x2bca021c0fd0206 0x11603f816d008a) (w 0x11a03fc26d06c5 0x73447440479376 0x3d625786e08153 0x23da0a5c6eb0325)) (q (w 0x229c47e84af0dc2 0x9d421f8aee82cb 0x1a5c06641678bf2 0x1c6c0b385db0de6) (w 0xe8436183650d9a 0x12a42338aaf0526 0x20340c981f114b6 0x1ba43638845109a))) (q (q (w 0x1bec30087170c1a 0xd62066c4850c0a 0x40455383cd003e 0x24041b38a5b095a) (w 0x21340c981f106fe 0x1ba436388451092 0x180437781a30c1a 0x181c35588128203)) (q (w 0x68e37580f882cf 0x1872023c0470f61 0x1314487423f8b36 0x25443a6425d8952) (w 0x1834374884d0c4a 0x97e023817f030a 0x2322130c36f0b5d 0x309213ac78b0b32))))))) (q (w 0x68a13cc9390b76 0x5fc0c1825f00d2 0x220a023c853008e 0x1a63a6883f0dd6) (w 0x236a12fc2871039 0x85440e42878356 0x76e0ed881c842b 0x52c0a51039)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,136903090692231),(6,98967590600843),(8,98967590600851),(10,14161666199),(12,1062182780210050410014014955545),(13,299611716010107530343377764377),(14,136352328269855),(15,517972787932028935),(16,517962341497954326),(19,15906488491),(20,4746653354684074017435684610555951),(21,8892366574258851537069),(23,1117019714067316767),(26,1941675),(27,963884132261617799),(33,262474420197709230964178378775),(34,12323713132859117264907),(35,1581242),(38,12987588791868121546806),(41,9187514493733734596722),(42,108203325485551235583762470),(43,13873086586889484312680),(45,936862535705043083),(46,76473745654659724246352066),(47,72845455256518530608226440),(48,1080969475833340048),(49,1581239),(52,1117005969769037968),(54,824256050064851097),(55,69823362131476081516896302),(57,12886425660),(58,1085481873164476589),(60,927847088837369887),(63,421991512071680322785528139398439475011622),(65,1288072927828500487),(67,193132550029904561722414415878),(70,1523826),(71,716157013214765191),(72,79724190687278),(73,8634008573885799260206),(76,8892262988718240293009),(82,113809051148334),(84,1135033553625931815),(87,139104395567159),(90,175929444278313),(91,8486434621845811880075),(93,1712220),(94,47832447049754),(95,118202801840145),(96,537330661148938949023587524723),(100,1859771),(101,34760380900121621943738446),(102,41377089726535842498246347402515406927),(106,9297978751852397396055),(107,41875732783973081597015271591294189683),(111,7932937721842857205875),(112,9799024774),(114,15828441458702160167056),(115,886435798775119776134854410287),(116,66498779238556251163148428),(119,7084261376614583623744),(120,2292159900726657575965730523193378),(121,8892172917275247042606),(122,66528037494863),(124,12483526744),(128,4868347819561014593595403215167543),(134,118211795427475),(138,9150666051479267631150),(139,9150666051479267893455),(142,127005874454574),(146,1035946124077359225),(148,116561924391106),(149,963870386419859607),(151,98968060395688),(152,235),(153,2072666),(154,2332742054721878693805620354924578),(155,8275507875632446766181751873355807),(156,8892366588004559020166),(160,123623216840922668260892686),(161,69520318695538267999698986),(162,5302231054),(165,1117024662809165976),(174,102265051635847),(176,41210936219627833153488656981639675969),(178,1135043461647024215),(179,3724370105957341643801223475814954530979266632),(180,856757880895007686586643243027),(181,157232243359766),(182,157232243359758),(183,571996610391704227035112325235),(184,614090803521196144193590124659),(185,16913006652),(187,85222285762590),(195,1049401942277414950),(201,131955221282904),(205,80273610948643),(206,166029410197518),(209,136351925371032),(210,873790146729820294),(211,1080977172481114166),(212,74960558977053760920043654),(213,124804368777350),(214,11807294344397840605202),(215,14905419600110310195234),(216,873791246241448070),(217,873793445264703622),(218,873797843311214726),(219,579425459516320120464042623023),(221,9187564043225642967215),(223,4169428061659701960721),(224,1116998266543276096),(225,810744151738220686),(227,9596821526),(228,193140409412957761349448032266),(229,1040455772025577518),(232,1193230081073897613502191620003064067022536714),(233,727942899128487870845396770822),(234,70729023460508926341406892),(237,100616522227758),(240,6863013036624194723886),(241,76171219020307546051502214),(242,1117024664487215270),(243,1035927981128999046),(244,8523364149783218503795),(246,1966192),(248,131955221282897),(251,98967791911054),(252,16913006781),(253,13355909257),(254,69823362090945329506803735),(255,932341891634405515),(259,9298280541962410467443),(260,1342130966025822218),(261,102815948431406),(262,32702437332454480851705718958408879864043574444066),(263,126456119214201),(266,129205167022126),(267,8670902060383414247575),(268,1490998),(269,1053937981860438154),(270,103371644007129451894333462),(271,19109822904840388723010964683852341270),(272,2080555022),(275,508954591950528526),(277,64986515114354248252702858),(280,103915594293390),(281,2454456318477390952912589036994591),(284,1121528813870252205),(286,968387731620159603),(287,1585399020699910232),(292,1080969474289565726),(293,26391433527334),(300,792727004046802990),(302,9150553448289477115993),(303,106114751537198),(304,9298280537014675251315),(308,43433863667738),(310,170434436194342),(311,74962293187200262151209110),(312,1044962120432017454),(313,175926222856209),(314,12618707937094032613431),(316,9298122896729770688599),(319,5030631857609603173582487050444831),(320,9150666051479267770566),(323,74962256293700565766062214),(325,76473745654668520271782003),(326,1121515618656944322),(328,886437612163876186140134916160),(330,1085496714558021798),(335,1925234),(337,12322888955435275247623),(338,100954161428932484477272078),(339,72844680538322124993282214),(340,8338887703498350567538),(343,9187518998432672448654),(344,100617327632498),(345,8523391175782854901954),(346,69521130762133117608853534),(347,819754100241612915),(348,1035945575932190859),(351,66498484158208914511577236),(352,1450049),(358,616566985868164851538708660368),(360,1135041810500395123),(364,9187564043225575891120),(371,111230473212143908065959984),(374,113260167823448),(375,1085468127255666827),(376,15705333875),(385,69823399115048315239088262),(386,136900741783705),(389,1139532215182966941),(391,136351657074840),(392,1117012017485873320),(395,118207097659507),(403,932353980422676502),(409,626472924402976964624937893966),(410,139100905865373),(411,9298244509318174482601),(412,5050894457754516731096352951566487),(413,1121528813870309583),(414,9187564043223227007144),(415,109412029908202684592807978),(416,968387731620216967),(417,916177787546131378791088799762),(420,1532018),(421,175926223011888),(422,21475369008),(423,8486322022506594091054),(424,623997044324473768516387455091),(425,8634008580481728233518),(426,1139547611097399374),(427,487304456113845771186758073423049683206216),(429,29922832695026112912244742),(430,13893132430),(431,113813212414094),(435,12322934004626561294350),(436,8634112156672664846374),(437,203417369329699),(440,131954281758767),(442,72846304045475188767637681),(443,1085481322938507406),(444,1085484072456282306),(446,69823804979453883109982376),(449,9298280541962477576307),(450,12027664488512367419398),(451,12027736546106405347334),(452,12027736550504451858438),(455,8121098313),(456,1121523315238314134),(459,8634116671819178164359),(460,1040455773166362759),(461,963883583378350214),(462,1035941177416278150),(463,8486466158589753508040),(468,7342531891865356576853258415079468),(471,1396172513025081391),(472,136905372598441),(474,23623041104),(475,1121528813870252208),(476,1135044009322422387),(477,842273747646120104),(478,16108036313),(479,136349911539792),(480,132505044328562),(481,8892371093803075444872),(483,1472695771055865862),(487,968382781603332211),(489,7121294495597609738408),(490,128656552321162),(491,128656686538890),(492,93469629595694),(493,8633913987295756763182),(498,23623073880),(503,6641602578040927518875),(505,8892375600152152965314),(510,69521167655616869062197363),(511,1504246261309063182),(513,8707800057076181770287),(514,98967590625448),(517,127248592617462622073577494),(520,72846451475293346767110286),(522,1085460979356147758),(523,9150666030034226708510),(526,118210050646062),(527,560804450630305895471009239655048829550598),(532,138551418413149),(534,7969961764346052993050),(535,118761685672083),(536,1085484072456175761),(539,1121502421899927724),(540,8486470650642897944723),(542,75264266383184387462783180),(544,623997044287575771271648575603),(546,64987548226604016281632883),(548,74962293209700666021363758),(549,8597025012095827361942),(552,6973711529761297465501),(554,117112149532786),(555,8634044614227690414194),(556,121510397894771),(557,98967926169768),(558,113809185431598),(559,117661905338483),(560,136354878382214),(561,132503030603822),(565,954878033860771985),(567,594276206220710150237466394638),(569,98967590600871),(570,1085466478256726191),(572,1080977173152145472),(573,579425761784673012572466045042),(574,1917034),(575,869298644482121896),(580,132502963298392),(582,123615874942204089880166410),(583,1121528813869211697),(584,206716307144808),(585,8486470661638013960313),(586,8006841807123250741447),(587,8523364149784896331926),(588,50029859618835),(590,76171477306278366437310636),(591,58830448975883),(593,61484056442545548688442607980019204146),(597,571996610354788219239751999603),(601,103372307846721725492936726),(603,11437373169107428753439),(608,8633913992795529773191),(610,127008090284239),(612,1810520),(613,9187518998432672481474),(620,12765664863547799822362),(621,1558296054712582170),(622,517972787999858726),(625,132503030833198),(627,1837523629790265373),(628,968387729405567022),(629,30226576990133590396829724),(630,1288079526508879883),(631,33853944681719847509622818),(633,16913244316),(634,414379548592275504),(635,193522167308361),(636,12987642871350889152599),(637,12765628834750780792858),(638,4362567711),(639,1117019163908825222),(640,8120705072),(641,70730646882074903283318943),(642,34760565381070958293868591),(644,1657386792527724592),(646,702641815480746077),(647,111234531356220838533414989),(648,23623073872),(649,138554170097779),(652,70730056581766438481035290),(653,15705358563),(654,76171182131349388753494155),(655,1135043461982355571),(660,292760366138736654),(661,479134189678546691000853255083862912155677),(662,1135025314268897418),(663,76473745672688416541237442),(668,69521167673662054769836182),(672,8892371099300633370793),(673,1121523314097201198),(678,62266837758503016538882063),(680,13208413748962376736809),(681,292760366138703886),(682,2454448891441507465465814298411039),(683,1040445325859299417),(684,13282196226605859799080),(688,1121523315976626377),(689,69520835506117905887191065),(690,103367400792108542871592982),(692,203424013377637),(693,1040427732599824519),(694,9150666051479267508390),(695,792727002435403815),(697,8486020247244350545962),(698,109416420787237731149889578),(699,58830449360938),(702,9187518993482789290065),(703,138554572406872),(704,8523328116583991533599),(710,7600882812768327278739),(711,2028466289331000243447085521903638),(712,481935193277063238),(719,284757040001736913736708644886),(720,47834259308566),(721,1630431714076123171),(727,9298280537014675341427),(728,13577938658613609168944),(729,102262299615315),(731,1035945572240769113),(735,753752),(739,950359589014364275),(740,1085462629361762350),(744,3691397142),(745,58491062448876438067377824837443461207),(746,842273746773524594),(747,968387729405567091),(748,1121528812326428718),(750,193519885615129),(752,1117024664419754118),(753,1675405039931916340),(754,1139547610493419634),(755,1585314902892027921),(756,4462655056206179551408873255616652),(761,413),(762,1135041810433212531),(763,8855301933380122673182),(765,206724829847640),(767,432),(768,420),(770,416),(774,428),(777,579425761341856577561457639566),(778,424),(779,1135024763506057295),(780,481935743771099215),(781,532540),(783,1080977173219844177),(784,202317723639887),(787,2080587798),(788,66528037625944),(789,1040450275608436851),(790,72544072590571531473723507),(791,7083910055710064762911),(793,66528037503041),(794,1751918947952836614),(795,8486466158039661658246),(797,1787947744971800582),(798,2028377149487147582856308617043978),(799,1823976541990764550),(800,1841990940500246534),(801,15089887040847405711394),(802,3449143),(804,3514655),(805,3547439),(806,8523233532200489115763),(807,1837523629656104985),(808,43525572721182749456212047),(809,1080990368231374936),(810,391843406701387790),(811,8855491060922825105507),(812,8523328109439381020737),(813,96768432914478),(814,353),(815,170436315242534),(818,2914918868503522131982),(819,8523220017003560591474),(820,56523849801464234415276046),(821,136353804664921),(822,30225396227354094496661532),(823,1040432129304018990),(824,8892285520461749043342),(826,3350823),(830,1121523315238314099),(831,463901001343385614),(833,1294366),(835,3357663246469174509575),(837,70730646877534465519607850),(838,74962293200719307437891782),(839,4243215057748501389391),(840,1121514518608420979),(842,569508639874179046496250413171),(844,3547447),(845,886401642377635721902182555727),(846,111234162457371460030488655),(847,80273610948709),(850,105563586011200),(852,3547457),(854,2332742054721878788405404268511246),(855,6863013045421294633075),(857,711649014735487006),(858,1035908187906162790),(859,1837523629186318408),(860,264949393471234821048244518918),(864,720976),(866,3481935),(867,3514703),(869,1855549574513958929),(872,3383639),(873,14942272545964605792262),(874,1697298636805591089158),(875,3514711),(877,69823804902845404135481366),(878,3416411),(879,3514715),(880,7584022607),(883,7637740263871517638790),(884,3514721),(885,136351925338201),(887,3449191),(888,517972787932479526),(889,63779392733266),(890,753744),(892,50032745373715),(893,3416427),(895,3481963),(896,4362567728),(898,1747451637243011144),(901,1116972981198831736),(903,517972787932512298),(904,96218677321870),(907,3449203),(908,1837523629521952844),(911,8486466158589753491595),(912,1053922586415644778),(914,7785363769252576936051),(915,23624032348),(917,1288077325875011610),(918,64685206127272410331078795),(921,463901001410535438),(922,43433863667734),(923,6107537434),(924,11878801468),(925,391858252256043039),(926,3948067152569081397327),(928,10552672604139849646127),(931,623996742093032377856596467912),(936,623996742093032377856596476104),(942,131955220938833),(943,111829881547431942942285874),(949,104580717400739001540280346),(953,11437499269896189689875),(954,235847324745742),(956,75263749811297729922900116),(959,113812741693515),(961,1135039063197859854),(966,7342497225312352008637223834566662),(967,4362461201),(970,70730646814484068185931814),(974,1040432131384664214),(976,1085463728604979335),(979,810744151738204302),(982,12987624852554333225052),(983,963870386419859479),(986,50033617788953),(991,6973711525362110013470),(998,1288055334031802385),(1000,819735405792378934),(1002,102264380407942),(1004,864778550032515136),(1006,132505983885488),(1008,927821796849270862),(1009,1753174),(1012,80273610948698),(1013,1053956125547126926),(1017,8486470661088258408595),(1019,1085468127255675049),(1021,10551947485560401289245),(1022,7158160955549053804682),(1026,138550546104488),(1029,75264192533143952200892568),(1030,1053968769125081187),(1031,8486466157489234174016),(1037,93469628833838),(1038,1425454),(1046,6973711533059362496566),(1071,74962256293718162583183475),(1075,916146359718095009019557576754),(1078,8633787858466026315806),(1080,103369872903525593663594566),(1081,8523238035801190350995),(1084,16912711760),(1085,1053956675907190982),(1090,100617059360889),(1091,8892393607397393498177),(1092,1053939631262097546),(1095,75264524642109966758838415),(1097,138548264124550),(1101,138552827387993),(1105,916146359718095016716139085874),(1113,5276061572045281157142),(1114,1747458235386396716),(1118,64684246680382504472526987),(1126,1035926881885814886),(1128,1053941280395296874),(1129,12987642871350889218192),(1130,8121024600),(1138,1121528813870080169),(1145,193520154042445),(1146,29058670640),(1148,517964540790104090),(1149,69521204589671502015168627),(1153,968376736504135827),(1156,1612416773058781282),(1158,50029859676174),(1161,1117024659184681049),(1163,69521130482871455388450832),(1164,3449209),(1165,1585405617500774480),(1166,2398346971950243561486),(1167,623996742093032377854448730280),(1168,2031736),(1173,138549068480526),(1174,623997044324487282064853745838),(1175,7158178974346951868550),(1176,9298244509318241558704),(1177,3481959),(1178,119311172780147),(1182,1053959970750283865),(1183,1630433364417462346),(1185,3547423),(1186,1058448728514674830),(1187,11142297321521979711530),(1188,7583834159),(1191,932341891634348167),(1192,193521630543889),(1193,193521630511121),(1194,134704335569011),(1196,968374535870169230),(1197,12323560077000763899918),(1198,132506722082992),(1199,118211527385238),(1201,1288059732078305294),(1202,1139543211440201929),(1204,1044962122311065775),(1207,1040445325121503367),(1208,963850593868234838),(1211,62126769537041),(1212,7583834129),(1213,86322065752154),(1214,864771402066083904),(1216,3481903),(1220,3449175),(1224,1040432131183337622),(1225,1117010367546597430),(1228,7932924192900087103622),(1230,571996610391542082602971701303),(1231,842269348257251467),(1233,8634112159971199967296),(1234,932341340804694166),(1236,508955141706661902),(1237,623968932149957641990610403354),(1238,1085494517078286505),(1239,8120885328),(1240,1035945575462789254),(1242,1040432130981970062),(1245,1925306),(1247,788217356501565579),(1248,7932816104309470052406),(1249,842269899086766219),(1250,932347939015483531),(1252,1135039062928728152),(1253,1135039061318402192),(1254,972895731307700371),(1257,932332544376094855),(1258,1135035762783420430),(1259,517973337956999210),(1262,131955691233424),(1263,136345482371159),(1264,968387730009702535),(1270,66497856869814173953056908),(1271,623997044324487282064853688491),(1274,1058442130840871051),(1278,13208332681418425950255),(1279,8855486620552029077654),(1280,58034896418086111723847830),(1282,1777756),(1283,118211594215559),(1285,1135035762783535260),(1289,136352328163480),(1291,126458401448087),(1293,15772155968),(1294,9187577558973267247304),(1297,113812541137055),(1298,8486326530506415587462),(1300,936862535235395729),(1301,117660227666009),(1307,532528),(1308,127007620407462),(1310,138555109851225),(1313,226507516026928),(1314,1040449725517127830),(1315,963856092365529116),(1316,1085494518957400233),(1317,12322888959833657188366),(1321,69519064483545852848431127),(1322,12766281934769792712730),(1323,114363102478471),(1324,8486475169637500305608),(1325,193521630543951),(1327,13208413754460270772294),(1330,1121523315976364201),(1331,12322780866295170981919),(1332,1040455772629491847),(1333,1121530463808970968),(1339,1121528814205984976),(1340,117112015798416),(1341,932332544376094859),(1347,7158129430352400441490),(1362,1085495067505336465),(1366,118207567044679),(1367,1630361895557636173),(1368,13318999609771288756258),(1369,127008761258150),(1371,995410430440046736),(1378,827009236169709322316370542671),(1379,75264524556531677361733805),(1382,1134993977180282895),(1386,1612416766616059942),(1387,108208048433055081739894822),(1392,1085495067303846033),(1394,1044962122311327951),(1397,9335174029561080512725),(1402,102265252978704),(1403,8855432564711244300430),(1404,74962256293718159898493070),(1405,1288077325875011598),(1408,9298244509318241714379),(1411,1134992874111492123),(1413,932341340536184971),(1419,1040449725315375251),(1422,1085494515534741673),(1425,12618090910408166268950),(1427,1121528813870399686),(1428,972895730300936330),(1430,1116992773347287094),(1432,963872585443115031),(1436,122105197422654854925770786),(1438,15772074038),(1444,8633913992795529773222),(1446,1085463728604979342),(1447,1040455770481967273),(1450,6899902026121131114550),(1453,1040428282691272873),(1460,8486322008206566809616),(1462,8634008580482332352650),(1463,8633913992245169840270),(1465,8486470663288824971398),(1466,7158124910807975280774),(1467,87421577379930),(1468,8523413684433464967302),(1469,1040455773166624934),(1470,69823804979453883109982342),(1475,9187577545776375971992),(1476,100954161428869262558674958),(1477,127008760782983),(1478,138548934336539),(1479,824246153117778006),(1481,6752224487990373728342),(1482,9298244509316563935374),(1483,1121528813870399654),(1486,128657693171850),(1487,1035947225669755014),(1488,842269348727054478),(1490,927828394320977935),(1491,7600900817820719300686),(1494,12617969311018801094687),(1495,7158178969948368552070),(1496,7600923336362504347663),(1499,102266662387880),(1501,56826413423925238221193362),(1502,864790096045736000),(1503,9298244509318241452204),(1505,842260551761551502),(1509,8523413693231168536710),(1510,70730646913605591789731854),(1511,127008760971335),(1513,6862977020473640075402),(1516,1035907085978181711),(1517,16912711773),(1528,7932924197847889428614),(1529,968374537145409671),(1530,7932924197847889485967),(1531,968383331963191431),(1533,8855473062466562695215),(1535,56826413423925238221193367),(1536,8634112154473641828406),(1538,1040455770549117063),(1539,1044962120163614886),(1541,8892141388779454971934),(1544,1540340479806816278),(1547,1121523315976298665),(1549,4746653366473609831164455358578822),(1552,136353804386393),(1553,138554169221195),(1556,579425459516324614718828396678),(1558,96768768655499),(1559,963857189796782110),(1561,128104850071694),(1564,579425459516324627911827079302),(1565,9298280541963685331113),(1566,842269899086880907),(1569,1121528814205788361),(1571,21475369020),(1572,13208386729564038815782),(1578,9298244509314483322985),(1581,8523413690482456576143),(1583,2072690),(1587,102265252945936),(1590,1135043460975173737),(1591,8597218666330316988586),(1592,1085481323139948679),(1593,58639654547857848767987850),(1603,62871780364736984255660168),(1608,124806650757288),(1618,9187564045425672847533),(1619,684626314170916880),(1620,626472924402994984522079641788),(1623,1540340479873966102),(1624,114363102224523),(1625,1040437628540108969),(1627,136904432869548),(1630,8486430115490425069607),(1631,75264524642109965081100456),(1634,1085495067438227601),(1635,1396163716931960863),(1636,1950106471098531871),(1643,8523413693231168536719),(1645,932345739991900206),(1651,1053956125546889354),(1653,7637794315864481456267),(1656,1860035030454681622),(1659,1010267275345448851108805279782),(1660,487304290122605574901487157182466651111458),(1661,96768164479022),(1664,8634008563437687357575),(1665,1121528813870096557),(1669,1121528812259319953),(1670,842269349196734606),(1674,7600923328665922953231),(1675,963870381855465495),(1676,12765664862997775466522),(1677,9150638968851158327395),(1678,136905372786883),(1684,108203104088588605979025455),(1690,75264524642109967228846280),(1695,138555109343321),(1696,3506368),(1697,138552827641945),(1699,72846488427326089177825432),(1700,1135039060378001455),(1704,1035934026898915352),(1707,1134986274088935439),(1713,138552290451537),(1716,1540278906014588953),(1719,9150553451042148909206),(1720,13825957966),(1724,1441218405574451217),(1730,819738701105192983),(1731,927828394523099279),(1737,1288108112200589337),(1743,7261716727097430473952728799985743),(1744,4340955645010649875449451178524819),(1745,936862532618076299),(1746,15053083657681976754216),(1750,1499200),(1751,932345738851205255),(1753,138546183331923)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574537 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20720efc1df1039 0x90405640a18142 0x96e12d881c815b 0x2072142c2851039) (w 0x90410d42898512 0xa4e12082968437 0x2072109c2131039 0x26c40e41dd83ba)) (q (w 0x25604a881c8137 0x207212bc2571039 0x27c40e425584aa 0x29e053881c813f) (w 0x2072129c2531039 0x75c40e408b8116 0xa0e141881c83af 0x207213ec27d1039))) (q (q (w 0x9ec40e425184a2 0xa5e4e2881c84f7 0x207216ac72d1039 0x27d440e42318462) (w 0xd66388881c868f 0x1a521b0c9ad1039 0x90451243638482 0xdfe5b6881c86cb)) (q (w 0x2de21d0cb751039 0x9045be43ab8482 0xece511881c875b 0x20721e6cb5b1039) (w 0x302c40e43df9742 0xfb65e9881c87c3 0x20721faca871039 0x2fcc40e4401928a)))) (q (q (q (w 0x1096616881c8847 0x2072213c9a51039 0x321c40e444f98e6 0x11b661e881c88cf) (w 0x2072238c9b51039 0xf4c40e44779866 0x1206614881c87a7 0x2072245c9691039)) (q (w 0x90465f44bb8982 0x130e686881c8983 0x207221cc2410871 0x147440e44cf8fee) (w 0x13563fe881c89a3 0x2072177c2ef1039 0x90449644d7933e 0x13c6500881c89c3))) (q (q (w 0x2072283cc171039 0x8ac40e43998732 0x1046208881c8457 0x1fca285cc6f1039) (w 0x70c40e45158482 0x10de21b881c8387 0x2072228c4511039 0x904444451d9322)) (q (w 0x162e58e881c8b07 0x20722c9c96f1039 0x33ac40e45999616 0x7560ea881c8b37) (w 0x2072153c2a71039 0x270c40e4217842e 0x78e12081e28b3b 0x207223ac4751039))))) (q (q (q (q (w 0x9041be45ad969e 0x15062a0881c86fb 0x207223fc47f1039 0x140c40e45bb980a) (w 0x12ae255881c8a07 0x20722decb4d1039 0x253c40e40b7816e 0x172e439881c8b87)) (q (w 0x207214ac2951039 0x2ebc40e45eb910a 0x7f60fe881c8be3 0x20722fecaf91039) (w 0x125c40e41bb8376 0x180e534881c892f 0x2072303c99d1039 0x7fc40e402b8056))) (q (q (w 0x182e4f7881c83ff 0x20722b5c56b1039 0x26fc40e461d8dce 0x18c65b7881c8c4b) (w 0x163231ccb491039 0x199c40e42418482 0x191e3d3881c8b1b 0x20720fbc1f71039)) (q (w 0x1e8440e46679966 0x19de3ce881c8ce7 0x20720b8c1711039 0x184c40e40998132) (w 0x11ee23d881c8c27 0x20720b0c1611039 0x743d840df81be 0x319c375467b808e)))) (q (q (q (w 0x21242f986290d96 0x11c41c8851109a 0x1a4e19087008d0b 0x286a34ac0471071) (w 0x1e43d84697808e 0x3ec0c0876e8d57 0x33ec3a681c505b6 0x1a6451b826304ee)) (q (w 0x2bac09440fb8bfe 0x1732358c691051a 0x1d32290c5270a42 0x28dc07d8277012a) (w 0x266231809881f7 0x1aae02386ab1071 0x105e3e484af082d 0x21a442d84af0195))) (q (q (w 0x52c4bc8c668d77 0x52e42680471072 0x21a443280f510ad 0x1afe2198a2881eb) (w 0x1dba2d9c5b30de5 0x1f4c25484c70032 0x3c451b4019908a 0x1bcc14e844300e6)) (q (w 0x6450e85db0b9a 0x180438b860d0d22 0x26ec40688450fa6 0x210c42680471072) (w 0x1b4c38e85e28033 0xa745d68469003e 0x111c2d98afb0e56 0x250c00c87e30ebe)))))) (q (q (q (q (q (w 0x1c5c30686d70bfe 0x21243e985f90c02 0x210c4dd884b101a 0x66355867b0f62) (w 0x20fc08080cd0fc5 0x28da039c9bb1096 0x275c1bd85330b4e 0x29c28182010fd6)) (q (w 0x180437782d300e6 0x1a14425880d1092 0x20e44dd884d0032 0x1a744704019808e) (w 0x1b9447588ef113e 0x238a039c5f30e1a 0x1a4c31140cd8cae 0x13ec1ff84df0b52))) (q (q (w 0x176c0e8849f007e 0x173c2e68465089a 0x1c5c30686df0d8e 0x16242c2833f0c02) (w 0x1bec1e585710b0e 0xcfc3ef41018c0a 0xdc20e8c19f0fce 0x6600c8371808e)) (q (w 0x3ec3f1885f0295 0xbc4023802f0f62 0x213434a80191376 0xabc6c9876e805f) (w 0xbc43d886ab0c5a 0x26ec2ff89430032 0x7c455685908297 0x125c0998193107e)))) (q (q (q (w 0xbc42b0814b0c0e 0x644dd884b0d2a 0x167c099402f805e 0x1ec4355810707f2) (w 0x1f8c3e980190a62 0x1a5401787e301f6 0x317c1b88853109a 0x18c4213401990a6)) (q (w 0xe34094402f814e 0x1adc21086f481f7 0x1e4c6bc864309ce 0x6040bd829d0e9a) (w 0x1bac25a84b905ae 0x8a431c8489038a 0x186c350869904c6 0x2bc2f985ff0a02))) (q (q (w 0x1f4c4dd80190d2a 0x743d88851108a 0x19ea0a5cc5f008e 0x1a540a5878f15ea) (w 0x1ae41d489d68327 0x190c2a7802309ce 0x39c1b480c5053a 0x2114425880d0f26)) (q (w 0x73416d82d70fa6 0x16944dd82d31092 0x1bbc2ff86990032 0x99430286fb0c02) (w 0x1e4a073c50104ce 0x20fc3e988450a56 0x122425a84b90aae 0x1ba430d819301ce))))) (q (q (q (q (w 0x98c00c80471a82 0x52c280826704ca 0x39e4288c5f0d2a 0x7ac0a5c29d0cd9) (w 0x12ec0e281e705ae 0x28dc13182290c72 0x2bc4dd82d30c36 0x11c41c88450fa6)) (q (w 0x317c2ff86990032 0x41c193419382be 0xcec25487e30b02 0x1ec403c83f90666) (w 0x11c41c80e70032 0xb646b487e280f3 0x98c36b8bb706f6 0x28dc30685070a7a))) (q (q (w 0x5ec62f876f05e2 0x26ec0c9855b00f2 0x11c41c80e7015e 0x2ac42ac40798032) (w 0xda462481eb074e 0x18e425d81c503ce 0x28dc192832304c6 0x17e405785a50c36)) (q (w 0x20e442588450fa6 0x18043778849008e 0x6407389bb18be 0x64e03c879305a6) (w 0x12a45db85ed14d5 0x317c17880f90a0e 0x2bc4dd80790326 0x52a03cc0e70032)))) (q (q (q (w 0x28dc16b822904ce 0x2be2ff86990c36 0x52e1018265128d 0x28dc05783230419) (w 0x642d2880d0c36 0x73442287d30bf2 0x192c0a586010dde 0x20e442480e70bfe)) (q (w 0x317c4dd884b008e 0x14fc0f984c0815f 0x123c51b414b8ab6 0xbc42f284a90d82) (w 0x1e4057855b0296 0x26ec16980471072 0x6642980e70032 0x2c0203cc4e3158d))) (q (q (w 0x19c4206837b15aa 0x6945cb40af86f2 0x6440f40e78356 0xfb403086468327) (w 0x53430e81db19b6 0x109c053804702fa 0x6ac0ae85e08357 0x13440c98217084e)) (q (w 0x11c00e860f0f62 0x7ce04985e083cf 0x64a0d5c6250355 0x1eca0f3c1e703e6) (w 0x743e287c90cb2 0x2cf200ec1e7008e 0x85c33741f38032 0x7405381f3041b))))))) (q (q (q (q (q (q (w 0x32c41441f383ce 0x217c41587e31326 0x640f982f1022a 0x7ce0f3853107f2) (w 0x640f98c5f106d 0x1a9c37483b4842f 0x3ac0b183210696 0x66457b806113ba)) (q (w 0x98c61084130172 0x48c088804b1962 0xf6c318861319f6 0x4742c6866f08e2) (w 0x74053821703ba 0x11c0f381f3053e 0xda40e281f6803b 0x65a025c35f06f6))) (q (q (w 0x1ac417b804b08ba 0xbac41e89bb008e 0x1dba025c01d0326 0x12c42087b505ee) (w 0x1ec400e81930266 0x194233404b90a6 0xe40cc827d08d6 0xbdc34881ab06e6)) (q (w 0x1c02381230d62 0x29c17581c30766 0xb8c1ec403985ea 0x18dc15c8059084e) (w 0x29c00380390902 0x7402589bb10a6 0x7fc0ea40398326 0xe601c808c8097)))) (q (q (q (w 0x11c467d82eb08b5 0x2912075c1dd05ea 0x154c0768b310e4a 0x21343d8874d04ee) (w 0x3ac038845d05ee 0xe40c981dd023a 0x3ac0c94133803a 0x7401c8133014e)) (q (w 0x132c1b682ae803b 0x7600e808c8073 0x832099cc3919cd 0x273409441ab814e) (w 0x10420eac207051a 0x32a20f3c35d05d6 0x3e421e83350616 0x26ec41e86c10826))) (q (q (w 0x7ce4b284a905ea 0x19ec1fc80470666 0x11ca0ffc01d0326 0xd4c106c5c905d6) (w 0x18dc0998b9f00b2 0x70a10bc01d0126 0x10ac03c827785d6 0x7410b805d097e)) (q (w 0x26ec0ff851280bb 0x183c049846083ff 0xd5210bc8530326 0xbd40f3851300ba) (w 0x7fc05383b3042e 0x1760c9801d07f2 0xbbc00684e30095 0x115c1d0404b803a))))) (q (q (q (q (w 0x14a0f3c35d0266 0x1764008405388aa 0xac4029837900f2 0x12c3ea82eb0026) (w 0x19ec003829f05d6 0x14e0c9801d00ba 0xba431285990331 0x7fe053812312b2)) (q (w 0xf0400a82a90251 0xae431b842707a2 0x146c0f3804b03fe 0x74023829f0126) (w 0x17402983b3014e 0x6ac33d40158326 0xb52025c0150326 0x19ea029c4250b72))) (q (q (w 0x2acc02983db014e 0x12c178848b16f6 0x64c00a81dd003a 0xbc42718ca48097) (w 0xbac17a8b97067a 0x540ee801d0096 0x33c4350404b8326 0x98c1bd8c21069a)) (q (w 0x33ec1a980ed0222 0x210433d80a7005e 0x77408e829f08f6 0xbe0c980150096) (w 0x9c40fb84070471 0x156c1758b97196e 0x64c00a81dd005e 0x5f40ae4015803a)))) (q (q (q (w 0x5200ec11f011e 0x6043b6401586e2 0x12e27f8192805f 0x24fa029c26b11e9) (w 0x1ba462f85d3101a 0x295c1e2884b0c1a 0x124c42089af0826 0x1bec33d80a310a2)) (q (w 0x12c4dd81930c0a 0x104c52b8747002a 0x21442498841135e 0x12c051801518e2) (w 0x12e0c989bb0cf6 0x1c8c42185fb0195 0xfe408b85f31082 0x155c4dd82f10a62))) (q (q (w 0x16e4443405d8096 0x48c572826f0b6a 0x210406588428127 0xbc429883f90126) (w 0x26ec34a805d0cf6 0x64c2f987230bf6 0x12e428804b0aae 0x368c20780ed195d)) (q (w 0x12c046405d813a 0x103c02d80fa8097 0x188a049c00f08d6 0x165411c8d030a5e) (w 0x2c0420640cb88e6 0xf14621839e81f7 0x45e4eb870f0b0a 0x57625882f70ee1)))))) (q (q (q (q (q (w 0x64c1fc81f306a9 0x32a0d5c0150096 0x2e5c53282eb07e6 0xbc40d5855b1a3a) (w 0xfe41aa8c5f12ca 0x26ec0258193002a 0x3474073401590a6 0x32e00a86aa8097)) (q (w 0x2b1421f813f0ed5 0x215c06f812316e6 0x183436f86c7002a 0x11c00c8821023a) (w 0x19d400f81d281cf 0x1c641b387950a66 0x2abc0738841101e 0x12a434b88631346))) (q (q (w 0x1bd436386ef0df6 0x183430086050dc2 0x208423c811d10c2 0x11c42e886510ae) (w 0x39e06580150032 0x1b2c25e802f0e95 0x20cc41a85f3034e 0x39c06580150032)) (q (w 0xdec4d48160805f 0x128425381ed0952 0x774337872500e2 0x5c600a81710246) (w 0x58425786291139 0x5c44208015114a 0x58606580e7005e 0x5c40b0866b0dc1)))) (q (q (q (w 0x213406580e7005e 0x1294130839c805f 0x48c00a86c10952 0xbc30782f513fe) (w 0x64c065812301be 0xdec4d4883e81cf 0x1c425084a70952 0x39c0ee80eb0e4a)) (q (w 0x32c091802f002a 0x183c00a8d630326 0x3ae00a81f081cf 0x3ac36082f71455) (w 0x39e0c9802f01ce 0x12a4252837b06d1 0x2543ae81230d82 0x7141fe80d912b2))) (q (q (w 0x540738b730e4a 0x64c065812301be 0x5bc30484a081d7 0x48c07581dd0916) (w 0xbc401781930196 0x5441f40eb81ce 0x16dc39e877a82c3 0xbc425582f7127a)) (q (w 0x177420c80151082 0x1b940b084190dc2 0x39c07588410be6 0xbe0c9802f0196) (w 0x48c35781dd07f9 0x2132073c01501be 0x5f4352402f805e 0x215c2378a5b1a2a))))) (q (q (q (q (w 0x1ba40c980cb0246 0x5401780471a82 0x3d2075c02f1292 0x11c42b86e102ba) (w 0x3ac4208193002a 0x3ac4a4802e81d7 0x1f82017c08d109a 0x782046c7e90aca)) (q (w 0xcc35740eb823e 0x48c28a83cf07fa 0x17ac33940f5802a 0xa54648415d841e) (w 0xbac0ee82f505e2 0xbc2ad81930916 0x1db425e848882df 0x5c60178019106a))) (q (q (w 0x118c01780350891 0x32c0178415012a 0x32c0c0846302e2 0x37c2304171805e) (w 0x69e20d89ae81bf 0x6ae477889f0eb6 0x5417680df0cd5 0x1a206fc19302f6)) (q (w 0x32c0b880df002a 0x37e3c7874c80d3 0x760c9801d08c1 0x3d4420860f09f1) (w 0x546a086e90326 0x6da0b8c01d008e 0x1d4a0dbc015008e 0x19445ec41d38f1e)))) (q (q (q (w 0x26bc0db81d303c3 0x740b88851095e 0x1a40c980f51082 0x207a00ec0cb002a) (w 0x32c04a85bd03ba 0xe6a00cc02f0032 0x171453c8a391ade 0x157c1798a490af6)) (q (w 0x4423a84cf06c2 0x46433b851d0e4a 0x5414a83470352 0x774065864d005e) (w 0x128433b831080d3 0x15142558123088a 0x77403482f11492 0x5402380190326))) (q (q (w 0x66017801d0196 0x32c0be81810345 0x7406f8018803b 0x179c3a740198d2a) (w 0x5402388570ee2 0x1a60d286ae803b 0x1ddc39f8a4b0f01 0x1294304895c81bf)) (q (w 0x1e409c895f0876 0x1c940088b9304aa 0x2dcc175814d08a6 0x121409180e70c4a) (w 0x3ac17a816f002a 0x5f400c802f0326 0x7840b041398196 0x1c406f84b10bba)))))))) (q (q (q (q (q (q (q (w 0x1354034814d02f2 0x3ac0bd817d002a 0x17cc37288410326 0x32c0b786150d8a) (w 0x1e02034c1390032 0x5363bb877b0aca 0x12c430686d70439 0x1a431280ed029a)) (q (w 0x4e4420860d0dae 0x32c0b7801502f6 0x2adc2f440698032 0xcf411c8d0314f2) (w 0x7640bc82eb0092 0xd8c357814f0722 0xbc0be812317e2 0x245a024c0150482))) (q (q (w 0x177406f4139994e 0x58409c807b0836 0x1b142f986e502fa 0x3b442080150c2a) (w 0x12400a824106c6 0x29e426685ae80f7 0x15e43078a770772 0x156c0be82cd05e2)) (q (w 0x11c0bd804900f6 0x540c98019005e 0x1d5a024c0690196 0x1ee3ac8ca70d1e) (w 0x740b0805380a6 0x17cc2ff88410dca 0x19340be817b01ea 0x32c03481930092)))) (q (q (q (w 0x6417b8192803b 0x2dcc06c84f08093 0x54023812301ce 0x9c2e0406981d6) (w 0xbb4209841508c6 0x543b784b10bba 0x21042f986e5005e 0x32c00e819300d2)) (q (w 0x9e00c816f0092 0x3d417b8a2b01f1 0x64c00c8027003a 0x11c0cc40278196) (w 0x11c1458852808f 0x64c017801505ee 0x317c00c801d004e 0x185c474401590a6))) (q (q (w 0x5641e80148033 0xd5c360401d8c22 0x143c20484130382 0xe3c2a483c506f6) (w 0x21844d181430522 0x218c434885d10ca 0x1bfc49985f30e1a 0x139a013c3f90c2a)) (q (w 0x200c52d83fb0282 0x297c29288370f96 0x145c4eb88a70aee 0x17fc4a185f30dca) (w 0x23a41c786151266 0x98c173402f91ee 0x7141ec825b08ba 0x127c36a404780aa))))) (q (q (q (q (w 0x1c40b682210186 0x94131822304b2 0x297c3e585b1038a 0x1c3428b854900aa) (w 0x24cc2ff89430be6 0x23dc01788e90c2a 0x126623886a804b 0x52034c2ab0029)) (q (w 0xcbc00a40cb8652 0x39e10a801481bf 0x52075c31b0029 0x55400a40f582b2) (w 0x4e60a8801481f3 0x520a0c31d0029 0xcb400a414382ae 0x5460a98014829f))) (q (q (w 0x520a9c31f0029 0xc5400a41558692 0x566105801482af 0x520b0c2130029) (w 0xc6400a416f8656 0x64e156801482e3 0x520d1c3130029 0xcc400a41a98422)) (q (w 0x70614b8014836f 0x520e9c5d50029 0xf7c00a41d996aa 0x79e5e1801483c3) (w 0x520f8cbff0029 0x100400a41f39776 0x82e603801483ff 0x52108c3bb0029)))) (q (q (q (w 0xf4c00a421388da 0x3260648014842b 0x5210bc4c30029 0x10e400a421d8f7e) (w 0x96626b80148483 0x52130cba70029 0x239400a426f9206 0xa2e228801484e3)) (q (w 0x52148c82d0029 0xa9c00a42958b36 0xa7e6b88014852f 0x52153c59d0029) (w 0x112c00a42a988fe 0x2de05b80148557 0x5201bc0370029 0x172c00a40f381e6))) (q (q (w 0xabe2f88014855b 0x52015c02b0029 0x1bc00a42b1883a 0xae6497801480df) (w 0x70a00ac6690029 0x25dc3a541c386b2 0x11e216ac8211066 0x88c11285090e02)) (q (w 0xb662f9870d0b12 0x3140638c010b9d 0xb6436a40c581fa 0xb74038856e818f) (w 0x1a644a1810715f6 0xdc052834085b3 0x2440b6824885cf 0x2462ff894300e2)))))) (q (q (q (q (q (w 0x14a2124cd1b11cd 0x70c1f08bbd00e2 0x70e142828904c6 0x1c2a00cc019114d) (w 0x34042e142e9841e 0x24d450340a5814a 0xc5c67d80331652 0xb5c41742ef800a)) (q (w 0xbfc20242f380aa 0x23f44e48d3f05f2 0x15447442ff82b2 0x1d8c22e8cfb038a) (w 0x98c280430b8d96 0x9c47e88f70616 0x24cc2f982ff11e2 0x7409882010c2a))) (q (q (w 0x13ac19f88e8804f 0xe3c2b984b507c6 0x148445386e114b6 0x1bfc2f986e511ee) (w 0x23f430087170c2a 0x6240c588d285ff 0xbc188c7a90617 0x11f447e85f30dca)) (q (w 0x237407843138262 0x2d433640f19192 0xbfc15e81a10b12 0x1aa4017804911ee) (w 0x149447e886b0bfe 0xc4c017c8f10d16 0x740988201004e 0x23dc02388e8804f)))) (q (q (q (w 0x2484098847d008f 0x17cc38686151266 0x1b940128310816b 0x11f4012c9210be6) (w 0x290a05ac0b50262 0xa6c17981c51036 0x12447b832102a6 0x17fc34c86a90be6)) (q (w 0x185443589211266 0x9c05a813111e2 0x188444c4027803a 0x9e01381548093) (w 0x7402340b58282 0x17cc386892108fa 0x2d409886151266 0xcfc412404782aa))) (q (q (w 0x9215ec82f1052 0x4c405a847d003a 0x14043d94025808e 0x88c112834a816b) (w 0x40c01f80c50daa 0xbc435862702da 0x9400e87cb106e 0x1aa44a187170262)) (q (w 0x9c09f85ff0c02 0xb52012c155008e 0x345a013c221020e 0x183431386df1a32) (w 0x107c461402f8fc6 0x98c2d084470fce 0x339c00b80a506f6 0x1c401e84ad0266))))) (q (q (q (q (w 0x17cc0838afb0042 0x1c5c2b485ff1286 0x1c644a9403d8c02 0x20cc04386410e6e) (w 0x345c07f81050f9e 0x5ac395816d0082 0x17fc4a187e3005e 0x1c5c2b485f30dca)) (q (w 0x434220402f8c02 0x1063c58893098e 0x8844b180ed09d2 0x2542023c5ff1286) (w 0x7c2bb808709a6 0x1b9440188f10a2e 0xe541a782010be6 0xfe4023807119ce))) (q (q (w 0x51c3488131016e 0x23a441b88c90292 0x3dc020401f91ee 0x5ac076883709d2) (w 0x250c05b8691003e 0xf441b401f8bfe 0xfe400f87e3005e 0x943e58131016e)) (q (w 0x1e3200fc155003a 0x11404180258df2 0x23c44538c230a2e 0x4c447b88c911d2) (w 0x183436385ff1286 0x1f2c41b86150dfe 0x7e00e801f02aa 0x19b2017c2890939)))) (q (q (q (w 0x149c161890d1006 0x11dc0f5849100e2 0x8a45df891f0a8e 0x21ac2808c4704c6) (w 0x17cc39185ff0d52 0xbc490802b1192 0x142c5df402f8056 0xbc3e5403d8056)) (q (w 0xbe098801d003e 0x2012020c289086d 0x98c2778c3b0576 0x169427e8a37045a) (w 0x275c2bb83c91006 0x1aa413988f10a2e 0xb0401e40478bfe 0x23a43b180470402))) (q (q (w 0x23243e580990056 0x74017804110d6 0x55400f802b0262 0xae1508640803f) (w 0x23c461185170049 0x13b430a86ff11d2 0x20c017c5ff1286 0x5542ff8943114e)) (q (w 0x743e588371192 0x118200fc131003e 0x10600f803d85ce 0x108c254829b0945) (w 0x1b8428b8549024a 0x225c46388bf1b3e 0x180438b86151266 0xf3a023c5e103da))))))) (q (q (q (q (q (q (w 0x9fc1194083824a 0x31a043c857112a 0xf2c19f80450df2 0x297c1bd8083010e) (w 0x250c031851703a2 0x24cc30686c70bfe 0x7b402486150dfe 0x5c00285f30e1a)) (q (w 0x12bc0b340838bc2 0x194c1e58a5b0832 0x1b941c78083113a 0x7b4024860d0d8e) (w 0x92041c5f30e1a 0x229412483cb008a 0x1b1c2ff89430106 0x7b430a86ff0c1a))) (q (q (w 0x9602385e1002e 0x4043dc829b0845 0x1edc43687b30d36 0x11c01287c10f92) (w 0x1854499806300e6 0x1c340f680490bc2 0x9447840458be6 0x22c2012c0450f96)) (q (w 0x69c45440458356 0x8ca023c8970eae 0x215c44a8049895e 0x110c30c40738fbe) (w 0x190431a86b70e0a 0x23cc27684f70df2 0x11c03983cb0b46 0x17fc4a18569008a)))) (q (q (q (w 0x185437f85f30dca 0x842023c6010e2e 0xc21182ef050a 0x30bc15a407381e6) (w 0x57400b8073008e 0x6d200bc063041e 0x2482023c0f902a2 0x4c400f8025002e)) (q (w 0x11f200bc1550082 0x85c13b40258262 0x1d8a020c2f508ba 0x18c020886b12f2) (w 0xb240a94041803a 0x10602081ec8107 0x42043c45d042d 0xbd417589cd00f2))) (q (q (w 0xbd410683d880f3 0xbac20240a5813e 0x103a063c2f502b2 0x224a079c0fb1212) (w 0x10ac0ea82af014a 0x24c2052c01d000e 0x54c03c82550c12 0x3b409f899905ca)) (q (w 0x250c00e822102da 0xae406380710bfe 0x74003809f0f96 0x3ce28b80f280f3) (w 0x24cc052807911d2 0x10400e81310c2a 0x1b0417b8d4280f3 0x9540c38930814b))))) (q (q (q (q (w 0x4fc1728153038a 0x250c110816d01da 0xae43e580710bfe 0x45c0798201013e) (w 0x1c09880a50826 0x18544998041003a 0x9400e88e900f2 0xba012c01f002e)) (q (w 0x229c20c85910702 0x1f2c47488f11192 0x4c401281ed003a 0x1943ee83f6805f) (w 0x75400884350b2e 0xa9c1eb87e905d6 0x225c05f875708c6 0x106039801d05ea))) (q (q (w 0xf2c28b82a30f19 0x1961e586f911d2 0x10414f84ed08fa 0x183436385ff1286) (w 0x7409886150dfe 0x5a424681368083 0x13b447088b10aca 0x168c27688f300ca)) (q (w 0x1042b488c9114e 0x1b7c37f87170f96 0x250c37286c70dae 0x17cc30686150c02) (w 0xbc00e81310bfe 0x554012801f002e 0x7e27288f8802f 0xcc01881e1084d)))) (q (q (q (w 0x29c05b837f0266 0x9600b82b10262 0x18645ed817b04e9 0x2324223883711e2) (w 0x26243f1801d114e 0x9415881310c02 0x13ea012c155002e 0x30842df402f89ca)) (q (w 0x5e2019cbdb0302 0x1184020c11f0142 0x2254017879a80cb 0x1e62017c8b11152) (w 0x1b2039c897003e 0xf6467d8199050a 0x1cc20c81ed0ce6 0x183436f802f077e))) (q (q (w 0x2840ed81d303fe 0x3d40a182e9023e 0xac4032813f0272 0x9400b803d00c6) (w 0xf62588562805f 0x1ad2032cbcd10ad 0xf40a6406d811a 0x2ddc28684d880e7)) (q (w 0x50c07a8139027e 0x3b4087807280f3 0x113c171829480e7 0x5c01280a7084e) (w 0xae40fc8152811b 0x1e52052c0c700c6 0x7141908701101e 0xb841ec826302a6)))))) (q (q (q (q (q (w 0x18c12c809b0426 0x104052409b8562 0x23400e80c70136 0xbc012813102aa) (w 0x1c2404041802e 0x1e44b840078562 0x1b7c131865b0142 0x1c28c860d146e)) (q (w 0x4fc03182b10262 0x31c0aa814301ea 0x5c01780250082 0x1f8c3d784b2800f) (w 0x9616282b6802f 0x842017c2bd1061 0xae2020c28304fa 0x104153825b03b6))) (q (q (w 0x47c0368b8e8083 0xbe400b406d81da 0x17f41bd81d708e6 0xbc442f81590fd6) (w 0x5c12b81e4802f 0x183409882f10dae 0x264c223873a802f 0x1b5c3f1887113be)) (q (w 0x95c2a240798c1a 0x105c03c837b0fd6 0xbc442f87e3002e 0x5e0aa80070262) (w 0x2f6c3d6861f0a21 0x5c30686e90616 0xa9414f408d803a 0x26e00385fd00e2)))) (q (q (q (w 0xb5c15d81a101e1 0x26c0e281d708e6 0x12d4315828106f6 0xbc400386330952) (w 0x17fc34c860d0d8e 0x7447b8501003a 0x20dc3f1861b11fa 0x56400e886b02ca)) (q (w 0x5540468131002e 0x32c0b78472802f 0x6dc06f8472811b 0x15b404681728137) (w 0x32400e83210b5a 0x5e003801702a6 0x12bc2bf40a182e2 0x2de0128016814b))) (q (q (w 0x1a400880870149 0x217c3f180b7014b 0x199c09882f11242 0x5c0508007003a) (w 0x14441858bda816f 0x3c612f80cb8eba 0x44187818d0195 0x1834374802500d2)) (q (w 0x743338017016e 0x2d205bc0a1000e 0xdbc140837b00f2 0x27c13180610126) (w 0x217c14382b70382 0x16b405282f1000e 0x248442f87e3003a 0x28400b80070b26))))) (q (q (q (q (w 0x29609882f1016e 0x1a6414d82d70431 0x1c2b681c50bfe 0x2d6098801705e2) (w 0xadc1ec82831b0d 0x2d40dc81d7079a 0x28400b8007014a 0x11646d0401782aa)) (q (w 0xf5403580e90566 0x2646a3842b06f2 0x5840ac80e7000e 0x62c43c406b806a) (w 0xfc40b140a18826 0x2840c8843b156e 0x17042dd82af00d6 0xb142ae82cb006a))) (q (q (w 0x10141548bbf05f2 0x1c00e83370512 0x39c1788159002e 0x2dec12b87ea80d7) (w 0x1faa050c0e70726 0x2960738cfb0a76 0x1704052825718b5 0x2d60ac80e7177e)) (q (w 0xfac1f389ed0329 0x82c2dc840d07aa 0x55c05a825304a2 0x1ac0b0801d006a) (w 0x5642a084050132 0x39c1788603055e 0x10c204cc007002e 0x1e2c3b185c1021a)))) (q (q (q (w 0x232400d80bf0582 0xabc40188dd114e 0x39c17880070732 0xd4435815f0f96) (w 0x1ac04c8017003a 0x282c00e883711fa 0x6e0738099003a 0x21ac04cc0491191)) (q (w 0x2de40188dd0f96 0x7400d88fd0fc6 0xaa40fc401b80d6 0x2ef2035c0070b16) (w 0x41c13183d91166 0xa2c04d821d01be 0x2fe1908291036e 0x5c00e806b02a5))) (q (q (w 0x1d4094406b8036 0x361c24183c306f2 0x6240c6813d09e6 0x4bc28f830d0276) (w 0xb1432d80db019e 0x162c00e8289004a 0x5e00d8007002e 0x98c16b81c504b5)) (q (w 0x23f42ff85010d32 0xa6c00e886b106e 0x5e00d806b002e 0x20ac3e780490fc5) (w 0x55200dc8211052 0x960a08017802e 0x41c0fe801f0f21 0x277a00fc7e30c4e))))))))) (q (q (q (q (q (q (q (q (w 0x198c20586dd09b2 0x12639581070cc2 0x2f6c024801b1069 0x2dc47e401b8fc6) (w 0x1f2c05e88368093 0x1c42f87e3003a 0x4c41788017027e 0x183437480f080d7)) (q (w 0x1d41a6886a80eb 0x5b4038865b04c6 0x19240128017027e 0x1ac2ff86a90c1a) (w 0x1ae00e87cb003a 0x20da03ac0ab0741 0x1f2a055c7cb0caa 0x2ac3f1401b8036))) (q (q (w 0xfd40e28071162e 0x74003825b0cb6 0x6a055c017004a 0x138c0e18375008e) (w 0x164c00e80ab0512 0x940358017027e 0x6e09882f1000e 0x1222055c0b31549)) (q (w 0x36406884a10952 0x308436d40b787ea 0x2ac0c6853b0f5e 0x12432d892104b6) (w 0x361c41b80b70fc6 0x1c32d83f51242 0xbc40358025002e 0x5e00e801b0262)))) (q (q (q (w 0xa24435850111f9 0x1ac00e801704c6 0x32408a401782aa 0x22da00dc007002e) (w 0x1b4448c84b300ae 0x98c1a686a10d46 0x2f2c0858035016a 0xc40da822b01da)) (q (w 0x8442a382ab06f6 0x292429f81cb080a 0x39c0ac816105e2 0x6c00e81dd023a) (w 0x1f2a012c007002e 0x98c28e80ed0aa6 0x11c412d829700e2 0x740ee811d004a))) (q (q (w 0x55400380170036 0x4ac060880a802f 0x1a405283050596 0x564283840505f6) (w 0xbc400380170142 0xc143d7401b81ce 0x28400d80711256 0x1c07382f1003a)) (q (w 0x20da00dc01702b2 0x963e585ff1992 0x12629e83bd0949 0x12429d84950b5d) (w 0x12633e80dd08a6 0x15e29e83bd1651 0x12402b853b0671 0xc1416580250fc6))))) (q (q (q (q (w 0x1a400e8161038a 0xbc4283840505f6 0x5c0ac800701ce 0x2e243bb40258036) (w 0x1b1c41b89631b0a 0x1f2c30682210c92 0xdec038830501ce 0x6c012854519f6)) (q (w 0x39c17882af003a 0x6e0ac8007002e 0x103422c82bf07a9 0x18409580b901ba) (w 0x1a407182fb060a 0x2e3400f402582ae 0x740b080250f96 0x141c20282af00d2))) (q (q (w 0xe407382f102b2 0x1c00d8253002e 0x1c342d888f6804b 0x151c01282630be6) (w 0x7400d82510a7e 0x6e00380e705e2 0x41c012cdb30b41 0x1f8c1bd87cb106e)) (q (w 0x740ef83990a8a 0x6c07382f1000e 0x7e00f87ca8037 0x49a00dc1410035) (w 0x2fa024c1e90c5a 0x27c0d94057829e 0x740f988050462 0x1c00d80c90b5a)))) (q (q (q (w 0x1ae162815280c3 0x28606485ad00ae 0xb3c24184a909e9 0x12a401040a58642) (w 0x2940a982c70906 0x13cc5ed87cb10d6 0xbf43d785ef0fc6 0x28417d82990126)) (q (w 0x6d40e0809f04c6 0x1f8c22f8061037a 0x7406485ad0092 0x18600d8007002e) (w 0x54c0f885c71489 0xe4c2a18011036e 0x17fc16c88368127 0x8840838836813f))) (q (q (w 0x58c5ce8af700e2 0x743e5809f046e 0x15c0a9829b010e 0x1f8c09882f10b5a) (w 0x4402b8153019e 0x1f8c09882f10b5a 0x6c00380170126 0x281202bc0610016)) (q (w 0x1c00e84c517b6 0x23401385f68127 0x27c3e540278642 0x1c401381530536) (w 0x652013c25b0cb6 0x1f8c043802704f6 0xbc42d680110126 0x4c4003801d0036)))))) (q (q (q (q (q (w 0x20a013c06100ae 0x6c030802700d2 0x3439c897c804f 0xc840db814f0516) (w 0x13240b1405783e6 0x128414684a900ce 0x20da030c1b7002e 0x1a64033c7cb096e)) (q (w 0x1f8c5e581c50bfe 0xa6c2e380cf00c2 0x440db815303e2 0x4c417885ad00ae) (w 0x9c00d8007003a 0x5bc006807480af 0x1bd2030c21504be 0x8d4118808b0afa))) (q (q (w 0x2f6c03083450366 0x1860038017003a 0x4411880710f05 0xf92008c01d00c2) (w 0x7c42e384a10952 0x745ed801102a6 0x1c17885ad00ae 0x4c430686e90036)) (q (w 0x440a94061804e 0xbc42d6802700ae 0x4600d80070262 0x714008829b00cd) (w 0x18434c87e31796 0x7409882f10bfe 0x1aa008c027000e 0x4600d80110592)))) (q (q (q (w 0x1acc3f18107038d 0x3e402487d10742 0x4c4178800702a2 0x2c5c02440278022) (w 0x124075801e8093 0x7409882f1004e 0x7e008813f000e 0x15341e58bcf0cc9)) (q (w 0x9840d286b30e42 0x1c0a880f912f6 0x2b344534027827e 0x19240b68071042e) (w 0x9c1f787cb0c1a 0x7409882f10b5a 0x4400f813f000e 0x2f6c52a40278036))) (q (q (w 0x4fc30686df0093 0x7c01380470262 0x2e2a008c01d0022 0x440ef83d90192) (w 0x460aa80070036 0x35c0f880d107e9 0x17241dc888f1a6a 0xcf411c8d0309c6)) (q (w 0x554178860b04e2 0x6e0038131003a 0xcec3f189ab1191 0x54c09f804705da) (w 0x6ec23184a9058a 0x6c0de82c9177e 0x82c305837b03be 0x156c09882f1164e))))) (q (q (q (q (w 0x5c00e801102aa 0x1040cb4011800e 0x31c17b806305ca 0x44003801703ba) (w 0xc8448e821c8037 0x6c07682e102a6 0x96c1318071023a 0xbac0fb80c705ea)) (q (w 0x44003801703ba 0xb94020818e8037 0x6c3e5855301da 0xbdc08e8063003a) (w 0x31c12d826300e2 0x77400b82eb03ee 0x1aca00dc011000e 0x54403885290122))) (q (q (w 0x96c131811d00c6 0x6c027813f018e 0x77400b82eb03ee 0x56a00fc0070022) (w 0x7c2948177055a 0x47400d813f009e 0x31c12d826300e2 0x77400b82eb03ee)) (q (w 0xcf200dc0070022 0x31c12d801b09c6 0x440ee82f505d6 0x7c2008c007002e) (w 0x5e05384270462 0x1c0ac856b0365 0x6e008814301ea 0x5f43ae817b1235)))) (q (q (q (w 0xac43f1860d0dd2 0x9e04a8216803f 0x5c00e801f1395 0x9c0de81590036) (w 0x1c00882b100de 0x744ad401f82aa 0x9c098860d0d8e 0x172403881bd002e)) (q (w 0x6c158806f02b2 0x44158800700de 0x60427c4017803e 0x5e00b81548037) (w 0x4c405382f119ad 0xac4037815908e2 0x1c00b81dd0022 0x34fc2df400782aa))) (q (q (w 0x355c127401197b6 0x26043e588370152 0x2c1c21640178c2a 0x1f8c3fd8a46803f) (w 0x2f6c2df84a9003e 0x20dc0c6818b003f 0x5c464860d0c92 0x7400382010f96)) (q (w 0x23c46368d28802f 0x7441b88f711d2 0x2322013c6151266 0x63441b87cb003e) (w 0xebc474401f829e 0x294c2e84041906e 0x11e300864505ae 0x7c0a9829b0081))))))) (q (q (q (q (q (q (w 0x19143068649003a 0x53c3a0401f8c02 0x1d8a020c60d0c92 0x20dc3e588e9037e) (w 0x1d040c480471066 0x7c02081530536 0x5c00e860d0c92 0x10c0b64017800e)) (q (w 0x2524435401f8442 0x10e14e82d68083 0x11e00e804111ed 0x5e00b804f800e) (w 0x177c34481ad0b99 0x22d202bc6b90002 0x15dc0e783dd0c6a 0x18544c0824f13ae))) (q (q (w 0x19240ce801e80c3 0x7e30a89810c1a 0x814101863d043d 0x145c3788551026a) (w 0x24cc40188dd11e2 0x19140e680430c2a 0x148c0d740678c02 0x145c694863f0aa2)) (q (w 0x31408182050406 0x8840ce867f003e 0x1c5c30a89331302 0x180432281cd0086) (w 0x1d6219876280df 0x2bc5ca83730ea2 0x1dc45386151266 0x7340378071010a)))) (q (q (q (w 0x190467b406f800e 0x31408181ef040a 0x1c5c11087330cfe 0x24cc0e685350c02) (w 0x33143b040878c2a 0x21c0428077114a 0x92447785350a8e 0x16940e6806f0ffe)) (q (w 0x23a400386151266 0x2141bb88a480df 0x21c3b0837b00e2 0x924477878f13fa) (w 0x169403387ff10d2 0x23a4033c6151266 0x54a037c00700de 0x1bc3e5408b9262))) (q (q (w 0x5c098883700df 0x331c1c2408d803a 0x7344fe8535074e 0x17d41bd8ad68123) (w 0x1f8c14684a1094a 0x1c0e680ed020e 0x7c28b80868127 0x7e30a8981033a)) (q (w 0x2bc1b9809305b5 0x180432286151266 0x229c0038071039a 0x17e42d2801f010a) (w 0x1f2c4748087800e 0x5c046801d0262 0x7bc3208da4802f 0x13741268023074e))))) (q (q (q (q (w 0x10cc079408d8de2 0x7400b88368127 0x63402a8788802f 0xbec013409588fa) (w 0x27e1d381c8804f 0x11a050c01d11d1 0x5c0038131004e 0x11e0e6824a804f)) (q (w 0x218a052c0fd0ee5 0x82417d82250696 0x19e435e80910a2e 0x204042863b0c82) (w 0xfc0cf81cd014a 0x11c39987cb007f 0x24cc2f986a1002e 0x28430086450c2a))) (q (q (w 0x9c098806f000e 0x218c049874e8123 0x14d2049c0711762 0x99c132835b18aa) (w 0x20403e80770126 0xaec0de80a5003e 0x191430a89330b4a 0x7e13181cd0c02)) (q (w 0x1ecc133826519f1 0x7c3d587bd10da 0x1bc2fc809105f6 0x9c2d280170576) (w 0x73409886151266 0x86400e80070142 0x3dc6a88758802f 0x183432486270f9a)))) (q (q (q (w 0x722013c13f000e 0x1bc43a287610a9e 0x1d4423e84331a52 0x21a037cb95039a) (w 0x2bc1b9806f05f6 0x1c0e686151266 0x1bc42a581c880df 0x7343ad87451a52)) (q (w 0x27f404f85348123 0x185449987f9019a 0x131c3b44093839a 0x152c1bd81c9094a) (w 0x3b423e8d290de2 0x24404a81cd01ee 0x1854499806f0126 0x189c07b87cd04d2))) (q (q (w 0x1f8c0b6807d00e2 0x4fc30686490e56 0x5c0988027039a 0x27c378406f800e) (w 0x1bc44f87df1a52 0x18544998027039a 0x5b403e862704d2 0x4fc098860d0c92)) (q (w 0x11a013c007002e 0x17e4043801f007e 0x24cc2f986a100ce 0x23a40b686450c2a) (w 0x4fc3068649004e 0x5c00381310c02 0x7c0208092803f 0x5b403e802711d2)))))) (q (q (q (q (q (w 0x5c09f82690c4e 0x1c098860d0c92 0x4d437840178f96 0x7c1228a36803f) (w 0x8c31f4027839a 0x2ce416b82db0542 0x192c0218027049a 0x7c10285ff0d32)) (q (w 0x5a00fc1cd0de2 0x217a00bc219003a 0x2e2c1d640238072 0x229a011c0070046) (w 0xf1c1c44027810a 0x299c1ff84ed0746 0x14c401ccc231192 0x1c0ce8afb0d8e))) (q (q (w 0x40c07e85ff0c96 0x229c30686490442 0x1c00e8017004e 0x9e00e87cb0262) (w 0xe5c2238c110755 0x1dc3b182f11192 0x1f8c0838afb00e2 0x1b5c09882f10046)) (q (w 0x8e003860d0c92 0x12641c3836b078d 0x1e44ef83a5090e 0x1f8c30087170042) (w 0x7401180268043 0x28f45914023802e 0x7d41be403f9192 0x82020cb7b15ca)))) (q (q (q (w 0x1f43f1810707f2 0x138429882210102 0x1f8c083801d0046 0x9c09882f10082) (w 0x743e58007002e 0x2ab200bc01d106e 0x1cd4370862f01da 0x8643288570832)) (q (w 0x215c5d8822710b1 0x18c435402390ca 0x25240108022804f 0x23dc003801700c6) (w 0x1a02010c683003a 0x54c126813f0eea 0x98c147822f174a 0x340c17182df01ae))) (q (q (w 0xd440e282eb067a 0xbc400e8b9705ea 0x1c01080170262 0x4dc07783428047) (w 0x190417b829b0d9e 0x7140e782e50002 0x3b4061849f011a 0x9a40a2864b0e2e)) (q (w 0x268c2ff86010e6a 0x1f5c42e886310c2 0x17e403188571762 0x184121808c8003) (w 0x6740618517093e 0x23c4021c5ff0c96 0x9a439a85f904ca 0x16944748085146e))))) (q (q (q (q (w 0x169400088a70262 0x1c011801d0262 0xe2000c021002e 0x21461188c90d0e) (w 0x1b1c324801d0a62 0x1cd413480c30c1a 0x2142ff864b033a 0x8e0988485000e)) (q (w 0x23f445c889b0aa9 0x2142ff864b033a 0x42d280270046 0x5c010801d0a62) (w 0x8e00e88a7000e 0x10a013cdad002d 0x23bc47388f504ca 0x17fc04282690e6a))) (q (q (w 0x1bc41c080568073 0x99c24f80610486 0x23c447a851704ca 0xe400e88e911ba) (w 0x1cd4134819d0186 0x1aa42d282d3010a 0x180438b85ff0c96 0x5c098829f000e)) (q (w 0x9c00080230042 0x352447a40018d06 0x8600380630bfe 0x22a011c94911ed) (w 0x4fc131820105be 0x192c0b688f5049e 0xbc45cb81c50ab6 0x1dc03a80fa8073)))) (q (q (q (w 0x842ad803900e2 0x19242ff8131000e 0x7400b80010c1a 0x8c0034021804e) (w 0x23c402188e88047 0x8840b688f504ca 0x183432485f9000e 0x15d201cc5a50bfe)) (q (w 0x9142e085370b0a 0xf1451b8263048e 0x103c206854706f6 0x1c403b807501f6) (w 0x9c01080230072 0x181437786fb003a 0x4c400080070c02 0x8e16f81528043))) (q (q (w 0x2162013c43300bd 0x200c04c40398d76 0x12a446a404391fa 0x2b942a388fd098a) (w 0x11e09882f1003a 0xfe4031885d0071 0x22e201cc0470a62 0x180438b85690086)) (q (w 0x5c00e80470072 0x118201cc0010042 0x40108039047a 0xdc2304043802e) (w 0x400b80390086 0x22f2000c6830042 0x5e200bc1810112 0x400380ad0a5a)))))))) (q (q (q (q (q (w 0x1b5c13a88368043 0x4c467340378fc6 0x274c05180310073 0x4842eb40038006) (w 0x2f6c47c88c88063 0x79a021c7e3003a 0x11e0058181015a 0x17fc0e6869904d9)) (q (w 0x12c4e086b507fa 0x17e0a5800680af 0xb741c0802b0c9d 0x268c0e689fd0ee2) (w 0x180434c86ef10c2 0x208442b885b0bfe 0x1e02015c7d710ba 0x232c3f888bf0b1e))) (q (q (w 0x19e65e82da80c3 0x19c03081cd05b5 0x1bec2ff8699005e 0x1ac183402f8c0a) (w 0x29641d88955170e 0x16fc37a84a90826 0x1d8a030c01d040e 0x2f6c0be80678f1e)) (q (w 0xbc100801d00c2 0x44c01d81310056 0xbc402f83fd01da 0x400380570262) (w 0x1414468402b809e 0x1f843e886b50262 0x12c0da81b10366 0x106c48d402f800e)))) (q (q (q (w 0x6201dc7770e7e 0x4c417882cd003a 0xac3f1802f002e 0x23ea00bc04f0002) (w 0x741038bdb140a 0x2cc1db853908a6 0x5e405680b102fa 0x1e2a015c00b0236)) (q (w 0xbc402f801d007a 0x11c01587e30262 0x13c0008007002e 0x234c0be8010802f) (w 0x256a008c60d0dd2 0x44c0bc80710302 0x1b1c000801d0022 0x4609880170c1a))) (q (q (w 0x5e00e81e31795 0x23c441b850511d1 0x1f8c00e8017114e 0x1c09882f10022) (w 0x308406a4011809e 0x1f8c00d80178fc6 0x4845fb83ce8037 0x23c00c402b800a)) (q (w 0x17c30686d700e6 0x1f8c00e82f1009e 0x400881310056 0x6432e801a8033) (w 0x44000801d0056 0x660be80328023 0x1440cc809b0045 0x2fd417a82f7172e))))) (q (q (q (q (w 0x256416983fd1382 0x2b8419e401b8246 0x75405682f50ab6 0x6c005824105d6) (w 0x44ac804f000e 0x1c45fa89d48037 0x86c04184728047 0x9041378a131492)) (q (w 0x8c0058193008e 0x400389590036 0x44098801d05e2 0x2ec2e0401b809e) (w 0x6dc11a823b17b6 0x1b400681a902a6 0x183436b811905c2 0x14c3c787548047))) (q (q (w 0xae404488671146 0xd9417b81790536 0x17fc30087170046 0x1c1a882eb05ea) (w 0x4c400e82f10002 0x8e00d804f0022 0x4088801911a5 0x2752017c60d0dd2)) (q (w 0xbc0bc80710032 0x74000801b0046 0x1d5200cc0110262 0x28dc135875300f6) (w 0xbc41a882f700ca 0x22bc5ed86ac8037 0x1140bd88951152 0x183437488d309f2)))) (q (q (q (w 0x15a42ff864b033a 0x6c5c586010e2e 0x5e4038802d079e 0x64002811f011e) (w 0x4409882f1003a 0x160278001000e 0x9c00682cb0ef1 0x4a43a88d0b03f6)) (q (w 0x46c014805b09e6 0xdec1c58a170936 0x60421986bf02f2 0xeb4000817d012e) (w 0x21aa008c00705e2 0x1c00e801100ce 0x460028131009e 0x66014837b079d))) (q (q (w 0x1d2c5b4865f0029 0x6e2ff869904d6 0x435f837b0049 0x103a011c0ed0fc6) (w 0x5ec4d88bdb0e4e 0x5d430686e9172a 0x8d40a94025825a 0x159c2e085830526)) (w 0x21ec1cf8b0107d2 0x279362 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,13020414067),(1,113810125045895),(2,927848188752380019),(3,1589294),(6,98967590600843),(8,64986921005778111795609715),(10,6567734480320497762318),(11,9298276023517161128051),(12,38884584363286857718820671748825833519),(13,569507429878313120867346145294),(14,253),(15,284758551601791829441945919522),(16,5111699596603951400840432465264755),(17,623994625476602255290250961011),(18,343044673596332356119484106780753792221318),(19,12656163644457237905053627830226334003166865364152217234358319),(20,4746653354684074017435684610555951),(21,968361341394935923),(24,968387730009546867),(26,1941675),(27,15828441440008851882099),(28,113812742193290),(29,106394770212925612774580248),(30,8486430115492908425241),(31,103372455853074307101679638),(32,8523413693780991590447),(33,117658214096922),(36,12766281934769793237018),(38,12987588791868121546806),(39,16107716800),(42,108203325485551235583762470),(46,103370832354918000979804247),(47,9187564043226314195126),(49,1581239),(52,12148170899),(63,421991512071680322785528139398439475011622),(84,1135033553625931815),(86,7600707155339020124207),(112,9799024774),(114,15828441458702160167056),(121,59488064575352934304170806822050816103),(122,10671579275),(152,235),(156,10671595675),(161,10671579283),(169,103366039781530),(170,114),(183,12953559213),(205,80273610948643),(209,1548467),(212,11611234443),(216,873791246241448070),(217,873793445264703622),(218,873797843311214726),(219,12684992669),(236,819742553758810166),(241,76171219020307545581469743),(246,1966192),(249,6936795525814429106322),(286,968387731620159603),(287,1585399020699910232),(302,9150553448289477115993),(310,170434436194342),(316,9298122896729770688599),(348,873798945037435014),(351,66498484158208914511577236),(360,1135041810500395123),(376,15705333875),(385,69823399115048315239088262),(424,623997044324473768516387455091),(449,9298280541962477576307),(463,8486466158589753508040),(469,8523413684433464639535),(470,69823804979453883109654575),(513,8707800057076181770287),(514,98967590625448),(532,138551418413149),(535,118761685672083),(542,75264266383184387462783180),(544,623997044287575771271648575603),(574,1917034),(621,1558296054712582170),(646,702641815480746077),(692,203424013377637),(705,1053939631060500527),(735,753752),(761,413),(767,432),(768,420),(774,428),(795,8486466158039661658246),(805,3547439),(838,74962293200719307437891782),(840,1121514518608420979),(844,3547447),(847,80273610948709),(852,3547457),(858,1035908187906162790),(861,614076292168100677646960672832),(864,720976),(875,3514711),(879,3514715),(884,3514721),(887,3449191),(890,753744),(907,3449203),(911,8486466158589753491595),(912,1053922586415644778),(915,23624032348),(942,131955220938833),(959,113812741693515),(1000,819735405792378934),(1004,864778550032515136),(1009,1753174),(1085,1053956675907190982),(1126,1035926881885814886),(1161,1117024659184681049),(1165,1585405617500774480),(1192,193521630543889),(1240,1035945575462789254),(1264,968387730009702535),(1278,13208332681418425950255),(1307,532528),(1341,932332544376094859),(1430,1116992773347287094),(1467,87421577379930),(1475,9187577545776375971992),(1482,9298244509316563935374),(1483,1121528813870399654),(1517,16912711773),(1528,7932924197847889428614),(1533,8855473062466562695215),(1549,4746653366473609831164455358578822),(1552,136353804386393),(1571,21475369020),(1624,114363102224523),(1684,108203104088588605979025455),(1697,138552827641945),(1750,1499200),(1751,932345738851205255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574537 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xb61b6843d0705 0x34c48d8413004e 0x17c012800b0212 0x183437482f1000e) (w 0x4400e80230fc6 0x40028131009e 0x183436b80ed007e 0x8e00e80110fc6)) (q (w 0x21ec0d180cf057d 0x26c41cf8c1b004e 0x66448d8413005a 0xbc402f87e3000e) (w 0x100c51b4025809e 0x26c41cf887b07d2 0x5ec5ed8727005a 0x1c02f886b004a))) (q (q (w 0x183437482f1009e 0x5e404b80e1003a 0x4c4008802314f6 0x1702012c001000a) (w 0xc22013c0350b06 0x157c013815300d2 0x78c1d5853f080e 0x14c435d8c470642)) (q (w 0x17fc35482f107f2 0x28da016c17914f6 0x94016886b0036 0x1c404b856901c2) (w 0x740118a7b02f2 0x443f186010e2e 0x140278001000e 0x1400080030262)))) (q (q (q (w 0x408c80e08007 0x6e1718b968023 0x1b04209805d1171 0x8e610860d0dae) (w 0x54c00681b70331 0x16417582f50866 0x6c5ca86370e3e 0x27400e802305c2)) (q (w 0x409181110022 0x1409882f1009e 0x546d640118006 0x714003817900e2) (w 0x4453d82b905ca 0x36bc00280030002 0xe00080050006 0x183436f801d0091))) (q (q (w 0x1609c813f0262 0x1c82008c0010006 0xc0c466801f0262 0x6c40da81b30336) (w 0x1c0ec87d90d3e 0x4001814301ea 0xe5401c40158022 0xc07a80150146)) (q (w 0x2fc200ac0110002 0x50c07a8015047a 0x4600880010006 0xc09c813f0085) (w 0x1012001c0110002 0x460d4830105f6 0x18c0de816f03e5 0x5417d800c802b))))) (q (q (q (q (w 0x461808011001b 0x8400880e50c19 0x40c1801d030a 0x61400040118006) (w 0x5e40c280ac802b 0x1c008800b0236 0x2f6a008c0030002 0x1d7401b86f50312)) (q (w 0x18c306801d030a 0xd440c180168037 0x7417880630002 0x60c01d40178006) (w 0x6c00a8017007a 0x17cc372801d0002 0x4c403180110fc6 0xac00040118006))) (q (q (w 0x60c13c40118022 0x4400e87e3030a 0x400280030002 0x12a403f8440800b) (w 0x1a6430686e9047e 0x13405486910bfe 0x46031860d0dd2 0x244c4a880550ec1)) (q (w 0x2a4008823f04ba 0x18343748bdb009a 0x18c23e86010dde 0x1c17883ad003a) (w 0x614098818300c6 0xc00289e102fe 0x73413640118002 0x17fc34c80190d6a)))) (q (q (q (w 0x564f082f1075a 0x1f42006ccb10019 0x1bd4209800d002a 0x18c00089e1000e) (w 0x740bf8bdb0602 0xc00080050262 0xdec04e8028801b 0x974209868d01e6)) (q (w 0x180437785bf0dea 0x4400682f1075a 0x7423e817f17b6 0x60c4f08063000e) (w 0x400180050262 0x1bd42d58d28801b 0x134054824d17f6 0x192c30686e903da))) (q (q (w 0x2f6c30086ef0bfe 0x54c1688b868023 0x1284217802708a6 0x2cb2005c00b00c6) (w 0x1a3428b837b13fa 0x12a4209800b04ba 0x180437785bf0dea 0x1c4008806308fa)) (q (w 0x5fc08d8bdb02f2 0xeb400e8185001a 0x278409882f108fa 0x18c00080070306) (w 0x1dfa005c0050006 0xa426d86f506f6 0x3d409f8b770a1a 0x183436f81430272)))))) (q (q (w 0x4c401882f10082 0x18c00080070016 0x16fa002c0050006 0x60c214801d1a86) (w 0x40018005003a 0xe004800182aa 0x2002c00f0001 0x1400180e10026)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h29 h31 h48 h55 h59 h62 h80 h92 h109 h112 h125
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574537 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4014,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,(R Z1983 u55 55),(R (R Z3096 u28 28) u59 59)⟩,⟨⟨Z317,Z4093,Z317,Z317⟩,Z1213,(R u98 Z2163 98),Z3542⟩,⟨Z528,(R u92 Z1438 92),(R u63 Z2396 63),Z3809⟩,⟨(R u80 Z808 80),Z1765,(R u125 Z2744 125),Z3934⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4035,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1076,(R u48 Z2026 48),(R u125 Z3212 125)⟩,⟨⟨Z343,Z4110,Z343,Z343⟩,Z1251,(R (R Z2219 u111 111) u123 123),Z3614⟩,⟨Z556,Z1500,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),Z1799,Z2804,Z3956⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4054 u29 29),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1129,Z2067,Z3327⟩,⟨⟨(R u1 Z414 1),(R Z4128 u109 109),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1305 18),Z2253,Z3682⟩,⟨Z619,Z1546,(R Z2643 u119 119),Z3896⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),(R (R Z2909 u119 119) u128 128),Z3975⟩⟩,⟨⟨⟨Z277,Z4073,Z277,Z277⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2119 34),Z3462⟩,⟨⟨(R Z484 u2 2),Z4153,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u92 Z1370 92),(R u48 Z2330 48),Z3745⟩,⟨(R u80 Z712 80),(R u98 (R u65 Z1694 65) 98),Z2681,Z3916⟩,⟨Z963,(R u34 Z1917 34),(R Z2990 u62 62),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4019,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1048 u29 29),(R (R Z2005 u111 111) u119 119),(R u92 Z3117 92)⟩,⟨⟨Z328,Z4097,Z328,Z328⟩,Z1217,Z2174,Z3559⟩,⟨Z539,(R u92 Z1442 92),(R u63 Z2402 63),Z3817⟩,⟨(R u80 Z815 80),Z1770,Z2757,Z3938⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4040 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1087 18),Z2034,(R u63 Z3269 63)⟩,⟨⟨Z347,(R Z4114 u109 109),Z347,Z347⟩,Z1265,Z2223,Z3619⟩,⟨Z560,Z1527,(R u98 (R u82 Z2577 82) 98),Z3863⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),Z2875,(R Z3960 u62 62)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4059 u29 29),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1141,Z2077,Z3337⟩,⟨⟨(R u1 Z423 1),(R (R Z4132 u62 62) u109 109),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u92 (R u82 Z1325 82) 92),Z2265,Z3688⟩,⟨Z633,(R (R (R Z1629 u16 16) u28 28) u31 31),Z2652,Z3900⟩,⟨Z926,Z1860,Z2922,Z3979⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4077,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1188,(R u34 Z2131 34),Z3467⟩,⟨⟨Z504,(R Z4157 u62 62),Z504,Z504⟩,(R u92 Z1423 92),(R u48 Z2344 48),Z3762⟩,⟨(R Z746 u16 16),(R u98 Z1731 98),Z2696,Z3920⟩,⟨Z969,(R u98 Z1937 98),Z3001,(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4024 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,(R (R Z2010 u111 111) u119 119),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z332,(R Z4101 u62 62),Z332,Z332⟩,Z1226,(R Z2195 u59 59),Z3574⟩,⟨Z544,(R u92 Z1446 92),(R u48 (R Z2459 u16 16) 48),Z3830⟩,⟨(R (R u80 Z825 80) u112 112),Z1780,Z2783,Z3944⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4045,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1107 82),Z2044,(R u63 Z3273 63)⟩,⟨⟨(R u80 Z387 80),Z4119,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1277,(R u48 Z2230 48),Z3635⟩,⟨Z564,Z1534,Z2594,Z3880⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),(R Z2884 u55 55),(R Z3965 u29 29)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4063 u29 29),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1156,Z2093,Z3412⟩,⟨⟨(R u65 Z443 65),Z4144,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1332 82),Z2283,Z3716⟩,⟨Z647,(R u80 Z1646 80),Z2656,Z3905⟩,⟨Z937,Z1882,(R u125 Z2943 125),Z3984⟩⟩,⟨⟨⟨Z300,Z4082,Z300,Z300⟩,Z1197,(R u98 Z2145 98),Z3495⟩,⟨⟨Z515,(R Z4161 u62 62),Z515,Z515⟩,(R u92 Z1427 92),(R (R Z2377 u109 109) u112 112),Z3789⟩,⟨(R u80 Z751 80),(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3925⟩,⟨(R u82 Z997 82),(R u98 Z1944 98),Z3013,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4030,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1071,(R u48 Z2019 48),(R u125 (R Z3175 u109 109) 125)⟩,⟨⟨Z336,Z4106,Z336,Z336⟩,Z1234,Z2205,Z3579⟩,⟨Z550,(R u125 Z1491 125),Z2525,Z3840⟩,⟨(R (R u80 Z829 80) u112 112),Z1792,Z2799,Z3949⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4050 u29 29),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1115 82),(R Z2058 u112 112),Z3319⟩,⟨⟨(R u80 Z399 80),(R Z4123 u62 62),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1286,(R u48 Z2240 48),Z3642⟩,⟨(R u92 (R u80 Z597 80) 92),Z1540,(R (R Z2620 u55 55) u59 59),Z3884⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2904,Z3970⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4068,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1176 u95 95),(R Z2111 u109 109),Z3437⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2299 u61 61),Z3724⟩,⟨Z658,(R u34 (R u1 Z1668 1) 34),Z2673,Z3912⟩,⟨Z952,(R u34 Z1906 34),(R Z2962 u123 123),Z3988⟩⟩,⟨⟨⟨Z309,Z4089,Z309,Z309⟩,Z1208,(R u98 Z2154 98),Z3521⟩,⟨⟨Z519,Z4165,Z519,Z519⟩,(R u92 Z1432 92),(R u63 (R u48 Z2388 48) 63),Z3800⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R Z1745 u66 66) 98),(R u125 Z2731 125),Z3929⟩,⟨(R u82 Z1009 82),Z1958,Z3071,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4015 u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1027,(R Z1984 u55 55),Z3111⟩,⟨⟨Z318,Z4094,Z318,Z318⟩,Z1214,Z2166,Z3543⟩,⟨Z529,(R u92 Z1439 92),(R u63 Z2398 63),Z3810⟩,⟨(R u80 Z809 80),Z1766,(R Z2749 u119 119),Z3935⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4037,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1077 18),(R u48 Z2028 48),(R Z3229 u128 128)⟩,⟨⟨Z344,Z4111,Z344,Z344⟩,(R Z1256 u29 29),(R Z2220 u123 123),Z3616⟩,⟨Z557,Z1512,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1800 34),Z2805,Z3957⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4055 u29 29) u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1130,Z2070,Z3328⟩,⟨⟨(R u1 Z417 1),(R Z4129 u109 109),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1306 18),Z2257,Z3683⟩,⟨Z620,Z1548,(R (R Z2645 u119 119) u123 123),Z3897⟩,⟨(R u82 (R Z916 u66 66) 82),Z1850,(R (R Z2910 u119 119) u128 128),Z3976⟩⟩,⟨⟨⟨Z281,Z4074,Z281,Z281⟩,Z1182,(R u34 Z2122 34),Z3463⟩,⟨⟨Z491,Z4154,Z491,Z491⟩,(R u92 Z1375 92),(R u48 Z2331 48),Z3756⟩,⟨Z722,(R u98 (R u65 Z1695 65) 98),Z2682,(R Z3917 u62 62)⟩,⟨Z964,(R u34 Z1922 34),(R Z2991 u62 62),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4021,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1051,(R Z2006 u111 111),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z329,Z4098,Z329,Z329⟩,Z1218,Z2179,Z3560⟩,⟨Z541,(R u92 Z1443 92),(R u48 Z2446 48),Z3823⟩,⟨(R u80 Z817 80),Z1777,(R Z2778 u62 62),(R Z3939 u62 62)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4042,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1089 18),Z2040,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z348,Z4116,Z348,Z348⟩,Z1267,(R u48 Z2224 48),Z3620⟩,⟨Z561,Z1528,(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),Z2878,Z3961⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4060 u29 29),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1151 u31 31) u55 55),Z2080,Z3339⟩,⟨⟨(R u1 Z424 1),Z4141,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u92 (R u82 Z1328 82) 92),Z2269,Z3691⟩,⟨(R Z643 u29 29),(R (R Z1630 u16 16) u31 31),Z2653,Z3901⟩,⟨Z934,Z1866,(R (R Z2933 u59 59) u61 61),(R Z3980 u62 62)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4078 u62 62),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1190,(R u34 Z2134 34),Z3488⟩,⟨⟨(R Z509 u66 66),Z4158,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u92 Z1424 92),(R Z2354 u62 62),Z3763⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1732 98),Z2697,Z3921⟩,⟨Z970,(R u98 Z1938 98),Z3003,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1063,Z2011,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z333,(R Z4102 u62 62),Z333,Z333⟩,Z1227,(R Z2196 u59 59),Z3575⟩,⟨Z545,(R u125 Z1480 125),(R u48 (R Z2460 u16 16) 48),Z3832⟩,⟨(R (R u80 Z826 80) u112 112),Z1789,Z2793,(R Z3945 u29 29)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1109 82),Z2047,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u80 Z388 80),Z4120,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1282,Z2233,Z3637⟩,⟨Z565,Z1535,(R (R Z2615 u55 55) u59 59),Z3881⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),Z2897,Z3966⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4064 u29 29) u62 62),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1158,Z2094,Z3417⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1341,Z2285,Z3718⟩,⟨Z650,(R u92 (R u80 Z1649 80) 92),Z2657,Z3906⟩,⟨Z938,Z1894,Z2946,(R Z3985 u29 29)⟩⟩,⟨⟨⟨Z303,(R Z4083 u109 109),Z303,Z303⟩,Z1199,(R u98 Z2148 98),Z3496⟩,⟨⟨Z516,Z4162,Z516,Z516⟩,(R u92 Z1428 92),(R (R Z2378 u109 109) u112 112),Z3792⟩,⟨(R u80 Z752 80),(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3926⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1948 98),Z3015,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4031,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1072,(R u48 Z2020 48),(R u125 Z3208 125)⟩,⟨⟨Z340,Z4107,Z340,Z340⟩,Z1235,Z2211,Z3602⟩,⟨Z551,(R u125 Z1492 125),Z2537,Z3847⟩,⟨Z830,Z1794,Z2800,Z3950⟩⟩,⟨⟨⟨Z194,(R Z4051 u29 29),Z194,Z194⟩,(R u82 Z1120 82),(R Z2059 u112 112),Z3321⟩,⟨⟨Z402,(R Z4125 u109 109),Z402,Z402⟩,Z1288,(R u48 Z2241 48),Z3644⟩,⟨(R u92 (R u80 Z608 80) 92),Z1541,Z2630,Z3885⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),(R Z3971 u109 109)⟩⟩,⟨⟨⟨Z244,(R Z4069 u109 109),Z244,Z244⟩,(R (R Z1177 u95 95) u119 119),(R Z2112 u109 109),Z3439⟩,⟨⟨(R u65 Z452 65),Z4150,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2300 u61 61),Z3733⟩,⟨(R Z666 u109 109),(R u34 (R u1 Z1669 1) 34),Z2678,Z3913⟩,⟨Z960,(R u34 Z1910 34),Z2965,Z3990⟩⟩,⟨⟨⟨Z310,Z4090,Z310,Z310⟩,Z1210,(R u98 Z2157 98),Z3524⟩,⟨⟨Z522,(R Z4166 u62 62),Z522,Z522⟩,(R u92 Z1433 92),(R u63 (R u48 Z2390 48) 63),Z3803⟩,⟨(R u80 Z804 80),Z1746,Z2733,(R Z3930 u109 109)⟩,⟨(R u92 (R u82 Z1010 82) 92),Z1971,(R Z3092 u59 59),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4016 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z1985,(R u92 Z3112 92)⟩,⟨⟨Z320,Z4095,Z320,Z320⟩,Z1215,Z2170,Z3545⟩,⟨Z530,(R u92 Z1440 92),(R u63 Z2399 63),Z3813⟩,⟨(R u80 Z811 80),Z1768,Z2753,Z3936⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4038,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1081 18),(R u48 Z2029 48),(R u63 Z3235 63)⟩,⟨⟨Z345,Z4112,Z345,Z345⟩,(R Z1260 u29 29),(R (R Z2221 u111 111) u123 123),Z3617⟩,⟨Z558,Z1514,(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1801 34),Z2859,Z3958⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4057 u29 29),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1132,Z2074,Z3333⟩,⟨⟨(R u1 Z420 1),(R Z4130 u109 109),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u92 (R u82 Z1316 82) 92),Z2258,Z3684⟩,⟨Z622,Z1552,(R (R Z2646 u119 119) u123 123),Z3898⟩,⟨Z917,Z1852,(R Z2911 u128 128),Z3977⟩⟩,⟨⟨⟨Z289,Z4075,Z289,Z289⟩,Z1184,(R u34 Z2125 34),Z3464⟩,⟨⟨Z497,Z4155,Z497,Z497⟩,(R (R Z1393 u95 95) u123 123),(R u48 Z2333 48),Z3758⟩,⟨Z724,(R u34 (R Z1729 u2 2) 34),Z2690,Z3918⟩,⟨Z966,(R u98 Z1932 98),Z2992,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4022,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1052,(R (R Z2008 u111 111) u119 119),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z330,Z4099,Z330,Z330⟩,Z1223,(R Z2191 u59 59),Z3561⟩,⟨Z542,(R u92 Z1444 92),(R u48 (R Z2457 u16 16) 48),Z3826⟩,⟨(R u80 Z820 80),Z1778,(R Z2779 u62 62),Z3942⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4043,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1094 18),Z2041,(R u63 Z3271 63)⟩,⟨⟨Z349,Z4117,Z349,Z349⟩,Z1273,(R u48 Z2228 48),Z3632⟩,⟨Z562,Z1529,(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨(R u18 Z887 18),(R u34 Z1812 34),(R Z2880 u55 55),Z3962⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4061 u29 29),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1154 u31 31) u55 55),Z2083,Z3341⟩,⟨⟨(R u1 Z426 1),Z4142,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u92 (R u82 Z1329 82) 92),(R Z2271 u112 112),Z3697⟩,⟨Z645,(R (R (R Z1631 u16 16) u28 28) u31 31),Z2654,(R Z3902 u29 29)⟩,⟨Z935,Z1868,(R (R Z2934 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4080,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1191,(R u34 Z2135 34),Z3489⟩,⟨⟨Z512,Z4159,Z512,Z512⟩,(R u92 Z1425 92),Z2374,Z3764⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1735 98),Z2699,Z3923⟩,⟨(R u18 Z982 18),(R u98 Z1942 98),Z3004,Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4028,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1064,(R u48 Z2013 48),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z334,Z4103,Z334,Z334⟩,Z1228,Z2198,Z3577⟩,⟨Z546,(R u125 Z1482 125),Z2488,Z3835⟩,⟨(R (R u80 Z827 80) u112 112),Z1790,Z2794,Z3946⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,(R u82 Z1113 82),Z2053,Z3317⟩,⟨⟨(R u80 Z394 80),Z4121,(R u80 Z394 80),(R u80 Z394 80)⟩,Z1283,(R u48 Z2235 48),Z3639⟩,⟨(R (R Z588 u16 16) u28 28),Z1536,(R (R Z2616 u55 55) u59 59),Z3882⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),Z2898,Z3968⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4066,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1161,Z2100,Z3432⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1355,Z2294,Z3719⟩,⟨Z652,Z1659,Z2670,Z3907⟩,⟨Z948,(R Z1903 u109 109),(R u125 Z2955 125),(R Z3986 u29 29)⟩⟩,⟨⟨⟨Z306,(R Z4084 u109 109),Z306,Z306⟩,Z1200,(R u98 Z2151 98),Z3506⟩,⟨⟨Z517,Z4163,Z517,Z517⟩,(R u92 Z1429 92),(R (R Z2379 u109 109) u112 112),Z3793⟩,⟨(R u80 Z755 80),(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z3927⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z3016,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4033 u62 62),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1074,Z2021,(R u125 Z3209 125)⟩,⟨⟨Z341,Z4108,Z341,Z341⟩,Z1239,(R (R Z2217 u111 111) u123 123),Z3604⟩,⟨Z554,(R u125 Z1493 125),Z2538,Z3848⟩,⟨(R u18 (R u1 Z833 1) 18),Z1795,Z2801,Z3954⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4052 u29 29),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1121 82),(R Z2063 u112 112),Z3323⟩,⟨⟨Z406,(R Z4126 u109 109),Z406,Z406⟩,(R u18 Z1293 18),(R u48 Z2242 48),Z3651⟩,⟨(R u92 (R u80 Z610 80) 92),Z1542,(R (R Z2641 u119 119) u123 123),Z3886⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),(R (R Z2907 u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨Z275,Z4071,Z275,Z275⟩,(R (R Z1179 u95 95) u119 119),(R Z2115 u109 109),Z3445⟩,⟨⟨Z455,(R Z4151 u62 62),Z455,Z455⟩,(R (R Z1367 u31 31) u59 59),(R Z2302 u61 61),Z3735⟩,⟨(R Z669 u109 109),(R u98 (R u65 Z1689 65) 98),Z2679,Z3914⟩,⟨Z961,(R u34 Z1911 34),Z2968,Z3992⟩⟩,⟨⟨⟨Z314,Z4091,Z314,Z314⟩,Z1211,(R u98 Z2158 98),Z3539⟩,⟨⟨Z524,(R Z4167 u62 62),Z524,Z524⟩,(R u92 Z1436 92),(R u63 (R u48 Z2392 48) 63),Z3805⟩,⟨(R u80 Z805 80),Z1754,(R u125 Z2735 125),Z3932⟩,⟨(R u92 (R u82 Z1011 82) 92),(R Z1979 u55 55),(R (R Z3093 u28 28) u59 59),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4018 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1044 u29 29),Z1991,(R u92 Z3113 92)⟩,⟨⟨Z323,Z4096,Z323,Z323⟩,Z1216,Z2172,Z3553⟩,⟨Z531,(R u92 Z1441 92),(R u63 Z2401 63),Z3816⟩,⟨(R u80 Z814 80),Z1769,Z2756,Z3937⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1083 18),(R u48 Z2031 48),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z346,(R Z4113 u62 62),Z346,Z346⟩,Z1262,(R (R Z2222 u111 111) u123 123),Z3618⟩,⟨Z559,(R (R Z1525 u29 29) u62 62),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),Z2872,Z3959⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4058 u29 29),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1135,Z2076,Z3335⟩,⟨⟨(R u1 Z421 1),(R Z4131 u109 109),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1322 82),Z2259,Z3686⟩,⟨Z631,Z1606,Z2647,Z3899⟩,⟨Z922,Z1854,Z2912,Z3978⟩⟩,⟨⟨⟨Z293,Z4076,Z293,Z293⟩,Z1187,(R u34 Z2128 34),Z3465⟩,⟨⟨Z498,Z4156,Z498,Z498⟩,(R u92 Z1421 92),(R u48 Z2342 48),Z3760⟩,⟨Z735,(R u98 Z1730 98),Z2691,Z3919⟩,⟨Z967,(R u98 Z1936 98),Z2994,(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4023,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1053,(R (R Z2009 u111 111) u119 119),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z331,Z4100,Z331,Z331⟩,Z1224,(R Z2193 u59 59),Z3572⟩,⟨Z543,(R u92 Z1445 92),(R u48 (R Z2458 u16 16) 48),Z3829⟩,⟨(R u80 Z824 80),Z1779,Z2781,Z3943⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1103 82),Z2043,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z353,Z4118,Z353,Z353⟩,Z1274,(R u48 Z2229 48),Z3633⟩,⟨Z563,Z1532,(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),(R Z2883 u55 55),Z3964⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4062 u29 29),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1155 u31 31) u55 55),Z2086,Z3385⟩,⟨⟨(R u65 Z440 65),Z4143,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1331 82),(R Z2275 u112 112),Z3703⟩,⟨Z646,(R u92 (R u80 Z1644 80) 92),Z2655,Z3903⟩,⟨Z936,Z1872,(R (R Z2938 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4081,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1192,(R u34 Z2137 34),Z3493⟩,⟨⟨Z513,Z4160,Z513,Z513⟩,(R u92 Z1426 92),Z2375,Z3787⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1736 98),Z2700,(R Z3924 u29 29)⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z3007,Z4004⟩⟩⟩,⟨⟨⟨⟨Z88,Z4029,Z88,Z88⟩,Z1065,(R u48 Z2016 48),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z335,(R Z4104 u109 109),Z335,Z335⟩,Z1229,Z2200,Z3578⟩,⟨Z548,Z1490,Z2499,Z3837⟩,⟨(R (R u80 Z828 80) u112 112),Z1791,Z2795,Z3948⟩⟩,⟨⟨⟨Z172,(R Z4049 u62 62),Z172,Z172⟩,(R u82 Z1114 82),Z2056,Z3318⟩,⟨⟨Z398,Z4122,Z398,Z398⟩,Z1285,(R u48 Z2236 48),Z3641⟩,⟨(R (R Z590 u16 16) u28 28),Z1539,(R (R Z2619 u55 55) u59 59),Z3883⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z2901,Z3969⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4067,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1167,Z2106,Z3434⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2297 u61 61),Z3722⟩,⟨Z656,(R u34 (R u1 Z1663 1) 34),Z2671,(R Z3908 u109 109)⟩,⟨Z950,(R Z1904 u109 109),(R u125 Z2956 125),Z3987⟩⟩,⟨⟨⟨Z308,Z4088,Z308,Z308⟩,Z1202,(R u98 Z2152 98),Z3517⟩,⟨⟨Z518,(R Z4164 u62 62),Z518,Z518⟩,(R u92 Z1430 92),(R u63 (R u48 Z2385 48) 63),Z3794⟩,⟨Z761,(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z3928⟩,⟨(R u92 (R u82 Z1007 82) 92),Z1955,Z3017,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4034 u29 29),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1075,(R u48 Z2025 48),(R u125 Z3211 125)⟩,⟨⟨Z342,Z4109,Z342,Z342⟩,Z1245,(R Z2218 u111 111),Z3613⟩,⟨Z555,(R Z1494 u95 95),Z2539,Z3849⟩,⟨(R u18 (R u1 Z836 1) 18),Z1796,Z2802,Z3955⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4053 u29 29),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1126,Z2064,Z3325⟩,⟨⟨(R u1 Z411 1),(R Z4127 u109 109),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1297 18),Z2252,Z3680⟩,⟨Z618,Z1545,(R (R Z2642 u119 119) u123 123),Z3895⟩,⟨(R u82 Z912 82),(R u98 Z1840 98),(R Z2908 u119 119),Z3974⟩⟩,⟨⟨⟨Z276,Z4072,Z276,Z276⟩,(R (R Z1180 u95 95) u119 119),(R Z2116 u109 109),Z3460⟩,⟨⟨Z459,(R Z4152 u62 62),Z459,Z459⟩,(R u92 Z1369 92),Z2329,Z3739⟩,⟨Z671,(R u98 (R u65 Z1692 65) 98),Z2680,Z3915⟩,⟨Z962,(R u34 Z1916 34),Z2969,Z3993⟩⟩,⟨⟨⟨Z315,Z4092,Z315,Z315⟩,Z1212,(R u98 Z2160 98),Z3540⟩,⟨Z525,(R u92 Z1437 92),(R u63 Z2394 63),Z3806⟩,⟨(R u80 Z806 80),Z1763,Z2736,Z3933⟩,⟨(R u82 Z1012 82),(R Z1982 u55 55),(R (R Z3094 u28 28) u59 59),Z4013⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
