import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2521447 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 96218677297294) (lf 1612345848116297766) (lf 141838208024582)) (node (lf 113810124972175) (lf 1400987) (lf 2039929) (lf 113810124972175)) (node (lf 963870385950048390) (lf 7315628109) (lf 3473719) (lf 963870385950048390)) (node (lf 1482921) (lf 14832803989) (lf 3416479) (lf 1482921))) (node (node (lf 13356032135) (lf 100617462112403) (lf 136905372803303) (lf 13356032135)) (node (lf 97317584773263) (lf 14228750536) (lf 1056863) (lf 97317584773263)) (node (lf 87421711769739) (lf 12322848423038629232654) (lf 3490127) (lf 87421711769739)) (node (lf 819750800968704134) (lf 118211594469526) (lf 86871887822876) (lf 819750800968704134))) (node (node (lf 11476787339) (lf 9002857885867424759956) (lf 199018181902378) (lf 11476787339)) (node (lf 12013756563) (lf 963883583378350214) (lf 3482023) (lf 12013756563)) (node (lf 8117414157133615939724) (lf 114912858316945) (lf 3359079) (lf 8117414157133615939724)) (node (lf 1342097980676988938) (lf 1558297154291384346) (lf 113261912113206) (lf 1342097980676988938))) (node (node (lf 918828892453732493) (lf 1515577) (lf 132506990739664) (lf 918828892453732493)) (node (lf 5838921751) (lf 14564270217) (lf 3522847) (lf 5838921751)) (node (lf 87971601793174) (lf 679955) (lf 3506545) (lf 87971601793174)) (node (lf 15906349229) (lf 6376054815) (lf 136354877866086) (lf 15906349229)))) (node (node (node (lf 9799024774) (lf 132503030849709) (lf 15571148998) (lf 9799024774)) (node (lf 113811198697611) (lf 4094009373) (lf 13872528070709319761976) (lf 113811198697611)) (node (lf 5973155863) (lf 15906480331) (lf 3350935) (lf 5973155863)) (node (lf 56628003282983) (lf 12617996333166656897094) (lf 3408255) (lf 56628003282983))) (node (node (lf 4899086345) (lf 1482805) (lf 136904835915945) (lf 4899086345)) (node (lf 1812127763) (lf 47834057990151) (lf 1056889) (lf 1812127763)) (node (lf 10671579283) (lf 113813078204559) (lf 3424599) (lf 10671579283)) (node (lf 7046832169) (lf 8120901719) (lf 117658213859356) (lf 7046832169))) (node (node (lf 13624500363) (lf 11437233557518980268054) (lf 892973) (lf 13624500363)) (node (lf 99516339626131) (lf 5973286983) (lf 3375377) (lf 99516339626131)) (node (lf 17044242358287) (lf 16174948559) (lf 3506535) (lf 17044242358287)) (node (lf 95669055742090) (lf 761941) (lf 136351656640566) (lf 95669055742090))) (node (node (lf 43432789811215) (lf 136901614297269) (lf 7852548147) (lf 43432789811215)) (node (lf 47832447049751) (lf 630859) (lf 3162411) (lf 47832447049751)) (node (lf 1318945) (lf 14228807826) (lf 3424627) (lf 1318945)) (node (lf 11142112670088899674150) (lf 14832771233) (lf 11142112670088899674150) (lf 11142112670088899674150)))) (node (node (node (lf 4764917767) (lf 132503030833297) (lf 15503769766) (lf 4764917767)) (node (lf 113811198828687) (lf 4228309039) (lf 136905574121656) (lf 113811198828687)) (node (lf 1269787) (lf 15906611405) (lf 3227973) (lf 1269787)) (node (lf 100617059377319) (lf 119311441748167) (lf 3539327) (lf 100617059377319))) (node (node (lf 1812062219) (lf 12685058227) (lf 1080992019110232232) (lf 1812062219)) (node (lf 5570256915) (lf 12027736550504451858438) (lf 3195139) (lf 5570256915)) (node (lf 51129505521691) (lf 114363102445710) (lf 3359067) (lf 51129505521691)) (node (lf 12416589993) (lf 16711885015) (lf 113260301500446) (lf 12416589993))) (node (node (lf 112709673787531) (lf 101717107957911) (lf 15906472108) (lf 112709673787531)) (node (lf 116560313417877) (lf 7047159881) (lf 3522841) (lf 116560313417877)) (node (lf 86441664234464075638292494) (lf 14027432081) (lf 3457387) (lf 86441664234464075638292494)) (node (lf 7315234859) (lf 761885) (lf 1966192) (lf 7315234859))) (node (node (lf 43432789794823) (lf 136351858475176) (lf 203416228479026) (lf 43432789794823)) (node (lf 118209782145171) (lf 113813212455051) (lf 3440943) (lf 118209782145171)) (node (lf 2214830097) (lf 14564368595) (lf 3408249) (lf 2214830097)) (node (lf 97318524510375) (lf 14765654176) (lf 97318524510375) (lf 97318524510375)))) (node (node (node (lf 11208351879) (lf 3691421747) (lf 62129454243881) (lf 11208351879)) (node (lf 44531361898509) (lf 178126521466952) (lf 1711438234930479196) (lf 44531361898509)) (node (lf 2080595987) (lf 1695823) (lf 3359055) (lf 2080595987)) (node (lf 100617059360903) (lf 118761685926086) (lf 1179664) (lf 100617059360903))) (node (node (lf 5033385995) (lf 16443187381) (lf 7315677227) (lf 5033385995)) (node (lf 14161191059) (lf 127008023109831) (lf 3326211) (lf 14161191059)) (node (lf 85837127537679366701088780) (lf 44535523123217) (lf 3490139) (lf 85837127537679366701088780)) (node (lf 15637749897) (lf 1117012018962530504) (lf 136350046027806) (lf 15637749897))) (node (node (lf 95118293082253) (lf 101167352135846) (lf 13577380161132188794928) (lf 95118293082253)) (node (lf 2080563207) (lf 13490512009) (lf 3408159) (lf 2080563207)) (node (lf 86441664369572064459407374) (lf 8855378520966094717072) (lf 3408241) (lf 86441664369572064459407374)) (node (lf 12685025453) (lf 778327) (lf 136353267253326) (lf 12685025453))) (node (node (lf 113809185431691) (lf 1548443) (lf 958517) (lf 113809185431691)) (node (lf 118209782145159) (lf 5436448843) (lf 3277107) (lf 118209782145159)) (node (lf 10805813393) (lf 14832836821) (lf 3187075) (lf 10805813393)) (node (lf 792729753094504590) (lf 1892455) (lf 792729753094504590) (lf 792729753094504590))))) (node (node (node (node (lf 1138823) (lf 1450033) (lf 1612345848116068390) (lf 1138823)) (node (lf 113811198713999) (lf 103366039781530) (lf 13872528070710125199448) (lf 113811198713999)) (node (lf 963870386419851398) (lf 7315496973) (lf 3506487) (lf 963870386419851398)) (node (lf 1482925) (lf 16443416725) (lf 3441021) (lf 1482925))) (node (node (lf 7305658333200028598407) (lf 12148170899) (lf 132506789404873) (lf 7305658333200028598407)) (node (lf 7674638247921714299016) (lf 1630279) (lf 1056831) (lf 7674638247921714299016)) (node (lf 10671595675) (lf 114912858300615) (lf 3539279) (lf 10671595675)) (node (lf 1035923583082487942) (lf 1777753) (lf 100066027552796) (lf 1035923583082487942))) (node (node (lf 13624270987) (lf 1499191) (lf 1941613) (lf 13624270987)) (node (lf 14161240211) (lf 1035941177416278150) (lf 3514795) (lf 14161240211)) (node (lf 8117414155484147122316) (lf 14027448521) (lf 3408231) (lf 8117414155484147122316)) (node (lf 11745468587) (lf 1558297154291318810) (lf 117659958689846) (lf 11745468587))) (node (node (lf 1171471) (lf 66524279136309) (lf 132506990739632) (lf 1171471)) (node (lf 30238650327059) (lf 15638012041) (lf 3178789) (lf 30238650327059)) (node (lf 87971601793166) (lf 118211795902611) (lf 3539313) (lf 87971601793166)) (node (lf 1433647) (lf 6375989279) (lf 136355548954736) (lf 1433647)))) (node (node (node (lf 1105927) (lf 97318524493969) (lf 15571148966) (lf 1105927)) (node (lf 96217938911367) (lf 12685058205) (lf 136905641238745) (lf 96217938911367)) (node (lf 10330428900450144256008) (lf 14832771277) (lf 3547567) (lf 10330428900450144256008)) (node (lf 56628540153895) (lf 12617996333166656897046) (lf 3441023) (lf 56628540153895))) (node (node (lf 109962438189190) (lf 4094074931) (lf 136905372803273) (lf 109962438189190)) (node (lf 3422740499) (lf 56630151012359) (lf 1056881) (lf 3422740499)) (node (lf 10671579275) (lf 114363102478534) (lf 3473751) (lf 10671579275)) (node (lf 11879653543) (lf 14564384981) (lf 126454307012636) (lf 11879653543))) (node (node (lf 7453250302387237781643) (lf 11437260579666835849238) (lf 7584194637) (lf 7453250302387237781643)) (node (lf 98966516703378) (lf 7047028807) (lf 3490065) (lf 98966516703378)) (node (lf 34636696870935) (lf 14027448465) (lf 3342697) (lf 34636696870935)) (node (lf 1417261) (lf 6241820701) (lf 1687630) (lf 1417261))) (node (node (lf 43433863553039) (lf 136901614297257) (lf 203417436569682) (lf 43433863553039)) (node (lf 47832446984199) (lf 647243) (lf 3244331) (lf 47832446984199)) (node (lf 2214846493) (lf 14363025554) (lf 3506547) (lf 2214846493)) (node (lf 11142049619144025096206) (lf 14564335777) (lf 11142049619144025096206) (lf 11142049619144025096206)))) (node (node (node (lf 4765048839) (lf 797232803100295312) (lf 1908841) (lf 4765048839)) (node (lf 7600770206283894702214) (lf 4228309023) (lf 136905573990584) (lf 7600770206283894702214)) (node (lf 2080612379) (lf 14832738445) (lf 3342661) (lf 2080612379)) (node (lf 127005338443943) (lf 119311441748119) (lf 85771570872336) (lf 127005338443943))) (node (node (lf 2885804043) (lf 16443154611) (lf 1117020816129196200) (lf 2885804043)) (node (lf 5570453523) (lf 118211393167559) (lf 3227907) (lf 5570453523)) (node (lf 33537051025429) (lf 113813011087502) (lf 3391835) (lf 33537051025429)) (node (lf 15637815465) (lf 136903762043081) (lf 117658348077086) (lf 15637815465))) (node (node (lf 95118293049483) (lf 101717107859607) (lf 1974385) (lf 95118293049483)) (node (lf 1237015) (lf 14027399367) (lf 3244315) (lf 1237015)) (node (lf 86441664369572614550798358) (lf 16174948553) (lf 3506539) (lf 86441664369572614550798358)) (node (lf 11879686315) (lf 14832803997) (lf 2031736) (lf 11879686315))) (node (node (lf 43433863667727) (lf 136351858458792) (lf 2007157) (lf 43433863667727)) (node (lf 100615985488007) (lf 13826097355) (lf 3457327) (lf 100615985488007)) (node (lf 88521357631633) (lf 14832804051) (lf 3424633) (lf 88521357631633)) (node (lf 97318524510351) (lf 14497218720) (lf 97318524510351) (lf 97318524510351)))) (node (node (node (lf 13355835527) (lf 3691405331) (lf 66527500755017) (lf 13355835527)) (node (lf 82209907356971112272592904) (lf 1679561) (lf 1711438234930479164) (lf 82209907356971112272592904)) (node (lf 2080595979) (lf 12322848423588720623686) (lf 3408207) (lf 2080595979)) (node (lf 127005875364007) (lf 972895731106496662) (lf 113259361976336) (lf 127005875364007))) (node (node (lf 9597722763) (lf 12685058197) (lf 199018853187658) (lf 9597722763)) (node (lf 10403111059) (lf 118211393151111) (lf 3350935) (lf 10403111059)) (node (lf 6936696433977169445004) (lf 62127843434513) (lf 3539291) (lf 6936696433977169445004)) (node (lf 1400875) (lf 6376104019) (lf 100067235512366) (lf 1400875))) (node (node (lf 774704907479523466) (lf 101167352135830) (lf 13577380161131920359472) (lf 774704907479523466)) (node (lf 3691241495) (lf 14564335817) (lf 3440927) (lf 3691241495)) (node (lf 88521357615255) (lf 1728595) (lf 3441009) (lf 88521357615255)) (node (lf 11879686285) (lf 778319) (lf 126458199326806) (lf 11879686285))) (node (node (lf 87420906365063) (lf 12013887643) (lf 136905641074869) (lf 87420906365063)) (node (lf 819742003734659206) (lf 6241755211) (lf 3359031) (lf 819742003734659206)) (node (lf 88521290514576) (lf 16443449557) (lf 3219847) (lf 88521290514576)) (node (lf 96768768688294) (lf 57731273482311) (lf 96768768688294) (lf 96768768688294))))) (node (node (node (node (lf 1204359) (lf 62125695688721) (lf 1612345298024710182) (lf 1204359)) (node (lf 96217938911371) (lf 1548349) (lf 13872528070710125199416) (lf 96217938911371)) (node (lf 5972877333) (lf 14027432139) (lf 3522871) (lf 5972877333)) (node (lf 12081004712) (lf 9003002018649834406036) (lf 3359103) (lf 12081004712))) (node (node (lf 1140924423) (lf 12282388627) (lf 132506789404841) (lf 1140924423)) (node (lf 1204243) (lf 47834058006599) (lf 778303) (lf 1204243)) (node (lf 10537361555) (lf 114912858300559) (lf 3359063) (lf 10537361555)) (node (lf 1035927981128999046) (lf 5973401685) (lf 1277980) (lf 1035927981128999046))) (node (node (lf 11476885643) (lf 11437260579666835947558) (lf 925805) (lf 11476885643)) (node (lf 14161436819) (lf 1035945575462789254) (lf 3547567) (lf 14161436819)) (node (lf 1302559) (lf 132505178595529) (lf 3424615) (lf 1302559)) (node (lf 96218878664843) (lf 1558297153620230170) (lf 126456051843126) (lf 96218878664843))) (node (node (lf 43431850270727) (lf 3825655849) (lf 132506990543024) (lf 43431850270727)) (node (lf 47830836371475) (lf 1663051) (lf 3309861) (lf 47830836371475)) (node (lf 87971601760398) (lf 14363033811) (lf 3359091) (lf 87971601760398)) (node (lf 26941189349391) (lf 14832836817) (lf 26941189349391) (lf 26941189349391)))) (node (node (node (lf 2617368583) (lf 132503030849705) (lf 127558852591782) (lf 2617368583)) (node (lf 113810124955783) (lf 12684992669) (lf 136904835801273) (lf 113810124955783)) (node (lf 10330573028833030750228) (lf 15906513101) (lf 3178821) (lf 10330573028833030750228)) (node (lf 56628540203047) (lf 12617996333166656798742) (lf 3473791) (lf 56628540203047))) (node (node (lf 109962438246537) (lf 7852171315) (lf 136905372803241) (lf 109962438246537)) (node (lf 5570224147) (lf 56630687883271) (lf 8658034801) (lf 5570224147)) (node (lf 711654513434574986) (lf 936862535504150670) (lf 3490135) (lf 711654513434574986)) (node (lf 12416524455) (lf 136903762043093) (lf 100066161770526) (lf 12416524455))) (node (node (lf 86321394720907) (lf 11437260579116744491030) (lf 132507057627309) (lf 86321394720907)) (node (lf 116558702747794) (lf 4899528713) (lf 3522833) (lf 116558702747794)) (node (lf 34636696870927) (lf 132505178595473) (lf 3391851) (lf 34636696870927)) (node (lf 3288703019) (lf 761933) (lf 1753174) (lf 3288703019))) (node (node (lf 43432789794827) (lf 101717040857256) (lf 203417436569650) (lf 43432789794827)) (node (lf 100615985488019) (lf 5302214667) (lf 3309867) (lf 100615985488019)) (node (lf 18144022470673) (lf 6241820755) (lf 3252619) (lf 18144022470673)) (node (lf 11142112670088899641358) (lf 14765719760) (lf 11142112670088899641358) (lf 11142112670088899641358)))) (node (node (node (lf 13355786375) (lf 1080961228892078224) (lf 66528037642343) (lf 13355786375)) (node (lf 7600842263877932630150) (lf 4228243487) (lf 136904768684216) (lf 7600842263877932630150)) (node (lf 1946378259) (lf 15906480269) (lf 3211591) (lf 1946378259)) (node (lf 100616656707719) (lf 119311441649815) (lf 86871082516496) (lf 100616656707719))) (node (node (lf 5033287691) (lf 12685090997) (lf 1117024664621220008) (lf 5033287691)) (node (lf 10134659219) (lf 127007486189767) (lf 3260675) (lf 10134659219)) (node (lf 51129237069837) (lf 1712209) (lf 3440987) (lf 51129237069837)) (node (lf 12416524425) (lf 16711885013) (lf 126454441230366) (lf 12416524425))) (node (node (lf 112710479093899) (lf 100617327796375) (lf 13577380161132188991568) (lf 112710479093899)) (node (lf 2080563219) (lf 14564270279) (lf 3522845) (lf 2080563219)) (node (lf 86441664369572614550798350) (lf 14027399313) (lf 3285391) (lf 86441664369572614550798350)) (node (lf 12684992683) (lf 14832738461) (lf 117661569302606) (lf 12684992683))) (node (node (lf 87420906365067) (lf 1548467) (lf 991349) (lf 87420906365067)) (node (lf 118208171532423) (lf 13691871370) (lf 3506479) (lf 118208171532423)) (node (lf 10805829789) (lf 16443416787) (lf 3449251) (lf 10805829789)) (node (lf 97318524477583) (lf 120960776274080) (lf 97318524477583) (lf 97318524477583)))) (node (node (node (lf 11208417415) (lf 1378131176279400466) (lf 66527500754985) (lf 11208417415)) (node (lf 82209907429036952849072140) (lf 1745097) (lf 1711438234930348092) (lf 82209907429036952849072140)) (node (lf 10404098780955983101962) (lf 12322848423588720623630) (lf 3440975) (lf 10404098780955983101962)) (node (lf 127005338427527) (lf 118761685926038) (lf 131951059927056) (lf 127005338427527))) (node (node (lf 11476770955) (lf 16443220149) (lf 199018853187626) (lf 11476770955)) (node (lf 12013723795) (lf 127007486173319) (lf 3416479) (lf 12013723795)) (node (lf 8117288054694580748428) (lf 14027448525) (lf 3318163) (lf 8117288054694580748428)) (node (lf 3154485291) (lf 5570650139) (lf 1425454) (lf 3154485291))) (node (node (lf 918828891648401546) (lf 101167352037526) (lf 132507057856689) (lf 918828891648401546)) (node (lf 5838725143) (lf 15638077641) (lf 3473695) (lf 5838725143)) (node (lf 88521357615247) (lf 696403) (lf 3457393) (lf 88521357615247)) (node (lf 15906250925) (lf 778271) (lf 131955757547606) (lf 15906250925))) (node (node (lf 113809185431687) (lf 1466539) (lf 16645005524) (lf 113809185431687)) (node (lf 963857191810515078) (lf 6241787981) (lf 3408183) (lf 963857191810515078)) (node (lf 160532187676712) (lf 14564368533) (lf 3375485) (lf 160532187676712)) (node (lf 96768768688270) (lf 57731273252903) (lf 96768768688270) (lf 96768768688270))))) (node (node (node (node (lf 1204363) (lf 97318524526737) (lf 128108608413863) (lf 1204363)) (node (lf 113810124955787) (lf 4094074909) (lf 13872528070710125068344) (lf 113810124955787)) (node (lf 5972877321) (lf 14832738507) (lf 3162431) (lf 5972877321)) (node (lf 1368103) (lf 1761367) (lf 3383707) (lf 1368103))) (node (node (lf 2751602697) (lf 100067639189650) (lf 136904835915977) (lf 2751602697)) (node (lf 3422724115) (lf 56630687948871) (lf 210015311609918) (lf 3422724115)) (node (lf 10537361547) (lf 114912858267791) (lf 3408215) (lf 10537361547)) (node (lf 1035927981531652230) (lf 5973401673) (lf 113260167282716) (lf 1035927981531652230))) (node (node (lf 13624369291) (lf 11437260579666835947542) (lf 893005) (lf 13624369291)) (node (lf 7748434236364146507923) (lf 5436416071) (lf 3383707) (lf 7748434236364146507923)) (node (lf 18144022454295) (lf 114912858284177) (lf 3457383) (lf 18144022454295)) (node (lf 11745452171) (lf 1810525) (lf 131953610063926) (lf 11745452171))) (node (node (lf 25840603766799) (lf 8120639543) (lf 132506722107568) (lf 25840603766799)) (node (lf 30238650327047) (lf 5302231115) (lf 3326245) (lf 30238650327047)) (node (lf 87421510402190) (lf 117661972979858) (lf 3391859) (lf 87421510402190)) (node (lf 25841409253391) (lf 14832836769) (lf 25841409253391) (lf 25841409253391)))) (node (node (node (lf 4764852231) (lf 132503030849681) (lf 127558852591782) (lf 4764852231)) (node (lf 113811198697607) (lf 103915929829532) (lf 136905574121688) (lf 113811198697607)) (node (lf 10330573028833030750216) (lf 14027432077) (lf 3195205) (lf 10330573028833030750216)) (node (lf 56628003266567) (lf 12617996332616565440534) (lf 3506559) (lf 56628003266567))) (node (node (lf 1138699) (lf 12416622771) (lf 136904835670185) (lf 1138699)) (node (lf 3422773267) (lf 12027664488512367419398) (lf 3162371) (lf 3422773267)) (node (lf 1286173) (lf 114363102478478) (lf 3539287) (lf 1286173)) (node (lf 15637749927) (lf 14564384969) (lf 1294366) (lf 15637749927))) (node (node (lf 95117487743115) (lf 101717107957927) (lf 16108069036) (lf 95117487743115)) (node (lf 116560313360530) (lf 7047094345) (lf 3490073) (lf 116560313360530)) (node (lf 34636696838159) (lf 16174948557) (lf 3441003) (lf 34636696838159)) (node (lf 4094009387) (lf 6241755165) (lf 1884262) (lf 4094009387))) (node (node (lf 25840603750407) (lf 136351858475188) (lf 203417436438578) (lf 25840603750407)) (node (lf 118208171532435) (lf 614411) (lf 3359023) (lf 118208171532435)) (node (lf 2214846481) (lf 7852433491) (lf 3375481) (lf 2214846481)) (node (lf 11142112669538808283150) (lf 14765719712) (lf 11142112669538808283150) (lf 11142112669538808283150)))) (node (node (node (lf 10134610055) (lf 1466419) (lf 62129454243913) (lf 10134610055)) (node (lf 1187857) (lf 1432179319744348190) (lf 7852630109) (lf 1187857)) (node (lf 1946378251) (lf 8707854109071898132620) (lf 3342663) (lf 1946378251)) (node (lf 127005875314855) (lf 118211661586583) (lf 100065222246416) (lf 127005875314855))) (node (node (lf 2885902347) (lf 12416622741) (lf 7315677259) (lf 2885902347)) (node (lf 12013707411) (lf 127008023060679) (lf 3293443) (lf 12013707411)) (node (lf 51131384569883) (lf 44535523155985) (lf 3473755) (lf 51131384569883)) (node (lf 15637881001) (lf 16711885001) (lf 131951999451166) (lf 15637881001))) (node (node (lf 112711552835723) (lf 828762948696850582) (lf 13577380161132188991536) (lf 112711552835723)) (node (lf 5838659603) (lf 15638012103) (lf 3359007) (lf 5838659603)) (node (lf 86441664369572614550765582) (lf 16174948497) (lf 3375473) (lf 86441664369572614550765582)) (node (lf 15906218155) (lf 121510263619740) (lf 126457662455886) (lf 15906218155))) (node (node (lf 96216999387275) (lf 1548459) (lf 8121131093) (lf 96216999387275)) (node (lf 118209782210711) (lf 13826089098) (lf 3522863) (lf 118209782210711)) (node (lf 10805829777) (lf 14295916693) (lf 3506553) (lf 10805829777)) (node (lf 96218744414351) (lf 843875) (lf 96218744414351) (lf 96218744414351)))) (node (node (node (lf 13355901063) (lf 12282405043) (lf 13282196226605859799080) (lf 13355901063)) (node (lf 82209907429036952849072136) (lf 1745101) (lf 1711438234393477180) (lf 82209907429036952849072136)) (node (lf 87421711769747) (lf 12322848423588720590862) (lf 3457359) (lf 87421711769747)) (node (lf 127005875298439) (lf 118761685827734) (lf 136349106503696) (lf 127005875298439))) (node (node (lf 10403045515) (lf 16443154581) (lf 199018852991018) (lf 10403045515)) (node (lf 14161207443) (lf 127008023044231) (lf 3449251) (lf 14161207443)) (node (lf 8117414157133615939732) (lf 132505178595533) (lf 3514795) (lf 8117414157133615939732)) (node (lf 3154468875) (lf 1558297154291384394) (lf 1490998) (lf 3154468875))) (node (node (lf 918828892453707914) (lf 100617260679318) (lf 132506789224625) (lf 918828892453707914)) (node (lf 5838659591) (lf 15638143177) (lf 3490079) (lf 5838659591)) (node (lf 88521357582479) (lf 712787) (lf 3482023) (lf 88521357582479)) (node (lf 12684992653) (lf 6376054863) (lf 131956831289446) (lf 12684992653))) (node (node (lf 96217938927759) (lf 1466523) (lf 16443408564) (lf 96217938927759)) (node (lf 963870386419851410) (lf 7315529805) (lf 3424567) (lf 963870386419851410)) (node (lf 1417385) (lf 16443482325) (lf 3391869) (lf 1417385)) (node (lf 96768768655502) (lf 1612345848116297798) (lf 96768768655502) (lf 96768768655502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17962cc82050b79 0xcba2f3c2db0541 0xffa2f4c33305a6 0x161c2a045eb8546) (w 0x135e2c384d68bdb 0x13ba2f7c5750ae5 0x105424144ef8b0e 0x131c2c284a68be3)) (q (w 0x17d62c3856e8be7 0x15ba2fbc5870b09 0x17c41ff85ed8bda 0x13042a345f9882a) (w 0x15ba2fec4050bf7 0x17fe25385f78bee 0x10d22fac5f509f5 0x5c1984601835e))) (q (q (w 0x179e18285e68c07 0xbc400446058662 0x181e15982bb0542 0x1614304c5870aad) (w 0xd041a382a08b0b 0xd1e26185768683 0x132a270c4c509c1 0x13bc2ab44cb8a7e)) (q (w 0x15de2c784a689df 0x16ba2c7c4df0986 0xcca305c5bf0526 0xd2c19846058c0a) (w 0x183e0bb81648c1b 0x118a308c0f702cd 0x1502309c467061a 0x108423146158c12)))) (q (q (q (w 0x18661b885e68c2f 0x108430dc19b0815 0x17442de85bf0b9e 0x2442e0461d8ba6) (w 0x214004461f8b76 0x157c28f46218b76 0x148629f85208c47 0x14c2312c4bf09fd)) (q (w 0x189e2be85318b0e 0x129a314c2b90655 0xcf4150458b8b16 0x13ea316c5cb0c57) (w 0x17d4125462f8b0e 0xd1e1a384868beb 0x136c294c5750a51 0x1492319c38d0c63))) (q (q (w 0x18d62b785258b0e 0x129c279855f0b19 0x13da31bc1ed09e7 0xd1c29644c5898a) (w 0x13de294851c868f 0x15fa31cc19b04bd 0x130c26f463b8b02 0x4ac04381628987)) (q (w 0x18f604881fc89bf 0x139a31fc50d0531 0x58a25dc17d0976 0x21c00444e7810a) (w 0x4ac04281668c83 0x190632085ca8c87 0x244322c2910b79 0x22323c5cb0b7e))))) (q (q (q (q (w 0x192e09586498252 0x1462326c09102cd 0x1604299464f8b0e 0xf04329c5270ca3) (w 0x195e25485d28cab 0x176a32cc62309b9 0x55a2eec5dd0842 0x66c20746338c66)) (q (w 0x19760cd82008cb7 0xcc419782c50092 0x71c100465f8112 0x16bc14a85bc8cc3) (w 0x19960e381fc8cc7 0xd8c1ce46678112 0x19ae2c781568cd3 0x119a336c22504b5))) (q (q (w 0x1572337c2db05be 0x11d4243455d8982 0x19ce15e83308ce3 0x9be138818104dd) (w 0x15a2138c4ef08ad 0xc1417a44ef8aea 0xcc433ac3330ad3 0x15962c385648cef)) (q (w 0x155a2c3c1b10425 0x160427e46798aca 0x12fc2c1467b8ace 0x222c1c573093a) (w 0x12ba33ec0f501de 0x427184af8af2 0x6f40df867f82fa 0x11de23b84868d03)))) (q (q (q (w 0x159a341c4750b71 0x15942b746858b02 0x1a1e10184648acb 0x159e2b385810a85) (w 0xb12344c471080a 0x18ec2ac468b85a6 0x1a3600f83308ab3 0x1a2e199868b065d)) (q (w 0x1272347c3450541 0x634202449d88ea 0x1a4e04681648d23 0x146234ac4c10a01) (w 0x157c2a845198c12 0x7540ec81fc8aa3 0x18260d581fc83ab 0x1a542a34697834a))) (q (q (w 0x15362c0854c8d2b 0xfb234cc41307fd 0x111424f469b8692 0x1a7623085d0893f) (w 0x174a34fc3d90b99 0xdf406846a184ce 0x7221bec0c7046e 0x60c11a828303ee)) (q (w 0xe840d682730186 0x241d880f104b6 0xc94194804307da 0xacc1d582a08d47) (w 0x16ba352c3a1073a 0x1aa60b386a787ba 0x16ba355c0f70d4d 0x1a8c35483dd0c96)))))) (q (q (q (q (q (w 0xb0a351c69f0d56 0xe841ce86ad85aa 0x1ac61ed85ca8d5f 0x31435483290741) (w 0x11c35446b38182 0x16bc35980090c82 0xc6435586a307ba 0xe7a351c69f0d62)) (q (w 0xe7a359c3af0566 0xdc41b983ed0646 0xc8e35986a50542 0x1aac19183070d45) (w 0xcc2351c69f0d62 0xe841b885e70032 0x7434f8021073e 0x179e1ed85cb0d46))) (q (q (w 0x1ac401080190666 0x1aae22284588d47 0x151235ac3e70739 0x9c40f645758aea) (w 0xc5c2f284150886 0x6bc309805b0ba2 0x16f40d1817f0356 0x244040817507ce)) (q (w 0x59c0b08063010e 0x179c0c384a50942 0x173c352833d0d46 0xf6c2e583a10572) (w 0x3dc1ce83b10ba6 0x6b412d42718d3e 0x24406086138346 0xcbc07b85cb0c82)))) (q (q (q (w 0x1a9415c833d04e2 0x172c35185e70742 0x9c634f80f707b6 0xcca35bc6a30c95) (w 0x18a40d146b98572 0x314316825b035a 0x59c320809106c6 0x3dc35982710d6e)) (q (w 0x172c35185e70d3e 0xd0c316427187b6 0x9c435345e78b96 0x10542fa848484e3) (w 0xe142e9847304ce 0x6b40d780cb092a 0xae42e781a50302 0xe640ba80d301de))) (q (q (w 0x129425083ef0d4a 0xeac13885bf030e 0xe7434f45f58d3e 0x1a8e02286088c5b) (w 0xae40b181a7034a 0x19042fa839907d2 0x9c431680ef0cfa 0x1a7c1d583490ba2)) (q (w 0xc642f383dd0b5e 0x841cd45f5867a 0x179c1d585f5003a 0xe822fac3190d3e) (w 0xa82316c01d0042 0x24419746b786f2 0x9c40d386a70d77 0x1af634f85f50c52))))) (q (q (q (q (w 0x1af400c80210659 0x69a2fac6b10bea 0xcbc31486bb011a 0xf742e585e70b5e) (w 0x1af6138869f07b6 0x19062e5808d0c81 0x69c0d286a302cd 0x8415c83970012)) (q (w 0x172c2d786410666 0x1af41b183db07ba 0x17d62fa82710d3e 0x19f4351c64b02cd) (w 0x17d434f81fd0092 0x69c0d281ab0d4e 0x84138869f0572 0x1a5e34b81a68d7b))) (q (q (w 0x11cc23a848f0ba5 0x1af635e86b08d7f 0x17d435e83290d61 0x6840d784088d7b) (w 0xf742e585af0122 0x1b0635e827107b6 0xf742d780910d61 0x1b0613886c1034e)) (q (w 0x179c1b183ab0735 0x19f41ed85cb0662 0x2436086bd0d3e 0xd0c198439b8d4e) (w 0x1b0435e83db0b96 0x1b160c182148d87 0x68424981fd04da 0xdd420481af086a)))) (q (q (q (w 0xd2c1d586970732 0xc6419885e70692 0x1b0435e82710d3e 0x17d41cd86c30092) (w 0xe7a138c3db0b96 0x1a7c316839b8c32 0x9c400e86bd0bea 0x100421c84568beb)) (q (w 0x17d4198461983d2 0x1ac413880190d7a 0x11940d9843284e3 0xebc15045f588c2) (w 0x9742df46978756 0xe8235ec26104ce 0x11c17b46c18576 0x4a4303833085ef))) (q (q (w 0xa7c18285cd0b5e 0xbdc17a83d907ba 0xd2423242f7808e 0x1b1e1db82a08d87) (w 0x121a17bc2f70d51 0xfdc23a846b0aca 0xd6c20885cf0acb 0xec42e983a10d7a)) (q (w 0x128418383ed0746 0x1734192832904e2 0x173419182f707b2 0x5fc13942f787b2) (w 0xbde17b86b08647 0xcaa192c4430d39 0xccc32083630bce 0x172c17b83d90b9a))))))) (q (q (q (q (q (q (w 0xe841ee85af07b6 0xa82194c3d90b9a 0x1054192469d86e6 0x15f424284990826) (w 0x11fa192c4a10ade 0x1aa624784950472 0x111421984630ba1 0xc5c02d817f03b6)) (q (w 0x12f42bf84990886 0x174c25084870ae2 0x172c31483d108ea 0x16941ec85cd07b6) (w 0xf742d780870ba6 0x1af417b83db0b96 0xec419782710ba6 0x5d40bb83a30d2e))) (q (q (w 0x16bc35983f107da 0x17341ed85cb07ba 0x58202dc2f707b2 0xca42e582bb0c96) (w 0x17341ee85af07b6 0x11942e844bd87b2 0x1012358c203040a 0x13c425f854507ee)) (q (w 0xa8418886b103da 0x12f41f3839d06e6 0x1aec2de82a3094a 0x1acc17b86290b9e) (w 0x16c040859900c6 0xf642e683dd0b5e 0x12f619483db0b96 0x30406286b502c1)))) (q (q (q (w 0x12f40c685bf04be 0x1aec2de82710c82 0x18a42e783dd0b5e 0xf642e683db0b96) (w 0x172c197805b05ee 0x121a02dc2f707b6 0x12f623a82f78752 0xca419382bb0d45)) (q (w 0x16e34f805b0b96 0xca623584130d7d 0x16e35383db00b5 0x174a2a2c3f70b9d) (w 0x19e422c46a78926 0x128435f844508d6 0x131c23a83248d63 0x1294133824b09f6))) (q (q (w 0xc960c6805b01a6 0x1a5620186950495 0x123c249841304c2 0x16f40c683250ba6) (w 0x124303820106fe 0x34c13884a5065e 0x19041e380f70b7e 0x16bc02d867d01de)) (q (w 0xae42e782a307ba 0xc961f683db0b96 0x12642098473091d 0x12842ab857d08ae) (w 0x98420984948c0f 0x13ec2a0824b0806 0x15062528607098e 0x155c27885470c31))))) (q (q (q (q (w 0x140426384bf0982 0x105412584fb09fe 0x63425284a104ce 0x172c19283308983) (w 0x16bc07783db0c82 0xcb2192c05b07ba 0xc941ca869705e2 0xf6c320867d0b96)) (q (w 0x16c1ee85af01de 0x124c0db8430864b 0x13042e984c7891e 0x16f42f284110b9e) (w 0x34c13880490402 0x17441a5834300b6 0xe641ba83330692 0x16fc07786410cfa))) (q (q (w 0x16c1ee85af01ee 0x172c19285e70756 0x185420144f187b6 0x1ac227dc4a108b6) (w 0xfdc22285410776 0x16c06984fb0826 0x6c40d984948777 0x7fc10081c5042a)) (q (w 0x17940c683ba89f7 0x174413884fb0b7a 0x130610284c08777 0xe142b984730909) (w 0xfa40ba80cb097e 0x116c0b181810ab6 0x7141018045042a 0x13042de81ff0402)))) (q (q (q (w 0xeec2e98267082a 0x16c06982710942 0xcd41ee85af0c82 0x17441a585990bce) (w 0x173c1ed85cb0692 0x13c415183970572 0x16fc19285e70756 0x16bc07b867d01de)) (q (w 0x16c1ed83dd0b96 0x32e2a8843e80b7 0x18aa02dc05b0d3d 0x24419942718686) (w 0xe161a4832a864b 0x97a1ddc1ad0345 0x12bc28644a18c26 0xa82257c2990002))) (q (q (w 0xc2c1f744bf86a6 0xa7c1dc84c187e6 0xb6c1f744f18536 0x5dc0b144fb87e2) (w 0x402280c07509ff 0xb54160450d817e 0x123c0db84928a83 0xc2c18980a28a8f)) (q (w 0xf8406e81528ab7 0x179e2c084d88ae7 0x11d425385f7090d 0x181e32885888bef) (w 0x12ba30cc4a7077e 0xe72173c2e705da 0x5e41ac42ed8762 0xa7c14e83ed07de)))))) (q (q (q (q (q (w 0x1a7e18884508c57 0xaa358c4450875 0x6d400ac01505b2 0x1ad6210846685b3) (w 0x1b1a299c5e70a65 0xd3c25f45e7876a 0xbac08983c2897f 0x11840ee869e8d7b)) (q (w 0xae41d046c788ce 0x182630482008d93 0x1b2e023803f065d 0x14e4235853f0ad5) (w 0xe2c31881568d9b 0x65c212840a8c63 0x163e2c781528d9f 0x1622368c589094d))) (q (q (w 0x15fe253857f0b02 0x144c14c45818932 0x162619a83ec8a27 0x14b2369c08702cd) (w 0x142c282452d8a7e 0x129c12385910a0b 0xe6400f839c848f 0xcbc00d832a8dab)) (q (w 0x16362c684a68daf 0xd2436b455f8abe 0x1b5416183988db3 0xcac36b82c48dab) (w 0x1b7600f825c8db7 0x131a36fc26b0929 0xec41f646e18762 0x1b961d183ec8dc7)))) (q (q (q (w 0xfb2373c0e902a5 0x129a374c311061a 0x10541ff45858b0a 0x1bb605f825a8dd7) (w 0x10a420581ad0929 0x1bc60cb840a8ddf 0x144414c46f38852 0x11542ac84988a23)) (q (w 0x102c01082c08deb 0xaf420846f78812 0x102430084108df3 0x1bee20984548c03) (w 0x10c237ec421091d 0xec436a46ff835e 0x14e629f85388e03 0x1b52381c05d0285))) (q (q (w 0x15c424147058756 0x147e2af851e8e0f 0x157e25386070781 0x181e1f8837907e5) (w 0xe62384c2a70635 0x1084230470b8572 0x1c3e034866a8e1b 0x17c2388c651077d)) (q (w 0x12b42fc45f1895a 0x1b9e14986e68bf3 0x2315c3d30c55 0x12e400044b7896e) (w 0x12c625880008973 0x2259c4b30001 0x138c0be4001896a 0x5f6272817c896b))))) (q (q (q (q (w 0xa6214bc507052d 0x164425342998a1e 0x133e29f84ce894f 0x1342266c50b0999) (w 0x142c26a44d18a16 0x138e2bc84e889ab 0x12c214bc579052d 0x15ec14c44b18af6)) (q (w 0x12ce2b684b28533 0x2272c56d0a21 0x14f425b40018aaa 0x12e628484b8896f) (w 0x197a274c3e10dcd 0xc1c1f645078006 0xe3c0a483208a13 0x19442948623078a))) (q (q (w 0x142e368858b0b1a 0x146a287c2eb0e11 0x10cc23345118ca2 0x14f622881dd02fe) (w 0x6412f453f8bea 0x15b632886d08aab 0x11922bcc2eb0c31 0x2fc250457b8622)) (q (w 0x161422c4591800a 0x121c31a838a8b0b 0x197e27b83208c33 0xbd2373c11309d1) (w 0xcc419587098086 0x119c0ee84508e27 0x189c1e1471588c2 0x1af61e886bc8c4f)))) (q (q (q (w 0xfc228fc51f0639 0x1c5e1ea835102f2 0x1b1a2b9c1130ae5 0x11142c247198842) (w 0x1c6e15f83a08b0b 0x1c7623584ef0a39 0x150a38fc511077d 0x194c1c545438c76)) (q (w 0xea406e87218782 0x38430c472386be 0xefc29c85488c33 0x1c9617582a707fe) (w 0x1262393c44308c9 0x10dc24c4729888a 0x1cae31d83bf08d6 0xcc2396c6230641))) (q (q (w 0x1cbe0218003058a 0x146418d473185ea 0x8d4141473388aa 0x3b40044735845e) (w 0x34c1cf473781e6 0x1cee00c80088e73 0x121a30cc2670c31 0x1ec0b245838b06)) (q (w 0x1cfe21086f68e7b 0x1d0608983d10781 0x1d0e1b480c50b21 0xe82366c6cd077d) (w 0xd6c1cc47458036 0xda23a3c3bf0546 0x1d261cf8399017e 0x11823a5c4230811)))))))) (q (q (q (q (q (q (q (w 0xc6a3a6c2d705a6 0x1c6a17dc2fd05f6 0x11d439442fd81f2 0x104416b840a8e37) (w 0x306060825a8e53 0xe223a7c4bf07e1 0xeac1f74751854e 0xb4c3a447538e9e)) (q (w 0xadc3a44755853a 0x108c38a42b7853a 0x840d044238536 0x124a3abc40b0812) (w 0x10ac15047598746 0xecc1d682a08eb7 0x1d762138408875b 0x1d7e20482d50ded))) (q (q (w 0x1bf43b0c37f0d51 0x10ac35447638842 0xb743544765853a 0x138c0e04767853a) (w 0x13bc23544b5896a 0x89412f44e38b16 0x11fa3b5c0f10ed3 0x10a436f476d847a)) (q (w 0xc1418386e28dbf 0x10c40c0847e8edf 0x1d461af87508ee3 0x108a3b9c3cb095d) (w 0xc07d477585b6 0x1de615c84088eef 0x1b6a3bdc08102c5 0xffa3bec32b05aa)))) (q (q (q (w 0x180c1cf477f87ee 0x10840d146038576 0xacc3a44781885a 0xd6c1d042b3853a) (w 0xa6614c85148f07 0x62e20e818b0801 0x68220ec0e902ad 0xc1c35b47858032)) (q (w 0x118618484608d6f 0x1e1e19f84210c52 0x119a347c33f0d1d 0x1c2419847898362) (w 0x14f2384c2b90c52 0x118438a453d8612 0x14f629e85f488c3 0x122234ec3070d39))) (q (q (w 0x13e410e45ff8bfe 0xb3e16783fe843b 0xda227cc19f0df1 0x2fc385478b86e2) (w 0x1b223c6c2b9073e 0x18023c7c0c30176 0x15aa3c8c40905be 0xad43ae456b8a5a)) (q (w 0x1e4e0d581a08ebb 0xe223cac35f0715 0x105422d479786be 0x3741af86308f33) (w 0x1e6e07681608c63 0x186623a835f0c31 0xe3a3cec2d50e25 0xd7c3cfc3bf0ca6))))) (q (q (q (q (w 0xbac38f850e8f43 0x1e8e21084088a1f 0x11fa3d2c33d0bcd 0x8f424847a786f6) (w 0x128c23a85828f53 0x1eae13a82588b07 0x743d6c0bf0011 0x1ec615d839e8f5f)) (q (w 0x18123d9c3a90b91 0x1b0415d839f06e2 0xf541e982a08f6b 0x1e4a3dcc3ed0f6f) (w 0x7f23c9c01903ea 0x8240fe47bb841e 0x18240d282008f7b 0x1e5c1af86548f7f))) (q (q (w 0x18ce06e86328cab 0x58a3e0c1930815 0xcc23e1c12302ea 0x197c3a847c58122) (w 0x194c1c4465f854e 0xd2c1f84653878a 0x324092813e8f8f 0x12242f684028f93)) (q (w 0x17b60d781a48807 0x4023e5c19303f5 0x77c02e47cd800e 0xee209fc13d027e) (w 0x77e1bc87750e32 0x1fc2e3833b0b2d 0x17141f983f103be 0xc742e182a7066a)))) (q (q (q (w 0xbac1ed80ef0642 0x18c00b861f0c42 0xf740aa41df8b76 0xb22ddc11302ab) (w 0x1d84247461f836a 0x1aa43b884c68c43 0x159e2b3846a8ec3 0x92a3b8c233044d)) (q (w 0x11cc130846b0cf6 0xe7a33dc48f092a 0x7f23bac3990f5e 0x1e2c1cf47af88be) (w 0x1f4605e80088f9f 0x15a619285690661 0x9721cdc39b0661 0x1243df47d38336))) (q (q (w 0x1f56198832f0572 0x102420881af0341 0x1b041b8839e8faf 0x3bc0b042bb8576) (w 0x1f6e15c84108fb3 0x19fa3eec2b90fad 0xcb20c4c18f0312 0xa6415747df85ca)) (q (w 0x7a626281e88533 0xae435c839b0d91 0xdc41c886048737 0xb7c16b839e8c0b) (w 0xe7400d86ac8d73 0x6c20846ad8742 0xc3e647e18032 0x1f8e39b81668f9b)))))) (q (q (q (q (q (w 0x97412c80f30fa1 0x1c5416b83308fcb 0x108420547e7868a 0x1fae1a282c48fd3) (w 0x1fb61f983d304e1 0xb123f7c30705e9 0xb5416247f185ae 0x48609081628fe7)) (q (w 0x11b23fac2810401 0x1cc2ca47f787ee 0x19c2cd47f980d6 0x116a2cdc7f90b62) (w 0x13cc0f747f98676 0x191632285be89e7 0x18da3fdc0730cd5 0x48c0b04637831a))) (q (q (w 0x172c03985ae8ffb 0x70425b84ec8fff 0x2006045816489db 0x1cea401c5110639) (w 0x1cee0fe81fb007e 0xc72402c2270505 0xcec17586ab0a32 0xbac313849e900f)) (q (w 0x612313c4a50946 0x128c40348098386 0x22c0044807894a 0x119c18684509017) (w 0x214405446388c6 0x6404881a2901b 0x20460958008901f 0x192a409c19f0c95)))) (q (q (q (w 0x204e4098645033a 0x173240ac7290581 0x7ea40bc5cf054e 0x104240cc1b1035a) (w 0x17f429b481b8546 0x146c1af8710903b 0x6c40d681f88e23 0xbf617e86ac83f3)) (q (w 0x25240fc3b104e5 0x203a410c6ad0336 0x1ae4354480f8d92 0x9cc40f839f0586) (w 0x209635c84329047 0xc6a413c4bf08cd 0x3d4325482985d6 0x1f62415c16502c6))) (q (q (w 0x203441547d98252 0x1cd4136482b8fb2 0x240e3873583f2 0x20ac07a80f702b6) (w 0x843e7482d901a 0x20c6100882f8c5a 0x59c09580090502 0x208a416c80d105a)) (q (w 0x20841418363046a 0x97c0d6819b03ee 0x208e0038005044a 0x16621bec37d0739) (w 0x4a4077816700fe 0x22c0b3482d905a 0xdf241ac0f51067 0x20d400480ef04fa))))) (q (q (q (q (w 0x151c1364837838e 0x151e23f826f0762 0xbac19d84450e65 0x1bf425284a30ba2) (w 0x104c35c82a30586 0x191c1d8848f073e 0x1cb429b47338472 0x9ba396c3bf0546)) (q (w 0x3bc41685470e66 0x59c0fb825f0122 0x20dc1b180c501de 0x151e0e388350012) (w 0x151a399c19904bd 0xb8430f45478502 0x151e0ba85468c3f 0x202e0e387d91015))) (q (q (w 0x202c0b280f50011 0x151e0e385470fb2 0x4ac04286110e69 0x56c41886488e6b) (w 0x9b411782350506 0x20ac39a880d03f2 0x664100480b8a8e 0x202c004808b1057)) (q (w 0x1da2405c5470e6a 0x9ba418c0051042 0x25c1ce88310762 0x2442a38735105a) (w 0x202c077812902ce 0x2064411826c8e6b 0x1cd40628283046a 0x4a407781670122)))) (q (q (q (w 0x20b404b85471016 0x1e3424687788a8f 0x1e361b182a08e6b 0x1cd4405c1770129) (w 0x1f640d181671047 0x9cc00280070252 0x101c247482d835a 0xdd41b8839f1063)) (q (w 0x207c1ce483586d2 0x59c00c81a3106a 0x68e0d6827304f2 0x4ac13cc82f0011) (w 0x3dc41681a30506 0x68e2a38645049e 0xa0c095812904f1 0x93c07b81a3046a))) (q (q (w 0x220d1c5470c8a 0x102a13cc07500f6 0xe74356881f036e 0x1bf40db82728d5b) (w 0xfb416183590816 0xdd41b88373073e 0x1ab41b4829d053e 0xbf2356c003010e)) (q (w 0x24046801b0f9e 0x9e412f822f0d5a 0x191407b81a30ed2 0x9fc30842798a8e) (w 0x191407b825f04f2 0x220d1c1a30a8e 0x97a13cc0410036 0x4ac13d80090c5a))))))) (q (q (q (q (q (q (w 0x3dc1d082790c22 0x203c0b9882084f3 0x1da41be8167035a 0x1c09487d9044a) (w 0x9e607b8279000a 0x7240c1882304e5 0x1da42c88167035a 0x1c09487d9044a)) (q (w 0x68c13c80f7000a 0x97a13cc5470c8a 0x2400c82fd84fa 0x68c07b81670082) (w 0xa0413c85470c8a 0x6c0b341a38346 0x1f3c1d0427981ea 0x129438f832086fb))) (q (q (w 0xfbc26083d68a8f 0x129425186188983 0x129439045918752 0xa0c05e88048c33) (w 0x1ab61fb85c48c5b 0x158418f82cb08b5 0x27c26484cb0c9e 0xcec25284a30052)) (q (w 0x132e09481628993 0x58a189c31300b9 0x1fd22b0c645101a 0x19143258165003a) (w 0x15862b08645101a 0x1c440ef44cb8996 0x1ee20efc5c305d6 0x1e5421383350746)))) (q (q (q (w 0x188c2948409063a 0xa9c29b85350b9e 0x1e7c1df85d30546 0x17341af82eb0b22) (w 0x1f640f184a503be 0x1914265864700c6 0x1584094816101a6 0x4fc18783f08e23)) (q (w 0x2d438883c7027a 0x1584094800702c2 0x4fe32284cb00fe 0x1c4614d829d07ad) (w 0xc74210833b0ba1 0x14dc2e786230812 0xefc2e982a3054e 0x17341af85910f3e))) (q (q (w 0x34c17583d103be 0x129409f85a502c2 0x15843ec812903c6 0x1fc2cc864700c6) (w 0x13ea09fc6450996 0x6740ff41df8e22 0x4fc30544cb8fc2 0xd441aa82a0827f)) (q (w 0x5c00e81fe86a3 0x1586104818489f7 0xb7c37f4711841a 0x125238fc4910926) (w 0x11fc1bd829d0dfe 0x13dc18d437b8e3e 0x12fc21144f78712 0xbac28f4423853a))))) (q (q (q (q (w 0x12fc1f6451f87b6 0x1c8617583c28dff 0x203e1f7837f0981 0xb0a2b3c56707fd) (w 0x20861b48749000a 0x12340db82df0869 0x20b6214840a9047 0xd9e160800506cd)) (q (w 0x1b6c16283070e25 0xfdc2fe858c906b 0xc01087748bfb 0x20e612a8200906f) (w 0xb7616e87af0861 0x1ebe14e829f06b1 0x30c1ce483b87da 0x20fe0788008907b))) (q (q (w 0x7ea2a1c5430801 0x2243ea48418082 0x210642081fe8fab 0xd7c3ca856b08e1) (w 0x6cc0d781fe8ad7 0x211632586109087 0xb763f882dd0661 0x17a23f3c29b0fcd)) (q (w 0x118a2f4c29b05ea 0x3b43364847885a 0x199604286648cdb 0xbac1fb881d0789) (w 0x1a5c1f944a5894a 0x212606e85c2903b 0x182a425c37f0ed9 0x12ac35546478c8e)))) (q (q (q (w 0x1f2614587c88d57 0x127a24ec4a90939 0xf643ca449f8956 0x213640686448f2b) (w 0x1d02399c0f90e65 0xf6c35e474187ba 0x1d5616d87548d7b 0xada3a8c3db0ea1)) (q (w 0x5ac2b9484f8766 0x10761f0841c8ae7 0x1f52391c3d90e45 0x5fc42347d58006) (w 0x17de25485f6908f 0x194a37ac4ab0de9 0xf643cf465387b2 0x18c61ee86308f3f))) (q (q (w 0x13da1f0c3e10c65 0xf7c39244f787be 0x142e1f1850a8c67 0x3fe07f80050205) (w 0x1e5a081c84d0c15 0xecc159472587b2 0x1076149841c8f2f 0x15e238dc4ad0e35)) (q (w 0xf6432a457987b6 0x197e1ef865e8cab 0x15a21efc3df0a1d 0xf643d0450f8122) (w 0xb7630482dc8ad3 0x209a3a2c0170e89 0x11d41a347a1841e 0xfdc20043478e4a)))))) (q (q (q (q (q (w 0x8420385ec909b 0x1aec3f5832490a3 0x1fae118825a864b 0xe7a429c3270821) (w 0x5c12e48558586 0x47e08f879a90af 0xb1242cc4450879 0x2176287885b8bd2)) (q (w 0x10d620587290869 0x30607680c10f35 0x1242090c0850241 0x66400447298842) (w 0x1fc307485f8fca 0x218e044800890c3 0x962432c7d104b1 0x8cc12d42218442))) (q (q (w 0x3cc12b48678922 0x205420842578332 0x21a63798214902b 0xf12435c0ed02cd) (w 0xbac220486d85d6 0x21c60d1825a90df 0x126a439c0830145 0x128c22283f70a86)) (q (w 0x44c1e887228a87 0x21d600f80fc8e47 0x11fa43bc21f0309 0xcec37a487986ea) (w 0x11b433c84568deb 0x19e625183f7082a 0x9020e7c1cf0969 0x1ecc2e140cd819a)))) (q (q (q (w 0x170e1bf8760896b 0x12123d9c3eb0ef9 0x36425c487b882a 0x127c2ac86aa90fb) (w 0x21fe2ae86aa8ab3 0x2206145821f0505 0x96a441c1250505 0x221600e819510ee)) (q (w 0x61443b826904b1 0x22261d880fc910f 0x962445c03f0011 0x198a446c009044a) (w 0xcec35548199032 0x189e1e88626911f 0x20fa448c3a90f29 0x6442b47338e66))) (q (q (w 0x215e10f847e907f 0x96a449c1271101 0x225611282830176 0x150a445c0171115) (w 0x96a2a1c475082a 0x66c12c489781e2 0x104024832e9133 0x9740cb88769137)) (q (w 0x65c40a489d84b6 0x12a42bf849c913f 0x22861a484668aff 0x228e24887a70929) (w 0x22962bb85210641 0x1a523abc4210ead 0x36c4244695831a 0x7a60f484a69093))))) (q (q (q (q (w 0x3ea453c0e90495 0x22a6003800304d2 0x1742455c2950b5d 0x60c19148ad8bca) (w 0x12ac19d85848647 0x1be60ce86f8915f 0x22c620588430869 0x58a459c8490b65)) (q (w 0x154421e48b580fe 0xac628b82b0916f 0x20b200ac0150145 0x75c23145178326) (w 0x642f6482d8c2e 0x22e613883ec8bdb 0x1d3c45dc3b507dd 0x12b6256887a917b))) (q (q (w 0x100420282cb083d 0x19bc18882a0917f 0x111422b466f88ca 0x9c42f383f29183) (w 0x179a461c3d307aa 0xf561f883f307aa 0x1d6a337c3790cdd 0x1d6e2328467089a)) (q (w 0x96442084fb0fa1 0xdea27dc19b0fa6 0x11c2462c71f0466 0x6dc37848c787ee) (w 0x1b442a684408de3 0x152c45f48c987ee 0x232e2f383ee917f 0xf4e1e984bf07a9)))) (q (q (q (w 0x2336145828d0309 0xcb2393c7270bc5 0x22430448cf8546 0x7840ec861691a3) (w 0x16f43ff866a91a7 0x23c10048d58b5e 0x10a6214840e91af 0x124a46cc37f10ad)) (q (w 0x81c0fe484b9096 0x1cc0ab48db8386 0x172c035859891bb 0x238627085ba91bf) (w 0x12ba471c4210929 0x130c2dd48e58232 0x23a642b849291cf 0x47625984d30239))) (q (q (w 0x1a22259c6990929 0x206a269c2a707ee 0x51c1e04689830e 0xf120a3c35f0f2a) (w 0x213234cc11b05de 0xef423848eb831a 0x1af4470853a877b 0x5041c080ce91c3)) (q (w 0x8435743818276 0x1192476c25d0742 0x1c2638486290612 0x1802027c04f0145) (w 0xade15c8791056e 0xe7a300c2a30f05 0x109423147838572 0x7c1ca85408f23))))))))) (q (q (q (q (q (q (q (q (w 0x65c0d9840a8a83 0x240cf87e491df 0x1cf6079873c833f 0x22b2438c0f710e1) (w 0xf6c41448ad83c6 0xf761ee86989053 0x1faa34cc26910cd 0xa4431b47eb846a)) (q (w 0x1a5614886948c6f 0x22921f1c3e30ff5 0xf640a347fb87b6 0x219e05d888a828f) (w 0x1c82445c293114d 0xb6c3b343db87b6 0xd1e254834685b7 0x16121ecc3d90ad5))) (q (q (w 0xa541f1456b8956 0xf8e0dd81ea852b 0x3dc0ae882f1089 0x1d1400d87ce8b0b) (w 0x1d160eb81848e43 0x223b3c1d30391 0x59401f80c1107e 0x1caa060c0f702c2)) (q (w 0x11aa395c6510d0a 0x17bc277848307f6 0xd7c1e086550a6a 0x1f3e1fb83d887f7) (w 0x181e1f986070771 0x164e0b5816f0b25 0x13c41f9879d0c0d 0x181e112800889e3)))) (q (q (q (w 0x176a000c0010439 0x4c14c421d8752 0x21442240138802 0x89412e885f0332) (w 0xa6607b88710346 0xa8c35586150809 0x176e1978333066a 0xc5a30ac2a30e71)) (q (w 0x5c42ca405780ae 0x225a18bc5930b42 0x68c0604593844a 0x16560c888408183) (w 0x233a39cc28d0505 0x3c4250479d866a 0x184c3b44871844a 0x21b42e54613844a))) (q (q (w 0x225e042861090db 0x50a452c0ed0c99 0xdc442a48a78706 0x18242ac369053a) (w 0x1dc3dd4061867e 0x231e1af88c6919f 0x1aba478c5fd0b9d 0x1904308485590aa)) (q (w 0x8342ca48f38b5e 0xa6c18485f48b2b 0x7ea389c7130656 0x1bb247ac20d0322) (w 0x205c2e546ed818a 0x1a3e347832a91ef 0x23e6023803f0d15 0x21ba47dc3db0b61))))) (q (q (q (q (w 0x23fe2e588fd87ee 0x2406151834d0661 0x19da481c3a30739 0x241e12f89058042) (w 0x2022484c27f04bd 0x242e0ff82010362 0xaec00283690d81 0x1b0600287208577)) (q (w 0x1a96359878d0d49 0x17e2159c3af0565 0xb6c1ac45f987ee 0x131c1ba876086b3) (w 0x50c0bd46b3873a 0x614108804e8e43 0xa6c38a404f80f2 0x1c5638987f1058a))) (q (q (w 0x3ea3c6c7d90011 0x384459490d802e 0xc4431485f49167 0x170c2634629860e) (w 0x243e210875e8b87 0x108420581ab108d 0x12523abc757108f 0x1bbc210847b04da)) (q (w 0x71c3df46ef8dfa 0x244e16983989223 0x17ca48ac08d02cd 0x1a842df45f380b6) (w 0x6c00b839e8d43 0x14c43a38828922f 0x1d1e02d82eb0c9e 0x16ba2b6c05b0ad9)))) (q (q (q (w 0x1f420b5c5a502d6 0x634279491981ea 0xc2c2bd44f380b6 0x246e25585d08af7) (w 0x168a48ec4450b6d 0xbac358491f81b6 0x1c161b987049243 0x1664175806b0641)) (q (w 0x16c2491c05b0b96 0x1e422d3c5a70e82 0x494004479182fe 0x722493c127124b) (w 0x1cb2494c04d00b2 0x16c1ce839f06b6 0x14dc2a889208e5b 0x10a60c984289257))) (q (q (w 0xafe15f819d0821 0x171a496c1c70011 0x131a2efc5df031a 0xba4257492f86fe) (w 0x162e02d858a85d3 0x24c61aa817707e5 0xefa2afc05b0abd 0x200e02d82eb1006)) (q (w 0x24ce36a87051041 0x54a399c73304bd 0x16c0ab415380b6 0xe2602d838882af) (w 0x5620a8c05b02a1 0x16c1e1415980b6 0xf0602d83c08787 0xe321dfc05b077d)))))) (q (q (q (q (q (w 0x16c1c7438d80b6 0xe2e02d838a871f 0xc721e2c05b0789 0x16c18f431d80b6) (w 0xc6e02d831a863f 0x19aa190c05b0641 0x16c2fb466b80b6 0x91e02d82468bef)) (q (w 0x1b42253c05b094d 0x16c2bb46d180b6 0x163602d858c8aef 0x163a366c05b0d99) (w 0x16c17d458f80b6 0x17f602d85fc85f7 0x1602271c05b09c5 0x16c2bf458180b6))) (q (q (w 0x22be02d88ae8aff 0x23222b5c05b0ad5 0x16c0f448c980b6 0x18de02d863683d3) (w 0x1c3a46ac05b11a9 0x16c1fd470f80b6 0x17fe02d85fe87f7 0x23c2395c05b0e55)) (q (w 0x16c43648f180b6 0x16e02d88dc90db 0x15da415c0171055 0xc2439848dd91ce) (w 0x1cc61a484650db6 0x22ee3db88bb097d 0x1ac473c1fd0b79 0x14b41c6406b80c6)))) (q (q (q (w 0x212445985ac871b 0x22ce0ba85a49093 0x24d603183310b35 0x16621f0c16f07c1) (w 0xc3f7493782de 0xe623f7c8350db6 0x69249cc3850d3a 0x19441e0493b8032)) (q (w 0x17b40fe493d89b2 0xd7c2d345ed83f6 0x212c1f645a78baa 0x1bfc2bd83d69097) (w 0x15ee034815687af 0x9e13280270215 0xc7a085c0170d81 0x8e443c42658c2a))) (q (q (w 0x9b230ac6fd11c6 0x1aec3a1493f8472 0x3dc1ce869d06e6 0x21a60e988688e87) (w 0x13ec0e9882b1029 0x19724a0c19b0fa6 0x21a60cd884110d2 0x97c19186f110ed)) (q (w 0xfca4a1c19b0fa6 0x3c4334466f8cde 0x1ec607c87b08cd3 0x15a4a2c073063d) (w 0xc9c3ad4057889a 0x1d6e1ca8494889b 0x10c232cc659063d 0x89444146b98d72))))) (q (q (q (q (w 0xc00380fc9107 0xdb405884ae928f 0x1c340ee86b486db 0x1c3627084a683bb) (w 0x1b424a4c0850f79 0x1414445494b8c76 0xfbc49887b69117 0xb86170802a9263)) (q (w 0x6c417286d90429 0x9ec15182570ca6 0x235c0ff850f0386 0x1934088864b0332) (w 0xa642e688610c86 0x5dc0b041b18122 0x21b4288832084af 0x52e18c814b029e))) (q (q (w 0x1944190814d10d9 0xe3c29585270c46 0x16ba0a5c3190296 0xc84031814b09fe) (w 0x444175852b0c46 0xe3c293865110da 0x1dca0a6c319054e 0x1943e185a5022a)) (q (w 0xc40a685990672 0xc8417d886d00c6 0x149c31186511052 0xc641c7879f0a56) (w 0xa9c175814b0b5e 0x188c49182968063 0x3841d385370c7e 0x59c088886d0ca6)))) (q (q (q (w 0x26a032c5af01a6 0xe8c1f68335020e 0x21b41c48131026a 0x147426686510a52) (w 0x18c19085230a36 0xc641e783cb00ca 0x41e0a58097078e 0x1694098c1750ff9)) (q (w 0x34c0a585af020e 0x41e01882a705d6 0x95c325807b0c1d 0x52c2d781070b32) (w 0xc406982a705d6 0x52c30785ae820f 0x151c031803101a6 0x53615382eb020e))) (q (q (w 0x166419b83a500c9 0x18c2948389029a 0xefc2a383df0a6a 0xbac0a58031020e) (w 0xc6a018c2a70632 0xb9c09c85470132 0x14a41c780d7020a 0x14dc29a84d50c46)) (q (w 0xe9c1d283c10a76 0x2662c4831a80cb 0x1d4206bc5550941 0xf0429a852900ca) (w 0x172c2e788f706be 0x19432a41058b9a 0xb8c206406586be 0x1912016c6df005a))))))) (q (q (q (q (q (q (w 0xea42e9802d0fea 0xb413941078746 0x97c30f81b5043e 0x186407085bf033e) (w 0x1941518023020e 0x5a400581051026 0x5740ad81110b96 0x4bc0028003025a)) (q (w 0x8e04b85cd06be 0x4b401181770b31 0x8e09780050006 0xb62b785250f29) (w 0x128c2e884150912 0x25e2d780dd04c2 0xa401280a705d1 0x43422083dd08ee))) (q (q (w 0x1544328856f021e 0x14ac293852509a2 0xd7c3ca83d90a5e 0x16640b780dd0946) (w 0x8040ff81bb041e 0x9a42e983f7012e 0x198c2e782610c16 0xa6331890b0b5e)) (q (w 0xea42e982691215 0xa630586630052 0x1dd4049844d0d71 0xa0c0ea81d90d52) (w 0x66c1ce80c306c6 0x9a44048185044a 0x6440cc80090b26 0x172a04bc60b0cc6)))) (q (q (q (w 0xa8c1ad8113094a 0x1dd41ce85a50106 0x16bc141828d03aa 0x8940cd85cf030e) (w 0x164c1348809030a 0x198c0c881990012 0x2441e80970c16 0x25e30586630332)) (q (w 0xfdc2e884150acd 0xa0c0f8846308ea 0x2094151835b0186 0x9cc11a8775073a) (w 0xe8c04b85d30646 0x8940cd85cf0322 0x198c0cc80090b26 0x17e42e840a78c16))) (q (q (w 0x209423184750546 0x8d414181f10eea 0x25c2e9832304e6 0x29c2c9819b0b9e) (w 0x6440cc8009044a 0x1592082c6630c16 0x8dc2e980c706b6 0x182c11284a304d2)) (q (w 0x41440f810784c2 0x164c0cd85cf0322 0x182c33181990012 0xec404b4105814e) (w 0x66400485930646 0x1d3a04bc6630c16 0x18a43d0810d82f6 0xebc34b83ab04e2))))) (q (q (q (q (w 0x100c20a85d1073a 0x209435783a10546 0x66c2e781870946 0x30c1308125014e) (w 0x61413485d3020a 0x242c98191012e 0x25e30586630332 0x542053c8d710c5)) (q (w 0x196c40b410589c2 0xcec2cc410f8546 0x43c0d984fa825b 0xbac0a5410f902e) (w 0x17341af85af021e 0x2252087c60b0cc6 0x235c46880090f56 0x4e630586630322))) (q (q (w 0x71c305808f1119 0x1b74162414b8cc6 0x210c2f486770c36 0x172c09c81c70296) (w 0x182c3318191021e 0x2c41b784ae821f 0x11b422c8303004a 0x54404e809f08e2)) (q (w 0x138426686850aae 0x128c291851b0c9e 0xbac18e402582de 0xfdc2648025013b) (w 0x16642e7833b02de 0x80c10588ef00c6 0x6442d781fb0402 0x174446885cb005e)))) (q (q (q (w 0x182c33181c711ea 0x85c06980f90012 0x43c2c9825904ba 0x9630586630322) (w 0x233c0a880690b31 0x189c29d85d109c2 0x198c0e385af0d7a 0xd84276409f850a)) (q (w 0x10ec23882ab03a2 0x1544277840510de 0x1af429b85350bf6 0x8042d285cf030e) (w 0x16bc01f81270cba 0x71c017860b1156 0x1662058c2eb0cc6 0x189c0b685d1119e))) (q (q (w 0x224c2d28113013e 0xa0c14281d5030a 0x182c2d7820104aa 0x27e0698663038e) (w 0x1af40b681050a75 0x201c2e841058226 0x80c09cc209021f 0xa0c12a81fb0297)) (q (w 0x16944498185051a 0x18c03b8599020a 0x182c2d780b1013e 0x34c33181c7004a) (w 0x49c39c8184813f 0x1a408240b19126 0x24842e888cf0b32 0x169435e85370aa2)))))) (q (q (q (q (q (w 0x16bc04f82170162 0x198c0e380250c16 0x4e42cc409f81a6 0x80c031807710ee) (w 0x66c27d865d04b2 0x182c04f83f70b9e 0x27e33181c7004a 0x173209cc92b0d79)) (q (w 0x134c1ad835f11da 0x97442a81870b9a 0x1f4c2e7825b042e 0xc18c860b013e) (w 0xc204fc663000e 0x5362e6803186be 0x66c00485cf0b26 0x27c30586630332))) (q (q (w 0x164c07c8008829f 0xc420885ce82a3 0x5442e68865003e 0x27e04f860b029e) (w 0x182c04f814f04b9 0x70c43b8258813f 0x172c012819911ae 0x53e331860b013e)) (q (w 0x202430581f10441 0x19da0adc0250cc6 0x9643f8816d83ee 0x70c04f85cb08c6) (w 0x67e305866309f6 0xe3c23882ad0001 0x13bc29c835f07ba 0x10f42a785530a52)))) (q (q (q (w 0xfdc0cf85d1088a 0x8a40ad84fb0b9e 0xa4c30581bb1012 0x2405285cd0b5e) (w 0xdea0adc663004a 0x150c2e9871f047a 0x173c0c382850ba2 0x174c3ac8618833f)) (q (w 0x1694391811307a2 0x182c2d78881047a 0x7640f086c2836b 0x66c0cf81b5030a) (w 0x56c44a835f04b2 0x53c00487d10176 0x34c04f85cb004a 0x182c0a885cd0cc6))) (q (q (w 0x176c0238282829f 0xfdc0c385d1033e 0xd2436541518b9e 0x182c32e825502a2) (w 0x22433382030402 0x172c0a78663038e 0x184025415b813e 0x12442e94061865e)) (q (w 0x15f4200849d0826 0xf0c29b85310bf6 0xa1411e806105ca 0x8240c2815b0506) (w 0x44c1e88151119e 0x173c05885a507ee 0x80432e818704aa 0x71c33380890406))))) (q (q (q (q (w 0x182c33185af029e 0x18604f85cb004a 0x11142e984750cf1 0x21dc3de85d1118a) (w 0x173c012825b042e 0x80c30580610fa6 0x172c04482010cce 0x9604f8663038e)) (q (w 0x97412d81990c0d 0x198c0308025013f 0xa0408340258c16 0x202413485d30752) (w 0x66c2e78191004a 0x1692030c60b0cc6 0x9cc11a88830e46 0x9430585af0902))) (q (q (w 0x13bc1948400820f 0x14dc29a83a30bf6 0x44c1e887410c32 0x220a0a7c3f706be) (w 0x53c2d24151851a 0x174c134818502a2 0x173406e8061020e 0x64404b80090b9e)) (q (w 0x97c0c381990336 0x9430586630b5e 0x25e31a82f680c3 0x23c083c0310b95) (w 0x93c33185cf0052 0x182c1128009004a 0xa43f0890a8053 0x87c12782250012)))) (q (q (q (w 0x198c305802500c2 0x89436080088053 0xa42e6860b00c2 0x93c10f86631216) (w 0xa63058061004a 0x1862e788550299 0x1c001860b1286 0xa433180890b96)) (q (w 0x21040cd8060829b 0x9a413581850296 0x1dc2e58599029a 0x9430580630112) (w 0x198c01480070006 0x4e42ed85ca80c3 0x1744141804707ee 0x173c2d787bd03aa))) (q (q (w 0x7f410181870cba 0x80412780b10b4a 0x9403081f90c16 0x4e63318029038e) (w 0x176c36583490ba1 0x1c8c1fb85cd10aa 0x9a414185d3008e 0x16bc09c8185046a)) (q (w 0x19742e780070006 0x16940fe8203030e 0x182c100824f0162 0x71c012806103f2) (w 0x612014c6630052 0x4142cc406183b2 0x22403b85a50b96 0x34c33185af0162)))))))) (q (q (q (q (q (q (q (w 0x182c014825100c6 0x8d40304105804a 0x41400480bb0506 0x20ac40c820103f6) (w 0xa412882530cc6 0xbda030c0250c16 0xb623a83a9005a 0x128c40482690ba6)) (q (w 0x1ccc2e680d304c2 0x182c012825104a6 0x4160148663038e 0xd7c1c58475012d) (w 0xa406982610946 0x9ac2e980250752 0x94c39985cd020a 0x182c012802904a2))) (q (q (w 0x963318061038e 0x942e7885d020d 0x1742014c645070e 0x80c20984211182) (w 0x18625181ff0816 0x10fc17287a5065d 0x123c23185d1088a 0x1544030840703e2)) (q (w 0xa8c1c7852b0aba 0x25e0dd835f0cee 0xefc082c3d11165 0x4e601285530a72) (w 0x110c22286170ba1 0xbac0f88139087e 0x6ec04b85cb102a 0x60c11a82390506)))) (q (q (q (w 0xe1c014851704da 0xd7c137813f0c8a 0x4a4003800501a6 0x3b409f815f017a) (w 0x5dc10a4097804a 0x6142e9823d0e52 0x18240fe80290b22 0x1c002827703aa)) (q (w 0x94322813f0b7e 0x166422286f48273 0x5dc20985d10b96 0xa8c24a88e30a1e) (w 0x149c1c5838f0746 0x90423981050e56 0x16442e98517030a 0xa0c0e1835f0052))) (q (q (w 0x4fc0af80970272 0x2f405a85bf0c8a 0x14003812901da 0xa606980250946) (w 0x174c29b855d00c1 0xc42c883bf0b9e 0x16fc08282eb06be 0x172c00e813f0206)) (q (w 0xa4004801f0a1e 0xe1c3e68645004a 0x14ac2f2887e80c3 0xd241c785d110d2) (w 0xccc19782a3066a 0xa4079800901a6 0x174c1af817702be 0x25e01280610752))))) (q (q (q (q (w 0x238c46f88ad021d 0x20540cd82530b7a 0x3cc1c380970b96 0x174c0bb85990746) (w 0x25e01280610752 0x25c2e7868b020d 0x57c03080f3070e 0x19441df4097804a)) (q (w 0x4141af82eb0a4e 0x2f601280d30f2a 0x1afa087c0970b96 0x41439584450df6) (w 0xcd41f583490ba2 0x149c2ae810f065e 0x25c3ca835f0a56 0x940af80d30946))) (q (q (w 0x8140d481ce812f 0x1aac21f8455050e 0xd242e88445093e 0x15442be8331066a) (w 0x14dc29882a30aba 0x169408283bf0ad2 0x128c0bb81750b32 0x3cc004802f01a6)) (q (w 0x940af802900c2 0xbe1af809705ca 0x1db41d183a90d4d 0x94c12a8283017a) (w 0xc414f85cf102a 0xe1c01785cb05e6 0x2404b80490c96 0xa4012806101e6)))) (q (q (q (w 0x25e1e885a4805f 0x95432880b1077e 0xbac44f88150a4e 0xc41af85cf0f2a) (w 0x58c04386410082 0x2432580d3070e 0x94030802901e6 0x203c24940bd805e)) (q (w 0x94c12a85d30162 0x227c40a83a30752 0x10401885cf017a 0xbc0b180870c82) (w 0x3cc004864b070e 0xa601280610052 0xcec35585190639 0x172c2cc88ad11be))) (q (q (w 0xb34257402f8ba2 0x224404d84f701be 0x4541e783cb0752 0x5d42d28117026a) (w 0xf14088816102d2 0x13343288529077e 0xc74291851b0a3a 0x1861af8029004a)) (q (w 0x45c08a80df095d 0xefc1e287950796 0x146c28e86510a52 0x1cac383409b86be) (w 0x102408284750826 0x173c04d83210546 0x5d41d185a50cbe 0xcdc19c83f107da)))))) (q (q (q (q (q (w 0x942518061066a 0x2242030c2eb06be 0x1cf4325409b81c2 0x1042058c02502c2) (w 0xa8c47b80bd8336 0x43e01480b081bf 0x4fa08ac1770049 0x173a087c115021e)) (q (w 0x45618c8107820e 0x59a08bc19d0d45 0x4e608b81358fea 0x18c46f85bd022a) (w 0xc64087859900c2 0x16fa030c029004a 0xa41d481b10b22 0xbda08ac02506be))) (q (q (w 0x8942b8825b04c2 0x59c08286410e56 0xd7c01484a302c2 0x172c08a8645004a) (w 0xea41fd414b88ea 0x1a4c27c81050b9e 0x11d40a581110c96 0x191401280290946)) (q (w 0x18603085cb022a 0xa8c19d87a30ba1 0x58408285471006 0x20342e5812905d6) (w 0x9409c80630122 0x24143fa41158052 0x41c32680910c96 0x21843218599022a)))) (q (q (q (w 0x174c012835f0052 0x241c2e5413980c2 0x192c095803104fe 0x536012802902ce) (w 0x53e09c86450b9e 0x35c11280310c81 0x9401485cf029e 0x1e8a0a7c1390c8a)) (q (w 0xbac01784230582 0x5840bb83870632 0xa42de87e10c96 0xd240ee4151804a) (w 0xd9406880c682b7 0x13141f1828281a3 0x1aac2ac8563050a 0x3441da83ed066a))) (q (q (w 0x6140ad85d1115a 0x96c0c38269020a 0x190411287690de6 0x5dc0ba81510b96) (w 0x18c3f0864b02c2 0x53c2de8029070e 0x4e432280610ba6 0x204c4844061804a)) (q (w 0x19140a7806102ce 0x18601480250272 0x4e601881510b9d 0x172c06f82eb0a8d) (w 0x1841e383870c9a 0xa40b3806306be 0x1a1c0f540df804a 0x12640c384390886))))) (q (q (q (q (w 0x13142be802f0d9a 0x14c40878475102a 0xcd42e987e10a76 0x200c09c85cf077e) (w 0x128c18c803105d6 0xd7c03083c7070e 0x2302018c5bd00c6 0x104c3d185d1115a)) (q (w 0x1882087c4a30812 0x174c08783e7080e 0x14d42ae85ef097a 0x16f403084a30a6e) (w 0x1884203832a821f 0x4e603083e707d2 0xb9409c814b0ba5 0x96c130810f077e))) (q (q (w 0x20430982250ed2 0xc42e58641011a 0x940b0816701be 0xa41af8061078e) (w 0xa435180248063 0x14d4294809a8103 0x1841e382eb077e 0x19342e5835f0b7e)) (q (w 0xa401280310c8a 0x37e41980248137 0x20403f81150b31 0x41c04d85d301be) (w 0xc4322864d06be 0x192018c029004a 0x2c40981711036 0x1841e3864b0222)))) (q (q (q (w 0x9401881230b4a 0x2c418c81070b32 0xe1c18c8023027e 0x192c03083c70052) (w 0x9401881230b4a 0x3840a685be8047 0x173c19882a3071e 0x190434983e90ce6)) (q (w 0x14d429480230b96 0x4a4325835f0782 0x1841e380310222 0xdf2011c0250052) (w 0x8c2e6864b01ea 0x972014c0250252 0xc607a81290b0a 0xa401080f50269))) (q (q (w 0x192c018864502ba 0x9401185cd0346 0xc6060813e8053 0xf9c34b83eb00ad) (w 0x16f4175802f0e5a 0x41444e804300c6 0x20fc04a80f710aa 0x164c47983190532)) (q (w 0x18440bb81450346 0x8c2e680310052 0x19f4012402f804a 0x19c202bc0230b9a) (w 0xec42f785d30d42 0xefc39685350746 0x18c32382eb020a 0xc401484a302ce))))))) (q (q (q (q (q (q (w 0xbc01280230b9a 0x117c1f6406186b6 0x8540d283730812 0x754100860906d2) (w 0xe5c0e3828303fa 0x3bc0af80570726 0xa40bb806101ea 0x9401185cd0062)) (q (w 0x1b1a030c02f0c8a 0xbac3a38099066a 0xe642e582a3080e 0x15f41d1864f0e16) (w 0x174c350849d0b06 0x694082823d0e52 0x804304828f042a 0xa0c14281fd03aa))) (q (q (w 0x3d40af8057038e 0xa40bb81750346 0x9401185cd0062 0x15e030802f0c8a) (w 0x1a8428e85ef0ce1 0xec417583210ba6 0x18c32382a30746 0x1960b383a1073a)) (q (w 0xa4251806100ae 0x9401185cd0062 0x128c0324057805e 0x8c2e680310052) (w 0x12ea030c02f004a 0xf0c2898133004e 0xa2421b844705a2 0x12641ae8485090e)))) (q (q (q (w 0x1cac2b7846d093a 0x133c29c86850c76 0x92428184fd0c5e 0x1ca42e986a108ea) (w 0x60c1148105042a 0x1dc41138187034a 0x128c0fe82010c12 0x5d42d281690346)) (q (w 0x85c2df81770b32 0x57c07780f501a6 0x15c48c81c70062 0x191401280230b9a) (w 0x1860308027805e 0x314081802702cd 0xa4017805700c2 0x9401185cd0062))) (q (q (w 0x961af855e8047 0xf12013c2a31289 0x14cc1e2402986be 0xc61fb8632805f) (w 0x15e1e3810507e1 0x1ad420581ab0425 0x1ecc35d842102b6 0xec417282eb0b96)) (q (w 0x1e043f2406182ee 0x1184178808d091a 0xd3c3e283850662 0x19448788f680cb) (w 0x1e5415180e10b7e 0xd7c2f383a30712 0x195c48d83b10b9a 0x1d3c38c86da80cb))))) (q (q (q (q (w 0xb9417580610b96 0x1942938651077e 0xd3c1da83b700ae 0xec42e6835f0bce) (w 0x173a02bc6571236 0xa8c20984210efe 0x172c197833108c2 0x1664318857b00c6)) (q (w 0x16941ea871702d2 0x14ac27085fb0ae6 0x16bc06e87950a5e 0x17341d184a300ae) (w 0x195c2f3834f0762 0x188434d40579236 0x18632b891b00ae 0x10ac3b183490fdd))) (q (q (w 0x246c34d865700c2 0xd7c018406180ae 0x172c2e686c70826 0x1d8c2e783c700c2) (w 0x195c48d805707da 0x1960f685bc8063 0xa8c15387a30b9d 0x172c2e686571236)) (q (w 0x1c74414408180c2 0x15c247847306be 0x20419a85cb0b9a 0xd4c39f85cf07ee) (w 0x195c48d80610062 0x152429088288133 0x172c04c841307fe 0x173c1fb8081066a)))) (q (q (q (w 0x18401883530e7e 0x24b2018c6571236 0x16f40ff806b106e 0xd5c2cc806311be) (w 0x117c1b183490b96 0xc425f8375091e 0x18648d80570cae 0x8b4155818909d9)) (q (w 0x100401b81d1015e 0x10ec235847107fe 0x1a142ba83c510de 0x146c28e86510a9a) (w 0xc72035c2eb07ee 0xcd4175806b00c2 0x104c1ad85cf0b96 0x1d943808375091e))) (q (q (w 0xc448d84bf0692 0x15ea030c0570cae 0x1ae25180690cb2 0x1ac2d780f70ddd) (w 0xe741cc80d30546 0xc40b480610c2a 0x12fc19a865700ae 0xd242e583570b32)) (q (w 0x1d8c38240619236 0xd2425f80610ea6 0x195c02b80310eca 0x1f542de40619236) (w 0x3bc2df86950012 0x188420985cf0e86 0x24cc49c82a30c06 0x34c48d87650ec6)))))) (q (q (q (w 0x124c1308373073a 0xc403083ed06fe 0x22035c0570cae 0xfb43b189330c06) (w 0x195c02b891b0eca 0x9a402780610062 0xb64310842d0cd2 0x5ec3b189331272)) (q (w 0xdfc24983f300d6 0x1d9403087b907da 0x246c32b80570062 0x17c1078872809f) (w 0x1a540c188a90b7a 0x5ec02785bf04da 0x34c13082d900d6 0xdcc1bf839d0926))) (q (w 0x173c3dc83f3053e 0xa8c310842d0826 0x1d943b189331272 0xfb448d86570062) (w 0x27c05700c2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1992482575180009390086),(9,59485062437019035034756677438475403335),(10,62871485216827956612153484),(17,63),(18,576511335677280282),(19,12323321301549594304543),(20,190221350682650),(22,576527278595833878),(23,157785422118938),(24,1753217),(39,1745025),(43,1777793),(45,86441110967258649668608022),(48,1712257),(50,11142617080943813640206),(75,1278045),(78,183623811194894),(79,828762948495392906),(83,7637740269920173834383),(94,127006882062511),(101,233653469265962),(102,604178819176509683061008597138),(104,529902416524211926044438085779),(107,8486326530506415587471),(127,117659959279767),(130,10805829725),(133,14429577351),(134,8892321552004862410896),(139,8523183983808495141006),(142,1106930760056754487302),(143,824246703410618515),(144,788217906391654539),(150,79172421165135),(152,10671595670),(154,788221204926480526),(163,104584701383991391013838879),(169,10551816850933027127318),(170,10551816850933027127310),(171,10551816850933027094542),(172,10551816850382935736334),(173,1121528813870244013),(181,10604478497),(182,7637843855460718141578),(190,222104838832168),(196,31131758528153741401669642),(197,13208413748962376736809),(234,103915594293390),(238,1121528813870252205),(239,13490192540),(244,4722645732437975711782),(270,1035945570160394329),(291,4722645736836559159318),(306,100953275899579284265820174),(311,16644513974),(312,14228791503),(316,968383331963191431),(330,4722722293080878473238),(344,15053002578592818323462),(345,14430101705),(347,1117024664487125199),(349,118211392749703),(351,127008022847623),(359,13208332681419164295238),(365,16711819465),(366,576949579437753854169768378502),(368,119308287025286),(374,136903627784342),(382,100616790917270),(393,995390085313699978),(395,86871888756769),(399,1504246261309030414),(400,1504245711217672206),(401,16644513965),(402,596756620066319953411897024646),(416,116562259992721),(419,544983939262496824),(424,14228791441),(428,9187559527530716823696),(435,7896161342680993431751),(438,28110587807869520008265734),(446,118210788769938),(448,56826155070416369027793036),(453,1540279456911474710),(454,1932092624492609558),(455,1540278906820018198),(461,1040449725315334286),(470,136903762043084),(477,1035929630799093894),(478,1666385743230418971),(479,190221686292554),(480,190221686292506),(482,190221015138330),(489,1121528813198770333),(490,136903157612701),(491,1085486271680610460),(493,190221686267930),(494,190221014786059),(496,26599578080276728162426894),(526,10551929453568162258958),(529,16175128777),(532,1121523314097250473),(538,1117024664486740134),(560,132506722107595),(561,132506721845420),(591,208914793332796),(592,8486326530506415587462),(595,28992077886),(598,13872496542763753201720),(599,3099395317538511470598),(600,216055242899462),(601,108208048306936699987705926),(602,1117010367546597430),(603,222652312666118),(604,224851335921670),(605,224853617901608),(607,16174973137),(608,118761484189852),(609,3514655),(610,3547439),(611,9187577558973267247304),(613,127005405601927),(619,3383583),(623,113810192195723),(624,3547423),(625,576524530555174974),(626,218258695880776),(627,788217906391629963),(628,10551929453568162258970),(630,1697298636805591089158),(631,3449203),(632,1117010369292394656),(633,38689426536200734379425806),(636,127007486042247),(640,87421510361227),(642,3547447),(643,64685206127272410331078795),(644,118761216123083),(645,316938947219255821704282751007),(646,963886330949066886),(647,932353986262196362),(651,136904701239465),(652,3023183),(655,576504738070642702),(656,3514703),(660,3449175),(662,3514711),(668,3514715),(670,9150670554527931392200),(671,9150670554527931400392),(672,119310837670039),(674,1884259),(678,3416427),(680,3481963),(685,8154384215269987958920),(688,1085466478122492072),(693,62127776186416),(694,23287824446),(698,3449191),(699,28723642430),(700,576511335341875262),(701,86441110967250403264217105),(703,66526628003900),(704,576524531226345534),(707,833263249520951440),(709,28186771518),(710,28455206974),(711,4722645723640808816662),(713,118209849516179),(714,1085468127255666827),(717,927828394320977935),(723,12766110782587569143886),(733,10551816850933027151886),(737,9187559539076595646664),(750,9187528005075795230806),(751,8855473083357954695207),(754,95667176218673),(755,16711885004),(756,113812943519882),(757,1612398074985767010),(758,8597218666330316988586),(759,3449209),(760,13872496542763753201752),(761,27717009470),(762,9150670557827942711496),(763,66526359568440),(765,3481959),(766,576517381850382374),(767,4722911475605067776056),(768,118207566995527),(770,977399330801049742),(771,100617327558790),(772,96218677321870),(774,113812742217870),(776,968374535870169230),(777,8486326528305781694598),(779,1121528814205984944),(781,127558852468911),(782,540493534781161518),(784,136904768725208),(785,3481935),(786,3449143),(789,1080982672120594589),(790,6936795525814429106327),(795,4722830383871055749134),(796,1040432131183337622),(797,3416445),(798,932341891634380959),(800,87420973473870),(801,96217938968715),(804,87421577412742),(805,10671579270),(806,932341340804694166),(807,3383631),(808,3416411),(811,2031745),(814,1040432130981970062),(816,96218408665227),(818,96768768598155),(819,113811266068619),(820,972895731307700371),(821,4722645723640808783886),(822,101167351980179),(823,1085489020191244448),(826,941366134862626954),(827,113812742193290),(829,5050894460773104542368099266248726),(831,1918659564040838266886),(832,1918673076490464280582),(833,136350046003230),(834,3416435),(836,15502729255),(838,936862532081139847),(839,1085484072322023622),(840,13208332681418425950255),(843,14564384972),(844,1121523862846480534),(845,132505916866767),(846,121510196502728),(847,15906611372),(848,16644489273),(850,968387733029568659),(852,136904768684244),(853,202317723467824),(854,126456051818550),(856,199019188731978),(857,75264487744112722691293334),(858,1121528813870252208),(859,121510599155912),(866,1080963428250878096),(867,132506722214096),(868,1040449725517127830),(869,114363102093451),(871,132506654793897),(872,27918336062),(873,932332544376094859),(874,8486475169637500305608),(875,114363102478471),(877,8486466158589753508040),(880,9187577558973267239112),(881,136903963369680),(882,14765654105),(883,10551929453568162258973),(884,15906570445),(885,13208413754460270772294),(886,116010826260627),(887,9187564043225643262134),(888,127006009647273),(889,136904701305001),(891,1044962121505947848),(892,127007485976711),(894,1121530463808970968),(895,132505916866772),(896,9187514494833246453960),(897,4462635249165255837419295248351370),(900,8892371093253386789040),(901,1040450275608510671),(902,19261292606),(903,38688541092472550863323153),(904,132503232192687),(905,9150670554527931424966),(906,74962293182696112835387526),(907,13758603409),(909,208915330375772),(912,544750442739652453674754637964),(914,188022394642502),(915,9150521906047507890285),(916,1121530463808970936),(917,1878071421143056466),(918,65289927034732197483986958),(919,69521130771167260804972683),(920,8892366589103936438448),(921,7932924208295196278922),(922,9187518998432672325779),(923,100615985488010),(925,792729753094414482),(927,9187564043225508987080),(928,190221014786077),(929,4665501443627175631593579119829151),(930,130304208887976),(932,118761685942470),(933,132506654941382),(934,132506990485703),(935,132505916833952),(938,14430118089),(939,1121528813870039214),(941,9187523502031762817175),(942,136904701501641),(943,1044962121707339982),(944,9187559539076260069576),(945,1121528813870358744),(946,136905372664009),(947,97318457401482),(948,100616455241875),(949,118209782268051),(950,16443408573),(951,136903627743435),(952,134702389682322),(954,972895730300936330),(955,819742003734659211),(956,127558852731087),(957,932333094467485841),(958,8486479672687237652682),(959,196819561537606),(961,1040450275608486038),(962,819750800968704143),(963,9187564043225576104141),(964,1085495067505270953),(965,14564352146),(966,968361891486318726),(967,1040449725315375251),(968,132506654736553),(969,100067437764751),(970,188022394642454),(971,136903627759817),(972,111225898316026437949849648),(973,824246703410593939),(974,932356183070220359),(977,136905372786886),(978,136903761993935),(979,16443449524),(980,1121523863249158325),(981,103916198355110),(982,116008611299462),(983,1080981022584717456),(984,972895730905047175),(986,968387729405624455),(987,14832697501),(988,118761216082077),(989,1085463728873414798),(990,1085463729074946190),(991,8486322025257252274310),(992,127558852403369),(993,10671595662),(995,120960171901073),(996,990891434562527379),(997,1040428282691272873),(998,117659959222411),(999,463919145969664022),(1001,1040432681274695830),(1003,1040440377788973190),(1004,118208238706835),(1005,127008023109798),(1006,8523364149785366216838),(1007,936862535235256395),(1008,15503319175),(1009,824246153319137418),(1011,132505044328590),(1012,136905372786854),(1013,103916131229846),(1014,995414278797525149),(1016,1049465171377447046),(1017,1035947225669755014),(1018,96218408771726),(1019,203417436610610),(1020,111225898279992691517685777),(1021,4722722307926835838990),(1023,113260301246479),(1024,788217906391597191),(1026,6936795525814429106322),(1028,98967791952040),(1029,62266099902258014200086662),(1030,96217938935951),(1032,87421577478278),(1034,1040449175492542598),(1035,126458199138375),(1037,15503507527),(1038,118211460300960),(1040,69521204589671502350762184),(1041,131957033476281),(1043,132506722140336),(1044,183623811194950),(1046,9187564043776405405867),(1047,968365739173101703),(1048,9187577554024525258919),(1050,69521389052606440527167622),(1052,6752314571529672384654),(1053,8855428066060157960336),(1055,101167351849095),(1056,96768768655499),(1057,128104850071694),(1058,968374535870070918),(1059,136905372786857),(1060,117659959279639),(1061,1121515068431245496),(1062,196819561537574),(1063,136904701567177),(1064,128106460790951),(1065,1040446426780582031),(1066,8486470661086043586694),(1067,134704402981043),(1068,199019188731946),(1069,69521130766659259036942470),(1070,569517103240364572985693126790),(1071,6789226074074862731402),(1072,96217938968721),(1075,10403111055),(1077,824246153319178382),(1078,190229336703002),(1079,199018181943338),(1080,8486470648443270488198),(1082,963879732268687506),(1083,100617327837352),(1084,16443400372),(1085,113643749955257346237980728),(1086,1841989291568414730),(1090,828762948294205575),(1091,1121496924073296038),(1092,9187455916698049331334),(1093,15975272211790069809183),(1095,1657386790581305361),(1096,188024609234966),(1098,846777897297723539),(1099,7932924206644854997131),(1100,1040432681274720431),(1101,114363102224523),(1102,1040432681274671254),(1104,132506722099376),(1105,136904768422068),(1106,7637776301465502171283),(1107,74054823978158554413744268),(1109,10603716655),(1110,131951059410991),(1111,508950192763306001),(1112,9150666051475844939918),(1114,788217906391629969),(1115,233653469462570),(1116,120960776306895),(1117,9187564031129941180573),(1118,136905372696736),(1119,1010267275345448851108805279782),(1120,1657395039200673840),(1121,1121517817142968477),(1122,9187559539074112315559),(1123,203416564064306),(1124,576517382118817834),(1125,136903963279520),(1126,12684951709),(1128,932341341543014539),(1129,1121528813870096557),(1130,62266099888730167451058198),(1131,932341341542989959),(1132,134705006960819),(1133,96218878451854),(1134,4722645723640808841230),(1135,113259361722383),(1136,2914864804417272782862),(1137,1121528813870317752),(1138,25390246441282633933602822),(1139,96768432914478),(1140,9187451442787450806451),(1141,1612345848115945519),(1144,1035898287737520166),(1146,1085468127255675049),(1147,126458200178759),(1148,8486466158036507517062),(1149,12766074727397840896026),(1150,199018517487658),(1151,199025429897258),(1152,1085481319381712967),(1153,118211594076249),(1154,932336941617201287),(1157,833264898855452814),(1158,819742003734659215),(1159,9187564043225710379214),(1160,8486322025255373201542),(1161,972895731106586825),(1162,932332544376094855),(1163,118761685377159),(1165,1966209),(1166,131951999426590),(1167,819740896169000983),(1168,199019188731983),(1170,86322065784966),(1171,10537361542),(1172,783720353943920781),(1174,96218744242310),(1175,75264487744115471537578184),(1176,972865491113844881),(1177,8486497688185728516296),(1178,7674737334260475486223),(1179,9663946783),(1181,1035927981128999055),(1182,157786093273114),(1183,134702591033512),(1184,69823362217051073117806765),(1187,117658348609675),(1188,8892118868581959327883),(1189,25569525822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521447,get4 s2521447 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521447 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161c02fc09102f5 0x1ae13680a10306 0x11fc0c1805f0425 0x5ea02fc0a10926) (w 0x28402f806b0e86 0xf5c150876f065e 0x24cc1f987b9009e 0xfb4310842d0ec6)) (q (w 0x15c018876500c2 0xbd2018c91b0cae 0xbc373404f8a12 0x14e41ed402f8226) (w 0x17e07085be80af 0xf02030c82106c9 0xd7c1c7406b86be 0x266277858a8103))) (q (q (w 0x17cc2ab409b88da 0xb4c20440a188b6 0x3741c540b18dee 0x5bc33540c18752) (w 0x386296838e81bf 0x2392081c94b0935 0xf341e483c507ba 0x15e415482a50ca2)) (q (w 0xd7c175850b0da2 0x43e311858c820f 0x163208ac34d08c9 0x8d43d440cb8196) (w 0x123c49f84948267 0x4fe2a8858c8273 0x40e22284ab0205 0x52e0fe893b03f5)))) (q (q (q (w 0x235a0a6c0c5044d 0x1e4c197414f833a 0x1e9c471415188c2 0x1e4c198415d8e52) (w 0x32e17580ca833f 0x21b20d1c70d02a9 0xbac1e241a586be 0x6d62e081b186be)) (q (w 0x173a0e7c1b10b61 0xe342bb41e18dd6 0xbac46441eb854e 0xcc416a86b683f3) (w 0xec44994205865e 0xfdc27142218dc6 0x9263f0865c8453 0x12ca12bc0230afd))) (q (q (w 0x162c0f585750746 0x1b420f5c2a707ee 0xa2601882878046 0x1f2a09fc13f0881) (w 0x1cc1904293841a 0x228c0d98840852f 0xa6612a8251043e 0x10c414e82df11d1)) (q (w 0x7ea152c21f1146 0xaa610f88f50ac2 0x124c46c883b10ad 0x61415289410762) (w 0x71c12882a9043e 0x1dc044829904aa 0x26e1fb809a8533 0x16d2154c27d0401))))) (q (q (q (q (w 0x8c01885b303d6 0x17520f5c031052a 0x13bc33b85d7118e 0xc420881eb0b16) (w 0x5e446541eb8046 0x115a156c7b70e2e 0x202166c5b7123a 0xc3c02e42d1854e)) (q (w 0x5ac1c083d5055a 0x7ac0bf842f02d2 0x9fc3d585bd054a 0x85c45182a90822) (w 0x954069821f044a 0x94400f80f9107e 0x1732169c60701e6 0x22ec1ea42d58f2a))) (q (q (w 0x16f40f5816902d6 0x85c451842b0552 0x20fc12a80d3043e 0x3cc128801f01f2) (w 0xcc20f5c2d30c0e 0xeb407e42a98692 0x1fdc08985aa85a7 0xc4144858f0d0a)) (q (w 0x124c239816b0046 0x5742d780d3042e 0x8944448251043e 0x215a0aec1eb0006) (w 0x124a16cc8d9114e 0x14c16c82df9112 0x61413f87ab02ba 0x87c11288a3085a)))) (q (q (q (w 0x9540f582510006 0x57629482d480a7 0xb6601880230b16 0x14c07b80d30746) (w 0xb9e1af846e85c7 0x13bc17387f70bb9 0x124c23980230b16 0x85c451803105c6)) (q (w 0x3dc1288453043e 0x21c330405380a6 0x34c07b82d885c7 0xc4011857685b3) (w 0xbce043833085d3 0xbcc19a845b0ba1 0x125445684130fe2 0x8c2f985570a02))) (q (q (w 0x4ac00182510062 0xe8c07b805303d6 0x7ac17185bd05b2 0x14b404042d984aa) (w 0x34c2e682f385d2 0xb6420882a301ee 0x1f3c2e742d984aa 0xb9c342828685ef)) (q (w 0xa1e10b803108e6 0xa1c24983a305ed 0x205410b80d304a2 0x7ac07b82d90006) (w 0xa1e07b85cd04aa 0xa640f581c71071 0xdd41b4429983d6 0xb9e1d8849285b3)))))) (q (q (q (q (q (w 0xfd217bc2990b79 0x15402682d306b2 0xc09387b70282 0x5a4217804d82d6) (w 0xa94213804c80ab 0x87c11288a300aa 0x5a4029828703d6 0xcd4013404d84a2)) (q (w 0x188c07e86e30732 0x22ac069805b09ba 0x222424988790b96 0x13417b85af0006) (w 0xa1c444849311b2 0x89410f81eb0006 0xb64249402784a2 0x9d4013404d8f16))) (q (q (w 0x222446c83ee804f 0xc128822505be 0x1560b4828703d6 0xb3202dc7db01f9) (w 0x3f62f9866b0aae 0x34c0318079115a 0x104c018805503d6 0x16f410f82511146)) (q (w 0xa6401382870046 0xb4c2e142df80a6 0xc44442d38ab6 0xbdc1a583ec85ef) (w 0x1672169c00305a6 0x3f416680671182 0x17cc2ab82d3115a 0xa940d9842f0372)))) (q (q (q (w 0x1540f580d3044a 0x94445184130062 0xa1c01185bd043e 0xb7c0298299004e) (w 0xc12a822500b6 0x9e143802703d6 0x14e135842d1145 0x14c12e889d1189)) (q (w 0x9c10f818504d6 0xc4222845480a7 0x16e19d831e80ab 0x3f6022865d11f1) (w 0xcc20dcc3950fe5 0x9720f5c333060a 0x231c2e64251804e 0x26c2e7425d8b9e))) (q (q (w 0x94412c409b8062 0xa1e216846684a3 0x65414cc26b04a1 0xa960028870832b) (w 0x184a0e2c1c51291 0x1cbc36d42cd800a 0xb7e01188f085a7 0x3f2016c4a90059)) (q (w 0x24442e40fd807e 0x5ce0b9893085ef 0x235204dc0230135 0x7c0dc42fb8046) (w 0xb7e01882de8373 0x3f2148c29109e5 0xc417d40fd8006 0x99e13385ac85f7))))) (q (q (q (q (w 0x6860d081ab0f21 0x6ae3e081b30f95 0x6ce00280070125 0xc0e2da887b0b71) (w 0xfb2053c0a70401 0x24ba182c5f5075e 0x834143430f86f2 0xf541aa82ac850f)) (q (w 0xd441ab862a855b 0x1c5c40e86970696 0x173c3cc85d28637 0x54a18ec0310ba2) (w 0x15b40d24153927a 0x10742d141a58062 0x4c1ff431f8b76 0x1664456888e8027))) (q (q (w 0x3fc06343298ba2 0xbe417f843a8657 0x185c18686b485f3 0xcde0b4874e85ff) (w 0x16f432681f90b95 0x173c01180310522 0xce62a5841e83f3 0x12ec0828475093e)) (q (w 0x11ac1418219050a 0xe841ad80c508e2 0x17f40d482cb0546 0x6340b083f711d6) (w 0x18c1488637039a 0x1a142f9857d02ce 0x16f42c585750da2 0x173c2df80230062)))) (q (q (q (w 0x243698854839b 0x7360b3810b039a 0x15dc15185210641 0x1904175837d069f) (w 0x18c0118031000e 0x202c0b3435182ce 0xd563ee835382c2 0x59c08581cd06a2)) (q (w 0xefc3008320839b 0x15dc08286510a42 0x8c01882eb0da2 0x172c0b3806302c2) (w 0x7360e6864d06a3 0xbac0fc834f0821 0xc432681f70b96 0x7e60dd80630046))) (q (q (w 0x16f414883550b9d 0x7340dd804103f2 0x18c01885bf0216 0x1cd419141cd82ce) (w 0xeec0e4835303f3 0x242c9876b03ee 0x59c0e6810b0082 0x12840fc880a86a7)) (q (w 0xd420fcc00701ee 0x8d40c281f9114a 0x164c11281ad0506 0x184400c80f702c2) (w 0x1e2c1a783a0835b 0xc417581050e5a 0x18c0b081f98046 0x18440d6864101ee))))))) (q (q (q (q (q (q (w 0x18c07b81f8835b 0x18440d687690c82 0x3dc1a980f702c2 0xc440b87fa835b) (w 0x12ba0fcc2eb0046 0xd7443780370556 0xc8417c82c706c2 0x2742bc83f707b6)) (q (w 0x16342a8862305d6 0x22b204ec5770a72 0x23aa17cc34b0692 0x1f4306434f882a) (w 0x85c12e407d8012 0x7c368868504be 0x8c03e82bd0042 0x17aa03ec0090062))) (q (q (w 0x3cc48a42bd8826 0x48c04b802486a3 0x16bc04bc3510222 0x1734018802300ce) (w 0xc4011809686a3 0x2bc0728158812f 0x25c2d783dd0002 0xd7c271822d06a2)) (q (w 0x13e42e783f704ba 0x1b4426185390d0a 0x90c01185bd05d2 0x1664004800b0062) (w 0x9203ec5cd00fa 0x421e80af092e 0x23242c682ef0aa2 0x8c23484f90b9e)))) (q (q (q (w 0x2c2e680310486 0x66446b81bb045a 0x13e404c825c8017 0x2e01880230016) (w 0x8c27c82290b9d 0x17341af800b0062 0xc0a005c00900fa 0x14005407d8d06)) (q (w 0xc1c36b40978006 0xec43d840998616 0x5c34640af812e 0xc0448910802f) (w 0x14444d804a81cb 0x12e03c86cb05e2 0x22c2028c1810d89 0x10d20acc7e1033a))) (q (q (w 0x67a0dbc40b036e 0xae43bc87db08be 0x1e1400e87b4833f 0xfca00ec7db0fba) (w 0x1e2424a42298762 0x244c36a422d885a 0x205400f82fc84bb 0x7c09a42ef8822)) (q (w 0x66c05e88150036 0xbf62a0813885e3 0x22d208fc175023d 0x14643fc430382ee) (w 0xd7c341872a8617 0x1f6c15c816c86a3 0xc6e0bc831a82db 0xf121a9c66f07e1))))) (q (q (q (q (w 0x14e408c858f015a 0x7c423141198aee 0x81610283f286ab 0xd6619980490ced) (w 0x1da21b4c4211059 0x2144198436f8336 0x10221bcc46703fe 0xdee35a8421064e)) (q (w 0x108435a88a10161 0x6b632581ac8163 0x17342e983a9068d 0x71c404873304d2) (w 0x20c49b434784c2 0x1bc41a3437f8cd6 0xa8c0cd827d1132 0x1c3a1a3c5bd017a))) (q (q (w 0x2142e585af126e 0x197401180310112 0x10d4107859901a6 0x66c1a381fb0356) (w 0xea41f043818b7a 0x3c407685cd0b5e 0x83c2cc83810012 0xa8c01185d3086a)) (q (w 0x6ac0cd81fb017a 0xd1c32e80630492 0xdfc2d743818b7a 0xc407880ed102a) (w 0x34c031819b0046 0xc2e185805a86ff 0x22403b85cb0b32 0x120430e837f0012)))) (q (q (q (w 0xfe401882430702 0x2f4151861b0826 0x80c32e80630492 0x16f40cd834703f6) (w 0x173406e80de80ef 0x172c04887db0b5e 0x81c2e885990616 0x18e411781850e22)) (q (w 0x18c10180770fa6 0xd1c32e81fb0356 0x186c05e84130546 0x16f40cd80230062) (w 0xf1c08283ee80ef 0x8c018835f0af2 0x58205ec5cb0746 0xb542bc80d3020a))) (q (q (w 0xc32580bd06be 0xc401185cd0b96 0x40a05ec2e90a5a 0x80c45040df88ea) (w 0x43e08788288207 0x15ea103c3f71241 0x1702124c06904ca 0x102a034c59700d2)) (q (w 0xa8c3ef4265830e 0xd1e1a4832e8617 0x10cc16b83450e25 0xe8c1d882d4868b) (w 0xdfe01884a685ab 0xc428f43818a0a 0x15e424b84e2870b 0x8c2c685510876)))))) (q (q (q (q (q (w 0x43a1c3c03105d6 0x13ac15584e5059e 0xbac09f81c109da 0x43e018858b0aea) (w 0x32c19a833b0e4d 0x1f220e0c031070a 0xa2c064813b0626 0x5a418b8183024a)) (q (w 0x37e06f85d08277 0x68a167c0dd0b99 0x15da0d1c03100e6 0xc405043138062) (w 0xd7c23a84e28143 0x112c2c043898062 0x17421c5c031079a 0xc424441e183c2))) (q (q (w 0xe560188482871b 0x12621d2c0310909 0xc424d43a78062 0xebe018845a8757) (w 0x91a1ddc0310cd5 0xc42f942478062 0xf0e018858a8783 0x15e21e5c0310b19)) (q (w 0xc42c743cd8062 0xf5e01885fc879f 0x7a21ecc03109c5 0xc431b41e98062) (w 0xa56018829487b7 0xa421eec0310bfd 0xc401242918062 0x41e0188106804b)))) (q (q (q (w 0x4fa1efc03111b9 0xc4065413f8062 0x276018809c8197 0xd4203ec03100f9) (w 0xc408c43518062 0x1962f280648063 0x3d4002882f0269 0x23fc2e741198116)) (q (w 0xf4402b8312826b 0x46440840578046 0x46400443e18252 0xf9e23a83a487c7) (w 0xf8407782430399 0xfa61d183dc839b 0x16fa0e6c1cd07c5 0x73608c81cd035a))) (q (q (w 0x984428804d0731 0xe041d8824b0272 0x15fc2e94381830e 0x1c2df81050702) (w 0x1824273864301a6 0x8041f088970046 0xe060e68085038e 0x1ca435082470b7d)) (q (w 0x190c069830300a2 0x199401181190f7e 0x8bc3b88217010a 0xa0c0038897100a) (w 0x7340e38381050a 0x66c177411987c2 0xf2c1fb88b6839b 0xe0601185d705df))))) (q (q (q (q (w 0x110c065c0230195 0x110c0dd83810376 0x18603086d48703 0x7360cd87330399) (w 0xda21f0c0c90285 0x102a1b4c7e903e2 0x1f0c2cd435586aa 0x9bc06643e3802a)) (q (w 0x7042cf40cd88fa 0xfb41d183dd0bb2 0x33400a83e30d42 0x117401187450b7a) (w 0x1f5c2058413084a 0xe040dd87570342 0x10401e80070006 0x1a7c0e3827d04ee))) (q (q (w 0x113c228830d053e 0x61c0f4401583ae 0x28c101845d0816 0x2114011817b0b7a) (w 0x71c020803d0376 0xc341f682e10e9e 0xe0400a86cf0d3e 0x114414f8003089e)) (q (w 0x1cfc1dc40cd83ae 0xa6c2278381019a 0x114418683ed053e 0x24d2066c1d70d3e) (w 0x28c0f784070f86 0xdfc10184c508c6 0x16f4011818703d2 0x50c11b802b04b2)))) (q (q (q (w 0x543678745019a 0x1144227829b061a 0x9dc13e81c70d3e 0xc022803d0082) (w 0x561c081d70376 0xf605181670219 0x174c40a89030719 0x2e405a803d03ee)) (q (w 0x9bc01586a10482 0x9dc1f084cb04fa 0xa6c1e185ef0502 0xda414f847d061a) (w 0x24209827d039a 0x10943a2845d0996 0x113c1c081c906aa 0x5434f8451062a))) (q (q (w 0x16d200ac02303ae 0x17ec3bf85ab0b76 0xae1bf83cb09c2 0xa1c3a283e10276) (w 0xa8c18a869f0046 0xa04004808300c6 0x104c36b809104ee 0x72419781f308c6)) (q (w 0xc24347833f1136 0x540eb8451053e 0xe7435083e8807b 0xac0a180b9016a) (w 0x1ccc01e85d3066e 0xa6c34f8023058a 0xa7c34782a3062a 0x1b5c00481f700c6)))))))) (q (q (q (q (q (q (q (w 0x24413e82770502 0xcbc0f984630826 0xcfc44d81c90612 0xae0eb801508a2) (w 0x16a40698639063d 0x1c9201ec5bb02ae 0xf441d340418dca 0x14a402085a908ea)) (q (w 0xf426c84db0c76 0x15c43728394807b 0x16842d983d106a2 0xf8409d803d0d06) (w 0xda43c885d30e8a 0x118c209802b02da 0xa0413b827d0122 0x18c04181f30012))) (q (q (w 0xcbc36b81c90546 0xc2418a889b0d1e 0x1a7c228829f067e 0x5401181d70886) (w 0x213200ac1d7089e 0x23ac2df402b882a 0x14b43ca403d8b9e 0x14a41e140418626)) (q (w 0x28e0118040808b 0x34c02040cd9092 0x4363f683ee8083 0x4ee26b864f0491) (w 0x1d2a030c75500c1 0x70c0a5416d8e9a 0x237c0fc414b82fe 0x103c2e741c18b96)))) (q (q (q (w 0x104c032805b07fa 0xc4c05084c50a42 0x114c456802306fe 0x7362cc833b0b7a) (w 0x203400c801b00c6 0x2f200cc64100f6 0x19200dc319035a 0x284262841304ca)) (q (w 0x114c456802306fe 0x1d42cc833b0b7a 0x190440680190012 0xf6c2e740a180c6) (w 0x22b400d85bf0142 0x16f400c800900ea 0x18c229880d0c82 0x6e151805a8033))) (q (q (w 0x80202dc37106c9 0x61203ac08b033a 0x82447186fd0472 0x11404040a1841a) (w 0xc4a022c50f0546 0x1f3432140bd81c2 0x24b20ebc00901c3 0x1974171873706de)) (q (w 0x66e048819b012e 0x1120f4c29f08f9 0x59c00380d30046 0x1162e680910252) (w 0x66c02286f903ad 0x66e0458815008b 0x192414182230011 0x75e0fb80850116))))) (q (q (q (q (w 0x16c0048041018d 0x173432484930746 0x8f411880230476 0xf442bf4041846a) (w 0x8c62e981ef8b4a 0xa1446680230082 0x66c0c9818503ae 0x8c2020c08b010a)) (q (w 0x66e01182850516 0x66e0cd87c3051d 0x102a06fc0df0ba5 0x75e0c281931086) (w 0x18941d2824b0b91 0x1bdc20983c30bde 0x904239847d053a 0x2411180b504de))) (q (q (w 0x8c08b86a101a6 0x386070819d030e 0xf0c294881b0101 0x692118c0230b9a) (w 0x8c211cc1670222 0x8c2e6823901a6 0x1140cd81d701c2 0x7c43040e18082)) (q (w 0x1fa440a8411042a 0x66e28b804503fe 0x172c1af81050799 0x1cfc4878764820b) (w 0x1924082816283af 0x66c0ce81170f9a 0x38402280230b9a 0x16f402282f10082)))) (q (q (q (w 0x1161e8806a8083 0xaea035c44505dd 0x1e4004410581f2 0xe4c3d880bf0666) (w 0x66e01183ba822f 0x66c0b4827107e5 0x18c2d7839301a6 0x16bc069819a8463)) (q (w 0x4f418b423980c6 0xfc01d823902d2 0x8c41b98377022e 0xe4c3d880bf0012) (w 0xfe03383ba8077 0x166201dc03b0665 0x16bc49b8023007e 0x1a6c10a403f81a6))) (q (q (w 0xa0c3a481d506e6 0x7f4100825511a2 0x1ec40048049008e 0xfc2de80bf0726) (w 0x10c004403f8076 0xe4c3d880bf007e 0x1ec43d6403b8076 0x1e4306403f8726)) (q (w 0x2a01dc03f0076 0xec4a3803b017e 0xec1cb88748077 0xfe07f803b817e) (w 0x243433a804f0659 0xe5c1c9803b017e 0x2fc01d8777007e 0x2fc1b581190077)))))) (q (q (q (q (q (w 0xf042ab831c807f 0x8c08087dd098e 0x2fc1b54043817e 0xcd4021803b01ea) (w 0xbe41ba83490686 0xfc2de827106e2 0xfcc0af8330807f 0x5c2868393072e)) (q (w 0xdaa00bc03b007e 0xec05f801701ee 0xa6c3db874e802f 0x2214128403b853e) (w 0x1e0a01fc18304d2 0xeb4021c70b002e 0x10a024c787008f 0x6540c240bf8762))) (q (q (w 0xe441b3403f807e 0x1b408d8154822f 0x35606a887c80db 0x85209ec1a50b99) (w 0x5bc2d7415f83b2 0xb241ca416f8b32 0x16f20cac41b07fe 0x9a40c241a58232)) (q (w 0x8c6011837e83fb 0xf0211cc1e30941 0x8c12342498046 0x96601183ce848f) (w 0x8c0f6426581b6 0x55e011815683db 0x92a0aac02302a9 0x8c122424b8046)))) (q (q (q (w 0x936011824c848b 0xf0a14dc0230bed 0x8c1e542bb8046 0xb26011867a858b) (w 0xf5a170c0230709 0x8c1ec42e38046 0xbe601188ae85e3 0xf72184c0230ad5)) (q (w 0x8c012430d8046 0x41e0118106804b 0x4fa189c02307bd 0x8c470413f8046) (w 0x54e0118152862f 0xc204ec0230139 0x8c1c540318046 0x68e01181a2863f))) (q (q (w 0xe22087c023021d 0x8c032432d8046 0x7be01181ee80cb 0x1aa09dc0230275) (w 0x8c05e406b8046 0xbbe01182ee817b 0x1b206fc02301bd 0x8c09e406d8046)) (q (w 0x8c4282824a8047 0x4f62e385bd0bbe 0x22f20a2c14502d5 0x6840d3433387a6) (w 0x38608c80e08343 0x466021878b0d91 0x69e34c82690eb5 0x66a19bc4c50461))))) (q (q (q (q (w 0x212412c433f81d2 0x10ec0e884ec8687 0xb121a8c2eb10de 0xfc21aac84d0bf6) (w 0x3740cd4205840a 0x3e607c87b481bb 0x32a1b2c05b018d 0xeb437e4367888a)) (q (w 0x354158436b85fe 0xaac19040d581b2 0x141412640d980e2 0xc863aa87b68563) (w 0x1452158c2b10461 0x5c42d2436f8962 0x42c0b241718b32 0x5ba085c0f502d2))) (q (q (w 0x42c0b2c16b0636 0xdc603e85b68217 0xc8634b832107dd 0xe521b9c0830b79) (w 0x83c2de437788ea 0x6600c85d086ff 0x5a43ec812b02c6 0x1e340b2438182ca)) (q (w 0xe04085c10b02d2 0xec190881c8703 0x4ac28081710077 0x5a40b283810216) (w 0x59619383988217 0x36006800f05c5 0xe601b8039027d 0x1bda0b8c0e90499)))) (q (q (q (w 0x8242de43218846 0x70e0e185bc8703 0x16f21c2c4290b79 0x1ef42de415982b2) (w 0xa1e14385bc8713 0x52a0a9c11302a5 0x6c0e6414b8412 0xba429085d10b32)) (q (w 0x16f445681ed030e 0xe1a00dc231098a 0x7362d983f706be 0x1eda0dac4e90369) (w 0x39c0ab42098856 0xe361dc86fe8717 0xe4e0b487c702dd 0x16f2096c12d0b95))) (q (q (w 0x130c0aa42018402 0x1f9c29e8346872b 0x83c08a43978692 0x83e16885e0822b) (w 0x3020f0c54503c1 0x1c41c540c186be 0xe2e00a846480e3 0xdac1d688790739)) (q (w 0xecc3b242ff85fe 0xe961d485d886d7 0x20e1a6808306f1 0x39c071836f055d) (w 0x86434042af81d2 0x66c126806f0436 0x16f2037c2bb0c4a 0x6642de41918322))))))) (q (q (q (q (q (q (w 0x23e04785bc8333 0x16f20cec19d0b79 0x78c04a408b8116 0x7ee0fd85bc812b) (w 0x16f20ffc1ff0b79 0x78c0e4420d841a 0x84e0f182128393 0x16f20e3c1c70b79)) (q (w 0x1fc2de4085810a 0x7de0fb85bc80ff 0x16f20fac1f50b79 0x2442de40898112) (w 0x7ce0f985bc8123 0x16f20c9c1930b79 0x7c42de420b8416 0xdbe33385bc83e3))) (q (q (w 0x161a1bcc5070b79 0x7542de43a783c6 0xeb63df85bc83ab 0x1f5a1d9c50f0b79) (w 0x78c3ee43b983c6 0xf063e585bc8777 0x16f21e1c7f50b79 0x19342de43cb8e76)) (q (w 0xf3e42f85bc879b 0x16f21e9c7bb0b79 0xc942de43d7901a 0xbde17b85bc864b) (w 0x16f216ec2dd0b79 0x78c17d43d991ae 0xf7646d85bc85f7 0x16f2152c1e30549)))) (q (q (q (w 0x78c16643df91ea 0xf8e2ca85bc859b 0x16f21f4c6430b79 0xafc2de43eb8a2e) (w 0xfb60f18928857f 0x16f21f8c7330b79 0x78c06b43f58bda 0x27e04f85bc81af)) (q (w 0x16f20e2c1c50b79 0x78c3b343fb8c7a 0xa4e14985bc87fb 0x16f20a7c14f0b79) (w 0x29c2de40fd81fa 0x6860f181a0814f 0x720d5c1ab0b79 0x3942de401d83c6))) (q (q (w 0x48609085bc81cb 0x192181c3030b79 0x24b42de406583c6 0x28605085bc87ff) (w 0x16f2201c6f90b79 0xda42de414b8296 0x1d603a85bc86d3 0x4f2070c0e10b79)) (q (w 0x78c00d413d83c6 0x78e48585bc8037 0x16f2202c8010b79 0x4542de40838106) (w 0x103608585cc822b 0x170a156c1790559 0x8a41f7840f85b6 0x230c1c9441b8762))))) (q (q (q (q (w 0x1e941ea441f82d2 0x5aa1eac175021a 0xdfc041441f883e 0x5ec10481388107) (w 0x174410385ca8413 0x7ac02344258b9e 0xc3c1f740478572 0xa8615a82a083d7)) (q (w 0xad62e984750135 0xd4a199c1750665 0x1bba213c35706fe 0x108405888270762) (w 0x10840a886b48853 0xec4050842882a3 0x151435840a183ae 0x1d82215c5d10853))) (q (q (w 0x10b61d887970cd2 0x5ea217c85b0ced 0xd2410244338f72 0xc2e19a830a840b) (w 0xd04198804b0541 0xa86230832e8097 0xd0604680f50f69 0x1bb221bc0f70d91)) (q (w 0x1e5221bc4370e6a 0x8743ca43a5874a 0x2041d282a7041e 0x87616885ca841f) (w 0x48400480f30809 0x5ba08fc175023e 0xf8c0c24121884e 0x1ac2f041c5838a)))) (q (q (q (w 0x1ab423842a78bc6 0x2ae07180ab015a 0x23e04b808f01f1 0x2b6135819104a1) (w 0x118a071c06b0b89 0xd4207cc14b07ea 0x1b4038838706c2 0x8c427085cb0a8a)) (q (w 0x4ca038c2c50aa2 0x71c07e828305ba 0xf740c2842f10ee 0x4ce05780ad06e6) (w 0xdcc08a801511cd 0x7dc443411586fe 0xcc20a5c0ad0386 0x9ae1fb82a1057a))) (q (q (w 0xaf60e1803f07fd 0xbac1fb80d906a1 0x7c1e183cc81b3 0x3941d9842f0042) (w 0x22c0b340218122 0x7c21742d181e6 0x24407283cd0766 0x7e42e54331834a)) (q (w 0x9c1f4860683f3 0x71c0a587e2804f 0xdfe33683ce86a3 0x8040c388f705bd) (w 0xdc21c3c1a5010a 0x1ac2da426784ce 0x22e434e832e86e3 0x9c61b1860504e2)))))) (q (q (q (q (q (w 0x17ec1ac82a303c1 0x7860dd82a7058a 0x78403180db02ad 0x174417484c301c6) (w 0x6ec2e883710376 0x1734424808083c3 0xe5c0f9838a854f 0x7860f0838b8692)) (q (w 0x154409ac1bb0269 0x247a0f0c1e1058a 0xba426181570626 0x16d447e85b0874b) (w 0xf3e48283d88767 0xad614182170569 0x7841ecc0df050a 0xe8c350829a87c7))) (q (q (w 0xd241a286c70d36 0x16bc03885be87eb 0x3e410683f500e3 0xf8e0f085d307c6) (w 0x91e35080db048d 0x32e2d8891d0195 0x130c2e6841d0b7d 0x38c2e3440585d2)) (q (w 0xdc61b885b681c7 0x16e220ec0c305b1 0xf3c1d6426784ce 0xf2400943cf81ca) (w 0x1c6c18f8195065a 0x1a0c2db83f7082a 0x130c2fd81550b6a 0xba4162856f0afa)))) (q (q (q (w 0x18c2e983190492 0x8341fa4013879e 0x4442e9801301f2 0x16fa009c1e107c6) (w 0x99c1f1811104ca 0x1a207cc2490ade 0x55403183d301b6 0xba4261811104b2)) (q (w 0xc1419a82e080d3 0x7440878033039a 0xc041ae83610886 0xfdc1e2843b078e) (w 0x16c417583b311f6 0x154407c80690b6a 0x4c17482c50a72 0x4e1f1811103c2))) (q (q (w 0x444019c4e90b7d 0xa8c33b40698b9a 0x1ac2e740f9871e 0x812087c1bb0ba2) (w 0x43c1a4835303e6 0x5ba087c01302d2 0x4c08783cf06e6 0x4341f284f0821f)) (q (w 0x5ac08581690726 0xb142a8842483a3 0x4860b4812083c3 0x4c090810f03c1) (w 0x16d40e685b08027 0x3a403180f8821f 0xdc4071835f080a 0x173407282e90a5a))))) (q (q (q (q (w 0xd2c381817a81c7 0x170c1c1829f0dc6 0x1e5c20d86e10ec2 0x70c13b80e30762) (w 0x38e00980e50376 0xec43cb80d30d65 0x18c2d784050336 0x38e00980e3079e)) (q (w 0x97403083750dc1 0x1d22030c3b10eaa 0x1b8c14e862105ae 0x1861d880610442) (w 0xa24071854d0849 0x17341a181ce81c7 0x1b8c0b283ce81f3 0x1b842e18281083a))) (q (q (w 0x16ba0b2c3b10f2e 0xba4261816500d2 0x1a403080f880d3 0xa2432880e30222) (w 0x82411440618026 0xa1c04183b10dc6 0x1a603080130692 0x20d436d809905e9)) (q (w 0x20e1a487650d36 0x20c04cc3a30199 0x1734030801301ca 0xfca030c07100d2) (w 0x4840b483ef081e 0x103404c801300c2 0x82009c0610216 0x22442e94021834a)))) (q (q (q (w 0x1a6088802280c3 0x173a038c3310025 0x17340b380d3043a 0x69403882e90a5a) (w 0x26600983d70026 0xb142a881350759 0x38e03181f8819b 0x1c404c8005019a)) (q (w 0x4a038c013034a 0x69403880690042 0x15c2d240138026 0xa1406f40218b96) (w 0x9c406480c680e3 0xacc0c881f704e6 0x71c1f8859301e2 0x266009808f07fe))) (q (q (w 0x7dc0ab80d30ed1 0xdc404c842f00c6 0x6ec0e3827d07fe 0x4c04782e90986) (w 0x61204cc071056a 0x9c40c880c7046e 0x17a406983f10b26 0x44c0318259085e)) (q (w 0x9f41ff83710626 0x23c0dd81c3038e 0x26600980990b4a 0xf62038c0710505) (w 0x10b421740998132 0x23c0e383ff0296 0xc9c0f140cd8026 0x11ec176839904a6))))))))) (q (q (q (q (q (q (q (q (w 0x1d8416c86e3092a 0x1e5c37085c30862 0x39605683b1085a 0x77c06883b503d5) (w 0x27c0bd800904d2 0x10bc031815701a6 0x16bc17484c3011e 0x4cc0668283119a)) (q (w 0x4c04c80ad01ca 0x27c0af836e813f 0x4cc06680ad0506 0x27e009809901ca) (w 0x894053824f1189 0x4c04c80cd013e 0x26420f81d08133 0x7d40dc825e8133))) (q (q (w 0x21dc36383970d36 0xf7c1a284670702 0xd2400987130716 0x1e5c2198228813f) (w 0x29e08a83490762 0x11840fa848d04a1 0x20c1db877d0e62 0x4c1a4808f085e)) (q (w 0x2243f383788107 0xd2404f80a70106 0x2204cc0130132 0x2640f0409f8332) (w 0x1b401880d8819b 0x130c2e785cb05d6 0xb142a882e90a42 0x48404c80318b5e)))) (q (q (q (w 0x11ec25f406d819a 0x7c405a84650482 0x9dc134825104b6 0xaf40c2801504fa) (w 0x26600980ad0386 0xf0a066c28100d9 0xc7206cc25f10ce 0x80c00486cb066a)) (q (w 0x3c6009808f0796 0xe8c031839d085d 0x98403e829b02aa 0x1c05d80c3112a) (w 0x44406f828501e2 0xba426185d100da 0x23c124856f0aae 0x1f606685d30026))) (q (q (w 0x16bc07e89250289 0x1b4047807d0216 0xb142a884250026 0x18c1cb803080fb) (w 0x16bc17484c302aa 0x1f4090806d0222 0x18c0aa85ae8063 0x23c07280fd085e)) (q (w 0x130c018806d0222 0x1544212801305d2 0x107c011407d858a 0x1b4088807d0216) (w 0xbe42cc407d8062 0x29c3658082819b 0x1f4018806d0692 0x134129837c8107))))) (q (q (q (q (w 0xdac38082c30186 0x96c1c481fc809b 0x9640aa80d300c6 0x3640cc804d021e) (w 0x2b408882e90986 0x48404c808304fe 0x4c036803100fa 0x59c0fb87688063)) (q (w 0xb440e3873707fe 0x1c4026c0310026 0x21412a820080db 0x134036860707d2) (w 0x1b6018801305a2 0x27c13d873704bd 0xc4036812b0252 0x23c17b407d8026))) (q (q (w 0x802041c12b034a 0x27c03e864b0116 0x4c036812b0252 0x47c0f7406d8062) (w 0x174c0188283050a 0x181a026c013009a 0xb44026821f038a 0x13603680310026)) (q (w 0x694034c08300d1 0x1360098031009a 0xfec0ea80510309 0xc0c14184250122) (w 0xb142a880ad06a2 0x1460188013009a 0x13401880270025 0xd2416e8460804f)))) (q (q (q (w 0x1b60d28091064a 0x9a414780e30711 0xccc14181a506fe 0xd44013805100da) (w 0x134009803105a2 0x9c028806d070e 0x4c02682d106a2 0xc40d280690062)) (q (w 0x1b9c2df40138026 0xa9c344824a804f 0x14142df88490d42 0xadc17482310a5a) (w 0xd9c2e540318026 0x6ec028c5d1009b 0x9f4034c0710062 0x16bc07482b080db))) (q (q (w 0x61c2df82b70b9a 0x85c00981ab086a 0x912038c06d00d2 0x1f610b85bf0d42) (w 0x10d40c382310a0a 0x6ca041c0690026 0xf0411382010416 0x1c404181810326)) (q (w 0x1a603680690026 0x1b62e880cd0b95 0xae43ed81f706b1 0x7fc203835880e3) (w 0x20c0fb88528107 0x22e0e1846308ca 0xbd414f83070719 0x7c4205845f065e)))))) (q (q (q (q (q (w 0x5b4038808b03e6 0x4c03481c7002a 0x23e10687908117 0x17204cc1070b81) (w 0x9bc1f0824103d2 0x71c064831b0f6e 0x9dc0e1808f030a 0xffc034801502da)) (q (w 0x8200ac013057e 0x1762d785a50226 0x172a00ac08b002a 0x1734047c5af020e) (w 0x9f40458015013f 0xa1446681ee802b 0x22e00982930ba6 0x16941af83d102a5))) (q (q (w 0xa0a053c5bf01d2 0x5600a80690116 0x85c2d782470b7d 0xf440124015802a) (w 0x1a61408014804b 0x173415f89270041 0x540888013036a 0xc417485390986)) (q (w 0xafc49385a08117 0x16c40e785cd00ae 0xc417485390116 0xc600a81110026) (w 0x15e2d780a70b99 0x53c1e589270f1e 0x22e00a80690026 0x22c0cf892700ad)))) (q (q (q (w 0x1a40188015029e 0xafc01140318026 0x8409281270012 0x5408880130062) (w 0xc602285a48047 0x14e42068111124e 0x54009815905d2 0x1dc01181210046)) (q (w 0x16c19540158026 0x124424a823f0047 0xd9409c40458446 0x20c022823701fe) (w 0x70c1f581850446 0x116009801500e2 0x18c424819b0b5d 0x1160098071008a))) (q (q (w 0xe8424580b90481 0x102404f8223073e 0x9dc0e183eb030a 0x31a02dc013002a) (w 0x125411f875f0722 0x88c02d84070922 0x4c00a83eb030a 0x1d2407f405b8386)) (q (w 0x61423d84090916 0x540e1801307d6 0x101c2a0849480d3 0x16c05a824100d2) (w 0xfac0c282770446 0x11400a81c30026 0x8c4445809880b7 0x208c1cf40698196))))) (q (q (q (q (w 0x45c35440718812 0x31c1b18071080e 0x208c3ba4071909e 0x101c17e40838812) (w 0x1a42e680710106 0x61c02d8261046e 0x61411181c70376 0x540e1801307d6)) (q (w 0xe94065405b808a 0x18c04982ad0376 0x71c022805b03fe 0xcba022c01507fe) (w 0xebc1d18335009e 0x92429685570e4a 0x80c0e385d105d2 0x1044151840b0826))) (q (q (w 0x5402385cd03e2 0x144009804503e6 0x3a417940458376 0x173415180cb0132) (w 0x67420182bf0822 0x52027c1bb0026 0x17440268051883e 0xa040dd804f008a)) (q (w 0x13607d8118808b 0x6140ea80890011 0x4c02281ab100a 0x18342f38830809f) (w 0x854025829f08f6 0x241b780890402 0x540d5804f0306 0x1b22025c0450026)))) (q (q (q (w 0xa34141862d029a 0x13e15c8385030a 0x76c0fd81870561 0x16fc3db88490286) (w 0x23341418217016e 0x13c0d5875d030a 0x12c0228013002a 0x4c05f8014809f)) (q (w 0x13e027805700b7 0x8f4249805b0045 0x88c141823b046a 0x11400a804b009e) (w 0x12e46688048047 0x262027c2ed0029 0x3ac08e405782e2 0x32c0e7824d006e))) (q (q (w 0x14e428280570b5a 0x20540c382e90462 0x85c0a6804f0b9a 0x61414682830c5a) (w 0x4bc0d5804b014a 0xde01180450026 0xde01b802300b9 0x932025c2e70029)) (q (w 0x12c40a81871092 0x8bc2df82310a0a 0xa2c14182170466 0x8c02280370026) (w 0x249c011c02300ba 0x12e3c7804c806f 0x130c01980250b41 0xdc02585cd05d2))))))) (q (q (q (q (q (q (w 0x9601181110026 0x8c012892700b9 0x6743f082008047 0x85c02b85ae804b) (w 0x14140c388cd0506 0x205402e840d0462 0x8c08581ab00a2 0xce0098045004a)) (q (w 0x14e449381b10b4d 0xcc088805105d2 0x94011840d0216 0xf2a011c013008a) (w 0x1cfc17f862d0176 0xe041c482db06f6 0x211c0c281dd11a6 0x542012c01306d2))) (q (q (w 0x108420580a10692 0x1dc00980150046 0x70c07040158026 0x4c2011c0150026) (w 0x18b2019c8cd0c5a 0xde04883cd03aa 0x37c142807d0505 0xaec3128435030e)) (q (w 0x8c0d2804102fe 0x22011c013002a 0x4ac00981c300ea 0x384022c0150252) (w 0x8e00a80130046 0x212a025c07f07b9 0xb52026c7af076a 0x1db4068849301a6)))) (q (q (q (w 0x214004826d009a 0xba4296827503aa 0x8c03a80370066 0x5fc0e180450096) (w 0x540d280410306 0x17c12640238026 0x8c14182170b7e 0x205415d81870c4a)) (q (w 0x11401b80750b9a 0x69402081830386 0x7ba011c013002a 0xc32019c285051a) (w 0x1bdc1228413096a 0x1a840198283042e 0xdc11885050846 0x7ec0c385d30306))) (q (q (w 0x69402081c30702 0x1040c18045004a 0x8c00a81a50026 0x16fa009c01300ee) (w 0x562e785d3069e 0x6fc0378207055d 0x1ac17184170832 0x17ec2e7803d031a)) (q (w 0xa242a685bf058a 0x8e00985d10b5e 0x912012c0db0335 0x5f2019c21904c6) (w 0x6f41fb84b70316 0xa4405580e7037e 0x13bc16285fb0336 0xaec312818d0066))))) (q (q (q (q (w 0x6fc25c88be806f 0xa4405580e70352 0xaec277819b07b6 0xb142fd818d0802) (w 0x166448082de8083 0xdc03180670ffe 0x4c2e785d3031a 0x112401a867e806f)) (q (w 0xa44177813f001a 0xf6c08185b0801b 0x34340800f0556 0x11b401984130436) (w 0x634475818b0d22 0x16d434185b907ee 0x189416285fb006e 0x3600982bb09de))) (q (q (w 0x95c1d5830106d9 0x605980010456 0x40c7801105c5 0x130c0cd81550072) (w 0x13bc236857d05d2 0xb142fd81950576 0x102000c2490ade 0x12e419c400f87ee)) (q (w 0x7b400882cb0352 0x9aa008c2e306aa 0x18c3ff8599069a 0x114c007803380ce) (w 0x12042d782c50bf6 0x4c2e78023001a 0xe6c2e5400d8b7e 0x96427480d30b9a)))) (q (q (q (w 0x8c4270807300c6 0x8e02382b6801f 0x4c01187e10775 0xd619f85cc8047) (w 0x16bc00987ff0049 0xd60118034804b 0x9c01bc2ad0b49 0xba426180670b32)) (q (w 0x14b403040278026 0x17340a4802705d2 0x4c01a8023001e 0x1692007c00d004a) (w 0x16641af802f02f2 0x8e1a3820505ca 0x1f6c3bc81af0039 0x18c0338022803b))) (q (q (w 0x1734074800f0336 0x4c0068025003a 0x12b2006c5bf0b5e 0xbec23a85f10212) (w 0x15bc2e785d10ba6 0xc5c2d2400f8492 0x8e0098073055a 0x16642ab833b0275)) (q (w 0x4c1d880230652 0x9606e85cc8047 0x172c00980730046 0xa0c12781b68047) (w 0x50402c83ed113a 0xf1c09b85a502f2 0x15f406f871b050a 0x6c12480d30222)))))) (q (q (q (q (q (w 0x1ffc2e982950346 0x3401180130b96 0x3e0098023001e 0x1742000c00105e1) (w 0x13d2007c5af001e 0xa0c0f68111072a 0x80c10881d30b36 0x234c129824f05fe)) (q (w 0x61c0d381851146 0x1fa437987a303ae 0x4c007800d0842 0x6140c382988037) (w 0xe411c8011043e 0x68c26280d30152 0x173c2a28231052a 0x8e039803f0902))) (q (q (w 0x97c23c82170135 0x2a400881870312 0x68c26280d30072 0x8c0e58231052a) (w 0x1cc24085cf0a8a 0x6c2e5801308a6 0x352007c00f001a 0x46c2908297058e)) (q (w 0xba40d182eb05c2 0x1cc1fc808f05f6 0x200dc5cb0026 0x173c2e984750a8a) (w 0x4c00682430ffe 0x62d7800f0036 0x3e0cd80bf059d 0x14e41af8741006d)))) (q (q (q (w 0x4c033859905d2 0x6e03180470b9a 0x85c1de400f801e 0x66c0aa80d30472) (w 0xaec27782e90986 0xb7c3ce86aa8047 0x8c03181e703ca 0x173c2a282e500d6)) (q (w 0x4c2e8800f0856 0x15341248557015e 0x6c012400f8512 0x11e40c4401b8092) (w 0x85c029809b0396 0x2a408d82390022 0x12040cd815501a6 0x8c426282e90986))) (q (q (w 0x6c2e780330b9e 0x2bc009800f08a6 0x3400082bb0aea 0x2f40a48028801f) (w 0x183419782a305ca 0x17342cc835f0696 0x19c03182e90a72 0x400982b7004a)) (q (w 0x3042e64011801e 0x6e174852d0ba6 0x10a442c81e70045 0x173c2e885450056) (w 0x153415d85750ba6 0x3c00880130512 0x41404b4011801a 0x4600680010022))))) (q (q (q (q (w 0x104c011c3770ba5 0x15bc02187790746 0x4007801b0492 0x1e406787208037) (w 0x8e4004821f04ea 0x5543a781b90222 0xa7c18883150dd2 0x14fc38985f500c6)) (q (w 0x4141a483970566 0x130c0088013054a 0x4007801b05d2 0xd2438a4025801a) (w 0x4400d8025012e 0x16bc0078001001a 0x4047840c8003 0x3e0b58000801b))) (q (q (w 0xe8c0a383c70f8d 0x14e42968169021a 0x3c0b7840d05d2 0x62d78001001a) (w 0x2454046801f0ced 0x2421b82a4801b 0x2bc00980f70da6 0x461dd8014801f)) (q (w 0xf40c684130591 0x562df85cf0a8a 0xdf200dc1a11029 0x7e00280f504f2) (w 0xa0a012c7eb0505 0x11941fe821303b2 0xa600f8000804f 0x59a015c07b02c5)))) (q (q (q (w 0x5dc3bd402f812a 0x17c01685d28067 0xe8c0ae402d8d42 0x42808008806b) (w 0x1aa43d786e2806f 0x15201cc3b10c42 0x9242ab85d1025a 0x5201cc0390826)) (q (w 0xe7c1ad857501a6 0x1d9416186d50576 0xec401c81a10fd2 0x172a01cc0370026) (w 0xf9c2e9403d8652 0x27420585ce807f 0x237c01f83d10826 0xf40d085cb0b4a))) (q (q (w 0x1a8412485570ade 0xde00980370072 0x5d43e1803b0031 0x6201bc001006e) (w 0x59c03181f90036 0x4c00080370202 0xbe0bb802e806f 0xe600387d901de)) (q (w 0x13041f78357061d 0x83c05183a307e6 0x14b40ef82c10772 0x5ca01dc5cd05d2) (w 0x584069803b006a 0x401c82bb02ee 0x6c01e40358026 0x9242ab80350382)))))))) (q (q (q (q (q (w 0x4c00080370072 0xd6456806c8037 0xde01a81d70381 0x140401a40398026) (w 0x104c19081c0806b 0x17342e983a90046 0xd4011c2490ade 0x6b400485010072)) (q (w 0xd600980010036 0x1c3cd80ed005d 0x4009801b006a 0x173c0c682de8037) (w 0xec41cc82a30b7e 0x6c00b8013003a 0xe5c008813c802f 0x21c06980170d42))) (q (q (w 0xaec00485750da6 0x400d8013003a 0x4043698008802f 0x5e000801b002e) (w 0x1ba43b0822d004d 0x1a941b180c5067a 0x1c1d882ed0f2e 0x174408183da804f)) (q (w 0x16fc00885cf0826 0x15d401386a1007e 0x18c12482bb0ade 0x4c077801d02ce) (w 0x5c000801b0066 0xa8c1dc80148023 0x17c1af82d5017a 0x15d4174852d0026)))) (q (q (q (w 0xb400885cd0576 0x1c22008c0110b9a 0xcf415b8323074e 0x2435282cd0b26) (w 0x4c07b800f0da6 0xefa007c0010066 0x34c29c80bd0616 0xba41af83d10612)) (q (w 0x642d285d10da6 0x56456800b0b9a 0x1f9c150842105a5 0x2e18c800b0c82) (w 0x2c40ad86cf0425 0x541a4800a802f 0xcdc032400b8066 0x35c0c380170ba2))) (q (q (w 0x21ac076876900c6 0xcc009800b044a 0xaa2005c00107aa 0x5d404080150546) (w 0x1b4c26f808701a6 0x1734174852d0012 0x6c0198011001e 0x92004c0130002)) (q (w 0x65c19182730392 0x3b43b4825b01ae 0x24003822510d6 0x6c008800f0016) (w 0x245a003c0010026 0xa400340098762 0x3e0bb802a8017 0xc009800d006d))))) (q (q (w 0x2c0008007001e 0xe00585cd005a 0x24540078009006d 0x62004c0f302ce) (w 0x59c004801f0046 0x3c00180f3122a 0x40098007000a 0x48c08880208007)) (q (w 0x1732002c0010006 0xba429c83410062 0xc09181110c96 0x50002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h32 h55 h59 h61 h76 h95 h96 h97 h112 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3925 u32 32) u76 76) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u93 := (R (R (R Z4050 u29 29) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u126 := (R u127 (R u125 (R u93 Z3154 93) 125) 127)
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have u109 := (R u127 (R u125 (R u93 Z3166 93) 125) 127)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u53 := (R (R (R Z4074 u32 32) u96 96) u117 117)
  have u57 := (R (R (R Z4076 u32 32) u96 96) u121 121)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2521447 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1181 u95 95) u119 119),(R (R Z2616 u55 55) u59 59),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z335,(R u125 (R u93 Z1493 93) 125),Z3071,Z335⟩,⟨(R Z562 u76 76),(R u34 Z1922 34),Z3577,(R Z562 u76 76)⟩,⟨(R u82 Z907 82),(R u98 Z2161 98),Z3875,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1264,Z2678,(R u65 Z130 65)⟩,⟨Z387,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3235 63),Z387⟩,⟨Z646,(R Z1984 u55 55),Z3686,Z646⟩,⟨(R Z964 u81 81),(R (R Z2222 u111 111) u123 123),Z3940,(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),Z1337,(R (R (R u53 Z2726 53) u55 55) u61 61),(R u65 Z232 65)⟩,⟨(R u65 Z449 65),(R Z1794 u97 97),Z3335,(R u65 Z449 65)⟩,⟨Z721,Z2041,Z3784,Z721⟩,⟨(R (R Z1044 u17 17) u29 29),(R (R u45 Z2299 45) u61 61),Z4038,(R (R Z1044 u17 17) u29 29)⟩⟩,⟨⟨(R Z299 u66 66),Z1394,(R (R Z2906 u119 119) u128 128),(R Z299 u66 66)⟩,⟨(R u12 Z522 12),(R u98 Z1840 98),Z3467,(R u12 Z522 12)⟩,⟨(R (R Z773 u95 95) u111 111),(R u57 (R u45 Z2083 45) 57),Z3831,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R u63 Z2401 63),Z4156,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1212,(R (R (R Z2641 u113 113) u119 119) u123 123),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z342,(R u62 Z1520 62),(R Z3096 u59 59),Z342⟩,⟨(R u12 Z575 12),(R u98 Z1937 98),Z3613,(R u12 Z575 12)⟩,⟨Z924,(R Z2191 u59 59),Z3882,Z924⟩⟩,⟨⟨(R u12 Z159 12),Z1288,Z2682,(R u12 Z159 12)⟩,⟨(R u1 Z417 1),Z1764,(R u63 (R u62 Z3265 62) 63),(R u1 Z417 1)⟩,⟨(R u93 Z656 93),Z1997,Z3719,(R u93 Z656 93)⟩,⟨(R u18 Z983 18),(R u12 Z2233 12),Z3950,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1365 u59 59),(R u62 (R u53 Z2762 53) 62),(R u65 Z239 65)⟩,⟨Z491,(R u34 Z1801 34),Z3392,Z491⟩,⟨Z735,(R u112 Z2045 112),Z3791,Z735⟩,⟨(R (R Z1072 u81 81) u117 117),(R u62 (R u45 Z2335 45) 62),Z4048,(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨Z309,Z1424,(R u57 Z2921 57),Z309⟩,⟨Z531,(R u53 (R u45 Z1860 45) 53),Z3517,Z531⟩,⟨Z777,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3837,Z777⟩,⟨(R Z1151 u55 55),(R u112 Z2476 112),(R Z1151 u55 55),(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1224,(R (R (R Z2646 u113 113) u119 119) u123 123),(R u1 Z103 1)⟩,⟨Z346,(R u63 Z1571 63),(R (R Z3119 u123 123) u128 128),Z346⟩,⟨Z618,(R u98 Z1948 98),Z3635,Z618⟩,⟨Z948,Z2198,Z3886,Z948⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1319 82),(R Z2696 u114 114),(R u1 Z205 1)⟩,⟨(R u1 Z424 1),(R Z1770 u33 33),Z3319,(R u1 Z424 1)⟩,⟨Z675,(R (R Z2009 u111 111) u119 119),Z3733,Z675⟩,⟨(R u82 Z1007 82),(R u112 Z2255 112),Z3969,(R u82 Z1007 82)⟩⟩,⟨⟨Z277,Z1370,(R (R (R Z2804 u114 114) u117 117) u126 126),Z277⟩,⟨(R (R Z511 u66 66) u76 76),(R u34 Z1813 34),Z3439,(R (R Z511 u66 66) u76 76)⟩,⟨Z746,(R u112 Z2052 112),Z3806,Z746⟩,⟨(R u18 Z1083 18),(R u62 (R u45 Z2339 45) 62),(R (R Z4075 u32 32) u96 96),(R u18 Z1083 18)⟩⟩,⟨⟨Z318,(R (R Z1445 u76 76) u96 96),(R (R (R u57 Z2938 57) u59 59) u61 61),Z318⟩,⟨Z554,Z1882,Z3539,Z554⟩,⟨(R u12 Z788 12),(R u98 Z2145 98),Z3859,(R u12 Z788 12)⟩,⟨Z1156,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z1156,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u57 Z1239 57),Z2654,(R u65 Z126 65)⟩,⟨Z357,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u62 (R Z3198 u61 61) 62),Z357⟩,⟨(R u45 Z631 45),Z1958,Z3680,(R u45 Z631 45)⟩,⟨Z960,(R (R Z2217 u111 111) u123 123),(R (R Z3903 u32 32) u96 96),Z960⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1329 82),(R u53 Z2707 53),(R u1 Z212 1)⟩,⟨(R u65 Z441 65),Z1789,Z3327,(R u65 Z441 65)⟩,⟨Z693,Z2018,Z3739,Z693⟩,⟨(R u82 Z1012 82),(R Z2273 u76 76),Z3979,(R u82 Z1012 82)⟩⟩,⟨⟨Z287,(R (R Z1389 u95 95) u123 123),(R Z2883 u55 55),Z287⟩,⟨(R u12 Z517 12),(R u98 Z1829 98),Z3462,(R u12 Z517 12)⟩,⟨Z750,Z2060,Z3827,Z750⟩,⟨(R u82 Z1113 82),(R u63 (R u45 Z2394 45) 63),Z4112,(R u82 Z1113 82)⟩⟩,⟨⟨Z330,(R u125 (R u93 Z1483 93) 125),(R u62 (R u57 Z2972 57) 62),Z330⟩,⟨Z558,(R u34 Z1906 34),Z3559,Z558⟩,⟨(R u112 Z818 112),(R u98 Z2154 98),Z3866,(R u112 Z818 112)⟩,⟨(R Z1176 u95 95),Z2594,(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1182,(R (R Z2619 u55 55) u59 59),(R u65 Z24 65)⟩,⟨Z336,(R (R u93 Z1494 93) u95 95),(R Z3092 u59 59),Z336⟩,⟨(R Z563 u76 76),(R u34 Z1924 34),Z3578,(R Z563 u76 76)⟩,⟨(R u82 Z910 82),(R u98 Z2163 98),Z3876,(R u82 Z910 82)⟩⟩,⟨⟨Z139,(R u93 Z1267 93),Z2679,Z139⟩,⟨Z402,Z1746,(R u63 Z3236 63),Z402⟩,⟨(R u93 Z647 93),Z1985,Z3688,(R u93 Z647 93)⟩,⟨(R Z966 u81 81),Z2223,Z3944,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),Z1341,Z2753,(R u65 Z233 65)⟩,⟨(R u65 Z450 65),(R Z1795 u97 97),Z3337,(R u65 Z450 65)⟩,⟨Z722,(R u112 Z2042 112),Z3786,Z722⟩,⟨(R u93 Z1051 93),(R (R u45 Z2300 45) u61 61),Z4039,(R u93 Z1051 93)⟩⟩,⟨⟨Z300,Z1398,(R (R Z2907 u119 119) u128 128),Z300⟩,⟨Z524,(R u98 Z1841 98),Z3488,Z524⟩,⟨(R (R Z774 u95 95) u111 111),Z2094,Z3832,(R (R Z774 u95 95) u111 111)⟩,⟨Z1129,(R u63 Z2402 63),Z4163,Z1129⟩⟩⟩,⟨⟨⟨Z88,Z1214,(R (R (R Z2642 u113 113) u119 119) u123 123),Z88⟩,⟨Z343,(R u93 Z1532 93),Z3111,Z343⟩,⟨(R u12 Z586 12),(R u98 Z1942 98),Z3620,(R u12 Z586 12)⟩,⟨Z926,(R Z2193 u59 59),Z3883,Z926⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u18 Z1293 18),Z2690,(R (R Z191 u66 66) u76 76)⟩,⟨(R u1 Z420 1),Z1765,(R u63 (R u62 Z3266 62) 63),(R u1 Z420 1)⟩,⟨(R u93 Z658 93),(R (R Z2005 u111 111) u119 119),Z3721,(R u93 Z658 93)⟩,⟨(R u82 Z997 82),(R u112 Z2250 112),Z3955,(R u82 Z997 82)⟩⟩,⟨⟨Z244,(R Z1366 u59 59),(R u62 Z2767 62),Z244⟩,⟨(R (R Z506 u66 66) u76 76),(R u34 Z1802 34),Z3397,(R (R Z506 u66 66) u76 76)⟩,⟨Z736,(R u112 Z2046 112),Z3800,Z736⟩,⟨Z1076,(R u45 Z2336 45),(R (R Z4067 u32 32) u96 96),Z1076⟩⟩,⟨⟨Z310,Z1429,(R (R (R u57 Z2933 57) u59 59) u61 61),Z310⟩,⟨Z532,(R u53 (R u45 Z1866 45) 53),Z3521,Z532⟩,⟨(R u12 Z778 12),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3840,(R u12 Z778 12)⟩,⟨(R Z1152 u55 55),(R u112 Z2479 112),(R Z1152 u55 55),(R Z1152 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1229 u96 96),Z2647,(R u1 Z104 1)⟩,⟨Z348,(R u63 Z1572 63),(R (R Z3120 u123 123) u128 128),Z348⟩,⟨(R u45 Z622 45),(R u98 Z1949 98),Z3641,(R u45 Z622 45)⟩,⟨Z950,Z2200,Z3896,Z950⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1323 82),(R Z2697 u114 114),(R u1 Z206 1)⟩,⟨(R u1 Z426 1),Z1777,Z3321,(R u1 Z426 1)⟩,⟨Z677,(R (R Z2010 u111 111) u119 119),Z3735,Z677⟩,⟨(R u82 Z1009 82),Z2257,Z3970,(R u82 Z1009 82)⟩⟩,⟨⟨Z281,Z1375,Z2859,Z281⟩,⟨Z512,(R u98 Z1826 98),Z3445,Z512⟩,⟨Z747,(R u112 Z2054 112),Z3808,Z747⟩,⟨(R u82 Z1103 82),(R u112 Z2368 112),(R (R Z4077 u32 32) u96 96),(R u82 Z1103 82)⟩⟩,⟨⟨Z320,(R (R Z1446 u76 76) u96 96),Z2965,Z320⟩,⟨Z555,(R (R (R Z1899 u97 97) u109 109) u117 117),Z3540,Z555⟩,⟨Z805,(R u98 Z2148 98),Z3860,Z805⟩,⟨Z1158,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z1158,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u57 Z1251 57),Z2655,(R u65 Z127 65)⟩,⟨Z375,(R u98 Z1735 98),(R u62 (R Z3199 u61 61) 62),Z375⟩,⟨(R u45 Z633 45),(R Z1979 u55 55),Z3682,(R u45 Z633 45)⟩,⟨Z961,(R Z2218 u111 111),Z3906,Z961⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1331 82),(R (R (R u53 Z2721 53) u55 55) u61 61),(R u65 Z221 65)⟩,⟨(R u65 Z443 65),Z1790,Z3328,(R u65 Z443 65)⟩,⟨Z718,Z2021,Z3741,Z718⟩,⟨Z1023,(R u45 Z2277 45),Z4017,Z1023⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1390 u95 95) u123 123),(R Z2884 u55 55),(R Z294 u66 66)⟩,⟨(R u12 Z518 12),(R u98 Z1836 98),Z3463,(R u12 Z518 12)⟩,⟨Z751,Z2064,Z3828,Z751⟩,⟨(R u82 Z1114 82),(R u63 (R u45 Z2396 45) 63),Z4118,(R u82 Z1114 82)⟩⟩,⟨⟨Z331,(R u93 Z1490 93),Z3007,Z331⟩,⟨(R Z559 u76 76),(R u34 Z1910 34),Z3572,(R Z559 u76 76)⟩,⟨(R (R Z824 u76 76) u96 96),(R u98 Z2157 98),Z3868,(R (R Z824 u76 76) u96 96)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2597,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1192,(R (R Z2620 u55 55) u59 59),(R u65 Z25 65)⟩,⟨Z340,Z1500,(R Z3093 u59 59),Z340⟩,⟨(R u12 Z569 12),(R u98 Z1932 98),Z3579,(R u12 Z569 12)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2166,Z3880,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u12 Z146 12),(R u93 Z1273 93),Z2680,(R u12 Z146 12)⟩,⟨Z406,Z1751,(R u63 Z3246 63),Z406⟩,⟨(R u93 Z650 93),Z1988,Z3716,(R u93 Z650 93)⟩,⟨(R Z967 u81 81),(R u12 Z2227 12),(R (R Z3946 u32 32) u96 96),(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1363 u59 59),(R u62 (R u53 Z2755 53) 62),(R u65 Z237 65)⟩,⟨(R u65 Z452 65),(R Z1796 u97 97),Z3339,(R u65 Z452 65)⟩,⟨Z724,Z2043,Z3787,Z724⟩,⟨Z1052,(R (R u45 Z2302 45) u61 61),Z4044,Z1052⟩⟩,⟨⟨Z307,(R u12 Z1402 12),(R (R Z2909 u119 119) u128 128),Z307⟩,⟨Z525,Z1852,Z3495,Z525⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3833,(R (R Z775 u95 95) u111 111)⟩,⟨Z1132,(R u112 Z2472 112),Z1132,Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1215,(R (R Z2644 u113 113) u123 123),(R u1 Z100 1)⟩,⟨Z344,(R u93 Z1534 93),Z3117,Z344⟩,⟨(R u12 Z588 12),(R u98 Z1943 98),Z3632,(R u12 Z588 12)⟩,⟨Z935,(R Z2195 u59 59),Z3884,Z935⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R u18 Z1297 18),Z2691,(R (R Z193 u66 66) u76 76)⟩,⟨(R u1 Z421 1),Z1766,(R u63 Z3269 63),(R u1 Z421 1)⟩,⟨(R Z666 u109 109),(R Z2006 u111 111),Z3722,(R Z666 u109 109)⟩,⟨(R u82 Z998 82),Z2252,Z3964,(R u82 Z998 82)⟩⟩,⟨⟨Z275,(R Z1367 u59 59),Z2795,Z275⟩,⟨(R (R Z507 u66 66) u76 76),(R u34 Z1803 34),Z3399,(R (R Z507 u66 66) u76 76)⟩,⟨Z738,Z2047,Z3803,Z738⟩,⟨(R u18 Z1077 18),(R u62 (R u45 Z2337 45) 62),(R (R Z4068 u32 32) u96 96),(R u18 Z1077 18)⟩⟩,⟨⟨Z315,(R (R Z1441 u76 76) u96 96),(R (R (R u57 Z2934 57) u59 59) u61 61),Z315⟩,⟨Z550,(R u45 Z1867 45),Z3524,Z550⟩,⟨Z779,(R u34 Z2122 34),Z3854,Z779⟩,⟨(R Z1154 u55 55),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1234 u96 96),Z2652,(R u65 Z118 65)⟩,⟨Z349,(R u63 Z1573 63),(R (R Z3122 u123 123) u128 128),Z349⟩,⟨(R u45 Z625 45),(R u98 Z1950 98),Z3644,(R u45 Z625 45)⟩,⟨Z951,Z2205,Z3897,Z951⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1325 82),(R Z2699 u114 114),(R u1 Z207 1)⟩,⟨(R u65 Z434 65),Z1778,Z3323,(R u65 Z434 65)⟩,⟨Z680,Z2011,Z3737,Z680⟩,⟨(R u82 Z1010 82),(R u112 Z2261 112),Z3975,(R u82 Z1010 82)⟩⟩,⟨⟨Z282,Z1381,(R Z2880 u55 55),Z282⟩,⟨(R u12 Z513 12),(R u98 Z1827 98),Z3458,(R u12 Z513 12)⟩,⟨Z748,(R u112 Z2055 112),Z3823,Z748⟩,⟨(R u82 Z1107 82),(R u112 Z2370 112),Z4103,(R u82 Z1107 82)⟩⟩,⟨⟨Z328,(R u125 (R u93 Z1480 93) 125),(R u62 (R u57 Z2966 57) 62),Z328⟩,⟨Z556,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3542,Z556⟩,⟨(R u112 Z807 112),(R u98 Z2151 98),Z3861,(R u112 Z807 112)⟩,⟨Z1161,(R (R u112 Z2487 112) u128 128),Z1161,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1256 u17 17) u29 29),Z2656,(R u65 Z128 65)⟩,⟨Z377,(R u98 Z1736 98),(R u62 (R Z3200 u61 61) 62),Z377⟩,⟨(R Z639 u29 29),(R Z1982 u55 55),Z3683,(R Z639 u29 29)⟩,⟨Z962,(R (R Z2219 u111 111) u123 123),Z3914,Z962⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1332 82),(R (R (R u53 Z2722 53) u55 55) u61 61),(R u65 Z226 65)⟩,⟨(R u65 Z446 65),Z1791,Z3331,(R u65 Z446 65)⟩,⟨Z719,(R u112 Z2039 112),Z3756,Z719⟩,⟨(R u53 Z1027 53),(R u45 Z2294 45),(R (R Z4019 u32 32) u96 96),(R u53 Z1027 53)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1392 u95 95) u123 123),Z2898,(R Z296 u66 66)⟩,⟨(R u12 Z519 12),(R u98 Z1837 98),Z3464,(R u12 Z519 12)⟩,⟨Z752,(R u57 (R u45 Z2070 45) 57),Z3829,Z752⟩,⟨(R u82 Z1115 82),(R u63 (R u45 Z2398 45) 63),Z4120,(R u82 Z1115 82)⟩⟩,⟨⟨Z333,(R u125 (R u93 Z1491 93) 125),(R (R (R Z3012 u114 114) u121 121) u126 126),Z333⟩,⟨(R Z560 u76 76),(R u34 Z1916 34),Z3574,(R Z560 u76 76)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2158 98),Z3873,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2604,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1211,Z2630,(R u65 Z28 65)⟩,⟨Z341,(R u62 Z1519 62),(R Z3094 u59 59),Z341⟩,⟨(R u12 Z574 12),(R u98 Z1936 98),Z3606,(R u12 Z574 12)⟩,⟨Z917,Z2170,Z3881,Z917⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1285 u81 81) u121 121),Z2681,(R u12 Z158 12)⟩,⟨(R u1 Z414 1),Z1763,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u1 Z414 1)⟩,⟨(R u93 Z652 93),Z1991,Z3718,(R u93 Z652 93)⟩,⟨(R Z969 u81 81),(R u12 Z2232 12),Z3949,(R Z969 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1364 u59 59),(R u62 (R u53 Z2761 53) 62),(R u65 Z238 65)⟩,⟨Z455,(R u34 Z1800 34),Z3341,Z455⟩,⟨Z725,Z2044,Z3789,Z725⟩,⟨(R u93 Z1063 93),Z2329,Z4046,(R u93 Z1063 93)⟩⟩,⟨⟨Z308,(R u12 Z1404 12),(R (R Z2910 u119 119) u128 128),Z308⟩,⟨Z529,(R u45 Z1854 45),Z3496,Z529⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2112 u97 97) u109 109),Z3835,(R (R Z776 u95 95) u111 111)⟩,⟨Z1141,(R u112 Z2474 112),Z1141,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1218,(R (R Z2645 u119 119) u123 123),(R u1 Z101 1)⟩,⟨Z345,(R (R Z1552 u96 96) u126 126),(R (R Z3118 u123 123) u128 128),Z345⟩,⟨(R u12 Z590 12),(R u98 Z1944 98),Z3633,(R u12 Z590 12)⟩,⟨Z936,(R Z2196 u59 59),Z3885,Z936⟩⟩,⟨⟨Z194,(R u82 Z1316 82),Z2693,Z194⟩,⟨(R u1 Z423 1),(R Z1768 u33 33),Z3317,(R u1 Z423 1)⟩,⟨Z671,(R (R Z2008 u111 111) u119 119),Z3724,Z671⟩,⟨(R u82 Z1000 82),(R u112 Z2254 112),(R (R Z3966 u32 32) u96 96),(R u82 Z1000 82)⟩⟩,⟨⟨Z276,Z1369,(R (R (R Z2801 u114 114) u117 117) u126 126),Z276⟩,⟨(R (R Z509 u66 66) u76 76),(R u34 Z1811 34),Z3437,(R (R Z509 u66 66) u76 76)⟩,⟨Z741,(R u112 Z2051 112),Z3805,Z741⟩,⟨(R u18 Z1081 18),(R u45 Z2338 45),(R (R Z4073 u32 32) u96 96),(R u18 Z1081 18)⟩⟩,⟨⟨Z317,(R (R Z1443 u76 76) u96 96),(R (R (R u57 Z2935 57) u59 59) u61 61),Z317⟩,⟨Z551,(R u53 (R u45 Z1872 45) 53),Z3536,Z551⟩,⟨(R u12 Z782 12),(R u34 Z2125 34),Z3858,(R u12 Z782 12)⟩,⟨(R Z1155 u55 55),(R (R u112 (R Z2484 u111 111) 112) u128 128),(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1235,Z2653,(R u65 Z125 65)⟩,⟨Z353,(R (R Z1574 u29 29) u32 32),(R u62 Z3194 62),Z353⟩,⟨(R u45 Z627 45),Z1955,Z3651,(R u45 Z627 45)⟩,⟨Z952,Z2211,Z3901,Z952⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1328 82),(R u53 Z2706 53),(R u1 Z211 1)⟩,⟨(R u65 Z440 65),Z1780,Z3325,(R u65 Z440 65)⟩,⟨Z681,Z2015,Z3738,Z681⟩,⟨(R u82 Z1011 82),(R u112 Z2266 112),Z3977,(R u82 Z1011 82)⟩⟩,⟨⟨Z283,(R Z1388 u95 95),(R Z2881 u55 55),Z283⟩,⟨(R u12 Z516 12),(R u98 Z1828 98),Z3460,(R u12 Z516 12)⟩,⟨Z749,(R u112 Z2057 112),Z3826,Z749⟩,⟨(R u82 Z1109 82),(R (R Z2380 u109 109) u126 126),Z4108,(R u82 Z1109 82)⟩⟩,⟨⟨Z329,(R u125 (R u93 Z1482 93) 125),(R u57 Z2968 57),Z329⟩,⟨Z557,(R (R (R Z1904 u97 97) u109 109) u117 117),Z3543,Z557⟩,⟨(R u112 Z812 112),(R u98 Z2152 98),Z3863,(R u112 Z812 112)⟩,⟨Z1167,(R u57 (R u53 Z2499 53) 57),Z1167,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u93 Z1262 93),(R Z2673 u50 50),(R u65 Z129 65)⟩,⟨Z378,(R u98 Z1739 98),(R u62 (R Z3201 u61 61) 62),Z378⟩,⟨Z645,(R Z1983 u55 55),Z3684,Z645⟩,⟨Z963,(R (R Z2221 u111 111) u123 123),Z3916,Z963⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1334 82),(R (R (R u53 Z2724 53) u55 55) u61 61),(R u65 Z231 65)⟩,⟨(R u65 Z447 65),Z1792,Z3333,(R u65 Z447 65)⟩,⟨Z720,Z2040,Z3763,Z720⟩,⟨(R u53 Z1039 53),(R (R u45 Z2297 45) u61 61),(R (R Z4035 u32 32) u96 96),(R u53 Z1039 53)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1393 u95 95) u123 123),Z2904,(R Z298 u66 66)⟩,⟨(R u12 Z521 12),(R u98 Z1839 98),Z3465,(R u12 Z521 12)⟩,⟨Z755,(R u57 (R u45 Z2076 45) 57),Z3830,Z755⟩,⟨(R u82 Z1119 82),(R u63 Z2399 63),Z4154,(R u82 Z1119 82)⟩⟩,⟨⟨Z334,(R u125 (R u93 Z1492 93) 125),(R (R (R Z3016 u114 114) u121 121) u126 126),Z334⟩,⟨(R Z561 u76 76),(R u34 Z1917 34),Z3575,(R Z561 u76 76)⟩,⟨(R u82 Z906 82),(R u98 Z2160 98),Z3874,(R u82 Z906 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2615 u55 55) u59 59),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
