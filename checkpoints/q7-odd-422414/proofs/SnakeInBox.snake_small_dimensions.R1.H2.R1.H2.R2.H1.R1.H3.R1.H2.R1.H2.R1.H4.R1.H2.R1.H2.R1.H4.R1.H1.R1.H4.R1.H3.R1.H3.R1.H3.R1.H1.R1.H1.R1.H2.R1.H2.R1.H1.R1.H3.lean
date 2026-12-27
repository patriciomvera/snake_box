import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2451688 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3288670247) (lf 16443416787) (lf 3440927)) (node (lf 9731956875) (lf 16443154611) (lf 68725987057749) (lf 3178857)) (node (lf 118209782161559) (lf 35738222026805) (lf 1044962122311188646) (lf 10603446300)) (node (lf 53328528793629) (lf 15638143177) (lf 1117027413064843444) (lf 105565599039546))) (node (node (lf 9597689991) (lf 1417387) (lf 119311441649815) (lf 3178801)) (node (lf 114909770817673) (lf 1107986675685179542) (lf 1843423) (lf 3375481)) (node (lf 7969714099905612644488) (lf 139101174472877) (lf 15906660523) (lf 10603487262)) (node (lf 53330676293649) (lf 14832771277) (lf 136905641107641) (lf 126456722931776))) (node (node (lf 110511187370119) (lf 15906218155) (lf 123709622509781) (lf 3375425)) (node (lf 12013723795) (lf 101717107974297) (lf 123709622460577) (lf 9663905808)) (node (lf 102815008776331) (lf 680003) (lf 139104396091565) (lf 12215148598)) (node (lf 811043) (lf 53331750412305) (lf 139104597409980) (lf 16107044942))) (node (node (lf 13624369291) (lf 3959873587) (lf 9150593986187843240136) (lf 3342675)) (node (lf 47832447000599) (lf 9150449853405433594024) (lf 2007269) (lf 138548129792016)) (node (lf 1288047087694594062) (lf 127008023060679) (lf 16175136976) (lf 16643981347)) (node (lf 1876141) (lf 5839151123) (lf 3383707) (lf 15435874405)))) (node (node (node (lf 1204363) (lf 3288670217) (lf 16443482325) (lf 3178789)) (node (lf 10671480971) (lf 12685058197) (lf 68725987057693) (lf 3309933)) (node (lf 100615985488007) (lf 33539064504349) (lf 66527500755017) (lf 12482723868)) (node (lf 35736342749201) (lf 1679563) (lf 16712130743) (lf 123157785346106))) (node (node (lf 11208351879) (lf 1400971) (lf 9076798002144061472918) (lf 3359031)) (node (lf 936836693155217544) (lf 31339772813337) (lf 1826975) (lf 3506553)) (node (lf 7969822190145161560200) (lf 1581121) (lf 15839543466) (lf 105563719991326)) (node (lf 106113677910161) (lf 15906480269) (lf 1121531562716496056) (lf 639043))) (node (node (lf 900812294115631238) (lf 1392782) (lf 136904298930391) (lf 3506497)) (node (lf 14161436819) (lf 136902151184567) (lf 1013431976446263456) (lf 100065222246416)) (node (lf 837756402512576650) (lf 1745097) (lf 843855) (lf 12886237248)) (node (lf 1859747) (lf 62128917192721) (lf 2015454) (lf 14362124374))) (node (node (lf 112711552868493) (lf 102816485367955) (lf 14832787659) (lf 3539287)) (node (lf 30238650327047) (lf 1414163272303001642) (lf 7047274535) (lf 100065759117336)) (node (lf 122606352326807) (lf 1646665) (lf 203417436438578) (lf 102266795671606)) (node (lf 10847144912192706764834) (lf 14295916691) (lf 3244303) (lf 16643981413)))) (node (node (node (lf 1105927) (lf 11342766217) (lf 1761367) (lf 3326245)) (node (lf 44533509398543) (lf 1396146674501828630) (lf 15101305045) (lf 3482023)) (node (lf 7895918115861830975622) (lf 68723839311917) (lf 132506789404873) (lf 14362001436)) (node (lf 35736342732825) (lf 6241787981) (lf 1117028512710705334) (lf 131953878499386))) (node (node (lf 13356032135) (lf 3020251149) (lf 53332287348809) (lf 3522871)) (node (lf 5570207763) (lf 66524279136281) (lf 1585320401323098192) (lf 3375485)) (node (lf 32437673631771) (lf 1441187618913386528) (lf 1941613) (lf 123155906297886)) (node (lf 123705863905425) (lf 5302181903) (lf 1711436585663037500) (lf 16107044931))) (node (node (lf 1812062219) (lf 35737416572945) (lf 136903762043033) (lf 3227973)) (node (lf 10182981059645284720658) (lf 106115288703129) (lf 126459139874978) (lf 9664315408)) (node (lf 51131384569883) (lf 125358554317000) (lf 7584194609) (lf 14362001443)) (node (lf 10773348927599370633250) (lf 132506252353737) (lf 3227907) (lf 136353804124246))) (node (node (lf 43431850270731) (lf 837768498751226002) (lf 14161633435) (lf 3408225)) (node (lf 87421443301523) (lf 103916399648939) (lf 135805324288199) (lf 10201186328)) (node (lf 999887088878043286) (lf 7047159881) (lf 8121131061) (lf 117659958689846)) (node (lf 15503532199) (lf 6241820755) (lf 3424537) (lf 131956831289446)))) (node (node (node (lf 2617368583) (lf 15637749897) (lf 1540279456911376406) (lf 3309863)) (node (lf 82209907429036952849072140) (lf 135801968320663) (lf 16980353229) (lf 3506547)) (node (lf 84628054252200188107210772) (lf 139101174472891) (lf 136905372803273) (lf 15435874332)) (node (lf 53330676293661) (lf 6241755149) (lf 1693419988130136120) (lf 12885540928))) (node (node (lf 9740205152083120300038) (lf 7315267629) (lf 66526426882073) (lf 3473723)) (node (lf 10134659219) (lf 66524816023593) (lf 12986944727638820388896) (lf 3506557)) (node (lf 32437673615371) (lf 106115490054304) (lf 16175177901) (lf 131951999451166)) (node (lf 1008894837821472912) (lf 44535523155985) (lf 139104664527037) (lf 15033172046))) (node (node (lf 10403045515) (lf 11216124826914660876304) (lf 136904298930377) (lf 3359055)) (node (lf 1237015) (lf 136902151184553) (lf 958565) (lf 15369109520)) (node (lf 85837127663781805736280076) (lf 56630687899719) (lf 132507057856721) (lf 15435874339)) (node (lf 1417385) (lf 1008921229187940496) (lf 3416479) (lf 126458870415456))) (node (node (lf 43432789794827) (lf 4094074901) (lf 122060556288154) (lf 3539297)) (node (lf 100615985504407) (lf 103366643826842) (lf 127008828350631) (lf 126454038577176)) (node (lf 1318945) (lf 13490512009) (lf 139104933028053) (lf 126456051843126)) (node (lf 15503515783) (lf 6241820693) (lf 3391773) (lf 138554572243056))))) (node (node (node (node (lf 1138823) (lf 3825541159) (lf 14832836821) (lf 3473695)) (node (lf 87420906365063) (lf 12685090997) (lf 53332555767837) (lf 3211625)) (node (lf 100615985488019) (lf 35738222026797) (lf 1108013067185733798) (lf 286748)) (node (lf 18144022437905) (lf 14564270217) (lf 1135041811574325428) (lf 12482797626))) (node (node (lf 11208302727) (lf 12550774955) (lf 9076798002144061571270) (lf 3211569)) (node (lf 720655664502898824) (lf 1107986125593821334) (lf 15101321431) (lf 3408249)) (node (lf 7969822190145161576596) (lf 864795044787683500) (lf 15906463915) (lf 10940039198)) (node (lf 88521357598865) (lf 15906513101) (lf 1121531563521933528) (lf 131954281152576))) (node (node (lf 92919001391241) (lf 15906349229) (lf 136903762043093) (lf 3408193)) (node (lf 14161207443) (lf 136901614297269) (lf 1013431976714764496) (lf 86871082516496)) (node (lf 10671579275) (lf 811075) (lf 9298240007367613317292) (lf 12482723875)) (node (lf 1368227) (lf 62127843434513) (lf 139104597278908) (lf 16643981390))) (node (node (lf 15944059559947) (lf 3959840787) (lf 8265118743802991411352) (lf 3359063)) (node (lf 30238650327059) (lf 9150418326558640242840) (lf 1892455) (lf 10200776728)) (node (lf 1288047087694561294) (lf 127008023044231) (lf 7852417075) (lf 16644333688)) (node (lf 1876149) (lf 12470386349580669698066) (lf 3211529) (lf 15436914790)))) (node (node (node (lf 1335435) (lf 7046832169) (lf 14832803989) (lf 3195173)) (node (lf 10671480967) (lf 16443220149) (lf 68725718491165) (lf 3342701)) (node (lf 118208171532423) (lf 33539064438813) (lf 66527500754985) (lf 12885426204)) (node (lf 53328528793617) (lf 13758980235) (lf 16577781975) (lf 12483076154))) (node (node (lf 13355835527) (lf 12550758539) (lf 9076798001593970114710) (lf 3408183)) (node (lf 1204243) (lf 35737953558569) (lf 14967038111) (lf 3539321)) (node (lf 1269787) (lf 35738222010417) (lf 129757540335786) (lf 10603749406)) (node (lf 123705863954577) (lf 5436465223) (lf 1121530463204868280) (lf 14362001475))) (node (node (lf 900812294652502150) (lf 1360014) (lf 123709622509721) (lf 3522881)) (node (lf 7748434236364146507923) (lf 101717107875993) (lf 1013430876934635680) (lf 102264245534736)) (node (lf 33537319477275) (lf 1876169) (lf 201218144911438) (lf 1335363)) (node (lf 368675) (lf 132506252353741) (lf 3162371) (lf 15369683030))) (node (node (lf 112161729912970) (lf 102816619585683) (lf 14832787611) (lf 3244381)) (node (lf 47830836371463) (lf 1414163272303001626) (lf 135805324288227) (lf 102264782405656)) (node (lf 122606352326799) (lf 5436416071) (lf 203416228479026) (lf 105565330604086)) (node (lf 10847144904496058220550) (lf 14430134419) (lf 3457297) (lf 16644874360)))) (node (node (node (lf 1006706695) (lf 15637749927) (lf 47834326425623) (lf 3162407)) (node (lf 44533509398541) (lf 1396146674501730326) (lf 15101305037) (lf 3359091)) (node (lf 7896026202252887867526) (lf 68723839311901) (lf 132506789404841) (lf 15033171996)) (node (lf 53328528777241) (lf 7315529805) (lf 2039929) (lf 136351925076026))) (node (node (lf 13745036271623) (lf 7315234859) (lf 66526963769431) (lf 3359035)) (node (lf 1812127763) (lf 35737953542169) (lf 1585320401323098144) (lf 3391869)) (node (lf 32437539397651) (lf 1441187618644951072) (lf 13429734148748914294828) (lf 10604027934)) (node (lf 123708011454617) (lf 12322785372643846045710) (lf 1711436585662906428) (lf 16643981379))) (node (node (lf 2885804043) (lf 62125695639569) (lf 136904298930389) (lf 3260741)) (node (lf 10182981059645553156114) (lf 136902151184565) (lf 827491) (lf 117657408552976)) (node (lf 51131384569869) (lf 1630279) (lf 7584161873) (lf 14362632278)) (node (lf 1384611) (lf 123709085524113) (lf 3293443) (lf 138552827412566))) (node (node (lf 17043571204103) (lf 1482805) (lf 122060556353738) (lf 3440993)) (node (lf 100615582834835) (lf 103916399583387) (lf 135805324288167) (lf 117657945423896)) (node (lf 999887088878043278) (lf 14027399367) (lf 8389566549) (lf 123157516910646)) (node (lf 127005875314855) (lf 7852433491) (lf 3490073) (lf 136354877866086)))) (node (node (node (lf 4764852231) (lf 1400875) (lf 1540278906820018198) (lf 3244331)) (node (lf 82209907429036952849072136) (lf 828762948696850582) (lf 139103322218709) (lf 3539315)) (node (lf 84628054252200188107210760) (lf 139100906021045) (lf 136905372803241) (lf 16107044892)) (node (lf 35736342700049) (lf 14027432139) (lf 1693419987324829752) (lf 117660629778496))) (node (node (lf 9740205152083657170950) (lf 7315365933) (lf 66526963769429) (lf 3506491)) (node (lf 10403094675) (lf 66524816023577) (lf 123710025212121) (lf 3539325)) (node (lf 10404224881745549475850) (lf 12953551008) (lf 16980484301) (lf 136350046027806)) (node (lf 319523) (lf 53331750412361) (lf 139104664395965) (lf 827470))) (node (node (lf 11476787339) (lf 1466419) (lf 123709622395033) (lf 3457359)) (node (lf 17044108140563) (lf 136902151184537) (lf 1876195) (lf 126453501706256)) (node (lf 1302559) (lf 56630687948871) (lf 132506990739664) (lf 15436374118)) (node (lf 1482921) (lf 1080978823225868432) (lf 3449251) (lf 131956428636256))) (node (node (lf 43432789794823) (lf 93091568025198314593337364) (lf 120960373571738) (lf 3162467)) (node (lf 118208171548823) (lf 103366643761306) (lf 135805189808295) (lf 131951596797976)) (node (lf 18144022470681) (lf 14564335817) (lf 139104933028021) (lf 131953610063926)) (node (lf 127005875298439) (lf 7852433429) (lf 3490077) (lf 138555109113976))))) (node (node (node (node (lf 1204359) (lf 7046766631) (lf 16443449557) (lf 3490079)) (node (lf 9731956871) (lf 12416622741) (lf 68725987057741) (lf 3309929)) (node (lf 118208171532435) (lf 35738222026781) (lf 1108012517094375590) (lf 1335324)) (node (lf 35736342749209) (lf 15638012041) (lf 16712130791) (lf 12482887738))) (node (node (lf 13355786375) (lf 12550758539) (lf 8191327264458147414166) (lf 3309873)) (node (lf 936836693155233932) (lf 1515577) (lf 15101321375) (lf 3424633)) (node (lf 7969822186296669536392) (lf 1135011022429913260) (lf 15235375275) (lf 100066161770526)) (node (lf 106113677910169) (lf 14027432077) (lf 1121531563521933496) (lf 136352327729216))) (node (node (lf 110511187435657) (lf 15906218125) (lf 119311441764505) (lf 3440961)) (node (lf 12013756563) (lf 106115288719529) (lf 1013431976714764448) (lf 9663963152)) (node (lf 12550660251) (lf 11953940565911115726914) (lf 925799) (lf 12483584058)) (node (lf 1400995) (lf 53331750395921) (lf 139104060407996) (lf 16912449614))) (node (node (lf 24740957921293) (lf 102816619602099) (lf 9150562459341049888920) (lf 3424599)) (node (lf 47830836371475) (lf 9150449853405299277976) (lf 7047274595) (lf 86871619387416)) (node (lf 1288046537603203086) (lf 117661167575174) (lf 203417436569682) (lf 16912449571)) (node (lf 1026919682631073954) (lf 14430150867) (lf 3260681) (lf 16107044965)))) (node (node (node (lf 1335443) (lf 7046897705) (lf 16443416725) (lf 3227941)) (node (lf 711647915559436422) (lf 1499191) (lf 12839366271999003951132) (lf 3285391)) (node (lf 118209782210711) (lf 68723570860061) (lf 108807456308923179341512744) (lf 548892)) (node (lf 53330676293663) (lf 1663115) (lf 16577781943) (lf 15369453626))) (node (node (lf 11208417415) (lf 3288703019) (lf 1777753) (lf 3424567)) (node (lf 1543675923) (lf 35737953558553) (lf 1843297) (lf 3187075)) (node (lf 17044376608787) (lf 1441187618913452080) (lf 15839346858) (lf 10603839518)) (node (lf 123708011454623) (lf 44535523106831) (lf 2072701) (lf 15033172035))) (node (node (lf 1138699) (lf 11409866894) (lf 136903762043081) (lf 3547567)) (node (lf 29139004497941) (lf 136901614297257) (lf 1859683) (lf 105562780467216)) (node (lf 51129505521691) (lf 1745101) (lf 1974385) (lf 639011)) (node (lf 368681) (lf 123709085556881) (lf 3187075) (lf 126458199326806))) (node (node (lf 1171471) (lf 837769598330101922) (lf 14832722075) (lf 3318163)) (node (lf 47832447049751) (lf 1414163272302936090) (lf 128108608643271) (lf 105563317338136)) (node (lf 720663361889681550) (lf 5973352521) (lf 2007157) (lf 12214362166)) (node (lf 12282306727) (lf 117661972979858) (lf 3522833) (lf 16912449637)))) (node (node (node (lf 4764803079) (lf 12416524425) (lf 1540279456911474758) (lf 3211559)) (node (lf 44533509398537) (lf 1396146124410372118) (lf 16980386013) (lf 3391859)) (node (lf 1253401) (lf 106115557187765) (lf 136904835915977) (lf 827420)) (node (lf 35736342732817) (lf 5436448781) (lf 1693419988130267224) (lf 138550948364346))) (node (node (lf 22541129293831) (lf 4094042157) (lf 53332287348761) (lf 3391803)) (node (lf 5570256915) (lf 66524816023605) (lf 1585320401323032608) (lf 3416479)) (node (lf 32437539397643) (lf 106115557171361) (lf 16980517101) (lf 15369224222)) (node (lf 123708011454609) (lf 1712209) (lf 1711436585126035516) (lf 16912449603))) (node (node (lf 2885902347) (lf 62126769446929) (lf 123709622493337) (lf 3293509)) (node (lf 117110136316053) (lf 136901614280857) (lf 860261) (lf 123154966773776)) (node (lf 85835946946058649289785356) (lf 47834058006599) (lf 7584161841) (lf 15033172003)) (node (lf 1417379) (lf 132505178546321) (lf 3326211) (lf 15033213024))) (node (node (lf 43431850270727) (lf 4094107701) (lf 999920077649821850) (lf 3490145)) (node (lf 118207768879251) (lf 846779546229620890) (lf 128108608413863) (lf 123155503644696)) (node (lf 999887088878010510) (lf 14564270279) (lf 8389566517) (lf 12214640694)) (node (lf 12282290311) (lf 6241853525) (lf 3522841) (lf 138553901154406)))) (node (node (node (lf 2617434119) (lf 1342096881098178570) (lf 135804250415315) (lf 3309867)) (node (lf 88520417992841) (lf 1107986675685277862) (lf 139103322218701) (lf 3342709)) (node (lf 119307817394327) (lf 139100906021037) (lf 9150634525732254580904) (lf 16643981340)) (node (lf 53328528744465) (lf 14832738507) (lf 136905641238745) (lf 123158187999296))) (node (node (lf 84122371432583) (lf 12684992683) (lf 66526963769417) (lf 3522875)) (node (lf 12013707411) (lf 66524279021593) (lf 123710025179345) (lf 3383707)) (node (lf 102815008776339) (lf 12953518240) (lf 16980484269) (lf 138549069316126)) (node (lf 352291) (lf 44535523123217) (lf 139104127525053) (lf 1876046))) (node (node (lf 13624270987) (lf 32439284441139) (lf 136904298930329) (lf 3162451)) (node (lf 30238650343447) (lf 136901614182553) (lf 1908965) (lf 131951059927056)) (node (lf 17044242358287) (lf 47834057990151) (lf 16175169768) (lf 16107044899)) (node (lf 1876137) (lf 1728595) (lf 3514795) (lf 136354475212896))) (node (node (lf 9961593089371192508422) (lf 12416622771) (lf 122059885199514) (lf 3309923)) (node (lf 100615582834823) (lf 102816283967642) (lf 1108013067185963206) (lf 136349643374616)) (node (lf 18144022470673) (lf 15638077641) (lf 136905641074869) (lf 136351656640566)) (node (lf 8486322021408760414342) (lf 14564368595) (lf 3359007) (lf 8486322021408760414342))))) (node (node (node (node (lf 1335431) (lf 3825606697) (lf 14564368533) (lf 3522847)) (node (lf 10671497359) (lf 16443187381) (lf 53332555702301) (lf 3244397)) (node (lf 118209782145171) (lf 68723839311931) (lf 1908841) (lf 12214255644)) (node (lf 53328528793625) (lf 1663051) (lf 16712130775) (lf 117660227125306))) (node (node (lf 10134610055) (lf 1532075) (lf 9076798002144061571222) (lf 3391797)) (node (lf 936836693155233928) (lf 35737953558581) (lf 1827031) (lf 3449251)) (node (lf 7969822190145161576584) (lf 1135012671898681516) (lf 15839543498) (lf 102265185058846)) (node (lf 123705863954585) (lf 15906611405) (lf 1121531563521802424) (lf 138551351017536))) (node (node (lf 110512261177481) (lf 1392806) (lf 123709622509769) (lf 3473729)) (node (lf 14161240211) (lf 106115288719513) (lf 1013431976714698912) (lf 10939924496)) (node (lf 12550627475) (lf 1679561) (lf 925775) (lf 12885426211)) (node (lf 1466531) (lf 53331750363153) (lf 2023647) (lf 123159664394326))) (node (node (lf 9887797121271134789642) (lf 100617462112403) (lf 14967087259) (lf 3490135)) (node (lf 47832446984211) (lf 1531963) (lf 57731273482279) (lf 10939990040)) (node (lf 88521357615247) (lf 126457260597382) (lf 203417436569650) (lf 16912769148)) (node (lf 1368103) (lf 118211795902611) (lf 3178765) (lf 16108003440)))) (node (node (node (lf 89070240874630) (lf 12416524455) (lf 9003002018649834406036) (lf 3309861)) (node (lf 1187857) (lf 1396146674501828646) (lf 12839492372788570325020) (lf 3309935)) (node (lf 118209782145159) (lf 68723839311925) (lf 136905372803303) (lf 639004)) (node (lf 18143888220177) (lf 1679437) (lf 16577650871) (lf 126456320278586))) (node (node (lf 13355901063) (lf 4094009387) (lf 53332287348821) (lf 3506487)) (node (lf 1812111379) (lf 66524816023607) (lf 53332555800657) (lf 3219847)) (node (lf 17044376608779) (lf 1441187618913452064) (lf 15168258218) (lf 117658348077086)) (node (lf 106113677861009) (lf 5436465167) (lf 1711436585663037532) (lf 15435874371))) (node (node (lf 1006739467) (lf 35737416605713) (lf 119311441666201) (lf 3178821)) (node (lf 46731190542357) (lf 136901614297241) (lf 13060754226330580041762) (lf 9664225296)) (node (lf 51129237069837) (lf 1876181) (lf 7584194665) (lf 1335374)) (node (lf 434217) (lf 132505178579089) (lf 3195139) (lf 131955757547606))) (node (node (lf 17043571204107) (lf 819754100241744018) (lf 14966939803) (lf 3375457)) (node (lf 47832446984199) (lf 1414162721943142426) (lf 128108608643239) (lf 10201096216)) (node (lf 8191075032088930599054) (lf 5436416009) (lf 8389599349) (lf 12214452278)) (node (lf 11342766215) (lf 1744981) (lf 3277077) (lf 16913309820)))) (node (node (node (lf 1543626759) (lf 15637881001) (lf 1540279456911474710) (lf 3227943)) (node (lf 82209907356971112272592904) (lf 101717107957927) (lf 16980353237) (lf 3424627)) (node (lf 48932092846103) (lf 106115557187757) (lf 136904835915945) (lf 1875996)) (node (lf 53328528777233) (lf 7315628109) (lf 1693419988130267192) (lf 12885450816))) (node (node (lf 22541666230281) (lf 3288702989) (lf 66526426882121) (lf 3440955)) (node (lf 5570453523) (lf 35737953443865) (lf 1585320401054597152) (lf 3441021)) (node (lf 32437673615379) (lf 12953551032) (lf 16175177933) (lf 126454441230366)) (node (lf 864779649745617040) (lf 53331750412365) (lf 139104664527069) (lf 14362001486))) (node (node (lf 9597722763) (lf 11216124835161333661736) (lf 136903762026649) (lf 3342661)) (node (lf 116560313360530) (lf 106115288604825) (lf 893029) (lf 9664503824)) (node (lf 85837127663781805736280084) (lf 43435608825863) (lf 7583965233) (lf 15033720928)) (node (lf 1482915) (lf 132506252353681) (lf 3350935) (lf 15369764960))) (node (node (lf 43432789811215) (lf 7852204085) (lf 122060556353690) (lf 3514795)) (node (lf 87421443301511) (lf 103366643826858) (lf 135805190037671) (lf 15369175064)) (node (lf 999886538786652302) (lf 15638012103) (lf 112434676557187076642734132) (lf 15369420854)) (node (lf 15503646887) (lf 7852466261) (lf 3244315) (lf 136355548954736)))) (node (node (node (lf 4765048839) (lf 12550774955) (lf 122610110881991) (lf 3326251)) (node (lf 114909770817679) (lf 1107986675685277846) (lf 1135030266232471756) (lf 3252619)) (node (lf 6789122479188201341064) (lf 139101174472885) (lf 15906660555) (lf 16912449564)) (node (lf 53330676293657) (lf 15906480331) (lf 136905641238713) (lf 15369502784))) (node (node (lf 92919001325703) (lf 11611234445) (lf 66526963769369) (lf 3350935)) (node (lf 10403111059) (lf 106115288719541) (lf 123709890961617) (lf 83572547584016)) (node (lf 10671579283) (lf 581699) (lf 139104396091597) (lf 12214255651)) (node (lf 417827) (lf 62128917192783) (lf 139104597410012) (lf 15435874382))) (node (node (lf 11476885643) (lf 3959857203) (lf 136903761928345) (lf 3277139)) (node (lf 47830836387863) (lf 7084382990303170461848) (lf 1941733) (lf 136349106503696)) (node (lf 1288047087694594070) (lf 56630687883271) (lf 16175169744) (lf 16107462768)) (node (lf 1482925) (lf 5839167571) (lf 3547567) (lf 138553498501216))) (node (node (lf 87420906365067) (lf 12685058227) (lf 1810525) (lf 3342691)) (node (lf 118207768879239) (lf 1548349) (lf 1108013067185963174) (lf 138548666662936)) (node (lf 35736342749213) (lf 14027399305) (lf 1135043461982748852) (lf 138550679928886)) (node (lf 1384489) (lf 14832804051) (lf 3408159) (lf 1384489))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ff62a285470f7d 0x17f23ffc37b06a1 0x200632085fd8d7a 0x10fc37c480382be) (w 0x192e2ef864a900b 0x20143ec48078666 0x177432448058fe6 0x1a92404c6050666)) (q (w 0x2036322880b8d4e 0x181c2cc85df0d55 0x113e2278350901f 0x1a9635286a70ce5) (w 0x12da408c599096e 0x17f43374813831a 0x1a8240bc163102b 0x1af431948198d7a))) (q (q (w 0x18a240dc66f0c67 0xa9414f48199032 0x207e1cd87fe903b 0x932303c5df0c0d) (w 0x7d41504821844e 0xc1438d482381fa 0x209e1138726904b 0xcb2414c2af051d)) (q (w 0xe8c2ae482b860e 0x8c025482d8ac2 0x92402e852c8047 0x20c61108539105f) (w 0x20ce0c380dd02c5 0xba441ac6330c81 0x634183832f106f 0x1e7424a87a69073)))) (q (q (q (w 0x20f629a855a9077 0x131426383fd103d 0x207e250847908ee 0xd14335869f0ca1) (w 0x7dc27f448d891a 0xcc44008162907f 0x210e16881e49083 0x21162f7868d0ca5)) (q (w 0x211e35986b50ce1 0x5c2424c58b0b91 0x3ec0ba484b81f6 0x213e3a9800e909b) (w 0x3a425c4ab1095 0x1ac2428c7410112 0x19dc33a48538bc2 0x12d442bc64910ab))) (q (q (w 0x196e348865a90b3 0x18b242dc3d10991 0x205425a45db8bb6 0x1acc35a86428c5b) (w 0x18d635a863490bb 0x2164198485f8bfe 0x21863b3800e90b3 0x3a3a4c749001d)) (q (w 0x1d1400747578eae 0xd1442280d08e8b 0xd142eb865681a3 0x126c1a848458c22) (w 0xc8419d449b893a 0x210e16b884290c7 0x91a227c445089d 0x215c198486583ee))))) (q (q (q (q (w 0x21a635e862890cf 0x1902435c80d0b31 0x1774317486d90d2 0x137c27085be90df) (w 0x1996353866490e3 0x21d620c88738c02 0x1a84331c6bd0cc5 0x21e62ed860090ef)) (q (w 0x21ee302886f0529 0x47a3a0c741001d 0x1f4243ec2c701f2 0x21fe3cd8771055e) (w 0xd42440c1f70545 0x98414a48838932 0x1dc4219877c910b 0x198c33748878ee6))) (q (q (w 0x222e35a86b29113 0x1f72302c5dd0c09 0x22363b9879d055e 0x17762ee86750969) (w 0xc643f787671085 0x1d4c0f24675862e 0x193c1a247538f96 0x7140e382f6911f)) (q (w 0x137c27085c09123 0x210e44888431127 0x210c3f7876703c9 0x1cb23b3c2d105ae) (w 0x1e623f7c7390a8e 0x1842448c7a30a8e 0x11da2ebc1d10bae 0x2240b946118186)))) (q (q (q (w 0x225e0788170912b 0xc5c19b4899827a 0x227618c82fa9137 0x109a44fc14502ed) (w 0x71c15148a187d6 0x89c12348a38386 0x229e0448176914b 0x18aa454c2270a59)) (q (w 0x22b617588ab8c6a 0x5c2457c26105d5 0x1af432c48b1827e 0x1ce41e8849a8cb3) (w 0x1fe2459c7350e7a 0x1f3245ac7f50a1e 0xcf245bc7cf0a1e 0x22ee16388b98366))) (q (q (w 0xa2445ec40b01ad 0x230643a8162917f 0x49c26280b9117d 0x2ec06b40b98252) (w 0x2e40b884070512 0xce425280f910fa 0x140a05cc2c70366 0x7dc126487d83ee)) (q (w 0x1cdc2a4872c917f 0xc1c182871e9187 0x1e3c1828718918b 0x23264048162918f) (w 0x232e461850f0fdd 0x228e2c788a3001d 0x23363cc85490f41 0x233e3db85490f99)))))) (q (q (q (q (q (w 0x9223a7c74f001d 0xf9c21348d1844a 0xdf428e43e7888a 0x92a469c55f0aba) (w 0x4c438c48d583da 0xbda46bc78f0e6e 0x158246cc31504ca 0x14b246dc37b0702)) (q (w 0xb8a46ec23d0486 0x1a5a46fc1d903be 0x1af434946978d4e 0x7640ef82e08d7b) (w 0x238e2b785b291c3 0x190c2ecc5d90d66 0x217419746b3865e 0x18aa473c5b311cb))) (q (q (w 0x1a4a474c6950d6a 0x1a9425c485390a6 0x23ae14183248973 0xbe613e828305f1) (w 0x1ac2476c88b0d45 0x20d417548ef90d2 0x172a479c32f11e3 0x430488f58d5a)) (q (w 0x10fc2cc48f783a2 0x23ee2b7873a91f3 0x1a8234ac6b50d29 0x16143e848fd8d7a) (w 0x23fe3e987cd0ade 0x1a4e2f086930acd 0x122203c40701ad 0x162c3e849018706)))) (q (q (q (w 0x161c3e649038fe6 0x1cf2481c9030b0a 0x96c14d48fb91f6 0x17342e58000920b) (w 0x4fc30881768b97 0x15bc2b445cd8b8e 0xba445582948ad3 0x242609f8756920f)) (q (w 0x242e14988190b35 0x18a4486c2610521 0xcbc2f0c6410bc2 0xabc37e4629860e) (w 0x20d4176490f855a 0x76c19283369223 0x51423b491383b2 0x245e13082ee922b))) (q (q (w 0x23e22efc5df0c79 0x10fc25c863d8562 0x72426d84d08973 0x98417e878891f3) (w 0x184297491984b6 0x14c4294491b80be 0xac40d286f4923b 0x247e3ee828d111a)) (q (w 0x15742af837d07b1 0x16c02e852e9243 0x249629a85289247 0x922493c0310495) (w 0x22ac1474929844e 0x24ae29a85be9157 0x1dc2496c2af0e51 0x15aa497c5890b0e))))) (q (q (q (q (w 0x1614268493184c2 0x220e24b888289a3 0x1092436c86d0521 0x11da499c44f01ea) (w 0x8f41244935828e 0x24e61408580926f 0x21fc15881a50de5 0xb1419b493b851a)) (q (w 0x24fe288855a927b 0x19724a0c4090b89 0x250e327865d8d5a 0x5c24a2c56d0b31) (w 0x15bc3e24947835a 0x4fc045874e9293 0x171c0ba817100b2 0x1584283859a9297))) (q (q (w 0x253e15887a4929b 0x10ac213837506cd 0x254e249835092a3 0xd424aac30d0e15) (w 0x111c1a849578806 0xdcc1a849598882 0x256e26184290736 0x160a4aec45906a1)) (q (w 0x257e2d185a9050e 0x16624b0c49112a5 0x25962b789638872 0x9324b3c25b05f9) (w 0x1b9c00749698452 0xcf4141833a8dcf 0x447a864e92d7 0x74c007464f868a)))) (q (q (q (w 0x23d61e8835083a7 0x25b62d184e112bd 0x13124b7c07f02e5 0x11944b8c4c90742) (w 0x7424b9c347069a 0x9843b74845908a 0x131c1bd84c492eb 0x25e620285be92ef)) (q (w 0x11e0ee804706a1 0x12ca4bdc37506c9 0xf2425b486790ce 0x12641c4847892fb) (w 0x12940d3889892ff 0x11f41ce84769303 0x261606f815e9307 0x5824c3c267053d))) (q (q (w 0xc1c0c482eb10be 0x6d41e684c69313 0xdc15e811a9317 0xdf41b98502806f) (w 0x263642f82ec857b 0x16fa4c7c131130a 0x21e40b149918486 0xc4c19749938522)) (q (w 0x21ae435832e932b 0x12da4cbc50f0ac1 0x16924ccc4191112 0x11541a8499b8b0a) (w 0x141c2b0499d88b6 0x253615d894c933f 0x23d24aec45312b9 0xa2c17b48f58796))))))) (q (q (q (q (q (q (w 0x205425b49a18502 0xf044d2c1611347 0x4c40af49a780ee 0x37c21a88749353) (w 0xf941a849ab930a 0x1afc0be86e2935b 0x294010804a935f 0x85402449b18152)) (q (w 0x26ce29d8526842b 0xcba4dac1a302e9 0x68c0b649b782f2 0x21be43786669373) (w 0x57c43cc8790521 0x105c43981629377 0x26fe4d1815e937b 0x3b443ac87502bd))) (q (q (w 0x270e1dd84b69383 0x16d232bc6570689 0x211c2d7485d90ba 0x19dc33349c58962) (w 0x5dc0d381128ccf 0x192c4ca411382e6 0x193431849958cf2 0x108c01784268c63)) (q (w 0x2726152833c938f 0x272e4e383670845 0x57a4e6c4490985 0x199420b49cf81da) (w 0x7cc27f49d18ce6 0x1946328834493a7 0x13f427f803106c9 0x275e28785a293ab)))) (q (q (q (w 0x27661c4849308e5 0x25c232ac6550689 0x1a942ca49db835a 0x277e1e7855e93bb) (w 0xd124f0c4491395 0x3b414849439286 0x26564ca84b293c7 0xcda4f2c80d065d)) (q (w 0x100c26449e785fe 0x141c2ca49e9898e 0x27b6287855a93d7 0xa724f7c07702c1) (w 0x169a4f8c29f005a 0x84401149f38592 0x8460e382708047 0x160a138c4e10b01))) (q (q (w 0x71c137458189c2 0x7f60e181fc84df 0x9b22bfc4e10afd 0x137c2a1426d838e) (w 0x147626e851c8a87 0x13422c1c58d10f9 0x138449c44d18392 0x24e62c289d690fb)) (q (w 0x27324ebc4a513b5 0x6f410e49cd8946 0x143626a850c843b 0x14ca2bbc4d90aed) (w 0xd041f1453389ae 0x7ae0dd81ea87c7 0x133a0f4c1bb03d1 0x3d41f344cf8382))))) (q (q (q (q (w 0x25a6044896887cf 0x1f4233ac6750ecd 0x174c00047679276 0x17562ea80008ba7) (w 0x22e7c5cf0001 0x18240e840018ba2 0x182630581d08ba3 0x742305c60d03a1)) (q (w 0x189c13d41d18c1e 0xd16329834484f7 0x17e22a5c68f0a95 0x1ad413d45f98d6a) (w 0x17c635385f084f7 0x17ca2f5c6910bd5 0x19dc2fd45f38cee 0x17b632685ec8bf7))) (q (q (w 0x19ea2fac64d0be9 0x1ab4309460d8d5a 0x173e35785ce8c1f 0x185a304c6af0c11) (w 0x1a7c00046138d3e 0x182e34f860a8003 0x179230bc69f0ca1 0x1a341a245e58d1a)) (q (w 0x174e33685d2868b 0x187a313c66d0ca9 0x18fc2ea461f8c7e 0x70e0e1800e8bab) (w 0x3a0ebc1d7001d 0x71400741c98392 0x71e0e3800e838b 0x3a0eac1d5001d)))) (q (q (q (w 0x1c8c007463f8e96 0x19463ad800e8c9b 0x3a329c75f001d 0x1d8c00746558e0a) (w 0x3e363800e8cdb 0x792003c00703c9 0x340f2400b8016 0x134c1a184ce801b)) (q (w 0x133e18c884283cb 0x269a269c17b131d 0x61c4d546778316 0x2c00381c68cf7) (w 0x1a3e182832e8d1b 0x1426284850b1089 0x142e2cc8877082d 0x58c07580e50ba9))) (q (q (w 0xc4618885d68d23 0x1a7e199880d0b35 0x279a353c25b1039 0x38428546ad854a) (w 0x1abe2c285c88a17 0x150a35ac2611375 0x38420b46c78482 0x1c8e01481c28e0b)) (q (w 0x1722285c2b10a15 0x189c344474b8b1a 0x1a0c28646898a66 0x20c0ba46838c12) (w 0xa442b185988107 0x1d7e0c189848eb7 0x1d8e300880b1299 0xcea406c30710d5)))))) (q (q (q (q (q (w 0x15e42df481d862e 0x21de28789d49087 0x171249dc5390ab9 0xa2c138498f8516) (w 0x26ae29b855e934f 0x269e2df89a70b89 0x14324edc4ab0b91 0x3ec213420d841a)) (q (w 0x100c4bc49e78956 0xcba4fac9a712f3 0x14ca4fbc2bb033e 0xdf42ae46878d0e) (w 0x7cc15049f98abe 0x1654106859893f7 0x27f629a89a6841b 0x123e30b866b091d))) (q (q (w 0x159c2b280b707c5 0x14dc1c48526816f 0x19ae25385c88c2f 0x211c25949ff8b16) (w 0x12ca501c5b31403 0x2da502c32f10ae 0xe3423c49439286 0x282629084fc940f)) (q (w 0x13fa505c61903d5 0x12ca1bbc50506ee 0xd8c21449d193a2 0x9fc1374a0d8b16) (w 0x284617e82fb141f 0x284e1bd83811079 0x285623c80c707d9 0xd34249838913b2)))) (q (q (q (w 0x23d426349d98942 0xc5c11182fa942f 0x285c22084c49433 0x14442b04a1b8946) (w 0x287e25486ae943b 0x1b1a510c4a90b91 0x1b1e293852f074e 0x16cc152856d1335)) (q (w 0x19c4325888b065e 0x265c1da84b50cf2 0x182c30d821c9447 0x288e2878a22944b) (w 0x16d2513c2c9066d 0x28ae25a8a29908e 0x842516c489061a 0x28be15182a104fa))) (q (q (w 0x10b42d34a3183f6 0x113422183509467 0x13f41ba89d4946b 0x117c22b8350946f) (w 0x28ee16d833c9473 0x1ffe20183a10ffd 0x28f61a4851912bd 0x11ca51fc5370ab5)) (q (w 0x23742e24a15942a 0xc1c1974a418a7a 0x291618383309487 0x170a4d9c3891365) (w 0x9ba18dc57b0636 0x291e17b82fb018a 0x29260c380df1331 0xdf61a4837d12bd))))) (q (q (q (q (w 0x169a4afc50709f9 0x292e2e3857d0586 0x1572526c28b0b01 0x294629a8a4f8a36) (w 0x28fa529c02f12f5 0xed42af4a3f91ea 0x295e1838a2294ab 0x12da52cc0dd02bd)) (q (w 0xb3c2d34a5b90aa 0x297e2a085c094bb 0xd42530c3fd1429 0x18243114a638a6e) (w 0x10041a84a6584b2 0x29a629e85c094cf 0x1c12535c5390abd 0x210c1a84705886a))) (q (q (w 0x4bc34848439106 0x15b42d54a6d82c2 0xd4429d89a694df 0x166c2aa833294e3) (w 0x29ce35284b28aab 0x58a53ac5630521 0x25e41a84a7781da 0x19e24bcc5351426)) (q (w 0xd342304807900e 0x144c2ae4a79868e 0x29f621984b694f7 0x12da53fc3e908ed) (w 0x14fc4d349dd93ba 0xb742d449a7869a 0x21aa540c5850a2e 0x40c0b84a838ade)))) (q (q (q (w 0x29c624d8a70950b 0x156a543c0dd1325 0x156e29f85bf0b3a 0x19c2514ca290965) (w 0x16022ecc4b30bb2 0x16242e44581880a 0x2a2e2448a029513 0x2a3624481971405)) (q (w 0x5d2500ca010b5d 0x30c0e14a8f81f2 0x201c25b4a91805a 0x26562448994900f) (w 0x1df2549c5470edd 0x89c17e4a958576 0x2a6602f81c4952f 0x92254dc30d0b69))) (q (q (w 0x21745224a9d8436 0x8ae11582fc90bb 0x281254fc56f0ef9 0x1752550c43f0576) (w 0xcba551c1370272 0xcba552c2b5061e 0x227a159c3010566 0x9fc17e489f8b8e)) (q (w 0x15243b74aa785f6 0x2c3a04aa98ef2 0x1592555c777001a 0x15843bd4aad8ade) (w 0xdec1c08aaf8a8e 0x1c5554ab18ede 0x2ad60c087069567 0x15942ca84cd12bd)))))))) (q (q (q (q (q (q (q (w 0x15244cb877892bf 0x148c4b34ab78ede 0x11ec2af85670ed2 0x1a4409581e50272) (w 0x223c32b81610c1a 0x12dc24283bb075e 0x181c35e88550966 0x165435586a10d52)) (q (w 0x100c1fe85610a0e 0x1df4230856f07de 0x1c942a48ab5156e 0x12a43b787730ee2) (w 0x1cfc3b684a1094e 0xfbe558842d0eea 0x1dfc306c5350abd 0x267c2ca43ef87de))) (q (q (w 0x1dba35bc6b71016 0x13cc123496780ee 0xff423985230b92 0x14dc2d7835108fe) (w 0x1a8c445855f0a62 0x10b43bb856f0b2a 0x141c2a487791562 0x25e444189a68b5f)) (q (w 0xfbc2d78560933f 0x2ac42c9899f0efe 0x1de4357877d0eee 0xfbe1f7876f0a92) (w 0xfbc2d7ca930ef5 0x267e042824a87df 0x11cc50a841d0b91 0x1ddc3ff834d083b)))) (q (q (q (w 0x118255bc3ef0736 0x2adc2ae850f094e 0x2ac41a683a30796 0x1dec2a4877907de) (w 0x12243834ab78a8e 0x1aa442a84b11573 0x1574283856f0b2a 0x2aee2a3877b076a)) (q (w 0x1de455d85591411 0x15662a3877b0a92 0x14c42b78ab91389 0x15661da85590a5a) (w 0x6343b48ab914ad 0x21c3b582f70e4a 0x924169828304fa 0x7e429c85211556))) (q (q (w 0x13f4281855d03e2 0x15643be850f1336 0x24ac3b983d90efe 0x1ffc21685c7097a) (w 0x1dec2a4877907de 0x2adc1a884050a8e 0x1daa2acc7771562 0x166415282bb067a)) (q (w 0xfbc3ff8472938b 0x2ac455b835107fa 0x28b22acc5590eee 0x51c38387690302) (w 0x7e404387410e4a 0x147c29185010492 0x147e1c6855d0a62 0x181c3928ab502c1))))) (q (q (q (q (w 0x92c355806d010e 0x147c28384f30b2a 0x1724357877d0ade 0x15243bc84770256) (w 0x27aa28fc5470ef6 0x148c3be855d0ade 0x1b4374824908ae 0x27ae2168161130a)) (q (w 0x28261d8815d1331 0x115c3be856f12bd 0xecc06f84130dd2 0x202c4f58a0902c6) (w 0x19cc30386590d7a 0xe1c25b86790cde 0x1c9425387710b8e 0x1dcc1ec851f0952))) (q (q (w 0x1de4202892b0efe 0x15642a3877b0a92 0x2ac455b835107fa 0xfbc1da87770ffe) (w 0x12a43928ab5085a 0x10b43b983d90a3e 0x1dfc2ac83fd076a 0x10142a3877b1256)) (q (w 0x1ffc5588ab706a2 0x92a209c77707de 0x1d0428fc1f90116 0x202c4e2495f827e) (w 0x257c392875f0c02 0x1ba4364812b0ade 0xf5c23b877d0ee2 0x114c4ac899d0982)))) (q (q (q (w 0x24ac3bf84130942 0xfbc3ff842d071a 0x151c3bd85490ef2 0x2adc1a883fd080a) (w 0xfbe2ac87771562 0xbea209c2290491 0xfbc3b744c1844e 0x4fc078817687df)) (q (w 0x1d7e13f85c28ab3 0x254a444c8891025 0x37c46049538806 0x114c51f895c9183) (w 0x2716287882c92bf 0x151c3bd85490ef2 0xac49349eb8ede 0x27ac51a892786ca))) (q (q (w 0x27ae1f78ab10eee 0x249a504caaf0edd 0x166415d86e9089e 0x1df41f7842d0ade) (w 0x1a943bb8ab113d6 0x24ac3bf842d1026 0x1ddc1a88403080a 0xed43b785470ef6)) (q (w 0x5e419d46a59562 0x16c425b82ff147f 0x1a8c354888b10aa 0x12dc42385b094af) (w 0xcf419b817905fe 0x14c452b8599054a 0x15bc352876b0aba 0x1dfc4f5877d085a)))))) (q (q (q (q (q (w 0xd4420184051256 0x2ac450483b50eee 0x1a963b785470ef6 0x275252bc1f109fd) (w 0x13ec27c85c9083e 0x1a9439280870496 0xfbc5588a0907b2 0x12b43b785490ef2)) (q (w 0x25ec20f85c889f3 0x1a961838a8289f7 0x13d4125802b09f5 0x1de41f784f909e2) (w 0x1dea278c76f0a92 0x107227cc5471356 0x13e43bb87ff0736 0xfbc2568a79083e))) (q (q (w 0x1dbc4f584f1069a 0x107e55b876e883b 0x1ddc20f8959124d 0x10743b983ef1562) (w 0x50409e874087df 0x107e3bb8ab2883b 0xce2278c2d70679 0x162c44344f985a2)) (q (w 0x24bc3be44fb8b0a 0x7f2493c43f086a 0x6a419e492f8426 0x28260f8824693d7) (w 0x29e618b8315083d 0x2aae17d80c505ed 0x2abe16882d7083d 0x1c02558c40104e1)))) (q (q (q (w 0x220c23b4ab3832e 0x2ade1308566956b 0x10a62118a910851 0x141428381e71215) (w 0x7644694ab989fa 0x159647e85649577 0x11da55ec39b07b1 0xcc255fc3510806)) (q (w 0x9fc19349119222 0x2b0e08587569583 0x22c2562c0c1038d 0xfac4a848b1820a) (w 0x2b261128a10958f 0xa8255fc983157d 0x70c1264acb83ee 0x9841474acd838a))) (q (q (w 0x2b46475833a959f 0x2b4e18281950661 0xbaa484c1431211 0x4140b848ab9156) (w 0x98417e878495ab 0x4143734ad784b6 0x50c0b94ad98de6 0x14ae47c852a95b7)) (q (w 0x150a2ddc5bb1499 0xac2824a4d8486 0xd8455f4add8052 0x5da1b0c42b084e) (w 0x213a55fc13f0186 0xfb256fc1090206 0xfb623e847907fe 0xa8414e81091589))))) (q (q (q (q (w 0x23b647685b095c3 0x298a571c50f09fd 0x9fc1084a6391b6 0x18c03288f695cb) (w 0x14a41cf852e80c7 0x1cb4098870e80cb 0x4c438d439f8f0a 0x12ca573c7910e72)) (q (w 0x14e42944ae98912 0x2bb6076899295d7 0x1942948a4d05f5 0x2c0038744949b) (w 0x22c0ba4aef8f1a 0x225a579c0f715e3 0x70c1234897827e 0x2c0038af5838a))) (q (q (w 0x91c02c872295ef 0x3457747238492 0x2be6555872295df 0xbea57bc00d15ed) (w 0x2bee10f8af995f2 0x1cd4003800b0c99 0x9c257ec735001a 0x2bfe2e285c10812)) (q (w 0x1d22476c8ed0b2d 0x1e7c003800b001a 0x2c0e04587489603 0x2c16044808b03ad) (w 0x1662581c0891605 0xddc1b24a7394e6 0x17762ee86a886ef 0x91a354c28305ed)))) (q (q (q (w 0x68c0414b07841e 0x25064a082709613 0x14a2585c5411575 0x1aa2586c2210a7a) (w 0x25042bf46a984fa 0xf041e487c08aff 0x50409e87569283 0x14e44694b0f8f12)) (q (w 0x7d45174b1183c2 0x2c5629a855c9627 0x91c045820f03f9 0x4f456a4b178492) (w 0x2240074ad58956 0x5da58cc08b010e 0x2c760858b1b8116 0x2c7e1e084890971))) (q (q (w 0xa8a590c10d1145 0x12da591c58f03ea 0x15bc3704b258782 0x183e3078680964f) (w 0x28c05383a500d5 0x49c203811e874b 0x14ba01fc0f7007e 0x13744ea4407844e)) (q (w 0x2c1a340c4db0696 0xb6419e4b29844e 0x11fc21684c49657 0x7e41254b2d8b32) (w 0x2bf40f7899e965f 0x7be10f8225038a 0x91c04280810385 0xd420f7c1ef0492))))))) (q (q (q (q (q (q (w 0x92a598c3cd07a6 0x2b14599c027005a 0x171c150829d166b 0x2ce61108aea966f) (w 0xd341ec4b3b91f2 0x2cfe1df84b4967b 0x28725a0c319066d 0x24aa50ec34911ea)) (q (w 0x17124c7c535131e 0x143c2ae4b439106 0x2d1e2a089f8968b 0x2bac5a4c4ef048d) (w 0x2d0c5a5c55d047a 0x16fc47a85791576 0x1cd42a08b470936 0x2af41d08a408af3))) (q (q (w 0x15e65a3857907b2 0x2ad4030c0610291 0x162c25383e708e6 0x10cc21f872f0dca) (w 0x1574469850713ba 0x10042b6873b0e6a 0x66442184970b7e 0xf5c1e7873106a2)) (q (w 0xc8438087290af2 0xed45a38b43063a 0x15e62a081d90e6a 0x130a520c51b0ac1) (w 0x14d42e04b4791ea 0x15ec2d58283169b 0x1cd4441892a969f 0x2bf42bd8b4f0a32)))) (q (q (q (w 0x16744954b4f94a2 0xd4429f855e8b3b 0x14642ce87ff0806 0x167658a8b4f0e6a) (w 0x27823ffc3d506a1 0x10e428549e18946 0x14dc28883508a17 0x15e62bc855e969f)) (q (w 0x2d463c984390dd5 0x2d4e3be84390dd1 0x1bd25aac08707b5 0x1f725abc4330872) (w 0x2d5e5ab86fd086a 0x2d663e3843f0de5 0xf6a5adc2c50679 0x70a5aec349069a))) (q (q (w 0x1f425afc13f0286 0x1eda5abcb5716b2 0xa725acc6f1086a 0x228c4274b618502) (w 0x214e42985b096c7 0xe2e249838b08e9 0x84202dc05b048d 0x846150829d0182)) (q (w 0x90c12381f711a5 0x12223ac1d9047a 0x8a44174b6586fe 0x16e02d824a96cf) (w 0x2da61a3899d10b5 0x16a42d2840514c5 0x2dae109824a94c7 0x234252cc17b14b1))))) (q (q (q (q (w 0x11fc23b48d18112 0x2dbe4ac84c896db 0x2166182819910b1 0x1712223c44712a5) (w 0xd3423149538646 0x136c2684b71868e 0x16ee20485ba89a3 0x2aba56fc10d15bd)) (q (w 0x6bc2784aaf858e 0x13ee2c684fa96e7 0x22c22acc4a90ab1 0x3434648b18956) (w 0x2afe2548abe8d1b 0x2c224f9c58913e5 0x12a444b4b0981ee 0x2c2e0f08b0a912f))) (q (q (w 0xe2a5bac2210491 0x43c591438b8942 0x28f61a58a3c9647 0x27825a7c4df169d) (w 0x10d452449e18b0e 0x2c460ec8b109493 0x142201fc1db007d 0x63c58f450989aa)) (q (w 0x2aee0f08aba963f 0xfa564c0091591 0x67c550403f800a 0x256e251895a9543) (w 0x1f21b0c4a706c1 0x23e203ec0010bd2 0x60438f45e989ee 0x1e345774b778fbe)))) (q (q (q (w 0xc00281488f1b 0xc427a892e8293 0xafc18f83368063 0x1f141e086e089eb) (w 0x1b041e0870e95df 0x2dee15f833696f3 0x40c4c34b7d95ee 0x137426f855c96ff)) (q (w 0x1f141ad87f49703 0x8f44328aba9707 0x7b44694b858486 0x2b9414d4b8783ee) (w 0x1c2a572c005004e 0x17c3914b898326 0x251e25289469717 0x5b25bfcb7f0019))) (q (q (w 0x5b6044824900be 0x5c25c6c31f15f9 0x33c4224b8f81f2 0x26e03a809a819f) (w 0x211657081f50385 0x1ee25c8c28b0b49 0xa7a1e1c6d50786 0x2e4e2c485a50502)) (q (w 0x150a565c58d1595 0x19b25cac52900ca 0x1fac003800b001a 0xdde1bb8504972f) (w 0x2be25ccc56f0fa5 0x15042bc4b9b844e 0x2e76013808c8af3 0x1aa5cfc221048d)))))) (q (q (q (q (q (w 0x16404643a98752 0xc5c18a8af69743 0x2e96290855c9747 0x2e9e2a0857f14bd) (w 0x1c005800d0391 0x9943464ba989b6 0x2eb600681c29757 0x1dc25d7c56f0ff1)) (q (w 0x4b42ea4bb196a6 0x5e419e412d825e 0x2ed60cc87291767 0x109c215837512ad) (w 0x291e3548a468857 0x9325dbc3c91021 0x7dc14e4bb983ea 0x1cc25dec58d1777))) (q (q (w 0x28225dfc4890942 0xb5c3724bc1904e 0x2bf43808193176a 0x1cda5dac317062a) (w 0x2f0639c8bc10a8a 0x28aa5e1c2131149 0x15742b08531076a 0xb9c5da8bc11786)) (q (w 0xc5c18a8afd05fe 0xc6439e87310912 0x51c3914a2b8e02 0x266c2c085a8976b) (w 0x160616c85850a2e 0x22e25e0c2271411 0x3844854bc385ae 0x159a485c2b10872)))) (q (q (q (w 0xb345d4485390a6 0x129c1b24bc58586 0x10440858ad8978f 0x2f262a386f095b3) (w 0x1bdc005800d0dcd 0x170a37bc6f7000e 0x7b415049919322 0x2aaa5e5c5c70596)) (q (w 0x1c0e24bcd843e 0x1c3a74bcf801a 0x2f463de800d0016 0x91a5e9c2670539) (w 0x7144924bd5838a 0x2f5e18f83211752 0xc8418f8b81000d 0x2e040054bd9866e))) (q (q (w 0xcdc190831f17ae 0x2e040064bd797b2 0xcdc18f832117ae 0x150457b4bd794a2) (w 0x2f5c16c82d309be 0x2f6e5c08af697b3 0x2f765eb82d905a6 0x2f7e0f3821b048d)) (q (w 0x2f5c2ae859f14bd 0x297e5ec8bdd0642 0x2f5e07680dd0de5 0x2c00680070ead) (w 0x19540cb800e97b3 0x65c0c986be97bb 0x1c9c06f878697c3 0x37c3b84be38dd6))))) (q (q (q (q (w 0x1b525f2cbd70dd2 0x3a5f3c183030e 0x10fc2584be98016 0x2f663eb8bd897d7) (w 0x2c00680070ca1 0x203c52c4bed8fc6 0x2fbe0768292901f 0xcea5f8c13114b1)) (q (w 0x3b443d4bf38352 0xab40c2832e97eb 0xbac02a821c97ef 0x9dc0e84bf985d2) (w 0x2eea13bc4d90406 0xa9c0f44bbb8b8e 0x154419682030c16 0x187c309868b0a66))) (q (q (w 0x8cc1cb821d0c36 0xbac17485b300aa 0x135c32585df0d62 0x159c429869b0d7a) (w 0x28ca0f4c1bb060e 0xcb62d984b30ada 0x14ce27084dd0b45 0x184e17b8297048d)) (q (w 0x92230dc05b15c1 0x2f9435a468b810e 0x120431346b58ee2 0x2b862b785b09467) (w 0x195a188c30f0621 0x14ba5fdc4850902 0x10f44e14bfd871a 0x28ce2428a329387)))) (q (q (q (w 0x7ee0fd80fd0541 0x745fc81cd03d5 0x21a44868261159e 0x740f54bff8c66) (w 0x2ade5cc8ab69803 0x842601c08702e5 0x2b741bb4bd397a6 0x3016244871095bb)) (q (w 0x10f424286bd1285 0x2a0c47386410876 0x4e42e54943865e 0x266e287899a980f) (w 0xed42ab89ab0f9d 0x169c2168a391026 0x63441c833110fe 0x1bcc31d88550f96))) (q (q (w 0xba4319864117ee 0x26ae3b8879b060e 0x21fc5cc8b2d11c5 0x169a596c5ad0fa2) (w 0x1abc4674c0988ba 0x20e4606c87f1817 0x1a1a607c5c70f36 0x1544242860b8c16)) (q (w 0x15b42d885b30472 0x190435889ab0662 0x18cc15282ab054e 0x63413082e91072) (w 0xc1c3b887510f92 0x2cb2343c21b0f36 0x26ae3cd887f136e 0x1a1c3e384a10b91))))))))) (q (q (q (q (q (q (q (q (w 0x16144d546878e5e 0x171c3cd8307119e 0x26ac60787c69357 0x18cc40586410d62) (w 0x1a1c13082e90c6e 0x1cbc3cd83070ee2 0xf5c2af46878436 0x1a1e34387869357)) (q (w 0x19fa4dbc3d70ac1 0x2adc00e81e51546 0x1af4414890d05d6 0x1d443d588690c66) (w 0x2cb613083070b5a 0xdc41cb85510d11 0x238c2d8823907ea 0x1ac441585990b2e))) (q (q (w 0x2e6459686410d42 0x1f243d587d110fe 0x1dc43cd83070b5a 0xf8e1f1856a8aa3) (w 0x13fc55184cd0cc2 0xbac0f3801d01c6 0x18cc35e828f121a 0xcbc240864110d2)) (q (w 0x984183818d1446 0x18c45674a238a1e 0x13342b381e90d36 0x24e451e856d13aa) (w 0x143c51187c712be 0x16b43a887cb0f56 0x2ffa0f4c4e304c2 0x1542e986190c3a)))) (q (q (q (w 0x2cb62a387b69447 0x233c0f48bff8f9e 0x14dc1c4852c83d3 0x143c2d48a39181f) (w 0xab43798bff0f96 0x138c2a881e9054a 0x1cbc3b8879b119e 0x138c2c2855083d3)) (q (w 0x7a639781e9119e 0x7a22a8c12b08f5 0x1c420f4c7870d0e 0x74511468782fe) (w 0x2b3c17582e90166 0x19044348633121a 0x21fa511c261065e 0x1d443d58a23143e))) (q (q (w 0x138c3cd83070ee2 0x7ac307850c943f 0x2b3c1008371003a 0x20ac2cb8599121a) (w 0x183e32186a30c56 0x16c410d84cd1239 0x1a5444582e9156e 0x1edc2a3860f0c6a)) (q (w 0x16b42e4890311fe 0x183e2718261060e 0x79c31b85db159d 0x21c10d824b05d2) (w 0x1f1c0d086d30d16 0x984183860f094a 0x16a44e28a388c1f 0x1edc2a387cf116e))))) (q (q (q (q (w 0x21fc15685850de6 0x138c50f860f054a 0x1e6c3b887cb119e 0x18e03180988c1f) (w 0x1b4c351c1950e21 0x17c427482b810e 0x287e0f38294923b 0x7a60f4860f0f0d)) (q (w 0x2fc1248b331239 0x1edc2a48a228c1f 0x2a7248ec7510f56 0x288e0b082ed00da) (w 0x1c4254ec06d0495 0x83c3a94ab78262 0x304e0f382469823 0x176c1768bdf0525))) (q (q (w 0x30562ff86010c6a 0x288e30385df1445 0x23aa60bc30d0e21 0x306619d833d126e) (w 0x306e5f2806d0366 0x176c1748bdf1109 0x30762ff86010c6a 0x92c10d81e7120d)) (q (w 0x20cc03689078492 0x1dc43798be5183a 0xe4c05680d0983b 0x57c1b685730aea) (w 0x12cc2d985b502ae 0x1aec2fd8605096a 0xbac511863b0cf2 0x45438881310912)))) (q (q (q (w 0x98460e87c90f56 0x306c0b040d18ee2 0xbac31d860502be 0x16b406887c7156e) (w 0x305c3c3877104c2 0x304a068c72f0f0e 0xa94475828f047a 0x7a21c9c33b067a)) (q (w 0x60438840d181a2 0x59642f81648ae7 0x4c4456457585da 0x1e1c2d687110726) (w 0x1dc4130833b05fe 0x3440bc872f0f0e 0x2d5c5db40d183d2 0x8843a943938f8e))) (q (q (w 0x90c5a28b16915b 0x1f3c3a988ad05c6 0x240c47f84b8915b 0x1edc2e485490782) (w 0x45c567416b82d6 0x18dc42a85db0966 0x86c0f382e90c76 0x5ac124824b120e)) (q (w 0x1c443798489061a 0x6a40d287c70da6 0x45e13085ad035a 0x22c0448897109d) (w 0xd920b5c5ad1832 0x1584290850106e6 0x83c583821714f6 0x233c2a387cf115a)))))) (q (q (q (q (q (w 0x3042456c08b0f6e 0x5ac456824b126e 0x5ae19d833d12d6 0x7a43b88787022e) (w 0x5ac0f4411781a2 0x34608b817901a2 0x1f3a08bc0870da5 0x21b45fb416b8a8e)) (q (w 0x1dc43798be5055a 0x21b607485ca83d3 0x2b400b836d0c9d 0x16cc1ca804f07f6) (w 0x5840af84b3096a 0x2154358815902ae 0x18ec31985fb0c0a 0xc34098848905d6))) (q (q (w 0x9fc13e8336802f 0x55e2898b14815b 0xdb61c2837f0ac1 0x24ba1cac9f91105) (w 0x2c543e743fb8052 0x7c410987cd0a8a 0x23fe1d1899c8427 0x240a1f9c3f30aed)) (q (w 0x14d45a245778a8a 0x288e51c85a8920f 0x204c29f85570f9d 0x169c3e3842d1472) (w 0x16fc60585c71812 0x14fe06887d30f96 0x1d4c11e82410b89 0x84c124853f0af6)))) (q (q (q (w 0x84e06887d30496 0x84a29fc5410ea5 0x584152887f00da 0x190442a832f0662) (w 0xbac31d86050c66 0xc14098877104c2 0x1cbc3c3879b0e22 0x2c5e18287108427)) (q (w 0x2ede3b882610f0d 0x11da0f4c1e90e5d 0x2c5c0f44c098942 0x2edc3cd87870426) (w 0x84e09888f083d3 0x38c074804f0b95 0x174409889a902c2 0x17ec3028159046e))) (q (q (w 0xaac15382eb0c76 0x1f243d58331065e 0x11fc3cd87710ea2 0x1cbc38882130262) (w 0x2edc0f4879b162e 0x1e6c39786870f0e 0x285c22984c4809f 0x5d4307817282b3)) (q (w 0x1dc4606891c83d3 0x1e1c388879b060a 0x131c22a8b308427 0x2f7c1744237898a) (w 0x18cc1308453959e 0xcbc2fdc64110d2 0x1bcc11b87c68c1f 0x1a8c0c881990da6))))) (q (q (q (q (w 0x1e6c3e5821302f2 0x21fc30742138e22 0x1e6c0cc83050ee2 0x1a1c48388ce8d0f) (w 0x1e1c38880d10fa6 0x13c10984a50f8e 0x84e3db85470f9e 0x1a1e33c85df115d)) (q (w 0x1eda3a8c7cb0729 0xcbc3248855167e 0x1722478c79b10fe 0x22ba2bbc5930aee) (w 0x1d42483c6410c66 0x23c448ec7cf0a6a 0x3443e987c70332 0x1c44182821308fe))) (q (q (w 0x1f4c24a879b0f0e 0x2472478c21301a2 0x84c06887d30aee 0x241c198421391e2) (w 0x13c25482128aef 0xce40d986f2809f 0x2c52109c2a50562 0x15b42e14339842e)) (q (w 0x23c619c87cf0726 0xcdc15282d10d69 0x27c4904907863e 0x157c2398b6b0736) (w 0x24ac2dc8ab10aba 0xc843a98339067a 0x1c44098890717fe 0x1f4c02787c70ae6)))) (q (q (q (w 0x14fa48ec78701a2 0x14f43a9453f8672 0x1bcc5ab880e962f 0x17142b68b1705ae) (w 0x241c3e887710b86 0x1f1c2b987110262 0xa943c380d10fa6 0x165a407c04f066e)) (q (w 0x247440745dd8bba 0xcdc14385c2920f 0x24ac3e9491d863e 0x29544084bb781a2) (w 0x2d5c5db856d0b72 0xcf40bc81a50ece 0x1d4c3e887c70672 0x1f4c027891d0642))) (q (q (w 0x16425dbc77101a2 0x2ac42df85231412 0x1d4c095847908ee 0x1a1c4be4bdf8b92) (w 0x6a40d286d316ae 0xb5c45646878f8e 0x2f7c343833d03d2 0xc843a982ff0ee2)) (q (w 0x69427841e98f9e 0x1e1c5db81e88d0f 0x1d4c34386f30326 0x241c397891d0642) (w 0x13c06887d30e22 0x23c417141e98f8e 0x5e40d287670da6 0x7a419d833717e6))))))) (q (q (q (q (q (q (w 0x1dc4483872f123a 0x1f4402780d10fa6 0x1e1c09886b483d3 0x1bcc158871102f6) (w 0xc7c19087531786 0x13c0f480d10fa6 0x22b639787710fa2 0x1dc43e882130d69)) (q (w 0x1c4409881b302f2 0x7a402788ad0676 0x92a109c7870e5e 0x83c19c897316aa) (w 0x131c19087531786 0x25ac19e833b12ee 0x1f4c0f48213035a 0x2ffa0f4c04f01a2))) (q (q (w 0x3443e985bd0ea2 0x2fc4388421383d2 0x2d5c25986790c0e 0x1f1c23f87710de6) (w 0x15044fc8b428d6b 0x2c5c57f48ad8f96 0xcdc35a82d105ae 0x1f4c3c385730426)) (q (w 0x1f1c0f4804f01a2 0x141c2ae8bfe8427 0x12cc339880b0b36 0x1bcc5ab82b10326) (w 0x16f43a987110d0e 0x1f1c23f831f0642 0x2c545ff48f18fa2 0x19cc405859b0a0e)))) (q (q (q (w 0x6943b38b570966 0x1cbc478833b02f2 0x1f4c3b887c70426 0x11fc3e8804f01a2) (w 0x1f4c0f4849503d2 0x29ec46741e981a2 0x1d4c49585b90427 0x1edc0b58321063e)) (q (w 0x344027880f0fa6 0x1edc5db816a8b73 0x1f3a407c5b90e5e 0x15b429f86d30726) (w 0x2fcc0bc81a50ece 0xcec19b85c30b8a 0x16e4397891d101e 0x1f4c02787d10ee2))) (q (q (w 0x30545f8439381a2 0x2f0c3798be50562 0xc7c19087530e22 0x5aa2dcc77105fe) (w 0x170c2e282870a7e 0x1edc55b85b9066e 0x1e1c1c984a50e5e 0x1f4402780d10fa6)) (q (w 0x181c4f7416b83d2 0xf2425a86790f6e 0xcf40d786d30727 0x1d4c3a882d70f9e) (w 0x11fc18f83210b7a 0x1e1c38881310ae6 0x22b41c987ce8793 0xb4416b86d30ea6))))) (q (q (q (q (w 0xf2419d8337035e 0x15cc35a87110262 0x1f4c027816b08fe 0xe4e3e3878701a2) (w 0x1d4c2a382130f9d 0x1edc18f83210b7a 0x1f3c2b68b4c8427 0x1bcc1e085470972)) (q (w 0x2fcc0bc81a50da6 0x1cbc3db82130676 0x1f443b887c70726 0x1f4c027816b08fe) (w 0x5ae0f484a101a2 0x1f4c0b58a5f17fd 0x24e2027c04f01a2 0x16c4409856d085a))) (q (q (w 0x2d142b08531076a 0x3463e687cf116e 0x1f3c45b8a631689 0x164c48187cd0f96) (w 0x236c1d3835082d7 0x4dc60341e98abe 0xe4e071886c8427 0x216a1d3c8191219)) (q (w 0x257426443c992ba 0x159c1f9856a8973 0x159a1f9c69d03ca 0x19f40e881e50ae2) (w 0x11c6238852e8ae3 0x131a1f9c67f07e5 0x1cba2b9c1ab07ae 0x100c0f445b997ca)))) (q (q (q (w 0x1a7621684c283d3 0x131c26288ff13e9 0x126c26246b5892a 0x5e44158a8e8ea3) (w 0x13940f247678de6 0x202c51985970cfa 0x2a0c4a18645087a 0x13960c6832f11ce)) (q (w 0x1f1c550876711cd 0x30140278787060e 0x66438847678f8e 0x1cbc25487668ee3) (w 0x1e1c3e3830709ca 0x1f4c5cc87ab0f92 0x1d2c46744e58fa2 0x14c44294767809e))) (q (q (w 0xddc11484cd0a5a 0x3f412d8ac5071a 0x233c0fb8acb1776 0xc1c02787670b8e) (w 0xaec3798b990f0e 0x1f4c3e884e5054a 0xb0c166875289cb 0xf3e1e787fe8ecf)) (q (w 0x3443e4c4e3119d 0x190c324888b10aa 0x3462a683070f8e 0xcbc15287c902d5) (w 0x1e1c3e9830701a2 0x1a12068c54d09ca 0x2af4295416b9466 0x1a2c5a2855f13f2)))))) (q (q (q (q (q (w 0x2112295c2210a72 0x1d4c5bf8b050826 0x14ac3b3861b03da 0x13c27285890f96) (w 0x3465ff80d10e5e 0x2b2c14e805b1669 0x3443cd44e583ee 0x3463e3879b0ee2)) (q (w 0xb2c3a98b85174d 0xe542df452b8582 0xed4408856d0b7f 0x14d42958b570abe) (w 0x1f4402787c70f96 0x2d9c59b452b854a 0x1f2c2e48535170e 0x233a295c52b009e))) (q (q (w 0x14ae027852b0b1a 0x186e14382830b81 0x1f3a3e4c05b166d 0x2642295c0d10a56) (w 0x192442a84b508fe 0xed43888305065e 0x14fc2ae855f0b3e 0x1e1c15282c30ece)) (q (w 0x185c421453f809e 0x13944fc88f90b3f 0x13c2c487cb0a6a 0x1f1c29587cf0a7e) (w 0x213a068c0d10f36 0x2cb4068452b81e6 0x14fe23f892a81a3 0x1d9e2c6821713a5)))) (q (q (q (w 0x24fa022c0450249 0xf542b047ff87aa 0x7d4125480f8a22 0x1f1c3b880d09057) (w 0x7b410840d18f36 0x9fc141829c8423 0x13c250874a908b 0x1572068c0d1119e)) (q (w 0x6c411b486d842e 0x22b6531855c846f 0xcba45bc56f0e3d 0xabc38348f1855e) (w 0x241e1e087c291ff 0x1f2248ec0770f85 0x171c411494383ea 0x2c0e182a29047))) (q (q (w 0x171c5d5800d000e 0x12d421989069323 0x17dc09d49d38966 0x90417d40018002) (w 0x20040b0413b8486 0x222c2e3832c8bef 0xcb62fe866f0bfe 0x298e19f83410835)) (q (w 0x2a3e03681e70495 0xaac55bc2510665 0x3b443c89ce95ff 0x2c5e28d88ac960b) (w 0x2cd603c807b0001 0x122459bc4a90e01 0x2dfe0f3882096ab 0x26625c2c2431689))))) (q (q (q (q (w 0x2e1e1aa84310776 0x287a5dbc9970f45 0x29da50fc6010bb6 0x10cc2594bdf80da) (w 0x12cc21986de980b 0x2de453e49d393a6 0x2bbc53e4c078e3a 0x274c60384890ff6)) (q (w 0xe161c2804893a7 0x250436883bf0db9 0x27542a487e2980f 0x136c1a584dd0f7a) (w 0x2c5e2e38b169817 0x118a606c5470fb5 0x169c2d284030702 0x304e10f82489823))) (q (q (w 0x2a564878a950dd1 0x253e487894f0dd9 0x10445f280e10dc9 0x27c62e389f0982b) (w 0x169a5e7c00b179d 0x305e2e3857b05aa 0x1fda60cc5410abd 0xb044c84c1b8a6a)) (q (w 0x26462e3829f0596 0x14a260ec87314ed 0xa7260fcba9179e 0x120c32b4c218386) (w 0x308e2ea8483890e 0x28124c8cbab1321 0x1672502c433055e 0x13542ca45798af2)))) (q (q (q (w 0x143c2d44c2589b2 0x30a616a8ba8984f 0x4ee09d82230a51 0x2fa2111c31117f5) (w 0x29da188c007001a 0xa043464be98bfa 0x146e28d85a89857 0x27ea610c1c71841)) (q (w 0x12a439649fb8596 0x2b762e38adc985b 0x1b02617c4a90e49 0x1932618c1990342) (w 0xb7428d4c3381e6 0x14dc4ef451b8b8e 0xabc219859a8a6f 0x100c205812093bf))) (q (q (w 0x23fe47f871c986b 0x30de3b782af0f85 0x195261cc2a70bad 0x30ee0058007001a) (w 0x2c003800d0ca5 0x18cc35888e2987b 0x22ae13088aa987f 0x1c2a620c8f91245)) (q (w 0x90c2ae4c438302 0x27ee2e389fa988b 0x2e9a623c1810e11 0x4c40b04c498642) (w 0x133e2678b409897 0x2d06190831f1751 0x31360c0818b0d81 0x13e2627cb770e79)))))))) (q (q (q (q (q (q (q (w 0x6bc19e44f9863e 0x313455986c298a3 0x31360c089a89567 0x1ee2629c5470ca5) (w 0x5f43894c0d981a 0x315e60885c298ab 0x31660c681870dd9 0x316e0c6819f0dc9)) (q (w 0x31760c381810dc5 0x317437281930e01 0x30f63f38c3c98bb 0x317e378843f0f85) (w 0x1afa630c43f0f25 0x317c1e086df087e 0xc42631c4b3096a 0x67436043118db2))) (q (q (w 0x30ea36ccbe10dc6 0x2fca5f0c6f70326 0x31843754c658642 0x12b42538b5698c3) (w 0x1bc41cf898498cf 0x31ae244871c98d3 0x31b638784890f89 0x1c6a637c4351649)) (q (w 0x1fea638c7f90912 0x10d437c4c6b98d6 0x31d62a38c3c98e7 0x1bc463bc1930e1d) (w 0x1bec0c9871a98f3 0x1c5a63ccc790a8e 0x2f865f086f70326 0x2eb2624c1df1891)))) (q (q (q (w 0x29a25d6c00b000e 0xc8429e857f0642 0xbc210897a94d3 0x25ee07989868843) (w 0x30ea4c3c31f0ded 0x10cc5464c3b8e2e 0x1c6436d87cd0ade 0x1b1c50a4a8d8fea)) (q (w 0x2de2363c34d0712 0x1f3a50acaef0912 0x2b6a63dc6fb086a 0x311419d4adb80fe) (w 0x2941bf804a988b 0x9141d4404b8146 0x91607d8ad88147 0x305213bc1bb04ed))) (q (q (w 0xd2c50e437f851a 0x15ce25285728753 0x29a250eca5f1891 0x12a456d4a6983be) (w 0x2b6e1618b9295b3 0x1602572c02915c9 0x2e04469458183b6 0xdf61a5837c91a7)) (q (w 0x1a225c9c1df174d 0x135c305468989ae 0xd862c583608c17 0x1ad200bc181002d) (w 0x2e0445646b58942 0x2136255884c915b 0x2da241fc58d107d 0x1634272434b8696))))) (q (q (q (q (w 0xdee1bd837c89cb 0x26520f4cb8103d1 0x77458b437d8332 0x1b1e30b86c6932b) (w 0x2c5e25b8a150965 0x14a417b84df0d19 0xd2459e42f791b2 0x42408181c491b3)) (q (w 0x1f3c5d789628207 0xbf259ec6fb0fee 0x9045e74b69838e 0x2e9e2a487b88483) (w 0x26a260ac4390d7d 0x27a42324c4981be 0x2d443c344658992 0x31f624888f493d3))) (q (q (w 0x1b920c1c1830d81 0x5ec38d49af935e 0xc545cb4c7f8e72 0x26742644c81862e) (w 0x26bc0bd81829907 0x131422a8a168307 0x321653187aa942f 0xdda643c2431729)) (q (w 0x1c005800d0386 0x322e24a84c69913 0x22925d3cba70fb1 0x9ac0e34c8d83da) (w 0xbde11382f6838f 0x1e1e3c384330f11 0x1ff43f885490f81 0x442648c74b191f)))) (q (q (q (w 0x312438d41118182 0x2bda649c6fb0e72 0xafc4698b810a72 0x1d2c648893d066e) (w 0x2e046468ba2992b 0x2a6a64bcc951922 0x1e143878c6d1116 0x2a3458b85490ce2)) (q (w 0x326e2a487c49933 0x2a365d38a8d1932 0x31ac5144c998a62 0x3262514c7dd0ff6) (w 0x5e42988a290352 0x16c424488b69933 0x230437c48b78b6a 0x12dc1d783ab0a92))) (q (q (w 0x1ae4303885518d2 0x230c46788b70d76 0x1ae62988179174e 0x1e540988b830cf5) (w 0x1f4c38f873d0dfe 0x28a464c86b90fbe 0xbfc0bc88d30a62 0xcd464b891316ae)) (q (w 0x23235ccc91192a 0x1ae245bc05b15ca 0x2a3451446b98e96 0x1d2c469853105fe) (w 0x195409885749453 0x364079864d0e8a 0xa6c10d806d15ca 0xbfc123824b00b6)))))) (q (q (q (q (q (w 0xdb61b680488aeb 0xdb409282990b91 0x28a4216857503ea 0x90c19280ad0512) (w 0x6bc0d2891311a6 0xcd464b874b0d72 0xa666488179192a 0x7d414b8ba105e9)) (q (w 0x2bdc10f82470492 0x6b449e833716f6 0xa6a14bcb81036a 0x91c02d82f1173a) (w 0xcd45d181ed11aa 0x2e040da81ad052e 0xa6e45b824a852f 0x1dc17ac5490db5))) (q (q (w 0xc9446b8160864b 0x233c4618c690a92 0xdb657086bb0c0e 0x1f145c180771181) (w 0x1f4c39e86e10dfe 0x1cec26987928aeb 0x1ae63e8871d0dfa 0x1f4c37f84390ae9)) (q (w 0x14c410d86b906da 0x924491808c86db 0x234c14d81f506da 0xcd43a5891311f2) (w 0x6d414b8c9505fe 0x324414c81b3035a 0x3154398429782f2 0x4a214ccab30daa)))) (q (q (q (w 0x2f6a094c4c916ca 0xcea14dcb5b12d6 0x324414d81e108ea 0x312439b4297852e) (w 0x1f343c786f90e32 0x1f3c6498790866b 0x1f7c21987d286db 0x1ae64b58c3c8aeb)) (q (w 0x1c4a45bcc7f0df5 0x76c1084a2982f6 0x2a3609882ea8423 0x151c3e24ae1861a) (w 0xb1c19e4b5b8ff2 0x124c1d48350858f 0x90c47543a98922 0x2dee2c785c896cb))) (q (q (w 0x326c3fa4297852e 0x2e861628210973b 0xc645348c8d05ed 0x2df217bc29711f2) (w 0x1b0a5edc93d1616 0x60c4d78701031e 0xbfc10d82e88307 0x120c03785d4935f)) (q (w 0x3236634872c98ab 0x1fdc3e784330fb5 0x1e1e3c387929927 0x325639b89a90e31) (w 0xe6c1ec81ad0119 0x183429389f9013e 0x235402d8ae50a6a 0x2f6c47c82c503da))))) (q (q (q (q (w 0x2e0427a8af70536 0xa5c17b8c8f1616 0x62c4be42978e96 0xe6e5af817285ef) (w 0x2e52040c0810825 0x41c45048d5838a 0x92411f804a9143 0x316462d8728847f)) (q (w 0x6760ce86cc95cb 0x2c0e58181a11631 0x5d258cc19f0dcd 0x2c0e0bc80f91606) (w 0x26d25afc10116c5 0x32451749b5810e 0x310c3944b638546 0x14ae080852a97b7))) (q (q (w 0x2742619c0f91865 0x11f423c83dd08fe 0x25bc0ce86ec93a3 0x5c20cec179171e) (w 0x1936373864d1866 0x1c2c07c81930dd9 0x2e3e02c817902ea 0x10cc068858f084d)) (q (w 0x2b7c4514c33885a 0x14ac37348a3827e 0x3e43714adf817e 0x316e1148bfc9887) (w 0xbf25afcb5f0dcd 0x155264bc22704d6 0x19e4339864b1016 0x155c2a9869e8aab)))) (q (q (q (w 0xb922aac555096e 0x30840e981d7022a 0x74e208858f16be 0x2f6c0cc818d0e01) (w 0x1e640c6872c8aaf 0x1e840c687368d3f 0x19360cf864c96bf 0x24060918901023d)) (q (w 0x2c0e3a48b031631 0x2c6664b822716d1 0x317a55bc2b9156d 0x91a402c8050a92) (w 0x163c4504b6983da 0x2c641138bfc9143 0x16f41ca4bdb91f2 0x14c423f8a0097fb))) (q (q (w 0x1e62500c52708f2 0x15243c24c998a92 0x15246364c9d8f1e 0x7942b2820c993f) (w 0xda4519867d0d0a 0x1f8c32883e906a2 0xf7464f87af0fc2 0xc1c2ec856f0a9a)) (q (w 0xc1c2ec8b6d193a 0x15bc500838d193a 0x2e7446688f90c2e 0xda614b8c8f17b6) (w 0xda42198b7b01a1 0x1d7a1b4cbdb052e 0x263c55845658502 0xde409246519256))))))) (q (q (q (q (q (q (w 0x194423b437986ea 0x2482328cc8f06d2 0x1d7e0818177010e 0x1c3c500c30505d9) (w 0xbb2558c799073e 0x15243d088c711ae 0x86c64e875f1562 0x177c29a892518b6)) (q (w 0x11fc24c84b30cf2 0x163c06884330ca2 0x23e45ed83690b92 0xda664784ad052e) (w 0x1c2a328c0091715 0x17623afc7a70912 0x213c18984890866 0x19540e988610e92))) (q (q (w 0xda414b891b028e 0xc342ec41d391f2 0x1e9c385875f118f 0xc4c5454ab18f02) (w 0x1c642a4870e9517 0x2e742b78a8b16db 0x7142384a8b9562 0x34456f88a11866)) (q (w 0x2a2c2168433087e 0xda414b81d31236 0x246c0e241d391f2 0x23e41b48147124a) (w 0x228a238cc8f03a6 0x254a450c4110286 0x149c55d846d131e 0x23e40e984710a6a)))) (q (q (q (w 0x74e1b48c8f052e 0x25bc0d0819f0d7d 0x6760bc819d01f2 0xda6461818d1199) (w 0x5c40ce864d0e91 0x6760bc815b150a 0x5d40cc819f1885 0x11c60bc8059171e)) (q (w 0x2d7a326c1990ca9 0xa5c0e9819d1932 0x228c0c688c29147 0x67614b81d3033a) (w 0x30c438581970d99 0x2fc0ba80871147 0xda40bc84711606 0x6760e98297033a))) (q (q (w 0x74e3e185490fe5 0x18ec19786a705d5 0x6740e943698c92 0x1a9e09f8a7e88e3) (w 0x254e2c78107158d 0x27d24b7c3eb1269 0xe8e22489590746 0x16e2472c8e50b61)) (q (w 0x65435f437f86fe 0x20e08580828b73 0x26d205bc1e5016d 0x10e43784a7f81f6) (w 0x6440cd86c0950b 0x16e62dc86e29517 0x1aca46ac1d511a9 0x72446a46b38626))))) (q (q (q (q (w 0x23560a18a068393 0x1312503c1a70989 0x237c4754ab1835a 0x9ea55dc33d0676) (w 0x35a066c0cd04ba 0x35e0908127050a 0x1daa12eca8b0b71 0xc4214427b929e)) (q (w 0x10a603b86c08063 0x16e60c4817f0d81 0x1ee24a7c0770dc1 0x5ec394469f8d3e) (w 0x1b8a545c70b0dda 0x3744014ac7830a 0x18b44f74adf97ee 0x5fc563462d8782))) (q (q (w 0x2c0e1e984c8958f 0x2dee1e981b10991 0x1e74389817f0e61 0x14d44fc4b8f8aae) (w 0x1cb41df873897b7 0x310e15a85d097ef 0x3a64cc1db0645 0x6d45814c9f82fa)) (q (w 0x209641287a29607 0x1c02650ca950665 0x2a2c56386e50322 0x1c3c0bd86f09517) (w 0x29fe2558a7e958f 0x2be24cfc1f9133d 0x27ba651c32f05fe 0x151c3d14ca58312)))) (q (q (q (w 0xf4c0d584c8994f 0x1c040ca86c29953 0x2d0e29a8b429957 0x16e465548939126) (w 0x32ae4a487c28b73 0x71261fcc3f05d5 0x163c1518b23020e 0xa9412d88f2995b)) (q (w 0xa8e0fb8acb0546 0x1c92479c0271771 0x106a1bfcbe506fe 0x2bb4396487390e6) (w 0x7f25dcc7b70ede 0xb4c57b4be58052 0xfec1244caf85b2 0x1dc0b143fb848e))) (q (q (w 0x32ce14382de9963 0x32d61618b610b4d 0x17de09885f715a5 0x299a0f4c1e90991) (w 0x299e2d485a70a32 0x266a4a9c4a712a5 0x193a5b0c2c316c2 0x193a05ac3f1016a)) (q (w 0x2d121f8c3f9015e 0x2bc0af43f98a72 0x8aa057c0db0232 0x8b42eb40db8282) (w 0x193e0d281708457 0x2a5a282c58d0a09 0x141265bc4c1141e 0x14e4526450583ee)))))) (q (q (q (q (q (w 0x140c3ec4a4d8a52 0x32e62e3835306b6 0x32ee13081311609 0x146a65ec86f0831) (w 0xa0c2e14cbf9472 0x33062e3857b0b4e 0x2f3a52ec58914b9 0x1daa16ec2dd05aa)) (q (w 0xbb2661c6ed01c2 0x9ea11dc23b0466 0x12744d3427b952a 0x6ac59884c6952b) (w 0x6ac6548750998b 0x1d4642d87508357 0x130c2db893f0935 0x167e29a859e8b6f))) (q (q (w 0x29445e885411689 0x170a49fc9390af6 0x220c35345c39106 0xfa420746a786a2) (w 0x1c4a0ebc28903ae 0x331e3ce87890d1e 0x16aa49fc93f11f1 0x2f442cf861b0a32)) (q (w 0x167e29a87bd149e 0x167c2bd8a5117a1 0x169a2cfc93f1672 0x12940d545ab8d52) (w 0x24fe0c28ade8357 0x1c3a527c1ed0f91 0x89c6514a5182fe 0x27541b984fc95bf)))) (q (q (q (w 0x27560da833c89fb 0x219261bcc370f31 0x37c6584cc9844e 0x45c3974ccb8dc6) (w 0x36a08bc17f032a 0x294c2d440db941e 0x24ec3a942a18542 0x89c1238a0909de)) (q (w 0x1a8e351879a9277 0xf40534a53862a 0x26040e24ccd810a 0x1f1c397824911a2) (w 0x1c440cc817f022e 0x5e4666833b0f36 0x129417981729303 0x45c3e3872f0492))) (q (q (w 0x45e0bc819902fe 0x1c42666c4f11745 0x2604666879b022e 0x13a08bc1790f96) (w 0xcea4c0c0d1058e 0x1dc43cd4ccd999a 0x45c1eb87c7199a 0x45e0bc87cb1302)) (q (w 0xcf23b8c1910e21 0x260619d8ba31652 0x5e43e587710f36 0x11d208bc1170de6) (w 0xcec19e829b0592 0x1f2c08b80d1009e 0x1c4208bcbff02f2 0x45c36987c7032e))))) (q (q (q (q (w 0x1d4c16b803e8537 0x13c51f8a53062e 0x3dc0ba80210172 0x5f43cd872f094a) (w 0x1b4c0bc8711032a 0x1c42010c29b022e 0x1b4c01086f3031e 0x22ec3794021822e)) (q (w 0x45c3698711031e 0x36c427403f8536 0x63c39786f31132 0x13c51f871102fa) (w 0x45c3698179007e 0x5f438840218042 0x1b4c01084a50e5e 0x1b4c351829b022e))) (q (q (w 0x20240b04021822e 0x2e62898560807f 0x2be206dc2831721 0xd9208bc21f062e) (w 0xc5c3a9402b8056 0x32cc2d4429b862a 0x2e1457d44758b46 0x9245f282468d47)) (q (w 0x1c46064826e8da7 0x126c22dc45b16f5 0x6bc40e4771846e 0xefc25b46758cea) (w 0x14ec1c488a88f8f 0x1f2e5e088f88a77 0x1a0a404c2271249 0xdcc01546838416)))) (q (q (q (w 0x7c405c824b0a02 0x20243e7402b8a26 0x24e244cc04f165a 0x143c2718903146e) (w 0x28f443b48bb8fa2 0x138c48187d10b42 0x168451b8c268b43 0x138c48188991176)) (q (w 0x2cb43e787d10a1e 0x2cb42b087ce8b43 0xa6c43f88ec90ef 0x13c2838af905fe) (w 0x21da14dc5310b26 0x11b449a487789fa 0x9fc4278a97018e 0x229457c80291246))) (q (q (w 0x171c113852f1252 0x28243a9829b10ee 0x13c59c82270a52 0x2e643e98b2d0f9e) (w 0xa6e46788990b42 0x2be413f8bb5152d 0x2cb43e788f91276 0x13e027829b044e)) (q (w 0x176214dc2b114e5 0x1df43b988870912 0x195a2d0c7070efe 0x25323a9c42f0862) (w 0x14d42df484f8d42 0x16fe3bb85470ef6 0x208454b802d1589 0x2a0c24a877e805b)))))))))) (q (q (q (q (q (w 0x1dac13d8707060a 0x20860bc877d035a 0xacc2cd82350d05 0x1dac13d8aa11942) (w 0x1df4374873f0eea 0x19cc40586790c96 0x148c49048778966 0x1dec43b81a90492)) (q (w 0x10643b783550a8e 0x1dcc259866f0cc6 0x2ec402781791042 0x171c2c2858b02e6) (w 0xe76271839d08fe 0x162c410c5490ef1 0x208243fc04f10ef 0x3640168769073a))) (q (q (w 0x156455f847d02ee 0x171c004813f0b9a 0x171c089439d8ede 0x93427b891a8227) (w 0x2aa42c5811300be 0x1dea02fc39d0e82 0x7e441041138a8e 0x17e02f876f0496)) (q (w 0x22c044813f0e81 0x216c3bd439d80be 0x207c4b083ef1526 0x15661ce85c70eee) (w 0x24aa2e6c5851041 0x1dfc549877b092a 0x9ec4358a830ada 0x20842c2877d1762)))) (q (q (q (w 0xc140d381790ede 0x1dbc43b81ad0ed6 0x29342f4824690b7 0x32423b8495064e) (w 0x89c2608a9704d2 0x216c3b481ad0b8e 0x1d041ce87070ab2 0x17e02f80890116)) (q (w 0x20821cec3ef0989 0x13ee02f876f09f6 0x11dc2dd85bf0b41 0x2a5c17f8a0f0192) (w 0x17c2e381450982 0x1daa2acc76f02f2 0xbfc18382a5066e 0x1df454f88e31022))) (q (q (w 0x1dfc5ed8ab490b7 0x1ddc23b847f10b6 0x12dc338888b0b8e 0x25fc5ed86a690ef) (w 0x1ddc23f885b0efe 0x12dc338888b0b8e 0x22c428805f0ee6 0x216c0b5820c9133)) (q (w 0x22644fe877f153e 0x5dc045885107d2 0x105c20a80d906aa 0x1db43ba887707ba) (w 0x19c444586630b8e 0x1dec3be86731016 0x16142ac87690a8e 0x12dc33785490ef2))))) (q (q (q (q (w 0x17c3b983c102f2 0x5ae20884fb0ede 0x59c09f8b2f0e81 0x15243bc816b0286) (w 0x15b42df41678ede 0x1c1c18285a110d6 0x2b24016416b8efa 0x5aa016c145113e)) (q (w 0x17340b5c76b04f6 0x6a4043802d0ed2 0x13ec0b386c90346 0x104402f876f02f2) (w 0x2fc599874082cf 0x21c6018ad902ea 0x29a420f43558b8e 0x5ac55d896b02ae))) (q (q (w 0x151c3bd82e70822 0x17c2a487790b0a 0x25a20b5c76f02ce 0x2bcc42887410736) (w 0x5ac2e3839b912e 0x65c383416b82ce 0x1ba227dc05f0ee6 0x13ec0b589270736)) (q (w 0x1dcc2e383550d92 0x2a5a02fc16700be 0x107444a8171158a 0x17c3b481670b8e) (w 0x59c045802c82cf 0x1dbc43f805f0ed2 0x8d413c88f6805b 0x2bc08c82090026)))) (w 0x4e0b1811b0666 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1961808328493489187815890802094615967662415104354891776010),(11,2535548817783202240660741470543901),(16,14362001441),(17,109962371203209),(21,1085494518957654185),(22,135801901146166),(24,609136927448726911856063864970),(27,693282995252667918627511648273),(31,19647110820264355939172366),(34,65289410679054060817121425),(35,954875282531164297),(37,50780788066544879878111366),(39,14362787926),(45,1360011),(48,914332989542064274),(49,203543699298603833271004418297796624095009789440016390),(50,15168282794),(62,193138594659002634868287946758),(64,1187979),(65,8191322730618527293575),(77,673463562802440916150167601159),(81,15905955978),(86,12953493683),(87,708186330525489717430808944659),(90,16617236416925606785221221818539524102),(91,111838700131437837594312788),(92,132506654998697),(102,8458052024947925037261734990290969),(103,136125575894832257351907518491613175422997),(104,117660630597718),(107,65289816399337291370348680),(109,1121531562716274869),(129,824252750724522122),(136,7896012694752607789190),(137,131953609793590),(139,12953542829),(148,37389040611228483354066910387989774470),(150,123615100178952994481725446),(157,124257364713626),(164,102265185853575),(171,139104396042409),(172,75264524628598619127906464),(178,1418650926796947470),(182,87971601760395),(193,86871620321313),(206,74961887318280646809296993),(213,9335079445721628532881),(225,91819019944070),(226,94018043199622),(227,842273747645841542),(228,1135039057291722886),(232,14905419600110310195234),(233,16644882552),(234,95117554827398),(235,604181238061297189234534334598),(242,23757373539),(244,8892344075504785686688),(245,1324114368224616454),(247,6899893018371516669982),(253,9076838516946373910663),(254,1035927981128999046),(262,931039717331005828323848421448),(264,1107987775264055465),(265,117570471193471488694116358),(266,900821639964467334),(270,163830185680906),(273,20771215915288153484462613428554760226),(277,123616354638624696568184866),(283,8412728729588269785233),(285,1414190210337841178),(287,52292240525000991210324102),(288,1067478468093370536),(290,968361341193633816),(302,83572547919905),(310,102266796671155),(311,100067639189650),(312,136355885252788),(315,1819518574713471015),(317,1116998272919207993),(331,136354341593271),(332,123155906691105),(333,299616551934913580619228512281),(336,616568497062278806529254023334),(337,4990044746110351333336389907644442),(345,11806208973589042167833),(350,1108012515953549478),(355,106115154313369),(366,9187505471138766872729),(378,126453501517840),(379,12987016787981636984849),(380,102816753819802),(392,810742502202146832),(397,1139547609687875765),(402,1035907084434268175),(406,5821668117791996939387748397580320),(410,708171223601909578369843642400),(412,139104395665577),(418,14794739153262386675778),(421,8892344075503443116185),(432,8523422700980447428758),(436,8681480432176133911903036615426074),(438,708174245916458614942780489760),(443,9076838540038198575238),(444,7416487435122425118868),(445,1135044011805515977),(446,4612122915974116999197),(447,963870386419859479),(450,1049431081818857606),(453,1013425378637856907),(457,117570471175457090184601610),(458,1139543212715442397),(462,8302034753245068656694),(463,102265185222683),(465,76472970819353783857504465),(466,6346400617020588638344),(467,1697889498870243350),(468,1085494519091962077),(481,1008885488952279121),(484,616566985757479887894736347296),(487,1085492868750647441),(497,111838108754747074437070866),(499,9076798001594171072659),(502,999916778577674386),(503,14564114486),(504,16617236399593237087901235419493253126),(505,123324084749819052225364018),(508,136905372786861),(509,128108541165738),(515,15168258235),(521,1163403),(527,819754099772031030),(528,14564253847),(532,648561779131252751),(533,609135416291474911569611686038),(547,1026944424931434711),(551,1026940026482163865),(553,94912114091322507130232882),(557,1013431975439179921),(562,614086269754220192650973413528),(568,9150621010532305518689),(570,616568497062287809880083726488),(577,123314123386407213708361757),(582,247617025508219547944967749660),(583,307039356319737415769300418588),(589,1139536065151606984),(604,75264044999740253590356128),(608,12617998490),(615,1139516821147582617),(616,16712130787),(617,26296350451642499535708185),(626,15503655095),(632,106114214789273),(634,139101174423733),(636,1139516820744831129),(638,9076843046387410714833),(642,127008761233591),(644,2454431560583041301546289728946210),(645,4464634531228745654297),(646,13282160193960348811304),(653,9187564038827596390553),(654,1117020816129196200),(655,15503450247),(661,6752197464743073595478),(665,136905708314840),(667,16174915729),(669,16980222139),(671,139104597450845),(673,1135039063399170220),(677,222108865839182),(680,120960373571611),(682,36574175444400737622622240),(683,105563720261665),(685,76473745654662473696542925),(690,139102986346675),(692,1666400589724663858),(696,8195009592078115662199137635729442),(697,1085491220019667089),(698,9298167937122211668057),(699,19647258443769187041280026),(700,1139547611096924190),(703,1117027413601517748),(704,1135044010798751913),(705,127558852591799),(718,9335174030106943537182),(719,1139547611097399374),(725,75264709168092000109895850),(727,16107618358),(731,5132056293189426508081241733660880),(732,86871082803233),(733,16443482301),(737,1139544861445783740),(741,14351864145614343323654),(743,14499438098204019736582),(744,14315123789751604543522),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(748,37783396411922746716946464),(749,3449143),(750,299616552193190517850000261152),(751,3547451),(752,1445687919737495574),(754,3285257),(756,16577749159),(757,3481873),(758,3547409),(760,3449113),(761,3514649),(762,3547417),(763,160950038533970314825782403086),(764,3416349),(765,1445688469694644279),(766,3383583),(770,3514655),(771,3547423),(772,14499591230488700059682),(773,33853944681719847509622818),(774,16980517072),(775,2398346977999235506208),(776,999920073891307667),(777,846779546699489450),(779,16175087821),(781,139104060121269),(783,3350827),(787,14942313105852063088706),(788,37781330205429911982964758),(790,29319845682366284873023505),(792,3547447),(793,3383611),(794,3416379),(798,13872496542762679066649),(799,80273610948675),(805,3547457),(806,5387070839945555353633),(807,8191223650876633850006),(808,1269899),(809,1080944184179867760),(810,80273610948636),(811,15052993570294320398402),(812,3383631),(813,3481935),(814,3187027),(817,3383639),(818,3449175),(819,3514711),(821,2015447),(822,1116972981198831736),(826,7121285487297299619964),(827,3579064710499651502097),(829,3579060201952221806617),(832,135255434240214),(833,2271889873848535090615370587144226),(835,106114214781081),(836,33853944717761840547381292),(837,11409809553),(838,1026919683100868776),(839,11806208973589243494429),(840,8296213655892576140887563882840074),(841,227056936566834),(842,3416435),(843,3449203),(846,1013431976714698841),(847,1008911880251097121),(849,1121528813870080173),(850,37783396371375504717447200),(851,76472970805834187741061267),(852,102816753819818),(854,12952510521),(855,16711999710),(857,37783396389389903025405981),(858,9335169519364047372441),(859,14057504466034205032536),(860,8855306444677942870128),(862,3383667),(867,1135031365811224781),(873,126456052400296),(876,83572548182049),(883,684627416971264024),(891,810742502202212376),(898,12618009843415447429145),(904,116010692018355),(913,11409776786),(928,819735405792378934),(930,837749804301860922),(932,864771402066083904),(933,15503966391),(935,80273610948686),(936,76473450448213248302579872),(937,123314123386405015691821122),(939,1008886590141939808),(941,931024605758134528723592339478),(943,1135012665723953216),(945,86749319824808420141703193),(947,1040455771153162409),(952,9335079445722031136913),(963,9150593984536695742522),(966,837768498281513018),(995,12987016787981637378080),(996,122607896027302),(997,15235244201),(1015,16107421726),(1022,1884273),(1023,1085497268072161425),(1024,2629919),(1025,1445673074652561430),(1026,9150621011629736468569),(1027,29319698112935438443741216),(1028,139104396001467),(1029,3449209),(1030,309521584107429388863228280864),(1031,132506654941329),(1032,36574286124865180886564896),(1033,12986944725439260139551),(1034,2892063),(1035,1589788262728384526),(1036,3088695),(1037,2892091),(1038,106115422855328),(1039,1026944424863858842),(1040,126456051654710),(1041,1004403884255551623),(1042,1080969471201878075),(1043,94018847850526),(1044,11437526296992653131814),(1045,12282085511),(1046,16175136973),(1047,15839084683),(1048,16174653579),(1049,10551974489564368805902),(1050,2629947),(1051,1445688469694595114),(1052,309514328670813196232205615135),(1053,995401079087431744),(1054,139104396050640),(1055,127558852821175),(1056,19647258394216945615552526),(1057,9335174027361922941128),(1058,1107989424464371878),(1059,3121505),(1060,15503966423),(1061,968361891486449817),(1062,968361891486441614),(1063,124528251687765581851271193),(1065,4612208495364367941682),(1066,3514721),(1067,2892097),(1068,29319845686888028321480733),(1070,309517654212968340240143351840),(1071,2580767),(1072,1134987379708313724),(1073,139101174341792),(1074,15503646890),(1075,29319845722916825407553568),(1076,3383607),(1078,132506990354601),(1079,2810167),(1080,16980418780),(1081,1292580927314640918),(1082,26599578080260235488083990),(1084,1292563883072307222),(1085,1292563332980850710),(1086,136355885252787),(1088,1108012514208530582),(1089,139103523545288),(1090,1396148323769171990),(1091,9150593984536427307062),(1092,12654903332112488210463),(1093,3416445),(1094,9150593972441799458873),(1095,14315123807345938333762),(1096,16107700288),(1097,139104395788476),(1098,999887088878043275),(1099,87971601784979),(1101,106115422945453),(1102,1139516821147566234),(1104,968374535870177414),(1105,105562780737569),(1106,1532070),(1107,999886538786652299),(1108,15839346875),(1109,2213875032013177929754),(1110,1121531563320606904),(1111,1414163272303042586),(1112,118208238706835),(1113,68010231755542662560481310),(1114,9298280537558256320614),(1115,1080950782188978209),(1116,123708011643033),(1118,121508115685522),(1119,127005875323022),(1120,26599578080260235488075790),(1121,15436333086),(1122,138542827675707),(1123,309521583406471141105158324253),(1124,19647110820264355939139598),(1125,136904835317790),(1126,15436611648),(1127,15436791894),(1128,12550660235),(1129,1117025214578606248),(1130,122060555935883),(1131,1035930179480633371),(1132,123159598211216),(1133,16175014089),(1134,13557538989),(1135,1116994424628682904),(1136,1116998273120780461),(1137,1711436585998450748),(1138,37783211994006760236449824),(1139,37783211921949166198521888),(1140,3039543),(1141,1135011022429954220),(1143,3121463),(1144,11806461178467179749408),(1145,100616723685511),(1146,1085492869623087313),(1148,1884387),(1149,1135043456143368222),(1150,3088755),(1151,1116992767508553756),(1152,455612715245090992391564951686),(1153,135797739929686),(1154,828762947891413043),(1155,1116958684795772945),(1156,1008893738108371040),(1157,4464580488031405129753),(1158,1396148323836420118),(1159,1116976274834137143),(1160,19647258443765338347929626),(1161,1135013221453201577),(1162,999920077649698975),(1163,1414162722278686746),(1164,8264907041627370348595),(1166,1116958680366063631),(1167,74961665682618988334882871),(1168,1085497267602423952),(1170,139104396001450),(1172,1532046),(1173,139104597450972),(1174,7084261359569871495198),(1175,1049465169229701254),(1176,1666385743700254775),(1177,564567761230167837053526679699),(1178,999920077649698963),(1179,12684992654),(1180,1121530463808970968),(1182,106115490046121),(1183,2398346975798534291481),(1184,131947905556497),(1185,122607896027271),(1186,1693488158186602552),(1187,1013416029702013078),(1188,138546586230862),(1189,1112477079562272846),(1191,9297807599670978142223),(1192,74357424408490929508499590),(1193,1035946124077326470),(1194,864759852227338299),(1195,1026942225639637192),(1196,1026944424662982860),(1197,4990037331166419951307432337694870),(1198,1121521666642092236),(1199,9187564043776204480729),(1200,125359426871496),(1201,13872496542762007986201),(1202,13872514559909296537625),(1203,819684821075894287),(1205,12953493664),(1206,9298280544712330510548),(1207,999920077985243283),(1208,1013431976446238880),(1209,74961702850856956909060248),(1210,100060793102387),(1211,1013431976714641568),(1212,1139543212178481356),(1213,9076626847213997465747),(1214,12987016787981636993041),(1216,125357279109280),(1217,122059885224090),(1218,10551929440923711389721),(1219,76471679385112646035636248),(1220,309504657042854804172140847118),(1221,8302034753246612430993),(1222,1292566082363932698),(1223,139104395952309),(1224,564568062428483457798947152022),(1225,16926990841650492131688462),(1226,1121528813333184681),(1227,136905372786896),(1228,29319698144468883111936022),(1229,1121530463808970936),(1230,1026944424662892697),(1231,15503335559),(1232,134702725243050),(1233,1292586425275514912),(1234,29319698112917294823981070),(1235,1139547061341618381),(1236,10551803340134145040406),(1237,132506990682257),(1238,1026938926702100680),(1239,1414234198319259698),(1240,62871522074282909435568268),(1241,16980394189),(1242,999886538719543441),(1243,132506722246801),(1244,5866758253904959512718),(1245,16926990841650492131721238),(1246,26599578134303431016497166),(1247,29319698112917294823981078),(1248,26599578080272879938953242),(1249,12987052816778052313120),(1250,136905372786893),(1251,9076798002144061571207),(1252,12953321529),(1253,74357424408491479600349384),(1254,1121520017039089872),(1255,10551929453568162258970),(1256,549706433878633453079281008662),(1257,106394770402072395923513376),(1258,123708011643025),(1259,1013428677173059743),(1260,15101247693),(1261,16510541983),(1262,36574286156395326617550880),(1263,113643491624268673533354039),(1264,9187514500331140169928),(1265,11437373169657520209951),(1266,1697892797673570336),(1267,9076770979996205572249),(1268,9150548933144977547322),(1269,106115221414033),(1270,1121528814205984976),(1271,10551893412126692425745),(1272,1004403884255756423),(1273,1121530462130938039),(1274,1139547061006074073),(1275,11806461196059701379097),(1276,16175169737),(1277,8523400165387373060246),(1278,1139547061341618388),(1279,1892567),(1280,11584848044703789326362),(1281,37783211944482009621430304),(1282,299610809352780439751368302624),(1283,8302034753247350349977),(1284,15503540393),(1285,1819510327235371014),(1286,8523395679932774531207),(1288,842273197286178962),(1289,139104395927753),(1290,1134986277444886609),(1291,72846193360510996045889689),(1292,106115422855322),(1293,8892357587952868188320),(1294,139104395731117),(1295,1292624905967648790),(1296,2015391),(1297,75264709114055402792091801),(1298,30225064149931420949954570),(1299,136902151209143),(1300,1008859095303970841),(1301,8265010643666361106462),(1302,37782916796570231252451357),(1303,9076635854412245549202),(1304,74357461139831894129655943),(1305,122408351372412926619615298),(1306,1121521666105204940),(1308,1121521666105114777),(1309,136902150979737),(1310,9298280544712934490313),(1311,12953550881),(1312,136905372598441),(1313,11806479192865622130720),(1314,11806479192865622065184),(1315,846779546699481258),(1316,3579060207452397232153),(1317,9187482970185811812533),(1318,9298176929481348169882),(1319,122607896027305),(1320,42885315829791),(1322,16175169617),(1323,1108013067185963177),(1324,10551785325185745502233),(1325,1932097572362125344),(1326,1121530462130856089),(1327,139104932995265),(1328,8191345279956437065930),(1329,188022327369750),(1330,277328793864097631546246447120),(1331,616568497394383259598470086840),(1332,139104865493165),(1333,16174940333),(1334,8296213655892576140887563882962958),(1335,1121523865061097589),(1336,9335169519364047798472),(1337,36574286124867380446691360),(1338,11437508292489815449622),(1339,10551929453568162258958),(1340,7121294495598012334134),(1341,132506990731433),(1342,12987052816778589241376),(1343,118208171548817),(1344,1121523315305160857),(1345,37783396371375504784556064),(1346,684613669787197518),(1347,16926990841650492131713038),(1348,16711925943),(1349,105563720712225),(1350,11584825526706189361181),(1351,319503),(1352,116009685147786),(1354,1139547061341659341),(1355,12550815898),(1356,94018647244934),(1357,14020088505352482938909),(1358,1359887),(1359,1116992771535577142),(1361,123615100291544634567647238),(1362,11806479223652350337056),(1363,102816485294234),(1364,15436529718),(1365,103366643761299),(1366,1666400589724794962),(1367,869296444452053046),(1368,8302034753247350628511),(1369,86871083065377),(1370,9335079444071958773914),(1371,11806461178465904492561),(1372,4990044759108075033841701747089430),(1373,76171477090079192823103640),(1374,1008921229120831632),(1376,1135012671898673324),(1377,67707778714526292569571424),(1378,98416425255046),(1379,83568118472735),(1381,127005942538390),(1382,80273879416966),(1383,1396148323836420134),(1384,9298028310144694452384),(1385,11806208973588706598929),(1386,968376734960574611),(1387,765696604283265075),(1388,87971601719435),(1389,1121523862846480534),(1390,8523413698179507732623),(1391,1441254689458290720),(1392,11585118260681968443421),(1393,9187586566722344992934),(1394,864778000075071521),(1395,1080966175754420251),(1396,12987070831177165439005),(1397,132506319167658),(1398,26296202859679909463449614),(1399,1134986279256858705),(1400,999887088878010503),(1401,999887088878035079),(1402,9799024774),(1403,125356406571176),(1406,810742502202261534),(1407,11806208971389213605905),(1408,864790096045736000),(1409,8302034751047320739985),(1410,26296202859679909463449626),(1411,12416532649),(1412,999886538719502471),(1413,1139547061341700269),(1414,16980394157),(1415,8264857502583775559738),(1416,136355616964781),(1417,9076635854411171774599),(1418,16980517096),(1419,12987642814168969183264),(1420,842273745968119942),(1421,999886538786652295),(1422,999917325447807111),(1423,2535600817008393658009086796701713),(1424,7932924197847889428614),(1425,118209782366343),(1426,12986944725439192760337),(1427,1134986279055695888),(1428,12550873257),(1429,136902151053472),(1432,1026944424327389329),(1433,1237127),(1434,1602473784304346536324238242103311),(1435,14965522460),(1436,16175087789),(1437,16175120557),(1438,931007081019907730490600063032),(1439,12987016787981905813536),(1440,1139535513248047272),(1441,1139543212178342076),(1442,136905372827879),(1443,72846193360510996046348500),(1444,128108608643242),(1445,1085497268072063149),(1446,139104597450940),(1447,1085497817962438868),(1448,9150422813659485626426),(1449,9150404799260976144438),(1450,1004371442890678302),(1451,1117015867252736089),(1452,963853889651286094),(1453,16913399932),(1454,131955691233424),(1455,8486367051903113371681),(1456,75264709154589447296557222),(1457,9076748446053338235030),(1458,1135037410910355641),(1459,1933451),(1460,12282314921),(1461,15637749902),(1462,1884188),(1463,68917073752784360993030304),(1464,1008925627905581208),(1465,106114214731921),(1466,1417358),(1467,1135030259721445407),(1468,79171347423260),(1470,8412584595706013384872),(1471,12550520871),(1472,1974501),(1473,1135033558256771143),(1474,1121528813870096557),(1475,3579060206902842753046),(1476,864744459064320025),(1477,10403070091),(1478,76471679385112646035685406),(1479,123158188507169),(1481,1139547061341356205),(1482,1135039062660710570),(1483,1116991675178483832),(1485,1540283),(1486,16913318012),(1487,1417382),(1488,1107991623688970409),(1489,1026926830597660840),(1490,132506722263211),(1491,15436873824),(1492,124806650757288),(1493,8412557571359201657000),(1494,1026919682631073959),(1495,1135039055613829232),(1497,12953518113),(1498,12550750363),(1499,9187518994583374397504),(1500,529893348768457662137108791310),(1501,1040454121818611890),(1502,127005942538418),(1503,8227959494341302665245),(1504,15503679657),(1505,123708011520153),(1506,1121521114201645228),(1507,122608969900166),(1508,10201473048),(1509,1004403333560213654),(1510,103366643785875),(1511,1026919682631098536),(1512,98967590600782),(1513,9076635854963142344851),(1514,91269264130182),(1515,963853886832238615),(1516,1008905284121591904),(1517,16980517065),(1518,5387097863744826122273),(1519,10552181672741024563231),(1520,6641602578040524382241),(1521,7896044219949998620695),(1523,1008885483583037465),(1524,15237402448290388369422),(1525,12987052816778924785689),(1526,1035926881885814886),(1527,11437373169657520111647),(1528,10551803352778528759833),(1529,106115489849489),(1530,10588822941716789379103),(1531,1080950778497736734),(1532,11585897383967863488556),(1533,123315045737123898500644930),(1534,1139543212178514109),(1536,1324114368224616471),(1537,999887088878043281),(1538,12987052816778924843040),(1539,131951059804241),(1540,123709823795354),(1541,16510656726),(1542,16107962464),(1543,16174915754),(1544,616568497505045712391198146712),(1545,12550774926),(1546,5608458783280471924752),(1547,9335174020214291865753),(1548,139104395853997),(1549,1139547061072363632),(1550,12654858277971051143182),(1551,1062974868466008232),(1552,9076626847211648532614),(1553,16617317571321613030285861654378921990),(1554,206716307021912),(1555,9187586566722344911032),(1556,9187500967539139477657),(1557,1103507265045233832),(1558,14965915678),(1559,122607760752670),(1560,79171347292193),(1561,4503214924862473048370571058618457),(1562,8154420235271450837128),(1563,1116998272918601785),(1564,1012665177679264895597375979554),(1565,98967590600732),(1566,1080962878159519856),(1567,37783396389387154447810586),(1568,15436210315),(1569,960678044181140015910979174434),(1570,1085495066498539680),(1571,837722860897443871),(1572,86441406101644783734988825),(1573,10551803340134145040398),(1574,10551974491763392094230),(1575,1135030262003892257),(1576,106115221364881),(1577,1080944184179867727),(1578,1115169304938632429110081844723050369817632774),(1579,5132066198221377662967195737981080),(1580,864774697848676383),(1581,1851531),(1582,86871619936289),(1583,1116976276981882958),(1584,9150422813660022513722),(1585,106394622395774242019573792),(1586,1139516820207952017),(1587,1117015313335722073),(1588,708157923351705319768492081183),(1589,1135043453593067613),(1590,138544975421518),(1591,106389051186294267465375761),(1592,1135039055009685597),(1593,8486186877131357364311),(1594,1080962878159519823),(1595,53331548708889),(1596,131951596675105),(1597,8855401009271242760281),(1598,1085492869623161041),(1599,1080950779503976473),(1600,9150454359204419666040),(1601,68917073752780512433537177),(1602,188030850195478),(1603,9298240007367478976682),(1604,609136323207223068872374845608),(1605,1139534415682732192),(1606,86445059002893715792052256),(1607,1966310),(1608,16107946167),(1609,9150666047630171045977),(1610,86446682316344712562475030),(1611,102816619380883),(1612,864795044787617961),(1613,16912449639),(1614,15436562490),(1615,44131105699797611298676765),(1617,11806758473767282212896),(1618,10551893430268634284049),(1619,131954280882240),(1620,8302034751047320461457),(1621,138555109056590),(1622,7932924208294927843466),(1623,1121521664494346412),(1624,10551893412126692392977),(1626,9187586552975228051622),(1627,102816552272018),(1628,574471886302310373981977960519),(1629,26296313544650700127199261),(1630,1400667868462891030),(1631,75264524628597518407901337),(1632,9335174020214560587957),(1633,7084369463005371957271),(1634,68917073752787110040166545),(1635,96722330575308745335046176),(1636,15503679671),(1637,708147644862472143941228789777),(1638,1026926830463221913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451688,get4 s2451688 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451688 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcbc12782511885 0x18423b405f8662 0x25844e6406188e6 0x1f6c0c0871a82cf) (w 0x9e62c6888082d7 0x323a1aac17f0d1d 0x89c123839b83ee 0x4e009832e883b)) (q (w 0x194a27dc803065d 0x1e022acc107021e 0x1c722d0c793055e 0x1e722dfc7a502fe) (w 0xe5c30545cd98b2 0x21462c28c269007 0x2b8214bc589052d 0x9845f8885b90be))) (q (q (w 0xe6104803890d7 0x184a43bcba316f9 0x87e44d821f062e 0x2432309c5470da1) (w 0x384437c41910de 0x592440c43910ff 0x167a0b2cae10262 0xec420c489992f2)) (q (w 0x2a402b806a913f 0x3f42954057814e 0x14ae2688528814f 0x22ee1568185150d) (w 0x47c091838312ad 0x49404e81228707 0x3b44398a76813b 0x17360c285cc90e7)))) (q (q (q (w 0x23b657286f50e62 0x1d4a47bc4350d7d 0x12a448a491b8baa 0x248e63d87da922b) (w 0xf0e60383c30fb5 0xbc45b48b811745 0x14a2493c337083a 0x2ea426f893b844e)) (q (w 0x99449382c50d1a 0x2fc64b4927843e 0x89432882fc929b 0xa7c14e894d0386) (w 0x89649389f10b8e 0x1f8c5c085450fcd 0x136e26d84dd107e 0x136c162821f10ed))) (q (q (w 0x13d42bf421f844a 0xb143e442258b82 0x151c3f342c583da 0xc7c57b84db9702) (w 0xb1457b87bd0642 0x8961128321063e 0xc8418f8ba115ed 0x2bda190c4df0b8e)) (q (w 0xc8426f893d09ea 0x1e12190c225043e 0xc822a2c7910a8e 0x2ba2112c2250a7a) (w 0x1bf46338c49102a 0x1cec0c084a70fa2 0x6bc16343218952 0x60431686df0642))))) (q (q (q (q (w 0x12a439d84890262 0x1e4c3fd871d0f86 0x2e82112c225043e 0x136c5e842c78b8e) (w 0x2b414f432195ee 0x136e0d2833c815b 0x323a2bfc1f7173d 0x88412381f71622)) (q (w 0x27c55e88dc8b83 0xe6c12189f90abe 0x91c49b82c9067a 0xb262e08a27047a) (w 0x1e5438f8c4b0e79 0xed42af8bf68737 0xafc2728ba68b83 0xb1616482c517b2))) (q (q (w 0x2b615f85c70159 0x894328c43315d1 0x12242fe832d0cde 0x1fd438c8c950f9a) (w 0x2056162821f0f1e 0x1c3a41fc39f02bd 0x17f443bc66f15d2 0x10cc2a48c2d107e)) (q (w 0x8940bc88cf1936 0xbfc40a82c5043e 0x3640b484f5066e 0x89615f8179015a) (w 0x31a43e28c6d0659 0x4744678549185a 0x87c40a822513e6 0x2b40b480d9058a)))) (q (q (q (w 0xa2c17f84f502f2 0x139425382bf066e 0x2b615f833d057e 0x171c1638c0b15ed) (w 0x129c05682c9043e 0x4760bc896a815b 0x101446d88f508c5 0x2e044cd8851132e)) (q (w 0x2824290850082d3 0x87e53d81f10a26 0x896304862304ad 0x95e21a80e10831) (w 0xa5a15fc6630835 0x216c4d442978b8e 0xa5e14b85c8858b 0x2b614b84a10159))) (q (q (w 0x9ba14bc2f31769 0xf9455a426f8aca 0x12843b842c78692 0x90626f82408593) (w 0x1b32202c5151105 0x16e4385872902fa 0x13d6253896e8837 0x3122280c1150b99)) (q (w 0xb044bd456582f6 0x173624c89a68b73 0x2122311c00512a5 0x129465448158956) (w 0x216e2508c8a907f 0x32d20eec1dd197d 0x2ce464749278b12 0x25362c48b60927b)))))) (q (q (q (q (q (w 0x2652163c34f058d 0x22dc1b642d985b2 0xdb64d986c6869f 0x332316c18b0c59) (w 0x129466240cd8612 0x254e0de8a248d8f 0x17da4abc4a316dd 0x135434145f782fe)) (q (w 0x220615888808d07 0x2d20ebc28b03ad 0x76411f40b58682 0xa2e27085b6847f) (w 0x672150c5890541 0x129c163419d8b26 0x33615480cc858f 0xe8a154c4a90d4d))) (q (q (w 0x89c52643a3897e 0xa8e2c682a2897f 0x1e16b82d1000d 0x2c6a2dbc50f1159) (w 0x10cc53946a781ee 0x24b6496872492d3 0x216c43883cb12f1 0x25be49b833a90e3)) (q (w 0x1cf24bdc5470ff1 0x1224384494f929e 0x317451486f492ff 0x266e0568724932b) (w 0x2324d3c2210da5 0x1ce24e6c0050012 0x24b439d416b82d6 0x16862d0876893e3)))) (q (q (q (w 0x1dec3d182af0fed 0xdce1b983d893e7 0x290a1ecc5470fed 0x95436149f9855e) (w 0x14844364a0f8e72 0x1f260f68b690f92 0x21b65f38cb10da9 0x231438483130f29)) (q (w 0x168c2028cc0918b 0x78e2e381e30af6 0x1d22202c30710b9 0x308242ec143027e) (w 0x171c16085b91046 0x208e291855c8b73 0x1cde3bc80ed0e6d 0x34606880ad009d))) (q (q (w 0x1c4c3ce81950da9 0xefc3cc48a39146 0x11442134a258f46 0x12dc1dd8bfa88a3) (w 0x8b44a94a278966 0x28a617582e900aa 0x2a2a51bc1b30d69 0xcec5454a4d8632)) (q (w 0x1712526c179149a 0x2c1c05482f30146 0x48408f84bb097a 0x2402180bf0176) (w 0xbc4583811e8147 0x2e6c54b80c1017a 0x1cd43b881ef0146 0x5e45268b8f0086))))) (q (q (q (q (w 0x10e0ec8a4d099e 0x28e1078827048d 0x13c40ec83271735 0x1cc2021c04302f2) (w 0x28c57e40a998ba 0xb9c18a831713aa 0x2ee1cb848c8147 0x2e6c05480a31515)) (q (w 0xc5418b8afc8147 0x1fba08fc4f10676 0x2e3c57e82431356 0x47e0bc80a3023e) (w 0x47c13f8297152d 0x76c021411f9736 0x2582021c11f0146 0x152437840a38e6a))) (q (q (w 0x7be64f8654823f 0x281a107c5490e31 0xa140904297894a 0x190456f4127824e) (w 0x11e0238056850b 0x15e38783050f31 0x213a179c06d0491 0x1ab445743158872)) (q (w 0x176c2ff8635121a 0x151c1a743178c02 0x12362a386fa864f 0x12ee39c817f0e35) (w 0xaec38380ad0e15 0x16340fd44bd8562 0xf643e141fb859e 0x10641d58812899f)))) (q (q (q (w 0x17f433786010cca 0x15745a485288e6b 0x204e5e589908ee3 0x105a25ec4bd0dc5) (w 0x209e331886914ea 0x1cc43ce85f70f11 0x664376484f8e26 0x1c4a4c8c6e30dea)) (q (w 0x17344bc4a078322 0x1b45bf8780949b 0x64028800094a7 0x57c0578293121a) (w 0x181c2fa86311066 0x15bc57485990d56 0x12dc1da883d0f4e 0x140421f87470f2e))) (q (q (w 0x294a000c0dd095a 0x18c44198293121a 0x2892057c0dd0c0e 0x12dc2cd85070002) (w 0x10fc05786790d56 0x140413d876b0f4a 0xfc2000c6ed095a 0x3fc3a440af86de)) (q (w 0x3c454c429381ea 0x26d4601868b15e6 0x10fe348875287e3 0xe1222dc45b12c1) (w 0x439442198432 0xe1621984148003 0x25a2280c64b15bd 0x29f43ec483d8ade))))))) (q (q (q (q (q (q (w 0x2c4a512c7cd0fe6 0x1f2460f4a53800a 0x2a5c56084c08f93 0x29ee5f7870694eb) (w 0x1c3a543c0fd14a5 0x25943714a938a8e 0x321c29444bd897a 0x2a8607d864e9533)) (q (w 0x2af65d68ba915c5 0x26a55fcc730fb1 0x1cc10940338066 0x2bda04dc16302be) (w 0x31f44ab4ac985a2 0x2a645cd4ae39436 0xac443c4a99844e 0x257243cc0dd14b2))) (q (q (w 0x285a4c5c4c51316 0x285e250834b12c2 0x56424983c912c1 0x7a426341598942) (w 0x226044841283d3 0xf262e382d51445 0x89c35489a10b49 0x13dc2e444138b8e)) (q (w 0x217c62544939672 0x89c4d046a995c2 0x288e5fe892a9343 0xa7a52ccbdb1685) (w 0x1dc214fc2cf0b12 0x144c5d245398a72 0x13f2015c02b1412 0x9e227ec9970a1e)))) (q (q (q (w 0xeac4e0458984fa 0x2a544bc875095cb 0x1574277852895f3 0x2be63578af895f7) (w 0x1722589c1b31905 0xd942c14b1b8b22 0x205c6024583933e 0x11fc250879d11da)) (q (w 0x14943d2847b08fa 0x2ef42c68377178a 0x32b43cd822101b2 0x3cc05f80c303ee) (w 0x8a408187290e92 0x1b4056827910ca 0x9e459981f70496 0x1e8c3e4874a8f37))) (q (q (w 0x1d9c3cc85210a8e 0x91c13e82210d1a 0x7dc3cf879b09ca 0x52c4714521815a) (w 0x1234378414b829a 0x47e08f86f8829b 0x128e08f84a31091 0x98431885df08a5)) (q (w 0x1d9e194899088a7 0x1b9c03f8b8b02e5 0x21c0ba40838106 0x317404181050dcf) (w 0x1b22041c6f502f2 0x247436f479b92ce 0xcdc1138a468f3f 0x2fba18cc319015a))))) (q (q (q (q (w 0x3843bd47c9854a 0x209c33748178df6 0x1d4248ec811096e 0x21c624a84a110e2) (w 0x14ce2c3853312c1 0x4941bc80250091 0x13846154025884a 0xde606e84a28093)) (q (w 0x3022140c28104d9 0xc5c0af4425892a 0xc2412f82ea89c3 0x259e1eb81e88613) (w 0x29da1bac3750a05 0x14541ba487b90f6 0xde45eb43758b0a 0x1456098871c86f3))) (q (q (w 0x2e5a44ac1431129 0x291e55382fb063a 0x74a596c2271769 0x232597c2271412) (w 0x91c01485e91442 0x2a9c17d8b97126e 0x29da2f4cb2f044e 0xd842df87d117ea)) (q (w 0x2b143be87110e76 0x79c01481f7010e 0x12fc02e82470bd2 0x291c5cb8c8111ba) (w 0x2a9c17d81d30fd6 0x1b411382fd04b6 0x89c0e98a091252 0x29443cc4029965a)))) (q (q (q (w 0xd2c051823680bb 0x198c44f8a7685f7 0x3b433c866f0c0e 0x2b7450f8a76897f) (w 0x26522dfc0ed00da 0x21ac38745e982b6 0x1f14378876f0f0a 0x15fc47c47d18e5a)) (q (w 0x1b0c0c286be8aff 0x66c0c486e48fd7 0x1b45f441898fd6 0x66e65189290c82) (w 0x1c6a3f5c2cb149d 0x1484466486b9526 0x17f4142489f815a 0xc1c52c8b9c850b))) (q (q (w 0x28a249bcc8f05fe 0x287e1038261054e 0x58c1d883af1331 0x37c21a8a298e6a) (w 0x293e59d8bec948f 0x2e9c52386f90b72 0x323c31184a1119e 0x70c0f680ad0f42)) (q (w 0x74a0f6c54903ea 0x7d40f6819d1512 0x19e4325805e83db 0xf0433b8a250426) (w 0x21464e86db126e 0x44123824b044e 0x2a243f9819d0866 0x1f843d787590fc6)))))) (q (q (q (q (q (w 0x462a48ba7119e 0x442dc87eb17d9 0x291c37c81ed173e 0x462a488cf174e) (w 0x4600888f918b5 0x7b66558c6d14e5 0xa7222dc45b046d 0x76c2e382870092)) (q (w 0x137427f404983be 0xa762e3868d1752 0x11226ec8250f21 0x51458e404588be) (w 0x4f439144ff8956 0x1f2c5d447e3844e 0x89c3f18aa7022e 0x13d446c849e926f))) (q (q (w 0x6b40e1892f0ac2 0x1a2c12388d10b16 0x2a6426f85c91302 0x227449b893b00ca) (w 0x13fc25582270fc6 0x51465b4065815a 0x249456044df851a 0x212447c8c8f1672)) (q (w 0xbf455584ab00ca 0x19611384df028a 0x1d0217ec2af0d65 0xb44ed44df9642) (w 0x13fc03284df192e 0xd82032c8d1028a 0x70a26fc13f07d6 0x13fe2558b1d114e)))) (q (q (q (w 0x16c2359c80b12c9 0x112453847e38a62 0x1d0244ec34d068e 0x1b24584889715b2) (w 0x229e3928c2f0dd2 0x11ca468c2c90d91 0x69c13d447394c2 0x2ec2d8492f835a)) (q (w 0x92a05dc56f11c6 0x276e0f88937810e 0x126c38381930ee5 0x64c3834a258eee) (w 0x1c941f7883e94a3 0x1c1c0c7817b0d92 0x1ba45128a510ee6 0x319455789ea907f))) (q (q (w 0x1dbc1a58112944b 0x65c3b984a10936 0x5e43bb8a250d92 0x23443b94a51907e) (w 0x1ddc0cc819511a3 0x6040be88d094c3 0x294439248d18eee 0x20fc530876b11a2)) (q (w 0x2894392483f8e0e 0x1c1c53088d10ed6 0x1dcc1f781aa91a3 0x1c1c0bd81930e4a) (w 0x6ae46886e90eee 0x1c943b983ef052d 0x63c0be81970dd2 0x20fc0d586c90e0e))))) (q (q (q (q (w 0x20fe1f789d68357 0x1b241e683ef0995 0x5e441f872502fa 0x21c05244cb8e0e) (w 0x1a64f58aaf00d2 0x65c36481810e4a 0x132c3b981930dd2 0x16ba052c1790e0e)) (q (w 0x65c36480a5079e 0x1ddc1a684cb0ee6 0x8f434540a58e0e 0x5e419e8bf3155e) (w 0x5e4252839c869b 0xd3437481930ee6 0x267414b434d8e0e 0x63c0cb86e90ee6))) (q (q (w 0x1c1c3bb834d0d92 0x128411b40a5814a 0x5f437487730d92 0x294392817b0302) (w 0x229a052c7070eee 0x1dcc0c981970302 0x44a11bc70702f2 0x1ddc589834d87ae)) (q (w 0x1a21cec76f094a 0x2940bc839d0742 0x20fc11b4069846e 0xe861eb85ae873b) (w 0x8dc25287770972 0x11a25cc179073a 0xb8c4b0849107a6 0xcf44b584b911be)))) (q (q (q (w 0x8dc05281790eee 0x16ba034c39d00d2 0x1ddc0bc8237142e 0x1a4364818f0dd2) (w 0xe8436440698e0e 0x29ac56440a582fa 0x1dbc2a3877b18a2 0x1b243bb80a516e6)) (q (w 0x8dc0bd86e902fa 0x1a603487250e0e 0x1dbc1f7834d0991 0x5e40bf8725094a) (w 0x6643b981950d92 0x1a638380690ed6 0x1722052c28305c1 0xed42584237805a))) (q (q (w 0x15040f0839485c3 0x8f447c892483c3 0x15040f085c5170a 0x2d2a171cb0b03c3) (w 0x7845c982e30a82 0xb8e253842283c3 0x331a10cc2190249 0x27942cb434d911a)) (q (w 0x30dc3e18799072b 0xe561578394873b 0x102c09182151869 0xa44600828e842b) (w 0xb4416b800a8743 0x56c24a89948017 0x12e60828ac28847 0x1e72265c19f140d)))))))) (q (q (q (q (q (q (q (w 0x132e4c884cb1712 0xc7c19d4541892a 0x31e241fc1790eef 0x20fc5f08047079e) (w 0xd1c0c9871702f2 0x12540548c650692 0x1c5c44185410846 0xf5460647178326)) (q (w 0x1ddc5ec483f808e 0x125c4418499107e 0x108c0548c6502f2 0x125438b87d70a82) (w 0x12e625c86e68e2f 0xb82041c4ab0105 0x2cac023885516ae 0xc7c4578be10c76))) (q (q (w 0x2b40d5817905fe 0x11c0958c02808f 0x125c24c84a90676 0x1bd404183190dd6) (w 0x11fc0bc8c650e2e 0x150421184950152 0x1bd40c78712808f 0x125402386d90daa)) (q (w 0xc440cb8c3a808f 0x1c240cb86ca8357 0x218c2788b8c85c3 0x1a1410644238676) (w 0x1db43ba8a33153e 0x9fc136420d8efa 0x15ec18f8c5684ff 0x1bac2b78b1e892f)))) (q (q (q (w 0x1c243c287890d96 0x142a24cc7930f2a 0x7b43e144ab8ade 0x2bbc0cb84b483db) (w 0x2432285c7df0dc2 0x15063b9878901c2 0x1664373c4530d55 0x29645c28abc8e2f)) (q (w 0x2e7c57b47779702 0xb2e16587d783ee 0xed445a85610ff1 0x19363268748907f) (w 0x26e2114c2291599 0x7e412648a7810e 0x27141a8424d8116 0x2d643dc446188c2))) (q (q (w 0x234647b86d4916b 0x1f5e2e386810fad 0x236c4cb88d908c1 0x1ac1a3802291b7) (w 0x92c11f804b074a 0x2f146444023933e 0x12e34082cd0586 0x8a11fc4a90e95)) (q (w 0x8e04389db0102 0xd1e09f81430e89 0xe9646289550f4d 0x1f9a340c5470f79) (w 0x279a340c6811702 0x10cc2aa47bd8896 0x43c52947e7855e 0xb2634082c8821f))))) (q (q (q (q (w 0x1e022bac5750ff5 0x105a1d2c3a5118a 0xab431448899112 0x166c2b7857491bf) (w 0x85c41648f78b2e 0xd463408350842f 0x113a24dc6810935 0x1a0440f444f8d02)) (q (w 0x20b63408882903f 0x2562441c6811265 0x1a044ad49258d02 0x255634089ac9267) (w 0x257247ac68111e9 0x1a044ce49598d02 0x36340800c92b7 0x28d2421c6811085))) (q (q (w 0x1a044bc495d8d02 0x26563408a1a92f3 0x28e24cec68114e1 0x1a044af49ad8d02) (w 0x1a36340868c92bf 0xd824dcc6811569 0x1a0459843618d02 0x27963408b4693af)) (q (w 0x2e8a4f3c6811755 0x1a0421549eb8d02 0x1ad634086b48857 0x2f3a503c681183d) (w 0x1a041d44a1b8d02 0xe8e34083a28753 0xb724b0c68112c1 0x1a041e742dd8d02)))) (q (q (q (w 0x170e34085c2879f 0x1b1a512c681195d 0x1a043a846c78d02 0xaa634082a88ea3) (w 0x255a51ac68114cd 0x1a044c049578d02 0x59e34081669303 0x22621c1c6810705)) (q (w 0x1a045d648998d02 0x1e34080069473 0x204a51bc681146d 0x1a0466648138d02) (w 0x294e3408abc94a3 0xf2250bc681142d 0x1a0451143c98d02 0x56634081589447))) (q (q (w 0x2b8a526c6811499 0x1a044c54a618d02 0x116e340845a9317 0x21c217dc68105f5) (w 0x1a0457c48718d02 0x29663408a5894cf 0x137a535c6811625 0x1a0444e44df8d02)) (q (w 0x2e340800a913b 0xb2a223c681088d 0x1a0423042cb8d02 0x1a0634088da88c3) (w 0xe4408c80af0235 0x236e2c3866a815f 0x29c61a083431559 0x144c5048ba514ad)))))) (q (q (q (q (q (w 0x24a43c14a578b8e 0x1b433486071352 0xcfc076887314c6 0x129c3d54a9f8682) (w 0x1eb43868181153e 0x21243d54aad8942 0xcfc03b817d10e6 0xf9460448738682)) (q (w 0x24fc3d5812b12c2 0x1e5c3778313153e 0x6d40d88b4f0f6a 0x26ac2b0860d02f2) (w 0x1b3c1eb880f03d2 0xc4e556870d10e6 0x2a7c3d58aad1091 0xc4c3d6870d0302))) (q (q (w 0x2b7c52187828627 0x16dc1fc8a248d9f 0x23c417f8a5890e7 0xd041a189309357) (w 0xc4e18987a89263 0x285a54fc9eb1735 0x1abc3d94aad834e 0x1bbc55687ad0866)) (q (w 0xcfc20a8a6301c2 0xc4c39584a90682 0x24c649886990cce 0x1cac49888150f55) (w 0x6643d649318626 0x192c24a89ab0e1a 0xd0419f84150cd2 0x1e5c3d586af0f66)))) (q (q (q (w 0x1cac25488490632 0x298e49887830626 0x1bbc3d681a714cd 0x299e25484390866) (w 0x198c49586a11289 0xabc533841514c6 0xd0419f83190f2e 0x21243d586af0f66)) (q (w 0x1e0c189872b0952 0x2ab43d649319262 0x1bbc33384150866 0x1ed453884ab0d32) (w 0x21243d987ab1262 0x12a41a0833f0d5e 0x1ea2189c3130e56 0xc4c255c7af0a92))) (q (q (w 0xd0419f83848627 0x1ec42a387a8870b 0x284c4f243138626 0xd261a484a1092a) (w 0x12c234cc4a911a9 0x8fc3d748d588fe 0x1ea4189876d0a92 0x24c61678aca8f5f)) (q (w 0x36421a87b30dde 0x1eac6428415070a 0xc4c3b68341067e 0xe161828a8c867f) (w 0x144c4f387830e1a 0x1ebc39580ad0f2e 0x12ac0fb8b9f04b6 0x1db220ac3130eda))))) (q (q (q (q (w 0x144e255831309ca 0xa943678b150f69 0x151c3d884150a26 0x1e5c3d7872b031a) (w 0x1eb4189876d015a 0x1a6c32585df0f52 0xd041a1825b0ad6 0x181c54e81628683)) (q (w 0x41c02d863e8687 0xd0c334833f1646 0x6341a0827901b2 0x2b43cb87af0e56) (w 0xc4c3b681f70f5a 0x16342e484a10956 0x41e189876d0956 0x316c58c81470385))) (q (q (w 0x6bc51d431383ea 0x1f7c18c879c867f 0x1efc65286da8683 0x107620e8790882b) (w 0x140a255c57d06a1 0x283454889550a22 0xd8e2c589c706c6 0x1b4c4b5823d1435)) (q (w 0x2b44398b2b0676 0x5e451d8c5c8a23 0x151c573815e8a27 0xcdc4d782468c7f) (w 0x243414a82a503ce 0x17fc30086350bb6 0x1dec13082e70c7e 0x34231fc0ad0a8e)))) (q (q (q (w 0x151c3bd80ed11b6 0x1f6c289863f015a 0x1fbc25082e70a8e 0x79c036887a8a27) (w 0x18fe1108b9f0492 0x144c3b7839f09c1 0x269a289c2e7015a 0x26340af41d983b2)) (q (w 0x7cc15085028d9f 0x7ce28b85c7059a 0x1b41a98b6b0a05 0x181c3318a770832) (w 0x7c42e386790cde 0x64434741f181da 0x216c1d184c48543 0xd4e25381ad092a))) (q (q (w 0x1f32166c2cd0421 0x15fc59c43a3957e 0xa9434085a88aff 0x1f6c439850f198e) (w 0x129c2e38547174e 0x4c44f785fd0c82 0x12a439887130f12 0x16a625087b90daa)) (q (w 0x1dcc1a680ed062d 0x1e2409880d109ca 0x190425487310e26 0x12842538ba70bfa) (w 0x148465d8772869b 0x1cc406882a50d1e 0x2e9c38987890952 0x19041a684a1094e))))))) (q (q (q (q (q (q (w 0x1e2409889ef0bfa 0x1ee425487310e26 0xa6436a85a90942 0x26921a6c4a10952) (w 0x15243f988d70866 0x171c165821089cb 0x19dc36e421183b6 0x324a165c54715ce)) (q (w 0x1fbc16585a98a8e 0x148402b805e8597 0x192c2e5876f015a 0x1cc03780ed01ca) (w 0x25f44d289bf0cf2 0x1b443e187c10866 0x1eec3a68785073e 0x3443f78c8f0596))) (q (q (w 0xd342548299094e 0x1be08384a10786 0x281c13888d91831 0x306c495898f0056) (w 0x13942a684a1094e 0xf04316847f18d6 0x1c7436f879f0262 0x129c06887930e76)) (q (w 0xd3425084a90532 0x23ec4ee407380de 0x157449085070b9a 0x1cf2138c4a10952) (w 0x9c42988535145a 0xa6403787270e02 0x34421984a10952 0xa72165c34d094e)))) (q (q (q (w 0x27ec14ec2790582 0x1c1c0fb857f1596 0x15fc14e8aca8ddf 0x312c3b4802b03ee) (w 0x32c427280d90dde 0x129c06884a900ee 0x36418282a2853b 0x313409884e58a42)) (q (w 0x1b2c36086db0d92 0x152416584bf053a 0xa6425b86790c0e 0x10cc03784a10952) (w 0x129c0688073069a 0x21d427286c8853b 0x15241d586db1382 0xf0436586c30262))) (q (q (w 0x10cc14e82cb96f2 0xa6425380d100e6 0x1ce1a684a10952 0x21546258c551809) (w 0x1e6402b83690c0a 0x3ac072876f015a 0x3442e380d901da 0x30b43a687bb094e)) (q (w 0x12a41cf870f0f0a 0x18344e9429d820e 0x57c2fe866f09cb 0xa641da83c7053a) (w 0xe7c616806f0942 0x1cc3e186d10952 0x1be25380d1069a 0x2b43cc805706d1))))) (q (q (q (q (w 0x215406c80ed0ede 0x10cc03784b7137e 0x30b43c2839f0f86 0x129c06885c700e6) (w 0xd3425084a90532 0x96c1c2879880df 0x3643b7829f015a 0x181c2ef8c4d139e)) (q (w 0x10b42cf8c6c80e7 0x25d214ec4b7096a 0x16cc00b856d14ba 0x12bc2cf850b061a) (w 0x41c3a687bb085a 0x167c2ad89ac86d3 0x2ba425987c508fe 0x1c3c14e83b506d2))) (q (q (w 0x7e44e681c2853b 0x14f441782470492 0x2a045e881c38442 0x1ff42168c6d03c6) (w 0xf0c3e084b7096a 0x1cc33c86bb053a 0x30b43c2870f073e 0x12a414c84a701a2)) (q (w 0x1ce037834d0942 0x151c54081c31879 0x70e2548c17191e 0x253c244842916a9) (w 0x70c2a38c7083c7 0xf0c25b84b5085a 0x70e25084a90532 0x214416a83f90641)))) (q (q (q (w 0xb5628d8b9d053b 0xb54244829d0e31 0x152425b842d0a36 0x171c3bb429d942a) (w 0xda628d8c17149e 0xda421682cb096d 0xa6425380d10a92 0x1bc1a684a10952)) (q (w 0x12a414c829d00e6 0x1bc03981c30942 0x3064188429d869a 0xbd2165c51b182e) (w 0x142c54d853113da 0x2de41e086cb0596 0x12cc25a842d076a 0xa6435d81c3053a))) (q (q (w 0x1bc1a684a10952 0xa7c3cd41c380e6 0x312c12d89cf01b2 0x1b5c00b8131189a) (w 0x2bbc36586c30d8a 0xa760838b790782 0x58409c843f096d 0x121438a87090e06)) (q (w 0x78c1cd848916aa 0x129c068829d096a 0xd3425084a90532 0x70c303807300de) (w 0x178c01d41e3820e 0x26404b85cf0412 0xe64059813901d6 0x123c03b89ef1962)))))) (q (q (q (q (q (w 0x1c5438487030d82 0x181c0398115166e 0x78c2d681c30bda 0x12dc2178431096a) (w 0xd3425084a90532 0xee08384a701a2 0x1e436286d71235 0x312c4f780eb01ca)) (q (w 0x3960838131189a 0x1d0c3a9807714d9 0x41c072878b0d96 0x2b4127872881cb) (w 0x98412f87250bae 0x872104c7330e42 0xd410482e9045a 0x5442ea8099012e))) (q (q (w 0x1c9c0998135029e 0x41c30f84a90e42 0xbac11782ee806b 0x1ccc39082090bae) (w 0x1ce450e8728812f 0x7fc129825115fa 0x22bc4cd4097812e 0x26456981530e52)) (q (w 0x305c01a8309012e 0x87201ac4a90e4e 0x98c17582ef0616 0x1c403a85d50266) (w 0x1b0c3a9861f006a 0x39439387210e66 0x12d4216803b090e 0xa6425380d1096e)))) (q (q (q (w 0x1bc1a684a10952 0x17b4303864b00e6 0x41c0f181c30bbe 0x26b4416855a806b) (w 0x301c1e082cb08be 0xd340f18035076a 0xe1201ac07300de 0x2b414f86cd04b6)) (q (w 0x312c4e780d90f36 0x1b0c3608131189a 0x24c446b403b8d96 0x312c2a480d90ed2) (w 0x1dc4f78cb114ee 0x265c46c896c80e3 0x1fbc4658b150d02 0x128425384a90b8e))) (q (q (w 0xec03980711186 0xd433c86070bbe 0x128414c834d00de 0x1c625484a701a2) (w 0x235c06c89310e0d 0x27bc6588a770a92 0xec0388b3700ee 0xd433c86070bbe)) (q (w 0x3441a6806f00e6 0x12842548299094e 0xee6658b36806b 0x1dc6588c4b17c5) (w 0x283c152816880df 0x1fba038cad30d1e 0xcd403887290a22 0x12dc33c864b0a92))))) (q (q (q (q (w 0x1c9c37283c1086a 0x323401d806f0e62 0xa6425380d10b8e 0x12a425080350372) (w 0x1ce21a84b680e3 0x1cc46168c6f0dc9 0x151c43987da80eb 0xa940b487da812f)) (q (w 0x1e744278cc704aa 0x152403987d9012e 0x552072c0d100ee 0x24c1278251019e) (w 0x17e41828ad30566 0x41c2fe86410bfe 0x1e7404b8ba68127 0x1f543c481310126))) (q (q (w 0xf041de83b90eaa 0x17f4337864101ca 0x15ec02582de812f 0x1bfc439802b07f2) (w 0x122463d893910a2 0x15242a3842d0746 0x1bd41e084b7096a 0x19bc03a85c7012e)) (q (w 0xa6401a80710bfa 0x12a425084a701a2 0x24c52f87988097 0x2ba41e283c70f8a) (w 0x1e141cf8073180e 0x2d6437887bb0e9a 0x129c068804b0f72 0xd425084a90532)))) (q (q (q (w 0x12e03885fd0cde 0x1c4c5bc80730dc5 0x1c42fe866f0096 0x12a414c84a701a2) (w 0x331a025c0350942 0x21e2038c79d0576 0x1c4056877304c2 0x1f7409885fd0c82)) (q (w 0x1ee43c4871310da 0x1d406f804b00e6 0x12a42508299006a 0x21d2038c4a701a2) (w 0x1c4c09880938756 0x34406f87b90f12 0x1c41da83c309ca 0x12a414c80d100ea))) (q (q (w 0x128401a804b16ae 0x14d41384071894e 0x12a439883c10e76 0x122446340758942) (w 0x1fbc03a873c812f 0x1cec2508731012e 0xec03787270952 0x34433c8607191a)) (q (w 0x12c5ab84a90532 0xee25384a1006a 0x1c437a8b250de1 0x129c0258b570076) (w 0xd425084a90532 0x26fc04980d08077 0x1b0c360813101be 0x1b4446886bf0d96))))))))) (q (q (q (q (q (q (q (q (w 0xa6401a803b0daa 0x129c06884a10952 0xcc415b822a8077 0x12e1aa82b309a6) (w 0x1f843d08483060a 0x41c52f89970eb2 0x1bc4cb87f480df 0x19941d5825680df)) (q (w 0x137402540718c02 0x120c3bd80ad0a42 0x1bc3f8875d0fca 0xeec1df83b50a92) (w 0x19bc57484b30c82 0x129c06880710bfa 0x15e439e404b820e 0x1e42037c4a917ee))) (q (q (w 0x12c2a4878f132e 0x17f43378ae900de 0x235a025c3bf076a 0x1c9c4c28549132e) (w 0x14c42e0407581a2 0x2ba4338888b1536 0x1d42b2806f0912 0x344254804b069e)) (q (w 0x12e1df83b5094e 0x1c6c2a489970e31 0x12e1df83b50096 0x265c037c5490df1) (w 0xed41df804b0df6 0x86c50086ec8097 0x312c1bf82f3015a 0x1b8c37281311352)))) (q (q (q (w 0x24e25384a90dd6 0x28b43948a5f0e79 0x2d1415285310542 0x192c2b288c302d2) (w 0x33e25b86790c0e 0x5a40f387c90ed1 0x1b4287824b0b06 0x15240b183d511ae)) (q (w 0x1c9c5f18075137e 0xec25380d10952 0x181c2ef80930c62 0x1d602584b70cf2) (w 0x79c0fb82a514f5 0x235c036824b02d2 0x37c4df854902c6 0x24c03a80cf166e))) (q (q (w 0x181c25380d10952 0x12dc33c85df0c62 0x19e430383270096 0x129c254804b096e) (w 0x12dc25f87ee8097 0x29dc036892880eb 0x125460287da8127 0xb2436e40cf88fe)) (q (w 0x22dc0c0817d0fb6 0x24fa072c71b0e72 0x37427087a309ba 0x53e3c8873918fe) (w 0x161419f80350b91 0x2dcc43186b882a7 0x13820aac03b035e 0x55442487cf01da))))) (q (q (q (q (w 0x1bec3c8873901ca 0x1f020aac12b029e 0x116c36e817d13de 0x1f6c31d84a10c0a) (w 0x5543fc801715c2 0x1c6c39c87e50eba 0x53c37d879104c2 0x41c095813f028e)) (q (w 0x240c253845082ab 0xd5447887cf13e6 0x18cc3028641139e 0x137425d83850c76) (w 0x53c37d81550f46 0x1ce406380bf0256 0x984271871b027e 0x51e3bd81470f22))) (q (q (w 0x1b740aac4a108b5 0x9e40a341b98fb6 0x31664780c5017e 0x22dc0c0817d0371) (w 0x28120a3c71b0e72 0x1fdc3bd87a309ba 0x70e13f83368373 0x9a444d8bc11879)) (q (w 0x2a620f1c8f90386 0x27cc0f181c30632 0x29da0e1c28d054a 0x16645d783b101ca) (w 0x181433386a10832 0x70c4f1862f10d2 0x1f0412d87f71926 0x12a439c80ed0942)))) (q (q (q (w 0x1ca072c4a70f9e 0x31744198257075a 0x199c30287390df6 0x20e43c841c390aa) (w 0x7f4271892907e6 0x188412c81ff039e 0x172c2ea824b0436 0x144036807b05e6)) (q (w 0x2bb4658832f046a 0x140c68333160a 0x1f6c3e0875d0156 0x1814076828d0942) (w 0x190431586950c5e 0x12a439c89e310d2 0x14608384a70f9e 0xcfc36e818b1961))) (q (q (w 0x181402887a30386 0x1f6c3e089e30c5e 0x12a439c80ed0942 0x1462c984a70f9e) (w 0x16fa0e1c4a9028d 0x30f46098b9f09de 0x9a42a487f10a2e 0x1f0425487390f9e)) (q (w 0x73e12d80e5094e 0x170c3fc80170e35 0x70c0e7879104fe 0xa942d385a50702) (w 0x1d7414680e500a2 0x1f6c2e3825b0fca 0x41c25487390942 0x1f3c52386fa802f)))))) (q (q (q (q (q (w 0x323a028c7db031a 0x1e8c0288bcb0fae 0x5c3bd80ad04ce 0x128425487c10e72) (w 0x140048ac5094e 0x2b9c1518c8e802f 0x1e8c3c8814709ba 0x149412340e5815a)) (q (w 0x16340fb837708fa 0x32400280c5191e 0x323c35781b88387 0x69c3ed847708fe) (w 0x18b20e7c1790c9e 0x109423b87db08fe 0x2b9c03b86a90ff2 0x1e4438d81cf0e72))) (q (q (w 0x24040bc86dd0f82 0xb120e7c0c5000a 0x96c0f1c71b028e 0x6bc0dc41ff8e72) (w 0x51c3ed847f0706 0xb244c18477008a 0x3b40ff87f91372 0x3140e789b50e72)) (q (w 0x2456280bd04b6 0x1dec3c880c9000a 0x70c136827d03b6 0x10943ed40458f9e) (w 0x21543508beb167a 0xa441d5862f10d2 0x1abc3fb82b11102 0x1e44647847708fe)))) (q (q (q (w 0x205c37d87cf0f82 0x32412d80c50ef6 0x11600b80450f9e 0x11602280171921) (w 0x245628361191d 0x1140dcc0c9000a 0x78c39c4045818a 0x5e40b881468387)) (q (w 0x6e606281b8839f 0x150c11387cb0a51 0x260c1348a19187a 0x1fda0f1c0c50192) (w 0x11fc38d82fd0d5e 0x23e43d187f90ef6 0x9ac49a81cf1532 0x32400b804503c6))) (q (q (w 0x3140028009158a 0x172426887f6839f 0xbfc2de8a050a52 0x1e8c0cc84c1044e) (w 0x109418c871b0fb6 0x1dec49a847f039e 0x5c06280c904d6 0x5e0dc87cf008a)) (q (w 0x18a20cccbaf0fed 0x1120c2c0dd030a 0xab40c240458502 0x3d607a842a830b) (w 0x2544204858710f9 0x2b1425384f506c2 0x6e606480050012 0x2a5a0e7c0c50981))))) (q (q (q (q (w 0x13342df41e3818a 0x323c34a89290ace 0x1ce41798a770bfe 0x302448a816b0f9e) (w 0x16ec0dc877b08ee 0x5c0e382f10ada 0x73c0f1825b0192 0x5e0628009000a)) (q (w 0x1456280e50089 0x323a022c0170012 0x1e8a072c0f304f2 0x18d440f83850366) (w 0x26a43fc85ff092a 0x1ce438d81470386 0x5ae00b8791018a 0x1bec0a7cae7029d))) (q (q (w 0x1dec13080ed02d6 0x1ce400b87911922 0xebc419416b8f9e 0x2b43bd807500e2) (w 0x14449181870f46 0x1f3c39c87c10df6 0x217c1c240518fb6 0x1abc6494071989a)) (q (w 0x307420c41b9991e 0x1d40e7c3ab075e 0x6e40a3807581da 0x1f6c3e787390f82) (w 0x235423b41b982d6 0x105c20c83dd0756 0x396072877a83c7 0x1140b580510372)))) (q (q (q (w 0x1bec0a7877a82d7 0x260c1b080f50ab2 0xfac647858b08ee 0x5c062800902d6) (w 0x1e8c0a98c9281eb 0x1c6c0a3807100ea 0x1e443e0826101da 0x1443ed87cf0e72)) (q (w 0x3d400b84a70942 0x14402280e5191e 0x11607a84a70942 0xce083803300c5) (w 0x36440b84df0f9d 0x1c6a031cc8f008a 0x243443486410542 0x1e4408a82ad00c6))) (q (q (w 0x1a3a072c77b002e 0x1abc4f940f58bc2 0x4d42188c22829f 0x215445784b7096a) (w 0x190432480ef0c66 0xf0c0a7868f01ea 0x1c6c26e87cf0fb6 0x229c26f8179034e)) (q (w 0x39437d80f1112e 0x1f943ae80ab0ef6 0x12a400b8791018a 0x41c3d18045191e) (w 0x1142548c908157 0x248c0f187ce81cb 0x3144a384df0fb6 0x18bc42a86670f82))))))) (q (q (q (q (q (q (w 0x5c3c88063121a 0x1abc3fb86fb0562 0x1142548c8f0156 0x33a0a7c0e50ef6) (w 0x11dc3e78b3d008e 0x1a840a780c3020a 0x2434317886910aa 0x31437d80630562)) (q (w 0x1fdc3bd80170f22 0x12a464780e50d5e 0x3c43274017808a 0x12a407280ab002e) (w 0x29da00bc0c5008a 0x131a031c8f11002 0x2ae2508957093a 0x174a062c89d1249))) (q (q (w 0x41c2ea40cf820e 0x416083869081cb 0x189a0a7c1070689 0x41c4474153820e) (w 0x6e6083865682d7 0x173a0f1c1070b95 0x41c55141ff820e 0x8ae08385088413)) (q (w 0x1a22096c1070259 0x41c5194235820e 0x9560838bfa84a7 0x84a131c1070725) (w 0x41c59a4213820e 0x4e083801284cf 0x1f2134c1070ea5 0x41c513407d820e)))) (q (q (q (w 0x26e083809a84d7 0x2ea111c1070445 0x41c05740bb820e 0x41e17380d0815f) (w 0x25da136c0ad14f1 0x17a405442718942 0xa062528ab08153 0x294a148c4a10ea1)) (q (w 0x16142db429d8b0a 0xa862c28872853f 0x30ca151c187148d 0x128414542b3815a) (w 0x20e04180a88517 0x2aea164c493173d 0x163451842cb815a 0xbd624488e685e3))) (q (q (w 0x58c33183ad0831 0x37c3fd8763062a 0xa8c37f4311876a 0x1e9c17380d10f8a) (w 0x3cc1144327815a 0xb3c45f81fb1596 0x1f4c25f877e8453 0x1b406c81628663)) (q (w 0x2e7416782291596 0x12dc33c86070662 0x12a439e84a70f8a 0xb5421684a10fbe) (w 0xa843d382a30dfe 0x1f4c2a387f9107e 0x1f14254873d094e 0x8a627184a10fbe))))) (q (q (q (q (w 0x1b8437f833f0f4d 0x62e0c58187031a 0x1f7c0c582291739 0x62e254873d0942) (w 0x2e0c33c81f70685 0x1e9c0c68a4900e6 0x1072114c0df015a 0xc9c11483bf0622)) (q (w 0x6343e287d30dfe 0x2182114c0ad0f4e 0x3ce07980fd00b6 0x2b2c5e5827d0fad) (w 0x2e740fb80f304f2 0x1f7c254873d0452 0x1284253818b0aea 0x13bc1a186aa81e7))) (q (q (w 0x2f1c2838ab913be 0x2bbc407899f0ac2 0x3b42ba85c7076a 0x1cf40c684a70fa6) (w 0xabc25087df0952 0x62c3fd80f30efe 0x1f7c0c682af123a 0x12840c585750ff6)) (q (w 0x1cf4079877f01da 0x3f625387d30952 0x1f4c3bf80ed1239 0xcec33a8b648453) (w 0x2bbc2af8c51035e 0x27ac19b4279876a 0x7c409882a50f2a 0x9e425b89bf0452)))) (q (q (q (w 0x3b43ef871f16ee 0x92a0f8c7d30efe 0x1aac0f3860717be 0x1584283859b1216) (w 0x61c1588229076a 0x3f43d381f10dfe 0x1f7c254873d0fa6 0x129c0c585750ff6)) (q (w 0x3f6079877f0942 0x1bfc53b8c51129d 0xabc15886070f4e 0x1f1c1148679054a) (w 0x1f4c07e87f9077e 0x1fec3ef87c50e7a 0x1dfc253818b0aea 0x12a42508c4f01e6))) (q (q (w 0x7dc4a640f3973a 0x61e157875a81fb 0x1ec109812d04cd 0x5ac39a816302be) (w 0xe3c0c68b870372 0x1fb422e89ad0fbe 0xf841ef842d0eca 0x62e15187c4825b)) (q (w 0x15243fa89c512f5 0x1bfc0c587df12b2 0xebc4de418b8f8a 0x4b43ef8889031a) (w 0x10b43e2818b08ba 0x2bbc0d08806825b 0x14178418b811e 0xe7a0c6c027191e)))))) (q (q (q (q (q (w 0x24120d0c8d70a92 0x7c619782eb054a 0xe94109c3491125 0x18d432081f105fe) (w 0x6840b085ff0bfa 0x106c64e88c3015a 0xbc40fa818d119a 0x2140458005004e)) (q (w 0x7d445280ad00da 0x32742028b9c804f 0x32740d08910810b 0x12544c7418d919a) (w 0x7d4013824a83e3 0xba402a82ea804f 0xdbc04a803880ab 0x1f0c15886f08073))) (q (q (w 0x8a608a86d8812b 0x5e42a480230e31 0x31dc1148193022a 0x64e08a84ad0152) (w 0x165a114cc530e9d 0x984593856711fa 0x218c36f8aeb099a 0xcec11e8c450a0e)) (q (w 0x15bc373859684cf 0x99c0cb871d0e3e 0xcec28382e105fe 0x6ac4318c45103a) (w 0x1a415282d105b6 0x5e436c84f1015a 0x6ae55986d909b6 0x99e0d586130db9)))) (q (q (q (w 0x6ac133819710d5 0x6ae25688a3032f 0x5e4133c4a907e1 0x12b40c989910356) (w 0xb5621989a284f3 0xac45d781931021 0x1dec3fb86fb0fb6 0x1ee40c981ec85e3)) (q (w 0xc4615885930a8e 0xbc43c883ab1101 0xbc62c981150f82 0x32ac3c283a70b31) (w 0xac42c982f10a8e 0x151c0cc42f181c2 0x14d43f741999956 0xcc62738566864f))) (q (q (w 0xcd615880dd1375 0xcd21a2c5891595 0x20d4478433584c2 0x79c147434d915e) (w 0x86c19b8247054a 0x18ec45782ef05fe 0x1baa147c2610c5e 0xa6e3c98c610536)) (q (w 0x1b621a7cc470e4d 0x20e0c984ad0106 0x1b521aac4a30de9 0xd54389818f0102) (w 0x63c36a84b90106 0xd540bc84a70e26 0xdec29943618106 0x11c16583698b0e))))) (q (q (q (q (w 0x5e425384c900ca 0xb2a023c3610502 0x5e40238449018a 0x2582023c06506c2) (w 0x11244c582819606 0x30ea1b0c4a70596 0x10c40e817b1652 0x11c041835506c2)) (q (w 0x27540bc833b0506 0x249424d84c48087 0x10c05583cd07a6 0x11c0c18179094e) (w 0x184a021c0470152 0x21ac3f7804782fa 0x2c0944083828e 0x220c0f740038006))) (q (q (w 0x92005c4a706ce 0xc005800701fe 0x19ac2c5851d188a 0xd2c05189711786) (w 0x102c1ff849506d2 0x1314264808311ea 0x129c0bc80430896 0x10a001c04302aa)) (q (w 0x182a003c17909e2 0x2724486400b8466 0x2bf40c08bd8804b 0x114c35d40839876) (w 0x313c1a7848911c6 0x20c39d8863103a 0x5e415282d705b6 0xbfc02180ad00d2)))) (q (q (q (w 0x1c040018731147e 0x1c04140ab9766 0xf9c0ea40078006 0x2e9c2c58081133e) (w 0x162c0184083894e 0x152438c8831048e 0x60438780ad094e 0x15741e784450106)) (q (w 0x8f405580430abe 0x28fc00380030486 0x2ac0c0886a800f 0xc0038c0d000e) (w 0x10b42cc4007823a 0xc00382988063 0x1e343800c8007 0x1c5ee83531211))) (q (q (w 0x213402c886315e6 0xc27c84a71542 0x3ec4da81790086 0x1e02184a70006) (w 0x2b416b81fd17a9 0xcec11e82468107 0x162c0fe8083001a 0x129c550884d00b2)) (q (w 0xc08e833d05ae 0x20e0218179015a 0x79c45582e1161d 0xbfc11e8a7f048e) (w 0x3456a82a50256 0x1a408e833d05ae 0x2a8406387bd015a 0x5e402184a70106)))))))) (q (q (q (q (q (q (w 0x20e0bc833b0006 0x75451f814511d5 0x213402c833d0106 0x129c0018aa102f2) (w 0x2132003c0070086 0x10c00180070116 0x129c0ba400382f2 0x1e085808b02f2)) (q (w 0x974366818f0e15 0x1665af87d88087 0x20e00380030835 0xc041803d1515) (w 0xc545403d800e 0x22f42624083800e 0x3fc22581270242 0x140bc84a70106))) (q (q (w 0xc5c74005807a 0x160038005007b 0x1e54581550835 0x5c201ec03d0006) (w 0x9744484083894e 0x13242488a6113ae 0x5e425384c512e2 0x9743a440ab8006)) (q (w 0x249422386c70716 0x22c400280ab0882 0xc0bc808301f6 0x128c12289b48107) (w 0x19540ca8191001e 0x129c041814310ba 0x5e445880050006 0x11ac4ca8228801f)))) (q (q (q (w 0x5e445880050286 0x9140b8400f801e 0x1425386550322 0x972041c1791162) (w 0x5e4041884b15b2 0x63c56c86cc8107 0x1c2c3a4884b0946 0x22c400280030106)) (q (w 0x1d5a007c00f02f2 0x3ec0b7807f0c9a 0xc25384cb1146 0x3c0bc88b1000a) (w 0x1934484407f807a 0x22c4007807f0286 0x140018179007a 0x1a7c2a480588007))) (q (q (w 0x151c00b8228800b 0x10641b584b6801f 0xf6242825504d2 0xed402cc85500e5) (w 0x27ac512833680ff 0xebc4604083822e 0x2ae25f80730756 0x252414a88ef0b61)) (q (w 0x1dbc0f381d301da 0xfec45288ad0f8a 0x2824647880916d2 0x14c417f868d160e) (w 0x24ec2608aa704b6 0x4ec2e38227152e 0xab41be870e818f 0x25b207dc4a10f72))))) (q (q (q (q (w 0x3fe2e385a30afa 0xc82085c5490745 0xac42883f9050e 0x152449183a31272) (w 0x2d5c21688b50a8e 0x33244674117894e 0x48611686ce823b 0x171c11389a10b55)) (q (w 0x45e2508116824f 0x342000c0010f39 0x4a08ec4a7023a 0x4e432586070bea) (w 0x4e03989bf0cf2 0x1e943e182a30e75 0x27dc17f8b4c8253 0x204433c856d0c96))) (q (q (w 0xaec30683b500e6 0x5be05684a90252 0x5401c85e50bdd 0x105c20c80b101a6) (w 0x120419981190236 0xc3c32585f50cc6 0x1aac3508a731022 0x25942b78a8306fa)) (q (w 0x4a415d816f01e6 0x2bf200ac0ad0952 0x230c2bf802b068a 0x14400a80d901be) (w 0x4a425382bb0aaa 0x2b408b811d0952 0x166c2838cb8802b 0xd0c33486ab0832)))) (q (q (q (w 0x2e9c06f82bb03ee 0x5439887dd0f72 0x45c08e84a9113e 0x21a41da8314802b) (w 0x1f0a01cc90d0026 0x2c63be873b0156 0x4c433d83ab137d 0xcdc13687070ed2)) (q (w 0x16bc2a487790056 0xac413d876f0e4a 0x12a4058837f054a 0x45c2538015009e) (w 0x1dbc01c878481a7 0xa8c02887bb0e9a 0xdfc02781170aaa 0x2ac3c24039894e))) (q (q (w 0xc7c20f41198ed2 0x1c1a08dca1d14b2 0x46c079811d812e 0x1dac2a487790056) (w 0x4a6253876f0b5e 0x6c03980af0965 0x264c09c85f310aa 0xcd43dd874d0c5e)) (q (w 0x2ac43f890d04c2 0xdfc01c81190252 0x5402784a90162 0xe60698117094e) (w 0x26ac2af807f0c91 0x3ec07940738a6a 0xa8c028876f00e6 0x13c25480b10aaa)))))) (q (q (q (q (q (w 0x34c08b84a7002a 0x1de40158a9e80ff 0x1dbc2d7876b0a92 0xc640f640af894e) (w 0x1fc05780ab0f32 0x5402781170072 0x18ba01cc0d3094e 0x21fc48683ab00b2)) (q (w 0x3cc359864480b3 0x2e6a039c07315be 0x1cc394807f9456 0x1cb43f780590e4e) (w 0x2c406980390e4a 0x12a41bf804f022e 0x264a01cc015094e 0x1ce43f82610762))) (q (q (w 0x19044b28adf0681 0x24c30085fd1016 0x1ee415880730f12 0xe439887dd0ee6) (w 0x5402784a906fe 0x2a200ac4a7022e 0x128400a80398952 0x58c0fb8a9c802b)) (q (w 0x1bcc08b80110e6a 0x543b386f5094e 0x58c1d784b680e7 0x105a057c735097e) (w 0x202c2ed8665030e 0x2bc03986e88163 0x1b9425386f3022e 0x12843b386f50de2)))) (q (q (q (w 0x183437d4073802a 0xd6c4cc83b5077e 0x5403986ec81a7 0x1b94565801080e7) (w 0x12843b3837f01b2 0x46600a86f1094e 0x186c17281570021 0x151c37d85350232)) (q (w 0x12843b386f10dca 0x1cc1bf80150dda 0xa945654119894e 0x1baa094c4a70022) (w 0x166418386ab0a02 0x45c2b781291506 0x3cc00a87670dfa 0x1cc06c837f0232))) (q (q (w 0x129c37284a10de2 0x1ce25480150dda 0x157c32483b514b5 0x261c52c41199356) (w 0x29a42a386fb02ae 0x12a41bf80d30df2 0x1bd405686f3022e 0x5425380730942)) (q (w 0xe2069c0150de2 0x1b8a069c0d30942 0x1ba437e84bf0ca2 0x1bd405486e5015a) (w 0x1bcc06986ff0942 0x12a408b8015094e 0x5600a86f100e6 0x15ec23382f91821))))) (q (q (q (q (w 0x5425385c70636 0x129c0b440738942 0x4445de40d3802a 0xd7c1044111868a) (w 0x19943378419007a 0x45c30085fd065a 0x171c166403d802a 0x5a650988928253)) (q (w 0x149418385510d9d 0x23cc1fe87850436 0xdd423185050a8e 0x4446088c57025a) (w 0x2114493842100a2 0xd1407e82c30092 0x542e3852103ee 0x129c06884a102b6))) (q (q (w 0x3ee07d87988223 0x2ac3ce88df0f11 0x5a41f780f301f6 0x171c28780db08ea) (w 0x37c2508015022e 0x2ae0ed84a701a2 0x4dc4a0801b00f9 0x2c14009887f0272)) (q (w 0x1e643dc88bb055a 0x151c13087bb0e9a 0x56c02885af0a8a 0x2ac009c0d101be) (w 0x37c25081170222 0x1f5a055c4a701a2 0x34a06dc4a703e6 0x36c009802b05be)))) (q (w 0x128400a81170156 0x143c2094013894e 0x22a42378aa68157 0x77c0558543044e) (w 0x1cc069c12716e2 0x1ce2508015094e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74961665822243225328615488),(1,1761313),(2,1035951072483721249),(3,123707944321057),(5,33853944681719847442513954),(6,98967590600851),(7,131950657454159),(8,569520125813204011401949216799),(9,571995702848676679980075442201),(10,16644825240),(11,16107331696),(16,14362001441),(17,1040419485524361361),(18,11437850608392894603286),(19,15100993671),(20,16644530296),(21,132506655047849),(22,135801901146166),(24,1693472765024043064),(25,203543699298621527954084307097896719574600089744842766),(26,122608029999248),(27,693282995252667918627511648273),(28,123160268832801),(29,14966800528),(30,14413592708169303315789761717741625349244016947042804281073686),(31,19647110820264355939172366),(33,864774701002792985),(34,131951999737968),(35,648580470963167261),(36,1103504516534673574),(37,616561544041436288371787423776),(39,14362787926),(40,8855446079355464384624),(42,1414163272303001611),(43,105558351257659),(44,16118674516362671603517557238237700118),(45,1360011),(46,105558351028255),(47,7870367244415686452791706793541649),(48,8191345276106266886290),(49,299607786041985620508739362830),(50,14429937823),(52,12214255649),(55,126454038388760),(56,29318849468124207614500886),(57,1040454122019922072),(58,4868169523248513226382540781387807),(62,23575307942155871548686342),(63,1008912431953723422),(64,1187979),(65,136902151200936),(66,623991299897134734488310775840),(68,1302667),(73,10552379831124628865055),(74,1116976275706552375),(75,37783396411920545747304477),(77,963203790936997240536834424849),(78,65288783350142316842197135),(81,1013431425616298014),(82,9150449855604658192552),(83,824242854582894678),(84,123155906756641),(85,9187564043226112811189),(86,1581239),(87,1967611635298177712997310776205334),(88,127243907022870158676254742),(90,2028471242300489109506482273075206),(91,111838700131437837594312788),(92,132506654998697),(93,7707625170971151930717703263191068),(98,139103322185943),(99,68312536898341221383651359),(102,126034796605192810220724249),(103,1823976541990764550),(104,14362820694),(105,5111783784083516294721841004978328),(107,65289816399337291370348680),(114,1841990940500246534),(121,16913260668),(122,19647221536770239666298902),(126,1121528813870047413),(127,9298280537015145136309),(129,824252750724522122),(130,1012721393541430119660534218762),(131,14362001467),(133,8486511197880870182991),(135,1108003718316875911),(136,4685788795922860083180751961710614),(137,131953609793590),(139,14966521945),(140,5132046388153896076777661701480480),(141,9335137974922316677174),(142,450647957696290340609028702240),(143,15436283928),(144,148570638178068547569256185878),(147,1121518917258797237),(148,1121518915245498537),(157,124257364713626),(163,131951999451169),(164,102265185853575),(165,14020088512495348850715),(166,16107372568),(167,1805998431794724936),(169,1824012830304206920),(170,15100747921),(171,139104396042409),(172,136905372737696),(178,37781108803954885181751310),(179,1121520016703488200),(181,1747451636638908488),(182,87971601760395),(194,4611978784842451247129),(196,711652313672458273),(197,623959260079304414858322509841),(198,569510453373516825803631181856),(201,6509830169),(203,106112536551457),(204,138555110064245),(205,463040957250092078143455363103),(206,8486502173637977514081),(208,126456320737307),(213,9664471073),(220,1837523629186318408),(225,72541378911016572732981270),(226,94018043199622),(227,842273747645841542),(228,1135039057291722886),(231,217903744039531901117022855190),(232,14905419600110310195234),(233,16644882552),(235,66498890031615083761713286),(236,15436529837),(238,9187564038826791084185),(240,16980517037),(241,1751918947952836614),(242,23757373539),(244,1085491220154286240),(245,1324114368224616454),(248,139104395993269),(253,1121523313090437255),(255,1769933346462318598),(260,15089702383366206349318),(262,511825889608668848169087311724323287924790),(263,15435685916),(264,8523400167037580157081),(265,139104395993276),(266,4482947376886669760739649415938182),(267,132504909979817),(268,576945347090337350419834077318),(270,163830185680906),(271,132506654916777),(273,2535548817784198423395765091368994),(274,277328794306833002863205351458),(276,131951194357894),(277,299613227610234533879222730786),(282,4132561611054912176172),(283,122058005798966),(285,1414190210337841178),(287,15503646879),(288,130304208887976),(294,127005002817671),(297,14942425704640249831496),(298,15053106169082507141192),(299,12618009843414642122777),(302,83572547919905),(305,14351814606019314769930),(307,87971601784977),(308,15052993577442018517068),(309,1010265462141132823407404638240),(311,1139531664219070610),(312,123709823721632),(315,1819518574713471015),(316,105563787370529),(317,1116998272919207993),(319,103916332564659),(320,8302034753797106442385),(322,1292635901755064352),(325,76473598080715931871019216),(327,1927646747346526234),(328,1139543211977146528),(329,7932964726946336424000),(331,1013430876934234265),(332,123155906691105),(333,5030498141343689653481935330533408),(334,9187564043223227007144),(335,136905372786872),(336,136905372786881),(337,3579060206902305873945),(340,1139522869333844115),(345,549708852911251646710138282073),(350,1108012515953549478),(351,1860034480363323414),(354,37781108803955435071840278),(355,139102651064474),(356,132506655113389),(357,9298276011972557537432),(362,10588976087196347531296),(364,1121528813333258409),(366,1121498023584948377),(368,837748702038147105),(369,1108004270019068102),(376,41875550200183085762993939920110149657),(377,1392655),(378,309520072249075010235386822685),(379,12987016787981636984849),(381,596755109203981646931562733598),(382,37783396389389902958297117),(388,1414162722144362522),(392,76170591322064343110443033),(393,124257364795559),(395,10589300325476649353238),(396,16980123835),(400,12081004712),(402,1035907084434268175),(403,139104127008798),(406,5821668117791996939387748397580320),(408,13651113089833116254247),(410,36572183006858804033962009),(412,139104395665577),(415,136902150922385),(419,837756952268292154),(420,139104395993289),(421,8892344075503443116185),(422,36572404390320531703070746),(423,837756398619541537),(424,14228750536),(433,596756922592963301793961427079),(438,124259713859789),(441,1008921229187932304),(443,9076838540038198575238),(444,1013393482733314071),(447,963870386419859479),(450,11584848044704326213661),(458,36574286156377732552253472),(462,614076294640027436117242904608),(463,102265185222683),(464,93702598165047054264844328),(466,138551351525437),(467,1697889498870243350),(468,132506655138013),(481,131956428898385),(484,9187523506430144848025),(487,132505379938449),(492,136355548954703),(497,111838108754747074437070866),(502,999916778577674386),(503,14564114486),(505,123324084749819052225364018),(508,136905372786861),(509,128108541165738),(514,37782916774043986778521632),(515,15168258235),(522,86446682253294318181933082),(525,105563720646689),(527,819754099772031030),(529,9334921783996650299422),(551,119311441690777),(553,1950091627960139831),(560,72846304036469089494532296),(562,614086269754220192650973413528),(568,9150621010532305518689),(569,999920078119682250),(582,131951596527640),(587,5132066198220639748156705941659800),(588,623996741465626863683108290615),(597,1121531011081502901),(606,13872636159300540751900),(607,106690950599804599530684447),(608,12617998490),(613,123158188458017),(615,16644964472),(616,16712130787),(624,58332847759922129178673174),(632,106114214789273),(636,1139516820744831129),(637,19647258430245742634549270),(638,9187586566722344992982),(639,7932852140254388469906),(646,13282160193960348811304),(649,5050914269932858516424024391933974),(650,1116958682245226523),(655,15503450247),(656,15503646784),(661,136905775481002),(667,16174915729),(668,132506654711978),(669,16980222139),(671,139104597450845),(672,767590531065842693005772259353),(674,16107651130),(677,222108865839182),(682,36574175444400737622622240),(683,105563720261665),(692,1666400589724663858),(696,8195009592078115662199137635729442),(697,1085491220019667089),(699,19647258443769187041280026),(703,16174735533),(704,1135044010798751913),(718,9335174030106943537182),(720,9150449853955188408377),(724,9150666047630170857551),(727,16107618358),(732,1004403334365520010),(736,1062936379988254750),(742,139104865886413),(744,14315123789751604543522),(748,37783396411922746716946464),(749,3449143),(750,299616552193190517850000261152),(751,3547451),(757,3481873),(760,3449113),(763,19647221500728248306376718),(765,1445688469694644279),(766,3383583),(770,3514655),(771,3547423),(772,14499591230488700059682),(773,33853944681719847509622818),(774,16980517072),(775,2398346977999235506208),(776,999920073891307667),(779,16175087821),(785,126458267099283),(788,37781330205429911982964758),(792,3547447),(793,3383611),(794,3416379),(798,13872496542762679066649),(799,52289251679527006711832598),(805,3547457),(809,1080944184179867760),(812,3383631),(813,3481935),(814,3187027),(817,3383639),(818,3449175),(819,3514711),(822,1116972981198831736),(827,3579064710499651502097),(833,277330306866150144393750085666),(837,11409809553),(838,98968060395688),(839,11806208973589243494429),(841,227056936566834),(843,3449203),(844,14765252747),(846,1013431976714698841),(849,1121528813870080173),(850,37783396371375504717447200),(851,999886538786676871),(852,37781108803955435071840270),(854,12952510521),(855,16711999710),(858,1139547060267384985),(859,14057504466034205032536),(862,3383667),(871,18136064199188913963876374),(873,126456052400296),(891,810742502202212376),(898,12618009843415447429145),(904,116010692018355),(907,36574286084317389668155447),(913,11409776786),(923,8486322015906839584791),(928,819735405792378934),(930,837749804301860922),(932,864771402066083904),(933,15503966391),(935,80273610948686),(939,1008886590141939808),(943,1135012665723953216),(947,1008889883777048600),(952,132506990731434),(963,9150593984536695742522),(966,837768498281513018),(973,819734300642762767),(975,1116971880478400527),(1000,9297996782746467500110),(1003,8523400182430743036072),(1009,1711498158918238268),(1011,36574175444400187866800160),(1013,122607828803737),(1015,16107421726),(1022,1884273),(1023,1085497268072161425),(1025,33853944758281041174921250),(1026,9150621011629736468569),(1028,139104396001467),(1029,3449209),(1030,309521584107429388863228280864),(1031,132506654941329),(1032,36574286124865180886564896),(1033,8228090130621636223126),(1034,15503909023),(1035,8855256894083166822423),(1036,3088695),(1037,2892091),(1040,126456051654710),(1041,132506722066603),(1042,1080969471201878075),(1043,124825907809688310046449686),(1044,11437526296992653131814),(1045,12282085511),(1046,16980353224),(1051,1445688469694595114),(1052,309514328670813196232205615135),(1053,995401079087431744),(1054,37783396411922746649804832),(1056,19647258394216945615552526),(1057,1139547610761756872),(1058,1107989424464371878),(1059,3121505),(1060,15503966423),(1064,1121528813870317752),(1065,4612208495364367941682),(1066,3514721),(1067,2892097),(1068,29319845686888028321480733),(1072,1134987379708313724),(1073,139101174341792),(1074,15503646890),(1075,29319845722916825407553568),(1076,3383607),(1077,1966108),(1079,26599578080275080573018134),(1080,139104395993248),(1082,26599578080260235488083990),(1083,15200680120022312009760),(1090,1396148323769171990),(1091,9150593984536427307062),(1093,3416445),(1094,9150593972441799458873),(1096,16107700288),(1097,139104395788476),(1098,122056529404043),(1099,87971601784979),(1100,1139547611097301070),(1104,968374535870177414),(1105,123158188392481),(1106,1532070),(1110,1121531563320606904),(1111,1414163272303042586),(1113,68010231755542662560481310),(1114,1008923974476439630),(1116,123708011643033),(1120,26599578080260235488075790),(1121,15436333086),(1122,138550947881021),(1124,19647110820264355939139598),(1125,136904835317790),(1126,15436611648),(1127,15436791894),(1129,1117025214578606248),(1132,123159598211216),(1133,2040023),(1134,13557538989),(1136,1116998273120780461),(1137,1711436585998450748),(1138,37783211994006760236449824),(1139,37783211921949166198521888),(1140,3039543),(1141,1135011022429954220),(1142,1008911880251703329),(1144,11806461178467179749408),(1146,132506252378321),(1147,931007081019835672894481694776),(1148,1884387),(1149,1135043456143368222),(1151,1116992767508553756),(1153,135797739929686),(1155,1116958684795772945),(1158,1396148323836420118),(1159,1116976274834137143),(1161,1135013221453201577),(1163,1414162722278686746),(1164,8264907041627370348595),(1167,74961665682618988334882871),(1168,1085497267602423952),(1172,1532046),(1173,139104597450972),(1174,7084369466306188484638),(1175,9150598470542459920441),(1177,609134509523300706304889806998),(1178,999920077649698963),(1179,11141374097),(1181,15839543483),(1182,15436890285),(1185,122607896027271),(1187,1013416029702013078),(1189,1112477079562272846),(1191,9297870661063897899023),(1193,3689583026114675408906),(1197,123709622419609),(1198,136903762043084),(1199,1121528813937500377),(1200,15101305032),(1201,13872496542762007986201),(1202,13872514559909296537625),(1203,1085491220153893009),(1204,36574286124867380379582496),(1205,12953493664),(1207,106114483224718),(1209,74961702850856956909060248),(1211,1013431976714641568),(1212,139104395927756),(1215,837738256677969978),(1216,12953542816),(1220,309504657042854804172140847118),(1221,75263934305763911932313745),(1223,139104395952309),(1224,1008911879848075288),(1225,16926990841650492131688462),(1230,1139547060267811016),(1231,15503335559),(1237,96723400707105666021908512),(1238,136903761952921),(1239,1414234198319259698),(1240,62871522074282909435568268),(1241,16980394189),(1243,132506722246801),(1244,1139532765609918618),(1245,16926990841650492131721238),(1246,26599578134303431016497166),(1247,29319698112917294823981078),(1249,12987052816778052313120),(1253,74357424408491479600349384),(1254,86871284777103),(1255,10551929453568162258970),(1256,549706433878633453079281008662),(1257,106394770402072395923513376),(1260,15101247693),(1261,127004935708817),(1262,36574286156395326617550880),(1264,9187514500331140169928),(1268,9150548933144977547322),(1272,9150449851754554531870),(1274,1139547061006074073),(1276,96718677800160054364004384),(1278,1139547061341618388),(1279,1892567),(1281,37783211944482009621430304),(1284,15503540393),(1285,1819510327235371014),(1286,8523395679932774531207),(1288,842273197286178962),(1291,132506251952281),(1295,777456570215056156365320282161),(1296,2015391),(1297,139104597450941),(1298,136902151184556),(1300,240186967199484584104573526038),(1302,37782916796570231252451357),(1303,9076635854412245549202),(1306,75264709154581202838585528),(1307,1139547060267655321),(1308,98967590600871),(1310,9298280544712934490313),(1311,12953550881),(1312,136905372598441),(1313,11806479192865622130720),(1314,11806479192865622065184),(1316,3579060207452397232153),(1317,9187482970185811812533),(1318,139104865886425),(1320,106115422748825),(1322,16175169617),(1323,132506655121577),(1324,16980517052),(1327,139104932995265),(1330,277328793864097631546246447120),(1333,8302034746649475555481),(1335,1121523865061097589),(1337,36574286124867380446691360),(1338,1135012671764398234),(1339,10551929453568162258958),(1342,12987052816778589241376),(1344,1121523315305160857),(1345,37783396371375504784556064),(1346,684613669787197518),(1347,1107987775196700807),(1348,16711925943),(1351,319503),(1352,116009685147786),(1353,925724),(1354,1139547061341659341),(1355,12550815898),(1356,138554573078715),(1357,14020088505352482938909),(1359,12953542824),(1362,11806479223652350337056),(1363,102816485294234),(1364,15436529718),(1365,103366643761299),(1366,132506251944089),(1367,869296444452053046),(1371,11806461178465904492561),(1376,1135012671898673324),(1378,98416425255046),(1379,83568118472735),(1381,127005942538390),(1383,1396148323836420134),(1384,9298028310144694452384),(1387,765696604283265075),(1389,1121523862846480534),(1391,1441254689458290720),(1394,217903744039531901117022855194),(1395,1080966175754420251),(1398,26296202859679909463449614),(1399,1134986279256858705),(1400,999887088878010503),(1401,999887088878035079),(1402,9799024774),(1405,1085497268071907495),(1406,810742502202261534),(1407,11806208971389213605905),(1408,864790096045736000),(1410,26296202859679909463449626),(1413,1139547061341700269),(1414,16980394157),(1416,136355616964781),(1418,16980517096),(1419,12987642814168969183264),(1421,1117019166324998326),(1433,1237127),(1436,16175087789),(1439,12987016787981905813536),(1440,1139535513248047272),(1446,139104597450940),(1448,9150422813659485626426),(1449,9150404799260976144438),(1451,1117015867252736089),(1452,963853889651286094),(1453,16913399932),(1454,131955691233424),(1457,9076748446053338235030),(1459,1933451),(1462,1884188),(1465,106114214731921),(1466,1417358),(1474,1121528813870096557),(1479,123158188507169),(1482,1135039062660710570),(1483,1116991675178483832),(1486,16913318012),(1491,15436873824),(1492,124806650757288),(1497,12953518113),(1498,12550750363),(1499,9187518994583374397504),(1500,529893348768457662137108791310),(1501,1040454121818611890),(1502,127005942538418),(1503,8227959494341302665245),(1504,15503679657),(1508,10201473048),(1510,103366643785875),(1512,98967590600782),(1513,9076635854963142344851),(1517,16980517065),(1532,11585897383967863488556),(1538,12987052816778924843040),(1540,123709823795354),(1542,16107962464),(1543,16174915754),(1546,5608458783280471924752),(1552,9076626847211648532614),(1554,206716307021912),(1556,9187500967539139477657),(1560,79171347292193),(1563,1116998272918601785),(1564,1012665177679264895597375979554),(1567,37783396389387154447810586),(1568,15436210315),(1570,1085495066498539680),(1573,10551803340134145040398),(1575,1135030262003892257),(1576,106115221364881),(1581,1851531),(1582,86871619936289),(1583,1116976276981882958),(1585,106394622395774242019573792),(1589,1135043453593067613),(1590,138544975421518),(1594,1080962878159519823),(1607,1966310),(1612,864795044787617961),(1614,15436562490),(1619,131954280882240),(1621,138555109056590),(1624,10551893412126692392977),(1629,26296313544650700127199261),(1630,1400667868462891030),(1633,7084369463005371957271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451688 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129c01586a30539 0x1dbc156819a81b7 0x89c3db879910ca 0x129c06d80510a8e) (w 0x1cc250815b002a 0xd7c03e40138026 0x24841da808f1492 0x11ec0b185230abe)) (q (w 0x4ac01e8139026e 0x1eec06f821b0d9e 0x3cc18387bf0e9a 0xa8c47c86171132) (w 0x129c46784a1174e 0xb0c00988cd191e 0x5452583fd0806 0x8b415b825881b7))) (q (q (w 0x94c36784fb0c4a 0x23c1ac803d065a 0x23446081631082 0x36c4a1824900da) (w 0x56c08b851906a2 0x1d343dd80df0ffa 0x3cc1838c5b0f7e 0xa8c47c86171132)) (q (w 0x129c46784a1174e 0xb0c00988cd191e 0x171c16188ad002a 0x2f440098c8f002a) (w 0x32740c2876f0252 0x185c44c80f3127a 0x2e9c151801511f2 0x233425388cf0942)))) (q (q (q (w 0x101a01ec013191e 0xa8c01e80c708de 0x233c5d388f9119a 0x4e25084a70026) (w 0x1c941bf82ad00b1 0x2ac07e87310e4e 0x232c2ce80ff12be 0x5408b81df0fde)) (q (w 0x12a439684a70e5e 0xac1fc8afc807b 0x54253803d0fde 0x4c25487290952) (w 0x23625488c2807b 0x23b2009c03d0026 0x4e00984a10952 0x129c2e382d3092d))) (q (q (w 0xb4c14f403d802a 0x2b43e840ab802a 0x2ac028854701a6 0x129c2548015007a) (w 0xa7463a403d8026 0x144c2a240c797a2 0x160416c83190fde 0x2b4253837f002a)) (q (w 0x144c041878481a7 0xfe43f780510a8e 0x5401e80d3018e 0x2b425384a906fe) (w 0x12c3e8403d8026 0x297c16c86d3044e 0x45c2548c8f174e 0xf400980ad002a))))) (q (q (q (q (w 0x4e25080390942 0xdfa01cc0ad03b1 0x5425380d915b6 0x1cc08886e8807b) (w 0x1bec287803d015e 0x1bb400a81170a8e 0x12a437284a70de6 0x1bda01ec0130de2)) (q (w 0x54253802b07f2 0xf424680158026 0x4c4c886f50de2 0x5201ec013023e) (w 0x1bcc37480750156 0x1b9462e80ad0de2 0x45c37a803d0952 0x1bc40378013094e))) (q (q (w 0x58a009c4a10026 0x186200ac22705e6 0x12e0f5803d819e 0x14625385c709f9) (w 0x214402883f91851 0x287a028c0131502 0x1ce486806f8656 0x1e34041c05b0b71)) (q (w 0x8442a387910afe 0x2ae00981f70f0a 0x2eea014c4330051 0x34e00982650582) (w 0x2ae0fb88a50155 0x1f5c0fb80830025 0x4c25382e70422 0x2732055c0ab0107)))) (q (q (q (w 0x30405e80a5013a 0x24a454b84c11422 0xfbc0098227176a 0x744181805e813b) (w 0x58c07580cf03c6 0x19e43258607156e 0x19dc25b81370272 0x1dd43cd86c90782)) (q (w 0x32a02fc76f0e7e 0xa1c13e840f08ce 0x2961f4801301aa 0x1c1c306809701e5) (w 0x29409181250142 0x14dc1a8874101aa 0x17c407899f0102 0x129c027801304e6))) (q (q (w 0x88429c405f87de 0x36402f841f0143 0xac04e87691452 0x221c3b5876f0b5e) (w 0x13c254877d0ee6 0x1e0202fc4a70156 0x3b43c38785015e 0x30140a8870e813b)) (q (w 0x1804339832f02be 0x1f0c61b80b10c8a 0x129c02780ed015e 0x19941d58418814b) (w 0x5425f860114fa 0xa405287a50f32 0x2ac027805f01da 0x1c438e4029894e)))))) (q (q (q (q (q (w 0x98407684330f4a 0x2ac0278029013a 0x1f2052c05f094e 0x4e41998a7d0122) (w 0x1914339801b026e 0x2ee4058886f1376 0x2bc3a687c3186e 0x246130804f01da)) (q (w 0x2f625f81cf14f9 0x29404887a50f32 0x3b42548029013a 0x129c055804f00be) (w 0x5614280148053 0x3cc43486411355 0x543c48629121a 0x1ee444685470fb6))) (q (q (w 0x3b401487dd0f3a 0x129c055804f00be 0x2ef402d8ac4802b 0xb3c0fb81fb1596) (w 0x10b402840298026 0x3b42a38a290f22 0x13c3b487850f02 0x1443bd405f894e)) (q (w 0x1143918a108123 0x151c254822700a2 0x2ed456b863e814b 0x13c0938227018e) (w 0x1dbc0098a81094e 0x21dc07940ab814a 0x26b4049853b0bfa 0x2ac21683ef015e)))) (q (q (q (w 0x24e253804f0026 0x2961f780a50edd 0x1d44d68227181d 0x2ac049842d0f32) (w 0x13c02f80a501da 0x12a400984a70052 0x1e8c038871a8053 0x41c076854700a2)) (q (w 0x2440148261094e 0x24202fc547085a 0xed45db409187de 0x3b405784bf096e) (w 0x41c2a3805f0122 0x1c3a02fc4a70052 0x41c076826100e2 0x17c3cc876f094e))) (q (q (w 0xa600a80290106 0x14422f845708c1 0x1ee42a387db00a3 0x129c00980150052) (w 0x15fc0698afc802b 0x15b429f88fa8053 0x202c42a8599180a 0x27c456f86450c92)) (q (w 0x1cec21987290052 0xa625484a70e5e 0x23ec079830710a5 0x2ef45a6853104b6) (w 0xb04024884516ce 0xddc57e84cd0b72 0x171c0fb8a870afe 0x1c9c253802b0026))))) (q (q (q (q (w 0x26ac07940498952 0x17e05886290c8a 0x10cc3f783270231 0x3ca038c4a70e5e) (w 0x1c9403888fb101a 0xa4393804913e2 0x1cbc394873b0866 0x129c25487ef0056)) (q (w 0x543f7873100a2 0x562548013094e 0x129c06880a71025 0x1cc52240298026) (w 0xae32586310bbe 0x5600a84a9171d 0xa62538029009d 0x11bc49489cd1421))) (q (q (w 0x29d2024c227080e 0x2c441138809176a 0x16e43f5832080a3 0x2212038cc5b0026) (w 0x1cdc514407381da 0x23340e985490866 0x17a041c15b002a 0x1dbc61b843301da)) (q (w 0xa404187990f86 0x1440388c9d18b6 0x2e9c00a88f91622 0xa600a8c8f002a) (w 0x12aa028cb3900e1 0xb741e485a70a32 0x7744d686d30642 0x185c02880130b8e)))) (q (q (q (w 0x5447c80291672 0x540468015191e 0x27c42aa8738802b 0x52014c7290e76) (w 0x5625084a9171e 0xc8412182210ee1 0x31440d782d10676 0xd2028ca570026)) (q (w 0x4c52b8051153e 0x32ec2a2405f802a 0xcf4152886b0b5e 0x13c0098035035e) (w 0x1c62538015015a 0x17c0388bc1153d 0x14414c405f802a 0x1e2448c816480a3))) (q (q (w 0x21ac036846f0302 0x8845ba88dd189e 0x29444b5832110c6 0x13c407680510676) (w 0x4c02f817900d2 0x129c00a80ad009e 0xcda028c4a102b6 0x90411e88d305b6)) (q (w 0x4c05686d30642 0x4c5b981af12d6 0x14400a803b00bf 0xec0288c8e8077) (w 0x2b402f80488077 0x56c028803b11f2 0xee0288c8f002a 0x1cf42198bbf14e5))))))) (q (q (q (q (q (q (w 0x108c39d88fb054a 0xd40d7833f067a 0x13c25487310e02 0xec2538015015a) (w 0x211c25840358026 0x10cc5df88e30b82 0xc8439d873d0486 0xcfc21182ff12d6)) (q (w 0x1cc43808299147e 0xd40bc84f10952 0x129c00a80ad009e 0x1fa009c0130076) (w 0xec00a80130952 0x262436f40138942 0x1f0a00ac7930e76 0x32c201acb3f180a))) (q (q (w 0x1df436483c105aa 0x12661287e88077 0x1df43fd8307115d 0x2d8c15940518f4a) (w 0x1c6009874a80bf 0xd3202fc10100bd 0x17f4658407f860e 0x342041c6410d96)) (q (w 0x1f12046c789013a 0x1e143e1876f13f2 0x17c62f40918f32 0x172202fc0130f86) (w 0x1adc2d840938026 0x15bc183855f0a62 0x296412834c813b 0x29e3b780570699)))) (q (q (q (w 0x2ae1db84850969 0xd4451184011371 0x4c2e68a5917b6 0x270c1048254815f) (w 0x12d436286d702be 0x1ec03b85fd10aa 0x21043208649075e 0x200a058c307148a)) (q (w 0x19042d885b3154a 0x3062ff85fd1116 0x21544c7847f0969 0x55c0f086490f1a) (w 0x25fc25a40c79356 0x34e199864910aa 0xc3c11186830bb9 0x1a1206ac811087a))) (q (q (w 0x239c06dc50d04a6 0x93c12880d5072a 0x15bc408843d01a6 0x1d0c3c584e30f2a) (w 0xf042d087690f26 0xf0406387890f0a 0x1e4c3b487890d96 0x31e038854d0f0a)) (q (w 0x2482069c0e9019d 0x19a06ac5cd0a6a 0x26405585e70462 0x17ac42a826305d2) (w 0x191c32481390c66 0x291400a88410c82 0x9841e085f7060e 0x1df436f879f0ff6))))) (q (q (q (q (w 0x12d2033c15b0ec2 0x21540dc80990732 0x10f421d82090bd6 0x62c07486470c92) (w 0xabc01f88c90666 0x1d943f686e115de 0x19f405b403f8efe 0x54c0e5865f020a)) (q (w 0x135c11a814f0372 0x2ac4e181390902 0x21540b088e30b62 0x19242fe86bd1116) (w 0x15bc52286410c86 0x2c201fc03f060e 0x1e6c4a7807f02ba 0xfe0ad8067007e))) (q (q (w 0x154033c13701a5 0x18a4183854b0c66 0x1f14320826100fe 0x1f0c048876f186e) (w 0xfe271803f0e9a 0x174430282630135 0x93c03782a70c76 0x33c30e409984a2)) (q (w 0x2c6074809b843a 0x4dc04c86291072 0x98412780150272 0x1df436f879f0ff6) (w 0x560ad87e90ec2 0x18642b888e90741 0x109c1f588608133 0x4e433b842d141a)))) (q (q (q (w 0x162c04c80cf009a 0x34406c80e301d2 0x93c1288aed1326 0x1fb43708261055e) (w 0x4c271877f0eca 0x34e6258706809b 0x1b2412782510182 0xc1c038854d0e7e)) (q (w 0x26206fc56f018e 0xdc40de822d04a6 0x2a0c47384d50416 0x98415783951072) (w 0x134183856f01be 0x153401f801509c6 0x13603880c701aa 0xabc03f815d0c51))) (q (q (w 0x56c026879b129e 0x3542a6803f002a 0x19a026c071018e 0x1fc314854b0272) (w 0x1d343b78c370f8a 0x138c01f8015009a 0x35406380710a9a 0xdc444580ba802b)) (q (w 0xe5401fc64307ea 0x27e43548a8311ce 0x1dc183856f04c2 0x1b543ef8773111a) (w 0x543ea87dd0f72 0x5603880c701aa 0x20b44c781570f19 0x13629a81e10ffe)))))) (q (q (q (q (q (w 0x5ac33e865d016d 0x2ac4e1843b02a6 0x1af440588550b32 0x190432286490822) (w 0x1e2c2718333011a 0x1e4c2b787890f0a 0x10f410580da80cf 0x15bc54188e7072a)) (q (w 0x1e5403383a5011b 0x1da42d08789009a 0x1534271878b0f26 0x2e5a033c01500e2) (w 0x2ee0f0809982ae 0xb8c3b9888713b9 0x141c58684ed09d6 0x183458a841f076a))) (q (q (w 0x4ac05d834d02ae 0x15b420082ff08ee 0xd44495898f0b8a 0x14d452687ff105a) (w 0xeca05dc0130b9a 0x94c03d83bb06ae 0x15ac0f2867d019e 0x11dc23c83dd070e)) (q (w 0x8d2063c01308fe 0x12d41fb82330776 0x31c43385b3080a 0x222c42a82e90156) (w 0x4dc31986590d7a 0x190c324812b0272 0x98452285770c82 0x31c2da40db860e)))) (q (q (q (w 0x196c34b86b10472 0x18e431b863314ca 0x984103806f054e 0x4dc09c812b060e) (w 0x18a411680b0818f 0x4e409b80c71072 0xf8a058c0db04c2 0x19fc330848103ca)) (q (w 0xebc07180e5096a 0x57c4e7807900f6 0x181442a869702c2 0x2c4028863b0c6e) (w 0x9843fd87610fd2 0x2da028c7c30efa 0x53c219867d0cbe 0x270c240820d04a6))) (q (q (w 0x202c42a88e30156 0x191432486bd1116 0x15bc3ba86410c86 0xbb409887068163) (w 0x8b42d886bb0bbe 0x290c1038a650472 0x15bc0588aa5148a 0x1dd439f877f060e)) (q (w 0xe1438f40b189c6 0x98419986410c66 0x4c438f40b7855e 0x245c03c809a818f) (w 0x18ac302863502c2 0x29941008acf0c5e 0xc0c18080e301d2 0x2dc063834d1376))))) (q (q (q (q (w 0x23c2a687650fda 0x95203cc2af04c2 0x3a421e84d501ca 0x239c09c8137037a) (w 0x20e43148a83072a 0x1e4183856f00fe 0x1440588261055e 0x5404780670176)) (q (w 0x1e6271854d00e2 0x15a421e84850169 0x2a0c473813901d2 0xc1c03f86290d7a) (w 0x32ac3e2864104c2 0x1d34048876f186e 0x138c02880790f76 0x19c05d808f0a9a))) (q (q (w 0xfa028c071002a 0x2a0c1ca88e70262 0xc1c2b7807f13f2 0x1f743ef8773111a) (w 0x19c05d80510faa 0x151400ac071002a 0x1460ad8ae6807f 0x151c1ec877b014a)) (q (w 0x19e01f801500e2 0x2f4c6108a870de1 0x34203cc2a50576 0x17e3e1843300be) (w 0x17c2aa805b00f1 0x16343e187c103ee 0x18cc1c2870e80b7 0x15c478405f84c2)))) (q (q (q (w 0x16c3b7805f0c82 0xfc00a80670f86 0x277200ac015181a 0x3b4314403f8a0e) (w 0x4ac57289be80b7 0x34421980ed13a2 0x1e94290876b13fe 0x4c00a87990f3a)) (q (w 0x109c1f5874880bf 0x162c227829306c6 0x3b405e40678026 0x403380d10866) (w 0xe241c685210ed6 0x1e743d2815b00be 0x1e6465380150f32 0x1e7c3544001802a))) (q (q (w 0x1254407871d0ff6 0x263c04c401592c2 0xb1438e405f83c2 0x98400a805f0ff6) (w 0x3443c9877d01da 0x122c05a82be802b 0x1ec1d88641086e 0x13ec54188e7025e)) (q (w 0xe94384806311e2 0x15bc07687430f16 0x134041405f8f2a 0x1684076805f1356) (w 0x5406887850ed2 0x136000807113fe 0x157447080bf0431 0x6dc19180610292)))))))) (q (q (q (q (q (q (q (w 0x100420683d71812 0x24ac4c785c50986 0x21c429a8a4d13fa 0x16c38f405f8026) (w 0x30202dc70711fe 0x5842fb824f04a2 0x15bc1eb879b0d92 0x1cfc1f7877f0986)) (q (w 0xe9402d8131069a 0x13402f80130a9a 0x27fc06880150752 0x56038815b0002) (w 0x26741c68a910579 0xb1c23c8c091266 0x4c06284c30b16 0x16e00a8544809b))) (q (q (w 0xe94098834d0b5d 0x2092030c49510d6 0x29c089834d0a8e 0x44a026c04d0256) (w 0x21ac1d28131069a 0xe542a785b080c7 0x1f1432183071116 0x1f043b780911956)) (q (w 0x16c030804d00c6 0x1c400a84cf0002 0x2c142a38050809b 0x151408982af04c2) (w 0x54267804d01a2 0x32ec387405180e2 0x1514028876f186e 0x1c400a804d01a2)))) (q (q (q (w 0x136162870a802b 0x1e9a028c4ad1076 0x1440ad805f009a 0x329c3c0876b04c2) (w 0x1dac4ff80d101da 0x543cc80010a42 0x40ad8b8e8003 0x40ad8006802b)) (q (w 0xd43fb4001802a 0x9a41354007980a 0x5240eb8322802b 0x296449083cf08da) (w 0x293429a860d015e 0x1360008c9c806b 0x7844d9815b0069 0x23e429a852716ce))) (q (q (w 0x163c08740358002 0x16e009819d00a3 0xd402fc001191d 0x16c4108090806b) (w 0xabc219864b01a2 0x238c47385d90d76 0x2e7418381d30ade 0x446364061993a)) (q (w 0x232008cba700b6 0x1d643bc80db055e 0x16e18385490fc2 0x98427488691051) (w 0x1efc3b7839d0c82 0x184008805b0122 0x74c5d3856f060e 0xd40008c9d173a))))) (q (q (q (q (w 0x74a008c05f0a9a 0x263c19140358002 0x23e459c8213092a 0x45ce80110002) (w 0xc8a02dc001191e 0xd240f888931616 0x18e15d811e80bf 0x131426183d7036d)) (q (w 0x1a94473842d08fe 0xc1c2b7815b00c6 0x1a7404e40638026 0x6f400540678026) (w 0x16c42d98397031a 0x153452286431116 0xae415a83070ade 0x8b43dd89528017))) (q (q (w 0x584176832500a6 0x181c2ef815b0342 0x16c40d886bb00a7 0x157c21685310992) (w 0xad4183856f013a 0x159a03cc0130572 0x8e430581bf0382 0x1aec2d885b3072e)) (q (w 0x1e41eb80530d36 0x15bc2a6815b0016 0x16c0268063060e 0xae415a80010022) (w 0x8ac20a400b806a 0xf5c11d81bf04be 0x19c0d082eb0b2e 0xe5c2fe86331016)))) (q (q (q (w 0xfd4320864508fe 0x1a9452188e711ca 0x15bc02683070016 0x44000815b006a) (w 0x2e0008c8f00b6 0x2e00580011199 0x14d452c8c9911a5 0x135c2d8401183c2)) (q (w 0x83c02e403589b2 0x2334005800102fe 0x4c357400b8002 0x14e0098a88809b) (w 0x4c1f284431395 0x1762268a3c80b7 0x563f080150fe9 0x18e29a89b31241))) (q (q (w 0x12e10181bb0095 0x4c0da82810989 0x218c27c832080cf 0xa5203cc1af09e2) (w 0x98448681370096 0x1ee05680d28097 0x7c1c881531415 0x12dc25983df06d6)) (q (w 0x20e4de80490832 0xa9415888b90dc5 0x23e1d8839e811b 0x1c1c36481310ced) (w 0x2460568aaf18a2 0x87c08d811d0efd 0xec407899f06ca 0x16bc164809106fe)))))) (q (q (q (q (q (w 0x2b43b7877d110e 0xee00984ad02b6 0x19bc03982030105 0x17f440585db0cca) (w 0x3b453b89930c02 0x215417b408384c2 0x4e4025807d0c5e 0x32f414a407d826e)) (q (w 0x165200cc0190036 0x154c40580791956 0x26fc30086f10786 0x1f0403e89cf066a) (w 0x12b40ad80750e9a 0x98427180830032 0x208c4e8401b81da 0x92c124812b09e6))) (q (q (w 0x4c07685c909c2 0x1d400d84ce80eb 0x6e271808300da 0x6c219851509c1) (w 0x6e068803b01da 0x12fc07681cf096d 0x6c3c287690f0e 0x6e06880ad095a)) (q (w 0x48201dc1b3142d 0xeac01982250616 0x26f443a803707c2 0x1ba45a981310a8e) (w 0x17ac184803b06fe 0x180430186350be2 0x1c1c03d81310bfe 0x151c3cd86c90ef6)))) (q (q (q (w 0x1cfc3be877300ce 0xca41f7876f0eea 0xce068815b015a 0xbbc13a822f0c11) (w 0x18540ff813900aa 0x6ec00f820303d6 0x199402480730832 0xf8431a880b0bb6)) (q (w 0x26f44c985ff0c02 0x7e13080ed14ee 0x18bc333808f0831 0x640ad81390096) (w 0x273a00cc0ed04c2 0x7c0768019062e 0x28dc0e187f88033 0x7e3fb84390df6))) (q (q (w 0x28dc3e282c50e1d 0x151c3e184390de2 0x7e0ad8c0d003e 0x1c7201bca850f85) (w 0x1dc60a4049811a 0xdc0248aed0f3e 0x4c438980670076 0x64216801f09c2)) (q (w 0x34401980ed04c2 0x158c40589628033 0x29dc4de89930c02 0x26da00fc2b101da) (w 0x1dc12586cb09e6 0x2d44375801f00da 0x151c3c885c90076 0x1e4c3c287690f12))))) (q (q (q (q (w 0x138c056801b0032 0x4c424801301a2 0x11200cc0130d5e 0x267c04082291526) (w 0x56c60681970302 0x11644b0401b8032 0x7e00980671316 0x267c040800f158d)) (q (w 0x25dc1ed403382aa 0x21aa01bc013098e 0x56c0198147008e 0x1c2200dc0190036) (w 0x23dc38e403382fa 0x7846228b850a0e 0x4c410d8a090642 0x1aac31a88af05d2))) (q (q (w 0xbfc48684530c56 0x2ecc19d896b054a 0x1a4076817904c2 0x640018021015a) (w 0xd3c3c440458036 0x11600c815b008a 0x91c190824315f5 0x18d4174821b1412)) (q (w 0xbfc152890d0c56 0x98419d896b067a 0x2b403480ed02f2 0x6c00c80030042) (w 0x7a41eb86ca8043 0x6c02280210066 0x66009801902f2 0x56c0d0401b991e)))) (q (q (q (w 0x1f8c5ce40218032 0xc9403189211956 0x47a019c8f90c2e 0xcdc17f803318a2) (w 0x2b3c152801911b6 0x18dc31985db0d62 0x92c10d81e705de 0x3440b0806d0492)) (q (w 0xa3c07680dd0c0a 0x8400d826109c2 0x2b400c8aa88067 0x1ab453940338066) (w 0x297c58d40458bb2 0x2b42023c013015a 0x645d980470072 0x6c019800302f2))) (q (q (w 0x11e00c8c9c8067 0xde455440338066 0x2aa201dc03b015a 0x11c01d802109c2) (w 0xcc00d8019015a 0xcc0ac8b1a8043 0x2b4010800302f2 0x66009801b0032)) (q (w 0x6e01c8ad10679 0xb2a010c01312cd 0x19b200fc155003e 0xce41904033912e) (w 0x2d6201dc33d12d6 0x2d6407b874f112e 0x78401d40479296 0x12600c88c28077))))))) (q (q (q (q (q (q (w 0xcf2025c03b0035 0x323a033c039144a 0x643f7404b8096 0x5c4578834680db) (w 0x4fc11440758026 0x4c0b8816d15e2 0x11e2d4804680ef 0x12dc1e180790045)) (q (w 0x1c23f8699008e 0x364012862f10aa 0x2124068854500ee 0x12c357806d0b92) (w 0x2f2400b40078026 0x25c37f4025912e 0x941148af310d6 0x34402384cf05e2))) (q (q (w 0x4c44a40478026 0x2d5c18884ce80f3 0x9644b8017004a 0x140c1e1803f099d) (w 0x2bcc017893716ae 0x11c012822903f2 0x66403b89ff00f2 0x2b403680070a8a)) (q (w 0x3034009804b0d5e 0x1cf404b8700800f 0x64393873b0866 0x26bc19d402581a2) (w 0x10cc019402f848e 0xe341f6403396ae 0x2600980090286 0x2ccc3a283470c21)))) (q (q (q (w 0x15bc022807508fe 0x4c3ca87930f0e 0xa540f3802e807f 0x12cc33c86310bbe) (w 0x364061847708fe 0xcc57a813f02e2 0xbe009826101a2 0xce0098af30595)) (q (w 0xba022c433012d 0x94004803f0066 0x1c01d88490d5e 0xdca012c0130096) (w 0x2e410b821f13b6 0xb2419e896b0642 0x6400380250e62 0x1c3a003c0130096))) (q (q (w 0x963e28c6d1536 0x1c9400980ad046d 0x1c017c0ad0032 0x384413863c800f) (w 0x162019c6f1012a 0x1bec40b803f8562 0x19cc40580330a8e 0x2d5c26784b70cde)) (q (w 0x1514357884901a2 0xf0c0d280ad191e 0x4c003806d0352 0xc7c52c4033981a) (w 0x784461815715fa 0x342023c0190066 0x1cec04b843313fe 0x1cf439387010092))))) (q (q (q (q (w 0x1241508019008e 0x23e403140478066 0x1c02381a90066 0x12242b7829a8097) (w 0x1d63ca87090f26 0x74c402809716d9 0x11c0d28075173a 0x236c03ac04b000e)) (q (w 0x2c5c08588b480f7 0x86c174863b10aa 0xcdc48982ff0da6 0x32741308039144a) (w 0x6a40d280ad00f6 0x1d40258007008e 0x19bc13086928073 0x11fc2b68c630536))) (q (q (w 0x2d04266898f169a 0x297c0ab80631752 0x1c0d481a503c2 0x12e02380330072) (w 0x1fec3e280e1007d 0x12f438e403f8dfe 0xf84067827680eb 0xa541ae805500b2)) (q (w 0x38438282570466 0x1bf43e18a0305d2 0x25c1868a9b0ec2 0x202c01f80750912) (w 0x18c42ef86631116 0x19e433786710ce6 0x21240688b5713a6 0x6a40d2849904c2)))) (q (q (q (w 0x11c01c804b000e 0xcc01c82a10026 0xfe00984c48073 0x5c2023c01302ed) (w 0x4c0b9404b8026 0x1d6009847680b3 0x24d203dc01312e5 0x4c579407d8026)) (q (w 0x236009834a8107 0xdb2047c01308c9 0x4c0ce40918026 0x2660098470812f) (w 0xbea04dc0130d4d 0x4c0f4409d8026 0x29e0098a6a814b 0x2bc2057c01308e5))) (q (q (w 0xcc42cb40138026 0x2c6130856f159e 0x55c0318b4114b1 0x150440c8964816f) (w 0x1f7448f89ff01a2 0x2e9c05b87df0542 0x1cc40d281a90dea 0x2b400380330072)) (q (w 0x20c0e440078032 0x157a019c079112e 0x6b414889790796 0x6a01cc5350092) (w 0x297c024801b835a 0x1ad401180368107 0x27fc4ec81ad092a 0x3dc02080d68047)))))) (q (q (q (q (q (w 0x29c0e48b5d07b6 0x6b444b815512b6 0x22c00780948083 0x4ac3188059121a) (w 0x9844718c3f0d76 0x11fc5ad830d099e 0x1dc06c801f006e 0x8c020886b0a8a)) (q (w 0x6b44ff89d90012 0x8e2c88092803f 0xde0038003015a 0xdc003817900cd) (w 0x52c2448c3e806f 0x114c380873d0d76 0xcec37282ff0846 0x10613081790326))) (q (q (w 0x10439d82db0151 0x1c9c3988bb3054a 0x28e2020c0070032 0x21c49b896b12de) (w 0xb843c4405993b6 0x6ac01d8c0c80cf 0x1c0bc803700b2 0xbfc5ab871680ef)) (q (w 0xcf419d8897054a 0xc03c851f15ea 0x1dc3ef856f00ce 0x10402c81ab0fba) (w 0x19e0038179006e 0x30340bc80590355 0x1c02080670542 0xb40494007806e)))) (q (q (q (w 0x1e003802e805b 0x1b4003801f191d 0x2d3200fcc8f009a 0xc7c4bc88b30516) (w 0x55c57e8a95131e 0x642d681e10072 0xde00f854d000e 0x28c3558031007d)) (q (w 0xa9417f83d108a6 0x1c19e833b014a 0xc600c8727003e 0x27fc3558963009d) (w 0x1b9418682b108a6 0x12401881b30e02 0x2b401b873d11f6 0x6439d8727000e))) (q (q (w 0x1c01c801a8033 0x23aa00dc019003e 0x6b419d833d0142 0x7c00d803b000e) (w 0x660038019035a 0x7c00c82a10105 0x230a003c02f000e 0x233200cc0070016)) (q (w 0x1c008401b800e 0x295453e4011991e 0x1d9c1338c30803f 0x2e72017c179033e) (w 0x7405a40318022 0x15a4242843d0eb2 0x18a40588acf00aa 0x984030807f0d4a))))) (q (q (q (q (w 0x18cc43482af000e 0x191440586410d7a 0x27e4321888b006a 0x6c64e8031060e) (w 0x202c05840318022 0x190432288690d7a 0x1e243ec87df13f2 0x4400d82af0062)) (q (w 0xc4017801a8063 0xc60e98ba70032 0x254a019c1a70065 0xe5406682050466) (w 0x2b3c02a82e911ca 0x21a415782610ade 0x222c01a86410c66 0x2ab437c88f10c86))) (q (q (w 0x21a415780b10e32 0x191440586410d7a 0x32744628b9d11e2 0x640088c8f0036) (w 0x164451040118062 0x64008828d0006 0xfec537401183a6 0x2f6c42140318b62)) (q (w 0xd4201ac6170a6a 0x161c4ae8a3d00b6 0x254c1198030806f 0xc602a82e90436) (w 0x176c53b8a8f00e5 0xe631d86370c0a 0xac4d686bb0061 0x185c14687bb0de2)))) (q (q (q (w 0xa94183826111f2 0xae31482a70556 0x15243f0806f01b5 0xe417481bd0056) (w 0x18a40c283070a9a 0x185c01b804f01da 0x23e41308035173a 0x2e9c46688c3051a)) (q (w 0x323c0088007193a 0x99a002c007000a 0x93c5fc40318346 0x14c4636861d010a) (w 0x86c0778529019e 0x154174802b0166 0xa3446d804f115e 0x98401a8b9d060e))) (q (q (w 0x1c466801111f2 0xc436881150e9a 0x14c4012402b991e 0xac31986b11242) (w 0xd45d386170062 0x44647800511f2 0x3843144025993a 0x94378402b855a)) (q (w 0x23e401a8b9d0056 0x13c64e8007119a 0xa34647801111b6 0x14c45168718804b) (w 0x23e4174821b0a52 0x93c61c403784c2 0x29145218aff002a 0x18cc42a86410156))))))))) (q (q (q (q (q (q (w 0x1b6c1e080370c76 0x1d643f086f90062 0xc1c01580250a92 0x2e9c4668035173a) (w 0x1c46d804f193a 0x23e46478011051a 0xbc4664015800a 0x1c0028015174e)) (q (w 0x28d4152860e800b 0x1740b389e10796 0x23e401a85870892 0x230c07682c4802b) (w 0xac08f8b6d155a 0x2e741838015009e 0x6c64e8261006a 0x146478011051a))) (q (q (w 0x5e40ac401591f2 0x446478005002a 0x1cc42198028800b 0x43f740118e76) (w 0x205400ac007000a 0x364023401b800a 0xd3407a808b0256 0x5c412871b0ca6)) (q (w 0x303426782af0fce 0x13c44880110012 0x14000828d0a8a 0x1bc2008c01b000e) (w 0x364070804b034e 0x1c3c1a680f50256 0x20da00bc2af00ae 0x209412688f10436)))) (q (q (q (w 0x133c00b8547001e 0x984146804f0012 0x1400a85451122 0x3e00d8011000e) (w 0x5400382791819 0x148c1264011801e 0xaa44fa80af0452 0x2424a8271007e)) (q (w 0x6440a6401793b2 0xc00b886b0066 0x54008889102f2 0x3e0078005000e) (w 0x13c008c857003d 0x14d400889aa802b 0x4621986a50e7a 0x24b400889ff009d))) (q (q (w 0x1cc4394828d0e76 0x2fe2008c7310aae 0x186430e83a1039a 0x20a400e8017819e) (w 0x4d409988690c66 0x1a3c07a834d0c82 0x1cec2718701060a 0x23a00dc2610e42)) (q (w 0x5e40c483d7101e 0x27420d401f8006 0x4400d8179003e 0x1cec49687270e52) (w 0x1c0028001051a 0x27fc00a4001801e 0x4614685351356 0x15bc1d282f50e11))))) (q (q (q (q (w 0x1e042d080110f2a 0x1414687890f26 0xe8200ac00f000e 0xbfc1028055007a) (w 0x3bc0738acf0b36 0x18c42ef880b169a 0x19bc339856d104e 0x11fc25989690cf2)) (q (w 0x2c04027898f0866 0xa340f0815713fe 0x6e3a3826109c6 0x1e9c3af883d009d) (w 0x6e146801b102a 0x1d2423480f10195 0x86c04d80090a5a 0xa2417582e90256))) (q (q (w 0x296400382ff04fe 0x11fc25986790bbe 0x2c04027898f0866 0x78429a815713fe) (w 0x984002828d000e 0x1e9c022804e8013 0x6c13d8009102a 0xa343d2879d0e16)) (q (w 0x540078007000a 0x39c00b40098002 0xc1407a805501de 0x1d5438988690c66) (w 0x27fc0088641009e 0x984271828d1356 0x2cc00b4011855e 0x243402a81bb003a)))) (q (q (q (w 0x19044348633159e 0xe9400bc8f1069a 0x1427182af0022 0x54130800f000e) (w 0x17ec52140118012 0x15407283f28037 0x3bc07386330d7a 0x98419780f50c82)) (q (w 0xc406a401d860a 0x240c139801d121e 0x7840ab8093172e 0x1c743b084e30b5a) (w 0x12d440d806e803b 0xc436f890710b2 0x1fec635801b121e 0x1f7438e8305003a))) (q (q (w 0x5400480110fd2 0x26000800f000a 0x4645180310995 0x2600080070012) (w 0x7840ab81f10f19 0x56004800f000a 0x10b414b881513d1 0x1e5417e8a8308fe)) (q (w 0x16843848015074a 0xa3400387930f02 0x560048001000a 0x16b4580883b131d) (w 0x7c437b401b83c2 0x1904434890d01c2 0x69c497801b1356 0x27fc4bc804f0522)))))) (q (q (q (q (q (w 0xa340f08a9502ae 0xe9c4b2401b895a 0x2ab413d86ed1986 0xa343d38815009e) (w 0x741578016803b 0x14271801b074a 0x4004801504c2 0x240a00bc007001e)) (q (w 0x2ab451086fd01c2 0x1e9438e84e301ea 0x40048015002e 0x560028007001e) (w 0x1e9400a8aad121d 0x40078007002e 0x203c4d840158012 0x1ac02183d713b6))) (q (q (w 0x1e44ec80a10dda 0x5e0018179155a 0x15cc407849106a1 0xc0bc825d00f6) (w 0x2400a8017155a 0x3c00380050002 0x402680048003 0x13fa001c5af0003)) (q (w 0x7dc08686231142 0x163c028810d145e 0x42400940058c46 0xc0388c8e8013) (w 0x1c9403880188007 0x2e00080070016 0x14c007c0011551 0x14843b540138016)))) (q (q (q (w 0x2a00ac001000e 0x11a005c013009a 0x20408181c5027e 0x92c00781f50d16) (w 0xa009c00b010e 0x1145b6401780c6 0x32740e98ba7173a 0x66007800501a2)) (q (w 0x6200dc0970ead 0x2c00988f9002e 0x5e000802c8027 0x5c00cc23f0015) (w 0x2332009c0130016 0x2e7200ac007002a 0xc1415d84391506 0x2db408f80d100be))) (q (q (w 0x2ab40038005193a 0x2c00980170006 0x2c00b8019002a 0x1400c81d2800b) (w 0xa5a002c00b002e 0x29447a8455042a 0x4e07c81a7011a 0x1e00580070021)) (q (w 0x1c010801304b9 0x2c0018009002a 0x4002806902f2 0x14c026800e8003) (w 0x11b413740018002 0x1f2001c0011422 0xc55580c90b7a 0x89c00040038002))))) (q (q (q (q (w 0x1e0a28000800b 0x2004c1410001 0xc74000400b827a 0x465e68000801f) (w 0x2009cbb50001 0x2a5c00040158982 0x6609d8000802f 0x200ec9810001)) (q (w 0x2024000401f9276 0x9650880008043 0x2014ca990001 0x2a9c000402b94ea) (w 0xbe0328000805b 0x2018c3130001 0x24a40004033838e 0x27c00e802a8003))) (q (q (w 0x401289cd0ac2 0x23e401083fb0026 0x760028c8f03b2 0x1412388f90061) (w 0x6c3364021803a 0x3400780108037 0x840178022801b 0x4240458046801f)) (q (w 0x22c41540118132 0x44004800b0036 0x260078021174e 0x127c5ca88d91481) (w 0x7c03a868d0b7a 0x24404387110032 0x5c00a802d11f2 0x2401780050002)))) (q (q (q (w 0x240298021000e 0x2e00280128013 0xc56289471581 0x400b80150116) (w 0x14bc29580890032 0x74004809309a2 0x740038005001e 0x5c62080328007)) (q (w 0xc00480270002 0x282400640018016 0x14012802d0002 0x91c27b80928007) (w 0x400280030052 0xb429c868c8007 0x40018a09002e 0x1c40028013000a))) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h78 h87 h88 h95 h97 h103 h109 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u125 := (R u127 (R u117 (R u109 Z3164 109) 117) 127)
  have good : Claims4 f s2451688 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z971 18),(R u98 Z2151 98),Z3463⟩,⟨(R u87 Z329 87),(R u82 Z1323 82),Z2341,Z3793⟩,⟨Z548,Z1501,(R Z2643 u119 119),(R Z3940 u78 78)⟩,⟨Z781,(R u98 Z1839 98),(R Z3015 u121 121),Z4050⟩⟩,⟨⟨(R u65 Z115 65),(R u117 (R u87 Z1053 87) 117),Z2205,Z3545⟩,⟨Z397,(R Z1392 u95 95),(R u127 (R u109 Z2411 109) 127),Z3858⟩,⟨Z613,Z1541,(R u117 Z2733 117),Z3961⟩,⟨Z797,(R u98 Z1942 98),Z3113,Z4073⟩⟩,⟨⟨Z176,(R u82 Z1109 82),Z2250,Z3614⟩,⟨(R u65 Z446 65),Z1423,Z2479,(R Z3896 u78 78)⟩,⟨Z658,(R u34 (R u1 Z1668 1) 34),Z2794,Z3984⟩,⟨(R u18 (R u1 Z840 1) 18),Z2020,(R (R Z3225 u125 125) u128 128),(R Z4110 u103 103)⟩⟩,⟨⟨(R u65 Z238 65),(R u57 Z1248 57),Z2270,Z3706⟩,⟨Z522,Z1442,(R u98 (R u82 Z2587 82) 98),Z3917⟩,⟨(R (R Z748 u31 31) u47 47),Z1780,(R (R (R Z2910 u88 88) u119 119) u128 128),Z4013⟩,⟨(R u82 Z912 82),(R u57 Z2080 57),Z3341,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z982 18),(R u98 Z2160 98),Z3488⟩,⟨(R u87 Z340 87),(R u82 Z1331 82),Z2345,Z3816⟩,⟨Z555,Z1506,Z2655,(R Z3945 u78 78)⟩,⟨Z785,(R u117 (R u109 Z1886 109) 117),(R u127 Z3051 127),Z4056⟩⟩,⟨⟨(R u65 Z126 65),(R u117 (R u87 Z1065 87) 117),Z2221,Z3572⟩,⟨(R Z405 u88 88),Z1397,(R u127 (R u109 Z2424 109) 127),Z3863⟩,⟨Z617,Z1606,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3966⟩,⟨Z811,(R u98 Z1950 98),(R Z3122 u128 128),(R Z4079 u103 103)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2255,Z3618⟩,⟨(R u65 Z452 65),Z1427,(R Z2486 u128 128),Z3901⟩,⟨(R Z665 u78 78),(R u98 Z1736 98),(R u63 (R u55 Z2823 55) 63),Z3988⟩,⟨(R u82 (R u65 Z866 65) 82),Z2031,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z4116⟩⟩,⟨⟨Z289,Z1267,(R u109 Z2307 109),Z3724⟩,⟨Z529,(R (R Z1469 u31 31) u61 61),(R u55 Z2601 55),Z3923⟩,⟨Z757,Z1799,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4034⟩,⟨(R Z939 u23 23),(R u109 Z2097 109),Z3385,Z4149⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z999 82),Z2170,Z3496⟩,⟨Z363,(R (R Z1364 u31 31) u59 59),(R u109 Z2356 109),Z3830⟩,⟨Z560,Z1515,Z2679,(R Z3950 u78 78)⟩,⟨Z789,(R u34 Z1916 34),(R Z3068 u121 121),Z4061⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1082 18),Z2228,Z3579⟩,⟨(R u1 Z415 1),Z1404,(R (R Z2456 u47 47) u64 64),Z3873⟩,⟨Z621,(R (R Z1630 u31 31) u64 64),Z2753,Z3972⟩,⟨Z821,(R u55 Z1977 55),(R (R Z3199 u61 61) u64 64),Z4095⟩⟩,⟨⟨(R u1 Z205 1),Z1199,Z2259,Z3635⟩,⟨(R Z483 u2 2),Z1432,(R (R Z2538 u97 97) u121 121),(R Z3906 u103 103)⟩,⟨Z681,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 Z2863 55),Z3995⟩,⟨(R u18 (R Z900 u2 2) 18),Z2054,Z3321,Z4122⟩⟩,⟨⟨Z304,(R Z1286 u121 121),(R u109 Z2320 109),Z3759⟩,⟨Z539,Z1478,Z2628,(R Z3928 u103 103)⟩,⟨(R Z773 u95 95),(R u34 Z1813 34),(R u57 Z2969 57),Z4039⟩,⟨(R u87 Z950 87),(R u34 Z2122 34),Z3434,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1012 82),(R (R Z2195 u47 47) u59 59),Z3505⟩,⟨Z377,Z1387,(R u109 Z2363 109),Z3840⟩,⟨Z588,Z1530,Z2690,(R Z3955 u78 78)⟩,⟨Z793,(R u34 Z1923 34),(R (R Z3094 u59 59) u64 64),(R Z4067 u103 103)⟩⟩,⟨⟨(R Z164 u2 2),(R u18 Z1089 18),Z2233,Z3594⟩,⟨(R u65 Z434 65),Z1412,(R Z2461 u64 64),Z3878⟩,⟨Z632,(R (R Z1655 u95 95) u128 128),(R u117 Z2783 117),Z3977⟩,⟨(R Z825 u78 78),Z2015,Z3221,(R Z4105 u103 103)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1205 u23 23),Z2266,Z3680⟩,⟨Z512,Z1438,(R u34 (R u18 Z2561 18) 34),Z3911⟩,⟨Z695,Z1754,Z2897,Z4005⟩,⟨(R u82 Z906 82),(R Z2059 u103 103),Z3331,Z4135⟩⟩,⟨⟨Z315,(R u18 Z1305 18),(R (R u109 Z2326 109) u125 125),Z3764⟩,⟨Z544,(R (R Z1496 u95 95) u125 125),Z2636,Z3934⟩,⟨Z777,(R u98 Z1829 98),Z3003,Z4044⟩,⟨(R u87 Z962 87),(R u34 Z2135 34),Z3452,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z972 18),(R u98 Z2154 98),Z3464⟩,⟨Z331,(R u82 Z1325 82),Z2342,Z3794⟩,⟨Z550,Z1502,(R Z2645 u119 119),(R Z3941 u78 78)⟩,⟨Z782,(R u98 Z1840 98),(R Z3016 u121 121),Z4051⟩⟩,⟨⟨(R u65 Z117 65),(R u117 Z1058 117),Z2217,Z3546⟩,⟨(R Z400 u88 88),(R Z1393 u95 95),(R u127 Z2414 127),Z3859⟩,⟨Z614,(R Z1547 u78 78),(R u117 Z2736 117),Z3962⟩,⟨Z808,(R u98 Z1943 98),(R Z3118 u128 128),Z4075⟩⟩,⟨⟨Z184,(R u82 Z1120 82),Z2252,Z3615⟩,⟨(R u65 Z447 65),Z1424,(R Z2482 u128 128),Z3897⟩,⟨(R u109 Z659 109),(R u34 (R u1 Z1669 1) 34),Z2805,Z3985⟩,⟨(R u82 (R u65 Z859 65) 82),Z2021,(R (R Z3226 u125 125) u128 128),(R Z4112 u103 103)⟩⟩,⟨⟨Z249,(R u57 Z1254 57),Z2271,Z3716⟩,⟨Z524,Z1444,Z2594,(R Z3918 u78 78)⟩,⟨(R (R Z749 u31 31) u47 47),Z1792,(R u57 Z2922 57),Z4014⟩,⟨(R u82 Z914 82),(R Z2086 u45 45),Z3352,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z983 18),(R u98 Z2161 98),Z3489⟩,⟨(R u87 Z343 87),(R u82 Z1332 82),Z2349,Z3817⟩,⟨Z556,Z1508,Z2656,(R Z3946 u78 78)⟩,⟨Z786,(R u109 Z1887 109),(R u127 Z3061 127),Z4057⟩⟩,⟨⟨(R u65 Z127 65),(R u117 Z1069 117),Z2222,Z3574⟩,⟨Z406,Z1399,(R u127 Z2427 127),Z3864⟩,⟨Z618,Z1617,(R (R u117 Z2749 117) u119 119),Z3967⟩,⟨Z812,(R u55 Z1964 55),(R Z3123 u128 128),Z4081⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2256,Z3619⟩,⟨Z455,Z1428,(R Z2487 u128 128),Z3902⟩,⟨Z674,(R u98 Z1737 98),(R u55 (R (R Z2829 u23 23) u53 53) 55),Z3991⟩,⟨(R u18 Z886 18),Z2051,Z3317,Z4117⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),Z1273,(R u109 Z2309 109),Z3745⟩,⟨Z530,(R (R Z1470 u31 31) u61 61),Z2622,Z3924⟩,⟨Z759,(R u34 Z1800 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4035⟩,⟨(R Z940 u23 23),(R u109 Z2103 109),Z3395,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1000 82),Z2185,Z3498⟩,⟨Z369,(R (R Z1366 u31 31) u59 59),(R u109 Z2357 109),Z3833⟩,⟨Z562,Z1516,Z2680,(R Z3952 u78 78)⟩,⟨Z790,(R u34 Z1917 34),Z3071,Z4063⟩⟩,⟨⟨Z146,(R u18 Z1083 18),Z2229,Z3589⟩,⟨(R u1 Z417 1),Z1406,(R (R Z2458 u47 47) u64 64),Z3874⟩,⟨Z624,(R (R Z1631 u31 31) u64 64),(R Z2776 u53 53),Z3973⟩,⟨Z822,(R Z1980 u47 47),(R (R Z3200 u61 61) u64 64),Z4099⟩⟩,⟨⟨(R u1 Z206 1),Z1201,Z2261,Z3637⟩,⟨(R Z484 u2 2),Z1433,(R u34 (R u18 Z2551 18) 34),Z3907⟩,⟨Z691,Z1746,(R u55 Z2865 55),Z3996⟩,⟨(R u82 Z901 82),Z2055,Z3325,Z4123⟩⟩,⟨⟨Z305,Z1288,(R (R u109 Z2323 109) u125 125),Z3760⟩,⟨Z541,Z1481,Z2629,Z3929⟩,⟨(R Z774 u95 95),(R u98 Z1826 98),(R u57 Z2971 57),Z4041⟩,⟨Z952,(R u34 Z2125 34),Z3437,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1023,(R (R Z2196 u47 47) u59 59),Z3521⟩,⟨Z378,(R Z1388 u95 95),Z2367,Z3841⟩,⟨Z590,Z1533,Z2691,(R Z3957 u78 78)⟩,⟨Z794,(R u98 Z1932 98),(R (R Z3096 u59 59) u64 64),Z4068⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1094 18),Z2235,Z3595⟩,⟨(R u65 Z437 65),Z1413,Z2462,Z3879⟩,⟨(R Z643 u45 45),(R (R (R Z1656 u88 88) u95 95) u128 128),(R u117 Z2787 117),Z3979⟩,⟨(R u18 (R u1 Z833 1) 18),Z2016,Z3222,(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),Z1235,Z2267,Z3684⟩,⟨Z513,Z1439,(R u98 (R u82 Z2577 82) 98),Z3912⟩,⟨Z724,Z1763,(R (R Z2906 u119 119) u128 128),Z4006⟩,⟨(R u82 Z907 82),(R Z2060 u103 103),Z3333,Z4137⟩⟩,⟨⟨Z318,Z1311,(R (R u109 Z2327 109) u125 125),Z3765⟩,⟨Z545,(R (R Z1497 u95 95) u125 125),Z2640,Z3936⟩,⟨Z778,(R u98 Z1836 98),Z3004,Z4046⟩,⟨Z963,(R u34 Z2137 34),Z3456,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z974 18),(R u98 Z2157 98),Z3465⟩,⟨(R u87 Z332 87),(R u82 Z1328 82),Z2343,Z3799⟩,⟨Z551,Z1503,(R Z2646 u119 119),(R Z3942 u78 78)⟩,⟨Z783,(R u98 Z1841 98),(R u127 Z3049 127),(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z118 65),(R u87 Z1063 87),Z2218,Z3550⟩,⟨(R Z403 u88 88),Z1394,(R u127 Z2418 127),Z3860⟩,⟨Z615,(R Z1551 u78 78),(R u117 Z2745 117),Z3964⟩,⟨Z809,(R u98 Z1944 98),(R Z3119 u128 128),Z4077⟩⟩,⟨⟨Z185,(R u82 Z1121 82),Z2253,Z3616⟩,⟨(R u65 Z449 65),Z1425,(R Z2484 u128 128),Z3898⟩,⟨(R u109 Z660 109),(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2811 55) 63),Z3986⟩,⟨(R u82 (R u65 Z862 65) 82),Z2026,(R (R Z3227 u125 125) u128 128),(R Z4113 u103 103)⟩⟩,⟨⟨Z261,Z1262,Z2273,Z3719⟩,⟨Z525,Z1446,(R u55 Z2595 55),Z3919⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1794 u97 97) u103 103),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4015⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z2091 109),Z3355,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z985 18),(R u98 Z2163 98),Z3491⟩,⟨(R Z348 u103 103),Z1341,(R Z2351 u45 45),Z3823⟩,⟨Z557,Z1510,Z2670,(R Z3947 u78 78)⟩,⟨Z787,(R u117 (R u109 Z1898 109) 117),(R u127 Z3062 127),Z4058⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1077 18),Z2223,Z3575⟩,⟨(R u1 Z408 1),Z1400,Z2435,Z3866⟩,⟨Z619,(R (R Z1628 u31 31) u64 64),(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3969 u103 103)⟩,⟨Z813,Z1965,Z3177,Z4085⟩⟩,⟨⟨Z194,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2257,Z3620⟩,⟨Z471,Z1429,Z2488,Z3903⟩,⟨Z675,(R u98 Z1739 98),Z2859,(R Z3993 u103 103)⟩,⟨(R u18 Z890 18),Z2052,Z3318,Z4118⟩⟩,⟨⟨Z300,(R Z1283 u121 121),(R u109 Z2311 109),Z3756⟩,⟨Z531,(R (R Z1471 u31 31) u61 61),Z2623,Z3925⟩,⟨(R Z771 u95 95),(R u34 Z1810 34),Z2965,Z4036⟩,⟨(R u87 Z948 87),(R (R Z2114 u97 97) u121 121),Z3399,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1010 82),(R (R Z2191 u47 47) u59 59),Z3500⟩,⟨Z372,(R (R Z1367 u31 31) u59 59),(R u109 Z2358 109),Z3835⟩,⟨Z565,Z1527,Z2681,(R Z3953 u78 78)⟩,⟨Z791,(R u34 Z1918 34),(R (R Z3092 u59 59) u64 64),Z4064⟩⟩,⟨⟨Z147,(R u18 Z1087 18),Z2230,Z3591⟩,⟨(R u1 Z424 1),Z1407,(R (R Z2459 u47 47) u64 64),Z3875⟩,⟨Z626,Z1644,(R u117 Z2781 117),Z3974⟩,⟨Z823,Z2011,(R (R Z3201 u61 61) u64 64),Z4101⟩⟩,⟨⟨(R u1 Z211 1),Z1202,Z2262,Z3639⟩,⟨Z501,Z1436,(R u34 (R u18 Z2557 18) 34),Z3909⟩,⟨Z692,Z1751,(R u55 Z2866 55),Z3999⟩,⟨(R u82 Z902 82),Z2056,Z3327,Z4133⟩⟩,⟨⟨Z307,(R u18 Z1299 18),(R u109 Z2324 109),Z3762⟩,⟨Z542,(R Z1494 u95 95),Z2630,Z3931⟩,⟨(R Z775 u95 95),(R u98 Z1827 98),(R u57 Z2972 57),Z4042⟩,⟨(R u87 Z960 87),(R u34 Z2128 34),Z3439,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1046 u23 23) u53 53),Z2199,Z3524⟩,⟨Z384,(R Z1389 u95 95),Z2369,Z3849⟩,⟨Z598,Z1535,Z2697,(R Z3959 u78 78)⟩,⟨Z795,(R u98 Z1936 98),Z3111,Z4070⟩⟩,⟨⟨Z172,(R u82 Z1107 82),Z2240,Z3596⟩,⟨(R u65 Z440 65),Z1414,Z2466,Z3881⟩,⟨Z656,(R (R (R Z1657 u88 88) u95 95) u128 128),(R u117 Z2788 117),Z3980⟩,⟨(R u18 (R u1 Z836 1) 18),Z2018,Z3223,(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),Z1236,Z2268,Z3697⟩,⟨Z518,Z1440,(R u98 (R u82 Z2583 82) 98),Z3914⟩,⟨Z735,Z1764,(R (R (R Z2907 u88 88) u119 119) u128 128),Z4009⟩,⟨(R u82 Z909 82),Z2064,Z3337,Z4139⟩⟩,⟨⟨(R Z323 u23 23),(R u82 Z1316 82),(R (R u109 Z2328 109) u125 125),Z3773⟩,⟨Z546,(R (R Z1499 u95 95) u125 125),(R Z2641 u119 119),Z3938⟩,⟨Z779,(R u98 Z1837 98),Z3007,Z4048⟩,⟨Z967,(R u98 Z2145 98),Z3460,Z967⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z981 18),(R u98 Z2158 98),Z3467⟩,⟨(R u87 Z334 87),(R u82 Z1329 82),Z2344,Z3813⟩,⟨Z554,Z1504,Z2647,(R Z3944 u78 78)⟩,⟨Z784,Z1852,(R u127 Z3050 127),Z4054⟩⟩,⟨⟨(R u65 Z125 65),(R u117 (R u87 Z1064 87) 117),Z2219,Z3564⟩,⟨(R Z404 u88 88),Z1395,(R u127 (R u109 Z2420 109) 127),Z3861⟩,⟨Z616,(R Z1552 u78 78),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3965⟩,⟨Z810,(R u98 Z1948 98),(R Z3120 u128 128),Z4078⟩⟩,⟨⟨Z186,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2254,Z3617⟩,⟨(R u65 Z450 65),Z1426,(R Z2485 u128 128),Z3899⟩,⟨(R u109 Z663 109),(R u98 Z1735 98),(R u63 (R u55 Z2814 55) 63),Z3987⟩,⟨(R u82 (R u65 Z864 65) 82),Z2029,(R u127 Z3258 127),Z4115⟩⟩,⟨⟨(R Z272 u2 2),Z1264,(R u109 Z2306 109),Z3722⟩,⟨Z528,Z1447,Z2598,Z3921⟩,⟨Z752,(R (R Z1795 u97 97) u103 103),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4016⟩,⟨Z917,Z2094,Z3372,Z4146⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z998 82),Z2166,Z3495⟩,⟨Z353,(R (R Z1363 u31 31) u59 59),(R Z2354 u45 45),Z3824⟩,⟨Z558,Z1513,Z2678,(R (R Z3949 u78 78) u103 103)⟩,⟨Z788,Z1905,(R u127 Z3063 127),Z4059⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1081 18),Z2224,Z3578⟩,⟨(R u1 Z411 1),Z1401,Z2446,Z3868⟩,⟨Z620,(R (R Z1629 u31 31) u64 64),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3970⟩,⟨Z820,(R u55 Z1968 55),(R (R Z3198 u61 61) u64 64),Z4091⟩⟩,⟨⟨(R u1 Z195 1),Z1196,Z2258,Z3632⟩,⟨Z472,Z1430,(R Z2511 u53 53),Z3904⟩,⟨Z680,(R u98 Z1742 98),(R u55 Z2860 55),(R Z3994 u103 103)⟩,⟨(R u18 Z891 18),Z2053,Z3319,Z4120⟩⟩,⟨⟨Z302,(R Z1285 u121 121),(R u109 Z2317 109),Z3758⟩,⟨Z532,(R (R Z1473 u31 31) u61 61),Z2624,Z3926⟩,⟨Z772,(R u34 Z1812 34),(R u57 Z2966 57),(R Z4038 u103 103)⟩,⟨(R u87 Z949 87),Z2117,Z3417,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1011 82),(R (R Z2193 u47 47) u59 59),Z3501⟩,⟨Z375,Z1369,(R u109 Z2361 109),Z3837⟩,⟨Z575,Z1528,Z2682,(R Z3954 u78 78)⟩,⟨Z792,(R u34 Z1922 34),(R (R Z3093 u59 59) u64 64),Z4065⟩⟩,⟨⟨Z158,(R u18 Z1088 18),Z2231,Z3593⟩,⟨(R u1 Z426 1),Z1411,(R (R Z2460 u47 47) u64 64),Z3876⟩,⟨Z630,(R (R (R Z1654 u88 88) u95 95) u128 128),(R u117 Z2782 117),Z3975⟩,⟨(R Z824 u78 78),Z2013,Z3220,(R Z4103 u103 103)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1204 u23 23),Z2265,Z3641⟩,⟨(R (R Z510 u66 66) u78 78),Z1437,(R u34 (R u18 Z2560 18) 34),Z3910⟩,⟨Z694,Z1753,(R u55 Z2869 55),Z4000⟩,⟨(R u82 Z903 82),Z2057,Z3328,Z4134⟩⟩,⟨⟨Z309,(R u18 Z1303 18),(R (R u109 Z2325 109) u125 125),Z3763⟩,⟨Z543,(R (R Z1495 u95 95) u125 125),Z2635,Z3933⟩,⟨(R Z776 u95 95),(R u98 Z1828 98),Z2991,Z4043⟩,⟨(R u87 Z961 87),(R u34 Z2131 34),Z3445,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u87 Z1051 87),Z2201,Z3525⟩,⟨Z388,(R Z1390 u95 95),(R Z2381 u78 78),Z3854⟩,⟨Z612,Z1539,(R u117 Z2732 117),(R Z3960 u78 78)⟩,⟨Z796,(R u98 Z1937 98),Z3112,Z4072⟩⟩,⟨⟨Z175,(R u82 Z1108 82),Z2242,Z3613⟩,⟨(R u65 Z443 65),Z1421,Z2472,Z3895⟩,⟨(R u109 Z657 109),(R u34 (R u1 Z1663 1) 34),Z2793,Z3983⟩,⟨(R u18 (R u1 Z838 1) 18),Z2019,(R (R Z3224 u125 125) u128 128),(R Z4108 u103 103)⟩⟩,⟨⟨(R u65 Z237 65),(R u57 Z1242 57),Z2269,Z3703⟩,⟨Z519,Z1441,(R u98 (R u82 Z2586 82) 98),Z3916⟩,⟨(R (R Z747 u31 31) u47 47),Z1766,(R (R (R Z2909 u88 88) u119 119) u128 128),Z4010⟩,⟨(R u82 Z910 82),(R u57 Z2067 57),Z3339,Z4140⟩⟩,⟨⟨Z328,(R u82 Z1319 82),Z2329,Z3774⟩,⟨Z547,Z1500,(R Z2642 u119 119),Z3939⟩,⟨Z780,(R u98 Z1838 98),(R Z3013 u121 121),Z4049⟩,⟨Z970,(R u98 Z2148 98),Z3462,Z970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
