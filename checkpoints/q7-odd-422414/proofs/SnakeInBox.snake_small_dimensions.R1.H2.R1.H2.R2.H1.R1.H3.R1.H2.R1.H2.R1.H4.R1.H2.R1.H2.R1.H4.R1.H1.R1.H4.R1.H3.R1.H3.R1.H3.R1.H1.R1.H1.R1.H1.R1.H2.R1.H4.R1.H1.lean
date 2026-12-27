import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2514690 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106114751783085) (lf 12617996333166656798742) (lf 3342697)) (node (lf 10035389090457605750796) (lf 66524279136309) (lf 1925227) (lf 126454038577176)) (node (lf 837755303000948874) (lf 103916399599773) (lf 136355885252788) (lf 2031736)) (node (lf 58827831877675) (lf 58829174300683) (lf 3162407) (lf 58827831877675))) (node (node (lf 11208417415) (lf 3959857203) (lf 136903762043033) (lf 3539313)) (node (lf 7748434236364146507923) (lf 106115288719513) (lf 68727060930605) (lf 113261375242286)) (node (lf 12953297049) (lf 96718788228421268288241712) (lf 136904768684216) (lf 12953297049)) (node (lf 1053937981860438154) (lf 14027432077) (lf 3522871) (lf 1053937981860438154))) (node (node (lf 11476885643) (lf 4094074931) (lf 778319) (lf 3473785)) (node (lf 118207768879239) (lf 11584834534455804051498) (lf 1925295) (lf 113262180548666)) (node (lf 10847144907794660253702) (lf 56630687899719) (lf 1056863) (lf 10847144907794660253702)) (node (lf 15906250925) (lf 114912858316945) (lf 3293509) (lf 15906250925))) (node (node (lf 43433863536647) (lf 30239992635415) (lf 66528037642343) (lf 95667175669776)) (node (lf 14564139161) (lf 35738222026781) (lf 16175145137) (lf 117661569302606)) (node (lf 7046766631) (lf 7047028807) (lf 3416479) (lf 7046766631)) (node (lf 11745452199) (lf 117661972979858) (lf 3359067) (lf 11745452199)))) (node (node (node (lf 9799024774) (lf 132504104607919) (lf 118761685926086) (lf 3457387)) (node (lf 3422740499) (lf 31339772715033) (lf 1630362445917470794) (lf 138548666662936)) (node (lf 10478020865789331144716) (lf 139101174472877) (lf 13872528070710125199448) (lf 136354877866086)) (node (lf 58827831861259) (lf 113263389532298) (lf 3359023) (lf 58827831861259))) (node (node (lf 13745036271623) (lf 3691405331) (lf 1558297154291384394) (lf 3473779)) (node (lf 1237015) (lf 136901614297241) (lf 139104127639757) (lf 128654538260526)) (node (lf 1417385) (lf 11806492703664571351088) (lf 68727329366109) (lf 1417385)) (node (lf 3288703019) (lf 12322848423588720623686) (lf 3506491) (lf 3288703019))) (node (node (lf 15944059559947) (lf 12416622771) (lf 1884387) (lf 3391869)) (node (lf 118209782145171) (lf 103916399648939) (lf 1080992568866095278) (lf 128655343566906)) (node (lf 100616656707719) (lf 12027664488512367419398) (lf 8658067577) (lf 100616656707719)) (node (lf 26941189349415) (lf 132505178579089) (lf 3359055) (lf 26941189349415))) (node (node (lf 9731956871) (lf 11437260579116744491030) (lf 66528037642281) (lf 113259361976336)) (node (lf 32437539397651) (lf 68723570860061) (lf 203417436569682) (lf 131955220676686)) (node (lf 11879653543) (lf 99135754527527676485877768) (lf 3547567) (lf 11879653543)) (node (lf 1450033) (lf 14564368595) (lf 3490139) (lf 1450033)))) (node (node (node (lf 4764852231) (lf 106114751733905) (lf 1777753) (lf 3244397)) (node (lf 5570453523) (lf 66524279119897) (lf 15906726059) (lf 117658213859356)) (node (lf 1237135) (lf 4362592315) (lf 136905641238745) (lf 138554169589866)) (node (lf 102816082665643) (lf 6241787981) (lf 3506479) (lf 102816082665643))) (node (node (lf 900803498022609030) (lf 100617462112403) (lf 1810525) (lf 3277173)) (node (lf 47830433718279) (lf 136902151184537) (lf 139104127393965) (lf 113261912113206)) (node (lf 1368103) (lf 106115490054320) (lf 14020102025498824769596) (lf 1368103)) (node (lf 7315267629) (lf 13893165199) (lf 3375425) (lf 7315267629))) (node (node (lf 918820095555379338) (lf 12416622741) (lf 1612345848116297798) (lf 3359103)) (node (lf 118209782145159) (lf 846779546229620890) (lf 62129722695729) (lf 113262583201856)) (node (lf 127005875298439) (lf 118210990497927) (lf 8658034753) (lf 127005875298439)) (node (lf 11142112670088899674126) (lf 1728595) (lf 3490127) (lf 11142112670088899674126))) (node (node (lf 13892722831) (lf 828762948696850582) (lf 136904835915977) (lf 128652524994576)) (node (lf 3959660571) (lf 68723839311901) (lf 2007157) (lf 126458199326806)) (node (lf 15637815465) (lf 15638077641) (lf 3522833) (lf 15637815465)) (node (lf 35737416622097) (lf 16443449557) (lf 3359079) (lf 35737416622097)))) (node (node (node (lf 13355786375) (lf 8855234388183685070992) (lf 136903762043093) (lf 3408241)) (node (lf 14161207443) (lf 106115288719541) (lf 62129722712141) (lf 131951865233436)) (node (lf 1581213) (lf 4228341807) (lf 136905574121688) (lf 1581213)) (node (lf 102816082649227) (lf 14832738507) (lf 3408183) (lf 102816082649227))) (node (node (lf 2885804043) (lf 102266796671155) (lf 139103053717661) (lf 3375481)) (node (lf 10268893319) (lf 9150449853405299277976) (lf 1974479) (lf 131953610063926)) (node (lf 30239724199943) (lf 1745101) (lf 139104597409980) (lf 30239724199943)) (node (lf 12684992683) (lf 62127843434513) (lf 3547567) (lf 12684992683))) (node (node (lf 25839664226311) (lf 9002857885867424759956) (lf 15638257831) (lf 3473791)) (node (lf 10330428896601853558792) (lf 102816283967642) (lf 13577380161132188794928) (lf 128655746220096)) (node (lf 1035927981531652230) (lf 127008023044231) (lf 3260675) (lf 1035927981531652230)) (node (lf 11879702699) (lf 712787) (lf 3424599) (lf 11879702699))) (node (node (lf 13892706439) (lf 100617260679318) (lf 136904835670185) (lf 105563317338136)) (node (lf 12550643867) (lf 106115557187765) (lf 13724936103172250435636) (lf 138552827412566)) (node (lf 8560118009301034123400) (lf 1663051) (lf 3227941) (lf 8560118009301034123400)) (node (lf 62125695672337) (lf 16443416725) (lf 3506535) (lf 62125695672337))))) (node (node (node (node (lf 1138823) (lf 97318524526737) (lf 12617996332616565440534) (lf 3359083)) (node (lf 10035389090457605750792) (lf 35737953558569) (lf 59930565173323) (lf 128653061865496)) (node (lf 33537051025429) (lf 139100906021037) (lf 138554908508340) (lf 2064508)) (node (lf 32438747488267) (lf 7181262859) (lf 3162411) (lf 32438747488267))) (node (node (lf 13355901063) (lf 3557187603) (lf 977398781112287384) (lf 3359091)) (node (lf 954848893111279762) (lf 136902151184567) (lf 13429788191944845393964) (lf 117659421818926)) (node (lf 12953264273) (lf 11806492703664705601592) (lf 1121530463204868280) (lf 12953264273)) (node (lf 1053944578930204810) (lf 15906611405) (lf 3391803) (lf 1053944578930204810))) (node (node (lf 13624369291) (lf 7852171315) (lf 6376054863) (lf 3187075)) (node (lf 118209782161559) (lf 11584834534455804051482) (lf 1892559) (lf 117660227125306)) (node (lf 10847144912192706764806) (lf 56630687948871) (lf 1056831) (lf 10847144912192706764806)) (node (lf 15906349229) (lf 132505178595529) (lf 3342661) (lf 15906349229))) (node (node (lf 9961593089371192508422) (lf 11437260579666835947558) (lf 62129454243881) (lf 100065222246416)) (node (lf 119309428007049) (lf 68723839311931) (lf 1085497268139327664) (lf 1687630)) (node (lf 3825606697) (lf 5973352521) (lf 3449251) (lf 3825606697)) (node (lf 11745452175) (lf 14228807826) (lf 3391835) (lf 11745452175)))) (node (node (node (lf 1105927) (lf 106114751766673) (lf 118761685926038) (lf 3506539)) (node (lf 5570224147) (lf 66524279136297) (lf 1630362445917470762) (lf 100066027552796)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 13872528070710125199416) (lf 138553901154406)) (node (lf 10994520702001000833034) (lf 128656552321162) (lf 3408175) (lf 10994520702001000833034))) (node (node (lf 40133852274697) (lf 3959840787) (lf 1558297154291384346) (lf 3506547)) (node (lf 30238247673875) (lf 136902151184565) (lf 139104127639725) (lf 131953073193006)) (node (lf 1482921) (lf 12953559225) (lf 68727329366077) (lf 1482921)) (node (lf 4094009387) (lf 12322848423588720623630) (lf 3522875) (lf 4094009387))) (node (node (lf 24740957921293) (lf 12685058227) (lf 1917155) (lf 3416479)) (node (lf 12282159239) (lf 103916399648923) (lf 1974385) (lf 131953878499386)) (node (lf 127005875314855) (lf 118211393167559) (lf 8658067569) (lf 127005875314855)) (node (lf 26941189349391) (lf 132505178546321) (lf 3408207) (lf 26941189349391))) (node (node (lf 96216999387271) (lf 101717107957927) (lf 13282196222757367775272) (lf 117657408552976)) (node (lf 1946378259) (lf 35738221977629) (lf 203417436569650) (lf 136353267253326)) (node (lf 12416524455) (lf 14564270279) (lf 3383707) (lf 12416524455)) (node (lf 35737416622125) (lf 14832804051) (lf 3318163) (lf 35737416622125)))) (node (node (node (lf 2617434119) (lf 132504104607913) (lf 66526426882073) (lf 3342701)) (node (lf 10403094675) (lf 66524816023593) (lf 1062978719843958954) (lf 1277980)) (node (lf 10335993998) (lf 4362592311) (lf 136905641238713) (lf 136355548954736)) (node (lf 96218878664843) (lf 7315529805) (lf 3522863) (lf 96218878664843))) (node (node (lf 900812294652502150) (lf 102816485367955) (lf 6241820701) (lf 3309941)) (node (lf 47832447000599) (lf 136901614182553) (lf 1080994218401956012) (lf 1490998)) (node (lf 30239724216359) (lf 178126521466952) (lf 14020102025498287898684) (lf 30239724216359)) (node (lf 7315365933) (lf 936862535504150670) (lf 3408193) (lf 7315365933))) (node (node (lf 1171471) (lf 16443187381) (lf 1612345848116297766) (lf 3383707)) (node (lf 7896026202252887867526) (lf 103366643826858) (lf 70926084153425) (lf 117660629778496)) (node (lf 1035927981531660455) (lf 127008023109831) (lf 8657969217) (lf 1035927981531660455)) (node (lf 11142112670088899641358) (lf 5839167571) (lf 3539279) (lf 11142112670088899641358))) (node (node (lf 11745222795) (lf 101167352135846) (lf 136904835915945) (lf 131951059927056)) (node (lf 3959644179) (lf 68723570810909) (lf 8389599349) (lf 128657222615126)) (node (lf 12416524425) (lf 15638143177) (lf 3473689) (lf 12416524425)) (node (lf 62126769446959) (lf 14564368533) (lf 3408231) (lf 62126769446959)))) (node (node (node (lf 10134610055) (lf 1466419) (lf 119311441764505) (lf 3441009)) (node (lf 12013756563) (lf 101717107974297) (lf 62129722712109) (lf 136349911810076)) (node (lf 1253521) (lf 4228309039) (lf 136905574121656) (lf 1253521)) (node (lf 129205167055019) (lf 15906480331) (lf 3424567) (lf 129205167055019))) (node (node (lf 5033287691) (lf 100067639189650) (lf 139103053652125) (lf 3408249)) (node (lf 12282175639) (lf 1531963) (lf 1974447) (lf 136351656640566)) (node (lf 56628540203047) (lf 14228750536) (lf 139104597278908) (lf 56628540203047)) (node (lf 11611234445) (lf 62127843418129) (lf 3178821) (lf 11611234445))) (node (node (lf 43431850270727) (lf 1499191) (lf 15503777959) (lf 3506559)) (node (lf 12416393367) (lf 1548349) (lf 13577380161131920359472) (lf 131954281152576)) (node (lf 1384489) (lf 963883583378350214) (lf 3293443) (lf 1384489)) (node (lf 97318524477583) (lf 5839151123) (lf 3473751) (lf 97318524477583))) (node (node (lf 13892968591) (lf 1515577) (lf 1117024664621465800) (lf 113259898847256)) (node (lf 102814874558611) (lf 106115557187757) (lf 139104933028053) (lf 1884262)) (node (lf 1400875) (lf 5302231115) (lf 3260709) (lf 1400875)) (node (lf 62126769446953) (lf 1761367) (lf 3539303) (lf 62126769446953))))) (node (node (node (node (lf 1204359) (lf 106114751783081) (lf 119311441748167) (lf 3391851)) (node (lf 7674638247921714299016) (lf 35737953558553) (lf 59930565173291) (lf 131951596797976)) (node (lf 33537051025421) (lf 139100906021021) (lf 2039929) (lf 128658296356966)) (node (lf 58827831894059) (lf 113813212455051) (lf 3244331) (lf 58827831894059))) (node (node (lf 13356032135) (lf 32439284424723) (lf 1117012018828214424) (lf 3391859)) (node (lf 954862087519248530) (lf 101717107875993) (lf 13429788193594314162220) (lf 1425454)) (node (lf 105563586494608) (lf 11806492703664705601584) (lf 2072701) (lf 105563586494608)) (node (lf 1053944579064422538) (lf 1695823) (lf 3440955) (lf 1053944579064422538))) (node (node (lf 13624500363) (lf 4094107701) (lf 7181492323) (lf 3219847)) (node (lf 12282159251) (lf 11584834534455803985946) (lf 1892527) (lf 1523770)) (node (lf 100617059377319) (lf 56630151012359) (lf 778303) (lf 100617059377319)) (node (lf 8707709976289488486540) (lf 114912858284177) (lf 3211591) (lf 8707709976289488486540))) (node (node (lf 9731956875) (lf 11437260579666835947542) (lf 66527500754985) (lf 102264245534736)) (node (lf 7969822186296669536392) (lf 33539064504349) (lf 7852548179) (lf 126457662455886)) (node (lf 7046832169) (lf 7047094345) (lf 3482023) (lf 7046832169)) (node (lf 11745419407) (lf 1744981) (lf 3440987) (lf 11745419407)))) (node (node (node (lf 1543626759) (lf 132504104607917) (lf 118761685827734) (lf 3539307)) (node (lf 3422773267) (lf 66524279136281) (lf 1630362445917274154) (lf 105563585773596)) (node (lf 1269911) (lf 9298010295745849426076) (lf 13872528070710125068344) (lf 131957099724906)) (node (lf 10994736874783114616842) (lf 1679437) (lf 3440943) (lf 10994736874783114616842))) (node (node (lf 84122371432583) (lf 11289668611578937106450) (lf 1558297154291318810) (lf 3539315)) (node (lf 47830433718291) (lf 136901614280857) (lf 139104396091597) (lf 102266795671606)) (node (lf 1482925) (lf 12953559217) (lf 14020102025498824900700) (lf 1482925)) (node (lf 7315234859) (lf 12322848423588720590862) (lf 3277117) (lf 7315234859))) (node (node (lf 95117487743115) (lf 16443154611) (lf 1892455) (lf 3473789)) (node (lf 14429642887) (lf 103916399583387) (lf 70926084186217) (lf 136351925076026)) (node (lf 100617059360903) (lf 113812943986823) (lf 8658067521) (lf 100617059360903)) (node (lf 34637770743847) (lf 941365585509941392) (lf 3440975) (lf 34637770743847))) (node (node (lf 113809185431687) (lf 101717107957911) (lf 13282196226605859799080) (lf 1179664)) (node (lf 32437539397643) (lf 68723839311925) (lf 203417436438578) (lf 138552290541646)) (node (lf 15637749927) (lf 15638012103) (lf 3162383) (lf 15637749927)) (node (lf 35737416622121) (lf 16443416787) (lf 3514795) (lf 35737416622121)))) (node (node (node (lf 4764917767) (lf 132503030800529) (lf 66526426865689) (lf 3285391)) (node (lf 10403111059) (lf 66524816023577) (lf 1941613) (lf 126454307012636)) (node (lf 1286297) (lf 4362592303) (lf 136905641107641) (lf 138554572243056)) (node (lf 102815948431499) (lf 7315496973) (lf 3277107) (lf 102815948431499))) (node (node (lf 900812294652559497) (lf 102816619585683) (lf 8389369885) (lf 3342709)) (node (lf 47832446984211) (lf 7084382990303170461848) (lf 1974507) (lf 126456051843126)) (node (lf 56628003282983) (lf 1679561) (lf 139104664527037) (lf 56628003282983)) (node (lf 7315234829) (lf 1712209) (lf 3440961) (lf 7315234829))) (node (node (lf 25839664226315) (lf 16443220149) (lf 1612345848116068390) (lf 3408255)) (node (lf 31337759301653) (lf 103366643826842) (lf 13577380161132188991568) (lf 1572928)) (node (lf 1035923583082487942) (lf 118211393151111) (lf 3162371) (lf 1035923583082487942)) (node (lf 11142112669538808283150) (lf 696403) (lf 3359063) (lf 11142112669538808283150))) (node (node (lf 13892706443) (lf 101167352135830) (lf 136905372803273) (lf 85772107743256)) (node (lf 3959644171) (lf 68723570745373) (lf 8121131093) (lf 131955757547606)) (node (lf 15637881001) (lf 14564270217) (lf 3490077) (lf 15637881001)) (node (lf 62125695688721) (lf 16443482325) (lf 3424615) (lf 62125695688721)))) (node (node (node (lf 11208351879) (lf 32439284441139) (lf 136903762043081) (lf 3457393)) (node (lf 14161240211) (lf 136901614297269) (lf 68726792478797) (lf 102266258800686)) (node (lf 1581209) (lf 1581121) (lf 136905573990584) (lf 1581209)) (node (lf 129205167022219) (lf 14832771277) (lf 3473719) (lf 129205167022219))) (node (node (lf 2885902347) (lf 102266662445202) (lf 121510263619740) (lf 3424633)) (node (lf 14429659287) (lf 33539064487979) (lf 1925351) (lf 138550679928886)) (node (lf 56628003266567) (lf 1630279) (lf 139104060407996) (lf 56628003266567)) (node (lf 15906218155) (lf 62127843385361) (lf 3195205) (lf 15906218155))) (node (node (lf 43433863553039) (lf 31339772796967) (lf 1044962122311188646) (lf 3539327)) (node (lf 14563877015) (lf 35738222026805) (lf 16175177937) (lf 136352327729216)) (node (lf 3288670247) (lf 1035941177416278150) (lf 3326211) (lf 3288670247)) (node (lf 11879702695) (lf 679955) (lf 3490135) (lf 11879702695))) (node (node (lf 7600842263877932630150) (lf 35737953558581) (lf 1080992019110232232) (lf 117657945423896)) (node (lf 12550627475) (lf 139101174472891) (lf 139104933028021) (lf 1917034)) (node (lf 32438747504683) (lf 7181295691) (lf 3309861) (lf 32438747504683)) (node (lf 62125695639569) (lf 12617996333166656897094) (lf 3178857) (lf 62125695639569))))) (node (node (node (node (lf 1204363) (lf 97318524493969) (lf 119311441649815) (lf 3441003)) (node (lf 1204243) (lf 66524816023607) (lf 59930564976683) (lf 136349643374616)) (node (lf 51131384569869) (lf 139101174472885) (lf 66528306077785) (lf 131956831289446)) (node (lf 58827026554891) (lf 128656686547147) (lf 3309867) (lf 58827026554891))) (node (node (lf 7305658333200028598407) (lf 3959873587) (lf 5570650139) (lf 3424627)) (node (lf 954862087519273109) (lf 136901614297257) (lf 139104396091627) (lf 126455514972206)) (node (lf 160532187676712) (lf 11806492703664705568816) (lf 70926889492541) (lf 160532187676712)) (node (lf 1417261) (lf 43435743043599) (lf 3473723) (lf 1417261))) (node (node (lf 7453250302387237781643) (lf 7852236853) (lf 194620672491619) (lf 3375485)) (node (lf 14429642899) (lf 11584834533905444192282) (lf 1695919) (lf 126456320278586)) (node (lf 96218610196615) (lf 56630687883271) (lf 210015311609918) (lf 96218610196615)) (node (lf 1433647) (lf 132505178595473) (lf 3490121) (lf 1433647))) (node (node (lf 113809185431691) (lf 11437260579666835849238) (lf 66528037642313) (lf 105562780467216)) (node (lf 1269787) (lf 33539064438813) (lf 7852417075) (lf 128656685744206)) (node (lf 7046897705) (lf 7047028745) (lf 3514795) (lf 7046897705)) (node (lf 792729753094504590) (lf 7852433491) (lf 3473755) (lf 792729753094504590)))) (node (node (node (lf 2617368583) (lf 132503030833297) (lf 118211594469526) (lf 3178861)) (node (lf 5570256915) (lf 66524816023605) (lf 1630361895557480490) (lf 113260167282716)) (node (lf 1269903) (lf 9298023808193998979228) (lf 13872528070709319761976) (lf 136355146301546)) (node (lf 10994736881380184383498) (lf 7315497035) (lf 3457327) (lf 10994736881380184383498))) (node (node (lf 92918464454791) (lf 102816619602099) (lf 1558297153620230170) (lf 3178869)) (node (lf 30238247673863) (lf 136902151184553) (lf 139104396091565) (lf 105565330604086)) (node (lf 12081004712) (lf 12953526449) (lf 14020102025498824900668) (lf 12081004712)) (node (lf 4094042157) (lf 12322848423038629232654) (lf 3350935) (lf 4094042157))) (node (node (lf 95118293049483) (lf 12685090997) (lf 57731273482311) (lf 3539325)) (node (lf 14429905047) (lf 102816351084699) (lf 62129722695761) (lf 138550948364346)) (node (lf 127005875364007) (lf 127008023060679) (lf 8658034801) (lf 127005875364007)) (node (lf 11142112670088899674150) (lf 1080978823225868432) (lf 3457359) (lf 11142112670088899674150))) (node (node (lf 11745239183) (lf 100617327796375) (lf 136905372803303) (lf 126453501706256)) (node (lf 1946378251) (lf 68723839311917) (lf 203416228479026) (lf 1753174)) (node (lf 12416589993) (lf 14564335817) (lf 3490065) (lf 12416589993)) (node (lf 26941189333009) (lf 14832836821) (lf 3162467) (lf 26941189333009)))) (node (node (node (lf 11208302727) (lf 132504104607889) (lf 66526426767385) (lf 3375473)) (node (lf 12013723795) (lf 66524279021593) (lf 68727060930667) (lf 128653330300956)) (node (lf 1286289) (lf 4228341815) (lf 136904835801273) (lf 138555109113976)) (node (lf 129205167038635) (lf 14027432139) (lf 3359031) (lf 129205167038635))) (node (node (lf 1812062219) (lf 837769598330101906) (lf 68725718556701) (lf 3252619)) (node (lf 47832446984199) (lf 9150418326558640242840) (lf 1974503) (lf 128655075131446)) (node (lf 56628540153895) (lf 1745097) (lf 139104597410012) (lf 56628540153895)) (node (lf 11879686315) (lf 62127843434573) (lf 3522881) (lf 11879686315))) (node (node (lf 43431850270731) (lf 16443154581) (lf 1612345298024710182) (lf 3441023)) (node (lf 31337759301641) (lf 103366643761306) (lf 13577380161132188991536) (lf 126456722931776)) (node (lf 1035927981128999046) (lf 127007486173319) (lf 3187075) (lf 1035927981128999046)) (node (lf 97318524510375) (lf 5704933395) (lf 3408215) (lf 97318524510375))) (node (node (lf 11745222791) (lf 101167352037526) (lf 136905372803241) (lf 100065759117336)) (node (lf 10537361555) (lf 95509714816837451367415836) (lf 8389566517) (lf 136353804124246)) (node (lf 15637749897) (lf 15638012041) (lf 3178789) (lf 15637749897)) (node (lf 62126769446957) (lf 14832803989) (lf 3457383) (lf 62126769446957)))) (node (node (node (lf 13355835527) (lf 3691421747) (lf 119311441666201) (lf 3482023)) (node (lf 14161436819) (lf 106115288719529) (lf 68727060930637) (lf 105564793733166)) (node (lf 1581201) (lf 35738222010417) (lf 1121530463204868280) (lf 1581201)) (node (lf 1053944579064430763) (lf 15906513101) (lf 3506487) (lf 1053944579064430763))) (node (node (lf 11476787339) (lf 1482805) (lf 778327) (lf 3449251)) (node (lf 100615582834823) (lf 32439015923739) (lf 1925327) (lf 105565599039546)) (node (lf 56628540137479) (lf 56630151028807) (lf 1139544861982818492) (lf 56628540137479)) (node (lf 12685025453) (lf 132505178595533) (lf 3227973) (lf 12685025453))) (node (node (lf 43433863536651) (lf 34638441930791) (lf 1908841) (lf 83572547584016)) (node (lf 119307280507017) (lf 35738222026797) (lf 16175177905) (lf 138551351017536)) (node (lf 3825541159) (lf 1035945575462789254) (lf 3350935) (lf 3825541159)) (node (lf 96218744414351) (lf 14363033811) (lf 3539287) (lf 96218744414351))) (node (node (lf 1187857) (lf 31339772813337) (lf 1117024664621220008) (lf 1245208)) (node (lf 12550627467) (lf 139100906021045) (lf 138555110105268) (lf 1966192)) (node (lf 58827026571307) (lf 5302214667) (lf 3326245) (lf 58827026571307)) (node (lf 62126769446929) (lf 12617996333166656897046) (lf 3309929) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c6633681f50d49 0x1c6e0fa81ff0d3d 0x1c6c33081f30ccd 0x1c6e1b7833a8cc3) (w 0x163238ec6530be1 0x1c862fa871f8c7e 0x1c8e37d84610e01 0x16da392c6530b61)) (q (w 0x18fc31e45b78ad2 0x186a2dac5b50e4f 0xcea30dc63d0c7e 0x194c2c4441f883e) (w 0x18f623085088b13 0x1ca62b586510a8d 0x1942395c6530c71 0x1c7431c472d8ca6))) (q (q (w 0x1cc62b285f68e5f 0x1cb431c473388ae 0x165a39ac5470e5b 0x194c30b472b8e56) (w 0x136c39cc6510e6f 0xf1419d473b8a8e 0x18dc30843c18782 0x15ba1e2c4a30af2)) (q (w 0x4ec0e7456f8bda 0x1cfe0f983268e7b 0x1a623a0c65b0a8d 0xc6434f474385c2) (w 0x306060840c8d3f 0x7423a2c43f0ddd 0xc4434e4747830a 0x33c089469d862a)))) (q (q (q (w 0x1d2e14382628e93 0x17c23a6c2e30641 0x186c26b45f18e6e 0x6f429c474f8a1e) (w 0x108429047518372 0x1d5618883248ea7 0x17422e7c61f0b9d 0x1d5e2c885d18bda)) (q (w 0x17823acc5630b35 0x159c2d445e18ca6 0x1d7632585a28eb7 0x1c0a3adc75b0bd1) (w 0x1784323475f8a9a 0xccc2af85c28ec3 0x195c2a347638afe 0x106e20d841e8caf))) (q (q (w 0x1b8a20fc5650b1d 0x1a923b2c00900ea 0x165a3b3c6e300f6 0x1cac13347698ca6) (w 0x99c3b485b08ed7 0x159e2b3859e8edb 0x17522ecc63f0bb1 0x187c32c45d58ca6)) (q (w 0x74c2c7c5470b1e 0x164e2b485928edf 0x19223b8c5d90b99 0xa1c38047738c96) (w 0x4ba3bac6b30daa 0x157c2bf47778402 0x1894276455f824e 0xbf416a457f8ac2))))) (q (q (q (q (w 0x1dee17e82d68ef3 0x1a8603a80730d41 0x3fc3bec0730225 0x1b5418986b28eff) (w 0x1e0e03d81128f03 0x49a3c2c2090661 0x1d742cc43c5878a 0x1e2613482c30f0f)) (q (w 0x17223c5c2270585 0x192c2f1478d8ca6 0x1c023c7c5d70bc7 0x153c38047918a92) (w 0x1b542a887008f27 0x115439885da8f2b 0x166a3ccc4010f2f 0x1c94328471f8e3e))) (q (q (w 0xbc4328c547064a 0x1a5c17887108e4b 0x1e7623084548f37 0x8f23cfc4450df9) (w 0x17b432d47a1849a 0x1e4e3c986fe8cb7 0x1e8e17c822f05a5 0x18723d2c23504e9)) (q (w 0x10d4381461d8aca 0xce41e747a78d26 0x194c30143cf866e 0x186e30d850e8f53) (w 0xade094812d056d 0x189a3d5c1f1064d 0x1cdc30147ad8c7e 0x188e32986228c07)))) (q (q (q (w 0x9a329c4f30a61 0x188c30b47af86aa 0x189432585988c47 0x1ece31c850e8f63) (w 0x180e26c86030919 0x1ed6124824f05a9 0x1ede29687730c75 0x1c7e0ea871f04c5)) (q (w 0x15523dcc4410dc5 0x42bb87bb8c86 0x5fc0c387bd824e 0x1f0632586248f7f) (w 0x19fa3e1c18503a9 0x9a23e2c11d051a 0x1f1e2a284eb0f62 0x1f26312864b0be5))) (q (q (w 0x96c38087c50ee9 0x155c2aa80008f8b 0xbec0db83308aab 0x17ca0d2c1a50342) (w 0x1dcc30c45578eba 0x99c395850e8be7 0x1f2e325858a8e57 0x89c13247cd8b46)) (q (w 0xa1414386868f9f 0x1f4618683308d0f 0xb1a1e1c3c30675 0x16aa3e9c545044e) (w 0x2a408945698ad2 0x1f5609d84568b57 0x1b123ebc5650b39 0x1f6610d822705b2)))))) (q (q (q (q (q (w 0x1f4a2e4c7370b91 0xb6c29d45a38b46 0x186c26d473789e2 0x1f6e3c382628c37) (w 0x18923eec3f10a01 0x187c30446258f96 0x14f412a85368c13 0x1f7e12685008c3f)) (q (w 0x1f4a3ebc7d70bed 0x4ec0c284570aae 0x192c30247d3888a 0xcc23f1c5990fc3) (w 0x18fc30347e5853e 0x13a424486278c4e 0x1fa62b482c08fcf 0x1d92302c7cb0c09))) (q (q (w 0x1f2e3dc83a500f2 0x168a3f5c0fd0d89 0x14f22b0c58b0ac2 0x2cc33f45a387ea) (w 0x1fbe17e853a8fdb 0x1fc635581f10ce5 0x1fc23f9c1c703e6 0x125c29947f18cc2)) (q (w 0x1fde14686dc8feb 0x28412883f3014d 0x29e1b5835c8143 0xf8a128c40f0816) (w 0x1fee1f487f9800a 0x17d23fec49709b1 0x5ac13a45f58c7e 0x1dac285463f82aa)))) (q (q (q (w 0x84012840e8ed7 0x20061f7833a8fff 0x200e00e80250765 0x135a402c62509dd) (w 0x12160e78453090a 0x201e1f883750675 0x103a021c0430715 0x61435f480986aa)) (q (w 0x124c25e84489017 0x1b5c22286d8901b 0x20463eb8266901f 0x117c409c4f10a31) (w 0x185c32384d70a5a 0x117c29048158a82 0x16342fb8484902f 0x15ac2b185650c2e))) (q (q (w 0x99c2cb859b0b3a 0x15142a0828d08c2 0xfac1f144858276 0x14740ba847c8ac7) (w 0x182424645658a32 0x165e31f82788ad7 0xccc00087bb0b75 0x87411287bc8b37)) (q (w 0x16ee04e83e2843b 0x10342fbc3e907c5 0x7c3ddc40f0c7f 0x206e17d82d69033) (w 0x14da3b1c763024d 0xdac1ad481d87e2 0x30620d80c086b7 0x1432118c23104e9))))) (q (q (q (q (w 0x13cc20dc5470e5a 0x207e2f186548e5b 0x166a410c5470852 0x13ba1bdc37b06fe) (w 0x122215fc48f057e 0x954169437f892e 0xd4c2074823849a 0x13a42f6862a86a7)) (q (w 0x159c2ee48258bd2 0x209e16d82d68acf 0x196e2a3865b0bb9 0x1952414c6550a8d) (w 0x19262a386490c96 0x170c199464b8a5a 0x1956323852e8b87 0x1184228872f0a1d))) (q (q (w 0x17762f685dc9057 0xb1c416c5690cb9 0x16e42d0482f8a8e 0x151c132865d0b43) (w 0x1024011840a9063 0x20d617482c29067 0x20de419835d0811 0x55241cc7350c79)) (q (w 0x20ee13982750042 0x114239cc7390a8d 0x26413a483d88c2 0x16fe2df8332907f) (w 0x9da420c46f0a31 0x5b423e48438546 0x17062e08332908b 0x151a2f4c5ed0bd1)))) (q (q (q (w 0xcc2416c2c3105a 0x207c215484785b6 0xd0c1d4481f8a8e 0x212e19e83ac9093) (w 0x1472426c285064d 0xc743f8484f8546 0x18f62a7863c8fe3 0x1d2a3a6c3110e99)) (q (w 0xc5c3c4474b8626 0x1c962a687248f13 0x22adc55b0001 0x1564000455d8aba) (w 0x15662bb81268003 0x49a2bbc579024d 0x15f409345798af6 0xcce2de8332824f))) (q (q (w 0x151a1b4c5c706d1 0x19642a3457b8cba 0x15d62f685748a8f 0x15c21b4c5ed06d1) (w 0x190c2f745718b72 0x15b6321856c8afb 0x160a2c0c6430b01 0x191419945838c86)) (q (w 0x15de31b85768667 0x22dcc6370b7d 0x18542bc40018c2a 0x156e2f5855a8af3) (w 0x15722dec5eb0b81 0xfb43ef455d8b5e 0x16fe2a6874c8b5f 0x172a2e0c37d1091))))))) (q (q (q (q (q (q (w 0x3c441a45c78bc6 0x17b600e82788bd7 0x1d8a2f7c2e10645 0x1040d0461586c6) (w 0x1404c85968c6f 0xb540dc81a08c87 0x1c04e864585b2 0x197639485b08cb3)) (q (w 0xeba3a6c73909b1 0x70c25947df8ee2 0x3e416a41c38a76 0x21263b0842c906b) (w 0x68232ec65d064d 0x17cc2974851807e 0x143a42ac4d910a7 0x10322dac3270b6a))) (q (q (w 0xbf429e4857819e 0x216e13d884690b3 0x9ca3a6c4970e99 0x1eb42e6485d82d2) (w 0xd141d6485f89d2 0xf741bd486180b6 0x218e2e3842886f7 0xffa432c7610855)) (q (w 0x8ea433c42b0f1e 0x21a616b82d301fa 0x114421485e90bf1 0x4ba435c37d0686) (w 0x14c2436c2ab055e 0x219617480f110ca 0x10a427484830a59 0x16dc194486f8ee6)))) (q (q (q (w 0x139c215464f8c9e 0xea2273c5310bd6 0x22298c4d50b92 0x17fa438c0cb018a) (w 0xcf442b45ff8b7a 0x21ce25b883690af 0xff424486090bb5 0xf641be8343088a)) (q (w 0x219621a886490eb 0x127e250849f0ec5 0x14da250c73909a9 0xf4420541c38386) (w 0x1d8e17186508e73 0x139e21a80f109cd 0x1792321c09f0c85 0x209421448778f5a))) (q (q (w 0x20861be8820904b 0xcea43cc0bd0815 0x184a21cc4390876 0xfbc40e487b8abe) (w 0x21f624b852c903b 0x1034204809907c5 0xec006855c90ff 0x10322aec3ad0752)) (q (w 0x157c3004881867a 0x21f6279887c9107 0x221616c83030341 0x8ea443c3590819) (w 0x222e16b88898496 0x16c4193488d85b2 0x224604d8274911f 0x1962449c34307f9))))) (q (q (q (q (w 0x6dc31b4895813e 0x65c16b489785aa 0xd3c43f489985f6 0xf44276434f866e) (w 0x2276181812e9137 0x227e20d87370645 0x6362bb85850319 0x14da2bbc2a30661)) (q (w 0x92411e4585895a 0x544450c27904ee 0x14c42548a38196 0xcea425c113081a) (w 0x221a452c41d0832 0xe7438d48a781a2 0xb8c191471b87de 0x1d5617187549153))) (q (q (w 0x22ae27e829d0a35 0x22b625583030a79 0x22be27e82ff0a75 0x22c632b87ad09d1) (w 0x324459c23504f1 0x22de12a8502916b 0x11cc45cc2a70a41 0x22f60b785209177)) (q (w 0x224a1bdc3d506f5 0x196e32d889387b2 0xcc245fc4af0a71 0xba427348c185f6) (w 0x230e278851a89cf 0x231619b84fb0ac9 0x231e23b846f02a9 0x21fa464c4ab0a71)))) (q (q (q (w 0x17121a5c3370696 0xcdc21e43338666 0x119409b84528b8b 0x11961cc8800826f) (w 0x8da1dfc3bf0785 0x165411642378496 0xf0e0c4848e845b 0xd4a1cdc39b0a79)) (q (w 0x18aa2cac09d012a 0xacc29048cb8bba 0xce425942b388e6 0x233e1ec83fe919b) (w 0x100a468c3d907f9 0xf64469c4290f1e 0x235e3ad82c491ab 0x147246cc21b04e5))) (q (q (w 0x13f428d48db89fa 0x834109886d025e 0x14dc38d851891bb 0x23862e8860a91bf) (w 0x14e2471c2af0a41 0xfc428148e58382 0x146a474c51b11cf 0x31411e48eb84aa)) (q (w 0x2152476c27304ee 0x47c10c48558a86 0x10aa477c12b025a 0x1dd428548f181e2) (w 0x8404c800891e7 0xff427284508133 0x160c0c744e58c7a 0x66416b45838ab2)))))) (q (q (q (q (q (w 0x23d614a86ba8c7b 0x119e2338469093d 0x1562234c19d05b1 0x49a47bc1eb03da) (w 0xb6247cc1eb03da 0x2247dc2d70496 0x92c29d48fd818e 0x24062ea87b291ff)) (q (w 0x1f7e1a187df1125 0x3fc481c0fd0011 0x7cc23085b4920b 0x143c39784548b6b) (w 0xb5c04d82d28e5f 0xea41c784d4920f 0x185c2fc85d1076e 0x108433f43b78e3a))) (q (q (w 0xd2484c2850eea 0x114a071c0e302e6 0x1254245490b8bea 0x1f263e484e8921b) (w 0x8ea28fc4f10a3d 0x1ec4133490f849a 0x1484278827b09d2 0x26420647b18a32)) (q (w 0x1f5c22b40998812 0x164c0e847d784ce 0x244e1bf87029223 0xc3a1cbc3970799) (w 0xb6248ac1bf0496 0x1db4193491784de 0x246604b80088edb 0x246e154832f0249)))) (q (q (q (w 0x1ee248ec1ab0f79 0x664446491f898e 0x1db6142876c9243 0x1bf2491c22704c5) (w 0x24243594925830a 0x20241f4840c9213 0x2494362435586aa 0x1f6e3ed82c2924f)) (q (w 0x8f23e6c7cd0581 0x24a613c82770532 0x5ac495c23d04e9 0x24b645081550256) (w 0x43400480ff089a 0x47c36a492f923e 0x247c352871903e6 0x4ec2b081ce9263))) (q (q (w 0x15140c2892f0d66 0x3fc36286a501ce 0x1bfc498891f0012 0x24be25f86fc8ac3) (w 0x4d43de45618ac2 0x12e42b04933827a 0x1bea2b0c4c30df6 0x24bc48f86a50fa6)) (q (w 0x247c2cb80e70d66 0x274086840f067a 0x15842ca87eb0136 0x14e41d1843c8ac3) (w 0xd543fc45958a76 0x4342b083559012 0x1f4e0fa86648ac3 0x1daa3f5c22709d9))))) (q (q (q (q (w 0x1c043e2872309e6 0x4ec22685450a82 0xeca3b5c91f0d4a 0xed420387f986f2) (w 0x11143fe881506fe 0x24bc404c541092e 0x16743b4861d0c12 0x33c359876b1262)) (q (w 0x1643df48158152 0x24d62a281cf03a6 0x16243f086171011 0x12fc37e89350b16) (w 0x1a9409d89310452 0x33c359876b123e 0x1b5408f866d0152 0x9a4144827f050a))) (q (q (w 0x19fc09d881504ce 0x2a406780bd0d66 0x44c48f86a50a8a 0x162638185610f4e) (w 0x117c278885309ad 0x16223b5c5210a3a 0xc9c2c4c6d50232 0x150413387690b62)) (q (w 0x1acc09d89310a8a 0x247c35285610e92 0xa142c447698152 0x1acc05e867f0ed2) (w 0x158408985610e92 0x16419983488b13 0xd260f9876c8667 0x1da62b087490d65)))) (q (q (q (w 0x121649884850e01 0x67a3b6c8c507c5 0x14f402382fd0612 0xecc38d839f0742) (w 0x202620388a5070a 0x5ec40ac593039d 0x1f1c22b87d90bf6 0x2a42b08545088a)) (q (w 0x21fc19e87690276 0x15942788589118a 0x202422684cb0696 0x158448f8481090a) (w 0x47c33681f50b12 0x2a409d83490daa 0x24bc2a085450ed2 0x2f448f867f0d4a))) (q (q (w 0x44c06380cd0012 0x93429c43498ac2 0x15060f9884c890b 0x1bea2b0c91f0d49) (w 0x23021a4c3490986 0x12e437f4589841a 0xdb420643498692 0x1740e9476986e6)) (q (w 0xd261a487b88f8f 0x103c205801f014d 0x1f363e681d4814f 0x74a3ecc4111101) (w 0x1b1409d8227100a 0x165c32c84450d66 0x1bf437d809f03ea 0x158437f87cb0cda)))))))) (q (q (q (q (q (q (q (w 0x1c4029891f0a8a 0xf4426184b900f2 0x4443dc83b1081e 0xd263dc84bf0692) (w 0xb521d8c4250815 0x1c0694561910a 0x4c446c40d38006 0x164c2b481cf0582)) (q (w 0x9cc06589188cb3 0x4ec37d47b984ee 0x4a40b487d08f97 0x9cc06581550256) (w 0xd243a247d184ea 0x1d1611d82d28693 0x8f21afc36d06bd 0x12c3de48058496))) (q (q (w 0x111427548098092 0x214e1a183ac909b 0x1aca440c3b909b5 0xbc434947cb8f96) (w 0x23660b7851a910b 0xeba48fc54b09a9 0x24c637487070686 0xb8c3f4c7e90af5)) (q (w 0x161e2ad8586926b 0x10c442c418b8316 0x39c246842d092a 0x151416982d502f6) (w 0x8143bb493785fa 0x24e60dc81a28eef 0x55e0f384c502ad 0xb4249dc23b05a9)))) (q (q (q (w 0x664004493d8476 0x250607f82d6927f 0xdf43fe85c90755 0x193c3fa49438772) (w 0x1402327c2f1086a 0x14f44a2c53907ea 0xdf442487f4928f 0x4ba424c5450a86)) (q (w 0x150c4a149498322 0x1dc00449438a8a 0x253608e86d49297 0x9e24a7c0fd0225) (w 0x1cc4a549518136 0x2556070887892a7 0x255e00e807b02a9 0xb524acc0ff0011))) (q (q (w 0x1afa4adc2d90372 0x454346469f8d3e 0x21961ec886492bb 0x22b24afc24f05a5) (w 0x251618184ab128a 0x14024b0c30310d1 0x1d440de85a38b46 0xe8c25d84b292c7)) (q (w 0x1d4429d85390342 0x12cc25d81a092cb 0xce41fa853d037a 0x1dc0f3496792ca) (w 0x253418886c492d3 0x4ba4b5c279046a 0xa6c4a6869d12b6 0x256e4b5826b054a))))) (q (q (q (q (w 0x256c362894905b1 0x2534188896b04d6 0x44a4adc2a50536 0x254c089496b80ee) (w 0x12f4225495b92b6 0xcdc1f1496d88ba 0x25c6206896f86ba 0x25344b9c3150d49)) (q (w 0x253418986b312b6 0x9244af40db81b6 0x5bc0b581e692b7 0x25d608e878092bf) (w 0x1a4a27fc5a309fd 0x1c0c37f86fd0c9e 0x4542a184ff0a72 0x13040f481bf0382))) (q (q (w 0x9ec0a684bb03ce 0x25d4154829b129a 0x193e48286c48b47 0x36c4a683110b46) (w 0x118425d86ca8b47 0xebc2e685f508aa 0x1b1c05386c30686 0x2ec2a28131029e)) (q (w 0x25d415486cd00a6 0x2534188807b0d82 0x1304364837d04f2 0x3f404d809d0d82) (w 0x168c4ba80bb00f6 0x244a6831101b6 0x1a942d1807700e6 0xa6c097894d062a)))) (q (q (q (w 0x25ca2d1c975054a 0xa942d1812f0322 0xa6e4a689750536 0x1a74152c14d1141) (w 0x25d405d80050536 0xc4406d864f129a 0x131c1ae40db929a 0xdac04d8279029e)) (q (w 0x2404e840f0816 0x116c2cb429b819e 0x26c13c829b0b47 0x33c004809d081e) (w 0x29c0a7807c8537 0xd4e1a989568d87 0x17da4abc5f712e1 0x168c2064971800e))) (q (q (w 0x131c4b74973819e 0x25c42068973029e 0x33c14d826b000e 0x25ce263825092e3) (w 0x103c2d180cf029e 0x168e067826b12e2 0x228234ec69d0d3d 0x33c14d80070b46)) (q (w 0x27c0f282788537 0x1cc004807b014e 0x131414d8749019e 0x168e18c86a48537) (w 0x1b1234fc09f0479 0xa6e14d89718b46 0x9e2451c0051145 0x1a7415c814d0492)))))) (q (q (q (q (q (w 0x13040d1497581b6 0x5ac34e807703ce 0xc094829f02de 0x25d400289288347) (w 0x68e067829b0346 0xa6c0d1814d12e1 0xa8c152869c8347 0x33c14d80050346)) (q (w 0xa6e26289728347 0x1a7635983170d89 0x1a7218bc3170d65 0xdf41d4469d8346) (w 0xb424b8c3b91253 0xcbc15a8249049e 0x6640abc95f02ae 0x334067810d0012))) (q (q (w 0xad64a9869d01b6 0x25ce3ff80250c7d 0x1e044bac11f0cd9 0x25e6101812e92ef) (w 0x257c0f3832f024a 0x53413c8249059e 0x3fc07c89770012 0x36c4a982b50226)) (q (w 0x77c16c42b58d3a 0x102a4bbc23504f2 0x78c16b40a18142 0x198c18986670656) (w 0x31c089806f12ee 0xad634e82b501fa 0x44a4b5c0cd12d5 0x25ac00480c703c6)))) (q (q (q (w 0x25ee34e819912ef 0x4924bec14d04f1 0x25fe15a807f01b6 0x1034013837501c5) (w 0x10b449b87a681c7 0xea42e585e30fc2 0x1bfa2e5c54506fa 0x1b8c37e85cb0772)) (q (w 0x131c0f080e3067a 0xad40cd807f0976 0xb3c4bf80090d3a 0x39c087810d01fa) (w 0x38e34e819912f6 0x25da0f0c8fd0225 0x1a740cc80e301f2 0x1cc3a4815681c7))) (q (q (w 0x4920abc00301fe 0x1fc004896b01f2 0x1a740718157056a 0x5340f345cb81b6) (w 0x1d1247ec00900ee 0xcbc47e832b12b6 0x36c34e81570b96 0xcac48345cb81c6)) (q (w 0x1d162e5869d01c6 0x1e0400286c31165 0x38c0ab82b500fe 0x1a7407e811300f6) (w 0x36c3a285cb018e 0x1fe04f82d880f7 0x38c2e580fd00f6 0x25cc004407b8d3a))))) (q (q (q (q (w 0xc5436a40e381fe 0x1ec15ac6a502af 0x19403480088b97 0xfc00f80088e8b) (w 0x243ff827891fb 0x23f43a480ff059e 0x1b0a47ec0cf081e 0x44c0b58353022e)) (q (w 0x3f411a88b30142 0x33c47e8005000e 0x5ae00f81128143 0xd4e352831b0d65) (w 0x1b0e2e5807b0546 0x44a47ec9190225 0x25ce48c893780fa 0xec20b5c0cd02d5))) (q (q (w 0xec619a833907c6 0x218e2a28863075d 0x2407f819505ad 0x25de2e5832b0d3a) (w 0x4ba49dc7b51275 0x25dc49d829f0532 0x1a7407f85cb0656 0x12fc0d049778012)) (q (w 0xb5c16a8235056e 0x44c03e800701b6 0x25dc00380fd018e 0x47c361807b0d3a) (w 0x13b24bbc5cb0656 0x10ac10d85e50f5a 0x5ac01280e704f2 0xf441f183e9081a)))) (q (q (q (w 0xfa606680050a8a 0x71428684950f6d 0xfa441980a10822 0x13cc1d887a700a2) (w 0xd4c14f8299025e 0x9ec2a187010e06 0x1b0c03d869d01b6 0xcac08f832f0232)) (q (w 0x33400280030b96 0xfbc29d405192ee 0x103c1b587dd084a 0x16bc29d40a19066) (w 0x103401282790ac6 0x1414c80a10ff6 0x1ec06d8353019a 0x25dc2e5832b0d86))) (q (q (w 0x1514433405180a2 0x71622286b48143 0x12ca1d8c1d912b5 0xbfc16943e98746) (w 0xdf41dc86028b97 0xc4c35e46038a86 0xfa429d469d8dbe 0x1ac0f343e98a72)) (q (w 0x10f2035c207028e 0x51e1fa8439073a 0x146c28e83731089 0xcdc42285208873) (w 0x1b0e21c850307e2 0x58c12283910c29 0x14bc29684d5035e 0x135a1c8c54b09ae))))))) (q (q (q (q (q (q (w 0x1dc41d4452d88c2 0xbf4198461587fa 0x14e40a3853c8ee3 0x13f417f8538828f) (w 0x1fee15787708f6f 0x10b2433c2130ee1 0xf2c19d497786fa 0x1f263e484508797)) (q (w 0xf8c43f800506b9 0x152c24b84a086bb 0x5d41b9847e8943 0x61424541758a2e) (w 0x145e3ab81d288ff 0x230243fc4310a79 0x1e44381497b8546 0x1d7e3af86d48f23))) (q (q (w 0x151a4bfc2a304e5 0x1482399c4450e66 0x104c33f49818546 0x23b24c2c7011307) (w 0x93434f49878256 0x4ac0a288ec9313 0x263618886d49317 0xa8c4c7c9850ddd)) (q (w 0x1b8c2e889709323 0x11542fc86fd0cda 0x103413b833d0262 0x1c0437784610346) (w 0x10444c286fb0dfe 0x212438141a38a8a 0x1e9c37e86ff0dc6 0xcc409782db0612)))) (q (q (q (w 0x9d40a281dd049a 0x68c151884f04ee 0x104408c811f021a 0x12ec26084c701ce) (w 0x93413941a3898a 0xc5c15d81a29093 0x26c3d041a3931a 0xdb441b497184ea)) (q (w 0x1ec4c849938812 0x1cc04f800880f7 0x1d244b5840b04ea 0x79413b4991819e) (w 0x1b0a4cbc113132b 0x77419849998976 0x9cc0a7899904aa 0x265c06282bb0f42))) (q (q (w 0x68c4c8898f109e 0x10444c6831700f6 0x2676184812e9337 0x266c27e81dd0662) (w 0x3143d08273028a 0x263c42782bb132e 0x26340d1807b1322 0xcc203dc411062e)) (q (w 0xf8a0d1c2010612 0x1ec35247a187da 0xc444a6407b8632 0x232c277407b80f6) (w 0x1d224a6c3d9119e 0xdb42904991920a 0x3143d249978812 0x2407f81128f4b))))) (q (q (q (q (w 0x14844c7494f929e 0x66448c499b8822 0x158a4cfc2d505ae 0x260c3774563813a) (w 0x1d562a687549307 0x194a3fec54b0ff9 0x152c3fa46538a92 0x233e21f88ce8feb)) (q (w 0x17024bec0d112f9 0x110444945c18882 0x242618e89089127 0x265a4a2c12d1289) (w 0x110432d4997883a 0x150618985408cb7 0x1cb241cc54f1071 0x10fc469472d8a92))) (q (q (w 0x1d8e188876291a7 0x185249ac3111269 0xc542da46158886 0x21ae221886a8b6b) (w 0x19623b5c54b0ed5 0x10fc46846598632 0xd2e20e834a91a3 0x248243ec54f10f9)) (q (w 0x154c2a04921800e 0x208622088208a83 0x1d8a3efc4430fbd 0x153449a47638a9a) (w 0x235621f88d4926b 0x16d243ac44310e9 0x6f425945b58aa6 0x268612983308967)))) (q (q (q (w 0x79a15bc2b71181 0x14c2d549399272 0x269622284529347 0xcc24d3c4bb0d49) (w 0x269a4d4c299060e 0xa6419849ab8632 0x8c60628230935b 0x9d4004809f04a1)) (q (w 0x140aa49af80a2 0x176444949b1847a 0x53c21c49b38b9a 0x25c64b88112936b) (w 0x9dc13980971009 0x5144ce8998936f 0xaec47685a3098a 0x266612a83170546))) (q (q (w 0x13144da898708f9 0x213c352851b06e6 0xa8c18c82bb1332 0xa8c476484f862e) (w 0x26ac4278576930f 0x213e18886d5062e 0x1e5e1a187971125 0x13923ccc5450f31)) (q (w 0x173439385d90bea 0x1bbc1dc8343075a 0x1c8c33687670e02 0x14c03d83190a8a) (w 0x1bfa18cc6fb109e 0x240420044e59356 0x15142a1834308c2 0x266643883169203)))))) (q (q (q (q (q (w 0xea426a84831055 0x1bf437783b90686 0x19043c6861d0cda 0x150c230850f0c72) (w 0xaec45043a98a8a 0xc640894483862e 0x139413c84830136 0x1442628317023e)) (q (w 0x24e218cc999131a 0xc6413b83310222 0x13044c683170576 0x1b8c1d487008633) (w 0x9cc40283308753 0x1d2437d83a904f6 0x1c03981e70082 0xaec272811f0632))) (q (q (w 0x2634427831700f6 0xc6626384c1098a 0x1b8a1d4c5430e5d 0x19b41dc8483898e) (w 0x1bfc26ac98d023e 0x1c4d7472f9356 0xf4c2e14805818a 0x17741b4855d07fa)) (q (w 0x17e41db80d70ba2 0xd0c1d484550f32 0x1bec33f86e30dde 0x15142a187010e46) (w 0x213c402808700f6 0xc640a7814d0262 0x1cbc4c6811d062e 0x94206bc4c709ca)))) (q (q (q (w 0x53c0a680cf0c7e 0x1bbc067825112de 0xc5c18c814f029a 0x1b8a06bc0d7098e) (w 0x35c39186fb0f2e 0x213c0a7813100f6 0x131c27283170632 0xc660a588ec81af)) (q (w 0x20a06bc0d70b45 0x220c235436980b6 0xede0b488ec8753 0x22235c46f0a35) (w 0x1b42272c7b9029a 0x15162d18311098e 0x1b8a26ac4d50b45 0x186a2aec66d0772))) (q (q (w 0x35c0f4807b0a86 0xa643bb45c389aa 0x228230dc6d70bf3 0x2544089463f8196) (w 0xc5c2fc898c8e5f 0x22422fcc5a301ae 0xf6430a4797818a 0xdf426a807b0686)) (q (w 0x9444c489b48f33 0x33c13a8277029a 0x132c2d183170576 0x1e6426086d8900b) (w 0x15141d288050da6 0x151618885a3089a 0xc442a284c50dad 0x31408945458b46))))) (q (q (q (q (w 0xc442a286dc8f33 0x43413b45458bf2 0x20ae46786ee900b 0x136c3d3845f1155) (w 0x3c41ec861d0142 0x20ac34986ef0bb6 0x13540f4807b0a86 0x46418b80cf0152)) (q (w 0x168c1028201025e 0x286380854501ae 0x26d4427c24d025d 0x28413b82750e02) (w 0x17e42a28201040a 0x132c2d180d7062e 0xa640ee82768143 0x15162d180d7062e))) (q (q (w 0x1c18b82bb1255 0x151606b832f0a8a 0x170c23084c50c35 0x28418b831104f6) (w 0x44a188c0d70b46 0x9dc27281db0f2e 0x35c2d183170622 0xdf421741db8a8a)) (q (w 0x76e0ed898c8623 0x33c054807b1055 0x136c30b85d503b6 0x150c26a80d703d2) (w 0x131437d407b862e 0x1ec23085a301af 0xdf4247407b8142 0x76e02882748143)))) (q (q (q (w 0x168c25d807b0dfd 0xc5e1f6840a80f7 0x25ea019c3770065 0x23a44c04377841a) (w 0x151604a82d489ab 0x4b43d1863705a9 0x84c3f245a385f2 0x12bc27f88be8b87)) (q (w 0x79c13582d28bf3 0x1f96117812e8c37 0x1c52448c2011181 0x75c198492b89e6) (w 0x16b23d1c2f90f46 0x81419845ad8af2 0x111441e4939855e 0x1fd42f987fc92a3))) (q (q (w 0x3ee07d82d08be7 0x9d24b7c02304ed 0x262601081490fca 0x16be2d785630a75) (w 0x102c207836b1001 0x256e4ad8868931b 0xfa44a388cd0a01 0x94e1f482531333)) (q (w 0x26ae00e801b04ed 0x26be1b8836f0a41 0x140a1a6c34d0765 0x8d416949b9845e) (w 0x26640e089469377 0x26fe46184ea937b 0x9d413b814b0fc9 0x270e16483309383))))))))) (q (q (q (q (q (q (q (q (w 0x15262a486490ca5 0x1482324c47709a9 0x11cc329c51b11ce 0x2cc39549c5855e) (w 0x20ca395c28d0826 0xfb6473850307da 0x241a281c2ff05a9 0x4ec35849c78322)) (q (w 0x189c27549c98dca 0x89c313c44508fe 0x13ac31281ce9397 0xcc427088dc8c4b) (w 0x230e22f88c291bb 0x23744cec3071339 0x5e44b88158939b 0x142118031018e))) (q (q (w 0xcec1e4807d023a 0x138c1df84bb135e 0x148429a84fb096e 0xbf400280070a36) (w 0x273410988dd08ee 0xefe1be86e282b3 0xc023811104a1 0x3340b5840e939f)) (q (w 0x273e1f189cf0012 0xf8c080800304a1 0x108c1d089cf021a 0xe5c290819f079a) (w 0x12dc27184bb135e 0x12e428d853509f6 0xc2c18482fd023a 0x56410988dd096a)))) (q (q (q (w 0x40608f89cd08ee 0x4ec23f87e304c5 0xaac257812e82b3 0x5620cfc101055e) (w 0x566113831b088a 0x17fa1cbc2fd05a5 0x594236838f07ce 0x123c27784eb06c2)) (q (w 0x5640e7845308ae 0x1cc420f8445030a 0x16643e0859d0c12 0xc6c09d822704c6) (w 0xe86436810082b3 0x10f22ffc2fd0a71 0x138c1ce84fb0232 0x40418485390a26))) (q (q (w 0x4060cf83a1041a 0x1f8e35681850d6d 0xe8418481010a79 0x1ec4914101833e) (w 0x7443ab83aa833f 0x1d5e40a857a8743 0x205603d854b0a8d 0x74c0e780391239)) (q (w 0x20b603d882c91bb 0x9a248ec1f30649 0x11cc4714225844a 0x273606284e49247) (w 0x1faa4e7c05d0cd9 0xdf438247eb87b2 0x27461d683ab0686 0x19863f986610db5))))) (q (q (q (q (w 0x139232ec2870cb9 0xee43a649d38f4a 0x235c21649d58a96 0x142e39a850a91af) (w 0x9da39ac4f31071 0x50a41cc151017e 0x50e0e781d1001e 0x50a009c0130281)) (q (w 0x9ca0a0c5590b02 0x182424541438fca 0x27660ff888093af 0x13e24edc07b0e51) (w 0x16042ac49dd87ce 0x226e278889a8b03 0x20b23c5c07b0f15 0xb9c2ac482d844e))) (q (q (w 0x278622f851a93bf 0x11b24f1c1f30ec5 0x2796229845706c2 0xa2e145813304c5) (w 0x1fa603d81850fd1 0x13ba3edc07b0fb5 0x111c4eec4eb13ba 0x15642af857d0c6a)) (q (w 0x5f60be81ce888f 0xb021e5c3c90795 0x83c097457d830a 0x93436149e7842a) (w 0x111427749e98872 0x11f41b9851c93d7 0x12924f6c8ab09fa 0xe3c252487b90f6)))) (q (q (q (w 0x1cee230873a93df 0x111441487e1091d 0x157c30089e493e3 0x92c127827293e7) (w 0x1a2e143868a93eb 0xb5416c81b9061d 0xbde2d682f68373 0x1482187c2f10d1d)) (q (w 0x26e22d6c33b08f2 0x16c43d5468f87ea 0x152c37f47ab8e52 0xfbc1b9842293ef) (w 0x19da4fcc51d0a36 0x19e233bc68711ea 0x1942343c6870fee 0xab428e47f783e6))) (q (q (w 0x4ec3b742ad89fa 0x1c0d089068edf 0x4ec1a1873291eb 0x1b4402e866693f7) (w 0x24c1fc80a493fb 0x1a641788714814b 0x4ec28b885293ff 0x4c413d82768a2f)) (q (w 0x1482500c1d3064e 0x1f9441d4a0388de 0xc8c39f89fe940b 0x4bc3f2850293ff) (w 0x163e2c781d4940f 0x28262a881f30cb9 0x14723fbc5530fed 0xefc37e4a0b9372)))))) (q (q (q (q (q (w 0x10b41bd842a941b 0x1a2e345869a941f 0x1a6e35882870dd5 0x156a508c1850141) (w 0x16b2079c0f301ea 0x10f429e40f5918a 0x284e0db812e8b5b 0x4ba50ac13b1349)) (q (w 0x285e17e89990426 0x28250cc3090bf1 0x6143874a1b888a 0xc1c1f44a1d8d9a) (w 0x6143864a1f825a 0x4b410c4a218d96 0x6143e64a238256 0x1f4e3e986ca8f9b))) (q (q (w 0x289637481f50cd1 0x1352513c1710ee1 0x27e429d4a2982e2 0xd32516c4fd1457) (w 0x82c097434d8716 0xa7c0958a28945f 0x28c64e089e89453 0x1422519c0f905ad)) (q (w 0x195c393864b099e 0x192e0968a18899f 0x9dc207802504a1 0x28d60c287569433) (w 0xc6251bc72d0e29 0xddc50243198256 0x8bc2d14a058546 0x168c22c84d48b47)))) (q (q (q (w 0x117251cc4bd0546 0x241ac888702ea 0xb5c11a826b032a 0x4ac324488785aa) (w 0x1ca43d94649853e 0x219e14f88668f67 0x2322472c8e507d1 0xdac2124a3b8612)) (q (w 0x1eca1b5c40b081e 0x5a41984a3d88c2 0x28ea51fc2731076 0x13fe18484ab09fe) (w 0xc5e3ee83170a01 0x9d413b81690fc9 0xa7c09745018ee2 0x29063248a048fbb))) (q (q (w 0x101e011840706b5 0x28d2521c1c10431 0x9542bb4a358262 0x1b0c4764a459446) (w 0x29260128154948f 0x26c641d89b111d9 0x2136386892b1099 0x25ca495c9af028d)) (q (w 0x8f611e80070f2e 0x135626a8a450a35 0x26be00481510f71 0x44a520c4b71481) (w 0xf8c1b54a4b80ea 0x16262c489c0949b 0xca021c3990085 0x95c052403382ee))))) (q (q (q (q (w 0x5de06781da814b 0x28ba0edc1c70cc1 0x1ec16142578422 0xb1603d82c48587) (w 0xb02163c07b058d 0x1ec2f542c180f6 0x198603d87468bd7 0x24a23a3c44310a5)) (q (w 0x154c4ec48538882 0x192e080864a9253 0x151227fc12d09fd 0x4ac4e24097812e) (w 0x1cfe2a9873e8a8b 0x1922296c54f0a59 0x4b42fc46498202 0x235e03d88d68bf3))) (q (q (w 0x28223b7c31b0edd 0x1ec41749c18636 0x271621f89d0905f 0x27ea32ec3130cb9) (w 0x1ec27344438886 0x1f3e03d87ce89cf 0xa2a39fc3150e7d 0x11044bb428b8636)) (q (w 0x15f603d857c92ef 0x25323d1c2990f45 0x154432e443f887e 0x1d362a5874c8cbb) (w 0x145a221c31b0885 0x110450745178636 0x23040db881a8883 0x151451c81429183)))) (q (q (q (w 0x1c4c42687068287 0x38e06780e2909b 0x221c00480790991 0xb54428803f046a) (w 0x21463a480cf05ae 0x1ee40ce84b30b59 0x148427d8423066a 0x4bc0b481710a36)) (q (w 0x46417e877b1182 0x12ce0808771023a 0x26f22d6c1bd025d 0x4c413848879446) (w 0xc1c51189ac929b 0x27660db81a093a3 0xe8c42885631319 0x251c225853b0662))) (q (q (w 0x27440678317110e 0x14021d1c11f05fa 0xbf42d185f90fba 0x1a7c50c4851896a) (w 0x26363ee869f84ea 0x26b413a84df0909 0x192c4c68299060e 0x2302242c8510972)) (q (w 0x9d4280823501c6 0x1bf2428c0cf04ee 0x119c29749fb892e 0x1c9c3b984370a12) (w 0x195c41485490522 0x13cc03d82e90e5a 0x125c49786e2886f 0x190430e852d1102))))))) (q (q (q (q (q (q (w 0x1c0439186fb0a12 0x204083887c88cf 0x188430c85710ee6 0x275402e84d910aa) (w 0x1c6433686e30aba 0x130c24b84f3038e 0x119c25e86fd020f 0x71c38c866d0d26)) (q (w 0x47c380870309e6 0x46408e86ef130a 0xefc3ef44678dfe 0x1b8c02e852f8dc6) (w 0x12d437e86ef0972 0x186637d811f0cda 0x19062f187c110dd 0x20ac13d80a90b11))) (q (q (w 0x190431d85d70a1a 0x12d437e87a707b2 0x143638184f30dde 0x186428688650d89) (w 0x13cc37781190d26 0x4744c287010e06 0xb5a233c4670dde 0x7042488501021a)) (q (w 0xbf44a38771110e 0x1852286c11f13a2 0x1b8c2ae83bf067a 0x117c39184c308ba) (w 0x1bf422583d90e9e 0x4bc169894504d6 0x143413d829f0b5a 0x1c0417e8947092a)))) (q (q (q (w 0x1c644e8811d130a 0x49a135c11f0dfe 0x12fc2de86fd0936 0xef4148829709ea) (w 0x1ecc28486e30776 0x1c9c26b888109b6 0xeee2a3861d0cae 0xef602e84c30dc5)) (q (w 0x1c8c25e86fd0cc2 0x1ec2bd85930776 0x1bfc38c826b0d8a 0x1c0408f866d038e) (w 0x9ae08e89850cfe 0x4ba27ac29f0ee1 0xbf42fc85a310ce 0x143622f84e28a13))) (q (q (w 0x2c421983410b35 0x23c44688383015a 0x122c1c7882b07b2 0x614377844513e2) (w 0x1f842f186570bb2 0x12d437e807b1052 0x2c625b86fa815b 0x12d428486c5015a)) (q (w 0x46434981c704d6 0x1bbc08e89850cfe 0x17243a340ad88ce 0xd0602e84db04d7) (w 0x13d2135c26b1101 0x1dec2d681bd142e 0x1bea219c2fd128e 0x114a233c6fd097a))))) (q (q (q (q (w 0x736222848b039a 0x50c3dc80ff1181 0x73437d82a308b2 0x185c38e87a90e52) (w 0x125c38c845f09ae 0xa8c52086ff09aa 0x50e37e81c70e06 0x1c643e884b70dfd)) (q (w 0x15ec3f486590436 0x1b1403d82e9030a 0x46408f86930286 0x71c38180ad0546) (w 0x117c1a041438dfa 0x1b8c2ae86fb0e32 0x12fc25e86ff09aa 0x19b415181c7096a))) (q (q (w 0x1bbc0568143023e 0x10f41ce83b28287 0x9426488590086 0x140413b89af0382) (w 0x43c32780fd01fe 0xaec08c84b3021a 0xa8c3b888e509f6 0x28d21a0c10105fa)) (q (w 0xd0436288ed00f6 0x1c644e882a30dfa 0x2b40a181010dfe 0xf4c1fe4341838e) (w 0x148430884110b72 0x6d41ca845f0946 0x20444084d906ce 0x15c42ec86170106)))) (q (q (q (w 0x1d1c2e985cd0f1a 0x1b8c2ae805d0686 0xd0424084bf08ce 0xa8c0e3866d0e32) (w 0x40437f85250dde 0x2b608f80ad0286 0x61451081f50ce1 0x1ea40e687288287)) (q (w 0x125c29686170e3a 0x736222843e836b 0x1c0438187a70a91 0xd9e27386928683) (w 0x9aa1cac3b90e8d 0x1c8c3d9426b8772 0x814352439d9306 0xb2408881e687a7))) (q (q (w 0x514476827304ee 0xf4c198812b0d4a 0xb421e9c29f015a 0x201416b43fd84de) (w 0x253c08683fc887b 0x26ec4a9843d029a 0x1ec362832f03b2 0x1d3427984ce87fb)) (q (w 0xff438186ff0dfa 0x263c08c87a703d2 0x8d400443fd823a 0x43c03b82d1087b) (w 0x11660c8861b00e6 0x28da251c07b0d89 0x4bc22c84a3073a 0xff44d6833104f6)))))) (q (q (q (q (q (w 0x263c05686a507a6 0x1a942628701023a 0x1cd437d43fd815a 0xff222cc7030dfe) (w 0xff605686a50982 0x1a02000c0010459 0x4ba116c6f10826 0x1b12259c2f905f6)) (q (w 0x1bfc33f8693086e 0x1c044c784b30e06 0xff41e98119023a 0x6d21e9c0ad134e) (w 0x1c0438186fd0e46 0x1bfa0dac6ff0df6 0x10de08f83fd8e32 0x13b20dac6a5036a))) (q (q (w 0x86c1e888810c46 0x9d450c84f30e46 0x1bfc38087030dc6 0x47c06784370cda) (w 0x6d61e981b5097e 0x1c0c27987230a15 0x144267c6ff0e02 0x6d60da827b07a6)) (q (w 0x135638381f50cdd 0x13940a680731321 0x5dc028823504ee 0x5140974177819e) (w 0x224413a8277045e 0x13d413d84ce89eb 0x6d41e98177019e 0x14262f88456836b)))) (q (q (q (w 0x142e47681691361 0xd022a4c1b50d89 0x15a41b3434185d2 0x178c39486470af6) (w 0xd9e2a4807b1052 0x1c0a2a4ca230a15 0x1304352436786ce 0x105424f83908ae3)) (q (w 0x13cc14b8291082e 0x191c267867f08b2 0x1bec394861d08c2 0x484362807b102a) (w 0x1c0c37f81b506ce 0x41c34941218e02 0x48425e811f0dfa 0x131437f87030d4a))) (q (q (w 0xd0436241078242 0x48625187030d26 0x41a0dac29f0631 0x164c33041078232) (w 0x41e08387008523 0xefc21442978972 0x13a431585e90f4e 0x11140678a1907a2)) (q (w 0xd0637d84b50dfa 0x106c45884110e71 0xa5c1a0827b00a2 0x1bec37e84f3088a) (w 0xf4c0678107096a 0xa5e38081190e06 0xd0602880cf0b11 0x20a420887390c81))))) (q (q (q (q (w 0x1e9c13d84f30836 0x33c2c487030dfa 0x41c14b84b50682 0x464090811907a6) (w 0xa7c4c541078e02 0xa5e05686a48243 0x41c14b832f10a1 0x1dc44d687dc8683)) (q (w 0xa5c1d184ff0682 0x168a14bc10705fa 0x17e40978341896a 0x41c14b82fd0b86) (w 0x16b4087861a86cf 0x26b414f89470866 0x9c21c8c2fd0ee2 0x1f9428187a3021a))) (q (q (w 0xcbc1008205137a 0xd9c08382fd0722 0xd9c25d83670982 0xcbc08f854886cf) (w 0x20f21d1c3670723 0x12641b184150666 0x111433084db1102 0x19b4391852d147a)) (q (w 0x1bec380867f0dfa 0x47c21b86c50dfe 0x164c2fa861d0d4a 0x1442bd86570a8e) (w 0xfec198827b0542 0xe8c1b386a5015a 0x1bf439189a48667 0x17d41b1c6ff0df6)))) (q (q (q (w 0x128c4db86570262 0xcce1b383330656 0x26b41d1c0cf1319 0xccc25f84ff0722) (w 0x41c1b386a5015a 0x12fc27f83a28723 0xd9c35280ad0666 0xcce0838391060e)) (q (w 0xeea1c8c85d1075 0xc1c4d6872303d2 0x1bfc380867f0cda 0x4744c784a3025e) (w 0x48408381a3023e 0x1c021d1c33306ce 0x128c13d86ff073a 0xa861b383a30542))) (q (q (w 0x68a1cec3670945 0x1bec0978a3d04f6 0x9dc09883628747 0x195c2fa82a1019e) (w 0xe7438083a30532 0x41c19983670242 0xd8e19984c10dfe 0x195c2fa885708a1)) (q (w 0x1bf4391807b088a 0xd8c20886c50df6 0xd9c19982a10982 0x33c24242a18dfe) (w 0x1a941508107015a 0x1982056c2a10976 0x47c21b866d00ba 0x130c371857b0b26)))))))) (q (q (q (q (q (q (q (w 0x119c35286c500f6 0x1314056844d052e 0x2b605684b7015a 0x41e13981d705a5) (w 0xa5e11a80c90b2d 0xa8636d83150d55 0xcce13c809f1141 0xd8e16b8303140d)) (q (w 0x281a1b3c06f0249 0xb521b1c363032a 0xc44368439d887a 0x1cc3a443118db2) (w 0xeee2e388528747 0x42a1e9c0bb0249 0xc543d543f987f2 0x105e1ec89ea882b))) (q (q (w 0x227a20dc95704a1 0xe72219c7290b62 0x27c41f44378c7a 0x119e12688fe88b3) (w 0x2532242c0cf0835 0x1440c449984f6 0x133e19c83e2893f 0xae2279c19905b1)) (q (w 0x8d42b044ff92be 0x18342b482c48a07 0x16260f984d68a93 0x44a2d6c21f0f79) (w 0x173606685c780f2 0x1aba30ac3490e51 0x178c21546198d0e 0x1ec45446238692)))) (q (q (q (w 0xd2409d858e8c77 0x18f623b88b88b1f 0x19063fa876112ed 0xdfa343c9fb0dfd) (w 0xd4406046ab86fa 0x3c417088d68183 0x1bf434983bf030a 0xcd42e2471d8692)) (q (w 0xc860f983208b8b 0x1b52393c9250d49 0x1d0c36d471d8e3a 0x1cb633b83268e53) (w 0x2472187c30f0dd9 0x4ec33146ed862a 0x1a1c38146638cde 0x1ce607c896a8e6b))) (q (q (w 0x1d0e1f583ef106d 0x1d3e383813b0d71 0xada3b0c9f70e05 0xade17e83e911ca) (w 0x44a3b9c349103d 0x1d0c1ae436786ce 0xd242164743906e 0x10ae1a4842a885b)) (q (w 0x1002214c3490851 0xd2420144018692 0xffe1a483fe8807 0xeaa217c349085d) (w 0xd241d643ab8692 0xebe1a483ae875b 0x20c2392c3490e49 0xd2429847a38692))))) (q (q (q (q (w 0x15ee1a4857a8a63 0x20a232bc3490cad 0xd243a047ab8692 0x151e1a485468e83) (w 0x20ba3d9c3491049 0xd2427347d18692 0x1f761a4886089cf 0x276a3efc3491095)) (q (w 0xd2449847f58692 0x1d8e1a48762900b 0x23c240cc3491269 0xd24250481f8692) (w 0x1cce1a487328943 0xe82412c3491161 0xd2446b43a18692 0x19761a4865c9053))) (q (q (w 0x2052417c34913a9 0xd243f448158692 0x1d361a4874c8fd3 0x1942418c34913c5) (w 0xd244f846518692 0x1d5e1a48756907f 0x145a3b7c3490edd 0xd244e045178692)) (q (w 0x1fde1a487f69097 0x28f2416c3491059 0xd2405648518692 0x10561a48414815b) (w 0x1cea188c3490621 0xd24219473b8692 0x10ce2f487408693 0xabc474847711c5)))) (q (q (q (w 0x2156080812b08ee 0x25ba42bc5dd0801 0x3c4414485d804a 0x20ec12589b09053) (w 0x149c23f4861940a 0x162c3ae87e10582 0x149e22281850cc2 0xb16162875b103d)) (q (w 0x1d6e1be89c50de5 0x1dc417e82ab10d1 0x2194155894890cb 0x127a433c7710ff6) (w 0x212428e449f8036 0xd6c22e486f853a 0x11f21adc4731176 0x8d407d445d8ed2))) (q (q (w 0xa74424846a81f7 0x21260af81ce8ed3 0x5021d4c1670751 0x164c50041419092) (w 0x211413b48498b6e 0xaa4206852106da 0x3fc23448458842 0x21f62db857a88d3)) (q (w 0x1f423fbc3150fed 0xbc43764881830a 0x17b62f68596910f 0x21de2778877085d) (w 0x9dc13a814d0879 0x3ee18080fa913f 0xeaa454c91503cd 0xa9c13a45c98b92)))))) (q (q (q (q (q (w 0x22ee25b86d69163 0xd6a468c9b30e8d 0xdf443148d78296 0xecc25f804291c7) (w 0x3f4071827691d3 0xf643b948f1819a 0x23fe1ec842e8ee7 0xe22435c44510d5)) (q (w 0x39c2d543898732 0x1bfc2a986d4922b 0x1bf40ac86b2923b 0x227429c49258df6) (w 0x2472497c75f0f6e 0x3c416249318972 0xb1634983d905c2 0x1a3249ac477125d))) (q (q (w 0x1b2a162c2c51052 0xc0c16b494585a6 0x253611386ca9293 0x2494153829d025d) (w 0x25be2f4897692af 0x1d7c452843b0e39 0x1c7621887951262 0x21d24c1c9310dc5)) (q (w 0x263637789830822 0x255a4d9c4ad114a 0x1e54282851b04f6 0x1a9425a84b70996) (w 0x255e362891d0976 0x23663ca88d9125d 0x2632497c1bf12ad 0x12dc37d8795083a)))) (q (q (q (w 0x255e48e84b50dfa 0x2634452871d0b09 0x12dc37d87950ebe 0x12ec35284b50dfa) (w 0x1aca2c2c6c5123a 0x189c271821b0722 0x145419d84ad1396 0x161427884fb0a22)) (q (w 0x1bec3ca875f0d8a 0x1a9425a86fd096e 0x16164ab891d0976 0x61c030833f0b35) (w 0x17d40e781d308ae 0x183430383d50b26 0x150c1be84890fce 0x12dc37d8983088a))) (q (q (w 0x12ec35284b50dfa 0x8a40f4891d071a 0x1a9425b86fb0276 0x1222313c91d0976) (w 0x18240e98457074e 0x18b431485930e62 0x1acc09d862709d6 0x12ec35289830722)) (q (w 0x12dc37d84450a86 0x7a448e84b50dfa 0x18241be84888c4f 0x189c10d84eb0c52) (w 0xcec256844509c6 0x13c427d85110a2a 0x1bec4c187950ebe 0x247425a86fd096e))))) (q (q (q (q (w 0x137c46c462792ae 0x138a46cc91d09c2 0x24d648e8795126a 0x161431388d91366) (w 0x12dc37d87950ebe 0x161648e84b50dfa 0x1c741be82c50ddd 0x10c421d86c5030a)) (q (w 0x14dc49a833b05b6 0x138c28883730a72 0x12d437e89830f2a 0x207448e84bb0d4a) (w 0xb163af8585092a 0x1d7c46c892f0a71 0x1892270c91d09c2 0x18962a1813b044e))) (q (q (w 0x614312850b0d65 0x11140f486a50d8a 0x273c0e8450b8df6 0x279c275862d0b26) (w 0x260c48e85430436 0x1f84050462783d2 0x4ec0e7858b0e3b 0x260c31383910d66)) (q (w 0x7a42a184bb0d4a 0x111428a84fd09e2 0x161424a82c509c2 0x12dc37d87950ebe) (w 0x189e48e84b50dfa 0x18445285170ddd 0x21ec3df838d0726 0x13a42758091043e)))) (q (q (q (w 0x7a44c184cb0a4a 0x1a940bf86fb088a 0x2584097815b0d66 0x1454285862702f6) (w 0x12ec25a86fd09e2 0x138427e891d096e 0x1e542c28495058a 0x273c0e940918ebe)) (q (w 0x854048862d0b26 0x1acc4b0813b025e 0x150c35286fb1306 0x13f428a850b03d2) (w 0x1384278875f0f2a 0x1bf41628585092a 0x247425b84bb096a 0x260a048c62702f6))) (q (q (w 0x33c377450b939e 0x4c41a1827711b3 0x173c28581d3075e 0x13ac31686290b26) (w 0x2441c8821b13ce 0x14542228627090e 0x7a427084f109fa 0x1a942c28495058a)) (q (w 0x12d425d86fb0dfa 0x1e543af8543096e 0x1bea048c983123a 0x260c48e84b711a2) (w 0xf2c20c86ef076a 0x24448e84110f2a 0xeac470848e858b 0x1bf4222837d030a))))))) (q (q (q (q (q (q (w 0x260c48e86c5096a 0x1384182812489c3 0x234437784210a7a 0xf341cf84b70df6) (w 0x1044498875f058a 0xed44c1891d0f2a 0xb16048836f0e36 0x207448e84dd0121)) (q (w 0x24743af80910796 0x24744d382c50a16 0x19e405986ae8123 0xdbe33b8618858b) (w 0x6b4007808d0315 0xdc21f848f057e 0x11141a1887508ae 0x1cc42e78707100a))) (q (q (w 0x10bc3e085db0c12 0xf641ff85d70bc6 0xf6420141ad86fa 0x1704222885e857f) (w 0x1741d0439f87b2 0x111409d87d68743 0x1acc37e86fb050a 0x33c1e5c5430cfe)) (q (w 0x21e4205833d0152 0x12ec35280910812 0x1bbc48e84b7096a 0x20421e6c3d907a2) (w 0x11144cb845704f6 0x12dc36b88370276 0x150c35289310db2 0x102c0548409067a)))) (q (q (q (w 0x1e5425a83ff8122 0x1b4c20580cf0d5e 0x247404884bb079a 0x14621e6c3d907a2) (w 0x138642084dd9326 0x12d41a783cb07fd 0xcf425d86a510e6 0x24c435980a90812)) (q (w 0x24420580cf10f2 0x1d2406785ec869f 0x9ec492864307c2 0x12d425d85210d4a) (w 0x24428284cb096e 0x191436243cb8f2a 0x27c25d84b50796 0xfac2b183e3000e))) (q (q (w 0x22541e586c487c3 0x13ec1f1809f013a 0x1e5425a84bb0a6e 0x27648e83e10ebe) (w 0x13ec1aec35d07bd 0x24c43af85370797 0x27423784750122 0xd721efc795123a)) (q (w 0x11d423783df07d6 0x24740488931013a 0xd14079409d8f2a 0x17a43198451085e) (w 0x181c30584f90bea 0x1b1422284890fce 0xf941f5823f115e 0x11bc19d812f0df6))))) (q (q (q (q (w 0x149422f847508ee 0x1e54282891d0ebe 0x1f9a1efc6fd06fa 0x2441be84451026) (w 0xf7c05883e18f2a 0x12bc25684a70dfa 0x24743af809d092a 0x12dc48e409d879a)) (q (w 0x6fc28687c887bf 0x1bbc278812f0686 0xd3c29e85370c3e 0x1bf422283cd0ebe) (w 0x2741ef86fb096a 0xe7a1f1c91d0f2a 0xd3c29b86ef09e2 0x1d7c1f183b5073f))) (q (q (w 0xf7c25a86fd0df6 0xf8e48e8795013a 0x1bf437d839f0ebd 0x1e5404e83df096a) (w 0x22f4271439f923a 0xf8c23b839f076a 0xe7e48e87950122 0x13c4435845f0a31)) (q (w 0x10c41a787b30dde 0x1bf41be8445073e 0x1bec1e68091096a 0x24743ca809d07be) (w 0xd0c27086ee869f 0x13c430385f508a2 0xf843f3848908be 0x129c37e837d088a)))) (q (q (q (w 0xf7c37d834f092a 0x24c43af8795013a 0x2461e6891d0122 0x1f42cb809b0225) (w 0x2760628007000a 0x223a048c0911305 0x3fc1b1434f8c2a 0x1b142f78692873f)) (q (w 0xc8a1e6c0910daa 0x1431f43df90fa 0x13ac3d6865687c3 0xf9630a861687c7) (w 0x1a6c36843eb89b6 0x11be0ff84d887ff 0xd3a253c5dd0805 0x1d6c1d544e183e6))) (q (q (w 0x14362bf87aa8a17 0x151a29bc33d12d9 0x15ac2a3457f8b9e 0x161612788ea8ad7) (w 0x151a2f7c2ab0661 0x185432a46078c12 0x8ea305c4970a96 0x154c2704619813e)) (q (w 0x187e4b1895a89c3 0x2664313c939025d 0x18fe0c883e9049a 0x190e09684fd07d1) (w 0x195617f88230a71 0x280a33bc25d13c9 0xeaa34dc46b11ce 0xdf42b5471b86fa)))))) (q (q (q (q (q (w 0xb5431b82d28ad7 0x1d6e1ec83108c6f 0x1adc1ec837d085d 0x50c3e9475f8d62) (w 0x17020a1c1d303aa 0xf3c2ca457f8afe 0xd0c42b8740879f 0xbcc17a85588b83)) (q (w 0x534482843685e7 0xbd417f889c85eb 0x93c13a42f5828a 0x93e0a287e5025e) (w 0x21323cac14d1209 0x9ec13a821b13d2 0x15ec3d685b70646 0x238a3d9c2db0cae))) (q (q (w 0x1ba41a1843507b2 0x44c3c186f500a6 0x130438687b302ee 0x24436d86990f2a) (w 0x1c1c12782fb0602 0x93e17a8715029e 0x10da17ac1df0225 0x534482824f029a)) (q (w 0x257c459894a849f 0x21da3c1c77f049e 0x39c386837d088a 0x44c26086e90e0e) (w 0x2403b84c7098a 0xf643bf821b046a 0x93c13c81770dea 0x1f263c980ac8f67)))) (q (q (q (w 0x21323e9c24f1086 0x1f5e4de86570f5a 0x1e0a3f3c77f113d 0x8bc3f289990592) (w 0x195c3d6884d0fce 0x13143d987d30122 0x25a2164c21b0982 0xb240c883030fae)) (q (w 0x130432b87ad109a 0x86c3d9824f098a 0x1dfc11a8009045e 0x25a2164c7d30122) (w 0x2443d9834f03d2 0x64413d87d30db6 0x1f9c16482a7025e 0x1dfc11a8009045e))) (q (q (w 0x93e1278279049e 0x32c004890509e5 0x93c136824f018a 0x1bd420981ac8593) (w 0x1c3405d80cf0d0a 0x131c26284c10dd2 0x93c38980a9038e 0xb244e6824e835b)) (q (w 0x1b0c12a89b48f07 0x9bc0a282d106c6 0x24140d682c9049e 0x1e0c0cc84c50006) (w 0x1484208843e84ab 0xb5c0df812f02e2 0x86c117870d088a 0x95413984c103ce))))) (q (q (q (q (w 0x1cc37a84c50e0e 0x93c05480cf120a 0x66400181ad0592 0x181c24741ad8f06) (w 0x9562c9857a849f 0xb26234819d1115 0x2443c8864b0f25 0x181e11387d086c7)) (q (w 0x1f3a3c1c1f3039d 0x11f22b3c4010ace 0x172426c47b386e6 0x1f461828a328b93) (w 0x2502182c3051069 0x242c32b47d3833a 0xcdc1b98a0a8faf 0xcde117865308fa))) (q (q (w 0x2812402c7ad137d 0x105c37048118c92 0x1bea409c6e70dca 0xb6c3fb479f8f3e) (w 0x20d634789f8903b 0x1ff221fc43f0ddd 0x270c0f3483783e6 0x2441f248418eee)) (q (w 0x210e1a182be87cb 0x213604281bb0341 0x138a42bc0cb0879 0x201c01884ad0792) (w 0xc60bc837501be 0x37e34783f91371 0x108c41a83f30215 0x2ec0678301009e)))) (q (q (q (w 0x4bc23a885701fe 0x8bc136865308ee 0xe1e1e383868217 0x49402389e7010a) (w 0x3fc05d822f0222 0x204405d80330672 0x65425a80030976 0x194c23b812f10ae)) (q (w 0x42c136822f0d36 0x1aa40e686a6878f 0x170433543c98d46 0x7c439243f38cde) (w 0xf1c026812487f3 0x11d405d810b0846 0x215c06784bb1022 0x1a6c3298477025e))) (q (q (w 0xf4a085c26d045e 0x8bc34d84bb1022 0x13c06f43c784da 0xe1c023404f8602) (w 0x279c032804d010a 0xc05d803301fe 0xf1c117812f032a 0x14744dc8339009e)) (q (w 0x11dc09784b50216 0x3fc136822f0ca6 0xc94369403390ae 0x18542ec85b1119e) (w 0x2441e481570cae 0x12e4203896d096a 0x33c05482d705b6 0xfca023c4110202)))))))))) (q (q (w 0x12e4409404d80ba 0x1eb42c981d1009a 0xf240ab86570af6 0x11c0bd819d096e) (w 0x104401881e9042a 0x11dc31e80910a36 0x3fc019839f0202 0x2a410d84bb019e)) (q (w 0x215c001826f04da 0xce3cf843e8063 0x11e06780a90436 0x1daa026ca27073d) (w 0x1c0c39a82db0e32 0xcdc51483310dfe 0x9b408f8981009a 0x1360188857098e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,10847144907794660253719),(24,9187564019034172579991),(25,8634112172064015532054),(33,128657693171867),(35,8634112155027693035608),(38,41376968022170468738365658897514389655),(40,14429921343),(53,788223404620783751),(61,516155),(63,950362337122140307),(72,1572993),(75,103366643605651),(76,972895730300936330),(78,8486430116046624153744),(80,1630361895557521450),(82,134700644655253),(83,8486470663288824971407),(86,136352395354240),(88,1974374),(96,968386083560824967),(105,963870386017198219),(107,1433702),(109,12416393279),(113,7932942225441947869330),(121,222655064268806),(122,626472924366146531820909822121),(125,6899906537418346700947),(128,139104932995265),(131,56826413432934087280435375),(144,869296994946244777),(147,222104838832168),(155,13208413748962376736809),(160,50180425800181940729301195231133532202),(161,6125881982250684735367682497757198),(163,1139540462124204220),(171,12885418031),(172,297139463299507610567496359983),(181,118210855911559),(186,131957033476281),(187,968376736504209471),(190,91276187042908412123127846),(197,17531121683048928624328710),(198,32038452888361113923944458),(207,1396148323836420134),(209,1139516820946280621),(210,8633945522390900760714),(214,1080966727188471920),(218,1040437629278412969),(220,76169411027718040785748122),(225,9335151511563212128460),(226,1035927977034801206),(230,3948067150919813709846),(237,1080969473349263407),(240,968358591810584710),(270,17833685210871661313736710),(274,93694038682141518159069203),(278,8486466127797655748697),(280,101167352160403),(283,851282596369686674),(286,4178636947664198290145666867003526),(295,4722848421910810181674),(296,8486470663288824971398),(297,76473708756678421285118124),(298,20335034430),(299,106114953126033),(309,2596428235152164041323519588573198),(325,11437526291494759424041),(328,15975362285431414972430),(331,69521167570066619963170950),(333,968389380350853254),(336,1080969475363045439),(338,6863013050369096958087),(342,1139547609419391129),(345,1121523315305160857),(346,12886327359),(347,5132063721736688653471193010454680),(351,188022327394326),(352,1414163272303001642),(353,1414163272303001626),(354,7084369463005371957271),(355,1414162721943142426),(356,8670811987839701631115),(377,1747465378990456861),(378,788223954242453654),(379,37478951172067865624117276),(386,139100771729565),(391,9298086840439994327101),(392,104580717400739001540280346),(395,1117027412192166038),(396,1040433780853498025),(400,792320314938127972792055300143),(409,950361788238839958),(411,5111783786803820587637561634480296),(416,8892199941072705986734),(420,626464155521392690510996947000),(421,136903627759817),(422,579418810166048820720061988999),(423,576496490592534576),(425,12215238719),(426,118211392749703),(429,5050891987919620723782104919621766),(430,8486475167988299972808),(431,1049465171377447046),(433,16644415617),(435,7084337940011500634262),(436,82209907568657337390530567),(437,9150553451042148909206),(439,1116998272919207993),(443,9187564022332975931565),(445,373842204814802950),(447,13356005721448725102666),(452,121509860958346),(456,8486331036855090684078),(458,100949475365900790123339790),(459,1139516821147631786),(461,1139531665762771132),(462,6936818045460759527558),(463,1139513522344231051),(464,198094285300995605387404460049),(465,968374536943911051),(468,36271648864101102483046444),(469,1504246261309063182),(470,1504246261309030414),(471,1504245711217672206),(472,842274847292006575),(475,6863017558368784359593),(477,1562807899939004486),(478,126996747264015),(479,13825302603),(480,116562259992721),(481,13355924648406880313355),(482,37480722275684918531293224),(485,626472924550613972558475280584),(486,11806781000567619043384),(487,76473561182712087713120400),(495,576496490592567352),(496,102266863665287),(497,576524530555011122),(498,24764743742),(500,9335151511563211866284),(501,4722875446807511941168),(502,1135041810701648007),(508,4611978786491181801489),(510,131953073455153),(511,9150512907648506642489),(512,1540279456911376406),(513,1540278906820018198),(522,576496490189807633),(523,1666390692912095282),(525,8486470661086043586694),(527,3481903),(532,190221686292554),(533,190221686292506),(534,190221686226970),(535,190221015138330),(537,23287824446),(539,6936818045462168944774),(540,9187577558973266985127),(542,842273747645841542),(544,12765561273608269152262),(545,38689574294818503111663663),(547,7504798598752546588746912274677800),(556,116010826260627),(558,8855486620552029077654),(562,121510599155912),(563,139102986346675),(564,129205167079563),(565,1121530463808970936),(567,111225898279994890608189457),(575,13355929156955920621615),(577,1433678),(578,8486470661088258179206),(588,824256598410469415),(591,14429577351),(592,4612194984016132833342),(593,1523775),(595,1932092074401251350),(601,106115557187752),(615,14161649810),(618,8855473062466562695215),(622,75264635318065312367788238),(624,508942496181977135),(626,828762948495360138),(627,114860719424489438734409757),(633,842270998598467723),(634,7121285486749557317782),(639,614076294750996169974489481358),(640,76471679376112044857458838),(641,626468388938756412872705859722),(644,1661884893925785638),(645,100953940049993599566864398),(646,576524529481269298),(651,255041945181199821217651351566),(655,1121523865061097589),(659,2616740356223452799468303815139342),(662,13577348635934797389872),(663,7600540500159219032078),(664,316946806196426601916638249030),(667,127558852329543),(672,11806425149669825175577),(674,1135044010798751913),(675,28455206974),(676,1634839654044090394),(682,213856219643910),(683,2941243),(684,213308745809960),(685,222652312666118),(686,113259362263121),(687,224853617901608),(688,76473192009122789901680778),(689,14832787611),(690,9187577558973267247304),(691,26599578080275080573018134),(692,3547451),(693,4722852930458575421482),(694,3186959),(695,3514641),(696,1925166),(698,3514653),(699,1121502422705299632),(700,220455571390504),(701,28992077886),(702,11585037196439035723823),(703,38689574294818503178969150),(704,162181455118376),(705,32038674276311596202786826),(706,136904768463029),(707,164378196393990),(708,111225898279994892218802223),(711,38689426536200734379425806),(713,3547439),(714,1139544860371943580),(715,8486326530506415587462),(717,3099395317538511470598),(720,3547447),(721,8633945524040772264110),(725,10335928343),(726,16624611785777044571373574),(727,9335169510015715664027),(730,36574175471422335386845231),(731,3547457),(732,218258695880776),(733,14228807835),(734,222656742391880),(735,11806479192865622130736),(737,1085473625686335657),(738,14832705692),(739,113809789468807),(740,316946806196318514975489785870),(741,1139513522210095274),(742,118211392782471),(743,3481935),(744,3514703),(746,3383639),(748,3449175),(750,3514711),(752,3383643),(753,3416411),(756,3514715),(757,1414199006430904349),(758,8486326530506415587471),(759,1121502422705283248),(760,3023207),(761,37783101309053563100954672),(762,3449191),(763,14564352146),(764,1139547061341356205),(767,1139544861982597307),(769,279807093823584587897163300881),(770,2973999),(771,576493191587774490),(772,3481963),(773,4612208498113751007292),(778,27717009470),(780,116010692018355),(781,465521978879489530049099808910),(782,3481969),(783,626472620216036572669939187885),(785,229254349078554),(786,2616718072093635375570738139750442),(787,9187347846801613250732),(795,8633923006042299809964),(797,11806492736650255753272),(798,1121528812863414441),(799,5132043911672011337238411058995371),(800,37783101309053563033845786),(801,9335174029561348718773),(802,8633918497494601515146),(804,1121528811319910569),(805,139104395731117),(807,10402971706),(808,576496490592567344),(809,1135044010865787060),(810,1139540460647653546),(811,28186771518),(812,1072111691360620170398830813226),(813,4722830402015615115326),(814,66524816007216),(816,11142315338119512449038),(817,8486322008206566809616),(827,59822521210098784730594229708680224808),(835,131957099831405),(837,9150404801458388541468),(846,1135012671428460607),(847,569517405434975541838115930262),(848,78624410157102),(853,13356005721448725102671),(865,76171514195260712118812839),(886,11806492730053185994799),(908,95667176218673),(909,1504261104783187982),(910,1878059875062898730),(911,153521491862228812826698629134),(912,2941231),(913,136354877808745),(915,128654537875499),(916,8855301932278463569979),(917,316949223900415307494430392345),(918,792356585258758943291015151664),(919,824250001341440142),(920,3481959),(921,4722848424659320815654),(922,138554573144173),(923,139102985822269),(924,968376735967191175),(925,38690090848697359413002288),(926,91277699689437103546294314),(927,1441214007528063023),(928,28723642430),(929,8486497688185728516296),(930,9799082127),(931,12322888959833724805134),(932,118209782169742),(933,11437526296992653131814),(934,4612194984014522073136),(935,8855473083357954695207),(936,139104596893867),(937,1121523864993988761),(938,1441220604597854256),(939,4722645732437975711782),(940,3449143),(941,104580717400739001875824666),(942,3416379),(943,104580717400733504317603866),(944,16913399937),(945,68723839295536),(946,80273946493006),(947,9597206574),(948,9187564043223428407462),(950,76473745650164371560226962),(951,4722830383871055749134),(952,1139516821147680944),(953,576511335677280282),(954,136352328237113),(955,106114953126063),(956,1139516821147631770),(957,1139516821147566234),(958,96217603424395),(959,102816082477195),(960,12886392895),(961,91278068637833224842985510),(962,1085473625686343855),(963,2580791),(964,18136064257745605194104854),(965,1414163272303042586),(966,3383631),(967,2842967),(968,16913465473),(969,16644964481),(970,842273747377643675),(971,101167351947411),(972,100615649910926),(973,9298212941231439749181),(974,13208413754460270542886),(975,15705358435),(976,16443400338),(977,4722645736836559159318),(978,102816686727315),(979,16912711773),(980,3383659),(981,27918336062),(982,3449203),(983,64987400504012844940984455),(984,5050894460773104542368099266248726),(985,1080992019110371496),(986,102816753819802),(987,1139547610761617589),(988,101167352037514),(989,118210788769938),(990,1918659564040838266886),(991,32340684347767820887670790),(992,3416435),(993,91277847263391892178780174),(994,16643465271),(995,91276814245717717129936913),(996,136355549552823),(997,126456051392551),(998,264937908971150434294726705166),(999,1396148323836420118),(1000,139100771664029),(1001,129205234262155),(1002,13208332681418425950255),(1003,4722834913862317752358),(1004,118207567044679),(1005,18136064262251954405949466),(1006,12322888955985366491143),(1007,100953275899619970961244239),(1008,3416427),(1009,8633913996085943459883),(1010,842273747646120104),(1011,842274297670394006),(1012,4722848401019082522671),(1013,1666395639640449079),(1014,83568722632727),(1015,1139544860908855483),(1016,1080959577744744497),(1017,1080943079768596527),(1018,27717009467),(1019,62126769537071),(1020,936862535235256395),(1021,9335174003719671251113),(1022,13577366650333239574576),(1023,118211594215559),(1024,121510599164104),(1025,936862535503896711),(1026,15533280033926355370034),(1028,15717511525130361974661126),(1029,7084387452663326171179),(1030,129758144315562),(1031,1053968769527603264),(1032,75264524637588223847489710),(1033,111834272426525270594928690),(1034,233104854622267),(1035,136903694680169),(1036,562985691509047338),(1037,869297544030929050),(1038,103911432658991),(1039,1558296054108479517),(1040,4722848418612812308542),(1041,134702725243050),(1042,576524530555174974),(1043,102815746965565),(1044,3394534208924291514397),(1045,188030850367510),(1046,576493741612130330),(1047,37783101309046415067316241),(1048,563012080190840879),(1049,118761685926023),(1051,111225787599529898595065903),(1052,1040432681274515591),(1053,8486331036855090659496),(1054,13208413754460270772294),(1055,4722848424659589251114),(1056,477901379235436335501057245326),(1057,1540287703248658454),(1058,75264487744112170787610774),(1059,106115221553213),(1060,8782736489774992637549300444160014),(1061,544997681681326127),(1062,4746598883509989897574609851596936),(1063,134702188298408),(1064,38690090848697359949873208),(1065,1504261104783188038),(1066,136905372475561),(1067,842273747645948042),(1068,1139540462862344379),(1069,106114683740217),(1070,109413756493959),(1072,5050916747928557411190493305749672),(1073,27808319472989616575340558),(1074,76473745438471547291828394),(1075,76473745438471547291828399),(1076,846779546498138282),(1078,136902151184556),(1079,1121515066753458342),(1080,12282159242),(1085,37480832969660159670714408),(1087,139104060145757),(1088,4722848400468722704410),(1089,198465338834984),(1090,85770296107069),(1091,96718788498665283812450333),(1092,103916064104594),(1094,842273197286178962),(1096,869297544769167533),(1097,1540287703315832911),(1098,1053958323832209555),(1099,70729097265498520244568235),(1100,1058452027854921882),(1101,203426094538802),(1103,6899911046515867697290),(1104,837770147146154130),(1105,127006076756103),(1106,136903762043084),(1107,1040450275608289415),(1108,5111642646223656232253289531670670),(1109,1139547610493149365),(1110,1139539913106481325),(1111,1139547609687875765),(1112,1121496924475957398),(1113,842273746773524627),(1114,968376736504135827),(1115,138554908508349),(1116,1121523865061089449),(1117,132504036884544),(1119,1139544862318100653),(1120,869297544769151130),(1121,136901546647657),(1122,9335174029561080512725),(1123,9187564044322335940742),(1124,1139544861915447469),(1125,3039575),(1126,1080994218402029740),(1127,188022394642454),(1129,3394592767815082098710),(1130,414378999440523286),(1131,616563963369094326633557729414),(1132,12282159190),(1133,1139547609419415733),(1134,50179614501320403205255507223513284614),(1135,9335174031760506552529),(1138,9335151511563211866289),(1140,8154397743114857177230),(1142,837770698043064486),(1143,1080970025589153966),(1144,7932942225992777425031),(1145,931005870027791523546487750760),(1146,8633923006042031358099),(1147,1747432393037717551),(1148,1819489987075645487),(1149,102816485294234),(1150,806229005225246854),(1151,190221350682650),(1152,2454451367623817491130021256298518),(1153,102814740201606),(1154,12550627462),(1155,103366643761299),(1156,977399328853729337),(1158,1630433364417462314),(1159,134702389682322),(1160,15975159617400802197518),(1161,13356577678601401155658),(1162,9529679895),(1163,6899906535768877908119),(1164,98416425255046),(1165,9187311815255613735056),(1167,13577366650333306880080),(1168,842273197621723275),(1169,1121523315305357481),(1171,128655343083563),(1172,13577312602188029632529),(1173,9335174027360647741624),(1174,69520097640890996886749318),(1177,31131758528153741401669642),(1179,62266099870727869073277062),(1180,1121502422705234089),(1181,6936818046562150334610),(1182,56826413423925238221193362),(1183,842269349062525062),(1185,309519165923708232781210460174),(1186,8855283929978474725434),(1187,1139547061005811892),(1188,1139513521673158810),(1190,1080966172666945587),(1191,102814404690054),(1192,13208413754460539248710),(1193,11745247375),(1194,118211594363033),(1196,102814740267142),(1197,846779546699481258),(1198,105563384447004),(1199,833262149740863630),(1200,9334894774494990540970),(1202,9335151508261589835914),(1203,9335106460720444039306),(1205,118209245298823),(1206,127558852591782),(1207,1932103070188691482),(1208,9039742366815723110542),(1209,62266284428242797739458694),(1210,1581072),(1211,1558304301116940314),(1212,810745251451175057),(1213,9187347846252058771629),(1214,968374537145409671),(1215,1121502422369714342),(1218,136349643120727),(1219,9187347845702302990502),(1220,6899911046515666509959),(1221,837770698043023529),(1223,136353804386393),(1224,968376736503939206),(1225,8597218685024632193230),(1226,828762948495392911),(1227,1121514518809747640),(1228,76473708756678421285077164),(1229,1044952773643403353),(1230,139101174472872),(1231,6936818041062713122950),(1232,1103488024195801264),(1233,10334953487),(1234,1612347497450889254),(1235,1974318),(1236,1139516820879220912),(1237,101167351849095),(1238,869298094457921712),(1239,1040432681274458250),(1240,69520097645399546329940136),(1243,851282596503937190),(1251,846779546028318867),(1252,8486430115490425069607),(1255,79170139185167),(1256,76473413397076021429518480),(1257,842274297670393994),(1259,1914089222441812010),(1260,1053939631262097546),(1262,112443752373287389384572978),(1263,14314948153214964662301),(1264,136905573728361),(1266,891425031574052344718489354278),(1268,76171514195260712118804647),(1270,626472924366146514227314466984),(1271,13429788193594314154028),(1273,7261399777570449922909246547361830),(1274,103916131229862),(1276,9187577548526832779416),(1278,7600923328665922953231),(1279,6490995067489639504846908025143343),(1286,15705161803),(1288,13355924648407215857711),(1289,98967926169768),(1290,13208350699117684908079),(1293,1630361895893065770),(1294,9150639005135377129515),(1295,9335151511563211907253),(1296,8855491099955487432747),(1297,1080963428250927248),(1298,8855364976073895190575),(1300,9298280515571983720617),(1301,76473745668169972097417368),(1302,76473745533047689356681368),(1304,41875732781483902190681077404656787606),(1309,1139544861915488429),(1311,69520355917831526730317998),(1313,8855504605810728960144),(1314,616568195125877223662843969680),(1315,623997044287575754777094971572),(1316,1035937327380496551),(1317,113809789468811),(1318,9150553451038256578706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514690,get4 s2514690 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514690 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5437f87350b11 0x76c26d404f8122 0xe141d983b50782 0xe7c46284790676) (w 0x185c2088075009e 0x117c04881570c2a 0x148437f800306be 0x215c136804d0822)) (q (w 0x11c20880cf0062 0x11e26184c70d4a 0x9b411788c1025d 0x1322026c85701fe) (w 0x9b411781111082 0x13446b803104de 0x33c22588570006 0x55c1f2804e809b))) (q (q (w 0xe7c32986a508be 0x33c00184c906b6 0xc4023804d0896 0x8bc136826f10ae) (w 0x194c3e88124809f 0x6fc0978171040e 0x66403981e7086e 0x9b4117804d009e)) (q (w 0x3fc05d800304de 0x19c2023c04710ae 0x1cc44948451088a 0xd0c2ed86d50c3a) (w 0x734373404d919e 0x20743e9404d809a 0x13e37f86d50d4a 0x19b402e871904d5)))) (q (q (q (w 0x1d8437186ff0dde 0x151422f86fb097e 0x4bc329811f0d4a 0x130402788990ef6) (w 0x9b41178047033a 0x215c07f80cf0062 0x79c0b88336808f 0x8bc3298073098a)) (q (w 0x664018826f04da 0x1e8428e403190ae 0x221436a404f8bee 0x42e2ae86fe81bf) (w 0x194a088c1db069d 0x9da0e6c2a708ee 0x4bc15381cd1462 0x1bba0e6c047045e))) (q (q (w 0x5b432942158ee6 0xc0608c87a684d7 0xea21adc7270d89 0x120c352435f86ca) (w 0x200c13b43658636 0x10c42f4842a870b 0x704277853d0c56 0x27a43cf86ef07b2)) (q (w 0xd544c483311022 0x193c25f82cb0986 0x9dc10d86e30d8a 0x2b4151807b04ea) (w 0xe1e08680e70a86 0xbec17c826b025d 0x150c05682a305fa 0x1b14023827305aa))))) (q (q (q (q (w 0x150c05682a300f6 0x8d43b2426b870e 0x44c13a89ab0d8a 0x2b4151838704d6) (w 0x9ae0ab854300f6 0x9ac1b2c3650d65 0xe1e263826b8d4a 0x1dc0f288b30011)) (q (w 0x10ac43f830e83cb 0x16dc2f481c10652 0x18ac0f4812f0daa 0x186c4af87770c5a) (w 0x8bc16583d91026 0x53413c821b059e 0x39c07e80f90012 0x227c13d81e50226))) (q (q (w 0x1b842a184c1098a 0x9ac03d86c102ee 0x9ac3bf838706ca 0x79603d83870d82) (w 0x81c20984610099 0x86c02387e50dd6 0xb64374832d037e 0x13040f384bb086e)) (q (w 0x19ec05481770dc2 0x131437280ff0176 0x1a8403d86c10332 0x79406580c50012) (w 0xe1c13581c706ca 0x2407f8199122e 0x1b040f280cb018a 0x1ec1358365070e)))) (q (q (q (w 0x6fe0c28756809b 0x1b1437f87190dfa 0x4c425f811f0d4a 0x9ae51188ec83cb) (w 0x47c05682a30aee 0x2b415189b703ca 0x4c40df41e583ca 0x120c0f286e2837f)) (q (w 0x82c2bb41e5809a 0x14c3e6420b8612 0x4c44b886c50dfa 0x9dc35282750436) (w 0xd9425f86e286cb 0x52c198843905b6 0x13413b814502d2 0x177c4154365853e))) (q (q (w 0x1bf406781850cb2 0x1b8c25f87190d8a 0xcc445c82db0822 0x5140b4816d0d4a) (w 0xd94054829f023e 0x1bfc14f812b11da 0x7920b6c1e50f26 0x130c4d8429f8f26)) (q (w 0x47c37182a313a2 0x287a1b2c29f02da 0xea6097838789fa 0xf1e26082a30346) (w 0x1d8414f816d06ca 0x2b20b6c4b903ca 0x5b437141e58f22 0x168c25e839082db)))))) (q (q (q (q (q (w 0xa7e4d4822f0532 0x86c278879f07c5 0x130c25f839111ca 0x2b415185770dc6) (w 0x134241816d05fa 0x216449588e886cb 0x5540e088c11356 0x9dc28081691492)) (q (w 0x1b8c2618391008e 0x5b417e85770546 0xd9624183650f26 0x15dc51f8a29066d) (w 0x1b0c13943378546 0x168c19b82fb039a 0x12fc0f282a30986 0xcde0b683650dc6))) (q (q (w 0x26b40eb810d05a1 0x9cc0a2812f05f2 0xcdc44884f5039a 0x5b41b281e50546) (w 0x75e0238276839b 0x168a19bc2a312fe 0x4bc17c84b50f0a 0xd9615183770c92)) (q (w 0x6921bbc1cd02da 0x10414c8785097e 0x1f941cb82d5025e 0x79417e864b0b86) (w 0xddc0e6816d0dc6 0x18c2b685fc82db 0x20fc222803b13ca 0x75437281ed03e2)))) (q (q (q (w 0x4c40a88783039e 0x1414005887104f2 0x15ec2c986d102f6 0x5b404886570bea) (w 0x1043738903009a 0x18e169819705aa 0x2562cb80950011 0xf044b389ff0da9)) (q (w 0x1d5c2db81db010a 0x4c400b80f90af6 0x25406582790bda 0x12e4261883b04f6) (w 0x65c0db81bb00c6 0xb54169817b0082 0x134352816d0122 0x105c36940418252))) (q (q (w 0x1c1a031c6d90dae 0x2582042c70d082e 0x75c1394095825a 0x5240ddc2a7034b) (w 0x75e04b8112839b 0xa5a1bbc1f31441 0x153431d4297800a 0xf4e2a986ec8793)) (q (w 0x1321f1c31b0e79 0x1ec3e643e590c6 0x30619a80c087e7 0x140a203c553110d) (w 0xc543c1443f800e 0x11d6301804c8897 0x132256c9430099 0x153c39d44f59202))))) (q (q (q (q (w 0xb2600382c88a03 0x187a281c31513fd 0x14441e5454d8606 0x154e32488608797) (w 0x18fa18ac3151091 0x15441a4456d8336 0xc7404883248693 0x153e2a78850864b)) (q (w 0x27b22a8c31b0b1d 0x3f40714589853a 0x30e061884481c7 0x154a2a6c12d0a99) (w 0x131c35245538546 0x168e2e1812e8b1f 0x1c9c07885490141 0x4bc36286930242))) (q (q (w 0xb6c18382fd0616 0xe422a4c6fd02da 0xa644d684670f0a 0x1e7c2a485c3025e) (w 0x12dc0f2864b096a 0x17e214cc0ad0f26 0x47c4e8439185fa 0x162c222871c88cf)) (q (w 0x12d41ad86fd03a2 0x7a425b86fb0576 0x26a410b866d00ba 0x12ec352816d03ca) (w 0x15263e480ad0a86 0x12ec2a483410d89 0xe442d143418f92 0xd043e481e505fa)))) (q (q (q (w 0xd041b1812e8723 0xefc41440ad815a 0x170c16d830b0d26 0x1b141ad86fd015a) (w 0x79425d8391096a 0xe9414c84310f92 0x4c40d240ad82da 0x1a940f481d31362)) (q (w 0xa8c18481a30662 0x4a40968543015a 0x7962a585930e06 0x1154098833711d9) (w 0x174c2fd874709a6 0x5b41a1844d03ca 0x79605682a3025a 0xeda14cc54b0e05))) (q (q (w 0xd0609580ad0546 0x8621adc9870159 0x6943b8816903ba 0x4ba1b1c0ad0546) (w 0x1c640e943918b12 0xd6c09881450d4a 0x1d1c2e9859306c6 0x5b42a183a50aba)) (q (w 0x2b422683910256 0x7960f28299023e 0x6d21adc3a50ab9 0xede09786fb06c6) (w 0x84437d87710369 0x2b4151812f076e 0x12f4466853e8423 0xa8c09189f90846))))))) (q (q (q (q (q (q (w 0x13144e84123815a 0xc1c2c484710246 0x4ac27e88ab11b6 0xfec05682a30422) (w 0x193a091c1e50532 0xaec0d2877b02a2 0xeaa108c0ad0546 0xe942ae84bd141a)) (q (w 0x74c2c885d102da 0x1bec10888ed0262 0xcc435281e9036e 0x150c10583090346) (w 0xa8c091812d03ca 0x48e2a58703015a 0x1bbc1b180e31181 0xa8c0d2811f0ec2))) (q (q (w 0x228c11e40e3815a 0xe9409681a30d3e 0xa8c067827502da 0x53c1c841e5815a) (w 0x47c0b481e50432 0x2b415180cf04ee 0x51404e892c83cb 0xc2409781b50292)) (q (w 0x9dc0f285771352 0x5b41d2811f019e 0x1d8437780ad0546 0x1a92071c12301c6) (w 0x5b40d1820b139e 0xea2091c0ad0546 0x17435284c10242 0x1c0c091811f0cda)))) (q (q (q (w 0x5262a580ad02da 0x1f940978107053d 0x1dc417e812302d2 0x38c0a481a50e06) (w 0x1bfc05682a30a96 0x41e08c869281c7 0x48e0568337130d 0x25ec2bb82f9025d)) (q (w 0x68c4d84149815a 0xa8c1a08589025e 0x1c643e341b5815a 0x107c08f81e58cda) (w 0x1b1403d85470417 0x1a9409181310dfe 0xa8c3b889a901c6 0x4bc4c5816d015a))) (q (q (w 0x15dc4d487710612 0x2b2108c0ad0546 0x8f61088341078e 0x6fc37e429988ce) (w 0x1ec14c84bd0246 0x6d411e86a50d8a 0x48e10881e901c6 0xa8c0d28169073d)) (q (w 0x2409180ad0422 0xa7c509890702a2 0xa8c0d2816903ba 0x48c17e8211015a) (w 0x20343e98388836b 0x70442c81b50992 0x77414f8a13025e 0x48c0d282fd02d2))))) (q (q (q (q (w 0xa8c0b683a50422 0x27a441d4123815a 0x5a609180ad0546 0x5a40dac12b0d85) (w 0x1ee409180ad0546 0x1ee20b4c0ad0546 0x20520dfc0ad0546 0x8d4362807b0416)) (q (w 0x1a9438186ff02da 0x9d20e0c1310246 0x54400481c1018a 0x2b41518169037e) (w 0x21bc3d9851a82d3 0xa8c5238121049a 0x25fc0b484c50246 0x22090c0ad066e))) (q (q (w 0xa8c09186c30462 0x4840a680ad098a 0x178c273412182d2 0x1fd43d586470eba) (w 0x1c0c362869300f6 0x5a608c812301c6 0x5220dfca450d85 0xc40a282d1065a)) (q (w 0x694091877f0332 0x48407f80ad0546 0x5a40d28439037e 0x47c09180ad0546) (w 0xcdc151826a8063 0x15da090c11f015a 0xcdc1518121136e 0x48601884c5015a)))) (q (q (q (w 0x15741df805d0b91 0x5b41d2811f0cda 0x1bf438186870dfe 0x48c0a786a5097a) (w 0x52c0a481e901c6 0xc60b480310242 0x38e01883650159 0x15dc0e384b70aa5)) (q (w 0x9d2090c0ad0062 0x207c10d83d911b2 0x46434987a70bd6 0xc408087030546) (w 0x178c07186c5015a 0x1740e9858b0eba 0x38c362866d00f6 0x85c0f4813102da))) (q (q (w 0x952090c1210062 0x7a437d86610a4e 0x26dc47683310ed2 0x1ec4bf821b0546) (w 0x19b402e80e30d8a 0xc40808703023e 0x2b60b68121015a 0xc405684b50df9)) (q (w 0x1f5a018c031134e 0x1432056c6fb0f3e 0x1cd42b540e387b2 0x4863b086e30dfa) (w 0x1bfc380872311e5 0xa1c38941238f26 0xf220a4c6b90db6 0x15741d54169850e)))))) (q (q (q (q (q (w 0x1dd41a4870082db 0x70608b8664837f 0x6320eec7f10ca1 0xb0c160803d0352) (w 0x1740fa8516831b 0x7d621989768353 0x247a105c34312a1 0x10cc3ad4211892e)) (q (w 0x1cdc3f542318122 0x8f63e0875d0f16 0x1bd212ac3b908dd 0xaa441c4085810a) (w 0xd1c09f845684d7 0x233c3c7881e8533 0x5f42ac429f87b2 0x5f613e828311ee))) (q (q (w 0x60e0c1805f0aa1 0x114a05ac0b50449 0x1b1a0afc16702be 0x1ada112c6c9088a) (w 0x6141f141c5838a 0xaee1a2859a8547 0x9da19bc0310da9 0x171a05fc0bf0552)) (q (w 0x8bc15c43418196 0x9e413b802d02e6 0x244a016c031004e 0x5ce37f86fd0f3e) (w 0x1fda1a3c9d91099 0xd263528347104e 0xd8e38582f10d29 0x8e1d980230709)))) (q (q (q (w 0x1341a784c70fe1 0xc404884b9074a 0xd321b2c27b066e 0xcd6001833506e2) (w 0xcd423d81cd08f9 0x219ac4bf1356 0x90e12180018112 0xd9426184b90669)) (q (w 0x1a441fc86f8866b 0x134088434d8cd6 0xe9419b80310122 0x14e2088c58f04f6) (w 0xf741a687bf121a 0x13bc1a080f909e2 0x57c16d824509d6 0x1bcc20a87f7088a))) (q (q (w 0xcdc005866b0de2 0x151c30487310d4a 0x131c3d587c1010a 0x130c0188091009a) (w 0xf3c011434d874a 0x1fdc16d853b0086 0x10e03c834101f2 0x6e011801b0709)) (q (w 0x1404295851b0e2d 0xde400d83b509b2 0x39c3fb88ff06c6 0x13c4021834101f2) (w 0x44419a834d01c6 0x17a419b87f10d4a 0x21430a86170e82 0x13426387ab0f82))))) (q (q (q (q (w 0xe9426180310122 0x9d401082728037 0x12fc088801b0436 0x1fc41a7401b8972) (w 0x1c042da86fe8043 0xcdc380867f052a 0x12e435286fb131e 0xb2011c01b0236)) (q (w 0x8c0a883570196 0x8e263801b00da 0xd241c588e90735 0x13ec04283c10766) (w 0x27a421c87c10606 0x13425f84b90f56 0xcdc0188091074a 0x217400d806d0006))) (q (q (w 0x86c0d28989002e 0x5e01181cd1076 0x86c39f84bf0109 0x1eac3e0857b0b6e) (w 0xc404883a5009a 0x9ec19b84b90d4a 0xb6c020401b802e 0xa74097801b07be)) (q (w 0xc4048801704f6 0xe9402681cd066e 0x5e26384c30046 0x1b1437f88310e05) (w 0x1b2c08b87288037 0x841ef834f03e6 0x8e35280310122 0x32c1f089710871)))) (q (q (q (w 0x8a016c01700f2 0x131c19b802d04f6 0x8e00b83a5009a 0xd52016c0050549) (w 0x12e4011804181a2 0x292420640238986 0x1b626282b48087 0xca042c0cb0225)) (q (w 0x86c02384c1131e 0x4543be82d90152 0xce0bb80f90332 0xa740ef80fb025d) (w 0x1e94459898f1162 0x1bf4377852f046a 0x130403b80530012 0x5dc02683a50226))) (q (q (w 0x3e408a806d0066 0x128c01988710946 0x1b437d403380da 0x234a019c7810066) (w 0x9e2088c3e51346 0xd0c46a41df8f2a 0xb6413788a8854b 0x1cc0cc80ff086e)) (q (w 0xcc29288710196 0x1ed417a8270866b 0x9c621e82d90372 0xcc138843d03bd) (w 0x188a138c3350a4a 0xca437985b307b2 0x9dc0d6827b0c82 0xb3c0f381e90976)))))))) (q (q (q (q (q (q (q (w 0x1342a180e703be 0x1b54178843502ee 0x9c403b84c1029a 0x9c403b8113066a) (w 0x1e9c0884271866a 0xdf41ec83430a4a 0x1a442608697009a 0x2088c69502ee)) (q (w 0x13a4277803909ee 0x1eb41d780a10806 0x17942e786090bb2 0xdf4222842f0bce) (w 0x2c260869707b2 0xd0c08880e7120a 0x1dfc13886950d22 0x13403d8177066a))) (q (q (w 0xcc03686d50626 0x615a84a30f02 0x4019c03106a5 0xeb2138c4c10223) (w 0x23c21642f18a6e 0x15c2f0818b0852 0x11d40d5861700b6 0xdf42f987fd095a)) (q (w 0x1ec37e86870cda 0x1e9c1388111038e 0x47c265810b0232 0x4292804d074a) (w 0x35a17ac1e900b7 0x182442986ab089e 0x132c08581110b9e 0x402683a5023e)))) (q (q (q (w 0x2bc01480d8866b 0x3bc08182f30aaa 0x25dc2148533011e 0xcd42b985e70c9a) (w 0x1a4c359805b03fa 0x1bf41be84970cda 0x47c138804d0a86 0x149401881190f4e)) (q (w 0x23c0c540d98002 0x10a424680110072 0x1ea40fc871b12ee 0x19b402d878d0bc2) (w 0x125c10885310c2e 0x71c2a1807b06fa 0x42c08c87a70222 0x1341d2811f0996))) (q (q (w 0x9c437e80010a4a 0x1934423853280b7 0x1bf413d8497066a 0x9c42a1805b01b2) (w 0x429281190f4e 0x47433f405b85ea 0xda2000c05b0002 0x12ec37f40298052)) (q (w 0x6000811100b7 0x1acc33f872b0e01 0x1bf40fa86e281b3 0xa5420984f481df) (w 0x138c28988be8207 0xe4c1e24111895e 0x26640a281ba8317 0xfa416988230fca))))) (q (q (q (q (w 0x7d60bd81e68377 0x16e411183d709dd 0x21ec30786110aaa 0x6c40b284d1094a) (w 0x1d5c1b0803b0022 0x15ec2c989a503aa 0x1eac3e085470e62 0xee222824f071e)) (q (w 0xb020fcc4450d55 0x7f6113819f0392 0x82417e84c107d1 0x88e0ec88228423) (w 0x846102812f0422 0x256c0cd84bb04a5 0xc4108833110ce 0x64404a419b85fa))) (q (q (w 0x13aa0cdc0310336 0x9942cc87c10f3e 0x1acc3f680310d66 0xc41d2804d0986) (w 0x86c002811f12e6 0x65437787791276 0x4b44a382b109e2 0xbf40db833104f6)) (q (w 0x2540cb8751037a 0x852108c19b0062 0xe8210ac0e706a6 0x1bfc3718719077e) (w 0x1a9408586fd0cda 0x47c10a854304a7 0x65c0bd864b0336 0x6f442c82110862)))) (q (q (q (w 0x1ec2108c031012a 0x1f2c3cf80b307b2 0x130c01886b30cfe 0x8441d2804d0d4a) (w 0x144c0cb819b0dde 0x251c15887510a2a 0x6dc198812d037a 0x84617e8031012a)) (q (w 0x24e1fb80930145 0x148a10ac2ab04b1 0x1fec0b7817107de 0x85412cc12f0b2a) (w 0xbf408c82d50126 0xbf408c82588127 0x1dc408f8a4284b3 0x24c12c812b0492))) (q (q (w 0x1482049c1010bfe 0x5c41fa85c50846 0x13f409787fb02de 0x8440cd81190126) (w 0x84424886368127 0x22bc43488590336 0x5be17e80310126 0x19b437f81a90dc5)) (q (w 0x42c35286fb0d66 0x1c24881a08353 0x22bc434816f121e 0xc404987ef10b2) (w 0x24e108819b05fa 0x1bec37f846101b1 0x1a943c987010f96 0x66c04980310dde)))))) (q (q (q (q (q (w 0x3660cd803106a6 0xc437787ed0d65 0x84625c86e282df 0x167c2ee84010686) (w 0x1acc33f828d04ce 0x1a9438087cb0df6 0x24c4c780d90066 0x5bc0cd80310dde)) (q (w 0x36601886b28067 0x20aa019c4b70065 0x17740b7c67f0166 0x1a9418d874084b3) (w 0x3640cd86ef04b2 0xcc0498793131e 0x18dc16786548067 0x84c25a84df025e))) (q (q (w 0x474019409385fa 0xbf432188688067 0x24401887610f26 0x9c6493817b04b3) (w 0x9c4146c13b0161 0x36606c809085e7 0x71c138820d0125 0x249c0bd87910ef6)) (q (w 0x256c3b840938122 0xc43c882fd0126 0x24e048892702f6 0xcc2053c0a70225) (w 0x24401882cb12b6 0x23ec40d812e85eb 0x5ec42a82f50122 0x2441388093124e)))) (q (q (q (w 0xc6e259809085eb 0xbd4048885505a6 0x5ec49382710126 0xd0625c8270866b) (w 0x1bec3d38a0d0549 0x2cc1a086e3096e 0x47433f811901b2 0x24413880930202)) (q (w 0x12741b082ba854b 0x285422b80eb07aa 0x1e7c4bb84290912 0x16342f187e10bea) (w 0x1bec3d38a0d0b16 0x7a417984b703a6 0x150c371833500ba 0x19b437e80d9030e))) (q (q (w 0x1c0c08c8693023e 0x24413880930202 0x4343d7864e81d7 0x268c13442bb821e) (w 0x164c2d081d305e7 0x146c22f8a150bf6 0xcbc106812f049a 0x86c048854303d2)) (q (w 0x1f2c15d82d105ea 0x12dc18d86fb02a6 0x3ac1a58855006a 0x5ec37e818501b2) (w 0x47c08e8927038e 0xc415286ef04e2 0xc6a01ac0930122 0x1c8450a409390aa))))) (q (q (q (q (w 0x3644f080eb87c6 0xaac126846b0df6 0x84c0f48791025e 0x98a0a9c091041a) (w 0x73c2c687590f8a 0x40435981e90a86 0x86c14680910062 0xd437e81530d66)) (q (w 0x1d840a9c0910062 0x243c00389d88427 0xc4472864310d2 0x23bc11c42718122) (w 0x244018879304e2 0x54e1098153038e 0x8e42a688f50475 0x40412480910062))) (q (q (w 0x54c0488331038e 0x1d4428a840a8427 0xcc432812f012e 0xabc11c823b0c32) (w 0x92401882130f26 0x84e0a980910662 0x1d82138c33d0ff1 0x19b402e86e30972)) (q (w 0xa961098091023e 0xa9414685430e3d 0xcc413d876101b2 0x54c10d80350122) (w 0xbf411c41538426 0x92c04880310427 0xc410987608473 0xfca109c24b0122)))) (q (q (q (w 0xb043c3854305e6 0xc411b86c50136 0x36416d821b0122 0x12dc37d813b0126) (w 0x84c11c879101b2 0xd404881530dfa 0x24442a87908127 0xfcc02e821082a7)) (q (w 0x24408f866d044e 0x36409d82db0dfa 0x2c40a9831b0d8a 0x123c25c8a0c82a7) (w 0x1f8437e84450427 0x12dc37d83e30b16 0x1e44155833103d2 0xd406c809102a6))) (q (q (w 0x15405585ac846f 0x84c37e405580b2 0x98c0f7805480b3 0x16841f181d504ce) (w 0x19fc02c860d0b26 0xcc4336811d04f6 0x83408f813b088a 0x12dc09786fb034e)) (q (w 0x1bf401a854310aa 0x54c048879101b2 0x155c1604055846e 0x18da02cc227134a) (w 0x474048415385fa 0x84e4ce809083df 0x251a11bc64b0c6d 0x8e609580910202))))))) (q (q (q (q (q (q (w 0xfcc125c05d12e9 0xc4359813b044e 0xb6c25b86fb0122 0x1bf411c82fd0d8a) (w 0x8e604880550422 0x122a125c24b0121 0x4ec22281d50c0a 0x92c058828d8a86)) (q (w 0x84401a8239092a 0x24401886b30dfa 0xd414686fa8163 0x24401886b30dfa) (w 0x18943624239896e 0x111429c84f10c6e 0x24c0e384b70df6 0x7a401886b30dfa))) (q (q (w 0x8e424a820d006a 0x2c410982110496 0x4ba106c0550122 0x84c32585391342) (w 0x8e424a820d0122 0x84402a80b10496 0x154157879280ab 0xb02058c0910662)) (q (w 0x20410e82c7020a 0x1b8c085816d0702 0x4cc09c87cb0986 0xc402a86b30dfa) (w 0x162c3ae866d0122 0x7442c885d10ade 0xd42a181c70e32 0x7442c68759033e)))) (q (q (q (w 0x1b143498719034e 0xd40e38543025e 0x190c08f80310d66 0x9ec05880550f26) (w 0x1bfa058c0910662 0x24408c80b100aa 0x158c086840a8163 0x6f43a8853d0a2a)) (q (w 0xcc1cb87790c6e 0x24419887930162 0x2c602a8093038e 0x1a4a082c897072d) (w 0xb1c048811901e2 0xc435986c5044e 0x7a40e8858b0eba 0x2c408280350a86))) (q (q (w 0x2c604881c70126 0x2c40d3c0550ec1 0x42c1788a248163 0x47c26a84c308e6) (w 0x4ec20f85cf03a2 0xb041f985a70262 0x1acc362812f044e 0xd401885430dfa)) (q (w 0xc2417e82db00aa 0x24405881a7060e 0x69e02a87928163 0xcb404840b18162) (w 0x84612b8090841b 0xd52109c11f0121 0xcc3bc8905021a 0x130c38381590d96))))) (q (q (q (q (w 0x1414339805d0dd2 0x1f84266848a82b3 0xf8c2c5879f01d6 0x17437184c30df6) (w 0xd40e387190cda 0xc435986fd0162 0x56210ec0910426 0x2c4049833104f6)) (q (w 0x84c01886b30dfa 0x69c0488761043a 0x20142d2415980aa 0x89c02c82c108be) (w 0xb6c17e832b0d8a 0x1d3c359803502b2 0x1c1c37e84450062 0x19cc02e86e90986))) (q (q (w 0x69c04887610426 0x16610e80550162 0x189436582fd0209 0xcf41d988df09e2) (w 0x122c22b8379092a 0x117c3f085f5091e 0x73c075858b0b1a 0x1c1c222805903d2)) (q (w 0x17437484c30e9e 0x1d84109821d0ce6 0x14c0d386fd0d66 0x24401885430162) (w 0x1540498035038e 0x15608c8090806b 0x4ba02cc1ef0cfd 0x12a4400409388f2)))) (q (q (q (w 0x146c29c853b06e6 0x244155830709fa 0x3ae25a80348163 0x14543a181190b89) (w 0xc2451d83310a7a 0xd43b084bd097e 0x242082c09101d6 0x2024336415990da)) (q (w 0x3542d485750212 0xb0c05780ab04fe 0x56c10987890fb6 0x89c349812f01e2) (w 0x1b1416d830b060e 0x4140ac87710662 0x1d8425e86fb0276 0xc407586b3006a))) (q (q (w 0x24c1ae40af8122 0xcc44c988c50612 0xac43a98421055a 0x12fc04880af0cfe) (w 0xd40758761097a 0xcc429a851c8127 0x12ac2548159114a 0x1d8401a80910126)) (q (w 0x5c4097409381d6 0x2294057c8db0a42 0xd425584a902b2 0x1d8206ac0eb0ec2) (w 0x16b2057c159015e 0xdec22084ed011a 0x5b401580490096 0xa402e80830102)))))) (q (q (q (q (q (w 0x174437f86e30cda 0x16442f187c10ade 0x1a4c0bd81cf0b16 0x10c4232843b0926) (w 0x146c278820d0a7a 0x19fc0ad81710216 0x108420e812f0422 0x56405788a50162)) (q (w 0x4ec01a87610a86 0x24401880eb0d66 0x265a015c0d503d2 0x1c19d87a1065e) (w 0x13ec40683890732 0xc2451d81b70a7a 0x24c06a84490056 0x24425f84bd0df6))) (q (q (w 0xae07580350ec2 0x41a024c8a501e9 0x1fac31585e9103e 0x13c429e843107b2) (w 0x1acc1848a3b0956 0x1b1401886ef006a 0x2443b0802b0066 0x266c14f403581d6)) (q (w 0x266c467404b8862 0x2cc025823d0bae 0x86433f80f102e2 0x46408f811d0d26) (w 0xc437786b3038e 0x1d8401580330d8a 0x3ac01a81590122 0x1e2449187ca8097)))) (q (q (q (w 0x19fc0b780b30822 0x1e2c2d485dd023a 0xc437786b3044e 0x3c4183812f05b6) (w 0x12c198830b0d26 0xcc362803502b2 0x3ac04887610056 0xac07587928057)) (q (w 0x1a9425d87928057 0x64412c40358056 0x1d9a025c02b0d4a 0x1bbc0f3810f0fbe) (w 0x67c05480b30262 0x18a42d085cf0f9e 0x19fc01886b30c5a 0xac3528091023a))) (q (q (w 0x13ac22280d68107 0x9ec27885150106 0x804263810b0346 0x89c08f802b0d4a) (w 0x24401881010d66 0x1bbc20c8594811b 0x20c2d087cf0166 0x9ec02a86b30c5a)) (q (w 0xc408e867f0346 0x1a9410084c70216 0x47c01a81010056 0xd0c37140558122) (w 0x1bbc05985670107 0x14e437d84b1114a 0xd401886b3098a 0xac35281a304f6))))) (q (q (q (q (w 0x47433f84110122 0x24401586a5098e 0x1cc404184508127 0x1bbc05987cf0b3a) (w 0xdb427783d10812 0x131437d847d088a 0x154049851908be 0x1bf43598227011a)) (q (w 0x19fc0d1827b0d8a 0x24e408084c7023a 0xac35280350062 0x245416340558122) (w 0x18b42d085690f9e 0x1bec278844509d6 0x89c262896503c6 0x9ec02a817b0326))) (q (q (w 0x1acc01586a50346 0x24436286fd0062 0x154321812e80ab 0x40401586a51272) (w 0x4ba02ac091006a 0x24e402a83870096 0xd4080802b0d4a 0x229446d404b8122)) (q (w 0x1a94260804a80ab 0xac2b8404b8056 0x18cc13f84f88107 0xcfc05485bd0f9e) (w 0x131c19e86e3081e 0x146c1c6845f08a2 0x1cc428285250092 0xf9c1e887590b4e)))) (q (q (q (w 0x13ac278805909de 0x111411385a50f5a 0x1e2c37e84c50df6 0xac35282db0106) (w 0xd4080812f02b2 0x24402583070612 0x131c1c086e28093 0x18bc2aa8189091e)) (q (w 0x2cc3e7827f13ba 0x124377829907b6 0x1d643d684ef00b2 0x169c2d287310c12) (w 0x141416d85250f16 0x131437d8445044e 0xd437e802b0d4a 0x1a4c07880830096))) (q (q (w 0x364048804b0616 0x24402582fd0d8a 0xac35284bb0ec2 0xd603b80848057) (w 0x12616b80051112 0x12e02489070011 0x246420b829b0ded 0x1c240248009013e)) (q (w 0xac10d86570f5a 0x1c5a02cc4c10e1e 0xc4c36a82fd0002 0x8d435d804b00b2) (w 0x105a024c0490012 0x2a41a182bf1196 0x24841d1877f0dee 0x86c38484c70dd6))))))))) (q (q (q (q (q (q (q (q (w 0x12602484c10e1e 0x122441085291049 0xdf400085470c12 0x12416c404b8056) (w 0x16601583208093 0xfaa041c02b0e81 0x9f40c640858056 0x2722046c163044e)) (q (w 0x152048c66300ba 0xe1c3db80330952 0xac19340558556 0x2be01583288127) (w 0x1362058c02b0a1d 0xac26b40d58056 0x3ae015832281b3 0x1e8a078c02b09b5))) (q (q (w 0xac30a40f58056 0x416015857a8203 0x1eaa084c02b0cad 0xac2a341598056) (w 0x58e015882082b7 0x1fd20b7c02b0cb5 0xac39941718056 0x63601588248313)) (q (w 0x19420c9c02b0fd1 0xac41f41a78056 0x7be0158756839f 0x110a106c02b0edd) (w 0xac41642118056 0x86601584148427 0x1cb210ec02b0aa1 0xac3b942398056)))) (q (q (q (w 0x92e015834e847b 0x181a12bc02b0629 0xac12742598056 0xa36015857e849f) (w 0x1432056c02b0159 0xac28142998056 0x77601581dc853f 0x952152c02b07bd)) (q (w 0xac44042558056 0x60e01581828557 0x82077c02b01dd 0xac07140218056) (w 0xae015803a81c7 0x16c200dc01b0da9 0x1c8c494403b82e2 0x24062899482e3))) (q (q (w 0x1b12156c07700e6 0x314002807b129e 0xac6062872e855f 0x1b52056c4c10159) (w 0xaee15780310496 0x53c09882af0159 0xec1e640ad8562 0x44c08b80fd0c9e)) (q (w 0x19b406280050062 0xc436a82bb03fe 0xee13d805b055e 0x176429084111125) (w 0x1b8c05381090dde 0xec26384590f2e 0x53c37d80ad08be 0xee06282af0562))))) (q (q (q (q (w 0x193c0c880fb06cd 0x31400280310d8a 0x92c0ff805a815b 0x1ec13d866d0daa) (w 0xa9c14e812f015a 0xec03782ad0552 0x1d64084403b8062 0x43b8870280b7)) (q (w 0x178c0ac80510f02 0x39c37e83bf085e 0x2b6000869c80df 0x9404c85f70ffd) (w 0xc3a04cc0050006 0xc44152879b10a6 0x3ee04185d10bd2 0x6405280e504f6))) (q (q (w 0x3042068565067a 0x39c09280ad0842 0x1402740a58216 0x13c197806e809f) (w 0x13140668739014a 0x131c25d896b0982 0x6440f3404f87a2 0x15449c8777025e)) (q (w 0x10843b6405585fa 0x1ce40028055024a 0x26426284bb00ee 0xc405f812480df) (w 0x294037804e814b 0xcc2027c7390132 0x14541f688b70446 0x12ec04c80550832)))) (q (q (q (w 0x117428d405580ee 0x131425d8205065e 0xb3410a862680df 0x1bc0f38191059e) (w 0x106405180cd00aa 0x1dc04c80050842 0x1084092873912d6 0x13e39c804f1066)) (q (w 0x10942028375004d 0x4381402786d6 0x1be3d380ef00ab 0xc401383f1056e) (w 0x1bf41dd842a804f 0x1e9c3d082b68147 0x1402680a3014b 0x102c1e8833d0216))) (q (q (w 0x4740188027081a 0x13042638099009e 0x33439c80e70976 0x3ba051c96b00ee) (w 0x9c20580a3014a 0x1ce40028031023a 0x130403b80cd01ce 0x131c25d809912d6)) (q (w 0x133c0e14027809e 0x48a051c4c10976 0x12ec00280a309e2 0x10c426281010c72) (w 0x6fc36a40a58f4e 0x1e9c05288330822 0x130407380ef0862 0x3ea052c781098e)))))) (q (q (q (q (q (w 0xf4420680a3067a 0x9ec07085630f42 0x29413b817712aa 0x42c0278027024a) (w 0x3340738739000a 0x25ac26084c70976 0xb3c27f40278132 0x13e13b897d0492)) (q (w 0x213c12583e90159 0x79c03581e90406 0x4ba051c2cb059e 0x80c12580ad05fe) (w 0x79c169806b03d2 0x259c3d0836a814b 0x293205fc0ad07d2 0x484002800312ce))) (q (q (w 0x5ec0028003017e 0x28c0528191059a 0x12ec027836f0daa 0x2644b584c1098e) (w 0x334013811f0236 0xf2c205404f80ee 0x145441940a38a22 0xfa405187a102f2)) (q (w 0x2b409040a3800a 0x29626384c10976 0x103c01783510145 0xfa432187a1025e) (w 0x7640c882cd014a 0x130425d800502f6 0x4ba017c4c7098a 0x1ac101845d0b0a)))) (q (q (q (w 0x25ac01781e705a6 0x47c04c84c50976 0x334013804f00ee 0x4bc1d8851a805f) (w 0x1ac101845d109e 0x25ac01782cf03ce 0x9c04c84c50976 0xbe0278077019a)) (q (w 0xa74167897903cd 0xbc13b897d039a 0x25ac04c8027009e 0x1b52013c077019a) (w 0x15b43bc402f8626 0x13e25d877b05fa 0x1bf4035c3bf02e5 0x131c02a815b0c12))) (q (q (w 0x131402784bb0982 0x10d44b78082809f 0x9c4ac40998002 0x13e02780a381fa) (w 0xa6a052c0270011 0x31c08981e300fe 0x9e0518027014a 0x1fe31085b7015d)) (q (w 0x9c05183a31241 0x16e02d8268804f 0x275a051c20712f1 0xa62052c15b088a) (w 0x15a4110857d048e 0xd7c06c40ad820a 0x4ac2c440bf81aa 0x1b1c50a86ac8183))))) (q (q (q (q (w 0x285435740e18d92 0x3be31889dc81cb 0x39636b80e50db1 0x42207dc2270555) (w 0x2772091c8cf0bb2 0x157c31886010cee 0x5ce13e82830af2 0x98a0bbc1ed13e5)) (q (w 0x482009c2650026 0xb7c223412180aa 0x6fe14286d482f3 0x52e0a581a50631) (w 0x1a920e1c28701d5 0x129c04141d9898a 0x81e08e80d283ff 0x29210ac2490661))) (q (q (w 0x3440164223892e 0x19c1e083b2805b 0x1b2c27086be80cf 0x91e23b875281a3) (w 0x7bc08280911221 0x1f2c1de81d08123 0x61408281ef0b26 0x82410b86a50cda)) (q (w 0xc403d86fd03d2 0xb944ef42098d8a 0x3b407481930aaa 0x4cc09c80fb044e) (w 0x1a9401886b301db 0x67c42d8192842f 0x1a9437e8217044e 0x1acc03d81090eb2)))) (q (q (q (w 0x82425d81070062 0xefc0b641078d8a 0xb1a0b6c5ab00a6 0x5b4073810f03ea) (w 0x1b8c13180f50262 0x20c2e884c7044e 0x4142b481090eb2 0x1b1408f807b0d66)) (q (w 0x1bf408386ff0062 0x1ec0f4882e81eb 0x19b437e86c501ea 0x43e26386e3023e) (w 0x13c37780550519 0x1bfc08586fb021e 0x47c37e84bb098a 0x43e38184c70dc6))) (q (q (w 0x20242ad80570101 0x2ac24d8161024e 0xa43e780d5033e 0x15bc3ac8617047e) (w 0x4240808085025e 0x7a410282010106 0x3d403d86ff0216 0x43c0cd86c5020e)) (q (w 0x19fc33684c70dc6 0x46408e811f0d26 0xa601886b30dfa 0x9ec0d182050751) (w 0xa401886b30f8a 0x156a02bc19b020e 0x131409386fb0fba 0xb0401e80e90302))))))) (q (q (q (q (q (q (w 0x15c19882db0426 0x19fc336828904fe 0x1a4c08e811f06b6 0x1744014827b0232) (w 0x1bfc08285690106 0x89c03d86fd020e 0x66c36280310d66 0x230c25040578906)) (q (w 0xba437f810b0c16 0x1bf4362810700f6 0x35412f85088103 0x1cd408581e90e9a) (w 0xd0c3c283310dfe 0x4bc37d879f05f2 0x13c44884c50dde 0x47c02b870304f6))) (q (q (w 0xe9401480310d66 0xe9404086fd0906 0x15c381827b0906 0x47c08c86930f8a) (w 0x20601480310d66 0xd0c02a83d903fd 0x151437d84c70dc6 0xc3402786ef0166)) (q (w 0x46401487c51272 0x20409580570252 0x47433f80310d66 0xa744c481a48053) (w 0x2343aa404f825a 0x56a02bc2e30792 0x6ac2c140818e62 0x13c0e6812e811b)))) (q (q (q (w 0x2ae11886d2809f 0x44a059c1ad0d95 0xfbc1b5406980d2 0x7b443d40d58816) (w 0x24da07ac1b103e6 0x3dc0038005022e 0x52415240f7818a 0x55c08085b107a6)) (q (w 0x1ba41ff84e0821f 0xc743ba84e0823b 0x18402f85548253 0x5ec15e894480bf) (w 0x90447b805f03aa 0x98c32e821b0112 0x1d3c389814904ce 0x1d6408e81290d72))) (q (q (w 0xb6c0ad841f0212 0xa82030c31d021e 0x2ce03d80310166 0xc41a980270945) (w 0x1ec01986c4823b 0x1b402ac055023a 0x47601386a480db 0x128c02a80270569)) (q (w 0x4a602a82b4804f 0x4a20a4c4a30fce 0x13cc0b0c4a313a6 0x52413781290946) (w 0x5b407f84e482db 0x5b625181290f4a 0x128c0a480cb1209 0x24a42f8820a8337))))) (q (q (q (q (w 0x1184081865f0d06 0x40e02a86d5009a 0x2bc2d885d5119d 0x40c340822d052a) (w 0xb6c0f480550daa 0xa5403f8928815f 0x1bc433e866b08c2 0x2cc4cf82db015e)) (q (w 0x12ec02481e90146 0x66403984c103ce 0x9cc117819b02c2 0x1b54026816d034a) (w 0x4a4013806d0946 0x52405d80cb0152 0x2414251402780aa 0x13a401c82428093))) (q (q (w 0x11140508417075e 0x154017807b06fa 0x1eb41ec804d0686 0x179c2f285cf0c12) (w 0x1bf4026837d11fe 0x1304024800b01ce 0x10bc1be86fc8017 0x2c42185d70bc6)) (q (w 0x13426080e707b2 0x35c094400b8252 0x80c48d400b8016 0x257c0f381bb0572) (w 0x77c11782cf0596 0x426086f90976 0x244388077029a 0x3f407c800b0d46)))) (q (q (q (w 0x144251815701fe 0x601380db00aa 0x21c4089400b806a 0x4251819903c6) (w 0x1dfc21e402f8252 0xbc01382d904da 0x4a400580010946 0x114a000c0550f02)) (q (w 0x20a005c0010102 0x408240278002 0xd60008100805f 0x12609787e50b95) (w 0x40c482610805 0x1460008158809b 0x8f202ac4450e19 0x40e9406d8002))) (q (q (w 0x1ee00081d080e7 0x24a03fc00103a9 0x419240818002 0x24e00082668107) (w 0x98a050c00101d5 0x413440a38002 0x2ce0008108815f 0x58a06bc00102b5)) (q (w 0x40b740db8002 0x406000818881d7 0x2372081c0010319 0x40d341058002) (w 0x4a600081ce8213 0x153a0a4c00103dd 0x4280414d8002 0x566000823882af)))))) (q (q (q (q (q (w 0x92a0a0c0010281 0x41e6415b8002 0x50e000814282c3 0x7920b1c001049d) (w 0x414c416d8002 0x626000823082df 0xa920c6c00103b9 0x405a41998002)) (q (w 0x5f6000817c816b 0x820cdc00109c1 0x407140218002 0x216000808481c7) (w 0xaa0d1c00104a5 0x402c402b8002 0x246000809080b3 0x88a0d3c0010385))) (q (q (w 0x409141ad8002 0x29600080a48247 0x16a0ddc0010f85 0x4056405b8002) (w 0x4e0008012815b 0x2aa068c00101a1 0x403040ab8002 0x18617e82368003)) (q (w 0x1c3a0e1c22b0555 0x1adc36c86c902d2 0x1f643ce41698e22 0x17403d414d829a) (w 0x1cc406b41cd83e2 0xe041e141cf934a 0xb0401e82c283a3 0x1cc43d68172807b)))) (q (q (q (w 0x2cc0ad844505be 0x19743b1810901ae 0x202c36c41d38e1a 0x77601580a483ab) (w 0x56a0efc94d0d71 0x4ec26a41e384f6 0x16e3e5805a83cb 0x1bf43628291005d)) (q (w 0x7be3e5816c83cf 0x15620fac2850125 0x2424290405f80be 0xd643dd41ff84f6) (w 0x3c00881008403 0x6460c886a48023 0x15a0a0c2df0281 0x1443ae80350b62))) (q (q (w 0x4a101c83100af 0xddc03940138b02 0x7ec009420580fe 0x4e0d382df05ba) (w 0x1bf40d3c3bf11fd 0x4c413d814c8413 0x94420d833308b2 0x212c009414d805a)) (q (w 0x1ad4113865d050e 0x1d6401a85b10e0e 0x27bc0b140138166 0x18d44ee82bd0916) (w 0xb7416f855f0c26 0x122a105c0b30f5a 0x73a0c0c1810362 0x56c105816502ba))))) (q (q (q (q (w 0x62a0aec4450332 0x14b4078818b8366 0x11841478293063e 0x202078c7f70336) (w 0x5ca040c28303f6 0x606222815d0302 0x1c2a02bc0570e21 0x6040e941b19032)) (q (w 0x6ce278816e8303 0xb1a015c02b0fa9 0x15a411080ad084e 0x3cc0e140ad805e) (w 0xe0c05681271266 0x714052848f0936 0x4f409a80510fc2 0x7bc35241358d6a))) (q (q (w 0xae015847e827b 0xb9c074805f0375 0x64c07d80ed05ca 0x17e0178593044e) (w 0x79a074c1e90121 0x1a941fe866d00ba 0x61407681488377 0x1a4c01486a507fa)) (q (w 0x1bf408f81190d8a 0x130409e40ed897e 0x164c08f8031097a 0x3b437f86e3005e) (w 0xa40dd86e28233 0xa6076811f0232 0xa601484b5020d 0x1a92076c1450d49)))) (q (q (q (w 0x71c03e407780ee 0x41e0e381a080fb 0x132208cc14f0d49 0x71c0aa413d838e) (w 0x53e0e38894828b 0x165a0aac1c71259 0x71c2b041a1838e 0x70e4a986a48377)) (q (w 0x231a0e2c4e50d49 0x271c35241cf838e 0x79e30d86a483a7 0x1a920f7c1c7052d) (w 0x71c32241fb886e 0x2760e3809c8427 0x18da10bc1c7087d 0x71c0b64221838e))) (q (q (w 0x6360e3818c82db 0x10a010c1c70041 0x71c1a34043838e 0x1860e380608447) (w 0x6a20d1c1c70345 0x71c0a941a9838e 0x8ae49f86a482a7 0x3da01dc03b0d49)) (q (w 0x71c1fe40f7838e 0x5360a686a4838f 0x1aca016c02d0d49 0x1b54014c0310052) (w 0x96c0008570845b 0x625a84bf045a 0x148428e889b1325 0x8de08a867e8463)))))))) (q (q (q (q (q (q (w 0x2bc05a80b70209 0x8e615e81058276 0xd2c45288c50675 0xf8c01c808c847b) (w 0x111a046c6c7041a 0x23411382df020a 0x1fdc040819b048a 0x164c01a85b103e6)) (q (w 0x2cc3d6802f0b42 0x2140c580d8811b 0x149412d81ff08be 0x9140f980350c2e) (w 0x21404686ee810b 0x14143fb80810336 0x8b401a85b10a4a 0x3662108230810b))) (q (q (w 0x1bbc05a80b70aa9 0x9ec142868501b2 0x67c057817d0306 0x1b2c3a786e903be) (w 0x96c11680850e0e 0x1eb401785a10b26 0x15c424084bf0166 0x2242c340018002)) (q (w 0xe400681ab031e 0xf8c0cf80a30126 0x111a006c13b041a 0xb7c0cf82dd0266) (w 0x16400686c7044e 0x4ec005400d83e6 0x5bc22f851e8017 0x102c19e83d108aa)))) (q (q (q (w 0x168405780a9081a 0x108405985f5005e 0x4ec02cc6ef0073 0x9ec385808d0d12) (w 0x14140cd88310a82 0x21611380350b62 0x4014801b0ae1 0x4e407981268003)) (q (w 0x625a80008113 0xf8c12282830471 0x16842c9810902b6 0x12f400040d9805e) (w 0x15a40fe85be8003 0x41617185b70b42 0x1fdc040827d02f1 0x4c38441098336))) (q (q (w 0x7dc16e87bc8027 0x56c0cc813f0116 0xbc2d0819f0f9e 0x22e01a85b10102) (w 0x1dd437f86e303a2 0x1bf4009844509de 0x1f8405987ad04b6 0x1c1a009c22700a2)) (q (w 0x1443f085f50302 0x1372099c0b30f5a 0xf44278808b1212 0x13bc27581d10dde) (w 0x1bec371879f082e 0x4c28286fd0266 0xa4292858f0daa 0x1f8405987ad04b6))))) (q (q (q (q (w 0x1b14113800100a2 0x1b5403580568027 0xa436280130b1e 0x4e00080510fc2) (w 0x1a0202ac0550e0d 0x7e436c4057850a 0x1b5c36f86db0da2 0x15e411480ee80d7)) (q (w 0x6ac008808b8f7e 0xf4c13e82050896 0x34409d846108c6 0x38436486bf0d96) (w 0x96c01486c7044a 0xbc2c980350b62 0x405987ad0bea 0x134423f40d18026))) (q (q (w 0x1b6440780e50546 0x38612d86d70db6 0x23409d827b00b1 0x1c34382800d0d06) (w 0x89c2d080350b62 0x4c06880e10f5a 0x2cc2fa80510fc2 0xa4000802f0b26)) (q (w 0x212c2a0870f0a0a 0x38401a85b10e1a 0x1443f0801301a2 0xbc2c980b30bea) (w 0x67a006c0290002 0x64c09d82a3063e 0x2242254059844e 0x16438380898102)))) (q (q (q (w 0x3ec0c982dd05be 0x89c070800d030a 0xd42d8802901a2 0x17d401785a10b26) (w 0x402887e10166 0x1afa006c5250026 0xbc2c9802901c2 0x1443f080b30bea)) (q (w 0x1b02046c0130002 0xe9c1da80530766 0x20dc102833d06f2 0x1b3c09d87d506fe) (w 0x1b1c11286c90d96 0xbc2c980350c2e 0x1443f080b30bea 0x3404680130002))) (q (q (w 0x1c34042816881a3 0xd42d8825b0052 0x3404680130002 0x1640d8408581a2) (w 0x214070c227030a 0x4c046800d01a2 0x3601785930b42 0x46c336401383b2)) (q (w 0xbbc05f40858cfe 0x454345408d892e 0x16c40f9873f02b2 0x96c08782e1006a) (w 0x197408b87f281a3 0xb8406886990e26 0x1c32068c25b021e 0x89c01a85b10212)))))) (q (q (w 0x14e2072c0b30f5a 0x12542aa808f0366 0x156405f8139006e 0x20439f844b0cc2) (w 0xd430b85b103e6 0x3ec0c2802f0b26 0x64c16f82dd05b6 0x141407286ff044e)) (w 0x8b4292844d01a2 0x4009800d0052 0xd8d8a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15772106807),(5,468430992672481327),(6,139104328564791),(8,58830784421895),(9,131953878032430),(11,963884132261617799),(13,1135039060379123759),(16,1080943079768653871),(17,136903090692231),(19,428),(20,1581242),(21,492788352769614011234948763533201547542566),(22,968376186748067886),(23,432),(24,1581239),(25,139102583791803),(26,413),(28,616559126116014589714547228710),(29,136901479784494),(30,1414163272303001611),(32,118211393020039),(33,69521204589647310141702191),(35,1121499123834839191),(36,9334894775044209459368),(37,563008783870738511),(38,846783329437295936797848035379),(39,1121499123834781831),(40,416),(42,1080992568865325155),(43,8486186877129209618487),(44,767614102204383813213698318383),(45,8486321959278500765718),(47,32341680525997594271612957),(48,76473450475217251531636783),(49,111834272426525269655289906),(51,7822351843439678726283),(52,84672462856327),(53,896344759624742164816025092160),(54,6174728218),(55,1135035762783518746),(57,1360113478899384334),(59,9597673518),(61,1360113478899417102),(62,7600707155339020124207),(63,1360112928808026126),(65,175926223011888),(66,196624),(68,435611610307715349058752688947875652386843),(69,4125806661722748463916186885165013367534190598),(70,500916415729224516758209594190558925324336),(72,69520835506133846121111594),(73,1396146674501730326),(74,1139513522277163178),(75,103366643605651),(76,563008782595235866),(78,8486430116044812189743),(80,175926223011896),(81,1396146674501828646),(82,59380809392170),(83,8486470663288825004182),(85,8634040110078910529562),(86,3947941034185047007274),(87,1396146124410372118),(88,1693419987324829752),(89,420),(90,11437373171306787553299),(96,9335174029561080242357),(97,9187559539076192723097),(105,963870386017198219),(106,9150580474289180573846),(107,424),(108,31133049881311941774147631),(109,58830046773327),(111,105563586273341),(112,6288294769086558821026129586348079),(113,7785340978),(116,69520835506151994505420842),(117,56630755123279),(118,100616656707630),(120,911161350079068966706804695087),(121,222655064268806),(122,37480722140570882396266543),(123,927842139089559599),(125,481917599413035034),(128,58830784872486),(129,7785431122),(130,130870831952068450680496175),(131,1053936882281431087),(133,131955220938833),(136,626472924402940925382088851629),(140,127005875298350),(142,14429937710),(144,1135039063197859882),(145,5906292758),(147,222104838832168),(148,58830784905258),(154,38884584281561959568785371560289845287),(155,13208413748962376736809),(158,1080992568866095151),(160,411078048215947592297046454630857218318378),(161,747788327911460538984306098190),(162,1035920284480225327),(163,1139540462124204220),(164,26391433527334),(165,1121523313157791913),(166,487322569096890848313995936134899067314222),(167,1053958323831988271),(169,76473192036149335736811567),(170,69520097640877802478682159),(171,544997684231667760),(173,4362534960),(174,7342539321923554608830255469125688),(175,1612345298024603689),(176,1441257446358351928),(177,58830449360938),(181,118210855911559),(182,11142482000994619482150),(184,111230326025496486014885905),(185,503677388511116231227065908077701942927404),(186,131957033476281),(187,487304290122605574295806762269036482232358),(190,960732746783178471124440047654),(196,8634004073578263740442),(198,1080943079768686639),(200,102815948431406),(201,481918149437308975),(204,4362567736),(205,62126769504303),(207,1396148323836420134),(208,8486326530504804843567),(209,8855491110952751194154),(210,1121499123901980838),(211,1558358727949213722),(212,72544035606993245336952879),(214,563012083009773610),(218,76171514195260712118722727),(220,76169411027718040785748122),(221,76473192009122788559372335),(223,105556941922329),(224,102265117949968),(225,9799065646),(226,828762946549137454),(227,131951059410991),(230,11142189240628413808657),(231,9187564044321865908271),(233,846779545893888046),(234,8633941019883402027051),(235,846779544618819726),(236,1892398),(237,1080969473349263407),(238,37480648475195075696345126),(240,968358591810584710),(241,12415672368),(242,72544035327700243075948583),(243,465521978879489530048764035118),(247,8486470650642897723439),(250,11437274089914821189654),(253,6936818045460759494702),(256,1040449721490096263),(257,4612194983463759601719),(258,747788327911460495553596801038),(259,963876435344416907),(260,1558374127755780122),(261,60150082125197759355514934805075025960),(262,463901001410535438),(264,3948067150369521066031),(265,8633918497493259206703),(266,869298094323687600),(267,76473192009125537338515503),(268,35737886384145),(270,463901001343385614),(272,8633923006042299793455),(273,579418808837617502599097942063),(274,1053968769124950074),(277,842267148361449518),(278,1523776),(283,1286168),(286,76473745650164371493085388),(291,9187564034427402395801),(298,13577312604387052888081),(299,130872972157190267312922638),(300,32439284351002),(309,1121523313090437255),(312,936862531476611143),(325,11437526291494759424041),(335,96723363809133160428929071),(341,481917599077490714),(345,1121523315305160857),(354,7084369463005371957271),(356,1058448728984338571),(379,37478951172067865624117276),(384,16913014877),(386,139100771729565),(391,9298086840439994327101),(395,1117027412192166038),(411,1499200),(426,118211392749703),(433,9298194926832661831741),(439,1116998272919207993),(452,121509860958346),(458,100949475365900790123339790),(462,6936818045460759527558),(463,1139513522344231051),(469,1504246261309063182),(480,116562259992721),(489,1441214007528095791),(497,11142297321521979711530),(515,11806479219254303776797),(523,1666390692912095282),(525,8486470661086043586694),(527,3481903),(540,9187577558973266985127),(542,842273747645841542),(549,11142342363015744405542),(564,129205167079563),(578,8486470661088258179206),(588,824256598410469415),(591,14429577351),(645,100953940049993599566864398),(672,11806425149669825175577),(682,213856219643910),(685,222652312666118),(692,3547451),(696,1925166),(711,1695790),(713,3547439),(720,3547447),(727,9335169510015715664027),(731,3547457),(733,14228807835),(739,113809789468807),(742,118211392782471),(744,3514703),(748,3449175),(750,3514711),(756,3514715),(759,1121502422705283248),(762,3449191),(772,3481963),(798,1121528812863414441),(801,9335174029561348718773),(805,139104395731117),(809,1135044010865787060),(810,1139540460647653546),(812,1072111691360620170398830813226),(814,66524816007216),(816,11142315338119512449038),(913,136354877808745),(920,3481959),(922,138554573144173),(927,1441214007528063023),(930,9799082127),(932,118209782169742),(933,11437526296992653131814),(936,139104596893867),(943,104580717400733504317603866),(954,136352328237113),(956,1139516821147631770),(957,1139516821147566234),(971,101167351947411),(972,100615649910926),(973,9298212941231439749181),(975,15705358435),(978,102816686727315),(979,16912711773),(982,3449203),(989,118210788769938),(991,32340684347767820887670790),(997,126456051392551),(1000,139100771664029),(1001,129205234262155),(1002,13208332681418425950255),(1008,3416427),(1009,8633913996085943459883),(1010,842273747646120104),(1019,62126769537071),(1022,13577366650333239574576),(1030,129758144315562),(1031,1053968769527603264),(1033,111834272426525270594928690),(1035,136903694680169),(1036,562985691509047338),(1045,188030850367510),(1048,563012080190840879),(1054,13208413754460270772294),(1057,1540287703248658454),(1066,136905372475561),(1076,846779546498138282),(1080,12282159242),(1089,198465338834984),(1092,103916064104594),(1094,842273197286178962),(1104,837770147146154130),(1107,1040450275608289415),(1110,1139539913106481325),(1112,1121496924475957398),(1114,968376736504135827),(1117,132504036884544),(1122,9335174029561080512725),(1124,1139544861915447469),(1140,8154397743114857177230),(1142,837770698043064486),(1144,7932942225992777425031),(1148,1819489987075645487),(1149,102816485294234),(1150,806229005225246854),(1154,12550627462),(1163,6899906535768877908119),(1164,98416425255046),(1177,31131758528153741401669642),(1182,56826413423925238221193362),(1188,1139513521673158810),(1194,118211594363033),(1198,105563384447004),(1206,127558852591782),(1211,1558304301116940314),(1218,136349643120727),(1223,136353804386393),(1224,968376736503939206),(1235,1974318),(1239,1040432681274458250),(1273,7261399777570449922909246547361830),(1274,103916131229862),(1278,7600923328665922953231),(1288,13355924648407215857711),(1290,13208350699117684908079),(1293,1630361895893065770),(1294,9150639005135377129515),(1295,9335151511563211907253),(1296,8855491099955487432747),(1301,76473745668169972097417368),(1302,76473745533047689356681368),(1317,113809789468811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514690 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xde38682030e21 0xb7416f80890e29 0x61407d81931032 0x89c006822d006e) (w 0x164c01a85b10d8a 0x360008013005e 0x1741dc84870755 0x32009c1cd04aa)) (q (w 0x12e40064037934e 0x1b4402f895c8103 0xbc2d0828b0102 0xdc35f82270dba) (w 0x17e01480010db2 0xdbc0cf813b1175 0x168435f825b00be 0xa40068037005e))) (q (q (w 0x206079825880bf 0x67c09c81c9024e 0x168410c81c105ba 0x19740f681eb005e) (w 0x17c1438199006e 0x16c4014828702c2 0x1c22044c05f006a 0x1c3c366805f00b2)) (q (w 0xbc2d08593006e 0x12dc02fc0010112 0x87c17b4089801a 0x2fe441846c811f) (w 0x28c0d781ed011d 0xbc2d0819902b6 0x5fc0f583e2811f 0x23c175817681a3)))) (q (q (q (w 0x8940b9819902b6 0x1414292800d0996 0x2cc3d685f50276 0x224017859301a2) (w 0x1b2401486bf0d8e 0x3401b84b70002 0x61409d802a811f 0x17d436c86d7101e)) (q (w 0xae05980510fc2 0xb740e4808111f1 0x67c0cc815b0272 0xdc015802f0b42) (w 0xa40008525011e 0x155418f803c8103 0x1bbc05b80b501b2 0x2bc341817d0072))) (q (q (w 0x16842c9813b00b2 0x9ec113802f0ad2 0x3c0794039850a 0xc7c09386610292) (w 0x614155819305be 0x9f414180390e0a 0xa4113802b0102 0xbc2c985250002)) (q (w 0x12dc01b8089011e 0xbb40bb400f801a 0xd42d880a102b6 0x27ca015c0b30bea) (w 0x344015827d0506 0x89436386cf0276 0x132c01486c90d7e 0x17d40178593001a))))) (q (q (q (q (w 0xae000800f0166 0x1c4438280390209 0xdc01586d501c2 0x164c2d0805f0a0a) (w 0x40078029005e 0x425b800c8003 0x3641880f08003 0x1d240d0809b02a9)) (q (w 0x21c499400f819e 0x4a41da82708057 0x7cc0ab883d030a 0x1c0437d879f0dfa) (w 0xa436a86c50dfe 0x163c05985f5097e 0x1c340068704806f 0x3601a86170d92))) (q (q (w 0x2201cc02903a9 0x19840c386c70056 0x63400682450356 0x1ec50e80390042) (w 0x1c403a814303b6 0x12fc014803700a6 0x362c7802f0b26 0xae0cd84990895)) (q (w 0x12e40068079006d 0x164c16e8140801b 0x7cc01787f70336 0x36261800c806f) (w 0x1b5437f8185006d 0xde00080290dfa 0x52201cc2450119 0x1f8c35b81f3026a)))) (q (q (q (w 0x401486af0d72 0x3c377403d8b1e 0x13c415e805301c6 0x4c421c844b040a) (w 0x66c3fb827b11da 0x164c01e80c10046 0x3e006858f005e 0x9ec10580f50cb1)) (q (w 0x5740af838f015a 0x1c3402a80a502c6 0x8b400787071442 0x2cc02885f50fc2) (w 0xf42c78505005e 0x149400686c5097e 0x163c014801a801b 0x1e5c3cc400d801a))) (q (q (w 0x66c12b827b00a6 0x36261800c801f 0x7cc062800f005d 0x3625c800c801f) (w 0x106a01ec1f104ad 0xb406788a10232 0x53437d402d801a 0x76400086b3001a)) (q (w 0xec38080b30bea 0x435980cf005a 0x19fc14a80b0805b 0x1c8c336811b130a) (w 0x1b540ec870102e2 0x18e430b86e30052 0x1bfc01686ef006a 0x2a44214055801a)))))) (q (q (q (q (q (w 0xd0c08081311142 0x177400686e30df6 0x1bf400086b3004e 0x15401d857103b2) (w 0x1acc37f802d0dde 0xa5411b402d8002 0x1fdc17086930336 0x4c408b816c8077)) (q (w 0x1b8c37f80c111da 0x600086b3001a 0x422684bd006d 0xb84349803b0e02) (w 0x66c3fb859304f6 0x1b5437f801b005e 0x6014802d0d8a 0x1084123804304ed))) (q (q (w 0x269c000401b8552 0x1e7c50886fc8053 0x436286e3096a 0xa400680d70c12) (w 0xf2000c001096e 0x292006c66d00ba 0x2014c6fb0e6a 0x8cc000402d845e)) (q (w 0xee17c8000806f 0x201ec2ff0001 0x6740004043832e 0x16607f800080ab) (w 0x202fc2cf0001 0x3e400040718596 0x20607e800080eb 0x2043c2d30001)))) (q (q (q (w 0xb54000408985ae 0x23e16c8000811b 0x2050c2d10001 0xbf400040a58322) (w 0x2be17d8000815b 0x2058c2350001 0xc0c00040b5832a 0x3460a78000816f)) (q (w 0x206cc8ad0001 0x1dec00040e1920a 0x3be0dd800081cb 0x2079c93d0001) (w 0x264400040f58fca 0x3ee0e9800081f3 0x207ec1e70001 0x7ec00040ff83de))) (q (q (w 0x4261ce8000820b 0x2087c7a50001 0x84c00041198372 0x4a645a8000824f) (w 0x2099c8690001 0x23c4000413588d2 0x4fe10b80008273 0x20a0c39f0001)) (q (w 0x1f4400041438caa 0x53e1108000829b 0x204bc0970001 0x1f4c00041558592) (w 0x5660d2800082af 0x2023c0470001 0x2234000415d83ae 0x586182800082bf))))) (q (q (q (q (w 0x204ac0950001 0x5c00041638ef2 0xce0198000802f 0x2030c0610001) (w 0x54c000416991f6 0x5be115800082a7 0x208ec11d0001 0x13c0004171887a)) (q (w 0x5ce48b8000809f 0x20bbc9490001 0x562000c0b70092 0x1c0a024c2a701da) (w 0x6b435e40df81be 0x286c35840ed8d6a 0x23142dd41798d6a 0x13c0b7417d8816))) (q (q (w 0x2dc07d416f814a 0xf6402640fb825e 0x1bf43718343082e 0x17643d686b30df6) (w 0x15c4377858f0166 0x141c081404d823a 0x1cc41ec80eb08a2 0xd0c37e80d7088a)) (q (w 0x15c4075c6ef0df6 0x4742c787010dc6 0x5bc00080888207 0x1244d380c101f6) (w 0x44a000c103009a 0x5640e1816f02e6 0x1260cc827b021e 0x22408280a5009d)))) (q (q (q (w 0x269c035804905b6 0x163c06b86090062 0x402681030ae2 0x12608781c48003) (w 0x7a407e80770011 0x2ac0cc815b05b6 0xc408e85710b1e 0x9ec040805901ce)) (q (w 0x164040804902de 0x6081804d0002 0x12644482150475 0x13635b80ed0d71) (w 0x3ca035c1790d6d 0xe543334077815e 0x1b7a052c6d70da2 0x1b64368868d0132))) (q (q (w 0x2540b4812e8133 0x60ec8000812b 0x2ae10f827d0145 0x8ec25a8007020d) (w 0x2be07281630c96 0x28e10f82810145 0x8740b2817f017d 0x93450f40bf841a)) (q (w 0x522060c12d02a6 0x107c03d40ed8276 0xec2f7407b81ae 0x3ce029807a81af) (w 0x8ec02484df0285 0x17e030809b00be 0x22a04dc1dd0201 0x72c32e815b02ce))))))) (q (q (q (q (q (q (w 0x17d450a87ad0022 0x2ac04d817f0166 0x4601785a10276 0x24c11480150ab5) (w 0x23e405f82870e96 0x2ac008807303e6 0x61c01785a10b26 0x17d450a83610136)) (q (w 0x4609d81010166 0x203200ac2a70295 0x10c06c84ab0712 0x10c0bb408b809e) (w 0x4a422d840e8087 0x25b2055c0c901a2 0x190a05fc15106b2 0x6d40a2403d807a))) (q (q (w 0x40cd827b02b2 0x51409586528193 0x1c0206cc159039e 0x185c37d86ff01e2) (w 0x25c01540f1806a 0xb6c043817b0012 0xae0b880010fee 0x19fa00bc041002d)) (q (w 0x1acc020c6d50a82 0x21e01785b70002 0x1bfa04bc7f70da9 0xd640704087810e) (w 0x3ee08680810f76 0x1bbc05582010011 0x400a814110e2 0x46c04340fd897a)))) (q (q (q (w 0x1bfa07ec0fd0207 0x27c04682db012e 0x10204bc0c7014e 0x10637f802f0b6e) (w 0x2dc464409f8d66 0x4e40be804f0a2a 0x33c3a2874901f2 0x40c09e86ef01fe)) (q (w 0x25207cc00101fa 0x44c159807d007e 0x404380bd0842 0x3ba01fc6ef01f2) (w 0x21e00180050476 0x12f401e8001007e 0x49201fc6ef01f6 0x409f800904d6))) (q (q (w 0x25600a8141097a 0x2fc4538175135d 0x50437780ab0012 0x425e803f002a) (w 0x25e04b815e807f 0x27c066842102f9 0x2440bd809701c2 0x2204bc1db0dde)) (q (w 0x4940a68055093e 0x4f404e80c30e92 0x1d409240558002 0x25c37780c300aa) (w 0xfe00080f9007e 0x46c03280d30225 0x4ca04bc00900ab 0x1fdc03d82db02f6))))) (q (q (q (q (w 0x44c02986d503e6 0x1c37f80ef1232 0x40438001012e 0x1d7c08d8040810f) (w 0xfec000808701ce 0x27f2020c0270bd2 0x5ec16d807b031a 0x76c11d815f011a)) (q (w 0x403e88fc80f7 0x1c0778005010f 0x68a04ec00100f6 0x63416d813302f6) (w 0x10404e80e70312 0x11c03440418002 0x409f80ef0012 0x9ec39f86fe813b))) (q (q (w 0x39c0408189135e 0x50425e8001013a 0x3cc089409d802a 0x3bc0a6804702f6) (w 0x50425e8001012a 0x78c4d74095802a 0x25407380810312 0x540a0809d03b6)) (q (w 0xf401785b70082 0x10601f8001097a 0x1b5404ac7cb0895 0x40af817b0dfe) (w 0x3ca04ec02f0b26 0x27e044815d02f6 0x7cc1e980ab85b6 0x16dc04e86ff0daa)))) (q (q (q (w 0x25204ec001005e 0x4ca04ac02f0b26 0x9ec04a817b145a 0x1b541e9819b05b6) (w 0xbc2db811b0dfe 0x10401f83fb0002 0x10401f80010352 0x1940238112807f)) (q (w 0xac37f4095826a 0xae01785930daa 0x25401580cb00d1 0x4020803f027a) (w 0x16404580e0812b 0x2fe0c686d48117 0x4f4015815705b6 0x10c027402b8002))) (q (q (w 0x4f404580950056 0xae0008041007e 0x1c0af817b0241 0x1c0c01c879a807f) (w 0x1b540f983d30336 0x185c2db86ff022e 0x1414000802f006a 0xe625e844d0056)) (q (w 0x8ec020c12d020d 0x14021c12702be 0x403e81e08117 0x21c093409582aa) (w 0xe4015803f0002 0x10403d403f897a 0xfc001800502be 0xe60008039097a)))))) (q (q (q (q (q (w 0x1b540f980ab0fed 0xe601c809c807f 0x1fda020c2110df9 0x1ee36a86ff01be) (w 0x401c808780ea 0x7cc37f40398056 0x27602980cf04ae 0x2ae01787490daa)) (q (w 0x4c436a844b0dfd 0x23408c817b13ea 0x1940898047011e 0x2d407a40c3822e) (w 0x20c16d8089011a 0x16dc06181db0daa 0x54004802f0b26 0x5600080390056))) (q (q (w 0x9d413d829f0da9 0x20e05880c501ee 0x76c02982570da9 0x5406580690226) (w 0x401785b70106 0x1bfa00ac0390056 0xe400a86d50192 0x29436d40838056)) (q (w 0x14c0ed82570da6 0x20c065811300d2 0x9c01780ab0ba2 0x21c01c8001002a) (w 0x130c00ac0010056 0x1abc40787d48057 0x19c3fb833d0dae 0x2f419c81250dfe)))) (q (q (q (w 0x545258001047a 0xe601580b30bea 0xb6c01c8097017d 0x11411d8161011a) (w 0x12fc004815f007a 0x19d201cc0150002 0xa143448685080e 0x1f2c0a44045853e)) (q (w 0x134022811703b6 0x292c0aa817b017a 0x16dc000800902be 0xac00a86d5005e) (w 0x205c00540678072 0xd8c3cd84450d66 0x55406980dd022a 0x8413d80091496))) (q (q (w 0x19c36a8097031a 0xac00a80010072 0x1bfc01f80008017 0x6fc049400b8016) (w 0xbc2d082c50cf2 0xf411d40398d5e 0xe201fc4bf024e 0xe636b86af0276)) (q (w 0x15a026c4bf0099 0x45c0ed802101da 0x5ec01c804d008a 0xfc01785b702be) (w 0x171c2e680b90dde 0xac0058003000a 0xd52005c0150002 0x64474402b819a))))) (q (q (q (q (w 0x6f41e0853d0446 0x28ac0a7813309f6 0x1fdc0cd82db04f6 0x164000811b0dfe) (w 0xf411d802b00f2 0x1aca00cc081097e 0x13c40a480e304ba 0x53c099875102f6)) (q (w 0x76c0c6802105b6 0xf411d86d50032 0xac3778081097e 0x54005800101c2) (w 0x863d3806c8033 0x5401586ef0032 0x2c070807501ce 0x112c0bd80a08017))) (q (q (w 0x564525813104de 0x3c16d827b0012 0x8c00087f70336 0x1b5437f802f0b26) (w 0x8c070800b002a 0x66a005c0150016 0x2c36a86ff0eea 0x5619b800f8002)) (q (w 0x1bf414a80130109 0x4240ab86e30e02 0x17442c9861705b6 0xbc01a819b0fee) (w 0x3c0058001004e 0x1d22009c6ff002a 0xb6c0844019813a 0x20aa011c0010fee)))) (q (q (q (w 0x292c05480bb131e 0xbc2ee80190046 0x4c0058001004e 0x4e37f800f002a) (w 0x76c0298257005d 0x32c08986d500d2 0x4e00780010026 0x3c200ac1e30271)) (q (w 0x14944d786ef034e 0x56c03d85e904f6 0x40f98015004e 0x164040800901ce) (w 0x4c03a86d5001e 0x2400b86ff0016 0x3c00980590102 0x3e0bd815e8017))) (q (q (w 0x1acc33f87cb03e9 0x2f436a802f0b42 0x425b841b0152 0x84433840138016) (w 0x2440f886690cde 0x12dc36a800f00d6 0x1f84004815500aa 0x400986ef00a2)) (q (w 0x12d4068400f8016 0x4e06384b7014e 0x1b8c35980410df5 0x4c37784b5096e) (w 0x3e0058001001e 0x2a009c4b70015 0x5ac3dd4015896a 0x10a00bc005019a)))))))) (q (q (q (q (q (q (w 0x140018001002a 0x26c378400f801e 0x5cc091817b0de6 0x1bba00cc1310152) (w 0x64458821b01c6 0x10440ac851b09e2 0x149423b863d054e 0x1c0200cc4b70282)) (q (w 0xe6371802381d6 0x4fc00484850032 0x44200cc4b70002 0x56405b8177036e) (w 0x142c1da8023009e 0x2cc2e887ad1026 0x7c00e87bb004e 0x49c089821b00a6))) (q (q (w 0x12dc00c80030196 0x106a001c001027e 0x3fa00cc0cf096e 0x2c0008019096e) (w 0x2d40474019801e 0x8e0238871025e 0x194031800d1025 0x684089821b02e2)) (q (w 0xbc05987ad0046 0x12dc06c829d054e 0x3c00a80030002 0xe2001c0190016) (w 0x64001800d896e 0x19b2001c00b002a 0x1b5413d815b03e2 0x743dd800d02b2)))) (q (q (q (w 0x32c0348113003e 0x3c00a8003000a 0x2c25c800b0002 0x33404082008007) (w 0x1bec2228010801b 0x1acc36a85250dfa 0x3e073807500de 0x3a008c2090ddd)) (q (w 0xc00080150026 0x12bc0a38110801f 0x255406a4019809e 0x4e418b85af0a76) (w 0x9413c802d00e2 0x20402c80090f76 0x83c092401d819e 0x74027801b0032))) (q (q (w 0x4e403a800b0002 0x9413c807106a2 0x20402c80090f76 0x25dc3cd4019819e) (w 0x9c0cc85e9061e 0x9ec00c87a70132 0x16407380090272 0x3c001808100ea)) (q (w 0x42007c013002a 0x5400780270bd2 0x2c25c800301ce 0xc408f80948007) (w 0x1bbc08f81a88017 0x12d400080030062 0x2e001800b097a 0xc4060823b02c5))))) (q (q (q (q (w 0x1c0c0e387fc801f 0x4b403b40118dfe 0x185c00840138062 0x3c08f810b006a) (w 0xc00586fd0002 0x1b8a00ac4b70023 0x164c3e586ff02da 0x47c0744019805e)) (q (w 0x184072804902f6 0x35a00dc0310002 0x2d4097809103d2 0x1aca00ec03102f6) (w 0xec050821b00b6 0x2400e8013025e 0x47c42a841b0152 0xc00a80310022))) (q (q (w 0xf743df40098002 0x286c09b804b068a 0x1c0438181010146 0x1acc3e586fb0f3e) (w 0x4400d80090dc6 0x1442d085f50fc2 0xc400a802f0166 0xc00586fd0002)) (q (w 0x44c08f807c8013 0x40048007018e 0xc0406d40078006 0x2637e86e307b2) (w 0x1c00180330dde 0x2e00b80078016 0x1f2c2c9805d00fd 0x12f401786e30cda)))) (q (q (q (w 0xc4002815f02f6 0xc0008007023e 0x2c01986ef0012 0x1e07080058006) (w 0x3400084b50031 0x1c08f8031000a 0x17c09e40098006 0x34004806f0062)) (q (w 0x1d407380030002 0x1bba003c007000a 0x1d400380330042 0x16001800501ce) (w 0x12e40074007897e 0x1fc0f286b28013 0x27c01b8053015e 0x5ec08f800902ba))) (q (q (w 0x1405680e502c6 0xc4000802f0b26 0x5ec01440098006 0xc01886fd02be) (w 0x1400384c30012 0x2425c80048013 0x1f2c0e380728013 0x14c25c802f0b26)) (q (w 0x24063800b8226 0xc400084c3023e 0x382004c0050006 0x2600280090056) (w 0x3601882071495 0x2a007c4c30009 0x3408f81271232 0x240038001000a)))))) (q (w 0x22c00780030062 0xc40008007001a 0x600480050006 0x407380750041) (w 0xc00480330dde 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h55 h57 h59 h61 h79 h80 h95 h97 h109 h112 h119 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2514690 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1210,(R Z2195 u59 59),Z3800⟩,⟨(R Z377 u16 16),Z1398,Z2700,Z3934⟩,⟨(R Z669 u109 109),Z1534,(R (R Z3015 u114 114) u121 121),(R (R Z4139 u48 48) u112 112)⟩,⟨Z1032,Z1868,Z3498,Z1032⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1242 57),Z2259,Z3832⟩,⟨Z455,Z1426,Z2768,Z4022⟩,⟨(R u80 Z815 80),Z1628,(R (R Z3122 u123 123) u128 128),(R u80 Z815 80)⟩,⟨(R Z1072 u81 81),(R u98 Z1944 98),Z3579,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1293 18),(R u63 (R u45 Z2396 45) 63),Z3862⟩,⟨Z547,(R Z1469 u61 61),(R u127 (R u119 Z2847 119) 127),Z4053⟩,⟨(R Z940 u17 17),Z1754,(R u63 Z3235 63),(R Z940 u17 17)⟩,⟨(R u82 Z1115 82),Z2041,Z3639,(R u82 Z1115 82)⟩⟩,⟨⟨Z319,Z1355,Z2652,Z3900⟩,⟨(R u80 Z610 80),Z1503,(R u119 Z2892 119),Z4103⟩,⟨(R u18 Z974 18),(R u34 Z1802 34),Z3331,(R u18 Z974 18)⟩,⟨(R u119 Z1168 119),(R (R Z2114 u97 97) u121 121),Z3733,(R u119 Z1168 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1217,(R (R Z2217 u111 111) u123 123),Z3806⟩,⟨(R u1 Z420 1),Z1402,(R (R Z2721 u55 55) u61 61),Z3939⟩,⟨(R Z692 u16 16),Z1541,(R Z3092 u59 59),Z4156⟩,⟨Z1043,(R (R Z1900 u97 97) u109 109),Z3536,Z1043⟩⟩,⟨⟨Z146,(R u57 Z1251 57),(R (R u45 Z2297 45) u61 61),Z3839⟩,⟨Z512,Z1430,Z2787,Z4029⟩,⟨(R u82 Z906 82),(R Z1632 u16 16),Z3194,(R u82 Z906 82)⟩,⟨(R u18 Z1077 18),(R Z1979 u55 55),Z3595,(R u18 Z1077 18)⟩⟩,⟨⟨Z249,(R u82 Z1316 82),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3874⟩,⟨Z554,Z1478,(R u119 Z2855 119),Z4060⟩,⟨Z951,(R Z1768 u33 33),(R u63 Z3265 63),Z951⟩,⟨Z1130,Z2053,Z3680,Z1130⟩⟩,⟨⟨(R u79 Z331 79),(R Z1367 u59 59),Z2665,Z3906⟩,⟨Z624,Z1510,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4110⟩,⟨(R u82 Z997 82),Z1824,Z3339,(R u82 Z997 82)⟩,⟨Z1182,(R u98 Z2145 98),Z3739,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1225,Z2223,Z3813⟩,⟨(R u1 Z426 1),Z1410,(R u119 Z2730 119),Z3950⟩,⟨(R u80 (R u79 Z755 79) 80),(R u63 Z1557 63),Z3111,Z4161⟩,⟨Z1051,(R u34 Z1916 34),Z3542,Z1051⟩⟩,⟨⟨(R Z189 u66 66),Z1264,Z2329,Z3847⟩,⟨Z521,Z1439,Z2799,Z4038⟩,⟨Z917,(R (R Z1654 u95 95) u128 128),(R Z3200 u61 61),Z917⟩,⟨(R u18 Z1089 18),(R u119 Z2003 119),Z3614,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1328 82),(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨Z558,(R Z1494 u95 95),Z2872,Z4067⟩,⟨Z963,Z1781,(R u63 Z3271 63),Z963⟩,⟨(R Z1153 u55 55),Z2064,Z3686,(R Z1153 u55 55)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1388 u95 95),Z2681,Z3913⟩,⟨(R u45 Z628 45),Z1516,Z2965,Z4118⟩,⟨(R u82 Z1009 82),(R u98 Z1837 98),Z3399,(R u82 Z1009 82)⟩,⟨Z1190,(R u98 Z2157 98),Z3784,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1231,Z2252,Z3827⟩,⟨(R u65 Z447 65),Z1421,Z2756,Z3957⟩,⟨(R u80 (R u79 Z806 79) 80),(R u63 Z1568 63),(R (R Z3118 u123 123) u128 128),(R u80 (R u79 Z806 79) 80)⟩,⟨Z1063,(R u98 Z1936 98),Z3574,Z1063⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1283 u81 81) u121 121),Z2374,Z3858⟩,⟨(R u79 Z543 79),Z1446,(R u127 (R u119 Z2840 119) 127),Z4046⟩,⟨Z934,(R u98 Z1739 98),(R (R Z3225 u125 125) u128 128),Z934⟩,⟨(R u82 Z1107 82),Z2021,Z3620,(R u82 Z1107 82)⟩⟩,⟨⟨Z306,Z1337,(R u119 Z2627 119),Z3884⟩,⟨(R Z586 u16 16),(R (R Z1499 u95 95) u125 125),(R Z2883 u55 55),Z4074⟩,⟨(R Z969 u81 81),Z1792,Z3323,(R Z969 u81 81)⟩,⟨(R u119 Z1159 119),(R u57 (R u45 Z2076 45) 57),Z3719,(R u119 Z1159 119)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1393 u95 95) u123 123),Z2693,Z3925⟩,⟨(R u79 Z647 79),Z1527,(R Z2991 u50 50),Z4123⟩,⟨Z1021,Z1852,Z3491,Z1021⟩,⟨Z1198,(R u98 Z2163 98),Z3791,Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1211,(R Z2196 u59 59),Z3801⟩,⟨(R Z378 u16 16),Z1399,Z2706,Z3935⟩,⟨Z677,Z1535,(R (R Z3016 u114 114) u121 121),(R (R Z4140 u48 48) u112 112)⟩,⟨Z1037,(R u45 Z1872 45),Z3517,Z1037⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1245 57),(R Z2271 u112 112),Z3833⟩,⟨(R Z507 u66 66),Z1427,(R Z2778 u50 50),Z4023⟩,⟨(R u80 Z820 80),(R Z1629 u16 16),(R Z3123 u128 128),(R u80 Z820 80)⟩,⟨(R Z1074 u81 81),(R u98 Z1948 98),Z3591,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1297 18),(R u63 Z2399 63),Z3866⟩,⟨Z548,(R Z1470 u61 61),(R u127 (R u119 Z2849 119) 127),Z4054⟩,⟨(R Z941 u17 17),Z1763,(R u63 Z3236 63),(R Z941 u17 17)⟩,⟨(R u82 Z1120 82),Z2043,Z3641,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z322 u15 15),(R Z1363 u59 59),Z2654,Z3901⟩,⟨Z611,Z1504,(R Z2911 u128 128),(R (R Z4105 u48 48) u112 112)⟩,⟨(R u18 Z981 18),(R u34 Z1810 34),Z3333,(R u18 Z981 18)⟩,⟨(R u119 Z1171 119),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3735,(R u119 Z1171 119)⟩⟩⟩,⟨⟨⟨Z88,Z1222,(R (R Z2219 u111 111) u123 123),Z3808⟩,⟨(R u1 Z421 1),Z1403,(R (R Z2722 u55 55) u61 61),Z3944⟩,⟨Z722,Z1542,(R Z3093 u59 59),Z4157⟩,⟨(R Z1044 u17 17),(R (R Z1903 u97 97) u109 109),Z3538,(R Z1044 u17 17)⟩⟩,⟨⟨Z159,(R u57 Z1254 57),(R (R u45 Z2299 45) u61 61),Z3840⟩,⟨Z515,Z1433,Z2788,Z4030⟩,⟨(R u82 Z907 82),(R u80 Z1644 80),Z3195,(R u82 Z907 82)⟩,⟨(R u18 Z1081 18),(R Z1982 u55 55),Z3596,(R u18 Z1081 18)⟩⟩,⟨⟨Z261,(R u82 Z1319 82),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3875⟩,⟨(R u79 Z555 79),Z1479,Z2859,Z4061⟩,⟨Z952,Z1777,(R u63 Z3266 63),Z952⟩,⟨Z1132,Z2056,Z3682,Z1132⟩⟩,⟨⟨Z332,Z1369,(R Z2671 u50 50),Z3907⟩,⟨(R u45 Z625 45),Z1512,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4112⟩,⟨(R u82 Z998 82),(R u98 Z1827 98),Z3341,(R u82 Z998 82)⟩,⟨Z1184,(R u98 Z2148 98),Z3756,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1226,Z2233,Z3817⟩,⟨(R u65 Z437 65),Z1412,(R Z2751 u125 125),(R (R Z3952 u48 48) u112 112)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u63 Z1560 63),Z3112,Z4163⟩,⟨Z1052,(R u34 Z1917 34),Z3543,Z1052⟩⟩,⟨⟨(R Z191 u66 66),Z1267,(R u45 Z2336 45),Z3848⟩,⟨Z522,Z1440,(R Z2802 u114 114),(R (R Z4041 u48 48) u112 112)⟩,⟨Z922,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3201 u61 61),Z922⟩,⟨(R u18 Z1094 18),(R Z2006 u111 111),Z3615,(R u18 Z1094 18)⟩⟩,⟨⟨Z300,(R u82 Z1329 82),(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨Z562,(R (R Z1495 u95 95) u125 125),Z2876,Z4068⟩,⟨(R Z965 u81 81),Z1789,(R u63 Z3273 63),(R Z965 u81 81)⟩,⟨(R Z1154 u55 55),(R u57 Z2067 57),Z3688,(R Z1154 u55 55)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1389 u95 95) u123 123),Z2682,Z3914⟩,⟨(R u45 Z637 45),Z1519,(R u57 Z2966 57),Z4119⟩,⟨(R u82 Z1010 82),(R u98 Z1839 98),Z3436,(R u82 Z1010 82)⟩,⟨Z1191,(R u98 Z2158 98),Z3786,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1235,Z2253,Z3828⟩,⟨(R u65 Z449 65),Z1423,Z2757,Z3959⟩,⟨(R u80 (R u79 Z808 79) 80),(R u63 Z1571 63),(R (R Z3119 u123 123) u128 128),(R u80 (R u79 Z808 79) 80)⟩,⟨Z1064,(R u98 Z1937 98),Z3575,Z1064⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1285 u81 81) u121 121),Z2375,Z3859⟩,⟨(R u79 Z544 79),Z1447,(R u127 (R u119 Z2841 119) 127),Z4048⟩,⟨Z935,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3226 u125 125) u128 128),Z935⟩,⟨(R u82 Z1108 82),Z2027,Z3632,(R u82 Z1108 82)⟩⟩,⟨⟨Z307,Z1341,(R u119 Z2639 119),Z3885⟩,⟨(R u80 Z597 80),Z1500,(R Z2884 u55 55),Z4075⟩,⟨Z970,(R Z1794 u97 97),Z3325,Z970⟩,⟨Z1161,(R u57 Z2080 57),Z3721,Z1161⟩⟩,⟨⟨(R u79 Z346 79),Z1394,(R Z2694 u114 114),Z3928⟩,⟨Z650,Z1528,Z3003,(R (R Z4135 u48 48) u112 112)⟩,⟨Z1023,(R u45 Z1854 45),Z3493,Z1023⟩,⟨Z1200,Z2170,Z3792,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1213,Z2198,Z3803⟩,⟨Z402,Z1400,Z2707,Z3936⟩,⟨Z679,Z1536,Z3071,Z4153⟩,⟨Z1038,Z1882,Z3521,Z1038⟩⟩,⟨⟨(R u65 Z130 65),Z1247,(R Z2275 u112 112),Z3835⟩,⟨(R Z510 u66 66),Z1428,(R Z2779 u50 50),(R (R Z4025 u48 48) u112 112)⟩,⟨(R (R u80 Z829 80) u112 112),(R Z1630 u16 16),Z3177,(R (R u80 Z829 80) u112 112)⟩,⟨(R Z1075 u81 81),Z1958,Z3593,(R Z1075 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1299 18),(R u57 Z2499 57),Z3868⟩,⟨(R u79 Z550 79),(R Z1471 u61 61),(R u127 (R u119 Z2850 119) 127),(R (R Z4056 u48 48) u112 112)⟩,⟨Z948,Z1765,(R u63 Z3246 63),Z948⟩,⟨Z1126,Z2044,Z3644,Z1126⟩⟩,⟨⟨(R u79 Z328 79),(R Z1364 u59 59),Z2656,Z3902⟩,⟨Z615,Z1506,(R u57 Z2920 57),Z4108⟩,⟨(R u18 Z983 18),(R u34 Z1811 34),Z3335,(R u18 Z983 18)⟩,⟨(R u119 Z1174 119),Z2117,Z3737,(R u119 Z1174 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1223,(R (R Z2221 u111 111) u123 123),Z3809⟩,⟨(R u1 Z423 1),Z1404,(R (R Z2724 u55 55) u61 61),Z3946⟩,⟨(R u80 (R u79 Z751 79) 80),Z1551,(R Z3094 u59 59),Z4158⟩,⟨(R Z1046 u17 17),Z1905,Z3539,(R Z1046 u17 17)⟩⟩,⟨⟨Z172,(R Z1256 u17 17),(R (R u45 Z2300 45) u61 61),Z3841⟩,⟨Z516,Z1436,Z2793,Z4034⟩,⟨(R u82 Z910 82),(R u80 Z1646 80),(R Z3198 u61 61),(R u82 Z910 82)⟩,⟨(R u18 Z1083 18),(R Z1983 u55 55),Z3602,(R u18 Z1083 18)⟩⟩,⟨⟨Z276,(R u82 Z1323 82),Z2594,Z3877⟩,⟨(R u79 Z556 79),Z1481,Z2870,Z4063⟩,⟨Z960,Z1779,(R u63 Z3268 63),Z960⟩,⟨Z1140,(R Z2059 u112 112),Z3683,Z1140⟩⟩,⟨⟨Z333,Z1370,(R Z2673 u50 50),(R (R Z3909 u48 48) u112 112)⟩,⟨Z626,Z1513,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4113⟩,⟨(R u82 Z1000 82),(R u98 Z1828 98),Z3382,(R u82 Z1000 82)⟩,⟨Z1187,(R u98 Z2151 98),Z3763,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1227,Z2239,Z3823⟩,⟨(R u65 Z443 65),Z1413,Z2753,Z3955⟩,⟨(R u80 (R u79 Z804 79) 80),(R u63 Z1562 63),Z3113,Z4164⟩,⟨Z1057,(R u34 Z1924 34),Z3559,Z1057⟩⟩,⟨⟨(R Z193 u66 66),Z1273,(R u45 Z2339 45),Z3849⟩,⟨Z528,Z1441,(R u127 (R u119 Z2834 119) 127),Z4044⟩,⟨Z924,(R u98 Z1735 98),Z3221,Z924⟩,⟨(R u18 Z1095 18),Z2011,Z3616,(R u18 Z1095 18)⟩⟩,⟨⟨Z303,(R u82 Z1332 82),(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨Z568,(R (R Z1496 u95 95) u125 125),(R Z2880 u55 55),(R (R Z4070 u48 48) u112 112)⟩,⟨(R Z966 u81 81),Z1790,Z3317,(R Z966 u81 81)⟩,⟨(R Z1155 u55 55),(R u57 (R u45 Z2070 45) 57),Z3716,(R Z1155 u55 55)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1390 u95 95) u123 123),Z2690,Z3918⟩,⟨(R u45 Z638 45),Z1520,(R u57 Z2968 57),Z4120⟩,⟨(R u82 Z1011 82),(R u98 Z1840 98),Z3456,(R u82 Z1011 82)⟩,⟨Z1192,(R u98 Z2160 98),Z3787,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1236,Z2257,Z3829⟩,⟨(R u65 Z450 65),Z1424,Z2761,Z4018⟩,⟨(R u80 (R u79 Z809 79) 80),Z1606,(R (R Z3120 u123 123) u128 128),(R u80 (R u79 Z809 79) 80)⟩,⟨Z1069,(R u98 Z1942 98),Z3577,Z1069⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1286 u81 81) u121 121),(R (R Z2377 u109 109) u112 112),Z3860⟩,⟨(R u79 Z545 79),Z1452,(R u127 (R u119 Z2843 119) 127),Z4049⟩,⟨Z936,Z1746,(R (R Z3227 u125 125) u128 128),Z936⟩,⟨(R u82 Z1109 82),Z2030,Z3633,(R u82 Z1109 82)⟩⟩,⟨⟨Z310,Z1343,(R Z2644 u123 123),Z3886⟩,⟨(R u80 Z598 80),Z1501,(R u119 Z2888 119),Z4077⟩,⟨(R u18 Z971 18),(R Z1795 u97 97),Z3327,(R u18 Z971 18)⟩,⟨(R u119 Z1162 119),(R u57 (R u45 Z2083 45) 57),Z3722,(R u119 Z1162 119)⟩⟩,⟨⟨Z349,Z1395,(R Z2696 u114 114),Z3929⟩,⟨(R u79 Z656 79),Z1530,Z3004,(R (R Z4136 u48 48) u112 112)⟩,⟨Z1025,(R u45 Z1866 45),Z3495,Z1025⟩,⟨Z1201,(R Z2191 u59 59),Z3793,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1214,Z2205,Z3805⟩,⟨Z406,Z1401,Z2710,Z3938⟩,⟨Z691,Z1539,Z3085,Z4154⟩,⟨Z1039,(R (R Z1899 u97 97) u109 109),Z3524,Z1039⟩⟩,⟨⟨Z139,(R u57 Z1248 57),(R u45 Z2294 45),Z3837⟩,⟨(R Z511 u66 66),Z1429,Z2781,Z4028⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1631 u16 16),Z3192,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1076,Z1971,Z3594,Z1076⟩⟩,⟨⟨Z244,(R u18 Z1306 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3873⟩,⟨(R u79 Z551 79),(R Z1473 u61 61),(R u127 (R u119 Z2852 119) 127),Z4059⟩,⟨Z949,Z1766,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z949⟩,⟨Z1129,Z2047,Z3658,Z1129⟩⟩,⟨⟨Z330,(R Z1366 u59 59),Z2664,Z3903⟩,⟨Z618,Z1508,(R u57 Z2922 57),Z4109⟩,⟨(R u18 Z985 18),(R u34 Z1815 34),Z3337,(R u18 Z985 18)⟩,⟨(R Z1176 u95 95),(R u34 Z2125 34),Z3738,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1224,(R (R Z2222 u111 111) u123 123),Z3810⟩,⟨(R u1 Z424 1),Z1407,(R (R Z2726 u55 55) u61 61),Z3949⟩,⟨(R u80 (R u79 Z752 79) 80),Z1552,(R Z3096 u59 59),Z4160⟩,⟨(R Z1048 u17 17),(R u34 Z1911 34),Z3540,(R Z1048 u17 17)⟩⟩,⟨⟨Z173,Z1262,(R (R u45 Z2302 45) u61 61),Z3842⟩,⟨Z520,Z1438,Z2794,Z4035⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u80 Z1649 80),(R Z3199 u61 61),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1087 18),(R Z1984 u55 55),Z3613,(R u18 Z1087 18)⟩⟩,⟨⟨Z281,(R u82 Z1325 82),Z2597,Z3879⟩,⟨(R u79 Z557 79),Z1490,Z2871,Z4064⟩,⟨Z961,Z1780,(R u63 Z3269 63),Z961⟩,⟨(R Z1151 u55 55),(R Z2063 u112 112),Z3684,(R Z1151 u55 55)⟩⟩,⟨⟨(R u79 Z334 79),Z1381,Z2678,Z3912⟩,⟨(R u45 Z627 45),Z1515,(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u82 Z1007 82),(R u98 Z1836 98),Z3397,(R u82 Z1007 82)⟩,⟨Z1188,(R u98 Z2154 98),Z3765,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1228,Z2243,Z3826⟩,⟨(R u65 Z446 65),Z1414,Z2755,Z3956⟩,⟨(R u80 (R u79 Z805 79) 80),(R u63 Z1566 63),Z3117,Z4167⟩,⟨Z1058,(R u98 Z1932 98),Z3572,Z1058⟩⟩,⟨⟨(R u1 Z205 1),(R Z1282 u81 81),Z2348,Z3854⟩,⟨Z532,Z1444,(R u127 (R u119 Z2837 119) 127),Z4045⟩,⟨Z926,(R u98 Z1736 98),(R (R Z3224 u125 125) u128 128),Z926⟩,⟨(R u82 Z1103 82),Z2014,Z3619,(R u82 Z1103 82)⟩⟩,⟨⟨Z304,(R u82 Z1334 82),(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨Z573,(R (R Z1497 u95 95) u125 125),(R Z2881 u55 55),Z4073⟩,⟨(R Z967 u81 81),Z1791,Z3318,(R Z967 u81 81)⟩,⟨Z1156,(R u57 Z2074 57),Z3718,Z1156⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1392 u95 95) u123 123),Z2691,Z3923⟩,⟨(R u79 Z645 79),Z1525,(R u57 Z2972 57),Z4122⟩,⟨(R u82 Z1012 82),(R u98 Z1841 98),Z3488,(R u82 Z1012 82)⟩,⟨Z1197,(R u98 Z2161 98),Z3789,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u57 Z1239 57),Z2258,Z3830⟩,⟨(R u65 Z452 65),Z1425,Z2767,Z4019⟩,⟨(R u80 (R u79 Z811 79) 80),Z1617,(R Z3121 u123 123),(R u80 (R u79 Z811 79) 80)⟩,⟨(R Z1071 u81 81),(R u98 Z1943 98),Z3578,(R Z1071 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),Z1288,(R u63 (R u45 Z2394 45) 63),Z3861⟩,⟨Z546,Z1464,(R u127 (R u119 Z2846 119) 127),Z4050⟩,⟨Z937,Z1752,(R Z3229 u128 128),Z937⟩,⟨(R u82 Z1113 82),Z2040,Z3635,(R u82 Z1113 82)⟩⟩,⟨⟨Z316,Z1346,Z2647,Z3895⟩,⟨Z600,Z1502,(R u119 Z2889 119),Z4078⟩,⟨(R u18 Z972 18),(R Z1796 u97 97),Z3328,(R u18 Z972 18)⟩,⟨Z1167,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3724,Z1167⟩⟩,⟨⟨Z353,Z1397,(R Z2699 u114 114),(R (R Z3931 u48 48) u112 112)⟩,⟨(R u79 Z658 79),Z1533,(R (R Z3013 u114 114) u121 121),(R (R Z4137 u48 48) u112 112)⟩,⟨Z1027,(R u45 Z1867 45),Z3496,Z1027⟩,⟨Z1202,(R Z2193 u59 59),Z3799,Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
