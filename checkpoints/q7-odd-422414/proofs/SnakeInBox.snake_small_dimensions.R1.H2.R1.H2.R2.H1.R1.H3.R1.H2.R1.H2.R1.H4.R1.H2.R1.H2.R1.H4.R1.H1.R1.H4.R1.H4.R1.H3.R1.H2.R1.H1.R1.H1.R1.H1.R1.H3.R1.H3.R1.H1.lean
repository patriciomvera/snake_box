import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2076592 : Store4 := (node (node (node (node (node (lf 548871) (lf 100617327796375) (lf 108807456308923179341512744) (lf 16912449571)) (node (lf 7674638256168252850312) (lf 4722659250934311747632) (lf 134706483585203) (lf 16912449603)) (node (lf 6936696433977169445004) (lf 6241787981) (lf 139104664527069) (lf 6936696433977169445004)) (node (lf 12550758539) (lf 48934106505241) (lf 9664380944) (lf 12550758539))) (node (node (lf 9597689991) (lf 136901614297241) (lf 129758144512202) (lf 136351656640566)) (node (lf 116558434312338) (lf 614467) (lf 1117027414004498644) (lf 15435874390)) (node (lf 1318945) (lf 495439944778039310) (lf 974911) (lf 1318945)) (node (lf 15906349229) (lf 53332555817037) (lf 13087473688) (lf 15906349229))) (node (node (lf 10403045515) (lf 103366643761306) (lf 9298240007368016167084) (lf 12885450816)) (node (lf 48932092846103) (lf 1745101) (lf 66528306077785) (lf 1876064)) (node (lf 88521223381137) (lf 63228026216531) (lf 3350935) (lf 88521223381137)) (node (lf 11879686289) (lf 1859683) (lf 105563585773596) (lf 11879686289))) (node (node (lf 9731956875) (lf 139100906021021) (lf 4722875450107657584688) (lf 1597526)) (node (lf 10537361547) (lf 15638012103) (lf 8389615731) (lf 128658296356966)) (node (lf 10846928731713944436742) (lf 14832803989) (lf 3211625) (lf 10846928731713944436742)) (node (lf 133602945163411) (lf 4353927054535982596134) (lf 548899) (lf 133602945163411)))) (node (node (node (lf 1204359) (lf 100617260679318) (lf 132506789404873) (lf 12214362166)) (node (lf 10403094675) (lf 4722659249834531618848) (lf 134156727763122) (lf 786510)) (node (lf 8117414155484147122316) (lf 15906480331) (lf 139104597409980) (lf 8117414155484147122316)) (node (lf 8633913990596238000266) (lf 136903761928345) (lf 126453501706256) (lf 8633913990596238000266))) (node (node (lf 13355835527) (lf 136351858475160) (lf 1941613) (lf 13087752250)) (node (lf 47832446984211) (lf 1663171) (lf 8121147495) (lf 16643981398)) (node (lf 53328528777233) (lf 53331750412361) (lf 8658067569) (lf 53328528777233)) (node (lf 11879669903) (lf 68725987057749) (lf 10201333784) (lf 11879669903))) (node (node (lf 13624369291) (lf 68723839311931) (lf 7584211051) (lf 12885639232)) (node (lf 101715631349897) (lf 1630279) (lf 4722911483303528562776) (lf 16241279072)) (node (lf 319523) (lf 116562394103954) (lf 3326247) (lf 319523)) (node (lf 16174686353) (lf 8634112179769926238370) (lf 10469720092) (lf 16174686353))) (node (node (lf 1171595) (lf 139100905906333) (lf 132506789224625) (lf 1597536)) (node (lf 12550627475) (lf 14027399305) (lf 8255332459) (lf 138553901154406)) (node (lf 127005875298439) (lf 531473140380483654) (lf 3309941) (lf 127005875298439)) (node (lf 1089971177395601554) (lf 128108608643239) (lf 704547) (lf 1089971177395601554)))) (node (node (node (lf 1335435) (lf 35737953558553) (lf 1117020816129425608) (lf 12214550582)) (node (lf 12013723795) (lf 106115288670369) (lf 112434528969722038816768052) (lf 16107044942)) (node (lf 1319067) (lf 15906611405) (lf 1056891) (lf 1319067)) (node (lf 11879686315) (lf 136354006106264) (lf 136349106503696) (lf 11879686315))) (node (node (lf 7305658333200028598407) (lf 4501284810151336230938) (lf 132507057873069) (lf 12483035194)) (node (lf 10268893319) (lf 630851) (lf 7986896983) (lf 1876058)) (node (lf 53330676293657) (lf 62128917192781) (lf 8658034785) (lf 53330676293657)) (node (lf 11812552870) (lf 139103053652125) (lf 128653061865496) (lf 11812552870))) (node (node (lf 95117487743115) (lf 68723839311917) (lf 7449960527) (lf 128655746220096)) (node (lf 7969822190145161576596) (lf 98531217785703672605851654) (lf 136905641238745) (lf 15705350250)) (node (lf 1466531) (lf 14564368595) (lf 3195205) (lf 1466531)) (node (lf 132504104607889) (lf 860261) (lf 128653330300956) (lf 132504104607889))) (node (node (lf 88520417992841) (lf 1135011022429847708) (lf 132506722107568) (lf 15436636262)) (node (lf 3394471143134332141588) (lf 1663051) (lf 8255266875) (lf 138554169589866)) (node (lf 7046897705) (lf 1777753) (lf 85771570872336) (lf 7046897705)) (node (lf 1499191) (lf 127558852821158) (lf 1335392) (lf 1499191)))) (node (node (node (lf 873787397950750854) (lf 35737953443865) (lf 4501501009324950503466) (lf 126456051843126)) (node (lf 14161436819) (lf 106115489988768) (lf 136905641320661) (lf 737366)) (node (lf 1269911) (lf 61028331806795) (lf 1007735) (lf 1269911)) (node (lf 12685025453) (lf 549489738181591066) (lf 100065759117336) (lf 12685025453))) (node (node (lf 109961364447366) (lf 102816351084699) (lf 139104396091565) (lf 131953878499386)) (node (lf 12282159239) (lf 1745091) (lf 7986667575) (lf 16241279066)) (node (lf 12953329821) (lf 131955422757064) (lf 8657838145) (lf 12953329821)) (node (lf 1450033) (lf 576514084792107040) (lf 138548666662936) (lf 1450033))) (node (node (lf 918820095555379338) (lf 106115557187741) (lf 62129856716849) (lf 138551351017536)) (node (lf 1269787) (lf 5436416071) (lf 136905574121656) (lf 16643981413)) (node (lf 1876141) (lf 14832836821) (lf 3162439) (lf 1876141)) (node (lf 63225878470707) (lf 1941733) (lf 138548935098396) (lf 63225878470707))) (node (node (lf 6493974569610265067656) (lf 4228341815) (lf 4501537042520553046066) (lf 16107724912)) (node (lf 121506572230805) (lf 128656552321218) (lf 4722929499901061333084) (lf 136355683172466)) (node (lf 15772000427) (lf 53332287348809) (lf 105562780467216) (lf 15772000427)) (node (lf 4353710854812276670486) (lf 66528037642343) (lf 16107462768) (lf 4353710854812276670486))))) (node (node (node (node (lf 548875) (lf 101167352135846) (lf 108807751456828358694338600) (lf 16912769148)) (node (lf 7674638256168252833928) (lf 4722659250934311747616) (lf 133605898215603) (lf 16913031292)) (node (lf 8117288054694580748428) (lf 5436448781) (lf 139104664527037) (lf 8117288054694580748428)) (node (lf 15772115115) (lf 66526426882073) (lf 9664413712) (lf 15772115115))) (node (node (lf 11208302727) (lf 136902151184537) (lf 129758144512170) (lf 138550679928886)) (node (lf 116558702747794) (lf 680003) (lf 1135041812513980628) (lf 15704342614)) (node (lf 35736342732825) (lf 495439394686681102) (lf 909375) (lf 35736342732825)) (node (lf 15906218125) (lf 68725987057755) (lf 10201186328) (lf 15906218125))) (node (node (lf 11476787339) (lf 102816283967642) (lf 8855504637150434525356) (lf 13087801408)) (node (lf 48932092911641) (lf 1876173) (lf 66528306077753) (lf 15435874400)) (node (lf 106113677893785) (lf 50033618214931) (lf 3260709) (lf 106113677893785)) (node (lf 16174686381) (lf 63229100089443) (lf 13087506460) (lf 16174686381))) (node (node (lf 9731956871) (lf 106115557073053) (lf 4722875449008145956912) (lf 737347)) (node (lf 12550643867) (lf 13490512009) (lf 8389615723) (lf 131956831289446)) (node (lf 12282290311) (lf 16443416725) (lf 3309929) (lf 12282290311)) (node (lf 133603213598867) (lf 4353927054535982366758) (lf 1597603) (lf 133603213598867)))) (node (node (node (lf 1335431) (lf 1515577) (lf 136904835915977) (lf 13087719478)) (node (lf 12013707411) (lf 106115557171377) (lf 133605831098546) (lf 1876046)) (node (lf 8117414157133615890572) (lf 13758980237) (lf 139104597278908) (lf 8117414157133615890572)) (node (lf 1417261) (lf 136354006204616) (lf 128652524994576) (lf 1417261))) (node (node (lf 11208417415) (lf 136352328261784) (lf 68727060930667) (lf 12482887738)) (node (lf 47832446984199) (lf 1728707) (lf 8121147479) (lf 16912449622)) (node (lf 53330676293661) (lf 62128917192783) (lf 8658067553) (lf 53330676293661)) (node (lf 11879637135) (lf 68725987057741) (lf 10201374744) (lf 11879637135))) (node (node (lf 13624500363) (lf 68723570860061) (lf 7584211047) (lf 12885688384)) (node (lf 119309428007049) (lf 47834058006599) (lf 4722911483303528562744) (lf 16643981408)) (node (lf 811043) (lf 6241820755) (lf 3277117) (lf 811043)) (node (lf 106114751766673) (lf 8929260084949279064226) (lf 10469769244) (lf 106114751766673))) (node (node (lf 1171591) (lf 864795044787617948) (lf 132506990739664) (lf 827459)) (node (lf 12550627467) (lf 15638143177) (lf 8255332443) (lf 131957099724906)) (node (lf 1035927981061849222) (lf 531473140380483606) (lf 3187075) (lf 1035927981061849222)) (node (lf 1089973376418857106) (lf 128108608413863) (lf 1335382) (lf 1089973376418857106)))) (node (node (node (lf 1597579) (lf 66524816023607) (lf 1117024664621449416) (lf 12214599734)) (node (lf 14161207443) (lf 869298094524989600) (lf 112434676543674628493180980) (lf 16241279054)) (node (lf 10805764239) (lf 14832738445) (lf 1056887) (lf 10805764239)) (node (lf 12684992683) (lf 67626206978131) (lf 138548129792016) (lf 12684992683))) (node (node (lf 84122371432583) (lf 4501284809600976371738) (lf 139104127639725) (lf 15369453626)) (node (lf 12282175639) (lf 11953940565911115726914) (lf 7986896951) (lf 15435874394)) (node (lf 53330676293649) (lf 62128917192721) (lf 8658034753) (lf 53330676293649)) (node (lf 11812552846) (lf 121510263619740) (lf 131951596797976) (lf 11812552846))) (node (node (lf 95118293049483) (lf 68723839311901) (lf 7449927759) (lf 131954281152576)) (node (lf 7969822186296669536392) (lf 126457260597442) (lf 136905641238713) (lf 16108003440)) (node (lf 1859747) (lf 14832804051) (lf 3260741) (lf 1859747)) (node (lf 1080969475564863632) (lf 958565) (lf 131951865233436) (lf 1080969475564863632))) (node (node (lf 114908697059465) (lf 1135012671898615964) (lf 1085497268139327664) (lf 15704342595)) (node (lf 3394471143134332141580) (lf 50033081294923) (lf 8255135803) (lf 133057014022256)) (node (lf 1400875) (lf 53332287348821) (lf 10939924496) (lf 1400875)) (node (lf 4353710855362368127014) (lf 127558852591782) (lf 1876131) (lf 4353710855362368127014)))) (node (node (node (lf 1543626759) (lf 66524816023577) (lf 4501501008774590709802) (lf 128655075131446)) (node (lf 7748434236364146507923) (lf 106115221553312) (lf 139104664576213) (lf 786518)) (node (lf 1269903) (lf 61028331806791) (lf 1007727) (lf 1269903)) (node (lf 11879686285) (lf 549489187821797402) (lf 102264782405656) (lf 11879686285))) (node (node (lf 1138699) (lf 846779546229620890) (lf 132507057627309) (lf 133053390143546)) (node (lf 819738705199775878) (lf 1679561) (lf 2039929) (lf 16643981402)) (node (lf 10805780625) (lf 114912656949392) (lf 3162371) (lf 10805780625)) (node (lf 35737416572945) (lf 576514084792041504) (lf 10940022812) (lf 35737416572945))) (node (node (lf 918828891648401546) (lf 139101174472891) (lf 4722875450107926216784) (lf 639043)) (node (lf 50031738724379) (lf 5973352521) (lf 136905573990584) (lf 16644874360)) (node (lf 15302230178) (lf 16443449557) (lf 3162451) (lf 15302230178)) (node (lf 63225878437907) (lf 2007269) (lf 12215148598) (lf 63225878437907))) (node (node (lf 7674566190327676371080) (lf 1581121) (lf 4501537042520552914994) (lf 16241942642)) (node (lf 103914386186381) (lf 112163810721930) (lf 4722929499901061333052) (lf 138554706460786)) (node (lf 102815948431499) (lf 66526963769431) (lf 9664225296) (lf 102815948431499)) (node (lf 101717107957927) (lf 62129454243913) (lf 16241680498) (lf 101717107957927))))) (node (node (node (node (lf 9518817198302440800262) (lf 101167352135830) (lf 108807751488355205353373736) (lf 102266795671606)) (node (lf 5570224147) (lf 4722659250934311682080) (lf 134156727894226) (lf 704590)) (node (lf 8117414157133615939732) (lf 14027432139) (lf 139104664395965) (lf 8117414157133615939732)) (node (lf 15771984011) (lf 66526963769369) (lf 9664462864) (lf 15771984011))) (node (node (lf 10134610055) (lf 105565532897432) (lf 129758144315562) (lf 105565599039546)) (node (lf 1237015) (lf 811075) (lf 1135043461982748884) (lf 16107044950)) (node (lf 53328528777241) (lf 1712209) (lf 576527830432464958) (lf 53328528777241)) (node (lf 8707709976289488486540) (lf 53332555816989) (lf 10201251864) (lf 8707709976289488486540))) (node (node (lf 13624270987) (lf 1548349) (lf 9298226494919463764140) (lf 12885540928)) (node (lf 84122774184073) (lf 1876181) (lf 66528305946681) (lf 15704342624)) (node (lf 106113677893777) (lf 102158438020455122562727954) (lf 3309861) (lf 106113677893777)) (node (lf 12953460881) (lf 106994141370980030466244642) (lf 10469621788) (lf 12953460881))) (node (node (lf 9731956871) (lf 139101174472877) (lf 132507057856721) (lf 1597530)) (node (lf 102814874558611) (lf 14564335817) (lf 8389615707) (lf 133056342933606)) (node (lf 15503646887) (lf 48934106587159) (lf 3285391) (lf 15503646887)) (node (lf 837769598262853778) (lf 4353927053985891008550) (lf 639011) (lf 837769598262853778)))) (node (node (node (lf 1597575) (lf 35737953558581) (lf 136905372803273) (lf 12214452278)) (node (lf 14161191059) (lf 106115557171361) (lf 2007157) (lf 15435874382)) (node (lf 10805797015) (lf 14832771277) (lf 139104060407996) (lf 10805797015)) (node (lf 3288702989) (lf 119311240331416) (lf 131951059927056) (lf 3288702989))) (node (node (lf 13355901063) (lf 1531963) (lf 139104396091627) (lf 12482953274)) (node (lf 10268893331) (lf 1859779) (lf 8121147447) (lf 786522)) (node (lf 35736342700049) (lf 53331750412305) (lf 8658067521) (lf 35736342700049)) (node (lf 11476983951) (lf 68725987057693) (lf 15369175064) (lf 11476983951))) (node (node (lf 7453250302387237781643) (lf 35738221977629) (lf 7584211023) (lf 15369502784)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 4722911483303528431672) (lf 16912449632)) (node (lf 1368227) (lf 7852466261) (lf 3350935) (lf 1368227)) (node (lf 132504104607917) (lf 8929278099347788546210) (lf 15369207836) (lf 132504104607917))) (node (node (lf 1187857) (lf 1135012671898730668) (lf 132506990739632) (lf 1876163)) (node (lf 837755303000948874) (lf 14564270217) (lf 8255332411) (lf 133056611369066)) (node (lf 7046766631) (lf 531473140380385302) (lf 3219847) (lf 7046766631)) (node (lf 7852204085) (lf 127008828350631) (lf 1335386) (lf 7852204085)))) (node (node (node (lf 1335443) (lf 66524279136281) (lf 1925227) (lf 12214640694)) (node (lf 12013756563) (lf 106115490054320) (lf 112434676557187076642734132) (lf 16643981390)) (node (lf 1319063) (lf 15906480269) (lf 1056879) (lf 1319063)) (node (lf 11611234445) (lf 549489738181656650) (lf 85772107743256) (lf 11611234445))) (node (node (lf 110511187435657) (lf 103916399648939) (lf 130307900154029) (lf 126456320278586)) (node (lf 100615582834823) (lf 1646787) (lf 7986798679) (lf 15704342618)) (node (lf 10805813401) (lf 132505178579089) (lf 8657969249) (lf 10805813401)) (node (lf 11812520078) (lf 576514084792107088) (lf 133051108442136) (lf 11812520078))) (node (node (lf 95118293082253) (lf 95509714816837451367415836) (lf 1974385) (lf 133053792796736)) (node (lf 7969822190145161576584) (lf 109964519030918) (lf 136905641107641) (lf 16241279077)) (node (lf 10773348927599370633250) (lf 16443416787) (lf 3293509) (lf 10773348927599370633250)) (node (lf 1466419) (lf 1876195) (lf 133051376877596) (lf 1466419))) (node (node (lf 97317584773257) (lf 4362592315) (lf 1990771) (lf 15705071722)) (node (lf 121506840682651) (lf 58829979639883) (lf 2072701) (lf 136355548954736)) (node (lf 12550774955) (lf 66526426882133) (lf 100065222246416) (lf 12550774955)) (node (lf 4353710855362368126998) (lf 127008761233574) (lf 15436374118) (lf 4353710855362368126998)))) (node (node (node (lf 2617434119) (lf 106115288719513) (lf 130307900334283) (lf 131953610063926)) (node (lf 86321931657363) (lf 1597507) (lf 139104933028053) (lf 827478)) (node (lf 1237135) (lf 495439944778072134) (lf 1007679) (lf 1237135)) (node (lf 15906250925) (lf 1810525) (lf 105563317338136) (lf 15906250925))) (node (node (lf 5033287691) (lf 103366643826858) (lf 139104127393965) (lf 136351925076026)) (node (lf 1253401) (lf 1745097) (lf 66528440393785) (lf 16912449626)) (node (lf 12953329817) (lf 1728595) (lf 3187075) (lf 12953329817)) (node (lf 62126769446929) (lf 576514084523606048) (lf 100066027552796) (lf 62126769446929))) (node (node (lf 1171471) (lf 103916399599773) (lf 4722875450107926216752) (lf 1597518)) (node (lf 50031738707987) (lf 14027399367) (lf 1121530463204868280) (lf 16912449637)) (node (lf 1368103) (lf 14564368533) (lf 3318163) (lf 1368103)) (node (lf 102816619585683) (lf 1892455) (lf 12483584058) (lf 102816619585683))) (node (node (lf 7674638247921714299016) (lf 35738222010417) (lf 4501537041969656250418) (lf 16643981379)) (node (lf 121506572230797) (lf 1679437) (lf 4722929499901061201980) (lf 138555109113976)) (node (lf 129205167038635) (lf 53332287348761) (lf 13087408144) (lf 129205167038635)) (node (lf 101717107957911) (lf 62129454243881) (lf 16643981347) (lf 101717107957911))))) (node (node (node (node (lf 1138823) (lf 101167352037526) (lf 136905372803303) (lf 105565330604086)) (node (lf 10134659219) (lf 4722659250934043246624) (lf 134156727894194) (lf 737358)) (node (lf 8117414157133615939724) (lf 14832738507) (lf 139104597410012) (lf 8117414157133615939724)) (node (lf 129205167022219) (lf 136903762026649) (lf 15369109520) (lf 129205167022219))) (node (node (lf 11208351879) (lf 136352328261814) (lf 129207784521898) (lf 12482797626)) (node (lf 47832447000599) (lf 1630403) (lf 8121147507) (lf 16241279062)) (node (lf 35736342732817) (lf 53331750412365) (lf 8658067577) (lf 35736342732817)) (node (lf 11879669927) (lf 68725718605853) (lf 10201284632) (lf 11879669927))) (node (node (lf 11476885643) (lf 35738222026781) (lf 9298240007367613317292) (lf 12885606464)) (node (lf 101715094446217) (lf 1026937276964864194) (lf 66527500640313) (lf 16107044960)) (node (lf 106113677861009) (lf 133055135768770) (lf 3326245) (lf 106113677861009)) (node (lf 16174817457) (lf 133606435250403) (lf 10469687324) (lf 16174817457))) (node (node (lf 1187983) (lf 139101174472861) (lf 132507057856689) (lf 786499)) (node (lf 102814874558603) (lf 15638077641) (lf 8389615675) (lf 136354877866086)) (node (lf 15503515783) (lf 65426915254343) (lf 3277173) (lf 15503515783)) (node (lf 1089973376620322978) (lf 128108608643271) (lf 1335374) (lf 1089973376620322978)))) (node (node (node (lf 1204363) (lf 35737953558569) (lf 1080992019110461640) (lf 12214517814)) (node (lf 10403111059) (lf 106115557105825) (lf 68727597867123) (lf 15704342606)) (node (lf 10805797007) (lf 15906513101) (lf 1139544861982818492) (lf 10805797007)) (node (lf 7315365933) (lf 136354006204568) (lf 133050571571216) (lf 7315365933))) (node (node (lf 13356032135) (lf 4501284810151336230954) (lf 132507057873101) (lf 12482986042)) (node (lf 100615582834835) (lf 598083) (lf 7986896999) (lf 827482)) (node (lf 53328528744465) (lf 62127843434513) (lf 8658034801) (lf 53328528744465)) (node (lf 96768433111182) (lf 139103053717661) (lf 126454038577176) (lf 96768433111182))) (node (node (lf 86321394720907) (lf 68723839311925) (lf 7449960551) (lf 126456722931776)) (node (lf 7969714099905612644488) (lf 47834057990151) (lf 4722911483302723125304) (lf 15436914790)) (node (lf 1400995) (lf 5973385237) (lf 3178821) (lf 1400995)) (node (lf 132503030833297) (lf 827491) (lf 126454307012636) (lf 132503030833297))) (node (node (lf 88520417992845) (lf 1135012671898730652) (lf 132506990543024) (lf 15435874371)) (node (lf 1286173) (lf 15638012041) (lf 8255266907) (lf 136355146301546)) (node (lf 7046832169) (lf 531472590289027094) (lf 83572547584016) (lf 7046832169)) (node (lf 7852236853) (lf 127558852821190) (lf 786467) (lf 7852236853)))) (node (node (node (lf 1597587) (lf 35737953542169) (lf 4501501009324950700106) (lf 15369420854)) (node (lf 14161240211) (lf 106115490054304) (lf 139104933028083) (lf 16912449614)) (node (lf 1319055) (lf 44535523139655) (lf 1056831) (lf 1319055)) (node (lf 15906218155) (lf 549489738181656602) (lf 10939990040) (lf 15906218155))) (node (node (lf 109960827576454) (lf 103916399583387) (lf 139104396091597) (lf 128655343566906)) (node (lf 12282159251) (lf 1679555) (lf 7986798647) (lf 16107044954)) (node (lf 10805813393) (lf 132505178546321) (lf 8657969217) (lf 10805813393)) (node (lf 11409866894) (lf 436899747296051232) (lf 136349643374616) (lf 11409866894))) (node (node (lf 112710479126669) (lf 106115557187757) (lf 62129856946225) (lf 136352327729216)) (node (lf 7969822190145161560200) (lf 1646665) (lf 136905574121688) (lf 16242221170)) (node (lf 1417379) (lf 14295916693) (lf 3342661) (lf 1417379)) (node (lf 63225878454323) (lf 1908965) (lf 136349911810076) (lf 63225878454323))) (node (node (lf 114909770817673) (lf 4362592311) (lf 4501537042520553046098) (lf 16107044931)) (node (lf 86322065875085) (lf 50033081278475) (lf 68727732084797) (lf 138554572243056)) (node (lf 11611234443) (lf 48934106603545) (lf 102264245534736) (lf 11611234443)) (node (lf 4353710855362368028694) (lf 1908841) (lf 15704809578) (lf 4353710855362368028694)))) (node (node (node (lf 4764917767) (lf 136902151184567) (lf 130307900334251) (lf 133053121708086)) (node (lf 117108525703317) (lf 581699) (lf 1135043461982863588) (lf 1876054)) (node (lf 87971266216078) (lf 495439944778072078) (lf 974959) (lf 87971266216078)) (node (lf 12684992653) (lf 53332555817045) (lf 10201096216) (lf 12684992653))) (node (node (lf 11476770955) (lf 103366643826842) (lf 9298240007368016167116) (lf 138550948364346)) (node (lf 48930482233367) (lf 1876169) (lf 66528440164409) (lf 827488)) (node (lf 12953329809) (lf 50033618231379) (lf 3326211) (lf 12953329809)) (node (lf 12953460909) (lf 4722803382616941264928) (lf 102265050841116) (lf 12953460909))) (node (node (lf 9731956875) (lf 139100906021037) (lf 4722875450107926020144) (lf 704579)) (node (lf 10537361555) (lf 14564270279) (lf 136904768684216) (lf 16913309820)) (node (lf 56628540153895) (lf 16443482325) (lf 3309923) (lf 56628540153895)) (node (lf 133603213631667) (lf 4353927054535982596166) (lf 12886237248) (lf 133603213631667))) (node (node (lf 7674638256168252850316) (lf 35738222010401) (lf 134706483716275) (lf 16644595832)) (node (lf 121506840682637) (lf 6241755211) (lf 4722929499900524331068) (lf 121506840682637)) (node (lf 129204227498123) (lf 66526426882121) (lf 9664315408) (lf 129204227498123)) (node (lf 101717107859607) (lf 66527500754985) (lf 16644333688) (lf 101717107859607))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfe195844d0639 0x1c06225844d0d19 0xf7a381c2e5058d 0xfe436547058952) (w 0x1c1436547078d86 0xf1c1f747098d86 0xfe425484c88e17 0x1c3e27985248e1b)) (q (w 0x1c4613b821303e5 0x1c4e15482ad0841 0x1c2238ac1330779 0x1c2636187070896) (w 0x81a38bc183036d 0x8f238cc0b502c6 0xe942e9471b83be 0x91c2e9471d8d6e))) (q (q (w 0x1c8609783bc8e3f 0x13c431747238666 0x9dc302472589de 0x12ac350472784ea) (w 0x12d435447298952 0x1882395c7290dce 0x183a396c4ab0972 0x1cbe39686a9095a)) (q (w 0x1182398c37b0779 0x131e14383bd098e 0x1cce0a881e30031 0xe239ac2490501) (w 0xfe426747378046 0x6cc02284248e73 0x5e40e184310e77 0x64c0cb85088e7b)))) (q (q (q (w 0x1d0612482828e7f 0xfc23a1c42d08d5 0x193c203874582ca 0x1d1e32b86530c0e) (w 0x18fa3a4c4970911 0x18923a5c65904b2 0x1d2e3a5826704c2 0x1d3633085eb0031)) (q (w 0x176c3a7c0690031 0x1a0c3a747518c16 0x9d4142474f8c06 0x18bc272863e8ea7) (w 0x18c413086cc8eab 0x189429c86308eaf 0x1d6e29686cc8eb3 0x17b633285ed0031))) (q (q (w 0x1a0e30186830031 0x177e32185df0031 0x17c62f886690031 0x1d7631485dd0031) (w 0xa5c14d819904e1 0xacc2a085568ebf 0x67414c47618a8e 0x6c23b1c2650a1a)) (q (w 0x17cc00c476582ca 0x1d9e0ea82308be7 0x1da61ec83db0a0d 0x1dae32384b90c0d) (w 0x1db630585db0031 0x9943b7c1bf0531 0x183c10986a88ee3 0x12e431147738c8e))))) (q (q (q (q (w 0x1dde0b282088eeb 0x184c307837b0c41 0x192c10986ca8ef3 0x12ac365477b8c26) (w 0x884102477d8d36 0x185c2ed815a8eff 0x56a3c1c1990f03 0x56a2f5c69f0bd6)) (q (w 0x1b7c3018785837e 0x176c12b815a8f0f 0x1e122edc6050c2e 0x13f23c2c5dd0c66) (w 0x153c159478989c2 0x53c0a8823c8f17 0xf641ed85088f1b 0x1e363c6815b0f1f))) (q (q (w 0x180e36f860302b5 0x18fc0ad82650531 0x17762ee86330f0a 0x15060aa85410a8d) (w 0x642a3c041036d 0x90411e809503f6 0x125c26d479182ea 0xa540c8823c8f27)) (q (w 0xf6c0ad479584ae 0x121a3cbc14d09b6 0x1e6e1ea879987b6 0xa5a3cec25b047d) (w 0x6042f8479f84b6 0x5340a882088f43 0x3ac07485ec8f47 0x1e9e0c181b08f4b)))) (q (q (q (w 0x1ea632282770c19 0x184a3d5c1830849 0x19523d6c64b04ee 0x195a3d7c657094e) (w 0x1b2a3d8c607095a 0xa523d9c613095a 0x125c24347b5838e 0x1ee61e384228f6f)) (q (w 0x1bda3ddc3c70915 0xe5a3dec6e9080e 0x125c26b47bf8682 0x1a9420386a08f83) (w 0x14ac29386ca8f87 0x14bc29a86ca8f8b 0x1f2621b846e8f8f 0x1f2e32585310cad))) (q (q (w 0x1f2c29c85330d95 0x1f360e682988f97 0x13cc35a47cf84ca 0x19e2392c7250c6e) (w 0xfca3e8c6710896 0x5940db47d382ca 0x1b941a086b28fab 0x92412385d88faf)) (q (w 0xa9c15683f48fb3 0x6042a382408fb7 0x1e8e3d180188a8f 0x1f7634284530d41) (w 0x179e32e85e70031 0x1f7e1ea83db0909 0x11bc23682e70821 0x12d425786a68fc3)))))) (q (q (q (q (q (w 0x1b1c29886f48fc7 0xf6c26c47c78f8e 0xb141c547e587ae 0x77410247e7857e) (w 0xb9417584708fd3 0x12421283cc8fd7 0xe9c35647ed8026 0x10923f7c5cb0d9a)) (q (w 0xa0a3f8c1930342 0xe1426647f384a6 0x11161ec84448feb 0x132a3fbc56b0a75) (w 0xd7405147f987ee 0x34417680368ff7 0x14ec00242ed819a 0x10ac27f453b8a7a))) (q (q (w 0x1ff60c881888a7b 0x7da3ffc1b90509 0x6e4143480182ba 0x84410985b69007) (w 0x201e10a84cc900b 0xf2e0a983d50795 0x20260238049084d 0x11b423782e70675)) (q (w 0x10c02284269017 0x203e1098286901b 0xa0a408c42d0845 0x7640f94813848e) (w 0x1234122850a902b 0xfe41998460902f 0x206e21685069033 0x20760c981990365)))) (q (q (q (w 0xa121dfc333077d 0xd7c286481f848a 0x156e2b5855a9043 0x1a5a411c0a703e9) (w 0x85432b4825891e 0x20a605281f8904f 0x1702415c42b08bd 0xfe4265482d8496)) (q (w 0x20c61ac82c6905f 0x9aa419c41108d5 0x75410448358332 0x20e61a982c6906f) (w 0x11ea41dc4a309ad 0xfdc26f483d83b2 0x21061fc845c907f 0x1182421c40f09ad))) (q (q (w 0x6140db48458372 0x16842cb8018908f 0x143fb854e8b2f 0x1414252454f8566) (w 0x212611482968fef 0x212e26b83db1075 0x1182426c1df0411 0x77c121484f87f2)) (q (w 0x214e12b824090a3 0x141a3b0c76102a9 0x125c283485586b6 0x1a6406d85c690af) (w 0xf261ea83c890b3 0x216e29585390cb1 0xef242ec2df05a9 0xd7c242485f8666))))) (q (q (q (q (w 0x218e123875290c3 0x1444432c37d0771 0x21a60ef848a90cf 0x1492435c4a70a49) (w 0x13cc3df486d8a56 0xbcc17b854e90df 0x1fce29687f285ef 0x183a438c5330505)) (q (w 0xc7a439c6110682 0x105a43ac44d0656 0x21de27184490856 0x153a43cc40708e1) (w 0x106a2a7c343067e 0x5dc0ad487b85ea 0xef243ec1670032 0xe14267487f865a))) (q (q (w 0xe8c1cc488187f2 0x77c243488389ca 0x221e195845a910b 0x47a444c0a706d9) (w 0x223602f888b8276 0xc7a447c0a506d9 0xe941dc4891865a 0x22560c388509127)) (q (w 0x47a44bc3a30771 0xa5a44cc05f027e 0xb341b6489b84ce 0x227e1d683b8913b) (w 0x14922abc5570565 0xfe438248a189ce 0x229609882829147 0xc941dd48a78492)))) (q (q (q (w 0x22ae27285249153 0xc72456c3a30769 0x36c11848af859a 0x88426d48b18496) (w 0x22d610584ca9167 0x201a45bc12b0771 0xcec23848078706 0x22ee1d383989173)) (q (w 0xda2443c535110d 0xcac1da48bd859a 0xfc401782d4917f 0x101c26b402f87de) (w 0x230e1d183949183 0x1092462c3a30775 0x155415948c785e2 0x232625284848aab))) (q (q (w 0xfe4254852f0991 0x233619a846e9197 0xf7c1f2816d0809 0x101616683de82db) (w 0x233e27980db0731 0xee2468c173045d 0x12c17d48d38252 0x8fa46ac4230842)) (q (w 0x11b246bc0e304b2 0x101c23548d987ee 0xf2e15683ca91b7 0xf2246ec08b0145) (w 0x5440f543c982a6 0xd26155834883d7 0x128a250c3db0941 0x54c1e644a387b6))))))) (q (q (q (q (q (q (w 0xb4e15382d2879b 0x7a216ac2a705a9 0x53c0c441e982a2 0xbee15482fa8313) (w 0x5aa1a3c2ab068d 0xf6c24f416b829a 0x79e0a881e6893f 0x12920f2c15103c9)) (q (w 0xf6422144a587b6 0xbe615482f88887 0x104a46fc3d7081d 0xf64223441387ae) (w 0x10fe1ec843e888f 0x1042220c3d90881 0x53c3fe441187ae 0x2176153885c8ffb))) (q (q (w 0x10023fbc35f0fed 0xf4c249440187a2 0x100e1e884028927 0x124224ac3d30929) (w 0x5240b0449187a6 0xd16151834482c3 0xf12168c29f05a1 0x8742ed414b8296)) (q (w 0x176e0348846878b 0x1cd2391c5350e45 0x14d442f473584ea 0x1c36299870c908f) (w 0x21f242fc4e510d9 0x54c3f6487d829e 0xbde15082f68fdb 0xee2470c4e50729)))) (q (q (q (w 0xa8c2a748e38a72 0x239629a845a8a9f 0x22023c8c1570f21 0xdf444448818a62) (w 0x23a625c852491cf 0x131a453c275114d 0x14d41df44c78a66 0x1629f8004877f)) (q (w 0x55229fc54302a9 0x154415941558a8a 0xace2a982b28a87 0x150a2a2c56b0ab1) (w 0x159429f45438ada 0xace2b282b28a7f 0x15222a8c55d0aa9 0x153400245498a9a))) (q (q (w 0x5360a68018800b 0x620a9c1530031 0x54400c414f829e 0x55e0ab801882a3) (w 0x622a6c5f50031 0x17e400c45538bf6 0x15662dd80188aab 0x622aec5ff0031)) (q (w 0x15cc00c45658bee 0x2e005815a8033 0x56a008c01102b5 0x178c0ad4015802a) (w 0xf3c152814a82b7 0x15ae33685f28297 0xf322b6c2ad0791 0xf6c3fb43cd87aa))))) (q (q (q (q (w 0x54e15681528ae7 0x15320adc66d02b5 0x19ec2a9454d8ce2 0x155633c85548aa7) (w 0x15722acc5c30ab1 0x19d42b2455d8cfe 0x662be80188acb 0x1c422bec52d0e69)) (q (w 0x96c3c645bb895a 0x17ce02387ec8bc7 0x22022fac52b112d 0x12e447345f78952) (w 0xdfc1ba85508bf3 0x113c17a88ae8bf7 0x19b604c84868bff 0x1c46008800b02a1))) (q (q (w 0x19b6242866d0691 0xe5239ac4ef0a49 0xc44237478d85ea 0x1d8616d87608fdb) (w 0xe6a3fbc2490ea5 0x29c1b5488185ea 0x21861a98860915f 0xd5624383550915)) (q (w 0x1cd2473c2f510ed 0x1144292473588a2 0x23b610d828291d7 0x1502477c0e3047d) (w 0x1264460425184a2 0x2e405b815291e3 0x23d6131829891e7 0x122247bc80308dd)))) (q (q (q (w 0x2407648f9867a 0x23f6197831e91f7 0x23fe0f080b70409 0x1ffc2384901843e) (w 0xbd44704903880e 0x13fc214846e91c3 0x241e06d8396920b 0x1492484c0270299)) (q (w 0xb2c17b490b889a 0xa0c40b84cc8597 0x24361a088bc902f 0x243e22882f50639) (w 0x82c26188450535 0xa62261c4c9099e 0xba422c1cd04ae 0x10c42364911880e))) (q (q (w 0x245624684da9227 0x141a48bc4eb0729 0xc1c21049198942 0x247609588e29237) (w 0x14941ca83190769 0x5c60b88400923f 0x10061d783b1058d 0xa6242ac35910a9)) (q (w 0xb74235492183a2 0xb9c236492385c2 0x6e43a9492588de 0x133c0f684928ea7) (w 0x4841de41ed8992 0xc0417f831c8927 0xf400d800485ff 0xd12002c321063a)))))) (q (q (q (q (q (w 0x6e1b4836d010a 0x158426481710999 0xb841f8403d8a86 0xcac1de408587ea) (w 0xc0612d824082e3 0x90a1a2c20b0505 0xbac3a1454383d2 0xbc437f456185ca)) (q (w 0x24a60738240924f 0x22223b3c0d90ecd 0x131427e492b859a 0x10840be8446898b) (w 0x5f4120492d884e 0xf2a498c257125f 0x10b43a188d50812 0x24d60ef82029267))) (q (q (w 0x35406b80870145 0xc7e17a831e810f 0x100a49bc3ad0775 0x22a4481416f82de) (w 0x240e19583ba8807 0x82249cc21f0529 0x24ee05c816903d6 0xba49ec40d058d)) (q (w 0xb1a49fc3ef05be 0xa6a4a0c389070e 0xc3438149438446 0x103441d470386b2) (w 0x1fc4286483b857a 0xd2c2ab49458866 0x10cc12f850c8697 0x90404a81e8928f)))) (q (q (q (w 0x7741044949847a 0x10cc134850c9297 0x253e09983ba929b 0x14321f3c3e70841) (w 0x2a417b443d887a 0x2436257890c85ef 0x25460ef817d0479 0x2396195842b11c9)) (q (w 0x142a4a9c2490805 0x77c11f49558342 0x256602a807892af 0xa524adc4390a11) (w 0xd041b4495d84ae 0xaf424e884292bf 0x258621985089087 0xeea4b1c37d115d))) (q (q (w 0xb424b2c3330252 0x7e1b58369003e 0x10b42b088550715 0x1e26247878885a3) (w 0xf824b3c2bd0765 0x8f20afc3ff02be 0x15a424843ff84b6 0xc1c41844918aa2)) (q (w 0x7bc1a684909063 0xb1a1a6c4ff09f2 0x1246216856110aa 0x158615d82c10715) (w 0xa6242ac2eb0715 0x25a60e6846f0342 0x8124b5c1390531 0x78c121496d8166))))) (q (q (q (q (w 0x20e6183883892df 0x11f24b8c2c906d9 0x123423d497383aa 0x15442b481ec92eb) (w 0x15a61a0836a83db 0x8fa4bbc72b0a49 0x12c44af49798e66 0x25f628084d692f7)) (q (w 0x25fe283870309ad 0x21ba4c0c3a50731 0x1344235486f81b6 0x142221bc4370a0e) (w 0xd6c2514983833a 0x81c05b81ea930b 0xeb427e49878406 0x262e1e083e09313))) (q (q (w 0xee24c6c5170f11 0x24c0a6498f8a2e 0x59c1e449918056 0x16f21e4c183036a) (w 0xe8c1d2862304c2 0x186c228860c9327 0x265e0c08240932b 0x238a4ccc0df0ed9)) (q (w 0x86c31048e3875a 0x267609485bc9337 0x90a4cfc3a50775 0xef430949a18306) (w 0x26961c285f49347 0x20aa4d3c3a30c21 0x3844cc482b8892 0x26a61be83bc9333)))) (q (q (q (w 0x18124d5c1870485 0x138c29e49ad89ce 0x24761d2891c8a7b 0x1db23e4c3350f91) (w 0x26be30b80150022 0xed44d8c32d0ae9 0x14541b887eb0392 0x26ce226861d0c26)) (q (w 0x181c2ba813110fd 0x184c3f581c70392 0x185c30589410b32 0x187415d851506e2) (w 0xea401e49b5889a 0x114c28f85150756 0x18543048613089a 0x123c4d982d706e2))) (q (q (w 0x1d0c31189b50c42 0x187c172844d0c3a 0x1864228861b0e16 0x183417582df08a6) (w 0xb5e0e381b0807b 0xe8c439891f0c19 0x147c28d85230a2a 0x184430f83710c26)) (q (w 0xf2c48d881a8757 0x1244168840709a2 0xeac3118743085a 0xb464ca86170c16) (w 0x12121d5c4530c19 0x1862248c35b06a2 0x69c3dc43ab8756 0x1244163842f08de)))))))) (q (q (q (q (q (q (q (w 0xb441d583c707ea 0x265401e86170c16 0x1874226860c85a3 0x1940da42d185a2) (w 0x134628a88ac8757 0x18561f981a708d9 0x109430a84070715 0xf4160830f060a)) (q (w 0x1874229861905a2 0x269c1da4615889a 0x184c31183250a2a 0xb4438183711036) (w 0xb1c1ad844d0c3a 0x182c30b803d0c2a 0x18560e481b285a3 0x1832385c1830481))) (q (q (w 0xf1c24842d185a2 0xfa423481b48e87 0x247e0e181b288d3 0xd22168c2d11329) (w 0x1ff40db49a786a2 0x7240da47fd836a 0x1c5619687149367 0x71c0e486070aea)) (q (w 0x14541b88471136b 0x26de306844d0c3a 0x19c0da83ed005d 0x182c4db833b0392) (w 0x114c30c82d1007a 0xf6306844d0c3a 0xfac0da802910b9 0x14541b8803d136a)))) (q (q (q (w 0x1874229861905a2 0x11ba01ec60d089a 0x186c226861d085e 0x187428a89b508a2) (w 0xf9c23643eb889a 0xb441f58305136a 0x113430e803d085e 0x114430d84530c32)) (q (w 0x184c1b885150c1a 0x3ac074876c807b 0x108c18482fa85a3 0xaf41c843e7884e) (w 0x72c47a438f871e 0xfae0f1823e8723 0xa6a47ac2630f01 0x25411e49b5827e))) (q (q (w 0x66423749b78482 0x183403389b09373 0x26ee25885689363 0x40c082819f00b5) (w 0x18741978574937b 0x270617a8398937f 0x270e14c82650f01 0x11824e2c3c10835)) (q (w 0x27261fc89c7837a 0x6ca400c80107e9 0x70c3f049cb832e 0x273e182833a939b) (w 0x9ca4e8c2110505 0x2440a849d38332 0x275e0f2848a93ab 0x150a4ecc3c307c9))))) (q (q (q (q (w 0x59410349db8302 0x53c0a681b693bb 0x27860cb846c93bf 0x218a4f1c1310b4d) (w 0xbac1f94863824e 0x279e199858093cb 0xeca4f4c773050d 0x27ae28585090622)) (q (w 0x117626f83f708b9 0xf824f6c7e50db5 0xf0c1f049ef87ee 0x141628284a293e3) (w 0x27ce013802907e9 0x1d324fac46f0c71 0x27524fbc0b9016e 0x27e610382030172))) (q (q (w 0xfc24fdc56d090d 0x57441b49fd880e 0x6dc11c8208906f 0x28061e1847893ff) (w 0x19b2501c40d08d5 0x281e2488a05892e 0x2826219825f0a11 0x135c0f283d70e22)) (q (w 0x12141558099140e 0x109a503c497090e 0x271a184c4230612 0x271e2268537065e) (w 0x282e32588870c89 0x1182506c2cd0641 0x17d43244a0f865e 0x284e29a81709423)))) (q (q (q (w 0x258a50ac2530b95 0x124433649638972 0x221e2268886942f 0x1a6250cc4310845) (w 0xbea50dc6110972 0x68421382410092 0x28760be83090846 0x121c04c81e50e22)) (q (w 0x285c26b83d70556 0x14744c04a17890a 0x4400585529303 0x6fc0054a1f8dae) (w 0x288e0df87109443 0x18cc008800b0eb9 0x4400585ec944b 0x1d4413c875c944f))) (q (q (w 0x9e43084a2980d2 0xcbc4fa4a2b8c5e 0x5340d849f5864a 0x56c008800b029e) (w 0x28be03481b2945b 0x8dc0d94a318302 0x1ac0588299023e 0x15ac5164a33827a)) (q (w 0x21d2519ca331462 0x1ac436886d305ea 0x17446a846d0d16 0x4f405680e9023e) (w 0xb0c1eb83d90d82 0x56c519801507aa 0x28d628b83ba9467 0x6cc0d880411211)))))) (q (q (q (q (q (w 0x95c09e82989213 0x1ee430d4a339466 0x36c4c0861f05ea 0x6c4515816b131a) (w 0xeb431080090c1a 0x1ac3a84a378c26 0x64c1228a37103a 0x16f44e186230342)) (q (w 0xa641e2878111ea 0x8741118a33027a 0x4a44fa83ba878b 0x6cc033862b0aee) (w 0x64c0d085bf075a 0x4f414c851704c6 0x27d600a8a249387 0x18cc31885dd1386))) (q (q (w 0x28cc09e83c504f2 0x9e40df8780878b 0x6a44db45dd843a 0x270e05680e9023e) (w 0xf541ed82c50cd9 0x8fc38881e91467 0x28e64e18a3782b6 0x3ac0a781510479)) (q (w 0x28f617a89809477 0x2354360868b0da2 0xb0c1ec86b10b9a 0x38c51d8a2107aa) (w 0x56c4e18a3901b2 0xa2c148821d037e 0xf161e285dd0f0a 0x24222eec0eb0481)))) (q (q (q (w 0x26dc484478582ee 0x270e00a8a2c91ab 0x5d446ac8d50481 0x28e60cc8790945b) (w 0x20aa51dc34108f5 0xd7c2504a3f865e 0x177a520c50d0a12 0x6040058a43802a)) (q (w 0x20ba522c64d02ea 0x290a417c5210a2e 0x290e326800b0022 0x2d60b180b50411) (w 0x194a51fc517147d 0x1292417c7e1105e 0x177a523c48706aa 0x64c0d84a4980d6))) (q (q (w 0x20ba525ca430332 0x195c327864d091e 0x195452181a10332 0x82c52581fb148e) (w 0xf1420a856d09ea 0x292e1878444905f 0x121a526c46d08e2 0x20bc1134a4f846a)) (q (w 0x1ac40e482f878a 0x29440b581b094a3 0x88452181930332 0x194a417c3c5105e) (w 0x70c3d48579147e 0x29140d881b90382 0x181c13c86251486 0x192c51e864494a7))))) (q (q (q (q (w 0x294e1e28a5294ab 0x78432a848f1401 0x193c290851d03aa 0xf1452982210cae) (w 0x280652980b30412 0x11da524c0691491 0x1ac0a74a578682 0x6c40da817714b3)) (q (w 0x6440da4a5b8386 0x192a52eca49036e 0xeea52fc64706f6 0xfe45054a61865a) (w 0x280452d86530856 0x294c1108a430cae 0xf1432786430a46 0x13d40fd8a469403))) (q (q (w 0xf1424786550976 0x10542b683c5044e 0x1332500c4bb1402 0x148428b8a0b94be) (w 0xf92529c3c50416 0x298e2918521059a 0x192c532c0db1479 0x294a533c1350b82)) (q (w 0xdec3234a019402 0x192452a85c094a7 0x291412080d901c6 0x88430382790c4a) (w 0xf144178a010cae 0x3a407585de905f 0x19c44885789403 0x2804120881d00ba)))) (q (q (q (w 0x59c13c8625148a 0x148c11086071486 0x64c11f4891878a 0x5941134a558486) (w 0x192417a8891078a 0x20bc1e2864b0c8a 0x9e45008624905f 0x29a60b2860702ce)) (q (w 0x148c535c32d063d 0x8240f083cc94db 0x9e43038a4907ea 0x29843224a6f8c86) (w 0x17042bc864b075a 0x29c609081350276 0xb52539c3c50a2e 0x29b43244a75810a))) (q (q (w 0x19c2bc864b14ef 0x29e61e2864500ba 0x6dc13c81810c49 0x2c405686070bbe) (w 0xbd44414a7b8166 0x36432586450c92 0x29cc53c8a7b023e 0x22b2417c3c5105e)) (q (w 0x297c3258649065a 0x19c2bc86450a2e 0xb343234883878a 0x22440b54a738c9e) (w 0x6643f881b105e2 0x5e431289b70c96 0x8843038a4304f2 0x292432288830cae))))))) (q (q (q (q (q (q (w 0xf14417865100d6 0x207412086249107 0x181c521827902f2 0xfc2448c3c50442) (w 0x29c408f4a79878e 0x220e1e285171106 0x6dc538c1791485 0xfe44c54a7b878a)) (q (w 0x70c0ce86530846 0x148c2908a431317 0x193c0ae882f0ca2 0x69c1e2888314d2) (w 0x29c253ec3c50cae 0xb343224a7f878a 0x1702541c6471503 0x38c17886491176))) (q (q (w 0x9e40ce8625084a 0x29f411086071486 0x6cc44180d90a3a 0x20bc3288a7b14fe) (w 0x220e441811b078a 0x2804448c891044d 0x181c52482790c4a 0x220c05980b1015a)) (q (w 0x20be1e2882f0ca2 0x7a2441c3c51121 0x67411e8509092e 0x3a41138a4304be) (w 0x181c13c86251106 0x6cc1e2882f0cb2 0x262c327488394fe 0x8840b28a430cae)))) (q (q (q (w 0x57453f81b31106 0xf14291852114f6 0x191429188fc9107 0x1d944e6489185e2) (w 0x109444886530386 0x8845218a7f0866 0x17441786590c9a 0xf1444180670af2)) (q (w 0x26dc12f8a429123 0x181c13c86250306 0x19644418a491122 0x282a441c3c5105e) (w 0x148428b8509091a 0x97c11086570416 0xf14521882f0cb2 0x22ee16483f49123))) (q (q (w 0x191c32283411101 0x77c32486550a3a 0x65c120823d01b2 0x20bc32c825f1122) (w 0xf1452188830ca2 0x193c53a8a6e9123 0x297c3238649121a 0x190c0f08655079a)) (q (w 0x191400482210cae 0x290c52e800f0ffa 0x224431288830166 0x262e0598209078a) (w 0x1952505c5230645 0x243419e8a5d8916 0x17408f80d90736 0x192453382f51416))))) (q (q (q (q (w 0x297c54186470c8a 0x7ec0b2864f0ada 0x147444886251316 0x195c05988830ca2) (w 0x1efa448c3c50442 0x29b43d4498b8a3a 0x97c4a44a0b80ba 0x29ee5218a4514cf)) (q (w 0x19c3d48a6b0af1 0x29ae325852300ba 0x18944178a7b0cb1 0xf14448860704f2) (w 0x125c4c181b294f7 0x290c1138a4504be 0x19443248a7b14d6 0x181c13c86251106))) (q (q (w 0xf1441786591122 0x128641084a0905f 0x1ff2410c9550a0d 0x15da441c1b702f2) (w 0xdec44180670e2a 0x5431686310c56 0x145c0ee86330c7a 0x3c110882f04ea)) (q (w 0xecc28348918412 0xb0c16283d904e6 0x47c00a813507b6 0x90c11f81ad02ea) (w 0x29ae28b893692ab 0x108a53dc4391399 0x29fe0bc8a7d8866 0x18fc53d89c90c71)))) (q (q (q (w 0x148c28b832d14d6 0x9d431a863d0c66 0x18c42df85770242 0x18ac08f81350276) (w 0x1c524e4c82f04ea 0x18b4318871586f6 0x15dc535c2750a2e 0x5431589c900ce)) (q (w 0x5944aa86330c7a 0x9d41e2889103f6 0x18e2448c221105e 0x70c1bd83a5077e) (w 0x18b4318862f0b7e 0x15dc09081350366 0x1a40bb888d023e 0x58c0358882877f))) (q (q (w 0x18f451283bf0eba 0x5d440e8240877f 0x90c0fd81b692ab 0xf5c1f882d29393) (w 0x2c01883d5057e 0x27240c089df02c6 0x47c064895502b6 0x1d3438a85f08063)) (q (w 0x179c2ae80190a2e 0xc4035806900ce 0x8844178275077e 0xe9453040319122) (w 0xb4e53685748193 0x19c4d8894f0ae9 0x181428b878112aa 0xefe417827504ee)))))) (q (q (q (q (q (w 0xc5408f806700b5 0x6042868135020e 0x90431185bd02ea 0xe744c983a3074a) (w 0xc43028611077e 0x184c417827504ee 0xc641782770062 0x1db41dfc9550021)) (q (w 0x2b430286170ea2 0x9d401880b30162 0x186a018c82f04ee 0x67451e8981118e) (w 0x182c06c89090f02 0x38c2de860d01d2 0xc413a86050c22 0xf143d6882f04ee))) (q (q (w 0x60c4e0861a8e2b 0x1eb430683a50e2a 0x184406c83c50a3a 0x9d430280e30b7a) (w 0x1c5641782770062 0x1a4224fc4a1093d 0x1762250c32d0666 0x6da448c3a3074a)) (q (w 0x260638a88c782c6 0x18ac2df8a3d0c5d 0x36407589938c6e 0x3640748992950b) (w 0x1d7451e87a49327 0x264c2b285e70ab2 0x17c24c9c0d9150a 0x2a1631880eb01d2)))) (q (q (q (w 0x18e431a88190aed 0x9d429185170c7a 0x7ec0b28a85047a 0x20740dc81c30382) (w 0x9d44c081b3036e 0x1c541108031105e 0x206408d80309033 0x3a431980149033)) (q (w 0x262e1d2898a9303 0x173436086b10dae 0x2cc0b1800b109a 0x2a260a68208950f) (w 0x38c2f58a870f45 0x56c4c08a2501d6 0x36441782751032 0x1e8e38a80b30062))) (q (q (w 0x53c51280e3150d 0x9d40ad89810bd6 0x6d240cc04701b2 0x20640c8816300d6) (w 0x1e8c41780310e2a 0xdec1d288b69303 0x18b431e8517150a 0x37c2df87150442)) (q (w 0x11c4c0875d0c5e 0x20bc13a80310f46 0x1c54417881902ea 0x194a3d1c0310f46) (w 0xcbc19048198bee 0x21fe28b887e916f 0x1c9c31282790c0d 0x28a60358a289303))))) (q (q (q (q (w 0x289651282790f01 0x186c30682d30c25 0x18dc536857685a7 0xb4c13c862b0c62) (w 0x18c41d285be85a7 0x1e0413c8632950f 0xe143914a8b802a 0x2a36216846c8e47)) (q (w 0x2a3e0d8806b02d5 0x8dc14c4a918366 0x19c03480189527 0x28f43604a9580d6) (w 0x97400a4a978b9a 0x2a6e0d682429533 0x28d254ec5171125 0x9dc30d4a35865a))) (q (q (w 0xe8c3114a9f8ca2 0x292413b87509543 0x5ec1204aa380d6 0x17241d686bc954b) (w 0x20943494aa79122 0x164c247858e904b 0x2aae24b85089553 0x2ab6291851708c1)) (q (w 0x1fee06a87fb0199 0x71c0df86d30015 0x7244698578955f 0x234e28b8aaf0ca6) (w 0x2abe28b88bf0c89 0xb143f38023010d 0xa5c11b8a21036e 0x1ac05883c5023e)))) (q (q (q (w 0x1f9c45f85a28fcf 0x234e28b88d3155e 0x234c2ca87e70b81 0x269c4868a5c91a7) (w 0x191c327882f01aa 0xa6432486450b3a 0x59c08f8239046e 0x6d41e480230056)) (q (w 0x1ac00680090366 0x2882469c8d30793 0x16b40054a5d8fca 0x29760df8a5d0f46) (w 0x35406683870145 0x20bc52281b70046 0x234c52e859d0162 0x1ac0048aa70792))) (q (q (w 0x29743f343c984ee 0xa6a469c3c50536 0x16921e2c3c50fce 0xf161e285b706f6) (w 0x6cc2d681750015 0x1ac1e28a5d1286 0x8c52281b6878b 0x1674058882f01aa)) (q (w 0x1ac1e48371078a 0x234c2d443c584ee 0xf1613b83c50c96 0x16c21e4c3110885) (w 0x16542d485a3147a 0x110e14b87a30b4e 0x27023f3c56101a1 0x19243228651074a))))))))) (q (q (q (q (q (q (q (q (w 0x110c28e864b0b82 0x8de06c8183046e 0x2974221c7a30451 0x1fea469c25b052e) (w 0x8c469859d105e 0x46411b81b3036e 0x9dc1e2806b0012 0x16742d68a20846f)) (q (w 0x47c01580b1036a 0x8de0358277046e 0xf1614b87830535 0x1e0e0db80230ff5) (w 0x2451e8a9f0306 0x183408f80d90e2a 0x2c430985bd0c22 0x166438a83c500d6))) (q (q (w 0x282c3084237846e 0xf1403385750c26 0x1db23fdc2d10062 0x47c05681b30302) (w 0x22c176482f85a2 0x2a7c0c188d38486 0x19c3a887fb015a 0xb4401883c5105e)) (q (w 0x26dc0cc89ae8063 0x90a1e2c1a90ea2 0x25543b681810e22 0xc41e2811f015a) (w 0x182c30b82d10b32 0x28cc3884031846e 0x6044ed824312aa 0x56a1e2c01301d6)))) (q (q (q (w 0x1d4614b89df04ae 0x47a3fdc3c50bbe 0x1fec417c0e9015a 0x54412147fb8e2a) (w 0x1a40df81a902b6 0x28fc3cf874e935f 0x6a42aa83e70aca 0x179c14d81b9038e)) (q (w 0x1c545518a9502a6 0x6a4469479f80d2 0x15e409480c891a7 0x170432586490c8a) (w 0x3a405688d30536 0x1c543fd80670f3e 0x6fc00a40c98a2e 0xa6412b80148f3f))) (q (q (w 0x167403485970f3e 0xc413b80c90b5a 0x255400a47fb846e 0xf142cb48d381d2) (w 0x8dc01882770192 0x16b43fd88d30ff6 0x8dc01882770192 0x25540488a368063)) (q (w 0xa62064c11f047e 0x1ac03485970f3e 0x167407182590192 0xc42cc85ad04ee) (w 0x2b404e82ec846f 0x1ac01882370e2a 0x96414947fb80ce 0x1ac3fd8aa3135e))))) (q (q (q (q (w 0x8dc38a803101c6 0x26be19988c48ff7 0x277c3a882770c85 0x47c1e280b10eda) (w 0x1c543fd80e3105e 0x1e02018c031046e 0x255411bca4304ee 0x9021e2c0e31546)) (q (w 0x32438ac2990352 0xf1607183c504b2 0x15943fdc18307cd 0x54c2f885ed14da) (w 0x1ac0348a950bce 0xcb44154a3380ba 0x161c36986d10d16 0x1e1c51081830d82))) (q (q (w 0x6dc0dc81c5038e 0x96c05d802b036a 0x145c519811f0192 0x263a05dc031017a) (w 0x263e32380c986fa 0x263c13b80c90c1d 0x9dc2e0498f8f5a 0xe944c74a338b7a)) (q (w 0x28de3d68649131f 0x28dc13b898f0c21 0x263e3d68a33024a 0x2ee1e280310176) (w 0x224e092837d1125 0x28de1e2898f0061 0x2422522c183084d 0x19a452ec1831442)))) (q (q (q (w 0x2a8e36085f10d8a 0x17342ac8a5d0ba1 0x29743a64aaf8b86 0x297634f86610d46) (w 0x28841ea83e70da1 0x1ad40c1800d1212 0x2abc52e88930f4a 0x23e2449c0eb1546)) (q (w 0x145c44948f9891a 0x28dc05d83c50062 0x29761c188889127 0x1a2a551ca21146d) (w 0xf1455186b1152e 0x2a5e44980bb01b2 0x2ec54b8a931211 0x197251bc00d146e))) (q (q (w 0x46c4ef8669147a 0xf142ac889301b2 0x2ec0758a370bda 0xf1612b89c28177) (w 0x224e15f83d7005d 0x2400a816b07aa 0x9dc3244a37802e 0x28dc0da4a938c22)) (q (w 0x2a5e05d80e912aa 0x1b4c3688a3f0d15 0x71c3c388d30b0e 0x96c54b81b9038a) (w 0x2441218183047e 0x263c05d80e9023e 0x9dc31148d38062 0x9dc2bc498f8cb2)))))) (q (q (q (q (q (w 0x235c11b4a978aea 0x47c048895511a6 0x263a469c0bb01d2 0xcb45498517118a) (w 0x19c54b812f0f52 0x9844cf8a3291af 0x2a4c28b81830482 0x2a8c5058a9e9547)) (q (w 0x2a4c196812f11ae 0xc43d48a970f5a 0x234c03380bb01d2 0xc040d482988f53) (w 0x3a438a48d784b6 0x1fbe55387ee8e2b 0x52505c6b10029 0x1a8a54fca6d0d16))) (q (q (w 0x3260978a9f0192 0x282c06485870029 0x32436080148193 0x95c033805d0062) (w 0x1ea405d81830e2a 0x3a446b87ef11a6 0x2ec469871504b2 0x28dc0d840318f52)) (q (w 0x1ea4469871504ae 0x1b5a064c0bb0062 0x1e1c3cf89ed131a 0x25bc3f780c90516) (w 0x1c5412282590062 0x234c05d80e911ae 0xf2428540318f52 0x59c0da40bb8a12)))) (q (q (q (w 0x119419c40c993e6 0x6d21e4c30f05ce 0x11964ea80250056 0xeca38ac2070406) (w 0xd7c2008787861a 0x65c286873f0f3f 0x5e450c47a98326 0x78400a83cb11a7)) (q (w 0x136c175840e91af 0xb0419d440f89b2 0x282e3d481b0931b 0x28de0cb819d0361) (w 0x33a54fc47f0795 0x1e7c2864aa3806a 0x101c236479f8a12 0x2ac617887f0955f))) (q (q (w 0x2292483c4f3120d 0xd0423e48a58a72 0x2ad619b82c69567 0x1bf255bc4af07bd) (w 0x1f163e286cd0a62 0x1d6e42d875b0c95 0x143e20082690a1d 0x183a42dc7a301a1)) (q (w 0x166413c861306fa 0xe0c2ae4ab984f2 0x5344fc4abb8b2e 0x56c0088015157b) (w 0xa5c14d81991442 0x27b255fc21f0fca 0x16a2560c6c106f6 0x1b2a561c37b0706))))) (q (q (q (q (w 0x2b1656185b706fa 0x2b1e34d83850b49 0x2afc564cac50d52 0xdf43254abf9572) (w 0x1674566c6471597 0x7aa55fc275157e 0xf8a567c4810132 0x9d43254ad1859a)) (q (w 0x9d42ce864706fa 0x2b5610f8ac895a7 0x1b2c56bc3a5120d 0xbd43784ad98bae) (w 0x168c1be868495b7 0x1b141be85b095bb 0x16d41be86c895bf 0x6fc132829495c3))) (q (q (w 0x6fc40e829495c7 0x45c08a82070f2e 0x2ae41b88ad51592 0x6c23cbcad3157e) (w 0x297c32b40438086 0x58c01b82ef09be 0x297e0598371040e 0xd8c26d8a530cad)) (q (w 0x4d452f80d311ba 0x2cc10283710276 0x22340e0878494a7 0x22c52f8a430bbe) (w 0x58c529885b01aa 0x192c0598207040a 0x1e8c1b889810c86 0x17ac5608a228f0b)))) (q (q (q (w 0x216c102808b02b6 0xa6c0df83710166 0x6fc3c087a3027a 0x1e143d1813d0536) (w 0x1e5c13c8275045a 0x1cee0c2873a8f0b 0x16a021c0430369 0x6f422f405b862a)) (q (w 0x1fa605b87e88f2f 0x902529c0eb132d 0x264a52fc295034e 0x53255cc22d0ff6) (w 0x137c5644abf82b6 0x224c4e14ad386e2 0x270a572c16b1127 0x95c5728ae787aa))) (q (q (w 0x1fa408f8a5f051e 0x2afa572c01701d2 0x4e455c8a5f04ae 0x1d4457281530be2) (w 0xa3c518475195ca 0x297e0758a53023e 0x60c0b583cd1125 0x9040ad81fb0e66)) (q (w 0xa340888955047e 0x224e52f87510522 0xaac245895f0cf5 0x54c3a685e7059a) (w 0x1e94074854d029a 0x47c0b281fb15aa 0x1d443d188930062 0x8123a8c52114be))))))) (q (q (q (q (q (q (w 0x16843d180d111ba 0x19ec4af837106fa 0xb3415582b910d2 0x17c40a9874d0bce) (w 0x1e94074854d029a 0x47c0b280e301d6 0x2762449c5210062 0xcac2ff495f859a)) (q (w 0x5343f4823694bf 0x4444aa875102b6 0x243450f4ab99126 0x2b040b281df0d9e) (w 0x17ac11b86b10d16 0x3c0c082430e22 0x4444aa8ab90026 0x2202449c8930ea2))) (q (q (w 0x1fec33a48818a3a 0x21a433d83411102 0x9dc155865d05a2 0x28040a681530e9a) (w 0x36407587a501d2 0xf5c1c684d685a3 0x2ae615f83db058a 0x8ac4e481a71386)) (q (w 0x224c4aa87a3046e 0x27523a8c75105a2 0x224e11f82410302 0x272630782770c8d) (w 0x2afe1118259052d 0x1492560c1cb0f01 0x4ac1424ad58e5e 0x2c43b64ae5848e)))) (q (q (q (w 0xb041c6476d815a 0xf3615683cc95d3 0x14124c8c2ab1321 0x8743c0450586be) (w 0x2b0e5618ac695d7 0x20e2418c2a91061 0x50c55f48398556 0x1db6059876c957f)) (q (w 0x20aa563c52d0fed 0x54388482b8a52 0x1e2629387888e23 0x29ea29ec5290a79) (w 0x5e448f4a7b82b2 0x28965458a2495db 0x22c22f9c3d50be5 0xafc41d48b189ca))) (q (q (w 0x57e256815e9077 0x283a481c5351205 0x1f7c4644a0f889a 0x229e29588a68fbf) (w 0x24ea421c2c51085 0x1f9420748c98012 0x238e09588e2881f 0x201a287c1590a1d)) (q (w 0x149c43548078972 0x24ee29a890a90d7 0x24ca545c52d09f9 0x14c44764933856a) (w 0x2bbe295898891db 0xef2450c2751141 0x14bc2614af18a62 0x23de29988f68987))))) (q (q (q (q (w 0x254a400c4ad1001 0x12c17d495384ea 0x1c42025c4210846 0x1144472471182b6) (w 0x27360ac89cc91cb 0x21aa4edc00f13b5 0x114443d486b89c2 0x24de295893695e7)) (q (w 0x1fda499c2bb1265 0x4c447647f78a72 0x228629688a091db 0x100a4a9c53912a5) (w 0x14d445f44038a72 0x27d631989f495eb 0x268a451c44b1145 0x9e43c285170242))) (q (q (w 0x18441338aa09347 0x15d42de81c50532 0x2672550c12f024a 0xa5c0e2857511ea) (w 0x2a842cc87a30536 0x268c30983b5077a 0x8b44c087850a2e 0x1c47d499d84f2)) (q (w 0x7140e389be91f7 0x267419586129347 0x65c51249bf84f2 0x26fc30e846f0366) (w 0x9e411689811346 0x9e4306899d064a 0x268c4d886129347 0x270a13cc279133a)))) (q (q (q (w 0x11c423783d70342 0x227a4cec3250532 0xcb42c949a38a2e 0xcb42e249b18d2e) (w 0x65c0c449bf8ae2 0x6cc0cb89c29543 0x11c4237811707ae 0x268a4cec99d064a)) (q (w 0x10c5504af78f0a 0x5c2ef4aa18362 0x4ec39b4af98026 0x1f403f82ef15f7) (w 0x19c0d98189007e 0x1914325832d0af2 0x11bc2388aa10872 0x8b44ce832504ea))) (q (q (w 0x1fc15d8afa95fb 0x62401f844500fa 0x2a8403381b3032e 0x15e4196864a807f) (w 0xc942378645007e 0x267413a8afd045a 0x11bc2188a42807f 0x9d4192899d007e)) (q (w 0x1f64bd8648807f 0x111613a8a710361 0x1f824cec5170769 0x10b440d8a8d09a6) (w 0x26741ce83a30cb2 0xfc3c2864b0c92 0x9d413c81650c9a 0x2a3618282fa94e3)))))) (q (q (q (q (q (w 0x59453888d70409 0x2dc13a864d088a 0x14844f7444584f2 0xf0c236864f0a46) (w 0x193c0da815d0ca2 0x11b4269848691af 0x23fc0f087a30456 0x27bc46b865493df)) (q (w 0x5940c4856d032e 0x8b413a81b50366 0x235e2228279001e 0xfc2918a0d0c9d) (w 0x9d446b864500ba 0x7841e6808493df 0x594537820905aa 0x2413a88d713de))) (q (q (w 0x191c2228279016e 0xef432542d584ea 0x1e1428b811f0242 0xb34447844584ea) (w 0x193c01f87850a42 0x177c023864702ca 0x9e40d981b502c6 0x191413a82d51492)) (q (w 0x14841b6403f84ea 0x223e574833a85ab 0xfc0ff81150535 0x1aca46bc279036a) (w 0x1b8436185cf14ca 0xb0c1eb88b893df 0x235c44c89c3057e 0x226601f81b302ee)))) (q (q (q (w 0x22e616183d90095 0x6244e188d787aa 0x207449c87e094cb 0x5940d98159032e) (w 0x22645328a6f836a 0xfc13c822d0366 0x8b40238a649133 0xfc13c81b314de)) (q (w 0xf6423648999132 0x45c14d4a6587ae 0x24940b28411043e 0x64c0d081b108da) (w 0x29944e1889904f2 0xb343744411807e 0x45c14c4a6f8d2e 0x226401f841114e3))) (q (q (w 0x10460898206807f 0x262244cc1650fc1 0x17c24c4c51d0a2e 0x1ac034874f15de) (w 0x9c41378901103a 0x9e4116851d01de 0x1d3e24b848d048a 0x207403580690ab1)) (q (w 0x240414d813904e2 0x28343234901843e 0x594197864f141b 0x19c0d886450af2) (w 0x9b440e819300ba 0x125c3a789010ca6 0x9e413a822d0a46 0xe9457a426d807e))))) (q (q (q (q (w 0x9a44e1474f8f0a 0x194c326874f0b82 0x1924322864b007e 0x145c456474f84ea) (w 0x9d43c286490656 0x1d3c32c864b0c8a 0x1d3e01f82750ca6 0x6d2456c165081d)) (q (w 0x87c14d88ad0822 0x9e401f826d0e9e 0x177c0bb8a4284db 0x29240da81b302c6) (w 0xccc222441191fe 0x170406f81370af2 0x192c090827515ee 0x122a222c2750cb2))) (q (q (w 0x111408f874f812e 0x5e40bb856d0bbe 0x125c52186530366 0x7fc0fd816302ca) (w 0xfc13689390822 0x22da222c27904ea 0x19142bc88b7859a 0x1114480c05d00ce)) (q (w 0x194c29181650c9e 0xfc13689390c8e 0x822222c27504f2 0x2924574c0b703c2) (w 0x240257ac1b515df 0x27ea480c2750a46 0x111448081b302f2 0x10443238a4303f6)))) (q (q (q (w 0x594327803f0ca6 0x9e4136893915ea 0x5dc0ab426d84ea 0x104657c81e11486) (w 0x290c0bc8a770ca1 0x15e4322805d0362 0x111613a864b00ce 0x193c13a85231419)) (q (w 0x15e4197805d02ca 0x194c13c864500ce 0x48443f490184ea 0xfc480844493f7) (w 0x2a0c03e8646888b 0x11140da81650c9e 0x9e413a87850caa 0x64c00a407d84da))) (q (q (w 0x45410281eb0366 0x24e41368279045a 0x87c14d84bb13da 0xa6c08b807d04f2) (w 0x1f613c807d043e 0x542136c8ad040d 0x6cc0b1804715f2 0x111604a8a49036a)) (q (w 0x29a410587390c9d 0x148428b8209040a 0x194c22286570f0a 0x9d413c807d007e) (w 0x22b609285c0888b 0x177c480c0471211 0x111405c80b715f2 0xb52222c27504f2)))))))) (q (q (q (q (q (q (q (w 0x6d40b2864f1502 0x29405b86471492 0xb5613a82790f0a 0x47c09081710c95) (w 0xfc32987850a2e 0x9d422282d50c8a 0x193c1fc8ad082e3 0x148c290815d02ca)) (q (w 0x21fa16ac27904ea 0x1c543d1859d025e 0x1e14323864b05aa 0x1a403e865704f2) (w 0x19c2bc8a49002e 0x9d4329864502e2 0x2142094171807e 0x78452c408587e2))) (q (q (w 0xf544e18179079a 0x1f401f8209010a 0x10c0d882790fb6 0x2dc0a742d5836a) (w 0x10c16a8025088b 0x9e43ed81b50362 0xa4c0c9871085ab 0x94048856b0226)) (q (w 0x6c40da82070406 0x1ce42a641138086 0x145c035855d0aaa 0x1f401f87850a42) (w 0x6d40898ae90416 0x9e40b882d50086 0x148428b87388227 0x24e610587850e2b)))) (q (q (q (w 0xcbc14c84930d85 0x145c49c85890d1a 0x1642249c1710f0a 0x1a5437386a9116e) (w 0x17403e85230926 0xa644fd86c68927 0x19c249858d0d22 0x5c401f87850326)) (q (w 0x124e0d881b505aa 0x1b3c36d85f70d81 0x124c4e185ad0da6 0x1f401f820b0f46) (w 0x8b4089898705aa 0x21fc2c8411384f2 0x148444e42d58d2a 0x21fe14d81708927))) (q (q (w 0x15342ae85f70b2d 0x11c08f48b78aaa 0x22dc49cc0690366 0x270c034881c916f) (w 0x22dc14c86c10be2 0x1c1c26186ca916f 0x1e1429185210d8e 0x5940b8807d007e)) (q (w 0x21d2261c2790226 0x98c02e89ef1562 0x1b3c34689c3103a 0x9e4089816502e2) (w 0x175c09282d493df 0x270c40e826300ce 0x27bc38a86db0b6e 0x1e8c105807d0f0a))))) (q (q (q (q (w 0x5c414c84c310fe 0x98c3f7899c85ab 0xb5436989c304ca 0xfc0b887850532) (w 0xcac36542d58986 0xa62261c6f50d2a 0x1634033807f033e 0x1a4400a86c7065a)) (q (w 0x1c5443fc3250da6 0x82c0b18785116e 0xa6c0ff81650986 0x5c416a82790226) (w 0x1b0a261c03f00fa 0x130c43f868d0656 0x82c0ff87a3116e 0x1f401f82d50536))) (q (q (w 0x44c0b2816302e2 0xcbc34442d584f2 0x5c409f84c38b0a 0xccc2bf471585aa) (w 0x5c409f87150656 0x12842c6471585aa 0x4fc01f87150d8e 0x1b1a0b8c2d502e2)) (q (w 0x145c3c2803f077a 0xfe0b882d50242 0x1b0c3448ad10d35 0xef429185210e0e) (w 0x57403e87850a2e 0x48413c811302ca 0xfe01f817105aa 0x226a03ec8610cd9)))) (q (q (q (w 0x1e144ce41138272 0xb5620384d882e3 0x1c5601f81b91559 0x21fe4fc81630299) (w 0x15fa44dc2750c89 0xccc195889b038a 0x27be26188b7807e 0x9d44f781c50c95)) (q (w 0xe6a45bc8b7007e 0xc24223439b8682 0x9ac28544478846 0x27ee00a89de93df) (w 0x6fc0ad8a210022 0x1c5645b8714941b 0x288400880150a99 0x2886367864f037e))) (q (q (w 0x2c00880150ab9 0x6fc10f8a598db6 0x29d653a83f494d3 0x1e1428b87210c95) (w 0x17fa53bc8b704ea 0x29dc2bc4a81916e 0x29a42ce8a430382 0xfc13c82750f46)) (q (w 0x5c645b817094d3 0x170432c894d1485 0x5c41ce83a50746 0x9d43238a810ca2) (w 0x9d4324889b0c96 0xbd44e28a7482e3 0x9e40b285230a3a 0x19140b982750ca2)))))) (q (q (q (q (q (w 0x2e403485db0faa 0x5943ed89dd13f2 0x9d432481710c9e 0x15720b8ca6904f2) (w 0x1b6c00a887f001a 0x540ad887e9137 0x29a413c889b0fca 0x226e01f8171037e)) (q (w 0x271635689bb0d35 0x1f940084a778d92 0x6fc36d80109503 0x2a0444d803f02e2) (w 0x29a40b881bf1136 0xf543884171807e 0x28840b2820907e2 0x9d438a83f707f2))) (q (q (w 0xfc0df817104f2 0x2774427864e9137 0x9e413a85230a2e 0x226c45b803f0372) (w 0x1e8c1154a2182e2 0x12ec44d8a2114d3 0x25c43e9489b82e2 0x1c541fb83f90c9e)) (q (w 0x5c405287850a42 0x9d413c889b0c8e 0xfe43678a0c8f0b 0x6e4291851708c2) (w 0x6ac3c28171116e 0x22de13c803f02ca 0x25c6353848f0d55 0x1e140df86cf0021)))) (q (q (q (w 0x2dc05c854d007e 0x1c541fc82791136 0x440a9471582e2 0x22dc38a808507aa) (w 0x2dc05c8785037e 0x11540b884bb1136 0x29d20b8c03f04f2 0x70c5214279879a)) (q (w 0xfc0b886530e2b 0x6fc008427584ea 0xfc13a81c70da6 0x1b4c506478582e2) (w 0x5c401f8275038e 0x22de00a85549137 0x6fc3c2889b00d6 0xfc13a81c70da6))) (q (q (w 0xbd420c403f82e2 0x9d60bc81b082e3 0x8fa3c2c1fb0479 0x107c236489b811e) (w 0x11bc24d87869443 0x2a0621c850c8f0f 0x2a0e21c849f12b5 0x124a556c1970479)) (q (w 0x6a45064ab18706 0x1b5c24786de95a3 0x123c50f4af58db6 0x4400a855d0d06) (w 0x157257acaf50016 0x1e140d74af7936e 0x4400a81528f0b 0x53257cc3d50016))))) (q (q (q (q (w 0x6fc4ae4afb802a 0x2bf61e1847c92bb 0x235229fc53f0a95 0xadc496454b8306) (w 0x14f2496c2ad0552 0x145c4b24aff8746 0x2c060a2829892cb 0x81211dc0e50475)) (q (w 0x2c0e0ef89350056 0x137a582c2cd1145 0x10a172c2e705ca 0x6742114b078332) (w 0x5941014b09888e 0xe5c47c84fc9617 0x2c3627284fc91f3 0x166a587c4e108f1))) (q (q (w 0x165a588c03f0062 0x168a589c0b70172 0x542cb4b15889a 0x16b400585ad0022) (w 0x440058564962f 0x26da58cc6d1002a 0x2c0a74b1b82ea 0x2c2f34b1d802a)) (q (w 0x2c7e34580150022 0x2c0a6814f05ad 0x27b400a82d78022 0x1ed4132815b0976) (w 0x2c8e48686349643 0x1ab2592c49709b1 0xb5a593c68905ea 0x10e416bc01502b6)))) (q (q (q (w 0x96c2844b2987b2 0x71c53289c29657 0x2cbe0b58042965b 0x4e41d94b3182ae) (w 0x73414c8473061a 0x2c8428484d3093a 0x2c865948b2d04ca 0x2cce0ec84b303e9)) (q (w 0x143259ac4d308d9 0x2ca459682651642 0x2ca629885249643 0x4400a800b0be1) (w 0x4a4092856e966f 0xfc25988149673 0x205601f88149677 0x2cda59ec0110031))) (q (q (w 0x2c2a64b378d82 0x2cfe3678011002a 0xa6250fc015143d 0xfc1184b41827e) (w 0x29f60be8a7c9687 0x20f25a2c0b710fd 0x12e4353483d8682 0x1cc01b4b478966)) (q (w 0xf5c26b407385d2 0x3c0f24b4987b6 0x2d360e282989697 0x8f45a7c1fb0361) (w 0xaac15c87de96a3 0xc431542b9855a 0x1fa443f47df807e 0x19c30a4b539462))))))) (q (q (q (q (q (q (w 0x2d5e0e5829896ab 0x2d6616684530641 0x2d6e35184490d49 0x1fa5aec165146d) (w 0x171a5afc1a3033a 0x2c408f4b6195ca 0x93e127825096c7 0x17aa128c1a111a9)) (q (w 0xe8c34c4b658382 0x2da623a898696cf 0x2125b5c7730505 0xf1c3534b6d82ca) (w 0x2dbe354872b094e 0x6ca5b8c1790f71 0x27cc53a4b73830a 0xa0c26283b896eb))) (q (q (w 0x12f625e8282898b 0x12f625e851909f9 0x1d4227ec7a312d9 0x58c3a6496d835a) (w 0x2de601f8b6a96ef 0x14b45bdc03f0505 0x65c5264b7d8492 0x70c2f54b7f955e)) (q (w 0x2e0e01f85249703 0x2a2a5c2c52d0505 0x1a64246869b0746 0x139c3ee83c7090e) (w 0x1a925c3c6470492 0x1a6c22683a30806 0x2dec3b986850d32 0x191c124852d007e)))) (q (q (q (w 0x16044688b549713 0x1a6c22681330d4a 0x924273803f0d0a 0x1f745c486a703b2) (w 0x191c30786a3170e 0x2e262288684970f 0x217c34d4b87970e 0xfc35084b70d32)) (q (w 0x2e2e3168b870c1e 0x2e3605680df023d 0xd5624583550691 0x21dc0b986150d49) (w 0xf1c35182f50836 0x19c5c683550782 0x169420dc5810b8e 0x48409881330256))) (q (q (w 0x924273803f170a 0x21de34c869b0d0a 0x100c5c2c9030d49 0x2e3e1d18249007e) (w 0x484099812b0835 0x1dcc10885a5171e 0x1a64342869b10ee 0x191c273860f1716)) (q (w 0x191a20dc62d170e 0x18b43078b471142 0x2e2e06c8b4290ef 0x18b45c3841b10ed) (w 0x21de22686848837 0xe8c3ee84030d4a 0x100e124803f0d32 0xa645c3c2630bd5))))) (q (q (q (q (w 0x6c25c9c1431723 0x20741384b9582ba 0x2e660df85ea972f 0x21b434d4b9b9726) (w 0xfc46881b2973b 0x7cc0c98b9491a3 0xa6414d820b04e2 0x1ee422886a2972b)) (q (w 0x2e6420d4b9f8d0a 0x1aa45648af09743 0x2b242664ba38d36 0x26be29489ae974b) (w 0x1f825d3c8591685 0x9c40c981a1173e 0x4f45c989430532 0x9c643b86a50d3e))) (q (q (w 0x11b4114844f0f85 0x5e40cb87b50d46 0x2e7e35285eb0326 0x9c443b81170366) (w 0x6845578a909753 0x17ac5cf82291757 0xa6414d8b9f8d4a 0x13d443b82711752)) (q (w 0x45c46842718836 0x139c09c85c70496 0x2e4c5ca4ba983b2 0x76428f84f5007e) (w 0x2e7a5c9c62d0d4e 0xa6c5c98685089a 0x9c43538ba90532 0x2e8420d860f0c5a)))) (q (q (q (w 0x1a6442c88f884e3 0x92c1d6852b09ce 0x4e45c9c69b0b8e 0x1a6c1968ba2972b) (w 0x2e545c88b92973f 0x106e20d8ba10c5a 0x18b4273803f1739 0x183c138841b168e)) (q (w 0xfc2018b6a84e3 0x100e32382490a5a 0x1a6a20dc9d10b49 0x72446844038806) (w 0x139c099858100ce 0x1a94323824903aa 0x18b4138840310ee 0x2e3c34244038d36))) (q (q (w 0x1cbc25b86a10d32 0x1a6c323860f1142 0x792201c4030c5a 0x16942c08067171a) (w 0x4ac09881330b8e 0x100c090864704e2 0x71458044038d36 0x27465cc829891a3)) (q (w 0x2742580cb9f0b01 0x100e2018139170e 0x9c40ea84e7174d 0x100c31685c70496) (w 0x9c613485ea8497 0x10e428689250801 0x1a842198b708807 0x1a94224844b0d46)))))) (q (q (q (q (q (w 0x2dae330869f0806 0x6e429c803f103d 0x142c1888940903f 0x1dcc24b84db1556) (w 0x6e440f82870416 0x18b401f86610d3e 0x191c29c824b0d56 0xbbc1748470903f)) (q (w 0x142c24b89e896e3 0x2e3e32385370372 0xa125c8c4f30d31 0xfc34d8b938a72) (w 0x1c3e01f870e972b 0x2de25cec537050d 0x14e45724b79848e 0x16041b8884695cb))) (q (q (w 0x70c4a68b5a973f 0x2d1c5c14b5b8bd6 0x1a825d0c6a709da 0x2e243514ba3889e) (w 0x1fe25d3c42d1713 0x2e8430747f98ee6 0x2ea621c85ea9743 0x17aa5c7cb8f0d49)) (q (w 0x68c02d4b6b96d6 0x22c08281090282 0x2b3c4eb800f012a 0x79c285850d08fe) (w 0x4261388b6a80b7 0x14342268ba70d49 0x76440f86a68347 0x207e34d862d0c1e)))) (q (q (q (w 0x2b5424b82710a15 0x92c355803f0212 0x18b430781d90d4e 0x18b4279881f0213) (w 0x9a4573481f8d32 0x1cbc24b87b70a16 0x106a567c24b0d56 0x183c316803f103e)) (q (w 0x274082481f8c8e 0x1ac034874d04e2 0x8bc06c81730366 0x13cc09a803f0462) (w 0x207c3a986ab0d32 0x106c316824b0c8e 0x191c307862d007e 0x106e29c869a8463))) (q (q (w 0x16023a9c1330d35 0x42240fc75316ca 0x8c440f869909e6 0x8bc31686470836) (w 0x13cc01f81b302e6 0x1d4c2c080670d32 0x191c20d8231103e 0x4c434d41098c5a)) (q (w 0x2e045c7422f8b4a 0x424122862d007e 0x1492118c24b0d56 0xfc1188b4716b6) (w 0x13cc323841b0c1e 0x92c35586990c5a 0xfc56785248463 0x13cc02d86470836))))) (q (q (q (q (w 0x8c40d186990c5a 0x1aac3428109048a 0x1a140d18ba10496 0x91420d824b0d56) (w 0x8c6323862d0212 0x106c567c03f1005 0x1aa43978ba496b7 0x1aac285848d092e)) (q (w 0x68c3424b6b8496 0x424122824b0d56 0x2e3e2768b828347 0x2dac3538b470346) (w 0x183c11885a50422 0x191c08482450836 0x2b9c1aa41a38c5a 0x2d1c40a4231832e))) (q (q (w 0x6cc0ae82310d4e 0x16c5c6850d036a 0x18b412586ab0c1e 0x1604033881f045e) (w 0x68c090875304fe 0x16e3238109048a 0x142a084c12b0d35 0x14e45bc41a3892e)) (q (w 0x9aa117c6470256 0x2d0a118c8570342 0x9fe353826b83b2 0x1aac307822f0462) (w 0x21642e382470496 0x18b434c84f300b6 0x9fa118c6470d36 0x13cc11782310346)))) (w 0x91c34c88590d36 0x183c316805b0b8e 0x16e323824b0d56 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8295777898883607280199393268129810),(5,15302230151),(8,15302230155),(10,15302230163),(12,657604719695413264),(13,836883134074858718549053702214),(15,807172572689278726433099333704),(23,1044962122311205058),(24,102816552321087),(30,119309226336310),(31,516155),(33,11812520075),(37,129758144512204),(45,990897483621515350),(57,114908562792582),(62,134156727894237),(66,1117024664487215270),(67,65289816507427531120648328),(90,100617260572807),(93,9335151511563211866284),(100,127008761053319),(132,47283362340893),(137,139101174431901),(165,194621209395299),(166,873790146729820294),(167,873792345753075846),(168,873796743799586950),(169,124804368777350),(170,14905419600110310195234),(171,873793445264703622),(173,1597612),(175,4464607518428148195369),(176,1324087979945549830),(181,126456052375686),(182,59817693991661355734168767835734081606),(183,13282196222757367775281),(184,36876296268389995665547306),(196,1053944578930204810),(209,1139547611231649980),(242,102266796662930),(243,133053390700723),(244,133053122240658),(245,133053390676114),(246,1427416492866919709398011996156749585058431042),(279,74960485185539777566826525),(283,105565331488831),(285,6936818042713054355603),(293,102266796220502),(295,123617277192009961460531234),(296,8744630492082187116714),(309,4501523500931586908186),(310,9187577558970179969174),(312,139100905775190),(314,129204428841126),(316,1089999768187617414),(345,14794739153262386675778),(348,138555110088899),(357,16617195862012337906097615151594356742),(360,7084391989254409994303),(361,70729023455985529799565326),(362,1121530463808970936),(363,132506453549228),(370,136903225057464),(374,55616491349509745386061958),(379,136128068501605072126751667837006543773702),(380,15705145547),(381,13691871370),(383,495447091603677254),(384,1139516821147566234),(388,129207784546474),(399,4058765631409378418702),(418,6825871803763126665248),(419,16242082003),(420,14228807826),(421,123314123368387317909225538),(422,1427417854162581457445396562946634865632149570),(426,133605830836370),(455,16644776088),(456,869289846577012881),(461,4501523517975896342554),(469,96768164503687),(479,1026923529713598603),(482,1026926830597660848),(484,15906709713),(485,16242229475),(486,16242262243),(499,129207784259722),(501,1094478076094660755),(511,1139516821147631786),(512,9335079443521531822237),(513,626470506071623299811903905949),(514,35667370430758769427931215),(519,1121530463741853880),(520,73449327915570176407420992),(521,136355549880520),(539,76473745654662473696542925),(542,1139531665762648237),(543,1135039063399416012),(544,1135039063399415980),(545,136351858475071),(546,7158160953349493571718),(547,9298240006267967209642),(558,616559428347356908882406244400),(562,873796745812959370),(564,8892380109250009637006),(584,133605831155925),(585,3800425643785434161174),(586,13724936103172250435636),(591,1117027414004564156),(592,131947905556497),(593,138554908754132),(594,138555110105300),(606,2596457950851631942132952361041952),(609,79172421288017),(610,21270183535853053596022753182477680672),(611,2454451369739769685316055043801120),(616,4612185971318447603792),(638,100617260572735),(642,134706416558269),(647,76473561164692741804105885),(669,14351864145614343323654),(670,563012083009683516),(671,11695686131284848214050),(672,15089887040847405711394),(673,8929066404872709161106),(674,3187015),(675,103366643728523),(676,3350823),(677,1058452577677959344),(678,1035908187906162790),(679,2028466291749516060052333485178886),(680,14942313105852063088706),(681,1089951383434608754),(682,1080944184179867760),(683,15052993570294320398402),(684,702641815480746012),(685,3187027),(686,1116972981198831736),(688,16644776141),(690,1053922586415644778),(692,4353949565386287144982),(693,125903880405126),(694,15705358563),(697,136355885326525),(702,562985691509096496),(715,684627416971264024),(733,544971292731129894),(749,15771943051),(750,103366643761291),(751,864771402066083904),(753,139101174456492),(755,80273610948686),(757,1409110),(758,80273610948698),(760,80273610948704),(761,1090000867430719627),(762,563003285842886688),(763,4464621029226963206169),(764,436896997308817433),(765,122408203798455938494070850),(767,3948067152569081397327),(769,16912842876),(778,132502560841870),(822,134156727894228),(833,1134987379708313724),(895,508960089509019718),(896,15435964527),(897,1026942225639678146),(898,4464607518978239905862),(899,1117019159009239136),(900,9150620950603217240134),(901,129205234262170),(902,4464634545523806371905),(903,576525630872182843),(904,15302287532),(905,15839617219),(906,132504037498944),(907,129205166981262),(908,101167351931015),(909,1094478076094898346),(910,1080949679992873053),(911,8855139778499468304443),(912,4722803380417380687889),(913,544997683828563985),(914,15704998011),(915,102266795728959),(916,15436030071),(917,16644882551),(918,136351656632407),(919,16644489335),(920,4722911471756710117408),(921,8965991420966902775942),(922,4722897966455654572094),(923,109962371203209),(924,38690090871220856651710520),(925,129758144102539),(926,132506923147403),(927,139104596893867),(928,38690238206454625577926688),(929,1094503917571219669),(930,127558852821175),(931,68311392898444387619962934),(932,1139547611231568050),(933,851266649557827642),(934,80273610948694),(935,1094498966211616915),(936,6899834467178045816895),(937,47283362340881),(938,138550948356154),(939,851266649558089786),(940,105565599572026),(941,16913006721),(942,837749804301860922),(943,9298028310144627245212),(944,16617155289764583561958767352223170594),(945,1139531664957218976),(946,127005875372202),(947,6604632503404632440891),(948,16980418780),(949,105565331054656),(950,84122774093878),(951,106115489964192),(952,139101174341792),(953,1116998272918667321),(954,1135007169977966679),(955,127005875388566),(956,136351656386614),(957,1116998272918749241),(958,16643973216),(959,1121496924475826326),(960,12215222326),(961,3732384315048053245169140466040967),(962,56826413437437686773530766),(963,626471715551056932226150563996),(964,563016481593065532),(965,14315123807345938333762),(966,4501487489728901693519),(967,16980418748),(968,58639839069356077190848646),(969,1139547611231617208),(970,869297544769192109),(971,38689795687284129957158929),(972,133606032556210),(973,16309330098),(974,1139516821147631770),(975,76473265980763713637466300),(976,842267148361449568),(977,12416393279),(978,102814740168794),(979,129205167063206),(980,76472970747285193159450795),(981,129758144315579),(982,105565330866239),(983,1117025761380720704),(984,1116998272918937664),(985,136351656632416),(986,132504104698040),(987,1139547611231699122),(988,1094504467595583658),(989,1094503917571162290),(990,9298280537558256320614),(991,4501523518525920698394),(992,1139547611231748312),(993,1121524407836917846),(994,16913465473),(995,16644964481),(996,1139543210634641553),(997,16644571265),(998,1085473625686253728),(999,1139543209829310624),(1000,131956831969391),(1001,127558852591799),(1002,127005875323022),(1003,1089997560506671187),(1004,1134992872366907451),(1005,15503745190),(1006,15435948118),(1007,100066296184895),(1008,9150670557827942875312),(1009,16241320039),(1010,16711983288),(1011,74960964809927532383223956),(1012,102816686727315),(1013,132505715417264),(1014,1085489020191482032),(1015,16912711773),(1016,129206173802669),(1017,4611978786491785805853),(1018,38690090871222505516236825),(1019,4612122903329330561056),(1020,5030614519799075785219332650205270),(1021,129207784398986),(1022,1053944578527314058),(1023,6530723898583773839392),(1024,571996609764109536384279568406),(1025,6530723898583773806624),(1026,1116976274834137143),(1027,4722911482202070376473),(1028,129207784136843),(1029,1085497266260017296),(1030,129207784038539),(1031,38690090632502035633012768),(1032,1139543212648317098),(1033,38688024583653332080656413),(1035,42041297813759992265004813484311380000),(1036,594269251760900024081905549337),(1037,1139544862318485724),(1038,12684992654),(1040,139104597278893),(1041,35666521691354353029759001),(1042,1135040155125456974),(1043,9150449786876590481433),(1044,5571448169104866164774),(1045,563012083009585200),(1046,7084252354570109820987),(1047,842261101517365390),(1048,1026942225639629000),(1049,74962293209726508034818248),(1050,864795044787658908),(1051,100615380688935),(1052,1026942225236975816),(1053,9298280542513911234761),(1054,302093037177474007727421743159),(1055,136903694680169),(1056,38690090848701209583083568),(1057,9335174029561080512725),(1058,1085473625619144864),(1059,508960090112655377),(1060,9150454358654328242328),(1061,9298280542513307254996),(1062,1094477526070509718),(1063,38690090848701209247350832),(1064,1094477526070542490),(1065,869297544030929050),(1066,136355079987412),(1067,1139547611231781084),(1068,85767678812187),(1069,7969714099905612644415),(1070,14564253830),(1071,4612217503663067455550),(1072,133605831188693),(1073,4722659249284238778385),(1074,4722803382616873762841),(1075,4538335941879778246681),(1076,1094498968359362743),(1077,563016481593212990),(1078,4612235522460495913022),(1079,4243165518152532975645),(1080,4464404833902378024992),(1081,100063276326966),(1082,508960089509019662),(1083,7584211030),(1084,1121528813870252208),(1085,36876296263881448235851818),(1086,8523422689432958197906),(1087,873799495061749898),(1088,3948013104425213616154),(1089,837764649587949706),(1090,1099011914909311159),(1091,508966138500882511),(1092,4353827965996116664345),(1093,693638465322098830),(1094,693638465322098827),(1095,977396031527518352),(1096,1134992874514653275),(1097,7158183480143924879494),(1098,8966176068551893532811),(1099,4722929486155488100384),(1100,74962293209725405503029415),(1101,846779546229465235),(1102,4353895520541424082966),(1103,4722929486155286315037),(1104,563014831989858363),(1105,544997684231815238),(1106,3578961118364319547417),(1107,4612122903329330626585),(1108,941322697374924832),(1109,4722929497701635285054),(1110,7084252339176946802713),(1111,4353827965996921970713),(1112,4612095880082298912797),(1113,1121530462130856089),(1114,6825871834553210798184),(1115,8855464070662887358576),(1116,15772459234),(1117,127008760971335),(1118,4353895520541424107599),(1119,4722875442960026763343),(1120,1121530463808970968),(1121,4612235510914348630090),(1122,4722929486155488034848),(1123,100616723611783),(1124,1089998115900416135),(1125,544999334170386520),(1126,1085497266327126161),(1127,414381198463688733),(1128,106115489833105),(1129,132506923581613),(1130,873801694353686698),(1131,1925349),(1132,132506990280809),(1133,1121528814205984976),(1134,116560246309013),(1135,131957033582792),(1136,4612167954171159003215),(1137,563003285641371677),(1138,4612194984016132972623),(1139,4612194984015730270287),(1140,4722915982503162921015),(1141,4722915986902551748670),(1142,4464548950739855573017),(1143,103366643826845),(1144,9187573055923462799573),(1145,124806851911818),(1146,869298644146430006),(1147,596758433233301061579059953696),(1148,4929066279031579971573345310703642),(1149,102265051635847),(1150,4169459600053044912142),(1151,133603012305043),(1152,873795095136190603),(1153,508960090381475872),(1154,596749969572003696644192960572),(1155,414381199000559645),(1156,873795096142897298),(1157,4722915986902954401854),(1158,4243215057748501389391),(1159,481935193277063238),(1160,9187564043226314244290),(1161,1085496718383251629),(1162,136903694680181),(1163,517964540790063178),(1164,9335169527061367455956),(1165,1062978719844114637),(1166,436899197540114461),(1167,132502762373262),(1168,1085473625686147217),(1169,132506990485703),(1170,132506990485680),(1171,914292853273387078),(1172,846779545692643467),(1173,35667112104275346087927833),(1174,1135039063264878779),(1175,1058449279075852442),(1176,1058452027854921882),(1177,9335142504913780211913),(1178,1094477526137757862),(1179,563003285104230429),(1180,96767761891467),(1181,4501537040870077489214),(1182,75264524651118265860980930),(1183,1044962122311344322),(1184,9187505488733100589209),(1185,1121502421899804825),(1186,1139539913106604205),(1187,1139539913106481325),(1188,1089974476467519658),(1189,842273746773524627),(1190,1139539913106366621),(1191,4722803382616404271121),(1192,8966176069101918019757),(1193,5050916748228279694518374927654944),(1194,102815948292238),(1195,1094478076094898330),(1196,53199119357155448965939336),(1197,1139544862318100653),(1198,106115422945453),(1199,292188609947429303471884066854),(1200,1139544861915447469),(1201,436896998114123801),(1202,4169401060403976577041),(1203,121509726724252),(1204,1085481872359006368),(1205,106115489988765),(1206,6899852490922941005887),(1207,1094477525197996179),(1208,1135040155125456982),(1209,6604483882421463040082),(1210,9039454100151123722290),(1211,9150620958851165175870),(1212,73449401725068866288173190),(1213,517963990832963654),(1214,9335174027911947329752),(1215,626472924513747514806054297794),(1216,105565600006207),(1217,1139544858761240749),(1218,138554908754137),(1219,1089973376754573478),(1220,4612208489314705178653),(1221,34760196392146287500435482),(1222,117112015749264),(1223,1135012671428460607),(1224,116009685147786),(1225,70727916529738420131979322),(1226,128655075172406),(1227,103366643630219),(1228,819741454247182390),(1229,9150404751430072582169),(1230,436899747296051263),(1231,4722803382066648186909),(1232,129205167079578),(1233,4612122915973982584861),(1234,4612231007314720849945),(1235,14564352146),(1236,4722803379867624931353),(1237,1058448728715903115),(1238,837769594638655542),(1239,4612194978517701885969),(1240,1134986279256858705),(1241,132502292406414),(1242,106115221553297),(1243,103366643761299),(1244,1085497266528559277),(1245,517963990832963606),(1246,544755278406032920444406988938),(1247,702640713217220636),(1248,4501487489728901668890),(1249,15302262956),(1250,63228361768982),(1251,508963937799643153),(1252,105565330784319),(1253,130303940468878),(1254,1117025214578606253),(1255,114912589840528),(1256,106115489857622),(1257,1135012671898656924),(1258,873796744135131270),(1259,8966135548799832473746),(1260,35667554925223303646330918),(1261,1089973926375932043),(1262,127005942538390),(1263,873778601589293190),(1264,1085495065357689003),(1265,684600475714592801),(1266,1040450824424702118),(1267,648580475258585169),(1268,5030513005691547397458282919886880),(1269,1139544860371943580),(1270,15369437304),(1271,76473561092630749182787740),(1272,35667554925223303713710118),(1273,127008760782983),(1274,12483657786),(1275,100615448510550),(1276,873799495061913738),(1277,8412589090506795991174),(1278,1121528813870399654),(1279,6899906533569049313422),(1280,864793943195304000),(1281,1121528814205796553),(1282,1139547611231699156),(1283,9335174031210683580598),(1284,1139544861915439277),(1285,626466576361760302362422255782),(1286,125357279027342),(1287,4722875446807444717585),(1288,7084112727590109184032),(1289,508960090113040416),(1290,702630267789516861),(1291,9187577560622870315190),(1292,1085496717980573866),(1293,12214788186),(1294,129207784399021),(1295,133056209191026),(1296,8892389116999019921579),(1297,8412589102054151430290),(1298,102266796605503),(1299,125355869487194),(1300,837769596048105535),(1301,102266795933759),(1302,873801694353686701),(1303,11812552843),(1304,12550799499),(1305,864791194482761756),(1306,3579082724900308516881),(1307,15906218150),(1308,58639802166859630602723462),(1309,36876591452328370083913778),(1310,32342344752912631104512026),(1311,37783101309046415134425105),(1312,1139547061408858300),(1313,12886310976),(1314,129207784521915),(1315,1135043461848514738),(1316,105562915332160),(1317,1135037413930442924),(1318,9298244509318241452204),(1319,9003105606937211265195),(1320,12684992647),(1321,12617998475),(1322,102816283992218),(1323,36876591452328370553708631),(1324,16644407416),(1325,1085474174435377298),(1326,4464643538427195088921),(1327,34156102471269142070222927),(1328,4722803382616336891921),(1329,3800470679781707866150),(1330,16175112368),(1331,9335142475223409205418),(1332,136352328261695),(1333,6862733774409936920593),(1334,32342344752912631104413710),(1335,1135033558256771143),(1336,106115489988751),(1337,1035933472713662528),(1338,127008760971398),(1339,133047350132758),(1340,1094503917638443174),(1341,1139547061341700269),(1342,1139539913509134509),(1343,139103993348269),(1344,1139543211641372845),(1345,9335169527061702738093),(1346,85221144526906),(1347,837755298839748666),(1348,58639654561363699512197254),(1349,4612235521359776063548),(1350,14027415690),(1351,1035927981665894543),(1352,126456052449450),(1353,105565330817087),(1354,9799065616),(1355,864791193677455376),(1356,1026924631439941779),(1357,842270998061596815),(1358,3579078226248483471389),(1359,134705611301043),(1360,1067481767030948006),(1361,65289410570967669760229521),(1362,846779545893945483),(1363,138548934877277),(1364,9298248963432396005392),(1365,1139547611231781052),(1366,1067456478330634413),(1367,1121528814205984944),(1368,36573806464478319221088278),(1369,36876591447815424607707186),(1370,72846193301957052991029393),(1371,4243246590093725286470),(1372,16711983256),(1373,74959009283906837427200087),(1374,7158165463545855164550),(1375,1121502422637977753),(1376,869294795520090166),(1377,10201538649),(1378,136349643120727),(1379,562985691509030944),(1380,16644243545),(1381,864740062561566745),(1382,105559089479705),(1383,6530723898583572480032),(1384,125357279027371),(1385,127555698098265),(1386,9150404786069051392062),(1387,436899197137412125),(1388,9150287688078612643899),(1389,9298212923638247186507),(1390,83569393999950),(1391,1053925882802675799),(1392,1089954680358510679),(1393,139101174431917),(1394,3578961118364252373021),(1396,133602945056915),(1397,869296444452053046),(1398,132506923147406),(1399,8965982411567752405056),(1400,544988887132012576),(1401,4501487493027436552234),(1402,1135043461780963445),(1403,74960337634145321691955320),(1404,1859756),(1405,8412589090508473712774),(1406,36876591447820373215297586),(1407,4612194984015663161404),(1408,9150269686873907126304),(1409,1094477526137757831),(1410,4464621029227030569039),(1411,103915460018315),(1412,9298240006267967250602),(1413,127005942538418),(1414,4722929496600915697724),(1415,4612217506962810355762),(1416,819743103312715800),(1417,824242304827080728),(1418,83570467921944),(1419,11543969816),(1420,15704883306),(1421,103366643785875),(1422,1026927379212492938),(1423,1409102),(1424,139104932995265),(1425,569508637365048019613859307578),(1426,1139547611231748280),(1427,7181434955),(1428,4501550554418611232830),(1429,1139544861982597307),(1430,16174817452),(1431,1035927981665640582),(1432,69520392784293677667336326),(1433,4243030392569445408790),(1434,9187582063123052830896),(1435,1409120),(1436,684626314707345437),(1437,517946396499173414),(1438,8412489997021476864016),(1439,15436447846),(1440,106115489988753),(1441,549472143847866394),(1442,873799495061790858),(1443,16241319991),(1444,16711983320),(1445,102266796662923),(1446,106115489857681),(1447,833266548391411882),(1448,6936818046562217623722),(1449,873801144396603568),(1450,16174629009),(1451,869298093786661009),(1452,463918595744325646),(1453,6530534747399222919200),(1454,130307631538349),(1455,8744693534779314937998),(1456,386275981462322009508013367344),(1457,720660613043437703),(1458,11879456854),(1459,68725987057750),(1460,837770698042949747),(1462,1117024664487215287),(1463,1117021915438833750),(1464,132504641470601),(1465,129204428587147),(1466,127008760971407),(1467,824250550828744790),(1469,4722659249834733010976),(1470,562985691509096480),(1471,623997044324487282614945054891),(1472,16174686294),(1473,576527830432464955),(1474,8854874055127746600992),(1475,106115556941910),(1476,15704383574),(1477,698125016478736434),(1478,720662262310920334),(1479,576525631207882811),(1480,8255094843),(1481,3578961118364319481888),(1482,3173132747643130609696),(1483,1135011022429716622),(1484,12953460822),(1485,106113409425494),(1486,4169256928722756698144),(1487,8006535508465203986464),(1489,126451287154774),(1492,139104396091478),(1493,75264524452934591073067178)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076592,get4 s2076592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c629c8753050d 0x72413fc93b0d49 0x1a6c0dc82310b02 0x10b447586a28837) (w 0x18b4279803f124a 0x1a7c200841b04fe 0x18b4279803f0cc2 0x171a13fc69b0a72)) (q (w 0x1cbc3b9827f045e 0x16c323824b0d56 0x18b434c869b0d0a 0x16941c48792845f) (w 0x14941058211168e 0x11345b285810462 0x1a7c2008b810d4a 0x2d840dc85390cc2))) (q (q (w 0x1a64279803f0372 0x25f449242318a72 0x17aa13fc40d0fd6 0x19c01a807900aa) (w 0x1d4c09885810b4a 0x9fc35289030242 0xe74330869f0802 0xc0c0c6876084ff)) (q (w 0xee4107820d069e 0xa1407880f30776 0x2164123812b0506 0x8bc118827f0b8e) (w 0xe74342869b0a72 0x1a7432f864700b6 0x183c316803f0bd2 0x1a6202dc24b0d56)))) (q (q (q (w 0x13c45c140f1933e 0x279c1dd40f38d46 0x8be13285ea831b 0x24ea078c0f10b8d) (w 0x1a6c342869909e6 0x71c352872f007e 0x48409e8b008463 0x1a1411782991682)) (q (w 0x92c355805b0462 0x272c28642318c5a 0x8bc14c85eb022e 0x92c355805b1732) (w 0x2d04090818c84ff 0x14d41178b990532 0xe7459086a50d36 0x1aac02d823104fe))) (q (q (w 0xfc1a2405b8496 0x1fac18882c6831b 0x14e45c1422f88de 0x281a125c69b0463) (w 0x2640f2427f878e 0xd165c1862c8607 0x8ba1a7c42d08dd 0x2ddc0da422f86b2)) (q (w 0x10a40338b8d0e76 0x4ac27f85810b8e 0x13140dc81210ea6 0x169427385390afa) (w 0x18b4124803f11da 0x217a1c4c05b0d36 0xfc1c486a308a2 0x1a6c1d186850c5a))))) (q (q (q (q (w 0x19c0e081b48713 0x5943a985810bd6 0xe8c1c4872b097a 0x1a6c29c803f0d32) (w 0x16c354862d0492 0x2234031874c8713 0xe24355441b823e 0x1a641d187888713)) (q (w 0xf1c53a44bd8d4e 0x16045c5841a8ea7 0xe8c26281210266 0x2cc10281d50d32) (w 0x14e402d803f11fe 0x1aac12484e70d36 0x86c2d2820b0c5a 0x1e221c4c6a90712))) (q (q (w 0xe2425e44c58492 0x1aac124869b0d52 0x67421243898c5a 0x10ec49e44bd8322) (w 0x2ad221dc46f08e2 0x1d8621d8335866a 0x92434d85390319 0x22a20c6c62d0d56)) (q (w 0x1fdc0dc89050a72 0x1a6c29c86990746 0x18b4355824909ce 0x73c1ae87608fef) (w 0xcc2f580d5019a 0x23fc20d80e10e9a 0x16942c082210166 0x4ac09881330b8e)))) (q (q (q (w 0x198434f87f70242 0x205602d83890d36 0x2a540d981770bd5 0x6e40de88ff10fe) (w 0x19841418ac70416 0x18b41248539007e 0x1a6c02d88150d4a 0x38443f48158d56)) (q (w 0x8143b3841a903f 0x160411080b311fe 0x48409881330b4a 0x139c34d803f102a) (w 0xe2431686ab0492 0x9245ca441b80b6 0x13fa3b3c62d0d56 0x149222bc45716ce))) (q (q (w 0x14e401f88158fc6 0x261a42cc4e70d36 0x115c42c86a102ca 0x1a6c29c818d0ece) (w 0x18b4355824909ce 0x1fdc352805b0836 0x80c0218464831b 0x191a20dc16513ba)) (q (w 0x207c08f418d831a 0x115e0598067171a 0x171c2d285810442 0x48409581310266) (w 0x16c3308389031a 0x282a0c6c69b0c8e 0xe2623789251132 0x2e0420d8a7b0bd5)))))) (q (q (q (q (q (w 0x82c5ad44658cc2 0x2ea41c447678c5a 0x16c330869f0bd6 0x119402d43898ece) (w 0x1a940c686470712 0x143c40985c68713 0x2ea4236892509a6 0x198410585eb1702)) (q (w 0x119629c862d007e 0x3c23fbc3a50d31 0x2494192879f04e2 0x1a7c2168b81069e) (w 0x1a92078c5390cc2 0x7841a442719702 0x121c3c984850922 0x10e446c481f892e))) (q (q (w 0xf0c0ae85eb07c2 0x207c35387e3130e 0x106c350844f0ada 0x9c4351866100b6) (w 0xe24352846501e2 0x3c60c686470d36 0xe2629c8acf0c59 0x2ca2232c4a70d4d)) (q (w 0x131a40fc6a90e56 0x6d40338581037a 0xcac279881f02ca 0xfc3428699089a) (w 0x1d9c02d869b0c5a 0x131e07886470d52 0x1cac3168b910461 0x1a9c276824a8ecf)))) (q (q (q (w 0x1d9c5b683c716de 0x16c34d862d10ee 0xfc4bb424b88aa 0x18b4278869b0a72) (w 0x12fc42347678892 0x3cc5b28581050e 0xfc330841b0372 0x112435485390c5a)) (q (w 0x1a8c3b3805b0d46 0x1a6c32384c70496 0x1cec17d40f381e2 0x2aac42b8199060e) (w 0x92e2198179084a 0xf2c0b288030361 0x10cc0bc84230496 0x18b401f820b0bd6))) (q (q (w 0xd1225fc05b0a72 0x237a1a2c8770a72 0x131e3c98b2505d6 0x1a9c3f184ed0689) (w 0x1a8422a862d098e 0x92c2f54345897e 0x12fc1a28165130e 0x2d3a125c05b0d36)) (q (w 0x205424b87b70e7e 0x82c02d85eb1006 0xfc29c84f10892 0x1a8c350856d0c5a) (w 0x2aac1e68b74868b 0x6d40d88aa10326 0x17ac1a281650712 0xd2a1a2c05b0416))))) (q (q (q (q (w 0x15041de83b90662 0x11dc26f81d706e2 0xfec1fe818b08f2 0xf842f5848d07ee) (w 0x197c4c3815d081e 0x16c22a85e90d3a 0x18b435087e30d4e 0x1a8426386a70786)) (q (w 0x18b427884550d36 0x2d945cf41d78892 0x59420d89870f26 0x92c351834503ae) (w 0x16c33080f101e6 0x634323869b0a72 0x102419b847081e3 0x58c5b281b481e7))) (q (q (w 0x2e3408f80e10e9a 0x16942c080b300ce 0x4ac09881330b8e 0x1a6c02d80f10242) (w 0x2d5c2f540f18c8e 0x1ad20c6c0f1170e 0x19620ebc4e309ca 0x84c2de424b9422)) (q (w 0xd165308694866f 0x1be21a5c4e10d71 0x1e021c4c4ab0962 0x5d452643e184ba) (w 0x10260c0892887f7 0x5400580111511 0x9ca207c71102b6 0x12fe11f82430326)))) (q (q (q (w 0xa1a3b3c4e511f1 0x9520ddc20f0376 0xe8c58642558a7e 0x10d621a84248a7f) (w 0x17121a5c4e50695 0xf1c378481584a6 0x207e22984510dd2 0x12062408483142d)) (q (w 0x120e0d08199155d 0x21661b8897509b5 0x21de37d84eb0d79 0x1a4247cc9030b19) (w 0xda482c4510892 0xcac2c6492985de 0x21da250c4a10afe 0x138c362434b8696))) (q (q (w 0x24f629486c690ef 0x18624bac37d0b39 0x18724bbc4b9096a 0xcb4343497d8972) (w 0xd64175838c933f 0x6ca4e5c4db09b2 0x282e0ba89e78382 0x1662508ca130c39)) (q (w 0x16724cdc8051336 0x2862402c805104e 0x17d42d3482782fa 0x2a2620384de942f) (w 0x2ad60ad80111639 0x1bb2563caf90f6d 0x2cda567c4eb09de 0x97c5564ae784be))))))) (q (q (q (q (q (q (w 0x2c0627786c4955b 0x2c3634784e90d25 0x24ba50fc6d7143d 0x13bc347492f84be) (w 0x97c5404b1d8d0e 0x440a68202969f 0xecc3b44b5b8016 0x28a5b0c2c3058a)) (q (w 0x160a5b3c08906c6 0x23725b5c5930746 0x2ad412148dd86c6 0x13843534b6f8e22) (w 0x936126854089c3 0x2a022a0c20b09bd 0x139c35e4a8184d2 0xf4c1e884c896ef))) (q (q (w 0xd3c49289ce87a3 0x2b1a264c42d084a 0xa9c1f749cf8e22 0x5f44a442a7855a) (w 0x2c0c0a98354958f 0x13a435c4b0383be 0x41a567cacf0d6a 0x9745524b7980aa)) (q (w 0x2c00a8b3c954b 0x2dbe12f8b6e967b 0x10f25bcc26916f1 0x2d6a21ec2690762) (w 0x13cc5bb4b5b8e22 0x2e1e12f895096ef 0x2e2e21982691555 0x10925c8c4f30d59)))) (q (q (q (w 0x2c43a64b9585f6 0x4ac09985709733 0x142c20f807c973f 0x11943544ba18a12) (w 0x5a40a943898712 0x10bc46644658ada 0x1af427786f0919b 0xdec26741d783ae)) (q (w 0x1ada5d2c5390426 0x47a5d3c6eb09de 0x1cd25d4c0b100c6 0x10ac3484bad8962) (w 0x2be41f34baf8d1e 0x175a5d8cab50022 0x1dd43554337866e 0x1a8425b860e8eeb))) (q (q (w 0xe944814bb392ee 0x2c00a8558976b 0xb3431a4bb78022 0x9a44fa4bb986d2) (w 0x1a8425886e49777 0x3844464bbd8fc6 0xe1c04f80d0911b 0x4400588b6977f)) (q (w 0x2f0609585c4916f 0x29325e1c1d91565 0x1ad25e2c46d0342 0x121a5e3c6f10746) (w 0x2ef2181c4850606 0x2d6a5e4caaf1556 0x12c457e4b5b802a 0x2f2e0d0842295fb))))) (q (q (q (q (w 0x19223a5c74b0b81 0x1ec42924bcd89de 0x2f3e27586488f63 0x192245dc15d1175) (w 0xf0c5594bd19376 0x2f4e1d285c09567 0x2ad25eac1a108d9 0x13a43514bd78322)) (q (w 0x9945414bd98d4e 0x1c4400a835497b7 0xb341bd836c97bb 0x2f861328af897bf) (w 0x1aea5f1c7350d75 0x1bda5f2c6ef09de 0x2f725f3c5350a56 0x56c5ad4bdd95f2))) (q (q (w 0x2fa609e829a96b7 0xcac4154beb843a 0x1d565bb875497db 0x22e25bbc4e50b05) (w 0x1aca45ccbb115f2 0x2ddc2c94bef89ca 0x2dde25586948b27 0x142a5abc25716ad)) (q (w 0x4c4329450b9396 0x13cc31d4bf18b66 0x13b435c4bf389d6 0x166a276cbf30c5e) (w 0x16d25f9c5a709e6 0x18125fac5a709d6 0x289a5fbc61109e6 0x1b4c45b4a27802a)))) (q (q (q (w 0x168c1c28694916f 0x270627789c097f3 0x18f2513c6b1144d 0xe142b74bfb870a) (w 0xeec5fc832d0b22 0x1e1c2864bfd8772 0x2ffe0e58b408f0f 0x30062d2812f0b01)) (q (w 0x15c259ec5871679 0x2ce659c8595025e 0x282601c26517fd 0xe1437e4c058116) (w 0x2fec2cd4c078b72 0x30261d685d697f7 0x302e2e283ad0d2d 0xef41dc83a31361))) (q (q (w 0x2ff41d18c069363 0x16e41be86aa980f 0x302660486fc981b 0x1e224d8cc071361) (w 0x2ddc3424c078fde 0x1a6425a86b296ef 0x30461be85ae981f 0x304e35d84ab0d31)) (q (w 0x174a60ac1250b89 0x90260bc5b3024a 0xd840504c1981c6 0x1c42050c101020e) (w 0x98c513436193da 0x24860a289209837 0x63260ec0251099 0x5141c8418d828a)))))) (q (q (q (q (q (w 0x129c25486e48723 0x308625786f8983f 0x1b9a611c8cb0b9d 0x1bd260fcc1f1842) (w 0x1a4a610c6f3094e 0x2bea257c68d095e 0x2bee008815b0016 0x30963528a130d09)) (q (w 0x258205dc9830175 0x13cc343496184ca 0x2a1c31749838c56 0x309e1d685cc950f) (w 0x1e222e6c5cd176d 0x12c449d4bb7984e 0x30a625486ce984f 0x30ae2d9837d0d49))) (q (q (w 0x1a92616cadf0d45 0x171a617c6e3096a 0x18b2618c5cf096a 0x171a619c59b06fa) (w 0x2d7a61ac59506fa 0x10fe220843f061e 0x11060e68bd50531 0x1e403f82e90071)) (q (w 0xba613187cc8073 0x2c4a039c02100e5 0x39c55247cd8166 0x2a961308bba81cf) (w 0x8ca0c6c18d01e1 0xfc4584233807e 0x2c4e09a8b8c9163 0x2bca5afcb2117b5)))) (q (q (q (w 0x5643d44af389de 0x226e048889a8f53 0x6ea420c52f1081 0x12b45d241bb84ee) (w 0x1f8653287e0971b 0x2f0a41ec4eb1079 0x14c42664ba589d6 0x2eee29384ca899b)) (q (w 0x115a407c277101d 0x56421d44578276 0x1d860ac87608877 0x133a29fc52b0a7d) (w 0x13a457e4bc38952 0x264e01f899295fb 0x7b2201c1590805 0xfc59941ed87a2))) (q (q (w 0x2106225884087a3 0x2e9241ec4b91079 0xfc5724b338972 0x203e299880e95cb) (w 0x1d82117ca65045d 0x9a42014761839e 0xaf615e898c8807 0x2ad2222c0b90889)) (q (w 0x4bc2cd498d832e 0x10ac3624ba58aee 0x16c4278859a97ab 0x30de155848497b7) (w 0x30e631783a70b7d 0x1b2c3648c070d99 0x26ec16686b2980f 0x53453a4c3b86da))))) (q (q (q (q (w 0x56c0058011002a 0x173c06d86b2987b 0x18b41bd8630987f 0x1b8c22986908c5b) (w 0x24b446a47018e02 0x1f6c20d492d8306 0x113c3744c4182ca 0x2e8c3514c438de2)) (q (w 0x1b0c22986889747 0x311e2298696988b 0x1aaa5b8cb71006d 0x1dba624c6cd06f6) (w 0x113c35a476f84c6 0xf0c5874c4b8d66 0xe8c3594b0f891e 0x313e0df8294989b))) (q (q (w 0x87414d4c5184c6 0x3156228868c98a7 0x1aca623cc470dd1 0x1b1a62bc63509e6) (w 0x316637a86a506f6 0x1aea316c62d0c79 0x13c43624c5b874a 0x69c11e4c5d8c62)) (q (w 0x5d455a4c5f8406 0x10c0d8856b18c3 0x317a2b5c1dd03f6 0x7745114c638e22) (w 0x31960b282030836 0x2f0a5b9c06116e5 0x65401c4bc387f2 0x4bc2bc40398366)))) (q (q (q (w 0x29240998a9498cf 0x1894098859a98d3 0x31b61af848898d7 0x243a127c24f0aad) (w 0x97c0084c6f8656 0x262c2e04c718482 0x31c40bd80109317 0x8fc0ee814e98e3)) (q (w 0x13ac3434c738482 0x38c2ac4c758d26 0x31e60758c7781d2 0x1672452c2451149) (w 0x13cc2f64c7b98ce 0x13cc3244c7d8eba 0x320627986b698ff 0x90a641c1410201))) (q (q (w 0xa1a642c18303ba 0x189222cc3bd08b2 0x2f4c3244c7f98fe 0x116622c852497a7) (w 0x1aea640cc810c71 0x1572643c63d09e6 0x1852644c0e901d6 0x24342a6406180c2)) (q (w 0x153422785649917 0x273621889cc991b 0x18aa4cbc99718e5 0x1912639c63508a6) (w 0x31543704a7394e6 0x138627086aa98ab 0x315422784530d1d 0x267e4cf858298ab)))))))) (q (q (q (q (q (q (q (w 0x15ba3a7c0950e9d 0x31da647c1330262 0x31de50080eb0256 0x2e7c2e081290af1) (w 0x27be41089ee9923 0x90a649cc61036d 0xf642354c958302 0xf0c55b4c9787ae)) (q (w 0x15d44e3861c956f 0x101c49f4c998c1a 0x32760ae8b3a9937 0x327e07480eb0aa9) (w 0x275a650c2290535 0x328e15682ab002e 0x16fa652c42d0095 0x181a653c59b0246))) (q (q (w 0xc1c17c4805900a 0x241422686ea85f3 0x32ae25486b29953 0x1a2432281330afd) (w 0x160c0998648995b 0x32c6099858a995f 0x253a3a0c03f0e81 0x48c2e4494f865a)) (q (w 0x278c3244cb38b4e 0x194409885b093c7 0x32de10a8800996b 0x1b1265cc03f1155) (w 0x4b42c24cb19962 0x1942096cc8f0b52 0x1a1a647c64508a2 0x1fb265dc6b508a2)))) (q (q (q (w 0x114c32747ed861a 0x27043624cbd8c8a 0x32a434749c18d12 0xf044514905920a) (w 0x1a3425b860c997f 0x2f565ea86c69983 0x330e343832b0d6d 0x33160a1876f15f1)) (q (w 0x233a65accb50d89 0x1b14593c5cb164e 0x1a2422886c4998f 0x3ce0e480f29993) (w 0x2dea665c42d1249 0xaec4b34ccd848e 0x30a661486da92cf 0x333e324812b0b91))) (q (q (w 0x2c9e3628b270d59 0x334629a85390ca5 0x31ee0968c7b0c95 0x334e59b853114b1) (w 0x331a5e0cbc10c89 0x4ac2e94cd5873a 0xee45e0893b0ca6 0x1c7e38f865299af)) (q (w 0x33662e2893b0ba5 0x13e240ac8150d2d 0x18c266dc42b0a52 0x1c4266ec57714c2) (w 0x10244bc4cdf82ea 0xd4e1a98c6c92f3 0x1a2436287b30e69 0x90466f823e8f67))))) (q (q (q (q (w 0xeae0b383aa98db 0x2be266fca610af1 0x53c11e4ce184ba 0x10244bc873301ca) (w 0x25e65ea86cc81cb 0xa0c0dc824511a9 0xc4418387aa97ab 0x2f9c49e86cc99c7)) (q (w 0x2f9e5f28524927b 0x1a225eacbd5050d 0x4ac3634bc19782 0x13bc2d34ce58ba6) (w 0x28b42f14ce78b62 0x33ae12d81c719d3 0x1c6a3c6c4ef0f19 0xffa676c957008e))) (q (q (w 0x209434a4cef8306 0x1a5422886ee904b 0x1a5c22886f099e3 0x231e01288c699e7) (w 0x90a2a3cb070a8d 0x6cc08d8b530ad6 0x14922b5c1b102c6 0x2c8437d4b07889e)) (q (w 0x2d4e29a852b0de6 0x233a61bc2ad186d 0xc72467c2f5074e 0x33de28a8cf585e2) (w 0x33e6166834106dd 0x252267dc3a70f19 0x5d42f54cfd84b6 0x34063558cfd19ff)))) (q (q (q (w 0x96c67e878f18c1 0xc86164832099fb 0x340e37d83ad14c1 0x18ea682c1750349) (w 0xe8c5304d078e82 0x82c0dc841a9a13 0xf32685c2850506 0xeac0d88a7502f2)) (q (w 0x59450f8d0d8382 0x137a687cb470c3e 0x31944c34d1191be 0x19ec36b8bbd02ca) (w 0x2d1c30f8655043e 0x27745de4c658712 0x9e2689cb470c3e 0x2ef42a981650bb6))) (q (q (w 0x187c68980b70172 0x343c5de4279968e 0x343c423858e9a1f 0x16d409886a715c2) (w 0x187c63286c90442 0x2f22570c279168e 0x1bca5e4c1c30872 0x229450f8bc915c2)) (q (w 0x2d1c30f82210b6a 0x1b2429082790416 0x144c4014ae198ca 0x16d4098820b0a42) (w 0x2d1c30f82790442 0x28ba5e4cc650d92 0x28be5e48a1f02ee 0x6c211dc1dd0475)))))) (q (q (q (q (q (w 0x5d411d8553004e 0x6e42ea863b048a 0xa1c3f987410506 0x287c10585210a26) (w 0x9e411085b50262 0x31943648b470c3e 0x8ee5178ae10df6 0x319436485211149)) (q (w 0x9e411085b50416 0x18ea452cb470c3e 0xa1c3a081b90f0a 0x4c410585210a26) (w 0x187c13c82210b6a 0x1bec63286c9168e 0x8ee452823b15c2 0x1bec11d81751a0d))) (q (q (w 0x287c105851315c2 0x9e411085b50262 0x31943648b470c3e 0x10e44dc423b8712) (w 0x16d624e88c084f3 0x1d0646d819d10f1 0x33a3c2c431155d 0x3f403d48a58fd6)) (q (w 0xfc018863a9373 0x2b86034891e945f 0x24024d5c0eb1355 0x144440b4901801e) (w 0x22c0f548178a3a 0x31961c283b89793 0x2d4e2988b530df1 0x1eac67185f305f5)))) (q (q (q (w 0x10cc4a38a7d125e 0x13b41a58acf143e 0x364071898a8be7 0x262e02e83228f57) (w 0x2cc4bac9750c95 0x195432489bb0c8e 0x191c50085df112a 0x225605280b70172)) (q (w 0x1924325837d1539 0x4ec2ce4ce38242 0x7740a64ce399c6 0x341e103820502c6) (w 0x192a0d7c9d3035d 0x4540184d0f8746 0xfc31280b71a27 0xfc68986249a2b))) (q (q (w 0x15e40e486529a27 0x192456589ba9a2f 0x1954059859d014a 0x344c05c8a0110a2) (w 0x2382565c03f0c4a 0xd0463886591a1e 0x2254328864d0c92 0x2e45008d150bbe)) (q (w 0x191401f86251a26 0xd541e0887a9403 0x5cc32885230a3a 0x280432a81df0c8a) (w 0x345468988951596 0x21ee324803f0c4a 0x189244ac1670ea1 0x192c324803f0f56))))) (q (q (q (q (w 0x1fec53686508f57 0x174324803f0c4a 0x1914033857900d2 0xf344b989a09403) (w 0x148428e8a010782 0xd0423a803f0c4a 0x28063d5864b0c92 0x1eac50089551485)) (q (w 0x1d423d5c03f0c4a 0x2b2e4268a0182c6 0x17041d28ce319bd 0xfc312851701c6) (w 0x2f7266fc1210c92 0x337c671cc6d103a 0x21ec56580310c9a 0x1eac32a803f0c4a))) (q (q (w 0x343c1d2874a9597 0x2b2c325474b807e 0x4843a58a349597 0xfac0d6884d0062) (w 0x29242bc80e912de 0x18943258acb00ce 0x1954324887b007e 0xc23a5c6450f56)) (q (w 0x1d2c32347ab8222 0x21ee27585248e97 0x22ee0fc88bb06dd 0x249251ac71508dd) (w 0x190c326879f0e2a 0x1d6c3258cd1146a 0x7c4547891e946b 0x334424181990326)))) (q (q (q (w 0x2a3e51a87cb0c96 0x494323837d076d 0x1c0c26d82210b3a 0x190c3268507073a) (w 0x17043e5864b064a 0x181c3ad8a3504d2 0x27c432843b7951e 0x19544c384c902ba)) (q (w 0x127424b84d3066a 0xfdc5478607076e 0x97c241846d0c9e 0x145428981930332) (w 0x190c51a864b19a2 0x290c3e5875b0c9a 0xedc13c8a42876f 0x1d6c3258cd1146a))) (q (q (w 0x142413c8b36876f 0x14e429b86c70eb6 0x295c34d4987876e 0xc2436283c30d5a) (w 0xb1c1e586c90322 0x123424e8497166e 0x236c50186c3130e 0x1f2c289851108de)) (q (w 0x1b1c33486c10eb6 0x236e1db85390a6e 0xb346638cf70849 0x1ab434d83250d12) (w 0x1cfc3ac85390d86 0x16d424e8b3715ce 0x1f2c4b383b30f3e 0xc3429b86c70eb6))))))) (q (q (q (q (q (q (w 0x14e436086690e06 0x245a2dac8db076e 0x1e34362842505e2 0x2cdc36481910682) (w 0xb9c344897f092e 0xb9e33486c1124a 0x204436285ff0d11 0x1b0c2da88570796)) (q (w 0xc9424182690f52 0x1a6c35682e70f3e 0x1d6c3e585370d8e 0xedc29c86690d82) (w 0xedc29c8b3711b6 0xb3455b86c485cf 0x11b436184c907ee 0x2cdc0cc84830326))) (q (q (w 0x1b2424e83350d12 0xe7442b850d0a0e 0x1d6c3e5851505ce 0x14dc36386690d82) (w 0xedc29c869b11b6 0xede02e891e85cf 0xb2416683f30d85 0x145648686c28993)) (q (w 0x14dc3638439166d 0x16d63ad82e70c96 0x334429c84391485 0xb9e3ad82e70b6a) (w 0x1fa2dac8dd01a1 0xbea3acc0570392 0x2c4fd475b860e 0x1f2e57687a98022)))) (q (q (q (w 0x236e0e189e1123d 0xa9a4bfc0a71375 0x29c3034987880e 0x266c40249e18b3a) (w 0x27ee13081a2900b 0x8ca47ec8fd0af1 0x3c17d4a0383b2 0x2a3e3898674946b)) (q (w 0xba55bc9070c6d 0x2bb62038acb854e 0x331e00980170031 0x2aba668c40d08e1) (w 0x33de21c8cdf8386 0x3ac6384d0f963e 0x18c440985ca98e3 0x1e7a409c2e70c96))) (q (q (w 0x12a389c42d0e26 0x18aa182c421060a 0x256c122825f16f6 0x143c2d185c50246) (w 0x136c206820b0442 0x2c7c21c865d09ae 0x344e4698c5496f7 0x97c68ac1c31459)) (q (w 0x344c5c7862b1a33 0x125c1e584af0d26 0x191432e8b1f16f6 0x1492257c2e71a1e) (w 0x3304322860d04ee 0x2dee1738d0f095e 0x2644ad825f03c9 0x125c2428487163e))))) (q (q (q (q (w 0x2f044544099895e 0x2be4287868904f2 0x2aac42b840d073a 0x19741e587c1092e) (w 0x2dec62a842d05ce 0x344c58f440d9a1e 0x10366878b7b081a 0x260a5bdca0718e9)) (q (w 0x2e3e5558af904be 0x12bc2168b7b0796 0x2c325bdc40d1a1e 0x10345bd856d0132) (w 0x77c4c140999a1e 0x103624b8487140e 0x2be2503cb1d18ea 0x281c1e58b8f0866))) (q (q (w 0xf1c2064a07963a 0x10365038b1d18ea 0x2f52503cbef0dd1 0xb741f74b0d8306) (w 0x5e455a402f805e 0x24bc024875a85bb 0x1c02497c4bd128e 0x279a58ec905078e)) (q (w 0x28340da49e782f2 0x2e3e0bc8bca96f7 0x2f2e4ae8c630529 0x2fbe13d82e71619) (w 0x17aa631c3e90361 0x2e040d883e91226 0xcc04049138306 0x314c02d4c7580ca)))) (q (q (q (w 0x4243234c5381e2 0x16940e28c528213 0x4840c685c7024a 0x2d5c2f5418d8d36) (w 0x4240c6c121031a 0x2c41df874c8213 0x38c033811f1626 0x171c34d81310b4a)) (q (w 0x63407886470212 0x171a084c1210d3e 0x4a460086471736 0x4242c0869b0266) (w 0x6360de88408213 0x20407b8025019d 0x191a07bc0330106 0x9742f549e993d2))) (q (q (w 0x2c4c5cc811e96af 0x50407180670812 0x186a204c05b16ae 0x21e25ccc6a30972) (w 0x22a60848b811152 0xe9435589fb0b8d 0x2e124fdc39d0746 0x286c34289fb1152)) (q (w 0x16c39785130212 0x22a63078b471766 0x1a6a4fdc3330775 0x6fc46a48a99152) (w 0x17ac5a3c17504ae 0x95c2f54b858cc2 0x300611284de9737 0x1492629c4831a29)))))) (q (q (q (q (q (w 0x17ac12f86ab09c6 0x2e1417386a30892 0x343e5c784469983 0x33041e3827f0306) (w 0x16c4548b851392 0xccc34d4b8588aa 0x1e4c4a089ca9983 0x1aac660882a9a37)) (q (w 0x1ee4660caab0d46 0x6e40e0819d0b02 0x31b458d81751212 0x1a7c3308b850bd6) (w 0x22a42924b8580b6 0x45c44a8b7a9a3b 0x1a7c4e48031022a 0x13bc34c4d1f80b6))) (q (q (w 0x347c35188a90a4a 0x11245c286a90a5e 0xc841f94b858d46 0x29f40ce892c8643) (w 0x60c3dc85eb0342 0x115402d8b85078e 0x4243b98bd494fb 0x191c4e482e702ea)) (q (w 0x16c33085eb168e 0x16042118cc0970b 0x6e40cc8b65033a 0x17ac0ba8b851522) (w 0x1a6a5b2ca7d00b6 0x1a6450486ab135e 0x70411e8581153e 0x15b40c181090332)))) (q (q (q (w 0x29f45b285eb00b6 0x2d942b681831522 0x26be3538a7d00b6 0x2a4421183e909bd) (w 0x25240cc81a10362 0x82c02d81830bd6 0x9f422e4a098ee6 0x10ac26d848d09f6)) (q (w 0xb9c50486a30892 0x1aac32387730416 0x9f64d7847509c2 0xdc434d88970d31) (w 0xb9c08486ab04fa 0x10243fb85c684fb 0x1a6c1dc88470b02 0x149222ec10906e2))) (q (q (w 0x240c34248478892 0x171c084869b0fee 0x225e22585248fef 0x1a6c199883f08c5) (w 0x6f41428255031e 0x1fdc07784090b02 0x169413e84f508ba 0x1dcc108820f041a)) (q (w 0x4242f4869d0416 0xb9c02d822d0c1e 0x211a0c7c6471392 0x198458686a317b2) (w 0x26bc23a818f0212 0x22a417389c90c8e 0x112468e418f80b6 0x1a6a106c6a309d2))))) (q (q (q (q (w 0xeb44fd420f8a6a 0x171c680820f0212 0x1a6c09f85810272 0x83402d84750062) (w 0x8364d7818f041e 0x83e4e881110e15 0x83a12ac895036d 0x63c02d820d1736)) (q (w 0x8360c18810831f 0x1a6a107c66119d5 0x83c352427d8a62 0x1a12107c05b031e) (w 0x1a8c454840991d6 0x63c352820d17b2 0x83c4e4827d00b6 0x16c67f8a90841b))) (q (q (w 0x83e0c786a51702 0x1aa41078c530bd5 0x1a9402d8661041a 0x24fc460420d831e) (w 0x9f635484070cc2 0x198426a883b1221 0x2614544445d8d52 0x1aa4106827d08ba)) (q (w 0x27a213ec18f0d4a 0x11c40dc81c71392 0x11760c786a50212 0x23545cd87731775) (w 0x198402d83f708ce 0x12ec0c786a51152 0x1984017845c88c7 0x16c0c1842308c6)))) (q (q (q (w 0x293222ec5270976 0x191a128c46d04a2 0x4240dc81c7101e 0x118e0c786a50c1e) (w 0x1fe226ac7730995 0x118c46a82511736 0x1a9402d88a90cc2 0x1aac29384bb031e)) (q (w 0x12ec45484d489d3 0x2e6c45a87b489ab 0x1aac22e84e88bd3 0x191c3b987f289d3) (w 0x6d2307c4bb0212 0x17a426a47f3912a 0x5d42318a4d07ee 0x149c4b8845d09d2))) (q (q (w 0x1a9402d88a904fa 0x9f610686ab031e 0x2a440c18ba30a49 0x22a417389c904e2) (w 0x834270818f00b6 0x5d44e1420d84fa 0x2a440e3869f08bb 0x1a9402d820d038e)) (q (w 0xf2a106c27d031e 0x16c10683cd1226 0x21c2106c18f0d4a 0x14ac34d427d8426) (w 0x1144277817088c7 0x198468c85ea82e3 0x135602d818f0d4a 0x293a270cb9b00b5))))))))) (q (q (q (q (q (q (q (q (w 0x6e416a8a910ada 0xa0c142820b0ee6 0x118c1068109082a 0x63c35284d50d56) (w 0x1384323805b048a 0x4243ff8a9089d3 0x91426a86ab08c6 0x1a8c0c184e10c8e)) (q (w 0x9ca293c05b09d2 0x2d5c29383c7171e 0x138402d84d5041a 0x2722270c4e90d46) (w 0x138602d84e11736 0x2e6c5ab860f0b8d 0x63c02d87c30d52 0x83a274c4d50d56))) (q (q (w 0x1a6a107c4e907ba 0x272412c85c71312 0x914270848d041e 0x83e26a86ab00b6) (w 0x1a7c018811118d9 0x1022270c20f00b6 0x23540c186a309c6 0x1aac23188a90cc2)) (q (w 0x1384107805b09aa 0x83e0c786a51702 0x942138c18f04e1 0x3a4484425187f6) (w 0x2684518873287f7 0x6c40d9802707f6 0x135410782510306 0x63c3528661041a)))) (q (q (q (w 0x270a02dc05b04e2 0x3264303418f84ba 0xfc0188604841b 0x9c65e78654841f) (w 0xfee1b983790aad 0x2ca2204cbd70531 0x5ac0db44638896 0x1386229852489ab)) (q (w 0x1662274cad70b79 0x13fa293c5bd024a 0xda227fc24909ce 0xf1c1f3454f8a9e) (w 0x6640c9856a8bd3 0x265a307c679116e 0x327c30781630cf2 0x66445b460f82c6))) (q (q (w 0x294c0c0860f0362 0x15540358c928ee7 0x1dcc30786d31296 0x1f0e4f987d48c1f) (w 0x2e42aa8c9f1929 0x7f43fbc60f016e 0x15a435b47f98c1e 0x2cc2d986a50706)) (q (w 0x1bcc30786f5014a 0x15a63fb81df1842 0x2d123fbc1810889 0x1dcc3fc860f0cf2) (w 0x18f410986248c1f 0xb9c3d685248ee7 0x1f145af87c68ff3 0x10e43f047ff85ce))))) (q (q (q (q (w 0x20ee2598b82901f 0x2d42294c529112d 0x25740df817504ae 0x211e05b894a907f) (w 0x21c631889a90b35 0x2a8a454c37b0771 0xb342fc48b58282 0x287c2758a269213)) (q (w 0x244e1308c189223 0x1c4a4b8c25f143d 0x24421a7c34f1996 0x244c2e447138386) (w 0x13ac1a586ad0256 0x13b456781830be6 0xa5c10e89489313 0x4844c4827104b6))) (q (q (w 0x13b456781830696 0x152c4db8a229313 0x1ac41ffc25b07fe 0x27ea4d7c1830cca) (w 0x74a4e4c511073a 0x26244d789c9128e 0x152c38986b70696 0x13ac2768665159e)) (q (w 0x13ac356806d0be6 0x70448847138be6 0x19942a587130b06 0x13b456785f309d6) (w 0x244612f89108e27 0x1c4e276834b0e26 0x24461a5891109d9 0x13ac020806b0bd9)))) (q (q (q (w 0x24444db870b0be6 0x251e2768acf0306 0x1c440b283cb14fd 0x184410881f29313) (w 0x251c38b815d1312 0x1474488823d03aa 0x13ac358834b0a32 0x13b456781830be6)) (q (w 0x9c228ec71317ea 0x13b40c1851d07fe 0x19943588acf0696 0x1ab2138c5f309d6) (w 0x1c4068434b93c6 0x114546407181a6 0x13ae13088ee87ff 0x27aa0c3c1870bb9))) (q (q (w 0x3d44dc44ed86b2 0x51e0a3808281eb 0x147636688750d2d 0x1c42117c703045d) (w 0x17ce0d885dd8386 0x3234227842d151d 0x26ea227c54d0fa2 0x12c42f6834110b2)) (q (w 0x154c0fe80a503aa 0x9c44fb81df03ba 0x2acc342471383be 0x1a1c349868f0d1a) (w 0x15ba3e8cbbd04e2 0x12c411d485986fa 0x23be138852490eb 0x191a488c8750a49)))))) (q (q (q (q (q (w 0x262632a894797a2 0xee2389c0b90e25 0x1f5c1b549af8fde 0x30ac36347d789c2) (w 0x3ac08e83be9373 0xe3426e47138e26 0xafc1ed82c507ae 0x7f605981fd0e26)) (q (w 0x137661d89bb0d0d 0x192a389c8750d09 0x130c36349c9942a 0x274c2b549d18942) (w 0x4c0bd80e70482 0x88455c40e781d6 0x214c073456b8fca 0x3ac2b5871102f6))) (q (q (w 0xd043c6856481cf 0x96c3c7871082f7 0x112c427478d907e 0x2cf45b683330d9e) (w 0x15a41ea86db0d82 0x1f1441f8bcb038a 0x71c14a81b90f1a 0x29941e24569852a)) (q (w 0x2c3c58c484f838e 0x2db422384a70d9e 0x180c50f8af906c2 0x213c0ef81d50e22) (w 0x1e3441f8569046a 0x15a60c18422888f 0x2bd458b84a70fe9 0x87450f8b3714b2)))) (q (q (q (w 0x77c3e284470416 0xd82223c78d107e 0x20fc22384bb043e 0x1e363ca8b5a888f) (w 0x111c25d821f13da 0x1e36223878c8feb 0x287c1228259176d 0x1b7c3ca83d5110a)) (q (w 0x1b6c1ed83d91656 0x1e5462f82948f2b 0x1fd4223878d0d82 0x1e560e38a648f1b) (w 0x1b3c3ca87390da5 0xe1450f84a70e8a 0x1b042d688850a62 0xf6c0ac83d70db6))) (q (q (w 0x87410587f507aa 0xa2c11e43858f1a 0xe1441f89c3156a 0x2d6a1c2c4470f1a) (w 0x14c41dc444795c6 0x4843b88bdc894f 0x111c10e8ac9094e 0x1424286839d093e)) (q (w 0xa2c5ad44478f1e 0x9941338b611386 0x1c8c58b428b888e 0x71410e88b7167a) (w 0xf644e18b5b038e 0x45c0d944478516 0x127e3b881bf032e 0xee2145c28b088e))))) (q (q (q (q (w 0xe743b881210f8e 0x99424f850d1592 0xeca223cae3043a 0xd7c22384030fda) (w 0x99424f85090a1a 0x2964145867f037e 0x1dbc52c428b8516 0x5141a28590888f)) (q (w 0x1aec1d184470242 0x51614586fd0f8a 0x1f1435d813d1361 0xd1609f81210516) (w 0x2b24223c21d0ebd 0x1bf43e2889f070a 0x7144da449f8bae 0x4a42db8591043a))) (q (q (w 0x175c1a2849f024a 0x111a0a2c28b028a 0x2e5c5a643458242 0x4841a28b3900ce) (w 0x12a449d8b1e868b 0xfc090876f167e 0x2be445b8b6d13ea 0x4841a2876f165a)) (q (w 0x319458b43458eaa 0x2cfc6148462888f 0xf5c3ca86d30e8a 0xe8c223821d16b6) (w 0x27d43018af9007e 0x1c0459444478eaa 0x5141a2844688c7 0x111e1c2828b0f8a)))) (q (q (q (w 0x207224fc3850c59 0xa6c14a84a7822e 0x127c1dc46cf837e 0xd143e2863f0746) (w 0x127e1c2828b028a 0x22640b2872b08c5 0xa640c981a10362 0x26ba231c1bf02b2)) (q (w 0x2fac56184630272 0xe143aa81450f8a 0x9d2231c1bf0516 0xfc231472382ca) (w 0xa2c1a28447093e 0x29c21a2c385028a 0x5945bd81b10326 0x1ada223c1bf02b2))) (q (q (w 0x14942948c4b139a 0x32ac3aa86bd0d66 0x5141a287c5088e 0x1bda0a2c3850516) (w 0xcac56e428b8656 0x87c36744479372 0x22620a2c14508c7 0x127e5bd81b3032e)) (q (w 0xfc1c283450c5d 0x225a0a2c463028a 0x1b3436184e70952 0x19a40df8ae30836) (w 0x1b2c1c28631007e 0x51436384630f8e 0x12a456184ce8837 0x139e36586c30e0e))))))) (q (q (q (q (q (q (w 0x13c401f877d0a49 0x6c40bc86c50892 0x82c10e84e702ca 0x6fc3e386c70836) (w 0x118c1c281450c62 0x6fc0ac849e843b 0x31143918cc88837 0x10e43c3895a893f)) (q (w 0x1f143ff82650806 0x127c18f86c489cf 0x6c419281790d12 0x6fc0ac889908de) (w 0x118c10e841b00ba 0x2c1c362441b828a 0x106c5ae84310d86 0x1ab41c28631007e))) (q (q (w 0x19a4231821d09ce 0x106a10ec1bf028a 0x87425486c316ba 0x51423186cb0d5a) (w 0xe140a286311722 0x8765c88630828b 0x2d6a1c2c145166d 0x87e0a2821f0ad6)) (q (w 0xe140a28345144d 0xd1608e8206828b 0x18c20a2c21f0289 0xd0457e421f964e) (w 0xb541c38224870b 0xe1e3b0849911e2 0x220a20dcc330771 0x59453a800713e6)))) (q (q (q (w 0x127e4c3867888c7 0x2a241ad87eb0719 0x30cc44442d585aa 0x11740d9435b8b36) (w 0x14a60df8b1e89cf 0x33f4555898d11a9 0x9dc3a581f104b6 0x1b3c60583ba8d9f)) (q (w 0x1a2c32e85170a52 0x4e4090803f0c56 0x1f7c344813f0942 0x14a613b874b03e2) (w 0x43c08688950e2d 0x14a45fc83bc821b 0x4fc09085170942 0x7c43ef813d0d12))) (q (q (w 0x270a250c2770e96 0xf1403585e71636 0x71c518868b09ce 0xfc31582770e96) (w 0x1c5a250c60d0942 0x58c4ff44e79402 0x18ac32e80e913be 0x2c7a294c4a1007e)) (q (w 0xfc315852912aa 0xfc54d862a8a53 0x179c07481dd0412 0xfc315852900d6) (w 0x151c20745298942 0x14a400380690ea2 0xfc315868b0942 0x1a541c184dc8a53))))) (q (q (q (q (w 0x1a14290824303fa 0x1a4c05985a3014a 0x6043ea80eb10a2 0x179c034803f0c56) (w 0x128429480b9016e 0x128624b80ba8707 0x30720fec1fd040d 0x2be43cc4027804e)) (q (w 0x14a60c984dd956a 0x21a22a3c1df10a2 0x1b3e0a781530556 0x255a391c71b1136) (w 0x7f410145478a8e 0x2c6412f81d683fb 0x1e1e3fb88508e73 0x1ce438d81751631))) (q (q (w 0x33b43914739959e 0x214405c87a48e47 0x1ce639c84ef159e 0x1c8a3c6c3d91319) (w 0x2b3c39c80b90a52 0x1c8e1bd84cc8a53 0x3ac074846506a9 0x2b3c294884d0a8e)) (q (w 0x1ce61ce88168a53 0x1ab2294c5290e49 0x2d4c17347959602 0x121624b84848f33) (w 0x240204ccb210131 0x5dc57047df8026 0x1fde29a89fa8feb 0xe0a227c00d089d)))) (q (q (q (w 0x29b41c147ff947a 0x20fe6898700902f 0x8ba427c98718a5 0x325c419422f94ca) (w 0x2216153893e9067 0xe0a3cfc78f0f3d 0x28fc1c1488994c6 0x124e2498382912f)) (q (w 0x273a44ccab10705 0x12c443d489b9692 0xbe153802e90f7 0x2ca23d4c15b0f51) (w 0x50407b489f8956 0x50625a84e081ef 0xe0a1c3c987070d 0x22041c144e194d6))) (q (q (w 0x235629784ce9103 0xefa29bc5371a15 0x14e422c43bf81d6 0x1ec617387b088b3) (w 0x1492478c2e719ad 0xb9c14245338a66 0x60c0d9428584f6 0x113e009844e9203)) (q (w 0x13fa297c52f1785 0x261c64d44ff8a5a 0xefe03483be8a5b 0x1ec201cc1c10071) (w 0xe1c52547b18e96 0x1b321c3caaf10f2 0x2f34328487790ee 0x2c642778a26927f)))))) (q (q (q (q (q (w 0x255e0eb823d04be 0x2b3c4ab817509b9 0x19cc278862692af 0x255e4ab8724931b) (w 0x184a4d7c25f15f1 0x2e724e6c61d1426 0x36c2e549e9837a 0x14a40ef872493d7)) (q (w 0x6fc40e82988a53 0x172c50985d293db 0x27ee0df815a93e7 0x1b343188cb90d59) (w 0xef44368c0c93ff 0x15345ac85e69403 0x23fc55e86611413 0x1fd40b1832500ba))) (q (q (w 0x64c48f81b10906 0x28560cc81a108de 0x32342a987e313e1 0x247a3f1c54d0aca) (w 0x1f8a4f8c193023a 0x27c410281dd01ce 0x58c0ae825f0ad2 0x11b41fb81930362)) (q (w 0x28541e581a10332 0x30fc5a140e78906 0x9bc2578b590c6a 0x3343f6838d0206) (w 0x3c408b82bd0676 0x120c122814516aa 0x1cc02e8925033e 0x11bc1928193123e)))) (q (q (q (w 0x2540ea81a10332 0x81407381eb0116 0x2822073ca15159e 0x17403489f7016e) (w 0x39c0d88163064a 0x247c23783cb0846 0x6840cc8a150326 0xe8c2d340e78906)) (q (w 0xef41dd837d181a 0x11bc1ff891e833f 0x64c0d084250332 0xffe635863084df) (w 0x22e2257c16507e9 0x2d2c52347e391a6 0x5e450e8a7f0bd2 0xf1c3f188b916da))) (q (q (w 0x11bc54684248fdb 0x10c40bc873d0386 0x203458481b291a7 0xc145eb846e901b) (w 0x229a184c309085e 0x50c3b7442f8436 0x229e0bc85e88287 0x184c31884b70e1d)) (q (w 0x2a4225bc6ad0d86 0x282645c89f182f2 0xc2e18a830b0841 0x6da18ac80d07cd) (w 0x1af2406c7fd02ee 0x25e40b84a1595b6 0x288e35686890d8a 0x1a5c37b8a150a39))))) (q (q (q (q (w 0x28c642f86028a3b 0x32923b9c7730c09 0x20642ce43098612 0x2066325864f0cae) (w 0x1b2c51eca130de9 0x102411e4a3f8d2a 0xc943a0425784ae 0x68c0d08856948f)) (q (w 0x292e0e08b7290af 0x1a22527ca130d6d 0xe8c34b4a53877a 0x29ae3bd881294c7) (w 0x8601180210369 0x18fa536caf30c6d 0x94e3ec85bf04a6 0x1b9a3ecca630d0d))) (q (q (w 0x109a531c69508a6 0x1dda210c4210f1a 0xf041e5847d03aa 0x26b4311442788ea) (w 0x3c40a2805a88fb 0x186405385ae81e3 0x9c245ec8bd06d6 0x49c2c249ad939e)) (q (w 0x49e64885cb0c96 0x29c621987f11555 0x273a53ec13d1285 0x1d54319872514e2) (w 0x9bc4214a9b84e2 0xf1c5ee8aa50766 0xecc5c589ac84df 0x1074555826f06b2)))) (q (q (q (w 0x1f454d83070e4a 0x9c43198755092e 0x1c945c58af884df 0x1076138849700fa) (w 0xecc1838a71144d 0x9c43928359083a 0x333220ec26f09e6 0x31fc13485c9199e)) (q (w 0x1f42888be1144e 0x125c13784f30d5a 0x9c420e87930416 0x2aac219889a84df) (w 0x9c4392841d04de 0x10761e3842084df 0x34a137c26f0ea9 0x215c4e742ef85de))) (q (q (w 0x9c43aa826f0ed2 0x25c04a874884df 0x4c45c883fe8ed3 0x321a4d6cc7f17e6) (w 0xfe446a4a9b84de 0x2a6c64082130a32 0x14665fb8c5718fe 0x41411f83631809)) (q (w 0x23560b98af2820b 0x256254fc167036d 0xdba032c0650066 0x3061a0897b0182) (w 0x12a1b7cc1f0a49 0x11442e84aa38a02 0x2ac6022875a954b 0x23ba3d8c93f0f61)))))))) (q (q (q (q (q (q (q (w 0x2a942e2487590ea 0x1714123864491df 0x2af61e08b329567 0x21260a282671091) (w 0x8462d382110c91 0x2c7c45c84511631 0x254045810295b7 0x28ec349410383d6)) (q (w 0x1a1613886850d0e 0x28ee2e98c230bad 0x1a123cbc32f0f2d 0x4cc2c846858e26) (w 0xe944cf47138d96 0x267e1dc83bd137e 0x26fe09c813f137d 0x23e2570c4b90b01))) (q (q (w 0x160247cc585075a 0x4f42b783b906fa 0x4842c283ad0a56 0x2a540ba891e875b) (w 0x1e8c27e87e90e22 0x161c1dc837d0ade 0x23e401f85770b02 0x15e454b80ef173e)) (q (w 0x16062c283a705ce 0xc457084e311d5 0x15d42c283ad0a56 0x233c2bb43ad828a) (w 0x2b842ba43ad875a 0xeb42c082e70e6a 0x2abc18788788b03 0x7840478776861f)))) (q (q (q (w 0x233e1e3874e83c3 0x16542d4812b0b39 0x2b8609185ca91f3 0x2bd631b83c30c69) (w 0x2682580cc8f0a49 0x215c44d4b078e66 0x10b448d8ca49137 0x2c3624b8d1a9237)) (q (w 0x2bc2390c32d0e41 0xd440674af186f6 0x1b5452b869c819f 0x9c41e983cf0d5e) (w 0xf3e1bd836886a3 0x33a294c52904e1 0x25c2a340cf86ae 0xd5e0ef886906aa))) (q (q (w 0x1a762d384e50b71 0x64c0c48007165d 0x1b563da81c71522 0x15c252bc2c90bf1) (w 0x10c4212457194c2 0x14fe246853e8863 0x212587c1670109 0xdec2974b2982d2)) (q (w 0x2dc05c85588a5f 0x38406f855c9657 0x2d1625c805a965f 0x2be44fe4b4b83e2) (w 0x98c00a49fd95f6 0x2d4e60886c296a3 0x4445abc11719c5 0x260430f80310c2e))))) (q (q (q (q (w 0x29b25acc74b04ee 0x1a43ea81730302 0xe0c01f80b902a6 0x5941e68ae90782) (w 0x18e457f89fe94db 0x18dc1298bdd14b6 0xf345748a6d109a 0x148c2908517007e)) (q (w 0xf54156874b09ea 0x28e457c4a6d82ca 0x1c5c0c1806b0362 0xf1c2ed863b13f2) (w 0x2d6401f816514da 0x2ad43e14a39855a 0xf5c0b28a7508c6 0x2f5c0da4a6d8e8a))) (q (q (w 0x29d43e1802916b7 0x594257874507ae 0x12be5ac8a390053 0x13940788341084d) (w 0xf342ed88f30a42 0x1ac0a9474588ea 0x1d1438b894b0f87 0xf340b285db11e6)) (q (w 0x1d1625784750052 0x60c08b811504a9 0xe9c43988e084ab 0x95430d84af1466) (w 0x1d2c13b89810062 0x2a5a257c3830e8a 0x48409b87ad1a12 0xe0c28b89810062)))) (q (q (q (w 0xa23d6c4af0e8b 0x1ac0a848e1879a 0x268464285db0e2e 0x23843c3884c82a3) (w 0x5943ed80e302a2 0x54c03587fc82a3 0x1a446a87d48f0f 0x2ba453683c10f0e)) (q (w 0x5941c1863711c2 0xf1c5364a39807e 0xd04479842694db 0x176c536863b0052) (w 0x5940a880f11472 0x12bc2728521007e 0x2d6c0db40298f5a 0x1d740b1806b02a3))) (q (q (w 0xfc31980e101be 0x1d740b18150884f 0x34242bb44af8c66 0x47c09081370c62) (w 0xe0c28b84af016e 0x253a257c427007e 0x18c41c185170746 0xfc25780670aee)) (q (w 0x106a257c74b0e4e 0x106a3d6c121026a 0x1eb408f80b307fe 0x12bc03486310746) (w 0x145c01f8727084e 0x8043a844278e96 0x1a40038243036e 0x1eb607184af8302)))))) (q (q (q (q (q (w 0x17c41d1813110c9 0x2dc05c87cd13ee 0x5ec1c1494f8a2e 0x324c55c822a82f7) (w 0x58c035887f0f46 0x90a51cc009001a 0x7744a5896d92da 0x17c41d1817a9297)) (q (w 0x28e44a5874d0aa6 0x253c2a383cb0ff6 0x38c014874b0f5a 0xe0a0bdc745084e) (w 0x58c168442799f6 0xd0421342098412 0x1fec1ab85650aa6 0x2e405b88f313ee))) (q (q (w 0x90c10081ae884f 0x1a40c080eb132e 0x2caa0d7c0b90026 0x5ec27a81af084e) (w 0x154c1c28564835f 0x7540ee854d0e9a 0xf2c3fd84bf070b 0xe1410444278a8e)) (q (w 0xb440a9884d0ff6 0x5ec014842701d2 0x6be51c81af09ea 0x6bc168c0eb095d) (w 0xc21c2c7ab035f 0x1d2c13b861716ae 0x187c4398916884f 0xe0c17a874b04ee)))) (q (q (q (w 0x109c1e587fb0c36 0x1d2c13b8029070a 0x5ec0d78a33074e 0x6043a881b6870b) (w 0x4541c2800700d2 0x18c20d7c1af0062 0xfc28b813b0836 0xe0c28b8cdd0242)) (q (w 0x6bc090817b1872 0x4ec66e4385807e 0x145c20d43a78242 0x5ec3a58ca71872) (w 0x6bc318803f035e 0x10944c9441b807e 0x1f7c0248631033a 0x1a44fa811f02ee))) (q (q (w 0x23fc103887f02c6 0x2cc3d1803f0c52 0x2f2427e40498e4e 0x3c44bd837110b6) (w 0x12401f863b0166 0xe1407882cd0836 0x5ec0d786350e4e 0xa43a58383007e)) (q (w 0x145c09288648053 0x2c447d811e8093 0x2024076417b80d6 0xc20d7c3c7119e) (w 0x4f43af438584aa 0xfc024859b0f46 0x3bc1d1802909ea 0xa3e14783c481df))))) (q (q (q (q (w 0x235c147810d0481 0x51407780310306 0x1242d740ef8052 0x3bc31a8031027a) (w 0xe8c0148145007e 0x1740d583208093 0x514024805a81df 0xe142e740498052)) (q (w 0x4360a280310272 0x4e401f876f13e9 0xfc08685bf0052 0x6d2024c0490052) (w 0x5140e2806702d6 0xfc1ad410d8012 0x2b441f343218a42 0x18b44a1875f198a))) (q (q (w 0xc843d1813d133a 0x3c0868577065a 0x18cc1ee83a309ea 0x16c166803f0c0a) (w 0xe0c0248029028a 0x18b45068942821b 0xc844ce813d0c66 0xfc30283a3065a)) (q (w 0xe0c024805b059a 0xa40a2810d1452 0x15dc4f389f48643 0xfc0868a290642) (w 0x2402086c029028a 0xab45834321941a 0x1ac3fd83cb021e 0xc446b832100d2)))) (q (q (q (w 0x51402483dd021a 0xa3c38540498052 0x235c19088d7021e 0xa431881450062) (w 0x2eaa024c049007e 0xcb42c0410d8326 0x25ac5a085ff0b7e 0x18e4203810d0c6a)) (q (w 0x18dc1c183f711ca 0x28940df805b0092 0xfc3188029028a 0x65c1db82d28643) (w 0x514220846d027e 0x22fc31c42d3837e 0xe8c619832105a6 0x145c3d18a250c62))) (q (q (w 0xe0c01f8049028a 0x259431842d38052 0x16fc61c89b50b02 0x5141c18c51037e) (w 0x12431b82d30052 0x5145124321807e 0xd6e01483218642 0x18e40e38bc50f69)) (q (w 0x12401f84f506b6 0x1b521adc2d30052 0x18e21c2c145080e 0xb4c1ad83850642) (w 0xb4e01f80490052 0x18c42df8bfb1345 0xa6c0908139027a 0xb4c0148321807e))))))) (q (q (q (q (q (q (w 0x71444b857686b7 0x18dc014835b0372 0xc821adc03f0092 0xa41ad8639038e) (w 0x110a190c03f05a6 0xc841698029028a 0x12441586c485a7 0xc409f845513a2)) (q (w 0x240c014814505a6 0x4e43f781210372 0x51416980310706 0x6ca190c02909ea) (w 0xc7c20c805d02e6 0x11544e8852309ca 0x10ac17a8321027e 0x51416980310706))) (q (q (w 0x25942c5431f8052 0x12418f85d10d8a 0xc409f81390fde 0xa427a814505a6) (w 0xe0c1d6858a863f 0xb4c018813f0092 0x145c5308029028a 0x4e43f781210706)) (q (w 0x13d40a282d30062 0xe0c28b85710052 0x4e43f7813f0242 0x13d40a282d30062) (w 0x1b0416b40498052 0x1243638669168e 0xa6014831f05a6 0x1260ba884f1521)))) (q (q (q (w 0x124114c13d0451 0x514526884512ba 0xb5e1e282988093 0x26c2190ca65027a) (w 0x1f143d9812109ea 0xc8427a81450052 0x101c22e8a908643 0x12453281450642)) (q (w 0x21144e1404989ea 0x4fc024432194ca 0x129c3da40498642 0xa6e53289c30536) (w 0x139427a852b1401 0x31545d9821f0052 0x51427a81390fde 0x102411180490242))) (q (q (w 0x65c2378325021a 0x270c0a284071522 0x1bca024c29b14ca 0x2c24496410d9216) (w 0x265a10fc1831a1e 0x1c51c429b8cf6 0x9dc30f829b0643 0xc7c35c429b8caa)) (q (w 0x64c55a431f8df6 0x18ec36b823f0486 0x1b5c630423f807e 0x154a1adc03f0c76) (w 0x9021c2c06b00d2 0xfc31d835b12e2 0xe943fb431f863e 0x1b242ea858f0d72))))) (q (q (q (q (w 0x28bc0908139027e 0x28e42a943ad828a 0x195413b80eb0c3e 0xfc31d8095075a) (w 0x2e410443ad863e 0x3ac074861f0aa6 0xfc31d865504ee 0x1bea1dbc3ad063e)) (q (w 0x1ffc01486ed19de 0x4e436485d50d72 0xeb41db8145145e 0xfc31d831f01b2) (w 0x24043ff86ec863f 0x1b2406c810f0d72 0x4e42ea803f0c76 0x1bcc0a281c7145e))) (q (q (w 0xa435c410f863e 0x18ec087879d0df6 0x58c64943ad807e 0x3ac07483850aa6) (w 0x195413b861f047e 0xfc31d86d7075a 0x187c0b185f2847f 0x8e42a9865504ee)) (q (w 0x1b5c07580e9021e 0xc7c379803f0c76 0x8d40d9410f847e 0x7741c285dd0536) (w 0xfc31d86d7028a 0xc7c379810f047e 0xd6c1808d02846b 0x4fc36485d50b1e)))) (q (q (q (w 0x9dc09086550272 0x145c11a861f145e 0x43c01f863b0706 0x1be45c6861e821f) (w 0xac0128716846b 0xa6e226886c847f 0x242a180c7310df1 0x1e64138810f0476)) (q (w 0xba18fc6c90d26 0x1b921adc741080e 0xf34376835b0bfe 0x1a9c35c869311a6) (w 0x19543b785d4870b 0x1b2409081330252 0x1bcc1c28300875b 0x1e6435383ad063e))) (q (q (w 0x287c3648693065a 0xc7e05989dc8603 0x287a1c2c1c717d1 0x163c033813f13da) (w 0x2abc11a43ad8602 0xfdc2ff86e502ca 0x10a4237846d064a 0x1ae434986ed02e2)) (q (w 0x26cc0e486c90d4e 0x163c5aa817300ce 0xb741d686550602 0xc042c786d716aa) (w 0x9c40878693021a 0x43636487990476 0x2be2087c40716fd 0x51438a41718332)))))) (w 0x8f211ac1650362 0x5c60b281b102e2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8295777898883607280199393268129810),(5,15302230151),(8,15302230155),(10,15302230163),(12,657604719695413264),(13,836883134074858718549053702214),(15,807172572689278726433099333704),(16,11812282503),(19,1094477526070321287),(20,8389353535),(23,127558852821201),(24,102816552321087),(28,6383294109016499798150),(30,119309226336310),(31,516155),(33,11812520075),(36,616566985978876829631471657051),(37,129758144512204),(45,1491030),(48,132502560841867),(50,53199119357155449502834823),(56,65288783350142316842197135),(57,14026924169),(62,134156727894237),(66,1117024664487215270),(67,65289816507427531120648328),(76,1139547611097399374),(80,56825417187140972361957516),(90,100617260572807),(93,9335151511563211866289),(96,35667554839643913395314713),(100,127008761053319),(103,7859263322892843270280),(114,8965991421517195616390),(115,9187564020133751349421),(119,70126220730626302454399055),(120,1523798),(121,132506654941329),(122,66800826086393288456257672),(123,534852967607865303783185719431),(129,73148129491845444992737420),(130,606657117106733172121756975256),(132,704545),(134,1982578),(135,76171514199766513923522731),(137,139101174431901),(147,105563586428961),(150,83572547919905),(160,4722915978654872363070),(161,106114483200153),(162,1581239),(163,62871263855890825760309384),(165,194621209395299),(166,873790146729820294),(167,873792345753075846),(168,15302181006),(169,124804368777350),(170,14905419600110310195234),(171,873793445264703622),(173,1597612),(175,4464607518428148195369),(176,1324087979945549830),(181,126456052375686),(182,59817693991661355734168767835734081606),(183,13282196222757367775281),(184,8523418181985845526698),(189,837757502091370631),(195,129205234262155),(196,1053944578930204810),(198,4464621031976145002513),(199,1026924631440097437),(207,76167935022434130166677536),(209,1139547611231649980),(215,8966176092741350686875),(221,4722659247084745785361),(235,16913350779),(240,1094501715326230675),(242,102266796662930),(243,133053390700723),(244,133053122240658),(245,133053390676114),(246,174245177351918909838624457204208132227138),(254,1121499123901980838),(260,58035339248042366504976447),(262,8855301946574262566966),(263,100066296062006),(264,864774697379110967),(270,12483256416),(271,1135039063265132731),(276,1116998822876594337),(279,1085489020795371696),(280,4501537039220809932859),(281,549471593488007194),(282,1085494516071612480),(283,105565331488831),(287,129205166858375),(293,9298023757610289201184),(294,1012665177679282903948303024157),(295,20771215883096574528309364107185029154),(296,76171219020335035184537776),(297,1135009371148263485),(298,1058472918575751231),(299,8412584595155922034848),(309,4501523500931586908186),(310,9187577558970179969174),(311,16711630971),(312,1982587),(314,129204428841126),(316,1139543210836074669),(318,4464404833902378016800),(319,9335174031210683621558),(322,292768064666468384),(325,9298239945236414079055),(327,1026926830597660833),(333,37783433399998031787057214),(339,15571148995),(345,14794739153262386675778),(348,138555110088899),(350,14295900304),(357,16617195862012337906097615151594356742),(360,102816619257919),(361,102262970736703),(362,9187564043223495475352),(363,1026926830463352992),(370,136903225057464),(371,1572993),(372,1085473624679514269),(374,55616491349509745386061958),(375,70427898891316682393043092),(379,136128068501605072126751667837006543773702),(380,15705284811),(381,13691871370),(383,495447091603677254),(385,1099011914909302966),(386,129758144512209),(388,1139543212648333538),(389,129207784546445),(391,1121528813870227632),(394,1135039063265132714),(399,127005942538393),(400,864793945074360383),(410,8892357580805304238225),(411,9150404801458388541468),(418,101167352037519),(419,16242082003),(420,14228807826),(421,105563317551137),(422,1427417854162581457445396562946634865632149570),(423,9335137998015148032176),(424,16241311845),(425,133605495578802),(426,133605830836370),(427,133605830910135),(429,1121528813870399661),(432,101167083651192),(439,74962330076136975482339390),(449,639039),(450,132504104665241),(451,41875732788927864769848743848475754641),(452,16644980855),(455,16644776088),(456,106114483200145),(461,4501523517975896342554),(467,56220991152793109005983802),(469,127005405356167),(479,15302353035),(484,15906709713),(485,16242229475),(486,16242262243),(487,4464643543925894299718),(488,517946396499173398),(496,851283146125320246),(499,129207784259722),(501,1094478076094660755),(509,123314123386405015691821122),(511,864793393237540897),(512,9335079443521531822237),(513,9335137975471669878941),(514,35667370430758769427931215),(516,1026926830530420896),(518,139104932028494),(519,125356607897750),(520,73449327915570176407420992),(521,136355549880520),(526,133606435250378),(528,15772434634),(535,4612231007312976240665),(536,1085496716369961130),(538,1058458625931321514),(539,76473745654662473696542925),(541,75264524556531677361733805),(542,139101979648157),(543,76171182140358783877128334),(544,1085495066498539680),(546,873798944500670602),(547,1080947479962918993),(551,1139537162649354351),(555,7158165463546593484945),(556,2474746159650508610282520186388512),(561,1040455771220271277),(562,8634098644228005576842),(564,8892380109250009637006),(574,1135009372893569078),(576,9187573052623585460403),(577,1121528813870096557),(578,1139547611231699154),(584,133605831155925),(585,463919145969770518),(586,13724936103172250435636),(591,136904701403248),(592,76473745663680669208248497),(593,138554908754132),(594,138555110105300),(599,842273745968128063),(603,8486340043501233619040),(606,129206173704365),(609,79172421288017),(610,4612231017210392879163),(611,9335174031211019157688),(612,8560036900521772703815),(614,4464643554371925901368),(616,4612185971318447603792),(618,1035927981263011974),(622,133602609561771),(624,837736055506984977),(627,8670811988389188976703),(628,55011880613515821966647350),(629,139100771729565),(630,9335151501116710551708),(638,100617260572735),(639,563009333223759931),(642,134706416558269),(645,9335174031757284933784),(647,76473561164692741804105885),(650,69517477811373728655401039),(652,72544035543945052127453272),(654,1135039063197188110),(659,6715317487941540298785),(660,15704973435),(662,1121528813870399705),(663,4464621029226963460152),(665,4501550554418610970686),(667,571986937804114269992246542368),(669,14351864145614343323654),(670,563012083009683516),(671,1103450634692812860),(672,136904768684089),(673,8929066404872709161106),(674,3187015),(675,133603213631642),(676,3350823),(677,1058452577677959344),(678,1035908187906162790),(679,160629894382547443879281153818676974141446),(680,14942313105852063088706),(682,1080944184179867760),(683,15052993570294320398402),(684,702641815480746012),(685,3187027),(686,1116972981198831736),(688,16644776141),(690,1053922586415644778),(692,129758144512187),(693,16711983287),(694,15705358563),(697,136355885326525),(702,562985691509096496),(713,138548129783824),(715,684627416971264024),(730,606655908033303576105819775126),(733,544971292731129894),(742,11544002588),(749,15771943051),(750,132506453434545),(751,864771402066083904),(753,139101174456492),(755,80273610948686),(756,1094503917570834570),(757,1409110),(758,80273610948698),(760,80273610948704),(762,563003285842886688),(763,4464621029226963206169),(764,436896997308817433),(765,122408203798455938494070850),(767,3948067152569081397327),(769,16912842876),(775,131953946189936),(778,132502560841870),(790,136351924822074),(822,134156727894228),(833,1134987379708313724),(834,133048692228146),(846,138548666654744),(871,73449143448125039587704966),(895,508960089509019718),(896,16108011631),(897,1026942225639678146),(898,4464607518978239905862),(899,1117019159009239136),(900,9150620950603217240134),(901,129205234262170),(902,4464634545523806371905),(903,576525630872182843),(904,15302287532),(905,1116971880478679073),(907,129205166981262),(908,101167351931015),(909,1094478076094898346),(910,1080949679992873053),(911,8855301932278463569979),(912,4722803380417313579025),(913,4464643554371925893176),(914,15704998011),(916,15436030071),(917,16644882551),(918,136351656632407),(919,16644489335),(921,8965991420966902775942),(922,4722897966455654572094),(923,109962371203209),(924,5131754199547896714633355968577568),(925,129758144102539),(926,132506923147403),(927,139104596893867),(928,1121528813870252205),(929,1094503917571219669),(931,68311392898444387619962934),(932,1139547611231568050),(933,12885426239),(934,80273610948694),(935,133605830647955),(936,6899834467178045816895),(937,1094503917570801798),(938,16912957563),(939,851266649558089786),(940,72845455400641966027972750),(941,14832722058),(942,837749804301860922),(944,9187564032778806075537),(945,1139531664957218976),(946,127005875372202),(947,601692661014597148005957599258),(948,1139547611231117459),(949,105565331054656),(950,84122774093878),(951,106114483224733),(952,139101174341792),(953,9150449853955188408377),(954,138550679928951),(955,127005875388566),(956,136351656386614),(957,1116998272918749241),(958,16643973216),(959,1121496924475826326),(960,12215222326),(961,3732384315048053245169140466040967),(962,9187564045425672847533),(963,8634098645877205909642),(964,563016481593065532),(965,14315123807345938333762),(966,1941675),(967,16980418748),(968,58639839069356077190848646),(969,1139547611231617208),(970,15704481888),(971,38689795687284129890050065),(973,16309330098),(975,9335115465721481019580),(976,842267148361449568),(977,12416393279),(978,102814740168794),(979,129205167063206),(980,15302230158),(983,1117025761380720704),(984,9150639008438073278528),(986,132504104698040),(987,1139547611231699122),(988,1094504467595583658),(989,1094503917571162290),(990,9298280537558256320614),(991,4501523518525920698394),(992,1139547611231748312),(993,124804368818314),(994,16913465473),(995,16644964481),(996,1139543210634641553),(997,1085496718114963598),(998,100615448510488),(999,1139543209829310624),(1000,1089999768119787570),(1001,127558852591799),(1002,127005875323022),(1003,40213812143652071687921234002001248278),(1004,138544975421518),(1005,15503745190),(1006,15435948118),(1007,11812429963),(1008,1117025214578606256),(1009,16175161570),(1010,16711983288),(1011,74960964809927532383223956),(1012,102816686727315),(1013,132505715417264),(1014,136355751223527),(1015,16912711773),(1016,129206173802669),(1017,8523238031951221866559),(1018,16174653579),(1020,7084369446514778292320),(1021,129207784398986),(1022,1053944578527314058),(1024,571996609764109536384279568406),(1025,6530723898583773806624),(1026,1116998272919207993),(1027,4722911482202070376473),(1028,129207784136843),(1029,1085497266260017296),(1030,1053944578997272718),(1031,9335169526511208628397),(1032,1139543212648317098),(1033,58035302232911942928236576),(1034,1134992873239355453),(1035,3948040130969706045454),(1036,74962256289195867029110840),(1037,1139544862318485724),(1038,12684992654),(1039,9298253512661957206095),(1040,139104597278893),(1041,35666521691354353029759001),(1042,1135043461780512846),(1043,1085496717980688557),(1044,5571448169104866164774),(1046,7084252354570109820987),(1047,842261101517365390),(1048,1026942225639629000),(1049,9150670557827942711496),(1050,864795044787658908),(1051,100615380688935),(1052,1026942225236975816),(1053,4722915985253485469751),(1054,4280162589091381600311),(1055,126459005214831),(1056,544997684567400496),(1057,9335174029561080512725),(1058,1085473625619144864),(1059,102816619479187),(1060,9335169500118231785624),(1061,9298280542513307254996),(1062,1094477526070509718),(1063,1121528813870080173),(1064,1094477526070542490),(1065,869297544030929050),(1066,136355079987412),(1067,1139547611231649965),(1068,5608458770086332391440),(1070,14564253830),(1071,4612217503663067455550),(1072,133605831188693),(1073,4722659249284238778385),(1075,4538335941879778246681),(1076,1094498968359362743),(1077,563016481593212990),(1079,4243165518152532975645),(1080,56220658998787250755944480),(1081,100063276326966),(1082,1089941485950525502),(1083,138554169581664),(1084,1121528813870252208),(1085,4722884457306039967806),(1086,8523422689432958197906),(1087,873799495061749898),(1088,481935193411149850),(1089,837764649587949706),(1090,127558852821209),(1091,508966138500882511),(1092,463924643527909414),(1093,693638465322098830),(1094,707149264204210315),(1095,977396031527518352),(1096,1134992874514653275),(1097,7158183480143924879494),(1098,8523238027003419541567),(1100,4464575984432314523670),(1101,1139547611231650008),(1102,4353895520541424082966),(1103,4501550550019692224574),(1104,563014831989858363),(1105,544997684231815238),(1106,596747853951963501626255376520),(1107,1094503917570859146),(1108,4722911471757045719072),(1109,4722929497701635285054),(1110,7084252339176946802713),(1111,4353827965996921970713),(1112,562999985160208413),(1113,1121530462130856089),(1114,65289410557456870878118033),(1115,16107536496),(1116,1925292),(1117,4685796203007814641245713563271190),(1118,569507429804409063629130448975),(1120,1121530463808970968),(1121,4612235510914348630090),(1122,4722929486155488034848),(1123,100616723685511),(1124,1089998115900416135),(1125,544999334170386520),(1126,1085496716571312273),(1128,106115489833105),(1129,16175161517),(1130,770174366729855055),(1131,1925349),(1132,132506990280809),(1133,132506721820814),(1134,134702188167317),(1135,131957033582792),(1136,133056612327607),(1137,563003285641371677),(1139,4612194984015730270287),(1140,4722915982503162921015),(1141,4722915986902551748670),(1142,4464548950739855573017),(1143,128653330341916),(1144,4868253721004094989775513034883134),(1145,124806851911818),(1146,869298644146430006),(1147,596758433233301061579059953696),(1148,864776900562919448),(1150,475412500584551752264598421518),(1151,133603012305043),(1152,129205167063182),(1153,508960090381475872),(1154,16108044399),(1155,414381199000559645),(1156,3800466176182080430105),(1157,4722915986902954401854),(1158,4243215057748501389391),(1159,481935193277063238),(1160,8928800659505318387774),(1161,139100771664029),(1162,136903694680181),(1164,9335169527061367455956),(1165,1139543212648317149),(1166,436899197540114461),(1167,132502762373262),(1168,1085473625686122641),(1169,132506990485703),(1170,132506990485680),(1171,914292853273387078),(1172,128102769434758),(1173,35667112104275346087927833),(1175,1139539910891806893),(1176,1058452027854921882),(1177,9335142504913780211913),(1178,1094477526137757862),(1179,563003285104230429),(1180,96767761891467),(1181,4501537040870077489214),(1182,16913399937),(1183,128655746359360),(1184,9187505488733100589209),(1185,1121502421899804825),(1186,1139539913106604205),(1187,864754356279836694),(1188,1089974476467519658),(1190,1139539913106366621),(1192,8966176069101918019757),(1193,5050916748228279694518374927654944),(1194,102815948292238),(1195,15704932475),(1196,53199119357155448965939336),(1197,1139544862318100653),(1198,106115422945453),(1199,292188609947429303471884066854),(1200,1139544861915488429),(1201,436896998114123801),(1203,14832705692),(1204,1085481872359006368),(1205,106115489988765),(1206,56523849860059964751527999),(1207,1094477525197996179),(1209,6604483882421463040082),(1210,864774697312247872),(1211,126456051982423),(1212,1135039063197065312),(1213,517963990832963654),(1214,1080963974113919063),(1215,4243161012903638130713),(1216,105565600006207),(1217,12483256398),(1218,138554908754137),(1219,136905372786883),(1220,1089976668846030870),(1221,644075225155715142),(1222,128655343706179),(1223,1135012671428460607),(1224,116009685147786),(1226,128655075172406),(1228,819741454247182390),(1229,1116992773347090489),(1231,5756032739718975914016),(1232,129205167079578),(1234,4612231007314720849945),(1235,14564352146),(1236,4722803379867624931353),(1237,129205167079563),(1238,864793393238073377),(1239,139103456174267),(1241,132502292406414),(1242,106115221553297),(1243,103366643761299),(1244,131951596798041),(1245,517963990832963606),(1246,544755278406032920444406988938),(1247,869283245278765084),(1248,1053895095537590298),(1249,15302262956),(1250,63228361768982),(1251,508963937799643153),(1252,864776898751496253),(1253,1121530462466408600),(1254,8855256858896579870752),(1255,1139547611231715500),(1256,16107307089),(1257,1135012671898656924),(1258,873796744135131270),(1259,8966135548799832473746),(1260,35667554925223303646330918),(1261,1089973926375932043),(1262,127005942538390),(1263,873778601589293190),(1264,7084369463005371957271),(1265,864774697849143329),(1266,1040450824424702118),(1267,129204227285134),(1268,4169256928722756567057),(1269,702614324535320603),(1270,106114483224718),(1271,9335151500565276999836),(1272,1058472368484516013),(1273,8855139765306268057628),(1274,12483657786),(1275,100615448510550),(1276,873799495061913738),(1277,13087809713),(1278,1121528813870416044),(1279,9297996753056968851552),(1281,4501523500381562552346),(1282,1139547611231699156),(1283,138553901146214),(1284,129208052793520),(1285,102815948218510),(1286,125357279027342),(1287,4722875446807444717585),(1288,72542264228618128427761696),(1289,508960090113040416),(1290,1135035757279961163),(1291,5608373201693344792600),(1292,1085496717980573866),(1293,12214788186),(1294,129207784399021),(1296,8892389116999019921579),(1297,1135039063196958762),(1298,102266796605503),(1299,1409114),(1301,102266795933759),(1302,873801694353686701),(1304,76168672847168229771796542),(1306,13691871379),(1307,15906218150),(1309,74962256289176073404088348),(1310,74962255793747676921192480),(1311,1117024657037000736),(1312,1139547061408858300),(1313,12886310976),(1314,129207784521915),(1315,1121528813869965393),(1316,105562915332160),(1317,129204227285131),(1318,9298244509318241452204),(1319,8854874054028369190944),(1320,12684992647),(1321,576509136184393760),(1322,102816283992218),(1323,896269657999597593),(1324,16644407416),(1325,1085474174435377298),(1326,4464643538427195088921),(1327,34156102471269142070222927),(1328,4722803382616336891921),(1329,136354877866095),(1330,16175112368),(1331,9335142475223409205418),(1332,136352328261695),(1333,614076294787898654870836068384),(1334,1094503917570965687),(1335,1135033558256771143),(1336,9335174031210683383981),(1337,126456722677824),(1338,127008760971398),(1339,133047350132758),(1340,1094503917638443174),(1341,1139547061341700269),(1342,136902151110809),(1343,139103993348269),(1344,1139543211641249949),(1345,9335169527061702738093),(1346,85221144526906),(1347,102265051127866),(1348,1121528813870317752),(1349,4612235521359776063548),(1350,14027415690),(1351,15839289450),(1352,126456052449450),(1353,105565330817087),(1354,9799065616),(1356,1026924631439941779),(1357,12483256440),(1358,3579078226248483471389),(1359,127005002678407),(1360,1067481767030948006),(1361,9335156012413523566796),(1362,1053928082161393692),(1363,138548934877277),(1364,9298248963432396005392),(1365,1139547611231781052),(1366,1139541010403442861),(1367,1121528814205984944),(1368,14832722063),(1369,864776895597092923),(1370,15302230187),(1371,70729023113683370817241117),(1372,16711983256),(1373,74959009283906837427200087),(1374,8375339773454902059063),(1375,1121502422637977753),(1376,869294795520090166),(1377,10201538649),(1378,136349643120727),(1379,8929282580954498908333),(1380,16644243545),(1381,127558852821192),(1382,105559089479705),(1383,16242262139),(1385,127555698098265),(1386,9150404786069051392062),(1387,436899197137412125),(1388,9150287688078612643899),(1389,1409135),(1390,83569393999950),(1391,1053925882802675799),(1392,702614322790277145),(1393,139101174431917),(1394,436884901942657053),(1395,139100906020960),(1396,133602945056915),(1397,869296444452053046),(1398,1121528813870399688),(1399,8965982411567752405056),(1400,544988887064903712),(1401,481939042305957930),(1402,8634112156672665083962),(1403,74960337634145321691955320),(1404,1859756),(1405,15302230183),(1406,4243233078744013488178),(1407,4612194984015663161404),(1408,70729244573707941620219966),(1409,8965959894120512241802),(1410,4464621029227030569039),(1411,73450914385104508235628678),(1413,127005942538418),(1414,626472924476817991812691542200),(1415,1117024664487215239),(1416,819743103312715800),(1417,86321931640974),(1418,83570467921944),(1419,11543969816),(1420,15704883306),(1421,103366643785875),(1422,133606770761839),(1423,1409102),(1424,139104932995265),(1425,569508637365048019613859307578),(1426,1139547611231748280),(1427,1053928081154867259),(1428,9150666051479267631239),(1430,16174817452),(1431,1116979029653635192),(1432,69520392784293677667336326),(1433,4243192539750297198647),(1434,9187582063123052830896),(1435,1409120),(1436,702645114417979425),(1437,517946396499173414),(1438,11543904272),(1439,15436447846),(1440,106115489988753),(1441,549472143847866394),(1442,12214788151),(1443,106665581437101),(1444,16711983320),(1445,974903),(1446,106115489857681),(1447,1139543211641364653),(1448,1026926830597415059),(1449,1035911484024758359),(1450,16174629009),(1454,130307631538349),(1455,1139543762806513837),(1456,16980418716),(1457,720660613043437703),(1459,134700644655253),(1460,837770698042949747),(1461,1134986277444886544),(1463,1139536062735409306),(1464,1085464276884332678),(1465,129204428611723),(1466,127008760971407),(1467,16643973198),(1468,76472675437228434505547921),(1469,125357278937230),(1470,562985691509096480),(1472,16174686294),(1473,576527830432464955),(1475,9335147005211651268781),(1476,15704383574),(1477,9335174031210683146397),(1481,3578961118364319481888),(1482,1062978718367301770),(1484,128655075237994),(1488,9335151513212546416811),(1490,6862873421734660751393),(1491,131957099815024),(1492,720660613043462279),(1493,75264524452934591073067178),(1494,38689869460740280534294590),(1495,1080992561818869838),(1496,15772450988),(1497,15436529783),(1498,4169401059855294529565),(1500,569508637475714972707143147578),(1502,16242229367),(1503,75263491412736369298186390),(1504,105563585888289),(1507,1135035756072149085),(1513,864776896872423488),(1514,480377258797264012126617796640),(1515,15302271147),(1517,1053944577587634200),(1518,16309321900),(1519,36574359938868021761269782),(1520,139103456207037),(1521,74958123723086712128790590),(1522,136355146326136),(1523,74962034468860235822776382),(1526,4612194984015663063088),(1527,71031550081268931927408672),(1528,8855301930079440609313),(1529,102264782938136),(1531,102266796204086),(1534,74959009274894138131316768),(1535,106115489964177),(1536,9187523502581048852632),(1537,139101174341777),(1539,9298276038908578627644),(1540,9298275991627162722397),(1542,1134990677303369817),(1543,15436013658),(1545,16643973210),(1546,702614873418506265),(1547,8855139800492855271457),(1549,106115556941914),(1554,1080917242789150752),(1555,36876480758343233071341630),(1557,1080947480969617497),(1558,128653061865561),(1559,131956831346800),(1560,126454307151900),(1561,837753100084912186),(1562,702645111263797276),(1563,16376553667),(1566,127008895680684),(1567,1035913683047768091),(1568,127005942538416),(1569,1135035764393869423),(1570,15435948128),(1571,138553901154415),(1572,138546787590233),(1573,128658296397914),(1574,1035896640617848925),(1575,106115490054317),(1578,15705358447),(1579,126456320450662),(1580,136355548889177),(1581,1116958684795871261),(1582,128655343706208),(1584,15302353067),(1585,1049465722005487786),(1587,7084198295981418356761),(1588,864771402401325089),(1590,125356943564954),(1591,4169446099150908809286),(1592,139103523266699),(1593,126456320352314),(1594,7674638256168789745799),(1595,7084391982655930638369),(1596,102814740168732),(1597,105563317993505),(1598,837749804301860987),(1599,105565599522880),(1600,131953878589552),(1601,56825306493165181198278796),(1604,1116995522328051832),(1605,4665315729044240550628589860216911),(1607,128655746261056),(1611,16175112400),(1614,752164363649351735),(1615,1080966725309087856),(1616,9150454355355390705816),(1617,133603750527158),(1620,131957099716687),(1622,105562780581921),(1623,864770299802632225),(1624,1053921484755968033),(1625,702645110793838625),(1626,1053947876122378273),(1627,571996609764109536384212213782),(1628,4722929497701635285051),(1629,15704383578),(1630,126456723005504),(1631,1022383643450728518),(1633,131947905630289),(1635,107212048482320),(1636,15704383584),(1640,1121528812326690992),(1641,16644407425),(1642,8634071607782069198907),(1644,72541305110532780097781788),(1645,4612235521361185693788),(1647,1121528814205984941),(1648,124807254859933),(1650,1080949679992610849),(1651,128653062004760),(1652,9334926305740233072816),(1656,136355146301551),(1657,138554169589871),(1658,914291202865094726),(1659,1139547611097522349),(1660,35667554893689309088047126),(1662,1139543759585239222),(1666,8707709982337003790476),(1667,7158178974896976216202),(1670,1089998115027861649),(1672,9187559539076259971256),(1673,1085493969201504367),(1674,1085474175442182317),(1675,864788442750910480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f40e082f111f9 0x1c5c02e864d0e22 0x594322844d0362 0x5140c182350ca6) (w 0x231c40485de846b 0x1ddc4d08171011e 0x23e0a28183046a 0xcbc50783f701dd)) (q (w 0x29243ea40ef889a 0x8d63bb80b7028a 0x262211dc1451599 0x24c052823b0f76) (w 0x6142ef80af0b3a 0x24e0a28777046a 0x944418af907e9 0x1ddc0498007005a))) (q (q (w 0x3ba012c08f02ca 0x194c2bc86450372 0x220c0d885dd0382 0xb9c0078a4302f2) (w 0x23c01281650c9a 0x23c01281eb028a 0x6c40648410805b 0x1ee2047c165028a)) (q (w 0x23c5eb8a43033a 0x940a2864d078e 0x24443234025805a 0xb9c3d78b00805b) (w 0x5140128acf0e96 0x1d1c224802c811f 0x1d2c17381f10976 0xf34567865107ba)))) (q (q (q (w 0xb60478145004a 0x594016814515dd 0x2c2c2ee8c40805b 0x6d40c88a42811f) (w 0x5140b2802d0faa 0x16e401485a6805b 0x2be0b281fc8127 0x3be1e484690095)) (q (w 0x2040778a211595 0x7244d988cd0e6e 0x16cc03380f316aa 0x114c22685b10b5e) (w 0x339a077c5a308a2 0x12e429289ad047e 0x2b1211ac5991622 0x2c5a11dc3711802))) (q (q (w 0x4b403381210072 0x19c2d68150847f 0x59c5d9852485bb 0x26b401f82dd02c6) (w 0x14e408f80e307fe 0x9ec09088f901de 0x8fc2d4812d00ce 0xb7405c823485bb)) (q (w 0x4b40778539047e 0x16a42d2827b0242 0xe7c1d0878a81df 0x16dc59085b2846b) (w 0x14ac2dc85310a6a 0xb7612d8ce8847f 0xaac24281450451 0xa5414c82dd055a))))) (q (q (q (q (w 0x6fc2f1422984b6 0xaa452242298452 0x8a467e42a9855a 0x14d43094229828a) (w 0x8fc2d442dd8c3a 0x1adc29a86ac847f 0x16cc053861c8603 0x16a40538a76875b)) (q (w 0x2cdc2958602876f 0xb9c114893c878b 0x8fe11f82e68793 0x514309852b0c45) (w 0x14ac31f43f585ce 0x122c08644198c62 0x19a4298867e8837 0x110e1328cd2884f))) (q (q (w 0x1e7a22ec4751481 0x18c2245c46f124a 0x172a253c6390a6a 0x43225fc5d30a6a) (w 0x14d459b44a18942 0x36c180452b916e 0xa9c33842338466 0xd4e1a9810c8603)) (q (w 0x432298c9151079 0x109c24545358e92 0x109e17387c7038e 0x1f1c213843919a5) (w 0x25ac0df852a884f 0x32740d8453985ce 0x2c84571820b05ba 0x109c17381bf028a)))) (q (q (q (w 0x109c59084a7021a 0x318c2b6455385ce 0xb9c0a283030f82 0x125c0d184ed092e) (w 0x109c59085390aa6 0x8ca276c2e7037e 0x76429c84bf0a22 0x5142138b2105ba)) (q (w 0x1e34555810d05ce 0x2c8425384ed02e6 0x2c8429582e7084e 0x2c841e482e7084e) (w 0x14aa119c2e7084e 0xb7617384271642 0x3fc037830700b1 0x69439d84250a1a))) (q (q (w 0x6fc0bc84330366 0xb9c11982dd0ee2 0x1be173844300b3 0x14aa07fc3030219) (w 0x1640378b2104ca 0x121c086405985ce 0x8ce02c87c480df 0x24f216ec2e714fa)) (q (w 0xb9c16e8303838e 0xc0c17342dd80b2 0x16449e430380b2 0xa645d589c2860f) (w 0x299411982e7028a 0x6cc08b83070606 0x1641e243038606 0x208a1e4c3030326)))))) (q (q (q (q (q (w 0x82c16e823f0a26 0xfd40ba841903b2 0xb9c1e487b5078a 0xc1c181851700b2) (w 0x3fc173814500b6 0x5140ba846d09a6 0x1641e281790ada 0xf243da878d155e)) (q (w 0xc1c17381c70606 0x8ce56a80598466 0xe240f080270ab9 0x1cbc075872b0faa) (w 0x1cbc4288388804f 0x1b6c1df4027804e 0x8fe02c8be683c3 0x296216ec0590a49))) (q (q (w 0x9040f0873314a2 0x103a0f0c67f0486 0x1b6c0f480b914a2 0xb9e120800903c2) (w 0x9c292430395ee 0x9c402c8a63060f 0x30245fe43c583c2 0x96412d813d0d96)) (q (w 0xc43a58121027e 0x188418183c504ee 0x164173855d03ba 0x96c16889da84b7) (w 0x9c16e425b83c2 0x784531825b04e2 0x97c52c40278486 0x139418341e18482)))) (q (q (q (w 0x96e02c86bb0052 0x15a454683e908e5 0x33c437a87f10e76 0x6840d8825b089a) (w 0x1bf434a82410332 0x60c01381e114b2 0x7860358c88804f 0x205c35d4027804e)) (q (w 0x1644377805d0d96 0xdba12dc02700ce 0x2dc4ab85470eee 0x33c40f0825b03ba) (w 0x1a4035855d004e 0x2d2c5f140b780b2 0x96c37780b70c42 0x9e02c80270d2a))) (q (q (w 0x244ab8733159d 0x16447540b7801e 0x96e4b7810c83c3 0x22aa173c74113f9) (w 0xb4327430380b2 0xc1e323876b096a 0x2c3c16084670095 0x275c53c84810692)) (q (w 0x24064816706aa 0x5e418a40c9878e 0x1f4248889a86df 0x75c1e2c497140a) (w 0x16c427185b88793 0x14240ce8a2c87eb 0x103e1568af9135e 0x9bc1e4847f03ae))))) (q (q (q (q (w 0x88c1b043c992ae 0x27ec5a343618976 0x278216bc15905ae 0x167220cc0a701de) (w 0x282c5ee442781de 0x31a4098812f0af2 0x27b457d4443884e 0x4bc2cb446796f6)) (q (w 0x119c1df8a9500d6 0x110e0908ab90886 0x1ac0348abf0ab1 0xb5c1b0447398d2) (w 0x38c5b1873286c3 0x19340938643077e 0x1b4099812908e6 0x4840f1844306c2))) (q (q (w 0x22dc5f6860288e7 0x6e40e081c91632 0x38c0d98bc1024e 0x484058811f0472) (w 0x190c09585c28903 0x49c50582731126 0x1b4457f86d2890f 0x18412286df0d62)) (q (w 0x1ccc07283bf0302 0xefc00c406182b6 0x121c4aa80610b0e 0x31a42408c77023e) (w 0x78c221836108e6 0x295426e40618242 0x542072c0e912de 0x31a42b6815302ce)))) (q (q (q (w 0x1e6c1df80e506aa 0x95c5ee40e580c2 0x1843cd812101ca 0x1641e4852480c3) (w 0x1924183873481cb 0xffc098803f0c8a 0x56e02c8cb5084e 0x2ae4090876f17b9)) (q (w 0x95e169863e83c7 0x2932169c03f1456 0x241420381c70882 0x12e4293435598aa) (w 0xb4c1aa80e503c6 0x424090815b028a 0x224429e40e580c2 0x187412288f50c22))) (q (q (w 0x2e643ba81c7052e 0x4840a289430446 0xe1a0adc1090972 0x92457f861d0392) (w 0x1dd430286110aea 0x12e40308b9912ee 0x56c18381330212 0x115c2c441e381ca)) (q (w 0x88418f8c310ce2 0xc1c099812b03c6 0x39408484b502b6 0x1d74450868282b7) (w 0x7040d987df0822 0x31543bf811f0f52 0xc7c05988ff00ce 0x4841108719028a))))))) (q (q (q (q (q (q (w 0x15ac0ad80e500c2 0x177c099801883c7 0x23fc634811f01c2 0x1c640f181270166) (w 0x39409081450442 0x32b439a8cae83c7 0xb4c0ad827b1962 0x9ee02c806103c6)) (q (w 0x32bc32c8c8f10bd 0x6fc3f28bdc86ab 0x9ec1aa89430446 0x394030812105a6) (w 0x250a13dc1e302b6 0xe1c4824355838a 0x2fb431c436198aa 0xe1e31f86370c56))) (q (q (w 0x13fa208cbed116d 0x10445d786450fb2 0x6e40e483870382 0x484072827b06aa) (w 0x24ec375438780c2 0x70430183870d1e 0x26040ad83c90392 0x484072827b06aa)) (q (w 0x14921c3c1e300c2 0xd544c0838706c2 0x3940ad81e304f6 0x16409083c900c2) (w 0x56e0e087a881cb 0x11820f1c05911d1 0x242a13dc059089a 0x1fc4563435580b2)))) (q (q (q (w 0x3c41ab805a86c3 0x1cac1e38388870f 0x9d60e182748823 0x20ea221c05914c1) (w 0x1ee4086445780b2 0x11ce41284cc88c3 0x4320f5c47503d5 0xf1c08644818912)) (q (w 0x121e23a84a2878f 0x4321e6c4750799 0x164143447f88fe 0xa2602c8288850f) (w 0x7a2140c0590501 0x1641de41e988ea 0xee602c83b8877b 0x432244c4970219))) (q (q (w 0x16426744978936 0x128e02c84ca8937 0x117a1a3c475068d 0x16422d445f80b2) (w 0x129e02c84f888b7 0xeea25dc05909f5 0x1641da43bb80b2 0x77e0ef810c876b)) (q (w 0x4320f3c47503cd 0x16414144998932 0xf2e23a83ca8507 0x43225fc4751095) (w 0x213408644cb90d2 0x133e23a8918899b 0x43226ec0590e69 0x16440344e391fe))))) (q (q (q (q (w 0x13e602c8b8289db 0xd3227dc8610219 0x11d4464434d80b2 0x1446336810c89ff) (w 0x432289c4751265 0x1d0c08644918922 0x149623a89da8a2f 0x218a0f6c05903d9)) (q (w 0x11d4282452780b2 0xfae1f5810c8a0b 0x2aa2295c7b70219 0x11d4541453988ea) (w 0x156638d810c8aa7 0x4322aec9350219 0xae408645699556 0x15ae592810c8573))) (q (q (w 0x4322b8c9d70219 0x11d44c2458192a2 0x68e0d1810c8b0f 0x4322c7c7930219) (w 0x4322e1c0590ece 0x164387427f84fe 0x178e581810c8bab 0x6ea2f9c81f0219)) (q (w 0x11d41c441bb80b2 0x187e23a89488713 0x432319c4751779 0x2f74086463b9742) (w 0x19b623a8c068cab 0x43233dc47516bd 0x1d3c08644c7898e 0x1a9e02c8bd48d27)))) (q (q (q (w 0x43235ccb8b0219 0x328c08646c9970e 0x1b5e02c8cb88dab 0x43236dc05910f5) (w 0x281408646e590a2 0x1216242810c8ddb 0x432379cc370219 0x11d468646f98f82)) (q (w 0x17a62f4810c8df7 0x432387c05910e1 0x1644d4471594f2 0x50602c81408e37) (w 0x22a2393c0591759 0x11d43eb473180b2 0x164488473380b2 0x1640cf473588ea))) (q (q (w 0x1f603e810c833f 0x1f42138c47504e1 0x1b3c086474388ea 0x151e2a3810c8d9f) (w 0x2b3a2a1c4750a85 0x1644ff474588ea 0x1d2623a8a668e8f 0x4323a7c8570219)) (q (w 0x229c086475f8ed2 0x1da602c899e8ecf 0x4323b5ca710219 0x10740864793939e) (w 0x1e663f6810c883b 0x1a123cbc0590f2d 0x11d443a468588ea 0x16425b479b80b2)))))) (q (q (q (q (q (w 0x40e23a8102896f 0xe9a3cec0591005 0x16446243a780b2 0x1eb6586810c8f57) (w 0x4323d7ca6d0219 0x11d447041af835e 0xd4623a83508f67 0x4323dac89b0219)) (q (w 0x16439047b7960e 0xd5e1ab810c8e43 0x4323dccae90219 0x16452947538ea6) (w 0xede23a83b680b3 0x432064c0c90219 0xf2408643c5878a 0x186030810c8793))) (q (q (w 0x432072c0e50219 0x11d41b047bb963a 0x4361c3810c86c3 0x2a6a1c3c47508e5) (w 0xfc2239cbf70426 0x11d63888af907ae 0x109402287c30845 0x5940bc81b7146e)) (q (w 0x94c0938288808b 0x25404581170202 0x6640cd80451636 0x6dc0d881b90382) (w 0x940b2814502f2 0x18e2022c9dd0416 0x11bc68841018e3e 0xa260b281fb0f1a)))) (q (q (q (w 0x59414486151a21 0xdc03a807700e2 0x22c06880d30012 0xbba038c09103f6) (w 0x137c0f580710116 0x4c463340718442 0x10cc0bc8b9480eb 0x1c1c4e34077887a)) (q (w 0xb3425a83e281a7 0x2da0f5c6890d36 0x9bc0ee80e91342 0x12d434d40b7802e) (w 0x77452a42898d86 0xbbe0048631150a 0x5943dc84b10d35 0x9d436342898512))) (q (q (w 0x31142268cc902ca 0x54177828909f2 0x2de36080b70d12 0x9d6363844d0e8d) (w 0x263a144c7ef0771 0x1b32177ca930052 0x1d2a1f1c6ad0052 0x316c365427784ee)) (q (w 0xaa45a38af88847 0x1c7e38082dc8e0f 0x1d1e30880290c45 0x1bc635a80290de1) (w 0x128a3e0cc5505b9 0x101c62a448f891e 0x17d42dc47c3920a 0x1a40c284d48f8b))))) (q (q (q (q (w 0xc941dd47c7800e 0x18ac22886368fa3 0x1f7e43e81b28faf 0x6160c283cd14e9) (w 0x1a400387d502ca 0x1fde3bc89ba8fdb 0x16c25884dd0c19 0x5d411482368fff)) (q (w 0x1ffc11bc03f0c0a 0x95c31747ff8c36 0x2b6431e4257807e 0x201e1d287309007) (w 0x36c135c24704d5 0xfc59183829013 0x207e1ce83b8902f 0x2cdc411c13101dd))) (q (q (w 0x2a1c1dc48259486 0x284c318482b8c62 0x20ee01f83830c72 0x18e43188a130c55) (w 0x1874637860c907b 0x1dc4113484b8c36 0x1b6c308484d8f02 0x215e1b883b890a3)) (q (w 0xee242dc90d0c31 0x18443098861874a 0x16f4107812106e2 0x219619683bc90c7) (w 0x1e04434c1750e91 0x218c01e885090db 0x8a4311485180b6 0x181c47a8b4090c7)))) (q (q (q (w 0x2b942de48718262 0x21ee1ce83ba90eb 0x22462de81250c25 0x15d42de826711a1) (w 0x4c409781250c0e 0x26d2449c5990c26 0x225e6018aeb1582 0x225c2ba81290c25)) (q (w 0x4ac309489b9126 0x228444d86069143 0x44c111884c9137 0x224c09081330c0e) (w 0x44e44d85bd0c26 0x1ec08f804f0ed9 0x56c03c40f581ea 0x185c08f876d009e))) (q (q (w 0x46445a484d80ce 0x3d4381884d01f2 0x182c200803500ce 0x16f408985750c2e) (w 0x3d609088931136 0xcc4cc8b790f01 0x56c4ac878081f3 0x48407c80670c2e)) (q (w 0x225c30340f581ea 0x3d607a85bd1142 0x3e607a88910b31 0x21361338ac11681) (w 0x213430381310c25 0x3d607c80f50b32 0x3d607a81130ae9 0x15d407cc06708cd)))))))) (q (q (q (q (q (q (q (w 0x48430b86130252 0x228430341138b7a 0xb72089c5bd0226 0xfdc13d446788fa) (w 0x4843b7878088fb 0x21f4598484d8226 0x1940da81b31123 0x182c30b87a902b6)) (q (w 0x15d40338b130242 0x213430386130266 0x2b04438460b8226 0x181c089812f0aea) (w 0x182c2cc86130262 0x182e0e48cd08227 0xb7230bc20b050d 0x101c106484d88a6))) (q (q (w 0xf1c30c420d87ee 0x32ec1d288ee90e3 0x1c941dd82dd1127 0x226e66482dc912f) (w 0x1c940938b4b112e 0x1b5419283351022 0x99413c81931302 0xf6c2868a81169e)) (q (w 0x70c2454811892e 0xa140dd824c912f 0x175c32b859107f6 0xdec33e86d90bfa) (w 0x31b20ddc1270772 0xecc2ee8d0501fa 0x3f638882b70daa 0x20442b98497112e)))) (q (q (q (w 0x106c24483db0e22 0xa1619283b4849b 0x49a1dacb4b05b9 0x1234251457396aa) (w 0x17f613485528bbb 0x117236cc3f70935 0x64c2b9481184be 0x1f3c2a9889784d2)) (q (w 0x1f3c44b48a18242 0x13ac36a48978242 0x1f2424583b301fa 0x125c2868159039e) (w 0x202a07ec4390a12 0x3f4093843d0386 0x10e40f887cf112e 0x1c4c32b40fd8242))) (q (q (w 0x3f645080fc892f 0x18942df812b0c61 0x9a459085728e27 0x6922b9c0fd0326) (w 0x73c02a865d11aa 0x19c409983c3198e 0x127c54786690c86 0x2c8422a800d0cca)) (q (w 0x100a405c4390ad2 0x202e40584038386 0x49c1d981cf0f91 0x1434284849d1016) (w 0x15cc07e8b210872 0xf2c48d87c081fb 0x9a421c856904e2 0x9dc21c8b4b19be))))) (q (q (q (q (w 0xb722b9ca811642 0x1c0c00b849f089e 0x1f2665d82dc889f 0x9322b9c5730bf9) (w 0x14240f882ad0556 0x100c21c82690ae6 0xaae15b83b2849b 0xaac4b3879f08dd)) (q (w 0x10e4286850906be 0xaae1268265039a 0xfdc16e849b19e1 0xa1c0dd864a855b) (w 0x5d4548440384ee 0x17f61e58d128ae7 0x17f413b82710769 0x27ac35643b58556))) (q (q (w 0x9dc1dd88128bfb 0x202c1dd877a9017 0x9e4192839d03e2 0x93467b88110aa6) (w 0x10e407e82ab076a 0x64c5aa82bc9017 0x10e4267855304f2 0xed640583b519ee)) (q (w 0x262251c2130945 0x9bc36a822f109a 0x108c1dd422f8e9e 0xeea267c3250bae) (w 0x2d2c26784a317a6 0xfdc155824d01fa 0x10e4237832508da 0x1b2c251864a899f)))) (q (q (q (w 0x10e423683f7099e 0x15a2267c2ab1696 0x792405c43904f2 0x15b41a9876b146a) (w 0x202c18680ff0766 0x133c557874f0912 0xed4126843903e2 0x128a0f2c1c3045a)) (q (w 0x143431e819911b2 0xd4e5a58439169e 0x1dcc251879d11b1 0x128e13b81f10c7a) (w 0xd7c1d982b71a29 0x10e4251825f0a12 0xaac12680fd1696 0x16a1a9c1e506a6))) (q (q (w 0xecc17e81bb8376 0x122c1af81b9039e 0x2f4c12f850d0a12 0xd4c32186250c96) (w 0x93421c818b03e2 0xd4e0f282ab04ee 0x97c0cc822f0c69 0xd4c2b4822f8906)) (q (w 0x2d2c21c81f103ca 0x7961da82ab04ee 0x189411787730505 0x3f443d422f84be) (w 0x256c0cc846f064a 0x79424684390a0e 0x1cfc4078461164e 0xe74126822f0332)))))) (q (q (q (q (q (w 0x12344ad84390a0e 0xaac13b83b503ca 0x8be0f88b4b01fa 0x113c409820b0b1d) (w 0x141c0ac84551016 0x256c12f826f0872 0xd4c3e8827886a7 0x141c4ad839d045e)) (q (w 0x2d2c21c81e5091a 0xaac13b824d01fa 0x62c0dd41e5876a 0x6e417e839d04ee) (w 0xaac0e781f10ef6 0xd7c1d9830d08de 0x15a4126850d0a12 0xed421c81e5048a))) (q (q (w 0x6ec201805a8377 0xc3423781b9039e 0xe741af83b305fa 0x91428685090ad2) (w 0x93415583b503ca 0x7c40c5843901fa 0x6ee0e3834e81fb 0x27920f2c40b0df1)) (q (w 0x2c443cd422f85be 0x71c2d98b15028a 0x48421382670532 0xf445d28630849b) (w 0x4845a682970416 0x3d4053822904ce 0x4241268109028a 0x84406189ba84cf)))) (q (q (q (w 0x4c44e240c387a2 0x10640614211928e 0x1f4a061c10903e2 0x241213ccc450816) (w 0x11dc49183c10842 0x135c178848d0a02 0xb7413c82e1072a 0x1b0435682c70682)) (q (w 0xdc41be8ac90cd2 0x44c01f84b104e2 0xec4084824d0186 0x844133839d075e) (w 0x8461338109049a 0x2fc432883350a25 0x9c4322893b09ba 0x9e6326864313c6))) (q (q (w 0x1d4321864d058e 0x47a170c4b10262 0xc362f880df00ce 0x17c1a9c0e1023d) (w 0x243436184ff061a 0x1ab4325812d0d12 0x84405280bf05c2 0xffc01f80c30226)) (q (w 0xec4084824d0242 0x4b202fc267075e 0x2443d040bf80ce 0x30c05c81e88187) (w 0x208c05f811f0122 0x244c07184eb0242 0x9e403a405f80be 0x190c326864b058e))))) (q (q (q (q (w 0x934133805f0e96 0xec41d781090962 0x1d60988ae080bf 0x109c03a88ad0c95) (w 0x25fa05fc05f0123 0x4942e48109186a 0x2fc02f814501ea 0x18c443786ac8187)) (q (w 0x2fc1ce81090452 0x30e02f80c30b96 0x8a42cd886f0b4d 0xe7406185950212) (w 0x173202fc0bf00be 0x15da05fcb3d0252 0x1b6a061c5bf0252 0x4ac2e740f5920a))) (q (q (w 0x342096c6c30c9e 0x23420d421196ce 0x2361b188dd0146 0x16a051c3250779) (w 0xf601e82dd0962 0x1d1c30282371225 0x9c401e8851007e 0x2d0c0f78494807b)) (q (w 0x3760ed80dd08f6 0x10dc5b580670eb1 0x22344ef41db873a 0x1ec0528b130066) (w 0x16344dd806700ae 0xe3409a81db0d6e 0xdc415d82c1056e 0x26ec4a083ac80af)))) (q (q (q (w 0xdc435b86d30cf2 0x15bc0e4887880f7 0x2020edc963117a 0x4dc0e489b30e6e) (w 0xd042c180670c16 0x322a040c4b303b6 0x4c00b8665093e 0x325c0408941001a)) (q (w 0x16c1b8805700f6 0x2744de4013807a 0x47c0348a9500ce 0x29418b839b01b2) (w 0x15e09a89bb12f6 0x31d403f804f0299 0x2c4c66181c91366 0x15c332858300ce))) (q (q (w 0x4c2b0838f026a 0xc9402d8a13065a 0x9c41b883b9073a 0x764275862a8027) (w 0x115c41e404f83aa 0x1d0c24687fb1036 0xf741e5804f08f6 0x151429d801f0076)) (q (w 0x2a405582d9046a 0x1f641a089bb12f6 0x4c34385e50cb6 0xdc41dc839d06a2) (w 0x9c402d803d0966 0x17c2009c371077a 0x7e034806b18d2 0xfa457682b70671))))))) (q (q (q (q (q (q (w 0x1fc01a889102d6 0x25640d981b500ca 0x2c4c3d4815b00aa 0x34201dc4df00ce) (w 0x1e7c0568487011a 0xce416082b710fa 0x137c3f28a8907d2 0x16d43bf404f89b6)) (q (w 0x84444540578166 0x31404340658276 0x13c03f407b86c6 0x6d40ca878d02d6) (w 0x1ea40ad881d0366 0xd405880570fca 0x19c032807b01ae 0x1a2201ac13b09b6))) (q (q (w 0xf5c565404f84ea 0x24143cd4057857e 0x30ac2268adc80cb 0x12c413882dd0772) (w 0x221c45b407b80b6 0xfdc2148b1f166e 0x272c26c85071042 0x21e3c681b28103)) (q (w 0x204148828d0a12 0x5e40d2408d9642 0x2b2c1898af9079a 0x2a64b385010766) (w 0x134c05480870a19 0x23424e8291051a 0x2a65068294810f 0x2f8461e40ab8a06)))) (q (q (q (w 0x2ae055850d04ca 0x21c05585050151 0x2d8408b813d011a 0xedc30940878272) (w 0x51402d8769011b 0x2a609c813f0242 0x21e09e80871592 0x184443984e90c25)) (q (w 0x2a609e80a88157 0x5e4557807b1445 0x6cc16981730f1a 0x2d243d48a0d12aa) (w 0x51405483711592 0x44408b813d0242 0x21e09c80870fde 0x2c62054c03104ad))) (q (q (w 0x35e51380c589ba 0x12c416b8b1f1172 0x1714483862a82d7 0x656258834109ba) (w 0xd040ca8ab70ba1 0x5ac25882710f92 0x16c04380a90fde 0x234c4e14195828a)) (q (w 0x18e20edc8d7038e 0x7be31f862b0536 0x846258886f19b1 0x1adc343829b0d79) (w 0x76c02781ef0422 0x9c43f7816b032a 0x21c054805b0962 0x28c4513416b828a))))) (q (q (q (q (w 0x12c40a18b3715b6 0x3120cac1450152 0x1c842c140c58962 0x306c2d388d106fa) (w 0x3160a2805b018a 0x2b742d1897f0c19 0x51402d80c50d0e 0x16c0ca80a9166e)) (q (w 0x21c0b5876f028a 0x44c4e6860c8153 0x1dbc45c80a8818b 0x289a054c08702d6) (w 0x51402d87710db6 0x2b6a0b5c0a9010e 0x2a4043816b0ee2 0xfc3b889f482d7))) (q (q (w 0x21c054822902d6 0x18e446989f4810f 0x1e8c26e8637184e 0x18bc31586310b36) (w 0x2a607884b104e2 0xd041ca831909a1 0x65613886db02d7 0xeac5b98b1313bd)) (q (w 0x15f424b81b900ce 0x175c377867f16fa 0xdec3bc81d91162 0x12c426e8087032a) (w 0x5ac4354195807e 0x9c40ca865706f6 0x2cda0cac03f010e 0x1b2a0edc6c711a6)))) (q (q (q (w 0xf32108c64b098a 0x1ddc53a8475008a 0x8d627f80b302ca 0x65604381950421) (w 0x217c083844d0ba5 0x66c08d81170eb6 0x6dc212886f0332 0x12c42ed8a370362)) (q (w 0x8464698179007e 0x2cec233844d0c39 0x22e4469821102ba 0x84601f80f10962) (w 0xf3458c835b01e9 0xfc25884dd0422 0x2af418a40f581e2 0x184c59b817911a6))) (q (q (w 0x8d40ca80f50d8a 0xfc25884dd0416 0xfc61340f581e2 0x188c1d180f4832b) (w 0x3322108c2350c26 0x1e6a0edc44d03b6 0xe8c0ed8237807e 0x54207ac0f101ea)) (q (w 0x5741e0815196ea 0x3d436f81f31666 0x12c4105821103b2 0x2ec207ac03f01e2) (w 0x113465d86b711a6 0x9c407a86b109f2 0x1f7a07ac0f10962 0x19c58986fb0382)))))) (q (q (q (q (q (w 0x8446568b7c8423 0x76445885c5163e 0x1974322860d0d2e 0x8d407a868b0d0e) (w 0x16ca07ac20b010e 0x5ac2268ac912a6 0x168c2d383a305ba 0x109c2ce85b90b52)) (q (w 0x12c4043827101ea 0x3d6054803f01e2 0x16cc11ac8d31171 0x936228844d0b62) (w 0xd3c43c83cd005d 0x93416e402f880e 0xfc07884b104e2 0x8de11b80f084cf))) (q (q (w 0x404219873b00ed 0x163203bc44d120a 0x40414382110266 0x21c24f86c70ca6) (w 0x2dd40bc83cc8203 0x8da13ac1b50362 0x1e3c04389c300ee 0x44c4814077848a)) (q (w 0xfc0808b3b0c26 0xf32080c2450f1e 0x6dc1f88ab1097a 0x134c1ce810102ba) (w 0x6e40ce85090a1a 0x82c110807717ae 0x74a080c2450f1e 0x1dc08087a900ce)))) (q (q (q (w 0x1de04382450f1e 0xa0432581950ca5 0x21c0dc803f04e2 0x187464e82748203) (w 0x40416e844d15b6 0x12c4105827100ee 0x1de110803f01e2 0x2994017848313f9)) (q (w 0x27f457c8056805f 0x1dc01781018386 0xbe07a80a904ce 0x11d45ae819908b9) (w 0x89c05981650eee 0x9d423a4077810e 0x89c05981650eee 0x104c1804195810e))) (q (q (w 0x1dc0ca4237856a 0x93429985b680ef 0x9c401780770b3a 0xfc07884b1010e) (w 0x1ea2017c0f50152 0x32b45e080670422 0x1974345839d0e62 0x40a03bc0870d12)) (q (w 0x66c0598777026a 0x247458f82270b8a 0x1a541bd8077032a 0x1914344868701e2) (w 0x27a42bf4077810e 0x1a2c01f8211195a 0x1a4404386450cba 0x20242e24103876a))))) (q (q (q (q (w 0x2c7c110860d0206 0x1a1c32285a300ee 0x9c405480f5005e 0x1a9a017c20b010e) (w 0x2f0432e838302ea 0x1f5203bc64504ba 0x1dc30f82410236 0x82c0438b1f02ea)) (q (w 0x8e43ea4077805e 0x60c06b40a98eee 0x187a06bc4b102ea 0x35e06b81b313a6) (w 0x35c5b088690f51 0x46408d80a900b6 0x35e3d1808701c6 0x214207acb6116dd))) (q (q (w 0xbec16084bf03e6 0x1943fd836107d2 0x9cc13a884f02ba 0x1e8c10580f513a6) (w 0x89c12181d50482 0x12c406b8525010e 0x15c00a410380b6 0x7a4081825d15f2)) (q (w 0x40e06b82410486 0x5943b2819908e9 0x35c12182410206 0x2be402b8ab481af) (w 0x10c206bc0d702ea 0xf340c3817d151a 0x40e3a0835b0906 0x152a0bec44d0e69)))) (q (q (q (w 0x24c3d9825f125e 0x8ac08185b302fa 0x16842d28225162e 0x9c4017807701ae) (w 0x2c6c43f402f810e 0x16b413b8599077e 0x1cd42d240778b42 0x1da06bc5b3089a)) (q (w 0x1e2203bc09304be 0x97c12e85b9154e 0x154c3e24093848a 0x40c56485b70126) (w 0xbc138807701ae 0x168c2d48087084e 0x221203bcb170b4e 0x22da049c4df15f2))) (q (q (w 0x24e5098093080e 0x35e50985f50ded 0x24c0ba81030e92 0x22e41e64093863e) (w 0x40e0818a890a5a 0x40c36380930d6d 0x9c404987f882fb 0xc7c02d84b1010e)) (q (w 0x1ab2049c17d089a 0x24e0be80931426 0x1f9409d803b0069 0xee0de827a806b) (w 0x5f632486b70b06 0x61e177827710d9 0x1ef20cac869116d 0x5f41aa81950f56))))))))) (q (q (q (q (q (q (q (q (w 0x9c425883f713a2 0x1b1a0bec18700b6 0x5f42c2864b0076 0x137c1fb803513a2) (w 0x21c1ee809306e2 0x2c7a01dc103063e 0x60c30f409390d2 0xc0c5c98905048a)) (q (w 0x5f4049869682fb 0x12c434881bd0706 0x282c58f40938d0e 0x1914049857f00ce) (w 0x21c081803b0d12 0x149201dc31f00b6 0x59c52d409381d6 0x2e004800d0016))) (q (q (w 0x29542a1808b0199 0x2dc408d8117023a 0x5d40e18b55123e 0x15c0058a7515f6) (w 0x40e11a831f079a 0x2c3c0b387170799 0x6640e9417d80d6 0x60c38b81b100ce)) (q (w 0xbec08b87e6830f 0x61c57d87f112aa 0x2b44db82430116 0x60c3fd815301d2) (w 0x2dbc336408b91ae 0x26dc0c78af1048a 0x6b401381ab13a2 0x9e074805b00ce)))) (q (q (q (w 0x2b4013875100c9 0x15c0428237029a 0x40c0be808b079a 0x16c04383dd0076) (w 0x17c2013c31f0126 0x20bc2f38555184e 0x48401882710126 0x63c4db403b80b6)) (q (w 0x6b40d5801f024e 0x21c0b3803b00ce 0x15c0a883cd00ae 0xee013831f079a) (w 0x46c0938ce10e15 0x9c043871700ce 0xc7c049803b0ff6 0x137c5b7858680cb))) (q (q (w 0x22c07489b709b2 0x1941f48167029a 0x235c15481830ff6 0xc7c04980870076) (w 0x150c54c82408077 0x31845aa812701c6 0xec11a83cd00ae 0x21c03b831f004e)) (q (w 0x20a408f4027805e 0x17c409985de8077 0x59c0d68b130032 0x1de55e8a7480cb) (w 0x1ada045ca87072d 0x40e2268cbb046a 0x9c422b81518d0e 0xc7c30880270c5e))))) (q (q (q (q (w 0x18aa0bec0bd005e 0x17f4501418789f2 0x63e13886310c26 0x11342e882350ba5) (w 0x27d20cac5c508a2 0x65456b87d702f2 0xe9a0cdc0f10682 0x175a0f4c3a515ae)) (q (w 0x7a42df85bd0a62 0x1da40c3837106f6 0x9c40b9818f0336 0xd04258802f063e) (w 0x2f401380f102fa 0xb720c3c1350242 0x12c44c08271032a 0x29fc18a419581e2))) (q (q (w 0x137c0e9890507d2 0x200c42b819b9512 0xe940d98341100e 0x26040cac1950db6) (w 0x3c4043802f063e 0x4840be80bd004e 0x45c0c381b7026a 0x161429385ca83d3)) (q (w 0x6e40f4864b0c62 0x45c09a81870366 0x61e05e8027010e 0x1a2413881db08ad) (w 0x18c4017831f0c26 0x127a0f4c0bd004e 0x534196830108fa 0xea0f9c3dd0bce)))) (q (q (q (w 0x5740b381f301c2 0xc7c4c081b71626 0x3c42588087005e 0x6e40c380bd004e) (w 0x2efc1a341f383d2 0x26e056809d0136 0x6ac108c15314e9 0x20a211cc06b00d2)) (q (w 0x8e40db811f02ba 0x3c425889810136 0x9c18f81e7030e 0x26e04380bd005e) (w 0x6dc0f981670031 0x26c08d80e101be 0x3c40ca81b68137 0x9c017831f1302))) (q (q (w 0x49c0f4817d017a 0x6ac03b4195810e 0x3c40be817b032a 0x1de0c380bd004e) (w 0x344066822f006d 0x4740d58239013a 0x16ec2ef419580d6 0x59c01d80e1165e)) (q (w 0x6540db8b1302ba 0x26040ec80770136 0x12c4043802f063e 0x61c05e802701e2) (w 0x1fdc10684de8077 0x59c4cc811f014a 0x3c40438195036e 0xf40c3817d004e)))))) (q (q (q (q (q (w 0x21d405e802f063e 0xc7c043803b0c0e 0x7a40dc80bd005e 0x200c42b8a888077) (w 0x2a1c22688070c72 0x260413882dd0b7e 0x4cc31583410962 0x18b203bc6250aee)) (q (w 0xb744dd83710336 0x29407884b104e2 0x59c0a680e1023e 0x1dc0ca81b71626) (w 0x3c40f4803b0c52 0x21c017831f1302 0x61c0be80bd004e 0x1f6c0c289de8077))) (q (q (w 0x62446b8bd680ef 0x2f4013811f008e 0x1da04dc1910352 0x6a404d80ad0162) (w 0xee0c3803b034e 0x22ea008c1770021 0x443b6815303b2 0x21c017831f1302)) (q (w 0x3c40be83410962 0x2b405280bd004e 0xf5402b40118162 0x33241bd8cf080af) (w 0x4602b80108137 0x1dc008862910f9 0x15c056811d0162 0x24a2008c0bd004e)))) (q (q (q (w 0x61c01d80d50042 0xbc18f803509be 0xdec4014021817a 0x24e40a7809d031e) (w 0x34406a89290602 0xc7c1ee81870076 0x3c40be8341005e 0x840b980bd004e)) (q (w 0xcc06a40358022 0x59c0da803b0276 0x1de05e802f00d6 0x26640c2ca030eb9) (w 0x11c04480ed0313 0x19c44580d101b2 0x2260b982710276 0x3b60938769031d))) (q (q (w 0x24a4180814f013a 0xd406880d51272 0xc7c1ee81870076 0x2f40138087005e) (w 0x224008807702e6 0xbc18f802700ee 0x22a01ac011017a 0x11c0c280df1406)) (q (w 0x5cc1a0827101b2 0x33449483f2808f 0x2c4c04e8067035a 0x1c4c4154077826a) (w 0x22e033888a8113 0x11c045817301d9 0x5f401a8371007a 0x9c017831f01e2))))) (q (q (q (q (w 0x3460088087017a 0x34449c807702a5 0xec08f81ad16ea 0x2174023808b030e) (w 0x440be802701e2 0xbc18f8035007a 0x56c01d4011817a 0x1ac0b381b5006b)) (q (w 0x2a7a008c0570022 0x9ac2e5403d80d6 0x11e32586310c26 0xd40d940778bfa) (w 0x4a01ac01100ae 0xdc06a88550f86 0x17c415a830107ce 0x27c0ab801f02a6))) (q (q (w 0xbb403489c3013a 0x4e0338117023a 0x7e06d8ad7008d 0x7e00f89f30b89) (w 0xe2c4c3830f058d 0x22400f87eb008f 0x15c138837106ba 0x7a068c0f10682)) (q (w 0x251402781ef06f6 0xbec1f78015079a 0x259c171814d1006 0x2dc401b83010576) (w 0x34401080d51252 0x6c41768013024e 0x19c08b811d0076 0x4401e803500d2)))) (q (q (q (w 0x2604258817d0682 0xbc013831f01e2 0x21c13883dd017a 0x9c403b401180ae) (w 0x30d41d2807a8027 0x2604138801f0026 0x20f2009c05b0682 0x1e6a00ac6311866)) (q (w 0x4c34386b7089a 0x4e4c0805b002a 0x16c56484070475 0x7e046805a802b) (w 0x2b4a010cadd0d11 0x271c14383f70416 0x21642c24027837a 0x59413a89c2805f))) (q (q (w 0x26ec332403580ae 0xee4e883bc806f 0xc408b81150fe5 0x9c2ce40779302) (w 0x84017837d1856 0x1ee02d8c7b002a 0x15d2046c8650add 0x234432858312fe)) (q (w 0xd04457408d80b6 0x23434385a30c1a 0x12c40088c7b00f6 0x21c01a807700b6) (w 0x5401389b880f7 0x192c3448585003e 0x4463d807700f6 0x27f200ac035010e))))))) (q (q (q (q (q (q (w 0x9c4ba40358386 0x1e42013cc7b005e 0x2f5c0fe8199007a 0x16c078816503a6) (w 0xd44dc80270cc2 0x15c0438ac90042 0x1a6a013c0150022 0x9c0088c7b184a)) (q (w 0x13240604035810e 0x7c1fb828702ca 0x9ec356864b0b52 0x1ee2588c7b1426) (w 0x162046c3bd0d8d 0x274401a808d00f6 0x6e4043801118f6 0x2c7a01ac027002a))) (q (q (w 0x16600a80350386 0x1ee14389fd1009 0x16742bc832d0e35 0x31ec02b801f00f6) (w 0x1f6c3f689f8803f 0x7c016861702ca 0x21c0088c7b00b2 0xd40e180270372)) (q (w 0x5401a8b81002a 0x2e44798a74803f 0x114558850c804f 0x1f545ae8199097a) (w 0x9c3bb8bd70e22 0x15c3d981650bb6 0x1ffc0db4015802a 0x45c08a8255112a)))) (q (q (q (w 0x26041778a93041e 0x21c00f8277002a 0x21c0ad8076802b 0x7e00a806700ae) (w 0x56a009c0910025 0x9e00a806700ae 0x6cc0098a0b1569 0x37c0c4401380ce)) (q (w 0x47c49c80d901c6 0x6cc0b98271026e 0x2cec044403580ce 0x2aba022cac9100a) (w 0x22202cc1b30f1a 0x57456480450156 0xeac01a8067036a 0x21c0088015004e))) (q (q (w 0xf341568aca808b 0x2b2440280451202 0xd400980f300b2 0x9c400f80270756) (w 0x12c40088057010e 0x4e00a806700b6 0xeac0d980391569 0x19c0098115004e)) (q (w 0x4e00a801100ae 0x7e19282e7088d 0x30f2013c1cf05a9 0x1ea201ac05715f2) (w 0x15c0b280670df6 0x842009c013002a 0x179a00ac183007a 0x1e941cd856505ea))))) (q (q (q (q (w 0x1163a280d901d2 0x15e129882d0cb1 0x1a2c02585ff0da1 0x1ac41ec82c307aa) (w 0x29940e4833a80b3 0xf5c16182bf08d6 0xf6c288407787b2 0x116203dc3d5058a)) (q (w 0x162043c21306f6 0x4c59f868b0656 0x1dc36986c102b2 0x1bf202cc07b0d3e) (w 0x94c31240779892 0x1d5416e405780ae 0x7e40ea806e80f7 0x1a72044c15d07da))) (q (q (w 0x270a046cbf30452 0xb1a055c0590286 0x16443e40c180b2 0x36e02c870281a3) (w 0x1002076c0591281 0x16441840f380b2 0x4de02c8838822b 0x28320a7c0591385)) (q (w 0x164388415980b2 0x61602c8ab482fb 0x31b20c3c0590ca9 0x1643e5418980b2) (w 0x65602c8334831f 0xefa0cdc0590f51 0x16463841a780b2 0x6ae02c8bd68353)))) (q (q (q (w 0x1e4a0dec05915f5 0x16418441d380b2 0x7a602c87ac83cf 0x2d420f7c059051d) (w 0x16420441f380b2 0x56e02c815a83f3 0x23a106c059069d 0x164173408f80b2)) (q (w 0x3e602c80f88423 0x6ea117c059089d 0x16400541bb80b2 0x11e02c80468017) (w 0x226a00fc059003d 0x5143098b4b007e 0x4e4174814e80b3 0x184c5a584f88477))) (q (q (w 0x317402c8630849b 0x5145a2861280b3 0x21dc1f1889a84a7 0x8a402c425384a6) (w 0x1754356405984a6 0x78c3e9861284a7 0xd6434d80c105be 0x1e54244866909ae)) (q (w 0x68c2b48311007e 0x13ec1f48aa084ab 0x101c20584a10182 0xc44318866904aa) (w 0x95666481a30ad2 0xfc30984b91135 0x198a133c6c509e2 0x2d1c596426b89de)))))) (q (q (q (q (q (w 0x114432d4273853a 0xfc20a898d05ba 0x9ce13986271696 0x9ac0f084b90cbd) (w 0x196c135c27304ee 0x9d6192821084e7 0x53a055c1c70155 0x9ee0e382798f0a)) (q (w 0x9f40dc82450419 0x1a02106c213050e 0xf1c33184e503ce 0xa061e387e28427) (w 0x9ce00982730ce6 0xa3615182a11185 0xa3e151829f079d 0xa844c5829d031d))) (q (q (w 0x19bc32d829f08a6 0xfdc2ee427384e6 0x9cc13586728523 0x1bfc333426b8cb6) (w 0x19dc32d82a1053e 0xda2135c26b04e7 0x199a14ac2a3053e 0x1a04272828d851a)) (q (w 0x198c20386f90537 0x198c14f890e8543 0x18241098528855b 0xa3c333421384d6) (w 0xa8433e865f0956 0x84c14686628543 0xab432d42138d02 0xc9415085170ce6)))) (q (q (q (w 0x15ec09983bc851b 0x190414e828d032a 0xdc41358609028a 0xa3633382a1064a) (w 0xa5214ec74103a5 0xa841b8865f0956 0x84c146829d0cfa 0xa3625a828e8427)) (q (w 0xdc41be88b30b3d 0x12242a7826b0c12 0xac414f828d0cfa 0xc00085e10cd6) (w 0x19bc25a8663055e 0xa6c333865f0426 0xa52000c2730cc6 0xe000865f0962))) (q (q (w 0x2cc3bf827112e5 0xdec1be867d0b3e 0x182415182a50006 0x432f84b104d6) (w 0x8a432540018cce 0xe8c14540038d9a 0xef41dc8cc30fb2 0x183c31c42139446)) (q (w 0x94e129863084d7 0x532139c3c905b9 0x60c035811b04b6 0x53615489010f4e) (w 0x184a145c4910dd9 0x16c25c87750bea 0xa3e53785f8851b 0x77c2f189ab0ad9))))) (q (q (q (q (w 0x1a5a14ac4e306ae 0xa7637b829b9426 0x75c3aa8a1d0c05 0x1b3414786aa853f) (w 0xa3e13881d7078e 0xa7a150ca1d030d 0xa44037428f851e 0x5744ab83c70e2a)) (q (w 0x12b40fa81f703aa 0xef41d28cc280df 0x7de51d81f58772 0x2892135c03f04d5) (w 0x51401f86050556 0x4440c4429184ae 0x514148803103de 0x484197870e83df))) (q (q (w 0x2b8c3b885770f46 0xe0c512826517fe 0xfc0f7863900b6 0xa7e0a282d28523) (w 0xef461a89371819 0x8a409c813d0242 0xc409f81ef13a2 0x1c1c10f4031828a)) (q (w 0xc402c413f8452 0xa7c018c1ef027e 0xc60a280310522 0x18c41ff8c331075) (w 0xc401f87a308aa 0x234c2ff8636827f 0x3c41c1803f0c5e 0x70c21c846f064a)))) (q (q (q (w 0x4fe01f813f0c72 0x1ee43c380691019 0x118c0b280130f5e 0xc413b803f0c0a) (w 0xbac08a843483df 0x163c39f81e90ada 0x12243a7807d0ad6 0x29fc57a8888822b)) (q (w 0x4545b483cb02ba 0x9dc30280f10c52 0xfc0f786350062 0x87e1a0888083d3) (w 0x7bc31a813f03d1 0x2ee209fc03f13ea 0x2a720f4c0130682 0xfc31885bf0e26))) (q (q (w 0x29a443f42918062 0x18a414880e101be 0x95c09f862d0c5e 0xfc01882770c0a) (w 0x47c05284928523 0x13842bb80670522 0x4fc316863d0e96 0xc401f80f104ae)) (q (w 0xa7e0188a688523 0xa4601f82910c69 0x181414f83451019 0x27d40188277007e) (w 0x181414881650f5e 0x4fc0188277007e 0x4fc31681e904ae 0x1484078862f04ae)))))))) (q (q (q (q (q (q (w 0x18ba09fc03f0706 0x18b20f4c03f102e 0x1c41034291807e 0x30cc27e82210166) (w 0x7a41b882910c62 0xc413b860501e2 0x240c1354071807e 0x74c3da8a5b073a)) (q (w 0x18143dc86290706 0x95c0188277007e 0x18a452d89f483d3 0x9dc01f86050f72) (w 0x284c13542078062 0x9dc3028383040e 0x18c40f483710062 0x4fc090803f00e2))) (q (q (w 0x1fd4263825683d3 0x18a4271887f13ea 0x9dc01f860500e2 0x259c09b42078062) (w 0x15b429a86b90ed6 0x95c4fa852b0e9e 0x1c40f4820703f6 0xfc01882770c0a)) (q (w 0x27d453d883a80e3 0x4fc090862d04ae 0x27d2038c03f00e2 0xfe038803f03de) (w 0x52038c1df1615 0x1fa40b287b30bb6 0x5601f8071007e 0x159457e83410cc9)))) (q (q (q (w 0x19c415481d503be 0x341c102800d0cc2 0xfc3f4801505a2 0x15944af84ca801b) (w 0x14844c889f70a9a 0x2e43f483830a46 0xfc4d0856d02ba 0x1c600a800d0402)) (q (w 0x1aac53789d90dd1 0x4de29185210052 0x4dc359895f0d31 0x6040d486e50de2) (w 0x148c29089a100e2 0x57400a803f0706 0x19d2038c00d0402 0x1fec26583411102))) (q (q (w 0x23cc4c889f710fe 0x1c406c80eb0f4a 0x3405c803f0fd2 0x1f3444c854c80e3) (w 0x540758c8913ee 0x3405c80a50fd2 0x56038803f03fa 0x27544fb8abb006d)) (q (w 0x2cc05c80a50fd2 0xfc2ae81fd001a 0x5425780710406 0x33e41ab400d807e) (w 0x29405c88f30f4a 0xfc07583830a42 0xfc0758044802b 0x343d18c2c806f))))) (q (q (q (q (w 0xb3406c821f12f6 0x3ac1ee83cb0ff6 0x1ab2022c383007e 0x343d185a706fa) (w 0x2961de86ac80e3 0xcb466189b30b05 0x1ac05286ad0706 0x114659807102c6)) (q (w 0x1d2c1e587fb006e 0x38c075800d0f46 0xde1ee8031007e 0x5401b81df0411) (w 0x1b0a00ac03f0062 0x1acc2e78123153a 0x2e403580a90b5e 0x38c00687a30e96))) (q (q (w 0x153201bc031007e 0xfc07480eb0026 0xdc0548b52808b 0xfc02280b900d6) (w 0x5600a800d0f46 0x77c1ab88f30411 0xc401f80eb002a 0xe0c46a81b6802b)) (q (w 0x133435186a10786 0x1ac0b184e70152 0x543a689f70d32 0x5601f80eb01d2) (w 0xde01f80310641 0x60401b87b90d9d 0x2bcc2f64045807e 0xe0c2b2854d0786)))) (q (q (q (w 0xdc009884702e6 0x11401f81830302 0x1a0c12f817c808b 0x77416885ed0052) (w 0xfc02282430482 0x25b2014c037002a 0xa40ff81fb006e 0x3600a803f001a)) (q (w 0x4440c483e101e9 0x34107803f0e8e 0x1c9c006c03104ee 0xf9c0bc8184802b) (w 0x4c1e586e10f8e 0x9c400a84b1109a 0x58200ac00d00b6 0xff40a4801d05ee))) (q (q (w 0x52c1ef83e502da 0x15442a4855f0ac6 0x114c25a82cd0aae 0x7600082f305ea) (w 0xeea014c00d0281 0x196407181330fde 0x24bc0c489d10b26 0x13940cc81c30382)) (q (w 0xf243e3814d030e 0x5344978af88063 0x2f9437e82a10f8e 0xa454d84e50062) (w 0xf7400a805b06f6 0xde192843a8063 0x33c4006837b047d 0xdec373872f0f32)))))) (q (q (q (q (q (w 0xfe018801500b6 0x18da022c00d04e5 0x33cc5e3825112a6 0xa9c37c810101ca) (w 0x1c63e1890508a2 0xd9c4258275121d 0x29602d84b91732 0xb72054c00d09b9)) (q (w 0xf241b88071014a 0x2a43284071801a 0x5401f8071060e 0x2ecc05486e080e3) (w 0x61a038c03100e2 0x9fc1e387e306de 0x15a418186e8814b 0x234c0cc819d0e02))) (q (q (w 0x2945d981871412 0x54018803f00e2 0x130c67a4015801a 0x61c50481c1097a) (w 0x29436182cd188a 0x234c363403180b6 0x11ba01fc1870062 0x1c60e1891f0f1a)) (q (w 0x3fc0b984891445 0x27440ad8a0b1522 0xc942b6818700e2 0xb342ff832300ba) (w 0x332436282f50d86 0x19c2c240a980b6 0xfa436389c7036e 0x2e626b88c107ee)))) (q (q (q (w 0x12244bc8101155d 0x2bcc21481730172 0x33241e483c1082e 0x6ca05cc6c505ea) (w 0x1e5c2c2806702b6 0x288c363897902e6 0x61c05c83c506b6 0x192c01f8cc90152)) (q (w 0x2a600682dc807f 0x26c25c80b98f2a 0x3d600681e28137 0x2d540dc884118b1) (w 0xbf42fd41238366 0xf040a5804b0abe 0x1fa09bc001082a 0xc14025830b02b6))) (q (q (w 0x3162025c0670276 0xf94451815d1366 0xf1c62286c3059a 0x12e435f81370096) (w 0x2b24365805b0c26 0x48c361404b80ce 0x19c36583c7083e 0x87412641238852)) (q (w 0x48c15081db0c5a 0x16c309809b0096 0xa8410e81e28097 0x3402d86130136) (w 0x87416e412383b6 0x316209bc00d0306 0xbec15d87091066 0x4dc212413b951a))))) (q (q (q (q (w 0x1b0c1668c450276 0x12ec17f824e826f 0x1c140af84c1094e 0x316209dc00109ca) (w 0x4ec03b842d031a 0x1b0c16681370852 0xf041e38c450f8e 0x26c02585850246)) (q (w 0xfc365837f06ea 0x1afc2f7864b06e2 0x16c00a86130972 0x9c462282dc8097) (w 0x184c25c804b0026 0x56006805b002a 0x1a3c025c0930ff5 0x11dc0ec83c30c56))) (q (q (w 0xf2c138868d0d0a 0x183425c83410026 0x38c0c4409380b6 0x2054124862b0137) (w 0x2a2c091c697048a 0x4de34b87d909ca 0x135c24680930df2 0x191209dc6890c8a)) (q (w 0x18aa09fc689026e 0x1f43dd840f0462 0x4fc20687b501fa 0x12e4344864509a6) (w 0x4fe58f805b0c1a 0x191409f858f026d 0x1c7a09bc13b0d12 0x343e0800d11a6)))) (w 0x27f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,102812659482688),(2,8295777898883607280199393268129810),(5,16175128711),(6,63),(8,15503401075),(9,1892467),(10,864791190120898639),(12,657604719695413264),(13,836883134074858718549053702214),(14,163354479710326202203860328586848072433687),(15,9187518963790673289297),(16,10201276494),(18,129208119910464),(19,75264524642086874732757137),(20,67077122220111),(22,15503646784),(23,684626314170916880),(24,75264303060443121543020623),(26,1892524),(27,75264524556523979572355153),(28,6383294109016499798150),(29,1080943081916399648),(30,15503540359),(31,616559428642748008990453227599),(33,11812520075),(34,1121524957995483246),(35,8892371094353166794928),(36,616566985978876829631471657051),(37,1058470169796853875),(39,1135039059975913568),(43,1135012671697158205),(44,15705055328),(45,1491030),(47,1139532211961094177),(48,76171514168215470156292129),(50,4685712039106362162152656321200161),(55,571965477083424347134368342038),(56,132505111208078),(57,14026924169),(58,85766269313049),(59,138555109113945),(61,1135009368598495294),(62,134155587002482),(64,9335174031760774594712),(66,1117024664487215270),(67,20273181399470013918718412642582978592),(68,4949479931739378698965985494753302),(69,84672664223889),(70,106113073635352),(71,132506654802103),(72,105563586494497),(73,819718911574106190),(76,1139547611097399374),(77,12617998493),(80,56825417187140972361957516),(81,114905475383328),(82,1121525515335155826),(84,8188248174),(85,132504104444057),(87,1121523313359126711),(90,100617260572807),(91,136901479784544),(92,128650780196960),(93,9335151511563211866289),(95,774704907479162913),(96,116561924391106),(97,6862891436133170233377),(98,131953609867318),(100,8671010148424208146546),(103,7859263322892843270280),(104,1040438178027462802),(105,74961886827340454978658321),(107,76171181509776216131493920),(109,121510599205058),(110,506360767487042212752018547497710823890963),(114,9298280538107340922913),(115,9187564020133751349421),(118,1121515617918664857),(119,83567246057496),(120,1523798),(121,1139532215182966941),(122,67077591982135),(123,534852967607865303783185719431),(124,12953321617),(126,139104395567159),(127,1099002566376079474),(128,136905372786865),(129,7449821263),(130,606657117106733172121756975256),(132,704545),(134,15167537238),(135,76171514199766513923522731),(137,12214255649),(138,76473745605108581929427058),(145,138543700123709),(147,105563586428961),(150,1035933477881298977),(155,616559428642748010091172814926),(157,75264192533143952200261710),(159,126455448027254),(161,106114483200153),(162,1581239),(163,62871263855890825760309384),(166,1058448728581554290),(167,1441964),(168,909402),(169,124804368777350),(170,14905419600110310195234),(171,873793445264703622),(172,12953460878),(173,11879456910),(181,20771662172870716324128207566990401615),(183,13282196222757367775281),(184,8523418181985845526698),(189,837757502091370631),(190,1466540),(194,1409195),(195,1409138),(196,12617998490),(199,132506923319438),(202,1085484072456175761),(205,1409166),(207,9297843613625127403552),(209,1139547609687883890),(211,1532043),(213,1450155),(215,8671010148422463479922),(221,1139543212648046780),(222,1409191),(233,139104932429938),(235,16913350779),(239,102816619585650),(240,549504032906534974),(241,549499633517707319),(242,9335174024612338540658),(243,139104396075234),(245,495453140528398374),(246,20605488398416545376658199142807961666),(249,106115556941971),(250,1080917242788708381),(251,614090803520930393326896218144),(252,106115489947808),(262,626470506329548886443423096864),(264,136905372786896),(265,9298240005708949307424),(270,12483256416),(276,16980123835),(279,5132066190664595098591206436634686),(280,4501537039220809932859),(281,1116992771334193214),(282,1974507),(283,136355549569126),(284,127005472473231),(285,132504104599709),(293,9298023757610289201184),(297,102262501130336),(298,626472924144790091141651251296),(301,842266599142613106),(307,1053942374805987387),(310,9187577558970179969174),(311,16711630971),(312,1007731),(316,1121528814138876080),(317,1121528814138876097),(318,4464404833902378016800),(319,9335174026812368273522),(320,132506923622514),(321,292768064666533920),(322,114905475416152),(323,292768064398032928),(324,1134992874514612256),(325,1139547610090774642),(326,9297978733708844924960),(327,1134975284073127961),(330,1035930730981941362),(333,9297717521632325206048),(334,9298239945236414136352),(336,129207784398962),(345,14794739153262386675778),(348,138555109695602),(350,14295900304),(357,16617195862012337906097615151594356742),(363,106115422855328),(366,67078129041470),(370,136903225057464),(372,1085473624679514269),(374,55616491349509745386061958),(380,15705284811),(381,13691871370),(383,495447091603677254),(385,563014831990071358),(387,12885876800),(391,1121528813870227632),(394,1135039063265132714),(399,127005942538393),(411,9150404801458388541468),(420,14228807826),(421,105563317551137),(422,170161456621576387110593497139729249402946),(425,720662262109552779),(427,124257364795506),(429,1121528813870399661),(439,1135039063265132717),(450,132504104665241),(451,5111781274954066488362274646507576),(452,16643973235),(456,106114483200145),(469,127005405356167),(470,8855256894083166822423),(474,1139543208486658103),(476,53332488683552),(477,53332488618016),(478,53332220182560),(482,139104932872306),(483,129208120270962),(484,136904902140018),(485,15436898419),(499,129207784259722),(501,846779544618819698),(506,1135035759159369752),(509,123314123386405015691821122),(514,35667370430758769427931215),(518,139104932028494),(519,139104597336251),(520,136355214286967),(526,129208120066162),(529,136347495669789),(531,105563317084184),(535,4612231007312976240665),(542,139101979648157),(543,76171182140358783877128334),(544,1085495066498539680),(545,436899746691678225),(546,873798944500670602),(547,1080947479962918993),(556,2474746159650508610282520186388512),(557,508967238281003088),(559,508967238280806448),(560,1062978720179241074),(561,1040455771220271277),(562,8634098644228005576842),(564,8892380109250009637006),(569,837769594503962681),(575,134705409581170),(576,134154512908402),(577,1121528813870096557),(578,1139547610090717298),(580,139104933027954),(583,4612231018861204144184),(588,136905641074802),(589,545000433077911608),(592,76473745650166568704155762),(594,138555110105300),(603,1035930181091311712),(606,129206173704365),(614,842273746773524594),(618,1035927981263011974),(625,101167351881842),(629,139100771729565),(630,544999332425162777),(645,9335174031757284933784),(647,76473561164692741804105885),(648,134155586928754),(650,69517477811373728655401039),(652,72544035543945052127453272),(654,1135039063197188110),(660,15704973435),(663,4464621029226963460152),(665,4501550554418610970686),(666,1139547609016713330),(667,571986937804114269992246542368),(668,9297807598024261525520),(670,563012083009683516),(671,1103450634692812860),(672,136904768684089),(675,102816619380850),(678,1035908187906162790),(680,14942313105852063088706),(682,1080944184179867760),(684,846779546565165170),(685,3187027),(690,1053922586415644778),(692,1139547610761625714),(694,15705358563),(696,8338874179505261527154),(697,1035930730847666349),(704,8670816494190054449266),(713,138548129783824),(715,684627416971264024),(737,53801811172330366824841242),(746,64878568759355),(751,864771402066083904),(755,80273610948686),(756,1058472917434712178),(757,1409110),(758,80273610948698),(761,9298181398442399359055),(762,563003285842886688),(763,4464621029226963206169),(764,436896997308817433),(766,85768349900827),(767,3948067152569081397327),(769,16912842876),(778,132502560841870),(790,136351924822074),(793,15436013683),(797,9335151508811345649778),(829,1139543209829310579),(833,1134987379708313724),(841,124255217016946),(846,138548666654744),(868,9335110950026084720754),(874,107214867447922),(875,563014831990071355),(876,1049405241550372920),(877,517974436394754110),(882,842273747041992818),(886,1139547610090733682),(889,16376160370),(892,1139547610493419634),(896,16108011631),(902,4464634545523806371905),(908,101167351931015),(909,436896997979717657),(910,1080949679992873053),(911,1080990362594361406),(912,436897547668365329),(913,4464643554371925893176),(914,15704998011),(916,15436030071),(917,16644882551),(918,136351656632407),(921,4665256301877024656428058299318294),(924,5131754199547896714633355968577568),(926,132506923147403),(927,139104596893867),(928,1121528813870252205),(930,15704481907),(935,1139547609687761010),(937,1058472917166243954),(938,16912957563),(939,851266649558089786),(941,14832722058),(942,837749804301860922),(943,1139547605325471858),(944,9187564032778806075537),(945,1139531664957218976),(946,127005875372202),(947,1058472917636038770),(951,106114483224733),(952,139101174341792),(954,138550679928951),(955,127005875388566),(958,16643973216),(959,1121496924475826326),(960,12215222326),(961,3732384315048053245169140466040967),(962,9187564045425672847533),(963,8634098645877205909642),(965,14315123807345938333762),(966,1941675),(970,15704481888),(972,136355214319730),(973,63229301284926),(984,9150639008438073278528),(986,1139547609688113266),(987,71031550081317865295757426),(988,100616455217266),(989,131956629979247),(991,4501523518525920698394),(993,136904903041135),(994,76167934882819243250024472),(995,129208052793483),(999,1139543209829310624),(1003,128655343607866),(1004,138544975421518),(1005,15503745190),(1006,15435948118),(1008,1117025214578606256),(1009,16175161570),(1013,132505715417264),(1015,16912711773),(1018,16174653579),(1021,129207784398986),(1022,1053944578527314058),(1024,571996609764109536384279568406),(1036,74962256289195867029110840),(1038,12684992654),(1039,121502545149984),(1040,139104597278893),(1041,83569393803297),(1042,105564660236321),(1043,1085496717980688557),(1047,842261101517365390),(1050,864795044787658908),(1051,100615380688935),(1055,126459005214831),(1057,9335174029561080512725),(1058,1085473625619144864),(1060,9335169500118231785624),(1062,549504032638099518),(1063,1121528813870080173),(1065,869297544030929050),(1069,569507428439228404984684601398),(1071,4612217503663067455550),(1072,436899197539844125),(1073,869297544634531894),(1075,4538335941879778246681),(1080,8670992131822111735862),(1089,837764649587949706),(1095,977396031527518352),(1097,1053928082161541213),(1102,4353895520541424082966),(1103,4501550550019692224574),(1106,596747853951963501626255376520),(1116,1925292),(1125,544999334170386520),(1129,16175161517),(1133,132506721820814),(1135,131957033582792),(1137,563003285641371677),(1139,4612194984015730270287),(1142,4464548950739855573017),(1144,4868253721004094989775513034883134),(1145,124806851911818),(1147,596758433233301061579059953696),(1154,16108044399),(1156,3800466176182080430105),(1158,4243215057748501389391),(1161,139100771664029),(1167,132502762373262),(1168,1085473625686122641),(1171,914292853273387078),(1173,35667112104275346087927833),(1176,1058452027854921882),(1181,4501537040870077489214),(1183,128655746359360),(1185,1121502421899804825),(1190,1139539913106366621),(1193,5050916748228279694518374927654944),(1195,15704932475),(1198,106115422945453),(1200,1139544861915488429),(1201,436896998114123801),(1203,14832705692),(1204,1085481872359006368),(1213,517963990832963654),(1214,1080963974113919063),(1217,12483256398),(1219,136905372786883),(1226,128655075172406),(1229,1116992773347090489),(1234,4612231007314720849945),(1235,14564352146),(1237,129205167079563),(1238,864793393238073377),(1239,139103456174267),(1241,132502292406414),(1244,131951596798041),(1245,517963990832963606),(1247,869283245278765084),(1248,1053895095537590298),(1252,864776898751496253),(1256,16107307089),(1267,129204227285134),(1270,106114483224718),(1271,9335151500565276999836),(1272,1058472368484516013),(1275,100615448510550),(1281,4501523500381562552346),(1283,138553901146214),(1284,129208052793520),(1285,102815948218510),(1288,72542264228618128427761696),(1289,508960090113040416),(1290,1135035757279961163),(1291,5608373201693344792600),(1292,1085496717980573866),(1293,12214788186),(1299,1409114),(1307,15906218150),(1309,74962256289176073404088348),(1310,74962255793747676921192480),(1311,1117024657037000736),(1314,129207784521915),(1315,1121528813869965393),(1317,129204227285131),(1319,8854874054028369190944),(1322,102816283992218),(1323,896269657999597593),(1325,1085474174435377298),(1326,4464643538427195088921),(1327,34156102471269142070222927),(1329,136354877866095),(1333,614076294787898654870836068384),(1335,1135033558256771143),(1337,126456722677824),(1338,127008760971398),(1341,1139547061341700269),(1343,139103993348269),(1344,1139543211641249949),(1346,85221144526906),(1348,1121528813870317752),(1352,126456052449450),(1354,9799065616),(1357,12483256440),(1361,9335156012413523566796),(1362,1053928082161393692),(1366,1139541010403442861),(1367,1121528814205984944),(1368,14832722063),(1369,864776895597092923),(1377,10201538649),(1380,16644243545),(1389,1409135),(1390,83569393999950),(1391,1053925882802675799),(1395,139100906020960),(1400,544988887064903712),(1404,1859756),(1407,4612194984015663161404),(1410,4464621029227030569039),(1415,1117024664487215239),(1417,86321931640974),(1418,83570467921944),(1419,11543969816),(1420,15704883306),(1423,1409102),(1424,139104932995265),(1427,1053928081154867259),(1428,9150666051479267631239),(1434,9187582063123052830896),(1435,1409120),(1436,702645114417979425),(1438,11543904272),(1441,549472143847866394),(1443,106665581437101),(1446,106115489857681),(1447,1139543211641364653),(1449,1035911484024758359),(1450,16174629009),(1461,1134986277444886544),(1464,1085464276884332678),(1467,16643973198),(1470,562985691509096480),(1476,15704383574),(1484,128655075237994),(1491,131957099815024),(1492,720660613043462279),(1497,15436529783),(1498,4169401059855294529565),(1503,75263491412736369298186390),(1507,1135035756072149085),(1513,864776896872423488),(1517,1053944577587634200),(1519,36574359938868021761269782),(1520,139103456207037),(1522,136355146326136),(1527,71031550081268931927408672),(1528,8855301930079440609313),(1529,102264782938136),(1531,102266796204086),(1535,106115489964177),(1537,139101174341777),(1542,1134990677303369817),(1543,15436013658),(1545,16643973210),(1546,702614873418506265),(1547,8855139800492855271457),(1558,128653061865561),(1559,131956831346800),(1561,837753100084912186),(1567,1035913683047768091),(1569,1135035764393869423),(1570,15435948128),(1571,138553901154415),(1573,128658296397914),(1574,1035896640617848925),(1575,106115490054317),(1578,15705358447),(1579,126456320450662),(1580,136355548889177),(1593,126456320352314),(1596,102814740168732),(1597,105563317993505),(1598,837749804301860987),(1599,105565599522880),(1600,131953878589552),(1601,56825306493165181198278796),(1607,128655746261056),(1615,1080966725309087856),(1616,9150454355355390705816),(1620,131957099716687),(1622,105562780581921),(1623,864770299802632225),(1624,1053921484755968033),(1626,1053947876122378273),(1627,571996609764109536384212213782),(1629,15704383578),(1630,126456723005504),(1631,1022383643450728518),(1636,15704383584),(1642,8634071607782069198907),(1645,4612235521361185693788),(1650,1080949679992610849),(1656,136355146301551),(1657,138554169589871),(1675,864788442750910480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101c347853d0d21 0x48c272813f014a 0x12e434486970fb2 0x48e58f805b0c1a) (w 0x3f403e87bb05b9 0x1234091840d0f6a 0x12e43228b1f026e 0x1a5409d805b0c1a)) (q (w 0x66405d4123801a 0xed439f8a7f1522 0x1a5a05dc0130796 0x2c7c41f80bb10be) (w 0x1a5430684b909a6 0xf2c02d868906f6 0x24a05dc00d0026 0x48c05d84db091a))) (q (q (w 0x1a241bd86950276 0x5602d8371002a 0x1a1c009884d0d65 0x24e0068a1b04e2) (w 0xaec46f8541050d 0x70425e8caf05f6 0x1f1c46989f10372 0x343568649014a)) (q (w 0x40c5138a1b008a 0x1ab41bd86bb0126 0xdc402d80150d0e 0x27c40e186b6802b) (w 0x1163598c4b0896 0x2a2049c8430dd9 0xbf406040bb84de 0x13417c81068207)))) (q (q (q (w 0x1a409a80e1103a 0x67a026c17700a6 0xd3200fc3b9003e 0x10ac1988cdb07a6) (w 0xc9416d82111372 0xeec6168ac31592 0x139401688230772 0xc0a029c0010746)) (q (w 0x3642e14107801a 0x77c2c08a55048a 0x4de5a986a08247 0x41c09dc45315b9) (w 0x12c62a413f826e 0x2ac00a404b8796 0x280c61f816b026e 0x1f1c35083e702e6))) (q (q (w 0x12c31a82710c32 0x1c040f38c470746 0x12e35983cb18aa 0x1c7a0a0c1c50ca5) (w 0x9c40544149801a 0x57e64082dc8297 0x24120b0c9d10775 0x1efc0f18701035e)) (q (w 0x3464080d90d6e 0x5ae363871d0d4a 0x194c62c8ce503ed 0x18740a2877f0eee) (w 0x1b1c240848d02d6 0x4c38086da82d7 0x25c64f80df02d6 0x2b435b8009012a))))) (q (q (q (q (w 0x52204ac00d0d4a 0x1a9413884b10026 0x1bac3db815e812f 0x243718c2f0bfe) (w 0x1a9435b800f002e 0x22c4e880970d22 0x57e00680ad012a 0x32020b5c1650f71)) (q (w 0x5c0048ba70f6e 0x5ac4be416d801e 0x5b4352815f0152 0x2b6a04ac095012e) (w 0x1c04482815f8ece 0x3e0078097012a 0x256352871b0b65 0x4bc0f98b4d0b19))) (q (q (w 0x2540908bf1182e 0x25600785b30d8e 0x1a4418d85f90d49 0x5ac30e800f0b66) (w 0x25638086c7012a 0x1e6a04bc00d04f9 0x34141416d801a 0x636006893a8307)) (q (w 0xaca0cec00d11ed 0x42a8419f8002 0x6be000878a8353 0x23b2002c0010009) (w 0x40f641b9801a 0x76e006880083ab 0x11620eec00d03c1 0x3429941e1801a)))) (q (q (q (w 0x7a600688f083c7 0x1b6a0f6c00d196d 0x3429b41ef801a 0x7ee006889e83e7) (w 0x2fba000c00107f5 0x3439941fd801a 0x226006808883ff 0x8ba043c00d010d)) (q (w 0x341194201801a 0x81e006820c8407 0x1ea104c00d14d5 0x34037407b801a) (w 0x3941458092801b 0x9140c1406f8ada 0x60e48280a88127 0xfaa006c00d0151))) (q (q (w 0x12ac52e420d81d2 0x8462558722841f 0x29210fc4a917bd 0x12d444e40a58026) (w 0x21e2558086845f 0xf22119c1451941 0x284c37b423f8e8a 0xc9436c84708487)) (q (w 0x24c2c0424d877a 0x60422287768127 0x24c32c417182e2 0x295457c4093828a) (w 0xd5c0ef82050232 0x46423284cc8303 0x295404980eb01d2 0xd5c0c0820b15f2)))))) (q (q (q (q (q (w 0x4ac366409383be 0x24c2a380e30bb2 0x180a049c1450cb2 0x8ba0c0c13d05ae) (w 0x16e405386ab181a 0x51431181810d56 0x541de41818dd2 0x1af20c0c1f10302)) (q (w 0xcb40c0863f0baa 0x1aac25a845307ba 0xbc45228a148303 0xcb404983cb063a) (w 0x1aac166845307ba 0x3720c0c1810c46 0x140cf801d0ace 0x41bc837306ca))) (q (q (w 0x1d541798af1077a 0x60431f831d0d7a 0x114c19686010dba 0x635582cd096a) (w 0x8bc03b81810175 0x1aac22984b50002 0x14421f81a48003 0x5dc3fa81c11496)) (q (w 0x7600a829a800b 0x2a2028c72b0291 0x220c0cd407788a6 0x90206ec00702c6) (w 0x606071825903f2 0x66e2c4812f0b5d 0x16cc0cfc1c71941 0x16dc2568121031a)))) (q (q (q (w 0x69634e84270226 0x2cf20f8c0670afd 0x15fc226858d05d2 0x2f40908c7b1672) (w 0x190c0c741f9825e 0x4c405e8c8f17e2 0x32a20c7c44d00ce 0x63c0a782e902f2)) (q (w 0x7e403381210366 0x5060e48140831f 0x173c2e8827b0465 0x5040c785d30b82) (w 0x4842288453089a 0x7e40988125017a 0x47c07d8920831f 0x8c015870100f2))) (q (q (w 0x8e0e2806702ce 0x7140118039029d 0x63c60a864500ce 0x4c405e812103f2) (w 0xae22686448047 0x19c0da81c50282 0xe4097857e8073 0x67a03cc1310046)) (q (w 0x66c2c680fb84f6 0x1144229844d0b16 0xe463d814500f2 0x4bc05e81210046) (w 0xba458b40238262 0xe62d1844d0b66 0x5640d98179029d 0xe601c80ab120a))))) (q (q (q (q (w 0x1e62f3844d0aa9 0x2414380801102bd 0x16ba055c0ab00d2 0x114422985b101f6) (w 0x2ac58a85a30b66 0x51401181210072 0x76429c84788073 0x147c28d83c1078e)) (q (w 0x7c44f640ab9432 0x1644055858b08a2 0x73414c81930f9e 0x2f622885c48157) (w 0x2f42e8848f08c1 0x2ac09485d70bb2 0x30c0d081930fc2 0x1104422829907ee))) (q (q (w 0x88c05f87cf039a 0x514089851f0416 0xe1409080391672 0x15fa055c0391672) (w 0x2ac05ec58d089a 0x174c22685c4817f 0xe405580bf0252 0xae01586528073)) (q (w 0xe401581330179 0x17a40d687528057 0x6600c8b130022 0x6d2055c73d15b5) (w 0x1ac0b3803d0356 0x162c2c480ab0032 0x49c656845108a6 0xac01c8023084e)))) (q (q (q (w 0x1ae00983c68033 0x19453a80250191 0x2ac3fd80110bd2 0x32f4647806b024e) (w 0x109c01580190266 0x302008c0230072 0x5c056809d114a 0x311c2298c4c802f)) (q (w 0x66412040198fb2 0x6fc56d40258322 0x1d9412f88348057 0x51439f850f0a12) (w 0xdba01cc165146e 0x56c0da406594fe 0x2ae01180a880d7 0x2a205ec1810b91))) (q (q (w 0x315405440bf8d3a 0x6d40d581b68183 0x3ee39280a88187 0x47e392822903ad) (w 0x38c0eb82610311 0x194409585d10e4a 0x19c417412f823e 0x38c5d481a70aca)) (q (w 0x15940268b188267 0x15920a0c08b015a 0x3860a080e101be 0x24342b880cf0691) (w 0x1ad40b3856d0dc2 0x1a3c06e80150ffa 0x2405880630066 0x174409980e1000e))))))) (q (q (q (q (q (q (w 0x194465a8cb10256 0x1baa004c1090242 0x654019c68f031a 0x241318b1880c7) (w 0x15602a8b188163 0x48414981d10065 0x2c40a28b99025e 0x32c0a340338012)) (q (w 0x1042b240cb81b6 0x32c142807f01ee 0x19d4641810b073a 0x1bbc1bd80550242) (w 0x2c640e581090446 0x10600480b10066 0x27c06380630105 0xcc58c81cb0082))) (q (q (w 0x2e6409781210cea 0xce02a8009028a 0xcc04e80df1905 0x16c2019c0b100aa) (w 0x2e6409780330156 0x2a2019c009028a 0x2e6409780330022 0x162a019c009028a)) (q (w 0xcc2e8812901f2 0x3e2004c1210012 0x3f458c4033827a 0x1bac5e381450c36) (w 0x241de83b90666 0x2c62004c0330b16 0x88c4a182970332 0xdec3514033827a)))) (q (q (q (w 0x2600480330dde 0x71c11d88930771 0x106164820e8067 0x1ab202ac1cf030d) (w 0x172432486bd11c6 0x115422385a880c7 0x20e1dd85a880ff 0x16a41ce805f0775)) (q (w 0x17e564848900fe 0x27e0908763084d 0xf0c22f816f08b5 0x1434224842908ee) (w 0x2534134856315be 0xe941d085950352 0x169c13883410106 0xde41b985ab1586))) (q (q (w 0x1fc2d284b10b52 0x27c2468ac90912 0x17e2d48c0d00be 0x19ec213839d0105) (w 0x1d84017832d0912 0x2642d285a1093a 0xbe2d483711592 0x2d3c41a8b3501cd)) (q (w 0x1664017850d1502 0x26e433d80fd0872 0x3034564848900be 0x7bc2d2402f8b52) (w 0xbc58b405f8b4e 0x168c2298136805f 0x2c5a02fc05f0026 0x102c01c407f9042))))) (q (q (q (q (w 0x2be426b85a10107 0x303403f805f00fa 0xdc4564802f0b52 0x4dc25a84048133) (w 0xfdc2d285a30132 0x17c03e83c109ae 0x16a4606802f00fe 0x2b2204ccac906e2)) (q (w 0x2642cc84b90176 0x1e342ac40998b4a 0x2ae207807c813f 0x2be43dd88d30f85) (w 0x2ac04c807d09ae 0x3034017805f00fe 0xbe1b88ac90b52 0x14c20e89271371))) (q (q (w 0xd9c25a813712a6 0x2b240a2859d020e 0x16a42d383a30b4a 0x1f62d1805f005e) (w 0x1fe2cc84b9020d 0x169c01785a500fa 0x165c0b4813680fb 0x46407584b5099a)) (q (w 0x61c52a810701d2 0x169c01785a503be 0x16a403e8c3300be 0x169c01785a500fe) (w 0x26e4226802080fb 0x51409f859d12a6 0xbc2d485a70746 0x1fe03e851f1592)))) (q (q (q (w 0x30b409b81cd0f09 0x114422981871372 0x1fc00a85a3089a 0x1fe03e8ac900be) (w 0xd5c09f83c700a5 0x545a381868133 0x147c03f8c330132 0xbc2d485a100fa)) (q (w 0x2fa03ec05f0b4e 0x166425c802f09ea 0x169403e8427028a 0x4dc24189b8805f) (w 0x4409d844d17fe 0x109c0c385a3005e 0x16a4564805f00fa 0x2a400986328023))) (q (q (w 0x1224055402f84e2 0x3c42f5874f00bf 0x1334091846480fb 0xe8c074811901d6) (w 0x17ac52a869906ae 0x3034078805b03be 0x2b24008837d00fa 0x20c09b407d805e)) (q (w 0x1f434d8669096a 0x2b2424483710df2 0x9bc054807f805e 0x20e03e8ac9166e) (w 0x102c24c81030351 0x85c26f84db02aa 0x4dc5be820b0432 0x19a435f85ef096a)))))) (q (q (q (q (q (w 0x62c31883770702 0x5143258371166e 0x2b24008802f0d36 0x2a403e80830d9a) (w 0x99a008cac904de 0x1b32041c48912c2 0x1752041c0830dae 0x18c400886130972)) (q (w 0x4603e86ad0d36 0x2665738aad0ad1 0x2a1408c81690999 0x1a6c25a81370163) (w 0x77c59b8a55045a 0x41c03e802f0022 0x77c59b80990d9a 0x2b24017807d0d5a))) (q (q (w 0x17c3da40998022 0x2fe08386cc80bf 0x26430984b900be 0x2b241b886ad0022) (w 0x4603e869b005e 0x118c4f380050f0d 0x2dc54a8165103a 0x1fc09b800580da)) (q (w 0x31ec090869b096a 0x440a28ac9104a 0x2b2413780a900fa 0x54041818680db) (w 0x18c403681130972 0x1f435680110d36 0x2952036cac9005e 0x24403fc82501c6)))) (q (q (q (w 0x44a041c14503be 0x1394041809981ea 0x1ab4036805f0d9a 0x1a6c0178ac906e2) (w 0x3112008c01100fa 0x40413c406d8026 0x11444dc8137185a 0x2b24010844d08a6)) (q (w 0xe240a540118022 0x4c428a86888043 0xd2c009897b14e6 0x78c323407d8022) (w 0x216c30840838d52 0x21842e340b78c1a 0x840098a62818f 0x10b4192819c8197))) (q (q (w 0x10bc62340cf8e36 0x31cc65e81e701b7 0x4c1e58c550e02 0x37606581450042) (w 0x209c3fd817d1355 0x4c1e58c550e02 0x84036802101ba 0x5140168cbc81bb)) (q (w 0xe1c229804a81bf 0x1c0405b81e7042a 0x32c00983cb18aa 0x16c01083890022) (w 0x86010806d01ba 0x14c35584eb018d 0x1aa400887290822 0x1332025c0f103be))))) (q (q (q (q (w 0x26ac36489f7037a 0x20c2fa85290d56 0x43434c81df0096 0x514010801101e2) (w 0x10cc0bf84608097 0x1e0038753037a 0x44115808f1479 0x2ddc39584ab028a)) (q (w 0x1540a740838096 0xe942c885d71502 0xee439086fd073a 0x1aec51f86950bea) (w 0x185453d8184818f 0x1c8454a86530af2 0x138c01686451426 0x31c0a2820b0436))) (q (q (w 0x2ca40b58c7c8197 0x14a41e3800703ce 0x10b4051819c81bb 0x315c2fb8c810147) (w 0x3760f1852901ba 0x284c3908d170499 0x37401686451032 0x20c06381450196)) (q (w 0x20c03d80110042 0x13ac43085d68107 0x104402980c78126 0x442558c130e56) (w 0xa52065c35703be 0x31a06ec3c70456 0x77c00886bb0bea 0xd5c0a280dc818f)))) (q (q (q (w 0x15b40f1802c81bb 0xd5c0ef80dd12ae 0x12c04180cb018e 0xa0451f404b8042) (w 0x33a041ca6319e2 0x2c3c03c40c78436 0x25438087bb000e 0x86c28f81e1018e)) (q (w 0x8ac04740078a36 0x44003890518aa 0x10bc34b4007828a 0x36c63940798c56) (w 0x2560298cf2811f 0x1c04787991976 0x1e643ee40c781e2 0x58c63c40cb9712))) (q (q (w 0x26ac47984cd0a8e 0x14c65d40cf83be 0x24c47180cf18aa 0x31c1ab80cb000e) (w 0x44025808301be 0x13dc10840078042 0x12ac054821b0372 0x3743be82528097)) (q (w 0x1df405c80070042 0x1e646644083800e 0x20c0108093988a 0x26b40144007800e) (w 0xb432786450212 0x282c57c4083828a 0x31ec033808306ae 0x1542384083828a)))))))) (q (q (q (q (q (q (q (w 0x26b43be80a880ab 0x51404181310126 0x1fa049c021000e 0x1c048809303be) (w 0x2a2003c021028a 0x1c101407f9536 0x81c5098c808127 0x78c4c1875517ee)) (q (w 0x16c396801100fe 0x26fc42440c7800e 0xef437e84230bae 0x1aec32b85f50772) (w 0xf1c0ed40cb8022 0x87c1648c57019f 0x260c10a80a70bf2 0x32c0498bf701b7))) (q (q (w 0x1c02d8021018e 0x1c02d872d01f6 0x31e1e381e68127 0x1bf46788a3f14c6) (w 0x8400886bb0bea 0x1040f640cb8126 0x79c01488708083 0x37e02d80c50c1a)) (q (w 0x81c38087bb0081 0x37e28d805b01be 0x18340f3845310e1 0x16c06f80a7075a) (w 0x37e28d801103c2 0x23c2f980a70081 0x17d406f862300f2 0x7b2020c05b0022)))) (q (q (q (w 0x29c35983c714ae 0x104343861108a6 0x24c02d872d0042 0x10606580071336) (w 0x33cc4ca80fd030d 0x10465d89050bea 0x24c00380210022 0x28fc1408a628083)) (q (w 0x314469878080f3 0x1c0088215011f 0x79c5f081ba8197 0x3844d28c4681c3) (w 0xb240678701197a 0x54402d80a70bf2 0x4403c80cb011e 0x10404980070042))) (q (q (w 0x24140198c8e80f3 0x44049804100f2 0xf1c48486e68067 0x16c31086950542) (w 0x17dc051861c8083 0x188c15083c70c32 0x219a025c05b0096 0x78c02589630726)) (q (w 0x1aca025c01100b6 0x17e410f82c9019e 0x12c3438611014e 0x16c39680210082) (w 0x106003899b0066 0x298c025c3c70541 0x37c15c81fc80f3 0x10403c899b0e5a))))) (q (q (q (q (w 0x1c02d80210066 0x1cb45f280a88083 0x75c39c83b880f3 0x1cb4008807903c6) (w 0x104003899b00b6 0x33cc4d7818880f3 0x224c1d181db01c6 0x17e405383b90592)) (q (w 0x32ec6788c55132a 0x444cd804100f2 0x106019800700b6 0x195c2fa82290df9) (w 0x181a047c6bb00f3 0x8a4537409390c6 0x17e416480cf14e6 0x17d404980a7042a))) (q (q (w 0x295c06740a380b6 0x1aca065c215014e 0x184405380cb043e 0x23c01080a30d0e) (w 0x1c02d80330082 0x8a43d8408f8022 0x1fbc09c81808147 0x1041dc80a30496)) (q (w 0x23c00880070066 0x442fa8092811f 0x24e0208033000e 0x32f40e387c70299) (w 0x17e416480cf0e02 0x1e404980a7042a 0x1c02d80210022 0x1e604780410066)))) (q (q (q (w 0xe8c647822919e5 0xcc00880790772 0x1a1a019c08f0082 0x8406586b308a6) (w 0x1c30886bb00b6 0xce04780331976 0x33c36182cd0d11 0x1e54020c20f0592)) (q (w 0x10203cc0a7042a 0x184c10a805b014e 0x184c03c80a91992 0x12c622404180b6) (w 0xcc02086ca8097 0x1c02d872d0042 0x8a453985f88067 0x1e612e81888083))) (q (q (w 0x175c32b818100fd 0x1c02d81210e5a 0xcc09881250046 0x29c10a800c80ff) (w 0x1cb4011811300fe 0xcc010800700b6 0x1060988040801b 0xa3c27280bd0695)) (q (w 0x49400381130242 0x34020408f8066 0x1fc05480db011e 0x16c089872d0042) (w 0x360198023000e 0x34054811f127d 0xcc39680230262 0x2a8a006c00700b6)))))) (q (q (q (q (q (w 0x28423f81050626 0x38c489820d0c76 0xc03a875709d6 0x87427984e50d9a) (w 0x13b2001c6ad0242 0x3243a98089091a 0x2a40258c45019e 0x29c39680210006)) (q (w 0x34365821500b6 0xe00380330226 0x340018cc90171 0xe003805b0e5a) (w 0x193c003c4e50051 0x3632486450cb2 0x4448680130b5d 0x862d385a30b4a))) (q (q (w 0x79c1e380290b5d 0x3745f98a130b66 0x3bc2d485a50022 0xc01085a30b3a) (w 0x3bc2d480110f8a 0xce00185a70b3a 0x4450982070b65 0x167407785a90b6e)) (q (w 0xcc00185990b46 0x16a407785a70f8a 0xce00180110b3a 0x2fcc0c680e10b65) (w 0x8a42d285b70956 0x168c00185a90066 0x6942fa40418006 0x51400885a70b52)))) (q (q (q (w 0xc02085b90066 0x82019c0030b46 0x4450b40418006 0x7541fb80548097) (w 0xcb4194839f0ade 0xee42d98325064e 0x442d38a13077a 0x1042d285b70956)) (q (w 0x167407785a909ea 0x10600185a30006 0xc020804b0b71 0x12e0ee85a28083) (w 0x109c00180410b51 0x8a45ed40418006 0x16c4020804b07ea 0x16942db84ab0066))) (q (q (w 0x9240f940038006 0x14d43af89a68067 0xb94447404180be 0xc3a080271512) (w 0x1c6a025ca11004f 0x641dc4055948e 0x3154380806d03ce 0x4c1e58011005e)) (q (w 0x14c02086aa8033 0xd40ef83c714aa 0x3c434c810d0d36 0x1d3a017c00300b6) (w 0x1060018011103e 0x441e3835b01ad 0xa036c0190006 0x14c121805580aa))))) (q (q (q (q (w 0xbc008804100da 0x2c9a029c019030e 0xf1c318825504d2 0x1d3c1e2839d0156) (w 0x1b1a036c0030912 0xd5c1ad86310066 0x1d63668669078e 0x27c11e8191155d)) (q (w 0x82c5be863103be 0x1fe00180270906 0xce33480330c61 0x8b40ef80b114a9) (w 0x1b3403f86c70066 0x640c3805300da 0x1043444053860e 0x2243ec801e8113))) (q (q (w 0x61c01780530d12 0x20200fc0030032 0x1832029c0030912 0x7c11286130096) (w 0x61c01780110972 0x1d0437b401f8032 0x1041de8a13064a 0x12e00885f50006)) (q (w 0x17d402580890d2d 0xf041ab404b8022 0x1fc363803311ce 0x1b436680750d8a) (w 0x61c016804b0d12 0x7437b40338006 0x9c02980bf0bea 0x4400f8033044a)))) (q (q (q (w 0xba00ec019030e 0x4452786ad00aa 0x7400fc6ad0d0e 0x118a00ec019030e) (w 0x68a017c03506ae 0x332404a86f90402 0x115420387410906 0x7c01787bb078e)) (q (w 0xc28f851b006a 0xbe0528904803f 0x7c56d8225004e 0x7600c8003003a) (w 0x1a5a00fc8d3030d 0x4342fa86e90052 0x4400f823f0ada 0x17d414e40338006))) (q (q (w 0x6ba019c0110066 0xea4194801b0ab6 0xb341dc83bd05fe 0x303c35786b30d7a) (w 0x4401986990d0e 0x640c3801d0082 0x1d3c05580ba8037 0x1b0c25a80030912)) (q (w 0xa434440338d36 0xcc00386cc8097 0x1ab4003c6890d86 0x640c3801b0d36) (w 0xa3c014401b803a 0x16c37486230d2e 0x315400f87008053 0x6600c801d0036))))))) (q (q (q (q (q (q (w 0x140ef817106ad 0xd4098866900da 0x31ec0018121005a 0x9a428540058032) (w 0x63200dc0030912 0x2fc4322865909ca 0x9c00d80bf0262 0x44c25c8825044a)) (q (w 0xd2c0098091000a 0x29200ec0190212 0xc6648013000a 0x1600c801d0046) (w 0x7600c807d0211 0x20c4128131000d 0x74002834b0212 0x12c36140078032))) (q (q (w 0x342728131003f 0x2094112801b0052 0x424048801d000e 0x1e00280190696) (w 0x1c006c0231889 0x952002c019000a 0x1d3c132839d0772 0x1e0a2822904fe)) (q (w 0x660a2816d00b5 0xe7400dc74f030d 0x4411484b70772 0x660018019028a) (w 0x1d3c2ba839d0885 0x51430680131806 0x12e43098781051a 0x51402d80111436)))) (q (q (q (w 0x300c4e8401d8006 0x4459083bd030e 0x2daa011c0030026 0x1f6439081870722) (w 0x4c00883b90fde 0xf22011c0050046 0x952013c013014a 0x8a413f848517c2)) (q (w 0x4e43b7402d828a 0x5cc08782128067 0x36442980251262 0x1fbc36b83990c62) (w 0xb436681870066 0xcf419f83430596 0x29c1b6836b059e 0x184c2f786bf0d12))) (q (q (w 0x7401380230d5a 0x16c00180110026 0x1a1a00ec005028a 0x2dc05389bb03fe) (w 0xba4513402384e2 0x17d409c8a130d6e 0x6c01487ef0fb2 0x2ecc01183b9073a)) (q (w 0x140a2805b003a 0x16c00f80030022 0x6e00e8005028a 0x1394343892b0c21) (w 0x9bc1148029140e 0x4400e8bb30036 0x140a2805b0006 0x43c08b891e8037))))) (q (q (q (q (w 0xd6c0e68441078e 0xbc0098b21080e 0x140a2800315b6 0x6fc4f8401d8036) (w 0x31540158a088053 0x7400d8005028a 0x310c024846c8037 0x11454889f1032e)) (q (w 0x760e68b21028a 0x12e400880130045 0x51402d801b0226 0x11040c34023800a) (w 0x128414c402b880e 0x26402d402d84ca 0x1400d8145004e 0xc015802f0006))) (q (q (w 0x6c0908005028a 0x211405d402f8046 0x51402d81130972 0x8c00d8121030e) (w 0xa2019c0050006 0xbc0028029828a 0x7a01ac023030e 0xd411f802d01ca)) (q (w 0x16c00d81210066 0x61c0178005028a 0xbc00680230006 0x3601080058036) (w 0x17d42dc8041162d 0x109c2d480110b4e 0x74a00dc00d000a 0x442fa85b9000e)))) (q (q (q (w 0x142d3801b0b52 0x16e2003c003001a 0x16a400885f50032 0x1c00285a70036) (w 0x2c5c00e85b28023 0x1c2d780110896 0x1e001801b000a 0xac013818d0b65)) (q (w 0x5142cc84b90b52 0x48400685a50036 0x1400180070b46 0x16bc04680768007) (w 0x166425c85a30006 0x142d2801b028a 0x1611080ae8007 0x1e00983cb0fc5))) (q (q (w 0x4c1e580651171 0x18cc0604007800e 0x1e00387450026 0x313a006c1c30ae5) (w 0x1e340c987e10446 0x71c0a28a91029e 0x3b40f240118006 0xc3a7843d01e6)) (q (w 0x50c0c34013800e 0x61a00cc0070006 0x5940b587db14b6 0x1c063401b800e) (w 0x2acc1238aa4803b 0x26543eb8cf1012e 0x1cb400e80fb191e 0x54144801b01e2)))))) (q (q (q (q (q (w 0x7600d82090036 0x11a405686930115 0x26cc03888db01a2 0x49c0338615030e) (w 0xc00d86d5003a 0x19c176401d800e 0x55c0568b13013a 0x61c113800b0fea)) (q (w 0x6c36a801d026a 0x174a00ec003000e 0x7d451f85c1010e 0x1c940c14021818a) (w 0x10c11c80c28047 0x5940b580850f0e 0x1e62013c0070f32 0x1340ab402b800e))) (q (q (w 0x56c0c38b130756 0xb6001800700ce 0x9c396802b0045 0x30200ec0f1003a) (w 0x8e00e872b046a 0x1d543928a7b1171 0x175a011c01d0046 0x4b409583370a5e)) (q (w 0x7a40108bd30e3a 0x1b2c58286c68043 0x146401086890d86 0xdec11886568043) (w 0x7da013c0f10c5a 0x27bc2468a3b0256 0x9c0f4839d17a6 0x7401187010e56)))) (q (q (q (w 0x1941668cbe805f 0x260c3928c571902 0x74078802f1536 0x20dc0f540338046) (w 0x17f41fc82471686 0x18c436586c70b96 0xcc32586c3043a 0xc00380b3030e)) (q (w 0xce00e80230e02 0x2a6c62b870d1901 0x3fc246802f18fe 0x8c00a80210782) (w 0xcc078801d0e56 0x232c363402f800e 0x123401786c30d96 0x5401083c101fe))) (q (q (w 0x1cac07880070066 0x7a2010c023003a 0x1d543f7804f004e 0x8c380872b0042) (w 0xd4c3ad4021803a 0x10cc4a684251562 0x9e001813502f2 0x1bd43738a5f0ddd)) (q (w 0x142017c6950d76 0x61a019c01d0046 0x1c00180b3004e 0x9c239849a804f) (w 0x315c640837b07f2 0xcc63f8a9b0e4a 0x8c00e872b01e2 0x1c04395807b0042))))) (q (q (q (q (w 0x1aa010c01d0046 0x574069858500ce 0x1b2c36383f903d6 0x8432586890d86) (w 0x7600e80230e02 0xaf41f484a50a21 0x1dc400389690882 0x6fc14c81930362)) (q (w 0x147429e800e8043 0x1a412281570042 0x243f7829900ba 0x1dc40df89ed00b2) (w 0x1b5407c81870056 0x640bd8145000e 0x26001801d027a 0x1d5402781fb005d))) (q (q (w 0x61c38087710052 0x4f439680090022 0xc003801d028a 0xfc356400981e2) (w 0x49c3f783b90d12 0x10e407682bd002e 0x1cc187811700ce 0x236c236801502ae)) (q (w 0x261c00587410386 0xc203801b0fea 0x3e0038009030e 0x18342de8bb50c39) (w 0x7a425c8a1b0226 0x4c4b38039002a 0x12243a786f3073a 0x240c3826f01e2)))) (q (q (q (w 0xc7a008c00f000e 0x2bfc30e40178442 0x12e450d8b990eea 0x3c43f7805703d2) (w 0x5c052801504de 0x4400780090006 0x64016803a8033 0x1c36a801101ca)) (q (w 0xc00b80a5002a 0x3352008c00f0012 0x1c36a874f0026 0x5c31886ad014a) (w 0x12e402780030012 0x3c00b80110c26 0x240788003030e 0x70c0a4400f800e))) (q (q (w 0x4541108a911766 0x122437981870e7e 0x1c004826f0006 0x12d436b4011801e) (w 0x15343ae85ed0d06 0xc110871909c6 0xee2009c0f1000e 0x1fd43f78013002a)) (q (w 0x234c072800f18aa 0x240088007030e 0x1444124853e802f 0x177c3ae85ed0d06) (w 0x2cc38c84e3177e 0xc09a80070442 0xef424c80368033 0x6436a801501fe))))))))) (q (q (q (q (q (w 0x70c2b680e5002e 0x4400787f511a6 0x5e0038009030e 0x6cc03781c102c1) (w 0x1a40bb847f062a 0x2cc009877f04da 0x240c380030442 0x3c00b8701000e)) (q (w 0x7a2009c0110fde 0x1fbc00980151766 0x5c008800904de 0x13400c4013801e) (w 0x1dfc136847f00ca 0x4400182210166 0x5c0038009030e 0x2ecc0a440118026))) (q (q (w 0x2413780170022 0x3c4007801f001e 0x61a007c00904de 0x3c09e8943037e) (w 0x2600180070012 0x3343f5835d008d 0x2dc408b811d01aa 0x5d40e18b55123e)) (q (w 0x1c11381870016 0x2e001801b0012 0xf40ab80e904b5 0x1c11b818702ea) (w 0x2400581a707ba 0x1224207828a8017 0xee2007c00700be 0x29400787ef00c2)))) (q (q (q (w 0x2c0028007002a 0x26a008c0030012 0x1c008818704ba 0x3a40a940118012) (w 0xd5c0ef80b50dca 0x1352009c0070006 0x46c08c81110f06 0x89c548802501d2)) (q (w 0xc0c381750026 0x2400bc1a7000e 0x434b40198022 0x49c503859309ca) (w 0x1fbc0e081e900c6 0x3c00680151522 0x5d40d380131766 0x240038019030e))) (q (q (w 0x1e40c340018022 0x4008c0e3000e 0x272429e40018012 0x213c3f786cd0d8e) (w 0x2943628b37001e 0x24001800b000a 0x1600480110002 0x1b1c06c80311381)) (q (w 0x3c00680250fde 0x2cdc0ba80131522 0x1a243568007002e 0x2400281a70002) (w 0xae2000c0090022 0xc4ae8b470446 0x40c38229000e 0x70012))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h79 h84 h87 h90 h95 h109 h112 h119 h123 h125 h128 h143
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u142 := (R Z3451 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2076592 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1381,Z2670,Z4015⟩,⟨Z404,(R Z1628 u160 160),Z2948,Z4101⟩,⟨Z718,(R u34 Z1916 34),Z3220,Z718⟩,⟨(R u87 Z1063 87),Z2232,(R Z3907 u107 107),(R u87 Z1063 87)⟩⟩,⟨⟨(R u65 Z115 65),Z1430,(R (R Z2747 u119 119) u125 125),Z4048⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 (R u1 Z1666 1) 34),(R Z3015 u90 90),(R Z4118 u107 107)⟩,⟨Z777,(R (R Z1983 u47 47) u167 167),(R u63 Z3243 63),Z777⟩,⟨(R u82 Z1120 82),Z2331,Z3927,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1497 u95 95) u125 125),Z2801,Z4065⟩,⟨Z575,(R u98 Z1739 98),Z3085,(R Z4134 u112 112)⟩,⟨Z814,Z2076,Z3328,Z814⟩,⟨(R u87 Z1211 87),Z2488,Z3946,(R u87 Z1211 87)⟩⟩,⟨⟨(R u87 Z329 87),Z1536,(R Z2884 u184 184),(R Z4082 u107 107)⟩,⟨(R u79 Z646 79),(R u98 Z1828 98),(R u63 Z3125 63),Z4153⟩,⟨(R Z938 u23 23),(R u98 Z2161 98),Z3794,(R Z938 u23 23)⟩,⟨Z1277,(R Z2616 u179 179),Z3989,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1393 u95 95) u123 123),Z2679,Z4036⟩,⟨(R u65 Z437 65),(R Z1632 u160 160),(R (R Z2961 u123 123) u125 125),(R (R Z4105 u103 103) u112 112)⟩,⟨Z722,(R u98 Z1937 98),(R (R Z3225 u125 125) u128 128),Z722⟩,⟨Z1074,Z2269,Z3912,Z1074⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1444 u84 84) u90 90),Z2753,Z4052⟩,⟨Z528,(R u98 (R u65 Z1692 65) 98),(R u63 Z3023 63),(R Z4122 u107 107)⟩,⟨Z792,Z2016,(R u63 Z3266 63),Z792⟩,⟨(R u87 Z1158 87),Z2341,(R Z3931 u112 112),(R u87 Z1158 87)⟩⟩,⟨⟨(R u65 Z238 65),Z1504,(R u63 Z2808 63),(R Z4069 u109 109)⟩,⟨Z608,Z1746,(R Z3092 u188 188),(R Z4138 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2112 u107 107) u109 109),Z3506,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u87 Z1218 87),Z2537,(R Z3951 u109 109),(R u87 Z1218 87)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z1546,Z2904,(R Z4086 u112 112)⟩,⟨(R u79 Z656 79),(R u98 Z1838 98),(R u63 Z3135 63),Z4157⟩,⟨Z963,(R (R Z2191 u47 47) u171 171),Z3848,Z963⟩,⟨(R Z1285 u90 90),Z2624,(R Z3995 u107 107),(R Z1285 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1400,(R Z2697 u84 84),(R Z4040 u109 109)⟩,⟨(R u65 Z446 65),Z1649,Z2989,(R Z4110 u103 103)⟩,⟨(R u111 (R u79 Z754 79) 111),(R u98 Z1948 98),(R u63 Z3232 63),(R u111 (R u79 Z754 79) 111)⟩,⟨(R u82 Z1103 82),(R (R Z2274 u107 107) u112 112),Z3916,(R u82 Z1103 82)⟩⟩,⟨⟨Z139,(R Z1470 u157 157),Z2783,(R Z4056 u112 112)⟩,⟨(R u79 Z543 79),(R u34 Z1715 34),(R u63 Z3030 63),(R Z4126 u109 109)⟩,⟨Z796,Z2025,(R u63 Z3270 63),Z796⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2375,Z3935,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩,⟨⟨Z276,Z1515,(R u63 Z2820 63),Z4074⟩,⟨Z614,Z1769,Z3111,Z4144⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2145 98),Z3633,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1228,(R u34 (R u18 Z2557 18) 34),Z3956,Z1228⟩⟩,⟨⟨Z384,(R Z1551 u90 90),(R (R Z2910 u119 119) u128 128),Z4092⟩,⟨(R Z694 u142 142),Z1852,(R u63 Z3139 63),Z4161⟩,⟨(R u18 Z985 18),Z2223,Z3896,(R u18 Z985 18)⟩,⟨Z1341,(R (R Z2642 u119 119) u123 123),(R Z4000 u112 112),Z1341⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1411,(R Z2724 u181 181),Z4044⟩,⟨(R u65 Z452 65),(R (R Z1656 u95 95) u128 128),Z2994,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u111 (R u79 Z763 79) 111),Z1961,(R u63 Z3237 63),(R u111 (R u79 Z763 79) 111)⟩,⟨(R u82 Z1113 82),(R (R Z2300 u47 47) u173 173),Z3923,(R u82 Z1113 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1490,Z2794,Z4061⟩,⟨(R u79 Z555 79),(R u98 Z1732 98),(R u63 Z3037 63),(R Z4130 u109 109)⟩,⟨(R u79 Z806 79),(R (R Z2058 u103 103) u112 112),(R u63 Z3274 63),(R u79 Z806 79)⟩,⟨Z1182,(R (R Z2458 u47 47) u176 176),Z3939,Z1182⟩⟩,⟨⟨(R Z295 u66 66),Z1529,Z2869,Z4078⟩,⟨Z618,(R u34 Z1800 34),(R (R Z3119 u123 123) u128 128),Z4149⟩,⟨(R u82 Z912 82),(R u98 Z2154 98),Z3642,(R u82 Z912 82)⟩,⟨Z1248,(R u98 (R u82 Z2586 82) 98),Z3960,Z1248⟩⟩,⟨⟨Z400,(R u63 Z1566 63),(R Z2934 u185 185),Z4096⟩,⟨Z704,(R (R Z1899 u103 103) u109 109),(R Z3198 u190 190),Z4165⟩,⟨(R u87 Z1053 87),Z2228,Z3903,(R u87 Z1053 87)⟩,⟨(R Z1367 u155 155),Z2652,Z4010,(R Z1367 u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1389 u95 95) u123 123),Z2671,Z4016⟩,⟨Z405,(R Z1629 u160 160),Z2958,Z4102⟩,⟨Z719,(R u34 Z1918 34),Z3221,Z719⟩,⟨(R u87 Z1064 87),Z2233,(R Z3908 u109 109),(R u87 Z1064 87)⟩⟩,⟨⟨(R u65 Z117 65),Z1439,(R (R Z2748 u119 119) u125 125),Z4049⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 (R u1 Z1668 1) 34),(R Z3016 u90 90),(R Z4119 u107 107)⟩,⟨Z789,(R (R Z1984 u47 47) u167 167),(R u63 Z3245 63),Z789⟩,⟨(R u82 Z1121 82),Z2332,(R Z3928 u103 103),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1499 u95 95) u125 125),Z2802,Z4066⟩,⟨Z584,(R u98 Z1740 98),Z3086,(R Z4135 u112 112)⟩,⟨Z815,Z2077,Z3493,Z815⟩,⟨(R u87 Z1212 87),Z2499,Z3948,(R u87 Z1212 87)⟩⟩,⟨⟨(R u79 Z331 79),Z1540,(R Z2885 u184 184),(R Z4083 u109 109)⟩,⟨(R u79 Z647 79),(R u98 Z1829 98),(R u63 Z3126 63),Z4154⟩,⟨(R u87 Z960 87),(R u98 Z2163 98),Z3799,(R u87 Z960 87)⟩,⟨Z1280,(R Z2619 u179 179),Z3992,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1394,Z2681,Z4037⟩,⟨(R u65 Z440 65),Z1643,(R (R Z2964 u123 123) u125 125),(R Z4107 u103 103)⟩,⟨Z723,(R u98 Z1938 98),(R (R Z3226 u125 125) u128 128),Z723⟩,⟨Z1076,(R (R Z2270 u107 107) u112 112),Z3913,Z1076⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1446 u84 84) u90 90),Z2755,(R Z4053 u103 103)⟩,⟨Z532,(R u98 (R u65 Z1694 65) 98),(R u63 Z3024 63),(R Z4123 u107 107)⟩,⟨Z793,Z2019,(R u63 Z3267 63),Z793⟩,⟨(R u87 Z1161 87),Z2343,Z3932,(R u87 Z1161 87)⟩⟩,⟨⟨(R u65 Z239 65),Z1510,(R u63 Z2811 63),(R Z4070 u112 112)⟩,⟨Z611,Z1751,(R Z3093 u188 188),(R Z4139 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2122 34),Z3602,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1222,Z2538,(R Z3952 u112 112),Z1222⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z1547 u90 90),(R (R Z2906 u119 119) u128 128),Z4087⟩,⟨(R u79 Z658 79),(R u98 Z1839 98),(R u63 Z3136 63),Z4158⟩,⟨(R Z967 u84 84),(R (R Z2193 u47 47) u171 171),Z3866,(R Z967 u84 84)⟩,⟨(R Z1286 u90 90),Z2630,(R Z3996 u107 107),(R Z1286 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1401,(R Z2699 u84 84),(R Z4041 u112 112)⟩,⟨(R u65 Z447 65),(R Z1653 u95 95),Z2990,(R Z4111 u103 103)⟩,⟨(R u79 Z755 79),(R u98 Z1949 98),(R u63 Z3233 63),(R u79 Z755 79)⟩,⟨(R u82 Z1107 82),Z2282,Z3917,(R u82 Z1107 82)⟩⟩,⟨⟨Z172,(R Z1473 u157 157),Z2788,Z4058⟩,⟨(R u79 Z544 79),(R u34 (R Z1729 u2 2) 34),(R u63 Z3031 63),(R Z4127 u109 109)⟩,⟨Z797,Z2031,(R u63 Z3271 63),Z797⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R Z2377 u109 109) u112 112),Z3936,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩,⟨⟨Z281,Z1516,(R u63 Z2823 63),Z4075⟩,⟨Z615,(R (R Z1793 u103 103) u107 107),Z3112,Z4146⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2148 98),Z3637,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1234 u84 84),(R u34 (R u18 Z2561 18) 34),Z3957,(R Z1234 u84 84)⟩⟩,⟨⟨Z386,(R Z1552 u90 90),(R Z2911 u128 128),Z4093⟩,⟨(R Z695 u142 142),Z1854,(R u63 Z3140 63),Z4162⟩,⟨Z1023,Z2224,Z3899,Z1023⟩,⟨(R Z1363 u155 155),(R (R Z2645 u119 119) u123 123),Z4004,(R Z1363 u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1413,(R Z2726 u181 181),Z4045⟩,⟨Z455,(R (R Z1657 u95 95) u128 128),Z2997,(R (R Z4115 u107 107) u112 112)⟩,⟨(R u111 (R u79 Z765 79) 111),Z1964,(R u63 Z3238 63),(R u111 (R u79 Z765 79) 111)⟩,⟨(R u82 Z1114 82),(R (R Z2302 u47 47) u173 173),Z3924,(R u82 Z1114 82)⟩⟩,⟨⟨Z194,(R Z1494 u95 95),Z2795,Z4062⟩,⟨(R Z562 u107 107),(R u98 Z1735 98),Z3071,(R Z4131 u109 109)⟩,⟨(R u79 Z808 79),(R (R Z2059 u103 103) u112 112),Z3317,(R u79 Z808 79)⟩,⟨Z1199,(R (R Z2459 u47 47) u176 176),Z3942,Z1199⟩⟩,⟨⟨(R Z296 u66 66),Z1530,(R Z2880 u184 184),(R Z4079 u103 103)⟩,⟨Z628,(R u34 Z1810 34),(R (R Z3120 u123 123) u128 128),Z4150⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R u98 Z2157 98),Z3697,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90)⟩,⟨Z1254,(R u98 (R u82 Z2587 82) 98),Z3984,Z1254⟩⟩,⟨⟨Z401,Z1606,(R Z2935 u185 185),Z4098⟩,⟨Z705,(R (R Z1900 u103 103) u109 109),(R Z3199 u190 190),Z4166⟩,⟨Z1057,Z2229,Z3904,Z1057⟩,⟨Z1369,Z2653,Z4012,Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1390 u95 95) u123 123),Z2673,Z4034⟩,⟨(R u1 Z421 1),(R Z1630 u160 160),(R (R Z2959 u123 123) u125 125),(R (R Z4103 u103 103) u107 107)⟩,⟨Z720,(R u98 Z1932 98),Z3222,Z720⟩,⟨(R u87 Z1065 87),Z2242,(R Z3909 u112 112),(R u87 Z1065 87)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1441 u84 84) u90 90),(R (R Z2750 u119 119) u125 125),Z4050⟩,⟨Z512,(R u34 (R u1 Z1669 1) 34),(R Z3017 u90 90),(R Z4120 u107 107)⟩,⟨Z790,Z2011,(R (R u63 (R Z3247 u47 47) 63) u191 191),Z790⟩,⟨Z1126,Z2333,(R Z3929 u107 107),Z1126⟩⟩,⟨⟨(R u65 Z233 65),Z1500,Z2804,(R Z4067 u103 103)⟩,⟨Z593,(R u98 Z1742 98),Z3087,(R Z4136 u112 112)⟩,⟨Z817,Z2089,Z3495,Z817⟩,⟨(R u87 Z1216 87),Z2513,(R Z3949 u103 103),(R u87 Z1216 87)⟩⟩,⟨⟨(R u87 Z332 87),Z1541,Z2897,(R Z4084 u109 109)⟩,⟨Z650,(R u98 Z1836 98),(R u63 Z3127 63),Z4155⟩,⟨(R u87 Z961 87),Z2174,Z3823,(R u87 Z961 87)⟩,⟨(R Z1282 u90 90),(R Z2620 u179 179),(R Z3993 u103 103),(R Z1282 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1395,Z2690,(R Z4038 u103 103)⟩,⟨(R u65 Z441 65),Z1644,Z2965,(R Z4108 u103 103)⟩,⟨(R u79 Z751 79),(R u98 Z1942 98),(R (R Z3227 u125 125) u128 128),(R u79 Z751 79)⟩,⟨(R u18 Z1088 18),(R (R Z2271 u107 107) u112 112),Z3914,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1447,Z2781,(R Z4054 u107 107)⟩,⟨(R u79 Z539 79),(R u98 (R u65 Z1695 65) 98),(R u63 Z3025 63),(R (R Z4124 u109 109) u112 112)⟩,⟨Z794,Z2020,(R u63 Z3268 63),Z794⟩,⟨(R u87 Z1167 87),Z2345,Z3933,(R u87 Z1167 87)⟩⟩,⟨⟨Z244,Z1512,(R u63 Z2814 63),Z4072⟩,⟨Z612,Z1763,(R Z3094 u188 188),(R Z4140 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2131 34),Z3613,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1223,Z2539,Z3954,Z1223⟩⟩,⟨⟨Z353,(R Z1548 u90 90),(R (R Z2907 u119 119) u128 128),Z4090⟩,⟨(R Z669 u109 109),(R u98 Z1840 98),(R u63 Z3137 63),Z4159⟩,⟨(R u18 Z974 18),(R (R Z2195 u47 47) u171 171),Z3868,(R u18 Z974 18)⟩,⟨(R u18 Z1303 18),Z2636,(R Z3998 u109 109),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1404,Z2700,Z4042⟩,⟨(R u65 Z449 65),(R (R Z1654 u95 95) u128 128),Z2991,(R Z4112 u103 103)⟩,⟨(R u111 (R u79 Z757 79) 111),(R u98 Z1950 98),(R u63 Z3234 63),(R u111 (R u79 Z757 79) 111)⟩,⟨(R u82 Z1108 82),(R (R Z2297 u47 47) u173 173),Z3918,(R u82 Z1108 82)⟩⟩,⟨⟨Z185,Z1478,Z2789,Z4059⟩,⟨Z546,(R u98 Z1730 98),(R u63 Z3035 63),(R Z4128 u109 109)⟩,⟨(R u79 Z804 79),Z2053,(R u63 Z3272 63),(R u79 Z804 79)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R Z2456 u47 47) u176 176),Z3937,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩,⟨⟨Z287,Z1525,Z2859,Z4076⟩,⟨Z616,(R (R Z1794 u103 103) u107 107),Z3113,Z4147⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2151 98),Z3639,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1235,(R u98 (R u82 Z2577 82) 98),Z3958,Z1235⟩⟩,⟨⟨Z396,(R u63 Z1557 63),Z2912,Z4094⟩,⟨Z701,Z1866,Z3177,Z4163⟩,⟨(R u87 Z1051 87),Z2226,Z3901,(R u87 Z1051 87)⟩,⟨(R Z1364 u155 155),(R (R Z2646 u119 119) u123 123),Z4006,(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1426,Z2732,Z4046⟩,⟨Z486,Z1659,Z3003,(R Z4116 u107 107)⟩,⟨(R u111 (R u79 Z768 79) 111),(R (R Z1979 u47 47) u167 167),(R u63 Z3240 63),(R u111 (R u79 Z768 79) 111)⟩,⟨(R u82 Z1115 82),Z2329,Z3925,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1495 u95 95) u125 125),Z2799,Z4063⟩,⟨Z565,(R u98 Z1736 98),Z3075,(R Z4132 u109 109)⟩,⟨(R u79 Z809 79),Z2064,Z3318,(R u79 Z809 79)⟩,⟨Z1202,(R (R Z2460 u47 47) u176 176),Z3944,Z1202⟩⟩,⟨⟨Z300,Z1534,(R Z2881 u184 184),(R Z4080 u103 103)⟩,⟨Z637,(R u98 Z1826 98),(R Z3121 u123 123),Z4151⟩,⟨Z917,(R u98 Z2158 98),Z3756,Z917⟩,⟨Z1273,Z2594,Z3986,Z1273⟩⟩,⟨⟨Z402,Z1617,(R Z2938 u185 185),Z4099⟩,⟨Z706,Z1905,(R Z3200 u190 190),Z4167⟩,⟨Z1058,Z2230,Z3905,Z1058⟩,⟨Z1370,Z2654,Z4013,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1392 u95 95) u123 123),Z2678,Z4035⟩,⟨(R u65 Z434 65),(R Z1631 u160 160),(R (R Z2960 u123 123) u125 125),(R (R Z4104 u103 103) u109 109)⟩,⟨Z721,(R u98 Z1936 98),(R (R Z3224 u125 125) u128 128),Z721⟩,⟨Z1069,Z2265,Z3911,Z1069⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1442 u84 84) u90 90),(R (R Z2752 u119 119) u125 125),Z4051⟩,⟨Z522,(R u98 (R u65 Z1689 65) 98),(R u63 Z3019 63),(R Z4121 u107 107)⟩,⟨Z791,Z2013,(R u63 Z3265 63),Z791⟩,⟨(R u87 Z1156 87),Z2339,(R Z3930 u109 109),(R u87 Z1156 87)⟩⟩,⟨⟨(R u65 Z237 65),Z1503,Z2805,(R Z4068 u107 107)⟩,⟨Z605,(R u98 (R Z1745 u66 66) 98),Z3091,(R Z4137 u112 112)⟩,⟨Z820,(R (R Z2111 u107 107) u109 109),Z3496,Z820⟩,⟨(R u87 Z1217 87),Z2525,(R Z3950 u107 107),(R u87 Z1217 87)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z1542,Z2898,(R Z4085 u112 112)⟩,⟨Z652,(R u98 Z1837 98),(R u63 Z3128 63),Z4156⟩,⟨(R u87 Z962 87),Z2178,Z3847,(R u87 Z962 87)⟩,⟨(R Z1283 u90 90),Z2623,(R Z3994 u103 103),(R Z1283 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1399,(R Z2696 u84 84),(R Z4039 u107 107)⟩,⟨(R u65 Z443 65),Z1646,Z2966,(R Z4109 u103 103)⟩,⟨(R u79 Z752 79),(R u98 Z1943 98),(R Z3229 u128 128),(R u79 Z752 79)⟩,⟨(R u18 Z1094 18),(R (R Z2272 u107 107) u112 112),Z3915,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1469 u157 157),Z2782,(R Z4055 u109 109)⟩,⟨Z541,(R u34 Z1714 34),(R u63 Z3029 63),(R Z4125 u109 109)⟩,⟨Z795,Z2021,(R u63 Z3269 63),Z795⟩,⟨(R (R u87 Z1176 87) u95 95),Z2374,Z3934,(R (R u87 Z1176 87) u95 95)⟩⟩,⟨⟨Z275,Z1513,(R u63 Z2817 63),Z4073⟩,⟨Z613,Z1764,(R Z3096 u188 188),Z4142⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2132 34),Z3632,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1224,(R u34 (R u18 Z2551 18) 34),Z3955,Z1224⟩⟩,⟨⟨Z381,(R Z1549 u90 90),(R (R Z2909 u119 119) u128 128),Z4091⟩,⟨Z671,(R u98 Z1841 98),(R u63 Z3138 63),Z4160⟩,⟨(R u18 Z983 18),(R (R Z2196 u47 47) u171 171),Z3895,(R u18 Z983 18)⟩,⟨(R u18 Z1306 18),(R (R Z2641 u119 119) u123 123),(R Z3999 u112 112),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1406,(R Z2721 u181 181),Z4043⟩,⟨(R u65 Z450 65),(R (R Z1655 u95 95) u128 128),Z2992,(R Z4113 u103 103)⟩,⟨(R u111 (R u79 Z759 79) 111),Z1959,(R u63 Z3236 63),(R u111 (R u79 Z759 79) 111)⟩,⟨(R u82 Z1109 82),(R (R Z2299 u47 47) u173 173),Z3921,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1481,Z2793,Z4060⟩,⟨(R u79 Z550 79),(R u98 Z1731 98),(R u63 Z3036 63),(R Z4129 u109 109)⟩,⟨(R u79 Z805 79),Z2056,(R u63 Z3273 63),(R u79 Z805 79)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z2457 u47 47) u176 176),Z3938,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨Z288,Z1528,Z2863,Z4077⟩,⟨Z617,Z1799,(R (R Z3118 u123 123) u128 128),Z4148⟩,⟨(R u82 Z902 82),(R u98 Z2152 98),Z3641,(R u82 Z902 82)⟩,⟨Z1242,(R u98 (R u82 Z2583 82) 98),Z3959,Z1242⟩⟩,⟨⟨Z397,(R u63 Z1560 63),(R Z2933 u185 185),Z4095⟩,⟨Z702,Z1867,Z3184,Z4164⟩,⟨(R u87 Z1052 87),Z2227,Z3902,(R u87 Z1052 87)⟩,⟨(R Z1366 u155 155),Z2647,Z4008,(R Z1366 u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1427,Z2733,Z4047⟩,⟨Z498,(R u34 (R u1 Z1663 1) 34),(R Z3013 u90 90),(R Z4117 u107 107)⟩,⟨(R (R u79 Z771 79) u95 95),(R (R Z1982 u47 47) u167 167),(R u63 Z3241 63),(R (R u79 Z771 79) u95 95)⟩,⟨(R u82 Z1119 82),Z2330,Z3926,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1496 u95 95) u125 125),Z2800,Z4064⟩,⟨Z572,(R u98 Z1737 98),Z3081,(R Z4133 u112 112)⟩,⟨(R u79 Z811 79),Z2065,Z3327,(R u79 Z811 79)⟩,⟨(R u87 Z1210 87),(R Z2461 u176 176),Z3945,(R u87 Z1210 87)⟩⟩,⟨⟨(R u79 Z328 79),Z1535,(R Z2883 u184 184),(R Z4081 u107 107)⟩,⟨(R u79 Z645 79),(R u98 Z1827 98),(R (R Z3122 u123 123) u128 128),Z4152⟩,⟨Z926,(R u98 Z2160 98),Z3773,Z926⟩,⟨Z1274,(R Z2615 u179 179),Z3988,Z1274⟩⟩,⟨⟨Z403,Z1618,Z2947,Z4100⟩,⟨Z712,(R u34 Z1910 34),(R Z3201 u190 190),Z712⟩,⟨Z1059,Z2231,(R Z3906 u103 103),Z1059⟩,⟨Z1375,Z2656,Z4014,Z1375⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
