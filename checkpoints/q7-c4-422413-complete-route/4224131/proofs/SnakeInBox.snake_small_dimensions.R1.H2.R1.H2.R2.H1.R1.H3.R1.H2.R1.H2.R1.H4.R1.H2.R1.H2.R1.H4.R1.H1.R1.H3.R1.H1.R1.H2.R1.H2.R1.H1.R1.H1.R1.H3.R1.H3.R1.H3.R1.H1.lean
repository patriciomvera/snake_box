import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2400692 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362894422) (lf 90119) (lf 90119)) (lf 133602810945683) (lf 118761685926086) (lf 3309861)) (node (node (lf 46731190542357) (lf 16107143280) (lf 46731190542357) (lf 46731190542357)) (lf 106115288703129) (lf 14832836769) (lf 3359067)) (node (lf 1279072875734867994) (lf 1745091) (lf 15906726115) (lf 3539327)) (node (lf 12416589993) (lf 5302214727) (lf 13872528070710125199416) (lf 12886237248))) (node (node (node (lf 11208351879) (lf 1597564) (lf 11208351879) (lf 11208351879)) (lf 16443187381) (lf 119311441666201) (lf 3424567)) (node (lf 30238650327047) (lf 172627352436762) (lf 827491) (lf 3424615)) (node (lf 12953329817) (lf 113812943986823) (lf 130307900154029) (lf 15369175064)) (node (lf 1053937981860438178) (lf 63228026200147) (lf 1925339) (lf 16643981347))) (node (node (node (lf 13624270987) (lf 133055269191766) (lf 13624270987) (lf 13624270987)) (lf 100617327796375) (lf 12765570287955625001034) (lf 3506497)) (node (lf 3825410071) (lf 68723570745373) (lf 128108608643239) (lf 3441009)) (node (lf 1482925) (lf 50033081294923) (lf 64329148424243) (lf 117658213859356)) (node (lf 166029410254886) (lf 8929206032956583854226) (lf 8658034801) (lf 133052584837166))) (node (node (node (lf 5570224147) (lf 16242221170) (lf 5570224147) (lf 5570224147)) (lf 66524279119897) (lf 68725718556701) (lf 3440975)) (node (lf 1946378259) (lf 106115490054320) (lf 132506789404841) (lf 3473785)) (node (lf 127005875314855) (lf 8043708269824413548682) (lf 68727597867123) (lf 1597470)) (node (lf 132503030849705) (lf 1761367) (lf 3178773) (lf 12885450816)))) (node (node (node (node (lf 1335431) (lf 1876163) (lf 1335431) (lf 1335431)) (lf 1482805) (lf 118211594469526) (lf 3326251)) (node (lf 954862087250813074) (lf 136902151184553) (lf 1802400) (lf 3490139)) (node (lf 8117414155484147122316) (lf 1745101) (lf 15772442827) (lf 10200793112)) (node (lf 3154485291) (lf 13893189830) (lf 136905641238745) (lf 14362001443))) (node (node (node (lf 13356032135) (lf 126457662455886) (lf 13356032135) (lf 13356032135)) (lf 9002857885867424759956) (lf 136903762026649) (lf 3211577)) (node (lf 118207768879251) (lf 4362575917) (lf 1876195) (lf 3211625)) (node (lf 417827) (lf 118211393151111) (lf 1974385) (lf 133051108442136)) (node (lf 7315234859) (lf 63228026183699) (lf 70926889361469) (lf 100067235512366))) (node (node (node (lf 7453250302387237781643) (lf 126458467762266) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 100617260679318) (lf 121510733439179) (lf 3195205)) (node (lf 119307817394327) (lf 103915929829532) (lf 127558852821158) (lf 3391859)) (node (lf 1368103) (lf 58829979607051) (lf 1666395641519685682) (lf 126454307012636)) (node (lf 97318524510375) (lf 5704933397) (lf 3162371) (lf 12214362166))) (node (node (node (lf 12013707411) (lf 1876092) (lf 12013707411) (lf 12013707411)) (lf 66524279021593) (lf 14832853197) (lf 3178833)) (node (lf 2080595987) (lf 1597507) (lf 136905372803241) (lf 3375485)) (node (lf 127005875298439) (lf 630859) (lf 68727329415221) (lf 827422)) (node (lf 864788446912544936) (lf 52232775720983) (lf 3490077) (lf 119859653066816)))) (node (node (node (node (lf 1597579) (lf 15705071722) (lf 1597579) (lf 1597579)) (lf 7852171315) (lf 66526426865689) (lf 3457327)) (node (lf 47830433718291) (lf 9150418326558640242840) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 1288081172555055126) (lf 1630279) (lf 68727060930667) (lf 100065759117336)) (node (lf 7181033515) (lf 113813011087502) (lf 136905574121688) (lf 15435874339))) (node (node (node (lf 5033385995) (lf 136353267253326) (lf 5033385995) (lf 5033385995)) (lf 31339772698647) (lf 136903761928345) (lf 3473723)) (node (lf 118209782145171) (lf 8389107765) (lf 1892455) (lf 3441003)) (node (lf 1466531) (lf 7896134315035445444742) (lf 16175169768) (lf 10469269532)) (node (lf 11611234445) (lf 120410953392339) (lf 14020102025498824769596) (lf 113261375242286))) (node (node (node (lf 113811198697607) (lf 136354072559706) (lf 113811198697607) (lf 113811198697607)) (lf 66524279136309) (lf 14698569883) (lf 3342661)) (node (lf 972878684850667668) (lf 1441222253865304120) (lf 1908841) (lf 3277173)) (node (lf 30239724199943) (lf 120410416455883) (lf 16443662515) (lf 136349911810076)) (node (lf 96768768688294) (lf 16443416787) (lf 3350935) (lf 119858981978166))) (node (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (lf 101717107974297) (lf 995415378645057692) (lf 3277139)) (node (lf 120407060603019) (lf 811075) (lf 9150634525732254580904) (lf 3473789)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 112434676557187076642734132) (lf 16107044894)) (node (lf 3691421747) (lf 12617996333166656897046) (lf 3440927) (lf 128655746220096)))) (node (node (node (node (lf 319495) (lf 16241942642) (lf 319495) (lf 319495)) (lf 12148170901) (lf 14564384969) (lf 3309875)) (node (lf 47830433718279) (lf 4093992987) (lf 8634112179769926238370) (lf 3309923)) (node (lf 1288081172555055126) (lf 12027664488512300269574) (lf 68727060930605) (lf 113259898847256)) (node (lf 96218878664843) (lf 184725470298188) (lf 136904768684216) (lf 16107044899))) (node (node (node (lf 10403029131) (lf 15369683030) (lf 10403029131) (lf 10403029131)) (lf 1396146674501730326) (lf 52233044189211) (lf 3375425)) (node (lf 963870386017198226) (lf 68723839311925) (lf 1612345848116297766) (lf 3342701)) (node (lf 1482915) (lf 15638012103) (lf 132506990739632) (lf 105563585773596)) (node (lf 15906250925) (lf 120410953375891) (lf 25636634718) (lf 15369355310))) (node (node (node (lf 113261375774854) (lf 15705350250) (lf 113261375774854) (lf 113261375774854)) (lf 31339772715033) (lf 51133398294557) (lf 3162443)) (node (lf 17044376608787) (lf 106115557171361) (lf 66528037642281) (lf 3375481)) (node (lf 88859811084653856798556166) (lf 129206375243915) (lf 16309313715) (lf 11677319198)) (node (lf 96218677297294) (lf 14564368533) (lf 3514795) (lf 131953610063926))) (node (node (node (lf 7748434236364146507923) (lf 136355146301546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136902151184567) (lf 6376054863) (lf 3424599)) (node (lf 1286173) (lf 1859779) (lf 1630362445917470794) (lf 3408255)) (node (lf 7046897705) (lf 14832738445) (lf 1103514964915290292) (lf 11677319203)) (node (lf 7717937171) (lf 119311441748167) (lf 3178789) (lf 12885917760))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630469699) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 133602945163411) (lf 972895731106496662) (lf 3326245)) (node (node (lf 10182981059645553156114) (lf 136355683172466) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 136902151184565) (lf 1802456) (lf 3391835)) (node (lf 88521223397517) (lf 1679561) (lf 15906726091) (lf 3277185)) (node (lf 15637815465) (lf 52232104534087) (lf 13872528070710125068344) (lf 1335363))) (node (node (node (lf 13355835527) (lf 117661569302606) (lf 13355835527) (lf 13355835527)) (lf 12685058197) (lf 136903762043033) (lf 3473719)) (node (lf 47830836371463) (lf 172626681348122) (lf 860261) (lf 3457383)) (node (lf 105563922071704) (lf 127008023060679) (lf 132507057627309) (lf 126454038577176)) (node (lf 1053936882281627786) (lf 63228026216531) (lf 16242262234) (lf 16644333688))) (node (node (node (lf 11476885643) (lf 136353804124246) (lf 11476885643) (lf 11476885643)) (lf 101167352135846) (lf 12765570287955625000986) (lf 3522881)) (node (lf 48932092846103) (lf 106115557138589) (lf 128108608413863) (lf 3457393)) (node (lf 1876141) (lf 58829979639883) (lf 63228563054643) (lf 119857237147676)) (node (lf 20267261994) (lf 8929206034056095482002) (lf 8658034753) (lf 136351119769646))) (node (node (node (lf 5570256915) (lf 16643981413) (lf 5570256915) (lf 5570256915)) (lf 35737953443865) (lf 68725718491165) (lf 3457359)) (node (lf 50029725442067) (lf 106115490054304) (lf 136904835915977) (lf 3539321)) (node (lf 100617059360903) (lf 8634058123378647646346) (lf 66528306159701) (lf 13825064990)) (node (lf 132504104607919) (lf 52232775721043) (lf 3375385) (lf 13087801408)))) (node (node (node (node (lf 1597575) (lf 15435874371) (lf 1597575) (lf 1597575)) (lf 3825639475) (lf 1777753) (lf 3359023)) (node (lf 954862087519248530) (lf 136902151184537) (lf 1769632) (lf 3539291)) (node (lf 8117414157133615890572) (lf 1876173) (lf 15772442795) (lf 10200834072)) (node (lf 58827026571307) (lf 113813011087502) (lf 136905641238713) (lf 14362632278))) (node (node (node (lf 204807) (lf 128656685744206) (lf 204807) (lf 204807)) (lf 1499191) (lf 16711885001) (lf 3359035)) (node (lf 100615582834823) (lf 4362575901) (lf 1908965) (lf 3342697)) (node (lf 811043) (lf 127007486173319) (lf 7584194665) (lf 136349643374616)) (node (lf 7315365933) (lf 102157552558725185994768402) (lf 68727329235005) (lf 105564793733166))) (node (node (node (lf 94568470126730) (lf 128657491050586) (lf 94568470126730) (lf 94568470126730)) (lf 1515577) (lf 14832853203) (lf 3227973)) (node (lf 119309428072601) (lf 1581121) (lf 1044962122311188646) (lf 3424627)) (node (lf 30239724216359) (lf 99739700883462732043010058) (lf 1666395090623021106) (lf 128653330300956)) (node (lf 97318524510351) (lf 7852499029) (lf 3187075) (lf 13087719478))) (node (node (node (lf 14161191059) (lf 128658296356966) (lf 14161191059) (lf 14161191059)) (lf 94298575369917379513745432) (lf 14832853149) (lf 3211601)) (node (lf 2080595979) (lf 581699) (lf 132506789159081) (lf 3391869)) (node (lf 6715398561535624495238) (lf 6241755211) (lf 68727597867093) (lf 1875998)) (node (lf 1080961229026328744) (lf 52232641470535) (lf 3522845) (lf 12885729344)))) (node (node (node (node (lf 1335443) (lf 16107044931) (lf 1335443) (lf 1335443)) (lf 4094107701) (lf 14564384981) (lf 3506479)) (node (lf 17044108140551) (lf 9150449853405299277976) (lf 106994141352965631956762658) (lf 3342687)) (node (lf 1288081172555055126) (lf 56630687948871) (lf 68726792478797) (lf 105563317338136)) (node (lf 58827026554891) (lf 647245) (lf 136905574121656) (lf 15436374118))) (node (node (node (lf 5033517067) (lf 13825441870) (lf 5033517067) (lf 5033517067)) (lf 30239992635415) (lf 9150562459341049888920) (lf 3506491)) (node (lf 118209782145159) (lf 4094009373) (lf 57731273482279) (lf 3457387)) (node (lf 1859747) (lf 8486430125394151096454) (lf 132506990739632) (lf 10940022812)) (node (lf 15906218155) (lf 133605092925651) (lf 14020102025498287898684) (lf 117659421818926))) (node (node (node (lf 95667109314694) (lf 14630748250) (lf 95667109314694) (lf 95667109314694)) (lf 35737953558569) (lf 990912328639266970) (lf 3162439)) (node (lf 972878685320454294) (lf 175930450911292) (lf 66528037642343) (lf 3309941)) (node (lf 56628540203047) (lf 129206509478091) (lf 134706483716275) (lf 10469998620)) (node (lf 792729753094504590) (lf 14295916693) (lf 3416479) (lf 15369420854))) (node (node (node (lf 12013756563) (lf 15436054630) (lf 12013756563) (lf 12013756563)) (lf 136901614297269) (lf 6376087639) (lf 3293523)) (node (lf 119857237680274) (lf 1630403) (lf 9150666052578913616040) (lf 3539325)) (node (lf 3825541159) (lf 14832738507) (lf 136905641320661) (lf 16241279006)) (node (lf 7717953587) (lf 12617969311018801217558) (lf 3473695) (lf 131954281152576)))) (node (node (node (node (lf 581639) (lf 16643981379) (lf 581639) (lf 581639)) (lf 16443154611) (lf 16711885015) (lf 3326259)) (node (lf 47832447000599) (lf 3422904347) (lf 8929260084949279064226) (lf 3342691)) (node (lf 106113677893785) (lf 12027736546106338197510) (lf 110016824881924623227781164) (lf 117657945423896)) (node (lf 129204361732267) (lf 1728595) (lf 1121530463204868280) (lf 16107462768))) (node (node (node (lf 11476770955) (lf 126458199326806) (lf 11476770955) (lf 11476770955)) (lf 1396146124410372118) (lf 51133398278219) (lf 3408193)) (node (lf 963870386017198214) (lf 68723839311917) (lf 1612345848116068390) (lf 3285391)) (node (lf 1417385) (lf 15638143177) (lf 1990771) (lf 10469531676)) (node (lf 12684992653) (lf 133605092909203) (lf 8658067577) (lf 126455514972206))) (node (node (node (lf 1204243) (lf 16107044965) (lf 1204243) (lf 1204243)) (lf 66524279136297) (lf 68725718605901) (lf 3244363)) (node (lf 17044376608779) (lf 106115557105825) (lf 13282196226605860028456) (lf 3408249)) (node (lf 100617059377319) (lf 129207314800843) (lf 16309182643) (lf 12214255646)) (node (lf 106114751783085) (lf 16443482325) (lf 3547567) (lf 133053121708086))) (node (node (node (lf 1220629) (lf 15704490090) (lf 1220629) (lf 1220629)) (lf 101717107875993) (lf 6376054815) (lf 3473751)) (node (lf 1279055281468424212) (lf 1459221260487196738) (lf 1630362445917470762) (lf 3441023)) (node (lf 11879653543) (lf 15906480269) (lf 1117027413064843444) (lf 11678277678)) (node (lf 92487031301390908245950482) (lf 119311441748119) (lf 3195173) (lf 13825065027))))) (node (node (node (node (node (lf 1138823) (lf 14631329882) (lf 1138823) (lf 1138823)) (lf 819754100241744018) (lf 118761685926038) (lf 3162407)) (node (node (lf 99516071190675) (lf 16241361010) (lf 99516071190675) (lf 99516071190675)) (lf 136901614280857) (lf 14765719712) (lf 3440987)) (node (lf 121508719730837) (lf 1745097) (lf 15906726059) (lf 3309953)) (node (lf 15637881001) (lf 1504253957890457670) (lf 13872496542763149099064) (lf 1597603))) (node (node (node (lf 11208417415) (lf 119860592590926) (lf 11208417415) (lf 11208417415)) (lf 16443220149) (lf 16711885013) (lf 3506487)) (node (lf 47832447049751) (lf 1548349) (lf 893029) (lf 3506535)) (node (lf 319523) (lf 118210990497927) (lf 1080994218402152620) (lf 128653061865496)) (node (lf 1417261) (lf 50033618214931) (lf 70926889558125) (lf 1015843))) (node (node (node (lf 13624369291) (lf 14362312790) (lf 13624369291) (lf 13624369291)) (lf 101167352135830) (lf 12765570287955624935450) (lf 3547567)) (node (lf 10330573028832560988180) (lf 106115557073053) (lf 127008828350631) (lf 3482023)) (node (lf 1876149) (lf 50033081278475) (lf 1666395641519816786) (lf 10469810204)) (node (lf 20267261990) (lf 6241820755) (lf 8657969217) (lf 11677958190))) (node (node (node (lf 5570453523) (lf 16644874360) (lf 5570453523) (lf 5570453523)) (lf 66524816023593) (lf 12839352759550854397980) (lf 3490127)) (node (lf 1946378251) (lf 106115489988768) (lf 136904835915945) (lf 3187075)) (node (lf 127005875364007) (lf 8634058124478159274122) (lf 66528306159669) (lf 14362001438)) (node (lf 132504104607917) (lf 48934106587207) (lf 3424537) (lf 113262583201856)))) (node (node (node (node (lf 1204363) (lf 15436636262) (lf 1204363) (lf 1204363)) (lf 4094074931) (lf 48934106603545) (lf 3408175)) (node (lf 954862087519273109) (lf 136901614182553) (lf 1859683) (lf 3244381)) (node (lf 52228882915351) (lf 1876181) (lf 1062978719843958954) (lf 10939990040)) (node (lf 7181017131) (lf 13893189774) (lf 136905641107641) (lf 14631067738))) (node (node (node (lf 335897) (lf 131955220676686) (lf 335897) (lf 335897)) (lf 31339772796967) (lf 14564270233) (lf 3391803)) (node (lf 118207768879239) (lf 8389140541) (lf 1941733) (lf 3359083)) (node (lf 1368227) (lf 127008023044231) (lf 1657395039200706664) (lf 10201563160)) (node (lf 11879686315) (lf 102158438002440724053245970) (lf 14020102025498824900700) (lf 11677491246))) (node (node (node (lf 112161729912970) (lf 131956025983066) (lf 112161729912970) (lf 112161729912970)) (lf 35737953558581) (lf 14832853195) (lf 3260741)) (node (lf 828750302635278484) (lf 175926223011896) (lf 127558852591782) (lf 3506547)) (node (lf 56628003282983) (lf 99740291179273090748661770) (lf 16443662563) (lf 131951865233436)) (node (lf 97318524477583) (lf 14564368595) (lf 3293443) (lf 113261912113206))) (node (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 94300641436780481642561560) (lf 14832803997) (lf 3293521)) (node (lf 6107160603) (lf 614467) (lf 136904835670185) (lf 3416479)) (node (lf 8486285992611741450374) (lf 761933) (lf 68727597867061) (lf 15435874334)) (node (lf 1080969475564863656) (lf 52232641470487) (lf 3359007) (lf 15369502784)))) (node (node (node (node (lf 1597587) (lf 16107724912) (lf 1597587) (lf 1597587)) (lf 12416622771) (lf 136903762043093) (lf 3522863)) (node (lf 30238650343447) (lf 4094058539) (lf 106994141370980030466244642) (lf 3514795)) (node (lf 157236471259162) (lf 47834057990151) (lf 68726792478765) (lf 10201096216)) (node (lf 7181000715) (lf 925775) (lf 136905573990584) (lf 15704342563))) (node (node (node (lf 1197998185629564939) (lf 119861129461846) (lf 1197998185629564939) (lf 1197998185629564939)) (lf 1396146674501828646) (lf 1794139) (lf 3522875)) (node (lf 819738705199775878) (lf 8389107757) (lf 57731273252903) (lf 3539307)) (node (lf 10773348927599370633250) (lf 8486466154191170060422) (lf 16175169712) (lf 95667980976156)) (node (lf 12685025453) (lf 133605361361107) (lf 14020088509751603462204) (lf 119858445107246))) (node (node (node (lf 113259295359110) (lf 15436914790) (lf 113259295359110) (lf 113259295359110)) (lf 35737953558553) (lf 1810525) (lf 3211591)) (node (lf 972878685320454292) (lf 175930450911288) (lf 62129454243881) (lf 3342709)) (node (lf 56628003266567) (lf 113813212455051) (lf 134706483585203) (lf 286750)) (node (lf 96768768688270) (lf 14832836821) (lf 3449251) (lf 126456051843126))) (node (node (node (lf 14161240211) (lf 131957099724906) (lf 14161240211) (lf 14161240211)) (lf 106115288719529) (lf 6376087631) (lf 3359063)) (node (lf 119857237680266) (lf 1663171) (lf 1925227) (lf 3359103)) (node (lf 335911) (lf 15906480331) (lf 136905641320629) (lf 16643981342)) (node (lf 3691405331) (lf 12617996333166656798742) (lf 3490079) (lf 133053792796736)))) (node (node (node (node (lf 4765048839) (lf 16644595832) (lf 4765048839) (lf 4765048839)) (lf 12685090997) (lf 14564384921) (lf 3359031)) (node (lf 30238650327059) (lf 172627352502314) (lf 8929278099347788546210) (lf 3359079)) (node (lf 10805813401) (lf 118211393167559) (lf 132507057873101) (lf 119856968712216)) (node (lf 129204361715851) (lf 50033618231379) (lf 1990891) (lf 16241279011))) (node (node (node (lf 10403045515) (lf 128657222615126) (lf 10403045515) (lf 10403045515)) (lf 101717107957911) (lf 51133398278171) (lf 3440961)) (node (lf 963870385950048390) (lf 68723839311901) (lf 1612345298024710182) (lf 3375473)) (node (lf 1482921) (lf 127557845983430) (lf 64329148555347) (lf 13087506460)) (node (lf 15906349229) (lf 8043744303020015894674) (lf 8658067569) (lf 128654538260526))) (node (node (node (lf 3422724115) (lf 16108003440) (lf 3422724115) (lf 3422724115)) (lf 66524279136281) (lf 51133398229021) (lf 3293515)) (node (lf 2080612379) (lf 106115288670369) (lf 136905372803303) (lf 3424633)) (node (lf 127005338443943) (lf 120410416439435) (lf 1099011914909499570) (lf 12885426206)) (node (lf 132503030849709) (lf 14832803989) (lf 3383707) (lf 136351656640566))) (node (node (node (lf 15944596496403) (lf 133057014022256) (lf 15944596496403) (lf 15944596496403)) (lf 136901614297257) (lf 6375989279) (lf 3490135)) (node (lf 1279072873654468628) (lf 1646787) (lf 1630362445917274154) (lf 3473791)) (node (lf 12416524455) (lf 1062970472097464460) (lf 2039929) (lf 12215148598)) (node (lf 100617462112403) (lf 119311441649815) (lf 3227941) (lf 13826023502))))) (node (node (node (node (node (lf 1204359) (lf 1876035) (lf 1204359) (lf 1204359)) (lf 1089970077883973778) (lf 118761685827734) (lf 3309863)) (node (node (lf 954848893111279762) (lf 16644014200) (lf 954848893111279762) (lf 954848893111279762)) (lf 106115288604825) (lf 14765719712) (lf 3473755)) (node (lf 8117414157133615939732) (lf 1876169) (lf 130307900137643) (lf 85772107743256)) (node (lf 1400875) (lf 113813078204559) (lf 13872528070709319761976) (lf 13825761358))) (node (node (node (lf 13355901063) (lf 15369617486) (lf 13355901063) (lf 13355901063)) (lf 16443154581) (lf 14564368537) (lf 3522871)) (node (lf 100615582834835) (lf 4362575925) (lf 958565) (lf 3539303)) (node (lf 352291) (lf 127008023109831) (lf 1067481769849749676) (lf 131951596797976)) (node (lf 4094009387) (lf 63227757748243) (lf 70926889492541) (lf 1335420))) (node (node (node (lf 13624500363) (lf 15369715802) (lf 13624500363) (lf 13624500363)) (lf 101167352037526) (lf 12765570287405265141786) (lf 3178821)) (node (lf 101715631349911) (lf 105565801316524) (lf 127558852821190) (lf 3359091)) (node (lf 1026919682631073954) (lf 58829174300683) (lf 1666395641519816754) (lf 15369207836)) (node (lf 166029410254886) (lf 7852433491) (lf 14167680481138641338432) (lf 105565330604086))) (node (node (node (lf 10134659219) (lf 1015909) (lf 10134659219) (lf 10134659219)) (lf 66524816023577) (lf 14832853205) (lf 3539279)) (node (lf 6107144219) (lf 106115221553312) (lf 136905372803273) (lf 3219847)) (node (lf 127005338427527) (lf 1679437) (lf 68727329415253) (lf 14630469662)) (node (lf 132504104607913) (lf 52232775721031) (lf 3391773) (lf 117660629778496)))) (node (node (node (node (lf 1335435) (lf 15704342595) (lf 1335435) (lf 1335435)) (lf 3557187605) (lf 66526426882073) (lf 3440943)) (node (lf 1237015) (lf 7084382990303170461848) (lf 63229100089443) (lf 3211615)) (node (lf 157232243359766) (lf 1026937276964864194) (lf 1941613) (lf 95667712540696)) (node (lf 3154468875) (lf 13893157006) (lf 136904835801273) (lf 1876003))) (node (node (node (lf 1138699) (lf 133054732320846) (lf 1138699) (lf 1138699)) (lf 31339772796951) (lf 16711884953) (lf 3440955)) (node (lf 118209782161559) (lf 4094074909) (lf 2007269) (lf 3391851)) (node (lf 1400995) (lf 8486466157489772093634) (lf 132507057856689) (lf 10469228572)) (node (lf 12684992683) (lf 102158438020455122562727954) (lf 14020102025498824900668) (lf 13087653934))) (node (node (node (lf 113811198697611) (lf 133055537627226) (lf 113811198697611) (lf 113811198697611)) (lf 31339772813337) (lf 14698569931) (lf 3293509)) (node (lf 7969822190145161576596) (lf 1441222253865304120) (lf 127008761233574) (lf 3539315)) (node (lf 56628540153895) (lf 99740291233316286277107722) (lf 16443662547) (lf 133051376877596)) (node (lf 96218744414351) (lf 14832804051) (lf 3326211) (lf 117659958689846))) (node (node (node (lf 12013723795) (lf 133056342933606) (lf 12013723795) (lf 12013723795)) (lf 106115288719541) (lf 14832738461) (lf 3162451)) (node (lf 120407060603027) (lf 680003) (lf 8855486620552901755048) (lf 3441021)) (node (lf 8486322021408760414342) (lf 893005) (lf 112434528969722038816768052) (lf 15704342558)) (node (lf 1466419) (lf 12617996333166656897094) (lf 3408159) (lf 126456722931776)))) (node (node (node (node (lf 873787397950750854) (lf 16241279043) (lf 873787397950750854) (lf 873787397950750854)) (lf 12685058227) (lf 119311441764505) (lf 3162419)) (node (lf 47830836387863) (lf 4094058523) (lf 133606435250403) (lf 3162467)) (node (lf 157236471259158) (lf 56630687883271) (lf 68727060930637) (lf 13087473688)) (node (lf 90068884478223274941366282) (lf 925773) (lf 1121530463204868280) (lf 15704809578))) (node (node (node (lf 9597722763) (lf 14362124374) (lf 9597722763) (lf 9597722763)) (lf 1396146674501828630) (lf 52233044189267) (lf 3350935)) (node (lf 963853893275631750) (lf 8389107741) (lf 1612345848116297798) (lf 3309933)) (node (lf 1417379) (lf 14564270279) (lf 16175136944) (lf 100066027552796)) (node (lf 11879686285) (lf 133605361377491) (lf 1056863) (lf 11677769774))) (node (node (node (lf 113261375774858) (lf 15704342629) (lf 113261375774858) (lf 113261375774858)) (lf 66524816023607) (lf 68725718605909) (lf 3293511)) (node (lf 1269787) (lf 106115557171377) (lf 66527500754985) (lf 3252619)) (node (lf 56628540137479) (lf 120410282221707) (lf 16309313747) (lf 1335326)) (node (lf 96768768655502) (lf 16443449557) (lf 3482023) (lf 128655075131446))) (node (node (node (lf 14161436819) (lf 133056611369066) (lf 14161436819) (lf 14161436819)) (lf 106115288719513) (lf 6376087583) (lf 3408215)) (node (lf 119857170497674) (lf 1728707) (lf 59930564976683) (lf 3383707)) (node (lf 7046766631) (lf 15906611405) (lf 136905641074869) (lf 1015838)) (node (lf 7717969971) (lf 12617996332616565440534) (lf 3522847) (lf 136352327729216)))) (node (node (node (node (lf 10134610055) (lf 1015875) (lf 10134610055) (lf 10134610055)) (lf 12416622741) (lf 136903762043081) (lf 3408183)) (node (lf 47830836371475) (lf 172627352502298) (lf 1876069) (lf 3408231)) (node (lf 12953329821) (lf 127007486189767) (lf 132507057873069) (lf 10201374744)) (node (lf 783720904639398026) (lf 63227757764691) (lf 1990875) (lf 16241680498))) (node (node (node (lf 11476787339) (lf 131955757547606) (lf 11476787339) (lf 11476787339)) (lf 101717107859607) (lf 50033349713947) (lf 3473729)) (node (lf 48929945346069) (lf 68723570810909) (lf 128108608643271) (lf 3408241)) (node (lf 1876137) (lf 1663051) (lf 64329148555315) (lf 113260167282716)) (node (lf 1433647) (lf 8929188018558074372242) (lf 8658067521) (lf 131953073193006))) (node (node (node (lf 5570207763) (lf 16241279077) (lf 5570207763) (lf 5570207763)) (lf 35737953542169) (lf 68725718605853) (lf 3342667)) (node (lf 50029859676187) (lf 869298094524989600) (lf 132506789404873) (lf 3449251)) (node (lf 100616656707719) (lf 129206509461643) (lf 2007157) (lf 548894)) (node (lf 106114751783081) (lf 9003002018649834406036) (lf 3391755) (lf 12214829110))) (node (node (node (lf 29139004497941) (lf 136355548954736) (lf 29139004497941) (lf 29139004497941)) (lf 136901614297241) (lf 12913148743045081579550) (lf 3539287)) (node (lf 10478164998020038606868) (lf 1679555) (lf 1630361895557480490) (lf 3506559)) (node (lf 15637749927) (lf 1695823) (lf 13872528070710125199448) (lf 12885426211)) (node (lf 133602945179827) (lf 118211661586583) (lf 3260709) (lf 14362001475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12da444c3b70801 0x12e2445c2eb05e2 0x1a72446c1250256 0x1bdc2f6469d8dee) (w 0x183a448c639111f 0x225635088938dbe 0x18e244bc03f0719 0xfc02948998dee)) (q (w 0x190e2ed86429137 0x227635086df0be1 0x17d416a85d90c81 0x227e36f86dc8c83) (w 0x1b7c36048a18c7a 0x7c1c746c18dba 0x229624b84c69147 0x182a210c421061d))) (q (q (w 0x134c2bf48a78dee 0x177437a85b89153 0x22b637b86d89157 0x22be2ea86dd0b05) (w 0x1b62458c6f70de9 0x22a425b88b38d3a 0x1bdc31548b589a6 0x175431e82d4916f)) (q (w 0x1a8a36ec5830dba 0x22ee25e88b98bae 0x22c436c48bd8dc2 0x22fe45485b91163) (w 0x1872305c8990c15 0xffc1c448ad915a 0x230e18883889183 0xe22462c24b0489)))) (q (q (q (w 0x5fc27948c7864e 0x232e37b86bc9193 0xc3a466c041071d 0xf41c648cf86aa) (w 0x234e2ed85f691a3 0xe3a46ac1530381 0x1bfc2dc48d78042 0x16e42ed870091b3)) (q (w 0x1b142f945f78bee 0xc441c748db8c22 0x237e0a981c491bb 0x452470c08f0489) (w 0x6440e148e381da 0x185a473c75911cb 0x4d40fd85f90dca 0xce426184f08c2f))) (q (q (w 0x23ae1aa838891d3 0x15ea476c2ad059d 0xac42d748ef8442 0x14b2478c5bb0ada) (w 0x1b0429648f389b2 0x23d628884d30b0e 0x85410248f78b76 0x23ee45b863891f3)) (q (w 0x192a47ec1210911 0x119417d868d0dae 0x1a360b284c888cb 0x166247fc4230b31) (w 0x10b42454901885e 0x20043c580169207 0x241e2ee86e8920b 0x166a331c6c50cc5))))) (q (q (q (q (w 0x2194145859b885e 0xb9a484c4ab095e 0x1a54332490b83ce 0x24362ea86208ccb) (w 0x18ea2f6c9070bd9 0xb4c487c6eb0dda 0x244e23987669223 0x245607780f1002d)) (q (w 0x18ca48bc6f70d01 0x1bb431649198bb2 0x1a2248ec5ef1237 0x1e3400b49199232) (w 0x245c374478d900a 0x1e9c4108016923f 0x1f8c3c080169243 0xb9c0da82c89247))) (q (q (w 0x1744328492585c6 0x16e2493c60305f6 0x105c21046fb8df6 0x10860fb875a882f) (w 0x78c494c16503a1 0x24b62eb86109257 0x3ca497c63f038a 0x2112079c0f5001a)) (q (w 0x208a07ac77708f6 0x1f9a498c76308f6 0x1d92499c75d08f6 0x24c6498847d08f2) (w 0x160a30ec6f70c39 0x187431c49359142 0x24e62ec8624926f 0x19e249dc5f50472)))) (q (q (q (w 0x24fe2f8893d8dbe 0x1bdc33a494187ea 0x17c24a1c6d90ceb 0x24e411d4945921a) (w 0x5a4a3c1f70bea 0x1bf23bec7cb0efa 0x16e430889498d8a 0x18562ed86149297)) (q (w 0x253e33f894d838a 0x210a4a8c1db05c9 0x254e3f387cf04ae 0x1baa4aac1650491) (w 0x17642fa49578dda 0x256e0c1859292b3 0x4d431486e70bf5 0x257e0ed814692bb))) (q (q (w 0x258643487a70f8a 0x184a4b1c9410221 0x17662fa81c50bb2 0x25864b081df0f89) (w 0x1e2e41c878b028d 0x51a4b2c64705f5 0x180a3d3c8690f4e 0x257a2e8c1350ba2)) (q (w 0xee4202460383be 0x4b4098824892bf 0xbcc17b840892cf 0x25ae0f182e092d3) (w 0x25b614f891b0c3d 0x1bb4341496f8476 0x110c4b9c67712e3 0x25de2dd877692eb)))))) (q (q (q (q (q (w 0x1fda4bcc945021d 0x22024bdc5bf0b76 0xe3a4bec87309ba 0x234c087497f864e) (w 0x21fc0f187c29303 0x22024c1c5bd0b76 0x1fda4c2c7c503c6 0x17ca4c3c5c10b8a)) (q (w 0x137441d49898cc6 0x2a4068498b907e 0x18864498620931b 0x16641128183028d) (w 0xb92449c1b50b2a 0x16f4393498f83ca 0x4c412149918e5a 0x24244498993825a))) (q (q (w 0xb8c173857d085e 0x22a449c2770242 0x41611183dd020a 0x24263ac847b0f65) (w 0xe3c1c4804100a5 0x265e1798334932b 0x26663b5847b1071 0xe2417a8373061d)) (q (w 0x45c3b2499b8912 0x175c33c85f307ea 0x184630786110baa 0x45a4cec2170485) (w 0x1d643d989419282 0x4160338104933f 0xdcc23480f30091 0x5944ce86029343)))) (q (q (q (w 0x11f43ac46039326 0x244c3b249938f62 0x11ec23b88349227 0xd541c649139226) (w 0x594266499d809e 0x1d8423d88009347 0x269e0b281d8934b 0x26a643783a31091)) (q (w 0x26ae15682ab0ea5 0x16e416988990de9 0x1d3a4d7c2bd135b 0xe8c3fa49b18556) (w 0xaf43e249b38fd2 0xbe426749b58e6a 0x6cc0e849b785e6 0x26ee0ee89b98a6a))) (q (q (w 0x26ce2d0859d1365 0x26f63ba847710a1 0x20c24dfc4d30975 0x210a4e0c77508fa) (w 0x45a4e1c77508f6 0x1ebc00b46418c82 0x259c00b477b8ef6 0x1e1c00b496792d2)) (q (w 0x123c3b747878ffa 0x22a4e3c773138b 0x236c08b408b8432 0x14842864219838a) (w 0x14c2290c3530336 0x4b40b649c98a46 0x86c2a8820682db 0x56c0ef81d69397))))) (q (q (q (q (w 0x1db406e8748939b 0x1bfe34a86fe939f 0x17dc08b49d18bea 0x12ac257859293a7) (w 0x275e19d853693ab 0xcf24ecc5d70d85 0x1bdc35649db89be 0x14da4efc6d913bb)) (q (w 0x64415049e189a2 0x50414849e3856e 0x24bc16a49e58276 0x1b2e36f86ca93cf) (w 0x1ab629688cb0d59 0x1b1a465c5b705a9 0x143c29a49e98dee 0x27b64f0858093d7))) (q (q (w 0x7a24f7c1850a6d 0xbdc20149f18302 0xbd41c449f385e6 0x243c16849f585e6) (w 0x21224fcc5b113ef 0x1ba24fdc7d102a6 0x241c36349fd93ba 0x27fe10e82c8920f)) (q (w 0x149a500c6d90b0d 0x9c1c74a03895a 0x281e4ab86da940b 0xb42504c5810b5a) (w 0x23ec14f4a0b8c72 0x71a507c2d1141b 0x1b942e44a118c42 0x4d400185f91427)))) (q (q (q (w 0x62e0c58193142b 0x1b220c9c5610ee9 0x27a436c4a178dda 0x160c1f482369433) (w 0x17742e986d90c3e 0xfa62db86c70d92 0xf8c11b88ad0b05 0x16dc1f4854907da)) (q (w 0xfb6287853087d3 0x286e36486ed0d3d 0x1dda50ec959021d 0x182c16941938326) (w 0x1724001460b8386 0xd741c645c98b96 0x22be45786ee8b97 0x1afa50fc91b0d3d))) (q (q (w 0x78c29b46bf92ae 0x288e014838e9443 0x161a512c5610a91 0x68a513c239115a) (w 0x1bb43064a29835a 0xb4a516c62d1457 0x24442d84a2f855a 0x95412b872a9463)) (q (w 0x28d647d82a09467 0x79c51bc2c905c1 0x28ee09d813d1473 0x1eaa51ec1910f85) (w 0x5a51fc7a904ae 0xa8a520c01f00da 0x176c31a4a4383ee 0x18d615b87428bb7))))))) (q (q (q (q (q (q (w 0x126a522c2b70b61 0x1ba224dc1330952 0x175c3114a47916e 0x7dc2b083e88c47) (w 0x2926269858687d3 0xb5436185d70c7d 0x292e12b875c8d87 0xe22526c1f70a95)) (q (w 0x29461878a4f863a 0x24de1688937046d 0x254529c979046d 0x295e0fb8a5584ba) (w 0x1aca364ca2b0d91 0x296631886c58d8a 0x296e0d781b503a9 0x1a8a52ec17b03a9))) (q (q (w 0x287c52146238c46 0x7dc14f4a1f897a 0x29860c884fc94bf 0x298e27e8a590541) (w 0x187c532c6ed0d5d 0xa8452c84fa8c3f 0x299e13a82e094b3 0x14c2534c5db0539)) (q (w 0x28ac3574a6b89be 0x29b627f81c31457 0x19be32386e50cdd 0x70a537c2fb0756) (w 0x1962538c5d30c1a 0x158441946598dca 0x29262db8a4894e7 0x1fa253ac5110b65)))) (q (q (q (w 0xe243f24a778b42 0x91253cc7e708f2 0x9743fb4a7b83de 0xc74209830e94fb) (w 0xee453fc409080a 0x1fa41ae8351002e 0x1fb43f1875d08ee 0xd743f44a818f02)) (q (w 0x2c43ae892308ee 0x1d72540c9331502 0x2a163f28a8388fa 0x1fa4543c4770eb9) (w 0x2a065408a849513 0x2a2e20c831d080d 0x2a361e683cf0905 0x2a3e5458a7f061e))) (q (q (w 0x1f94540802911ad 0x841c588d79506 0xe0c25e4a818052 0x175435786a109fe) (w 0x71c306860f0ba6 0x1fca2eac48f0322 0x2a0454246af872a 0x1a8636f86a09503)) (q (w 0x2a460b6817d0489 0x120a549c3270721 0x2a5e1878a9588d2 0xe241d8831d07f2) (w 0x1f943f687e31533 0x2a76234830e9537 0xe2401e831d08a6 0x119c2414a9f871a))))) (q (q (q (q (w 0x48c2444aa18826 0x10742348453122a 0x5c058840514fe 0x1fa454d8aa1153e) (w 0x2a0c3f2875d08ee 0x1fb43f188d71502 0x1ce246bc9330f02 0xf541874a81856e)) (q (w 0x114c2348a509537 0x14dc2924a519542 0x11a4025837d0b42 0x2a84528830f122a) (w 0x13c18e84770fd2 0x5fc1c683890eba 0x5c40b7813b02f6 0x235c3c087ed0fc6))) (q (q (w 0xe2a0b8c933118e 0x2a140b880210052 0x235e54587e482e3 0x1f9248aca4f0fc9) (w 0x1fb43f18a831532 0x5c654481711266 0x1fa41a88aa1061d 0x1f8c18e875d08ee)) (q (w 0x2a140b889330fda 0x104c1a8830e94a3 0x10043ae847d0fca 0x24cc3f687e30772) (w 0x5c5448a5102e2 0x1f8c3c081710082 0xee420c84009507 0x24cc5418a870fd2)))) (q (q (q (w 0x5c4020801714a2 0x1f920b8c7e30f02 0x29443ae847d071e 0x29441c7417182e2) (w 0x5c654281710042 0x14c429a818309e1 0x104c20c830e94a3 0x97412387c69507)) (q (w 0xca42044a998496 0x2a865088238953f 0x160a551c42b061d 0x2a0c2014aa59432) (w 0x29c6538862c8807 0x24ca553c44d1511 0x2a241a884831506 0x2a1455387e30fda))) (q (q (w 0xdcc2248402954f 0x177436385448807 0x1fbc36c86c7891e 0x12742b084cf0b06) (w 0x2a642d087f90fe2 0x1e043f687e30b6e 0x102c1cd87f502e2 0x107420d87f70e26)) (q (w 0x29e420483b7080e 0x2a9c1c44a79954e 0x29e43f484750fca 0x2a661e7830e94f3) (w 0x16442cc82210af1 0x24cc23e88d69553 0x12cc27d48d78eba 0x1834359852d0382)))))) (q (q (q (q (q (w 0x17742e985d70d7a 0xa84315862d0c62 0x6442db82b70a22 0x1fd452b87c68ba7) (w 0x1c4c3fb859f0492 0x1cc202841d0836 0x248c3ae893300ea 0x5c41c68023007a)) (q (w 0x35c3f48a79154e 0x175e2338a9c82e3 0xc3a0b8c1711509 0x1f8c233846911ae) (w 0x24ca2eec7e90fda 0x1774229848307f2 0x29e455387e902e2 0x25343714171950e))) (q (q (w 0x18ae20785828bbb 0xc7420084491229 0x2a0c233830f06fe 0x18b63f187ed08d2) (w 0x1ace3f7848f0fe1 0xe2a316c62d1509 0x9c2008a8306a2 0x1f8c520806d1246)) (q (w 0x1e063f287810fda 0xd4446bca830905 0x11f43f2878108a6 0x5c43f687e30eba) (w 0xd5c46b47818c5a 0x18b43f687e308a6 0xe343f248d78f02 0x11401e875d08fa)))) (q (q (q (w 0x120a3c0c78111ae 0x1e040b883fb0c5a 0x12ec311823882e3 0x5c60b88a888c47) (w 0x16442ca818509dd 0x1e060c185988c5b 0x24ca46bc6c509f9 0xbcc1c4417182e2)) (q (w 0x24ce49681c2922b 0x5a520ca910491 0x122a386c7170e1a 0x8741724a798836) (w 0x188411c4a8585ce 0xc50986468c43 0x7d450a464785f6 0x8942bd4a1383e2))) (q (q (w 0x16442578aa8950f 0x2a460c88a589513 0x122a553c3951099 0x2aae18183090866) (w 0x4d2556c27505c5 0x6d41714927924e 0x29c41504aaf85ce 0x20d407387409563)) (q (w 0x54c508823a9567 0x1ecc23987b49423 0x144422f85b2956b 0x12a424c4ab78b6e) (w 0x2ae619b83308933 0x1efa55dc3b70809 0x28341694abd872a 0x2afe1ad8388941b))))) (q (q (q (q (w 0x2b062c881850b29 0x2b0e23d80970225 0x126a562c2b70541 0x7f412244c5898a) (w 0x2b2637685ee958f 0x22c62dc88b10b05 0x25c437c4acb8ac2 0x2b3e2dc8441159b)) (q (w 0xd061a083450c8d 0x2b0c568c91d0541 0x106c2024ad381ba 0x8dc4a2811695ab) (w 0x16fc15e82d095af 0x170c49a82d095b3 0x149e1bb8526926b 0x13e256dc1e70a65))) (q (q (w 0x137429b4add8a22 0x2b86076811295bf 0x2b84564cac90d05 0x191a571c0ed088a) (w 0xc3a1cec3a5073a 0xb52323c42d084e 0x10945514ae584ce 0xd0c06f84449547)) (q (w 0x14c40dc852695cf 0x1af42964ae98a6e 0xf0237bc6f715d7 0x44a576c5a10b3a) (w 0xc9c2044aef81ba 0x297652e81d895e3 0x2bce1c780211329 0x452022c04511a1)))) (q (q (q (w 0x19f24e8c5b913a2 0x2bd611b89399272 0x19e436f86610709 0x19e64a282368cc3) (w 0x234c56149458226 0xfc449f811695ef 0x2bee052896295f3 0x17d634a85f50231)) (q (w 0x2bf60b084e10991 0x5b2328c65105f5 0x1bfc33e4aff82f6 0x2c061fa86ff8b72) (w 0x91a581c6f90b71 0x1be2582c15f04f6 0x16e4375c6eb0dda 0x1a8a583c5ad0df3))) (q (q (w 0x16ca351c5b91292 0xab41688949921e 0x19f634a867c9613 0x1bae2dc86eb0b65) (w 0x120a580c0a51601 0x2c361eb8b0b87b6 0xa8c587c5db0e01 0x19143134b118b72)) (q (w 0x16e411b87010c4f 0x2c5604d825d1627 0x1eaa58bc2b70e69 0xadc3754b1995ca) (w 0x100401384049637 0xe340118388963b 0x2c8613f8594963f 0x1bd62dc86f70de9)))))))) (q (q (q (q (q (q (q (w 0xb8a37bc2b7053d 0x102c2414b238242 0x2c741998400964b 0x2ca62058400964f) (w 0xcd61c48b1f0669 0x120a595c41b0c59 0x10143d94b2d8836 0x914012816c965f)) (q (w 0xe543d84b318486 0x2cd605281129667 0x12da59bc3770905 0x6041234b3989a6) (w 0x2cf613a82429677 0x132259fc0710489 0x2d0e2728b4182c2 0xcc2325c64b05f5))) (q (q (w 0x2d1626384c90052 0x133a5a3c32b099d 0x1642464c4c71192 0x4843874b4989ba) (w 0x28fe3d48a3f04ba 0x1eaa5a5c33f0669 0x16f43e24b4d95b2 0x2d461a98334969f)) (q (w 0x5fc2774b53861e 0xfd404b870e96ab 0x11125abc40b085e 0x193c17d4b5981da) (w 0x2d6e133870e8c9f 0x1eaa5aec26705a1 0x5dc26d4b5f85a6 0x2c9a0bbc4b7097a)))) (q (q (q (w 0x19bc17d4b618836 0x12dc26885308cdf 0x1a2634a868896c7 0x1a02587cb0f0b71) (w 0x29411b46819132 0x1eec45f87be9133 0x2d9e587829e96cb 0x122a5b4c2a505c1)) (q (w 0x2b342214b6b8816 0xf542454acd8b72 0x61c5624b6d8912 0x2dbe1938400958b) (w 0x12e25b8c4dd0a61 0x17bc08a4b738292 0x452341c6830dda 0x9e42ca4b7581be))) (q (q (w 0x126e17c849a96ef 0x1312045c0690115 0x4cc24c44c585e6 0x81e09882068933) (w 0xef20b5c12d02d5 0x12bc2bc43bd85ee 0x1276099849c8af3 0xcc2197c2f3065d)) (q (w 0xbdc1e0433185e6 0x67e097819e8783 0x68a0d0c12f0341 0xbd41b041a3825e) (w 0xefe17b83be86c3 0x5ba1e1c2f70785 0x12ac474416f825a 0xcce179833291d3))))) (q (q (q (q (w 0x23ba102c1310409 0x12bc2bd48ef895e 0xd8e17a83628af7 0x13ba1b2c2f506c9) (w 0x12ac27944ef8956 0x1496256852489e7 0x23e2278c4ab09e1 0x4c44e548f98262)) (q (w 0x260e4c1897a9397 0x2ae2514c12f1451 0xf6c5434ab985e6 0x2bb617b8aec950f) (w 0x22a20cbc127032d 0xbb41a748a98b82 0xd36176834c869f 0x136a1a5c2ed0695))) (q (q (w 0x129c2b844db8946 0x15be253856e8ae3 0x146a0fdc12903f5 0xbbc1d7451b894a) (w 0xeae17783aa875f 0x5621d6c2ef0759 0xbac18d4159824a 0xc6617583188637)) (q (w 0x1242249c12b0925 0x4ac24a44918256 0x2b8623b8ae0892b 0x23ca582c0ab1609) (w 0x170445a48f38b82 0x185e0948616916b 0x2682301c2d70c05 0x25a453f49a188de)))) (q (q (q (w 0x62e093818a94ff 0x100a1a0c2ed0681 0xbbc1ce440385ea 0x2de6181899a873b) (w 0x2a3a4d7c5bf135d 0x11ec5ab4a8f92d2 0x267e484899e96af 0xa2e6c5cd0005)) (q (w 0x177c01a40038b9e 0x173e2fc8134806b 0x4d22efc5fb0269 0x17fc09a45f98bfa) (w 0x4d630081348bf7 0xbea2fec64905f5 0x1a3c23f42fb8c9a 0x11fe349847e8bff))) (q (q (w 0x16e2300c7010b71 0x1c0c2e345b98dfa 0x171e38285c68c93 0xd22f3c6ed0bcd) (w 0x1b7c2f240358dda 0x17a634a85e88bcb 0x1a5a2f5c6450bd5 0x1b9432946458dca)) (q (w 0x181637286048c9b 0x17f22efc6e70bbd 0x1b5c2fc45fd8dce 0x192e36b864a8bf3) (w 0xbea2fdc6bb0bf5 0x1a4432b42fb8d76 0x195e348865c8ca7 0x19ca32ec6910cd9)))))) (q (q (q (q (q (w 0x1a442e6466d8d22 0x193e348864e8b9b 0x186a304c6370c11 0x18dc001461b8c6e) (w 0x4b609680168007 0x5a09cc139002d 0x4bc00b41338266 0x4c60988016825f)) (q (w 0x5a09bc137002d 0x1d5c00b46378f06 0x1a3e3c980168ce7 0x5a348c79f002d) (w 0x1ccc00b46938f36 0x1a5e3d180168d2b 0x51a00bc797002d 0x3c0a340098012))) (q (q (w 0x4e0098146801f 0x124a0a3c785028d 0xbc4248449385e2 0x125617884948923) (w 0x1242249c4a10925 0x128424a44918942 0x1aee17c8498892b 0x23a224ec4a90939)) (q (w 0x12bc54346d782fe 0x4ce17c81328dbf 0x51a31bc2e90c6d 0x1d8433941479012) (w 0x1a3e406868e8ce7 0x1a4a348c8190d21 0x1cf434a4693902a 0x1a5e40e86968d2b)))) (q (q (q (w 0x23b200bc811002d 0x11ec59a46e58b7e 0x1bb623b8ae28dcf 0x2c021bcc3791341) (w 0xc2c5bc46fd88f6 0x1c0e11480128e03 0xb4a382c3730905 0x246c14f47338c86)) (q (w 0x134c2888aea8eaf 0x14da3c1c59d0f7a 0x280c0dc813b09e2 0x1efc3c9ca510f0b) (w 0x1ee43e188ab0f06 0x1eec55a87c50b3a 0x1eac13c87a88f07 0x1bde07386f68f2f))) (q (q (w 0x246c241846d0e6a 0x2ad43c184251606 0x1ed43d787b9061e 0x29423c1c7c503de) (w 0x2adc2d987bf0a1e 0x246c45b8b030dd2 0x1cd407382b7053e 0x120c3dc845508da)) (q (w 0x1e6e0f7859d0f7a 0x165411ec23d11f1 0x104c202806f0f36 0x1ed43dc830f0f06) (w 0x1ebc24c87c50aba 0x25b411b47838b3a 0x1cd404d80e7056e 0xf7c202846d0f66))))) (q (q (q (q (w 0x23e4387806900de 0x9e4145824b0f52 0x1f0c3d584250b2a 0x1f143c185bb0b7e) (w 0xc3c24c855d03de 0x16743da87af0f72 0x1ebc3dc830f161a 0x1e0e4ec852c87bf)) (q (w 0x1ee41878a8d07bd 0x134c37a43df8f5e 0xf7e2cf83de8deb 0x1e6e00780090261) (w 0x1d643cfc0ed1585 0x274a3d1c11d0e1e 0x11bc244480988ee 0x25b623b875891d3))) (q (q (w 0x47c4d0ca2f0f55 0x246c32186f70e6a 0x1222543cb030c02 0xaac1684a8d88aa) (w 0x110c0738734956f 0x1d62571c45508de 0x23644ac8aeb91c6 0x2c0a580c7b512da)) (q (w 0xd0c5674b0d92e2 0x2cd61bb8534959f 0x16542418b7985ba 0x85c1644b7b8916) (w 0x14d42c781e505c6 0x12041bb846f15d2 0x1bdc48e8ac296fb 0x47c39a875901ce)))) (q (q (q (w 0x1ecc3878b7d0912 0x1eac5bd841b085e 0x16ec2df87bf0f86 0x15740f787c50b7a) (w 0x16ec3e24b7d8f72 0x2e0604a8ad696ff 0x1f142df8b7b0f55 0x2dfc3e187b90c5a)) (q (w 0x2bda5bdc3df1602 0x1cd4345875901ce 0x1ec257bc46f15c6 0x117c04b86ed0686) (w 0x47c39a8759132a 0x16fc3d58af70912 0x1c3c00389970f8a 0x106c21787b3077a))) (q (q (w 0xe6c5bf87c316f6 0x126458085b716fa 0x1ed41ef83090f5e 0x40224cc59d0f7a) (w 0x16c43798af78bd6 0x1cd415b8b0181ce 0x1f145bdc45508de 0x2df62af83df0906)) (q (w 0x102c3da896d16c9 0x135e26b89269707 0x16b42bf82b508ae 0x22ac4ab86d90b5e) (w 0x2944287896d1606 0x1f142bd82091706 0x1ee43e18b7d0816 0x1eec3bc87ad0f6e))))))) (q (q (q (q (q (q (w 0x1ed41ef83670612 0x18625bec4990abe 0x2e0e0fd83ad0cda 0xf7c2418b7b0f69) (w 0x2dee24c87c50abe 0x11bc58bcb170b61 0x117c5224b8588aa 0x2e1424487a30e6a)) (q (w 0x22ac46c86e912b2 0x2dec20d87b3156a 0x1ed41ef8b7d0f8a 0x2902522c4990abe) (w 0x18e25bdc00700e2 0xa6427e4b7d9156 0x2e1e1fd8244970b 0x2cba5bfcb7f0f85))) (q (q (w 0x16dc5778ac3011e 0x111427b85b4965f 0x246c4b889570542 0x1d64597870e9713) (w 0x2492597c48b0242 0x17bc597858d0902 0x1cd407382b71712 0x157c3de845508de)) (q (w 0x1f142df87ab0b6e 0xadc5c485ee965f 0x1cd40768ac308be 0x48408f87590e1e) (w 0x2cbc59684890f66 0x15d43e285bf0f56 0xf7c2ce87bd16fe 0x29142a785b70abe)))) (q (q (q (w 0xfc21efc7b50932 0xf7a24cc5831286 0x25c08b43df8b3e 0x2cbe1a88334948b) (w 0x1b9a3abc7570bdd 0x29456b4b8b81be 0xe144c48114971b 0x47c39a80df1313)) (q (w 0x2e4608a8758971f 0xe245c9c04106c5 0x2dbc3d84b95871e 0x14dc0dc8a02972f) (w 0x1b142dc4b998a62 0x2e6e3de87bf15ba 0xed61da83b31569 0x45c051809f0005))) (q (q (w 0xaee15d85d0973b 0x11125cfc9b505a5 0x2e8e0738ba1961a 0xd0c22a846d0e6a) (w 0x16cc48f8444974b 0x2e9e15b845f01ce 0x117c5d4c0970dd9 0x48439a87590e1e)) (q (w 0x15cc5a44bab823e 0x2ebe16282e4975b 0x18e42448bab1631 0x1ecc38787c31156) (w 0x120c20984271546 0x1ef43d88343174a 0x1ebc3dc830f0b3a 0x2c662cf87b50f8a))))) (q (q (q (q (w 0x2e963df85110dd5 0x2d9a5d8c7bd056e 0x2e6425f855d03de 0x115419f8bb10712) (w 0x1f1415b83cf07b6 0x2ece236873501ce 0x190c2458bab16bd 0x1ecc5d984450d16)) (q (w 0x1cd45b782b701ce 0x1f1422a846d079e 0x2b0c2f685b296bf 0x1c3c15b845f01ce) (w 0x47c09087350eb2 0x2d7e5af84828bdb 0x17b43d582ad16b9 0x144445586390912))) (q (q (w 0x1f142ce87bd0f7e 0x2d763e1859f0f6a 0x13041258243147d 0x7bc36c855d0b0e) (w 0x1ed43e28a871156 0x12245cc84d10b3e 0x1ecc38787c316ba 0xf342138aa307ae)) (q (w 0x2d7c205841307aa 0xc3c1ef859d1632 0x167c3da87af0f72 0x11d42098b96947f) (w 0x1ed451f83b5156a 0x1ee418783df0b3e 0x117c57343b58f5e 0x1eac572870e947f)))) (q (q (q (w 0x1a2a543c11f023a 0x24442d947338e66 0x11bc4da86ea9223 0x1c41de46eb88aa) (w 0x2c6604b89d2956b 0xb5235fc6bf0b5d 0x18e41694b5d96fa 0xd0c46387b096bf)) (q (w 0x17d446c4b97867e 0x7ea5d9c0970beb 0xa7c30c8b890422 0x10fc21d85cd055a) (w 0xfd41f7809f0146 0x236437e891b0cfa 0x14ec3bc87ad1606 0x1ec41c483110692))) (q (q (w 0x1d643d9833f0686 0xb544508586813f 0x10ee29884d10147 0x3c00980090ef5) (w 0xa1c14081e5087f 0x17363dc82e305ca 0x134430cc1490999 0x1dee0c689268dfb)) (q (w 0x1cd4450c0df1585 0x2ed6090811f0e1e 0x3325d2cba50f79 0x85c111855d156a) (w 0x79436f82d70592 0x2ba429a85cd097e 0x1ec45558389174a 0xf7c3dc8343172e)))))) (q (q (q (q (q (w 0x16743de84350612 0xadc1b9837708aa 0x1f141da846f0e6a 0x1cd407384551742) (w 0xa822e6c3b508de 0x2c0c375891b09ee 0x39c2378735056e 0x11545d0846f0e6a)) (q (w 0x1b7e237873501ce 0x1ecc2f684f715a5 0x1c3c3ac82b7172e 0x1a0c22245ed8242) (w 0x1eac2e687590bda 0x11bc39a80e70dbe 0x1ef41da83df08aa 0x1eaa2e6c7c50b3a))) (q (q (w 0x2e5c2198121013e 0xc241ef859d0f7a 0x120c20587c5076a 0x111204fc5cd0912) (w 0x26d4076845f0e66 0x4743d587590e6a 0x1f143d984331756 0xa7c16e8a7a8bdb)) (q (w 0x1efc2ed87a90a6a 0x1444345808f012a 0x2e9c22286ed0a1e 0x1cd4076845f056e) (w 0x2baa36fc11f0eb2 0x99c1688639111e 0x1c3c36f87ab055a 0x122404f85ed083a)))) (q (q (q (w 0x1ef43e185cd0906 0x1f141da83090b3a 0x173626e8ae8813f 0x11bc39a82b7174a) (w 0x1ee424485ed88aa 0x1ee42f646df8f8a 0x25c4cf45ed8f8a 0x1bae38787b30eb2)) (q (w 0x1374298850f1221 0x102c21786ea8e67 0xe2418885ed0906 0xcfc1a18b970f62) (w 0x14445d345ed8f7a 0x11bc2e687350f7e 0x1bae3e287bd0f72 0x2e9c39985110f7d))) (q (q (w 0x185a399c2ad08be 0xe9412a825f04c6 0xa7c22382d1031a 0x246c4b886390542) (w 0x1d642f7888f01da 0xab439987350f46 0x1ecc3878bab0f56 0x1bac2418b2d085e)) (q (w 0x1f1404f86df0bda 0x16743de853b0f6e 0x2da204fc3b507be 0x167c3da425f8496) (w 0x5ec121409f813e 0xed61dd840884c7 0x10222f6c96d0f69 0x167c2f64617865a))))) (q (q (q (q (w 0x17343e1409f813e 0x2d3c3e287bf0b76 0x27c1ef859d0f72 0x17bc2af8b888dbf) (w 0x3b422f82b70b26 0x1d6439a82dd176a 0x106c08f85370f66 0x1efc3e187ab09ba)) (q (w 0x1ed42de85bb0b7e 0x167c24484830f8a 0xf7c04f85b70dbe 0x16c204fc59d0f7a) (w 0xea41a046df92ae 0x1bae32182d08683 0xfc2399c91f0885 0x103c04b844312e6))) (q (q (w 0x26c24c49118746 0x247e12582e28933 0x12dc22086890d49 0x10fa352c3430626) (w 0x29ee3dc82830512 0x110a575cb7d05a1 0x1c3c06f8ac31592 0x16c25a7c1210eb2)) (q (w 0x1cce15b80e70e66 0xadc36fc6df1605 0x27c3e087c30ac2 0x11b439a896d08aa) (w 0xc3c3e284670f6a 0x1e5a5b4c7af0f72 0x176c37b81f7059e 0x39c221868b0c86)))) (q (q (q (w 0x11541d1824b056e 0x2d323cbc7350f8a 0x1bdc0fb87a904f2 0x110c34586430bb6) (w 0xe3a5a6c24b01ce 0x2df60208005132e 0x1e5c3d94b9786c6 0x1f0423387b508da)) (q (w 0xf6c5b48595013e 0x1ebc3dc830f07aa 0x1bdc2a084428f2f 0x246c4b88ba18b62) (w 0xadc4558b030dd2 0x2dbc5994bab81ce 0x2cce3dc87bf0c5a 0xb745dbc51f0a69))) (q (q (w 0x15042d84bb994f6 0x18ec45b89570dee 0x2ee43d582d10c72 0x122c1258b4d056e) (w 0x123c35184b6969b 0x2d243dd8b4d0f7a 0x1e5c20083111666 0x1cd43e283cf08aa)) (q (w 0x1f0423387b508da 0x16442688595013e 0xc3c1ea83db16d2 0x1ed44b687af0f72) (w 0x1ebc3dc830f08ce 0x4423cbc4830d47 0x7dc4a24111927e 0x117c15e8a30928b))))))))) (q (q (q (q (q (q (q (q (w 0x2ed43ac496d8ac2 0x2cce5a287ba9463 0x23825a6c0210259 0x1a8c24448e183de) (w 0x126612e849896d3 0x2ed6246855f0a89 0x2eee207809715f1 0xfbc27c86c50cf5)) (q (w 0xe8c1a18313091e 0x22a44ef8adc977b 0x258a4efc561091e 0x18e45724bbf8626) (w 0x37408a4bc1911e 0x47c39a87591787 0x234c4d0c9a1178b 0x2f1e45586010c72))) (q (q (w 0x249a399c45f0e65 0x7aa5e4c5190a2e 0x2f2e17382e3036a 0x2eca5e6c2a505c5) (w 0x1cd43ac8bcf81ba 0xab449a4bd1823e 0x2f443d58bd384ce 0x1c3c5b487c50ac2)) (q (w 0x102c20984270f66 0x1ebc3dc830f0f2e 0x2da604f87c10f86 0x2da424184131211) (w 0x1a8c3d787b9061e 0x2da621284828d47 0x47c39a845f169d 0x2f561cd840497a3)))) (q (q (q (w 0x2e8622f80e71741 0xc3c35184250f2d 0x110a351c7af0f72 0x2dea3cbc0df08be) (w 0x2dd43ac4b7b80ee 0x1c3a5bac60111a6 0x2a1a5ebc11d1776 0x2dd430087350c86)) (q (w 0x2dd63e187b50916 0x15843d983a30e65 0xc442044bd98f82 0x2f76011840897b7) (w 0x99c2d88bcd0f55 0x2c0c56589570496 0x2f6439a4bdf8ac2 0x27c351848908de))) (q (q (w 0x122422a8bde97b3 0x1f0c5ec841d0e1e 0x1f14205809f0f82 0x10fa5eccb750f6a) (w 0x19bc1d6443f8f72 0x2f7e28885ac8cdf 0x101c20080710781 0x2f8e26883ec97c3)) (q (w 0x131a5f2c48d0a8d 0x2cc30b4be78646 0xdc41b584f88c2f 0x2fae191840097d3) (w 0x3425efc56117bd 0xce42644bed8116 0x29408b4bef899e 0x2fce196840697e3))))) (q (q (q (q (w 0x9125fac325061d 0x2f5c3ac4bf780e6 0x110c14b85b097af 0x1b2c4b889570a92) (w 0x12225fcc6fb1606 0x47c2444bc7978e 0x11542358b1697f7 0x2ff619d8b98962f)) (q (w 0x255c58b8bc70f89 0x1f143e085611606 0x11545fc4b178f86 0x1ccc39a8bd70912) (w 0x158458b87b50746 0x1ecc3e287c30f82 0xab45ad82d08e67 0x2f1424187ab085a))) (q (q (w 0x1cca58bc7c30912 0xab44d64bc78b3e 0x2fe62ce873297af 0x11c43d18bfd0915) (w 0xc0c3d987c5162e 0x27c1828bc70f6a 0x180446986430e66 0x2e14222473397f2)) (q (w 0x1ef45d283430a22 0x2f1c3da87c517f2 0x1efc5818a6512e2 0x234c4d08a8d0e66) (w 0x1cce3e286010c86 0x48439a89af0f55 0xc4c1f747a3823a 0x2c5e5ad8aca9343)))) (q (q (q (w 0xb3a5adcb9f0f55 0x15b42b58bc904ca 0x2d6a132c5b30b62 0x41406a4a87950e) (w 0x2c5a069c2e301a6 0x1212082c40b083a 0x18043218105150e 0x1f143e087ab0e66)) (q (w 0x26d436f44858f86 0x1eac242845508d6 0x1f0c3e287c10ac2 0x26d620c848a8dbf) (w 0xc8c5f04a8797b2 0x12045ba4b17860a 0x1b7c2428733150e 0x1b7e20c8482890b))) (q (q (w 0x2d6e3998485013e 0x1ccc24289b5013d 0x2e162cf8484936b 0x99c300864311d9) (w 0xc0c26f8b98973f 0x2f1e0478bd4974b 0x11c408e8b9f0e1d 0x1eac3e287c3170a)) (q (w 0x121404f83050606 0x2dd2242cb5b136a 0x15224dac6a3152a 0x25645e24a958736) (w 0x12142448b5b91b2 0x11a42408a8696eb 0x1ccc35189b516ea 0x2a1e0f78a94936b)))))) (q (q (q (q (q (w 0x26d420c8b5b0915 0x1512242c4850e66 0xd0c5d147338922 0x2a5613c82e0936b) (w 0x1324263802902d5 0x91c10a820696b7 0x139c1874b758492 0x107c20a830e970b)) (q (w 0x2e8e2718be6882b 0x2d125e2c0b317e5 0xc3a5eac4c7066e 0x15e2214c4310852) (w 0xa2c17344318436 0x2f9e1ed8aa897b3 0x2aa25fcc4dd1692 0x14c25ffc30509ce))) (q (q (w 0x15e42ca4c018a3a 0x301614585989807 0x197a603c08f13a5 0x2ffc55e4c098006) (w 0x1ed424184690d46 0x1512605c7b9090a 0x462606c6fb0d96 0xe9c4b285c901d6)) (q (w 0x2d5c1f88315073e 0x1eb43db8759012e 0x1c3c1b3840b0ef2 0x236433e8959085e) (w 0x1ecc3d787b91546 0x1f042428c0b0836 0x1de60c08536874f 0x1eb6298851f087e)))) (q (q (q (w 0x15e23dbc2730b29 0x9f42cc4b57844a 0x120a607c4e51817 0x2b8c2414c1188aa) (w 0x2ffc35188d90d12 0x1f041d184850f72 0xc243514c13874e 0x304c55e4c15860a)) (q (w 0xccc0038aec9827 0x30543d784dd16c2 0xdcc5964c178672 0xdfc60b8abc9833) (w 0x10d45f087b91552 0x121460987b3182a 0x4f42bc4c13874e 0x137455e4c1789de))) (q (q (w 0x305424287b91552 0xc4c5f087b2957b 0x143c5b18c1b8622 0x2e6c3508a6509f2) (w 0x1eec24786fb1606 0x1f0421a87c5157a 0xe9c60987bd0686 0xe841a04abd982a)) (q (w 0x26861d189a08683 0x19f41f880970eb1 0x10bc387840b11b2 0x121420d87b30746) (w 0xe9e1d387c1157a 0x1eda37fc6ff1341 0x25408947b78aea 0x2d8e1a18384957b))))) (q (q (q (q (w 0x16642ba87ad1731 0xe543df84e70b22 0xe9c04f842b0606 0xd4c1c443a7890a) (w 0x1eb619f88c2890b 0x131a461c2b71741 0xcdc19a4b9b864e 0xd444634ba18712)) (q (w 0x30761af83889827 0x165260fc5110a59 0x29ec21f8c218aee 0x228c2034c2383ca) (w 0x19641a648a38652 0x13740b6465992ca 0xd741c44c2589d2 0xc1418e8be0984f))) (q (q (w 0x30ae2b085b09853 0x14b2616c5fd0ca9 0x30c62c98c2f89a2 0x15ba619c27905c5) (w 0x2a6a369c64f0da6 0x1bf42c34c3586e6 0x30de19c83888dfb 0x101261cc35f0719)) (q (w 0x14c261dc3bb0162 0xfe41c44c3d86ea 0xc3c2738b98987f 0x310e1dd84049883) (w 0x23e25a8c30316a1 0x10142ca855d00de 0x231c5c9838e988b 0x1bf411c4b93864e)))) (q (q (q (w 0x311e0528ae08dfb 0x3126181831d1729 0x14d23c2c3750f09 0x30f45cc4c4b83ca) (w 0x1e163c28a50987b 0x2b6a1c8c33f0721 0xce45cc4c4d89c2 0xc0c2cf859d172a)) (q (w 0x2a661b98a98989f 0x2e62628c31107e9 0xe1c2294c5389a2 0x2bcc2674c558812) (w 0x31660b48b4698af 0x2dba62dc3cd0781 0x3176193840700e2 0x232262fc4e30679))) (q (q (w 0x1b32630c4c70676 0xa342cc4c638cfa 0x35c5c8428d89ca 0x31960bd816a9723) (w 0xfc2190c321071d 0xe8c1f74c678746 0x1ecc5d4875898d3 0x24d62b089349753)) (q (w 0x31ae18e83bb0801 0x2be604b83a315f1 0x1ecc20d81050f85 0x45a082c40b15f2) (w 0x1f0c3d980971782 0x1f0404f842b0832 0x41638787b5020a 0xe2404b8311133d))))))) (q (q (q (q (q (q (w 0x2a8c20d83510f66 0x1d6420587b90f5e 0x99c2b086dc9783 0x120c2058bc10f86) (w 0x474387811f0f56 0x167c3e046dd8912 0x1eac3ac81050dba 0x120c244811f023a)) (q (w 0x4163e283a70f62 0x1c3c3da84551751 0xcfc2358a830c8e 0x1a8c24583370712) (w 0xe9c3d8810508de 0x265236ec7af0f72 0x1eca5d4c31d1146 0x1d643878ba91632))) (q (q (w 0x1a8c36e8481023a 0xe9c3d8810508de 0x1ed422f8baa820b 0x1b7608287350f8a) (w 0x2e425d4c9190541 0xe241fc84530bee 0x1ec4541846906a2 0x17de3d787b9074e)) (q (w 0xcdc5c8c44d0711 0xe9c3d884690d46 0x2f043874bab8dba 0xe9c3d88bc1885e) (w 0xc0c3d1843298db 0x127426347a3982a 0xcec19b838906b6 0x15845b287a30d46)))) (q (q (q (w 0x2eac2448c6d0f86 0x14ec3d783a70f62 0x1f1436e85f70816 0xcdc55f8b988f47) (w 0x114a5b2c6a30676 0x14c0068045077e 0x11a41a88b1f071a 0x30542fb87a316ca)) (q (w 0x1b7429d83a70f62 0x1cd42d08bb08bef 0x17dc2418455020a 0x2e423d1c7c50dba) (w 0x274c3ac4b65863e 0xc741c48403011e 0x1a8c3dc83a70f62 0x1ee45ff440388d2))) (q (q (w 0xf942bf4b918a76 0x1b2c44f84b70a8a 0x134424786fb0d42 0x1ef45d28ae90f76) (w 0x2e443e185610b42 0x1a8c3d184030f66 0x1b742fb848308d2 0x2e521f2c7c50f72)) (q (w 0x11c424183370b3a 0x4141d387b1182a 0xf943e0809f0606 0x4161f287c10b3e) (w 0x26b21d3c31d0801 0xcdc5ca43e58556 0x17de0f782428807 0x1a24351c0e70885))))) (q (q (q (q (w 0x122236ec3a311b2 0x234c4b88a3115c6 0xe8c4d0867f0cee 0x102c551841b0f66) (w 0x1f043dd87b90f5e 0x1eac27384dd07be 0x1efc2dd87c30b7e 0x2b123d1c1050b7a)) (q (w 0x1ef42f7850d1236 0x2e3c06f8343022a 0xc3c3ac873506e6 0x120c6118c1b023e) (w 0x1ebc29a87a30916 0x1eac3d887b50f72 0x126c3dd84e90b7e 0x1f0c26e84e707be))) (q (q (w 0x4142de87bf0b76 0x1ecc1d18b4e9463 0xc3c39a83cf16c2 0x120c59b811f08aa) (w 0x1f0451887a30916 0x1ebc26e84e707be 0x1efc3d887b50f72 0x1eac2dd87c30b7a)) (q (w 0x2cca3d1c1050b7e 0x1f043de849d177a 0x106c2ba8c010f66 0x164c205842b1546) (w 0x79c53d843f0b32 0x14c429b850f03ca 0x1ed43dc87af0f46 0x1f0c2de87bf0f62)))) (q (q (q (w 0x4142df87ab0b76 0x1a0c51f443f8f8a 0x1e8e2ed82a08d07 0x28c618783770a61) (w 0xe8c2df8bd10f55 0x27c3e0841b0f66 0x4142dd87c30856 0xddc5b88ba094f7)) (q (w 0x29ec2448373158b 0x1ee43d78aa30836 0x1efc2dd87c30f6a 0x29ee21f81050b7a) (w 0xe3444d850d0b45 0x308c2388373163e 0x22740894ae38a6a 0x123c1888095096e))) (q (q (w 0x9e43de8b950f52 0x11c41ed85951772 0x126c3e08ae3166e 0x139c27487bb07be) (w 0x16ec3e184d109ba 0x37c090870f0906 0x47c39a87b50eb2 0x16f43df8a7b0916)) (q (w 0x1f142df87ab087e 0xb742cc43df820a 0x16ec3e183df0a6e 0x29ec24585bf0f56) (w 0x4143e285bd0f7e 0x10fe1938c5687bf 0x1eec39ac4dd098d 0x25c4cf83110626)))))) (q (q (q (q (q (w 0x1684387849d0eb2 0x106c217809f0f66 0x16ec3df87c30856 0x1f1420587af0b7a) (w 0x1d661ef81050f62 0x2dfc3ac8bc107bd 0x167c5544759820a 0x1efc3e184e70f63)) (q (w 0x1f1418785bd0b76 0x1ebc241846708d2 0x1d641ef81050f72 0xf7e1448598820b) (w 0x165417183db16ad 0x1ebe01b804a8eb3 0x164c3dcc3d70af1 0x4f40a081ea8f77))) (q (q (w 0x15b42b58bc88f7b 0x94038812c8f7f 0x267e19484068f8b 0x1f3253dc41d080d) (w 0x99c3ee4ae3872a 0x2d3e15582d29667 0x2f225bfc2b70b65 0x13c1c64b8f89b2)) (q (w 0xab451a8a2e9723 0x11bc236830e946b 0x146a5d8c4831757 0x3c3be436f86de) (w 0x319228dc7d30026 0x146a5dcc021039a 0x7740ea451b8012 0xef61e683bc977b)))) (q (q (q (w 0x297652e816f03b1 0x25d663483a312e9 0x76254ec3d51539 0x13225e0c1d71452) (w 0x7425e8c5371772 0x25c4a04c158346 0x306e6008aa29283 0x14d20aec15d0991)) (q (w 0xab449a4c238a0a 0x2ad262bc267126b 0x19844d04ab5879a 0x25cc1f746618626) (w 0x1f4c28d4973888e 0xb0c14082e28a37 0x31b616182e298cb 0x12ea051c4d30145))) (q (q (w 0x5ba459c5871166 0xddc5284c6f82fe 0x31ce30a81c298e3 0x22ba63ac0e713c5) (w 0x11dc08a48af8496 0x28743194c7781be 0x31e6029838c943b 0x2a4263dc2b70e5d)) (q (w 0x291c53a4a91856e 0x71263ec2b713c6 0x2ff43c24c7f8292 0x2f9e5f385909903) (w 0x151a641c04508a5 0x305c3164c8583ee 0x286c2a24c179552 0x165e2af85969437))))) (q (q (q (q (w 0x321e20087c5080d 0x133c2688149144d 0x7dc11b4a27898e 0x322e0ee85349913) (w 0x28664548a190a89 0x1a9a3c1c5b70f05 0x18540e34c8d929a 0x16dc12a8936991f)) (q (w 0x2a7c62d8406926f 0x1bc0984c5b8652 0x324e28a85ae9923 0x102420283370665) (w 0x288264bc3b9192b 0x5941234a2189ba 0x4bc09681d89933 0xc9c0238a5c9937))) (q (q (w 0x5aa52ec38f071a 0x5ae26384cf02fe 0x101a64eca2d0541 0x327e1948a9f079a) (w 0x70c516ca2d0539 0x70c51584fc9943 0x328e19d84cc9457 0x287a652c327099d)) (q (w 0x287e0a98191091e 0x4f40be82070489 0x2852653cb7502da 0x402654c155029a) (w 0x15122f4c6330bd2 0x7dc2a44545891e 0x32b618e8c169957 0x13442af86bf0a59)))) (q (q (q (w 0x219235fc5990b2a 0x30b418c4caf93aa 0x285c2a4431985d6 0x32c60fb8234985b) (w 0x12a42558b9b10a9 0x32d61fc838e9967 0x32de17884a11429 0x101a604cc090695)) (q (w 0xa3a65cc33b0672 0x1654560821d05b2 0x32860c88ca09583 0x28b646a81f71459) (w 0x32ee653802116e9 0x32f60108023099d 0x32fe31c88a711c9 0xa742fbc1490bed))) (q (q (w 0x330630a85db0382 0x1322503ca070b5d 0xac414e4cc389ba 0x10bc2454cc583e2) (w 0x328e18f8ca2998f 0x33262fe866b0731 0x265a665c37306c5 0x14442d74ccd8672)) (q (w 0x334619b8996999f 0x38e071807d01fd 0x14c2669c48f0a8d 0x264c0824cd589ce) (w 0x336620d893099af 0x336e3b180dd0e7d 0x33763b880dd0e99 0x1cba66fc5c51101)))))))) (q (q (q (q (q (q (q (w 0x29a43004ad995b2 0x1a42670c2ad14d3 0x338e430800f0012 0x33960ef81db0011) (w 0x339e0e881af0345 0x3c004812f03a1 0x3c004812d028e 0xf45a64ce9828e)) (q (w 0x33a25a6c1d503a2 0xe543b14ce98026 0x24007867299d7 0x33b63b580130ed6) (w 0x1dc2503ca070b01 0x4c4914cef99d6 0x33ce1ca87e499e3 0x1fb4004800f19e1))) (q (q (w 0x33d61a187e899e3 0xcc267bc1b30a69 0x125c267433197de 0x1fbc18987e699f3) (w 0x6040be81d099f7 0x7640cd8bc099fb 0x20c41ca887e99ff 0x2e9e1a18ba69a03)) (q (w 0x124a681ccb909e1 0x2852249c5d10d36 0x58c1244a158056 0x341e1ba8a829a0b) (w 0x21da539ca73105d 0x15844274d098ac2 0x343624787d49a17 0x11c2687c395104d)))) (q (q (q (w 0x1224688c303060a 0x345614482e69a27 0x121a68bc5110edd 0x2d268cc4550816) (w 0x75a68dc405163a 0x347e65e8d1d82ce 0x348600f802503ad 0x348e0f081dd19d9)) (q (w 0x3496286859d0935 0x164c2ca833b16a9 0xc145aa85989a4f 0xf5e693857907ae) (w 0x33f40eb803f0345 0x5f60c0817d0276 0x24c2694c4d30a59 0x13742994d2b8812))) (q (q (w 0x34be27485369a5b 0x1662698c1e10a6d 0xd0c22247798ef2 0x13c0288c909a67) (w 0x34d60eb8243048e 0x12da69bcd110905 0x1c1994a1b9436 0x13ca69cc3c117c2)) (q (w 0x34ee2c781850676 0x229269ec19109f5 0x1dc2452c33b066e 0x103c24c4d3f872a) (w 0x1c41228c6e8933 0xb44934d41800e 0x265c1b98b949a87 0x9e41214d45866a))))) (q (q (q (q (w 0x123c45d85b89a8f 0x35260148c869177 0x352e386840f0d2d 0x16626a6c1bd0a69) (w 0x1dc1034d4f84f2 0x120a2aac21b0aaa 0x86c1214d5197ce 0x15562aa82449aa7)) (q (w 0x16ba6aac9671209 0xd5c2294d57920e 0xce45934d5988d2 0x6f46744d5b8802) (w 0xfc0e84d5d8a6a 0x90c03782069abf 0x35341644d61848e 0xb141618cec9ac7))) (q (q (w 0x29760278a5c9acb 0x122a6afcd5f03ad 0x7946764d678c8e 0xa0c6764d6983ce) (w 0x16743b94d6b8512 0x319c631854a9adb 0x33341c74c638746 0x35c61458b229adf)) (q (w 0x35ce20083390b31 0x2b12304c6090cbd 0x79428d465f986a 0x11ac2444ac583ce) (w 0x35de541848a9aeb 0x8a60f7855f0451 0x3fc14f85b100f6 0xadc2f3891b12ae)))) (q (q (q (w 0x42c01c804c80f7 0xbe424e404d820e 0x35e61f08912893b 0x2ad23e2c2f70f89) (w 0x12b42934ab587f6 0x2d562558b548a4f 0x30d2632c11b18c9 0xbdc54c4c3585ea)) (q (w 0x28be2df8a2e9533 0x1e6a5acc47716b1 0x16ec615479b8026 0x29d62de8a749857) (w 0x3412633c47318cd 0x11d45734d058166 0x1e5e23b879695cf 0x28fa6bdc47d0229))) (q (q (w 0x11dc4714a3f88ea 0x268623a89a09afb 0x2fc2183c30717fd 0x4ac65b4bf188f6) (w 0x32de2e08d2897ff 0x1c02694c41f1ae5 0x11cc48847018612 0x19be177866e9223)) (q (w 0x1962369c4a70da5 0x11d437f465985da 0x29760028a5c8dff 0x349a63ec5bd18f9) (w 0x170445f4d2793aa 0x2b2e2dd8aca917f 0x25b2597c303165d 0x11ec5dd496d8b76)))))) (q (q (q (q (q (w 0x27e62df89f89777 0x25ca5e4c4a51791 0x128c5c7497388e6 0x129625287be971f) (w 0x32a23dfc47715f1 0x128c26b4af9824a 0x250623d894089af 0x2efa5cec47b1739)) (q (w 0x11e43524bbf88f2 0x10ee2e1843a8d4b 0x2b9235fc5bd0d7d 0x1402c4ae58b86) (w 0x1c05d405780ae 0x51c3cd40598172 0x2ee2398c688173 0x2f7a3cdc41f1851))) (q (q (w 0x16fc51a4bdf8b82 0x2b3e23a8ace946b 0x19824bac47312e9 0x16fc5eb466188f2) (w 0x31a62df8ce097af 0x2f72051c5c50145 0x58c5ba4bdd803e 0x338624784b89953)) (q (w 0x35ce01484c318dd 0x357c6bfc1b30345 0x167c3b34d8183a2 0x361613782e09b07) (w 0xe226c3c50503a1 0x2a8c5bb4d89999a 0x363655f8d369b17 0x34426c7c0b70489)))) (q (q (q (w 0x280a6c8c4830b42 0x544914d938606 0x361c29a4d958022 0x81c003816c9b0f) (w 0x366610b8d979ac2 0x366e25584ad0a65 0x3676419831310e5 0x14d26cfc39b0ab9)) (q (w 0x7c1234da19b02 0x364e6c984f09b47 0x4da6d2c1651a4d 0x7fc1018cf10332) (w 0x36941234d959b2a 0x2d360218b4c9b4f 0x13ca6d4c50b0939 0x9aa5f7c4c917de))) (q (q (w 0x221a135c5df0c52 0x1dca314c87309a6 0x12742634d839b06 0x36b60bd8d609b57) (w 0xe726d7c4dd0b25 0x8942c94317862e 0x36ce0288a049b63 0x220a6dac2b71855)) (q (w 0x326a6dbc86f09a6 0x33940078c9b8026 0x36e60ed81df028e 0x339400780130d1d) (w 0x9bc672c1df03b6 0x1a5a6ddc8550fde 0x2194004800f0026 0x76c13782791b7b))))) (q (q (q (q (w 0xcc42674dbf8302 0x37062ce86ba8663 0x21126e1c343088d 0x2e626e2c8410ac2) (w 0xa426e3c53106f6 0x1b405a4dc993de 0x37360cd81d09b97 0xe246e7c44d0905)) (q (w 0x299e0f38a669ba3 0x120a6e9c0af0489 0x314c2c04dd593ae 0x13ae27585369baf) (w 0x35826ecc46f1505 0x117c4884ddb82fe 0x21842b088689223 0x15846714ddd90ca))) (q (q (w 0x3c00986971242 0x20ba6efcddd0012 0x10146a24de1872a 0x4c0994de38906) (w 0x37962548009001e 0x4b26f3c16517dd 0x37ae0078de98026 0x158443e4ded828e)) (q (w 0x117c4284def9102 0x2a8c2414df18ea2 0xa240ef82e09be7 0x37de1ed8c169beb) (w 0x30dc2774df9965a 0x245648a8ba0986f 0x16025d0c1cb0719 0x3640014dfb89a6)))) (q (q (q (w 0x9c123400381b6 0x37f61fe80b681b3 0x1d9c6ffc45f0e5d 0x25a419b8a9a9c03) (w 0x319a54dc4050812 0x846d14e03881e 0x106c21780b69b47 0x381e29185349c0b)) (q (w 0x1a92617cc2f0991 0x364c29b4e098746 0x382e05882449b27 0x22fa706c1650485) (w 0x1be46154e0f881e 0x134c25c4e118b76 0x79c29b4e13938e 0x385e3dd8d4e9c2b))) (q (q (w 0x1dba70cc3130ec5 0x1ee42cc4e1b8b3a 0xa2427287b98b26 0x484069848689cb) (w 0x387609082e681a7 0xa242c94e1f850e 0x228c020870c9c43 0x10040388389071e)) (q (w 0x355c2a34e23880e 0x38841418de49aaf 0x9f46f24e218b26 0x11ec3844e2584e6) (w 0x2d941874e278e36 0xe225b2c46708d2 0x388a224c4010892 0xc3c713831d1506))))))) (q (q (q (q (q (q (w 0x11a438b872108ce 0x1c7423b87089c47 0x1c22711ce231c4f 0x388c714c71908fa) (w 0x3c009870c9c47 0x38ae39080090e42 0x4c0078009002d 0x240974e2d90b2)) (q (w 0x243c34e2f8026 0x38c64138013001e 0x38ce41481530f99 0x38d60e288950971) (w 0x239271bc61511c9 0x38ee3188e39925a 0x1d0a71ec1fd0485 0x4546be8e3f81ba))) (q (q (w 0x38262478e089c83 0x2d6a515c1911455 0x1b240e04e4389ba 0x12b429846c98a8e) (w 0x64453144ad8956 0x38fe0768e3e94c7 0x33a2722c3430dd9 0x61c0e84e479b36)) (q (w 0x25438d4e498292 0x54c3114e4b814a 0x393604784048c47 0x3522727c2dd0911) (w 0x7526a4c0050016 0x394600280210346 0x394e07380ed0e5d 0x395623a84770ec5)))) (q (q (q (w 0x1f3a72bce5102dd 0x39667258711012e 0x35f2727ce4f0a6d 0x1a3a72dc1c311b6) (w 0x397600780130012 0x54c6584e5f90aa 0x338e0098ce29cc3 0x1802731c1ef1661)) (q (w 0x323c3004e659c6e 0x262623e89889ccf 0x2af2734c5bd0b71 0x1b0c65b4e6b81ba) (w 0x24ce49985f28d87 0x32c2655c3a31955 0x1b6431385810966 0x1b52736c8ab0c02))) (q (q (w 0x8440fd856f0c36 0x12bc255859083f7 0x1f5c0a9886a8423 0x1fc22b7c1c511ca) (w 0x252230dc87b0dca 0x34f24a4c6e50b7e 0x95c5ae4e6f8a22 0x39ce03784049ce3)) (q (w 0x178a5d4cba90889 0x39644a245e3911e 0x234c6be49458f9e 0xae615c82ba9ceb) (w 0x28ba15dc5a11225 0x14ec6b04e778c72 0x2d1e0b38b469cf3 0x94612d82510ba1))))) (q (q (q (q (w 0x39ee4208dc51909 0x10de21b83c514dd 0x1d924fbc9f70b5d 0x1b1427d4a6f822a) (w 0x1f161ae87c49cfb 0x165273fc0eb0b91 0x3743a04e81885e 0x3a162df82d29d07)) (q (w 0x39f62888e7d1cd1 0x16ba3d1c7a30c01 0x3a1e27d89fd93fa 0x322a744c4d70971) (w 0x43414f4e8b8a3e 0x22dc455810d9912 0x7dc15685bf0c3a 0xab42df8a0b1082))) (q (q (w 0x24c41ad89129d1b 0x3a462878b709d1f 0x16644c585110d7d 0x19c41d546bf885e) (w 0x151c2a585fb0ace 0x285c0c680e901da 0x16fc5818c6916ce 0x119c6204e93855a)) (q (w 0x200441c8483165e 0x29d44878b4e9883 0x120c08e84550e82 0x10bc620883f0916) (w 0x1c6c74989311226 0x254c129824d04aa 0x20dc41d848f1d1a 0x1f9c15685bf0f12)))) (q (q (q (w 0x21040fb84f50eca 0x22dc0864e8d8f9e 0x2bac50581f70c3a 0x1d943f382ad0b7e) (w 0x35f2086c7cf1082 0xab42df8b5f111e 0x167c41a87e71417 0x25646be4b5f8eca)) (q (w 0x3b45b34e938c66 0x3a563b288351226 0x20f474684b10d7d 0x95438d8e950b42) (w 0x7dc086824b12a6 0x16fc3e78b5f1082 0x1afe3f3810d855a 0x13de2d984f70889))) (q (q (w 0x1e2a4a9ce750c01 0xa1c3c54b5f858a 0x319417282e7058a 0x11ac5fd411b8236) (w 0x37474bc7411d1b 0x3a6e0a481d09d33 0x2a3274ec8d30229 0x255c72c8a750242)) (q (w 0x20fc2de8b030bea 0x2d7a74fc0ed03c6 0x47c1728a851a2a 0x2b7c6278b4a9d43) (w 0x28fc22f882316b2 0x210c41f8ea10e82 0x1a2c30085bb0b7a 0x20f44008e9f1d3a)))))) (q (q (q (q (q (w 0x16742cf883501da 0x20fc2de86009697 0x234c08f82e503c6 0xa9415b87411afa) (w 0x167c41a89131696 0x2f625a5c7650d7e 0x78c5708e590242 0x18cc421883f12b2)) (q (w 0x3a5414f85bb0b7a 0x3a763b2883501da 0x31940ef81db0f15 0x25ac41f411b8236) (w 0x25142fa824b0b7a 0xadc3a0811b1cb2 0x244c0768e9d054a 0x1f3c0fb8765106a))) (q (q (w 0x251672c810e8237 0xb8a5afc2c316bd 0x3a7e1258e9d823e 0x1ba4750ca8d14e9) (w 0x1d0406e829f116e 0x41a751c12118ca 0x47c23582e3043e 0x35c06e874116be)) (q (w 0x157c2c98842820f 0x16bc268824b04ba 0x2434374852d1912 0x18c431788b713b2) (w 0x1c6c72c8107053e 0x1e2c2de85111d46 0x78c0ef81db107e 0x2d7a083c7cf03ee)))) (q (q (q (w 0x47c17282e702fa 0x8d40d78e9a9d47 0xb94173824b13fe 0x3a9409089449d4b) (w 0x18cc3178959121a 0x3a8c3a080dd053e 0x1f3c42081f7020e 0xadc74b4107907a)) (q (w 0x210408d85a1020e 0x41e3b286bf1696 0x46e150891d0231 0x18be0768e991069) (w 0x39a235fc59d1079 0xa0c2ca494593b2 0x2842e44b4b8aea 0x3a666ba89129d2f))) (q (q (w 0x3a8e10b821512d5 0x332752cc6f0a6d 0x2b9a066c21d0446 0x846374ae79592) (w 0x13ae275830e9d4f 0x14da1e3c3c70ae1 0x18e4572457189ce 0x42e1ec810a95cb)) (q (w 0x2c8a1ecc2b30b9d 0x234c6bd4b238502 0x3aae48d8a5e9d53 0x1f9a083c1071089) (w 0x2112756c84517ae 0x12e2086c7e7021a 0x2fe424144db89b6 0x3ac61bb830e9d5f))))) (q (q (q (q (w 0xc3a759c53513ae 0x239441e4eb5974a 0x3a40fa8b109d6f 0x5440a58bfe83eb) (w 0xa7407582b5038e 0x185466281f51622 0x3a520fac6010bb6 0x2845ff4e958b42)) (q (w 0x39b411d825b013a 0x7dc300862702a6 0x17440a58cb084b7 0x96c248869b04a2) (w 0x20dc27a8e950562 0x63c30086270f12 0x1d940fb81f50312 0x71c119811883eb))) (q (q (w 0x96e0748e7e8467 0x173a35fc1910d7d 0x5440a5825b84b6 0xa7466281c7056a) (w 0x18042ed86151622 0x39fe60d85989cdb 0x18bc0838ab10f65 0x8ca74ac10d0eca)) (q (w 0x2c44119c9590c2a 0x1ecc3e788d90c02 0x16ec3b2862f020e 0x3a6408688451086) (w 0x3a5415b8741023e 0x3a5a74ac10d108a 0x1afc74a409d813a 0x180274ac1070f66)))) (q (q (q (w 0x1e2a119c8d90466 0xb7c2ba818303ca 0x10bc1458e81180a 0x184c4ac81191cb2) (w 0x8cc2de883f0386 0xadc3a0811f0f9e 0x29c415182a1054a 0x3272119c7650c5e)) (q (w 0x3a343a081c3056e 0x1d9431782331226 0x5440a58a128467 0x2eda16fc189031e) (w 0x1afc1194c0583ca 0x1ecc422810d1d2a 0x29c41514233820e 0x1f3c0fb87650c5e))) (q (q (w 0x1b2c73d46bf9082 0x16ec42086fb03ea 0x7d615d8dc5108a 0x3222538cd711cb1) (w 0x47c3e78a71123e 0xa7c15282b70e82 0x17bc2f8891b121a 0x7dc422862f022a)) (q (w 0x1f3c0fa88431082 0x1d9435f8191107a 0x64441e82bb0f66 0x41c3d982330d7e) (w 0xa0c1714107821a 0x7d60c88a68821b 0x8ce0c88e3b0541 0x11a4317caa30915)))))))))) (q (q (q (q (q (q (w 0x11bc31746bf8912 0x252c46f4a698912 0x151c1e3854a94e3 0x191436a8491078f) (w 0x151a64ec5cf0ba2 0x1a6409a84910aca 0x38ee0c888d48acb 0x3aca73dce590ec9)) (q (w 0x7d441e4e9587aa 0x3a661458e809d2f 0x2e124bcc9791911 0x2e1629a85370a46) (w 0x90c6af8d211921 0x39f2759c1651932 0x86c1eb4eb9891e 0x238414f4ebb9a4e))) (q (q (w 0x223c45b8ae11d7b 0x3afe07682d30c72 0x13ea760c48f0a95 0x305214ac29506de) (w 0x6145a04c159abe 0x85c10e82429683 0x384468c88be9d87 0x3b1e15d8eac9d8b)) (q (w 0x30ac0328be9086d 0x27a44ab854519a6 0x123c31c863b13ba 0x167c4208dc5145e) (w 0x20ec763883d1226 0x211415688370ffe 0x10de75688430fce 0x11542688b250afd)))) (q (q (q (w 0x371424e8c2b0d1a 0xaec489859f1082 0x18ec31e8957113e 0x1ecc7568437145e) (w 0x211415685bf020e 0x182a15dc8430fce 0x6443f382ad0b7e 0x211415d8ec7107a)) (q (w 0x10de4478e768577 0x262a305c45f0201 0x262e34684d1183e 0x20fc60fcc1114e9) (w 0x20e45978aa31882 0x20f442282ad1002 0x2004258898a9003 0x18ec31f895713b2))) (q (q (w 0x20f43f388450b7e 0x28bc083859f093a 0x1f9c42289311226 0xaee15d8ead1d8e) (w 0x21145178cbf1079 0x1f9c76382bb0f66 0x3b474982a08577 0xd0c530463f8322)) (q (w 0x20060ad8d608f67 0x2cc24c5cb2f1be5 0x298613c84dd03c6 0x31063a785610ea5) (w 0x1d7265fc2570e6d 0xc442664df397e2 0x45c46d81c69cef 0xc4c45d8878838f))))) (q (q (q (q (w 0x3ab602881d691b7 0x3b1e17582ef07ed 0x1b9a68ec0511a39 0x34b233cc0a50cf2) (w 0x1d72764c1bd036a 0x1440ec4ecb93a6 0x3b3e4698c769d9b 0x31fa768c3a30f2d)) (q (w 0x23c2dc8247125a 0x28cc59987109da7 0x28cc53e87129667 0x39de0a48e7694fb) (w 0xf8472c809b0e11 0x51c0078e2e9dab 0xe00186509c5f 0x31da32ac6550635))) (q (q (w 0x24fc5f84ed792b2 0x338e4308ce29db3 0x90a76dc4e90a61 0x236c4384edd825a) (w 0x1abc3f248db9106 0x3b8622a81089dbf 0x3b8e3a680df1099 0x17d2573cae718ed)) (q (w 0x323425d4ee581da 0x3b4c4e94c8d82a6 0x2094073873e9da7 0x3ba60b08d609dcf) (w 0x128e25384a30afd 0x1dd43ad825715d5 0x3bae26e859895d7 0x3bb641a80a50fa1)))) (q (q (q (w 0x3bbe17c82f3098d 0x3bc607880ef0f0d 0x21e276ec1311db9 0x138429b4a3d947a) (w 0xbac176898889c3 0x39c62e18e709de7 0x4522fbc5f70389 0x7dc5b34ef59266)) (q (w 0x11141a084429def 0x3be62ba85948683 0xc4c25e4efb850a 0x4400a868e9dfb) (w 0x3c0614280089dff 0x3c0e41585111059 0x1a5265fccbf0ea1 0x1a5600780090026))) (q (q (w 0x3c00480130d25 0x216c40989269e0b 0x239c3b74f078f32 0x3c262ba8dae91cf) (w 0x164a136c95d04d9 0x644647495d8aea 0x14ce0de8532991f 0x20c2785c1ad1c5d)) (q (w 0x54c67048db91b6 0x3b3e767868a9e1b 0x1d8a787c8e30edd 0x37477a48e391c6) (w 0x3c4e06e89e29e23 0x3c5644387510eea 0x1dda78bc8e51055 0x3b3c51f4f199afa)))))) (q (q (q (q (w 0x64466086009e37 0x2bc5f68dd29e3b 0x3c7e06e8d7a97db 0x2202755ceab0bdd) (w 0x212a790c833072a 0xf240fd4f0f9e1e 0x1e5c46185b100ba 0x25c44ab80ff0dee)) (q (w 0x31dc2f785e71236 0x9bc6de405d856e 0x3c004878c83f7 0x3742fa4f238026) (w 0x3c1642e8f049e4b 0xa7a791c8471e45 0x25c5774ab39566 0x3ca605f80fe9e4f))) (q (q (w 0x1d4a795cc770ea5 0x3cb639688451142 0x338a485c2751215 0x3b0c6b04f2f9596) (w 0x210c6e285b09e63 0x32bc05c4f33908a 0xb141618f229e6b 0x3ce618989409e6f)) (q (w 0x325279dc93f15c1 0x3cf612384090052 0x2c4613813318c1 0x185c578832716de) (w 0x6ee0dd82e0984f 0x214a79fc33f0dd9 0x2e1c5bb4f419e32 0x15725c3c54f0ab6)))) (q (w 0x131a7a1c5930982 0x353a7a2c4010b12 0x15347a283fd0986 0x2e1c1228d471e86) (w 0x9041fe84ce9e87 0x91c26184089e8b 0x15445bb85931e8a 0x2e1e5c38f430ab2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2028448957263792682316023868907526),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(26,1878041729362509835),(34,13892804747),(38,66498447197157976790245524),(43,13825851535),(44,117659959230615),(46,21270183530893133005126882949834448922),(61,8458230325794783869926468705558554),(69,116560246309013),(78,117570471175457090184601610),(79,133604085973038),(81,4464621029226359300152),(92,1026919683100868776),(93,12618090910408166268998),(102,851279846114009238),(105,118760209318041),(108,896317493198766215),(113,85837127803408787347546131),(121,14631010459),(122,14362312799),(130,11677712430),(131,14362787926),(133,66498926925102680015872140),(134,1121502422705283232),(136,1544786351315173398),(141,3468258124926862704662),(150,873790146729820294),(151,873792345753075846),(152,873796743799586950),(153,124804368777350),(154,14905419600110310195234),(155,873793445264703622),(156,873797843311214726),(163,107214464712872),(172,10847144907794660253702),(174,1044962122311000233),(181,8523413684433464967302),(182,1035923583082487942),(183,1035927981128999046),(184,12885680192),(187,891425031574052344718624047174),(190,128655277023401),(197,2170465435547780508135207559380998),(201,136347294523422),(203,10994736874783114616842),(207,95669055742090),(208,128654538801323),(209,128654404575370),(221,869295894964838541),(227,3468199578132176691222),(250,4722848419710847303727),(253,74960522092586008640290936),(258,100067639189650),(259,133052988022930),(264,16711983320),(268,423364206046470166),(276,6936804533561962962995),(281,58827899002906),(286,101716839293074),(296,123617129618052973334986786),(301,2028404384168011861222356397809670),(303,106114683740217),(305,828762948696940713),(306,4237577170420660731499775367793929715991412770),(309,2028399433919380983149711151349784),(310,2434136759790973803798492227059736),(326,1121523315305160857),(330,7383693401798483610300882081964076),(348,123617277192009961460531234),(349,14362869846),(367,247607957162471253891663323170),(381,1805998431794724930),(387,1121529364297220297),(395,2089335804690251633263741172465674),(396,30226318708691662163992582),(397,1468229558850871302),(400,113812943519879),(407,1035945575865450695),(408,8523413693231168536710),(409,1035941177416278150),(410,8486466158039662133442),(416,57491443542418452453636188618092658694),(421,12175256455500821782538),(422,12175328513094859710474),(423,12175328519691929477130),(432,981897982156300426),(433,1053962173263995018),(434,1053962173398212746),(439,1639378441600868396),(444,995408229000396939),(456,113812742193227),(462,247615514129579597171806781446),(467,972895731106570441),(469,12470404365078758055954),(470,12470512451469814947858),(471,12470512453668838203410),(474,1094492920239800467),(478,981904030141407378),(479,1089988771796639890),(480,1089990970819895442),(481,1089990970954113170),(483,921139219441970303187357696050),(491,616567288431679170616388649127),(492,117269494126181939113377821),(495,1121523865061171369),(498,70375052943389),(500,37783396492989189209915447),(502,16175136877),(513,8634058130525741744329),(522,9187505488733838868674),(523,8412692696941886718105),(528,100063276064798),(532,9187505488733100589209),(536,134706416484531),(539,19261268033),(541,8892393559566422908984),(543,1040455773166624942),(548,8154447287659701854406),(562,30226576990133590396780572),(575,15052971055595389567006),(578,129206509478086),(584,194620672491619),(585,282281160255261575416230772770),(586,194621209395299),(588,316949224343168704206558650393),(589,16242229475),(590,16242262243),(593,1693423836756484184),(594,309521584144435491191057088546),(598,1974501),(610,133056142303399),(619,2454431560583041301546289728946210),(621,891425031574052344718489354278),(624,132506654736553),(626,9187568546823726858409),(629,72846193301954303540723881),(631,1080992019110232232),(632,1117020816129196200),(633,1117024664621220008),(635,517286689427102108695301729244003095109658),(653,819754099772031030),(656,8670987641972487217325),(658,131957302050988),(659,130307833176236),(665,1085495066230128813),(674,13651113095330943262802),(682,1103497919532032150),(690,549957784193497929607120731413282958934050),(695,1360215745762869295),(696,136905372541104),(700,134706416484532),(701,136355885252788),(715,1121523865061097589),(717,1121530463204606105),(732,28455207006),(739,14905550244087023403072),(740,14351864145614343323654),(741,120410415939723),(742,9187564044875917459677),(743,14315123789751604543522),(744,15089887040847405711394),(745,309519165923816336764386385946),(746,34760565381075356340314150),(747,1026942225773822146),(748,19260629030),(749,3547451),(750,25300426790),(751,14499591230488700059682),(753,2351385),(754,3449113),(755,3416349),(756,1418684464183353370),(757,3547421),(758,119858445148206),(762,576512431430516758),(763,1360188254816985135),(764,14647165183078376472610),(765,14794739135668052885538),(766,1769969634775760962),(767,14462675245236683915294),(768,28992077918),(769,69823878667341090608521391),(770,3186983),(772,2711851),(773,10478313633852252463130),(776,11179690730671198224406),(778,3547439),(779,1040449725516931207),(780,127558852591655),(781,1441280536504778808),(782,3383607),(783,2974007),(784,1364621477110136854),(785,31435871654542306642878486),(787,3547447),(788,1117019159747502185),(789,113643749955257344492765209),(790,75264635363109006095352008),(791,1121521665232617632),(794,981870489063079997),(795,80273610948675),(799,481935191934623775),(800,4722789856972504293398),(801,3547457),(802,3187043),(803,1026940025743884441),(804,14757976291497346990144),(805,1787984033285242946),(806,3187015),(807,1824012830304206914),(808,1837523629186318402),(809,3318087),(810,1765467134257324038),(811,3318091),(812,32040223946947669793529866),(814,3318097),(815,41377109994087445669221091778103935170),(816,34760417753075723381891146),(817,3481935),(818,3514703),(822,3318099),(823,34458075595187426402336786),(825,80273610948638),(826,3383639),(828,3209985700644520189978),(830,3514711),(832,2842945),(833,309517352055417516911480774682),(836,3514715),(838,1044962122311065775),(839,1035908187906162790),(840,1089951383434608754),(841,1080944184179867760),(842,8412526040113757782044),(843,1116972981198831736),(846,3383655),(848,3449191),(849,12765570287955625000989),(850,2170475350252355925755882562535503),(854,1634877041063854184),(855,131954280882240),(857,8634112159971199967296),(861,15705358563),(863,1121521666239250592),(864,3088753),(865,38690090848700109735600184),(866,3481963),(867,15237533085669964701778),(868,35063091961341453690814502),(869,3449203),(873,36272091640008665385680948),(875,136355079839911),(878,38689869402194035402792989),(879,14765711561),(882,175930249584696),(883,1288077325875011610),(885,1950129011758170168),(886,414381198463459350),(890,4722911480554212614238),(891,1414199008578387997),(892,25569525854),(893,28186771550),(894,62480003920856322745138433435445420054),(895,38689869442725882091987023),(896,113813212414112),(897,4949472500775224442290482588057747),(898,14497194187),(902,684627416971264024),(921,111838699131638170830815314),(922,1121528813870399686),(939,157783945527322),(940,75264561490556619406639264),(956,1121528813937426601),(957,2170465440988832225689917827907618),(958,819735405792378934),(960,1121515066820534441),(961,1914091971288039519),(962,74962293200719308780036296),(963,927821796849270862),(965,963869287847886934),(966,981864992377716826),(969,74962293200719308780044488),(971,12765709898993713274909),(973,9187568539678377894089),(975,1288079527045750809),(977,576512433376804890),(979,98967590600828),(982,13892149319),(983,94568470143117),(984,9187523509179930837204),(985,13355929156955451023407),(987,1121529912375042229),(988,1121529363692978356),(989,9187568547375093317812),(990,131953543487662),(991,4243161012903637934105),(994,8080624277619236724887),(1024,8929052894624254124201),(1028,70374851338262),(1092,1094495120471548102),(1093,196819561537603),(1094,196819561537571),(1095,3383583),(1096,2629919),(1097,136902151168153),(1098,2941231),(1099,113813010866315),(1100,11437373169657520209951),(1101,95668988403846),(1102,2941215),(1103,3449209),(1104,10551947485558790660121),(1105,118761685901447),(1106,1094503917571219657),(1107,3383599),(1108,13872496542763753201752),(1109,27717009502),(1110,3088695),(1111,14057252220474607173720),(1112,4722911482202540408888),(1113,316949223900487379383126261798),(1114,36574286196931022469922886),(1115,3383611),(1116,3481959),(1117,38689869460746878073749542),(1118,1697913690944749606),(1119,4464634545523806421080),(1120,968389932254576791),(1121,7708172398800220013494627191185437),(1122,100617260548153),(1123,127008023109834),(1124,74962256293719262832951494),(1125,175928236318776),(1126,113813078196363),(1127,68916594069877852527411339),(1128,113813010735243),(1129,3547423),(1130,1360143716006092842),(1131,1914089222441615402),(1132,28723642462),(1133,41210976791881934985081509031482941478),(1134,13892698183),(1135,166033168457775),(1136,101167351095319),(1137,1288142749434601550),(1138,20267753519),(1139,166041960693790),(1140,13758627997),(1141,113813212414091),(1142,1441222257891876920),(1143,136355885252793),(1144,1711436585998581813),(1145,1657391190910009385),(1146,316950433453541338962274746424),(1147,37783396483988588098945080),(1148,101717040849042),(1149,2629947),(1150,14765531289),(1151,1121523864993988761),(1152,136904768422041),(1153,13490192537),(1154,963850593868234838),(1155,3121523),(1156,117659421892654),(1157,1085473625350676640),(1158,3449143),(1159,3121473),(1160,2535600816705940878192147867844633),(1161,14631485535),(1162,1035947225669820618),(1163,3383643),(1164,2842939),(1165,3416379),(1166,2580767),(1167,106115489857593),(1168,80273610948732),(1169,864771402066083904),(1170,869295895233167516),(1171,247613398103490327562007412770),(1172,1040432131049119914),(1173,8892371081157080899754),(1174,3481903),(1175,21542330406),(1176,14362984543),(1177,19260629034),(1178,4612231017210124443704),(1179,28714386562823242708623382),(1180,2810167),(1181,1292563883072208918),(1182,3449175),(1183,2810143),(1184,396364600662286361),(1185,3088727),(1186,202868284858462),(1187,1292596318665228310),(1188,4612172457769041363000),(1189,20335034462),(1190,29058523174),(1191,23018725414),(1192,869298093920985248),(1193,70375053156383),(1194,1040432131183337622),(1195,3416445),(1196,3514655),(1197,1121530459983323305),(1198,1121529913448792245),(1199,986407080079573139),(1200,869293696008290350),(1201,28413003779752411055472662),(1202,1747451636638908482),(1203,7932924192900087103622),(1204,14430003350),(1205,1085473625686343855),(1206,4612231017210325770269),(1207,2213857014314992615446),(1208,3416411),(1209,27506309415048039130251290),(1210,34760011924706101771681818),(1211,8658034718),(1212,4243003368770979971094),(1213,136352327803005),(1214,1121524408642306150),(1215,127008023109774),(1216,238046348001302),(1217,1116990023025008686),(1218,869292043183980590),(1219,136352327802993),(1220,355825057190371354),(1221,616563661211453428017772748994),(1222,7969961814927749578899),(1223,1085473625686253728),(1224,131951596937240),(1225,113261375381550),(1226,113812742455430),(1227,1035945575462789254),(1228,15369683039),(1229,8412670174545434951840),(1230,113813212225675),(1231,972895730904776839),(1232,103367400792108542938767439),(1233,1044962120432017583),(1234,14362894431),(1235,1040432130981970062),(1236,8929260079443331440723),(1237,10469515325),(1238,70375052943420),(1239,68725785501725),(1240,1089956879381569597),(1241,1058451471387484224),(1242,38689574254288856049901597),(1243,15503745190),(1244,1085464278965002406),(1245,132502896615590),(1246,136354072559711),(1247,13208413754460270542886),(1248,136353267253343),(1249,136353804124255),(1250,1053905541636317214),(1251,1089999759597133854),(1252,132506722082989),(1253,16443138194),(1254,869295345141883022),(1255,126454307012635),(1256,70375052664858),(1257,70375052664854),(1258,16711983288),(1259,132505715417264),(1260,3481969),(1261,1085494518286459078),(1262,3383659),(1263,309521584070648513799190675530),(1264,16174678121),(1265,11585118287070046167066),(1266,1116994424628682904),(1267,576496490189807654),(1268,3383667),(1269,16174678125),(1270,113647919167122581708767288),(1271,132503567728809),(1272,864792845160399020),(1273,118761685803158),(1274,1695939),(1275,38690238436163495743946808),(1276,4612208486566060326968),(1277,8486484158686758821927),(1278,13392912726992700145724),(1279,103916265373852),(1280,15200693644016407478328),(1281,130307833036972),(1282,113809588076679),(1283,316950433453554850310979551288),(1284,316950433453554850310979813432),(1285,68725584175135),(1286,576496490458267674),(1287,4722659249834531635226),(1288,3800277004654618165270),(1289,2028404385074964498368057458114566),(1290,2028404384168011861222355995082762),(1291,3416435),(1292,299616552599090951114170499154),(1293,35063091988392191936053318),(1294,173175161962518),(1295,34760565381061610834354202),(1296,1121528813870129327),(1297,113810661818503),(1298,13651153631026661179442),(1299,4685796227187843842207020426387478),(1300,128654740119690),(1301,59380809154607),(1302,4243215040703856238634),(1303,21475860545),(1304,72846340947973834312057026),(1305,1116976274834137143),(1306,68723839156250),(1307,7121271973751182164124),(1308,72844901903755158689751196),(1309,1085473625417785500),(1310,1117021362126258219),(1311,104576695564619044209549341),(1312,8486326530506415587462),(1313,1414193508604264474),(1314,1288081176313192473),(1315,3121467),(1316,113643491664804369251631160),(1317,864757652734271518),(1318,1666395090623021111),(1319,118211393175753),(1320,9150670557827942875336),(1321,2066283061724846440470),(1322,4464359791307088150553),(1323,4464630010033509449753),(1324,3984978658961488429082),(1325,103915594293390),(1326,968387731553378443),(1327,1414193508939915290),(1328,616566985941803192001534238888),(1329,3984978645767348936730),(1330,3416427),(1331,1085473625686335657),(1332,1121521664561250461),(1333,132506990731465),(1334,481939041164845098),(1335,1288147147481071642),(1336,576517383460937775),(1337,1089984367642452046),(1338,14020088508102268911676),(1339,129205501902912),(1340,16711868576),(1341,118210788794518),(1342,1116998270905163831),(1343,8412683686994054316182),(1344,864776898751234109),(1345,1026940026482163906),(1346,106115020226720),(1347,1666447872617250931),(1348,1121529363693240532),(1349,118211393167510),(1350,1310813),(1351,1026938926433665174),(1352,37782916841616122325475354),(1353,1040449725315760270),(1354,1121502422705299632),(1355,8412701704691434193090),(1356,1026942225236975816),(1357,8412710711340798935190),(1358,8412710713540291920066),(1359,968389382498336903),(1360,2066283060076317294614),(1361,1121521666105114818),(1362,13688060629973029552184),(1363,131956025802831),(1364,9187568547375831777492),(1365,1117010369090683032),(1366,869298094457823392),(1367,106115221528736),(1368,32988503293978),(1369,94908720584020615515045938),(1370,119861331779735),(1371,1441222253865271325),(1372,977398780709625990),(1373,1094495120471548054),(1374,10551960978765486702617),(1375,129207314800838),(1376,75264635255000071962632344),(1377,1288077324264357913),(1378,8892199938323725557814),(1379,828762948898046099),(1380,2842911),(1381,4612231017210527285304),(1382,4722789871818260496410),(1383,4722848418613416312911),(1384,157783945461786),(1385,3210003707894929006617),(1386,136903627784342),(1387,3468240117676453912598),(1388,11806618837439822102558),(1389,1085497268139204777),(1390,13356005721448725102666),(1391,136905372786864),(1392,157236269932566),(1393,113261912399926),(1394,226507516026905),(1395,3948017612972643049501),(1396,1085496168627863773),(1397,74960116007462272821067806),(1398,129206845071506),(1399,1288081172555079702),(1400,1040449725517127830),(1401,113812742455463),(1402,1544765462205054998),(1403,1950109220213071898),(1404,2089335797133173826439968242941962),(1405,28413003779752412666126362),(1406,1085494518957400233),(1407,1035925232752582790),(1408,38690238436154701395755037),(1409,27918336094),(1410,100616656593031),(1411,4722929496601989464156),(1412,4722929492202868973624),(1413,16443441365),(1414,23287824478),(1415,21140340830),(1416,576512432705716250),(1417,4722789852024635015190),(1418,38690090763120168722120729),(1419,8929264583050610270409),(1420,576512435188654105),(1421,4722929492203003412509),(1422,118761685926023),(1423,13893189767),(1424,1121530462130856089),(1425,106115490029721),(1426,1802329),(1427,69521204589670402503540930),(1428,118211594469465),(1429,75264635363109006095343816),(1430,16711909591),(1431,8486488679886425268418),(1432,8486331036855090659496),(1433,1116992773347090489),(1434,132505983885488),(1435,15906570445),(1436,13208413754460270772294),(1437,824256049930616982),(1438,869295345343209638),(1439,950360688727310483),(1440,1040455771153162409),(1441,1121523315976364201),(1442,70126220951341723301773506),(1443,1040455772629491847),(1444,1121530463808970968),(1445,1121529912375124149),(1446,7158129430351393734795),(1447,175930450911261),(1448,8671005660219421860034),(1449,581901340111435754874072531138),(1450,1080992019110232231),(1451,134706416484541),(1452,1558296054712582175),(1453,8560329705972183711912),(1454,70375052943416),(1455,7896075762190894997590),(1456,75264118741673954950840514),(1457,12322906978081263181894),(1458,8523422704279586726082),(1459,576512433376870426),(1460,16711909589),(1461,1310809),(1462,1745056),(1463,1040450275608510671),(1464,136905372827879),(1465,1612380482799722594),(1466,1089971726278901906),(1467,1121530462130938039),(1468,8892326051758548132001),(1469,1035943925054292115),(1470,8486466158039729242251),(1471,14020102025498287898653),(1472,3468240117676453912601),(1473,282276323961615250046836957202),(1474,75264524628591470422917293),(1475,75264598429080213343633591),(1476,8458074324795364707299697092952090),(1477,10551947485560401289245),(1478,3468379729814993911839),(1479,2535600816102142132265419658395682),(1480,113813010899083),(1481,8634116677871190270156),(1482,1053962173465329862),(1483,579425459663930110101102878920),(1484,132506856521932),(1485,1044962122311327951),(1486,123623216985055448724135946),(1487,4722929499349828771865),(1488,932356185419800747),(1489,1121523315976626377),(1490,132506856513737),(1491,316950432973898964300431220765),(1492,28413151371721600210911258),(1493,1026942224498704541),(1494,9187573055923462799573),(1495,869291496716894365),(1496,1026939475719635101),(1497,4722789869065454436377),(1498,1666466567536140370),(1499,132506923172013),(1500,100067437764751),(1501,544983389170819097),(1502,1085463729074946190),(1503,31133086873890274500886550),(1504,1053938531213361290),(1505,157236471259165),(1506,1040450275608289415),(1507,118761684885527),(1508,309519165997517728723721584674),(1509,8855306451275415355552),(1510,106115221422141),(1511,4722789869065454460953),(1512,8892375605650314936463),(1513,4612231017759880257561),(1514,70126220951343373106135234),(1515,8389378113),(1516,1121502421899804825),(1517,118211594076231),(1518,118211594018951),(1519,114852565094406983399596124),(1520,8929206035155875692742),(1521,16174129257),(1522,1666456664482406450),(1523,9187568547375831818456),(1524,1630361895557636173),(1525,1040450275608510665),(1526,65289927314005958895829145),(1527,9150666051479267508390),(1528,157236001693727),(1529,1040450275608019079),(1530,68916704772860842610278535),(1531,828762947153215635),(1532,75264561580636860640370904),(1533,14765531293),(1534,1085496167621034185),(1535,29922832695026112912244742),(1536,132506923630797),(1537,9187568538578664751284),(1538,132506923311277),(1539,83021718601759),(1540,1825610005947136739023415943446534),(1541,1121523865061089449),(1542,4722888963654916227154),(1543,1121523315305275561),(1544,1769565),(1545,1040451924875927757),(1546,1053939081573400742),(1547,616567288431679170618536394952),(1548,136903627743435),(1549,75264524660127665212825794),(1550,129206509420683),(1551,14020498342265832169532),(1552,1121515068766748853),(1553,132506923172011),(1554,9187564044322335940742),(1555,5030631862748350032119846282059959),(1556,8929206035155875651785),(1557,14020088512500852293692),(1558,1878064824006098994),(1559,111229698818212721727512684),(1560,111230362982074064168689772),(1561,1121502422705299616),(1562,1026942225639629000),(1563,8855486620551492485288),(1564,129206508961931),(1565,1094493471136735379),(1566,132506856521931),(1567,977399330801049802),(1568,1089956879851757596),(1569,1094493471136465043),(1570,616567893005251421379734683830),(1571,1288079527045947423),(1572,1053962174002225353),(1573,132506990420141),(1574,1085497268072095913),(1575,133606837706953),(1576,12618469214426132832278),(1577,132506856292457),(1578,544759813907237043329574289551),(1579,4612231017210124443673),(1580,1040455772629557383),(1581,73148055835488931839885447),(1582,1040450275608486035),(1583,1121523315305423046),(1584,74962256293719262833090758),(1585,284755831186615783449415794710),(1586,106115020071065),(1587,12618090910408166268950),(1588,563001634830303274),(1589,8966090515553747280019),(1590,869295895300276381),(1591,1049465169229701254),(1592,74962293182703810289180872),(1593,29058523178),(1594,11585118287072999104541),(1595,157236269932573),(1596,932356185218171014),(1597,85770296074270),(1598,37783101309053560886108186),(1599,20268245039),(1600,614091105900292577526996893899),(1601,8117553796213210955915),(1602,1666395641519816759),(1603,7969961822627082592394),(1604,1396179110161997846),(1605,132506990272685),(1606,468430990793433135),(1607,238051448447014),(1608,873796744135131270),(1609,114852675792886373519163437),(1610,8486470663288824971398),(1611,69521315270132641979064454),(1612,1040432681274695830),(1613,4624869764775942602002249773301894),(1614,4125806661722910743014263376384913609589063714),(1615,968391031765778567),(1616,58827899027503),(1617,1040450824827379878),(1618,1040455773166624934),(1619,73148498413213370851410054),(1620,8929048386624566739079),(1621,13651113095329869389879),(1622,41377130306210330752672156457958498503),(1623,15369437304),(1624,1396179110161997862),(1625,125908511481958),(1626,977399330801049742),(1627,1657391190910009447),(1628,128107534688406),(1629,73148498413213370851410063),(1630,127008760782983),(1631,9150404801458388541468),(1632,15975709130773248729130),(1633,1121528813870399654),(1634,1414199006162493482),(1635,16711418009),(1636,4132521078658400092226),(1637,1053963823470960778),(1638,1049465171377447046),(1639,114852675792886373922201660),(1640,1035947225669755014),(1641,13651113095330943262770),(1642,136905372827849),(1643,13825851438),(1644,136903761969247),(1645,113260167282715),(1646,131951865233435),(1647,131950053392449),(1648,13208386729564038815782),(1649,1089970077414260850),(1650,69521647212432485109850214),(1651,8633927503594411835530),(1652,8412526042313250930856),(1653,13825351710),(1654,98967590600734),(1655,16107814942),(1656,864790096045736000),(1657,113262583488576),(1658,8043645166094993940544),(1659,132502963724459),(1660,1094503917571063974),(1661,8486466149785069477952),(1662,101716571013289),(1663,788225053686874250),(1664,136355549659256),(1665,9150634525731381903510),(1666,968374537145409671),(1667,8744783630964809621698),(1668,8929278042715825545322),(1669,8929205985121787617370),(1670,8486321992267675230262),(1671,15369617521),(1672,121510666248348),(1673,119860257620124),(1674,1121502421899878560),(1675,1053911039865626654),(1676,10738180185),(1677,7969961829223346929810),(1678,1040445325188653191),(1679,1040455770549117063),(1680,96768768532615),(1681,1085466478122491934),(1682,1062978720112394410),(1683,9187577558973266985127),(1684,1121514518809747640),(1685,945869184734249055),(1686,1121528814205984944),(1687,136905372336297),(1688,132506721837225),(1689,104576031423286146071388186),(1690,62569069330520607659778214),(1691,119861264588956),(1692,4908912642396202648349303235002568),(1693,131957033476281),(1694,1630362445917470767),(1695,16106774558),(1696,70428415445186744212054163),(1697,247613398103490327562007363609),(1698,4746653366473757432138642799214726),(1699,1121502422369714342),(1700,118761685573767),(1701,74959009283906837427200087),(1702,132503836164269),(1703,1121523865061171383),(1704,1121529363693338840),(1705,1103483076057931942),(1706,6752183951195412414550),(1707,316950433269082905973854011442),(1708,986403780873633931),(1709,70428415467721786926940354),(1710,72846193198358316763701416),(1711,96768768655499),(1712,1089972277175812262),(1713,1085471426126151836),(1714,869298643206905886),(1715,1026932878246936729),(1716,1085473625149415454),(1717,1121502422503882782),(1718,15771516958),(1719,8597218683924583137414),(1720,136902151209113),(1721,128106460790951),(1722,14698152093),(1723,1026938926232256672),(1724,14630510679),(1725,157235464626202),(1726,19193880607),(1727,130307832766602),(1728,1067481766359851174),(1729,7651147806),(1730,869298094457921712),(1731,1085496714625147046),(1732,8597218683924583628934),(1733,75264635309051514633855159),(1734,8670942605975945265308),(1735,64684320575458384507191430),(1736,129207113425052),(1737,614091106010991057464523587752),(1738,4929100957977402469016370397888576),(1739,599232499037977971053705937064),(1740,599232499222449917039696265384),(1741,16175112368),(1742,1035941172315086919),(1743,1099011914909237331),(1744,1085496164869333158),(1745,101167351849095),(1746,75264635363083714307678375),(1747,75264635363083714307678358),(1748,16242204843),(1749,1089999768255258822),(1750,8929052894624254140585),(1751,1121530463808970936),(1752,1121523863249158325),(1753,113811198763143),(1754,14020088512500852293661),(1755,9150675058121249792105),(1756,8412584591307564245134),(1757,69520060747404500412448832),(1758,1116991675178483832),(1759,7121276479000144109688),(1760,16309338339),(1761,104576031423285595711594522),(1762,1089988765688963158),(1763,132506856521869),(1764,74962292980016535538368664),(1765,819740354534367366),(1766,1058442681200779430),(1767,14698610891),(1768,120411020452038),(1769,968375087236792473),(1770,132505916743856),(1771,931003755957232779328836501560),(1772,8412710712440646025373),(1773,8929273571555952459945),(1774,136355684065397),(1775,9150675030637351862389),(1776,133054732320881),(1777,38884584370724776037883720257508655238),(1778,124806650757288),(1779,74962256293718160435437736),(1780,564559297457987292910505246854),(1781,68915929865476964466614406),(1782,8412526040113757872262),(1783,1090003059340124272),(1784,9150566931049000927325),(1785,1288135052383223863),(1786,1121502422705234089),(1787,5050926655077383331691285249196232),(1788,5050926655077383331691284913643720),(1789,113643749955257346237980728),(1790,8006783227888810475654),(1791,702630267588403230),(1792,981870489063104542),(1793,103367622207080622914215958),(1794,1121515614361501830),(1795,132504909906093),(1796,284758551638698843234070356047),(1797,968375087236792467),(1798,1040432681274720431),(1799,36574286196931022201479193),(1800,4612231017210527318076),(1801,886438216774040186073144147998),(1802,132506721984681),(1803,75264561540083570320007348),(1804,927798153926205470),(1805,16308322334),(1806,106115221553305),(1807,106114684625049),(1808,9187577554575019221164),(1809,121506236194840),(1810,1121521114201645228),(1811,119856968753176),(1812,113259898986520),(1813,810742502202212376),(1814,1053941280395296874),(1815,1026919682631098536),(1816,927840490828922958),(1817,8486430115490425069607),(1818,468430992672415782),(1819,29059014703),(1820,28522143791),(1821,1360145918250639407),(1822,828762948898177171),(1823,119857236664347),(1824,1288149350665142303),(1825,75264524642109965081100456),(1826,3948017612972643049494),(1827,8892141388229699272872),(1828,96768767647783),(1829,963853886832238615),(1830,118761685925911),(1831,1085495068310642873),(1832,8633868956249298886791),(1833,10469728283),(1834,13825204315),(1835,579425458335593382413841268903),(1836,963870386016215063),(1837,50030933524511),(1838,8486529193589024817254),(1839,1035926881885814886),(1840,11437499296285676986415),(1841,8486331036854822174771),(1842,70375925596207),(1843,576512432504389670),(1844,233104854622302),(1845,10551960978765486727193),(1846,174245343079428345645620005572100512563231),(1847,13356005721448725102639),(1848,66526762246199),(1849,972895731106341011),(1850,29058883615),(1851,127558851551271),(1852,828762948831068275),(1853,963870386016665623),(1854,4612194984015730294826),(1855,75264524660127665212637368),(1856,136905573728409),(1857,963856087935868955),(1858,175930249584700),(1859,316950433269051380226706604074),(1860,487304456093550977346198510397108112375842),(1861,132506923163821),(1862,14698422429),(1863,129206979223647),(1864,136905372786797),(1865,21140037663),(1866,8892357585753643434160),(1867,579420620639697219831281893423),(1868,136905573802137),(1869,96768768688167),(1870,106115490054301),(1871,106115489833017),(1872,14020246140686699421756),(1873,1085473625216540847),(1874,8892366571509669748870),(1875,1049465169229701263),(1876,238049569267738),(1877,1292596319000911898),(1878,932341891634348167),(1879,9187568552323835527384),(1880,8744783633163631526082),(1881,8523269561548874842287),(1882,72846414748464776323104962),(1883,1360215744688341039),(1884,37783175123059703584374826),(1885,616567288431679170616388640935),(1886,11585384041230375272471),(1887,55617339787114704177430559),(1888,13651108587333000773682),(1889,103916131229862),(1890,3245495058168374818844004605214780),(1891,1540282755446235158),(1892,1121528813870096557),(1893,864761503508070422),(1894,932341341542989959),(1895,190771374579741),(1896,104576695600647841765384221),(1897,6789226048231976591391),(1898,819738700904062999),(1899,235851351318557),(1900,188572083085343),(1901,136905372827817),(1902,7158165463545855164550),(1903,131955221332032),(1904,6936682921528617173085),(1905,8855419025868774957083),(1906,576512435457089558),(1907,981897978934050843),(1908,8929264564356697718953),(1909,1121528813870317752),(1910,8043744286519219970071),(1911,15571148995),(1912,8080601732130087682126),(1913,43435205845018),(1914,423364206314905626),(1915,4722884448507866308634),(1916,1121529912375050421),(1917,1121529912375025817),(1918,13208332681419566997542),(1919,126456924520550),(1920,75264044819568778020069511),(1921,8855491110951476633678),(1922,1080962878159519856),(1923,72539681625894415052931112),(1924,9187573055923462537397),(1925,1026919682966642856),(1926,108203104088588605979025455),(1927,1288158150919012446),(1928,423364206314905629),(1929,11585118287070046183453),(1930,11585672256767147204655),(1931,1360215744151404591),(1932,19194151003),(1933,4612167953620597465117),(1934,55617339787123502216609839),(1935,157235464626205),(1936,16107815036),(1937,981883686357368922),(1938,576512431430541334),(1939,10551960996357672771609),(1940,703177750891737809656326856727),(1941,1288115263657173023),(1942,86446092011554646755336223),(1943,4908788834487855891948499601391672),(1944,1089975026022015142),(1945,940909392186893088302765359164),(1946,6789212565475876470904),(1947,8043649714780571410522),(1948,3800425643785433899033),(1949,188572351324182),(1950,69521167673662056447795350),(1951,914281307998248982),(1952,19194921084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400692,get4 s2400692 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400692 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d0e0f2853305c1 0x2a527a2c0ed10a5 0x101a7a3c1e51a9a 0x155c4644f4998c2) (w 0x2bc41938cb31892 0x4ca7a5c59d0962 0x36127a6c0b10166 0x3cbc6de4f4f8586)) (q (w 0x3c5443c4f2f8f4e 0x3d4619f84529e2b 0x14da7a9c8e31049 0x2b2c43e4f559a06) (w 0x32cc7a44f579102 0x22a43a44f49864e 0x64443d4f599882 0x2c5c3e288c69eb7))) (q (q (w 0x32cc63088c916de 0x1f165f784b1064e 0x21e451e8eb910fd 0x2326443888310e2) (w 0x329a75cc4b11e91 0x288e5ba8cbb1446 0x2dec5ba8029194d 0x3ba27a4c405080e)) (q (w 0x5fc70a4ee9827a 0x385609e82751ac2 0x21fa7aec4ab098d 0x9d47744f579eae) (w 0x3d8619384069ebf 0x3d8e05c80091481 0x3c0a380091bd1 0x28064558a009bd3)))) (q (q (q (w 0x5ec1704f6589a6 0x2e1a7b3c2431662 0x2cc4ca4b8784f2 0x3dae0f384e09ed3) (w 0x231c29a83751729 0xedc6134f6d864e 0x3dbe15b8232984f 0x3dc663282c51e09)) (q (w 0x3dce01383fd1571 0x29ba7bac5510b25 0x3744e84f779d06 0x2b1e0538ac69ef3) (w 0x39027bdc4dd1a9d 0x1727bec8d912b2 0x221c3a8885101ba 0x2c3e5878f1480bb))) (q (q (w 0x3dfe2f7891b13c5 0x3e063de82251529 0x101406783d30115 0x3582045c0af1ba6) (w 0x1c721e9c9d507ae 0xa40b643d78b42 0x365e6cb8b309ba7 0x21aa37ac5110de9)) (q (w 0x7d443c4f8383ea 0x7946a682e09f0b 0x21d46f78cd29f0f 0x14446844f8990fa) (w 0x21ac2b08cce9a13 0x3e2e436887310de 0x1d0a7c6ce530f45 0x1c927c7caef15c2))))) (q (q (q (q (w 0x14445834f9194ea 0x5840c184c89f27 0x1a563a386949f2b 0x3b7251cc13b1471) (w 0x38b27cbc2f506ba 0x15647ca4f999cca 0x5841738b3d1f2b 0x29d442641619796)) (q (w 0x3e7648c86f69f37 0x3e7e1738dad1795 0x1d0c3a587b30e7d 0x38b463a87469f43) (w 0x3e8e00787a71e46 0x14ce0f2853305c9 0x1a3c34b8f650d25 0x220c46188508d1f))) (q (q (w 0x263a7d2c8870ea2 0x8ac76a498f858a 0x1ec610887b09dab 0x2cba672c85519c9) (w 0xbfc5a84b2f85fe 0x139609e84e496a3 0x34a7d3c47d0431 0x171416a40d3850e)) (q (w 0x29862748a609f53 0xb7a5c6c47b1719 0x11e452242df8252 0x2bee23d8afa88f3) (w 0x281a361c5c50d85 0x4a45094a078b76 0x2e160a18b849427 0x3aea70bc2791c2d)))) (q (q (q (w 0x17141324ebb93aa 0x34ce23a8d3284cb 0x25226a0c0771a81 0x11cc6314949855a) (w 0x318e6cd8e9488e7 0x22a21a0c4750681 0x11d6416882914e6 0x3a5643f8f8910d9)) (q (w 0x376a7c4c1b31c5d 0x376e681813d04ea 0x11842bf8b8f0b5d 0x3844130889f12ae) (w 0xadc56586fb1606 0x9a45e44fab8ac2 0x161c296856d0ad6 0x7cc26b42698afe))) (q (q (w 0x151c2898515073e 0x15842478d3d181a 0x1bec36585b90d8a 0x158458c872c873f) (w 0x29143b84bc98326 0x2c643834a458e4e 0x1ddc7d5872e9f5b 0x3eae3aa875f0e12)) (q (w 0x3ebe08a80dd1f59 0x18044698a451f56 0x1cb46ce8940948b 0x2c643944fab8eee) (w 0x29165228fb18ee6 0x21044e980c11595 0x291438d88450eca 0x1cac58c88428183)))))) (q (q (q (q (q (w 0x3060608a458eea 0x103c3838f790e11 0xe5c0018a6e9633 0x18044e988d30126) (w 0x1d043b2883f0822 0x1c6c3c488370ffe 0xe52280c11632 0x1d7c3aa839f0ed9)) (q (w 0x2640c540c18ede 0xc441fa8e670122 0x30426484c70292 0x1bec49e849d0ede) (w 0x15fc0bc84d10946 0x1ddc3af88ab0db2 0x1d9a048c8b104c2 0x1ba404885a11186))) (q (q (w 0x25c430085db1156 0x1c2439787771606 0x18045e488d31f5e 0x1d2448887228123) (w 0x2664e7884910e6 0x2f0a048c0911f61 0x2c6404840c192b2 0x256406e8a6e8123)) (q (w 0x62e3a0876511b2 0x16847d240918122 0x4840488a44873f 0x38643b6471b823e) (w 0x167c63a87668f13 0x16743bb876f106f 0x244639786010bb6 0x30646c80c11f59)))) (q (q (q (w 0x1c6c08f81211222 0x2c66207872c94df 0x29bc46c89591eed 0x1c6e08f871b1222) (w 0x23644ac8faf1eed 0x29be7bf81149223 0x1dbc70cc1911981 0x230c3b385a104f2)) (q (w 0x1a242ed86e9056e 0x22ac3bb87730e5e 0x47c06088d90c02 0x47c0c5871b1126) (w 0x62e60d8f7a8183 0xadc6604f7789ba 0x1ddc397876f0322 0x167413c86011222))) (q (q (w 0x1c6c44980c1023e 0x1c6e78e876e8183 0x10ca78ecee91795 0x39a27bfc48b16da) (w 0x221443e88771c72 0x2f2c3de8dac9f4b 0x346668c8aca9b5b 0x38427d6c8c31099)) (q (w 0x3ec615b8faf88be 0x32da7d9c0e70ea5 0x37c436e4fb593b2 0x103c45846dd90a2) (w 0x38ac6ef8dbd0f16 0x352e6a5868e9f6f 0x221a7dcca8d1c21 0x3dfa36ec7510dba))))) (q (q (q (q (w 0x14e624585390676 0x14e268ccd191c21 0x2b2c3144539837a 0x3cb44294fbb9402) (w 0x42c2434f2d8eee 0x22843a7410b88da 0x3ef639488410ee6 0x3cae3bb8f2b10a5)) (q (w 0x1dcc4278c770e9d 0x3f065b58aca9f7f 0x1ddc396879f10a5 0x35f441a4fc39f82) (w 0x1e7c4274fc58eca 0x3f147e187290ee6 0x304171824b148a 0x3e7a3cfc8d912b2))) (q (q (w 0x9d47db4f9f837e 0xb147cf8fc38496 0x1e7c06080030586 0xb9c0df8dac8007) (w 0xe00180c104ee 0x10b42138b53105d 0x3c745e580d3072a 0x21f440c886104ee)) (q (w 0x38ac207878a8f3f 0x384440e4dad9e5e 0x122422a8a9d1042 0x2f2c09f80d3085a) (w 0x3c7613b82e3054a 0x18aa7cfca9d0911 0x3f04422872d1792 0x22ac36c82e30496)))) (q (q (q (w 0x35d41644bc9948a 0x6fc17381b50f7a 0x3f060608bc90006 0x346416289110eed) (w 0x3f04125826f1f86 0x3045228bc9054a 0x2f261618dbc9223 0x25c5778d750e9d)) (q (w 0x244439488410ee6 0x23644ac80030182 0xc0df8f1c9223 0x3e92001c0c11222) (w 0x30448881bf0f3e 0x36b46de40038006 0xb940f2824b04de 0x1cba3cfc90b05c6))) (q (q (w 0x1ddc3b38d651186 0x242c6b280909223 0x338a68cc0030182 0x25c6ba8f371c06) (w 0x2445af82c31c56 0x6d4060890b1a32 0x1bec49e8a450006 0x24606080030f3e)) (q (w 0x2a1417385391f85 0xc060879f0122 0x1ddc7dc87728123 0x20847cf8f2a8f3f) (w 0x3ee4577874e948b 0x33404780d5148a 0x240c16481450446 0xb9c0da88d912b2))))))) (q (q (q (q (q (q (w 0x9dc17182a50f3e 0x1e9a3cfc0c10122 0x1e7c6328ce31f72 0xb8c17381b5054a) (w 0xc485809104ee 0x301c066479f8182 0x6d43cf87751b7a 0x24413b82e305ce)) (q (w 0xe00180c11216 0x24609e81831c2d 0xb9c04881bf1795 0x1e7e00180c104f2) (w 0x85c1128a610b25 0x13746cb4a4584f2 0x2443cf8a451c2e 0xc13c8c3305ce))) (q (q (w 0x2ab2001c0c1037e 0x1674716479f8182 0x3c14734892d11ca 0x2ab613780030f4e) (w 0x100e24584031efd 0x15ac26c8397124d 0x144465b4c078ada 0x23c425084929a33)) (q (w 0x124e2888e6f11e6 0x28042688c510999 0x23c637d893d081e 0x103c3158c071401) (w 0x1e54407872510ae 0x399443c887b107a 0x21d2479c8ab0db2 0x23ce30088f31c6e)))) (q (q (q (w 0x9dc55681a50b3a 0x1e7c06082e30496 0x2aac2014c078006 0x9bc0f28f988807) (w 0x301c2ce82e305ca 0x1e7e00180c10f3e 0x1af436c840f04d1 0x21ec3ca880f0e4a)) (q (w 0x3e0c26981f51156 0x2cf40f78f851d2e 0x3e543cf82a502f6 0x301e001817b167a) (w 0x3562628c1f510e9 0xfc442586470736 0x3adc0768811002e 0x256408c80d703ea))) (q (q (w 0x16e446c893d125a 0x2c14205871b0df6 0x23c6288c0701a6 0x2cf412381ef0406) (w 0xb5c152813f02f6 0x2f2a08cc0030f3e 0x6fc16b81190182 0x466001859d0f3e)) (q (w 0x23ca0fac8e510f5 0x9d455681a50496 0x30408c82e704ee 0x1c6e2318b7e8233) (w 0x462479c0e718f9 0x193a08cc0030b3a 0x3b0a556c13508c6 0x33040c88e2d18fe))))) (q (q (q (q (w 0xa942dc8601125a 0x1e7c06082e7036a 0x464060890b0b3a 0x280c29a4b058006) (w 0xc2ce8aab0a72 0xb5c13b81190182 0x1c92001c79f160a 0x352a060c83d081e)) (q (w 0x1e2c004800f0026 0x1d2407388488233 0x14e60ef810485af 0x4f43cfc11f0591) (w 0xc29c82e10276 0x1b04454453984ea 0x37c08846c1996e 0x14442478e868223))) (q (q (w 0x210441f883d1076 0x2862582cdc5108a 0x34646724a19891e 0x28047dd8db6967b) (w 0x20ec2078722980f 0x15847de884e98a3 0x15843964d4b9e5a 0x385e06e8ac29b5b)) (q (w 0x14446e287770e5a 0x3e2a743ccb7117e 0x21ea74bc873056e 0x32dc45f8e871a12) (w 0x2112684cf591d2e 0x32dc2888b199632 0x342668480c118a2 0x1c9c66e8ac30ee1)))) (q (q (q (w 0x1ba44ac8d09107e 0x22ac46c86bd0db2 0x1dd45e787509a13 0x3424743c8430e56) (w 0x3ade090811f1a13 0x23644ac85a11a95 0x168404c4d4b917e 0x352c437876d1076)) (q (w 0x255c2d08fac8133 0x2b0c2f7891b12e2 0x1c9c66e87710e9a 0x26443e8881107e) (w 0x1ca46da872c8133 0xadc7994ac38e0e 0x2b0c20788450e82 0x22ac374848308aa))) (q (q (w 0x3a1c04c8ac38816 0x48408f8eb70133 0x12746f381049a97 0x368c03780b69d6f) (w 0x74416e8c990486 0x5946f3850b134e 0x4846a58eb7020a 0x3cc229cc5390006)) (q (w 0x3c9c3a64d4b82ca 0x342275bc7270ee2 0x26dc75940998132 0x367445d4d0982ca) (w 0x210a45dc87b10e6 0x278450048db91b6 0x364e6c985349e3b 0x1e4c36b89d71ba1)))))) (q (q (q (q (q (w 0x2112799cd9b0a6e 0x1c1a45dc8851176 0x1d027c1c40f056e 0x1ca27c1cf83056e) (w 0x16bc6e28561081e 0x3c7445586e91f06 0x168c79988bb11b6 0x59428785230a3e)) (q (w 0x33a44dc81490a6a 0x299c4b58d850496 0x78c6cd8121023e 0x22ee29c8003020a) (w 0x1541c48ccd0a6d 0x75c6af85071b46 0x275c69b450783a2 0x14dc36b84f1157e))) (q (q (w 0x16bc22f8c4091b7 0x26e62d78d0b0b66 0x2112533c9cf0229 0x34de2078d0b9f56) (w 0x75402a800d1b1d 0x141c0b188db0a0a 0x6f41648d931d46 0xb646a58a3b0a6a)) (q (w 0x48408281e31176 0xb660018539023e 0x77c125826f1f6d 0x9bc171450783b6) (w 0x12a46f286030a73 0x180e0ed81df1bce 0x26245dc2771f85 0xb6400181050c06)))) (q (q (q (w 0x36f46ef8e0e8133 0x2d7c6728e2b1e0a 0x141c17180990586 0x41430181db03be) (w 0x30d204cc2d90006 0x12242458915085a 0x22ac36c839508ea 0x141e0278c3888eb)) (q (w 0x11d43b88cdd0be9 0x334047848b0816 0xb8c0ed82c9028a 0x3b14671447584ee) (w 0x3dc44b08ce51bbe 0x76c0ef84750586 0xa9400181050c06 0xb6404c827705c6))) (q (q (w 0x23c792877488eb 0x36f416180cd0ea2 0x26413b82e308ea 0x41416c81df03b6) (w 0x301c7ab40998006 0x1dd223acac3019b 0x3a8443c48db9e4e 0x1b7445586e90b42)) (q (w 0x220c421888710fe 0x2a1445d82c508ea 0x9dc12582e5054a 0x11d616c809905ce) (w 0x379c0b28da903a1 0x264173827508ea 0x26616c8003020a 0x4140f18a851c8d))))) (q (q (q (q (w 0x353417244759216 0x26423a86dd83ca 0x1dc204cc00305b2 0x134c42682d995c2) (w 0x1a545e78cec9177 0x1dc23c5c78b1c56 0x3042d785111f1e 0x3cb445d857f1f06)) (q (w 0x157c36c86e912b2 0x1aec2ae88ab11b2 0x2dc2cf859d00e2 0x90c1228163011e) (w 0x1db23c5c78b03fe 0x20ec39189cf1766 0x47c743878b8f16 0x4140ed81df05ba))) (q (q (w 0x22ee09080030132 0x379c0b285590485 0x41416e81df1176 0x307a45dc0030132) (w 0x2c64561c40b1f06 0x1db258ccf650182 0x20ec39187491e4e 0x2ece75b883e96bf)) (q (w 0x210c39588db0ea1 0x1b6435e826891b7 0x2f0c3844bcf9156 0x23644ac8bcf0e0e) (w 0x1a84269888d1116 0x3c9c3bb4bcf8df6 0x30e642287530e5a 0x236c5e78ac30181)))) (q (q (q (w 0x47c5af8bb31872 0x22ac46c86e912b2 0x30609080990b3a 0x1d943ba88f10e11) (w 0x1564124808f13a6 0x92c13b82751bce 0x3040b289b71d66 0x26400181051176)) (q (w 0x22ee5d781188183 0x1e2a478c8551b76 0x30417381df03b6 0x1e2e04c8003020a) (w 0x4645bf81a51559 0x202c42a8749094a 0x13642b6856b0f22 0x9d42c385831eca))) (q (q (w 0x128c3c5824b04de 0x128e45586e90db2 0x1d442888a8d16fd 0x2c6462844a590f2) (w 0x12943c584a30496 0x22ac37480c10b3a 0x92c58c44a38132 0x128c44388730f16)) (q (w 0x26445586e90b3a 0xb0c59e8e2c8947 0xb9c17181df03b6 0x92c16588f0894b) (w 0x3d92478c27504de 0x92c4788aad96d6 0x1af40018105094a 0x76c5e448f19156)))))))) (q (q (q (q (q (q (q (w 0x2b0e17382e303be 0x9bc13a8dbf1175 0x22ee4328ac30496 0xb9c17182c312c1) (w 0x18a42078a010496 0x22ec47888450e5a 0xc082859d0946 0x1c6a251c0c10132)) (q (w 0x15ac0d284d70a26 0x18ac08c85870ada 0x1e2c125826f04ea 0x22ac37486d90e9a) (w 0x220442e88130f32 0x2642ce887510da 0x20fc43f8727081e 0xb0c782471b8946))) (q (q (w 0xb9c17181df03b6 0x22ee16289508f17 0x92c13782750232 0x128c42e871b0f16) (w 0x4660608003020a 0x5941728d5f19cd 0xef406a44a38c06 0x88c563855d0b3e)) (q (w 0x9dc171822503fe 0x39a44ec84a48e37 0x25847828dbd0592 0xb8c0ef81db0e36) (w 0x1aec08c827705ce 0x4142ce80c10946 0x364a060c0990006 0x78c4b58a3b1a9a)))) (q (q (q (w 0x390470085b28233 0x236c7a08f1d1f06 0x22ac46c86e912b2 0x92c29a850f03c6) (w 0x3052252c1e30232 0x14dc6c9871b82fe 0x129408f898e91b7 0x4142cf81e311b6)) (q (w 0x264060859d0006 0x78c0b28da0894b 0x167400184a5020a 0x236a252c0990182) (w 0x78c4b58119058a 0x3422478c59d020a 0x9dc478810503c6 0xc04c80c1094a))) (q (q (w 0x26676987748007 0x1db2060ced30ee1 0x1bd43b744a59da6 0x3042528ed30eee) (w 0x2dcc12140998132 0x26604c81048183 0xc624a8cb6b0199 0x1bc200ec4b9003a)) (q (w 0xe5441543199f6a 0x15842478d568de3 0x38b468c8f04958f 0x1db258cc1df19ca) (w 0x2c6259ec7711c26 0x134c72f4b1983b6 0x2dce7828ddf0b02 0x365a5d7c17b1795))))) (q (q (q (q (w 0x2c625d9cd6102f6 0x6fc4b08f05128a 0x1d224a2c1db03be 0x2bbc3b74b199d2e) (w 0x2c6465b85110e96 0x1af430088d3023e 0x1dda5e4c8ab0dd2 0x3a540478bc913a6)) (q (w 0x3c0a5e4cb03142e 0x2c6465b83950b96 0x22ac37486bd023e 0x21cc3148ce0979f) (w 0x168c5e7888510f6 0x5240b181cd0262 0x3a545e48b7512d2 0x251400181ef03fa))) (q (q (w 0x1bec3508b03142e 0x5244e98b3c9793 0x9141218b3d811e 0x1a8404c8bc9179f) (w 0x2cf41224bc98df6 0x2f2417182171d86 0x2644a286fb0d42 0x196c21a834a967b)) (q (w 0x65426a85f90b46 0x14b427c8397031a 0x82473e86bd0d8a 0x22ac7348511072a) (w 0x21c443c8dbd091e 0x1e84431888710fe 0x77c0ed8b3d1106 0x2f6c25d40998132)))) (q (q (q (w 0x81c0a4824100ee 0x2f3c1cbc2171ac2 0x17e637d86a109a6 0x90c1e281491d11) (w 0x123c0f781f3181a 0x38442d785130a2a 0x204c6f788751d2a 0x3e2c2fc887d0f32)) (q (w 0x1bec3748a170d42 0x17e615288ab1606 0x1bec35083970181 0x21ec4398629091e) (w 0x249a060c8851102 0x3cc40a484b909aa 0x15a42b38be9031a 0x1b142d785b309f6))) (q (q (w 0x144424786e91172 0x21c443c88ab1cd2 0x1e8440d886310fe 0xa9406085f91106) (w 0x26604c800305c2 0x26416e824b12a1 0x3046df88c88183 0x47c24540c18132)) (q (w 0x307c15b8c408bf3 0x158443b848b023e 0x1604066840b0dd2 0x64a59ec8ab0db2) (w 0x3104203808f15de 0x123c59c85f90622 0x160459e888510f6 0x1804469800309a6)))))) (q (q (q (q (q (w 0x1bec35088ab0db2 0x26412580cd0816 0x1ba42fc8b18967b 0x2c1a5e4c40b1156) (w 0x135c3a6851308c6 0x160420881f30bf2 0x37bc43a87271d2a 0x21f43cc88131102)) (q (w 0x2dcc0d28bc9167a 0x33436c8a170816 0x9bc12588ab1606 0x33604c827504ee) (w 0x2fa41e58569124d 0x118e15b8b7f0b5e 0x1d44162811f05c9 0x206c3d084d508c6))) (q (q (w 0x694247851110c6 0x39a436288ab0dd2 0x118c74d84b888c7 0x22e436284fb030e) (w 0x36f47348511091e 0x21fc43888791192 0x3040668883110e 0x26604c826f04ea)) (q (w 0x1d4a060c2c31d39 0x47c047877715de 0xa940a482e3048e 0x234c30a8cc10382) (w 0x167c78740cd9eb6 0x180446980cd1a32 0x1dda066c8ab0d7a 0x914429808f15c2)))) (q (q (q (w 0x118e4a281ff0b3e 0x135657780dd1d79 0x18042ed88d30eee 0x144c08f87528a27) (w 0x118c17382e1054a 0x1dba231c60111a6 0x914425808f15c2 0x144e4a281ff0b3e)) (q (w 0x176c46984d50edd 0x47c3a544d58c02 0xb9c17082a509aa 0x4142318d190a26) (w 0x22ac46986bd019a 0x3302066c0990c02 0x118e0c88493056a 0x21240478ae10ed9))) (q (q (w 0x33940ff859f048a 0x1e4429d8463020a 0x47c3a4446391a6 0x29d42cf884908be) (w 0x118c17382e1054a 0x22ac4ec86c50dd2 0x21cc4358e690c02 0x2122066c099019a)) (q (w 0x118e5bf845f0b3e 0x124e1528e190209 0x273c26acebd15dd 0xb62289c7490eda) (w 0x167c122884d011e 0x1d3216cc94503fe 0xa9415b82e3023e 0x220416c81051c32))))) (q (q (q (q (w 0xb6630088d310ea 0x1d343b88cdd09a9 0x47c30085db11a6 0xb6417382e1054a) (w 0x21aa066c099019a 0x25140828aad1cca 0x33416e826f0496 0x15ac23085ac85b3)) (q (w 0xadc22f8f2889ab 0x1dbc3a58e531f1e 0x167c245884b023e 0x3d9446985eb0816) (w 0x26437a87250c02 0x1bd606682770496 0x1804469859f1e81 0x397237ac0990dea))) (q (q (w 0x1d2408f82e5058a 0x144445586e908c6 0x1bd4439885510d6 0x33413a826f0132) (w 0x13dc3d142d985b2 0x167c426845f01ce 0x1ba443a8881056e 0x118e58189711156)) (q (w 0xb940ed88e50209 0x118c3a682c5023e 0x21d478286010c2a 0x334137827505b2) (w 0x167c6f840cd8132 0x124a16cc75116fe 0x180408f82e31586 0x39bc2598e6688c7)))) (q (q (q (w 0x76c2968105147a 0x36f4162811f05ca 0xb64231826f04ea 0x22ac4ec86c50dd2) (w 0x21fc43c85111cd2 0x2640668871110e 0x3365d08d248133 0x2eca16cc3190b59)) (q (w 0x4ec16443198f7a 0xe5c5988463827a 0x338a18cc31905c2 0x230c22f80e700f6) (w 0x30c2c0407b92e2 0x1c742b08aef04d2 0x276403d884f0ece 0x30c570407b9cd2))) (q (q (w 0x1c1c3a1872f0b02 0x1ea061cf591882 0x1ee16d81db03be 0x23c7c789110ee5) (w 0x3cc41cb815b048a 0x1684061807b05c2 0x134c445888d0632 0x176c4698e691172)) (q (w 0x22ac37486d90c02 0x144a03dcb0312e2 0x48403d8749056e 0xc30088d30bb6) (w 0xd646bb407b8132 0x143c28682f50272 0x51445586e91372 0x2cc468281c90b42))))))) (q (q (q (q (q (q (w 0x5ec16482171c16 0xb9c1528f31036a 0x126c04c800305c6 0x117c2d0884c8187) (w 0x2c02134c74d1c22 0xadc2d0884d08be 0x30c03d8def0e9a 0x1ee04c859d0132)) (q (w 0x168430088d31e81 0x3efa03dc09900f6 0x1db2061c5610b42 0x30c2c084d314ce) (w 0x22ac36c860111a6 0x1ee03d824b0132 0x21f43a682b704d1 0x384203dc09900f6))) (q (q (w 0x2f0c3bb40c388aa 0x1d4c30088d304d3 0x1ee04c859d00f6 0xb8218cc13d1001) (w 0x397a1acc2c503b6 0x77c6718ddf1d8a 0xa9416282c31766 0x1ec08f82e305ce)) (q (w 0x47c5b58c06872f 0xe5e1cb824b00f6 0x1e2c249c2c31765 0x144e08f82e305ce) (w 0x144c125811f12a1 0x1e9a1cbc07b072e 0xb141618bb303be 0x144e08f82e305ce)))) (q (q (q (w 0x92c2c3840b0bf1 0x18a445586d90a26 0x1ee03d83971102 0xe5e24588e91505) (w 0x1ee04c859d00f5 0x18042ed839f0131 0x2c0c4b888ab0dd2 0x124c173451380f6)) (q (w 0x2142249cac305c6 0x47c3ba8d7d1aea 0x1ec30088d30a26 0x1f1203dc0990b3a) (w 0x2e6c6528eb902fe 0x26428483888133 0x3df43bb417f864e 0x4541ca8cda8a13))) (q (q (w 0x2643008ceb11a6 0xe547a94513893a 0x16840bf860111a6 0x5fe03d80030a26) (w 0x5fc66e89d10ee1 0x144e41b872e82ff 0x18a615b80dd053d 0x1cbc3b3845f11e5)) (q (w 0x3da47a546f58ede 0x1dc23c5c59f064e 0x1d3443a8cdd14de 0x200678887768f8b) (w 0x1dac37a8c2719d5 0x24b447286f09117 0x167c3c58e410be6 0x5fc082859d1116))))) (q (q (q (q (w 0x16743e2800300f6 0x2002378c17f020a 0x41437887531eb6 0x2fba378c17f0b3a) (w 0x90c759855903be 0x9223c5c165136e 0x379c6af85591e9a 0x5943c5827505ba)) (q (w 0x1ec001817f0de2 0x1cbc7d7876682ff 0xadc3e2c7770ee6 0x3c8a400c7770e5e) (w 0x222e34a8ce31f62 0x3d2a446c6f50ee1 0x32cc61384cd047e 0x27fa464c4b1064e))) (q (q (w 0xb9c17281d1035e 0x5fc37881650c06 0x1bc608f817f80f6 0x2fbc4db84a9072d) (w 0x252c0828f5f18fe 0xc03d817f0de2 0x359429c8cec91e7 0x3d6c72d88528a73)) (q (w 0x13cc1818b929223 0x12c46598c271192 0x18fc71644f38b3a 0xb1615282c51e6e) (w 0x23a45418beb061d 0x8fc5f789b70aae 0x18fc4b483968c7f 0x7ac0db81430216)))) (q (q (q (w 0x167c13782c505ca 0x58413a84f319de 0x41403d859d0006 0x42e0bf86f111e6) (w 0x58613a81df1d65 0x142c0e8811f0c05 0x5846f3817f093a 0x42c03d8165136e)) (q (w 0xb746af8f4c82ff 0x15643c582490946 0x5846f3817f092e 0xc0858165136e) (w 0x255c1cf407b80f6 0x28f42f7891b12e2 0x1dd406e8ef5022a 0x42e3e1811f0ea2))) (q (q (w 0x22e13b841d0115 0x23c1228a871e79 0x15845818a1713a6 0x7ae6a4824882ff) (w 0x3d4213bcb6b1e5d 0x13fc162c0d70736 0x123c0c889e3181a 0x2c0c53286010bb6)) (q (w 0x151c76989c6872f 0x125e5818a170ac2 0x125c3a786290ee5 0x28ec59881ef094a) (w 0x125e08286010bb6 0x200415b80c3072d 0x15843b6872f0ede 0x45c0478f488187)))))) (q (q (q (q (q (w 0x2564565840b0186 0x1dca061c10511b2 0xe5e3a788771e26 0x176c24b824b0186) (w 0x128e08f81050c02 0x128c134c2690ea5 0x128e46c8959023e 0x5fc6cb81fd1445)) (q (w 0x23c7df8a3b1662 0x200446c8959022e 0x222a0bfc4a30b42 0x9bc13a82dd176e) (w 0x128c2d0811f02fe 0x47c284800300f6 0x1ec00184a30b42 0x128e1378c6c82ff))) (q (q (w 0x1dcc3bb82b71f71 0x92c06144a58e5e 0x3c4c43b40c3892e 0x41406184978e9e) (w 0x30e25286010bb6 0xb8c279cd991661 0x13c4299888b04de 0x242c06185a11a26)) (q (w 0x30e0bf800300f6 0x12940618bc30ea5 0x30e0bf88d912b2 0x142617182c31b2d) (w 0x1424137824b04ed 0x5fc48580c3131e 0x3de43ba40c380f6 0x2c3a0bfc11f0ea2)))) (q (q (q (w 0x7ec2494277873e 0x1a242ed8277131e 0x22ac46c86010dd2 0x30c3e1817f1216) (w 0xb744f640c380f6 0x23943b7417f8496 0x3b4a0fdc6010c2a 0x1b642b081fb02fe)) (q (w 0x18042ed83971156 0x5fe46c895904d2 0x5fc2d08e411001 0x2e0a0bfc8d912b2) (w 0x1e5c2d8856b0ada 0x1684427845f01c6 0x25c44ab84970c52 0x4542f785e71236))) (q (q (w 0x1d3c3b982b701ba 0x36d2071c8850e52 0x5fc03d41fb88be 0x42e085811f020a) (w 0x1014299844b1115 0x160420584d1090e 0x3b4c125826f1596 0x256404782690ac2)) (q (w 0x22ac46c89d30db2 0x3d7c1f0822b01c6 0x30c08584a50116 0x3c8a045c07b0006) (w 0x128c29c89531aea 0x42c7af808b131e 0x3ad2045c07b0186 0x38e2d0846708d2))))) (q (q (q (q (w 0x38c22a822b00b9 0x1ec432881d0912 0x263c2518dbc80bb 0x414045877500ba) (w 0x1ec0618f5f0216 0x4f413a8a3880bb 0xadc0c88f8c8117 0x1cbc3bb876f0ece)) (q (w 0x4142ce859f1efa 0x42e08f80c380ba 0x30c4c784a31f31 0x1674082810b1216) (w 0x238a02ec07b00ba 0x256419f8343118e 0x394c22f86331752 0x1d9c0c882b7106e))) (q (q (w 0x30e39787770ede 0x21ec3a582b70c15 0x8fc6ed85368217 0x14d408c817f9b02) (w 0x1f143ba426983c6 0x914152808f13a6 0x33a4751826f1b0a 0x22c13485a1176e)) (q (w 0x1ec02e81e31b36 0x5fc1ac42778006 0x5fe0f188db1916 0x33a21cbc2750631) (w 0x9dc0bf851f1e9e 0xc1cb85351b36 0x5fe03d805d03c6 0x322c6c0823f1ea9)))) (q (q (q (w 0x167447888db04ea 0x78c0df800302fe 0x14d2001c07b00ba 0x584759826f1f12) (w 0xc0b281d1136e 0x1ec02e81e31b36 0x1761318b308007 0x1b0203dc23310d5)) (q (w 0x44470141618a1e 0x5fe0ef82e68223 0x1d9a131c14919c1 0x1d2213bce531c7e) (w 0x357a1cbc76d15de 0x80c705439f82b6 0x1296058895e8927 0x342051c2670145))) (q (q (w 0x1dc5ba4085810a 0x370c3f240d18492 0x172a284c7f10fd2 0x102c7264539809e) (w 0x15b602388968ad7 0xe7a301c3a31d81 0xdd4528439f83c2 0x2e541c483030616)) (q (w 0x1bc603b8b3e8c7f 0x1a2a3c5ccfb0fc9 0x200669987c59d52 0x16845ba801f1781) (w 0x58c00380050b3e 0x225e2db8a0c9117 0x20f2464c59f16e9 0x2a8a471c76f08f6))))))))) (q (q (q (q (q (q (q (q (w 0x144435648f186a2 0x2c7a356c5b71cde 0x2c5978aa31b9e 0x127462c89311332) (w 0x23ce498859f0b42 0x8441d88325152d 0x2cc20d8405080e 0x244c192c00b11e6)) (q (w 0x1d9c23e882491e7 0x101c19489279caa 0xc9447980b30836 0x2be40fc82a2864b) (w 0x183415982af1236 0x29b44728233068e 0x7e62ea8191091e 0x1e122eac6ad01e9))) (q (q (w 0x1dda190cb1f0642 0xc843b884d30d5a 0x24c44cc876d091e 0x11ec3b983251386) (w 0x168424e8c5911c6 0x242449882bb0b3e 0x134c24785d48d5b 0x270c3b8876d0ee6)) (q (w 0x17562d088e3064a 0x1d0407a82b71609 0x64474685a10b6e 0x266419085d508f6) (w 0x238c48483251386 0x167c49886ad0b42 0x16842cf849d18b2 0x7c46443219262)))) (q (q (q (w 0x222c00383210042 0xf8c1f38a1a8643 0xf9e28886c087c7 0xe2e1a88cbb0715) (w 0x14442eac7830dc1 0x21a46ee84d31152 0x219442a885910ba 0x1c1c5840b1506)) (q (w 0x101c2cf83250016 0xe2e19080b30652 0x1ab60b180511781 0x209a1c5c0050716) (w 0x2fd2360c76b08fa 0x2a0c58e84070762 0x28c38446e18016 0xf9c41947838ee2))) (q (q (w 0x11f4415882d14e6 0x1db423e882887cf 0x102c1f38cee9193 0x232419289c10906) (w 0xe2c36086e108d2 0xe2e2cf83210166 0x1dc43b788f50eed 0x64c66943e78b6e)) (q (w 0x20b2479c7730ede 0x32a247ac77108fa 0x113c58f4945800e 0x252e19080b3153e) (w 0x20cc66d89e30e7d 0x285c479847d1056 0x7140f7860d1236 0x254608f82dd048a))))) (q (q (q (q (w 0x25440b8826713cd 0x5240af8d030a6e 0x270400385b716ea 0xc942cf84891192) (w 0x11a4241841d1c52 0xc8436080b30dc2 0x222c1c5894b1326 0xedc24e84ce82bf)) (q (w 0x57c0b48617065a 0x47c474415f8642 0xe2e4d588968643 0x244c0afc5a102bd) (w 0x101c1d98bf4876f 0x1b860058a83163a 0x1d0c4298e3f0ba5 0xf9c23b884d1096))) (q (q (w 0x212423b876c8ba7 0x92c19085d2912f 0x225c19289bd048e 0xca4203840b02be) (w 0x2cc3708303013e 0x11dc3bb46e1876e 0x8465a494b90a6 0xca42038a9f0dc2)) (q (w 0x1c72370c3b70166 0x1e0c23b884d0146 0xc944de86e102e2 0x102c53d815f112e) (w 0xedc0598329080e 0x28c0288cb48147 0x2cc1948a9f080e 0x1c54f83c1076e)))) (q (q (q (w 0x2cc0af8927193e 0x11dc42340a3876e 0x57c05186e18ed6 0x212c47b88528147) (w 0x1c62d4783909a 0x28e2ce80a292a3 0x28c4a8c951124d 0x28e1db80b302be)) (q (w 0x249c194c3290c7d 0x28c1db815f064a 0x2cc0af89510b3a 0x155c26740a3876e) (w 0x2f1419684130782 0xedc05181690c2e 0x1e1a051c00702be 0x20ca0afc67308fa))) (q (q (w 0x1e32192c77708fa 0x2d521dbc67308ee 0x47c6a78d471a22 0x213423b87708c2f) (w 0x5860b0837c92a3 0x212c3da8e3f0465 0xff41c447b588ee 0x1bd471f838a92a7)) (q (w 0x18d43da438b9296 0x17b408f86f508ee 0xffc46688c08deb 0x1bd41c581708f6b) (w 0x23ac541438b8bda 0x48a460c01107fa 0x257e493804f0dea 0x7bc12081d90715)))))) (q (q (q (q (q (w 0xde423883db0aba 0x122c18e8bb112be 0x15b446084010906 0x252c2ce8011015e) (w 0x2c41db86e10f6a 0x167435d89270146 0xe2e2cf891312a2 0x11bc2e9824b1249)) (q (w 0x17b44a886f50912 0x104c47745d39296 0x30ec249855d0836 0x2902249c2030776) (w 0xecc2ad830f133a 0x11dc1f347b592d2 0x174c0b882670f06 0xe340278a4103fe))) (q (q (w 0x10741aa89bd1c4e 0x101453f840b0836 0x1aec24983b70f6a 0x28c44b86e10b3a) (w 0x167c489838b1516 0x19ca1c5c59f124e 0x1db21f3c90508f6 0x1b0a2e9c83b08f6)) (q (w 0x11ec3b846c38a22 0xfac3634783907e 0xf8c45488b50db2 0x134c3b989c70326) (w 0xf8e47189c308f6 0x15fc188839b1651 0x27a444f8b390a8a 0x16dc37486ef0d3a)))) (q (q (q (w 0x1dba1f5c4d3091e 0x2f7a363c84b08ee 0x377443287b587d6 0x2174430885910d2) (w 0x16b2477c8551183 0x16dc6ee886507d6 0x2416434851110c2 0x20ba4afc41b0421)) (q (w 0x11f4415499d88fa 0x26743b949b98ede 0x305c1d88b26933b 0x27042b08a1893a3) (w 0x1ed24f3c40b0836 0x241c2a247b58ac2 0xb62483c5b70b5a 0x106461442d98b6e))) (q (q (w 0x213c23b877293db 0x106c6fc8b2a941b 0x277c19f89149433 0x23c0874a1b8816) (w 0x7bc12585ef048a 0x2b1c2d78a0712ae 0x47c7418741056e 0x1d9415d8a1b0916)) (q (w 0x14442698dc51082 0x238c07a89c307c6 0x16dc49885d30f06 0x23121f1c5a10716) (w 0x1b644b38a4900e6 0x2ce4229869d007a 0x254c1c4831107f2 0x2a0c2478351071a))))) (q (q (q (q (w 0x208443d8869110a 0x174e20585a10146 0x92412581491165 0xf44b38073048a) (w 0xe2418883f908a6 0x2a0c1a8838d12a6 0x231620580a30b6e 0x123c4ef87ad1169)) (q (w 0x281e43088591bba 0x174c50389f51189 0x174e269840b0b42 0x43c56e80931811) (w 0x1a9c34f88d314ca 0x52452c84bd032a 0x1cc3a88249056e 0xf434b805b01de))) (q (q (w 0xc441fc845301ae 0xd441c689530712 0x1444541848f06ce 0x206c40e88830e56) (w 0x221c43c87750f42 0x10d405185d310ca 0x24e20e837f0b42 0x2a744348a0710c9)) (q (w 0x24c226838905e6 0x24e20c840b0b42 0x92c0a488bd0b05 0x259c03982450492) (w 0xc441fc8c55007a 0xd441c6838912a6 0x102c05185b71506 0x5434945d393ea)))) (q (q (q (w 0x2a742e9469f8022 0x37bc43e848f0d3e 0x24c42e887f10ea 0x24e20c85a10146) (w 0x1cc58c88af0489 0x315401e896701de 0xe341c4895307f2 0x28c2db8a8306a2)) (q (w 0x158442a840b0b42 0x27d4439838b10de 0x21c442a8eff153a 0xe2c05184190126) (w 0xbcc200409387c6 0x230418745d385ee 0x119c2258401063a 0x174c2d0845508d2))) (q (q (w 0xf8c049838b0906 0x112c1d3830e8d3f 0x120c2348467074f 0x24c2e9869f10aa) (w 0xadc39f409387c6 0xe0c19f84531de2 0x279c45a89df0736 0x120c2b0848f0816)) (q (w 0x14441f584550b5e 0xc944e085610f6a 0x232447a89b9133a 0x28c2db83e30126) (w 0x262a049c5a10716 0x2cb404989a51332 0x362455443838126 0xf8e4d289991546))))))) (q (q (q (q (q (q (w 0x106c20082111959 0x119c225844d07c6 0xe2c051838308d2 0x174c4e843838126) (w 0xfae2258d5a87c7 0xf8c1828aa90906 0x24c43608cd90ba6 0x24e1c580930706)) (q (w 0x23ac20480b1076d 0xe0e49389130146 0xf8e0088015076d 0xfe42a284850d8d) (w 0x102649389130736 0x4c13a88cb02e1 0x92c05180530a42 0x2dd41c6869f801a))) (q (q (w 0x91c1248353042a 0x26fc24781490d8e 0xe0c18883fd116a 0x190c34e89e90812) (w 0x15842bf86e30db2 0x16dc2058a831296 0x1b8449389130936 0x134c05183e3141a)) (q (w 0x25441c58483112e 0x85434f43838126 0x26fc0a482470492 0x190c34e803f025e) (w 0x1b8c36c83111a4a 0x1c041bb838d12a6 0x12045418c350afe 0x134c05185b70816)))) (q (q (q (w 0x73c69244098ac2 0x2c45bd8b3701a2 0xf3c576838d061e 0x143c16c40d19532) (w 0xedc2b6835f1a4a 0x158406884050162 0x11543da86c70812 0x28c1f183831296)) (q (w 0x25443708a0d13da 0x24c4898897124e 0x26f20e7c38b0936 0x1b844f681cf1432) (w 0xe2c0498913124e 0x24547478c808127 0x2cbc4cc89a51546 0x3a3c5fe41cf9226))) (q (q (w 0x122c2448915153a 0x244c5978999134a 0x33340e78dd085b3 0x244c59785a11732) (w 0x30f21c1c0930146 0x1e4a1c5c7850956 0xddc204cb990956 0x1a7e31f831d14a2)) (q (w 0x290412481cd11b5 0xf44b380730d4f 0x29441fc852318aa 0x11a41c4838d12a6) (w 0x1064204838b0616 0xe0c04980a30836 0x12ac18747858b42 0x119c2268b99149e))))) (q (q (q (q (w 0x1e1424185d308d2 0x1e161c180930b42 0x168c0ff808b1ec5 0x124c70a47939482) (w 0x13c0f183b71b26 0x1aec291811f0f26 0xe341bb84890a3a 0x1064528837512a6)) (q (w 0x1b840498a830836 0xe0c051878507c6 0x1e4e08481228927 0xedc1638089008a) (w 0x1224051820303fe 0x15845528cd2808b 0x16dc0f78045141a 0x389c0b882671296))) (q (q (w 0xe344a984930d4e 0xddc1ba837b0d8e 0x26f4528851d0a46 0x107420984191506) (w 0xe0c049840b0836 0x28c1f186e1112e 0x2bc09140458f0a 0xf6c2028d8b0113)) (q (w 0x2ec42458471079e 0xf8c2418ae909ce 0x351a163c6e10146 0x2fb2249cb771396) (w 0x154421846a784fe 0x1a9c0918b7714c2 0xb1c1848b370a6a 0x1a7c57484e71762)))) (q (q (q (w 0x28c1f186e10706 0x114241848b0f0a 0x43c2ff42c78126 0x2ffc2ef80630752) (w 0x6240aa814d0942 0x7142a48547024e 0x185446989e90386 0x15842d686f30dd2)) (q (w 0x362c12189bd03de 0x3c1ed820904de 0x147428f816d08e2 0x14342f68e150a1e) (w 0x15b41af85070246 0x2c405783b7005e 0x2ec40688405011e 0x167424d89ed141a))) (q (q (w 0x122c2418455058e 0x1b841f1894b008a 0xe0c1f08785112e 0x24c1bf80a30b6e) (w 0x325a022c931005f 0x28744f140638162 0x3463b1873f19b6 0x236c0e481cd0091)) (q (w 0x35641fd8ca716ea 0x7e4397404986ae 0x34423e87690ebe 0x26744dc83251192) (w 0x53601789270b3e 0x5564ce8c570649 0x5c4134814d1325 0x3c464a808f02aa)))))) (q (q (q (q (q (w 0x24c02480d708a2 0x1b04541840b1382 0x28c031815f0022 0x249c2cf841d1c52) (w 0x148c1bd8045005e 0x10645418a510a3a 0x1b040498b2d0906 0x249c031815f0022)) (q (w 0x126051802f008a 0x16842258d5b15d1 0x4402484691506 0x1b04493806302be) (w 0x11401780930146 0x1cfc22f8b7e805f 0xadc5314045904a 0x12623d8e830e82))) (q (q (w 0x64c15b89fd09f9 0x1243b9872f0322 0x1c22024c0f50b6e 0xaec23d877318ae) (w 0x124484406382e2 0x18c7af811f1bce 0xf340368453067e 0x28c0648433016e)) (q (w 0x14444e1840b1226 0x318418f80f50f06 0x24e01789311332 0xefc21980cb0de1) (w 0xd7464140f1879a 0x191c08f8062829b 0x24c419f83510092 0x102c4cc89a51226)))) (q (q (q (w 0x14c1c680f51386 0x379a024c9311212 0x5340248c991682 0x144418f809301e2) (w 0x3d424e88e318c2 0x266405185a10b3e 0x244c498802f0f06 0x14a049c4890906)) (q (w 0x1c403b824902ca 0x167c05183bf001a 0x3ea20fcc02f1226 0x9e44848171125e) (w 0x9140a481650496 0xf9c03680730492 0x28c0fc814d08a6 0x2a8c1a8838d084a))) (q (q (w 0x244c4d284831332 0x1e0c0498931005e 0x26644d2891316ca 0x4a049c02f1262) (w 0x18c0f282dd1c7a 0x30f429a86470986 0x1241c6850f06a2 0x26644d2899500a6)) (q (w 0x3d44e1840b11c6 0x5341f3849d15fa 0x12242d08ba501e2 0xbc04984830b3e) (w 0x12605189311226 0x38f413881e300c5 0x26ec0d1801303a2 0x5341f3804902ca))))) (q (q (q (q (w 0x2e9424e80f115fa 0x28c2d0859f01ea 0x102c489802f1332 0x24c24489310906) (w 0xefc0a640499386 0x12743468053001a 0xdd41c6859f00c7 0x13742128aa31836)) (q (w 0x28c241804916e2 0x24c44cc89a51226 0xe22024c093005e 0xc3c5d2831f1d1e) (w 0x24c024846908ce 0x24c448989a51332 0x3d746304049805e 0x3c617a88f08127))) (q (q (w 0x317464381331949 0x3d341da41f9864e 0x10fa099c49d0266 0x12140998ca502ca) (w 0xbd402081f91506 0x32cc4638327071e 0x12401784b10146 0x336c7b7873e8267)) (q (w 0x26e447a8ceb08fa 0x540af4269864a 0x379c66b42c78022 0x167c24e8f5f04d2) (w 0x9a6099802f023e 0x99c2cf89351339 0x2704192826902e2 0x107471484890816)))) (q (q (q (w 0x168409980490906 0xc8c225840084d3 0x11a42338a83061e 0x28c36082c704d2) (w 0x9a60998049005e 0xc8c271888917cd 0x174c2348467061e 0x9a420d8211165a)) (q (w 0x112134c049005e 0x9a449340459e06 0x17742bf42698266 0x35641fc84c709a2) (w 0x102c59689c10b6e 0x28c16384831506 0x9a401784ad0092 0x1cfa184c133124e))) (q (q (w 0x31ea1bdc7630c52 0x255c2d7837b08fa 0x91430681ef1236 0x143c29b82dd038a) (w 0xe4695837d0986 0x5944c9830908a2 0x341ab8b750292 0x267419285610b6e)) (q (w 0x5540b885a1093a 0x1074714840b1382 0x249c59684831506 0x4cc16380490912) (w 0x9a401784ad0146 0xb745fb84528073 0xc261dc8537187a 0x7f416e8e070025)))))))) (q (q (q (q (q (q (w 0xc242618249048e 0xe40af83b91a56 0x12244e0815502e2 0x2a0c20e8e290816) (w 0x12b405182c70906 0x127457e8049165a 0xbc09989270b42 0x323c371403984d2)) (q (w 0x5940aac57f1326 0x131c26784d10292 0x5c408f803907fa 0x16844dc849d17a6) (w 0x38a420584890b6e 0x120c1928561083a 0x2cb44e08927005e 0x167c099899d0092))) (q (q (w 0xb1c0718133124e 0x4cc13484ad124e 0x3ba2017c02f0146 0x278c39b40399682) (w 0x1b8c06b85db1486 0x13441fc857f1ab2 0x264c5ad816b0322 0x1584205802f0b6e)) (q (w 0x24c40088a83000a 0xadc39b40498d82 0x255c51285af03ee 0x1b6436d839b13d2) (w 0x13446b9857f1a56 0x14d429b8d5f0a1e 0x3405a804903c6 0x102c01785b7000a)))) (q (q (q (w 0x1262b08931083a 0x13442bf8e370dc5 0xbc2db899316b6 0x27042b084830816) (w 0x14d2051c931165a 0x28c0f181d51afe 0x5c408f804900aa 0x122420e8e2917a6)) (q (w 0x2cb44e085610816 0x1264dc84831262 0x13440a4816702a9 0x16dc19684c7099e) (w 0x3dac02440a39262 0x38a45e981710146 0x102c1928561083a 0x24c459689c10906))) (q (q (w 0x11f43e640499372 0x23d2051c02f0eb6 0x1cbc02482b7199e 0x322466980951192) (w 0x1b6c31389e912ae 0x160c08f86e30db2 0x38a45e9825d02e2 0x2704205841d0ac2)) (q (w 0x16dc59684830912 0x7dc4dc83251262 0x2c16340498146 0x168424e80488267) (w 0x5242654049933a 0x16dc4fb415589a2 0x9a6090817082bf 0x28c12e82571c52))))) (q (q (q (q (w 0xbd41a88a82858f 0xd5e0f188da8613 0x1cdc0b88a910f52 0x1f5424780ef17a6) (w 0xbc3eb877d0e22 0xe0e2b080d70b42 0xed63b68a550e45 0x29f408f811900a5)) (q (w 0x25439241198496 0x27a46448cd311e6 0x160c37186d90c4e 0xe0c0fb83b50232) (w 0x35c2d085b70ac2 0x46404a89788707 0xe0c3ee87750e56 0x46606b85a1005e))) (q (q (w 0x13542c3818d09ad 0x246c4ab889f0542 0x1d3c2f785f1056e 0x2954077810f03e2) (w 0x220c348825d012a 0x205c3ce88770fb6 0x46443787290ee6 0x35c2d0802f0b6e)) (q (w 0x221c52b872c8233 0x46444287770fbe 0xbc0a6845301ae 0x1241c68b1f0912) (w 0x143c291836707f2 0x231c1c48a510812 0x168402484ad0612 0x106420e841b0816)))) (q (q (q (w 0x57c12b87108233 0xb840b882ad17a6 0x14940de89e50372 0x6ea0afc02f0a1e) (w 0x12c09189e5036e 0xbcc541837d0206 0xbc184838908a6 0x53420e841b0912)) (q (w 0x2154503885c8207 0x102c2b0815f0206 0x12408c8099083a 0x57e20d85a1093a) (w 0x287c0b78d810f85 0xc4406b813b0372 0x2c7c1c484530a4a 0x21c443c83090206))) (q (q (w 0xbc0af87dd10ca 0x127402481190132 0x2602081c41b0b42 0x161c22986e301ae) (w 0x220c184825d012a 0x1ca43b98db70fb6 0xbc2db887d10c2 0x107420d840b0092)) (q (w 0x12404c810302bf 0x46420d85a1093a 0x8dc4568a488207 0x22040fb825d012a) (w 0x1f7c43988870e5a 0xbc0af81030eee 0x46404c841d0816 0x106c2d0849d0092)))))) (w 0x207 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1116998822741934174),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(14,59485062437019639940397353020015870023),(23,1499231),(26,1878041729362509835),(28,1089998118584770729),(34,7707909931336695899331144889376846),(36,1089992070801244255),(38,66498447197157976790245524),(43,13825851535),(44,117659959230615),(46,8486331036855090684078),(49,2698708711869941057668441350053906823802642566),(61,8634112110489485303834),(66,7969822201690033668243),(68,7932964743439682076823),(69,1085473625350676636),(72,9187568525932334817449),(73,9150666051479267909830),(76,74962330121229603585056975),(78,117570471175457090184601610),(79,133604085973038),(81,13825204278),(92,1026919683100868776),(93,12618090910408166268998),(96,106115221594269),(97,4929204959449251302508495156666398),(102,71335294362919492103053487),(104,62265435657313182405746710),(105,118760209195161),(108,896317493198766215),(113,8892371100401084883138),(120,9187505489833484738763),(121,14631010459),(122,14362312799),(129,73148129640485127108313183),(130,11677712430),(131,14362787926),(133,10478804561948851265562),(134,1121502422705283232),(136,2454456316664002218956256905994262),(141,3468258124926862704662),(150,873790146729820294),(151,873792345753075846),(152,873796743799586950),(153,13826023519),(154,14905419600110310195234),(155,873793445264703622),(156,873797843311214726),(163,107214464712872),(166,990912328639307915),(170,1040455772024938535),(172,10847144907794660253702),(174,1044962122311000233),(176,4462637729275394023059850091356248),(181,8523413684433464967302),(182,1035923583082487942),(183,1035927981128999046),(184,12885680192),(187,891425031574052344718624047174),(190,128655277023401),(191,869295894897696928),(197,5050916749441153720921903462883511),(201,136347294523422),(203,10994736874783114616842),(207,95669055742090),(208,128654538801323),(209,128654404575370),(227,3468199578132176691222),(231,8892366590753673699423),(245,7969961814379671502983),(250,166041960284207),(252,69823436044572409723961478),(253,14020088512500852285469),(258,100067639189650),(259,133052988022930),(264,16711983320),(268,423364206046470166),(276,6936804533561962962995),(281,58827899002906),(286,101716839293074),(296,123617129618052973334986786),(301,2028404384168011861222356397809670),(303,106114683740217),(305,13208620921142909927527),(306,517282369375258677201055587894100954152994),(308,88520954470464),(309,2028399433919380983149711151349784),(310,2434136759790973803798492227059736),(315,14631010331),(326,1121523315305160857),(330,7383693401798483610300882081964076),(348,123617277192009961460531234),(349,14362869846),(354,990912320115400731),(355,927830042045308985),(363,1035947771532460059),(364,8892366589103936110687),(367,30225580708309479234822183),(381,1805998431794724930),(387,1121529364297220297),(395,2089335804690251633263741172465674),(396,1089972277175771305),(397,1468229558850871302),(400,13758898333),(402,13825441887),(404,614091105900292572029304561799),(407,1035945575865450695),(408,8523413693231168536710),(409,1035941177416278150),(410,8486466158039662133442),(416,7017998479299053705295266750611462),(421,12175256455500821782538),(422,12175328513094859710474),(423,12175328519691929477130),(427,74962293200719306430996652),(428,869295894897729693),(432,981897982156300426),(433,1053962173263995018),(434,1053962173398212746),(439,1639378441600868396),(444,995408229000396939),(445,11585483105583132950578),(453,9150670556728431042760),(456,113812742193227),(459,10552573523844911579158),(462,247615514129579597171806781446),(463,1085468127255666827),(467,4624936625326603580472750557987010),(469,12470404365078758055954),(470,12470512451469814947858),(471,12470512453668838203410),(475,981864992377716831),(478,981904030141407378),(479,1089988771796639890),(480,1089990970819895442),(481,1089990970954113170),(483,921139219441970303187357696050),(489,75264561576132708304085172),(491,129202817548312),(492,117269494126181939113377821),(495,1121523865061171369),(497,119859854753887),(498,70375052943389),(500,37783396492989189209915447),(501,576949579696062336940239339714),(502,16175136877),(513,74962034874235885305725080),(516,9150670556728431050952),(522,9187505488733838868674),(523,8412692696941886718105),(528,100063276064798),(532,9187505488733100589209),(539,19261268033),(541,8892393559566422908984),(548,8154447287659701854406),(561,12684959900),(562,30226576990133590396780572),(569,34760233285634986286137366),(570,72844901899247160209948718),(572,1288077327485624345),(575,15052971055595389567006),(584,194620672491619),(585,9187451432342023094418),(586,194621209395299),(587,777499493317084354466787221535),(588,316949224343168704206558650393),(589,16242229475),(590,16242262243),(593,869295345544462493),(594,986407080079843475),(598,1974501),(610,133056142303399),(619,2454431560583041301546289728946210),(621,891425031574052344718489354278),(624,132506654736553),(626,1121529363625943209),(629,72846193301954303540723881),(631,1080992019110232232),(632,1117020816129196200),(633,73148498440240468388593832),(635,517286689427102108695301729244003095109658),(643,129206509232267),(644,7018293144695921616952871096942618),(649,94909642659998481584087070),(653,819754099772031030),(656,8670987641972487217325),(658,131957302050988),(659,130307833176236),(665,1085495066498539680),(668,120410416210059),(674,13651113095330943262802),(682,1103497919532032150),(690,549957784193497929607120731413282958934050),(693,118211593576471),(694,13892935819),(695,1360215745762869295),(696,136905372541104),(700,134706416484532),(701,136355885252788),(715,1121523865061097589),(717,1121530463204606105),(732,28455207006),(739,14905550244087023403072),(740,14351864145614343323654),(741,120410415939723),(742,9187564044875917459677),(743,14315123789751604543522),(744,15089887040847405711394),(745,14497276099),(746,1697919189174255711),(747,1026942225773822146),(748,19260629030),(749,3547451),(753,2351385),(754,3449113),(755,3416349),(756,1418684464183353370),(757,3547421),(758,119858445148206),(762,576512431430516758),(763,1360188254816985135),(764,14497095837),(765,14794739135668052885538),(766,1769969634775760962),(768,28992077918),(769,111829881547431942942285874),(770,3186983),(772,2711851),(773,10478313633852252463130),(776,11179690730671198224406),(778,3547439),(779,41377089716629602211594676579065020577),(780,127558852591655),(781,1441280536504778808),(782,3383607),(783,2974007),(784,1364621477110136854),(785,31435871654542306642878486),(787,3547447),(788,1414199005826768925),(789,113643749955257344492765209),(790,75264635363109006095352008),(791,1121521665232617632),(794,981870489063079997),(795,80273610948675),(799,74962293200719308108980422),(800,4722789856972504293398),(801,3547457),(802,3187043),(803,1026940025743884441),(804,14757976291497346990144),(805,1787984033285242946),(806,3187015),(807,1824012830304206914),(808,1837523629186318402),(809,3318087),(810,1765467134257324038),(811,3318091),(812,32040223946947669793529866),(814,3318097),(815,41377109994087445669221091778103935170),(816,34760417753075723381891146),(817,3481935),(818,3514703),(822,3318099),(823,34458075595187426402336786),(825,80273610948638),(826,3383639),(828,3209985700644520189978),(830,3514711),(832,2842945),(833,309517352055417516911480774682),(836,3514715),(838,1044962122311065775),(839,41210936217133817416515543696430268472),(841,1080944184179867760),(842,810742502202245148),(843,1116972981198831736),(846,3383655),(847,5030634339535196795103358517698767),(848,3449191),(849,12765570287955625000989),(850,2170475350252355925755882562535503),(854,8634008572235994972295),(855,131954280882240),(857,8634112159971199967296),(861,15705358563),(863,1121521666239250592),(864,15369617503),(865,37783396483988588098756664),(866,3481963),(867,128657491050591),(868,35063091961341453690814502),(869,3449203),(873,36272091640008665385680948),(875,136355079839911),(878,132504104575136),(879,14765711561),(880,15369715807),(882,175930249584696),(883,1288077325875011610),(885,1950129011758170168),(886,414381198463459350),(890,579421831963953893248936583263),(891,1414199008578387997),(892,25569525854),(893,28186771550),(894,62480003920856322745138433435445420054),(895,38689869442725882091987023),(896,113813212414112),(897,4949472500775224442290482588057747),(898,14497194187),(902,684627416971264024),(909,8634125661978016186537),(921,111838699131638170830815314),(922,1121528813870399686),(939,157783945527322),(940,75264561490556619406639264),(956,1121528813937426601),(957,2170465440988832225689917827907618),(958,819735405792378934),(960,1121515066820534441),(961,131955757547615),(963,927821796849270862),(964,1035941169831927838),(965,8486466157489234174016),(966,981864992377716826),(969,544751652661609759083395711116),(971,12765709898993713274909),(973,9187568539678377894089),(975,869298644012335265),(977,576512433376804890),(979,98967590600828),(982,13892149319),(983,94568470143117),(984,1121523865262686420),(985,13355929156955451023407),(986,4361027586369179789662458217226332),(987,1121529912375042229),(988,1121529363692978356),(989,9187568547375093317812),(990,131953543487662),(991,4243161012903637934105),(994,190770569273370),(1024,3948017612972643049498),(1028,70374851338262),(1051,94909642520376993504280605),(1092,1094495120471548102),(1093,120408805597319),(1094,72544183234974735615254558),(1095,3383583),(1096,2629919),(1097,136902151168153),(1098,2941231),(1099,126458467762271),(1100,11437373169657520209951),(1101,95668988403846),(1102,2941215),(1103,3449209),(1104,10551947485558790660121),(1105,118761685901447),(1106,1094503917571219657),(1107,3383599),(1108,13872496542763753201752),(1109,27717009502),(1110,3088695),(1112,4722911482202540408888),(1113,316949223900487379383126261798),(1115,3383611),(1116,3481959),(1117,869290946961080477),(1119,4464634545523806421080),(1121,7708172398800220013494627191185437),(1123,127008023109834),(1124,126457662455903),(1125,175928236318776),(1126,113813078196363),(1127,68916594069877852527411339),(1128,113813010735243),(1129,3547423),(1130,1360143716006092842),(1131,1914089222441615402),(1132,28723642462),(1134,13892698183),(1135,166033168457775),(1136,101167351095319),(1137,128657222615135),(1138,20267753519),(1139,166041960693790),(1140,13758627997),(1142,1441222257891876920),(1143,5030636817228811678250038853361756),(1146,131955220676703),(1147,37783396483988588098945080),(1148,101717040849042),(1149,2629947),(1150,14765531289),(1151,1121523864993988761),(1152,136904768422041),(1153,13490192537),(1154,5030636813903564171046773532123228),(1155,2535588437306175303799484397092946),(1157,1085473625350676640),(1158,3449143),(1159,3121473),(1160,1053962167894007839),(1161,14631485535),(1162,1035947225669820618),(1163,3383643),(1164,2842939),(1165,3416379),(1166,2580767),(1167,106115489857593),(1168,80273610948732),(1169,864771402066083904),(1170,869295895233167516),(1171,14631419999),(1172,1040432131049119914),(1173,8892371081157080899754),(1174,3481903),(1176,14362984543),(1177,19260629034),(1179,28714386562823242708623382),(1180,2810167),(1181,1292563883072208918),(1182,3449175),(1183,2810143),(1184,396364600662286361),(1185,3088727),(1186,1089971726882881671),(1187,1292596318665228310),(1188,563009333223759928),(1189,14630748255),(1190,29058523174),(1191,23018725414),(1192,131956025983071),(1194,1040432131183337622),(1195,3416445),(1196,3514655),(1197,1121530459983323305),(1198,1121529913448792245),(1199,16711983319),(1200,869293696008290350),(1201,28413003779752411055472662),(1202,1747451636638908482),(1204,14430003350),(1205,1085473625686343855),(1206,4612231017210325770269),(1207,2213857014314992615446),(1208,3416411),(1209,27506309415048039130251290),(1210,34760011924706101771681818),(1211,8658034718),(1213,136352327803005),(1214,1121524408642306150),(1215,127008023109774),(1216,238046348001302),(1217,1116990023025008686),(1218,869292043183980590),(1219,136352327802993),(1220,355825057190371354),(1222,7969961814927749578899),(1223,1085473624679514269),(1224,131951596937240),(1226,113812742455430),(1227,1035945575462789254),(1228,15369683039),(1229,8412670174545434951840),(1230,133054732320863),(1231,972895730904776839),(1232,103367400792108542938767439),(1233,1044962120432017583),(1234,14362894431),(1235,1040432130981970062),(1236,8929260079443331440723),(1237,10469515325),(1238,70375052943420),(1239,68725785501725),(1240,1089956879381569597),(1241,1058451471387484224),(1242,38689574254288856049901597),(1243,15503745190),(1244,128656685744223),(1245,132502896615590),(1246,136354072559711),(1247,13208413754460270542886),(1248,136353267253343),(1249,136353804124255),(1250,1053905541636317214),(1251,1089999759597133854),(1252,132506722082989),(1253,16443138194),(1254,869295345141883022),(1255,126454307012635),(1257,70375052664854),(1258,16711983288),(1259,132505715417264),(1260,3481969),(1261,1085494518286459078),(1262,3383659),(1264,16174678121),(1265,11585118287070046167066),(1266,1116994424628682904),(1268,3383667),(1269,16174678125),(1270,1089990971021189321),(1271,132503567728809),(1272,864792845160399020),(1273,118761685803158),(1274,1695939),(1276,4612208486566060326968),(1277,8486484158686758821927),(1279,103916265373852),(1280,4722911475605470642232),(1281,130307833036972),(1282,113809588076679),(1284,316950433453554850310979813432),(1285,68725584175135),(1286,133055537627231),(1287,4722659249834531635226),(1288,3800277004654618165270),(1289,247607957162471252242194317318),(1290,2028404384168011861222355995082762),(1291,3416435),(1294,173175161962518),(1296,1121528813870129327),(1297,73148498521304711321272466),(1298,13651153631026661179442),(1299,4685796227187843842207020426387478),(1300,128654740119690),(1301,59380809154607),(1302,4243215040703856238634),(1303,21475860545),(1304,72846340947973834312057026),(1305,1116976274834137143),(1306,68723839156250),(1307,7121271973751182164124),(1309,1085473625417785500),(1310,1117021362126258219),(1311,104576695564619044209549341),(1314,75264524470952838343073969),(1315,3121467),(1317,864757652734271518),(1318,1666395090623021111),(1319,118211393175753),(1320,9150670557827942875336),(1321,2066283061724846440470),(1322,4464359791307088150553),(1325,103915594293390),(1326,968387731553378443),(1327,1414193508939915290),(1328,75264524651099022461124785),(1330,3416427),(1332,1121521664561250461),(1333,132506990731465),(1336,576517383460937775),(1338,14020088508102268911676),(1339,129205501902912),(1340,16711868576),(1342,1116998270905163831),(1344,864776898751234109),(1345,1026940026482163906),(1346,106115020226720),(1348,1121529363693240532),(1349,118211393167510),(1350,1310813),(1351,1026938926433665174),(1353,1040449725315760270),(1354,1121502422705299632),(1356,1026942225236975816),(1357,8412710711340798935190),(1360,2066283060076317294614),(1361,1121521666105114818),(1363,131956025802831),(1364,9187568547375831777492),(1365,1117010369090683032),(1367,106115221528736),(1368,32988503293978),(1369,94908720584020615515045938),(1370,119861331779735),(1371,1441222253865271325),(1372,977398780709625990),(1373,1094495120471548054),(1374,10551960978765486702617),(1375,129207314800838),(1376,75264635255000071962632344),(1378,8892199938323725557814),(1380,2842911),(1381,4612231017210527285304),(1382,4722789871818260496410),(1383,4722848418613416312911),(1384,157783945461786),(1385,3210003707894929006617),(1386,136903627784342),(1387,3468240117676453912598),(1388,11806618837439822102558),(1389,1085497268139204777),(1390,13356005721448725102666),(1391,136905372786864),(1392,157236269932566),(1393,113261912399926),(1394,226507516026905),(1395,3948017612972643049501),(1396,1085496168627863773),(1397,74960116007462272821067806),(1399,1288081172555079702),(1400,1040449725517127830),(1401,113812742455463),(1402,1544765462205054998),(1403,1950109220213071898),(1404,2089335797133173826439968242941962),(1405,3247018808627060531226),(1406,1085494518957400233),(1407,1035925232752582790),(1409,27918336094),(1411,4722929496601989464156),(1412,4722929492202868973624),(1413,16443441365),(1414,23287824478),(1416,576512432705716250),(1417,4722789852024635015190),(1418,38690090763120168722120729),(1419,8929264583050610270409),(1421,4722929492203003412509),(1422,118761685926023),(1423,13893189767),(1424,1121530462130856089),(1425,106115490029721),(1426,1802329),(1427,69521204589670402503540930),(1429,75264635363109006095343816),(1430,16711909591),(1431,1035948325181448397),(1432,8486331036855090659496),(1433,1116992773347090489),(1434,132505983885488),(1435,15906570445),(1437,824256049930616982),(1440,1040455771153162409),(1441,1121523315976364201),(1442,70126220951341723301773506),(1443,1040455772629491847),(1444,1121530463808970968),(1445,1121529912375124149),(1446,7158129430351393734795),(1447,175930450911261),(1448,1058472370632253645),(1449,581901340111435754874072531138),(1450,1080992019110232231),(1451,134706416484541),(1452,1558296054712582175),(1453,8560329705972183711912),(1454,70375052943416),(1455,86446682568575984750870622),(1456,75264118741673954950840514),(1457,12322906978081263181894),(1459,576512433376870426),(1460,16711909589),(1461,1310809),(1462,1745056),(1463,1040450275608510671),(1464,136905372827879),(1466,1089971726278901906),(1467,1121530462130938039),(1468,8892326051758548132001),(1470,8486466158039729242251),(1471,14020102025498287898653),(1472,3468240117676453912601),(1474,9187564032778806100141),(1475,9187573050424830730423),(1476,8458074324795364707299697092952090),(1477,10551947485560401289245),(1478,391843957598208031),(1479,2535600816102142132265419658395682),(1480,113813010899083),(1481,8634116677871190270156),(1482,1053962173465329862),(1483,579425459663930110101102878920),(1484,132506856521932),(1485,1044962122311327951),(1486,123623216985055448724135946),(1487,4722929499349828771865),(1489,1121523315976626377),(1490,132506856513737),(1491,316950432973898964300431220765),(1493,1026942224498704541),(1494,9187573055923462799573),(1495,72542670448849852262834336),(1496,1026939475719635101),(1498,1666466567536140370),(1499,132506923172013),(1500,100067437764751),(1501,544983389170819097),(1502,1085463729074946190),(1503,31133086873890274500886550),(1504,1053938531213361290),(1507,118761684885527),(1509,8855306451275415355552),(1510,106115221422141),(1512,8892375605650314936463),(1513,4612231017759880257561),(1514,70126220951343373106135234),(1515,8389378113),(1516,1121502421899804825),(1518,118211594018951),(1519,114852565094406983399596124),(1520,8929206035155875692742),(1521,16174129257),(1522,1666456664482406450),(1523,9187568547375831818456),(1527,9150666051479267508390),(1528,157236001693727),(1529,1040450275608019079),(1532,75264561580636860640370904),(1533,14765531293),(1535,29922832695026112912244742),(1536,132506923630797),(1537,9187568538578664751284),(1538,132506923311277),(1541,1121523865061089449),(1542,4722888963654916227154),(1543,1121523315305275561),(1544,1769565),(1545,1040451924875927757),(1546,1053939081573400742),(1547,616567288431679170618536394952),(1548,136903627743435),(1549,75264524660127665212825794),(1550,129206509420683),(1552,1121515068766748853),(1553,132506923172011),(1554,9187564044322335940742),(1556,8929206035155875651785),(1557,14020088512500852293692),(1558,1878064824006098994),(1559,111229698818212721727512684),(1560,111230362982074064168689772),(1561,1121502422705299616),(1562,1026942225639629000),(1563,8855486620551492485288),(1565,1094493471136735379),(1566,132506856521931),(1567,977399330801049802),(1569,1094493471136465043),(1570,616567893005251421379734683830),(1571,1288079527045947423),(1572,1053962174002225353),(1573,132506990420141),(1574,1085497268072095913),(1575,133606837706953),(1577,132506856292457),(1580,1040455772629557383),(1583,1121523315305423046),(1585,1085489020795371696),(1586,106115020071065),(1587,12618090910408166268950),(1588,563001634830303274),(1589,8966090515553747280019),(1591,1049465169229701254),(1592,74962293182703810289180872),(1593,29058523178),(1594,11585118287072999104541),(1595,157236269932573),(1596,932356185218171014),(1598,37783101309053560886108186),(1602,1666395641519816759),(1603,7969961822627082592394),(1604,1396179110161997846),(1605,132506990272685),(1606,468430990793433135),(1608,873796744135131270),(1609,114852675792886373519163437),(1612,1040432681274695830),(1613,4624869764775942602002249773301894),(1614,4125806661722910743014263376384913609589063714),(1616,58827899027503),(1617,1040450824827379878),(1618,1040455773166624934),(1621,13651113095329869389879),(1623,15369437304),(1624,1396179110161997862),(1625,125908511481958),(1627,1657391190910009447),(1628,128107534688406),(1629,73148498413213370851410063),(1630,127008760782983),(1631,9150404801458388541468),(1633,1121528813870399654),(1634,1414199006162493482),(1635,16711418009),(1636,4132521078658400092226),(1637,1053963823470960778),(1639,114852675792886373922201660),(1640,1035947225669755014),(1641,13651113095330943262770),(1642,136905372827849),(1643,13825851438),(1645,113260167282715),(1646,131951865233435),(1647,131950053392449),(1649,1089970077414260850),(1652,8412526042313250930856),(1654,98967590600734),(1655,16107814942),(1656,864790096045736000),(1657,113262583488576),(1658,8043645166094993940544),(1659,132502963724459),(1660,1094503917571063974),(1662,101716571013289),(1663,788225053686874250),(1664,136355549659256),(1665,9150634525731381903510),(1666,968374537145409671),(1667,8744783630964809621698),(1668,1040432681274704047),(1669,8486466157486550253656),(1670,8486321992267675230262),(1671,15369617521),(1672,121510666248348),(1673,119860257620124),(1674,1121502421899878560),(1675,1053911039865626654),(1677,7969961829223346929810),(1678,1040445325188653191),(1679,1040455770549117063),(1680,96768768532615),(1681,1085466478122491934),(1682,1062978720112394410),(1683,9187577558973266985127),(1684,1121514518809747640),(1686,1121528814205984944),(1687,136905372336297),(1688,132506721837225),(1689,12765628834750780792858),(1690,62569069330520607659778214),(1691,569517103203367482803981312025),(1692,4908912642396202648349303235002568),(1693,131957033476281),(1694,1630362445917470767),(1695,16106774558),(1696,8597218682273772396691),(1697,247613398103490327562007363609),(1698,4746653366473757432138642799214726),(1699,1121502422369714342),(1700,118761685573767),(1702,132503836164269),(1703,1121523865061171383),(1704,1121529363693338840),(1705,1103483076057931942),(1706,6752183951195412414550),(1709,70428415467721786926940354),(1710,72846193198358316763701416),(1711,96768768655499),(1712,1089972277175812262),(1713,1085471426126151836),(1715,1026932878246936729),(1716,1085473625149415454),(1717,1121502422503882782),(1718,15771516958),(1719,8597218683924583137414),(1720,136902151209113),(1721,128106460790951),(1722,14698152093),(1723,1026938926232256672),(1724,14630510679),(1725,157235464626202),(1726,19193880607),(1728,1067481766359851174),(1729,7651147806),(1730,869298094457921712),(1731,1085496714625147046),(1733,75264635309051514633855159),(1734,8670942605975945265308),(1735,64684320575458384507191430),(1736,129207113425052),(1737,74962293200719305290121384),(1738,4929100957977402469016370397888576),(1739,73148498417721920294600872),(1741,16175112368),(1742,1035941172315086919),(1743,1099011914909237331),(1744,1085496164869333158),(1745,101167351849095),(1746,75264635363083714307678375),(1747,75264635363083714307678358),(1748,16242204843),(1749,1089999768255258822),(1750,684613671666475032),(1751,1121530463808970936),(1752,1121523863249158325),(1753,113811198763143),(1756,8412584591307564245134),(1758,1116991675178483832),(1760,16309338339),(1762,1089988765688963158),(1763,132506856521869),(1764,74962292980016535538368664),(1765,819740354534367366),(1766,1058442681200779430),(1767,14698610891),(1769,1035937327380496551),(1770,132505916743856),(1771,931003755957232779328836501560),(1772,8412710712440646025373),(1775,9150675030637351862389),(1776,133054732320881),(1777,38884584370724776037883720257508655238),(1778,124806650757288),(1779,74962256293718160435437736),(1780,1026919682631073959),(1781,68915929865476964466614406),(1782,8412526040113757872262),(1784,9150566931049000927325),(1785,1288135052383223863),(1786,1121502422705234089),(1787,5050926655077383331691285249196232),(1789,113643749955257346237980728),(1790,8006783227888810475654),(1791,702630267588403230),(1793,103367622207080622914215958),(1794,1121515614361501830),(1795,132504909906093),(1796,284758551638698843234070356047),(1797,968375087236792467),(1798,1040432681274720431),(1800,4612231017210527318076),(1803,1288077324264382489),(1805,16308322334),(1806,106115221553305),(1807,106114684625049),(1808,9187577554575019221164),(1809,121506236194840),(1810,1121521114201645228),(1811,119856968753176),(1813,810742502202212376),(1814,1053941280395296874),(1815,1026919682631098536),(1816,927840490828922958),(1817,8486430115490425069607),(1818,468430992672415782),(1819,29059014703),(1820,28522143791),(1821,1360145918250639407),(1822,828762948898177171),(1823,119857236664347),(1824,1288149350665142303),(1825,75264524642109965081100456),(1826,3948017612972643049494),(1828,96768767647783),(1829,963853886832238615),(1831,1085495068310642873),(1832,8633868956249298886791),(1833,10469728283),(1835,579425458335593382413841268903),(1836,963870386016215063),(1837,50030933524511),(1839,1035926881885814886),(1840,11437499296285676986415),(1841,8486331036854822174771),(1844,233104854622302),(1845,10551960978765486727193),(1846,174245343079428345645620005572100512563231),(1848,66526762246199),(1849,972895731106341011),(1850,29058883615),(1851,127558851551271),(1852,828762948831068275),(1853,963870386016665623),(1855,75264524660127665212637368),(1856,136905573728409),(1858,175930249584700),(1861,132506923163821),(1862,14698422429),(1864,136905372786797),(1865,21140037663),(1868,136905573802137),(1869,96768768688167),(1870,106115490054301),(1871,106115489833017),(1873,1085473625216540847),(1874,8892366571509669748870),(1875,1049465169229701263),(1877,1292596319000911898),(1878,932341891634348167),(1879,9187568552323835527384),(1880,8744783633163631526082),(1885,75264561576132708304052391),(1887,55617339787114704177430559),(1889,103916131229862),(1891,1540282755446235158),(1892,1121528813870096557),(1893,864761503508070422),(1894,932341341542989959),(1895,190771374579741),(1896,104576695600647841765384221),(1898,83568722632727),(1899,235851351318557),(1900,188572083085343),(1901,136905372827817),(1902,7158165463545855164550),(1903,131955221332032),(1904,6936682921528617173085),(1905,8855419025868774957083),(1906,576512435457089558),(1907,981897978934050843),(1909,1121528813870317752),(1910,8043744286519219970071),(1911,15571148995),(1913,43435205845018),(1914,423364206314905626),(1915,4722884448507866308634),(1916,1121529912375050421),(1917,1121529912375025817),(1918,13208332681419566997542),(1919,126456924520550),(1920,75264044819568778020069511),(1921,8855491110951476633678),(1922,1080962878159519856),(1923,72539681625894415052931112),(1924,9187573055923462537397),(1925,1026919682966642856),(1926,108203104088588605979025455),(1927,1288158150919012446),(1930,11585672299650516713519),(1931,1360215744151404591),(1932,19194151003),(1933,4612167953620597465117),(1935,157235464626205),(1936,16107815036),(1937,981883686357368922),(1941,157244793782396),(1944,1089975026022015142),(1946,6789212565475876470904),(1948,3800425643785433899033),(1949,188572351324182),(1951,914281307998248982),(1952,19194921084),(1953,1085495066498629805),(1954,119855089180699),(1955,1121528811319910573),(1965,128651182333995),(1968,1040450275608486038),(1970,38690090848697360352739384),(1971,69520355917831526730317998),(1973,132506654875817),(1974,72846414748459278966317232),(1977,119310837670039),(1978,1121529913448792243),(1979,616566986015761329822298022071),(1981,9187564043225643098295),(1982,981870489264439327),(1983,1117010368755138712),(1984,75264672256576809529155758),(1987,132504104665261),(1988,1067478468093370536),(1991,10552519480648845746198),(1992,940905157625709675219761201176),(1993,38690238436166247341867100),(1995,66196326490279354777616518),(1997,940906973449409311594649436220),(1998,1562817796281614365),(2000,896339318646771018263444185116),(2001,6369256037378108842663420508594223),(2003,355810211635912726),(2009,85770229211163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400692 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124081844f187d 0x95c13487088207 0x11ec3ad83e904ba 0x13745e84119805e) (w 0x30ba0afc02f039e 0x25bc318814913b2 0x3bc39782b714be 0x534229867301ae)) (q (w 0x11ec3ad81f70b6e 0x3be2888b1f005e 0x276411d8149185d 0xfcc33f867b0c4e) (w 0xc4428880ef0736 0x57c48a83890f06 0x3c4217838d1daa 0x1dcc0fb81191386))) (q (q (w 0x3d4471847b0eb6 0x122408181071332 0x1274024802f0b6e 0x114a024c40b0b42) (w 0x12424140ef80da 0x40e2ec810e8093 0xbc3ad847b0f9d 0x57e23d8772829b)) (q (w 0x41c23d81190ee5 0x15840af4119805e 0x14d20afc0f51b8a 0x25fc5c983751772) (w 0x1f420ddc8c7194a 0x73e017875b08ee 0x6ec44b81f719a5 0x9742c186d913d2)))) (q (q (q (w 0x120c205841d1c4e 0x249c489802f0b6e 0x28344de8561039e 0xc2624e80490d8e) (w 0x14442b085d51151 0x283444b895109a6 0x244c1848099164a 0x12436389bd124e)) (q (w 0xd4c5414309893a 0x1474541438385ea 0x231c1c48a5105e6 0xed624184190706) (w 0xd7c1c188a303f1 0xf9e04c88c705f2 0x5c408f804b02c1 0x22a437186431196))) (q (q (w 0xe3402785210912 0x2a0c4df81530bda 0x9741f183110d3a 0x389c58f83890db2) (w 0x102c20e83831152 0x249c0e786e11226 0xf9c44b849b0906 0x249c48983b512a2)) (q (w 0x28344de85610dc2 0x12e024894b0612 0x97412b82691c4d 0x31c05a4161839e) (w 0x244c596804a84d3 0x2c1f140498092 0xc262cf80488097 0x123411c861f09f1))))) (q (q (q (q (w 0x3b5473d43e38292 0x5c40f1899487d3 0x155c5ee85350876 0xc9c0dd897f06ea) (w 0x124493802f118e 0x1b840258a830816 0x26f420e8e2704ba 0xc240e78913165a)) (q (w 0x8d41148fa28377 0x79c16d82dd0b06 0x14dc48d889f121a 0x21c268860d0c1e) (w 0x64400688b311aa 0x16dc2f6805302a6 0x974209840b0d8e 0x73c489841d1c4e))) (q (q (w 0x225c4de8357023e 0x21e48989270652 0x16cc04a84390ecd 0x22dc4ab8937053e) (w 0x157431c863b03de 0x2f4c156855f05a2 0x148c1c6808702e2 0xe2c18883f90a1e)) (q (w 0x6ec35d863f14a2 0x106420589270b6e 0x974370804b1506 0x2cb44de841d1c4e) (w 0x252c24481cf1226 0x1bf2043c3090092 0x1ac40478627113e 0x155c56e8af10d6a)))) (q (q (q (w 0xc9c049833f091a 0x6ee20585b7118e 0x6ec114c8f7112d 0x249c4a5808712a2) (w 0x97420586c70092 0x2cb44de841d1c4e 0x21e18481cf1226 0x231c5c9835503f1)) (q (w 0x21e04384828377 0x126043859d0091 0x228c463835f03f1 0x144448388c8810f) (w 0x23d41cd855f09c6 0xc1c69485950b32 0x115424582c71382 0x92c192899d0092))) (q (q (w 0x8e40aa8580858f 0x1bcc3778627113e 0x23d42038bdf011e 0x11542db8ba50646) (w 0x15844dc80a30092 0x356c5cc40a3864a 0x11a409986c11506 0x1b646eb41558092)) (q (w 0x5541cd854513d2 0x11542db87b511ea 0x124192856108d2 0xc3c05189b91192) (w 0x4cc3608a8308ce 0xfaa051c04908d2 0x28c4e08aa909c6 0x26e4163849d133a)))))) (q (q (q (q (q (w 0x1b045418467061e 0x168402484690266 0x2a0c179899a8147 0x119c23484810832) (w 0x174c1d34133895a 0x119c23484ad0266 0x5405a896882ab 0x2152163ca830016)) (q (w 0xc3a184c859120a 0x106c20c8865103a 0x231c1ad849c864b 0x23bc16343298132) (w 0x1242348455005e 0xca42d0841d0836 0x124051841b0266 0xb1e19384488267))) (q (q (w 0xe9c42e82110611 0x5542e982c70b42 0x4cc233846908aa 0x28e2cf80490146) (w 0x144465182d90f05 0x255c11c85ad0292 0x160c37186db0c4e 0xfa455f825d11c6)) (q (w 0x120432383371c46 0x115401785b70816 0xc3c49880f5029a 0x12423384691332) (w 0x122a099c0a3134a 0x57c09980f50232 0x113461b40f58146 0x2aa4271830709da)))) (q (q (q (w 0xc3c07a89c31546 0x1244cc846708d2 0x28e0518931134a 0x28a07ac31f18bd) (w 0xdcc5c940a38b3e 0x12434f8119918e 0x28c37089271226 0x2643da88968267)) (q (w 0x1b1c24e813312a2 0x252c50689bd08aa 0x28c0248913124e 0xddc4638a508133) (w 0x189c644414d86e6 0x143c2d686f302ab 0x2a6c0b08a51011e 0x2a0c1e78b6d010e))) (q (q (w 0x11542db814d061e 0x252c2b081cf1226 0x26f402486e10096 0x1d9a0a6c0a3124e) (w 0x8dc15180951ca6 0x1b8c12e86270bb6 0x102c20e88a91c46 0x28c0e789130092)) (q (w 0x8dc5e38a2482bf 0x1b8c36c862713d2 0x57c24581610b02 0x11bc692818703ee) (w 0x244c2db837306ee 0x1244a58561039e 0x28c4a8889709a6 0x16040aa86e282bf))))) (q (q (q (q (w 0x73c2db8b6d02c2 0xf3c54d808f0146 0x225c269815f061e 0x12c4a5856107ce) (w 0x25444de80490dc2 0x249c4f68099029a 0x2660518a0d1226 0x388c463825d0451)) (q (w 0x249c205841d186a 0x1b1c48989bd039e 0x1b844a5813312a2 0x5c20a6c0a30092) (w 0x58436386f50d86 0x16dc50441558146 0x378c648855c82bf 0x55452e83b70776))) (q (q (w 0x57c2af86bb005e 0x6ec44b84d302c2 0x144448989270132 0x252c09989510d8e) (w 0x115405189bd0096 0x249c0a688a30092 0x53424580a31226 0x28c49389131892)) (q (w 0x4cc2ce80988267 0x73c0a98e348133 0xa1404241338146 0x4c0f181230152) (w 0x297429383b70a6a 0x124245802f1376 0x228c02586e11762 0x244c04c841b124e)))) (q (q (q (w 0x4cc042c5ed0146 0x225c506848f09d2 0x2f9c63784d10d8e 0x228c0dd80490dc2) (w 0x249c02580990836 0x4ce01780a31226 0x1b840998df70c59 0x106c45181bb0092)) (q (w 0x244c493804b0132 0x323404241338146 0x73c1b983890622 0x31bc26884e9112e) (w 0x6ec02486e115d2 0x12c04c841b1146 0xbc0518913124e 0xecc1ed8c44810b))) (q (q (w 0x26420d8049005e 0x73a0a6c0a31226 0x28da0aac0a311be 0x166461b813b03be) (w 0xd24087847e82bf 0x12845ff85d10062 0x6940c384fb09fa 0x4940a7815703e2)) (q (w 0x8dc0b7801303a2 0x92c14482dd0472 0x23c054812302be 0xedc02d83bb080a) (w 0x27740aa85ed009e 0x1ba430a88d30c4e 0x157c2ba85ad0de6 0xe344a8862d0a22))))))) (q (q (q (q (q (q (w 0x5341878373010a 0x6ec44b86bb0266 0x115401785b71146 0x249c1bf81cf1af2) (w 0x26420d8bb10916 0x1b84025894b1226 0xc605186c70092 0xddc286856d033d)) (q (w 0x15e4187814106e6 0x226c286405b87b6 0x2161b98377071a 0x100404783110c45) (w 0x21418783cf080a 0x17b402d85950496 0x126c44b88a3039e 0x13444938031010e))) (q (q (w 0x244c04c841b17ce 0x12405186e10096 0xddc0668534810b 0x78c6c3410f86e6) (w 0x10142ca80c70246 0x43c18783cf07b6 0xbc5f38c6f010a 0x1b845d880490916)) (q (w 0xc4451804b010e 0x244c04c841b124e 0x216018859d0146 0x18b41ed859d182d) (w 0x1240188087010a 0x106c02586e1124e 0xc604c80a31226 0x2d2025c11d1a21)))) (q (q (q (w 0x2a2c02580859146 0x122c0188c2918d6 0x106c4938049005e 0xbe05189130132) (w 0xd8a018cae30fb1 0xac2e44049800a 0x26615e8a748097 0x1644125855f13f1)) (q (w 0x1fc6a140a38b32 0x2d5c560407f818a 0x4ce26e8bd4821f 0x1374264817b1a5d) (w 0xecc5b0414d9c86 0x15720aac41b175a 0x27fa0afc3cf07b6 0x58617382e513ca))) (q (q (w 0x5c642e8815061d 0x1f1a0ddc5bb159d 0x31f43ec41cf94fa 0x7c63ef87d70e6e) (w 0x8a62e085bb1101 0x21ec4198d3310a5 0xb667d98852858f 0x1f943fc85bb1369)) (q (w 0x1fdc3f487390fe2 0x16fc1684309805e 0x22dc3448639058e 0x212a194c2a10c66) (w 0x2bdc34543559f36 0xd6e12e872486af 0x25c4163844306a9 0x321a1aac02f12ae))))) (q (q (q (q (w 0x16ec2c0435f9ae6 0x17c448d889f1e2a 0x30c2af8f8f0bde 0xccc25f8c910aba) (w 0x34442ce802707fe 0xe2e017808f09a2 0x11c42678b3714a1 0x344420083cf0aae)) (q (w 0xd6c3eb43a7895a 0x3d6c0c88a3d0716 0x335c0618e3f1dea 0x15742bd81390152) (w 0xccc25f815f07fe 0x16742568ae91a22 0xe9c01780271922 0x16742568ae906be))) (q (q (w 0x24840dd869686b7 0x2fcc3c3878d002e 0xf3c2388b3714a2 0x1154202839b0776) (w 0x6ee2568d110b3a 0x9c1ad80551781 0x2ba41af83a70376 0x1d720ddc59d095a)) (q (w 0x256431c8e410dca 0xbc2b78613114e 0xd6c488877686b7 0x48c780805486b7) (w 0xd6c0828bc103ba 0x14d42ca824b05ba 0x11c45938b370a9e 0x6ec0aa85cd09d2)))) (q (q (q (w 0x16742568ae906be 0x3df20aac02f1a22 0x5546778d010452 0xbc57541bb805e) (w 0x8c00f840686b7 0x35f4425438b80aa 0x28d431c8191111e 0x223471f85bf05a6)) (q (w 0x28c1af8bc119ae 0x171458640a39356 0x28c44082d9058e 0x16f45d340a3805e) (w 0x1f943fc83a78a22 0x1fcc39c87e90fe2 0x34cc3a543b7805e 0xa8415b873f0e86))) (q (q (w 0x3e3c2f7891b12e2 0x1dc21f3c02f1c7e 0x1d8c3b7872f074e 0xf9a1d3c02f0ece) (w 0x10140ea808f030e 0x4b42cc83bb05ba 0x16745e08d4906be 0x1d2c50986f6825b)) (q (w 0x63c77988571096 0x23940a8814b0312 0x38fc0e28ef51e2e 0x17cc49685ef1236) (w 0x335c0f8802f1c82 0x16741d38e3f025a 0x167405183b71e42 0x4b621b8e408147)))))) (q (q (q (q (q (w 0x3d020f8c02f074e 0xd7e16c82c71592 0x5540dd838b0145 0x4b41ad40a388aa) (w 0x4b601789ab0b7e 0x14d40d681e30341 0xf3c2388b3706f2 0x55600681211a36)) (q (w 0xb6416385c31619 0x554184812d110e 0x556017859d08aa 0x101c0f18d731abd) (w 0x1409080b500ae 0x4b41af4057801a 0x11540aa80570612 0x15e2ce84ad15d2))) (q (q (w 0x153c20382690b29 0x16742e68b270666 0x16ec586412d895a 0x3444096805682ab) (w 0x15e051800d000a 0x25c41aa84430c69 0x17bc720412d805e 0x48468d839b025a)) (q (w 0x16741d38e3f001a 0x7c41db412d805e 0x167422a812d0343 0x15e05180571e42) (w 0x101c2ad86d70491 0x39143c640a3880a 0x2cc33980170f0e 0x156c0f54017811e)))) (q (q (q (w 0xf8400b84051aaa 0x34ca096cc3b0b3a 0x1dbc3ba8e5302aa 0xbc2ce87670ec6) (w 0x18e44d58e8482ab 0x42c42541bb911e 0x42e71f8cd70322 0xe7c278892b0245)) (q (w 0x17bc0c385e70216 0x2bc0aa8f8f07ce 0x4b42ce80a3011e 0x2ddc0444155805e) (w 0x2c9c199854f080e 0x167425680050b9a 0x20cc722885283d7 0x554047877710f6))) (q (q (w 0x12b457481eb0146 0x15c0968d110b3a 0x16f443f40a388aa 0x16740f8412d8b76) (w 0xbc096800282ab 0x2ddc2a8861683d7 0x5541db81eb170e 0x1154051835f0b3a)) (q (w 0x20b202bc0570b3a 0x4b437c80450b7a 0x15c2454045805e 0x45c1568aea80af) (w 0x25ec30088d31d96 0x2eac65c84e7011e 0x167408f84ad15d2 0x28e245802f00ae))))) (q (q (q (q (w 0x2ba465c808f0dd9 0x20cc4298bab0686 0x28c434877710f6 0x28e02b859d08aa) (w 0x211c4138e4510b1 0x7c601789d282ab 0x24b42b74269825a 0x335c08b83098be6)) (q (w 0x15d4147817d06ab 0xc8c19c85990b22 0xd520bec02f0b3a 0x146a4801f1782) (w 0xeec2ab80b51746 0x2eac134817d0802 0x47422a808f02aa 0x28c02b811f19de))) (q (q (w 0x1c820bec02f0b3a 0xb42134c7d3012a 0x4b415680311466 0x142407687e88063) (w 0x236432186890062 0xc6017812d0c02 0x8442c883391755 0x101c1cd854f0062)) (q (w 0x474677817d080a 0x28c02b859d023e 0x1d8c567876e8063 0x3b4221417d8ece) (w 0xc4245428f805e 0xa3a018c0a31e42 0x5f2051cae11592 0x23c4bd839b03e2)))) (q (q (q (w 0xce465c84e70802 0x47c2568ae91756 0xe6c051417d88aa 0x1ddc4298401011e) (w 0x5f45d583391972 0x115424584ad15d2 0x2ec4687817082fb 0x1c64133894886ab)) (q (w 0xd6e78188310fca 0x21e443a82ad04c9 0x18e43ca88570fe2 0x223c177834312ae) (w 0x2b8405186ed0bde 0xe6c3e2828e86bf 0x3b41af808f080a 0x3afa1adc35b154e))) (q (q (w 0x16f415689490496 0x3c0c41688250fca 0xd0c31c861a86bf 0x92c57086ed111e) (w 0xde62028d29011e 0x28c2c8808f1971 0x16741bc839b0a9e 0xd541ad835f154e)) (q (w 0x115408f811d19de 0x5f4018846f08da 0x3c84245859d00ae 0xc602b859d02fa) (w 0x43202bc02f11b1 0x255c27b417d8586 0x23b431c863b122e 0x2eac1338ee70652)))))))) (q (q (q (q (q (q (q (w 0xab42df88310e32 0x1f9420d841d0832 0x20ac4198827104a 0x2f5a194c02f08aa) (w 0x35ec3ae4355805e 0xb4a1adce53145e 0x1fe444382ab0b86 0x190c469835b0ea6)) (q (w 0xd6e7298d330d16 0x38fc0ddc1bb1af5 0xd7e3b388530fd2 0x1dbc43d81bb0fe1) (w 0x2eac1af8e5306b6 0x115420d8419095a 0x6ee2ce80310652 0x2c221adc90f11d9))) (q (q (w 0x1fb4390851104ce 0x11bc5d58171064a 0xf5422a897b0342 0x5c620c841d0836) (w 0xb6416886811a65 0x2eac4c389ab04ce 0x22043fc88870e5a 0x106c22a817110d2)) (q (w 0x2dfa0b8c419083a 0x1444133874306b6 0x214438e8bab12f6 0x211c429884d0fd2) (w 0x107420d845502e2 0x25ec5cf41718832 0x21ec3f888790e4a 0xc420d841d02e2)))) (q (q (q (w 0xc4194802f0b3a 0x2c320b8c1bb0b3a 0x11441941a1805e 0x68609681a0808b) (w 0x21343a185111635 0x42a0ddc02f025a 0x38fc2f78ef50bce 0x13c466b80c31c82)) (q (w 0x318c5d581e703c6 0x106c20c84ad15d2 0xbc0b880310b3a 0x68469981ba8187) (w 0x1f7a085c3a71c7e 0x391411480950006 0x214c443872d0eee 0x3b92085c02f0216))) (q (q (w 0x4b40f587d7012a 0x1dbc43d884b0e4a 0x11601780450216 0x21a40aa81eb04d1) (w 0x10640228bab0ed6 0x30c22a841b083a 0xc60b880310b3a 0x5a022c25d144d)) (q (w 0x1a3a00bc0150022 0x1df412e80450812 0x10742dd8717002e 0xc94205808f0836) (w 0xbfc41085d312d2 0xbcc1808011002a 0xc417c800b05fa 0x5e01784550b3a))))) (q (q (q (q (w 0x38fc4f1891d1c81 0x15d45a44031805e 0x42e0f38d148187 0x7946b48d6b1df1) (w 0x5c612b86e482ab 0x8f20d0c1210915 0x84431641bb80de 0x16f42df87f2847b)) (q (w 0xb4668b877084d3 0x345217fc11f14d1 0x221a194c2890f02 0xa1c0bf42298452) (w 0xd6e1a18adc82ff 0xd7e41280a30ec5 0x12a409f84ab16b5 0xbc49d811286f3))) (q (q (w 0xe9e48e82a28717 0x1fe21dbc02f1359 0xeee4bd88870b86 0x1e5a1f3c2670e39) (w 0x4b411443eb9d9e 0x1f945b187f08453 0x16fc3f443f3805e 0x1e5c3b143fd90a6)) (q (w 0x3b8c34144318e7e 0x10ce01788750ee2 0x122a21bce731a35 0x59c2674439883a) (w 0x37642454167865a 0x9a466f87f8865b 0x10ee0178e7084d3 0x10fe1e783d5164d)))) (q (q (q (w 0x1902224cae710f1 0x113e04a844b805e 0x912228c02f1599 0x10fc69c446d956a) (w 0x1bda21fc017164e 0x2c5a0fdc1fb148e 0x4ba23bcbab1bb2 0x11ee1248d050162)) (q (w 0x92412581ef141d 0x44a124c1651932 0xbc08b4113805e 0xfbe01783ee822f) (w 0x111208ac02f0229 0xbc2214445805e 0x110601784408887 0xfda1fac02f07e9))) (q (q (w 0xbc1f843f7805e 0x111e017844687e3 0x18421c2c02f0709 0xbc10c447d805e) (w 0x11fe01789ae8433 0x2b2a242c02f15ad 0xbc57744bf805e 0x13560178b128997)) (q (w 0x22aa27ec02f1629 0xbc4584509805e 0x151601786008a43 0x2c0a2a4c02f0df5) (w 0xbc2dc4557805e 0x126601784988ab7 0x17d22bdc02f1621 0xbc5c445ad805e)))))) (q (q (q (q (q (w 0x16e601788c28b6f 0x31a2082c02f0209 0xbc35145c3805e 0x17660178c0c8bab) (w 0x22fa1f2c02f07c9 0xbc55e45dd805e 0x17b60178b068bbf 0x38422fac02f1c81)) (q (w 0xbc5b345ff805e 0x18460178e6a8c03 0x13da30bc02f1cd1 0xbc73644f7805e) (w 0x46e017811a8c37 0x3b2a30fc02f14e1 0xbc3d1462d805e 0x18d60178ec68c63))) (q (q (w 0x3bda320c02f1701 0xbc7874681805e 0x1a3e0178ef48d07 0x3e4a348c02f1ec9) (w 0xbc0e34697805e 0x1a760178f7c838f 0x2d7a34fc02f1f1d 0xbc23a46a3805e)) (q (w 0x1a9e0178a0088eb 0x2d72001c02f0005 0xbc08846c1805e 0x1b0e01789628223) (w 0x15a017c02f072d 0xdd45cb43979dae 0x1112363c535066a 0xcd4450833f1592)))) (q (q (q (w 0x1b6e06f88191082 0x23c370c9810d15 0xcfc60c8a8f088a 0x1bbe4dd8104888b) (w 0x1f6c141815319c6 0xc3c1ed8d8b0b2a 0x1a8425d814909d2 0x2f9c2688c770be2)) (q (w 0x1b6c22283890622 0x1d3c06f81210e52 0x16fc3fa87731756 0x175c427848b110a) (w 0x20645fc886f08aa 0x124c3ed46f190c2 0x1f040298153001a 0x5243788b3503c6))) (q (q (w 0x31dc2f886a10976 0x11141c4838d0622 0x1dcc06f86db1146 0x21bc09084d10e52) (w 0x11545fc848b17ce 0x175c4278bab0e9e 0x206444285bf0fea 0x197c551449390c2)) (q (w 0x206443084930836 0x197e4a087728927 0x1bc61ba83890622 0x1dcc3a7845f0db5) (w 0x2cbc427811f110a 0x10bc39486f116e2 0x2a8c244840b1082 0x2cb440c88610906))))) (q (q (q (q (w 0x16fc44244938926 0xc1a249c4930fea 0x1b0a249c4930856 0xb7473f46c3812e) (w 0x13742638537093a 0x25045df831110de 0x124c417881910c2 0x1dcc0908729012e)) (q (w 0x1b6e44285bf0fea 0x21841898eaf10dd 0x182c1d746f18816 0xe4c03282fb0ce2) (w 0x1b6c20686f107ee 0x217c31482b701ba 0x17bc48d85e7102e 0x25c08b85f1127a))) (q (q (w 0x124c41781210e52 0x22142df87f50ee6 0x182e2eb843e875f 0x106c596830717f2) (w 0x1b6e40c88611082 0x197a1d7c493075e 0x1ca45b8886f0626 0x102c551842f06ee)) (q (w 0x2064430848b0912 0xebc24986db105e 0x263c0be8ce2875f 0xebc3a7811f0216) (w 0x5f644285bf0fea 0x30821d7c4e907bd 0x1eec1d743df8506 0x124e09e84e90512)))) (q (q (q (w 0x121a32fc1531f4d 0x484145842f0eb2 0x1bc607382328db7 0x1d6a379c67d07e9) (w 0x71408b802f02a6 0xfc433f861511a6 0x39641f4875a8deb 0x21142df87e687d3)) (q (w 0x245425680f08df3 0x16fc3e346fb8836 0x2bd41f846fd8fbe 0x1c4c2df872c8eb3) (w 0x1bf43ac809b0f03 0x16fc3f747838df2 0x7bc559478590e6 0x1a2c04785db048a))) (q (q (w 0x117c15b87970146 0x9e408f87410eca 0x211408388350912 0x1e560ff8f348f0f) (w 0x1e54236c46d0ab9 0x9e42c984e91e8e 0x1a0a3cec59f0afa 0x27c08b8fa1106e)) (q (w 0x14d46d08d0b0a1e 0x1e8e2ce859f0d8e 0x1e8c0f282db0e05 0x350424484e9023e) (w 0x1ac17b89d50b26 0x1b1433f85db11a6 0xef41f483f10cf6 0x167435d879d0aba))))))) (q (q (q (q (q (q (w 0x167c3c3840b085e 0x393a035c41b0856 0x1ae03587038b1e 0x45c79585130d05) (w 0x25aa289c59d0b3e 0x1a0e0f18ea31aba 0x234c2ed8513020a 0x47c1f483f10cfe)) (q (w 0x27542c984e90912 0x102c3c3806b0e06 0x1e742cf842f0836 0x25ba035c59d0d76) (w 0x1cbc0a98e53056e 0x1a7c795875b0ece 0x1a0c04f8309005e 0x13a4244811f07d2))) (q (q (w 0x7bc38189d50b26 0x1e74035839b0aba 0x10ac217841b0d76 0x36ba017c59d0b3e) (w 0xbe01784dd1c9e 0x1ae39a82f30265 0x4ce43485bf0fd9 0x144e41085bf0fc5)) (q (w 0x1e0c33d829b11ad 0x15741cd83ef12e6 0x143c678821504e6 0x14dc29881b90302) (w 0x10bc205824b0b1e 0xe1214dc41b0df2 0xfd433d86838cc6 0x38dc333467b8136)))) (q (q (q (w 0x2e140ee809f07e6 0x1f1c23681ff0172 0xa6c2c984e90cf6 0x102c3f2878b0686) (w 0xff420d86f90856 0x10bc38981330a26 0xa6e35d85bf0fe2 0xe3c06cc02901b1)) (q (w 0x11b410181311b46 0x27c30a8e3a87e7 0xa41fa8ecd0cfe 0x7a2333c311132e) (w 0x1c02882050282 0x27c0c88a10840b 0x248c100801303ba 0x8163e381ef040a))) (q (q (w 0x234c33dcc470eb9 0x15741cd83f10cfe 0x26c333838f040a 0x13a42c783f30f8e) (w 0x1b1c5be8c3d1452 0x1aec3c2829b122a 0x106c37c842b0816 0x1c4c099851307fa)) (q (w 0x8162df87f1085e 0xe2418889410eb9 0x8e473b83f48537 0x1ad43588627127a) (w 0x1ac1a1848d09f2 0x1f1c04d829b0fca 0x143c2918cf104e6 0x14dc61e824b0302))))) (q (q (q (q (w 0x81426e8daf16e2 0x102c2df87130fe2 0x106c37c859d085e 0x144c551859f07fa) (w 0xf8c26642058266 0x42416c429b80d6 0xe6c1de897300ea 0xa6c35d8d9d0aba)) (q (w 0x87c13986fd0136 0x148c3d3821d042a 0x6042988dc70a1e 0x1be4205824b0b1e) (w 0x167443d88330686 0x342a03ac59f07fa 0x106c20580751b5e 0x1cb409985131546))) (q (q (w 0x7fc2364075885e 0x41472b8da08537 0x1bf404d82550c46 0x1e9c35d8d9d0536) (w 0x134426e858f12fa 0x14a429b8d2f170a 0x27c214dc7f90a26 0x36bc5b88bc10a46)) (q (w 0xcbc0118029000a 0x1be414d80751572 0x1674551859f0836 0x144c102842f0e5a) (w 0xa6215802f0266 0xe2418889410eed 0x111a03ac4dd187a 0x3b410089711b3e)))) (q (q (q (w 0x3d043bb89210bde 0x8063d381e91d9a 0x27c0a986210add 0xe3c5dc820103ba) (w 0x1bf404d82550cce 0x28a4274858f07e6 0x1b1c19f8b7d187a 0x1d435d8785122a)) (q (w 0x21ec39687f90052 0x1be41fe8513040a 0x102c2cf859d005e 0xa6215842f0836) (w 0x54c04d82551541 0x1fe40c887850dfa 0x79c04f84c90486 0x148c3d381e102f6))) (q (q (w 0x1cb455185370a62 0x106c410887b108a 0x28aa017c42f0856 0x245428787e50686) (w 0x78461e8531013e 0x14dc1fe87f119e2 0x64472d8cec80eb 0x78c7918e2d013e)) (q (w 0x1d629b807503ce 0x3d0c28989c91545 0xcac0bd8dea813f 0x1ac39a84c913ea) (w 0x16fc04f853700ea 0x16742a8854d005e 0x12bc215841b0b3e 0xa42c685890aea)))))) (q (q (q (q (q (w 0x54c4a783f48053 0x7945c2402f8136 0x20cc2df87e480eb 0xa60148482813f) (w 0x8063bb85bf0eb9 0x28fa102c8d3022d 0x1f7c3eb87cd12e2 0x19e42f787370fa2)) (q (w 0x188c3ad429b8226 0xa6e14d876d0f12 0xa60be8b690051 0x164429885731d61) (w 0xcd40028cca8657 0x1a0c343432f9a8a 0x1e2c1a18d33077b 0x27c3f8873901ce))) (q (q (w 0xd0c1de82c687c7 0xc4c2df887b05b2 0x1e14197809f07c6 0x5f45d5859d0b9a) (w 0x4cc289802908aa 0x2ba2163c6f907fa 0x21ea1dec4e70b3a 0xef416343e38b7e)) (q (w 0xb1e099802902fa 0x3d6c4d580e71561 0xff40be80f90b3a 0xc7419e40f98b7e) (w 0xcf620d8bab09ce 0xfce1c48a990801 0x111610080df0889 0x5c19e875308aa)))) (q (q (q (w 0x4cc16383fd02fa 0x16362df80290a26 0x48c49080a91885 0x4142c6838d009e) (w 0xcf42df875301f2 0x5c20d848b1146 0x144c09982c702fa 0x2a449140f98052)) (q (w 0x1bf22c6c04f0246 0x163408281530112 0x110c25d839b080a 0x17bc2f889710d42) (w 0x1ce410080df18ee 0x1114451848b071a 0xc4407c87850e72 0xcac26884dd07e6))) (q (q (w 0x106c00b833d1a22 0xa422a817d058e 0x2261fe81330a26 0x1e9a07cc93f07ed) (w 0x6040dc8cf10b7e 0x16642ba857119aa 0x175c21584e70b22 0x5f428981330112)) (q (w 0x2e343b140898052 0x1f52163c8230f9a 0xcae41d876d171a 0x20aa19ec2b70e91) (w 0xef401440d181a2 0x1f421dec17d0422 0xc4c311873701ce 0x41414d82c70656))))) (q (q (q (q (w 0x340b7805503a6 0xcbc0f788f9000e 0x57c08383e90496 0x11c454a82e10602) (w 0x14d459a8f89037a 0x173435d814103ca 0x74e2ce8ae909a2 0x1e9c34a80311c59)) (q (w 0x5542ca81050aea 0x149c29a82dd03c6 0x122c08f812103a6 0xa404483af0422) (w 0x5560be859d077a 0x122c0aa81211a35 0x4c00781471dba 0x2d2c1d782110012))) (q (q (w 0x5f42ca854f0112 0xb9c08f847082ab 0x15cc0aa81e5166a 0x5f401480890b2a) (w 0x1aec21b855c82ab 0x11c42e68573079e 0xebc108811f03a6 0x9e4145859d077a)) (q (w 0x2240f28b3502aa 0x74e245802902fa 0x57c1878b790915 0x74c6f280b9028e) (w 0xef41d7821102aa 0x5f401480891696 0x1bd20aac17d0b3e 0x85c2ae839b07d2)))) (q (q (q (w 0x41c171840b124a 0xb0c0a341d3820a 0x7940f181d31756 0x163c3ce82e705c6) (w 0x173457486bb0b12 0x2242ce84ad0216 0x1204215841b02fa 0xa60148155085e)) (q (w 0x1d8a0aac5d70905 0x74e719817d8432 0x5ba068c0d11065 0xc4c017429b8042) (w 0x1c5c3fe8eff0efa 0xbe0058011002a 0x15bc351831308f9 0x47c1f4830903a6))) (q (q (w 0x41c01785d70912 0xbe205841b0856 0x1d8477f865f0ef9 0x542e987fd07d2) (w 0x120c2eb800b0022 0x1b6c2d0802f060e 0xbe014853b095a 0x27d437d830702a9)) (q (w 0x12b4014853b005e 0x14ec2d0849d029a 0x1ea017c1050052 0x34f203dc33d139e) (w 0x246c532829d0b4e 0x123c0c888e50c1a 0x1c9479c876e83a7 0x3420e9c1d3107a))))))))) (q (q (q (q (q (q (q (q (w 0x208c3b18719012e 0x47c685807b03a6 0x2cc427981ef05c6 0x1b6c249840b00d6) (w 0xa429d85a1093a 0x1ee0178279020a 0x2ddc598821b1b2d 0xe32068c2791ef6)) (q (w 0x1324071816900c6 0x1bec07889f509ba 0x344212841b00f6 0x168424e8493005e) (w 0xbe25680290a76 0x27d4031c6fb02a9 0x55203dc57115be 0x12b401781e30ae2))) (q (q (w 0x2a545ab8b7682d3 0x2c1808da102de 0x14ec24985a102d2 0x5a601781e30052) (w 0x2dc1ba8d4101dd 0x85c29a82451406 0x33a429b8e510902 0x2a547a382e71e62)) (q (w 0x1b6c24985a104f2 0x3682077c41b03c6 0x1d472841d383c6 0x3bc0e9816f0016) (w 0x124c2d08169084a 0x78c25680290a76 0xbc0f18adf005e 0x75467b8e50805f)))) (q (q (q (w 0x34bc56f816f0042 0x33a203acc231b42 0x3a92077c2890506 0x5a60e881d50042) (w 0x75203acadf00ea 0x10c20e9c1d11d4e 0x208c41988250746 0xc0629d85a2858f)) (q (w 0xc265db802f0052 0xcae04b845f0145 0x33b434a8e2b0746 0x342197cf230f4e) (w 0xfdc1f783e90816 0x4546ff8442867b 0x19dc46989711e56 0xe8c729833d0cfe))) (q (q (w 0xcf60df853b0926 0x61c19f851f1a49 0x37456989891096 0x1c743b382b70062) (w 0xc619e874310a6 0x21243a489a90655 0x1e246ce83130e46 0xd7a018c53b0062)) (q (w 0x1c6422f83a3012e 0x20cc39f88250ec6 0x14ec249832f0062 0xc46cb81068063) (w 0xc629d8493037e 0x15400682071b1d 0x25ac03a8a5b1b46 0xc408281e319d2))))) (q (q (q (q (w 0xbc4ea8121023e 0x168a018c53b0926 0x5418785350a3a 0x58c5bb80b7084a) (w 0x1d47988225048a 0x78c4b58ea30ae2 0xcae01789d50242 0x1d9437b891d18ed)) (q (w 0xcbe42288350e82 0x117c15b83570ba9 0x1cbc3bb83a31ca6 0x2c2c2bc433d8ece) (w 0x14ec06885950656 0x47c04582790052 0x12e40f189e086af 0x168a1afc8491662))) (q (q (w 0xd7c26e83af9836 0xd5c20583f10a86 0x9e40458d470292 0x18a452f81ef0fa2) (w 0x17c448d893d0d42 0x385c15b80970bde 0x211c3a188530e3a 0x38fc1f0853b100a)) (q (w 0x47c0908029067a 0x27541d7435f805e 0x14ec017827906ae 0xebe26e8eef0052) (w 0xc445a48bb5098d 0x24f463383f70816 0x2b842f785f1142e 0xf8426e83af07d2)))) (q (q (q (w 0x47c090802f067a 0x1d221dec0290746 0xb1c6ce83130f2e 0x1102163c3a307c2) (w 0x120c1c48455067e 0xfdc2058311058e 0x17c44b8893d18ce 0xe8c1de8ae10bde)) (q (w 0x47c014802f067a 0x1e5c0f78f9c858f 0x9e4383872d048a 0xb1c04783e9012e) (w 0xf8419e835f0746 0xbc0148121023e 0x9140f7832e858f 0xbc08f810704f2))) (q (q (w 0x15545bb433d858e 0x25ac63c435f84f2 0x1c006843f1532 0xf441e08483021e) (w 0x4842cc859509ba 0x106c18382110ba6 0x120c59a8470821f 0xf461e78b2c877b)) (q (w 0xd7c08782dd077a 0x47c19e841b080a 0x43e014853b005e 0x1c41e183d10781) (w 0x43c014853b005e 0xc2616e8308867b 0x390c2cc82211bca 0xccc26e8f7b1692)))))) (q (q (q (q (q (w 0x2c742008493060e 0x41a1afc0290a76 0xb1c1af835786ae 0x22c1d78e6286bf) (w 0x106c083832f04f2 0xbc08f81bf06be 0xcac018432f858e 0x14ec54a8f3102ca)) (q (w 0x78c03a82790052 0xc420d84008063 0x2a5479881650666 0x34842b8807504f2) (w 0x14ec197810503c6 0xc619e810f0052 0x1d41de83db16ed 0x1d6017848303c6))) (q (q (w 0xf7c2ca83090025 0x30641b1830f00b6 0x2d40068053071a 0x2c74249807501a2) (w 0x27d419e810f0242 0x126c017811f1a22 0xc4256848317f2 0xb1c1ab80290a76)) (q (w 0xcd422f8f3e80b7 0x1d040838765075e 0x16c20d842b108a 0x43c047803113ea) (w 0x342018c2c7023e 0xa429d849300ea 0x3aac308405b8836 0x37415b805b0fa2)))) (q (q (q (w 0x214c41a871d0ece 0x47c16380310e86 0xbe01780290242 0x11ca018c89d0975) (w 0x16f43d3405b938e 0xa2414180759e0a 0x20fc1d183ea816b 0x16f4426874d0ee2)) (q (w 0x20b4219884c81a3 0x11da087c5bd0e9a 0x354c2ca42c788d6 0x224408a430984e6) (w 0xcbe06e8b4f0657 0x452199c0b3133d 0x60418c433d81ba 0xd7e499811686af))) (q (q (w 0xebe1398d531b5d 0xf0e002800d016d 0x2b7a1e8c3b915e1 0x338a0dccb710372) (w 0x8e2143c2870502 0x353c00142df85be 0x190c374826487d7 0x16fc15685450a12)) (q (w 0xfbe4ab855684cb 0x15ea1f9c00d1699 0x25c08b44318322 0x10fe63387e8886f) (w 0x3b34222c04f0261 0x11de0ee86ae88e7 0x18aa23ec0b31245 0x15843fc44939286))))) (q (q (q (q (w 0x380c2b084928937 0x13ce0b284ce8927 0x44a228c3a308a1 0x37433c40f981f2) (w 0x3b641fb454383ee 0x111c0ca839c8aab 0x117448d89710542 0x262440085ef062a)) (q (w 0x16361a180df1af6 0x1a922d3cac9088d 0x306c5a44621891e 0x12745ea462b89ba) (w 0x102c68584dd1836 0x250232fc42f0836 0x1a0e1c486678622 0x1a0c07887bf07f9))) (q (q (w 0x22429d87770cbe 0x1e0420d86f90816 0x4cc1dd8513085e 0x198404f465f84d2) (w 0x102c215842516a6 0x16fc60d84dd0fde 0x2242d083fd0cbe 0x1be4099851304d2)) (q (w 0xa82330c3bb0836 0x804076828f0b52 0x198419f8d25030e 0x19fc33b85db12e2) (w 0x1fbc5a9809f1342 0x14741fe84dd0746 0x102c04485a11836 0x106c37c84250856)))) (q (q (q (w 0x4cc1dd85131546 0x198632f85bf04d2 0x102c04487bf0401 0x10bc3c0841b0df2) (w 0x1a0a343c2690776 0x1e2c4a0468386a2 0x1be4205868300d6 0x16fc21787810836)) (q (w 0x14ec330849d0cbe 0x2a8c34383fd0112 0x9a409983bb0a26 0x4cc6a8465f8402) (w 0x9a4044853b0cbe 0x17d410046618776 0x110434588d31762 0x14ec5fc8335067e))) (q (q (w 0xff404483a308aa 0x1be433084e70bae 0x120c09985130776 0xd82220c65f04d2) (w 0x294100436186e6 0x39c2df87388403 0x19dc4b8844305b2 0xc2437e820107ee)) (q (w 0x6b4717819f0392 0x2cdc59a8edb1a4a 0x4cc2418bf908aa 0xff41d1853b0cbe) (w 0x67e1dd82690112 0x2fc37e8b210f01 0x24f407f8a5f07ee 0x1a2c34285eb0bb6))))))) (q (q (q (q (q (q (w 0x175415b81c992ea 0x197c3fc873901ce 0xeec13480890746 0xb640e485d48cc3) (w 0x19842df89ab0ea6 0x2241fe83a30cbe 0xf6c0e4c3bb04d2 0x144c1b0819f061e)) (q (w 0x2fe43c2831308aa 0x110404f853b0266 0x1be432f84831a22 0x67e1dd82690112) (w 0x285c0e4855f1955 0xe8c10083f70cee 0xeec134808907fa 0x34940ce805c8403))) (q (q (w 0x2cdc59a83730436 0xf6c2c5830f0af2 0x80437e8be70392 0x11542898d11033e) (w 0x120c5fc87850626 0x197c044853b0266 0x110404f83bb04d2 0xc1c2eb419f8df2)) (q (w 0x4cc2418513033e 0x9a432f80890a76 0xc1c5d5419f8776 0x4cc2418513033e) (w 0x9a432f80890a76 0xf8c3f8419f8776 0x175c1fe83a30c42 0x144c57484d109ce)))) (q (q (q (w 0x1154220809f0df2 0x4cc2418bf90f0a 0x9a432f80890a76 0x326a04fc19f0776) (w 0x2482004c00f0012 0x182c45189230b7e 0x14ec183848317f2 0x9a428981330112)) (q (w 0x67e04f83bb0cbe 0x10142ca80c70245 0x2ec424583cf07b6 0x27c18381330a26) (w 0x9a41dd80890a76 0x48a0e4c65f0906 0x7740294201850a 0x48a100c2010026))) (q (q (w 0x16542bc8227131a 0x30641c6819f0402 0x175c0e483bd061e 0x182c451848b1762) (w 0x2f9c274851317f2 0x27c18381330906 0xeec32f80890a76 0x31c601419f84d2)) (q (w 0x48c0f484050282 0x67c006804f0782 0xc3c1de8c19071a 0x2f9c30584e90392) (w 0x120c5d88bf90bae 0x197c04f83070916 0x144c09980890a76 0x2e2a044c2690776))))) (q (q (q (q (w 0x245204fc0df0b4e 0x2e5420a8cd10092 0x7dc364404993ea 0x137477740c782a6) (w 0x1c4c04d87c68267 0x72659981ce833f 0x1d620e7c2550599 0x11c1be41e983ee)) (q (w 0x1b449142018076 0x89e332838480db 0x1374134ceef1689 0x3b42d38d7c850b) (w 0xd866088800859b 0xeee2a386cb0a91 0x65a1e0c19b1c5d 0xcc1b5834d0c12))) (q (q (w 0xa7c1478447034e 0x1b342ed86890546 0xce076854b0d9e 0x13ba0cbc5bd1065) (w 0xfbc2d7434d8856 0x15c4ac811486d7 0xff6616855687c7 0x27340ad8d5f00a9)) (q (w 0x49c09584fe8883 0x128e08f84a28a27 0x15122c5c0df0bbd 0x22416a45df8dd6) (w 0x2eac24442d58596 0x36c2310c9030c13 0xa0c4ae465f843a 0x1996362855a8cc3)))) (q (q (q (w 0xdae28885bd06d5 0xa6e0ea829b03a1 0x136a310c11d0c41 0x31cc2a2422d845a) (w 0x19de4a6854489b7 0x1a3a341c9770ee9 0xfbc2d9468781ba 0xdce1b983888d2b)) (q (w 0xd2a351c0dd07c5 0x178c062434b86d2 0xeb4030805f0226 0xb8c0c08f0a80c3) (w 0x2241db43ad85ca 0x12222f1c2cb0556 0x1bcc02b46a598c6 0xfd235ac3130d63))) (q (q (w 0xab434a46c796d6 0x17b62b085ec8d2b 0xe341c783371869 0x205453482288d93) (w 0x10ac11446cd90ba 0x1b6e42e88150bae 0x1c02375c41b0451 0x10bc55187270cce)) (q (w 0x8a4205885d102a 0x199e24586eb107e 0x344219859d10f9 0x122424586db109a) (w 0x199c416874d1102 0x20541148a6907c2 0x1bac24540d190ba 0x199e55780888867)))))) (q (q (q (q (q (w 0x10cc41f80d10ee1 0x2041e280fc81a3 0x2040168f068867 0x40407e82bf0582) (w 0xb0615b8100857f 0x1b6e044811f0e9a 0x21342d0819510e9 0x1dc406d86db08be)) (q (w 0x2204044811f0e9a 0x4542f785e7006a 0x47c3a6877101b6 0xfc206dc08901a2) (w 0x3f236dc40d0866 0x1d34230c4610102 0x179c0908727023e 0x2243b881150bde))) (q (q (w 0x2cb422a82be8dd7 0x1c9c08f874d107e 0x4542f785e70242 0x3443b882291102) (w 0x16a407d42bf8112 0xc542e4807d01fa 0x19ac1cc8989057e 0x1e6440985fd12ca)) (q (w 0x1c9c08f874d10b6 0x17bc2f380db0242 0x1bac0448771022a 0xb0203ec0d11102) (w 0x179c440807d06da 0x1d343b881150bde 0x1f604480d1023e 0x1f2025c04b0cd1)))) (q (q (q (w 0x224068811f19ba 0x34408f8cdc80fb 0x123c43e40db8112 0x344421a859f069e) (w 0x30dc4168381096e 0xda419f84d109da 0x1ec468842bf90da 0x138c15f42c1860a)) (q (w 0x1a8403e811f0582 0x1dc406d81150be2 0x10ac241808901a2 0x55408742bf8452) (w 0x1a640bb849509ea 0x17f432786490d52 0x1b0c205840d05f6 0x217440a885b1026))) (q (q (w 0x43e3b880890596 0xb06596841b0c15 0x205429d810f107e 0x43e436857d10ba) (w 0x1aa40bbc48f02ed 0x10341d185fd069e 0x20fc04b86c301f2 0xe04087887d0582)) (q (w 0x205442d881306fe 0x484393811f10ba 0x1f41b482290afa 0x36c08a85f10d42) (w 0xafc04480d10ee2 0xe943cb410f90da 0xe6432e804b0b8e 0x3322025c0890596))))) (q (q (q (q (w 0x2cb422a84430866 0x43c1a5804b107e 0x1d3442d87991026 0x15f40908727023e) (w 0x179c03e83690452 0x36c08a85ef12e2 0x43e04480d10ee2 0xd2c463804b107d)) (q (w 0x1d343cc8813105a 0x15f40908727023e 0x1f41b4833f0452 0x36c08a85ef12e2) (w 0x43c04480d10ee2 0x1e64015839c8097 0x2132087c83f10b6 0x3e4205810f02aa))) (q (q (w 0x205441f80970d86 0xd0207cc77110ba 0x213400b887d0056 0x3e459684550bae) (w 0xafc025837f0702 0x217440a885b0f32 0xda411481210e4e 0x4542f7897100fa)) (q (w 0x224068877101b6 0x204c230864a8097 0x1c9c08f874d10b6 0x179c03e83690242) (w 0x1dc406d81150bde 0x195c2e3865b01a2 0x22416582290afa 0x3f40408cc881f3)))) (q (q (q (w 0x216c4098b2d08aa 0xda411481210e4e 0x36c08a85ef0bce 0x34408f874d0ee2) (w 0x3322040c07d0112 0x20441f80970db6 0x484393885b1026 0x17bc2f3807d06d2)) (q (w 0x36c08a85f1127a 0x34408f874d0ee2 0x168443a40818112 0x2041a28347109a) (w 0x12e07c804b00fa 0x255c03ec4f70541 0x35f42f7891b12e2 0x2062ce8875056e))) (q (q (w 0x357a068c42b01e9 0x23c0f840db83da 0x2c4059869281eb 0x3f61128da481f3) (w 0x132a087c0890aad 0x8844e58245011e 0x9bc69381ea82ab 0xf0c20d8d4e857f)) (q (w 0x1a8425c8b2309a2 0x8940aa82450be2 0x21b413782bf1d76 0x22040f5800d0292) (w 0xc441c7882c82ab 0x1a8441f84bd0626 0x132c0aa85f101f2 0x30cc0e6811f0e9a)))))))) (q (q (q (q (q (w 0x914112808f05c2 0x9e41e98da51d76 0x21f4247888103d6 0x55643a814910da) (w 0x1f6a0f5c66509fd 0x1d7215fc77315f6 0x19da182c0890d82 0x2fc43b943458292)) (q (w 0x6f429343478fb6 0xd3e71c855a8697 0x7dc308891d0c51 0xe662de805686d3) (w 0x10361fa89391911 0x10ce31480dd1439 0x164c09e833b09dd 0x39d42a2443587a6))) (q (q (w 0xaa412d811488c3 0x234c050824d04a6 0x15140f886c1076e 0x220a050c2cb0112) (w 0x16f42dd887d0052 0x125604a880884b7 0x1552227c255089d 0x3a0405b44ed814a)) (q (w 0xedc3ae45558836 0x171e0ee80b88b53 0x208a1ddc48f0775 0x20bc41588290c06) (w 0x22407a4649904a 0x1fd421f87e681eb 0x192e0448056887f 0x15222aac5550b29)))) (q (q (q (w 0xcf43bb4657913e 0x25c0f8465b8ea6 0x19964fa87fc8cbb 0x1eda334c2731e11) (w 0x9cc0ff857508da 0x11b62c4846c8cd7 0x33fa349c27f1201 0x5941988005197a)) (q (w 0x1aa609988148d33 0xe3a361c09b07e9 0xe3a36dc3eb19a2 0x35ba375c0c91bfa) (w 0x1bac1f58c170f36 0xc0128165039a 0x32642a88eba8de7 0x9e412382451b4e))) (q (q (w 0x7c43b146f58006 0x305237cc6f5011e 0x1dba37ecce902b6 0x7c43748777199e) (w 0x117c04047038a12 0x2134771874d1102 0x157c381859f0ee2 0xd640d781d11b4a)) (q (w 0x167c35d866b0dfa 0x342404789d50b3a 0xc13c82e1054a 0x369411283d28103) (w 0x342417080811e62 0x1b6a040c00304f2 0x3e5c61b466b9ade 0x382c37583eb0de6))))) (q (q (q (q (w 0x8942bb8c330cd6 0x5946d281cd07a6 0x9e44ea80250482 0x4ba2bbc1df0006) (w 0x7641c780270ada 0x4bc00f8444825f 0xc2410d8435136e 0x15dc6a38d6100de)) (q (w 0x36e2097c00304f2 0x351c6d281cd0aea 0x77c0ed812f0f2a 0x15f437a86f90102) (w 0x206001827913aa 0x164c097c4c3071d 0x1d92222c00304f2 0x25fc18886b10432))) (q (q (w 0x23c082840b071e 0x4be09783ea8aef 0xc13c805d0aee 0x15da1f5c2410292) (w 0x1e7a097c12f0292 0x4bc59885778276 0x9e41f582e705c2 0x1112097c2410006)) (q (w 0x4f40b680031f02 0xb9a097c025025e 0x3d9c57f8b310aee 0x5b6120802504f2) (w 0x10444988c70785 0x5b21f5c02500a6 0xfac7b38d27044a 0xc097824104f2)))) (q (q (q (w 0x15546d18a04825f 0x1bc0b6c2791396 0x4be09780031a8e 0x5b6037816d0005) (w 0x1cbc38384370e81 0x52433b8104888b 0xc13c812f048e 0x15de5d782e6825f)) (q (w 0x35821a2c345048d 0x20ac0e281490b3a 0x1a3c2f98191125a 0x1cfc3b18cdb067a) (w 0x4bc0018279023e 0xb22335c081020a 0x19ac61981b505fe 0x4bc3fe827913aa))) (w 0xcf2335c0030102 0x1cfc3b18cdb0eae 0xb9c170811f054a 0x67784f2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,136352395354240),(4,68915929865478614002499726),(7,1026919682631073931),(9,1026919682631073939),(11,1094496220117393614),(14,59485062437019639940397353020015870023),(20,136905371951218),(23,1121528811319730305),(24,1292590274572763174),(25,2332739577330310856690096184606751),(26,1878041729362509835),(28,1089998118584770729),(34,4685796227187843842207020359032854),(36,616564870211096047189250138316),(37,16107184240),(38,66498447197157976790245524),(43,3506304),(44,117659959230615),(45,40213893241098301879415693172787101718),(46,8486331036855090684078),(48,56162195234510953839389655133675798553),(49,616566985831280373339390542018),(53,75264524642109967430238414),(54,7084247865269100265536),(58,1080962878159519873),(61,9187564041576577097904),(62,63145348290971402350511956053660762138),(63,3122240455364267479428002563906189049081307158),(64,8855306450725726322766),(66,65289927291486859166933138),(67,8671010164919097745602),(68,1572993),(69,1085473625350676636),(72,9187568525932334817449),(73,9150666051479267909830),(76,114852565058373786924490781),(78,117570471175457090184601610),(79,27506272499037494252396573),(80,3689646088055135944735),(81,414381199000330262),(90,9187559518733214253185),(92,1026919683100868776),(93,12618090910408166268998),(96,106115221594269),(97,9187573055923462799541),(99,35063091983885840643645482),(102,71335294362919492103053487),(104,136904701501641),(105,118760209195161),(108,109413756493959),(109,72542633514826559015665803),(113,8892371100401084883138),(119,75264044855604722401665196),(120,9187505489833484738763),(121,14631010459),(122,12886138911),(124,8855405529915917942896),(126,616566682086994277461354995879),(129,211690075287928854),(130,1425454),(131,14362787926),(133,1121528811319795872),(134,1121502422705283232),(135,3408064),(136,299616249482075198741457084438),(137,157232243359766),(138,19193389082),(139,19193389078),(140,8634116679520659103951),(141,270239069467000854),(150,136355549028477),(151,8855369506618604896384),(152,873796743799586950),(153,136905372786883),(154,14905419600110310195234),(155,873793445264703622),(156,873797843311214726),(163,107214464712872),(166,9187564043226314096814),(170,40214015230224040297695188146296061983),(172,10847144907794660253702),(174,1044962122311000233),(175,1094498969097773234),(176,74960522079071360662077592),(179,1040455773166362759),(180,8892366571509669814442),(181,8523413684433464967302),(182,7637821341861164540032),(183,1035927981128999046),(184,1441220608355999799),(187,7302553858654747528935655724580934),(190,927784407346233366),(191,869290946692645017),(197,5050916749441153720921903462883511),(201,136347294523422),(203,113258355630158),(207,7084369463005371957271),(208,14497095833),(209,128654404575370),(220,136905372786861),(221,12416606359),(227,211692274780987414),(228,1116998272919207993),(231,1441187618913443865),(233,8597218666330316988586),(244,34759864332735812970405910),(245,576519582752784426),(248,8590188566),(250,166041960284207),(252,69823436044572409723961478),(253,4612231017210325647389),(256,1062970472097210507),(258,29058392086),(259,133052988022930),(264,16711983320),(268,25841073643542),(275,235850546364486),(276,16644964481),(278,59822521210098784730594229708680224808),(281,58827899002906),(286,9187577558973267247304),(292,571983612963129092403693584410),(296,123617129618052973334986786),(301,133049565028466),(303,106114683740217),(305,13208620921142909927527),(306,309521583996802982460376227874),(308,8560329705974331457736),(309,2028399433919380983149711151349784),(310,2434136759790973803798492227059736),(315,14631010331),(322,75264524642109967228846280),(323,8929093428119875035250),(326,1121523315305160857),(327,1558296054712647711),(330,7383693401798483610300882081964076),(333,8486322025807343861928),(348,123617277192009961460531234),(349,14362869846),(351,73146727214986637217415194),(352,75264118800223498885726402),(354,990912320115400731),(355,73148535509389344387907741),(358,50033282596895),(360,1080992561818869790),(362,21475369016),(363,1035947771532460059),(364,119857237426203),(367,6287794585089217214182284782297110),(381,1805998431794724930),(383,1121521664561520797),(384,15705260147),(386,12885360670),(387,1121529364297220297),(388,1121515066753458342),(395,2089335804690251633263741172465674),(396,1089972277175771305),(397,1468229558850871302),(400,13758898333),(402,977399330868134008),(404,1121515067424448672),(405,21542199322),(406,8412710711339724832925),(407,70373106507805),(408,8523413693231168536710),(409,972895730905047175),(410,8486466158039662133442),(414,19193389085),(416,7017998479299053705295266750611462),(418,828762946817490991),(419,1288162546549669975),(421,130307833176253),(422,9187559540726467076264),(423,8590811183),(426,1024065),(427,1089971727017304233),(428,869295894897729693),(429,109412398870107956041179215),(431,25841342078998),(432,7969475375035735859226),(433,1053962173263995018),(434,1053962173398212746),(436,4612203962623185887257),(437,563013732679901244),(439,1639378441600868396),(441,121509928083654),(444,127008962429102),(445,11585483105583132950578),(449,8670996654669971448011),(450,183623744045126),(453,2066283055127776673814),(456,113812742193227),(459,70374851338269),(460,28723617905),(462,247615514129579597171806781446),(463,1085468127255666827),(467,157783274373146),(469,12470404365078758055954),(470,8412584595705812050080),(471,9187564043223428407462),(474,74962293205221808359006415),(475,8590467132),(477,4722888963655520280626),(478,8892312547008254967964),(479,1089988771796639890),(480,8670996634326321684648),(481,117657945956491),(483,921139219441970303187357696050),(488,8523382168583599734931),(489,75264561576132708304085172),(491,129202817548312),(492,117269494126181939113377821),(495,1121515068766822581),(497,8590188570),(498,8590467101),(499,8043465029807218630713),(500,117659959230487),(501,5050891982176448213773781172412559),(502,16175136877),(503,3121280),(504,1540279456911474710),(505,873795096478441611),(506,1540279456911376406),(507,1540278906820018198),(510,576524531696025650),(513,74962034874235885305725080),(516,9150670556728431050952),(518,34759864332729215900639254),(522,9187505488733838868674),(523,8412692696941886718105),(528,100063276064798),(532,9187505488733100589209),(536,576519579531337754),(537,562977443292618774),(538,616567892968420991323814166711),(539,157236001497113),(540,14429716633),(541,8120705079),(543,846824134927031085112714854422),(544,62266800977621354961772678),(545,1558296054712647706),(546,1288147151642361884),(547,1558295504352788506),(548,614088986073629031045777317917),(549,576496490189676566),(551,576496490122567705),(552,4722884447410435317786),(560,8590680095),(561,12684959900),(562,30226576990133590396780572),(566,5050921700596626533153960816468146),(569,512565815771121345115649622159),(570,8892199938872944361518),(571,7084346957657390309440),(572,1288077327485624345),(573,532372856547274895651708911754),(574,64986847178252377344000064),(575,8389140509),(578,252231819058208790),(584,194620672491619),(585,2596457950851484363688857282224150),(586,576510783773728793),(587,777499493317084354466787221535),(588,38690090862199362336251929),(589,864757656761294912),(590,16242262243),(593,106115154485405),(594,986407080079843475),(598,1974501),(607,563016481593032760),(610,133056142303399),(613,157232243384342),(618,576491542320398358),(619,2454431560583041301546289728946210),(621,8590319658),(624,132506654736553),(626,1121529363625943209),(629,72846193301954303540723881),(630,391858252256043039),(631,1080992019110232232),(632,1117020816129196200),(633,1040455772025577647),(635,63145347830456800377835441619514777626),(638,4722911466257004249113),(643,129206509232267),(644,3383424),(649,199018785882147),(653,819754099772031030),(656,576527280542253112),(658,131957302050988),(659,130307833176236),(665,1085495066498539680),(668,120410416210059),(673,4243142980910794924061),(674,3539072),(676,3440768),(682,9187577528181639495814),(683,3408000),(685,3473536),(690,549957784193497929607120731413282958934050),(693,118211593576471),(694,13892935819),(695,1360215745762869295),(696,136905372541104),(699,8855306451275415347360),(700,134706416484532),(701,70372099964954),(709,10551947467966604615705),(710,2170465443104858296936333092053021),(715,1121523865061097589),(717,1121530463204606105),(723,1292583126337929242),(724,105561706692638),(726,70370824765462),(731,1032479775975996667271966064666),(732,940939013525417482116043333661),(737,68723839221802),(739,72846193157825370428661928),(740,14351864145614343323654),(741,120410415939723),(742,9187564044875917459677),(743,14315123789751604543522),(744,15089887040847405711394),(745,14497276099),(746,1558296054712647709),(747,1026942225773822146),(748,576524531696156754),(749,3547451),(750,544999334170386520),(751,70373106745400),(753,532509),(754,3449113),(755,3416349),(756,1418684464183353370),(757,3547421),(758,4722929499351238410332),(762,157244793782303),(763,1360188254816985135),(764,14497095837),(765,14794739135668052885538),(766,1769969634775760962),(767,563016481593065532),(768,70372771119130),(769,111829881547431942942285874),(770,3186983),(772,1026930679223681181),(773,569521334997426736627015286978),(776,1288059732078338073),(778,3547439),(779,28455182449),(780,127558852591655),(781,21270183481367067587730656662865068063),(782,3383607),(783,70375656841263),(784,125357345972377),(785,31435871654542306642878486),(787,3547447),(788,1414199005826768925),(789,75264635367615354703216834),(790,105561706725398),(791,1121521665232617632),(792,70372771053594),(794,188022327369750),(795,80273610948675),(799,74962293200719308108980422),(800,252231819058208793),(801,3547457),(802,3187043),(803,1026940025743884441),(804,7505090787060779112545627602010162),(805,3506368),(806,3187015),(807,1824012830304206914),(808,1837523629186318402),(809,3318087),(810,1765467134257324038),(811,3088512),(812,32040223946947669793529866),(813,19194413180),(814,70374582902809),(815,136904768463029),(816,1121529913448865973),(817,3481935),(818,1597518),(819,101166680899713),(820,9187573055923462529205),(821,72542670444347902103912526),(822,3318099),(823,34458075595187426402336786),(825,80273610948638),(826,3383639),(827,75263233198864379668971570),(828,3209985700644520189978),(829,10552402351323936718903),(830,3514711),(832,576523978249003034),(833,16644055070),(835,25841342079005),(836,3514715),(838,1044962122311065775),(839,25841342079002),(840,4722911480553876947000),(841,136904768413849),(842,576529479028670529),(843,4722929496602325114972),(844,69823804974949733793915053),(846,119857237458975),(847,1288149350664626198),(848,3449191),(849,8590188573),(850,1085486820228464800),(851,576527279736946744),(852,136904701403248),(854,8634008572235994972295),(855,131954280882240),(856,576509136654090262),(857,8634112159971199967296),(858,4722830402015615115286),(861,15705358563),(863,1121521666239250592),(864,8590467128),(865,12617969311017995788313),(866,3481963),(867,1540319039329976342),(868,1026942225639661710),(869,3449203),(870,1080951882036289648),(873,36272091640008665385680948),(875,136355079839911),(878,132504104575136),(879,14765711561),(880,190767348006934),(882,175930249584696),(883,1288077325875011610),(886,414381198463459350),(887,132502762340398),(888,481935191934623773),(891,1414199008578387997),(893,9187564042676088807631),(895,38689869442725882091987023),(896,113813212414112),(898,14497194187),(902,684627416971264024),(909,8634125661978016186537),(921,111838699131638170830815314),(956,1121528813937426601),(957,2170465440988832225689917827907618),(966,981864992377716826),(969,544751652661609759083395711116),(971,12765709898993713274909),(973,9187568539678377894089),(975,869298644012335265),(979,98967590600828),(982,13892149319),(983,94568470143117),(985,13355929156955451023407),(988,1121529363692978356),(990,131953543487662),(1024,3948017612972643049498),(1092,1094495120471548102),(1093,120408805597319),(1095,3383583),(1096,2629919),(1097,136902151168153),(1098,2941231),(1100,11437373169657520209951),(1103,3449209),(1105,118761685901447),(1106,1094503917571219657),(1107,3383599),(1110,3088695),(1116,3481959),(1117,869290946961080477),(1123,127008023109834),(1126,113813078196363),(1127,68916594069877852527411339),(1128,113813010735243),(1129,3547423),(1130,1360143716006092842),(1134,13892698183),(1136,101167351095319),(1138,20267753519),(1139,166041960693790),(1140,13758627997),(1149,2629947),(1150,14765531289),(1151,1121523864993988761),(1153,13490192537),(1157,1085473625350676640),(1158,3449143),(1160,1053962167894007839),(1162,1035947225669820618),(1164,2842939),(1165,3416379),(1167,106115489857593),(1168,80273610948732),(1169,864771402066083904),(1170,869295895233167516),(1172,1040432131049119914),(1174,3481903),(1180,2810167),(1182,3449175),(1184,396364600662286361),(1186,1089971726882881671),(1187,1292596318665228310),(1194,1040432131183337622),(1195,3416445),(1196,3514655),(1197,1121530459983323305),(1199,16711983319),(1200,869293696008290350),(1205,1085473625686343855),(1206,4612231017210325770269),(1207,2213857014314992615446),(1208,3416411),(1210,34760011924706101771681818),(1215,127008023109774),(1217,1116990023025008686),(1218,869292043183980590),(1224,131951596937240),(1226,113812742455430),(1227,1035945575462789254),(1229,8412670174545434951840),(1233,1044962120432017583),(1235,1040432130981970062),(1236,8929260079443331440723),(1237,10469515325),(1240,1089956879381569597),(1241,1058451471387484224),(1243,15503745190),(1245,132502896615590),(1250,1053905541636317214),(1258,16711983288),(1259,132505715417264),(1261,1085494518286459078),(1265,11585118287070046167066),(1268,3383667),(1269,16174678125),(1271,132503567728809),(1273,118761685803158),(1274,1695939),(1277,8486484158686758821927),(1281,130307833036972),(1282,113809588076679),(1285,68725584175135),(1289,247607957162471252242194317318),(1290,2028404384168011861222355995082762),(1291,3416435),(1296,1121528813870129327),(1297,73148498521304711321272466),(1298,13651153631026661179442),(1299,4685796227187843842207020426387478),(1302,4243215040703856238634),(1303,21475860545),(1304,72846340947973834312057026),(1306,68723839156250),(1309,1085473625417785500),(1310,1117021362126258219),(1311,104576695564619044209549341),(1314,75264524470952838343073969),(1317,864757652734271518),(1318,1666395090623021111),(1319,118211393175753),(1320,9150670557827942875336),(1321,2066283061724846440470),(1322,4464359791307088150553),(1325,103915594293390),(1327,1414193508939915290),(1328,75264524651099022461124785),(1330,3416427),(1332,1121521664561250461),(1333,132506990731465),(1338,14020088508102268911676),(1339,129205501902912),(1340,16711868576),(1344,864776898751234109),(1345,1026940026482163906),(1346,106115020226720),(1348,1121529363693240532),(1350,1310813),(1353,1040449725315760270),(1354,1121502422705299632),(1361,1121521666105114818),(1365,1117010369090683032),(1371,1441222253865271325),(1373,1094495120471548054),(1376,75264635255000071962632344),(1378,8892199938323725557814),(1384,157783945461786),(1385,3210003707894929006617),(1386,136903627784342),(1388,11806618837439822102558),(1389,1085497268139204777),(1390,13356005721448725102666),(1391,136905372786864),(1392,157236269932566),(1394,226507516026905),(1396,1085496168627863773),(1400,1040449725517127830),(1401,113812742455463),(1404,2089335797133173826439968242941962),(1406,1085494518957400233),(1407,1035925232752582790),(1419,8929264583050610270409),(1425,106115490029721),(1426,1802329),(1427,69521204589670402503540930),(1429,75264635363109006095343816),(1430,16711909591),(1431,1035948325181448397),(1432,8486331036855090659496),(1433,1116992773347090489),(1434,132505983885488),(1435,15906570445),(1437,824256049930616982),(1440,1040455771153162409),(1441,1121523315976364201),(1443,1040455772629491847),(1444,1121530463808970968),(1445,1121529912375124149),(1448,1058472370632253645),(1449,581901340111435754874072531138),(1450,1080992019110232231),(1452,1558296054712582175),(1453,8560329705972183711912),(1462,1745056),(1463,1040450275608510671),(1464,136905372827879),(1466,1089971726278901906),(1467,1121530462130938039),(1471,14020102025498287898653),(1479,2535600816102142132265419658395682),(1480,113813010899083),(1482,1053962173465329862),(1484,132506856521932),(1485,1044962122311327951),(1486,123623216985055448724135946),(1490,132506856513737),(1493,1026942224498704541),(1496,1026939475719635101),(1499,132506923172013),(1500,100067437764751),(1501,544983389170819097),(1502,1085463729074946190),(1504,1053938531213361290),(1509,8855306451275415355552),(1510,106115221422141),(1516,1121502421899804825),(1520,8929206035155875692742),(1521,16174129257),(1522,1666456664482406450),(1523,9187568547375831818456),(1527,9150666051479267508390),(1528,157236001693727),(1532,75264561580636860640370904),(1533,14765531293),(1536,132506923630797),(1538,132506923311277),(1541,1121523865061089449),(1543,1121523315305275561),(1544,1769565),(1545,1040451924875927757),(1548,136903627743435),(1549,75264524660127665212825794),(1550,129206509420683),(1553,132506923172011),(1554,9187564044322335940742),(1557,14020088512500852293692),(1560,111230362982074064168689772),(1561,1121502422705299616),(1562,1026942225639629000),(1563,8855486620551492485288),(1566,132506856521931),(1573,132506990420141),(1574,1085497268072095913),(1575,133606837706953),(1577,132506856292457),(1580,1040455772629557383),(1585,1085489020795371696),(1586,106115020071065),(1589,8966090515553747280019),(1592,74962293182703810289180872),(1594,11585118287072999104541),(1595,157236269932573),(1596,932356185218171014),(1602,1666395641519816759),(1604,1396179110161997846),(1605,132506990272685),(1608,873796744135131270),(1609,114852675792886373519163437),(1612,1040432681274695830),(1614,4125806661722910743014263376384913609589063714),(1616,58827899027503),(1618,1040455773166624934),(1621,13651113095329869389879),(1623,15369437304),(1624,1396179110161997862),(1625,125908511481958),(1627,1657391190910009447),(1628,128107534688406),(1629,73148498413213370851410063),(1630,127008760782983),(1631,9150404801458388541468),(1633,1121528813870399654),(1634,1414199006162493482),(1635,16711418009),(1642,136905372827849),(1645,113260167282715),(1646,131951865233435),(1649,1089970077414260850),(1652,8412526042313250930856),(1654,98967590600734),(1656,864790096045736000),(1657,113262583488576),(1658,8043645166094993940544),(1660,1094503917571063974),(1662,101716571013289),(1663,788225053686874250),(1665,9150634525731381903510),(1666,968374537145409671),(1667,8744783630964809621698),(1668,1040432681274704047),(1669,8486466157486550253656),(1670,8486321992267675230262),(1671,15369617521),(1672,121510666248348),(1673,119860257620124),(1674,1121502421899878560),(1678,1040445325188653191),(1679,1040455770549117063),(1681,1085466478122491934),(1683,9187577558973266985127),(1686,1121528814205984944),(1688,132506721837225),(1689,12765628834750780792858),(1690,62569069330520607659778214),(1691,569517103203367482803981312025),(1693,131957033476281),(1694,1630362445917470767),(1695,16106774558),(1699,1121502422369714342),(1702,132503836164269),(1703,1121523865061171383),(1709,70428415467721786926940354),(1710,72846193198358316763701416),(1711,96768768655499),(1712,1089972277175812262),(1713,1085471426126151836),(1715,1026932878246936729),(1718,15771516958),(1719,8597218683924583137414),(1720,136902151209113),(1721,128106460790951),(1722,14698152093),(1723,1026938926232256672),(1725,157235464626202),(1726,19193880607),(1728,1067481766359851174),(1729,7651147806),(1730,869298094457921712),(1733,75264635309051514633855159),(1734,8670942605975945265308),(1736,129207113425052),(1737,74962293200719305290121384),(1738,4929100957977402469016370397888576),(1741,16175112368),(1745,101167351849095),(1746,75264635363083714307678375),(1748,16242204843),(1749,1089999768255258822),(1750,684613671666475032),(1751,1121530463808970936),(1753,113811198763143),(1758,1116991675178483832),(1760,16309338339),(1764,74962292980016535538368664),(1765,819740354534367366),(1766,1058442681200779430),(1767,14698610891),(1769,1035937327380496551),(1770,132505916743856),(1772,8412710712440646025373),(1775,9150675030637351862389),(1776,133054732320881),(1778,124806650757288),(1779,74962256293718160435437736),(1780,1026919682631073959),(1782,8412526040113757872262),(1784,9150566931049000927325),(1785,1288135052383223863),(1786,1121502422705234089),(1789,113643749955257346237980728),(1794,1121515614361501830),(1795,132504909906093),(1796,284758551638698843234070356047),(1798,1040432681274720431),(1803,1288077324264382489),(1805,16308322334),(1806,106115221553305),(1807,106114684625049),(1808,9187577554575019221164),(1810,1121521114201645228),(1813,810742502202212376),(1815,1026919682631098536),(1816,927840490828922958),(1822,828762948898177171),(1823,119857236664347),(1825,75264524642109965081100456),(1828,96768767647783),(1829,963853886832238615),(1833,10469728283),(1836,963870386016215063),(1837,50030933524511),(1839,1035926881885814886),(1840,11437499296285676986415),(1852,828762948831068275),(1856,136905573728409),(1861,132506923163821),(1862,14698422429),(1864,136905372786797),(1865,21140037663),(1868,136905573802137),(1869,96768768688167),(1870,106115490054301),(1871,106115489833017),(1873,1085473625216540847),(1878,932341891634348167),(1885,75264561576132708304052391),(1889,103916131229862),(1892,1121528813870096557),(1896,104576695600647841765384221),(1898,83568722632727),(1902,7158165463545855164550),(1903,131955221332032),(1904,6936682921528617173085),(1909,1121528813870317752),(1910,8043744286519219970071),(1917,1121529912375025817),(1918,13208332681419566997542),(1922,1080962878159519856),(1925,1026919682966642856),(1926,108203104088588605979025455),(1930,11585672299650516713519),(1932,19194151003),(1933,4612167953620597465117),(1935,157235464626205),(1936,16107815036),(1944,1089975026022015142),(1946,6789212565475876470904),(1949,188572351324182),(1952,19194921084),(1954,119855089180699),(1965,128651182333995),(1968,1040450275608486038),(1973,132506654875817),(1974,72846414748459278966317232),(1977,119310837670039),(1978,1121529913448792243),(1979,616566986015761329822298022071),(1981,9187564043225643098295),(1983,1117010368755138712),(1984,75264672256576809529155758),(1987,132504104665261),(1992,940905157625709675219761201176),(1998,1562817796281614365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400692 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7bc33b87bd0cd5 0x19ae040812f0006 0x351c047814902f9 0xc13c866b048a) (w 0x2060408105025e 0x5ec2bb879f05c1 0x9d409d813d02b6 0x2a540c18f74825f)) (q (w 0x358409d811f0592 0x9d40978d47027a 0x56e0cb882c825f 0x1b342de882105fd) (w 0x4f4040812f124a 0x2041148275027e 0x5f61148080825f 0x117c5ac84c30721))) (q (q (w 0x16741f5884d0f72 0x351c59882450b42 0x18a44f181ef10ea 0x4542f7891b12e2) (w 0x65e4408279020a 0x21342f7845f0b6d 0x16742cf811510ea 0x34d469383d30abe)) (q (w 0xadc0cb81db1a12 0x47c3a6877119ba 0x205413c81410cce 0xcdc6a741979102) (w 0xe3c07c8d6f132e 0x55454a8507039a 0x86c2ba8225048a 0x9e46d2816502c6)))) (q (q (q (w 0x7bc047843281f3 0x55613c8d47048e 0x164c69384c315e5 0x1dc40aa80f91f02) (w 0x128c3a6888104f2 0x2f2c07e8ec281f3 0x65c07c8f0481fb 0x5f40978081105a)) (q (w 0x30dc181836281f3 0xd9c18b415596aa 0x102c024894107e2 0x46c0ca81551a9e) (w 0x2c4047893d108a 0x3c6476e82450be2 0x58c3bb804f0aa2 0x214c1528a5b1a4e))) (q (q (w 0xb8469a887b05b2 0x25841ac859d0b3e 0x9e44ea87a707a6 0x1cb441088670f4a) (w 0x12643981bf1126 0x19846a3833b16a9 0x2a8a0aac1ff1696 0x134443d8d4f06a6)) (q (w 0x1a8425e84bb091e 0x1ddc18884cb0be2 0x23c0e6838f071a 0x3aec1128245152a) (w 0x9e44ea81491a4e 0x128c3a988731042 0x10d20b1c155110a 0x58c6a383090436))))) (q (q (q (q (w 0x12613c804902aa 0x1bc1848db31c09 0x32646848d4712c2 0x9e40df804902ca) (w 0x35843de8a948093 0x24b40e281491e62 0x196c7ad85f30b3a 0x1d4c3bb80dd0d1e)) (q (w 0x1240828bcb023e 0x9e407c85bd02b6 0x126040812f02fa 0x124761802f1865) (w 0x1bc7c38f3480df 0x1242be82791a8e 0x3c54749885080df 0x16742cf89110b76))) (q (q (w 0x2edc6de40818d06 0x7bc121826f05ba 0x17bc48d8f150c52 0x47c2dd8751067a) (w 0x3b0c6c240f98d06 0x4be29a851f0f4e 0x21c1d48af910e5 0xed422a8481051e)) (q (w 0x23c1048111108a 0x91c6b08189031e 0x4bc16e8e5b038a 0x221c25685a110a6) (w 0x1cb44428867103e 0x17bc4b887530242 0x47c32d85f3125a 0x196c2f9892d03ea)))) (q (q (q (w 0x47c341808101f2 0x9bc76182e2810f 0x36f42dd87a681f3 0x318c0f280f9025f) (w 0x1994043848b0912 0x91a037c04900de 0xc13c8d4702da 0x36bc511406f80de)) (q (w 0x9040fe81ff0436 0x140c61e408784f2 0x38140068053071a 0x29840128f7b16e2) (w 0x9e4043824500ba 0x8946d78b30810f 0x9e40438a95042e 0x947648dec810f))) (q (q (w 0x3cd20aac2451662 0x15f454a81551a9a 0x37a20aac27913aa 0x9e44ea815503ca) (w 0x130c2984087810e 0x344c238899b06ee 0x2bfc6f680e30946 0x2db424486c90042)) (q (w 0x860f284ad0916 0x184c4ac833d0889 0x1b5c6e98b9b038a 0x1a0c0408af3098a) (w 0x4140108121023e 0x8604380030292 0x8429b86d715e5 0x41403780870cca)))))) (q (q (q (q (q (w 0x96c44240218092 0x22c08f890a80df 0x20c2010c0490042 0x21e00180818b76) (w 0xb9c52281e51c61 0x55613c890b1866 0x7bc4158f771661 0x17bc48d837b13c6)) (q (w 0x22c3b18cdb067a 0x9e40aa811f0e7e 0x4140248833010e 0x8601088270ffa) (w 0x58e2d688e10c01 0x3a8c122808f0b59 0x47c66d802104f2 0x12400181550ec6))) (q (q (w 0x2a5408f808b1aba 0x78c6cd800302aa 0x20ca0aac0490042 0xb9c0178087810e) (w 0x554024802103c6 0x55413c808682ab 0x18fc2268dd4810f 0x59428f838909e2)) (q (w 0x14dc4dd85350dae 0x9bc13a8ce904f2 0x36320aac1e31b36 0x362c27889d70672) (w 0x14d429b8d9b0a3a 0x2ddc23685a282db 0x5b435d8d9300f6 0x22c6748ea3044a)))) (q (q (q (w 0x47c3328535037a 0x25ac1738d090a6e 0x78c6cd808702aa 0x1fd2010c0490042) (w 0x2243f887ef0776 0x1ee2748d308093 0x120a043cdd5061d 0x8143714155883a)) (q (w 0x5f6209832482db 0xb4a017c02f0111 0x441f9418f8b8a 0x2d605a8088832f) (w 0x2ba210dc1330c55 0x12b4528425b895a 0xc5e2e98b2684eb 0x2f9a192c9f50669))) (q (q (w 0x174c6ad42118422 0xcde1818c70866b 0x2219cc5bb0925 0x1dc2024009828e) (w 0xd660028994828f 0x4421b1c5bd0d2d 0x174c3054111812e 0xb2c04482d286f7)) (q (w 0x45c44786390723 0x2d605a82288753 0xcda1ddc5c10d21 0x16ec2f643378616) (w 0xfae2df869487a7 0x11021f9c1e30209 0x292c3ad441383be 0x110615a8c92886b))))) (q (q (q (q (w 0x2b42222c11f090d 0x1136341833d01ba 0xb9413781e5025d 0x2112236c22905c6) (w 0x1a1c34144719a6e 0x11ac3a981051eb6 0x1cb2249c0030b76 0x1132238c5bb08e2)) (q (w 0x221c3a88a3d056e 0x1136001846b0926 0x210c18980311c2d 0x1a0c0a4823f1972) (w 0x4840e8896b0e56 0x21c46c981b30696 0x2e9429a848b09a2 0x175c631853709d6))) (q (q (w 0x119c010881d0ea2 0x78c6cd846908d6 0xc60018229089a 0x7444b5823f1a05) (w 0x6cc1a5812108e2 0x2e9429a848b1b26 0x175c631853709d6 0x366c01885bb1042)) (q (w 0x841bf844d03c6 0xc114846908ce 0x8fe09084708063 0x2502018c5a10061) (w 0x21a1a5c313164a 0x148c22988430762 0x364c0cb80410696 0x59429a805510e2)))) (q (q (q (w 0x61c44581d103aa 0x3c5415087c31306 0xcf406e85ef1236 0x1d442d0808b056e) (w 0x48408f872b0d06 0x8a4018802106fe 0x221c40e88650006 0x1222043c0310912)) (q (w 0x14f469e41978062 0x1a642c28bbb020a 0xb84541824b108a 0x143c0de852309a2) (w 0xdfc0f285350a6e 0x102c2dd882110d2 0x23944c2434b8042 0x4147ad82a0889b))) (q (q (w 0x11346c28d09054a 0x24b41a587a704de 0x17cc48d8a65113e 0xcf406e85ef0be2) (w 0x47c39686830ea6 0x21ec29481970242 0x12747b580870b76 0x8a42cf806f0b42)) (q (w 0x65e01884830006 0x14da1a5c11f0cb5 0x10642788529089a 0x24b4045837f047e) (w 0x1d4c06e81150be6 0x65c2418489023e 0x21c2dd80310452 0x21ea226c0030042))))))) (q (q (q (q (q (q (w 0x1064278844d1802 0x47c11f808b1506 0x21a4010837f0912 0x65c24185bb1042) (w 0xc0188229010e 0xc04385bb0eee 0x21e34180028063 0x1d444288a3f10f1)) (q (w 0x1ecc43d4197910e 0x29940cb85bb10a6 0xc42fa444d92e2 0x8fa233c087023e) (w 0x11340cb81051252 0x6cc23385ef12e2 0x47c018802106fe 0xc11481e5010e))) (q (q (w 0x21446f88448847f 0x14d2224c8870ea2 0xc11481e5047e 0x50c7038a82847f) (w 0x11341b7823e889b 0x117422c864f0d6e 0x21ec06f880106c2 0x219c41088530ea6)) (q (w 0x8422485bb103e 0x14a4043811f0062 0xc11481e5034a 0x1d4c0888844847f) (w 0x214a088c8870e5a 0x8fa1b7c8510b76 0xc11481e5176e 0x117422c864e847f)))) (q (q (q (w 0x1e5c2a085b4889b 0x16ec3a88df10c52 0x3d14608810088cf 0x4454184670ea6) (w 0x147428281d500aa 0x86408285350a1e 0x179c48d897112ae 0x23c05981170bde)) (q (w 0x85c76182450292 0x841bf8d85054a 0x514018836f010e 0x47c045812f04de) (w 0x2ce0018229047e 0x406016844d0269 0x71408080190681 0x17cc0c48971125a))) (q (q (w 0x3d141a5868f0bde 0x1e94433872d0ea6 0xdbc0438121103e 0x22c09782090062) (w 0x78c082823f023e 0x40601080030452 0x246c49685f70c51 0x1d4463b85ef0be6)) (q (w 0x78c08281010b76 0x9bc018836f010e 0x47c114808b025e 0x168a045c23f0006) (w 0x14ec018808b0166 0x4d415980fa8117 0x17c030802d04c2 0xbec226866f0ce2))))) (q (q (q (q (w 0x102c2f38971088e 0xd842f7845d08b2 0x37c63b83431002 0x219c396875310f6) (w 0x11242dd881f0f4a 0x84045806f0b3a 0xdbc043811f0242 0x17e1f080310006)) (q (w 0x17bc03789711da1 0x210c2248c770b3a 0xdbc08f85bb0ea2 0x84001805f0062) (w 0x65401a4061810e 0xe0418a887b073a 0x17bc4a0859d0726 0x31dc2078bbb00de))) (q (q (w 0x1d4c422811101be 0x1e9443388870e5a 0xc1b7805f00c2 0x47c09080310042) (w 0xe540104035810e 0x18604b871c80bf 0x39c16c85bb0ea1 0xd436e408786de)) (q (w 0x23c0a481028117 0xd413780f9048a 0x11b410b84750d06 0xd44858087025e) (w 0xc601880030116 0xc4251812f0005 0xc601a890b0116 0xe01882290005)))) (q (q (q (w 0x32bc79a8de90485 0xc600182790afa 0x1d3201ac05f0095 0xc2045c7530b7a) (w 0x9e417381b501fa 0x21b2059c0031866 0x2d0c02f883f0d6a 0x351c0c185930aa6)) (q (w 0x5ec123808f0122 0x102c20d827905ce 0xd400180b30652 0x10cc3b640918042) (w 0x1d92059c74910e6 0x1ad43a088450866 0xadc0b140b38166 0x1d34440877119ba))) (q (q (w 0xd4001827900be 0x36aa01ac091023e 0x29847bd86691ee6 0x841bf824500ba) (w 0x79c018800304f2 0xc202fc03503ca 0x78c4b58ea31a9a 0x2460018279006a)) (q (w 0x24412282c1016d 0x104c02a8011001a 0xdfc0f185711a12 0xd42be8caf0042) (w 0xc13c8da31126 0x6d452280308123 0x9e4619810b05ce 0x62a06fc0350006)))))) (q (q (q (q (q (w 0x174530805f0266 0xc13c857d195e 0x2ca02ec03503c6 0xebc184840b0836) (w 0xbc010808f0482 0x794018811f0006 0x7bc01a80df03ce 0x78c082834500ba)) (q (w 0x37c001802f04f2 0x2445de4021806a 0x8454a81af006a 0x47c6b1405d8006) (w 0x37c0108a95042e 0xd202fc003006a 0x68a059c0210a6e 0x7542aa800d1846))) (q (q (w 0x30940188091044a 0x2a5401a80b309d2 0x91412180250042 0x96001827900be) (w 0x9409d805d1661 0xd4010805f15be 0x1f42001c00304f2 0x1482010c71d012a)) (q (w 0x2540e3402584ba 0x5ec59d403182a6 0x17601e80f6806b 0x15202fc04106c9) (w 0x7c2048c007001a 0x10d43ba40b3812a 0x1fcc12b887e81bf 0x37ec3ba40f78fb2)))) (q (q (q (w 0x394c31840f98eda 0x22423087e881f7 0x422080c75d01fb 0x1cb201bc03700ba) (w 0x7842e3405d95ca 0x67423981d88207 0x38340b280a71922 0x432a41099932)) (q (w 0x111c1fb86590bfa 0x115c22d8971127a 0x2b8405185ef0be2 0x1b7c13a400181da) (w 0x8ec49c83f68147 0x111c3d680ba8217 0x17bc2f88971127a 0xf5451840bb8746))) (q (q (w 0xaec00181068223 0x6261cd83f082f7 0x1dd20c5c4230809 0x293a0e2c70904ce) (w 0x11920e3c31d119a 0x103c35a41d586e2 0x85e384876507d2 0xe6c112c5890ab9)) (q (w 0x1d9419283f1187a 0x102c217841b07d2 0x1f211fc59d0d76 0x11543978e53056e) (w 0x1d843b584831762 0x95417f875c80fb 0x7bc37b82370e5e 0x106c11f870907d2))))) (q (q (q (q (w 0x19f4486807d085e 0x1d9c374891b12e2 0x15c2a4876f0eee 0x16742cf85090aae) (w 0x1d843b587730052 0x16c3b3423f8eb6 0x1bec1f4876516a2 0x1db4205842f0836)) (q (w 0x11fc3ae405b8a76 0x1ddc30f810503c6 0x122c59a872f005e 0x1d843b584831762) (w 0x16a120c3030eda 0x8fc3ad82410842 0x313c11f405b8606 0x17a437b423f8ee6))) (q (q (w 0x1d9c0fb8e53056e 0xc1c5d885d70e5e 0x11543bb823f0a76 0x1d6c02d8aa30906) (w 0x1dda02dc7610ed6 0x9063ae823f86aa 0x16e02d82438006 0x7341d783e907e9)) (q (w 0x19d447281051a46 0x1d945178639114e 0xfa435842458eee 0xc44122875d0006) (w 0x102c2178765005e 0x2cb42448389071a 0x6e42938c3d0906 0x16c56f84dd16e2)))) (q (q (q (w 0xd543ae405b8ede 0x1ac24e854d1c42 0x149c3bb8483165a 0x16c26e8b710372) (w 0x1ad412183e8848b 0x102c2178765005e 0x1d8c2418b2d0912 0x394c69942438eda)) (q (w 0x382401480570d12 0x11a43b284d10ece 0x10ac20d811108de 0x1dbc3b0876b1546) (w 0x91e22a876d0ec6 0x175c3bb807d0ecd 0x1dbc3b0876b09ce 0x15142ed85090dd2))) (q (q (w 0x122c017855712e2 0x16c1228243048e 0x16c122824304b6 0x1f6014868280b7) (w 0x43a121cad90eb9 0x11543b8809912ae 0x1d845d5872f0eee 0x33b2122c75d0ed6)) (q (w 0x13740dc81111816 0x1dac70d82450cd2 0x2fe2123c0030ec2 0x18e2130c4dd0222) (w 0x2240c7826f8a12 0x1cbc001875d057a 0x9843b887771756 0x63e3b58761048e)))))))) (q (q (q (q (q (q (q (w 0x91e001896d0eb9 0x1ddc39787750ece 0x38340ff8d2284f3 0x246c63a42bb9a12) (w 0x92c15d8105021e 0x9143bb872f0ece 0x63c13c87731c36 0x1dac3b085d71756)) (q (w 0x9bc121410f8006 0x1ddc0018089021e 0x43e3b587611756 0x3ec374897109ed) (w 0xadc72985090aae 0x175c3b3845500fa 0x1d845d5872f0eee 0x1f670d853b0ed6))) (q (q (w 0x16f428486e916fd 0x167403e877105a2 0x2eac397877708aa 0x297a03ec76b0ec2) (w 0x394c07dc5d51232 0x7dc0fd418f856e 0x155c4b885b883f7 0x1d9c28486e90ee6)) (q (w 0x16f42a285db0bae 0x1cbc03e87770ee2 0x90e3b587611756 0x1dd2122c3a30931) (w 0x1dcc121826103f6 0x1d9c087875b00fa 0x2eac39787770bae 0x1d6a087c76b0ec2)))) (q (q (q (w 0x1ddc2eb876703f6 0x1d843ba8bab0e5e 0x1dd412387730ed6 0x1cbc3bb85d70ece) (w 0x1dcc3b587611756 0x157c1f785b08487 0x1d7415e808908aa 0x1d843bb8bab0e5e)) (q (w 0x24543b142478ed6 0x106c61a87650dfe 0x1d842eb87670816 0x1dcc087876d0ed6) (w 0x92c2ef426f8486 0x90c123826f0b2a 0xc3ae82bd0112 0x1d843bb8bab0e5e))) (q (q (w 0x176c2dc42478ed6 0x14242a286890dd2 0x1d9c3b885bd0732 0x2eac39787770bae) (w 0x9be3b9876b0ec2 0x1d9c15b8e530d01 0x2eac39787770bae 0x1d6c3b9876b0ec2)) (q (w 0xe8c0c74279848e 0x9e40178a790eca 0x1ddc2eb876708aa 0x1dac3b08bab0e5e) (w 0x91c3ad82430ee6 0x16c2ce818f84de 0x90e2ce840880b7 0x63c087827506ee))))) (q (q (q (q (w 0x1f40c7405b80b6 0x1d741f2872e80fb 0x1b84221410f8112 0x91e2178eea831f) (w 0x246c644825f14bd 0x97e2f8890d0bde 0x1fa2137c9470995 0x16a213cc71d04aa)) (q (w 0x11e438942bb8112 0x2a0c58b42fb8fca 0x1dd42078708862b 0xc6c32685e0864b) (w 0x3141e4820f0106 0x2eec2f880650bca 0x190400d840f022e 0x22a00dc25d012a))) (q (q (w 0x1040fc4065805e 0x20e45188c7071e 0x1ce200ec01d096d 0x97413387370006) (w 0x83e6d484ce83f3 0x1c1a194c59f002d 0x14ec18341f983f2 0x2b8407680ba8683)) (q (w 0x5cc25c40bb812e 0x34343eb434582f2 0x2a405689228697 0xd860e58c228153) (w 0x54c10cc0950431 0x147c0c08e5e86cb 0xc0c66a85371732 0x139c2c885750b32)))) (q (q (q (w 0x1fc21b8c42b060e 0xcec245438191ca 0x64c07c439389e2 0xe7600f8a0481f3) (w 0xf56372889115c1 0x1ce21f2c0050d59 0x32621f7c7f51da2 0x6145f740af815e)) (q (w 0x2ac4a244098992 0x82e10585648827 0x1ce400182510e6d 0x1cc43a289ab056a) (w 0x2e3c10685648843 0x17042c08dfb09b2 0x193c21085190ac2 0xf4c36585170ca2))) (q (q (w 0x1cc43a285490bfe 0x15841b185c10e76 0xe842d08742841b 0x174434d84910bb2) (w 0xf4c1098519171e 0x1cec39887450bfe 0x15841b1874b0b82 0x17042c1857f02f2)) (q (w 0x170432b85610bba 0x26ac39c43638ea2 0x1044383848b0242 0x14242ff86d9041a) (w 0x1d442e083630816 0x4841aa8738841b 0x8321b1c20d151a 0x7e425f840b1822)))))) (q (q (q (q (q (w 0x1d420fcc75106c6 0x7a2106c5bb0052 0xcac51741e98746 0x37a46f28cc28657) (w 0x4644528c3486c7 0x5c19383890106 0x108627487788823 0x131a215c09515c1)) (q (w 0x1ebc1be4225844a 0x9c5ba405f80be 0x36a41078331000e 0x3fc05f83f6800f) (w 0x1a2c34285eb127a 0x2fe1d189750886 0xb9c54281851b79 0x83e12686e481ff))) (q (q (w 0x13ec2e1853f0da5 0x176c30b86c5198a 0xab41b583cb0a8a 0x1dec28883eb06da) (w 0x190c372825306da 0xab41b583cb0a8a 0x206c3d0851107d6 0x21e4294812d10c6)) (q (w 0x4b42a28643041e 0xf24062412d8a52 0x2184534407f80fe 0x2541af40c59032) (w 0x43608683ac841f 0x213a059c0b30ee5 0xafa1b6c77308c2 0xa9448f401b8036)))) (q (q (q (w 0xdb6037836c857f 0xf2648185d70911 0x48447e84691acd 0x136a1e5c8611032) (w 0x210404d84fd05be 0x217c40b84691aee 0x206403785450c4e 0x1f6c441825d10c2)) (q (w 0xf2c24487290006 0x218435f87c106da 0x221216fc36d1032 0x17bc48d85a1092e) (w 0x47c3b9874f067a 0xb7e1b687c105be 0x142431c8a2f1109 0xb7c1b6c7f50112))) (q (q (w 0xf2e352848a85bf 0x8da1f5c43b0fe9 0x189c04a85ad052e 0xb4c3fa42378a8a) (w 0x10d60f8877285a7 0x1ca2223c2550bbd 0x47406244498b16 0x11360478434818b)) (q (w 0x1fd222cc25d0471 0x34243ed445b86aa 0x11961aa888488bb 0x1dcc3a7806f0d45) (w 0xb4e0f182d288cf 0x1fd2234c40f0d85 0x47c233446d946a 0x11c6364848a88df))))) (q (q (q (q (w 0x1dca239c06f0c61 0x102c42083bb0036 0xdfc474848b1aee 0x1ca414188831bc2) (w 0x92c143887d19c6 0x1d3c0ed81e303be 0xa9415b82e505c6 0xc3ed846f08e6)) (q (w 0x11b416f881910c2 0xa1e16982de8037 0x6a09dc13b0e35 0x8544aa401b830e) (w 0x75c6b9838e85a7 0x1f6c057872888db 0x92c16f825704ce 0x220c20d8eea815f))) (q (q (w 0x1fd4360824b015e 0x210416f81e30112 0xc545d5804c815f 0xb0c171821f11d2) (w 0x76c08f81df19c6 0xb7c40c886108b6 0x221423385a11082 0x13445cd8de0809b)) (q (w 0x142428886bd0a5a 0x2104026849d10ee 0x1bc44280af10fa 0x92c12e845c809b) (w 0x14dc44184d10d4e 0x102c20e841b0e52 0xb7c420806f009a 0x2eac23340af8906)))) (q (q (q (w 0x2bc0718c63162e 0x134420881910c2 0x5940b087f4815f 0x39c00d81d108ca) (w 0x107420d8dd90e9e 0xb7c40c88610916 0x213c442804d1082 0x2c5c5d8401b8b42)) (q (w 0x168400d848108ce 0x6e420881910c2 0x29d416382b70e9d 0x6c43b855712ae) (w 0x210440c886108aa 0x2bc43e806f110a 0x119422287f48037 0x57200dc01b08ce))) (q (q (w 0x338c69d8cfd1b52 0x47c54288bb05ce 0xb7c00d80af009a 0x116a00dc36d08ce) (w 0x224223404d88de 0x11bc17340af8596 0x29403781f081c7 0x1dcc00187db0036)) (q (w 0x26c200dc88508b6 0x57640c88611756 0x22142d9828713d5 0xb2c044845502ba) (w 0x210420e8728850f 0x10d41a38773012a 0xc562a288d30456 0x954441842f0e51))))))) (q (q (q (q (q (q (w 0xb2c04486c10876 0x1ba41438483068f 0xb2c04485090c72 0xa409d84f0850f) (w 0x1dcc394809503e2 0x206463184890242 0x1fd40f185370036 0x120a165c2df050e)) (q (w 0x74c0d982cb0a4e 0x1fd40f185370a6a 0x8ac00d82df050e 0x484224877283a7) (w 0x256437480990fea 0x1bc42783990a12 0x11542eb874f110a 0x218424584831762))) (q (q (w 0x74c43e88771032 0x26403783148133 0x74e1a387f48133 0x221415e80c50e9d) (w 0x10ec12a88830e52 0x359a062c3b70d82 0x2cc39442878242 0x3143fa82870167)) (q (w 0x218440c80990606 0x134442409980de 0x275c0f181d2809b 0x31602682df0916) (w 0x13431783eb1105 0x74e43088190606 0x1ca4205825d0775 0x220c0e982870916)))) (q (q (q (w 0x134062887d0c5e 0x21bc40c88610606 0x13424540c58036 0x6c43783bb0816) (w 0x2ce09080b283a7 0x61456d850519f9 0x2cc54282e719c6 0xb7c0f180991d16)) (q (w 0x74c43e83eb00de 0x109c5a98de083a7 0x170422680cf083a 0x76c671887d0446) (w 0x38740bf82e303c6 0x9743fa87290242 0x2064430824b04ae 0x31404c801b05be))) (q (q (w 0x5741db40cf83a6 0x474233415d890e 0x954394842f02ba 0x1fd40678883018a) (w 0x2243fa86c10112 0xa0c32f82e2823b 0x1342778ce302bb 0xb7c0f181df03b6)) (q (w 0x33c44180c50036 0x66c077404d823a 0x6c43080e30536 0x2cc68a401b85be) (w 0x264115804d0036 0x1bc08e80cf1106 0x1f6c001845a8037 0x1b200dc8850036))))) (q (q (q (q (w 0xb1c01b403d807a 0x9c4761821f0786 0x25540b287ed0fc6 0x33c2026c0031c1a) (w 0x16e439c804d08ee 0x17bc48d897112ae 0x1fe43f480ed0226 0x1f942ce801b0b42)) (q (w 0x224491875d009e 0x7447068cfd011e 0xc4aa89a702ca 0x6d40db8ee0809b) (w 0x25c400983ef051e 0x44c3fb85ef04e6 0x1fe43f480ed0672 0x16742d089b30036))) (q (q (w 0x4e12580030fda 0x1b63f48f3b087d 0x1d743f380130e25 0x13405880a700ce) (w 0x269c0e88cfd007a 0x23c706800302ca 0xdfc000403d92aa 0x1c4d987f90fd2)) (q (w 0x1fac3f0859d0b42 0x1f9c04784f50962 0x1f8c3ae816508f6 0xc4aa803d033a) (w 0x103c0b685868003 0x1f9c2688e250fee 0x1334267875d0e26 0x7c0558d0519fe)))) (q (q (q (w 0x92c0008005004e 0x2244aa8e0d011e 0x1b2000c1650006 0x1f9c2d0875d012e) (w 0x25c00940078006 0x1a40cd81d10eba 0x35841038cf100e6 0x103c3fb8309181e)) (q (w 0x40b280070816 0xca003c0030fce 0x16843ae87e90746 0x1fcc204848d072a) (w 0x7f46b0810304fe 0x7bc27a81650fda 0xc3d5801b0002 0x151c10286ce8027))) (q (q (w 0x1fe424680278ac2 0x1d741d783310fee 0x9c404780db0212 0x81c5ba81310282) (w 0x5943f183570026 0x6c3f3800103de 0x1eac00387130826 0x9ec1e040138006)) (q (w 0x4c68481d1042a 0x5943f680070e26 0x1e00187ab0002 0x74468f81851b29) (w 0x4e0b280031a12 0x81c0dd8d3b028d 0xce0a081dd1ac2 0x36c020852f0a19)))))) (q (q (q (q (q (w 0xcc05c81fd0272 0x1fb43f1868d02ce 0xd5c00081650006 0x1fe2019c9a70b3a) (w 0x36c1d787f7004e 0x368c3ae808f1922 0x2e40fe821516ea 0x7bc0b287ed0fc6)) (q (w 0xc2ce801b0002 0x1dc5788cf2804f 0x358410387f30376 0x1234013814103ba) (w 0x40b289a70066 0x9e2ce83570006 0x3c2c0fe847d16e9 0x1fb41ab8027033a))) (q (q (w 0x167400081650006 0x2e42858b40804f 0x34240e882150336 0x42ce8007004e) (w 0xc3d581650fda 0x59429a84088003 0x1eac6848001093a 0x129467a40078006)) (q (w 0x5943f28331070a 0x13cc18880010fe2 0x1f9a013c0030f56 0x9c652875d086e) (w 0x15142ad88d30cc6 0x1c13f858f0e26 0x32f434681650112 0x1eac6848001093a)))) (q (q (q (w 0x36040d181370006 0x1f8c0e5803f197a 0x1eac000849d02ca 0x23c31640078006) (w 0x1c5e0800d16ea 0x1eac00081650112 0x22431640078006 0x1f9a013c003011e)) (q (w 0x1f94652875d0cba 0x102413f8713072a 0x255410a81030fe6 0x1c0e880271932) (w 0x5943f68089093a 0x1e00180010f56 0x248c10180f512a9 0x1d740038051009e))) (q (q (w 0x1ce2013c0030f56 0x1fe43f480371e36 0x9c41e1859f0652 0x7740078ec3043e) (w 0x1d7404880551abe 0xc00f87e50fda 0x40c2ac80128067 0x6140198955042a)) (q (w 0x9c00087f10fda 0xc3d58165000e 0x3dcc19484828027 0x7fc13889550786) (w 0xe7c6af81dd001e 0x4c4d1802300aa 0x1eac0b280070fda 0x40a007c003004e))))) (q (q (q (q (w 0x4e7068d0903fe 0x1c3d587ed001e 0x9c3f286af0006 0x15b43f2400f8006) (w 0x383406c8c91072a 0xd40c181811346 0x6b43f187f303da 0x59400781d7134e)) (q (w 0x2da011c0030f56 0x11c00680051526 0xca43c98488804f 0x33d40f540338006) (w 0xcc198848d0b3e 0x10c01d80270fca 0x61c3f88089000a 0x9c4000821f1d86))) (q (q (w 0x7fc4aa87ed0026 0x6b401181e119e2 0x59400781d7134e 0x2f0400187ab000e) (w 0x43d58165001e 0x36b42ee40018006 0x167400d40058e56 0x231c3918005001f)) (q (w 0x1c5c541840b06a6 0x1638c841b0e42 0x167c38e8d7d0e11 0x1cb42dd854511a6) (w 0x72009c41b0e56 0x17742ad85631172 0xf8438f85c109a6 0x1c5c54183670816)))) (q (q (q (w 0x6c20d872b0e42 0x84c0d384d6803b 0x1b142bf85af09f6 0x156c1e286d90dd2) (w 0x12fc1e985d90a12 0x1cb428785610b76 0xd9c38a870b04ea 0x8e391848f0e56)) (q (w 0x123c011801d0e4d 0x102c39180130036 0x1c5c541841b0832 0x1c4a009c7250e42) (w 0x1c941aa88e507e6 0x151430a8f6d0e5a 0x1c6400988c706a2 0x7639087171506))) (q (q (w 0x24c2468add0e59 0x156c362801d0e4e 0xcfc19387250836 0x4e38c8013118e) (w 0x1cac00ec5bb0e59 0x4e20d80130047 0x1c9a013c3370769 0xd4c4638027000a)) (q (w 0x2a0c20d87190026 0xe54002c7210e2e 0xcdc28e80a28027 0x2a0c20d80130e4e) (w 0x15fa009c7210e2e 0x1cb42b085bb0cae 0x1cac205859d0036 0x2a0c60084d10836))))))))) (q (q (q (q (q (q (q (q (w 0x1cca013c7210e2e 0x2e3c2e783a10c8a 0x1c4a019c5610356 0x1c1c32882b91d3a) (w 0xcc1e9845f08ae 0x1c5438582a50426 0x1524365824b0e3e 0x82a019c1790b82)) (q (w 0x115c28c8b8f0c9e 0x1c2c01985b10b5e 0x1ba42b0871f0e2a 0x17042a486cb0a12) (w 0x1b642bf83d702f2 0x6c2b084bf0a12 0x1c5c54183670816 0x4c25884f50e42))) (q (q (w 0x1c9c20d872b0b82 0x4e396859d004e 0x16bc26883ed0e4d 0x6a013c57f06d6) (w 0x9c2b080338b3e 0x1b6420d872b0816 0x4c39285090dd2 0x1c1c1908712804f)) (q (w 0x2a0c01382b7055a 0x7439687210e2e 0x1c2200ec41b0e56 0x9e08f87071e36) (w 0x9c3898a0b0e11 0x1400e871d0912 0xd639680130e4a 0x1c1c00d82b70bfd)))) (q (q (q (w 0xd422a8bab0822 0x1cac20c87170e42 0x76396801d0836 0x135c15683c50b61) (w 0x151c0fb81f304d6 0x1b2c2bf8441068a 0x176436c86e90d42 0x12fc2b085090a92)) (q (w 0x6c247872d0b76 0xd9c38f87150e16 0x1c4a01ac72b0e46 0x5c2448027145e) (w 0x1514321859f0e3a 0x1cac1bf872d0b76 0x1c94002801d006a 0x1c8438b8a830026))) (q (q (w 0x1c42002c40b0836 0x1b92009c0030c3e 0x1c1a00ec7130392 0x11542d882b70bf2) (w 0x1ba400e8483000a 0x142a285090c86 0x76395872d0b76 0x6c13a8b370485)) (q (w 0x1cac396801d0ac2 0x71c3864027800a 0x228c013803598d6 0x6c241859f002e) (w 0x1cb4002801d0ac2 0x16ec1db401d8e56 0xc38982ad0e56 0x2cb400ec72d003a))))) (q (q (q (q (w 0xdec1948306804f 0x740028721004e 0xd601a8306804f 0x13c38780130245) (w 0x48c0f180528027 0xef460c838d0026 0xbc3918013861e 0x18c2418bab0916)) (q (w 0x1c5c00288a3006a 0xde00e8721004e 0x16540dd8dc102bd 0xdc1e783db15aa) (w 0xde00e80050906 0x5bc71586230ddd 0x1c4c00183df0e22 0x23c188824b08fe))) (q (q (w 0xf6c56a84010b2a 0x120c4518723079e 0x134400980050842 0x2eac38380370422) (w 0x228c017803500c6 0x7401384830916 0x1438b87210e46 0xc9c04140138e5a)) (q (w 0x9e4448410803b 0x9c5f089db0bad 0x9e2418401079e 0x1cac2dd83970e11) (w 0x1c1c38e841117f2 0x9c1918bab0bae 0x4c39687210906 0x3832009c717000a)))) (q (q (q (w 0xd54396402783de 0x123c1ad40358e26 0x16f415b8600806f 0x1c9c00d81f70e5a) (w 0x37400187110026 0x1c5c17f87070e12 0x3e4201dc0350e42 0xadc28486e90b3a)) (q (w 0x1c1c01d872d0b7a 0x1c8424182ff08aa 0x4c39380050e2e 0x1704351403b806a) (w 0x1c1c384803b0e56 0x1401a848b023e 0xff2002c0130e4e 0x7dc2ff8681087a))) (q (q (w 0x392414e40138ac2 0x7dc31385db1962 0xf60c8861a8077 0xfe393809b0fb1) (w 0x41a020c02f198d 0xadc53c896f0136 0x54c534874b01ce 0x212c0a6872510d6)) (q (w 0x7dc35f849d0082 0xa4017887b0a76 0x22400187d7037e 0x10643a88591022) (w 0x10451e85bb1eb5 0x16f443d4043837e 0x2072021c1910086 0x4ba023c8210b76)))))) (q (q (q (q (q (w 0x56a026c145027e 0x2044194051872a 0x1f7c2de87d880a7 0x205202ac0890006) (w 0x219a031c8210b7a 0x1dc2033c85b0b7a 0x8a034c7770b7a 0x3c32036c0890242)) (q (w 0x1f72037c8d5112a 0x254039c7df0b76 0xbc036868306be 0x1cb203bc0890006) (w 0x25400240818b7a 0x1b432080728123 0x24e04480030d06 0xd7c04a800507d1))) (q (q (w 0x15404480030242 0x16f4436409980d2 0x353409740a390e6 0x2240018072814f) (w 0x2ae106875280e7 0x2ce06e8ad10c21 0x387c5ec8a85014d 0x3722053c0890242)) (q (w 0x146a05cc0890006 0xa41448a2d1a9a 0xa9402180030172 0x29e053821d0112) (w 0x1b403980310d05 0x29c1734031805e 0xc602180310112 0x29e43985bb10e1)))) (q (q (q (w 0x12740a6880d0795 0xc01780290a76 0x2e60df80310112 0x14dc6a680ff0111) (w 0x1a0a062c0b90b76 0x1b43a880b38166 0x2242dd80c5023e 0x2e403982a50086)) (q (w 0x1b40598752818b 0x1b60398089023e 0x22454286dd025d 0x29c7b580c500da) (w 0x10c04480310172 0x1dc1724031854a 0xc601880430112 0xa9416182d70465))) (q (q (w 0x397c141886b05c6 0x203435f81e503ce 0x2154021803100ee 0xa429d849d029a) (w 0x1b60df80890006 0xa9416186f10e6d 0x1afc14189fb05c6 0x1f4c3e587d7158a)) (q (w 0xc403b806d02a6 0x14ec24e814d0086 0x6fc04480030052 0xc441c487cc8167) (w 0x12f43e8833f0686 0x1f541a586bf09fe 0xc3e987cb0fae 0x22205cc0290112))))) (q (q (q (q (w 0x169406340c582ba 0x13ec26880c50f4e 0x2994014848f00de 0x10403681c10c1a) (w 0x183c53286a10172 0x53405981c10c1a 0xc014853b093a 0x7940f38529037e)) (q (w 0x10c044803100ee 0x21ec2dd88788083 0xe4c12d848880db 0xc4021807703ce) (w 0x34ca037c0410112 0x175c5d5836f010e 0x25c4244804708aa 0x10c03b81c30c1a))) (q (q (w 0x22401881e5009a 0x1bc5d2804100da 0xa045e682328167 0x2eac08c8aab010e) (w 0x2db4244830f0bae 0x1bc5d280b300a6 0x11c026812f00da 0x79c0f280770082)) (q (w 0xc602180890062 0xb9417081210521 0x21d2020c0890006 0x12a036c87b0b7a) (w 0xc4025406f872a 0x1de2de884c8097 0xc01f809b0101 0x184201fc0550112)))) (q (q (q (w 0x41c319800512b2 0xc06e86790546 0x97c21540818112 0x2ce044809501da) (w 0x26205cc0dd074d 0x2f2a04cc0310086 0x1cb4217828b01a6 0x22402585bd041e)) (q (w 0x1541148043037e 0xc403480990062 0x4fc0a180748063 0x96411c4043828a) (w 0xe8c085404b8296 0xc5a04cc09b0626 0x31617b82fd0836 0x54c0628099020d))) (q (q (w 0x2034332838903ee 0x16740b588050036 0xbd43e587170b42 0xc17c800b05e6) (w 0x2e01881bf0112 0x8ec312867d0d8d 0x41c04d81530626 0x110a04cc0890006)) (q (w 0x11543a482d71f3a 0x26a41b884891756 0x31e43988551092 0x115453485d50e7d) (w 0x18941d184890d12 0x26411d8825104e 0x26c0fb80c702a6 0xc42ce801b0b42))))))) (q (q (q (q (q (q (w 0x2660448003020e 0x1cdc07382b7017d 0x1224189845514d2 0x1f7c3e687d10faa) (w 0x6c2d080990fa6 0xc08380310b3a 0x122204cc00b0112 0x13741bc8c1b17f2)) (q (w 0x16740df80890006 0x12b455140bf8062 0xc404c848b16a2 0x26653c800b017e) (w 0x2f2a03bc07710a5 0x15404481e90496 0x34542bc895a817f 0x109405f813d0512))) (q (q (w 0xfc03b848b0816 0x6c04c8a79020e 0x22400185a10b3a 0x3ea04cc031037e) (w 0x29a438380e7056e 0x1cb4388848908aa 0x1c8435f871d0746 0x2240018005020e)) (q (w 0x264404c800b0052 0xbc4c840058132 0x13b43af400b800a 0x327204cc2eb05de) (w 0x297c3d2824f0566 0x38fc0fb83691912 0x13d42ce85a10036 0x22c03384b10afa)))) (q (q (q (w 0x285c486804b012a 0x45c2f785f11236 0x47c0188069012a 0x2c002802f0112) (w 0x1a41b280a28097 0x14017804b0016 0x16002802f00aa 0xc09782910ccd)) (q (w 0x864341400b8112 0x12e00280730046 0xb640fb8a550d05 0x1674535801b1756) (w 0x16ec01880470b42 0x514002802300e6 0x140398153014e 0x12240fb8092817f))) (q (q (w 0x14011807304ba 0xc42ce80bf0036 0x3c0fb8072817f 0xf2a063c0310126) (w 0xc5ad40cf8a5e 0x31c06785010112 0x11c0df825d017e 0x54c05380230062)) (q (w 0x2fe002804b00e6 0xdbc29780b30d05 0xc2d0850116b6 0x8c01881bf0112) (w 0x12c0398153014e 0x2ce018800f000a 0x1d4434182310865 0x1cc044811f0126))))) (q (q (q (q (w 0x18243a84093910e 0x514002804706d2 0x221c01180730d06 0x137c0fb8093000a) (w 0x54c053859d0036 0x14c4002803100e6 0x8a402580bf0166 0x3014097404b800a)) (q (w 0xc4044804b0452 0xd94053404b800a 0x1401180730d06 0x22411481e709c2) (w 0x222002c0050096 0x41a025c00511fa 0x1a2422183a30872 0x167400d8a5f0c66))) (q (q (w 0x2c8c63282a5010e 0xf241b780730006 0x115401880470242 0x4bc00280890096) (w 0x312c1148089189a 0x132025c2290112 0x14045ad404d8286 0x6fc00180cf01a6)) (q (w 0x147432380890242 0x1402682290096 0x387a025c031008e 0xa0406a408783ce) (w 0xf740448121025e 0x13447e8647061e 0x2240908903010e 0x240c2788c010a66)))) (q (q (q (w 0x12c01880470242 0x2240028229010e 0xc421781a08063 0x97a002c089000a) (w 0x244725403181ba 0xc601886108097 0x47c043c9ef1475 0x14082822903c6)) (q (w 0x35d41b740918112 0xa940c382a101da 0xb9c172816119fa 0x8a40f18e1f0006) (w 0x2440448005020a 0x24634185ef1236 0x1cc341804b022d 0x41411481e31c3e))) (q (q (w 0x2460488089000a 0x8a40f18a850015 0x2440448005020a 0x41c68388c68017) (w 0x181c329831b1282 0x5d401584b102b2 0xc20589d709e2 0x8c048804d008e)) (q (w 0x78c02985350a6e 0x8e400281050452 0x22408b85f1121a 0x149a015c0730096) (w 0x744015848306c2 0x17c448682390292 0x14d4039804b022e 0x78c29b800308da)))))) (q (q (q (q (q (w 0x22400281050452 0xdd41c4402b80a6 0x7442ce8d731406 0xda4150801b030e) (w 0x1d4444382a501ba 0xac125825d12d6 0x246c01180030282 0x1cc02581170bde)) (q (w 0x2c08f85350a6e 0x14082822903c6 0x102015c0530112 0xac020c12f037a) (w 0x41411481e30a6a 0xae0448091000a 0x41411481e30081 0x1060488089000a))) (q (q (w 0x2aa023c59f032d 0x46c14e80dd03ee 0x17bc48d811f0452 0x1cc0258089022e) (w 0x1674023404d8016 0x8e40fb825d0036 0x61c0e881490476 0x8a40f182a5009a)) (q (w 0x47c0118005020a 0x17c448685ef12e2 0x1cc0258089022e 0x3602005c02b0016) (w 0x8e40a481d10a0a 0x2434005896b0496 0x1cc02581170be2 0x14082822903c6)))) (q (q (q (w 0x8a40f185350112 0x2e0448005020a 0x2a1409780411915 0x2240f1800b0242) (w 0x24400281050452 0x78c037400b8d06 0x56c0448005020a 0x4140f180688047)) (q (w 0x2a015c089000a 0xac034816915be 0x22400281050006 0x78c00181688057) (w 0x2b7c0448005020a 0x1408281e30016 0x3a6c1c540418112 0x12c45d808b01ba))) (q (q (w 0xb9c5ec824b016a 0x2c0448005020a 0x11e02080550056 0x41400182890535) (w 0x136044800b000a 0x13417084630535 0x47c00281050006 0x1002026c089008e)) (q (w 0x2b042cc854f1ae6 0x48400580030836 0x1c141c440538112 0x1674036858d02b6) (w 0x18c5608573061e 0x4a408f806500ce 0x41c2cf8077054a 0x10c0fb801b00a6))))) (q (q (q (q (w 0x8e412582e10476 0x52408b85f1121a 0x15401581210096 0x2c2718041008e) (w 0x1340e880031ae6 0x1be0448005020a 0x1bc20581890449 0x7bc49e8d730982)) (q (w 0x7dc00d8053020e 0x8e412582e10476 0x52408b85f1121a 0x15401581210096) (w 0x414026800b03a2 0xc0208047000a 0x1534263406f8112 0x164c20583f50622))) (q (q (w 0x14c083806f0b32 0x92c17081f70036 0x243449e82390476 0x7440a481170be2) (w 0x11c090804b009a 0x22400281050006 0x10402a802b0016 0x47c1378064808f)) (q (w 0x35c4171801b0096 0xac005865f0cc2 0x76c03a80b500aa 0x22402381df0082) (w 0x8a026c005020a 0x4140e68041071e 0xc6b98047000a 0x8e0a4804d0112)))) (q (q (q (w 0x10402a826f0055 0x181400c8158809b 0x37452f82b30b9e 0x76c03a820900ce) (w 0x15400d84b103be 0x140828089008e 0x66092802b0082 0x76c03a80b50181)) (q (w 0x22402381df0082 0x62029c005020a 0x7dc242823b02e6 0x17bc48d85f1121a) (w 0x14c0458055067a 0x12c020801b0056 0x246c52f82a51ae2 0x6c19e80dd0bde))) (q (q (w 0x14c04580550016 0x66044802b0082 0xb40d481951429 0xcfc28984f909fe) (w 0xb8c240805f0712 0x2a8c10480b500ce 0x17bc532804300c6 0x133c24683a505d6)) (q (w 0xc4467c852500da 0x24f41f889911282 0x167c03b8c770be2 0x8c0ec80530116) (w 0xac2ba8e990096 0x106c083840b00aa 0x1d400580031696 0x22402381df03b6)))))))) (q (q (q (q (w 0x10400c8005020a 0x49c2c6815a805b 0xa9416d8ad30e02 0xc4467c806d005a) (w 0x2a8c4c881071282 0x1dc74c840b0836 0x642cf85751696 0x18c00580030046)) (q (w 0x76c03a804300ce 0x11c029808b03be 0x10400281050112 0xd345a540198056) (w 0x76c03a800b0cc2 0x22402381df0082 0x8e00c8005020a 0x342c05d8b2f00ed))) (q (q (w 0x10bc083899106d2 0xc205841b1546 0x10c02a80630016 0x10404480530116) (w 0x8c00d80190056 0x2d42cc800a805b 0x414044804703b6 0x17e0168041000a)) (q (w 0xf1c2478d9110f5 0x297c15985d10daa 0x4940a7891b142e 0x37402683690bde) (w 0x2c2be81f70996 0x22c03a820900ce 0x8c00d80a300a6 0x77c02f84ef005a)))) (q (q (w 0x41402381db0032 0x12c4c88089000a 0x35c402080550056 0x122a00cc0890016) (w 0x11c016801905b6 0xc400d40198112 0x25400580891696 0x264403482c900aa)) (w 0xb6c090811f00ca 0x640d7800b0112 0x238916 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127005874454574),(1,1581239),(2,1056815),(3,1089998115698114606),(4,8412526041763293757582),(5,2031745),(7,1925234),(9,38690238458685343916326967),(11,1094496220117393614),(12,1392769),(13,1982578),(14,1040450275608486082),(16,8043600154838469697559),(17,131955892396161),(18,4722911482202137485337),(19,1040432681274695731),(20,136905371951218),(23,136905372213377),(25,1794162),(26,12886147096),(27,896306371617738378730550288463),(28,1089998118584770729),(29,130872714015390714659536951),(30,21270183498708504413043594128787783711),(31,1080947482110386199),(33,16108003457),(34,4685796227187843842207020359032854),(36,73148646198845036336513074),(37,83566574952471),(40,131955220815985),(42,16107184182),(43,3506304),(44,117659959230615),(45,132505983844382),(46,1855566617682845761),(48,8043465012764586795031),(49,16107724929),(50,1121484828371329052),(51,16107184229),(52,16107184158),(53,75264524642109967430238414),(54,131957099864170),(59,131956026122330),(61,136905372328105),(62,14832697374),(63,3122240455364247197018398912235765101830021142),(64,376372761866721237085802717213),(65,8523368657784718016706),(66,65289927291486859166933138),(67,1085473624880914588),(68,1572993),(69,131951865372700),(76,5839020087),(78,117570471175457090184601610),(79,27506272499037494252396573),(80,3689646088055135944735),(84,7932964726946336424000),(87,35738154885145),(90,131953811882113),(92,1292560583664853021),(97,9187573055923462799541),(98,1121522765482541251),(102,71335294362919492103053487),(104,136904701501641),(111,1116998272918429726),(119,75264044855604722401665196),(120,9187505489833484738763),(121,14631010459),(123,9150666030035837517881),(124,931005871429500871621172723742),(126,119859652853791),(128,14631305280),(130,1425454),(131,14362787926),(134,9187505475537887125664),(135,12886179870),(136,72846340947973834647601346),(138,19193389082),(139,19193389078),(140,8634116679520659103951),(150,74962034455349436604751927),(153,136905372786883),(154,14905419600110310195234),(157,1053970417721925801),(166,9187564043226314096814),(170,14765711513),(177,6789226048229694758938),(184,1441220608355999799),(187,7302553858654747528935655724580934),(189,1753174),(190,119311441690744),(197,1121514518809354390),(199,3394610782210705539094),(201,136347294523422),(207,7084369463005371957271),(209,128654404575370),(220,136905372786861),(226,1116976274834137118),(227,118211393167499),(228,1116998272919207993),(231,1441187618913443865),(234,32946918352197635927457820),(245,576519582752784426),(248,8590188566),(250,166041960284207),(252,9150287690829002579996),(253,4612231017210325688349),(256,1062970472097210507),(264,1121529363693281496),(267,529893348547321948971647754270),(269,9187577559523358728420),(275,235850546364486),(278,59822521210098784730594229708680224808),(283,4722641233236931633177),(286,9187577558973267247304),(287,532510),(288,1572894),(290,316949224343263281998092230681),(291,1121528813870055577),(292,571983612963129092403693584410),(296,123617129618052973334986786),(301,132506856521949),(304,616567288468577162365918314690),(305,13208620921142909927527),(306,309521583996802982460376227874),(308,8560329705974331457736),(310,2434136759790973803798492227059736),(315,14631010331),(316,8043645190834743615543),(322,75264524642109967228846280),(326,1121523315305160857),(327,1558296054712647711),(330,7383693401798483610300882081964076),(333,8486322025807343861928),(349,12885393438),(351,106113609998393),(352,75264118800223498885726402),(354,990912320115400731),(358,50033282596895),(360,1080992561818869790),(361,8523229028602338467990),(362,21475369016),(381,86445797025779051504599071),(383,1121521664561520797),(384,15705260147),(386,12885360670),(396,1089972277175771305),(402,1116976276444995614),(405,68723839066138),(406,8412710711339724832925),(407,70373106507805),(409,972895730905047175),(410,8597218685024632193230),(414,19193389085),(416,1121528812863561843),(418,1612345298024603689),(423,8590811183),(426,1024065),(428,113812742455435),(433,75264524642111064458494120),(437,563013732679901244),(441,121509928083654),(448,1360215743211765807),(449,8670996654669971448011),(453,2066283055127776673814),(456,21475369020),(457,1117020816128934048),(460,28723617905),(462,13892771975),(468,35738154688534),(469,12470404365078758055954),(470,8412584595705812050080),(471,9187564043223428407462),(475,8590467132),(479,1089988771796639890),(481,117657945956491),(483,921139219441970303187357696050),(484,1026941124584145049),(485,132504171708576),(488,8523382168583599734931),(490,4612095881731364872214),(492,117269494126181939113377821),(497,8590188570),(498,1053956124540526727),(499,8043465029807218630713),(505,132504104607790),(506,1540279456911376406),(507,1540278906820018198),(510,576524531696025650),(513,74962034874235885305725080),(518,34759864332729215900639254),(522,9187505488733838868674),(523,8412692696941886718105),(528,136905372663977),(532,9187505488733100589209),(536,576519579531337754),(537,562977443292618774),(539,157236001497113),(540,14429716633),(541,8120705079),(549,576496490189676566),(551,576496490122567705),(552,4722884447410435317786),(556,11437526291493953937430),(560,8590680095),(564,12618117929805699014681),(568,1026942224968188046),(584,194620672491619),(586,576510783773728793),(589,864757656761294912),(590,16242262243),(598,1974501),(607,563016481593032760),(613,157232243384342),(618,576491542320398358),(626,1121529363625943209),(635,63145347830456800377835441619514777626),(638,4722911466257004249113),(644,3383424),(658,131957302050988),(668,120410416210059),(673,4243142980910794924061),(674,3539072),(676,3440768),(683,3408000),(685,3473536),(693,118211593576471),(694,13892935819),(695,1360215745762869295),(701,70372099964954),(715,1121523865061097589),(717,1121530463204606105),(723,1292583126337929242),(726,70370824765462),(732,940939013525417482116043333661),(740,14351864145614343323654),(741,120410415939723),(742,9187564044875917459677),(743,14315123789751604543522),(744,15089887040847405711394),(747,1026942225773822146),(748,576524531696156754),(749,3547451),(751,70373106745400),(753,532509),(754,3449113),(762,157244793782303),(765,14794739135668052885538),(767,563016481593065532),(768,70372771119130),(769,111829881547431942942285874),(776,1288059732078338073),(778,3547439),(780,127558852591655),(782,3383607),(783,70375656841263),(784,125357345972377),(787,3547447),(788,1414199005826768925),(794,188022327369750),(795,80273610948675),(801,3547457),(803,1026940025743884441),(804,7505090787060779112545627602010162),(805,3506368),(816,1121529913448865973),(818,1597518),(820,9187573055923462529205),(822,3318099),(825,80273610948638),(829,10552402351323936718903),(830,3514711),(832,576523978249003034),(836,3514715),(838,1044962122311065775),(841,136904768413849),(846,119857237458975),(847,1288149350664626198),(848,3449191),(851,576527279736946744),(852,136904701403248),(857,8634112159971199967296),(863,1121521666239250592),(864,8590467128),(866,3481963),(869,3449203),(882,175930249584696),(883,1288077325875011610),(886,414381198463459350),(966,981864992377716826),(973,9187568539678377894089),(979,98967590600828),(1095,3383583),(1100,11437373169657520209951),(1103,3449209),(1105,118761685901447),(1110,3088695),(1116,3481959),(1123,127008023109834),(1127,68916594069877852527411339),(1128,113813010735243),(1129,3547423),(1134,13892698183),(1138,20267753519),(1139,166041960693790),(1149,2629947),(1150,14765531289),(1151,1121523864993988761),(1162,1035947225669820618),(1165,3416379),(1168,80273610948732),(1169,864771402066083904),(1182,3449175),(1194,1040432131183337622),(1195,3416445),(1196,3514655),(1199,16711983319),(1208,3416411),(1215,127008023109774),(1224,131951596937240),(1235,1040432130981970062),(1237,10469515325),(1243,15503745190),(1250,1053905541636317214),(1268,3383667),(1273,118761685803158),(1274,1695939),(1289,247607957162471252242194317318),(1296,1121528813870129327),(1298,13651153631026661179442),(1299,4685796227187843842207020426387478),(1303,21475860545),(1318,1666395090623021111),(1321,2066283061724846440470),(1327,1414193508939915290),(1330,3416427),(1332,1121521664561250461),(1339,129205501902912),(1344,864776898751234109),(1348,1121529363693240532),(1350,1310813),(1361,1121521666105114818),(1371,1441222253865271325),(1373,1094495120471548054),(1378,8892199938323725557814),(1385,3210003707894929006617),(1386,136903627784342),(1390,13356005721448725102666),(1391,136905372786864),(1392,157236269932566),(1400,1040449725517127830),(1406,1085494518957400233),(1426,1802329),(1429,75264635363109006095343816),(1430,16711909591),(1431,1035948325181448397),(1433,1116992773347090489),(1443,1040455772629491847),(1444,1121530463808970968),(1445,1121529912375124149),(1463,1040450275608510671),(1464,136905372827879),(1471,14020102025498287898653),(1480,113813010899083),(1482,1053962173465329862),(1484,132506856521932),(1485,1044962122311327951),(1486,123623216985055448724135946),(1490,132506856513737),(1496,1026939475719635101),(1500,100067437764751),(1504,1053938531213361290),(1521,16174129257),(1522,1666456664482406450),(1527,9150666051479267508390),(1528,157236001693727),(1532,75264561580636860640370904),(1533,14765531293),(1545,1040451924875927757),(1549,75264524660127665212825794),(1550,129206509420683),(1557,14020088512500852293692),(1560,111230362982074064168689772),(1562,1026942225639629000),(1577,132506856292457),(1580,1040455772629557383),(1585,1085489020795371696),(1596,932356185218171014),(1602,1666395641519816759),(1604,1396179110161997846),(1612,1040432681274695830),(1616,58827899027503),(1618,1040455773166624934),(1621,13651113095329869389879),(1624,1396179110161997862),(1625,125908511481958),(1627,1657391190910009447),(1629,73148498413213370851410063),(1631,9150404801458388541468),(1633,1121528813870399654),(1654,98967590600734),(1656,864790096045736000),(1657,113262583488576),(1671,15369617521),(1672,121510666248348),(1673,119860257620124),(1678,1040445325188653191),(1686,1121528814205984944),(1694,1630362445917470767),(1695,16106774558),(1718,15771516958),(1720,136902151209113),(1725,157235464626202),(1726,19193880607),(1729,7651147806),(1741,16175112368),(1751,1121530463808970936),(1765,819740354534367366),(1766,1058442681200779430),(1767,14698610891),(1775,9150675030637351862389),(1778,124806650757288),(1779,74962256293718160435437736),(1785,1288135052383223863),(1786,1121502422705234089),(1798,1040432681274720431),(1815,1026919682631098536),(1822,828762948898177171),(1823,119857236664347),(1825,75264524642109965081100456),(1836,963870386016215063),(1840,11437499296285676986415),(1852,828762948831068275),(1856,136905573728409),(1862,14698422429),(1864,136905372786797),(1871,106115489833017),(1878,932341891634348167),(1898,83568722632727),(1902,7158165463545855164550),(1903,131955221332032),(1909,1121528813870317752),(1910,8043744286519219970071),(1917,1121529912375025817),(1918,13208332681419566997542),(1925,1026919682966642856),(1935,157235464626205),(1936,16107815036),(1952,19194921084),(1954,119855089180699),(1968,1040450275608486038),(1973,132506654875817),(1983,1117010368755138712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400692 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x61c0fb80b90995 0x2d2c00d802b8032 0x12c6fa82e11e16 0x35c408f806500d2) (w 0x10c011810d00aa 0x1408280190016 0x144440402d8112 0x17bc48d82a1056e)) (q (w 0x61c02a804b0996 0x1a408f806501ba 0x35c400c8043021a 0xc6044800b0046) (w 0x1060a781571425 0x16403c83dd0119 0xe6c02088730232 0x3cc376818f0692))) (q (q (w 0x3ab4490859f00ee 0x207c24184550062 0x246c0a482a1056e 0x17bc1c5801b03de) (w 0x132c06e802b0102 0x6940cc819b00da 0x92c05a828305ba 0x194034804b005a)) (q (w 0x8c6b8810d023e 0xc02a80670086 0x2c0448005020a 0x3ba011c019030e) (w 0x2c17382e5035e 0x2240f18d9b0032 0x2c0178005020a 0xa2011c023005b)))) (q (q (q (w 0x22a014c00b0a76 0xb9c152811f15a6 0x41c00c818705c2 0x10bc4c880890006) (w 0x1fa017c00b0046 0x1dc04f881f0bca 0xcfc15b81290be2 0x2b4c04086110b3e)) (q (w 0x47c240808b06fa 0x6bc0d881b3075a 0x92c05a8283034a 0x12c1b38991005e) (w 0x10c0348aa3085e 0x2c031805500ce 0x8c2058019030e 0xa40448003020e))) (q (q (w 0x22c56980688053 0x640c382a50586 0x26440448003020e 0xc60058023085e) (w 0x16740d185250401 0x2a8c018810d0902 0x76c03180431c5e 0x1408281e303be)) (q (w 0x8c00c800b0112 0xbe01780688083 0x2c20d80410051 0x150c04540298046) (w 0x6bc1d6811f00d2 0xbc12580b50506 0x154021841b020e 0x2c0448003005a))))) (q (q (q (q (w 0xa400d80230032 0x22c0158068805b 0x154014801b023e 0x106c083842f007e) (w 0x78c001800b0046 0x2240028105005a 0xa401882e28053 0x2d400c81df1c5e)) (q (w 0x8c20d804303b6 0x41401681e30016 0x7c4002c089000a 0x6600283b68017) (w 0x8e0dc80c306c5 0xb3a014c00507c5 0xab414f402b800a 0x7746e6402d81da))) (q (q (w 0xc62ba801a805f 0x127201fc55d0035 0x153400d40418a76 0x11e00285868087) (w 0x1602026c0050afd 0xecc00d4051800a 0x15629d83be80a7 0x6a02cc0050b5d)) (q (w 0x14225405f8406 0x19629d8a8880c7 0x13f2033c00509a9 0x142844069800a) (w 0x1be002854480db 0x155a039c0050a91 0x1402b4075800a 0x1de002855a80af)))) (q (q (q (w 0x16e203cc0050af5 0x14ec5fc407f800a 0x22629d879a8103 0x289a045c53b1975) (w 0x14ec108408d800a 0x24e00285d88123 0x139204fc53b1bbd 0x1430040a38a76)) (q (w 0x2ae00284f6814f 0x1a02059c0050c3d 0x1434e40b5800a 0x2ee00286a68173) (w 0xc6205fc00516fd 0x1436040c18a76 0xe629d80388187 0x6a063c0050491))) (q (q (w 0x140224017802e 0x33e0028450808b 0xcba069c005156d 0x1424a40d5800a) (w 0x36e002844e81b3 0x7aa071c6610035 0x1461840ef800a 0x3d600285ac81e7)) (q (w 0x58a07dc6690035 0x14ec32440ff800a 0x12629d80488207 0x177a084c00507f9) (w 0x1410b410b800a 0x44e0028430821b 0x1182012c0050049 0x141224119800a)))))) (q (q (q (q (q (w 0x47629d82608237 0x6a07cc00501f1 0x1411b41279576 0x1e29d80068253) (w 0xf2009c0050025 0x141a7403d800a 0x8e011801a800b 0xb5200dcefb0035)) (q (w 0x2ac150412f8c72 0x2ae073845f056e 0x3bb2073cb330185 0x12a098c08f12aa) (w 0x60c09d41378242 0x1f1c0fb80488273 0x44e0fb81128277 0x15c4ac833d0eb5))) (q (q (w 0x78c0a6413d8e6e 0x1f4c310414195be 0x1620a3c13d0f96 0x54e2b08c2b03aa) (w 0xb9c562852b0fb1 0xb8c15282c300b2 0x1340a381c9023e 0x1b412586d90dd2)) (q (w 0x102c2be8561097e 0x3964005413d827a 0x1f7420d842f028f 0x4f63ef875b027a) (w 0x6a0abc3550fbd 0x51c3ad401b885e 0x47c1968bfa828f 0x56407387c682b3)))) (q (q (q (w 0x39e3e587d3028e 0x122a031c08f00c5 0xd543e34147827a 0x51e3ef8147023e) (w 0x16631d895700b1 0x56e07680330fa1 0x1f7a0aec46b002d 0xbfc3e3815b0656)) (q (w 0x51c3ad87cb0fa6 0x1f4c31080e682b7 0x4ba073c15b0f96 0xe8c084412f911e) (w 0x16002810482b7 0x1b44355822d078d 0x93412985fb0ba2 0x58619e873682bf))) (q (q (w 0x1ca0b1cc530099 0x99c06141678d96 0x2d24110836282d3 0x5ae0f081dd1dd6) (w 0xd020b6c2570055 0x1fe2035c28500d6 0x4220b7c9ab1502 0xe8c05a80cf0b56)) (q (w 0x5f403240cf83ee 0x12ac186830b10ca 0x64156886880cb 0x50c0a2813f19e2) (w 0x5d61aa87a682e7 0x176c3148e8d0e8d 0x1f4c01981f700de 0x173a0bcc1730006))))) (q (q (q (q (w 0x20e404e8cb3029e 0x19c15a82b1032a 0x29c03c82351132 0x1f4c403878f093e) (w 0x5cc001806f0c4e 0x19e0bc884701da 0xfc1cd8a8d051d 0x47c25784a903de)) (q (w 0x5e442380ab0e8e 0x1b4374807512e2 0xfe0b9806f0bb6 0xfc05382bf00cd) (w 0x2ac1808747023e 0x13d40bc884701da 0x1bc2ed806d0dd2 0x33b40b9807512e2))) (q (q (w 0xfe0a28143027e 0x1d1c1528e9f00a1 0x3c03f80b5013e 0x1f4c0a1813f028a) (w 0x1b437486d910ca 0x19426981730006 0x25c441c895f1966 0x1bc03a80cf0bb6)) (q (w 0x12b442e80030fa6 0x21640768173001e 0x33b40bc8847007e 0x21a40a28143027e) (w 0xfe256885d1a1e 0x2dc2f186210e5d 0x1d7403882f7003e 0xfda00fc03f0006)))) (q (q (q (w 0x1d94039893d11ba 0x7e00f808f0736 0x19659681c700f9 0x1da422a82650eed) (w 0x1dc424187550ebe 0x71c02d848280cf 0x194033877480f3 0x19cc03c80030eba)) (q (w 0x7c1fd80710666 0x71c4678388803f 0x3b42d34065807e 0x23c005406795c2) (w 0x2f200fc01f00f3 0x27600f8071073a 0xfec038801f0109 0x30743394085813a))) (q (q (w 0x23c04280ad0016 0x21604e83ff00e2 0x1b2c1cd89c51499 0x228c339409f80e6) (w 0x1db404f805300ca 0xffc1fd807105ee 0x7c3ad8085013a 0xffc1fd82f70106)) (q (w 0x15ba00fc079013a 0xfc18740538c2a 0x1e601f841680e3 0x2a8a041c03f1655) (w 0xfc3234085807e 0x27e01f85cc813b 0x1052040c03f0101 0xfc21440ad807e))))))) (q (q (q (q (q (q (w 0x2f601f8c1a816f 0x30d2067c03f1761 0xfc534413f807e 0x3c601f80f08287) (w 0x175a0a2c03f0705 0xfc10d414f807e 0x2601f800882e7 0xbfa0bcc03f0c41)) (q (w 0xfc785417d807e 0x60e01f82c082ff 0x11c2088c03f0221 0xfc08e4185807e) (w 0x62601f8362823b 0x1afa0c7c03f0791 0xfc0114195807e 0x56601f81588047))) (q (q (w 0xf6201fc03f02d5 0x38465085c9055e 0x54408981f701ca 0x26c22c40e18296) (w 0x396052800a8137 0x12d426884cd0ed9 0x11a405d81490622 0x189c384825d0136)) (q (w 0x26e02b867d00de 0x26a089c3910eb9 0x26e2be8765064a 0xbb4082819101dd) (w 0x7c7b040ef85e2 0x11440d414b96de 0xcc1a88041015a 0x1c546e5880308a6)))) (q (q (q (w 0x23c00f80c900ce 0x8ac17782e905da 0x1d7c0a5840b064e 0x18dc1e88802803f) (w 0x7c4bf804f059a 0xf2c17782ed0ebe 0x1ffc174814b18c6 0x7e0f18d1d0132)) (q (w 0x1fec022c22700ad 0xbb417580ef003e 0xbac022401f89ea 0x207a022c7fb05da) (w 0x19fc3218067945e 0x1f843af80a50c6a 0xb344014099803e 0xba417680791826))) (q (q (w 0x1c5203cc14b05de 0x2643ff807901b6 0x1d7c00f87e1008a 0xb342d08802803f) (w 0x7c40782ef05da 0xbbc1788a4c803f 0x7e00f875e808b 0x11600781670089)) (q (w 0x1b1425b8be309f1 0xbac03980770d42 0x7c40582f105da 0x207a00fc045101e) (w 0x1e603b86c515ba 0x203a04cc41b0295 0xbc4176804500f2 0x231a00fc01f1026))))) (q (q (q (q (w 0x19c3f04045828a 0x190c00f87c90006 0x4bc08a401f80de 0x4ac77e879080cf) (w 0x38f473c4079824a 0x32606b8028815b 0x28206dc01f1739 0x7c01e40a1803e)) (q (w 0x3be00f8152807b 0xaa00fc01f01c1 0x3140c140e18c72 0x496469806e818b) (w 0x4ae1c882990385 0x25643218615022a 0xd62097c64b00de 0x2e440024145863e))) (q (q (w 0x5e4392400586ba 0x3543a5817b012e 0xc3f882ad0752 0x2bc41d8806481ab) (w 0xea404780d5064e 0x21ec3f882ad0ede 0x160018011000a 0x239c08b808f0115)) (q (w 0x15c03789590c2a 0x14019800d009e 0x62002c5a10b96 0x5140a7401982de) (w 0x152008c5390022 0xd6424183f9079a 0xd7400684530066 0x14c037400d8a72)))) (q (q (q (w 0x1429c81050b42 0xd74468800d0022 0x2b42688262800b 0x5941d7400d8b32) (w 0x14e06b80f48023 0x3d202acf450229 0x2482032c0a7045e 0x151a045c92306aa)) (q (w 0xb4c64c40a78966 0x297c47d816c81ab 0x5461aa8832828b 0x4fc0f388c70725) (w 0xf2c20c841b0222 0xdfc332848b0912 0x4fe0fd81f88223 0x54e25f856b1911))) (q (q (w 0x1dc20b3cbc10209 0x6040bf40f981f2 0x2d20b5c1d703b2 0x4b4443416d84ee) (w 0x2ce0598104825b 0x4aa0bfc5610099 0x1bc30a806d0c72 0x6060ee81048257)) (q (w 0x412057c2ad015d 0x2884082407b80f6 0xe601c8de68307 0x134402388ad1961) (w 0x65e1aa8852808f 0x2320b5c16b1931 0x3540b5408d8622 0xab452f416b82ca)))))) (q (q (q (q (q (w 0x66e3fb87dd110e 0x18e149806301a9 0x1b92063c08f018d 0x38fc7a2817907ce) (w 0x1bc32188050052 0x35608c88510fd2 0xf54016824b004d 0x9e57085ef1236)) (q (w 0x9a016c2ad0289 0x9e07682ad018e 0x41200ec0450039 0xdcc5ca4027804e) (w 0x31e04b8712808b 0x2e6c2058149008d 0x19a023c14b194a 0x4bc082406781da))) (q (q (w 0x4ae09580288233 0x1ce20a2c355110d 0x67623587f90866 0x1f7a0d0c5a101a9) (w 0x37452f819b0bfe 0x1bc08585db197e 0x10401c81188337 0x239400341198342)) (q (w 0xa72003c06f0c2a 0xd5443d41a3831a 0x5940568edc834b 0xf4405481c8815b) (w 0x1f1c3fb8005008e 0xaac03280d2808f 0x196036863901ba 0x62054c0e502f5)))) (q (q (q (w 0xd2069c0d508d6 0x1d4a072c15502d2 0x1cb4014817901ba 0x13413385610053) (w 0x1b436c8b250176 0x324229404d89a2 0x9a402682f705ea 0x5145d280d301ca)) (q (w 0x13606a81a10082 0x10401c812b0209 0x1fc2026c1a1009a 0xcc0d0804d000e) (w 0x32c031400781aa 0x316400280ad0496 0x1224241804115fa 0x27d40d08ba5029e))) (q (q (w 0x172026c00701aa 0x2e6404e84d102fe 0x31e202ec6d90816 0x512031c00506a2) (w 0x134031806d00ba 0x2e944fa814f0906 0x1c0d0804118b2 0x18c0b1404d81aa)) (q (w 0x1b40df85610db2 0x1343fb80010ff2 0x2e940a784830816 0x10462c80d513ea) (w 0x7d2003c0070342 0x136037861506aa 0x18541c080070231 0x1c01c810500de))))) (q (q (q (q (w 0x35401981a10082 0x11ac0b7819a800f 0xe600380d508aa 0x1760bc804b0015) (w 0x18e0038019028e 0x208422980d70059 0xbdc17a881d0f96 0x1c06a803900c6)) (q (w 0x1ce2016c0d50066 0x1f943f18f1f00ba 0x1c02b89590f8e 0x95c0964039805a) (w 0x234206406381ee 0x120c0bc840b0392 0x10cc39c80a50082 0x11c0bd80a5033a))) (q (q (w 0xf40828b471246 0x1402081f70ff2 0x1dfc3f180d50072 0x6843f887f70fd6) (w 0xcc003802d0f8e 0x256402a400581aa 0x13ea003c35500ae 0xf1a016c18d0a2a)) (q (w 0x174435c86d5052a 0x1cc36582a70552 0x1d240bc87228073 0x5e40b4872c807b) (w 0xa2023c82102de 0x2084023810b04ce 0xaa014c355110e 0x5ea015c50f00b2)))) (q (q (q (w 0xa43fc4047883a 0x17fc1e280ee80ab 0x45407680dd052e 0x68402486b30126) (w 0x15403686e90ac2 0x15c4ac87eb0fee 0x412014c0050052 0xa4019405587ca)) (q (w 0xab41b5402981aa 0x8e210802280b3 0x20608e841f0101 0x302046c41f0681) (w 0xcd42c8409384fa 0x157c0158d2c813b 0x2d2401f82ad0496 0xae09e87df1dd6))) (q (q (w 0x63a05dc1370915 0x4946bd40c18242 0x108c6be80208193 0x2c052817b0296) (w 0x32e216814e8043 0x34e0bc811f0805 0x2ee05d841d0095 0x35600180410281)) (q (w 0x58405480bb0015 0x3a34001805712b2 0x3dfc19d825a8153 0x44424581950912) (w 0x29402340bb8182 0x56406940478096 0x39a069c11f0286 0x245202ec00300ba)))))))) (q (q (q (q (q (q (q (w 0x12240228185070e 0x2e2022c1110916 0x114a02ec0a900ba 0x374402873d08d6) (w 0xbd417b80d701da 0x11c4f9817a8153 0x256407a86e7011e 0x1f2c05cc0a900ae)) (q (w 0x54a02ec00300ba 0x5ec248869b04a2 0x56c2a382b50736 0x12c42b08013144a) (w 0x1b2c037862703ee 0x4e45f7401380e6 0x2ac6c140d78992 0x21c14d40e58e5e))) (q (q (w 0x64408281e30006 0x6e40c44087830e 0x38e06a84dd01c6 0x158465880a700a1) (w 0x1c22028c00f03ee 0x32ac12e817b0872 0x4fc0c980f9023e 0x1b436c87750eee)) (q (w 0x1743b880730d96 0x1742d08767001e 0x27140c98c84814f 0xb4465b40ed8eda) (w 0x1dc43b687770eea 0x3be03686bd00ba 0x3ba065c0cb11f9 0x5b400740a7814e)))) (q (q (q (w 0x1fc0be872e81df 0x3c2d087670eee 0x176c3bb83990d12 0x1dc403686e900de) (w 0xadc077407f80ba 0x1d8403f40ef8e5e 0x2a3405f407f80ba 0x1ddc168817d0e5e)) (q (w 0x2b74162854a81ef 0x1b2c4e281f7016a 0x1dbc03a8a6500e6 0x2fc3b384550066) (w 0x47c39780ab056e 0x1ddc3b782d101ee 0x1a2402e87710eda 0x1ba403785db00ae))) (q (q (w 0x1d8403fc07f00da 0xf2a053c05d014e 0x1743b680b303c6 0x1c2412e80508167) (w 0x1b6436580b30242 0x1bc03680730c4e 0x1743b687770eea 0x2ec02240b3814e)) (q (w 0x11408f80e4808b 0x1dbc3bb80570d12 0x1b4374806f0bb6 0x17403986cb01da) (w 0x43400b8bfa808b 0x1d9c055872f02f2 0x3b402287630066 0x1a242ed86e90d96))))) (q (q (q (q (w 0x15c037806d00e6 0x1db43bb87750ede 0x29c059800300ba 0x1f200bc05d0ec2) (w 0x50c24481951a26 0x1ddc2d080ee808b 0x2ce02e8045023e 0x1dbc0fb80870539)) (q (w 0x1cbc15b806f0bb6 0x1d9c019805d0eee 0x176c374872f0156 0x1bc036811f0d12) (w 0x1ddc3b7804500ae 0x1d84022c0b300ba 0x5e02e80a7002e 0x564384811b02f5))) (q (q (w 0x16843b3813f02f2 0x1dd43b887770326 0xca043c05d1ada 0x32c384825d097e) (w 0x17424587770816 0x26a053c05d0eea 0x2ac397817902b2 0x1ba405387670eee)) (q (w 0x1a2403785db00da 0x1743ba876f00ae 0x32c40a480d68137 0x185447380330082) (w 0x1c2412e806f0c4e 0x1743ba809b0242 0x1d9c0558776814f 0x26c08f872f014e)))) (q (q (q (w 0x1b434485db0dd2 0x21c3b7805700de 0x412043c05d002e 0x594082409b83c2) (w 0x13e02781048167 0x41205ac1990209 0x1a3408240bb934e 0x32e0df8e42817f)) (q (w 0x532066c0cd0209 0x2408240d7837e 0x39670681048013 0x41201dc03b0209) (w 0x4c4082402f805e 0xfe01f810481ef 0x412008c0110209 0x5ac08240938126))) (q (q (w 0x2b6056810481f3 0x32aa015c02b0209 0x92c07941058326 0x189c03686bd1912) (w 0xdac2af803300de 0x1cbc0908ed5056e 0x2640be8195020e 0xc053877105a2)) (q (w 0x168402e876f0ec2 0x64c0128774814f 0x120c205803301aa 0x3045d28709029e) (w 0x1743b08777014e 0x3ba012c0170b42 0x41c3bb810502fa 0xc3b08767003a)))))) (q (q (q (q (q (w 0x3c03986cb00ba 0x2aa00ec025002e 0x1cbc37486890bb6 0x34c036805700de) (w 0x1d843b787670eee 0x7600e802500ba 0x1a412e81530ec9 0x1d9c1cd80c10e12)) (q (w 0x35b40fb8013144a 0x1cc31386cb002e 0x13d43ba877700de 0x9602e87690eaa) (w 0x34fa034c04500fd 0x17400e876300ba 0x157c5f280ca803b 0x28c00e81730306))) (q (q (w 0x1b2c0348d6d03ee 0x174001802500e6 0x23f2012c05d0ec2 0x21c5d2805d00fa) (w 0xea034c017004a 0x189c658801f07e6 0x47c39782b70066 0x1ddc384825d0912)) (q (w 0x1d543b4876f0eea 0x1745d2814f00de 0x1a400b8025010e 0x2ac5fd872e803f) (w 0x1dbc3bb805b0ece 0x15c344806d0dd2 0x2e9400f806f0bb6 0x5c012805d010e)))) (q (q (q (w 0x38a00bc05d0ec2 0x9400e80451ed6 0x5e02e8761002e 0xc00b805d0eb5) (w 0x5e0a287f68007 0x18744f4889f00a1 0x1ddc0b886390c7a 0xa406f875d0eda)) (q (w 0x5a00ec22b0006 0x37ca00bc01d0006 0x12842a3401d8006 0x13442cb401f894e) (w 0xc441cd84bb0212 0x8ec0478407080a 0x1cc350806f0c4e 0x101c18e823c804b))) (q (q (w 0x10141cd81090abe 0xc04a87130846 0x23c1158899020e 0x5c03786271912) (w 0x108c389403b83ee 0x2c1188095004a 0x7dc115801d020e 0x1fbc00b806f11a6)) (q (w 0x7612580030eba 0x189c00187ef1cc2 0xd547a0402580de 0x94022c06f11a6) (w 0x7401d40258b42 0xc76f80030eba 0x742d08044803b 0x1ddc1568112803b))))) (q (q (q (q (w 0x11c09381068077 0x2c115808f014a 0x1460b78390808f 0x14d200ec01d001d) (w 0x17628e8353019a 0x18cc05289590d3d 0x9dc6888a5f00b6 0x41c0478ad480d3)) (q (w 0x92c0fb806914a6 0x38fc1ed83cf0b2a 0x16c067807102de 0x214241822b0682) (w 0x16841bf866500ba 0x3c0018017003a 0x402012c00f004a 0x4a40e7405b8006))) (q (q (w 0x18e43bb872d04aa 0x234062405d80da 0x5e00b8025003a 0x41c2d0867b0fd1) (w 0xc03788d3002e 0x7c05040178456 0x1ddc03986cb03ee 0x3c00b83550f4a)) (q (w 0x1fe40098a76802f 0x1fac3bf801709ea 0x4e00187f70006 0x18e421d8a2f110d) (w 0x3c009801d80da 0xc010875c8027 0x1bc46980170456 0x862d080450026)))) (q (q (q (w 0x84012c0031dbd 0x41a010c5a1008a 0x24424140458836 0x5c26e8133017a) (w 0x3e00780210026 0x14a009c35500b9 0x5e423584530096 0x152c19f87390736)) (q (w 0x1fc43598add0c52 0x1f8c3fc87f30eba 0x1b2c03785db0006 0x3c03a8a6500e6) (w 0x19401e401783ee 0x2034061876d04aa 0xf605c87608043 0x12e02e80af0069))) (q (q (w 0xf4001817900a1 0x64a01ec06d0c72 0x12a028c0030052 0x5e00b8003007a) (w 0xf60838bf10075 0x30a025c35510e5 0x3c115800300c6 0x41c044808280a7)) (q (w 0x1762a386030abe 0x4ec02e85610fed 0x1fe43f487f10d66 0x18e03986cb0fde) (w 0x151c028805d032d 0x1cc3658021091e 0x5c0fb8063034a 0x8600780030456))))))) (q (q (q (q (q (q (w 0x166a028c41b0139 0x12dc125827909a2 0x40c30183130186 0xe6c2af8051020e) (w 0x8ac247854b0a8e 0x7dc03986cb0d42 0x1fa401b87f080a3 0x1fbc3fc87f30fca)) (q (w 0x14c028804a806f 0x5c0108037034a 0x3c001807514ca 0x8601480ec802f) (w 0x8ac001800501bd 0x26467940058186 0x1d740148bf1020e 0x5c11580030fe6))) (q (q (w 0x1dc201bc06f11a6 0x23c005877700b2 0x157c084839b15aa 0x92c0fb80351d02) (w 0x1401e80c304aa 0x8ac0018037034a 0x234c0368639002e 0x1fa2002c00f00de)) (q (w 0x1ce405580178066 0xc014875c806b 0x1fc40028034806f 0x176c03686e90ff2) (w 0x3c02b868900de 0xc3f181790006 0x1d7406c8016806b 0xd40018713000a)))) (q (q (q (w 0x5e1aa8752800b 0x1405c806502f2 0x16002823f0026 0x19400b81790025) (w 0xc1c040138172 0xe40d1815e802f 0x1a8403785db091e 0x7dc00f807514ca)) (q (w 0xd612980730d96 0xe63fb849b0091 0x254083818b0e25 0x8ac6448899011e) (w 0x3a41d5403d83ee 0x25406c866d01ea 0xd141368bf1026a 0xb42a5839b007a))) (q (q (w 0x1fe43ae85670ad2 0x1fc402487ef0d66 0x1bc31388d30efe 0x15f403a8a650d42) (w 0x1cc36581f7003e 0x1e9401a8872803f 0xe2016c0c306aa 0x3c00181f7003e)) (q (w 0x3c0018020803f 0x842be802c8043 0x7c0d280050a52 0x7e00780730d96) (w 0xc3ae804701f9 0x8fc009801f803e 0x7401b4013803e 0x3bac0cf8044803b))))) (q (q (q (q (w 0x32c411d824b048e 0x1040fb8cc30292 0x186411c401f8456 0x36bc1fa824b0622) (w 0x10bc0838031033e 0x27c5968cf10816 0x6e429b809b007e 0x7426e822b003e)) (q (w 0x19f403786270026 0x3c002800300ae 0x12347488d3c803f 0x1d4532801f01ae) (w 0x1411580030fe2 0x7e00e8013001e 0xd441c640218186 0x23fc05b806b0602))) (q (q (w 0x3bac56f872d1772 0xd54061824b04aa 0x137429486a90456 0x3c0208cc3003e) (w 0xb600e8013000a 0x2b7c0c0809b02e9 0x841258daf0062 0x7c0098005003a)) (q (w 0x10c6d7401f805a 0x35c02080210496 0x8ac0098005003e 0x1f1a002c00f003a) (w 0x3e002800302ae 0x2cc05d856d02cd 0xc00380fc8027 0xc12085a1000f)))) (q (q (q (w 0x7140bc872e803b 0x1d8415d83050556 0x7e00180290eba 0x8605883b915a9) (w 0xc041c680f11b9d 0xc045402d803a 0x9fc0634031809e 0x1fbc3ae800d0016)) (q (w 0x1cc35080030fe2 0x25c372872c806b 0x34005824b04fe 0xd402581a50076) (w 0x1cc04286430d42 0x840bd8b2f00de 0xb41808031002a 0x3c02a8003003e))) (q (q (w 0x1c120400b803a 0x1e00580030066 0x2e08b8d7d00c1 0x163c06781230915) (w 0x2fc02780ad04fe 0x26dc00180410026 0x3c00e80550166 0x36003801f01a2)) (q (w 0x6c217828d0011 0x2ec0b383c3016a 0x392004c0b301f2 0x248402f80670496) (w 0xea2009c00110a6 0xab43c6805f01ee 0x8fc0008013004e 0x340198009009e)))))) (q (q (q (q (w 0x1c000801f0132 0x1e007801d00aa 0x1bc30a804d002e 0x362d0805a8013) (w 0x1c006812b047d 0x902003c0070012 0xc00c40098006 0x3e0038024801b)) (q (w 0x3c1aa80071e41 0x5e40e280c2801f 0x43c00180290eba 0x3fa009c0030052) (w 0x1ce413f80dd02de 0x5e400280030f8e 0x540bc800c802b 0x11ac596400d8026))) (q (q (w 0x5600980030202 0x1f9400a8f1f0e71 0xc003806f11a6 0x5421b817a802b) (w 0x34389806f11a6 0x139c04840158006 0x1c59680c502ba 0x65200bc41b001e)) (q (w 0x17d400980030246 0x5c03788d3001a 0x1c0a840178026 0xc4c35581768033) (w 0x1c8c06d871f0e4a 0x35ec08b80eb012e 0x1bc469800f0a52 0x5ec03b88b900f2)))) (q (q (q (w 0x2c2be80190b42 0x660bd806f11a6 0x234c00c80330015 0x54006801300de) (w 0xbea005c01702f6 0x256409780070006 0x22006c0030c96 0xbc6f2400b8016)) (q (w 0xc00087c6802b 0x540204001800a 0x2fc00880b30126 0x3c002802a8023) (w 0x3c26e80110002 0x223c12580e08003 0x4f4155833d1dd6 0xc3e380e70e6e))) (q (q (w 0x2cb2008c00f000a 0x4c005800f0102 0x54006817a802b 0x137400080110d26) (w 0x6007800b0026 0x48c0c480fb01cd 0x6e4002800300f6 0x2dc41bb8489085e)) (q (w 0x4c0078023010a 0x106c217817b001a 0x2c00980010046 0x322000c009001e) (w 0x1c00087fd0152 0x10ec2 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h29 h31 h55 h59 h79 h95 h112 h125 h126 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2400692 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4082,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1271,(R (R Z2217 u111 111) u123 123),Z3495⟩,⟨⟨Z472,(R Z4164 u126 126),Z472,Z472⟩,Z1432,(R u112 Z2474 112),Z3733⟩,⟨(R (R Z695 u6 6) u16 16),(R u98 Z1732 98),(R u125 Z2731 125),Z3886⟩,⟨(R u82 Z1007 82),(R u40 Z1959 40),(R Z3093 u59 59),Z3988⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4102 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1329 82),Z2258,Z3575⟩,⟨Z529,(R (R (R u29 Z1471 29) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3787⟩,⟨(R u112 Z822 112),Z1779,Z2789,Z3933⟩,⟨(R Z1071 u93 93),Z2070,(R u127 (R u125 Z3164 125) 127),Z4013⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4121,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1381,(R Z2297 u61 61),Z3618⟩,⟨(R u4 Z573 4),Z1520,Z2624,Z3828⟩,⟨(R u82 Z910 82),Z1854,Z2922,Z3950⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2115,(R u63 Z3269 63),Z4031⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4148,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1410,Z2348,Z3683⟩,⟨(R u29 Z624 29),(R (R Z1654 u95 95) u128 128),Z2680,Z3862⟩,⟨Z952,Z1900,Z2966,(R Z3968 u79 79)⟩,⟨Z1215,Z2170,Z3412,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4090,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1288,(R (R Z2222 u111 111) u123 123),Z3525⟩,⟨(R Z509 u66 66),Z1438,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3739⟩,⟨Z722,(R u98 Z1739 98),(R u125 Z2743 125),(R Z3919 u79 79)⟩,⟨(R u29 Z1025 29),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3111,Z3995⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1337,Z2265,Z3582⟩,⟨Z542,(R u29 Z1502 29),(R u98 (R u82 Z2577 82) 98),Z3794⟩,⟨(R u18 (R u1 Z838 1) 18),Z1790,Z2859,Z3937⟩,⟨(R u18 Z1083 18),Z2083,Z3193,Z4017⟩⟩,⟨⟨⟨Z244,Z4127,Z244,Z244⟩,(R (R Z1393 u95 95) u123 123),Z2307,Z3633⟩,⟨Z598,(R (R Z1551 u93 93) u126 126),(R (R Z2642 u119 119) u123 123),Z3835⟩,⟨Z917,Z1872,(R (R Z2935 u59 59) u61 61),Z3955⟩,⟨Z1156,(R u34 Z2126 34),Z3317,Z4036⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z4152 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1414,(R u112 Z2357 112),Z3689⟩,⟨(R u29 Z630 29),Z1659,Z2691,Z3873⟩,⟨Z963,(R u40 (R u34 Z1906 34) 40),Z2972,(R Z3973 u79 79)⟩,⟨(R Z1229 u72 72),Z2177,Z3456,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4094,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1297 18),Z2239,Z3540⟩,⟨Z516,Z1444,Z2511,Z3756⟩,⟨(R (R Z746 u7 7) u16 16),Z1746,Z2755,Z3923⟩,⟨(R u29 Z1038 29),(R (R Z2010 u111 111) u119 119),(R (R Z3118 u123 123) u128 128),Z4005⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4112,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1349,Z2269,Z3594⟩,⟨Z554,(R u29 Z1507 29),Z2594,Z3805⟩,⟨(R u82 (R u65 Z864 65) 82),Z1794,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3941⟩,⟨(R u82 Z1108 82),Z2091,(R Z3200 u61 61),Z4022⟩⟩,⟨⟨⟨Z345,Z4131,Z345,Z345⟩,Z1398,(R u125 Z2321 125),Z3641⟩,⟨(R Z615 u68 68),(R (R Z1629 u16 16) u31 31),Z2647,Z3847⟩,⟨Z934,Z1880,(R u125 Z2945 125),Z3959⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3328,Z4040⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4156,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1423,(R Z2380 u126 126),Z3703⟩,⟨Z653,(R u34 (R u1 Z1669 1) 34),Z2697,Z3877⟩,⟨Z969,(R u34 Z1922 34),Z2991,(R Z3977 u79 79)⟩,⟨(R u29 Z1236 29),(R Z2193 u59 59),Z3463,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4098,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u82 Z1322 82),(R u112 Z2254 112),Z3560⟩,⟨Z521,(R u29 Z1455 29),Z2537,Z3773⟩,⟨(R (R Z750 u7 7) u31 31),(R Z1768 u36 36),Z2768,Z3928⟩,⟨Z1052,(R (R u40 (R Z2032 u36 36) 40) u48 48),(R (R Z3122 u123 123) u128 128),Z4009⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4117,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1366 u31 31) u59 59),Z2280,Z3614⟩,⟨(R Z561 u79 79),Z1513,(R (R Z2616 u55 55) u59 59),Z3817⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),(R (R Z2911 u104 104) u128 128),Z3946⟩,⟨(R u82 Z1115 82),Z2103,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4027⟩⟩,⟨⟨⟨(R (R Z351 u72 72) u79 79),Z4144,(R (R Z351 u72 72) u79 79),(R (R Z351 u72 72) u79 79)⟩,Z1402,Z2336,Z3661⟩,⟨Z619,Z1644,Z2665,Z3858⟩,⟨Z940,Z1888,(R u125 Z2956 125),(R Z3963 u79 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),Z3337,Z4046⟩⟩,⟨⟨⟨Z455,Z4160,Z455,Z455⟩,Z1427,(R u63 Z2399 63),Z3719⟩,⟨Z671,(R u98 (R u65 Z1695 65) 98),(R (R Z2721 u55 55) u61 61),Z3882⟩,⟨(R u18 Z985 18),(R u98 Z1949 98),(R Z3016 u126 126),Z3981⟩,⟨(R u29 Z1254 29),Z2198,Z3488,(R Z4078 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4083,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1277,(R Z2218 u111 111),Z3496⟩,⟨⟨(R Z484 u2 2),Z4165,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1433,(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3735⟩,⟨Z699,(R u98 Z1735 98),(R u125 Z2734 125),Z3890⟩,⟨(R u82 Z1009 82),Z1969,(R Z3094 u59 59),Z3991⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4103,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1331 82),Z2259,Z3577⟩,⟨Z530,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3789⟩,⟨(R (R Z824 u72 72) u79 79),Z1780,Z2795,Z3934⟩,⟨(R Z1074 u93 93),Z2076,(R (R u125 (R Z3175 u93 93) 125) u126 126),Z4014⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4122,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3619⟩,⟨Z575,Z1538,Z2630,Z3829⟩,⟨(R u82 Z912 82),Z1866,Z2932,Z3951⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2116,(R u63 Z3271 63),Z4032⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4149,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1411,Z2349,Z3684⟩,⟨Z625,(R (R Z1655 u95 95) u128 128),Z2681,Z3864⟩,⟨Z960,Z1903,Z2968,(R Z3969 u79 79)⟩,⟨Z1217,Z2171,Z3432,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4091,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1290 18),Z2223,Z3536⟩,⟨(R Z510 u66 66),Z1439,(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3741⟩,⟨Z723,(R u98 Z1740 98),(R u125 Z2744 125),Z3920⟩,⟨Z1027,(R (R Z2006 u104 104) u111 111),Z3112,Z3996⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z4109,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,Z1341,(R u112 Z2266 112),Z3589⟩,⟨Z546,(R u29 Z1503 29),(R u98 (R u82 Z2583 82) 98),Z3800⟩,⟨(R u18 (R u1 Z840 1) 18),Z1791,(R u40 Z2871 40),Z3938⟩,⟨(R u18 Z1094 18),Z2086,Z3196,Z4019⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4128,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,Z1394,(R u125 Z2308 125),Z3635⟩,⟨Z610,Z1606,(R Z2644 u123 123),Z3837⟩,⟨Z922,Z1874,(R (R Z2938 u59 59) u61 61),Z3956⟩,⟨Z1158,(R u34 Z2134 34),Z3318,Z4037⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4153,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1415,(R u112 Z2359 112),Z3690⟩,⟨(R u29 Z632 29),(R u34 (R u1 Z1663 1) 34),Z2692,Z3874⟩,⟨Z964,(R u34 Z1910 34),Z2977,(R Z3974 u79 79)⟩,⟨(R Z1231 u72 72),Z2181,Z3458,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4095,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1299 18),(R u112 Z2250 112),Z3542⟩,⟨Z517,Z1446,Z2512,Z3757⟩,⟨(R (R Z747 u16 16) u31 31),Z1763,Z2761,Z3925⟩,⟨Z1039,(R u40 (R u8 Z2015 8) 40),(R (R Z3119 u123 123) u128 128),Z4006⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4113 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1355,Z2273,Z3595⟩,⟨Z558,(R u29 Z1508 29),Z2598,Z3806⟩,⟨(R u82 (R u65 Z866 65) 82),Z1795,(R (R Z2907 u119 119) u128 128),Z3942⟩,⟨(R u82 Z1109 82),Z2093,(R Z3201 u61 61),Z4023⟩⟩,⟨⟨⟨(R (R Z347 u72 72) u79 79),(R Z4132 u126 126),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,Z1399,(R Z2324 u111 111),Z3642⟩,⟨(R Z616 u68 68),(R (R (R Z1630 u16 16) u24 24) u31 31),Z2652,Z3848⟩,⟨Z935,Z1881,Z2947,(R Z3960 u126 126)⟩,⟨(R Z1178 u119 119),(R u98 Z2152 98),Z3331,Z4043⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z4157 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1424,(R u63 Z2394 63),Z3704⟩,⟨(R (R Z667 u79 79) u93 93),(R u98 (R u65 Z1689 65) 98),Z2699,Z3879⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),Z2994,(R Z3978 u79 79)⟩,⟨(R u29 Z1242 29),(R Z2194 u59 59),Z3464,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4099,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u82 Z1323 82),(R u112 Z2255 112),Z3561⟩,⟨Z522,(R u29 Z1464 29),Z2538,Z3774⟩,⟨Z815,(R Z1769 u36 36),Z2779,Z3929⟩,⟨Z1053,Z2064,(R Z3123 u128 128),Z4010⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4118,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1367 u31 31) u59 59),Z2281,Z3615⟩,⟨(R Z563 u79 79),Z1515,(R (R Z2619 u55 55) u59 59),Z3823⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),Z2912,Z3947⟩,⟨(R u82 Z1119 82),Z2106,(R u63 Z3265 63),Z4028⟩⟩,⟨⟨⟨Z406,Z4145,Z406,Z406⟩,Z1403,Z2337,Z3665⟩,⟨Z620,Z1646,(R Z2673 u36 36),Z3859⟩,⟨Z948,Z1892,(R u125 Z2957 125),(R Z3964 u79 79)⟩,⟨Z1210,(R u98 Z2160 98),Z3339,Z4047⟩⟩,⟨⟨⟨Z459,(R Z4161 u126 126),Z459,Z459⟩,Z1428,(R u63 Z2401 63),Z3721⟩,⟨(R (R Z692 u6 6) u16 16),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z2722 u55 55) u61 61),Z3883⟩,⟨(R u82 Z997 82),(R u98 Z1950 98),(R Z3017 u126 126),Z3982⟩,⟨Z1259,Z2200,Z3489,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4084,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1282 u93 93),(R (R Z2219 u111 111) u123 123),Z3498⟩,⟨⟨Z488,(R Z4166 u126 126),Z488,Z488⟩,Z1436,(R u112 (R (R Z2483 u104 104) u111 111) 112),Z3737⟩,⟨Z716,(R u98 Z1736 98),(R u125 Z2735 125),Z3891⟩,⟨(R u82 Z1011 82),(R (R Z1984 u7 7) u55 55),(R Z3095 u59 59),Z3992⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4104,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1332 82),(R u112 Z2261 112),Z3578⟩,⟨Z531,Z1500,(R u34 (R u18 Z2560 18) 34),Z3791⟩,⟨(R u18 (R u1 Z833 1) 18),Z1781,(R Z2801 u126 126),Z3935⟩,⟨Z1076,Z2077,Z3188,(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4123 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1390 u95 95) u123 123),(R Z2300 u61 61),Z3620⟩,⟨(R Z588 u16 16),Z1540,Z2636,Z3830⟩,⟨(R u82 Z914 82),Z1867,(R (R Z2933 u59 59) u61 61),Z3953⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u34 Z2122 34),(R u63 Z3273 63),(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4150,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1412,(R Z2351 u48 48),Z3686⟩,⟨(R u29 Z626 29),(R (R Z1656 u95 95) u128 128),Z2682,Z3866⟩,⟨Z961,Z1904,Z2969,(R Z3970 u79 79)⟩,⟨Z1223,Z2172,Z3434,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4092,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1293 18),Z2227,Z3538⟩,⟨(R Z511 u66 66),Z1440,Z2488,Z3745⟩,⟨Z737,(R u98 Z1742 98),(R Z2749 u119 119),Z3921⟩,⟨(R u29 Z1032 29),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3113,Z3998⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z4110,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,Z1343,(R u112 Z2267 112),Z3591⟩,⟨Z547,(R u29 Z1504 29),(R u98 (R u82 Z2586 82) 98),Z3801⟩,⟨(R u82 (R u65 Z859 65) 82),Z1792,(R (R Z2881 u24 24) u55 55),(R Z3939 u126 126)⟩,⟨(R u82 Z1103 82),Z2088,(R Z3198 u61 61),Z4020⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4129,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1395,(R u125 Z2310 125),Z3637⟩,⟨(R Z612 u68 68),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z2645 u119 119) u123 123),Z3840⟩,⟨Z924,Z1875,(R u125 Z2943 125),Z3957⟩,⟨Z1161,(R u98 Z2145 98),Z3325,Z4038⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4154,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1420,(R u112 Z2368 112),Z3694⟩,⟨(R u29 Z634 29),(R u34 (R u1 Z1666 1) 34),Z2693,Z3875⟩,⟨Z966,(R u40 (R u34 Z1916 34) 40),Z2978,(R Z3975 u79 79)⟩,⟨(R Z1234 u72 72),Z2183,Z3460,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1316 82),Z2252,Z3543⟩,⟨Z518,(R u29 Z1452 29),Z2513,Z3763⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),Z1764,Z2762,Z3926⟩,⟨(R u29 Z1043 29),(R u40 (R u8 Z2021 8) 40),(R (R Z3120 u123 123) u128 128),Z4007⟩⟩,⟨⟨⟨(R (R Z218 u6 6) u7 7),Z4114,(R (R Z218 u6 6) u7 7),(R (R Z218 u6 6) u7 7)⟩,(R (R Z1363 u31 31) u59 59),Z2276,Z3596⟩,⟨(R Z559 u79 79),(R u29 Z1509 29),Z2604,Z3809⟩,⟨(R u18 (R Z900 u2 2) 18),Z1796,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3943⟩,⟨(R u82 Z1113 82),Z2096,(R Z3202 u61 61),Z4024⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u79 79),Z4142,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,Z1400,Z2329,Z3644⟩,⟨(R Z617 u68 68),(R (R (R Z1631 u16 16) u24 24) u31 31),Z2654,Z3849⟩,⟨Z936,Z1882,Z2948,(R Z3961 u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3333,Z4044⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4158,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1425,(R u63 Z2396 63),Z3716⟩,⟨(R (R Z668 u79 79) u93 93),(R u98 (R u65 Z1692 65) 98),Z2700,Z3880⟩,⟨(R u18 (R u4 Z973 4) 18),(R u98 Z1937 98),Z2995,(R Z3979 u79 79)⟩,⟨(R u29 Z1247 29),(R Z2195 u59 59),Z3465,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4100,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1325 82),(R u112 Z2256 112),Z3572⟩,⟨Z524,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2539,Z3784⟩,⟨(R u112 Z816 112),Z1777,Z2782,Z3930⟩,⟨Z1065,Z2065,(R u127 (R u125 Z3161 125) 127),Z4011⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4119,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1370,Z2283,Z3616⟩,⟨(R Z564 u79 79),Z1516,(R (R Z2620 u55 55) u59 59),Z3826⟩,⟨(R u82 Z907 82),(R (R Z1850 u68 68) u104 104),Z2920,Z3948⟩,⟨(R u82 Z1120 82),Z2112,(R u63 Z3266 63),Z4029⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4146,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1404,Z2338,Z3668⟩,⟨(R u29 Z621 29),Z1649,Z2678,Z3860⟩,⟨Z950,Z1893,(R Z2962 u123 123),(R Z3966 u79 79)⟩,⟨Z1212,(R u98 Z2161 98),Z3341,Z4048⟩⟩,⟨⟨⟨Z460,Z4162,Z460,Z460⟩,Z1429,(R u63 Z2402 63),Z3722⟩,⟨(R (R Z693 u6 6) u16 16),(R u98 Z1730 98),(R (R Z2724 u55 55) u61 61),Z3884⟩,⟨(R u82 Z998 82),(R Z1955 u104 104),Z3071,Z3984⟩,⟨Z1264,Z2205,Z3491,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1286 u93 93),(R (R Z2221 u111 111) u123 123),Z3505⟩,⟨⟨(R Z507 u66 66),(R Z4167 u126 126),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1437,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3738⟩,⟨Z720,(R u98 Z1737 98),Z2736,Z3918⟩,⟨Z1023,Z1997,(R Z3096 u59 59),Z3994⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4107,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1334 82),(R u112 Z2262 112),Z3579⟩,⟨Z541,(R u29 Z1501 29),(R u34 (R u18 Z2561 18) 34),Z3792⟩,⟨(R u18 (R u1 Z836 1) 18),Z1789,(R Z2804 u126 126),Z3936⟩,⟨(R u18 Z1081 18),Z2080,Z3192,(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4126,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1392 u95 95) u123 123),(R Z2302 u61 61),Z3632⟩,⟨Z597,(R (R Z1548 u93 93) u126 126),(R (R Z2641 u119 119) u123 123),Z3833⟩,⟨(R u82 (R Z916 u66 66) 82),Z1868,(R (R Z2934 u59 59) u61 61),Z3954⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u34 Z2125 34),(R Z3290 u48 48),Z4035⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4151 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1413,(R u112 Z2356 112),Z3688⟩,⟨(R u29 Z628 29),(R (R Z1657 u95 95) u128 128),Z2690,Z3868⟩,⟨Z962,Z1905,Z2971,(R Z3971 u79 79)⟩,⟨Z1226,Z2175,Z3452,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4093,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1296 18),Z2233,Z3539⟩,⟨Z512,Z1441,Z2499,Z3752⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 (R Z1745 u66 66) 98),Z2753,Z3922⟩,⟨(R u29 Z1037 29),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3117,Z4002⟩⟩,⟨⟨⟨Z194,Z4111,Z194,Z194⟩,Z1344,(R u112 Z2268 112),Z3593⟩,⟨Z548,(R u29 Z1506 29),(R u98 (R u82 Z2587 82) 98),Z3803⟩,⟨(R u82 (R u65 Z862 65) 82),Z1793,Z2898,(R Z3940 u79 79)⟩,⟨(R u82 Z1107 82),Z2089,(R Z3199 u61 61),Z4021⟩⟩,⟨⟨⟨Z342,Z4130,Z342,Z342⟩,Z1397,(R u125 Z2319 125),Z3639⟩,⟨Z614,(R (R Z1628 u24 24) u31 31),(R (R Z2646 u119 119) u123 123),Z3841⟩,⟨Z926,Z1877,(R u125 Z2944 125),Z3958⟩,⟨Z1167,(R u98 Z2148 98),Z3327,Z4039⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4155,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1421,(R u112 Z2370 112),Z3697⟩,⟨Z651,(R u34 (R u1 Z1668 1) 34),Z2696,Z3876⟩,⟨Z967,(R u40 (R u34 Z1917 34) 40),Z2989,(R Z3976 u79 79)⟩,⟨Z1235,(R Z2191 u59 59),Z3462,Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4097,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1319 82),Z2253,Z3553⟩,⟨Z519,(R u29 Z1453 29),Z2525,Z3765⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),Z1766,Z2767,Z3927⟩,⟨Z1046,(R u40 (R u8 Z2027 8) 40),(R Z3121 u123 123),Z4008⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4116,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1364 u31 31) u59 59),Z2277,Z3613⟩,⟨(R Z560 u79 79),(R u29 Z1510 29),(R (R Z2615 u55 55) u59 59),Z3816⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3944⟩,⟨(R u82 Z1114 82),Z2102,(R u63 Z3235 63),Z4026⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u79 79),Z4143,(R (R Z350 u72 72) u79 79),(R (R Z350 u72 72) u79 79)⟩,Z1401,Z2335,Z3649⟩,⟨Z618,Z1643,Z2656,Z3854⟩,⟨Z937,Z1887,(R u125 Z2955 125),(R Z3962 u79 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),Z3335,Z4045⟩⟩,⟨⟨⟨(R u65 Z452 65),Z4159,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1426,(R u63 Z2398 63),Z3718⟩,⟨(R (R Z670 u79 79) u93 93),(R u98 (R u65 Z1694 65) 98),Z2710,Z3881⟩,⟨(R u18 Z974 18),(R u98 Z1948 98),Z3007,(R (R Z3980 u79 79) u126 126)⟩,⟨(R u29 Z1248 29),(R Z2196 u59 59),Z3467,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z4101 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1328 82),Z2257,Z3574⟩,⟨Z525,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2541,Z3786⟩,⟨(R u112 Z819 112),Z1778,Z2783,Z3932⟩,⟨(R Z1070 u93 93),Z2067,(R u127 (R u125 Z3162 125) 127),Z4012⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1375,Z2294,Z3617⟩,⟨Z569,Z1519,Z2623,Z3827⟩,⟨(R u82 Z909 82),Z1852,Z2921,Z3949⟩,⟨Z1129,Z2114,(R u63 Z3268 63),Z4030⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4147,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1406,Z2339,Z3670⟩,⟨Z622,(R Z1653 u95 95),Z2679,Z3861⟩,⟨Z951,Z1894,Z2965,(R Z3967 u79 79)⟩,⟨Z1213,Z2166,Z3363,(R Z4049 u126 126)⟩⟩,⟨⟨⟨Z471,Z4163,Z471,Z471⟩,Z1430,(R Z2404 u48 48),Z3724⟩,⟨(R Z694 u16 16),(R u98 Z1731 98),(R (R Z2726 u55 55) u61 61),Z3885⟩,⟨(R u82 Z1000 82),Z1958,(R Z3092 u59 59),Z3987⟩,⟨Z1265,Z2211,Z3493,Z4081⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
