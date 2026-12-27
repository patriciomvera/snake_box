import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2577759 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 114912656949392) (lf 1687648) (lf 9518817198302440800262)) (node (lf 7969822186296669536392) (lf 193520556802080) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 129205167022219) (lf 3522871) (lf 129205167022219) (lf 129205167022219)) (node (lf 175925887434784) (lf 11678220316) (lf 175925887434784) (lf 175925887434784))) (node (node (lf 5033385995) (lf 14295916693) (lf 1884256) (lf 5033385995)) (node (lf 8117414157133615890572) (lf 136904835915945) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11745411214) (lf 3359063) (lf 11745411214) (lf 11745411214)) (node (lf 1630279) (lf 1335392) (lf 1630279) (lf 1630279))) (node (node (lf 113809185431687) (lf 53332287348809) (lf 113809185431687) (lf 113809185431687)) (node (lf 1859747) (lf 133605831098546) (lf 1859747) (lf 1859747)) (node (lf 1499191) (lf 3277173) (lf 1499191) (lf 1499191)) (node (lf 15638077641) (lf 1884334) (lf 15638077641) (lf 15638077641))) (node (node (lf 116560313385109) (lf 120960977617050) (lf 116560313385109) (lf 116560313385109)) (node (lf 100617059360903) (lf 208915598639164) (lf 100617059360903) (lf 100617059360903)) (node (lf 136901614297257) (lf 14362476630) (lf 136901614297257) (lf 136901614297257)) (node (lf 14027432139) (lf 13825949754) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 1335435) (lf 133605092925651) (lf 16242032754) (lf 1335435)) (node (lf 14698127515) (lf 8634112179769926238370) (lf 14698127515) (lf 14698127515)) (node (lf 8633913990596238000266) (lf 3522875) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663171) (lf 10469769244) (lf 1663171) (lf 1663171))) (node (node (lf 11476787339) (lf 1540279456911474758) (lf 1917157) (lf 11476787339)) (node (lf 10335993998) (lf 129758144512170) (lf 10335993998) (lf 10335993998)) (node (lf 102816619602099) (lf 3391835) (lf 102816619602099) (lf 102816619602099)) (node (lf 113812943986823) (lf 16643981347) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 11745222795) (lf 66526963769369) (lf 11745222795) (lf 11745222795)) (node (lf 1482915) (lf 139104933028083) (lf 1482915) (lf 1482915)) (node (lf 101717107859607) (lf 3187075) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410416455883) (lf 16912859260) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 12282175639) (lf 53332555817045) (lf 12282175639) (lf 12282175639)) (node (lf 6715398561535624495238) (lf 16980484317) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 103916399583387) (lf 1917072) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906513101) (lf 15436562490) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 11208302727) (lf 1089988771796639938) (lf 15436791894) (lf 11208302727)) (node (lf 14698373275) (lf 1908965) (lf 14698373275) (lf 14698373275)) (node (lf 15906218155) (lf 3547567) (lf 15906218155) (lf 15906218155)) (node (lf 11953940565911115726914) (lf 136349911810076) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 13624500363) (lf 1540278906820018198) (lf 1917158) (lf 13624500363)) (node (lf 6509830169) (lf 130307900154029) (lf 6509830169) (lf 6509830169)) (node (lf 3825639445) (lf 3408225) (lf 3825639445) (lf 3825639445)) (node (lf 127007486173319) (lf 1425475) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 13892706439) (lf 119311441666201) (lf 13892706439) (lf 13892706439)) (node (lf 1482925) (lf 139104664576181) (lf 1482925) (lf 1482925)) (node (lf 101167352037526) (lf 3383707) (lf 101167352037526) (lf 101167352037526)) (node (lf 129207314800843) (lf 117659958689846) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 12282159239) (lf 68725718605853) (lf 12282159239) (lf 12282159239)) (node (lf 15637749927) (lf 3514795) (lf 15637749927) (lf 15637749927)) (node (lf 103366643761306) (lf 11678187544) (lf 103366643761306) (lf 103366643761306)) (node (lf 114912858300615) (lf 14362894422) (lf 114912858300615) (lf 114912858300615)))) (node (node (node (lf 11208417415) (lf 5973385237) (lf 15436824666) (lf 11208417415)) (node (lf 85837127663781805736280084) (lf 127558852821190) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96218677297294) (lf 3342663) (lf 96218677297294) (lf 96218677297294)) (node (lf 1745097) (lf 12215148598) (lf 1745097) (lf 1745097))) (node (node (lf 96216999387275) (lf 118761685827734) (lf 16242262130) (lf 96216999387275)) (node (lf 88521156264080) (lf 134706483716307) (lf 88521156264080) (lf 88521156264080)) (node (lf 16443154611) (lf 3539297) (lf 16443154611) (lf 16443154611)) (node (lf 1646665) (lf 14631157850) (lf 1646665) (lf 1646665))) (node (node (lf 936836693155217544) (lf 1794139) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1368103) (lf 206716306915384) (lf 1368103) (lf 1368103)) (node (lf 8120639543) (lf 1425552) (lf 8120639543) (lf 8120639543)) (node (lf 8043708269824413548682) (lf 15369420854) (lf 8043708269824413548682) (lf 8043708269824413548682))) (node (node (lf 48932092846101) (lf 139103053766861) (lf 48932092846101) (lf 48932092846101)) (node (lf 129205167038635) (lf 3522845) (lf 129205167038635) (lf 129205167038635)) (node (lf 8389107771) (lf 10201333784) (lf 8389107771) (lf 8389107771)) (node (lf 114363102445710) (lf 1917123) (lf 114363102445710) (lf 114363102445710))))) (node (node (node (node (lf 1138823) (lf 1728595) (lf 1876174) (lf 1138823)) (node (lf 1269787) (lf 193520556769312) (lf 1269787) (lf 1269787)) (node (lf 6862972516324592599178) (lf 3359035) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 581699) (lf 100066027552796) (lf 581699) (lf 581699))) (node (node (lf 11476770955) (lf 14832836821) (lf 1917024) (lf 11476770955)) (node (lf 87971266216078) (lf 1117020815994978472) (lf 87971266216078) (lf 87971266216078)) (node (lf 96218677297294) (lf 3490135) (lf 96218677297294) (lf 96218677297294)) (node (lf 1468213065706651654) (lf 1884323) (lf 1468213065706651654) (lf 1468213065706651654))) (node (node (lf 11745239183) (lf 66526963769431) (lf 11745239183) (lf 11745239183)) (node (lf 160535408967714) (lf 2007157) (lf 160535408967714) (lf 160535408967714)) (node (lf 1396146674501828646) (lf 3375481) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 15638143177) (lf 1917102) (lf 15638143177) (lf 15638143177))) (node (node (lf 1237015) (lf 120960977551514) (lf 1237015) (lf 1237015)) (node (lf 127005875364007) (lf 16980549869) (lf 127005875364007) (lf 127005875364007)) (node (lf 1116994424494424216) (lf 1179744) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14832738507) (lf 117660227125306) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 1597579) (lf 133605361361107) (lf 16644685944) (lf 1597579)) (node (lf 120409073885339) (lf 8929260084949279064226) (lf 120409073885339) (lf 120409073885339)) (node (lf 8633913991695749628042) (lf 3350935) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728707) (lf 15369207836) (lf 1728707) (lf 1728707))) (node (node (lf 13624270987) (lf 12617969311018801217558) (lf 16643981413) (lf 13624270987)) (node (lf 1318945) (lf 129758144315562) (lf 1318945) (lf 1318945)) (node (lf 133602945179827) (lf 3490139) (lf 133602945179827) (lf 133602945179827)) (node (lf 127008023060679) (lf 16912769148) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 13892706443) (lf 136903762043093) (lf 13892706443) (lf 13892706443)) (node (lf 1417385) (lf 136905641320661) (lf 1417385) (lf 1417385)) (node (lf 100617327796375) (lf 3375485) (lf 100617327796375) (lf 100617327796375)) (node (lf 129206509478091) (lf 102266795671606) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 14429659287) (lf 53332555817037) (lf 14429659287) (lf 14429659287)) (node (lf 8486285992611741450374) (lf 2072825) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102816351084699) (lf 16644178040) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906611405) (lf 15704997946) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 10134610055) (lf 1089990970819895490) (lf 15705227350) (lf 10134610055)) (node (lf 120409073868939) (lf 1941733) (lf 120409073868939) (lf 120409073868939)) (node (lf 15906349229) (lf 3178821) (lf 15906349229) (lf 15906349229)) (node (lf 1646787) (lf 1425443) (lf 1646787) (lf 1646787))) (node (node (lf 7453250302387237781643) (lf 118211661586583) (lf 16242229362) (lf 7453250302387237781643)) (node (lf 10805813401) (lf 1135037413527748780) (lf 10805813401) (lf 10805813401)) (node (lf 7852236853) (lf 3440993) (lf 7852236853) (lf 7852236853)) (node (lf 127008023044231) (lf 1597614) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 113811198697607) (lf 136903762043033) (lf 113811198697607) (lf 113811198697607)) (node (lf 1876141) (lf 9298276040562678857908) (lf 1876141) (lf 1876141)) (node (lf 100617260679318) (lf 10201727000) (lf 100617260679318) (lf 100617260679318)) (node (lf 120410416439435) (lf 119858981978166) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 14429642887) (lf 68725987057693) (lf 14429642887) (lf 14429642887)) (node (lf 1400875) (lf 3547567) (lf 1400875) (lf 1400875)) (node (lf 102816283967642) (lf 100065759117336) (lf 102816283967642) (lf 102816283967642)) (node (lf 114912858267791) (lf 1597536) (lf 114912858267791) (lf 114912858267791)))) (node (node (node (lf 13355901063) (lf 14564368595) (lf 15705260122) (lf 13355901063)) (node (lf 86322065875085) (lf 127558852821158) (lf 86322065875085) (lf 86322065875085)) (node (lf 11745444006) (lf 3162443) (lf 11745444006) (lf 11745444006)) (node (lf 1745101) (lf 1597603) (lf 1745101) (lf 1745101))) (node (node (lf 113809185431691) (lf 118211594469526) (lf 16644915320) (lf 113809185431691)) (node (lf 1368227) (lf 134156727894226) (lf 1368227) (lf 1368227)) (node (lf 12685090997) (lf 3285391) (lf 12685090997) (lf 12685090997)) (node (lf 14027399367) (lf 1425504) (lf 14027399367) (lf 14027399367))) (node (node (lf 5570207763) (lf 1558296054712647754) (lf 5570207763) (lf 5570207763)) (node (lf 127005338443943) (lf 16712114361) (lf 127005338443943) (lf 127005338443943)) (node (lf 8120639513) (lf 12214992950) (lf 8120639513) (lf 8120639513)) (node (lf 8634058123378647646346) (lf 15436529718) (lf 8634058123378647646346) (lf 8634058123378647646346))) (node (node (lf 119309428007063) (lf 121510733389981) (lf 119309428007063) (lf 119309428007063)) (node (lf 102816082649227) (lf 3260709) (lf 102816082649227) (lf 102816082649227)) (node (lf 68723570860061) (lf 15704719384) (lf 68723570860061) (lf 68723570860061)) (node (lf 113813011087502) (lf 16241942642) (lf 113813011087502) (lf 113813011087502))))) (node (node (node (node (lf 1335431) (lf 63228026216531) (lf 1884366) (lf 1335431)) (node (lf 50031738724379) (lf 1859683) (lf 50031738724379) (lf 50031738724379)) (node (lf 8633913991695816810658) (lf 3440955) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 614467) (lf 13087506460) (lf 614467) (lf 614467))) (node (node (lf 13624254603) (lf 16443449557) (lf 16643981408) (lf 13624254603)) (node (lf 10738679950) (lf 129207851638955) (lf 10738679950) (lf 10738679950)) (node (lf 1466419) (lf 3539287) (lf 1466419) (lf 1466419)) (node (lf 118211393167559) (lf 1917091) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 13892722831) (lf 53332287348761) (lf 13892722831) (lf 13892722831)) (node (lf 1384611) (lf 68727597867123) (lf 1384611) (lf 1384611)) (node (lf 1396146674501828630) (lf 3424633) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 1663051) (lf 16241770610) (lf 1663051) (lf 1663051))) (node (node (lf 47832447000599) (lf 120410617757850) (lf 47832447000599) (lf 47832447000599)) (node (lf 127005338427527) (lf 16980549853) (lf 127005338427527) (lf 127005338427527)) (node (lf 1414163272303001626) (lf 1876112) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15906480331) (lf 12483035194) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 106663500660870) (lf 133605361377491) (lf 16913121404) (lf 106663500660870)) (node (lf 12550627467) (lf 8929278099347788546210) (lf 12550627467) (lf 12550627467)) (node (lf 12684992683) (lf 3375425) (lf 12684992683) (lf 12684992683)) (node (lf 1859779) (lf 15436316700) (lf 1859779) (lf 1859779))) (node (node (lf 11476885643) (lf 1540279456911474710) (lf 16644874360) (lf 11476885643)) (node (lf 2214830105) (lf 129207784521898) (lf 2214830105) (lf 2214830105)) (node (lf 133603213631667) (lf 3539291) (lf 133603213631667) (lf 133603213631667)) (node (lf 127008023109831) (lf 12215238710) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 113811198697611) (lf 119311441764505) (lf 113811198697611) (lf 113811198697611)) (node (lf 1482921) (lf 136905641320629) (lf 1482921) (lf 1482921)) (node (lf 101167352135846) (lf 3391869) (lf 101167352135846) (lf 101167352135846)) (node (lf 113813212455051) (lf 13087719478) (lf 113813212455051) (lf 113813212455051))) (node (node (lf 118207768879239) (lf 68725987057755) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416524455) (lf 2064632) (lf 12416524455) (lf 12416524455)) (node (lf 103366643826858) (lf 85772107743256) (lf 103366643826858) (lf 103366643826858)) (node (lf 15906480269) (lf 136351925076026) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 11208351879) (lf 1089990970954113218) (lf 14630518874) (lf 11208351879)) (node (lf 981886983818403978) (lf 2007269) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 15906218125) (lf 3260741) (lf 15906218125) (lf 15906218125)) (node (lf 1679555) (lf 1425571) (lf 1679555) (lf 1679555))) (node (node (lf 86321394720907) (lf 118761685926086) (lf 16644882552) (lf 86321394720907)) (node (lf 10805813393) (lf 1990771) (lf 10805813393) (lf 10805813393)) (node (lf 12416622771) (lf 3490145) (lf 12416622771) (lf 12416622771)) (node (lf 7896134315035445444742) (lf 1687726) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 13892968591) (lf 136903761928345) (lf 13892968591) (lf 13892968591)) (node (lf 1876149) (lf 2039929) (lf 1876149) (lf 1876149)) (node (lf 1515577) (lf 10470162460) (lf 1515577) (lf 1515577)) (node (lf 129206509461643) (lf 12214599734) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 14429905047) (lf 139103053766869) (lf 14429905047) (lf 14429905047)) (node (lf 96218878664843) (lf 3383707) (lf 96218878664843) (lf 96218878664843)) (node (lf 1548349) (lf 13087473688) (lf 1548349) (lf 1548349)) (node (lf 114363102478534) (lf 1876163) (lf 114363102478534) (lf 114363102478534)))) (node (node (node (lf 13356032135) (lf 14832804051) (lf 136354072559706) (lf 13356032135)) (node (lf 8117288054694580748428) (lf 127008761233574) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96218677297294) (lf 3342667) (lf 96218677297294) (lf 96218677297294)) (node (lf 1876173) (lf 1687715) (lf 1876173) (lf 1876173))) (node (node (lf 9731956871) (lf 1777753) (lf 16913350780) (lf 9731956871)) (node (lf 1400995) (lf 134156727894194) (lf 1400995) (lf 1400995)) (node (lf 16443187381) (lf 3359091) (lf 16443187381) (lf 16443187381)) (node (lf 15638012103) (lf 1425509) (lf 15638012103) (lf 15638012103))) (node (node (lf 1812127763) (lf 1558296054712647706) (lf 1812127763) (lf 1812127763)) (node (lf 127005875314855) (lf 2072701) (lf 127005875314855) (lf 127005875314855)) (node (lf 136901614297269) (lf 1597584) (lf 136901614297269) (lf 136901614297269)) (node (lf 1679437) (lf 136351656640566) (lf 1679437) (lf 1679437))) (node (node (lf 6789122479188201341064) (lf 193520556802136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 129205167055019) (lf 3359031) (lf 129205167055019) (lf 129205167055019)) (node (lf 8389107741) (lf 136349643374616) (lf 8389107741) (lf 8389107741)) (node (lf 114912858316945) (lf 14362984534) (lf 114912858316945) (lf 114912858316945))))) (node (node (node (node (lf 1597575) (lf 120410953392339) (lf 1917134) (lf 1597575)) (node (lf 10537361547) (lf 133606435250403) (lf 10537361547) (lf 10537361547)) (node (lf 8633859947400709554314) (lf 3506491) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630403) (lf 13825703964) (lf 1630403) (lf 1630403))) (node (node (lf 10403045515) (lf 1761367) (lf 1884389) (lf 10403045515)) (node (lf 10738647182) (lf 129758144512202) (lf 10738647182) (lf 10738647182)) (node (lf 63225878470707) (lf 3359067) (lf 63225878470707) (lf 63225878470707)) (node (lf 127007486189767) (lf 16241680498) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 113811198713999) (lf 66526426882073) (lf 113811198713999) (lf 113811198713999)) (node (lf 1417379) (lf 112434528969722038816768052) (lf 1417379) (lf 1417379)) (node (lf 1396146124410372118) (lf 3449251) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1486229663507824650) (lf 16644423800) (lf 1486229663507824650) (lf 1486229663507824650))) (node (node (lf 10268893319) (lf 1810525) (lf 10268893319) (lf 10268893319)) (node (lf 127005875298439) (lf 16980549821) (lf 127005875298439) (lf 127005875298439)) (node (lf 1414163272302936090) (lf 1884304) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 14832771277) (lf 15369453626) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 4764917767) (lf 981902380739748034) (lf 15369683030) (lf 4764917767)) (node (lf 14698111115) (lf 1876195) (lf 14698111115) (lf 14698111115)) (node (lf 11611234445) (lf 3522881) (lf 11611234445) (lf 11611234445)) (node (lf 630857) (lf 15704752156) (lf 630857) (lf 630857))) (node (node (lf 13624369291) (lf 1540279456911376406) (lf 16913309820) (lf 13624369291)) (node (lf 6509830173) (lf 139104127639757) (lf 6509830173) (lf 6509830173)) (node (lf 837769598330101922) (lf 3375457) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 118211393151111) (lf 12483674170) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 11745222791) (lf 136903762043081) (lf 11745222791) (lf 11745222791)) (node (lf 1876137) (lf 139104664576213) (lf 1876137) (lf 1876137)) (node (lf 101167352135830) (lf 3416479) (lf 101167352135830) (lf 101167352135830)) (node (lf 129207314784459) (lf 13825916982) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 118209782161559) (lf 53332555816989) (lf 118209782161559) (lf 118209782161559)) (node (lf 11342766217) (lf 3326211) (lf 11342766217) (lf 11342766217)) (node (lf 103366643826842) (lf 10939990040) (lf 103366643826842) (lf 103366643826842)) (node (lf 8707854109071898132620) (lf 1687747) (lf 8707854109071898132620) (lf 8707854109071898132620)))) (node (node (node (lf 13355835527) (lf 1744981) (lf 15369715802) (lf 13355835527)) (node (lf 33537319477261) (lf 127008828350631) (lf 33537319477261) (lf 33537319477261)) (node (lf 96218744414351) (lf 3162439) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679561) (lf 12214255651) (lf 1679561) (lf 1679561))) (node (node (lf 9731956875) (lf 118761685926038) (lf 16913318012) (lf 9731956875)) (node (lf 10805780625) (lf 1666395090623021106) (lf 10805780625) (lf 10805780625)) (node (lf 12685058227) (lf 3514795) (lf 12685058227) (lf 12685058227)) (node (lf 8486466154191170060422) (lf 14362722390) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 720655664502898824) (lf 1117012018828214424) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1026919682631073954) (lf 206716307144792) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 3825655833) (lf 1335440) (lf 3825655833) (lf 3825655833)) (node (lf 129207314768011) (lf 12214640694) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 963870386017198214) (lf 121510733455517) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 129204361732267) (lf 3277077) (lf 129204361732267) (lf 129204361732267)) (node (lf 4094124061) (lf 13825671192) (lf 4094124061) (lf 4094124061)) (node (lf 114363102478478) (lf 1884355) (lf 114363102478478) (lf 114363102478478)))) (node (node (node (lf 84122371432583) (lf 16443416787) (lf 1876064) (lf 84122371432583)) (node (lf 8117414155484147122316) (lf 136904835915977) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11745443982) (lf 3375437) (lf 11745443982) (lf 11745443982)) (node (lf 1026937276964864194) (lf 14362632278) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 96216999387271) (lf 53332287348821) (lf 96216999387271) (lf 96216999387271)) (node (lf 1466531) (lf 134156727763122) (lf 1466531) (lf 1466531)) (node (lf 16443220149) (lf 3424627) (lf 16443220149) (lf 16443220149)) (node (lf 14564335817) (lf 1876142) (lf 14564335817) (lf 14564335817))) (node (node (lf 10182981059645284720658) (lf 120960977617098) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 127004935774343) (lf 208915598835804) (lf 127004935774343) (lf 127004935774343)) (node (lf 101717107875993) (lf 1687696) (lf 101717107875993) (lf 101717107875993)) (node (lf 1495245658989871116) (lf 138550679928886) (lf 1495245658989871116) (lf 1495245658989871116))) (node (node (lf 7969714099905612644488) (lf 1585320401323098144) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 129204361715851) (lf 3506487) (lf 129204361715851) (lf 129204361715851)) (node (lf 499769) (lf 10940022812) (lf 499769) (lf 499769)) (node (lf 114912858284177) (lf 14631419994) (lf 114912858284177) (lf 114912858284177))))))
set_option maxRecDepth 65536 in
private def p2577759 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72c21fc1bf033d 0x7da220c1fb03f2 0x32221c1fb0376 0x67c0d2823900da) (w 0xd62222c1d50396 0x3fc0fb844783fa 0xaac0d7800d0052 0xb3c0d2819f0396)) (q (w 0x2e2224c2e3052a 0x7dc052809f03fa 0xa4016802300c2 0x7f40fb4061801a) (w 0x2e6179830e813f 0xd12187c24906a5 0xc3c1b54345868e 0x4c0fc81ff06c6))) (q (q (w 0x72c222800d033e 0x8e415c82a703aa 0xa5411e8449046a 0xc3e16782e305d6) (w 0x8d41b5c1bf04ad 0xbac15381f50572 0xa62224c2cf05c6 0xa4155444b850e)) (q (w 0x1b40cf800d0396 0x8d411d82510882 0x946128819e889b 0xae415381cb088a) (w 0xb3c1718295089a 0x14c0208358888b 0x8e2220c2950882 0x34220844d80e6)))) (q (q (q (w 0x111422481d5059e 0xc0e1a883028883 0x5dc1418167065e 0x2cc04183e9071a) (w 0x1ac05380a90156 0x43c02a8102888b 0x11140f9802903de 0xb9c03080f3035a)) (q (w 0xb9417182ab035e 0xa540d2819f0396 0x18407e83c080c3 0x67c0e582ab035a) (w 0x10841718295034a 0xb3c1878441035a 0x304154406185a2 0x54006410f817a))) (q (q (w 0xa7414c81c103f2 0x75420881ef834e 0x72c0cf810f00c2 0xa5416782e3054e) (w 0xb460e8825e83e7 0x1840f982870821 0xa9a030c2e3021e 0x1840f9c189031a)) (q (w 0x3c4151406185c6 0xa640fa81c105cb 0xc3e17581ad053a 0x11060fb804506d1) (w 0xa54209830f0861 0x4c0fc430f80c2 0x4c015800c888b 0x113e0f0843e8893))))) (q (q (q (q (w 0x8d411d844903f2 0x67c0e6800c8893 0x114e0d281af08a3 0xe9416782950892) (w 0xc3c030841307f2 0x115e020836888ab 0x7340f0800d03f2 0xda222cc3f9074a)) (q (w 0xac0fc845b83fe 0x114c22c81db033e 0xa541878455041a 0x104c1fc83a5059e) (w 0x7f41b4430f80c2 0x7d40df8453833e 0xae40d682350892 0xfe4209830f0512))) (q (q (w 0xb3c14a8061074a 0xae60ff819e80c3 0x7d41b4830f83fa 0x114a224c3f9052a) (w 0x11041fc82950376 0x1142220c2cf0892 0xa5421881a70362 0x110416783f9074a)) (q (w 0x114622d819e8893 0xa5422b81f903c2 0x11440fc445387f2 0xfe414a802b039a) (w 0x11042248453001a 0x7361fc83a5059e 0xa1c0fd8443036d 0x75415582a70052)))) (q (q (q (w 0x7f41b344418006 0x5c0cf81cb03ee 0xb3c14a81b10352 0x43c1138441001a) (w 0x72c15c444985c6 0xae602081fb03f2 0xd9a228c12d02d9 0x110400684490572)) (q (w 0xb8c0878061044e 0xae614a82cf039a 0xa7407881ef0545 0x112415c82870532) (w 0x110408782eb052a 0xb8c0308227039a 0x43e0d081fa80c3 0xb8c0e681f300c1))) (q (q (w 0x736036823880c3 0x2a20f7c0bf0019 0x4f416942b980ea 0x47c01582aa827b) (w 0xc0e181830c85c7 0x321b3c0e30535 0x321f8c3f1073e 0xeb41e683990092)) (q (w 0xcd619b83348883 0xcbc19bc351064d 0xcac17883068893 0xe841f9800c8657) (w 0xbdc19d82fa8743 0x7d202fc05f0186 0x93412840c3835a 0x946047800c849b)))))) (q (q (q (q (q (w 0xbde0c4818b04bd 0xbee186835105f9 0xc82178c2f105fd 0xe6400642fd86a2) (w 0x38c0a942ff879a 0x9e613c819e861b 0xf541e8824307b9 0xf3617e832e8733)) (q (w 0x2921f9c34f0699 0xe7c06b44538096 0xc4c0c8439f881e 0x10bc1d580d68627) (w 0x10be02681228757 0x29222ac1d304c5 0xa5415e44578092 0x5b222dc28f08b3))) (q (q (w 0x2a222ec16f005a 0x154054445f8092 0x118e016800c88c3 0x482232c2870551) (w 0xd3c194446781c6 0x6de0c381b68653 0x48a234c1d304bd 0x63414e446b81c6)) (q (w 0xecc006446d830e 0xe74006446f872a 0x3ec08f439d87de 0x3ae05d80ea88e3) (w 0x11ce1db8243078d 0x11d614981e90565 0x11de0cc819b0401 0xc161828347067d)))) (q (q (q (w 0x3219ec3510679 0x4ec0b7433f80e6 0x6ec0db4135826a 0xdf21a3c1fb03ee) (w 0xeb223cc15702b2 0xbcc184447b82b2 0x304147828a85e7 0xc2602880a68517)) (q (w 0x11f6016802f0559 0x11fe014802b0559 0x9e2240c0fd023d 0x43408f427584ea) (w 0x120e093816484f3 0x154242c04506b1 0xc6e1a4831a890f 0x8ea244c1ad03f5))) (q (q (w 0x7da245c019003a 0xb408f448d80aa 0x12460d7823a891f 0x67a0b1c0cb02c5) (w 0x1540fd4493843a 0x3ae07680ea892b 0xdbe1ba836f0019 0xbd617a834b05c1)) (q (w 0x292062c0c50019 0x4b40a94037806e 0x125e096817286eb 0x732144c28f0511) (w 0x4b416041cd849a 0x126e0be81808933 0xbd612d82f5064d 0x8bc1e6c3cd0505))))) (q (q (q (q (w 0x12760d6823a845f 0x127e017802703ed 0x112612e844904fd 0x71c177830b0639) (w 0xabc153431d8002 0x128e02281f88943 0x114252c0b7014d 0x27e0e4809e894f)) (q (w 0x292254c12d0579 0xb2c15144ab8112 0xbc61788322895b 0xa6a191c101092d) (w 0x32c2568299003a 0xa1c15d82cf0566 0x1bc1b844af8336 0x12ce01d83588963))) (q (q (w 0x94225ac10103dd 0x94613283950766 0x29225bc1d50019 0xc4418044b98156) (w 0x8d400d82368603 0x7dc00b81f48977 0x5960bd8164897b 0x3a20b5c16b0205)) (q (w 0xa1c256829b0296 0x52c06582b28297 0xefc257819b046e 0xb3c1608225072a) (w 0x52e1e082870576 0xa640bdc4b70369 0x32c08884ad055a 0xecc0a582b3050e)))) (q (q (q (w 0xe541df84af0336 0xf0414382bb059e 0x6d624281f68297 0x5aa02cc05906b1) (w 0x12d4097416b805a 0xa6c00e822581ba 0x35c16982a10532 0xaec16082ad0272)) (q (w 0xabc15883c1050e 0xe540a5819f03ca 0x35a0a5c3b3077e 0x87c166819f0562) (w 0x9fc0558058846f 0xb7c1a6834f0662 0x118c131405984da 0x37c07780590772))) (q (q (w 0x7a40f6829b055a 0xf2415081e503d6 0x87c1648237033e 0xecc1df83950586) (w 0x1661e082870296 0x7940f480c30769 0xefc077c19f041e 0x7b60a583c10766)) (q (w 0xb261a8832f04f9 0x71412d82cd864e 0x66c1598111055a 0xefc12c826d03da) (w 0xf04143814b0406 0x5ac13141ed85ba 0x7940f582b1055a 0x5ae143820b033e))))))) (q (q (q (q (q (q (w 0x1640f682bd0772 0xbac1e483c1050e 0xe541df83b30296 0x3bc1e040598776) (w 0x52c1df83b304b2 0x2ac050838081df 0x6440ef8281012e 0xb1c1a0833b062a)) (q (w 0xcbc1a582df0266 0xbd41938351063e 0x90415681c504b6 0xedc0888113022a) (w 0x824110821d0566 0x9b4077819b042e 0x80c15a83bd0762 0x16416a83c1050e))) (q (q (w 0xefc0a582eb0792 0x37c00640598776 0x98c150802d0536 0x7940f58237055a) (w 0x82c0b5819f057a 0xefc1ca80590772 0xf04143814b0766 0x67c15782ec80b3)) (q (w 0x25e02c83b3077e 0xa6414d801d02f5 0x32c08882a3055a 0x4ac0d880e88143) (w 0xa8c06b82990536 0xa6c0d882248197 0x3be06682870532 0x68411482c90641)))) (q (q (q (w 0x32c07780f1053a 0xab41d983bf072a 0x6c414e4113850e 0x75400680df0257) (w 0xed4065811301bf 0xaf423983b70406 0x25c10480a1043e 0xf0414380590296)) (q (w 0x44e1ca83bf0766 0x27419780ab0505 0xc84016802306a2 0x6840d88229001a) (w 0xab407780f1053a 0xa1c06580df050e 0x44c1378381076a 0xedc23982bd0142))) (q (q (w 0x824110821f043a 0xecc1df8395012e 0xf04143814b0406 0xb9414e402380b2) (w 0xb0c16b40978532 0xd0c143816b057a 0x11cc114832106a2 0x8c1dc820d076e)) (q (w 0x52c10183b3072a 0x16404b81a1078e 0x8e1df83c1050e 0xeea02cc13f02dd) (w 0xe5419f40238046 0x4e416940a18766 0x992065c2bb0582 0x56c25840df8126))))) (q (q (q (q (w 0x1cc11d40ef88f6 0xed40d8800c8227 0xecc1df8395012e 0x6b411a41338062) (w 0x11941658132827f 0x8c14382a70576 0x72c1da41338782 0xecc1df8133033e)) (q (w 0x8c1e08287054e 0x52e0c6828a8267 0x3a20b5c0c10511 0x62c10740e98176) (w 0x646060828c82f7 0x40a0efc18b0425 0x2f40824103817a 0x42605e8108820b))) (q (q (w 0x762083c0bd020d 0x62c10841d98312 0x83e0c5821483db 0x4f205fc0bf025d) (w 0x2f4085412f852a 0x4f60c481da8217 0xa8a0edc189089d 0xa4c15942118522)) (q (w 0x71e0c281c68427 0xc720c1c1830345 0xbbc0004185830a 0x68e18882f88003) (w 0x210ac349062d 0x2ec00640018616 0x326064800c8177 0x32060c0c10019)))) (q (q (q (w 0x31c00640bd817a 0x85e1d1800c818f 0x32112c3a70019 0xe94006423786fe) (w 0x361ab800c8477 0x35a002c00501ad 0xe6c06b40098012 0xa260c6816a81af)) (q (w 0x3020c8c28f0321 0xfd406b40c1831a 0x85e1fb821681af 0x8da112c3fb0449) (w 0xfe411d4237870a 0x361ae800c8477 0x11ba145c1a103e9 0x2140b2428d810e))) (q (q (w 0xa860a7847a82cb 0xa8e15e821f0581 0x4fa157c1a1012d 0x117408342b18412) (w 0x5e404583ae820f 0x22e24d81810702 0xab4159c1110425 0x2ea163c2a70587)) (q (w 0xac23742c9802a 0xb4e01e80a68597 0x98401784bb08dd 0x744163426184be) (w 0x55409282a0858f 0xa9c14282b68543 0xb7e101825a85bb 0x80c15381c504b5)))))) (q (q (q (q (q (w 0x11ba172c133050e 0x77c11a42ef807a 0x6ae0d58298846b 0x32a17ac06b0471) (w 0xa1c15340cb850e 0xb3c10482ba85f3 0x67c10581328413 0xbba185c3bf0766)) (q (w 0xbbe05282630056 0x4ca130c20d04c1 0x32e1df80cb0332 0x84a188c1d704c5) (w 0xab40118111032e 0xa6a0cbc28705f2 0x8e20dec29d037a 0x1b423743158366))) (q (q (w 0x32c0e282de80db 0x4b40a640cb832e 0xc5e033846e85bf 0x9de13d8277033d) (w 0xa9c15681eb0565 0xace039831484f7 0xbbe04480b505dd 0x86c0ed431d86b2)) (q (w 0x93c125819e83b7 0x6ae14f81aa8497 0x88e11181e7087d 0x602127c1ed04bd) (w 0x73c250431f82f2 0x7ac0f2825e8643 0xcee0f3819e864f 0xaea19fc12d02dd)))) (q (q (q (w 0xa1c0d5434182f6 0x72c22381f48357 0x7141454343835a 0x11405a80a48517) (w 0x8a4145825a8693 0x30a145c2fd066e 0x66c127434b888e 0x93a1a6c2c704f6)) (q (w 0xd3e11182d10436 0xf0a1a8c1ad0531 0xecc12583c10686 0x60a1a1c3b5077e) (w 0x40c28319031e 0x3c010800180ba 0x8b4114825b04ba 0xcbc17e833700bb))) (q (q (w 0xd0c1db820504fa 0xf1411e83930762 0x7241a583c0830b 0xed41df83b30496) (w 0x95413b82ee831f 0x2bc1b8838106b2 0x9561df83b30162 0x684114820304a1)) (q (w 0x7441a781f5097a 0x9fc19783c305fa 0xee40c783b704aa 0xefc1d9823d030a) (w 0x40a0c2c3bb076a 0x111411c41038222 0xec237418f835e 0x754050403b8082))))) (q (q (q (q (w 0x8e423b803b03f6 0x10612c81ad046a 0x71e189831b038d 0x20dac1b50769) (w 0x84114822d001e 0x63c16581f88003 0xf0a11ac1ad0186 0xf041dc82350082)) (q (w 0x11ba020c185076a 0x12140fc81858362 0xa34052425183aa 0x2bc0fd83810362) (w 0xb7212ac0ab090a 0x5bc07c81250426 0x5d40bc83af02e2 0x8fc0e381dd05c2))) (q (q (w 0x20c00080210482 0xcf41f9825b04ba 0xcbc19882fd066e 0xec41de82550502) (w 0x8141e483b50726 0xd6418b84a68003 0xcc414080b106e2 0x7140ea825b0652)) (q (w 0xf0c10283b50002 0x1041db83c105d6 0x61e283bb0772 0x860e884870911) (w 0x1061da83c10786 0x6d207cc1d10699 0x5c61da816f83a2 0xf24045817f05c1)))) (q (q (q (w 0x5fe0ff83588117 0x98c10e81e7033e 0x2e41f9808b04ca 0x5c414083390662) (w 0x74407c814b04aa 0xbac00080410786 0xeec1da83bf0766 0x1060bf82748003)) (q (w 0x8b4114800f0305 0x22e16282d6801f 0x7da02ec20500b9 0x3e60ea82ad0052) (w 0x9f419983450115 0x5c624283b48117 0x92411c806d06e1 0x3bc16c406d847a))) (q (q (w 0xd1412d8203093a 0x9f41978333066e 0x12240e281d500da 0xeec1da81ad02e2) (w 0x1b61dc8001078e 0xf02077c18f08dd 0x3e4077406d80da 0x8601083b481df)) (q (w 0x952036c3c100da 0xa2c197827f04a2 0xee207cc3b5040a 0xed41e280f902de) (w 0x121c08740f9876e 0x74416882030452 0x22c1e48041021f 0x1741dc83bf0766)))))))) (q (q (q (q (q (q (q (w 0x9f419782fd066e 0x3e41da83b10726 0x11cc1e083b7078a 0x41e383bb00da) (w 0x74c00a846e8003 0x1060d680c303f2 0x112a000c0010785 0x80c099829f034e)) (q (w 0x7140e883b904b6 0xed41e0805d832e 0x1b619783370002 0x9f2045c1a908dd) (w 0xdc2036c3bb00da 0x3e6058823504a6 0x1b61e3806d0785 0x8c0cf81cb05f1))) (q (q (w 0xefc1d981ab0412 0xac40cf416f850e 0xdc40fe81ff04a6 0xecc05880f906b2) (w 0xbac03640f9877e 0xb34065406d878e 0x7440cb40cb8786 0x32c1dc83c302e3)) (q (w 0x403682d5076a 0x3ba065c3c10776 0x112c04b81c10386 0x3be0d683bf050e) (w 0x403682d50786 0xabc114417f876a 0xaec1a082030332 0xefc19782fd00c2)))) (q (q (q (w 0x96416a83b7076a 0x61404b4183850e 0x63e14383bf0332 0x60e1e1818304f9) (w 0x69c22581c103e9 0xa1c0e883210616 0x60c1dc81a78786 0x1b41dd83b502fe)) (q (w 0x1b61e080010196 0xcbc19b805d0785 0xa0202ec3b5078e 0x5540a140cb81f2) (w 0x6400883ad0102 0x11bc092830101ce 0xb9411082a3065a 0x3640998023033e))) (q (q (w 0x614225829d053e 0x5c40e581d50772 0xdc41e18287032e 0x17406583b7048a) (w 0x8f41da83bf0766 0x41dd83c1078e 0x61e382eb00da 0x9241b881ad05e9)) (q (w 0xed411e82d508e6 0x41dd806d0782 0x7ec01780a48003 0x1760f184928023) (w 0x7ea036c48703f5 0xbf408740818362 0x99c1dd8283065e 0xe02065c3b50002))))) (q (q (q (q (w 0xee41338273063a 0xeec1e4800104da 0x127410d81de81cf 0x7e4015846f0026) (w 0xae0d680c3046a 0x127418a821b06d5 0x7542378073039a 0xbac24381fb0396)) (q (w 0x6b41df83b30056 0xf0c1db80e7076a 0xf34007402b8782 0xec41de8313042a) (w 0x18c150400f840a 0xd1411682b705b2 0xcbc19982fd067a 0x6e404b8283050a))) (q (q (w 0x9a413583bf001e 0xac10282eb078e 0x407383c50772 0xf34114400f8776) (w 0x8141dd800f0342 0xf041dc83c50056 0x3e61758472801f 0xeec0158227001e)) (q (w 0x1d4074400f81ce 0x1b2015c49d0916 0xac103819f0392 0x7040d683bf0766) (w 0xd4414e804101e2 0xecc0d680210322 0x32a010c3b5001e 0x39c00783bb01f2)))) (q (q (q (w 0x3e1e18021076e 0xf02010c1e9033d 0x5bc077400f801e 0xed4073800f0786) (w 0x8c0ea82f88057 0x1841a08199031e 0xac1e182eb050e 0xf04073800f076a)) (q (w 0xae050849c8047 0x95c0d2811308dd 0x934015816b0412 0x97c23482d10392) (w 0xecc130820d05d6 0x3c0008267077e 0xae1da802301ce 0x8c00781a701cd))) (q (q (w 0x74c0454041876a 0x67c0ff844303f2 0xecc105803b013e 0x6a40fc4061877e) (w 0x67c01d846f03fe 0x11a415d81c9059e 0x5ac1ac806104be 0x99c1df83b30196)) (q (w 0x8c073800f0002 0xac1db8041076a 0xeec073802b01f2 0xd24033828c801f) (w 0xe040588371094e 0xeec007800104de 0xbbc1dc8359076a 0x2bc1c0800104ce)))))) (q (q (q (q (q (w 0x61ac83bb001e 0x2ea007c08504b9 0x4841d640238032 0xee02183ac8057) (w 0x1061d68441023d 0x1861c180b506b5 0xaaa045c031023d 0x6b41ed409f81fe)) (q (w 0x7ec0d0822f07a2 0xf3c05480630116 0xbfc22083ad091e 0x4c402d805e8117) (w 0x26412e80790432 0x2e40d183370302 0x16e0bb8339065e 0xf4c137808b0502))) (q (q (w 0x23404783830796 0xf5c1cb8083010e 0x10c1ad405f85fe 0x56c1ee4079875a) (w 0x2660358372811b 0xf7a050c0fd02e5 0x262065c3dd05d6 0x2661ee83990492)) (q (w 0x4f2073c2870559 0x3be0fc81fb03fa 0x6417f802d0081 0xaa020c0790056) (w 0x47a07cc01900f2 0xbcc1d6816701e6 0xe0c1e581770106 0x1e402080a7016a)))) (q (q (q (w 0x9cc065410f86b6 0xdcc14182810492 0xe0c05583d5016e 0x1e402080a7016a) (w 0x244087833906b6 0x3bc24083ac8123 0x32c00e802a8197 0x2541e7800300f2)) (q (w 0x29c04880b50006 0x17c1ad80790082 0x10405383d50156 0x21c17f402b80f2) (w 0xac07c80a88083 0xfcc170405f80f2 0x2ac048c2810662 0x1e401580a507aa))) (q (q (w 0x9b422a83d2812b 0x32e1ea802b04ce 0x32c04a817d00c1 0x1e401580a505fe) (w 0x264045406180be 0x2a403083df05d6 0x1e401580a50156 0xae1e783d500be)) (q (w 0x48202fc26f0891 0x1340fd403f807e 0x1e600c812080c3 0xb0a045c055023d) (w 0xcea04ac2f9050e 0x6ec1328263043a 0xaec09c80be8133 0x76c11c40a98582))))) (q (q (q (q (w 0x6bc248849503f2 0x3be07f811e8197 0x48a07cc0e302a1 0x1252087c0bd0176) (w 0x32a089c1870312 0x42065c05500e6 0x3c407440118096 0x84a098c299053a)) (q (w 0x40c153413383d6 0x2640fb4103855a 0x23c052409983f6 0xa441a884268273) (w 0x4540194143851e 0x5c14e40338222 0x8741314015802a 0x1da00bc0df03da))) (q (q (w 0x79415640df8006 0x39409041118552 0x29a0a8c015022b 0xb220adc067009e) (w 0x5ae08f811b004e 0x4be15e82a3025d 0x3205bc0b705a5 0x5be02780490086)) (q (w 0x1e208cc0ed0231 0xc415340138026 0x91c1bc40798552 0x91421241718486) (w 0x46a0b8c17106fa 0x3fc171411b8052 0x46e08d812082fb 0x11c2078c0f10241)))) (q (q (q (w 0x19c17f417f8092 0x8e0c580228307 0x60a02ec18b00b9 0x19c05b406980d2) (w 0xaa401881d8816f 0x21402d4183854e 0x61600c80a680b7 0xd1a0c7c1d10131)) (q (w 0xb40b541918062 0xa6c0de8210832f 0x69e04380a48347 0x84a0d4c071021d) (w 0xd1a0d5c2a90222 0x6d600181b183aa 0x302097c12d025d 0x6e614780050012))) (q (q (w 0x6ee06b80090175 0x9e2040c0530101 0x6f60b68173004e 0x6e20a2c1270289) (w 0x12a20aec15d02c2 0x1405e405980b2 0x24002839c82c3 0x141d041c18806)) (q (w 0x1400641c38012 0x107c0e1400d8012 0x2400282168387 0xb6c25441c5884e) (w 0x4b415f412f825e 0x3460688162838f 0x68a095c0e50255 0x6f2078c29b01e2))))))) (q (q (q (q (q (q (w 0x3fc217416381f6 0x39407f83f0837b 0xff40238121023e 0x104c1db83610822) (w 0x7660218120839b 0x47a0edc47f01dd 0x77e07f81dd809a 0xda0f1c0530241)) (q (w 0xb404c4037810e 0x7ba0f3c2ad08fe 0x3e40a6811b0026 0x4ec0a640f981c6) (w 0x5640c0411b826e 0x53608f8000826f 0xdca029c0530229 0x582046c479011a))) (q (q (w 0x5b208ac0d70012 0x75c1554107820e 0x5b6057835482c3 0xf6033803d0145) (w 0x106a051c0af070d 0x102a0f6c43d04da 0x320fac3770492 0x6b411c400d86ca)) (q (w 0x81e08082ac83fb 0x93a104c0bd0559 0x82e0cd81cf04f6 0xda106c08708a5) (w 0x4a402c4037816a 0x4a603880bc80b3 0xf9202fc08500bd 0x6d210ac3e30486)))) (q (q (q (w 0x3dc08f41b5809a 0x85610a83ec823f 0x6aa01cc03901dd 0x10c25241ab817a) (w 0x86e089810e8433 0x101210ec1d10205 0x12415c84310362 0x2c0b541b18002)) (q (w 0x6c600081b1005a 0xa0c199834505b1 0x6c60d88216844f 0xd4a104c2f70411) (w 0x38409042298162 0x15410d405180a2 0x8be02684b28437 0x5a077c04901dd))) (q (q (w 0x79412740178126 0x44c1d940938336 0x5e0e9801683cb 0x8d62418305056d) (w 0xc22063c0c70355 0x3140d141ab80ce 0x30406340c58176 0x8e60478310818f)) (q (w 0x2a20d7c1af0899 0xd62054c18d0316 0xdea11fc0b702b6 0x8a41b142418162) (w 0x90612084228453 0xa7201fc0e5007d 0x10020d9c1b301ca 0xb422840a38146))))) (q (q (q (q (w 0x4840004245867e 0x3e195800e848f 0x2124c1c90185 0x3e4000411d823a) (w 0xa7207cc18102aa 0x14087415581c6 0x1340c840058012 0x2608281090006)) (q (w 0x5ca026c0b901f1 0x2e607d8119004e 0x38c01182890931 0x3e607d80fd05be) (w 0xc7a07dc15907d9 0x802082c14505f6 0x7440f34109837e 0x5161e6822c8233))) (q (q (w 0xa020b5c16b0001 0x3f41544181866a 0x3b409a81148323 0x3e607c8000822b) (w 0x11aa09ac30d0001 0x1d40d481b501fe 0x7ea089c0550226 0x7e20d4c1870312)) (q (w 0x20dac1fb03c2 0x1c4096815301c2 0x344090810681c3 0xaf409782db05ce) (w 0x3840d840d1825a 0x41e0968149026a 0xfbc096816b02e5 0x41c0a780f9026b)))) (q (q (q (w 0x11741ce40f9825a 0x4a61f78128820f 0x70409480b90001 0x41c09d8135021a) (w 0x4b407c837505be 0x13419240b981c2 0xb9c0e382030456 0x1360ba817105da)) (q (w 0x3e616d815d0951 0xa24244804d0399 0x914031800b01a2 0x6da026c2df01f2) (w 0x1bc0dc82110536 0x12e4026406f82be 0x110c0d080f900de 0x404014803103f6))) (q (q (w 0x46c16f8169021a 0x9c08e404d848a 0x136096804d02e6 0x1be00581970001) (w 0xd1c14482330931 0xa540dd40d183f6 0x37414b82bd00b2 0xa401881fb01a2)) (q (w 0x1bc24b8323021a 0xa6122812d009a 0x43408a81b908b1 0x4ec076812d092e) (w 0xaf4173812e809b 0x58c0754059825a 0x7ec02c82970372 0x4ec026802f004e)))))) (q (q (q (q (q (w 0xa40a9814f01da 0x304013c12d048a 0x12640c580ba8053 0x9c09681530052) (w 0x3040c584988053 0xb7a026c451017a 0x30424c80590046 0x2e40138029009a)) (q (w 0x144000402381c2 0xa60f58092804f 0x12026c3210415 0x2c08c400581ae) (w 0x166045800080a3 0x86221802103ed 0xe22049c08302cd 0x60418340b9810a))) (q (q (w 0x34607d83ca8177 0x35e1ff826d0819 0x8c201cc0390191 0xd8a064c14705e2) (w 0x2bc1bc40dd82da 0x2b41c440e186da 0x282056c0e10162 0x75403040a183de)) (q (w 0x3b60f1800081d7 0x27a07cc1df0001 0xfc1c6409f83aa 0x3ee0008355046e) (w 0x40607d81d5071d 0x76c03082970379 0x40407d8001071a 0x3c2030c387071e)))) (q (q (q (w 0x48200ac01501ca 0x14410e40f1809e 0x3ee043845680a3 0x892080c243044d) (w 0x22c07f843300a6 0x41e2048439078a 0x10c053801306dd 0x128a009c37101f6)) (q (w 0x436187819f034a 0x2ac114801301c1 0x38604784568027 0x41a08ac2bd020d) (w 0xad41074119850e 0x47615a814a8237 0x41a094c2a3020d 0x39c0834095812a))) (q (q (w 0x13615a804c81cf 0x5a014c2b50051 0x2a40834017856a 0x8e01181068153) (w 0x592083c45b020d 0x21c22f400f801e 0x17c02d8280825b 0xea4212839104de)) (q (w 0x4a02dc3ed0856 0x762097c1c30162 0x8641d640db81b6 0xe0c05783d4826b) (w 0x26c01e82fe8277 0x4ec01a80ab007b 0x26c034807c8137 0x15c09d80350156))))) (q (q (q (q (w 0x4d203ec03b0156 0x1fa03dc07d00f6 0x1ec0558069007a 0x2ac02b813b006a) (w 0x10405240358076 0xd400f813b0156 0xf5200fc35b0076 0x7e00f83730162)) (q (w 0x105201ac0f503b9 0x14c10d403b8172 0x1204072823a807b 0x40b7812102fe) (w 0x21c10d839c8083 0x41b3842680a7 0x1a6092811480af 0x15e148828f00ad))) (q (q (w 0x10a203dc1430805 0xb1c214407d8322 0x1fe0ce828f0806 0x15c06a80bf020d) (w 0x3541b381c480af 0xa4406980cf051e 0x26e0ac8100810f 0x10b203dc07b081d)) (q (w 0x2e620f809b05d6 0x56c02181a7021d 0x2bc097838b001a 0x21c1ec80b90156) (w 0x34c06a80cf07ea 0x36000807b083e 0x35406980cf0389 0xe2c029846080f7)))) (q (q (q (w 0x814064800f00c6 0x100c1368143073e 0xf64093807f082e 0x740d0800106ce) (w 0xa3c14d829901b2 0xeac1f3841f0522 0x35406980cf001a 0x6c2006c05700f6)) (q (w 0xa3c03e401d804e 0x36000800d0526 0x5e01180170235 0x8e012802f0139) (w 0x51200cc01901d9 0x9621d84230486 0x22013c21b0001 0x22c090803501c6))) (q (q (w 0x43c089801700aa 0x1d4038818b00aa 0xc402c40098002 0xbe0398026802f) (w 0xc4017804b0299 0x6403b402f805e 0x5ea00cc009005e 0x9a017c19b0392)) (q (w 0xc600c806703aa 0x32200bc0170279 0x3640d0829700d2 0x1ac0178016806b) (w 0x9a00bc0310032 0x64033801703a6 0x5c0c58098802f 0x73200cc487001a))))))))) (q (q (q (q (q (q (w 0x18c0d082330462 0x5c036402f8406 0xc400d80268063 0x6600c808f0063) (w 0x9414082eb03d9 0x2cc07d40258846 0x80c031802480a7 0xcbc1198019039a)) (q (w 0x252012c02f05fa 0x33407481a305d6 0x3fc0948207017e 0x66c0738119017a) (w 0x6640db8025005f 0x8cc00d811b02f6 0x6400b80090316 0x8a00bc01700da))) (q (q (w 0x7fc086805d0442 0x7e40da8229015a 0x62c06f823303f6 0x12c00b80ab0012) (w 0x4200cc00d0062 0xd409140118156 0x12c052802d0786 0x440db81f1005e)) (q (w 0x46c0bd8199043e 0x2ac101818b00c6 0x1ac0e680310006 0x2400b801f0032) (w 0x5c05581388007 0x127c05240098096 0xc402580090006 0x25a001c0170156)))) (q (q (q (w 0x341254009801a 0x5e00682228023 0x26200cc00d0195 0x34002401b801a) (w 0x7e0068020800b 0x142010c00d031d 0xc0fe400d801a 0x8e0088003827e)) (q (w 0x5e00180170185 0x8bc0e9800b0035 0x304104801b80de 0x3f400040258036) (w 0xbe2408000805b 0x86a018c1850435 0xd7c01ac20d0356 0x2c400980ab0002))) (q (q (w 0x3ec1ce404b81ba 0x2ac00080a3007e 0xd4000403f8096 0x56c01c8004806b) (w 0x2ac000811f01b6 0x1140d480b10026 0x4c2002c03f0096 0x6a41ce403981fa)) (q (w 0x45c236403f817a 0x42a01fc0bd007e 0x624060803f0206 0x554000403f817a) (w 0x11606080bd030e 0x260c381930011 0x61c06080390475 0x85c022803f017a))))) (q (q (q (q (w 0x11607f81608073 0x12401982e90265 0x8e402281d7011e 0xe7407280f08067) (w 0xc0c09b40498066 0x119c000404b8906 0x13e027800080a3 0x202bc073014e)) (q (w 0x5bc000405d81f6 0x10e021800080c7 0x8ea033c1db0001 0x2bc1c780b7006e) (w 0x201bc24106d2 0x54000406981c6 0x1ae04d841c802b 0x9b4037c1790121))) (q (q (w 0x62401c82ac80e3 0x1ce04d840a8073 0x85203ac1770095 0x73203bc23d0006) (w 0x1ee11e82430006 0x89c1f2407d844e 0x1de03b83ed01a2 0x98a03fc0810001)) (q (w 0x11c084408184f6 0xe00184890186 0x3a004c18d0011 0xdc211400f84e2) (w 0x1c0058038806f 0x1540188120800f 0xc6077821a8017 0xa9c16381e90919)))) (q (q (q (w 0x31a006c1d1001a 0x31201cc0e102b6 0x3dc00040478182 0x21e072800080ab) (w 0x200cc0190001 0x5f4000408b821e 0x2560d98000811f 0x204bc09f0001)) (q (w 0x284000409982a2 0x14e0298000813b 0x204fc12b0001 0x3bc00040a181d6) (w 0x29609680008147 0x2024c0490001 0x11400040338066 0xf601e8000808b))) (q (q (w 0x2005c00b0001 0xc00040318062 0x601c80008007 0xd2003c18d000d) (w 0x6bc01340358166 0x89c04d823d039a 0xe6051842102b2 0x8fc00980b10841)) (q (w 0xe4009c0ab0062 0x82018c405086a 0xe624381e50112 0x840a680f30125) (w 0xbac01840218176 0x106403884368063 0x1084202800d00e3 0x3608e803107d2)))))) (q (q (q (q (q (w 0x34009c0130809 0x2cc11f80c6801b 0x8413980608113 0x5e403884870072) (w 0x10841f48405086e 0x340a080a90062 0x2b402184aa801b 0x605580010452)) (q (w 0x412006c0130019 0x9a009c15700ca 0x6e00d81d100fe 0x28424380190115) (w 0x37c0524019835a 0x50401a803d0043 0xc60358414804f 0xc4102807b00b5))) (q (q (w 0x26c1c84039839a 0xc4102803900be 0xec03a4031839a 0x9c01884250712) (w 0x50400680770036 0x6c00480188037 0x13c1234019801a 0x6e0198047010e)) (q (w 0x2cc02b8053008d 0xc60fa8400804f 0x23401882270815 0x9e2008141004e) (w 0x1840bb80850095 0x6c1ff80270816 0x6e006801907c2 0x640e680730801)))) (q (q (q (w 0x64004801a8033 0x8fc1ce4009801a 0x3e401e401980ba 0x1600284008037) (w 0x2600680090036 0x46400a8067008d 0x240a0800d0152 0x31a00ac2eb0013)) (q (w 0x34003801b8132 0x541098079002a 0x11f404a803e804f 0x73c088804d0102) (w 0x9e00a800d004e 0x1c00480230091 0x1fc0634031801a 0x114003801503a2))) (q (q (w 0x9cc0484033801a 0xddc04480610073 0xf840bc80010026 0x1140198401081a) (w 0x60e68007002a 0xc600a82130062 0x1fc01280170001 0x3401881cf000e)) (q (w 0x4024800c8003 0x49c0bc82348003 0x98c041840d07c2 0xc9c0f582490406) (w 0x34000802908ea 0x73c0138285002a 0x27c06340018062 0x1e0068007002a))))) (q (q (q (q (w 0x25c00382a500b1 0x5e14b8246800f 0x1c153806d090e 0x1e00a8213001a) (w 0xe01181890005 0x100420680d700dd 0xacc04780c08047 0x460c181f30022)) (q (w 0xddc03080b30031 0x7341028013001e 0x10341ff81270022 0x4006800907c2) (w 0x1400380150426 0xa9a003c00d000e 0x121c00f806d002e 0x1c0e5819b032a))) (q (q (w 0x8c1f04007801a 0x1c002800f802a 0x162000c001001a 0x124000c00100aa) (w 0x1e000800f001a 0x400380050019 0x464033801a8003 0x3400480a905d6)) (q (w 0x10c4000c0010282 0x1e01a8020800b 0xa004c00107d5 0xe24381ad036a) (w 0x10ec0ac807d0845 0xdc0028001080e 0x10f4175800d8002 0xc203400f8002)))) (q (q (q (w 0x460bc80388007 0x1c00580b506d1 0x5040018011071e 0x3c002800d0012) (w 0x42118001080e 0xaa000c001006e 0xaa001c001003a 0x121c02880018002)) (q (w 0x18c12340038006 0x4001840500d2 0x2001c02d0003 0x2740004005805e) (w 0x60208000800f 0x28c003804f0009 0x4218800302d6 0x2001c1870003))) (w 0xfbc00040058312 0x10c002800303f6 0xc1ae80008007 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2577759 : (runProg 5 (evenMask 217) (s2577759,get4 s2577759 0) p2577759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h61 h73 h79 h95 h111 h112 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u120 := (R u56 Z2859 56)
  have u54 := (R u56 (R u55 (R u24 Z2863 24) 55) 56)
  have u52 := (R u56 (R u55 (R u24 Z2866 24) 55) 56)
  have u40 := (R u56 (R u55 (R u24 Z2869 24) 55) 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u53 := (R u63 (R u56 (R u55 Z2808 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2811 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2814 55) 56) 63)
  have good : Claims4 f s2577759 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z2063 u112 112) u120 120),(R (R Z4105 u39 39) u112 112),(R (R u1 Z18 1) u2 2)⟩,⟨Z615,(R (R (R Z2459 u40 40) u47 47) u64 64),Z615,Z615⟩,⟨Z1069,Z3579,Z1069,Z1069⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z3943 u23 23),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z2152 98),(R (R Z4135 u51 51) u112 112),(R u1 Z212 1)⟩,⟨Z723,Z2682,Z723,Z723⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z3716,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z1746,(R Z4000 u112 112),Z1746,Z1746⟩⟩,⟨⟨Z333,Z2228,Z333,Z333⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2964 u123 123) u125 125),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1341,Z3847,Z1341,Z1341⟩,⟨(R u98 Z1837 98),(R (R Z4028 u23 23) u51 51),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z2325 u111 111) u125 125),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z960,(R (R (R Z3201 u54 54) u61 61) u64 64),Z960,Z960⟩,⟨Z1429,(R Z3907 u8 8),Z1429,Z1429⟩,⟨(R u98 Z1932 98),(R Z4053 u39 39),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2093,(R Z4111 u39 39),(R u65 Z29 65)⟩,⟨(R u79 Z648 79),Z2537,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1074,Z3596,Z1074,Z1074⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z3952 u112 112),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2191 u47 47) u59 59),(R Z4144 u53 53),(R u65 Z232 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2748 u119 119) u125 125),(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1262,Z3735,Z1262,Z1262⟩,⟨Z1779,Z4013,Z1779,Z1779⟩⟩,⟨⟨(R u79 Z340 79),Z2242,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u82 Z903 82),Z2992,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1375,Z3866,Z1375,Z1375⟩,⟨Z1880,(R Z4033 u23 23),Z1880,Z1880⟩⟩,⟨⟨(R u79 Z544 79),Z2330,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z964,(R u128 Z3217 128),Z964,Z964⟩,⟨Z1481,(R (R Z3913 u8 8) u53 53),Z1481,Z1481⟩,⟨(R u98 Z1943 98),(R Z4059 u51 51),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2114 u73 73),(R Z4118 u51 51),(R u65 Z117 65)⟩,⟨(R u79 Z660 79),(R u98 (R u82 Z2583 82) 98),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u82 Z1109 82),Z3620,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3959,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2196 u47 47) u59 59),(R (R Z4153 u51 51) u53 53),(R u65 Z239 65)⟩,⟨(R u32 Z796 32),Z2789,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u18 Z1302 18),Z3759,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z1791,(R Z4020 u23 23),Z1791,Z1791⟩⟩,⟨⟨(R u79 Z344 79),Z2258,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u82 Z910 82),Z2998,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3881,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1892,Z4039,Z1892,Z1892⟩⟩,⟨⟨(R u79 Z555 79),Z2339,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u82 Z1000 82),Z3337,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3922 u23 23),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z1985,Z4082,Z1985,Z1985⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z2132 34),(R Z4127 u51 51),(R u65 Z128 65)⟩,⟨Z694,(R (R Z2641 u119 119) u123 123),Z694,Z694⟩,⟨(R (R Z1176 u88 88) u95 95),Z3651,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u98 Z1736 98),Z3984,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z329,(R (R Z2221 u111 111) u123 123),(R Z4159 u53 53),Z329⟩,⟨(R (R Z829 u96 96) u112 112),Z2946,(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨(R u82 Z1323 82),Z3764,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1799,(R Z4024 u23 23),Z1799,Z1799⟩⟩,⟨⟨(R Z405 u88 88),Z2276,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z917,(R (R (R Z3096 u52 52) u59 59) u64 64),Z917,Z917⟩,⟨(R u32 Z1401 32),(R (R Z3900 u8 8) u23 23),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z1900,Z4043,Z1900,Z1900⟩⟩,⟨⟨Z581,Z2363,Z581,Z581⟩,⟨Z1058,Z3458,Z1058,Z1058⟩,⟨(R u32 Z1504 32),(R Z3931 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2009 u111 111) u119 119),(R Z4094 u53 53),(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2064,(R Z4107 u39 39),(R u65 Z24 65)⟩,⟨Z618,(R (R (R Z2460 u40 40) u47 47) u64 64),Z618,Z618⟩,⟨Z1070,Z3589,Z1070,Z1070⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3944,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z2154 98),(R (R Z4136 u53 53) u112 112),(R u65 Z226 65)⟩,⟨(R (R u79 Z771 79) u95 95),(R Z2699 u120 120),(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3722,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1769 u39 39) u51 51),(R Z4006 u51 51),(R (R Z1769 u39 39) u51 51),(R (R Z1769 u39 39) u51 51)⟩⟩,⟨⟨(R u79 Z334 79),Z2229,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2965,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3858,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 Z1839 98),(R (R Z4029 u23 23) u53 53),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z512,(R (R Z2326 u111 111) u125 125),Z512,Z512⟩,⟨Z961,(R u128 Z3214 128),Z961,Z961⟩,⟨(R Z1446 u96 96),(R (R Z3909 u8 8) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u98 Z1936 98),Z4054,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2096,(R Z4112 u39 39),(R u65 Z30 65)⟩,⟨Z654,Z2538,Z654,Z654⟩,⟨Z1075,Z3613,Z1075,Z1075⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3954,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u65 Z233 65),(R Z2192 u47 47),Z4149,(R u65 Z233 65)⟩,⟨Z777,(R (R Z2750 u119 119) u125 125),Z777,Z777⟩,⟨Z1265,Z3739,Z1265,Z1265⟩,⟨Z1780,Z4016,Z1780,Z1780⟩⟩,⟨⟨(R u79 Z341 79),Z2252,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u82 Z906 82),Z2994,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1381,Z3873,Z1381,Z1381⟩,⟨Z1881,Z4034,Z1881,Z1881⟩⟩,⟨⟨(R u79 Z545 79),Z2331,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z966,(R u128 (R u127 Z3291 127) 128),Z966,Z966⟩,⟨Z1490,(R Z3916 u8 8),Z1490,Z1490⟩,⟨(R u98 Z1948 98),(R Z4060 u53 53),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z2115 u73 73),(R Z4119 u53 53),(R u65 Z125 65)⟩,⟨Z664,(R u98 (R u82 Z2586 82) 98),Z664,Z664⟩,⟨(R u82 Z1120 82),Z3632,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u98 Z1730 98),(R Z3981 u23 23),(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨Z244,Z2211,(R Z4155 u51 51),Z244⟩,⟨(R u79 Z804 79),(R Z2805 u120 120),(R u79 Z804 79),(R u79 Z804 79)⟩,⟨(R u18 Z1306 18),Z3760,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z1792,(R Z4021 u23 23),Z1792,Z1792⟩⟩,⟨⟨Z345,Z2259,Z345,Z345⟩,⟨(R u82 Z912 82),Z3017,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3895 u8 8),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1893,Z4040,Z1893,Z1893⟩⟩,⟨⟨(R u79 Z556 79),Z2345,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1023,Z3339,Z1023,Z1023⟩,⟨(R (R Z1499 u95 95) u125 125),Z3923,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z1991,(R Z4086 u112 112),Z1991,Z1991⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z2145 98),(R Z4128 u53 53),(R u65 Z129 65)⟩,⟨Z702,(R (R Z2642 u119 119) u123 123),Z702,Z702⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z3661,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨(R u98 Z1739 98),Z3992,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z330,(R (R Z2222 u111 111) u123 123),(R Z4160 u53 53),Z330⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2959 u123 123) u125 125),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1325 82),Z3823,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1826 98),(R (R Z4025 u23 23) u112 112),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z2297 u47 47) u61 61),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z950,(R u128 Z3110 128),Z950,Z950⟩,⟨(R u32 Z1413 32),(R Z3901 u8 8),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z1903,(R Z4044 u51 51),Z1903,Z1903⟩⟩,⟨⟨Z601,Z2364,Z601,Z601⟩,⟨Z1063,Z3493,Z1063,Z1063⟩,⟨Z1510,(R Z3935 u53 53),Z1510,Z1510⟩,⟨(R (R Z2010 u111 111) u119 119),Z4098,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2076,(R (R Z4108 u39 39) u51 51),(R u65 Z26 65)⟩,⟨Z628,Z2488,Z628,Z628⟩,⟨Z1071,Z3593,Z1071,Z1071⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3948,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z2157 98),(R Z4139 u112 112),(R u65 Z227 65)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z2745,(R (R (R u79 Z774 79) u95 95) u111 111),(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨Z1235,Z3724,Z1235,Z1235⟩,⟨Z1777,(R Z4008 u53 53),Z1777,Z1777⟩⟩,⟨⟨(R u79 Z335 79),Z2230,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u82 Z901 82),Z2966,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3860,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z1852,(R Z4031 u23 23),Z1852,Z1852⟩⟩,⟨⟨Z522,(R (R Z2328 u111 111) u125 125),Z522,Z522⟩,⟨Z962,(R u128 Z3215 128),Z962,Z962⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z3911 u8 8),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u98 Z1937 98),(R Z4056 u112 112),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z2102,(R Z4113 u39 39),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u79 Z658 79),Z2539,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u82 Z1107 82),Z3614,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z3955 u51 51),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2193 u47 47) u59 59),Z4150,(R u65 Z237 65)⟩,⟨(R u32 Z789 32),(R (R Z2752 u119 119) u125 125),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨Z1274,Z3741,Z1274,Z1274⟩,⟨Z1789,(R Z4017 u23 23),Z1789,Z1789⟩⟩,⟨⟨Z342,Z2253,Z342,Z342⟩,⟨(R u82 Z907 82),Z2995,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3874,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1882,Z4037,Z1882,Z1882⟩⟩,⟨⟨Z547,Z2332,Z547,Z547⟩,⟨(R u82 Z998 82),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3918,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u98 Z1950 98),Z4063,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2116 u73 73),(R Z4124 u112 112),(R u65 Z126 65)⟩,⟨(R Z669 u73 73),(R u98 (R u82 Z2587 82) 98),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u82 Z1121 82),Z3637,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u98 Z1731 98),(R Z3982 u23 23),(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨Z275,(R (R Z2217 u111 111) u123 123),(R Z4156 u51 51),Z275⟩,⟨(R u79 Z805 79),Z2912,(R u79 Z805 79),(R u79 Z805 79)⟩,⟨(R u82 Z1316 82),Z3762,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1794,(R (R Z4022 u23 23) u39 39),Z1794,Z1794⟩⟩,⟨⟨(R u79 Z346 79),Z2269,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u82 Z914 82),Z3071,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1394,(R Z3896 u8 8),Z1394,Z1394⟩,⟨Z1894,(R Z4041 u112 112),Z1894,Z1894⟩⟩,⟨⟨(R u79 Z557 79),Z2361,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1052,Z3341,Z1052,Z1052⟩,⟨Z1500,Z3927,Z1500,Z1500⟩,⟨(R (R Z2005 u111 111) u119 119),Z4090,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z2148 98),Z4131,(R u65 Z130 65)⟩,⟨Z719,(R (R Z2646 u119 119) u123 123),Z719,Z719⟩,⟨(R (R Z1178 u88 88) u119 119),Z3670,(R (R Z1178 u88 88) u119 119),(R (R Z1178 u88 88) u119 119)⟩,⟨(R u98 Z1740 98),(R Z3994 u39 39),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨(R u79 Z331 79),Z2223,(R Z4161 u53 53),(R u79 Z331 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2960 u123 123) u125 125),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1329 82),Z3833,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1828 98),(R Z4026 u23 23),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z2299 u47 47) u61 61),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z952,Z3177,Z952,Z952⟩,⟨Z1424,(R Z3905 u8 8),Z1424,Z1424⟩,⟨Z1905,Z4048,Z1905,Z1905⟩⟩,⟨⟨Z612,(R (R (R Z2456 u40 40) u47 47) u64 64),Z612,Z612⟩,⟨Z1064,Z3572,Z1064,Z1064⟩,⟨(R u32 Z1516 32),Z3938,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2041,(R Z4103 u39 39),Z2041,Z2041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2091,(R (R Z4109 u39 39) u53 53),(R u65 Z27 65)⟩,⟨(R u79 Z646 79),Z2525,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1072,Z3595,Z1072,Z1072⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z3949 u39 39),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u65 Z231 65),Z2170,(R Z4142 u51 51),(R u65 Z231 65)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R (R Z2747 u119 119) u125 125),(R (R (R u79 Z775 79) u95 95) u111 111),(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨Z1248,Z3733,Z1248,Z1248⟩,⟨Z1778,Z4012,Z1778,Z1778⟩⟩,⟨⟨Z336,Z2233,Z336,Z336⟩,⟨(R u82 Z902 82),Z2989,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3861,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R (R Z1875 u39 39) u53 53),(R Z4032 u23 23),(R (R Z1875 u39 39) u53 53),(R (R Z1875 u39 39) u53 53)⟩⟩,⟨⟨(R u79 Z543 79),Z2329,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z963,(R u128 Z3216 128),Z963,Z963⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z3912 u8 8) u51 51),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u98 Z1942 98),Z4058,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z2112 u73 73),Z4117,(R u1 Z103 1)⟩,⟨(R u79 Z659 79),(R u98 (R u82 Z2577 82) 98),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u82 Z1108 82),Z3619,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u34 Z1719 34),(R Z3956 u53 53),(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z2195 u47 47) u59 59),Z4152,(R u65 Z238 65)⟩,⟨(R u32 Z793 32),Z2787,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R Z1282 u73 73),Z3758,(R Z1282 u73 73),(R Z1282 u73 73)⟩,⟨Z1790,(R Z4018 u23 23),Z1790,Z1790⟩⟩,⟨⟨(R u79 Z343 79),Z2257,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u82 Z909 82),Z2997,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3875,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1886,(R Z4038 u39 39),Z1886,Z1886⟩⟩,⟨⟨Z548,Z2333,Z548,Z548⟩,⟨(R u82 Z999 82),Z3327,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3921,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z1955,(R Z4080 u39 39),Z1955,Z1955⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2117,Z4126,(R u65 Z127 65)⟩,⟨Z685,Z2636,Z685,Z685⟩,⟨Z1167,Z3642,Z1167,Z1167⟩,⟨(R u98 Z1735 98),Z3983,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z2219 u111 111) u123 123),(R Z4157 u51 51),(R u79 Z328 79)⟩,⟨(R u79 Z808 79),(R (R Z2938 u59 59) u61 61),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u82 Z1319 82),Z3763,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1796,(R Z4023 u23 23),Z1796,Z1796⟩⟩,⟨⟨(R Z400 u88 88),(R Z2275 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z3092 u52 52) u59 59) u64 64),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u32 Z1400 32),(R Z3899 u8 8),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z1898,Z4042,Z1898,Z1898⟩⟩,⟨⟨(R Z562 u73 73),Z2362,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1053,Z3417,Z1053,Z1053⟩,⟨(R u32 Z1503 32),(R Z3928 u39 39),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2008 u111 111) u119 119),(R Z4092 u51 51),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨Z172,(R u98 Z2151 98),(R Z4134 u112 112),Z172⟩,⟨Z722,Z2681,Z722,Z722⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z3671,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3996,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨Z332,Z2224,Z332,Z332⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2961 u123 123) u125 125),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1332 82),Z3837,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1836 98),(R Z4027 u23 23),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R Z483 u2 2),(R (R Z2323 u111 111) u125 125),(R Z483 u2 2),(R Z483 u2 2)⟩,⟨Z953,(R (R (R Z3198 u54 54) u61 61) u64 64),Z953,Z953⟩,⟨Z1428,(R (R Z3906 u8 8) u39 39),Z1428,Z1428⟩,⟨(R (R Z1929 u40 40) u54 54),Z4049,(R (R Z1929 u40 40) u54 54),(R (R Z1929 u40 40) u54 54)⟩⟩,⟨⟨Z613,(R (R Z2458 u47 47) u64 64),Z613,Z613⟩,⟨Z1065,Z3578,Z1065,Z1065⟩,⟨(R u32 (R u24 Z1617 24) 32),Z3942,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2044,(R Z4104 u39 39),Z2044,Z2044⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2577759 ok2577759)
