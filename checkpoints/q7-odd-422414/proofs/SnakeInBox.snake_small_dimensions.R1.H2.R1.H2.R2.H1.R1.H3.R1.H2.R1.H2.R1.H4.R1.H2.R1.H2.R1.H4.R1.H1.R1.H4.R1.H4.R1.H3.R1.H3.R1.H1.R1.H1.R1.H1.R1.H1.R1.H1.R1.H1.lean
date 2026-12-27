import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 1138823) (lf 96768768655502) (lf 119311441748119) (lf 1687630)) (node (lf 927837190414786694) (lf 100617260679318) (lf 127558852591782) (lf 927837190414786694)) (node (lf 119307817394325) (lf 106115489988768) (lf 132506789224625) (lf 119307817394325)) (node (lf 100616656707719) (lf 495439944778039310) (lf 7785513020) (lf 100616656707719))) (node (node (lf 92919001325703) (lf 132504104607919) (lf 5973401625) (lf 117659958689846)) (node (lf 7674638247921714299016) (lf 103916399648939) (lf 1925227) (lf 7674638247921714299016)) (node (lf 102264984453258) (lf 118210990497927) (lf 134706483716275) (lf 102264984453258)) (node (lf 15637815465) (lf 1712209) (lf 3162419) (lf 15637815465))) (node (node (lf 13624254603) (lf 102816619602099) (lf 671770) (lf 126456722931776)) (node (lf 1220629) (lf 35738222026781) (lf 1062978719843958954) (lf 1220629)) (node (lf 8117414157133615939732) (lf 14027399305) (lf 136905641320661) (lf 8117414157133615939732)) (node (lf 129205167022219) (lf 941365585509941392) (lf 105562780467216) (lf 129205167022219))) (node (node (lf 112711552868493) (lf 12148170901) (lf 15705358563) (lf 128658296356966)) (node (lf 118209782161559) (lf 851282596235411612) (lf 7584211023) (lf 118209782161559)) (node (lf 106113677893777) (lf 7315529805) (lf 2039929) (lf 106113677893777)) (node (lf 15906349229) (lf 14832804051) (lf 131951596797976) (lf 15906349229)))) (node (node (node (lf 9597689991) (lf 35737416622121) (lf 122609976631495) (lf 1966192)) (node (lf 88520417992841) (lf 35737953558553) (lf 136905372803303) (lf 88520417992841)) (node (lf 972865490711134356) (lf 12953452704) (lf 132506990543024) (lf 972865490711134356)) (node (lf 127005875364007) (lf 122609573945543) (lf 974911) (lf 127005875364007))) (node (node (lf 110512261243017) (lf 132503030833297) (lf 8120901657) (lf 133053121708086)) (node (lf 3422773267) (lf 138001394393243) (lf 495455339819909162) (lf 3422773267)) (node (lf 88521223397525) (lf 127007486173319) (lf 138005018468531) (lf 88521223397525)) (node (lf 58827831894059) (lf 62127843434513) (lf 3342661) (lf 58827831894059))) (node (node (lf 11476885643) (lf 133603213615283) (lf 14832795804) (lf 136352327729216)) (node (lf 99516339658901) (lf 4362575917) (lf 1941613) (lf 99516339658901)) (node (lf 1318945) (lf 8560262142083443769480) (lf 134706416484532) (lf 1318945)) (node (lf 1053944578930204810) (lf 1728595) (lf 128652524994576) (lf 1053944578930204810))) (node (node (lf 1171471) (lf 16443154581) (lf 4353927054535982596166) (lf 131957099724906)) (node (lf 963853893275631750) (lf 4362592303) (lf 7449960495) (lf 963853893275631750)) (node (lf 105563922071696) (lf 13758980237) (lf 545000433883349048) (lf 105563922071696)) (node (lf 4058562945784431853606) (lf 16443449557) (lf 100066027552796) (lf 4058562945784431853606)))) (node (node (node (lf 10134610055) (lf 62126769446929) (lf 999917878962176198) (lf 102266258800686)) (node (lf 97316510998665) (lf 35737953542169) (lf 136904835915945) (lf 97316510998665)) (node (lf 1269787) (lf 1745101) (lf 531488535422451794) (lf 1269787)) (node (lf 1035927981531660455) (lf 122609439694991) (lf 2048222) (lf 1035927981531660455))) (node (node (lf 900812294652559497) (lf 132504104607889) (lf 119311441666201) (lf 117660227125306)) (node (lf 14161191059) (lf 138001260044443) (lf 138004616011979) (lf 14161191059)) (node (lf 121508719730843) (lf 1035945575462789254) (lf 1126034063570387122) (lf 121508719730843)) (node (lf 96218878664843) (lf 132505178595533) (lf 3309941) (lf 96218878664843))) (node (node (lf 15944059559947) (lf 133602945163411) (lf 720976) (lf 131955220676686)) (node (lf 954862087250813074) (lf 106115557187741) (lf 130307900154029) (lf 954862087250813074)) (node (lf 4362346525) (lf 129206509478091) (lf 8121147479) (lf 4362346525)) (node (lf 11879686315) (lf 133604958691475) (lf 1245208) (lf 11879686315))) (node (node (lf 96216999387271) (lf 4353710855362368127014) (lf 128108608643271) (lf 136355683172466)) (node (lf 1253401) (lf 1581121) (lf 1974385) (lf 1253401)) (node (lf 1482921) (lf 15906611405) (lf 16712106216) (lf 1482921)) (node (lf 4058562945234340462606) (lf 16443416725) (lf 128653330300956) (lf 4058562945234340462606)))) (node (node (node (lf 13355901063) (lf 106114751783081) (lf 999917328870719638) (lf 131953073193006)) (node (lf 114910844559497) (lf 32439015923739) (lf 132506789159081) (lf 114910844559497)) (node (lf 102814874558603) (lf 118211393167559) (lf 138005152948451) (lf 102814874558603)) (node (lf 11879653543) (lf 936862535504150670) (lf 3326245) (lf 11879653543))) (node (node (lf 5033385995) (lf 8855301943827363070096) (lf 1117012018962530504) (lf 133053390143546)) (node (lf 12013756563) (lf 1126003273486385306) (lf 129207851638955) (lf 12013756563)) (node (lf 103914386137229) (lf 15638012103) (lf 2007157) (lf 103914386137229)) (node (lf 129204227498123) (lf 132505178595473) (lf 1179664) (lf 129204227498123))) (node (node (lf 95118293049483) (lf 1089973376486105234) (lf 1859683) (lf 128657222615126)) (node (lf 100615582834835) (lf 106115557073053) (lf 130307833036972) (lf 100615582834835)) (node (lf 4362346513) (lf 128656686547147) (lf 7986896951) (lf 4362346513)) (node (lf 12685025453) (lf 133055135768722) (lf 113259898847256) (lf 12685025453))) (node (node (lf 113811198697607) (lf 100617327796375) (lf 127558852821190) (lf 113811198697607)) (node (lf 119307280507029) (lf 292768064666533920) (lf 62129722499121) (lf 119307280507029)) (node (lf 56628540203047) (lf 1695823) (lf 16846315707) (lf 56628540203047)) (node (lf 96218744414351) (lf 531473140380483606) (lf 1425454) (lf 96218744414351))))) (node (node (node (node (lf 1204359) (lf 96218677297294) (lf 122610110881991) (lf 1753174)) (node (lf 927837190347636870) (lf 12282282134) (lf 127008761233574) (lf 927837190347636870)) (node (lf 119307280490633) (lf 12953551024) (lf 132506990739664) (lf 119307280490633)) (node (lf 127005875314855) (lf 495439394686681102) (lf 950332) (lf 127005875314855))) (node (node (lf 92919001391241) (lf 132503030849681) (lf 66526426882073) (lf 126456051843126)) (node (lf 7674638256168252850316) (lf 138001394393267) (lf 59930565173323) (lf 7674638256168252850316)) (node (lf 1286173) (lf 127007083520135) (lf 134706483585203) (lf 1286173)) (node (lf 15637749897) (lf 5436465229) (lf 3350935) (lf 15637749897))) (node (node (lf 10403045515) (lf 100617462112403) (lf 606234) (lf 128655746220096)) (node (lf 86321931657363) (lf 4362575931) (lf 1126029664986939562) (lf 86321931657363)) (node (lf 8117414157133615939724) (lf 15638143177) (lf 136905641320629) (lf 8117414157133615939724)) (node (lf 837765199746654346) (lf 1080978823360118928) (lf 113259361976336) (lf 837765199746654346))) (node (node (lf 112711552966797) (lf 16443154611) (lf 16242229475) (lf 131956831289446)) (node (lf 118209782145171) (lf 864795044384964764) (lf 7584210991) (lf 118209782145171)) (node (lf 106113677861009) (lf 14027432139) (lf 66528440393817) (lf 106113677861009)) (node (lf 15906218125) (lf 16443416787) (lf 133051108442136) (lf 15906218125)))) (node (node (node (lf 10134560903) (lf 35737416622097) (lf 122609976631447) (lf 1982578)) (node (lf 114908697059465) (lf 66524816023607) (lf 132506789404873) (lf 114908697059465)) (node (lf 972861642219094152) (lf 178126521466952) (lf 132506722107568) (lf 972861642219094152)) (node (lf 127005338427527) (lf 114912858267791) (lf 909375) (lf 127005338427527))) (node (node (lf 756688309946753158) (lf 106114751733905) (lf 136903762043093) (lf 136351656640566)) (node (lf 10134659219) (lf 102816351084699) (lf 495454789460115498) (lf 10134659219)) (node (lf 103914654638235) (lf 127008023044231) (lf 133605898215603) (lf 103914654638235)) (node (lf 10994520702001000833034) (lf 5436448785) (lf 3162443) (lf 10994520702001000833034))) (node (node (lf 13624369291) (lf 133602810945683) (lf 14832730268) (lf 117661569302606)) (node (lf 117108525703317) (lf 4362575901) (lf 7584194667) (lf 117108525703317)) (node (lf 35736342732825) (lf 1663051) (lf 136355885252788) (lf 35736342732825)) (node (lf 1053944579064422538) (lf 7718232147) (lf 131951059927056) (lf 1053944579064422538))) (node (node (lf 43433863553039) (lf 1098981675319574676) (lf 4353927054535982596134) (lf 136355146301546)) (node (lf 963870386017198226) (lf 4228341815) (lf 7449927759) (lf 963870386017198226)) (node (lf 105563922038928) (lf 14832771277) (lf 545000433883217976) (lf 105563922038928)) (node (lf 4058499894839557275662) (lf 14564368533) (lf 105563585773596) (lf 4058499894839557275662)))) (node (node (node (lf 11208351879) (lf 106114751783085) (lf 999917878962176150) (lf 105564793733166)) (node (lf 114910844559501) (lf 35737953443865) (lf 128108608430249) (lf 114910844559501)) (node (lf 3959660571) (lf 14228750536) (lf 531488535422451762) (lf 3959660571)) (node (lf 1035923583082487942) (lf 122609439662223) (lf 3350935) (lf 1035923583082487942))) (node (node (lf 1138699) (lf 7084346957107568115856) (lf 136903762043033) (lf 126456320278586)) (node (lf 10403111059) (lf 846779546229620890) (lf 138004616011947) (lf 10403111059)) (node (lf 103914654638229) (lf 5973352521) (lf 1099011914909499570) (lf 103914654638229)) (node (lf 129204361732267) (lf 114912858316945) (lf 3187075) (lf 129204361732267))) (node (node (lf 86321394720907) (lf 133603213598867) (lf 720928) (lf 133054732320846)) (node (lf 954862087519248530) (lf 103916399665309) (lf 132507057627309) (lf 954862087519248530)) (node (lf 35736342700049) (lf 113813212455051) (lf 8121147447) (lf 35736342700049)) (node (lf 12684992683) (lf 133605092909203) (lf 100065759117336) (lf 12684992683))) (node (node (lf 113809185431687) (lf 4353710855362368126998) (lf 128108608643239) (lf 113809185431687)) (node (lf 31338296188951) (lf 35738356260897) (lf 62129856946257) (lf 31338296188951)) (node (lf 1482925) (lf 14832738445) (lf 16712106200) (lf 1482925)) (node (lf 97318524510375) (lf 9003002018649834406036) (lf 131951865233436) (lf 97318524510375)))) (node (node (node (lf 13356032135) (lf 97318524493969) (lf 1777753) (lf 102266795671606)) (node (lf 114910844690577) (lf 279256166205636650) (lf 1080992019110232232) (lf 114910844690577)) (node (lf 85772310036618) (lf 127007486189767) (lf 138005152948435) (lf 85772310036618)) (node (lf 11342766217) (lf 999913480378728590) (lf 3162411) (lf 11342766217))) (node (node (lf 9597722763) (lf 1466419) (lf 977398781112287384) (lf 136351925076026)) (node (lf 14161240211) (lf 9224218816401005428890) (lf 138004481532075) (lf 14161240211)) (node (lf 121508719730837) (lf 13490512009) (lf 8121131123) (lf 121508719730837)) (node (lf 102816082649227) (lf 132505178579089) (lf 95667175669776) (lf 102816082649227))) (node (node (lf 112710479093899) (lf 3825639475) (lf 63229100089443) (lf 131955757547606)) (node (lf 118207768879251) (lf 864795044787683500) (lf 131957301805228) (lf 118207768879251)) (node (lf 10625612834976674545680) (lf 113263389532298) (lf 7986798679) (lf 10625612834976674545680)) (node (lf 11879686285) (lf 133055269986450) (lf 117657945423896) (lf 11879686285))) (node (node (lf 783705509597364358) (lf 100617260679318) (lf 127558852821158) (lf 783705509597364358)) (node (lf 88520954929289) (lf 292768064666468384) (lf 132507057856721) (lf 88520954929289)) (node (lf 100617059377319) (lf 61028331806795) (lf 16846250171) (lf 100617059377319)) (node (lf 792729753094504590) (lf 531473140380385302) (lf 1490998) (lf 792729753094504590))))) (node (node (node (node (lf 1204363) (lf 1450033) (lf 122610110881943) (lf 1884262)) (node (lf 1187857) (lf 100617260679318) (lf 1908841) (lf 1187857)) (node (lf 720660063086346376) (lf 12953551008) (lf 132506990739632) (lf 720660063086346376)) (node (lf 127004935774343) (lf 114912858300615) (lf 884796) (lf 127004935774343))) (node (node (lf 110511187435657) (lf 106114751766673) (lf 5973385241) (lf 128655075131446)) (node (lf 7674638256168252850312) (lf 103916399583387) (lf 495455339820105802) (lf 7674638256168252850312)) (node (lf 270233571774644244) (lf 127008023109831) (lf 138005018599635) (lf 270233571774644244)) (node (lf 1044931881915957384) (lf 7583965263) (lf 3178821) (lf 1044931881915957384))) (node (node (lf 11476787339) (lf 133602945179827) (lf 5503533082) (lf 131954281152576)) (node (lf 117108257235091) (lf 4094124061) (lf 9224435015574619766954) (lf 117108257235091)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 134706483601589) (lf 8117414155484147122316)) (node (lf 1053944579064430763) (lf 1080978823360086160) (lf 117657408552976) (lf 1053944579064430763))) (node (node (lf 918828891648401546) (lf 12685058197) (lf 16242262243) (lf 133056342933606)) (node (lf 118209782145159) (lf 4362592315) (lf 7449960551) (lf 118209782145159)) (node (lf 88521156264080) (lf 14832738507) (lf 66528440393785) (lf 88521156264080)) (node (lf 8707709976289488486540) (lf 14295916693) (lf 136349643374616) (lf 8707709976289488486540)))) (node (node (node (lf 11208302727) (lf 62126769446959) (lf 118211661586583) (lf 2031736)) (node (lf 97317584773263) (lf 66524279136297) (lf 132506789404841) (lf 97317584773263)) (node (lf 972865490711134344) (lf 1679561) (lf 1085497268139327664) (lf 972865490711134344)) (node (lf 127005875298439) (lf 122609573945487) (lf 7919747134) (lf 127005875298439))) (node (node (lf 900812294115631238) (lf 132504104607913) (lf 119311441764505) (lf 105565599039546)) (node (lf 10403094675) (lf 138001260109995) (lf 130307900334283) (lf 10403094675)) (node (lf 121506840682651) (lf 963883583378350214) (lf 1126034063570518226) (lf 121506840682651)) (node (lf 10994736881380184383498) (lf 5436416017) (lf 3318163) (lf 10994736881380184383498))) (node (node (lf 13624500363) (lf 102816619585683) (lf 14967038159) (lf 126457662455886)) (node (lf 810733705035423890) (lf 106115557187765) (lf 132507057873101) (lf 810733705035423890)) (node (lf 2214830105) (lf 7181295691) (lf 8121147507) (lf 2214830105)) (node (lf 1417261) (lf 133605092925651) (lf 136349106503696) (lf 1417261))) (node (node (lf 96216999387275) (lf 1499191) (lf 4353927054535982366758) (lf 133057014022256)) (node (lf 963870386017198214) (lf 4228341807) (lf 7449927727) (lf 963870386017198214)) (node (lf 160532187676712) (lf 15906513101) (lf 136905641238745) (lf 160532187676712)) (node (lf 4058562945784431853582) (lf 16443482325) (lf 113260167282716) (lf 4058562945784431853582)))) (node (node (node (lf 13355835527) (lf 97318524526737) (lf 972895731106496662) (lf 126455514972206)) (node (lf 97317584773257) (lf 66524816023577) (lf 136905372803273) (lf 97317584773257)) (node (lf 3959644179) (lf 1630279) (lf 531488535422320690) (lf 3959644179)) (node (lf 1035927981128999046) (lf 999913480378728646) (lf 3293473) (lf 1035927981128999046))) (node (node (lf 2885804043) (lf 8855301943827497320616) (lf 136903762026649) (lf 128655343566906)) (node (lf 12013723795) (lf 1126003273486450858) (lf 130307900137643) (lf 12013723795)) (node (lf 121506840682645) (lf 14027399367) (lf 9224471048769685307570) (lf 121506840682645)) (node (lf 102815948431499) (lf 132505178595529) (lf 83572547584016) (lf 102815948431499))) (node (node (lf 95117487743115) (lf 837769598330101906) (lf 655392) (lf 136353267253326)) (node (lf 1237015) (lf 103916399599773) (lf 131957302051020) (lf 1237015)) (node (lf 2214797329) (lf 129206375243915) (lf 7986896999) (lf 2214797329)) (node (lf 11611234445) (lf 133055269994707) (lf 102264782405656) (lf 11611234445))) (node (node (lf 113811198713999) (lf 4353710855362368028694) (lf 128108608413863) (lf 113811198713999)) (node (lf 48932092846103) (lf 35737953509409) (lf 62129856946225) (lf 48932092846103)) (node (lf 12081004712) (lf 15906480269) (lf 16712007896) (lf 12081004712)) (node (lf 97318524510351) (lf 1761367) (lf 133051376877596) (lf 97318524510351)))) (node (node (node (lf 7305658333200028598407) (lf 132503030849705) (lf 5973401685) (lf 105565330604086)) (node (lf 6493974569610265067656) (lf 279256166205636634) (lf 1117020816129196200) (lf 6493974569610265067656)) (node (lf 102265051635858) (lf 113812943986823) (lf 138005152948403) (lf 102265051635858)) (node (lf 15637749927) (lf 999913480378695822) (lf 3309867) (lf 15637749927))) (node (node (lf 10403029131) (lf 63225878470707) (lf 1117012018828214424) (lf 113262583201856)) (node (lf 14161436819) (lf 1126002723126591642) (lf 1126029664987136202) (lf 14161436819)) (node (lf 6936696433977169445004) (lf 14564335817) (lf 8121131061) (lf 6936696433977169445004)) (node (lf 129205167055019) (lf 132505178546321) (lf 100065222246416) (lf 129205167055019))) (node (node (lf 95118293082253) (lf 7852204085) (lf 194621209362531) (lf 133055269191766)) (node (lf 100615582834823) (lf 864795044787683484) (lf 7584211051) (lf 100615582834823)) (node (lf 88521223381137) (lf 128656552321162) (lf 7986798647) (lf 88521223381137)) (node (lf 15906250925) (lf 7852433429) (lf 126454038577176) (lf 15906250925))) (node (node (lf 927820697673220230) (lf 12282380454) (lf 1044962122311188646) (lf 927820697673220230)) (node (lf 119307817394327) (lf 292768064398032928) (lf 132507057856689) (lf 119307817394327)) (node (lf 96218610196615) (lf 495439944778072134) (lf 138004951548090) (lf 96218610196615)) (node (lf 96768768688294) (lf 122610110882003) (lf 1523770) (lf 96768768688294))))) (node (node (node (node (lf 9799024774) (lf 35737416622125) (lf 119311441649815) (lf 1917034)) (node (lf 114908697059469) (lf 66524279136309) (lf 66528037642343) (lf 114908697059469)) (node (lf 7969714099905612644488) (lf 106115489988768) (lf 1085497268139327664) (lf 7969714099905612644488)) (node (lf 100617059360903) (lf 122609573945547) (lf 974959) (lf 100617059360903))) (node (node (lf 110512261177481) (lf 132504104607917) (lf 5973286937) (lf 131953610063926)) (node (lf 7674638256168252833928) (lf 138001394393259) (lf 495455339820105770) (lf 7674638256168252833928)) (node (lf 270233571774644236) (lf 118211393151111) (lf 138005018599603) (lf 270233571774644236)) (node (lf 1400875) (lf 5436465169) (lf 3293509) (lf 1400875))) (node (node (lf 13624270987) (lf 102816485367955) (lf 14832795852) (lf 133053792796736)) (node (lf 99516339626131) (lf 4362575925) (lf 1126029114627145898) (lf 99516339626131)) (node (lf 8117414157133615890572) (lf 15638012041) (lf 136905641074869) (lf 8117414157133615890572)) (node (lf 1053937981860438154) (lf 1080978823225868432) (lf 126453501706256) (lf 1053937981860438154))) (node (node (lf 918828892453707914) (lf 16443220149) (lf 1892455) (lf 136354877866086)) (node (lf 819738705199775878) (lf 4362592311) (lf 7449960527) (lf 819738705199775878)) (node (lf 105563922071704) (lf 15906480331) (lf 545000433883349080) (lf 105563922071704)) (node (lf 1433647) (lf 14832836821) (lf 1277980) (lf 1433647)))) (node (node (node (lf 13355786375) (lf 62125695688721) (lf 122609976533143) (lf 100067235512366)) (node (lf 114909770817679) (lf 66524279136281) (lf 136904835915977) (lf 114909770817679)) (node (lf 972865490711117960) (lf 1745097) (lf 1990771) (lf 972865490711117960)) (node (lf 819750800968704134) (lf 113813078204559) (lf 2056415) (lf 819750800968704134))) (node (node (lf 900812294652502150) (lf 132503030800529) (lf 136903762043081) (lf 113262180548666)) (node (lf 12013707411) (lf 138001260109979) (lf 130307900334251) (lf 12013707411)) (node (lf 103914386186389) (lf 1035941177416278150) (lf 1126034063570518194) (lf 103914386186389)) (node (lf 102816082665643) (lf 7583965201) (lf 3342691) (lf 102816082665643))) (node (node (lf 7453250302387237781643) (lf 133603213631667) (lf 14967029966) (lf 128656685744206)) (node (lf 954848893111279762) (lf 106115557187757) (lf 132507057873069) (lf 954848893111279762)) (node (lf 2214830097) (lf 12175328513094859710474) (lf 8121147495) (lf 2214830097)) (node (lf 3288703019) (lf 118211795902611) (lf 85772107743256) (lf 3288703019))) (node (node (lf 113809185431691) (lf 65424633258023) (lf 4353927053985891008550) (lf 136355548954736)) (node (lf 963870385950048390) (lf 4228309039) (lf 7449731119) (lf 963870385950048390)) (node (lf 1417385) (lf 14027432077) (lf 136905574121688) (lf 1417385)) (node (lf 4058562945784431820814) (lf 14832803989) (lf 126454307012636) (lf 4058562945784431820814)))) (node (node (node (lf 11208417415) (lf 132503030849709) (lf 999917878962077846) (lf 128654538260526)) (node (lf 114909770817673) (lf 1531963) (lf 136905372803241) (lf 114909770817673)) (node (lf 102814874558611) (lf 56630687948871) (lf 531487984525656114) (lf 102814874558611)) (node (lf 3825606697) (lf 8191291231262545068174) (lf 3178789) (lf 3825606697))) (node (node (lf 2885902347) (lf 8855234388183685070992) (lf 136903761928345) (lf 131953878499386)) (node (lf 14161207443) (lf 1126003273486450842) (lf 138004481728683) (lf 14161207443)) (node (lf 121508719763613) (lf 14564270279) (lf 1126033512673722546) (lf 121508719763613)) (node (lf 129205167038635) (lf 114912858284177) (lf 85771570872336) (lf 129205167038635))) (node (node (lf 112709673787531) (lf 1089971177462849682) (lf 5906235424) (lf 126458199326806)) (node (lf 47832447000599) (lf 106115557138589) (lf 131957302050988) (lf 47832447000599)) (node (lf 4362346521) (lf 129206509461643) (lf 7986896983) (lf 4362346521)) (node (lf 15906218155) (lf 117661972979858) (lf 105563317338136) (lf 15906218155))) (node (node (lf 113811198697611) (lf 4353710854812276670486) (lf 127008828350631) (lf 113811198697611)) (node (lf 84122774184073) (lf 292768064666533936) (lf 62129856716849) (lf 84122774184073)) (node (lf 1368103) (lf 8707854109071898132620) (lf 16846315755) (lf 1368103)) (node (lf 97318524477583) (lf 531473140380483654) (lf 136349911810076) (lf 97318524477583)))) (node (node (node (lf 84122371432583) (lf 106114751783057) (lf 8120901719) (lf 113261912113206)) (node (lf 7674566190327676371080) (lf 279256166205571098) (lf 1117024664621220008) (lf 7674566190327676371080)) (node (lf 102265051635850) (lf 127008023060679) (lf 134706483716307) (lf 102265051635850)) (node (lf 11879653513) (lf 999912930287337614) (lf 3326251) (lf 11879653513))) (node (node (lf 11476770955) (lf 11289920813158069854226) (lf 671818) (lf 117660629778496)) (node (lf 7748434236364146507923) (lf 1548349) (lf 1126029664987136170) (lf 7748434236364146507923)) (node (lf 8117288054694580748428) (lf 15638077641) (lf 13724918087124272185396) (lf 8117288054694580748428)) (node (lf 129204361715851) (lf 1080978823360118984) (lf 102264245534736) (lf 129204361715851))) (node (node (lf 112710479126669) (lf 12685058227) (lf 133606435250403) (lf 136353804124246)) (node (lf 118207768879239) (lf 864795044787617948) (lf 7584211047) (lf 118207768879239)) (node (lf 106113677893785) (lf 128656686538890) (lf 7986667575) (lf 106113677893785)) (node (lf 12684992653) (lf 14564368595) (lf 128653061865496) (lf 12684992653))) (node (node (lf 927837190414786698) (lf 12282380438) (lf 1044962122311188646) (lf 927837190414786698)) (node (lf 119307280507017) (lf 106115557105825) (lf 132507057660081) (lf 119307280507017)) (node (lf 127005338443943) (lf 495439944778072078) (lf 950380) (lf 127005338443943)) (node (lf 96768768688270) (lf 119311441748167) (lf 1572928) (lf 96768768688270))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ce10782110c25 0x19cc2dd820d0b81 0xe94270837c8b77 0x137c270864c8ce7) (w 0x19de19e83128ceb 0x19e61cf83350735 0x185633184e30c29 0x185426f84ed0c31)) (q (w 0x19ee10582fc8c2b 0x178233ec4290bb9 0x1ea33fc66f0852 0xecc1cd4681808a) (w 0x199a342c0750d07 0x117c23c467d8cfa 0x1a2621883128d0f 0x183e17482e70c1d))) (q (q (w 0x1a2e33183af0b8d 0x1a3630483af0b71 0x1632347c251000d 0x1a4e2a7869189be) (w 0x1a56173828b04e1 0x127a34bc17708d5 0x441ce4699833a 0x1a761b186768d37)) (q (w 0xedc189469f873a 0xddc18943b78766 0x1a8e1a983128d43 0xa0a352c1bd0405) (w 0x7a2353c0dd030e 0x6f42fe46a9834e 0x55422b46ab8bf2 0xbb430946ad875e)))) (q (q (q (w 0x1ac606f84168d5f 0x1ace2a785510cad 0x1ad626e84e50cc5 0x1acc333855b0cbd) (w 0x15442af862a8d67 0x197c2a986208d6f 0x1a7c1cf46b98d6e 0x153c2a986228d3f)) (q (w 0x18ac2ae86668d77 0x6a40f646bb8d76 0xba417286108d7b 0x1b0612980068d7f) (w 0x8fc2cb85b30b41 0x11d424e423f82da 0xd4c1ca45a18672 0x1b1610681e88d87))) (q (q (w 0x1b1e19a833d082d 0x1b0a364c48708d9 0x11c26146c38b1e 0x62423d46cb83fe) (w 0x1b3e21985748d9b 0xc22368c2e505f5 0xbac2fe46d3845a 0x45c08c80068dab)) (q (w 0xc240ec82e08daf 0xc941ca46d9860a 0x1a2621686888db7 0x47608f80050239) (w 0x187a08fc23b0539 0x17fa36ec6550aa6 0x157c30e46df85ca 0x157c301463f8c7e))))) (q (q (q (q (w 0x6c40ff46e18bf6 0x1b9610983068dc7 0x15ca373c1890509 0x6740ba46e98866) (w 0x1bb610c81748dd7 0xc2a377c21302e9 0x154431d45a58b4a 0x154430646f18c62)) (q (w 0x154c30646f38c06 0x180237bc5fb0deb 0x166237cc60909c2 0x80a2c9c16d0b26) (w 0x80a2ccc1bb00ee 0xb9c2fd46fb8086 0x1bbe10c86ee8dfb 0xb3c18181d10569))) (q (q (w 0x15d42a186ea8dff 0x12415a46eb8ae6 0x6ec0034701856e 0x184e17786128e07) (w 0x1c162bd81bd0985 0x191e324854d0c8d 0x1c1e30e85530c91 0x12fa384c2210605)) (q (w 0xf2c220470b88be 0x1c3e1e5860a8e1b 0x1c460bf848d0901 0xc1a389c1a102e9) (w 0x11c03d4715844e 0x9f238bc39d072a 0xbb42fe471984be 0x1c64377471b8bf2)))) (q (q (q (w 0x1374303471d8312 0x624240471f8c12 0x1c8e0c482028e43 0xe741cd8331009a) (w 0x13ac300472580ee 0xf2c33247278c0a 0x180427386068e53 0x17f42cc80068e57)) (q (w 0x1c3e2bc870e8b33 0x17e22f8c2cb0be1 0xae2396c5ff05d2 0x1bee2c781bb0df6) (w 0x1cbe305845b0c0d 0x7fa398c26101a5 0x104a399c0770376 0x1cde2168735879e))) (q (q (w 0x1424282833f0939 0x139426f86688e73 0x98c28e82588e77 0x5ec10c82008e7b) (w 0x156c2aa865c8e7f 0xb3412082b48e83 0x364126827e8e87 0xcf41a1850a8e8b)) (q (w 0xcf41b183c68e8f 0x18623a4c39d073e 0x185a3a5c66909d2 0x185e3a584e309ba) (w 0x1d2e02584c308c9 0x1d360e981e10985 0xf1a3a7c36d09b5 0x15aa1e3c30f0622)))))) (q (q (q (q (q (w 0xca41ce47518a76 0x1d5616582f88ea7 0x1d5e16281a9053d 0x2723acc23d0539) (w 0x13623adc03f008a 0x142c282875d86da 0x1d86265857e8ebf 0x9da3b1c2c50b09)) (q (w 0x15a23b2c179047a 0x14ec3064767890a 0x1dae1f580d28ed3 0x160a3b6c3450059) (w 0xcd4198476f858a 0xb3c0e883028ee3 0x72e0e58773838e 0xe723bac4cb0b09))) (q (q (w 0x14e42c047778032 0x1dee29d85148ef3 0x1dc61cf87710735 0xbea3bec1d10391) (w 0x5dc13a477f840a 0x1e0610282fc84eb 0x8b43c1c2e10605 0x160a3c2c16f02e2)) (q (w 0xa3c2b54787857e 0x1e2e1da83128f13 0x131a3c6c17903e1 0x131a3c7c0490096) (w 0x7ba3c8c045008e 0xa2c17e479382f2 0x1e5e0de81fe8f2b 0x18223ccc28b0bfd)))) (q (q (q (w 0x7640ff479b8442 0x6640ff479d83a6 0x16ae2d985aa8f3f 0x83430c820b0b95) (w 0xc941cf461983ce 0x1e8e18c83128f43 0x104c3d2c3e70625 0xe52363c36b0d8e)) (q (w 0x68424e47a78632 0x10623d4c5030a12 0x8ec14247ab864e 0x1ebe264857e8f5b) (w 0x80a3d8c1a10ae9 0x15ec25e47b3837e 0x95412f83048f6b 0x1ee6133854a8f6f))) (q (q (w 0x7ba3ddc24f0509 0x93c15e47bd841e 0xc240ec83048f7f 0x1f0e29c85828f83) (w 0xcb2013c0270625 0xc4422547c5866e 0xebc22b44498892 0x1ac634486b08897)) (q (w 0x1a3e3c3ed0a59 0x14da3e4c0e301ca 0x118a3e5c579049e 0x90c13f47cd88ee) (w 0x1f462a6858c8f9f 0x1f4e19f83350901 0x145a3eac37109b1 0xfca14cc4ab0532))))) (q (q (q (q (w 0x12923ebc40d080e 0x142a3ecc4dd0996 0x57c18247db8912 0x140c0ee87d48fbb) (w 0xd3425547df8a16 0x1f8e0d881748fc3 0x1d1c28284d30625 0x98c13382b48fcb)) (q (w 0x1fa62bc85908fcf 0x29c0518009005d 0x113419284188fd7 0x1e7e3cf82028fdb) (w 0x1c5e1ce80130e2d 0x1fbe02580430735 0x16323f8c4ef0b19 0x93c29747f38a9e))) (q (q (w 0x14dc131854a8feb 0xe9c1bf47f78a5a 0x1fee26781748ff3 0x1efa3fec053009d) (w 0x11ea3ffc5770382 0x200e0c18801891a 0xc22402c42908a5 0x121423448078456)) (q (w 0x20260cc819288d3 0x1052405c1d70385 0x14e42bf480d865e 0x20460c08282901f) (w 0xc2a409c2d10fb9 0x7c08245a98b52 0x136c0c28800902b 0x15dc2c8418582ea)))) (q (q (q (w 0xb0c0ab82f89003 0x20661d08454902f 0x70a40dc1c10d81 0x163240ec255000a) (w 0x44c14e481f8ab6 0x642094821858a 0x55c22948238822 0xe6c00a8394904b)) (q (w 0x208c1978410904f 0xe5441383309053 0x113419883989057 0x20be00b8192905b) (w 0x20ba418c27d04fe 0x20be13e827f02e2 0x1142419c4690ae9 0xb0c14d4835874a))) (q (q (w 0x20e605b827e906f 0x11ea41dc4910ae9 0x14ba41ec4910306 0xcb241fc543048a) (w 0x210623c847b0036 0x120a421c3290905 0x15ba34cc4790d32 0x4c1ce48458912)) (q (w 0x21260888440908f 0x20aa425c01f013d 0x444221482b86a2 0x213e0ce849a909b) (w 0x91429848518aea 0x169c18548538a86 0x121c2a785668617 0x21561dd85088b4f))))))) (q (q (q (q (q (q (w 0x15ba42bc4350ae5 0x44c221446988d2 0x216e211856690b3 0xd6a175c2eb0c21) (w 0x184625f84bd009a 0x70a42ec22702e9 0x104242fc2a103a6 0x12242814861864a)) (q (w 0x219618a838090c7 0x9f2433c28905f9 0x1cc2434c27f002e 0x113436d4731815e) (w 0x1c2e2bb870a8db7 0x1cda3dcc3ed0f71 0x11343d5473781b6 0x204606e88108f57))) (q (q (w 0x205a435c55f0b19 0x165c0b6481785ca 0x165e2d9859a82db 0xc2a2cac5ad0b29) (w 0x168c2cf430b8b5a 0x167e0ce85a08b37 0x1d5a2d0c5530d29 0x439245a385da)) (q (w 0x16ce024874a8b5b 0x95234ac3150729 0xcac1eb4725831a 0x16323a5c0bd000e) (w 0xd3421f475789ca 0x21be1b8850890db 0x71a438c049038d 0x21ce15e82b703a6)))) (q (q (q (w 0x1b4243ac0050176 0x35c1fc48778586 0x1f1e1f087c690f3 0x21ee29783e30a6d) (w 0x163243ec34d0fb1 0x11c1ae487f89ce 0x1362440c39d072a 0x220e281850b03ba)) (q (w 0x2112442c29505f1 0x2dc1eb48878a82 0x222e05e83d69113 0xa0a446c4590a6d) (w 0x1e04284488f831a 0x8ec1e4888c8f03 0x224624487de911b 0x1dfe244877f0a15))) (q (q (w 0x9f2449c0e10825 0xcac20c48958332 0x22662ac858c912f 0x226e2c284c90a11) (w 0x10fc28884a30afd 0x227608984408947 0x14ec44fc2cb0b05 0x228e0eb84da9143)) (q (w 0x13842c648a5898e 0x22a60098006914f 0x1442455c54d0ea1 0x11c00348ad8a72) (w 0x22c60d08308915f 0xdf6273834d06f9 0xc2418281d9046d 0x89c16783069167))))) (q (q (q (q (w 0x22de2ab858c916b 0x104a45cc4891081 0x14e42b948bb8792 0x20e605e8838917b) (w 0x5d245fc0150831 0x60c14148c183b2 0x231629d857e9187 0x1042463c4090d31)) (q (w 0x232621f83150792 0x2dc1ec48cb8ce6 0x11e2466c4170822 0x1152467c31f0916) (w 0x116428948d18292 0x23561e4844091a7 0x184246bc31f08f1 0xcfc28248d9861a))) (q (q (w 0x8c428548db8a12 0x15dc22f87f691bb 0x238622f84bc91bf 0x5d2471c0e1082d) (w 0xda404f48e585ae 0x23a629d876091cf 0x42a475c0230349 0xce423d48ed8e62)) (q (w 0xe9422b48ef8906 0x20be417854a91e3 0x117c47083650c21 0x23d608c82b891e7) (w 0x36c00348f78382 0x141eb48f981be 0x15ec2c848fb86b6 0x21d605e887491fb)))) (q (q (q (w 0x131c3da81b709b5 0xb3c0db82b891ff 0xc3c18f88cc9203 0xc3424588829207) (w 0x241e127827c920b 0xc22484c34d06fd 0xdc4451490b8462 0x1dfa451c4bd098e)) (q (w 0xe9422a477f9032 0x243e1188508921b 0x11ec23c801b031d 0x244e20d84569223) (w 0x114c48ac41b0ae5 0x24661ef869c922f 0xc4a48dc4cd0979 0x10ac189491d892a))) (q (q (w 0x123c23c491f885e 0x235e24788d69243 0x248e23c83371081 0x249621b84350625) (w 0x19da493c4890ae9 0x15d233bc3e706d6 0x15242b94929892a 0x105c23a82829257)) (q (w 0x24be0708575125b 0x24c615c80b904ad 0x9341424933856a 0xf8c23a8414926b) (w 0x3842ba85730506 0x24e61338548926f 0x43249dc5550b19 0x5c42a4493d8046)))))) (q (q (q (q (q (w 0x106c229493f8936 0x250e12081749283 0x2516141827f0306 0x251e0e081b70f92) (w 0x15ca4a4c40308f1 0x20ec488494b8a86 0x253e200827e929b 0x24124a8c2c30efd)) (q (w 0x113c2c84905867a 0x223e06e888e92a7 0xada4aac2d911c9 0x9242984957849e) (w 0x17404e49598a86 0x25760ec82b492b7 0x222e296888b0a5d 0x20c24afc2cf0605))) (q (q (w 0x117c46b4961849e 0x10fc1a5869492c7 0x1334189469587ee 0x259e29c857092cb) (w 0xfda4b4c32508f1 0x1a6c20b496b8796 0x1bc1cf469b864e 0x25be037800692db)) (q (w 0x16ac1a7497180e6 0x12240c9434f8b4a 0x8a428445a5892e 0x108443c45ab899e) (w 0xebc0a7845490f3 0x25d613382b692e7 0xf2c34a497784c6 0xc3c18c88cc8d2b)))) (q (q (q (w 0x25ee022839a92f3 0x2fa48dc3511235 0x14ec2c1497d818a 0x1144279857e92ff) (w 0x96c11f44f38a76 0x26061e8831284b7 0xc2e18585b10a7d 0x1e9229fc54302e9)) (q (w 0xd5c1cd45b186ca 0x261607184129307 0x1504296498787a6 0x1a0a4c5c3cd1313) (w 0xd9c281468386a2 0x26361d884890db6 0x1e2a4c7c3510729 0x1254441478b8762))) (q (q (w 0x1e9a4c8c313076a 0x8b40ba47a7876a 0x20ae186882a9327 0xaf24cac25f04a9) (w 0xce4441499784a6 0xed418685771102 0x266612585309103 0x12024cdc18d1085)) (q (w 0xf624cec18d0652 0x2dc430499f87be 0x2686192844d082e 0x1fb24d1c1990901) (w 0x1a624d2c0bb0166 0x14524d3c4790686 0xc6c49049a98a72 0x26ae0cc818e9243))))) (q (q (q (q (w 0xada4d6c3cb07f1 0x8ec13e49af8d82 0x26ce1e5843e9363 0x140a4dac2271325) (w 0x11e24dbc31306e2 0xfb449c49b98912 0x26f61d784549377 0x15c44dfc3e90a91)) (q (w 0x270e13385709383 0x11aa4e2c3af08a1 0x22f42c149c788b2 0xebc0aa8454917b) (w 0x272e22f86989393 0x273600b80b7000d 0x187a4e7c327082d 0x7b24e8c62509ce))) (q (q (w 0x6f415e49d3834e 0x275e024800693ab 0xd724ecc45f098d 0x7fa4edc39f0766) (w 0xf7c34f49dd834e 0x277e3d58327082e 0x115a4f0c4290895 0x83417d49e38842)) (q (w 0xbe412e858293cb 0xd44342425d858e 0x4c0fb89aa858f 0x26ae1b383988d0b) (w 0x279e1f483df0a59 0x7fa4f4c0710401 0x82c43b49eb8446 0x13fe27f81fe93db)))) (q (q (q (w 0x7fa4f7c45f13cd 0x1dc1cf49f1842e 0x27d61ef83d693e7 0x27de3cf81950405) (w 0x80a4fcc44d0b21 0x1df410149fb8036 0x7240fe477d8402 0x27fe111820093fb)) (q (w 0x2222500c17f08f5 0xd8c1ae488987be 0x12fc1b3835a9407 0xb5c1824a05898e) (w 0x282612982b6940f 0x31e06381170281 0x282e0a180ad028d 0x2292506c19d0329))) (q (q (w 0x14ba452c8e108be 0x7f2507c2490a86 0xb340ba4a1182fe 0x2e415a4a13859e) (w 0x7642844a158572 0x28661b887a8942f 0x1924d6c5571359 0x286e09f814103be)) (q (w 0x179a50ec34d0885 0x1cc1cb4a1f829e 0x5dc0f74397864e 0x15d449f85729443) (w 0x288e242846a927f 0x289620889cd082d 0x1a13ac2750905 0x85c39c4a278022)))))))) (q (q (q (q (q (q (q (w 0xd8c1e04a2982de 0x28b614482f89457 0x28be0ec825f05c5 0x1a518c99f082d) (w 0x98c12a4a33816a 0xe7251ac5370a5a 0x116c2374a039406 0xe7448c8416946f)) (q (w 0x104c19b832e9233 0x84443b4a398832 0x28f60c482829477 0x11e4241819d031d) (w 0x1eac1ef8416947f 0xdc426d4a41864e 0x131c40584bc9487 0x291619284829017))) (q (q (w 0x1062523c325147d 0x1de42b94a499462 0x5b62cb816c8ef3 0xc943d089190fd9) (w 0x2466113895e8b2f 0x136a525c1a90535 0x542414a4d83c2 0x5dc0f44a4f8026)) (q (w 0x26c60bb89b094a3 0x11ea529c1e90536 0x1d1c4b24a558912 0x1eb60bb87ac92cb) (w 0xcc252bc4750325 0xfb42b94a598672 0x297619b833094b7 0x140a52fc45b0a25)))) (q (q (q (w 0xd9c2634a61892a 0xff44454a63897e 0x29964f3852d0b22 0x1804533c06b0b71) (w 0x183c309861c94d3 0x184e17785fa8c1f 0x21e230ec9e71115 0x133c25f48798abe)) (q (w 0x2996532857294d7 0x179a536c55d0b19 0x293415c4a6f82a2 0x722526ca63097e) (w 0x29ce0fe8a7183a6 0xbaa36ac6d50bf5 0x14ec3b742eb85de 0x7f402188a88edf))) (q (q (w 0x184c2fc48a983fe 0xacc2bc82568c27 0x28544544a758572 0x29e60d78a778572) (w 0x1bf42ff4a7b82ea 0x14561e585148dfb 0x242253ec1af02e9 0x1cbc2354a7f8752)) (q (w 0x16242bd857908d7 0x1da42b44a818b16 0x18342c4824f0c16 0x2a1610b88a89507) (w 0x2a1e0c380dd0509 0x7f253fc58b14fd 0xc5c2374a89854e 0x2872545c58b0b12))))) (q (q (q (q (w 0x74c15b4a8d8226 0xe9c22a4a8f857a 0x162c1d389089523 0x1abe357862c9527) (w 0xcb254ac3290039 0x117c2414a9791de 0x2a6e22f847a9533 0xae254ec3e107ad)) (q (w 0x194254fc1af0f3a 0x173a550c3a7075e 0x1aba2e7c5f70852 0x10a435646af8d7e) (w 0x1afe1e98a388d5b 0x2812551c1870509 0x15e45044aa58af6 0x29262bc8a489413))) (q (q (w 0x29d2553c57b038d 0x412554c2b3016a 0x20123b5c10d0ed6 0xb341824aab829a) (w 0x16441588202955b 0x2ac65568174955f 0x114a552c1bd1549 0x6f42634ab38842)) (q (w 0x2ade1a684a8956b 0x14c255cc4cb0b01 0x2aee50485790176 0x1d7a55ec4cb0c0d) (w 0x2ac255fc1fd037a 0x184c560c2130432 0x62c1004ac38dfa 0x2b1e0be89e8958b)))) (q (q (q (w 0x6bc0dd800702ea 0x2b2e03680069593 0x2b240ff8acd80e2 0x1bf456183089593) (w 0x86c0b88ac89587 0x15e4232847a959f 0x5c1004ad18af6 0x2b565198ad38022)) (q (w 0x5d256bc28304fa 0x2b6e10e8ad9842e 0x130c260857708c5 0x5cc2bd8a7a95bb) (w 0x2b7e0f081dd02de 0x22a405d87c30a61 0xad415e82bf03b2 0x13b42fc4ae1849e))) (q (q (w 0x6340c3860515c7 0x17e40c4860495cb 0x29aa573c4e909ca 0xd0c4274ae98366) (w 0x2bb62b8857315d7 0x15241f4830f10a1 0xc341e2485195da 0xc441e043c38786)) (q (w 0x2bbe0f9827c878b 0x99c3f38049056d 0x1bea578c58f04c6 0x7740fe4af38312) (w 0x8bc0ba4af583ae 0x14842314af78452 0x2bee012810695f3 0x7f257ec4890a09)))))) (q (q (q (q (q (w 0x1cbc2894aff88e6 0x2c0e20282829603 0x145a582c7570c0d 0x29a40f64b078796) (w 0x90438486129613 0x14d629a860a9617 0x1812586c3bd0625 0x6cc2fc4b0f8912)) (q (w 0x2334001832e9623 0x247c4fa4b1387b2 0x2c5e38f858c962b 0x1be426f87ed0c09) (w 0x144054b198c12 0x2c6e0c1817f04aa 0x14dc2a1881b02ea 0x2c7622f85770a5a))) (q (q (w 0xfda58fc0bd13e9 0x5d40c185fb0abe 0xf2458f852f0a86 0x117c531841b163a) (w 0xd4447084d10c06 0x2c7e2bb89ef0626 0x11ea30ec5770c39 0x117c30e856d163e)) (q (w 0xc6c1948325062a 0x2c7e41d81748c3b 0xc444454b218a86 0xd5c452857708be) (w 0x14bc42280bd000e 0x117c2bb861d1642 0x260230ec329064a 0x6e4470800706a2)))) (q (q (q (w 0xca42bb861d03ae 0xf44003461d8636 0x131c53183570626 0xca422f85770c3a) (w 0x124423d461d8636 0x134458e81751303 0xc4c531835111c2 0x187429685410a86)) (q (w 0xc6c194845f0aee 0x1324407888a8c3b 0x15dc188835111c2 0x107c1fb4b2188be) (w 0x11ea1fbc6030792 0x206c0ba848d1636 0x238426388a503ae 0x179a58dc45f0aee))) (q (q (w 0x217c0ea81451042 0x1b542fe823b0386 0x5d4246850690bf 0x12d442f8ae915b6) (w 0x217c3d784be90bf 0x5142f347af86ae 0x136c3b181e303c2 0x127c488485f8992)) (q (w 0x802591c16f0366 0x70c0bf847b0342 0x217c3858b2302ea 0x94405c85fd0f5e) (w 0xe141ab80070d82 0x15141f88b1b071e 0x21ec1fb852d0a72 0x1bcc59083130f8e))))) (q (q (q (q (w 0xca418d861d0c1a 0xc5422f8577064a 0xc443a587f6870b 0xe14026857706b6) (w 0xc1eb438f88be 0xf4c00343f7865a 0x23641fb461d8656 0xe3c29b887b0c3a)) (q (w 0x117c2bb84b5009a 0x23ec3fb438f870a 0x298c1c2830f063e 0x1d2e22f8577071e) (w 0x17f456f824f1221 0x5d4535849f10be 0xc4c43d87c7097e 0x1ebe22f857714c6))) (q (q (w 0x1bdc2fc86130fe1 0x123423d818302fe 0xfc43d7816f09b6 0xcb41e6852d0a8a) (w 0xc4c1ad80010096 0xe3c25f8a630e96 0xe14300845f0aee 0x14b42a28b1a871f)) (q (w 0x15dc188887b079a 0x91413f474b88be 0x1ebe0b8849f1222 0x5d429788c304a9) (w 0x1fdc20687af0a96 0xcb43a58313099a 0x400281bf0382 0x131c47081d7070a)))) (q (q (q (w 0x1ebe22f8577071e 0xcac30e874b0fed 0x1d2e2bb838f08be 0x117c2bb83f70fed) (w 0x92410081c290bf 0x75c452818509fa 0xc4452784c711c2 0x217c22f857710f6)) (q (w 0x1d2c420832d08ea 0xe3c1c2845f0f5e 0x29a410280a0830b 0x18223a5c1f103d2) (w 0x299c1c083a90a16 0x1ebe27780a10b72 0x17e438d84ef0e95 0x1e440df81c1007e))) (q (q (w 0xe3c26381a70c02 0xe1419d83350aee 0x117c0c288ef02ee 0x1e2413f85fa871f) (w 0x2c408585d10846 0x14e43fb80bd139a 0x1bcc1c780071116 0xc8c19d88ef0c06)) (q (w 0x6141878337063e 0x61622f85770c1a 0x238426381d7163d 0x15dc186833711f6) (w 0x150c2a0838508be 0xe1430e83f7030a 0x2c721c7c1850a82 0x5d4248847b0036))))))) (q (q (q (q (q (q (w 0x117c2bb88e103ae 0x6c34743f7830a 0x19ca30ec47b1222 0x218c3048601062a) (w 0xfdc1a5836306ce 0x15041c2831314c6 0x117c2bb81850a86 0x2ba437c858c87ef)) (q (w 0x117c2bb816f0c3a 0x1b542af8b1f070a 0x1c36082510bf6 0x123c18f83230c06) (w 0xe3c29b83f7066e 0x61422f85770a86 0x15dc22f8a648647 0xcb2191c1850646))) (q (q (w 0x16442b78409091e 0x14000852d162a 0x61419181b914c6 0xcb61c2845f0aee) (w 0xcdc1c7c48f0ae9 0x298c19685410626 0x91441e81750372 0x117c2bb81850646)) (q (w 0x253456f8174865b 0xc4c19b848f1076 0x95440d84bf14c6 0x117c2bb85410a86) (w 0x61419180050002 0x117c2bb8a65065a 0x66c3d7432d830a 0x5d43a785f90332)))) (q (q (q (w 0x18040eb81bf007e 0xc4c18f88fa87ef 0x14dc1c284c714c6 0x117c2bb832d10f6) (w 0xe1418a83f68c3b 0x11ec02688e10f22 0x18740dc81750922 0xcb429785430646)) (q (w 0xe1622f81850aee 0x133418987471075 0x124423d8199070a 0x1340dc88e102ea) (w 0x14bc43d85430c3a 0x15dc0c28323065a 0x122c189418588be 0xc344524323899a))) (q (q (w 0x150c196c323093e 0x5d4122852f10f6 0x6fc0dc88e1147e 0x6742bb8001009a) (w 0x614343845f0906 0x2f40c58006870b 0x283c296852f0386 0x62c0e143f78a86)) (q (w 0x14bc05e8249000e 0x1514196448b8a5a 0x12d40ba83f70916 0x120c0ce857703ae) (w 0xe140c2868708be 0x18761e4843e865b 0xfdc24585450fee 0x61422f848302e6))))) (q (q (q (q (w 0xcb4470834b070a 0x1c9400343f78aee 0x23841a5861c8917 0x28fa196c577065a) (w 0x120c245800304a2 0x122c19685368917 0xfdc0ba81b3036e 0x120c0ce8577070a)) (q (w 0xcb60c2868708be 0x5cc0c48adf04a9 0x16e453487bc870b 0x1c6c3c883570142) (w 0x61424181770916 0x15dc22f832d098e 0x5b21fbc5f909c6 0xd40d68287051a))) (q (q (w 0x83c0f481ef04e2 0x28fc52780a10b72 0x93c2fd86f70c26 0x17e427183f7052e) (w 0x152c297823b070a 0x127c187833f068e 0x6740bb84a10c1a 0x18240c286870906)) (q (w 0x78c0ee81cd02e6 0xcb425f8a6309b6 0x299201ac57708be 0x1a1c24783130a82) (w 0x15dc1968a63030a 0x9d201ac03508be 0x42c2e8828f01ae 0x120c51f8017001a)))) (q (q (q (w 0x5120b6c6030bf6 0x62c00380410096 0xf343b185e702da 0x14b437b86d50bfa) (w 0x914124825f04c2 0x1f1c4f7887b0a8a 0x29ac191860d02ea 0x120c0ce80350912)) (q (w 0x132426381850d0e 0x15dc22f832d097e 0x5d4125887a806b 0x120c0ce8a6b0646) (w 0xcb425f81850d0e 0x5b601a857708be 0x73618785411395 0x7343fb848f0625))) (q (q (w 0x61434380bd0a5a 0x117c2bb832d14c6 0x136a01ac16d006a 0xc4c247854b02e6) (w 0x5b401a852f10f6 0x1a1c19684bf14c6 0xd62bb845f030a 0x61c003879103fd)) (q (w 0x616025812082db 0x73620f85750c19 0x5cc16f42758836 0x894389428785ba) (w 0xb7629c8786851b 0x127a16fc15710cd 0x78439c432d867e 0xc2413388c0870b)))))) (q (q (q (q (q (w 0x17921fbc573060a 0x176a245c41f0842 0x10a42e845db8852 0xfdc339c60d0bcb) (w 0x86418443f78836 0xfde36f83f70e4b 0x98c29180bd04b1 0x126c28081fe8e97)) (q (w 0x176c32f47af867e 0x98c13e448b8916 0x1ef61a380a08bb7 0x20a240dc0e3000d) (w 0x177a420c4110672 0x118429b485f8842 0x23664de85b8914b 0x1c241818609043e))) (q (q (w 0x14e40a4878711f7 0x272e02281fc929b 0x10a4306894d0ae5 0x9624a6c5d10836) (w 0x27be141827d016a 0xfda527c97f0c19 0xa5c38d86df129a 0x180c1a381cc87ef)) (q (w 0x43c06e80e1005a 0x87c0ba82650212 0xc1418482190426 0x6cc0b641cd8836) (w 0x14ac30381750dde 0x18041ec8a8d048a 0xa0c2c7844d017a 0x180c20b841504fe)))) (q (q (q (w 0xcec2ba860d083e 0x106c18783470052 0x73407d815f0bce 0x1b5417285ff0e36) (w 0xb2014c3f7052e 0xa4141817b030e 0x1c6c0e6816301f6 0x1b541fb82e50bfe)) (q (w 0x11341974029852e 0x107c30184150826 0xf941f885730c1a 0x6240c38731061e) (w 0x106c141827f0216 0x15cc16e88fa82db 0x384301841f0c1a 0x5240af802902da))) (q (q (w 0x1b541fb841b039a 0xa5c38d82e50bfe 0x5240b188d88053 0xa0c070860282db) (w 0x5d40d0819904ea 0xc1418482d905ae 0x8406f810c839b 0x1b2e0df86ca87ef)) (q (w 0x2c3a47dc9cb0401 0x25362fd86f70aba 0x18144e5c0350c15 0x2c562a7854d14cf) (w 0x1d7c2b883e912c9 0x15dc53249658aea 0x9fc06a89ac94cb 0x2c6e2c686fd0836))))) (q (q (q (q (w 0x2c764f782a304f9 0x2c743098a890da9 0x6840ce82009513 0x29643d7839c9643) (w 0xc341ae86788f5f 0x2c8e24b875e8cf3 0x2c9620883390ae9 0x28da1fdc31707f5)) (q (w 0xc1251bc58b0b12 0x5642dc4b2785a2 0x2cae2a383129653 0x9aa596c0c9021d) (w 0x160c060823b0a72 0x3061628125053a 0x2cb235ec4e90d79 0x10044444b2f924a))) (q (q (w 0x23862bb88e09113 0x1e82480c57b1201 0x2ca42ff47a1889a 0x2cce0af8a069663) (w 0x218259ac163100d 0x15ec47b4861889a 0x265e2bc899691ef 0x31a3d3c44d0f4d)) (q (w 0x11341cb40c785a6 0x283e2bc8a0e872f 0x29021dac3b514c1 0x6cc4f84a41889a) (w 0x2a8e0728aa294c3 0x25e234dc44d0d35 0x155c4b54979889a 0x22062c7888092d7)))) (q (q (q (w 0x2c92524c58f1491 0x15ec47f4b25885e 0x165e226859691ff 0xa0a59bc15108a5) (w 0x5bc5914b39833a 0x24de21589369647 0x7b2479c57711e5 0xb9441b4b3b85d2)) (q (w 0x24262738908906f 0xb7a59ec4dd0b19 0xbb452942df85ce 0xb96172895085db) (w 0x1fe03f80010101 0x206075800301d9 0x2aea075c42f12f1 0x97c58540ed84a6))) (q (q (w 0x294e27387e092a3 0x277a442c1571109 0x15543ab49df889a 0x1ebe3cf87ae8eaf) (w 0x2aee43d854b0a5d 0x7ea45fc011117d 0x11d45064a7194e2 0x75c0e44b0b8036)) (q (w 0x2d060148452967f 0x2cfe0fe88fb167d 0x2d0618481491681 0x1b7a5a1c30d09b1) (w 0xd8c1ad4b419682 0x9640018192968b 0x2d261c58482968f 0xa0a5a5c32f082d))))))))) (q (q (q (q (q (q (q (q (w 0x23ec56b4b4d8022 0x2d0e5a1849c95af 0x2d3e0c487c315d9 0x14da5a8c18915d9) (w 0xa5c38d4b538176 0x2d5e5a8828296ab 0x11925acc0491151 0x23bc24f4b5b896e)) (q (w 0x12242b84b5d88f6 0x2d860c3800696bf 0xebc36f821f0b71 0x11125b1cb551682) (w 0x1dc0034b658796 0x9f25b4c07916cf 0x98c13f42438486 0x26b43054b6b8ae2))) (q (q (w 0x2dbe4aa830496db 0xa65b1802908a1 0x136a5b1c24508c9 0x120a5b8c4bf14c6) (w 0xd5c3b84a97952e 0x1e6c36f4b738002 0xa65a08b550052 0x1c2411082bf1135)) (q (w 0x2fc1ef810a8dbf 0x59436f878b018a 0xa8415282d100ea 0x257c0ba8abf0346) (w 0x8040fe8709059a 0xa9611080290bfa 0x1f40b188050ba1 0x8040a48003054a)))) (q (q (q (w 0x2afc24b860d11f6 0x1c24166895f02ea 0xa9611080290bfa 0x180236fcabb0c15) (w 0x2da43cdc5b91522 0x52410082a51592 0xa42fe8709059a 0x206428542a58442)) (q (w 0x5d4152819d157f 0x884384895f059a 0xa960a480290bfa 0x2d062bd81bd14ed) (w 0x2a4e3008a930b71 0x17f43998b5580da 0xc225bac0690052 0x2cc08d4b778442))) (q (q (w 0x6742bd875e96f3 0x1e6a5bdc1fd057a 0x5240038ac90e66 0xa945698709059a) (w 0x88401485fd16ee 0x14e43b4853496fb 0x2c8c24684610b06 0x2dec0de82a70ebe)) (q (w 0x2df405980b5016e 0x5d415f8b77054a 0x1c24110895f059a 0x182a152c0290bfa) (w 0xafc3844535949e 0x2df620f845296f7 0x2dfe186835d0731 0x2825c0c3b902c9))))) (q (q (q (q (w 0xfa449c4b8380ea 0x125c18185750ae2 0x93c0ba8939845a 0x1c6c309891912a2) (w 0x101421d4b85854a 0x15242bc85910e8e 0x15d42b883e901fa 0x2e1e18182cd0612)) (q (w 0x9f400b85a5136a 0x1c6c3098b8504fe 0x2a9c15b4b89854a 0x2a9e00280b30566) (w 0x11e4232840511f9 0x3f455380e9080e 0x2e241668543060a 0x15c45c3822d0326))) (q (q (w 0x9f400b85a50aea 0x1c6c48c8b8504fe 0x1d0a5c2c2a50c26 0x184c38d857b128e) (w 0x1d0c43882b6928f 0x7aa438c2cd02e6 0x1343d085f914d2 0x5dc2c581a70d02)) (q (w 0x1c6c0b98aa701d2 0x9f413f80170326 0x181a0f5c1710c26 0x2e1e3008681943a) (w 0x444021804b0f42 0x5c40c981eb0566 0x1c6c0b98aa701d2 0x184c13f827d002e)))) (q (q (q (w 0x8c410280e9128e 0x1c0b881930606 0x9fc553827d002e 0x5cc4a882cd0c26) (w 0x180a0f5c2a50e36 0x2e26306894796fa 0x9fc0f58b8b81c2 0xc140a48951170a)) (q (w 0xa94309871b059a 0x2546059827e83d7 0x17445c6c8050c19 0x114a5c8c149171f) (w 0x3843018b9384ea 0x9f44b0819d1722 0x93c55d845f04fe 0x15ec0f58b850c26))) (q (q (w 0x2e560a482a50e36 0x26d25cbc0e104fd 0x2e5429a4b9983d6 0x2e6418182bf170a) (w 0x2e6e2578504972b 0xc225cec97f0c15 0xad25cacb99172a 0x257c0ba4b9f8af2)) (q (w 0x2e640f582a50e36 0x1d7c0ce8a889743 0x1182544c16f0af2 0x93c4838abb0306) (w 0xafc54485351747 0x1c6c5ca8ba10606 0x7ac5c282a50c26 0x2c742c841eb9732)))))) (q (q (q (q (q (w 0x2a26001811a854b 0x257a5c2c18916b9 0xf8c2a44b958426 0x2e8622d85169733) (w 0x7f45d2c17b1425 0x7cc1814ba78606 0x2eae16687431753 0x86418182a1174d)) (q (w 0x297e2c48a5e974f 0x2eb629d85890a25 0x5842dc83af11a1 0x182436a8ac30bce) (w 0x18021d7c6fd03d6 0xc0a468c609074a 0x12c08d4baf8432 0x24fa5d8ca150572))) (q (q (w 0xc0c37e4bb387da 0x5b40b24bb5857e 0x2b0c3098bb5043e 0x1bf40f586090daa) (w 0x118a1d7c3af0246 0x21344cb4bb58316 0x28440be8463000e 0xbfc0ba81fd0d96)) (q (w 0x1bf456182cf059a 0xd2c2bd81bd097e 0x1b2e30986d50e0a 0xd2c365884d0571) (w 0x181c2bd81bd0e0a 0x1b5430984c90996 0x1b2e37e81eb0c12 0xebe36583af0b09)))) (q (q (q (w 0x49a365c7750c11 0x21c201cc03900a2 0x894028c1751286 0x2ac2093c21f0456) (w 0x1b56184822b044a 0x213601485fd02da 0x2ede564821502e9 0x9fc141824102f6)) (q (w 0x2eee16587749773 0x25cc2dc884d0bfe 0xe6437587cc909b 0xaf43a680430e9e) (w 0x131c261827d056a 0x1f362bd81c106ae 0x20ec4a181dd12bd 0x9e423185990e5a))) (q (q (w 0x131c30687cd049e 0x7041ab841f0986 0x37407080070c06 0xebc3a2841b0af6) (w 0x131a3e6c0290bfa 0x11cc0db800706ae 0x6744288943031a 0x180c20f82750c1a)) (q (w 0x93c2bd88fd089a 0xa42fe83af0482 0x1d143e6827f0506 0x1f3601485fd075e) (w 0x2b7c0c48463097d 0x60c2314bbd8e5a 0x93c2bd894316e2 0x12c2d984bc977f))))) (q (q (q (q (w 0x15ec4af890103ba 0x93c2bd8bbf177a 0xa42fe81c1075e 0x4322d9c4f10c0e) (w 0x61c006872d02da 0x106c13c85b3000e 0x17f41d785d10e8a 0x14e428a45b38052)) (q (w 0x180c30585890ae6 0x384301841f0c1a 0x8ec12785b30506 0xa42fe83af0836) (w 0x254a2d9c5d1109a 0xebc3e685b3172e 0x2134303857b09e2 0x16ce01485fd0ba2))) (q (q (w 0x5240a786d50b71 0x114c3e6c1510bfe 0x254e52184c2909b 0xa42fe85b31099) (w 0x7ac59b85fe8b67 0x107c45e860c9487 0xebc20d8b970c06 0xb41878730977b)) (q (w 0x5ec0b4810d0212 0x2b6c0fe8ac904f2 0x290c20d8bbd0482 0xebc00080050376) (w 0xb2c09180290bfa 0x290e0f5872d0bfe 0x1d145dfc6a7000d 0x7ac3968a431783)))) (q (q (q (w 0x17f41d785b30c12 0x18222d9c5d10052 0x24343004a43921a 0x401485991787) (w 0x21443064599800a 0xacc20f857905a6 0x38413c8603057a 0x23dc55c8606978b)) (q (w 0x182c42882d50ed2 0x9fc12782411286 0x16640bd8189178a 0x17f40dd81190c12) (w 0x181a2ccc3af0052 0x250c16a88f716ea 0x2b6c0fe81ff02f6 0x6ec2cc8bbd0482))) (q (q (w 0x16661d780290bfa 0x17f40dd8b7503fd 0x1dc5aa4ab98052 0x2eb43064b5580d2) (w 0x1c8c30288510e5e 0x2ae456d8b550406 0x8ec12086070c16 0xae415988f70af2)) (q (w 0xebc08c8599057e 0x166601485fd0376 0x15ec3ff84631499 0x27ac30487750c0e) (w 0x2cc4179806d0e46 0x16640a481cd0bfe 0x4642e883af0376 0x16cc2f380290bfa))))))) (q (q (q (q (q (q (w 0x1cb40af81cc85e7 0x179c2e883af05e6 0x204c2fe41cd8b66 0x2cc422542f38052) (w 0x250a2ccc6090b72 0x2d5615e82b905aa 0x9e40ba82d30565 0x2ee40ff8203042a)) (q (w 0x464002806d159e 0x9041594acf8376 0x2ae43034b7585a6 0x5ec5aa8ab98af6) (w 0x2dd42cc8adb03fa 0x17f408c872d0376 0x1cb456783af0052 0x17f41d781cd05e6))) (q (q (w 0x16cc2f385d10052 0xbce0388202839b 0xa42fe8bc1075d 0x1cb20e6c1cd0ba2) (w 0x16cc2f381cd1026 0x73601485fd0ba2 0x1cb40f589c90c11 0x89411589428b33)) (q (w 0x16e40b083010b67 0xebc39682d10b32 0x180a4e4c0290bfa 0xa0c0728acf9566) (w 0xb3c4a18181175b 0x17f41d785b30606 0x7342f3814d0052 0x25ce4b985b89773)))) (q (q (q (w 0x7344e485e71772 0x272639681eb0c12 0xc1c2cc81610b71 0x46c1594bb985a2) (w 0x5d40c0827c977b 0xebc5de82cd059e 0x2ef600380290bfa 0x16642dc81610da9)) (q (w 0x17f400389c9177a 0x272639681cd0052 0xacc2d985990b71 0x17f41d782d10232) (w 0x25ca2ccc72d0052 0xa42fe83af0b66 0xc125dec1eb0c12 0x18025e2c0f102ca))) (q (q (w 0x3a40c987a1143a 0x2f14115827f04fa 0x12c021857b0c0e 0x2ef415982b50222) (w 0x3c401485fd075e 0x16642f380010e5a 0x25ca5dec1cd1392 0x179c5de82ff0daa)) (q (w 0x73401485fd0b32 0x272439681eb0c12 0x13141aa891e8b33 0x241c141846301d2) (w 0x15cc2b8819d0922 0x18343e1857b0002 0x132426586071556 0xb340ba81eb0c12))))) (q (q (q (q (w 0xebc01485fd059e 0x1614078872d057e 0x7342f389c9057e 0x25ce1278b9e898b) (w 0x166439684c50605 0xa42fe85991772 0xaca262c72d039a 0xaca2ccc2d1022e)) (q (w 0x2b3a4e4c24d12a2 0x179c0a6827f01c6 0x131412685991557 0x73401485fd075e) (w 0xb4455544c58e5a 0x17f41d7824d0e5a 0x9fc1d745998052 0xebc12682b70166))) (q (q (w 0x1dca555c0290bfa 0x142cc8aab0af6 0x1cb40e680290bfa 0x1e845e14599898a) (w 0x71c074804d008a 0x74400b81990326 0xebc181827f04fa 0xa9c2cc81cd01e2)) (q (w 0x17f42bd84c5055a 0x1cb40f586090052 0x2aae0a483048ee7 0xa42fe82a70ee6) (w 0x179a3b9c4c50e5a 0x17f40a4814d164e 0x1dd25cfc72d0052 0x2ef61818bb9857e)))) (q (q (q (w 0x21c437f81750332 0xa42fe83af04fa 0x1dcc39681eb0c12 0x106c2ba4bc58c0e) (w 0x250c2dc81a10896 0x23a40e881270c1a 0x93c150860b0606 0x181c01485fd075e)) (q (w 0x1cb45e281eb0c12 0x7342628773173e 0x1dce00c8282824f 0x1814242818d0902) (w 0x2f162c485a70ace 0x93c483801704fd 0x2f264a1827e978f 0x2eb45e5c0170302))) (q (q (w 0x49c0e081b7000e 0x2e7c01485fd075e 0x49e0e684c50b32 0x28f43918011115d) (w 0x1c1425f8ae108c6 0x17f40de857b15be 0x250c13e41cd8052 0x16663828464898b)) (q (w 0xdfc18a834b0906 0x80c0ee80690702 0x22be2c581af03fa 0x7ac570c3a50c11) (w 0x9342488bb6973f 0x62413e85710482 0x18221d4c3a90b72 0x2e7c39683a916be)))))) (q (q (q (q (q (w 0x25cc45780290bfa 0x6bc0c481fd03b2 0xaca1d4c0290bfa 0x2da412689350166) (w 0x6bc0fe820303b2 0x181c0348a7e915f 0xacc2c7857b155e 0x29fc3034935856a)) (q (w 0x16e415784bf155f 0x2aba157c0690c02 0x1a415782b90af6 0x18042dc89350406) (w 0x8da157c1af115e 0xfac07c80cf02c2 0x9ac1828303154e 0xa42fe8175059a))) (q (q (w 0x52422540cf83d6 0xa3418282378b72 0x33c0b982cf12be 0x182401485fd04fe) (w 0x15c40ce85730836 0x89411b40cf83d6 0x250c167895f060a 0xa42fe819d019e)) (q (w 0x15cc20d81eb0c12 0x106c22540cf8ae2 0x2b6c39642378292 0x101c074428d83d6) (w 0xea44578600926b 0x16e21d4c0290bfa 0x1cb42d98305046e 0xa34304849b0752)))) (q (q (q (w 0x9040d084c503b2 0x15cc1a180290bfa 0x1cb4167830304fa 0xaba457c0290bfa) (w 0x77410a897308c6 0xa42fe81af03b2 0x1c400342af8752 0x6bc15781fc8753)) (q (w 0x182401485fd115e 0x22be2bd84be855f 0x28540218a270505 0x135c0de86a50572) (w 0x5ec0b780290bfa 0x289e396821d0dfa 0x26b2557cad3000d 0x38c06a86030846))) (q (q (w 0x106419b87a4973f 0x2a8c40d4bad8826 0x118419584809037 0x2f365808604976f) (w 0x2d325e7c0dd0215 0xcf42ba4b4d8026 0xc741cc4bd1867e 0x2f560d081fc97a7)) (q (w 0x9044e04bd78aea 0xa42fe890704fa 0x9042a44bd9875e 0x10c3ce4bdb849e) (w 0x15e44b98bdd857a 0xfa45ed89bf02ea 0x2f7e01485fd075e 0x179a5f0c69f0c01))))) (q (q (q (q (w 0x99c1598119109a 0x15c41f48bdb17be 0x49c0bd80070836 0xa42fe83af17b2) (w 0x2f660c38202909b 0x2f6c0b98bcb04f9 0x2f1c2b883e9137e 0xebc01485fd109a)) (q (w 0x2bb40f5872c909b 0x26b25efc187031a 0x2f1c301860b0836 0x2f7c14180e501aa) (w 0xa42fe83af0ada 0x2b6c0fe4bdf909a 0xd0c5ea849a97c7 0x2f54248817497ab))) (q (q (w 0x21342b68be3055e 0x17f41d7827d0482 0x1cb2157c1270052 0xabc2b683af019e) (w 0x73423540cf909a 0x162413f824f1286 0xebc01485fd0b16 0x181c0348a9288d7)) (q (w 0x7340ff87331592 0xa42fe817515b6 0x2ae415e4a93875e 0x2ae601485fd1152) (w 0x114a5bac11916e9 0x106c55c82231652 0x11ac13c81eb0bfe 0x15b45a881890c0a)))) (q (q (q (w 0x1c0bb819d019e 0xebc426848517be 0xf41bb40cf855e 0x140427e84490096) (w 0x2ae45ba82b30626 0x2a4c12082670a8e 0x125401485fd000e 0xebc06785750ae6)) (q (w 0x11ae5a68bd8855f 0xeba157c3af055e 0x2f7415a446b88d6 0x2a4e0ec88fa909b) (w 0xc3c24d818915e6 0x2ae62c8884d17b6 0x1b43008a7f0b71 0x126c391806916d2))) (q (q (w 0x2ae42bc8549061e 0x1c30480290bfa 0x181c0b982af08d6 0x33c2ba83af039a) (w 0x180253fc0cf0ae6 0x2c941ca86031516 0x15d40258bd10672 0xacc49f872f07b2)) (q (w 0x151c2a18af10af6 0x18142b987e704ce 0x13144a181770312 0x11ac0038a7f02ea) (w 0xebc01485fd055e 0x33c5eb42af819e 0x49c15783af02f6 0x21440c18174819f)))))))) (q (q (q (q (q (q (q (w 0x17f40f582cf059a 0x15ca157c3af0052 0x11ae2c585891636 0x624302872f115a) (w 0x15ec30582af0e5a 0xaf44cb82b30e1e 0x9fc07180b30c06 0x1624067824d04fa)) (q (w 0x33e1d780290bfa 0x9fc3058b9f0ba1 0x93430685790e8a 0x29fe01485fd075e) (w 0x33c53f89510579 0xa42fe83af049a 0x2a2e0678a4e92a3 0x2a2c30589c71575))) (q (q (w 0x5d40c18605090e 0x7ac16782cd0c12 0x18342c585890e5a 0x9f40bb82bf019e) (w 0x271e01485fd075e 0x1f9c5ce88d50a61 0x33c306884d02ea 0x5c0038111057e)) (q (w 0x17f415e895104fe 0x9f44e3817b0052 0x3842e848d5875e 0x297e52f8606938f) (w 0x23541278a8b0c15 0xafc1d780290bfa 0x9f40bb8a8091ab 0x2a0601485fd075e)))) (q (q (q (w 0xa42fe85791739 0x33c30682bf11aa 0x904008827a91ab 0x17f40c38be30406) (w 0x7ac39683af0052 0x2dd445085e69517 0x25cc30580cf0c1a 0xa42fe83af11aa)) (q (w 0x2a2c00381eb0bfe 0x29243014ab992a2 0x11bc18b8279062a 0x29dc0bb86010566) (w 0x2b6c5f187331152 0xa42fe858b0b12 0x7ac39688d5075e 0x1cce4a88a8b000e))) (q (q (w 0x18342438ab90c11 0x1cbc3994a8b819e 0x2a2c399cadb1682 0x121c30481eb0e5a) (w 0x23544b980cf0c1a 0x2a2e01485fd075e 0xebc46a89730e65 0x7ac39680290bfa)) (q (w 0x90454082b48e67 0xebc01485fd0e66 0x1a5a399ca8b11aa 0xad42bd827d0e5e) (w 0x23544b9858b0b12 0x1a5e01485fd075e 0x25cc305857b14bd 0xa42fe83af11aa))))) (q (q (q (q (w 0x297e54586970476 0x25cc30585891601 0xa42fe83af11aa 0x2a0654586970476) (w 0x2ae65b881dd097d 0x25cc23384630606 0xa42fe83af11aa 0x17fc5408a5f0e66)) (q (w 0x83e10785b88e67 0x250c25f8a271151 0xae44a883af039a 0x1cb446a80290bfa) (w 0x297c39982f11602 0x118c54586970476 0x25cc305858908ce 0xa42fe83af11aa))) (q (q (w 0x1744242885a839b 0x6406e860308fe 0x16240c6828301ca 0x73430280cf0c1a) (w 0x6845ae4697875e 0x49c0c486cd03fa 0x73430280cf09e2 0xebc46a897308ca)) (q (w 0x9f2278c0290bfa 0x1cb40c48be30482 0xebc01485fd03d6 0x1a5c02580068e67) (w 0x15ec15c8951098e 0x17f4399860909e2 0x73430288d50052 0x3742f28bc48d2f)))) (q (q (q (w 0x234c34b45e5875e 0x13c42bd82b50476 0x73430287330c12 0x23544b9860b0b12) (w 0x1da401485fd075e 0x33c46a89730c16 0x33e1d780290bfa 0x9fc00b80b3000d)) (q (w 0x17f402482ab04fa 0x73606783af0052 0x2d3413e8b211285 0x1cbc45644f1830e) (w 0x180c302846b0e1e 0xadc40d818914fe 0x1c126827d04fe 0x6bc1d7858909e2))) (q (q (w 0x17f439681bd0376 0x73430580cf0052 0xc5418b8be088d7 0x15d42b88a3707d2) (w 0x7e42c78a7f0c06 0x9fc15b881b02ee 0x6ec1d7824d04fa 0xa42fe81bd0c0e)) (q (w 0x144a278c1cd019e 0x2a0a34bc58912ce 0x1a5c3068487052a 0x8ec120828d0c12) (w 0x61c5a6827d0402 0x181439784f1000e 0x2f042e8846b0d9a 0x182c0dd85ff075e)))))) (q (q (q (q (q (w 0x17f439681bd08ca 0x9f2146c0cf0052 0xa8439683af030e 0xa42fe80cf051a) (w 0x121e5a1875e88d7 0x162c2c48a230ae1 0xa5421188aa89e3 0x5d413384f10c1a)) (q (w 0x9f42e8817702f6 0x6bc2ff83af1782 0xa34150860b0376 0x17f439681bd0e5e) (w 0x9fa211c0cf0052 0x62413e44f181c6 0x180c21186050b17 0xa84235800709e2))) (q (q (w 0x1cb40dd83af051a 0xa3601485fd019e 0x9fc0c489cd1149 0xa341278579120e) (w 0x17f439681bb037a 0xa3606783af0052 0x273415b82dd0a61 0x15e448381cd04fe)) (q (w 0x108e1d780290bfa 0x71a157c2af0519 0xc0c2bd81d103e6 0x17f40e682af056e) (w 0x108c14680cf0052 0x15ec0e682b6855f 0xc0c0e881f3038e 0xa3406780290bfa)))) (q (q (q (w 0x180c20f85a6839b 0x604302800709e2 0xb343b481750306 0xabc30681cd03a6) (w 0x33c1d780290bfa 0x182c14681eb0c12 0x7361d7827d0846 0x250c0d789010395)) (q (w 0x73406782ab051a 0x72e01485fd075e 0x73415083030519 0xabe06780290bfa) (w 0x93c30587690bc9 0xa340f586090ac2 0x1c0e581810506 0x17f41d781cd049a))) (q (q (w 0x8dc18244238052 0x1824211860d0aea 0x68406782a103d6 0xabc2d985b90396) (w 0xa42fe81cd051a 0x58c36a41cb875e 0x72c0dd8126839b 0x33e01485fd019e)) (q (w 0x72e2a781278b1a 0x18140bd85f909da 0xb3c16681750306 0xa363e18570846f) (w 0x67415f82370c1a 0x8de16782cd02ea 0x9f2157cb810a15 0x27042ba4237846e))))) (q (q (q (q (w 0x12444e0883a8847 0x16342aa860508d7 0x182c067897f0c1a 0x69407d82ae8b4f) (w 0x25140c1848d0612 0x18243028601045a 0x17e427184ed09de 0x5d415f85a7174e)) (q (w 0xb4412782cf059a 0x8645084237846e 0x1c7c27186ab0bf2 0x1f342f342af8c12) (w 0x137c30245a785a2 0xabe30482af0bcb 0x17e430381bd17c5 0x123430284ed09ca))) (q (q (w 0xabc1168abf033a 0xb340ba82970b4e 0x169c40c42af859e 0x1a5e4a6858c8b4f) (w 0x8dc06785a70a16 0xb340ba822d055e 0xabc09345a7859e 0x181411b85fb0aba)) (q (w 0x1cce01a86068dab 0x1dd430347cd8c16 0x182a452c03510b7 0x182436a88a51132) (w 0xafc06782af0b4e 0x15d211bc2370bf6 0x25d43fa42af937e 0xafc4bf45a78af2)))) (q (q (q (w 0x22960bd82828dab 0x187a455c1af1429 0xa7a456c64d02f2 0x13a433048d38052) (w 0xa435e48d589da 0x259e244891092a3 0x12a24bac0291495 0x186a511c1a909d2)) (q (w 0x1992513c02905de 0x15641394a378aba 0xf40324273847a 0x179a032c1470282) (w 0x20142ef41138226 0x7ae0f5858c900b 0x1632525c3b90a15 0xa414e4a5f8052))) (q (q (w 0x29fe5e58282853b 0x1a540c37509b5 0x2a9c0034a8381be 0x5c133817315e2) (w 0x2a2e131827d04fe 0x50409e805f088d 0xd04045802c957f 0x18642dd86448117)) (q (w 0x18940bc86608b77 0x193a30cc1ef0d7a 0x8d2579c4ef09d2 0x8d6051809f033e) (w 0x5d44a18bab04f9 0x163c1818b950432 0x2c6e10f83069603 0xc1a5a1c24f0a61))))))) (q (q (q (q (q (q (w 0x13ac1c04b75844a 0x7740514b9f862e 0x5f41004ba783c6 0x2f060f08a769757) (w 0x2f1610a821b02e9 0x27ba5eac0dd0505 0x62c4214bd78a1e 0x2f7612382b69087)) (q (w 0x2f7e23d8b2116b9 0x1a426c1bb1099 0x1cc3a94be1822e 0x2f8e0df81fe8ea7) (w 0x7fa5f2c4dd14bd 0x69c5284be780ee 0x24460cc891094a3 0x8025f4c0790ef9))) (q (q (w 0xbe25f5c079030e 0x21da2b2c5830aca 0x5fc4c04bed840a 0xbe25f7c45f1303) (w 0x1d7a5f8c2c30052 0xc4a5f9cafd03ae 0x21ec1eb4bf5804a 0xb640ba4bf78a6e)) (q (w 0x2fee0af830897f3 0xd8419983dd0615 0x161422a81250b06 0x2ccc377412588a6) (w 0xcd4285430b97f6 0xd860bb85a08667 0xef449288870625 0x4921eec7db0776)))) (q (q (q (w 0x97c384412584ba 0xd1c1a0850a84bb 0x414006876c8b43 0x28323b6c2650212) (w 0x137c32b4bfb8026 0x2ffe272865697fb 0x51a600c9250ae9 0xa43ac4c0387d6)) (q (w 0x301610688768eb3 0xa40f4826f0535 0x132c1a68a2284df 0x13341dd8862980f) (w 0x9be161826e9813 0x14243a383710625 0x27662bb89d89817 0x952606c0290535))) (q (q (w 0xf9c6054c0f817a 0x304615f87589817 0x25fa609c5650b19 0x7742614c158586) (w 0x134c48e4c1783a2 0x2c32269c5090a16 0x2c36269891d8776 0xa7c14d80a904b5)) (q (w 0x17405140a98052 0x9f447d8ad484b7 0x214256ac189147a 0x2b5a60ccaed04c6) (w 0x23ec4fe4c1b82f6 0x19762a6865c93fb 0x15d260ec0d9000d 0x27ba60fc48f086e))))) (q (q (q (q (w 0x1ac59d4c2182f6 0x5c43b6827a9847 0x2594282427b84be 0x122411088308edb) (w 0x1ad439d866092cb 0x1cee14582f88d6b 0x30962a885570ce1 0x1832613c00d0215)) (q (w 0xb540ba4c29883e 0x6bc3af4c2b85a6 0x30be1058794985b 0x524614cc2908a5) (w 0x2b5e0c38ad69863 0x163c47ac1bb11e9 0x30d608c8b549867 0x163c5aa81d50289))) (q (q (w 0x12345254b5585aa 0xaf40e982e2986f 0xae261cc58f056e 0x113a61dc1e103ae) (w 0xae4171874d06ae 0x2cea61ec58f0382 0x125c2854c3f8416 0x2b1603c8ac49883)) (q (w 0x125c35a81bd0c29 0x17e2621c5751076 0x2a1457148a99152 0x125c24481750c0a) (w 0x182401a85e4950b 0x2a145c945e58e3e 0x13a43034a858bca 0x6bc0db85f915c7)))) (q (q (q (w 0x311e4a08c42988b 0x95a624cc4502ea 0x163c62482b5150a 0x1c36386860a950b) (w 0x150c3864c4b8492 0x16345428c4b04d6 0x44408b81290256 0xae2095c0cf0292)) (q (w 0x2e4a542c58f1892 0x2a1416a8175092e 0x42a625c2570bca 0x114c20d82750346) (w 0x2d454282d502ea 0xaf2542cc4b0186 0x2a162c78a851892 0x245a587c4e5161d))) (q (q (w 0xb4c15b8c4984c6 0x5240958127150a 0x17ea095cc310b1e 0x4ae0958a858abe) (w 0x155c332888f000d 0x2d544a14c4b8ab6 0x3f40808283033a 0x5d2080c5730ae2)) (q (w 0x5125aac81116aa 0x31362c782b9007e 0xa0c6258ae50b19 0x46400380dd178e) (w 0x18540934ae58e8a 0x12440d0849703fa 0xb541508175033a 0x15d45aa8007189a)))))) (q (q (q (q (q (w 0x2f6c4df85570196 0x93c12081010c16 0x6742ba41018e8a 0xb4c16a80fd02ea) (w 0x40415b827f04fa 0x4ac067858f15ca 0x150439841019862 0x130a095c5730216)) (q (w 0x155c31444d189a2 0xb2c2f649bf8abe 0x312e24b876c96ab 0x158428782cb0249) (w 0x1c9a092c70d019e 0x492386c72b006a 0x4960a485e70222 0xbca626c1011862))) (q (q (w 0x1dfc30442f3837a 0x313e27684e30c0a 0x2a7c0ba8c470f3d 0x1c9a623c58f00ea) (w 0x17e462386f90efe 0xb2c2c68169189e 0x5242af82e70bce 0x1944244864c988f)) (q (w 0x1c7c587857098a3 0xadc0de82670c0e 0x17e4624858f057a 0xb2c2c68c47189e) (w 0xb9c2af81490bce 0x311e4928572961f 0x31340808b0f1861 0x76457e4b0f8bf6)))) (q (q (q (w 0x86c5634c4983c2 0x106c4d48572958f 0x17d42ab83cb08a6 0xb2c15b823b049e) (w 0x252a2fac58f057e 0x93c61c827f01fa 0x1e7c07e8c429353 0x25c454f8943114a)) (q (w 0x1e7e3a2858f0bf2 0xfc4003801f179d 0x25043a2857317b6 0x1dfc3304a9f8292) (w 0x138c54f8c3d0cd2 0x9043cf84ed09d2 0x15ca3cfc14902d2 0xadc13f826701fa))) (q (q (w 0x1e7e3cf858f1872 0x163454fc5570c15 0xfd42fa879f179f 0x113c09289a90292) (w 0x2c32092c0cf07ea 0x6dc26845f58452 0x4040928b0e8f3f 0x5d2080c5ff1862)) (q (w 0x1e4101412595e2 0x2ec42618b169353 0x5d44da81d103ba 0x9d42b981a104c6) (w 0x114c181858f0836 0x5242fd855f046e 0x13743284b0f82be 0x13cc3054c3989ce))))) (q (q (q (w 0x30a261ec6090bca 0x189a587c149161e 0x312a621c6230912 0xd1c0164c4d845a) (w 0x2b40d0810b18a7 0x106c13a80030166 0x182213ac4530236 0x12413a4c55967a)) (q (w 0x8dc15b82b50606 0x58c0af858f0292 0xe942e54275961e 0x9d22e5caa10b86) (w 0x13b43264275875e 0x26f43044aa189de 0x315e12089b5161f 0xadc15a80dd13ad))) (q (q (w 0x16e41818c5704fe 0x58c2c78149046e 0x40608082750e8a 0x120213ac58f0e01) (w 0x57422447018922 0x2bf41318ada98af 0x1f54272860516be 0x17e435586070e3e)) (q (w 0x18242448b9298b3 0x316427684e30c0a 0xae40938297188a 0x5240b48137025a) (w 0x40462b855f0b1e 0x31160a48c290bf6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(19,954875282531164297),(20,516155),(26,16309379303),(28,2767281844628207312907),(40,619040748924423079455479922856),(50,544755279439118145865691332752),(63,113261375783055),(64,117659959230615),(69,941344690694856838),(84,282268465021333457680875208744),(96,56826191522497868706586650),(99,8117409665079062012051),(103,63),(117,1121529362552316105),(118,1099011912359174291),(128,8228238751607624507479),(137,10469466139),(142,12483526811),(143,806178422186795034),(146,9039909001650465210507),(147,966766),(149,616567589777460635570128732296),(182,106113677860977),(194,111612913737874),(229,8121073767),(230,106115422691473),(245,132504104124526),(263,79172420902959),(282,4868293345967603203088656224075916),(283,12953559227),(287,34456378341592113233592338),(289,100617462005907),(301,62870636653085369849487502),(302,1085473625216540847),(311,294662977208302379928343928874),(313,4243030392569445408790),(314,1004406083547447435),(317,57128497300361709953925264),(323,105565801365660),(326,16712007740),(332,2393609092689340831520927024373787),(334,32989308665882),(338,8929224034708830453926),(343,1121531013631901876),(355,8670969627573977735313),(366,2007229),(367,35737819283481),(370,9187564043215508561952),(373,102266258841655),(374,55312414801313917301022762),(377,8670811983992216232071),(389,106114617417881),(401,8892398125847945208020),(406,1117024664621293736),(409,1085495067035623600),(423,32039633624114613744893962),(432,752167662586880050),(446,58829241442374),(450,74962293182682366792278184),(455,136904701575369),(459,7933036814230610911367),(468,788210208870621322),(471,1491007),(474,1121528814205788361),(475,116562259992721),(481,131955422773392),(482,959381633421082768),(483,131955691233424),(494,75264598474125004569256081),(507,7969961806681882173575),(509,4353895520541424082966),(529,136905439903924),(548,1810588),(549,62128312811537),(564,616567892008640794358029500486),(565,1121529363625836713),(579,614091106010991057464523587752),(581,136353804386393),(593,531488535422525522),(610,842273747176325286),(616,9224430495480707129514),(617,9187564032779745624237),(632,118209782366355),(633,544998784414638168),(639,8892398111550401233038),(650,531488535422361650),(666,16644980796),(671,1121531013698519208),(690,4464648029931657723936),(709,127005875388591),(713,224853617901608),(714,3318049),(715,1040449725315334286),(716,8929287105995609694383),(717,3350827),(719,136355079839911),(720,132504641470601),(721,481917598876016666),(722,9187564044322335940742),(723,73450582312183786861117594),(724,224306009833544),(725,1085496716772614289),(726,549710062648836114465542234251),(728,121510599155912),(729,7121285486199533084817),(733,8855301942176215605295),(741,131955220938833),(743,1116978479696125980),(749,134702456807590),(754,16309420143),(760,1053928081825734717),(762,1121528812594897041),(775,105565331505215),(776,9224435015574619799756),(777,12215238719),(778,131956831797359),(779,131957100232815),(780,4746653354682745509547569660157966),(782,1728586),(799,963875885588340800),(803,1117025761380720704),(814,1089988765688979542),(825,16644243545),(826,126457662546031),(827,14832836817),(828,8634076139426289926282),(829,2398355983548618637329),(830,1117019161626460249),(831,1117024659184681049),(832,15704121370),(833,8670969627573977489550),(834,100067437764751),(835,1094503917638443206),(836,119311441690777),(837,1080990364070625361),(838,16107307089),(839,1094475326778589318),(840,64878770184254),(841,66528037625918),(842,67103057766456584139636823),(843,1085495615515639870),(844,9150666051479267770566),(845,972895730972352647),(846,119311240405195),(847,8191331766408306016398),(848,71334740879533037279838348),(849,954876934080757899),(850,1058448728514674830),(851,100617059246215),(852,6309281903255759478822),(853,129204092354606),(854,66528036986897),(855,105565599940671),(856,8191322754810400415879),(857,136354878636151),(858,131957100691567),(859,136351656632407),(860,136353804632183),(861,136354878374007),(862,3947882487389555646478),(863,601708380518645410685210747014),(864,1094477525801844870),(865,9261202387537900388491),(866,34156212980577554080808998),(867,8191349782456284356758),(868,36574359983911165934223398),(869,16107003964),(870,1044962122311065775),(871,136904768675993),(872,292766965087731744),(873,132504104542368),(874,12684566643),(875,102814874558598),(876,869296994744795292),(877,1040449725382910154),(878,1117005969500332110),(879,9224489053819258683506),(880,14362787959),(881,792729753295634571),(882,869298093920985248),(883,1040432131183337622),(884,136905573982361),(885,1121529912374952103),(886,869293696008708268),(887,106114953126063),(888,1117010367815278650),(889,16644751479),(890,16643973175),(891,16644489335),(892,16107815023),(893,8228094636420488282251),(894,12886392895),(895,1126006022265520301),(896,1121523314097201318),(897,842269349062525062),(898,1062978718233223343),(899,1116998272918937664),(900,132504104698031),(901,1094504467595583658),(902,16309141615),(903,138001259356243),(904,1085494517078286505),(905,128105185681580),(906,1085473625686253728),(907,67103057766500568564818064),(908,103916131229862),(909,12483674175),(910,8523265060698026549423),(911,16108044399),(912,1044962120432017583),(913,1040432130981970062),(914,106114617516192),(915,15436726383),(916,1089997560506671187),(917,15705161839),(918,12886327359),(919,133056611278947),(920,116560246309013),(921,16309346410),(922,8191327264458348347539),(923,999917329071677587),(924,9150670557827942449320),(925,4464404833902378016800),(926,1130538209128112274),(927,869295345141883022),(928,133055269232743),(929,9224241334399477915818),(930,102816619372691),(931,132505715417264),(932,72543740508641409404895374),(933,134704335896755),(934,1126029113016426669),(935,131957301846188),(936,545000433816109112),(937,8523395675534191108231),(938,292768064397901853),(939,63229100089406),(940,517946946456313882),(941,6494024117452704669832),(942,130307833077932),(943,1085496168627437740),(944,7785554027),(945,7248240669),(946,292188609688972200265315115030),(947,1049405241550602296),(948,16643956851),(949,54407565543407564495143048),(950,1121528813937098924),(951,66528171483165),(952,69521425946094037854437510),(953,109413689245831),(954,7584178236),(955,8191291231259122057351),(956,136903694057532),(957,545000433816059954),(958,8633913992245169733770),(959,75264524642021446341066784),(960,72846488431768659466584096),(961,7121280980950436905116),(962,1085473625552003228),(963,1548404),(964,4464643554371321651225),(965,132505379938511),(966,33249260347934903093248014),(967,1126029114626760843),(968,1126029114626662539),(969,33249260347934903160397838),(970,4464404833902042415136),(971,1058448728581857422),(972,105561236906039),(973,13825605664),(974,103915594293390),(975,9224430495480707244205),(976,1040449725315760270),(977,968390482010407111),(978,121510599164104),(979,1085485721589465289),(980,9150670557827942711496),(981,968389382498336903),(982,100615380688935),(983,4726370957172189611122971573862534),(984,136903694622889),(985,1058442130840731787),(986,1062978719843958971),(987,7121280982050149761170),(988,136355885326525),(989,1094477526070509718),(990,70427603743407104456769676),(991,9224466514380846350490),(992,12953428128),(993,2007100),(994,977398780709625990),(995,1126033512673812693),(996,118209782145162),(997,1094498968359362743),(998,15503081578),(999,100617461874835),(1000,66528171900990),(1001,127007620407462),(1002,130307833176236),(1003,73752592532275843088703636),(1004,62129588420682),(1005,1121528813870252208),(1006,106115489833113),(1007,1085496168627806416),(1008,495454789460156458),(1009,810744151671111819),(1010,8892375597952793968813),(1011,1126034609567867050),(1012,16309272763),(1013,515043509127709532471063355532),(1014,1040449725517127830),(1015,999913480378343563),(1016,64876488146991),(1017,66527836299326),(1018,9224471048769685119159),(1019,9224489063168194805970),(1020,495439394686246926),(1021,1085497818096238760),(1022,61057026490673648194666635),(1023,8966176068551893532811),(1024,16309379294),(1025,1085494518957400233),(1026,1053925883809447968),(1027,106114214789265),(1028,1035925232752582790),(1029,75566534713553545852207242),(1030,569517707998579937309006938246),(1031,2007148),(1032,100616656593031),(1033,106115422724249),(1034,5903647236803349586055),(1035,35738087784473),(1036,1712160),(1037,7932924208295196156042),(1038,56221766037669437796352171),(1039,60480052453438),(1040,34088820293661),(1041,999917878962176135),(1042,5906112537),(1043,999913480378728583),(1044,69521425955105635693084872),(1045,71032878404550149388493005),(1046,569519823360496332880223518854),(1047,74962440756647601322213550),(1048,1035928531555958952),(1049,75263601795935744734019654),(1050,7584022607),(1051,35738087735338),(1052,14161469587),(1053,136904701575337),(1054,1121523315976364201),(1055,9224493566767821938869),(1056,70428415494743934782554318),(1057,1040455772629491847),(1058,1121530463808970968),(1059,8191291231262276378759),(1060,1269842),(1061,62870046267194771252543623),(1062,9224214307853374431371),(1063,1080992019110232231),(1064,9187568551774012211367),(1065,9224493566766748197045),(1066,1085497266327126161),(1067,136905573965977),(1068,4966539293),(1069,15704399932),(1070,1085473625149415592),(1071,1053925882802675799),(1072,1040450275608510671),(1073,1121528814205984976),(1074,896276804355612686),(1075,2398355982998929932313),(1076,12282380423),(1077,60478978506807),(1078,7181320271),(1079,1085489020191482032),(1080,619040748924423079455949734062),(1081,75566497644411818020651146),(1082,9224425995178608017555),(1083,35738087718944),(1084,47834259185689),(1085,1126033512673747122),(1086,62129588420687),(1087,64878367334462),(1088,1130537113307701449),(1089,1085496168627699916),(1090,544971293200973849),(1091,9187573055923462799573),(1092,14564352151),(1093,9224471048769685340372),(1094,1126033504149856307),(1095,127005875183751),(1096,9187564044875917402320),(1097,8191327264458147291289),(1098,100617260769449),(1099,8523395679382683172999),(1100,63229301080119),(1101,132505111232572),(1102,5503410205),(1103,7785160733),(1104,66528171532317),(1105,9224453029973129404618),(1106,100617059377302),(1107,64878769987646),(1108,792727003308638254),(1109,9224218816400804126867),(1110,8486430115490425069607),(1111,1062978719843836074),(1112,128106058031264),(1113,8855306445777454497936),(1114,1085473625619144864),(1115,63229301284926),(1116,75264524642109967228846280),(1117,999917878961684563),(1118,16711876668),(1119,999917328870269063),(1120,103915929870504),(1121,127005875314838),(1122,8121114732),(1123,614090803558139192280023195848),(1124,999917878961061959),(1125,8191327264451636879434),(1126,8929224049554385174726),(1127,1085494518957662409),(1128,16107814993),(1129,32989308600346),(1130,128658296397871),(1131,1121523315976626377),(1132,9664602144),(1133,132506990485680),(1134,1085495067505336465),(1135,9150679564477508780242),(1136,1094504467595583690),(1137,8191327264457341984921),(1138,869298643475431581),(1139,62871706699349633019265160),(1140,66528171925611),(1141,8560081976655523029137),(1142,65289816484907333759189128),(1143,127008761258150),(1144,62128313196576),(1145,8966180598543021744334),(1146,9224218816400803995787),(1147,1058449279075721355),(1148,118207768879242),(1149,96768768655499),(1150,15772401851),(1151,8855495625551522644155),(1152,1058452027854921882),(1153,8929264585249633525961),(1154,1085496168560664777),(1155,133603213631654),(1156,58829241442318),(1157,132504104468625),(1158,7583948832),(1159,1085497266528592017),(1160,70126220951324129169359015),(1161,14563278880),(1162,16712106073),(1163,16712106016),(1164,132504104689837),(1165,9224457533572756660429),(1166,132505379938449),(1167,136903762043084),(1168,1121523315976560841),(1169,8560329705974532849870),(1170,136903761952921),(1171,136905372786904),(1172,136905372664009),(1173,1121529362619465908),(1174,70428452388232082201436310),(1175,75264155666690598900261017),(1176,619043166591594867427380715690),(1177,75566792796825545340256426),(1178,8006783227888810475654),(1179,9187518998433074962585),(1180,1121529364297031849),(1181,63229301415998),(1182,7969754636150751019153),(1183,75264561576132710451806408),(1184,1777696),(1185,842273747646120104),(1186,1040434330542112918),(1187,14362288160),(1188,8560329705974935527639),(1189,136905506881717),(1190,132506789003383),(1191,977399330800853170),(1192,481917598943272974),(1193,75566719221537126028247210),(1194,106115557032093),(1195,9224466514930870706330),(1196,9224493566766748229813),(1197,53199119357155448965939336),(1198,9224214307853508649130),(1199,106115422879917),(1200,8966153550553756844200),(1201,9187573052624927908041),(1202,616566985941803192001534238888),(1203,75264524642109965081100456),(1204,1044962122311327951),(1205,63227824889926),(1206,8191286724913869758603),(1207,932325396946477190),(1208,113809252556943),(1209,1094478076094898346),(1210,481918149437308975),(1211,1126034609567867034),(1212,1089989871509561545),(1213,8191291231262544846987),(1214,64383048328715367900954771),(1215,8121114684),(1216,1121523315976298665),(1217,8670969628123867496587),(1218,8191327264458147291283),(1219,8966117537701804040339),(1220,9224493566767822184658),(1221,9224493566767822201045),(1222,9187564043225576104141),(1223,8670969628123868012742),(1224,9187564044874642219212),(1225,1085473625149415596),(1226,851282596369686674),(1227,1094477525197996179),(1228,9224471048768611328147),(1229,1040455772629557383),(1230,1044962121035997319),(1231,133055471313042),(1232,1040450275608486035),(1233,1044962120431968425),(1234,1040449725315375251),(1235,9150666051479267909830),(1236,932341341542989959),(1237,8744693553474032943246),(1238,63227824889878),(1239,75566829690313690879967366),(1240,12281339943),(1241,7718232138),(1242,132504104632497),(1243,8892375600151817486536),(1244,1121528813870399686),(1245,134706416558269),(1246,7583563793),(1247,133053121749079),(1248,1121529363693248692),(1249,136904768463029),(1250,7584022545),(1251,118209782145048),(1252,846779546565165203),(1253,15772475506),(1254,116009685147786),(1255,8191327264457945694343),(1256,1053955574717079606),(1257,6309281903255759478798),(1258,9224430485583491883162),(1259,94018647244934),(1260,1094503917571096746),(1261,579423041480217957366827696266),(1262,96768768458795),(1263,968387729405624455),(1264,544997679466487825),(1265,47834124779545),(1266,4169256928723025125408),(1267,1126033512673779925),(1268,792729752825897095),(1269,1085463728873414798),(1270,292766414526480401),(1271,1089973376687440038),(1272,1085463729074946190),(1273,8191286724913870004363),(1274,119311374639250),(1275,8486322025257252274310),(1276,16778977487),(1277,896312544523829383),(1278,8633913992795529773222),(1279,1085463728604979342),(1280,1044962122311000233),(1281,70730351734181270345859210),(1282,9224430507025847632010),(1283,106115020095645),(1284,1094478076094660755),(1285,8117414157133615882380),(1286,1049465169229701254),(1287,1121529913046163637),(1288,1040428282691272873),(1289,106115557187752),(1290,1126003273486385299),(1291,1085497266528559277),(1292,74962293182699961126068424),(1293,544755278406032920444406988938),(1294,7181295642),(1295,10469253137),(1296,6161707950666083065870),(1297,486447588594638895),(1298,8191327264457341853834),(1299,102266795712559),(1300,9150670557827942441133),(1301,941365585442832528),(1302,2398355985748178763801),(1303,864795044317896860),(1304,73148203409443723760812178),(1305,98416425255046),(1306,75566829861463123251609746),(1307,1089997561647743031),(1308,69521425950599287017750662),(1309,508942495980453905),(1310,127005875363990),(1311,8523413684433464967302),(1312,968391031765778567),(1313,16106774560),(1314,1040455773166624934),(1315,69823804979453883109982342),(1316,9261233907786281304210),(1317,1085495067438088337),(1318,75566719221539873800667290),(1319,16643940412),(1320,6309538634823738196015),(1321,58830449401898),(1322,1121528813870399654),(1323,8597079050343285055622),(1324,1049465171377447046),(1325,136904030486741),(1326,1035947225669755014),(1327,7919747131),(1328,1085496714558021774),(1329,1126029114627170474),(1330,1121530463943221474),(1331,15771517030),(1332,113259361722383),(1333,9224457533572756381866),(1334,60480052248631),(1335,10469515297),(1336,579413066993516285054074077322),(1337,70729134154481968390389898),(1338,56826413423925238221193362),(1339,9224218816400871252138),(1340,9224218816400871252141),(1341,75564800543958136387920040),(1342,842272098110234792),(1343,842273747176177799),(1344,131957301543053),(1345,968358042658816138),(1346,12214788183),(1347,824256600088977543),(1348,85772309971079),(1349,9039909001651203514542),(1350,58829174169629),(1351,1126002723126616218),(1352,5301862417),(1353,851276548451647627),(1354,69823103782471361639809159),(1355,8523413693231168536710),(1356,1094503917571063974),(1357,1094503917638443174),(1358,121510397894802),(1359,16241320023),(1360,126457662529583),(1361,968374537145409671),(1362,8670987641421523443850),(1363,56826413405907541311021203),(1364,56826413423925238221193367),(1365,12953550881),(1366,106115422920864),(1367,792729751819272330),(1368,869297543963803808),(1369,5838733337),(1370,9224430507025579335855),(1371,495455339819950122),(1372,9224453029973129044138),(1373,9224489063168194543794),(1374,15704399981),(1375,64080005136009323428872337),(1376,869297544299405472),(1377,102816552321087),(1378,1040445325188653191),(1379,96218610016391),(1380,6899893028269067485329),(1381,788210208870621318),(1382,96217066512527),(1383,14361559065),(1384,1130531065322496166),(1385,96768768532615),(1386,127005875372207),(1387,100617126535303),(1388,1085466478122492072),(1389,132503232192687),(1390,1062978720112394410),(1391,1067482316853862573),(1392,16106790991),(1393,15704383535),(1394,56524034282465255530094654),(1395,100616522031211),(1396,9224457533572756398253),(1397,1080992019110371495),(1398,1121530463741853863),(1399,824256600223375531),(1400,1103504516803109003),(1401,128656685785135),(1402,130303873360038),(1403,132503232192657),(1404,134705611301043),(1405,65289410570967669760229521),(1406,1121528814205984944),(1407,8597223194668955984042),(1408,8228117154969186394287),(1409,1004422028345139366),(1410,128650780139582),(1411,531487984525697074),(1412,62264992867876677941059626),(1413,128106460790951),(1414,9187564032777598115985),(1415,16106389521),(1416,129204227498030),(1417,4908912643605128467963932409708744),(1418,15771574391),(1419,131957099774014),(1420,1080982122162995311),(1421,869298093920878737),(1422,9261355500028149792934),(1423,1121523315305250988),(1424,128104850071694),(1425,1121528814071316649),(1426,1121518367436062921),(1427,106115422748829),(1428,9664208929),(1429,1121531011081502901),(1430,7969808679346547925128),(1431,75263159357832243644145800),(1432,12886081569),(1433,106115020071065),(1434,106114214731921),(1435,5906112541),(1436,128105386942614),(1437,4058576456583313965070),(1438,64878770217022),(1439,8744810635517526139046),(1440,1058449279075877039),(1441,9224471048768611377335),(1442,114912791191690),(1443,599232499111751435999570624679),(1444,8523413690482456576143),(1445,569519521424225365398324953222),(1446,12282093703),(1447,9187559513234984984636),(1448,9187577558970112794791),(1449,9224466535820987424915),(1450,927827290380312637),(1451,9187577558970112794774),(1452,792729752087707787),(1453,138004951490731),(1454,9150666051479267508390),(1455,136905574195431),(1456,824254950284607626),(1457,1053967119656853683),(1458,63227757674522),(1459,932341339932188806),(1460,113811198722191),(1461,1121523862846480534),(1462,133046813253654),(1463,106114147680413),(1464,9224453029973129003178),(1465,71032878404550149320851595),(1466,869298093786661009),(1467,132504104591520),(1468,85772310077578),(1469,132504104591421),(1470,8120885280),(1471,70729835225346106966786186),(1472,8892272009660383592600),(1473,62871780364736984255660168),(1474,74962256293718160435437736),(1475,15705161754),(1476,16644751392),(1477,1116993323170717728),(1478,16643260441),(1479,16644243488),(1480,16644317336),(1481,15569969184),(1482,106115422871725),(1483,118209782366361),(1484,134706416476340),(1485,8892389116999019921579),(1486,16241336380),(1487,463918595744325646),(1488,4353949574183386759218),(1489,619044982009677809410660270249),(1490,7121294495598079500455),(1491,8744693534779314937998),(1492,869298093920968871),(1493,792729753027199111),(1494,8191349782456284315798),(1495,106115489980585),(1496,9224286370945775779996),(1497,616568195199875894981376540872),(1498,1089995916138832007),(1499,8634121186418619629703),(1500,12684501099),(1501,62129588150301),(1502,106114684166251),(1503,824254949345083530),(1504,75566608324875160833597610),(1505,13825351712),(1506,98967926202513),(1507,133603213631623),(1508,842273747176325270),(1509,842273747176317063),(1510,73148646198804354406703154),(1511,133048289648702),(1512,16711819465),(1513,7674777890850203615367),(1514,100616455266439),(1515,837770148085809267),(1516,824254950485901447),(1517,1103498469489172659),(1518,9224218816401206624403),(1519,74962256293718159898493070),(1520,842259452384067718),(1521,1058442681200525451),(1522,64878770217019),(1523,932341891634380939),(1524,70729798237268071574225031),(1525,932345739992227975),(1526,97311141617696),(1527,9187573052624927580329),(1528,35738087784480),(1529,75264524655624065786445995),(1530,954875281457422473),(1531,9224466535823403532434),(1532,869298644012302493),(1533,1049465169229701263),(1534,1035945569623597142),(1535,1035945569489346646),(1536,136904768585881),(1537,66498926925102680015872140),(1538,508942495980576800),(1539,508965587067035695),(1540,9187564045425673085073),(1541,1085489020795486384),(1542,32989308665898),(1543,950361788171845811),(1544,851243555451494426),(1545,4464607497535011389472),(1546,66528171532347),(1547,1126029113016328365),(1548,9187568551774012203175),(1549,100617126535337),(1550,824242854582894726),(1551,136904701452441),(1552,8929061901823508865193),(1553,33248374917726315626184721),(1554,136355683164247),(1555,7969745625103004237959),(1556,16643711008),(1557,103916399558813),(1558,72846414752945833545949355),(1559,36572404399325531397685265),(1560,16644317271),(1561,8228094636420488208523),(1562,75564763632450092364177547),(1563,8892371088853192482961),(1564,131955220668523),(1565,1126030211521290394),(1566,131949516415064),(1567,4058576456033222402062),(1568,1121528812326486185),(1569,9187527987483609186358),(1570,552179292860523141922045501527),(1571,136905573892249),(1572,1121528813870096557),(1573,1121528810178969769),(1574,1121528811319820457),(1575,75259727740963094312378400),(1576,9187528000677748719694),(1577,1049431081818857606),(1578,131949315055678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163c09b812d056d 0x311462cc44918af 0xfb45ed4c458202 0x316c0a4891698b7) (w 0x5246148101188a 0x1122622c10118b2 0x4060808c4502be 0x31162af855b0c45)) (q (w 0x316624b84910c29 0xee424b822f0a15 0x3176271858c98b7 0x6bc62fc21503fd) (w 0x1ef65e887bc98c3 0x1742631c06d03fd 0x6dc5354c6581ae 0x86c0bd820098cf))) (q (q (w 0x31ae40c80a098d3 0x15cc29c85150c15 0x1e4e27687928a2b 0x1134636c1010c05) (w 0x183461785b898df 0xc544b54c2f8bf6 0x5cc0eb893092d7 0x9d40e349318b1e)) (q (w 0x1412638c58f056a 0x1152639c497045e 0x82c6114c758b96 0x13bc27186509847) (w 0x31e624c850a98ef 0x134a53fc0dd14fd 0x120c0e8849b1032 0x1524291851f056a)))) (q (q (q (w 0x34007841507c6 0x163c0858347005a 0x15cc367816f02e6 0x113c541844f0866) (w 0xb5408c81170252 0x126a63dc14902d2 0x15040128095161a 0xad450a82570256)) (q (w 0x5740b781730b1e 0x1ef4197412b8ae6 0xc43a8083082a 0x1240e881d50236) (w 0x10cc0ae858f0256 0xb2c3bc412b8d9e 0x18023dec63d0bda 0x4ac24488759486))) (q (q (w 0x34a095c6cf0292 0xc3c012810b015a 0x2b41f880d298fb 0x194426587bc815b) (w 0x14243deca430c9e 0x7640f0810b012e 0x15cc05681490256 0x4ae0b9815d0866)) (q (w 0x95c2a085f50f79 0x31aa3dec57302e6 0x10c3de827503b2 0x36c07d811b00aa) (w 0x10cc0ae81490256 0x18f444f85ec81f7 0x95c29084c68257 0x163c15a8a151762))))) (q (q (q (q (w 0x126c23884148f7b 0x42c04b80950a12 0x5740b7817318fa 0x12fc08d80bb01b6) (w 0x1ef43a681e10096 0x574056858f036e 0x1b3c2b980fb02e6 0x31bc63d844f0866)) (q (w 0x26f43c98c50815b 0x187c31e85c30416 0x16ec0f640fb94d2 0x219420a45c38bf2) (w 0xc442a4852311f2 0x125428483a10782 0x69c53480fb0b86 0x10cc30785f915e6))) (q (q (w 0x10cc3678573089e 0x6d40eb81b7089e 0xb5415c82b703a2 0x5cc63781490b1e) (w 0x1cc22e1c169015a 0x52440c47bd87e2 0x227e2c78c3a90cb 0x290c11488650a11)) (q (w 0x15cc29c81490256 0x227c227815d0866 0x2b663780ad0b86 0x3ec2e1ca910b71) (w 0x524367860f0bf2 0x4aa07dcc6f089e 0x4ae21985730a72 0x1dfc01a885b0c11)))) (q (q (q (w 0x15742ac86050c16 0x17ec2f382cb0b1a 0x2ec406485b89de 0x219608d800301b6) (w 0x494432897702e9 0x290c24b84950912 0x10cc2c786cf0ae6 0x3ec0ae844f0256)) (q (w 0x2b66378149015a 0x3ee0a48c2f0bfd 0x19542f6828b0ea9 0x304a092c61f0c7a) (w 0x13bc30685e70596 0x57409285ff0257 0x31bc0a480ad01f6 0x1832056c60f0bf2))) (q (q (w 0x64a07dc5fb0e76 0x10cc49b80cb184e 0x1b3c0708283033a 0x10cc0b4857317b6) (w 0x2b40808603172e 0x11d41ec8414824b 0x7c0c989370e77 0xa0c0ce87bd0216)) (q (w 0x384367824f0ae6 0x5746368b970866 0x4960568745024a 0x9fa3aaca210505) (w 0x5243cd4865849e 0x194a49bcc6f113f 0x19542f688651142 0x31bc0a480e10256)))))) (q (q (q (q (q (w 0x31b4092872d0bf2 0x17fc49b815d015a 0x496627858c815b 0x17f2095c4ef0c01) (w 0x8ec14e48a1815a 0x18241728604926f 0x18224bbc4e309da 0x156c30282e5180a)) (q (w 0x5244bbc9770b1a 0x309e3e686049443 0x1abc3018a211141 0x8ca450c0ad0bf2) (w 0x60c4f742338342 0x228461886029443 0x3f42d285749143 0x30be13f827d10d2))) (q (q (w 0x42a450c8a10bfd 0x30c63de85a5003e 0x17a62f485530bed 0x16e42fe89ed0bf1) (w 0x18222fbc0ad0292 0x15cc5cb82831862 0x216c07089e50d9e 0xb0422686010866)) (q (w 0x47c5cb4c318bce 0x44c1608c3101f6 0x17f42fb815d0bce 0x2b435785f90292) (w 0x96a056c5ff1142 0x924638411f8452 0x24941d9809e84b7 0x37453f810d00ba)))) (q (q (q (w 0xae2160c073003e 0x63454a45f7836a 0x1abe00f80dd00e6 0x2a22450c9431061) (w 0xfac3984a7f8002 0x17da544c10d020a 0x5d22fbc58f05aa 0x345444a9584c6)) (q (w 0x2a2606e88690506 0x236e46d8a2b0a11 0x30c600080030241 0x15ca61dc3b9023d) (w 0x24940128c4f9656 0x17c09f4b2f965e 0x31ae24b857498a3 0x31be1bb8a0b0309))) (q (q (w 0x8ce28482330a05 0x27ba63dc0c90209 0x15d42b985a50a82 0x16960b98b0d086a) (w 0x93c1f8873b0325 0x434084819d001a 0x9fc3a286cf0ae6 0x1234285473b8506)) (q (w 0x25cc52887ba98fb 0x31fe2a6865294a3 0x6740068a570829 0x15cc141810d0e96) (w 0x38421986cf172e 0x32061228b9694af 0x30da597c4cd165d 0x21a40034c37845e))))) (q (q (q (q (w 0x6a41764c8384ea 0x9fc06c8bf6990b 0x14c04f4c878b1e 0x12242d2876c9913) (w 0x26c40f845a5911e 0x7920f8c1a912ea 0x26c602e81b7099e 0x2422645cbdb0ae5)) (q (w 0x31bc0a149098742 0x248e491892698df 0x18242448b311725 0x17e4276860509c6) (w 0x13343f38c469727 0x259c4318af7095e 0x2e4c62d83b91496 0x182430286070912))) (q (q (w 0x163c27184ed09d2 0x17e4174886b0bf2 0x1d443054b938bf6 0x13a43028607006a) (w 0xa2c2c6841f09da 0x113c2af8b930c1a 0xba430185fd0bf6 0xba443f47518bf2)) (q (w 0x28162c78a049727 0x16de0a881590b6d 0x181c646c4e90b19 0x93c3054c8f85d2) (w 0x1d1430185571906 0xb0447b80069923 0x114c59b8b290bce 0x324422785150836)))) (q (q (q (w 0x320c127823b0c06 0xb066488c8f0e8a 0x1bcc28ac2e90b19 0xb0430384e91907) (w 0x1c06c8bc8991f 0xee461b86af0b56 0x2ca42768c3d0c0a 0x107c22784531906)) (q (w 0x323c47b86030c1a 0x183420f8b370bce 0x197a160c2c10c06 0x307232ecc250cba) (w 0xb042fc465f81ba 0xb063a885fd015a 0x14e460ec7610c11 0x1b3c2b9894d184b))) (q (q (w 0x18045c986f70866 0x180261ec607089a 0xba43f8c44d0fe2 0x15742ac8a66991f) (w 0x17ec61e8c8f14cf 0x11345c98600987b 0x384219873a9727 0x1534528860a8e77)) (q (w 0xba45c9873b0c1a 0x180407084ef0bfa 0x1632528c607089a 0x1cec3068b93962a) (w 0x113430084ef05d2 0xb042fe8c3d14a2 0x2152528c0ad0bf2 0x24c415a4855899a))))))) (q (q (q (q (q (q (w 0x163c282875f03ae 0x30f6579858c9263 0x24c430288871619 0x25342ae84330ebe) (w 0x17ec102858d0dee 0x24c4533858c9263 0x16e4106860905d2 0x113430084ef0416)) (q (w 0x219430549318bf6 0x1634306854d161b 0x13bc49880e10e76 0xb0422685fd0c02) (w 0x2b42fc82e914a2 0x24c61748b3c8583 0x1942528c2d302e9 0x4fa648c64f0996))) (q (q (w 0xa2c32a4c938cee 0x1574310461f8c3e 0x17e2310cc450cae 0x54442d4c8f991e) (w 0x181441d8c2b0bce 0x323c37b855d0866 0x11342fe85fb0c02 0xb042fc82e90ea2)) (q (w 0x179c0a881248ea3 0x49615f82e905aa 0x10d40cc8bdb04f9 0x125c635876d0ae2) (w 0x323e62e860890b7 0x4941748c2b10b6 0x216e3a885f90582 0xb8c59b8a8b1229)))) (q (q (q (w 0x1d44092885b0bce 0x144a092c5f90582 0xaf422c87690476 0x1ffc0e08b710c16) (w 0x163c30489310c0e 0x2ca461b860485c7 0x113c641845309da 0xb8c301860d083e)) (q (w 0x20443a28ae5000e 0x2cdc2f382d51856 0x180c306841f05d2 0x1d4416085f9024a) (w 0x25fc58641258bfa 0x38415f873b0c1a 0x2b409285fd05c7 0x1de2092c7510582))) (q (q (w 0x182426584530836 0x30ac2f381510efe 0xd448386070306 0x156c2ab86050c16) (w 0xafc17486030de6 0x195c2ab86648e77 0xb8c39d47418e82 0x153c30242e38bf2)) (q (w 0x2b4171473b8c1a 0x17f409287510582 0xb060658108824b 0x32c0a342e3886a) (w 0x2bdc59785028e8b 0x12245948a4b0772 0x1824302860712ee 0x138c27684e90c02))))) (q (q (q (q (w 0x218a3a8c2e909de 0x5442f64779899a 0x204611e8b068bdb 0xba44bb875114dd) (w 0x216e57c8aec8ea3 0x2b42fc87510a29 0x2e723a8c1250c06 0x13a43028607006a)) (q (w 0xba4161858d09da 0x4942fc87510c1a 0xb6c0ef813e8ea3 0x14b4607852e9263) (w 0x1fc43a849778b1e 0x16e23a8c5f905d2 0x1bcc30286090b4a 0x814106820b0dc2))) (q (q (w 0xa5c301855b0bf2 0x2d7a2d2c751024a 0xb0c17647f18a86 0x182c01a86070352) (w 0x155c2d286e10c0a 0x4942fc86030ab6 0x16e22d2c7510b0e 0x834105860907ba)) (q (w 0x182c0d4826f040a 0x15742ac86070c0a 0x161c2fd86f714ce 0x8fc29e858284df) (w 0xba410382090536 0xbb416181a904da 0xd341618443022a 0x2c542a686070352)))) (q (q (q (w 0x18041378a570c1a 0x1d442c385a5089a 0x2b42fc8125052e 0x4562448922815b) (w 0x12fa092c5571741 0x150c2b8420983c2 0x2b605685fe847f 0x2c1a137c4ed0fe5)) (q (w 0x106c4b5429b88b6 0x1de229ec47907bb 0x169621a89250f16 0x5d23a8c1e10a09) (w 0x248e0d0877983a2 0x182c4b5c5590bf5 0x15642aa862294af 0x2a2c51b86289517))) (q (q (w 0x2b9661e85f8946f 0xe9c2dc4a37946e 0x179c42c85fc960f 0x14e43b08c4290b3) (w 0x18ac31286e90d9e 0x26fc2a685590c06 0x28de51b846715ca 0x182a2e2ca910b89)) (q (w 0x1aec2c64a37946e 0x2c5637b8c3c961b 0x96e113825b1369 0x14ba107c20f0c11) (w 0x26d42c7854304be 0x11843f88174965f 0xc141168227165e 0x99c2974b2f8612)))))) (q (q (q (q (q (w 0x42259bc58f04be 0x2c525cec40b07fa 0x28dc2fc80ad165e 0x2cdc2448460965f) (w 0x2e8617f82e10ebe 0xc0c48b85431325 0x2e860af81491742 0xc0c0f088190a11)) (q (w 0x28dc5d08227181f 0x2c540568b2f0292 0x1c4c3674b2f8bf2 0x7645998713889e) (w 0x2e8605683050612 0x24604c809106ed 0xb842a186e9089d 0xc240ec8a371742))) (q (q (w 0x4325d0c0ad060a 0x1aec240840f0806 0x17e45d08b149887 0x5240b18c74962b) (w 0x2b45978b151743 0xc24166825a962b 0x96c4c9830884b7 0x192a12dc0ad116a)) (q (w 0x58c44f45c58b8a 0x28dc056825b113f 0xb3c389425b962a 0x1c4e1848aad060a) (w 0x2b438986f7162d 0x96c5d0825b162a 0x1af4378425b815a 0x17e40f885fc8de3)))) (q (q (q (w 0x3844768b9683e3 0x1d5607087548e27 0x7c2476c1631215 0x181c15f85f915e6) (w 0x96c4768a690606 0x16e20f8c5f9015a 0x3842274a1f943e 0x5d417f827b146f)) (q (w 0x7c4116822711da 0x1d0213dc0ad04b6 0x98c12286e916be 0x1d543784b15985e) (w 0x2bcc303858d162a 0x9ec18285f914d2 0x814113822d02ea 0x2b412d88ed03e2))) (q (q (w 0x181c64285fc83e3 0xc1418482bf040a 0x96c2fc8af302c6 0x1af42fe427b815a) (w 0x181c534820f0d7b 0x7c62fc81f104f6 0x67414180e10b89 0x4043af82cd02ea)) (q (w 0x287c184895f0606 0x14213dc8ed1026 0x163c13d8227045a 0x1460f880ad04b6) (w 0x31d212dc5550cc1 0x14440981cd143e 0x14606780ad03e2 0x170a0f8c22d12a9))))) (q (q (q (q (w 0xc2447681f1143e 0x7c630080ad060a 0x26fc310845f166d 0x171637b858c84f7) (w 0x31dc18282670dd2 0x1b3c621858c8de3 0x5d40cf81a10332 0xc140ec844f0de2)) (q (w 0x184c2fc8c770612 0x1d320f8c1f1015a 0x1bc62c784cf11b6 0x7c23aaca670bf5) (w 0x5d20f8c0ad113e 0xc1244fcaad116a 0x2ec460b48b5859e 0x1bc40ba48db836e))) (q (q (w 0x113a378c25f1182 0x7c447686f1172e 0x5d2378c0ad00a2 0x7642278b9704be) (w 0x52463a49bf83e2 0x26fc5d0830894cf 0x7ba378c0ad0de2 0xa0c0bb8a690256)) (q (w 0x1c6c2fc844f01c2 0xc0c102830502c6 0x1bc605681f10de2 0x2e5c12088db02e9) (w 0x284c181858f089e 0x7c402886f11026 0x57c17046f1815a 0x38414181990612)))) (q (q (q (w 0x1bc40b78171089e 0xa0a46dc0ad03e2 0x236c1818199146e 0x236e05681f10de2) (w 0x1a24515830f0e25 0x2dc42638a630a16 0x66c23183030542 0x230c1278199033a)) (q (w 0x163c0708b970506 0x113c4098b3502de 0x1440f886f111b6 0x44c2d14051815a) (w 0x7c630385fd0bce 0x168e05685f912aa 0x2ccc0af885d060d 0x179c08980c08de3))) (q (q (w 0x89c50f85fd02ea 0x1bc4060c3030462 0x236e2d180ad0c26 0x26fe304816d0609) (w 0x168e05685a311b6 0xeb420e8039069d 0x179c42c85b90756 0xde450f845508a6)) (q (w 0x113430189550942 0x1442d188ed057e 0x1bc40564039815a 0x184c01c80c10072) (w 0x107c4e24039815a 0x306304860d0b72 0x1f721a7c4e30c11 0x16321d5cb3317f2)))))))) (q (q (q (q (q (q (q (w 0xc240ec817504f6 0x184c226860902da 0x168c2268603015a 0x17e41a780510072) (w 0x2b401c89bf0072 0x8dc63683048073 0x2b4028844d0072 0xc2446083048073)) (q (w 0xb3c5ba427b955a 0x107611b82e0875b 0x8b4184830302be 0x16322d1c16f02e2) (w 0x1822378c44d0dc2 0x304301485991b2 0x184c37880508183 0x138c2d186088de3))) (q (q (w 0x2b401c85f90de2 0x57c08082e08073 0x46a2d1c3090606 0x287a13ac2b704ea) (w 0x20c2378c14916de 0xb141468489126e 0x227a460c5e70226 0x11345c4489f8202)) (q (w 0x227c2fe88c111b3 0x113430188ed0de2 0x14405680390756 0x64c01a8bce8de3) (w 0x8dc0ba81f10e32 0xc241828a89044a 0x180c0678149143e 0x2b401c83ab089a)))) (q (q (q (w 0x144378860909c6 0x23061338916913f 0xc24182822505c2 0x236e42c83ab02c6) (w 0x236446d810104f5 0x113430186f1113e 0x1812080c0ad00a2 0x113413dc603103e)) (q (w 0x15c4290883d0c2a 0x9f44f780c1019e 0xc2411681a10332 0x5c4226815f1026) (w 0x3f418240c1966a 0x15d414182bf0de3 0x168c0d08199051a 0x5c4226860311b2))) (q (q (w 0x30459a8a1f02de 0x14405680390202 0x55c2e840398bf2 0x189c2a9866e80a3) (w 0x3064a4883a815b 0x4062e8814d0bcd 0xc14181823102c9 0xa3632e858c829b)) (q (w 0x168e2ec84290ca9 0x16d244fc4290c75 0x168c1d385cd0852 0x238246dc45308aa) (w 0x173a48bc9d903ae 0x227c2ea45cf8ec6 0xe84487867e913f 0x236c22a890d0992))))) (q (q (q (q (w 0x122c22685a30b9e 0x114c0f38039113e 0x122c22688da8b9f 0x243e0f3803908a6) (w 0x15d41138a9512c9 0x106c63a89378ae6 0x26f42da494988a6 0x106c21089370bc2)) (q (w 0x2524226860308a6 0x5840f38039121e 0x24de18183050292 0x180c4a4c4210ba1) (w 0xe42298875089a 0x52449b814d03ce 0x24de0f38039060a 0x259620d8575121d))) (q (q (w 0x114a4dfc35d17a5 0x52411581a112ca 0x24de49b83050606 0x9fc2b98405089d) (w 0x21d24b2c25f04ce 0x271622a83a10a12 0x25940ba81d903c2 0xb5c2e74965926e)) (q (w 0xb642e74a2b926e 0x24dc4b28a2b02ea 0x114c20d88bc8b9f 0x14224b2c937057e) (w 0x259446c4a2b9702 0x173e49b8a130b9e 0xe42e789550201 0xc222e7c93703ce)))) (q (q (q (w 0x259611588d982c2 0x106c2ba849718e9 0x243c2e7896508a6 0x1742487c5cf12ca) (w 0x2a263018a379566 0x243c22681e70072 0x6844838422921f 0x1072559c1710332)) (q (w 0x243c49b816f02e2 0xe9433f490f8b9e 0x24de22984550b46 0x16e4579c1550ba1) (w 0x2cbe0808965162b 0x79c01c85cf121e 0x243e21085dc8b9f 0x17fa5b7c71913dd))) (q (q (w 0xfbc06845cf8b9e 0x2dd21f7c13d0286 0x5844854b7582c2 0x10ec18d87169743) (w 0x98c2a3827d0f16 0x12245d084230aea 0x173c2c8431b96be 0xc6c0a6471785e2)) (q (w 0x2d7c244842304ce 0x106400d8a38829b 0x8ac0b2431b8506 0x5c417083050606) (w 0x76c0a24bcf82de 0x13a5fcc2d90606 0xb645ba4c2f86ca 0x14a44a7857296eb)))))) (q (q (q (q (q (w 0x11cc299494f8a36 0x15b423c4c438ae2 0x11d42ba4c6d8822 0x146463684071907) (w 0x253c13f827d1886 0x9e420384828a33 0xa0c23a84189887 0x14742b985711886)) (q (w 0x14664a785190a4e 0x2f3a4a7c74b0ae1 0xc1246cc22b11b2 0xdac2234bcf91ca) (w 0x18cc2a7863a9887 0x325648f857498db 0x19924c6c489131a 0x19c264bc54d0a9e))) (q (q (w 0x2dac2114c998aaa 0x327664b858c9937 0x1a624b6c35712d9 0x269e19289a71206) (w 0x2282510c1711441 0x326433348a19232 0x9044384c97992e 0xc3c1a1892a90e3)) (q (w 0x20c412084230936 0x326664b858c9257 0x194a63fcc7f0ca9 0x233264fc64d0aaa) (w 0x3286192886107c6 0xc0a651c325082d 0x329613e88310332 0x329e182896512a9)))) (q (q (q (w 0x32a618288d912a9 0x40457985b901e2 0x32ae07884530292 0x1224418874b1051) (w 0x15cc5218497092a 0x180c214860d0aea 0x173c655841b0842 0x32ae30081e705e2)) (q (w 0x2bcc2dc8161194d 0x3c46558cad8202 0x10ec440814c9957 0x2d7c4c6857507d2) (w 0x1cf20a6c5910912 0x125c418874b130a 0x15cc2ba8591029a 0x164428c8ca0829b))) (q (q (w 0x53442c45198ae6 0x114c20d84210c06 0x173c0788cab195a 0x2c92440c1e705e2) (w 0x2364418849b0e96 0x180c0a685191102 0x106c21085750ae6 0x173c0f38cad08a6)) (q (w 0x53665580f105e2 0x8b428cc48d0ebd 0x32a42dc488182de 0x2e340a4810115e6) (w 0xa7a0a6c0f1029a 0x24ec305429f8226 0x9fc05989d691b3 0x2f1c11b82b7056a))))) (q (q (q (q (w 0x203a4c2c579049e 0x122461249d78996 0x10a430685750ae6 0x23f430384530836) (w 0x2bce0a682f10b9e 0x524592cb270201 0x5340788af3164f 0x228649c88a095e7)) (q (w 0x684650c2370605 0x15d4450892b1953 0x32ae20d84290c1a 0x2bcc6558b2708a5) (w 0x53407881e7130a 0x2bce3f4860a829b 0x1f1600c84070f89 0x2c9e0af89550601))) (q (q (w 0x108c64d82670de1 0x1bc62448b5f0aea 0x104a3e7c0d90f9d 0x14a60708b970a52) (w 0x22c60af88b10755 0x64a64dc85113dd 0xc6c20c8283064e 0x6c0c9431b81c2)) (q (w 0xf340cd87129957 0x32be07084130506 0x2d1e4188b4713dd 0x10cc18d874b0ae5) (w 0x814176431b9062 0x13a43ee8309057e 0x5342e8815f0352 0xbb62fe80350c0e)))) (q (q (q (w 0xbb42f382c5053d 0x33c01a86070352 0x28841d5429f8bfa 0xbb614f814d0ba2) (w 0x180a497c433125d 0x1824271892f116e 0x293c30580cf0de2 0x182c17685e7058a)) (q (w 0x174417885cf053e 0x297a14fc5fd029a 0x22c436786030ab6 0x1fcc30642ed89da) (w 0x174406782ed0fe7 0x181427685fd029a 0x32bc18d42ed853e 0x207c301431b8866))) (q (q (w 0xbb43f986050636 0x33c17885cf03ce 0x1814276814d0ba2 0x181427688d9053e) (w 0x11ea14fc0cf053e 0x2e2a176c1830342 0x24644c289450de2 0xf2444986028637)) (q (w 0x114c288841b083e 0x1554397860d0ed2 0x15ec18d86051142 0xbc42e781e70e2e) (w 0x5342e889850c16 0x204c50f8b0f053e 0x16e414f814d0ba2 0x14462ab86028637))))))) (q (q (q (q (q (q (w 0xa7c2e881cd0635 0x101c21d414d829a 0x108432d41cd87d2 0x217c32c429f8bc2) (w 0x175421086308637 0x13541b68ba68de3 0x1d4418344d589ae 0xd040174717844e)) (q (w 0x1c521a0c09d0146 0x24045471585b2 0x1d460f18a808117 0x16ea3f9c5791685) (w 0x4642fb45bb83ce 0x208601488208bef 0x25623fac5790fe9 0x15ec3cf485f8af2))) (q (q (w 0x30624880c08f3f 0x11aa449c0b5154d 0x9042d3446b82e2 0x19ee174867a8b4f) (w 0x1e4a450c2291361 0x13bc611479385de 0x24be2bd8a4c9163 0x18624acc4ef03d9)) (q (w 0xb9c3ca46198052 0x1a562ab869485cf 0x1af23cac1711745 0x33c07d46bd819e) (w 0x269e22689a681f7 0x26c622f85770a59 0x2282139c02904e5 0x157c40848a185aa)))) (q (q (q (w 0x186646a86189023 0x15923cac5790f29 0x1d0c0ba45658b12 0xf1618783c4949b) (w 0x28c645f80151461 0x1fe2540c1d702e9 0x1ae2df862f00d6 0x18123fcc1d1038d)) (q (w 0x2a7c3014aa789da 0x2d0e067828c961f 0x7641668ab302e9 0x5c40d084229567) (w 0x2e8e10c85f89717 0x5c42fc817b0549 0xa960a68ba30606 0x2d0a5d1c24d000d))) (q (q (w 0xa942328b850d6a 0x29325a1c14d0bf2 0x16fa526c57b037a 0x308e01486370896) (w 0x122c657c14908a5 0x32ce20f86309963 0x196a611c0291846 0x3274229841f17fa)) (q (w 0x524611cc2317fb 0x198c2758650993b 0x32d62c686758cea 0x327433789bd0b99) (w 0xc0c109821f149a 0x5342fc82a50292 0x1dc53345cd9686 0x5d45a68243000e))))) (q (q (q (q (w 0x1c8c0fe808d0426 0x6242c88b5d096e 0x5342fc8b430b9a 0x1a44302408d854a) (w 0x17e22e6c0290c12 0x2df431849bd970a 0x52432e858d0052 0x19aa318ca130d6a)) (q (w 0xafc318866f0eea 0x284c4bf86388c63 0x2dc2526c2bf0052 0x2d0e2bd82cf037a) (w 0x29360a48a4d17f9 0x137c31d80290519 0x2934146c66f0cce 0x18c623186311686))) (q (q (w 0x6242c887191639 0x5342fc8631149b 0x17e2046c08d054a 0x1c242fc42a595aa) (w 0x2b9e57386068c63 0x23258ecbff0cb1 0x8dc5a1c14d0c62 0x121e243873897fb)) (q (w 0x1dc25ffc4c90b09 0xb264ec1ff096a 0x2ffc39c45a18b42 0x2934658815f0f0a) (w 0xafc17f8bfd0bf2 0x236046814d1686 0x2342fc8ac10611 0x1c7418242ff829a)))) (q (q (q (w 0xa3450f8c22949b 0x1632146c21f149a 0xa341844ac18d6a 0xc241098219179e) (w 0x2340a685f905fe 0xbfe03b8b72851b 0xa345a1cb770bf1 0x2b02046c14d011a)) (q (w 0xa42fe428d9002 0x2f3c359828c979f 0x9f2146c08d0fd2 0x16445c281890a4e) (w 0x2342fc8219051a 0x2b541464bcf829a 0xa360a685f9179e 0x29ca372c2d90dc9))) (q (q (w 0x29340c4830711f6 0x1e141c28486949b 0x7aa1c2c2210e12 0x6744fe4a738d66) (w 0x18ca5e7c75f090e 0x29ca5fec63509ca 0x2f3c5148b3f15ce 0x5343f485f90442)) (q (w 0x236046828d1002 0x2342fc822115a9 0x2f3a046c28d029a 0x884384838505b2) (w 0xa3640087e90bf2 0x93c23088711575 0x1ad409343858af2 0x23f43f48c9714e7)))))) (q (q (q (q (q (w 0x2f3e0bd817495cf 0x2ffe4f78199168d 0x5842ee86ad0b8d 0x32142fc45c782be) (w 0xc1415f82d70dde 0x18cc3b185ef0b8e 0x198410284cb0a9e 0x153c3308bbd0a9e)) (q (w 0x171e57386b514e6 0x19fe0af867f08a5 0x17f22e3c5c70c11 0x171c30646ad95ce) (w 0x2b740fa839a8b8f 0x325c52f86ac94e7 0x19943b785ee977b 0x17be3568bbd09be))) (q (q (w 0x17bc336876f0be5 0x17be2e388010d5a 0x1ab62ea89e10b7d 0xc0a4f0c1711841) (w 0x308616c8bbd8426 0x137c332867d09e5 0x57c35680290b1a 0x199664b814902c2)) (q (w 0xb6416b86ed17fd 0x199433ec3050612 0x5d2332cae70bde 0x52433f46ad8dca) (w 0x17bc3328ae70cfa 0x32622f7c5c71002 0xa4337866709be 0x20042f78ae70c76)))) (q (q (q (w 0x21fc30045c78b8e 0x153430545ef8c0e 0x269c06785ef0ccb 0x2342e388fd08ca) (w 0x138c332858c811b 0x1996046871b0bf2 0x162431c853b0a25 0x2e4c23245138052)) (q (w 0x8ec03b85130df2 0x28f413e8b4d1466 0x116423284b70e46 0x19940c48591170a) (w 0x18242e3808d1442 0x149c10c8b5c811b 0x144e0c4827d15aa 0x232293c14d0bf1))) (q (q (w 0x171c29385910a26 0x106c45d408d8c1a 0x16263e387f68a27 0x19322e3c20512a1) (w 0xafc29a463989ce 0x23429382210606 0x23429381e7051a 0x234293822115aa)) (q (w 0xa3644a8830811b 0x14d631b84df0c65 0xc0a332c1a71819 0x32cc31d4667843e) (w 0x145c3d6846e8cfb 0x104c20b83c9062a 0x145e12684f088df 0x13c233fc17b11f5))))) (q (q (q (q (w 0x1b45f1471b84a2 0x225602885fe8f5b 0x1cb20aac1550b81 0xb0c2c148bb811a) (w 0x18b40ab85d492a3 0x11842d38aba9443 0x169e12785790ffe 0x2dca573c2c31109)) (q (w 0xb0c6094b7380de 0x33c34986049727 0x2e8c15b4be38c12 0x260e037898297ff) (w 0x4120aac1550bad 0x180a609c0c302ba 0x308e20d841f0826 0xaf2642c15d0279))) (q (q (w 0xbf2658c1bd049a 0xbf62c6845709ee 0x2f8427bca6f0bfd 0x32ce012809e94df) (w 0x1a24189898712f1 0x2f8c30649798e6e 0x1efe2bc87be930f 0x110622985130881)) (q (w 0xf6418783df1695 0x10a44e3846e8a27 0x1cbc27284530836 0x1cec47e860b0c0e) (w 0x2c12237c9470c0a 0x1cec302846f0ffe 0x5a4083446f819e 0x25ee026897a960b)))) (q (q (q (w 0x1a5a5c06d13d5 0x22ec64c4be38a2e 0x13b45be86569177 0x11bc2fc8be31176) (w 0x15ec65880068caf 0x107c58e858c9177 0x22ec0678c9708a6 0x11bc5f1865708de)) (q (w 0x144c51c446f8fd2 0x17e45538c988a27 0x1d5c3054657819e 0x22ee06786050c0e) (w 0x1dc1cd84ff0981 0x178a27fc1bf06ae 0x227c21485d7182a 0x13fc28980e108a6))) (q (q (w 0x118c32b88bb128e 0x142378987011a 0x1596161856489ff 0x18122f1cbfd024d) (w 0x297c32bc60709ca 0x159432045e38bc6 0x2342f18c6d0a9e 0x87433f446f88de)) (q (w 0x13fc400846e8acb 0x308c05e84f088df 0x251c00380e308a6 0x5ec0fe446f88de) (w 0x28a22f1c21d09ff 0x13ac3174641899e 0xcec085467f8c66 0x169c0034337866e))))))))) (q (q (q (q (q (q (q (q (w 0x18e631c86608b4f 0x9e24c80270691 0x193a44fc78b0729 0x18e631c84e509d6) (w 0xcc2032c16b00c9 0x271c2204337866e 0x11bc08884530852 0x2e45a94441928e)) (q (w 0x5640ab85b488df 0x22ee57b8b308b6b 0x29ba514c4ed0b19 0x1812537c4f70232) (w 0xee44c1426f84de 0x1cb413785f8963b 0x1f1c223426f811a 0x9424e875e96a7))) (q (q (w 0x2d2c3d6875b0362 0x88c44a81490aca 0x141a5bec08d1662 0xe744bc8c9d14b2) (w 0x141e03a83b90d06 0x1c9a4bcc1cb0c09 0x22544bc86570a0e 0x2df40038b310446)) (q (w 0x234220898704de 0x17ac0a785c084df 0x2d64003414f8b6e 0x141e14a867a8883) (w 0x1eaa2dbc18717d1 0x17060018a4107b2 0xa024bcc0031461 0x2cea140ca450a56)))) (q (q (q (w 0x11c1ce4a3180d2 0x1bbc371817494b3 0x9441e985368dc7 0x2cee0d48b3a96fb) (w 0xcba5f1c8770c5d 0x26840034bfd8672 0x308e2b9860c9343 0x180a3bdc23d0ef5)) (q (w 0x2ecc2b94c6598ca 0xd240cf802a9767 0xb2c516402b8a16 0x1f0e3e1856e945b) (w 0x11ec64bc1991645 0x27da4b3c9670912 0x35c1394c998376 0x9ce2a9862481af))) (q (q (w 0x17ac3218a8d0c79 0x138433445eb8c5a 0x6a44ac46699872 0x2a3659f850892b3) (w 0x327600a8011082d 0x181a089c1131439 0x15dc3008cb186fa 0x17fc16180fa996f)) (q (w 0x28ee51d85fe9973 0x32ee32a854f0c99 0x32f643688770c85 0xdf265fc3c51885) (w 0x23261a6858f1192 0x32f2294c58f0a51 0x111c1b88509040a 0x224442083c907c2))))) (q (q (q (q (w 0x14a465ec6011972 0x5242bb858f0fbe 0x146c2b94cc182d6 0x1f7c2c788911082) (w 0x33040af88db0aee 0x146e65f84490292 0x32fc3ef858f1979 0x2b9c2e84cbd9662)) (q (w 0x2b9e01485ff0c1a 0x21dc2ff4cc18a52 0xf8426982051987 0x125c4a5884102ea) (w 0x2cc465e8cc11122 0x15dc65f87df0b1e 0x1c545038992997b 0x32f438a87d50a12))) (q (q (w 0x15dc65f84490a36 0x104418a8cb68a37 0xe841b5844707c2 0xa43868696996f) (w 0x32dc2bb87df197b 0xf842fa4cb78b1e 0x125c4a5884102ea 0x14a42c78ae71122)) (q (w 0x32dc28d85770fbe 0x3844228ae68a53 0xf841f684131052 0x14a41b583bd088e) (w 0x2e8428d858f196e 0x232228dc4490a36 0x15dc300860715c2 0x146e2bc85fd0a36)))) (q (q (q (w 0x225445d8c811979 0x1f7c605841b08a6 0xf9c223836b0aee 0xb0c36545298a36) (w 0x14a4365c6070bfe 0x9cc33545298aee 0x9ac122861884e7 0x22442b68305026a)) (q (w 0x264c16b8b33087a 0x89c11085f914d2 0x2e843ef8c0b040a 0xdac18684490aee) (w 0x14a428d83e7088e 0x14a641a8608826b 0x146c09a86010836 0x22c209ac5790bfa))) (q (q (w 0x22c42dc451b8352 0x172230cc5ff0352 0x172630c864313da 0x111a30cc1350b21) (w 0x10fa420c30d061e 0x6a44ba84ab111a 0x2fb428444ab869a 0x111c1b5888d86e2)) (q (w 0x2cc42e486009163 0x18f427386428b93 0x23265988cb89177 0x14241028b311985) (w 0x11843e3844706e2 0x232665f88c91122 0xa5c0c48bed1519 0x223422349ed9662)))))) (q (q (q (q (q (w 0x2cc44f684610f8e 0x23242e485f9197e 0x226a2e4c5ff026a 0x22c2446c877040a) (w 0x183244dc4610f8e 0x2244458c0291726 0x111c44388b093db 0x4d444d89ed06d6)) (q (w 0x17ec2ae85ee9137 0x226c2ff49ed8c0a 0x1a5e34b87de9137 0x221c546c6f714bd) (w 0xa434b836b088e 0xa14038868e8d2f 0x62410088fb15c3 0x1a5e111869701c2))) (q (q (w 0x225434b84ab0bf1 0x18042e481350c0e 0x1642255c2c31136 0x142411186978072) (w 0x1f1c223836b06e2 0x4d4255889508c2 0x1c342ff889b0b92 0x117c1b88b528957)) (q (w 0x32fc44645c991e6 0x296c223488d8586 0x215611188551137 0x142c28484970ff5) (w 0x252c57b88190ff7 0x2236255888d1162 0x1a5a458c73b14bd 0x172444a88b110aa)))) (q (q (q (w 0x223459881350956 0xdac43748558bfe 0x1724393885490df 0x17ba255c1350956) (w 0x11642c448558dee 0x22444438c428b13 0x23ce4a589b4911b 0x11541d38ba10b71)) (q (w 0x28661b58a1895cf 0x52455586d312a9 0x1804255844915ce 0x23cc437889a8957) (w 0xc05a880c9137 0x30e4334864e91e7 0x2b9e25586ca9557 0x236a5a9caab14bd))) (q (q (w 0x29340a4816102be 0x32ec36e814d0bf2 0x15fc2b18834949b 0xa5c52686090996) (w 0x11245a986070c1a 0x32d22b1cae70956 0x12ac09a85630b92 0x4d42e4873b0052)) (q (w 0x293645e85638ac6 0x2934573c2c30bfd 0x2d4e44a890c949b 0x15be2b784710a59) (w 0x2e4e3048c070c0d 0x182261ccc910afd 0x58463a4abd957a 0x2e4c2fc4c438292))))) (q (q (q (q (w 0x189a5c9c1750dca 0xc22648c6630aba 0x310c5c987b18f62 0x2e4e2b985391872) (w 0x5d416c8c17060d 0xd945c98c430f62 0x15cc52d83130a86 0x12ac09a84491082)) (q (w 0x19d2255c563149a 0x1b7461e45638f52 0x18f441285d8949b 0x209644a84528bb3) (w 0x182241ac8351921 0x32044644b93914e 0x1c44111821702ea 0x19dc20186cb1816))) (q (q (w 0x1184420843d0072 0x18641fe81350fee 0x22c2464c4ab07ce 0xc2c46485c90ac6) (w 0x19dc224843d0072 0x111c1b88841026a 0x158e25583e70c32 0x140c230856d0a59)) (q (w 0x14a430048b19122 0xf9c22383711162 0x158c20d83fd0cee 0x14a609a84ab0c32) (w 0x10cc412c41b1049 0x232625585631163 0x8842fc8aa11611 0xa45d08c0b040a)))) (q (q (q (w 0xa0c42d827e9613 0x180441a8b9290b7 0x2324584885b106b 0x172425e84c3034e) (w 0x16c41b885630a52 0x112442084470cee 0xa409a8619080a 0x12ae25583e70836)) (q (w 0x14a643f88050cd5 0x41a2b1c2290b71 0x552402c0c301b6 0x15bc20a41558b6a) (w 0x16d60d48a528adf 0x18f242dc1611635 0x5442f945ed8bda 0x114c2f688a70c8a))) (q (q (w 0x17b636e858c82a3 0x17ce3fa824f105d 0x17fc2e8814b0bcd 0x18d443e86368297) (w 0x16ec0f648c98c5e 0xba44f24b0994d2 0x279635d8cb485d3 0x21041f388910879)) (q (w 0x22461248a7c887b 0x4dc2c88c570572 0x12342fe8c17825a 0x146261cccbf0fbe) (w 0x23d44d7451982de 0x168e2d185d8935f 0xada61ec4ab0bf9 0x27a2448c2b91122))))))) (q (q (q (q (q (q (w 0xf4c29849e98316 0x284447d82a1000e 0x1ee40ba8c9182fe 0x1b5c4d782d505a6) (w 0x26bc16a87d515fa 0x1f5611189e90dae 0x4d42248c3d0f36 0x32d43ea8b30996b)) (q (w 0x1f5609a8449187a 0x17e265ac6c110e5 0x2152526c72d149a 0x3943dd48558e5a) (w 0x1245f04cb7831a 0x5d24abc97312ae 0x255c16982d50f2a 0xdac21e4795996e))) (q (q (w 0x22341f38433088e 0x1e543ea8854887b 0x12ac22481350bfa 0x28642234795887a) (w 0x118409a87c71082 0x56454847d58f2a 0x111c43782230b7e 0x1f1c255862f0c5a)) (q (w 0x215609a879508c2 0x283c2238adb10dd 0x1e5423087c710aa 0x163242ac7d5026a) (w 0xdac3ef894d0c72 0x1e5423087c7088e 0x1f7e42a872d026a 0x2582444c88904fd)))) (q (q (q (w 0x93c3e5888918d6 0x1f5442a8c3d0fbe 0x1b923cac79508c2 0x22040ba8b751872) (w 0x1f1c298846104ba 0x21bc22383e107da 0x1f5625581350442 0x186c51385530b19)) (q (w 0x1e543ea85f9029a 0x18bc31a84e70892 0x1f7e255863b0956 0x2464638824902e9) (w 0x215616888810b22 0x18e41c286bb03d5 0x1f5409a87df10aa 0x1aa0f5c4490f2a))) (q (q (w 0x17e4273834d1742 0x21ba035c62f0c6a 0x1ac5078447136a 0x7ac21e84610f8e) (w 0x112425581350faa 0x305c183406b8f2a 0xf242c4887c83d7 0x18bc31a863710da)) (q (w 0x16ec53489d2870b 0x23d45f089ae887b 0x16ee5988c748b13 0x2edc24f8b2100e2) (w 0x1e6a3cac5890316 0x27a464847d59662 0x1ee40ba87d50436 0xe143ca82d305aa))))) (q (q (q (q (w 0x1f1c46387f68f2b 0x2b23cac5910f2a 0x2b42c647df91e2 0x2aac5268895121a) (w 0x1eea42ac72d0072 0x1fcc0c187bb8816 0xb4c16a87b902ea 0x186442a8cb712ae)) (q (w 0x1ac1c288410f2a 0xe1609a84ab0892 0x166c0d580371439 0x1f64254845d0b5e) (w 0xd343ba84cb0592 0x18bc31a862d0c6e 0xde0f384671556 0x442488a7d0405))) (q (q (w 0xcac0c584150902 0x162416a8b1e8357 0x15ca0d5c85f0356 0x6ae0d582c98a3e) (w 0x79410a8b310b85 0x2edc2488175035e 0x1c0222ec5890316 0x11742ec446782fe)) (q (w 0x217c233817505aa 0xff4201837106e6 0x6ac20d8433123e 0x6ae28780370b22) (w 0x1176195818b0905 0x162416a898102e9 0xdc0d58a0f08ba 0xe1403584ab0a1e)))) (q (q (q (w 0xfba01bc1350892 0x106c0038119195e 0x12a643e86088357 0x148401f81ab0add) (w 0x1c07382490a56 0x1b5c50482b70572 0x27c21e41ab92ae 0x315c15a836b06e6)) (q (w 0x15cc1f68521088e 0x4d420a800b0022 0x1164464832b1556 0xb2439685f90956) (w 0x186401c81ab104a 0xe1401b84591192 0x12ac03581350892 0x5d4458883a8017))) (q (q (w 0x232400582d505a6 0x12ac035844908b2 0x10cc465400b870a 0xd344868a210072) (w 0x6ae31786350c6e 0x2c7a164c5230ae5 0xadc15c86c1036a 0x10f60d58a0f0dae)) (q (w 0xf2442482c9056d 0xb260d5843d1046 0xb2416a8a0f163d 0x17dc0ba42c98356) (w 0x15be36b8cb4887b 0xf24291884910e5 0x120c2b98017082a 0x10f42b781ab0656)))))) (q (q (q (q (q (w 0x6ac50782c90182 0xe1401b800b1162 0x1ac22484ab026a 0x224409683048017) (w 0xfba01bc2d1175e 0xadc01f82491886 0x1b5c2b782b91412 0xae20d5c81305a2)) (q (w 0xc1c5c381110ff2 0xb440d580011886 0x2c2fe80370357 0x1ac22484ab026a) (w 0x18bc43686348017 0x1cb42f98b0c806f 0x574038884a8593 0x225429443858faa))) (q (q (w 0xe142d186bb0dfa 0x2b0c5864385978e 0x162409881370b4e 0xdc1e98aab070a) (w 0x112403587f70792 0x111c1b9836b0956 0x4d400584610f8e 0xf2401b8aab0592)) (q (w 0x118409a87c70fee 0x4c6255806b0016 0x1aec09bc3af0b19 0x2aac2c48bc70593) (w 0x17cc164437385a2 0x12ac01b813106e6 0xf240358aab0892 0x118409a87c70fee)))) (q (q (q (w 0x1bf44f640378016 0x102c43241318016 0x4c43e587e90593 0x2c23084ab0bfa) (w 0x2ebc37781ea8263 0x283c09881ab05a2 0x1ac22484ab0bfa 0xdc09a800b08c2)) (q (w 0x19fc63681268017 0x12ac00581350b92 0xdc41b28704806f 0x1b465f850a80d7) (w 0x7fc0be8007141a 0x19040ba821d03fa 0x6ae37e89e48263 0x6ac37782d114ed))) (q (q (w 0x14c412482530262 0x111c1f083ed0fe6 0x4d40de85c900d6 0x4c601b800b0892) (w 0x20a20d5caa11619 0x17e20f5c3e107ce 0x1724098860f0356 0x1ea20d5c1350016)) (q (w 0x58415c8cbf095e 0x111c3e38305025a 0x11240d582d11432 0x2c2e48841006e) (w 0x184c4f241ab826a 0x4d400585c90356 0x1f2443241ab8262 0xd9426183738382))))) (q (q (q (q (w 0x21040f5844706e2 0xe1609a800b0b92 0x14a61f083ed0fe5 0x20bc3f982c90709) (w 0x4d400585c90a52 0xdc09881ab049e 0x130c10286a8806f 0x4c61b2837110de)) (q (w 0x2a8432888ad0d89 0xe1630988348357 0x19fc3198a6d0c35 0x296a2cdc3af0adf) (w 0x1ac2d1c447123e 0x5e416f85dc8b4f 0x17ec4378131040a 0xebc52d84470bfe))) (q (q (w 0x31cc0ba41319542 0x1e7c1b8885f0466 0x16c448f867707fa 0x169c01c85f90262) (w 0x172430c859b1082 0x12ac0058037026a 0x6ac5a986088263 0xe42fc81a70bfe)) (q (w 0xdc41b2806b15ba 0x12ac2cd81310b46 0x4d400585c9006e 0x15ba098c619075e) (w 0x4d400585c90956 0x4b438a41ab875e 0x217c4c9412d9202 0x226c33b83fd1816)))) (q (q (q (w 0x315c3d8412d825a 0x15cc2a18af902ea 0x1ed43cf83850836 0x168c1b8836500d6) (w 0x186409881ab025a 0x2c2e480370892 0xdcc56e4037826a 0x14a4223837106ca)) (q (w 0x4d400585c9187a 0x23ec360400b806e 0x20a40f58b12806f 0x1564338406b8016) (w 0x1534315412d8aa6 0x19aa096c12d0c52 0xa12098c65509ce 0x122415741359036))) (q (q (w 0x22945e441ab96be 0x1c008820283d7 0x2f62119c24d04f2 0x2a4c37d42af8022) (w 0xe160ff85f886e7 0x12ae24b89c118d5 0xd341c1452982e2 0x15be63285fa8707)) (q (w 0x14ca2cdc24502e9 0x8842fc45a39112 0x16be00d87728b4f 0x332113c22709a5) (w 0x3361f98533015e 0x180430381130bf9 0xfce00981948227 0x17260fe8bfb03fd)))))))) (q (q (q (q (q (q (q (w 0x17661ec83e30ae5 0x26822f9c01112f1 0x4fa2fbc44d193a 0x109c2d4460f80a6) (w 0x325c5684425884a 0x15ca213c4890af6 0x166454b45a98bb6 0x1c8c1578233008e)) (q (w 0x9f44f781d103ba 0x8ce0c48a3d15aa 0x120a2ccc3e307b1 0xca447e861388ca) (w 0x1bc1ce4619831a 0x38e07187348c53 0x18ae050805d02cd 0x190622680e5139d))) (q (q (w 0x1946479844d0825 0x2d7a32ac4070ae9 0x5bc62545db8bb6 0x120c25c84648ce3) (w 0x14074467f8732 0x7840a146a98002 0x18ae31580a48d8b 0x1bee0c1848d11d5)) (q (w 0x1bf643181dd0fb5 0x328a380c4cf15f9 0x107c2284715889a 0x1cd633b810e8e5b) (w 0x19dc0534795827e 0x51a3dac1070f53 0x15d404640938126 0x1f560378c888f8f)))) (q (q (q (w 0x29a3ecc00516b1 0x1fce02f813f0206 0x8023fcc345005d 0x138c28a48238726) (w 0x7d40f9867e8a2b 0x20960c386a48cff 0x2d9a41ac06d18c1 0xabc07448499352)) (q (w 0x2156501839e9097 0x61c5d1487383f2 0x2752444c28304fe 0xf2c44e488d8af6) (w 0x22764928c6a9137 0x5d2222c34d0889 0xe841be48b194c2 0xc4c431882a918f))) (q (q (w 0xf52415c3b50f16 0xd8c30843d59626 0x85c53c48c9897a 0x28f407082329197) (w 0x187e30f863c8467 0x317a3a7c74f1191 0x1bbc10048eb8366 0x23ce2c78a8e91e3)) (q (w 0x14c24a6c46f17ed 0x255e2c7826704be 0x8262c781b30411 0x1cfc0bd88fb00f9) (w 0x264e1668b0092f3 0x270617982491769 0x16324e7c3b90a11 0x140457f49d38d72))))) (q (q (q (q (w 0x1c400f80a493ab 0x8406e810493cb 0x21e0438c9293db 0x29a504c075089d) (w 0x4fa506c05f0776 0x150c1354a198186 0x19642af8624944f 0xb3c1098a768c4b)) (q (w 0xe421d4a4d835e 0x29864c085f894b7 0x92459b894d056d 0xfcc0fe494d8af2) (w 0x62c4d443f383fe 0x142c1c5847c94fb 0xe24285447d8402 0x2f043af43898b3e))) (q (q (w 0x1a141ce459f8a0a 0xad40de84608d0b 0x167e616859e951f 0x2a460148ac30c35) (w 0x2722549c2c30b09 0x1b411c4aa19752 0x6ec11cc8fb0406 0xfec20d88329557)) (q (w 0x119a18bc31708b6 0x1832419c83b0f8a 0x2be62fd85ff05ce 0x182a57fc0cf162d) (w 0x156452f48e191c2 0xc145598308961b 0x2c4e10e8a109567 0x126a58bc5550c15)))) (q (q (q (w 0x15c40b88b1f8686 0x13344154b539936 0xd5c0df84c69057 0x239e1b188e696b3) (w 0x1a9257dc15d15f5 0x2ea60de81ff0332 0x1e92249c4930691 0xd160828109068a)) (q (w 0x22608580890211 0x24a3d2c1170279 0xe420b40938136 0x12d625a83988137) (w 0x15d25dac6771815 0x2e542934bc19952 0x9045e0817517b3 0x101c309892a9783))) (q (q (w 0x3f402180e91202 0x24642d988b300f6 0x93c0ba895f172a 0x4413c8241049a) (w 0x2e2c65048b39782 0x1632459c24f1166 0x236430249018e82 0x1dc1278675019e)) (q (w 0x1dc41981bb0bc6 0x179c5dd86069067 0x1c140b583ef0bfe 0x7640ee86090466) (w 0x11c56a81ab1556 0x1b403b803b0086 0xc3c1a18c8a8467 0x90412784230936)))))) (q (q (q (q (q (w 0x1c1656c81fc87df 0x93c419823307de 0x6ec13c8241049a 0x178c38242339166) (w 0xab410143ef8482 0x1d0456045e38b22 0x1de417680cf043a 0x1a9456b82af08ca)) (q (w 0x2d3413c8241049e 0x1632382cba301ca 0xd0c21148338c2a 0xc3c6458241049e) (w 0x181418b86068687 0xc5e3a0860b0c06 0x1d3a459c0cf1611 0xa6c325474f8b1e))) (q (q (w 0x1d04329864f0c9a 0x22542d983088537 0x322a2d9c149162a 0xe641ae83110876) (w 0x645a684570742 0x113c06e85b30686 0xe621a1cba301ca 0x2f6c188835d1032)) (q (w 0x113c1a1841b0ae6 0x3942d98019169a 0x5d21a1cba301ba 0x185462c864b98ce) (w 0x192e24b864a8c9b 0xd0c211864d1201 0x1c142c78241019e 0x93c5d180e508c6)))) (q (q (q (w 0x19365b686028687 0x2c3c2c64653849e 0x194c067829f09c6 0x17e407280d5049e) (w 0xd0c240848901ba 0x2e8c00c82790e0a 0x23f430986608687 0xa6a309c4ed09d2)) (q (w 0x1194241831710aa 0x35411d861311fa 0x640728b4d04f2 0xa6e5d1824f0686) (w 0x9e414d85e30bf1 0xa6e1a18ba3169a 0xfbc18bca290bf1 0x18140ba8b17036a))) (q (q (w 0x90421181ab092e 0x93c067829b04f2 0xd0e2bd8a6a8357 0x184e1fd872907f1) (w 0x80a329c9ad0cb5 0x8cc14d81bb04f2 0x196e2fc82338536 0x4f406580f91915)) (q (w 0x13dc598811900a6 0xa6c0a483050b66 0x15ca382c1ab10ea 0x267c2ec4729901e) (w 0x203e1aa84c28bb3 0xa8c43a86970b65 0x6ac32d81e70e0a 0x182417485fe8b67))))) (q (q (q (q (w 0x17fc2f382cb05d3 0x2cc408c860e8cb7 0x2cc234bc14909ee 0x3a2382c149013a) (w 0x182a46cc039089a 0x101c1984901979a 0x18145228b0e9257 0x33c13c858d162e)) (q (w 0x23f430b824f08ca 0x23640d582330b66 0xa6c00085b30466 0x1e3c49741ab849a) (w 0xd02119c58f0382 0x240202ac00100aa 0xa0a14dc7410a72 0x251460c43418356))) (q (q (w 0x93c0ba84ab0682 0x17e2255c1ab0482 0x13fa2d9c14d1602 0x149c12081750432) (w 0x13fe5ec85b30542 0x2f3a2d9c1bd115d 0x224c00346179326 0x1d0c16688710382)) (q (w 0x1d0e30b858f02ea 0x1d0c0c182371949 0x1bfc30b827f10d2 0x13fe27f827d0b1e) (w 0x185e2c789f90015 0x287a37fc2191835 0x224e1848871843e 0x281c35648af8292)))) (q (q (q (w 0x17e40a48725115e 0x240637f81748d5b 0x97c181821f18e9 0x251c5cb844d04ba) (w 0x1ab44808b8f0c1a 0x113446849018bf2 0x114c22a841f0c06 0x2404109860d181e)) (q (w 0x22ba480c5f90d5a 0x115a457c1490dca 0x142446849458b96 0x84c4e2495f8742) (w 0x14245a7499383c2 0x22bc0fe8993071a 0xafc0e981e10f3a 0x79c48082130606))) (q (q (w 0x264e0f38900915f 0x101407e8b81089d 0x15cc5a182210a12 0x2e124e2c1e715da) (w 0x16a43d9824508ca 0x24023d9c1890b16 0x9fc12e826316ae 0x88442c4a0783ce)) (q (w 0x2e0a535c149043e 0x2bb44e2844f09f6 0x594354831100ce 0x125407e87f90876) (w 0x264c4e18aed0ae6 0x2b5c5038171115e 0xc0c133871905ae 0x15cc480406794d6))))))) (q (q (q (q (q (w 0xc0c1338067080a 0x19e50381e714d6 0x1c3d98077089d 0x5c435380e101fa) (w 0x2b541108243140e 0x251227dc0670312 0x122c24f832d17a6 0xf1c33f89448d4f)) (q (w 0x15cc247841b0876 0x1c8424184b90d4e 0x212c5a680190efa 0x5c427f80e90d52) (w 0x91413182210486 0x52450384fb0b16 0x19c0c48ad5043e 0x210401d814481d3))) (q (q (w 0x1c24f87b30086 0x101407287210b52 0x13ec0b280e9081e 0x90c110821f04c2) (w 0x62456a858b0e3a 0x19e0b88a0700ce 0x99c38e8aed1325 0x2d0c18483050e32)) (q (w 0x5d2033c1e700ce 0x19e37f8067115e 0xf2c09240e98a4e 0x5244858b14824b) (w 0x17d42a08b5e8973 0x19fe290857289f7 0x9142a185a31295 0x168e2b685a28d4f)))) (q (q (q (w 0x181237fc21f0611 0x284c18147218ab6 0x3f449a87488f67 0x24fc07587ae8ff3) (w 0x7dc10f87f90f8e 0x212e04680170312 0x250a457c0670b21 0xa0c13f8b9502f6)) (q (w 0x306428e88ae9203 0xa0c13f8b57147a 0x5ec4fe451d811a 0x206c30148af82ea) (w 0x163439082791037 0x74c3ce81fd00ee 0x1ad423086a7115e 0x2341818ad51002))) (q (q (w 0x2d441338c9a926b 0x2b54181893516de 0x297434f4935811a 0x212a3e3c7af0f8e) (w 0x151c18287c709e2 0x7cc0fb8c9b04ce 0x5c13c818916a2 0x643fc47c7811a)) (q (w 0x445b347f98e92 0x2d418285a90ff2 0x1f1c13e8b6f13de 0x1bba3e3c21f011a) (w 0x166c13e8b510a86 0x24d410c82130f8e 0x234067851d0c02 0xe7c1b1839c8a3b))))) (q (q (q (w 0x147628e85268b37 0x9f23e3c111027d 0x9144a5823f15d6 0x24d638c83048ff3) (w 0x211e0c98cab108d 0x2e040b280750739 0x12542b980fd1256 0x99c16b818704fe)) (q (w 0x1c2438c825d1386 0x2341108ad50612 0xb7616e85729257 0x142451583b1124a) (w 0x24ac0ba8c2103c2 0x8841848709011a 0x200449c808c9257 0x24ac0b8816f115e))) (q (w 0x147429386010442 0x1d84327451d81d2 0x151c0f989c91096 0x5d416683030ff2) (w 0x5ec5a881890a72 0x2e5448084ab04fa 0x2acc293860911fa 0x212e28e84ff011a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,133605495595214),(19,4888595568657767060404891605606545),(20,516155),(21,4888635183947949998675866315522182),(26,16309379303),(27,73449143430113391803678854),(28,14966702233),(40,10201079841),(42,435807186068978857755702050955),(50,4462635250374772020399927075176592),(51,122608500007087),(53,69521425977624183921295560),(63,113261375783055),(64,117659959230615),(67,537329149327595157081480634511),(68,7969682573058819367055),(69,114910240563337),(70,136354341593271),(72,71334740848004539675189385),(73,66498631664601462463430801),(77,7969961822625740300438),(84,282268465021333457680875208744),(86,1117024661198004336),(96,9187519004481060266153),(99,8117409665079062012051),(102,40546383056589018126502645403584004248),(103,63),(107,4243142982560129671193),(113,8191327264458348617875),(116,14966857911),(117,1121529362552316105),(118,1099011912359174291),(125,1116992767508578336),(128,10470228001),(137,128656686399644),(138,9187564043226314358990),(142,12483526811),(143,72845455256526777952116878),(146,517972787932618802),(147,966766),(149,13825335343),(150,136355683680375),(152,1117021364273741935),(154,7932924208295196278922),(155,12214780014),(165,105563586494497),(166,12953509935),(167,105563586428961),(168,72543150100213017099305022),(170,105563317993505),(182,106113677860977),(194,111612913737874),(213,1121499123834839191),(229,8121073767),(230,9039881987201338376343),(245,842273747377684630),(248,128655343976495),(260,8670987650767506497709),(263,131951059410991),(275,9187564032779745763501),(281,8855495625552797589643),(282,4868293345967603203088656224075916),(283,12953559227),(284,594269253753459172555980325003),(287,136905507012789),(289,100617462005907),(301,1053968764628787306),(302,1085473625216540847),(311,9150621010532305518713),(313,1117021362663121002),(314,75566091820550744108662930),(317,126458199392318),(320,601708682491827883464031781014),(323,105565801365660),(326,1035928531555983534),(332,2393609092689340831520927024373787),(333,9039994595885801193522),(334,32989308665882),(335,1080981568514555993),(338,127005875372078),(343,824254950485975175),(352,7969952794534623781014),(355,8670969627573977735313),(356,8966122040751407194295),(366,16711876797),(367,35737819283481),(369,9187437903399454187670),(370,9187564043215508561952),(371,544971292731113504),(372,1080969467712102432),(373,102266258841655),(374,1040455771018895529),(377,8670811983992216232071),(382,35667481039144724510212128),(383,71032878404550149321121931),(389,106114617417881),(395,95665431306302),(397,1053959970750283865),(401,8892398125847945208020),(406,1117024664621293736),(409,1085495067035623600),(411,69521130730605173787492486),(416,1121499123834839206),(417,8892389113697800659114),(418,8154379702874804502676),(423,16107036719),(432,752167662586880050),(441,8228090126223656927371),(446,58829241442374),(449,495454788185014286),(450,96768432914478),(452,74962293151167066548863143),(455,136904701575369),(459,7933036814230610911367),(468,788210208870621322),(469,106114147655833),(470,869297544030847121),(471,1491007),(474,1121528814205788361),(475,116562259992721),(481,131955422773392),(482,117112015798416),(483,131955691233424),(490,599232500440079157037668876488),(494,119310367219799),(503,72844680538322124993282214),(505,8486322025807343861928),(507,7969961806681882173575),(509,4353895520541424082966),(526,869298644012335260),(529,136905439903924),(530,224306345377817),(531,9261387053816064991401),(542,8228090128972100378763),(544,792729752087707782),(546,58829375660058),(548,1810588),(549,62128312811537),(558,1040455773166362759),(563,1121523314097250473),(564,616567892008640794358029500486),(565,136905439895721),(567,1126033512673271955),(574,596757225156504630374375481510),(579,74962293200719305290121384),(581,136353804386393),(585,69823436013043914066174088),(593,531488535422525522),(596,131948576784463),(597,1121499123834839212),(602,71637525718743957326094478),(604,132504104402977),(610,842273747176325286),(616,9224430495480707129514),(617,9187564032779745624237),(618,8855504637145870639246),(632,118209782366355),(633,544998784414638168),(635,12886179873),(637,9187573055923462447249),(639,122608500039863),(643,4464404825654161514513),(648,14362271859),(649,599232500440074650135412490374),(650,64878769872943),(651,118210050842771),(652,1085496168560328873),(653,3947959051882494025745),(654,106115355828302),(659,12953510062),(660,136905439977641),(666,1080990366889271354),(670,8560329705974532038743),(671,1121531013698519208),(689,132503030833168),(690,1085468127255666827),(695,117659959230487),(708,75566829690313692289409158),(709,127005875388591),(713,224853617901608),(714,3318049),(715,1040449725315334286),(716,134706416476306),(717,999912930488664206),(719,75566756110527720127332527),(720,8892123369431062618246),(721,75264598438093461522931890),(722,75264524660127114718732441),(723,132504104607790),(724,1121515066753458342),(725,1085496716772614289),(726,549710062648836114465542234251),(727,13356163207),(728,121510599155912),(729,1062978719843836079),(730,481939041500487727),(731,70729798237272470224715911),(733,131955221332112),(736,1089989321216409735),(737,9664323616),(738,136351656558654),(739,797195961876471822),(740,8597218666330316988586),(741,131955220938833),(742,131956831338555),(743,122607827943471),(748,136905439731858),(749,9187564043223428407462),(753,8191196640275395297422),(754,16309420143),(756,1116992773615968284),(757,8634004073584908271680),(758,9150512902146116665406),(759,128656685842494),(760,1053928081825734717),(761,1089993170043920519),(762,1121528812594897041),(763,8523368657784717566090),(775,66496823744058005491163275),(776,9224435015574619799756),(777,73148498120432111843926038),(778,131956831797359),(779,133605629862103),(780,73148535482360048163152007),(782,1728586),(783,9150512907648506642489),(784,126458199982199),(786,1053959972763656298),(788,8191291231262276198539),(789,515041091276092816812334497928),(792,132504104697902),(796,128658297176175),(799,963875885588340800),(800,972895730905047175),(803,1117025761380720704),(805,619045284167350265664396288180),(806,133055268978710),(808,569517707998579934009062768787),(809,8855400988930277572630),(810,1121523864994111639),(811,15705358447),(813,1080969474154553376),(814,136355683942519),(815,100615582834826),(818,94012271190066),(819,106115489980561),(820,1080992567254704207),(824,136905372336297),(825,16644243545),(826,131956832059503),(827,14832836817),(828,8634076139426289926282),(829,292764765259038737),(830,1117010367815032890),(831,1121529913113510067),(832,15704121370),(833,8670969627573977489550),(834,67103057766500569101770919),(835,1094503917638443206),(836,119311441690777),(837,1080990364070625361),(838,16107307089),(839,1094475326778589318),(840,64878770184254),(841,66528037625918),(842,8191291231256705695831),(843,8117432186374928293921),(844,9150666051479267770566),(845,972895730972352647),(846,119311240405195),(847,8191331766408306016398),(848,71334740879533037279838348),(849,954876934080757899),(850,1058448728514674830),(851,1121529913046130869),(852,117657945956491),(853,129204092354606),(854,12952387617),(855,8523328107792261324935),(856,8191322754810400415879),(857,136354878636151),(858,131957100691567),(859,136351656632407),(860,136353804632183),(861,136354878374007),(862,837728357784608782),(863,601708380518645410685210747014),(864,1094477525801844870),(865,9261202387537900388491),(866,71636972158769917806723212),(867,8191349782456284356758),(868,36574359983911165934223398),(869,131957100380219),(870,1044962122311065775),(871,136904768675993),(872,292766965087731744),(873,132504104542368),(874,12684566643),(875,102814874558598),(876,869296994744795292),(877,1040449725382910154),(878,1117005969500332110),(879,9224489053819258683506),(880,14362787959),(881,7121253956603356496011),(882,869290946961080477),(883,1040432131183337622),(884,136905573982361),(885,1121529912374952103),(886,869293696008708268),(887,106114953126063),(888,963872585039945786),(889,16644751479),(890,16643973175),(891,16644489335),(892,16107815023),(893,72846303851798961763590289),(894,1121528813870252205),(895,106114617442449),(896,9187564045425672847533),(897,842269349062525062),(898,7084342435913606955041),(899,1116998272918937664),(900,132504104698031),(901,1094504467595583658),(902,16309141615),(903,138001259356243),(904,1085494517078286505),(905,65289927314005407328051336),(906,1040450275608486038),(907,1085495066498539680),(908,103916131229862),(909,133605092679827),(910,8523265060698026549423),(911,16108044399),(912,15436013655),(913,1040432130981970062),(914,106114617516192),(915,15436726383),(916,16711876716),(917,15705161839),(918,8120885328),(919,133056611278947),(920,116560246309013),(921,16309346410),(922,8154402220872941338760),(923,999917329071677587),(924,9150670557827942449320),(925,16644882551),(926,1130538209128112274),(927,869295345141883022),(928,133056343752823),(929,4523455242993521011352745805013126),(930,66498779238544706291048588),(931,132505715417264),(932,72543740508641409404895374),(933,134704335896755),(934,1126029113016426669),(935,72544220164528519331299500),(936,16108069005),(937,8523395675534191108231),(938,15772074103),(939,63229100089406),(940,517946946456313882),(941,6494024117452704669832),(942,130307833077932),(943,1085496168627437740),(944,7785554027),(945,7248240669),(946,292188609688972200265315115030),(947,1049405241550602296),(948,16643956851),(949,54407565543407564495143048),(950,1121528813937098924),(951,66528171483165),(952,69521425946094037854437510),(953,109413689245831),(954,7584178236),(955,8191291231259122057351),(956,98967926169768),(957,4464643553821163216951),(958,8633913992245169733770),(959,75264524642021446341066784),(960,72846488431768659466584096),(961,7121280980950436905116),(962,1085473625552003228),(963,1548404),(964,4464643554371321651225),(965,132505379938511),(966,33249260347934903093248014),(967,1126029114626760843),(968,1126029114626662539),(969,463901001410535438),(970,517507299247044817684809220232),(971,1058448728581857422),(972,105561236906039),(973,13825605664),(974,103915594293390),(975,1058458625931436205),(976,1040449725315760270),(977,968390482010407111),(978,56826413324833400558870668),(979,1085485721589465289),(980,66801158213357756927279240),(981,968389382498336903),(982,1058442681200550027),(983,4726370957172189611122971573862534),(984,1121515067424448672),(985,106115422879912),(986,4482848325663525781442146834940040),(987,7121280982050149761170),(988,136355885326525),(989,73450471757835527735664806),(990,134702188167317),(991,1094477526070542490),(992,12953428128),(993,136904768684092),(994,119310837670039),(995,8117288054694178029595),(996,118209782145162),(997,1094498968359362743),(998,15503081578),(999,100617461899411),(1000,66528171900990),(1001,127007620407462),(1002,62871780292669494613074056),(1003,73752592532275843088703636),(1004,96768768565387),(1005,1121528813870252208),(1006,106115489833113),(1007,74962256072982948446068768),(1008,495454789460156458),(1009,810744151671111819),(1010,8892375597952793968813),(1011,1126034609567867050),(1012,16309272763),(1013,515043509127709532471063355532),(1014,1040449725517127830),(1015,999913480378343563),(1016,1121529914053157045),(1017,36558171682014199202284711022618157201),(1018,1099011914909311159),(1019,9224489063168194805970),(1020,9187573055373639606453),(1021,9187564045424129376432),(1022,61057026490673648194666635),(1023,8966176068551893532811),(1024,16309379294),(1025,1085494518957400233),(1026,65289927079803932852248712),(1027,106114214789265),(1028,1035925232752582790),(1029,75566534713553545852207242),(1030,569517707998579937309006938246),(1031,9224435015573210218635),(1032,517967839056322615),(1033,106115422724249),(1034,5903647236803349586055),(1035,35738087784473),(1036,1712160),(1037,6752310067928769839190),(1038,56221766037669437796352171),(1039,60480052453438),(1040,3959832605),(1041,8228180211410545270950),(1042,8670811988390866698375),(1043,999913480378728583),(1044,69521425955105635693084872),(1045,616566986015720789730278367437),(1046,569519823360496332880223518854),(1047,74962440756647601322213550),(1048,1035928531555958952),(1049,1080990366084022334),(1050,842269349196734603),(1051,35738087735338),(1052,14161469587),(1053,136904701575337),(1054,1121523315976364201),(1055,9224493566767821938869),(1056,1810633),(1057,1040455772629491847),(1058,1121530463808970968),(1059,69521425919072438211379367),(1060,7637740269920173834383),(1061,131954348843086),(1062,9224214307853374431371),(1063,1080992019110232231),(1064,9187568551774012211367),(1065,9224493566766748197045),(1066,8634076139426088599690),(1067,136905573965977),(1068,16107307040),(1069,869298093920854161),(1070,1085473625149415592),(1071,1121529911972421813),(1072,1040450275608510671),(1073,1121528814205984976),(1074,133603213631638),(1075,2398355982998929932313),(1076,12282380423),(1077,60478978506807),(1078,7181320271),(1079,132505983885488),(1080,869292046606893089),(1081,579423041406390436032704471178),(1082,16107814944),(1083,35738087718944),(1084,47834259185689),(1085,1126033512673747122),(1086,62129588420687),(1087,64878367334462),(1088,1085496168560468137),(1089,1085496168627699916),(1090,544971293200973849),(1091,9187573055923462799573),(1092,842273747377504394),(1093,9224471048769685340372),(1094,1058448728716075162),(1095,127005875183751),(1096,75566829690313692289499290),(1097,869290946088632353),(1098,12886147105),(1099,8523395679382683172999),(1100,63229301080119),(1101,63227757551645),(1102,1121528812057993369),(1103,8892330559207405863110),(1104,8892389092256384262289),(1105,9224453029973129404618),(1106,100617059377302),(1107,64878769987646),(1108,792727003308638254),(1109,9224218816400804126867),(1110,8486430115490425069607),(1111,70729023460508926341406892),(1112,8892389088408227872910),(1113,72543150100206419492331562),(1114,106115422855328),(1115,63229301284926),(1116,75264524642109967228846280),(1117,1053955575388168256),(1118,16711876668),(1119,999917328870269063),(1120,136901882716192),(1121,127005875314838),(1122,8121114732),(1123,114906146398278),(1124,9224435015574619824334),(1125,9224457507731615899821),(1126,8929224049554385174726),(1127,1085494518957662409),(1128,16107814993),(1129,32989308600346),(1130,128658296397871),(1131,1121523315976626377),(1132,8228180197664971964550),(1133,1117005967487270944),(1134,1085495067505336465),(1135,9150679564477508780242),(1136,1062978720179503218),(1137,8191327264457341984921),(1138,869298643475431581),(1139,7564079388915934544008),(1140,66528171925611),(1141,1058442131310518414),(1142,132504104411281),(1143,127008761258150),(1144,869293695874416782),(1145,1004405533187612826),(1146,9224218816400803995787),(1147,1058449279075721355),(1148,118207768879242),(1149,96768768655499),(1150,15772401851),(1151,8855495625551522644155),(1153,8929264585249633525961),(1154,1085496168560664777),(1155,133603213631654),(1156,114906146398222),(1157,132504104468625),(1158,7583948832),(1159,1035911484024758359),(1160,70126220951324129169359015),(1161,14563278880),(1162,16712106073),(1163,1094503917571096749),(1164,132504104689837),(1165,9224457533572756660429),(1166,132505379938449),(1167,136903762043084),(1168,1121523315976560841),(1169,128105185681579),(1170,136903761952921),(1171,136905372786904),(1172,136905372664009),(1174,70428452388232082201436310),(1175,8855495625550381531290),(1176,4462605538907061055616509398958228),(1177,75566792796825545340256426),(1178,869295345544511648),(1179,1117024662808887328),(1180,1121529364297031849),(1181,63229301415998),(1182,7969754636150751019153),(1184,1777696),(1185,842273747646120104),(1186,1080977169930977312),(1187,14362288160),(1188,10201276503),(1189,136905506881717),(1190,8966135555948537143477),(1191,1121523864725569715),(1192,7785160763),(1193,75566719221537126028247210),(1194,106115557032093),(1195,1094497319091937461),(1196,32341680539510592244146190),(1197,53199119357155448965939336),(1198,9224214307853508649130),(1199,129756197945425),(1200,8966153550553756844200),(1201,9187573052624927908041),(1202,106114214764689),(1203,75264524655623515695136942),(1204,1044962122311327951),(1205,12214788211),(1206,8670969627573507727499),(1207,932325396946477190),(1208,113809252556943),(1209,1094478076094898346),(1210,481918149437308975),(1211,73753441132048326315131060),(1212,510089633608674139846841860230),(1213,999913480378474635),(1214,64383048328715367900954771),(1215,8121114684),(1216,1121523315976298665),(1217,8670969628123867521163),(1218,133603616317623),(1219,16644964582),(1220,9224493566767822184658),(1221,9224493566767822201045),(1222,1121528813870309583),(1223,8670969628123868012742),(1224,9187564044874642219212),(1226,851282596369686674),(1227,1094477525197996179),(1228,9224471048768611328147),(1229,1040455772629557383),(1230,1044962121035997319),(1231,133055471313042),(1232,8523368657784717525126),(1233,1044962120431968425),(1234,1040449725315375251),(1235,74962330121229603585056975),(1236,932341341542989959),(1237,8744693553474032943246),(1238,63227824889878),(1239,619043468823049767234839986310),(1240,1099011915513651410),(1241,7718232138),(1242,132504104632497),(1243,8892375600151817486536),(1244,1121528813870399686),(1245,134706416558269),(1246,74962256293718160435380270),(1247,579418810166048820720061988999),(1248,581900431904289392926215250055),(1249,136904768463029),(1251,118209782145048),(1253,15772475506),(1254,116009685147786),(1255,1085497266461343889),(1256,1053955574717079606),(1257,1117010367546769470),(1258,72846377854976078946623658),(1259,16442597483),(1260,1094503917571096746),(1261,579423041480217957366827696266),(1262,96768768458795),(1263,968387729405624455),(1264,1089973376687399081),(1265,47834124779545),(1266,62870636662092568835793031),(1267,1126033512673779925),(1268,1040428282691068039),(1269,1085463728873414798),(1270,6752269527285920596103),(1272,1085463729074946190),(1273,8191286724913870004363),(1274,119311374639250),(1275,8486322025257252274310),(1276,16778977487),(1277,896312544523829383),(1279,1085463728604979342),(1280,1044962122311000233),(1281,70730351734181270345859210),(1282,8670987650768647307402),(1284,1004420376393031823),(1285,8117414157133615882380),(1286,72845344589573134576918664),(1287,1121529913046163637),(1288,1040428282691272873),(1289,106115557187752),(1290,1126003273486385299),(1291,1085497266528559277),(1292,66496823744058005826723980),(1293,544755278406032920444406988938),(1294,7181295642),(1295,10470162465),(1296,864793393237540897),(1297,486447588594638895),(1298,8191327264457341853834),(1299,9187573026783048908948),(1300,64878098759727),(1302,2398355982997856165913),(1303,864795044317896860),(1304,5276264236777292029994),(1305,98416425255046),(1306,75566829861463123251609746),(1307,10201260064),(1308,69521425950599287017750662),(1309,864753254821789713),(1310,127005875363990),(1311,8523413684433464967302),(1312,968391031765778567),(1313,16106774560),(1314,1040455773166624934),(1315,69823804979453883109982342),(1316,9261233907786281304210),(1317,1085495067438088337),(1318,1126006022265495725),(1319,16643940412),(1320,851283145454321821),(1321,58830449401898),(1322,1121528813870399654),(1323,16241836151),(1324,8191291231262612177035),(1325,8228225255655572308142),(1327,7919747131),(1328,1121523315976249390),(1329,1126029114627170474),(1330,1121530463943221474),(1331,131955221078160),(1332,113259361722383),(1334,60480052248631),(1335,864793943195303969),(1336,579413066993516285054074077322),(1337,4787230567801684267853193982386351),(1338,56826413423925238221193362),(1339,9224218816400871252138),(1340,9224218816400871252141),(1341,75564800543958136387920040),(1342,1040445325121503367),(1343,10470252679),(1344,130304208887976),(1345,968358042658816138),(1346,12214788183),(1347,824256600088977543),(1348,14362542112),(1349,126456051982451),(1350,136351656558651),(1351,75566350250608711869808815),(1352,100066296062006),(1353,7248289851),(1354,134702188298408),(1355,8523413693231168536710),(1356,1094503917571063974),(1357,1094503917638443174),(1358,121510397894802),(1359,16241320023),(1360,58337607614451319848624275),(1361,968374537145409671),(1362,8670987641421523443850),(1363,15435948079),(1364,56826413423925238221193367),(1366,106115422920864),(1367,792729751819272330),(1368,869297543963803808),(1369,1121502422638190752),(1370,9224430507025579335855),(1371,495455339819950122),(1372,9224453029973129044138),(1373,9224489063168194543794),(1374,16108044397),(1375,64080005136009323428872337),(1376,1080992568865374270),(1377,102816552321087),(1378,1040445325188653191),(1379,96218610016391),(1380,6899893028269067485329),(1381,788210208870621318),(1382,96217066512527),(1383,14361559065),(1384,1130531065322496166),(1385,96768768532615),(1386,127005875372207),(1388,1085466478122492072),(1389,132503232192687),(1390,1062978720112394410),(1391,1067482316853862573),(1392,601694173906050288695307788426),(1393,15704383535),(1394,1053955574180266046),(1395,12885401659),(1396,9224457533572756398253),(1398,1121530463741853863),(1399,824256600223375531),(1400,1103504516803109003),(1401,14899699826),(1402,130303873360038),(1403,132503232192657),(1404,1116998272918356000),(1405,65289410557456870878118033),(1406,1121528814205984944),(1407,16108044406),(1409,1004422028345139366),(1410,534848131166699065170480726152),(1411,9664340047),(1413,128106460790951),(1414,63229301055543),(1415,16242098295),(1416,129204227498030),(1417,1085494515534741673),(1418,10201727009),(1419,16241320039),(1420,1080982122162995311),(1421,869298093920878737),(1422,8892389111500119351435),(1423,1080992019110371496),(1424,128104850071694),(1425,1121528814071316649),(1426,869297543158366241),(1427,869291496381325465),(1428,9664208929),(1429,1121531011081502901),(1430,7969808679346547925128),(1431,106114214723617),(1432,12886081569),(1433,106115020071065),(1434,106114214731921),(1435,1094498969231794357),(1436,128105386942614),(1437,33249407935400490742177806),(1438,64878770217022),(1439,8744810635517526139046),(1440,1058449279075877039),(1441,132504104468526),(1442,114912791191690),(1443,73148498426729119549341864),(1444,8523413690482456576143),(1445,1085463728873414795),(1446,12282093703),(1449,616567892968420991323814183095),(1450,927827290380312637),(1452,9224430507025914781835),(1453,138004951490731),(1454,9150666051479267508390),(1455,136905574195431),(1456,824254950284607626),(1457,1053967119656853683),(1458,63227757674522),(1460,113811198722191),(1461,1121523862846480534),(1464,9224453029973129003178),(1465,71032878404550149320876171),(1466,106114483200145),(1467,132504104591520),(1468,85772310077578),(1469,132504104591421),(1470,9224466535823470682259),(1471,70729835225346106966786186),(1473,62871780364736984255660168),(1475,15705161754),(1476,16644751392),(1478,16643260441),(1479,16644243488),(1480,16644317336),(1481,131949314826302),(1482,106115422871725),(1483,118209782366361),(1484,134706416476340),(1485,8892389116999019921579),(1486,8228216246803560079508),(1487,463918595744325646),(1488,132504104444049),(1490,7121294495598079500455),(1491,8744693534779314937998),(1492,1058448728514699406),(1493,792729753027199111),(1494,8191349782456284315798),(1495,106115489980585),(1496,9224286370945775779996),(1497,75264561576132710787383496),(1498,132505983983792),(1499,8634121186418619629703),(1500,12684501099),(1502,106115489980589),(1503,824254949345083530),(1505,13825351712),(1506,98967926202513),(1507,133603213631623),(1508,842273747176325270),(1509,842273747176317063),(1512,16711819465),(1514,100616455266439),(1515,837770148085809267),(1518,9224218816401206624403),(1519,74962256293718159898493070),(1521,7600896270784342130720),(1522,64878770217019),(1523,932341891634380939),(1524,70729798237268071574225031),(1525,932345739992227975),(1526,97311141617696),(1527,9187573052624927580329),(1528,35738087784480),(1529,75264524655624065786445995),(1530,954875281457422473),(1531,9224466535823403532434),(1532,8117436682278578372756),(1534,1049465170840576134),(1535,75564800543959784178663558),(1536,136904768585881),(1537,66498926925102680015872140),(1538,508942495980576800),(1539,508965587067035695),(1540,9187564045425673085073),(1542,32989308665898),(1544,851243555451494426),(1545,5792966772361025167496),(1546,66528171532347),(1548,9187568551774012203175),(1549,100617126535337),(1550,16107077739),(1551,136904701452441),(1552,106114617548957),(1553,16376332408),(1554,16443637867),(1555,7651278950),(1556,16643711008),(1557,103916399558813),(1559,66800715464475091397607563),(1560,12483518599),(1561,8228094636420488208523),(1562,75564763632450092364177547),(1563,1085494517682217105),(1565,72845418363038630533013646),(1567,4058576456033222402062),(1568,1121528812326486185),(1570,126456051982423),(1571,136905573892249),(1572,1121528813870096557),(1574,1121528811319820457),(1575,1121515068162900149),(1576,66498483964537087903039633),(1577,1049431081818857606),(1578,131949315055678),(1581,1121528812259319953),(1582,64878769848367),(1584,842269349196734606),(1585,792729753094332555),(1588,824254950418817166),(1589,136905372663977),(1591,4787193422950786419182440184782988),(1592,70730388542092227409985708),(1594,131955220938784),(1595,131955220668463),(1596,1085481872895901865),(1597,6678442016945168629896),(1598,1085494517749383337),(1599,1117025762320244814),(1600,1094492919233421465),(1601,1121523315305406631),(1602,56825306493165181198278796),(1603,73450582474330416010903705),(1606,64878367195183),(1607,131949314687023),(1610,136904768676044),(1612,69520134529876093897367686),(1613,75264561576132708438302900),(1615,1089997567486255182),(1619,106113610784913),(1621,1035937327380496551),(1622,12953255969),(1624,128648229806150),(1625,62871558931738411075223692),(1627,8966158069546815512711),(1628,1116998272918446112),(1629,1117019165250478158),(1633,105557076082720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521792 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f2480c475109d 0x261428e43418682 0x241407e81cc9257 0x11944938b5f1372) (w 0xc0c47e8709051a 0x24e40ba8743059a 0x12ac5e5827f1256 0x147455983411232)) (q (w 0x147427f808d1096 0x1e2c52c889e839b 0x12ae1928861079a 0xba62ff805105d1) (w 0xd0227fc21b0ef1 0x107c2b5451d8302 0x1d0e11583008ad7 0x2ad2334c3790cd1))) (q (q (w 0x6dc1a1484b8af6 0x1d0e0b187428687 0x1b2237dc22f0df5 0x15e42c446c989be) (w 0x22462bc88908b13 0x1522d9cadf0b65 0x10cc389405582de 0x1e36276878c8e27)) (q (w 0x1942482c02912b1 0x156c1fd40bd817a 0x22ce63b88b28ca3 0x17ba013c30f004d) (w 0x5743f94919819e 0xa0614087ec8fe7 0x1302255c44d0955 0x11c56e850508e6)))) (q (q (q (w 0x6cc0fe84cf13e2 0x153c364492b842e 0x9be2b0826e8d93 0x1e3249cc16f1899) (w 0x2d405e42ef85de 0x9e1de8026817b 0x25e21dec579135d 0x13dc32d478d8432)) (q (w 0x24fe244876c8cb7 0x2bf43ed84fb0eb9 0x256603c8baa8ebb 0x193c330831b07f5) (w 0xfee0b4810e8637 0x1042327c7990bf5 0x3a4046451f8a3e 0x19863798126811b))) (q (q (w 0x24023ccc9f10bf1 0x2d6c24143398672 0x120c25b877c9203 0x28cc5a68019055e) (w 0x162c51e83410b22 0x16a2157c08d0312 0x2b4c377873d16a6 0x19c15788010b22)) (q (w 0xa0c05a83410a4e 0x15c225bc08d04fa 0x278413185a9163e 0x149c03382af1936) (w 0x16a6046834104fa 0x12dc3778a710605 0x16a43fc8341169a 0x2342938067055e))))) (q (q (q (q (w 0x9f414180b5000e 0x16a60a48874896f 0x7341bc81f70612 0xc0a4bcc527096e) (w 0x1fe40ba82130f3a 0xabc25b817b011a 0x1fe64bc852700ce 0xa42df86f10895)) (q (w 0xc6c32c4029967a 0x1d0430483790052 0x1c55084f10f9e 0xc0c06a8149043e) (w 0x3064133827f060a 0x2bb40e687f910a2 0x61c0468067055e 0xc12014c527096e))) (q (q (w 0x99c181821f14ce 0xa440088fd1936 0x19c15784b715da 0x7341bc8527011a) (w 0x7341bc8c748053 0x5ec10f87b280cf 0x19c04683410a4e 0xc6e13386e2855f)) (q (w 0xa40368aed02f6 0x19c046821f0606 0x7ec0d882e0896f 0xc240b084b70e32) (w 0xa410f806d0606 0x19e29382af00ce 0x20240fb81990635 0x149a0fbc00115da)))) (q (q (q (w 0xc240fb89350dde 0x2340338149060a 0x52452140298052 0x149c56a871d060a) (w 0x1c22014c029039a 0x2341a08029174a 0x312449f40678a4e 0x18145cf860283ef)) (q (w 0x22c1e281650e26 0x1a428483a1011e 0x5bc610879d03c2 0xc2438481cd06f2) (w 0x5342fc822115aa 0x17e20fdc029011a 0xabe13f814d1036 0x20041fa87410c25))) (q (q (w 0xfd421d831109b2 0x1b40478509055e 0x35420d80fd02ca 0x99c13f84950ae6) (w 0x734170825d1386 0xc243848ad501d2 0x19c0a685f90442 0x19e0fd8029011a)) (q (w 0x2e8416b878d02e9 0x7341bc8b4d00ce 0xa40a685f90e12 0x23040ba406783f6) (w 0x1c240fd80670e7e 0x17e411083090292 0xa60468029029a 0x19e302855b0c05)))))) (q (q (q (q (q (w 0x4fc088829d0bf9 0xe4418823b02d6 0x2474189886f0052 0x15042c8803901a2) (w 0x14240ef82bf0e7a 0x94414381e103b2 0x5bc4188173168e 0x296a046c0291892)) (q (w 0x163c29689e707fa 0x4fc0258b4481d3 0x1a741f584570292 0x3a42308add070e) (w 0xd62074c41b0742 0x10c02a40fd86c6 0xf041f5813f0242 0x77c0ec8313124a))) (q (q (w 0x7644e783bb0cee 0x25d4316405583c2 0x52402a8b290c86 0x200422b82bf0052) (w 0x77c0e9867701d2 0x76428483a10476 0x17e4128828703c2 0x5bc4188173168e)) (q (w 0x15cc20d80291892 0xa6a02ac495011a 0x114420d8573082a 0x9340d5823b0bb2) (w 0x31241a08cab12c2 0xa8c231864b02de 0x14241d0805512c2 0x20c40f081d902e6)))) (q (q (q (w 0x7642828c4902de 0x2cc422b405583c2 0xe84014891d011b 0x7840ec85090836) (w 0x14c4036868e81d3 0xe3407483df078a 0x14142b685090b22 0x232074c1e103b2)) (q (w 0x61c0038b4b0052 0x14241d081d303fa 0x94420d81e103b2 0x3a42bb84610b46) (w 0x7f40c385051892 0x78402a81d313e2 0x163202ac2dd03b2 0x1134089408d954e))) (q (q (w 0xf342a080cc81d3 0x16ac2fa80cd88c2 0x1dfc63585b902ea 0x115430483a1074e) (w 0x114c20d894b121a 0x180401485ff0596 0x40430b8b8d019e 0x44e2e885e7089a)) (q (w 0x5362fd80cf1459 0x5d43fd80cd044d 0xe8463589b50fb6 0x252c48684550c12) (w 0x1804089814d0bfe 0x11340808617171a 0x114c20d85d10bce 0x1e445d440cd8202))))) (q (q (q (q (w 0x7fc1918ab88227 0x1c0df87910e16 0x10241e6845d0d0e 0x163c4d8845f07a6) (w 0x44e0898aa4829b 0x6fc385832316e1 0xf4c20480070d0e 0x163c0b9854511be)) (q (w 0x130a0d5c45f08ba 0x24ac10b8509168a 0x14620e6c4cf0366 0x8cc55241df843a) (w 0x89e26d861083f7 0x9363c88ab903fd 0x232428489230a05 0x1c3212eca63099a))) (q (q (w 0xe40664287889a 0x1e3c0ff81450537 0x7840eb8a050f22 0x185c26d875103ba) (w 0x18441e6852d07e2 0xa762c78311089a 0x18342fe8295102d 0xa8e2e780390ba2)) (q (w 0x87460d42af83ce 0x93c15785f905bb 0x133c0ba887b1316 0xc442c78611053a) (w 0x5040a542af889a 0xaac5c7814b8292 0x28143c78a7485c3 0x2e44183431b8b1e)))) (q (q (q (w 0xe418d82e1045a 0x184426781750226 0x39c20a42e18b1e 0xa845028001065e) (w 0x28d4089803905c2 0xa742678175055e 0x11343088035017a 0x279c188830f0c2e)) (q (w 0x14b41f8898b10f6 0x163214ec58f079a 0x262c14380cf0e76 0x2b645ae42af8b1e) (w 0x62400388c311f6 0x163c4c58b7d01c2 0xb86157803908ba 0xc6e3be808900f9))) (q (q (w 0x52404b888310e9 0x11d40858109005a 0x2d420a831b02fe 0x11741708a35000a) (w 0xc44187844d0072 0x14b41f8887b13ce 0xabc14e858f079a 0x47401e8146812f)) (q (w 0x24c40a0403d8242 0x22544c58b8e823b 0x24da04bc58f012e 0x332170c881165e) (w 0x1134170817517f2 0x14b41f8898b0c2e 0x28d423782af053a 0x163c1e680970052))))))) (q (q (q (q (q (q (w 0x58c3c38b1a85c3 0x2a042828c748637 0x1f447881ff08ea 0xe4377831b143e) (w 0x57c372431b82de 0x284218dc0390636 0x1bbc18d81750392 0x2d420a82e10072)) (q (w 0xa451a8003000a 0x21ec4f3844d012e 0x163c1e6852d0a72 0x4da04bc2af053a) (w 0xb2c38342e1849e 0x29dc2c486ef0bd2 0x163c1708583057e 0x1b040dd824f050e))) (q (q (w 0x14b429c898b08ba 0x21ec04b82af079a 0x2c9444a42e18b1e 0x5c20a431b8292) (w 0x1462191c32b0906 0x3320c7c18f0332 0x11ec2468359887a 0xc8c3608937031e)) (q (w 0x93c17080390636 0x262c14e82af012e 0x163c1e689e710f6 0x5fc1ac4097889a) (w 0x1b042048483147e 0x93c04b858f0fee 0x28040d08036831f 0x15b420a403782fe)))) (q (q (q (w 0xd64360429d8a5a 0x2c120c7c18f0182 0xb41fd42af805a 0x2e5421e88350f7a) (w 0x14b400381750072 0x30421988d704a6 0xaba170c58f031e 0x293421e88350e62)) (q (w 0x5d4170840b0d82 0x163c06088d70866 0xabe0c78039012e 0x1cc40b48b9d0fed) (w 0x163c21e8835149a 0x1b040ba8039012e 0xe401b82af031e 0x3cc2294037831e))) (q (q (w 0x3ce138827701ea 0x3cc37b861d0539 0x174439985fb069a 0x120c0bb80170c02) (w 0xcac067803908f2 0x8ec127803708ba 0x1cca01bc44d0b1e 0x23cc0888601088a)) (q (w 0x11342c785370792 0x11e4241819d02ea 0x163c01b85370812 0x3ce66185fc806f) (w 0x4fc08040f59662 0x3074399418f8292 0x11e429785390912 0x2aec2c785370812))))) (q (q (q (q (w 0xa8c2fc42af8b1e 0x6243a583fd0ae6 0x10241e982550906 0xa0a12ac037055e) (w 0x320a151c483081e 0xa7423c42e18806 0xa8c13c82e1053b 0xabc04b854b0b1e)) (q (w 0xa8e2c782550a5a 0x33214ec58f0539 0x4fc0664323828a 0x1840448377011e) (w 0x185c57a877d00fa 0x4fa030c44d06be 0x17e40f880630b52 0xd430b844d00c2))) (q (q (w 0x100c170847b0912 0x235c0ba8313053a 0x2bc05a87f70182 0x28d4001800508de) (w 0xdc15782550546 0x196a01ac0970b1e 0x143c780d1028a 0x2a040f18303140a)) (q (w 0xc3430881e103ba 0xe42c7816f0936 0xc2444a40378bf2 0x30643a80618292) (w 0x1d4430841e3889a 0x113430041f180be 0x5d40d081e284ab 0x185c2268039006e)))) (q (q (q (w 0x95201bc035012e 0x6cc1f941e39486 0x13fc55c429d82ea 0x163c0f18b1500c2) (w 0x163c4918ab880c3 0x23e42d4810c8547 0x68c47d844d00c2 0xdc151829d033a)) (q (w 0xde53280350ada 0x163c1ba83690979 0xa8e59881e2833b 0x114a030c6cf00c1) (w 0x94c15580d1031e 0x106c1fe8537103a 0x2dc4113819d0aea 0x185c226858f02de))) (q (q (w 0x63e0308039012e 0x30c4155c0d10645 0xe404b86170006 0x28458a81e2855f) (w 0xc341578083005e 0x7540eb88c90c22 0x6dc0e881d30372 0x11340ba80390b1e)) (q (w 0x1040f082aa805f 0x131c25f80050f1e 0x63c0ba802f140a 0x185c01b80610072) (w 0xbe2c7844d012e 0x7ec01c831b126d 0x1134017854b12ee 0x14740ba402f812e)))))) (q (q (q (q (q (w 0x2814003882f036e 0xde119824f0fea 0x5140b382351165 0xb6c0ce878f0f22) (w 0x185c3a782270386 0xe406880290bf2 0xbc2c78b7d006e 0x69c2268097006a)) (q (w 0xc343f588b280c3 0x514464861102ce 0x6e40ea81d70242 0x1840b781d103a6) (w 0xa42fc8617034e 0x2df401b803901a2 0x25c01a802f0b1e 0x7841914037889a))) (q (q (w 0x131c25f878f0082 0x34401b8b71140a 0x25c30b844d0072 0xde017858f16fa) (w 0xb6a030c78f0241 0x7c40a240838412 0x344066811d02d6 0x2df403080970c2e)) (q (w 0x11340fd80830b1e 0x1860178029006e 0x5d40d9824d1409 0xdc03080e1114a) (w 0xbe226858f005e 0x133c0ba84971929 0xbc2c7825d0c22 0x94c29b4037889a)))) (q (q (q (w 0xc6c46d406187a6 0x1fdc19083fd004e 0x18400380370626 0x5d404b8a050386) (w 0x163c12e8611099e 0xde0178039089a 0x9c16d80650199 0x152c1fe84091272)) (q (w 0x5d430b8977146a 0x9741898611099e 0x3442c7844d005e 0x70401c8097000a) (w 0xb6c1914065806e 0x70401f80650052 0x14068878f0c2e 0x133c04b80370072))) (q (q (w 0x11342c7825d0c22 0xdfc12a4065805e 0xe842268a69050e 0xff420480270056) (w 0xc4c24c80390bf2 0x18442678175012e 0xd2c017844d04ba 0x42c78065098e)) (q (w 0x32543fb402b806e 0x25c18984990056 0x97430884cf02ea 0xae226802f0b1e) (w 0x152c24c87470ae9 0x87404b89770626 0x133c0ba802b0226 0x1134017825d0c22))))) (q (q (q (q (w 0xac10e8c1b0b1e 0x97430884cf02ea 0xae017844d0b1e 0x2c8c63581991605) (w 0xde0cc8282805f 0x102c01b8b390ebd 0x5bc2c7802f0fee 0xa0c07080c0805f)) (q (w 0x25c015802f089a 0x20e44a887480cb 0x2860a4803d0295 0x185c22682db10ea) (w 0x1f2a060c0290072 0xe406880c10592 0x5bc2c78b7d02f6 0xbe04b802b005e))) (q (q (w 0x192060c7bb0f95 0x102c3fb85750342 0xbc04b858f080a 0x472017c02f0506) (w 0xd2435040658b52 0x5ac08e80e88297 0x482074c0290c2e 0x85407a41678086)) (q (w 0x5ac2fa887481eb 0x28601480a1028e 0x18c0b581211435 0x17e202cc05d00b2) (w 0x7640e981fd05d2 0x16405082bf00aa 0x3040148617089a 0xbc0ba8b7d01a2)))) (q (q (q (w 0x163c04b840b0fee 0x80a02ac28301c2 0x332031c77d0362 0x15614180e100aa) (w 0x163c13c840b0a6d 0xd1c291880c8143 0x1c4c5cb84330d9e 0xd404b844d0a96)) (q (w 0x15401c81870142 0x2543f18c628183 0xff4084810b02d2 0x61c060852d000e) (w 0x25c06980cd0072 0xbc2c78b7d0052 0x21fa060c0550142 0x32ec2c640d38e76))) (q (q (w 0x1134374860701a6 0x33c0158035050e 0x148c5fe841481a7 0x152c5cb84330d9e) (w 0x113401c818701a6 0x1540508035012e 0x4740b3879c81a7 0x6c4090411d828e)) (q (w 0x8543ce81ff028a 0x4740b58acb00b2 0x4760148059030e 0x30c407485f500c9) (w 0x11340ba811d0326 0xa401580350c2e 0x3440608055005e 0x163c5be809701a6)))))))) (q (q (q (q (q (q (q (w 0x19639c88748057 0x30c40a281d903c2 0xa402c811d0326 0x344015889502ea) (w 0x185c22680c101a6 0x163c5be8035012e 0x219402a802f0052 0xc0a015c0550142)) (q (w 0xe410981fd03a6 0xc002807c805f 0x4cc09483bc80ab 0x25e143813680b3) (w 0x17ec050c55d0c09 0xae01a802b012e 0x229201ac0391629 0x13da04bc03901c2))) (q (q (w 0x1832060c1490286 0x163c13a40d38c9e 0x3440b5814681d3 0xe418d8b8e81a3) (w 0x1b7443e8272823b 0x8542dd40ad815a 0x29e452688cb026f 0x163c0ba844d023a)) (q (w 0x232c09b8174823b 0x5d42268a79149a 0x16ac068416b8b1e 0xd8c24d83691762) (w 0x247c215842f09a2 0x3462c785730ae2 0xc420284030039 0xc345ba857300fe)))) (q (q (q (w 0x12c1ad8bb1000e 0xe42c782b9089a 0x1e7c48f85728063 0x117c0c880d10062) (w 0x474127825302ea 0xac290816b0072 0x2c5463a40318c2e 0x5241d6889481a3)) (q (w 0x2d7c22680d103c6 0x5ac01c803108c2 0xac2908175023a 0x346056858c8063) (w 0x11343008a530e65 0xc40d381b708c2 0xc6015817508b2 0x4c003883518e9))) (q (q (w 0x33401c879d03fa 0x28bc1508253089a 0xc416782d509ee 0x275414d411d82ea) (w 0x118408e85090a0a 0xb540f08a2f0542 0xac0ba8031059e 0x117c14e829a823b)) (q (w 0xb3c16a8a2f023a 0xac0ba824f0062 0x105421980cc8063 0xc44298832f0a96) (w 0xd6c5bc83d3061a 0x1d3453f804b000e 0x6dc22f82b505aa 0xc4479844d0b1e))))) (q (q (q (q (w 0x15d208ec02b02ea 0xad41e287790fca 0x312424486fd09f6 0xc422681e30b1e) (w 0xac08e846102ea 0xe40388c6082d7 0x22d453788951662 0x152a0c7c8f30292)) (q (w 0x11dc298841507d2 0x46c5bc81fd07a6 0x213415a82d503b2 0x23cc015858f035e) (w 0x64401c8b8e8323 0x5d4018818f02d6 0xc6015811d08c2 0x10cc01784730ae9))) (q (q (w 0xbc54685fc805f 0xc40ba8287019a 0xbe01584610052 0xbc16c885b0f35) (w 0xa72017c175089a 0x84c017811d88be 0xbe014802b02ea 0x33422a8b75160d)) (q (w 0x113401780390c02 0x1b9401a402f82ea 0x1b6201ac14916ea 0xbc0a480350062) (w 0x20842f3402f82ea 0x63e5f1863c82d7 0x50a07ac20501e9 0x57402e8a0b0882)))) (q (q (q (w 0x13ec16580fa8323 0x64443a85e70bfe 0x3d4230879b13d2 0x13dc4f481908333) (w 0x118430b81991662 0xc4017803901ea 0x646226802b02ea 0x141436780cf01a1)) (q (w 0x74c0f081fd08e6 0x113423080f50322 0xac0ba8459050e 0x34601c802f0062) (w 0x34408e81cd026d 0x5d4226858f0072 0x205a068c02f0056 0x4762ff85d10512))) (q (q (w 0xbc01885fb0bfa 0x33c2e240d181a2 0x17f42da8732826f 0x13244af41918c02) (w 0x2a4c22a82050333 0x17f42ff81b990ee 0x78e44a844d0387 0x221430482e50c19)) (q (w 0x174439982c30eea 0x225406785fd0bfe 0x1c4060879a83e3 0x7f400381d503a6) (w 0x9440b380f511f6 0x117c0c486e700c6 0x38401c8617089a 0x78c1288b9680c7)))))) (q (q (q (q (q (w 0x3d6018802f01a2 0x16e20eac2150f59 0x3cc2ff86090422 0x11840e68b3103f7) (w 0x3440f1803900c6 0xac0ba8031005e 0x7f20e6c58f089a 0x73410a81d516c2)) (q (w 0x18c23081b304a2 0x5d401781e30072 0x6ce018802b01a2 0x3d400381d50399) (w 0x118401c81b31546 0xbc06881e300c6 0xbe01581750062 0x5ec63487c915c1))) (q (q (w 0x36c6094031805e 0x142c25785c880c7 0x1a2440240d18a12 0x33c143858c81eb) (w 0xc43aa858c8367 0xbc143821b0f5a 0x241a018c2a3019e 0x1aec0d9417b82f6)) (q (w 0xc416e81b388be 0x19c20e6c02b005e 0xc40e6802f043a 0xe444a84548063) (w 0x68428141cd8062 0x125c5c741d58a12 0xbc0188039112a 0x82644a8b8e83c7)))) (q (q (q (w 0x75426681e3192a 0xe401781cd0742 0x113404141cd8062 0xc60e680310072) (w 0x113401b851910e9 0x2254015803108c2 0x21d2041c02f012e 0x20c2078481091a)) (q (w 0x113404b8183112a 0xac0188461005e 0x118422c81908107 0x25e22680310056) (w 0x124423384030ae9 0x25c2fc81370307 0xc4230802f050e 0x1a04bc0830056))) (q (q (w 0x27a401188fb00c6 0x2cc427b88950436 0x1f7c0a8413782fe 0x105420d85ed019e) (w 0x6941e9806308e2 0x11344f48023000e 0x4dc04180cf050e 0xbc0bf88fb11f2)) (q (w 0x546015803108c2 0xada0c8c1690ed5 0x42c094852b0266 0x251420d83f7082a) (w 0x15419580210322 0x80447c815100fa 0x25c226858f11f6 0xc4230813702fe))))) (q (q (q (q (w 0x5a2094c02b005e 0x100c086810b00b2 0x86c2408bb7081e 0x25c09481a1033e) (w 0xc4230802f02fe 0x4dc5c740598056 0xac017803108c2 0x1f84399405980b2)) (q (w 0x4a60d380978c02 0x1184017818300b1 0x174202cc02b0062 0x33c10685fb10ce) (w 0x17e430488950bfe 0x16604180590072 0x225428c822f0b85 0x118402c81df0072))) (q (q (w 0x180401780310056 0x14642304031889a 0xc4015802f045a 0xac01789390366) (w 0x1cca017c0310052 0x113423086010952 0xae015802f08b2 0x113430087551725)) (q (w 0xc401483af005e 0x8c449b402b8056 0x99c18183050292 0xc140a4854311b6) (w 0x1c2463a402f84ce 0x1134017803902c6 0xac13383050292 0x1bdc25c8b92805f)))) (q (q (q (w 0xc61d78601171e 0x255c18281491281 0x1134018894b07fa 0x3b407440318056) (w 0x17f202cc249059a 0x164143808394be 0x1ba437b802b1666 0x1a22017c02f0062)) (q (w 0x13dc07940318122 0x3ce10280ed805e 0x2b2099c2651739 0x2b622c86bb08be) (w 0x41426b835f0061 0x1f9c47c81bd0212 0x11342c7826915e2 0x88c01581730c2e))) (q (q (w 0x4cc07440318072 0xc4099c53107a6 0xac2c780f30492 0x3a4132810a8063) (w 0x14c41fe840b07a6 0x3ce015858f0492 0x4de1fe840b0215 0x1632076c0f301d9)) (q (w 0x9a409b87f7015a 0x25407685430a8a 0x11342c782230062 0xe4067802b050e) (w 0x10140874031840a 0x102c0864095820a 0x9a4130853107fa 0x256015858f012a))))))) (q (q (q (q (q (q (w 0x11541d38a5f0b7d 0x11340c786f7015b 0x3b601784f7050e 0x1ba407682490265) (w 0x5a4102802b0b1e 0xb2076c02f0062 0x23e400181090862 0x98c0b88af101d2)) (q (w 0xbea079c26704d2 0x2b438385e90596 0x3b42a180f3031e 0xac143844d012a) (w 0x5a410284f7019e 0x2fa018c02f0062 0x2410040ad81b6 0x168443a4009801a))) (q (q (w 0x5c422680950012 0xc401c84f70056 0x7fa004c02f02d2 0x27a4003806d0252) (w 0x12bc03240bf88c2 0x5c4226814d07e6 0xe401784f70056 0xf4c4cc40658062)) (q (w 0x2fa076c02b0b1e 0xe4143844d00ca 0x19607680090062 0x7c0d380970329) (w 0x22409b81ff0402 0x14b413083fd0816 0xa1c22680650a5e 0xc401c802b02e2)))) (q (q (q (w 0x2462032c58f0012 0x7c00387ad0dee 0x14bc2968261026e 0xac226806508b2) (w 0x163c00480310072 0x17f2032c6e901da 0x2fe2f580978372 0x105404484770401)) (q (w 0xf4c03080db08c2 0xc422680bf01d2 0x99c13482630012 0x163c01c84530836) (w 0xbc27b802b00ca 0x7c0ca820080c3 0x1eb447c810b0112 0x114c20d80610356))) (q (q (w 0x24032854304d2 0xac0b880390062 0x26066802f09ee 0x70a018c03d0281) (w 0x97c12580310292 0xbc226824904c2 0xf630b802b0012 0x294c2c687550c0d)) (q (w 0x2e1a030ca0f08b2 0x1845c78039037a 0xadc15a8111034e 0x18042ff809705a6) (w 0xa1c22680cf0b1e 0xf40158009005e 0x17c5fa809480c3 0x255c29881470a8a))))) (q (q (q (q (w 0x3245988149007a 0x240178061112a 0x2e742c786170056 0x1840a488950192) (w 0x26015802f0012 0x252c0148c810411 0xbe015800907fa 0x320401788530411)) (q (w 0x163c01580090052 0xae2bc89f88013 0x287a017c8490405 0x18658a803d9666) (w 0x36451981bf005d 0xbe51e858b0312 0x26da032c7cf177d 0x18da044c3e70cee))) (q (q (w 0x1c945984095874a 0x87462040978292 0x3360df8238817f 0x3a62e882950c19) (w 0xc643c58a590f4d 0x2d4057810481db 0x1c45648a6f111a 0x2f1439280230f2e)) (q (w 0x31f457f40af8292 0x106c04386510c0a 0x35432f86030dc2 0x8c6098063021e) (w 0x13dc0618117000a 0x1d430081490e4a 0x1824349860c810f 0x5fc2cf89250c0a)))) (q (q (q (w 0x804590836f054e 0x43c052809d03fe 0x33c56480c3010e 0x1c9405784f70046) (w 0x1a057cbc50292 0x2d04038806d010e 0x30c39a8140810f 0x8c0528ac9022e)) (q (w 0x13dc0578087178a 0x21e0a48bc50e4a 0x402057c7d10c19 0x225205ac89505a2) (w 0x2d605a8149060e 0x14c15982610279 0x2c3a079c1190376 0x2252094ca571546))) (q (q (w 0xc1a05ac0b5043e 0x4ce10f87251426 0x21e05a8171010d 0x4ce0a4813309ed) (w 0xad400389c11571 0x23dc50a8223178a 0x79c3558b410af6 0x295c59e4137852e)) (q (w 0x53606782410492 0x129c39788430c09 0x1194094887f0c02 0x2bfa094c607019e) (w 0x4cc0438c2b026e 0x2a1c51386f682a3 0x45c003812902a2 0x53415a82b7034e)))))) (q (q (q (q (q (w 0x181c304871f157a 0x21c61588f5026e 0x4a605a81330192 0x1b5c4f283b9170d) (w 0xd120a8c2230222 0x50402f8247155e 0x88c0a8813d056e 0x2d40a480c90252)) (q (w 0x4cc61588f5026e 0xea426a4129810e 0x1740f288ab1196 0x4a45e28175035e) (w 0x30ac09b814911ea 0x1e92094c133010e 0x2b2402e81518186 0x5a66158bc502ea))) (q (q (w 0x91c55f83ed04d5 0x60e0648117018e 0x41c15886770281 0x7c4f28ad303fe) (w 0x3240c1800700e2 0x275c13540f381e6 0x3cc1118609029a 0x181c09481690192)) (q (w 0x30ac0a480b5026e 0x256a043c0870266 0x30fa079c071003e 0x25c42fc85b90352) (w 0x13a42ff806916d2 0x17f41788b690bf2 0xa43f4871b0bfe 0x15d2094c6070012)))) (q (q (q (w 0x24b2099c4890112 0x91456d413781c2 0x142a0a0cad50b16 0x1b54183414d8ece) (w 0x1a4430441698c1a 0x24143034183819e 0x69622c8810831f 0x26820d5c04706ed)) (q (w 0x1a6c36d839d008e 0xc00486be8367 0x2bf41b687da8373 0x736188882a8387) (w 0x75622f857708dd 0x241e6842d0825 0x78e440885c83bf 0xfe2104c3f30071))) (q (q (w 0x1b044464211883e 0x8ce0048800844f 0x27ca11ac1a318a5 0xa42ff423986ae) (w 0x9364ff85f88497 0x115a12ac0291129 0x1e4412425d883e 0x33c64685f884c3)) (q (w 0x1fa430c874084cb 0x9d63f4861884d7 0x4186833f137d 0xa1e0148b3084f3) (w 0x49630281250c0d 0x33c2c688fd11a9 0x9ae13a826b0bf2 0x215400c85e30509))))) (q (q (q (q (w 0x9ac03c818704c2 0x8ec092426b8002 0x180c4b088690c16 0x14741418187031a) (w 0x49400b8340824b 0x9d60c68340824b 0xa164cd8bc708c9 0xe42dc80e90cf5)) (q (w 0x9ac143824b0bf2 0x2b6c3044295824a 0x21a412085b90896 0xa6e0c382010916) (w 0x6bc14d80dd03d5 0xa5403c81871352 0x1932092c287024a 0xa0c06a80390916))) (q (q (w 0xca454c826b04c2 0x6341a08125031a 0x9041a1885083d7 0x2f1c23188691796) (w 0x1acc046426b8682 0x9842fc81eb04d6 0x232092c0cf024a 0x17e4359808d819e)) (q (w 0x954245845683d7 0x4940f586af0742 0x9ae329866c84c3 0x9ac61b85ab0989) (w 0x122c54c865d0a2a 0xa0c06a8261050a 0x7ac0c683290d5e 0x7ae092824b0bf2)))) (q (q (q (w 0x2b02130c279093d 0x27fc130899d0d66 0x7ac0c382f318d2 0x7ae067812500e6) (w 0x42c0ae87bd0ae5 0x296c34f4261821a 0x1cc1308437086a 0x44448125003e)) (q (w 0x7ac2d780dd04fe 0xee457b862a84c3 0x90400680731832 0x2f1c1a088311796) (w 0x7ac28e81250052 0x9060f5827504c2 0x7ac12081870681 0x2f5412a8a8883d7))) (q (q (w 0xd444054241830e 0x15cc1f8831284c3 0x166c492810b17a2 0x90401c80dd108e) (w 0x6c0c0818d0026 0x20ca006cbd5001a 0x267200dc0cf0482 0xa042e0426b8912)) (q (w 0x9d60c680010f92 0xe641d082551225 0x223c21d831106ba 0x63454c8275091e) (w 0x26745a683290002 0x63433f827c84f3 0x17e20c6c2791336 0x2a7c0678241191e))))))))) (q (q (q (q (q (q (q (q (w 0x9ac13a8603031a 0x9ae0088776831b 0x17e40c680670119 0x4a44cf42758482) (w 0x1eac4ef891f131e 0x113432080e5064e 0x1902094c00304ea 0x9d609483b1123e)) (q (w 0x180c2108a290bb9 0x106c2b985410e82 0x9543c58457019e 0x9d4120800d0bf2) (w 0x4a60c681290742 0x1904301800d121d 0x1a2c22b818d0836 0x49213ac18d0252))) (q (q (w 0x213c4a7402b8056 0x1eac217828304fe 0x180c092c64101ca 0x6342ad8b170056) (w 0x33c41982750252 0xae0c6812903ce 0x496094818d0249 0x63409280670035)) (q (w 0x3944ef401b8252 0xac039801b03d6 0x7404c839c8037 0x190407283270e92) (w 0x61c1008241089a 0x17e2015c12900f2 0x190200dc02b0036 0x6c12a800d0866)))) (q (q (q (w 0xedc4738396801b 0x1cc193844d0d62 0x3745208149003e 0x41c1f380928037) (w 0x76404f83b70196 0x10e2015c95b00ba 0x24f400e80cb063a 0xac0ba818113da)) (q (w 0x7c00d84f718f6 0xa40a4828700e6 0x16da00dc0dd001a 0x6c12a402b8002) (w 0x2fdc05b88648037 0x3262049c24f0f96 0x26a04cc00100ee 0x25ec027409b9956))) (q (q (w 0x1bc3f7835300ae 0x115427c8a9280af 0xee413540e590ee 0x6f42d98b70824b) (w 0x60627a85848253 0x14c20c6ca3b0c11 0x233a0f5c9950f72 0x220c18983350a3e)) (q (w 0x211418989630012 0x12240e1891f110e 0x15640f8860a8483 0x8fc0f14255852e) (w 0x1224219845f04aa 0x15643058241124e 0x11ea0f1c55f0c06 0x90424481e31222))))) (q (q (q (q (w 0x157c30185590c16 0x8840f841e384da 0x904493843303c6 0x1564305855f0c06) (w 0x140434241e3852e 0x7c61928969148a 0x183212ac59b0625 0x78e050855303c6)) (q (w 0xc3c21583cd1051 0xc9412a42758012 0x24043b98a9684ab 0x9145fb427996b6) (w 0x2b0c1758a9084fb 0x182c3b484a284ff 0xa062bc86070e1e 0x21ca142c2370e11))) (q (q (w 0x4a2143ca45064a 0x67c18441298af6 0xa6e2718a5e852b 0x2f4131834104b1) (w 0x249c41885730326 0x55e0ab8506817b 0x11f20c9c42905f9 0x966246817f043a)) (q (w 0x1a92131c1f30ebd 0x24ca14ec0170022 0x15ec3f342a38af6 0x13442a42ab837a) (w 0x13433c42af873e 0x2fca15ac3310ee2 0x62413742c98912 0x2c2c1ce42cd830e)))) (q (q (q (w 0x11e2167c50b0402 0xb763ed84890716 0x3b2170c1a11345 0xb0c45e40ed861e) (w 0xbae0c4834085d3 0x182a178ca990c15 0x15e430542f39002 0xc3e11889ce85fb)) (q (w 0x182a119c2330c15 0x6e4305431b932e 0xc76125863e8373 0x17e2190c88d0bf1) (w 0x163c5264323817e 0x181c3708c8c867f 0x93c56185f90012 0x1442eb424f8292))) (q (q (w 0x2d605a8b1480a3 0xd0e184833f0dd9 0xd0c1a3c0871661 0x93e0a48249049e) (w 0xd1c184881310e1 0x22521a1c0b50292 0xd463843478072 0xe41a3810105a2)) (q (w 0x2c52127c24f0686 0xe46564343994e 0x22521a3c039112a 0x2ee43134359995a) (w 0xc243128221060a 0x180c2af81490052 0x189c111875c86c7 0x186c2de82c30eea)))))) (q (q (q (q (q (w 0x157c1278625188a 0xd8c18e81590c06 0x2cc218ec009068e 0x162c56a8245178a) (w 0x241b1831d00ce 0x9145e2431d868e 0x27721b1c58b15aa 0x8ec1288837159a)) (q (w 0x2f1464380290bfe 0x17f41b18461107e 0x241a3824f0b1e 0xd8e0148b3106b2) (w 0x18404b803502e9 0xd61a38b31143e 0x181c2fe8be50c11 0xd418e824f0446))) (q (q (w 0xc7462a4375868e 0x14fa18ec607019e 0x8ec43d852f0bea 0x11841f981a7106e) (w 0x17f418e875d1646 0x93c2c783630bfe 0x5241a380350dfe 0x282401c403586ea)) (q (w 0x17f40a9818c849f 0x54e2e885ff0b72 0x2e4a0c6c4e10c11 0x33c453431d819e) (w 0x1d340db82a2868f 0x1ff20dbc58f02e6 0x91430542a380da 0x926124860a848b)))) (q (q (q (w 0x182a1b1c5430c15 0x14cc30543758a62 0xe1e2bb860a86f3 0x15221c5c45f0c15) (w 0x1b0430543978a1e 0xea62878464874b 0x182a1d7c5210c15 0x149430543bb8a56)) (q (w 0x95e2878256877b 0x182a1e0c50f07b1 0xf4430543cd879a 0xf6628783da87a3) (w 0x15f21e9c3d30c15 0x150430543db8a1e 0x94e129860a87d7 0x182a128c2510c15))) (q (q (w 0x143c32343f18dd6 0xfde287846287eb 0x182a1fcc7ff0c15 0x143c46643fb90a6) (w 0x100e443860a87fb 0x182a202c50f1205 0x252c30544099116 0x103e4f3860a8817)) (q (w 0x26ea075c50f01d5 0x2f1c30544398a1e 0x10f64b9860a8877 0x11aa220c9070c15) (w 0x217c30544458a1e 0x115e51a860a8897 0x182a22ec9d90c15 0x1c34305445f97de))))) (q (q (q (q (w 0x11962f2860a88c7 0x1d02235c50f0cb9 0x2cdc30544798a1e 0x122e48b860a88fb) (w 0x327a247c50f134d 0x143c63f44918a1e 0x128e28789e08933 0x1702253c50f0be5)) (q (w 0x143c28944a98a1e 0x11be237860a896f 0x182a096c50f0259 0x32dc305400b8016) (w 0x12f62c4860a8973 0x2eca25fc8910c15 0x143c29444c38a1e 0x133e3df860a898b))) (q (q (w 0xf52268c50f1265 0x143c5cc43d58a1e 0x13d64a6860a89e3 0x182a27cca9b0c15) (w 0x255c305423f847e 0x13fe3f8860a89f7 0x182a211c50f0845 0x143c4cf44ab8956)) (q (w 0x141628785988a07 0x182a283c6a70c15 0x16430545139312 0x26004860a80b3) (w 0x182a28ac71b0c15 0x9f4305417b82f6 0x7560ea860a84fb 0x182a0f5c1eb0c15)))) (q (q (q (w 0x143c05e4227844e 0x77e0ef860a817b 0x182a120c2410c15 0x24c305427584ea) (w 0x9e628782788127 0x182a0a0c1410c15 0x143c0db4035806a 0x8840fb8708836f)) (q (w 0xcbc5fe833283ef 0x139c31a4333882a 0x4b42c6450f8c5e 0x9e60c482788a3b) (w 0x12462488639024d 0x18e40d384c9156d 0x49a248c4b30922 0x12cc248863904b6))) (q (q (w 0x1246259860684b7 0x9e60c4813504f1 0xb2652a81f30591 0xf6a131c26308f5) (w 0x33c572447b8966 0x96c1d48967025a 0x12cc23d84d70376 0x1f145b5451f83ae)) (q (w 0x12244dc88b9017a 0x13a42fc40bd9006 0x99455b84988a43 0x200c54080bd0a42) (w 0x136426b830d0a3e 0x1324000847b0376 0x12cc1d481d7034e 0x147205ec49104b6))))))) (q (q (q (q (q (q (w 0x71c15682790592 0x72426b825b0752 0x9960eb84b3017a 0x4c429d861f0ad1) (w 0x4b4248826509ce 0x121415682790592 0x96c1d481c704c6 0x12cc05e81c909ae)) (q (w 0x98c27e830303ae 0x135c12d83a9038e 0x12cc05e81c9054e 0x2bba05ec0cf03ae) (w 0x5045408487048a 0xbf40e281c90aca 0x9160eb84b309ae 0x161c1398ab70db9))) (q (q (w 0x12cc0d384c90bde 0x91605e8245019e 0x96e27f84610a0d 0x71405f84ff1501) (w 0x135c12284d906da 0x12cc05e82fd03ae 0x2cfc27e857084c7 0x7240008263032a)) (q (w 0x2fc540825b06c6 0x13641b682fd038a 0x2f40eb84d7048a 0x195c2c640bd8966) (w 0x4d45458245819e 0x209c19882ad03f2 0xbf40e3839b061a 0x227c1d8897b0392)))) (q (q (q (w 0x13642c7831106ce 0x98e25980bd03ae 0xbf423582810c05 0xea413182870592) (w 0x25ec0e481c705fa 0x12cc2c784d90762 0x75c26b80bd03ae 0x4840a140bd8966)) (q (w 0x58c37f41c79416 0x98e264858083af 0x596556866702c9 0x2ac2132c103013d) (w 0xb6a139cb35075a 0x524184427983b2 0xa1e310858c8503 0x1362153c38b0251))) (q (q (w 0x292c4e78b0b1356 0xab603a82010772 0xfca1b3c1b117cd 0x278a1d6c16f035e) (w 0x2cc2235c6030742 0x93c4ff406180c2 0x174053447b8072 0x33c44c44878452)) (q (w 0x12662718b0c8923 0x1a259c2230385 0x279405184d980a6 0x114228ec22309fb) (w 0xdee1e5843f06f6 0xb2010c0210209 0x324596813f1082 0x6c601f81b102ea))))) (q (q (q (q (w 0x9ea28fc2210fb5 0x25bc5984523819e 0x149e276893a8a4b 0x2bcc1e6889f03f5) (w 0x1c023840d0a4e 0x16e40ac80cf0bf2 0x236430280290bfe 0x148c00880b716d2)) (q (w 0x2da42fc860509da 0x2cec2fe4527816e 0x49c2888af30f9a 0xa42ff85b90416) (w 0x14841ec87cc8a23 0x17e405b80690a22 0x249c1e383fc8a23 0x271c0ab860d064a))) (q (q (w 0x1c02386db0b72 0x144420085f90bfe 0x2da4293801111b2 0x7ea0abc029016e) (w 0x10040ab8af30956 0x17fc0ac85270a22 0x236400385b90052 0x55e05b801116d2)) (q (w 0x180c30686f30421 0x27d41eb83e30ae6 0x12ae05b83c901aa 0x308a288c4650b19) (w 0x3a40c945278a9a 0x33c30485730c1a 0xa444a89c70bfe 0xf341f1852701c2)))) (q (q (q (w 0xe720c9c4ab0802 0x103422681571032 0x12ac0708029112a 0x55c1dc862882af) (w 0x1904003840d089a 0x64c05b84ab0802 0x3b4351889e8327 0xedc31440ed889a)) (q (w 0xf042678153089a 0x384014804d0096 0x1904003819301da 0x12ac20680b70802) (w 0x1bc1db8398809b 0x64c026815701db 0x1004320840d000e 0x4fa026c0b70956))) (q (q (w 0x183a0a9c0410096 0x286c50f415782ba 0x64e1e3839882bb 0xe7617886210a21) (w 0x64c188835d002e 0x3bc00c80110002 0x13405b83d907ae 0x8443064193819e)) (q (w 0x5760a4815c8423 0x1de4240846109e9 0x26a45f4821d0a02 0xe7c1cc803915a6) (w 0x6400b800106ba 0x33c18b43c78022 0x9ae40c826a862f 0x2b4c10282211985)))))) (q (q (q (q (q (w 0xa7409085fd02ba 0xbc43108605062e 0x40408193078e 0x1340778019002e) (w 0xf9418883d9153a 0x4920aec0b707ae 0xd72092c01708f6 0x4067839f073a)) (q (w 0xf640088019002e 0x57409283d70622 0x13405b80ef0102 0x2f1420582108033) (w 0x2f1420586b90072 0x57400c803915a6 0x180c04089f507b2 0x2dc1e480d501de))) (q (q (w 0x2061198019809a 0x1340738b1504d5 0x49600c844d016e 0xe520aec15f027d) (w 0x113400383571032 0x10c01d815c8327 0x287c0038357073e 0x49406f81931662)) (q (w 0xff41f083e5016e 0x1134200840d0102 0x2dc541403b8032 0xd2c21f40818032) (w 0x39c008839f024b 0x103402680b70102 0x25b41e48019089a 0x64206844d0076)))) (q (q (q (w 0x17ec53686048023 0x33c0088657009a 0x17dc3e982548077 0x103420081b3139a) (w 0x4943d04081889a 0xafc15d41258792 0xef41dd86bd0eea 0x1142fc8a47041e)) (q (w 0x494034804316d2 0xedc30480810002 0x13405b83cd0f16 0x10040d980110c0e) (w 0x64226803b081a 0x2bfc0f88be68103 0x5c5238b69055e 0xea44b58a45144a))) (q (q (w 0x13405b803b0102 0x642068401089a 0x54c27b40118022 0x32cc18940178292) (w 0x1bc07683530082 0x3ec2ff4019876e 0x2740cd8b268077 0xfc0af821f11f6)) (q (w 0x10439281b08083 0xa443089f70092 0x1dc008815f0002 0x101c216869e8083) (w 0x1dc020804d889a 0x4422684108083 0x17ec3b285fc8103 0x18ca05bca8b0c0a))))) (q (q (q (q (w 0x3b631186630932 0x15d431b86c90c75 0x11b413b8485047a 0x2a2c07685fb02f2) (w 0x27e407740ed8052 0xde207dc0290002 0x3b4092c38708c2 0x152c16880290f6e)) (q (w 0x67c30a810f0196 0x5d418487b1045a 0x3ec59987dd05b2 0x57c06a8081062a) (w 0x39c06780410bf2 0x4077801110c2 0x2dc0f540818052 0x1e5416886db0d86))) (q (q (w 0x57c014813d02ba 0x16c1a980cf0bf2 0x3b4021804c81db 0x3e421980ff0d12) (w 0x440208081080e 0x407380ef01aa 0x239401840418052 0x27c04e836b0456)) (q (w 0x464021805b16ea 0x106c2e584508087 0x10e344815f0086 0x1c9417080b70bf1) (w 0x33c00580290612 0xb640ba82d102ba 0x16c0af813d05ae 0x3e407f80430d12)))) (q (q (q (w 0x39c07780d50f8a 0x10e02080290002 0x31dc53483810c01 0x3b614a810e8103) (w 0x4073815f0529 0xf0400540fb8052 0x39c07d83aa82a7 0x57c08780290002)) (q (w 0x10c014800101ce 0x2de20280b681f7 0x2aa20aec15f0f81 0x30bc0a141938052) (w 0x2dc189419f80b6 0x7b40d38193033e 0x2de0af80d50052 0xc7c1c088ad03dd))) (q (q (w 0x172c1898349062a 0x2c0a1805b0786 0xe463b8a69016e 0x86413f85f900fe) (w 0x5740ba87430342 0x57c0778301040a 0x32407b80430082 0x407380fb0196)) (q (w 0x83c3c9405b8052 0xa42fd80b78c0a 0x124a06ac5f914d2 0xf0c4aa80d5063e) (w 0xd2c1bf860081ab 0x31dc03f81c5009e 0x5762e585f914d2 0x12bc34c83150101)))))))) (q (q (q (q (q (q (w 0x5741aa804f06ee 0xf0c03f85f91076 0xc4c2fd80b70b96 0xa42fc8a6901aa) (w 0x1c94168895505b2 0x10c020815f01de 0x407380cb01ee 0x4e409d89550052)) (q (w 0x255459a80fb00b6 0xa400080e700b6 0x255409780ec8083 0x10c02087dd02be) (w 0x106014800101ce 0x1b4a021c4970d9d 0x10402dc3ab02be 0x106014800101ce))) (q (q (w 0x4f203fc31102a5 0x78c52f40818192 0x35626e8126816f 0x3b6067886b0c05) (w 0x17e429084ed184d 0x17444f1860281f7 0x4e611b8304825f 0x4e4384816d0c11)) (q (w 0x245209cc5fd046e 0x2af42bf84530a72 0x4ee05a857b050a 0x87c42d816514f5) (w 0x4ee09d8237175e 0x8dc05a870910b1 0x2d62fe81390276 0x29ea09cc0871651)))) (q (q (q (w 0x4941ba413b9856 0x21840088714824b 0x8020aec91f02a7 0x103c2044165843a) (w 0x54c33b86da82db 0x6c647b8bfe8327 0xe2c470836d11fd 0x12401f8c848367)) (q (w 0x7161698bdc807f 0x78e17e857b0751 0x12fa0b2c17f02c9 0x2422741eb94a2) (w 0x7be21d86d683db 0x6e20f8cbb50665 0x6e61e984190632 0x2eb2107c3cf12f9))) (q (q (w 0xc4a108c44707c2 0x15cc24a89f507a2 0x8661b189c309f6 0x1f2116cb2f1129) (w 0x804569824f0a4a 0x434055803911f6 0x15d40d181a1021e 0x5bc00487b107e2)) (q (w 0x29203ec22d0292 0x86c0118075076e 0xe40a481ed012e 0x1f6116807d086a) (w 0x9ea04bc0cf050d 0x68e00480cf0d6a 0x162c3018a850a21 0x15c40d18981075e))))) (q (q (q (q (w 0x24067821d0342 0x5fc41184668347 0x19c5918ac0845b 0x2406781ed045a) (w 0xda45c141a38346 0x1d41db882d124a 0xe2116c437086a 0xc2c3c141a38346)) (q (w 0x1db40fd816f02e2 0x15d40cd817d045a 0x5bc59082011752 0x68c22f81ed00fa) (w 0x1f442c417d8072 0xe3405f8009049e 0x5f601c81ed02fa 0x6840cdc9410ae9))) (q (q (w 0x49a0bec07d02fa 0x259420e41a38e42 0x1f442c816f02e2 0x2162116c3031272) (w 0x24e403e822d0456 0x33c29a858c8457 0x242c7816c845b 0x8de03e894082db)) (q (w 0xa7c10688770de1 0x306c2fc85cf08a6 0x15d41f881a10882 0x1f40b7800918d6) (w 0x1632106c23702fa 0xb0c2af82fb0302 0x1bc421085d70ba6 0x9ae00484530c06)))) (q (q (q (w 0x9ac32289510c6d 0x9ae2b9853918d6 0x17e213bc009159d 0x137c27185dd054e) (w 0x1d842ef858d0bc2 0x9dc2e985e10abe 0x2430185730a72 0x834067826b18d6)) (q (w 0x1f40be822b046e 0x19ac59e866e80fb 0x836004894682fb 0x8ae00480cf13a5) (w 0x5d45d483910225 0x2427a884b0b66 0x6c62bd81b08227 0x8de06784eb103d))) (q (q (w 0x2f5a135c21709a5 0xedc4c142438486 0x9ee50187a084ef 0x11741c5804b125d) (w 0x65c054404b8382 0x2a606786d105f2 0x65e33484ef0641 0x164213fc0cf0ead)) (q (w 0xf4c056428587b6 0x7a606781e8815b 0xbda143c0cf05f5 0x33c17c4295819e) (w 0x9c60678270853b 0x21fa14fc0cf0fa1 0x33c3c042bb819e 0xb5e067888485a3)))))) (q (q (q (q (q (w 0x1a4a170c0cf116d 0x33c64642f1819e 0xbe60678c8e85ef 0x24ea17dc0cf18b9) (w 0x33c0574301819e 0x33e067817c815f 0x13d20bec1ef099d 0x1402040098012)) (q (w 0x24e17e80928083 0x44a0f7c5510ad5 0x139c25241138b1e 0x34606884608607) (w 0x1fb218bc6f715fd 0x2daa190c1530a06 0x12442fd43338caa 0xbde17b86068693))) (q (q (w 0x49a174c2e90c19 0x20e44fa435589de 0xfda1aec40b07f6 0x6fc5ac80770e46) (w 0xdb60c485da86d3 0xde62b9838f1655 0x1d44ff437f924a 0x1be409343818312)) (q (w 0xe3e2758126871b 0x49a1cac727024d 0x1c44ff439d88f2 0x225437f8b1480e3) (w 0x5321d5c0f10292 0x1f6c3b4860d051e 0xa41dc82310bf6 0x2c5430086090c0a)))) (q (q (q (w 0x3c42c3889501f6 0x17e427684e309de 0x16c58a40fb8756 0x138c18585f880b7) (w 0x287c58a805b0c12 0x1164408838a80b7 0xa3e02d8b30829b 0x1a1d5c38b08ad)) (q (w 0xebe58e83b90ea6 0x37c30181a50905 0x7c0c585fb003a 0x3ec028801b0652) (w 0x17e404385fd1396 0x76147860909c6 0x53426088eb09b5 0xc9439186030bf6))) (q (q (w 0x1c11c81bf06ae 0x17e404385fd003a 0x1a0c1d7860909c6 0x761478971051e) (w 0x88c028c7ad000d 0x17e414784e10c12 0x27a400e860109de 0x13842fc86090446)) (q (w 0xa3c00e860109de 0x3ee20f837a803b 0x17ea087c925021d 0x11dc0fe41a5961a) (w 0x52427e4239898e 0x2cc456684f7112a 0x6fc47c8108875f 0x10b40658149098e))))) (q (q (q (w 0x8e21ddc4f7112a 0xf3c20a84711736 0xb0211cc42d01b6 0x37c02843bd885a) (w 0x5241dd8239077a 0x2cc444a84f70446 0x1d41bd860080a3 0x13e420f829f02ca)) (q (w 0x1440bf848d0c06 0x2834065810f0c1a 0x2cc410e84f70046 0x1832028c149112a) (w 0x2834065810f0396 0x225410e84f70046 0x1d430084eb0292 0x14602886051662))) (w 0x183405283a10e59 0x13dc50680cb021e 0x52444a8b310046 0x1cb843a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,1017936123883069554),(5,121510464962674),(6,136903090692231),(8,14161666199),(11,8117481728719608438817),(12,64080706283422559432220811),(13,113811735502881),(14,71032915298026198018154529),(16,6235720156976914792583),(19,72845750544066088493457553),(20,1581239),(21,8634008573885799587975),(23,71032915230467257751773318),(24,66497856892333821558685842),(26,1121524965041913889),(27,100617193595030),(28,14966702233),(29,1116998272918454304),(30,869294244153655329),(31,56825823015510043947835531),(32,106113409409163),(33,1121528812796190873),(37,8855495628299160346738),(38,8006855315719552426126),(40,41543263510889302298188743253186175009),(42,113259563843727),(43,8191291231262745960587),(44,73752703113646798684782706),(45,106112536666145),(48,12147884065),(49,7932807100959110078600),(50,824258249356419210),(51,15436791927),(53,69521425977624183921295560),(56,1085463728604979335),(62,136904164319346),(63,8154429270511809306770),(64,56826191963904516446953612),(65,12483215470),(67,102816082436129),(68,1085495068377948360),(69,114910240563337),(70,15436005423),(72,71334740848004539675189385),(73,1017931176080760946),(74,1080966170586767418),(75,126458199982190),(76,8486434621845811880075),(77,569517707998417786829486104726),(80,15436013623),(84,282269976215510471314017435680),(86,64986330538815023928729714),(87,16643940462),(90,136902151102522),(91,132498533605431),(94,16846266539),(95,1121528812326477993),(96,8117432186925086769185),(99,8117409665079062012051),(102,594282250333222840224126910603),(103,1117024664687673462),(104,72846267156486791007436975),(105,136352328237113),(106,7919771755),(107,4243142982560129671193),(113,8191327264458348617875),(114,62126769528864),(116,136349642924089),(117,1121514518608420979),(118,14362198071),(121,435807790716356108556700885127),(122,64987289796530653948436616),(125,544998784280223823),(126,128656887890123),(128,10470228001),(135,9187397371002539376776),(137,8670987650767372279922),(138,9187564043226314358990),(142,105563317297207),(143,72845455256526777952116878),(146,1099004767009914994),(147,966766),(148,1080993118353318063),(149,13825335343),(150,136351656632435),(151,117657945374752),(152,1117021364273741935),(153,1121528813870358728),(154,7932924208295196278922),(155,70428452388232082201436313),(156,102816081780769),(157,75564763618942592486801565),(160,1085494516071653490),(165,39216931939441972540383522010923368584),(166,8671010170957820551223),(167,105563586428961),(168,56826413324833400894414988),(169,127008090284239),(170,105563317993505),(171,66496713050082214595928203),(174,1121523315238363340),(178,1085494515534733454),(179,102264984453263),(180,1116998822272434291),(181,10469466162),(182,1099002568859394162),(189,842273747377660018),(190,842273747042017394),(192,62129856544817),(193,16107094119),(194,111612913737874),(198,16107036751),(199,8633432043305447055374),(200,475423382503541968087664427144),(201,1040453024387555530),(203,8855279426377773604943),(204,113261509714001),(205,16712007712),(206,1058470172212961421),(207,507612241893141447603477659787),(209,15435939927),(210,100063276548155),(213,71334740861516985543000203),(216,71031328720404924974973062),(217,72544220187038820416839794),(219,71032620060046279755276403),(220,69521425950594335457304690),(225,1121528813870227632),(226,9224214309501433757843),(227,66497856892333821558620298),(229,596751481319785718662451355681),(230,75264524660122166715080909),(234,1058472916428152946),(235,106114617385105),(239,968391028141899890),(241,16846184635),(244,495422350444281894),(245,56523739202121217682391154),(246,14966964338),(247,66528238821432),(248,4888630233699208426626881424638086),(251,1121528813870129327),(253,1080969476168613920),(260,69521462695449952620183705),(262,122603667603488),(263,64987621918987124745617555),(264,999920627741196438),(268,616566985572962897665128308850),(275,71031291772857637833588850),(277,1117015315349127278),(278,1080990366889328698),(281,15772344434),(282,128102769434758),(283,6912925775),(287,136904768397426),(288,9187564043225575850098),(289,837770147146129523),(290,15705358454),(292,102816485367922),(293,1499200),(294,1085458779393343534),(295,1004420374916636815),(296,100617327632498),(297,102816350888050),(298,69823657405504043890573454),(299,819754100241612915),(300,8892371099300633370793),(301,9187564044872695849074),(302,66526292607008),(304,619041052373453176065584644234),(305,15905751100),(306,537328847096122236276697055372),(309,9187564032779745616045),(311,1035949972367917177),(312,531455546046693414),(313,869297543158374545),(314,9187514494833447780466),(315,8670969630322890776715),(316,864795044787683505),(317,579425762042963469947297185930),(318,75566202618106577855594610),(319,7718396007),(320,12953452577),(322,128657760141427),(323,35738154827808),(326,1035928531555983534),(327,9664585761),(330,35738154893360),(332,2393609092689340831520927024373787),(333,64878769823791),(334,35738154893344),(335,8121114734),(337,61057211016662830317445259),(338,127005875372078),(339,8855495628299160641650),(341,1103511113872875695),(342,596757828733772546724802691217),(343,8634076139426088837262),(346,4746653366775841281560113031790726),(349,7919722575),(352,7969952794534623781014),(355,8670969627573977735313),(356,75264524655623515695079595),(358,999899734335611001),(359,596754201993319784273983955086),(360,8892393607393635139616),(363,66524816048153),(366,75264524642109966758838415),(367,35737819283481),(368,7718420567),(369,9187437903399454187670),(370,9187564043215508561952),(371,544971292731113504),(372,118755309396027),(373,1121523313359118511),(374,1040455771018895529),(375,463901001343385614),(376,8121098343),(377,15772401778),(379,15704440879),(380,16107094063),(381,7919771695),(382,16845856882),(383,71032878404550149321121931),(384,7718420583),(385,486447590205415498),(389,106114617417881),(391,1085497266461483153),(395,136355549888694),(397,842266599142613106),(398,16107094095),(400,8523364149783218503795),(401,1121528812326428718),(406,1117024664621293736),(409,9187523502031762809013),(411,69521130730605173787492486),(412,131957033328807),(415,1004408832326492333),(416,136901748514982),(417,869282699550064673),(418,8154379702874804502676),(419,7919771727),(420,12214755438),(423,16107036719),(426,7919493167),(428,1245217),(430,9224493550822017638514),(432,752167662586880050),(433,136905640812658),(435,932341891634405515),(436,75566534627974706833219699),(438,9187564043223428407471),(441,8228090126223656927371),(442,1126034061355532402),(444,1121523315305447605),(446,58829241442374),(447,1121523314499952793),(448,8892371088853662294161),(449,495454788185014286),(450,96768432914478),(451,16846250098),(452,74962293151167066548863143),(453,129208120270962),(454,16107815030),(455,7919689807),(458,15436726390),(459,134704402956403),(462,126458199433326),(466,842271545871089778),(468,15705333875),(469,619041052557934117155933143154),(470,8486344547104082747565),(471,7674710322560397099041),(474,1121528814205788361),(475,116562259992721),(480,116562393710707),(482,117112015798416),(486,118211795902578),(488,117112149532786),(489,118211661160562),(490,569519521424211857348624973939),(494,119310367219799),(501,136905641074802),(503,72844680538322124993282214),(505,8486322025807343861928),(506,1116998268691046464),(507,15436898419),(508,8670811988389457387634),(510,8191327264458281631859),(513,9187564043225643262066),(514,8523395679932774948979),(517,136903694655602),(529,136904768389235),(530,224306345377817),(531,9261387053816064991401),(540,134705007009907),(542,846779546565165170),(544,102816619479154),(546,136904701190259),(548,1810588),(549,1121511768487010418),(558,1058472919582457970),(561,13825359983),(562,16107061359),(563,1121523314097250473),(564,616567892008640794358029500486),(565,117661770186777),(567,1126024162059640946),(572,126458199466099),(573,8892335063903792996497),(574,1017936124017287282),(579,72845455256526777952116872),(581,1058472919582482546),(583,74962256293718162583183475),(584,7718420535),(593,837770147750289523),(595,999917324373909619),(596,968387729405567091),(601,9187564043224904753297),(602,71637525718743957326094478),(603,569519521387291314064309928051),(604,8523364138790316728434),(606,6936818041062914310258),(607,6936818041063652671602),(609,75264487744115471537471603),(610,136905372278899),(616,75564800543959236167942259),(617,9187564032779745624237),(618,8855504637145870639246),(620,707145415577936006),(632,134704335847539),(633,544998784414638168),(635,12886179873),(639,1121528813870030962),(641,119311172780147),(642,134704335569011),(643,1121520564311597170),(647,1053955574985515066),(649,9224493557421100908658),(650,118209782112370),(651,118210050842771),(652,1085496168560328873),(653,3947959051882494025745),(654,4888575750432803563758522981294222),(655,9187564043225106227375),(656,11677851755),(657,15436791918),(658,7637816817918155997217),(670,8560329705974532038743),(689,132503030833168),(690,1085468127255666827),(695,117659959230487),(709,127005875388591),(713,224853617901608),(714,3318049),(715,1040449725315334286),(722,75264524660127114718732441),(723,132504104607790),(726,549710062648836114465542234251),(728,121510599155912),(737,9664323616),(739,797195961876471822),(740,8597218666330316988586),(742,131956831338555),(760,1053928081825734717),(762,1121528812594897041),(792,132504104697902),(811,15705358447),(816,16644751470),(818,94012271190066),(825,16644243545),(826,131956832059503),(827,14832836817),(828,8634076139426289926282),(830,1117010367815032890),(832,15704121370),(836,119311441690777),(838,16107307089),(842,8191291231256705695831),(843,8117432186374928293921),(846,119311240405195),(852,117657945956491),(853,129204092354606),(854,12952387617),(856,8191322754810400415879),(858,131957100691567),(859,136351656632407),(866,71636972158769917806723212),(867,8191349782456284356758),(869,131957100380219),(870,1044962122311065775),(873,132504104542368),(875,102814874558598),(879,9224489053819258683506),(884,136905573982361),(889,16644751479),(890,16643973175),(892,16107815023),(893,8892371075658583056529),(894,1121528813870252205),(895,106114617442449),(896,9187564045425672847533),(897,842269349062525062),(898,7084342435913606955041),(900,132504104698031),(904,1085494517078286505),(907,1085495066498539680),(908,103916131229862),(911,16108044399),(913,1040432130981970062),(914,106114617516192),(915,15436726383),(916,16711876716),(917,15705161839),(923,999917329071677587),(925,16644882551),(930,66498779238544706291048588),(932,72543740508641409404895374),(934,1126029113016426669),(937,8523395675534191108231),(938,15772074103),(940,517946946456313882),(941,6494024117452704669832),(943,1085496168627437740),(945,7248240669),(948,16643956851),(951,66528171483165),(952,69521425946094037854437510),(956,98967926169768),(957,4464643553821163216951),(958,8633913992245169733770),(962,1085473625552003228),(964,4464643554371321651225),(965,132505379938511),(969,463901001410535438),(970,517507299247044817684809220232),(972,1085462629361762350),(973,13825605664),(974,103915594293390),(977,968390482010407111),(978,56826413324833400558870668),(980,66801158213357756927279240),(983,4726370957172189611122971573862534),(986,4482848325663525781442146834940040),(993,136904768684092),(995,8117288054694178029595),(998,15503081578),(999,100617461899411),(1002,62871780292669494613074056),(1003,73752592532275843088703636),(1004,96768768565387),(1005,1121528813870252208),(1014,1040449725517127830),(1017,4462667441652123926058495919726737),(1025,1085494518957400233),(1027,106114214789265),(1031,9224435015573210218635),(1032,517967839056322615),(1033,106115422724249),(1034,5903647236803349586055),(1036,1712160),(1050,842269349196734603),(1053,136904701575337),(1054,1121523315976364201),(1057,1040455772629491847),(1058,1121530463808970968),(1066,8634076139426088599690),(1067,136905573965977),(1068,16107307040),(1073,1121528814205984976),(1078,7181320271),(1079,132505983885488),(1082,16107814944),(1083,35738087718944),(1084,47834259185689),(1088,1085496168560468137),(1094,1058448728716075162),(1095,127005875183751),(1097,869290946088632353),(1098,12886147105),(1099,8523395679382683172999),(1101,63227757551645),(1102,1121528812057993369),(1103,8892330559207405863110),(1104,8892389092256384262289),(1105,9224453029973129404618),(1108,792727003308638254),(1109,9224218816400804126867),(1111,70729023460508926341406892),(1112,8892389088408227872910),(1116,75264524642109967228846280),(1117,1053955575388168256),(1119,999917328870269063),(1122,8121114732),(1123,114906146398278),(1128,16107814993),(1129,32989308600346),(1134,1085495067505336465),(1137,8191327264457341984921),(1140,66528171925611),(1141,1058442131310518414),(1142,132504104411281),(1143,127008761258150),(1148,118207768879242),(1149,96768768655499),(1150,15772401851),(1156,114906146398222),(1157,132504104468625),(1165,9224457533572756660429),(1166,132505379938449),(1167,136903762043084),(1168,1121523315976560841),(1170,136903761952921),(1171,136905372786904),(1172,136905372664009),(1182,7969754636150751019153),(1184,1777696),(1185,842273747646120104),(1187,14362288160),(1188,10201276503),(1193,75566719221537126028247210),(1194,106115557032093),(1196,932341891634372743),(1198,9224214307853508649130),(1199,129756197945425),(1203,75264524655623515695136942),(1205,12214788211),(1208,113809252556943),(1210,481918149437308975),(1215,8121114684),(1216,1121523315976298665),(1217,8670969628123867521163),(1219,16644964582),(1222,1121528813870309583),(1223,8670969628123868012742),(1224,9187564044874642219212),(1234,1040449725315375251),(1238,63227824889878),(1241,7718232138),(1242,132504104632497),(1244,1121528813870399686),(1246,74962256293718160435380270),(1249,136904768463029),(1251,118209782145048),(1253,15772475506),(1255,1085497266461343889),(1256,1053955574717079606),(1261,579423041480217957366827696266),(1265,47834124779545),(1266,62870636662092568835793031),(1269,1085463728873414798),(1274,119311374639250),(1275,8486322025257252274310),(1277,896312544523829383),(1286,72845344589573134576918664),(1289,106115557187752),(1291,1085497266528559277),(1292,66496823744058005826723980),(1294,7181295642),(1295,10470162465),(1296,864793393237540897),(1297,486447588594638895),(1304,5276264236777292029994),(1307,10201260064),(1308,69521425950599287017750662),(1310,127005875363990),(1314,1040455773166624934),(1315,69823804979453883109982342),(1316,9261233907786281304210),(1319,16643940412),(1322,1121528813870399654),(1328,1121523315976249390),(1335,864793943195303969),(1337,4787230567801684267853193982386351),(1338,56826413423925238221193362),(1342,1040445325121503367),(1351,75566350250608711869808815),(1354,134702188298408),(1355,8523413693231168536710),(1363,15435948079),(1364,56826413423925238221193367),(1366,106115422920864),(1378,1040445325188653191),(1379,96218610016391),(1382,96217066512527),(1383,14361559065),(1384,1130531065322496166),(1386,127005875372207),(1393,15704383535),(1395,12885401659),(1396,9224457533572756398253),(1401,14899699826),(1404,1116998272918356000),(1405,65289410557456870878118033),(1407,16108044406),(1414,63229301055543),(1416,129204227498030),(1417,1085494515534741673),(1418,10201727009),(1420,1080982122162995311),(1422,8892389111500119351435),(1424,128104850071694),(1429,1121531011081502901),(1432,12886081569),(1434,106114214731921),(1441,132504104468526),(1444,8523413690482456576143),(1450,927827290380312637),(1454,9150666051479267508390),(1455,136905574195431),(1457,1053967119656853683),(1458,63227757674522),(1460,113811198722191),(1464,9224453029973129003178),(1465,71032878404550149320876171),(1467,132504104591520),(1469,132504104591421),(1471,70729835225346106966786186),(1476,16644751392),(1479,16644243488),(1483,118209782366361),(1491,8744693534779314937998),(1492,1058448728514699406),(1498,132505983983792),(1500,12684501099),(1502,106115489980589),(1505,13825351712),(1506,98967926202513),(1508,842273747176325270),(1512,16711819465),(1519,74962256293718159898493070),(1525,932345739992227975),(1526,97311141617696),(1528,35738087784480),(1536,136904768585881),(1537,66498926925102680015872140),(1538,508942495980576800),(1539,508965587067035695),(1540,9187564045425673085073),(1542,32989308665898),(1544,851243555451494426),(1545,5792966772361025167496),(1546,66528171532347),(1551,136904701452441),(1553,16376332408),(1554,16443637867),(1556,16643711008),(1560,12483518599),(1561,8228094636420488208523),(1562,75564763632450092364177547),(1565,72845418363038630533013646),(1571,136905573892249),(1572,1121528813870096557),(1575,1121515068162900149),(1576,66498483964537087903039633),(1581,1121528812259319953),(1584,842269349196734606),(1588,824254950418817166),(1591,4787193422950786419182440184782988),(1595,131955220668463),(1596,1085481872895901865),(1598,1085494517749383337),(1602,56825306493165181198278796),(1619,106113610784913),(1622,12953255969),(1624,128648229806150),(1628,1116998272918446112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521792 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1441c380fb053d 0x1d4036860106b6 0x32c087860d0c06 0x87427b8023141a) (w 0x72c0a488951662 0x136404e40518c06 0x3d40838acd01be 0x28340658051085a)) (q (w 0x87427b88950046 0xc4a028c1491662 0x2834028891d18f2 0x2cc444a84f70046) (w 0x352028c149043a 0x13ac18040fb8ab2 0x4d609a85fa820f 0x18041d3856311a1))) (q (q (w 0x8e616f85fa8397 0x249c2b98a950519 0x17fc2e88b8f0472 0x88c118822f0072) (w 0x106c1d388d10b72 0x1134300845308aa 0x28f42fc4231840a 0x8c40e584548473)) (q (w 0x247c42241cb889a 0x66422a42318386 0x13243944199918a 0x1154229895f0836) (w 0x11340f681990c1a 0x76415c41998396 0x31f20e5c58f03a2 0x2f1410041d1845e)))) (q (q (q (w 0x8541098b30851b 0x91c53782b68427 0xc0a4858f155a 0x1e9402f80f4842b) (w 0x13dc59880230186 0x22ac10a830502ea 0xe40cc81490b1e 0x2b1c0798174842b)) (q (w 0x13dc5988007178a 0xc14079c0390292 0x37c40a42b98292 0x13dc00382df8192) (w 0x52415c8061155a 0x287a10ac2150332 0x85461984f704e6 0x85601c81990292))) (q (q (w 0x9ce10f830b143d 0x43215cc149060e 0xdee06f835b803e 0x2f140f680650691) (w 0x2cc4111860909c2 0x113401c82b90c02 0x15541a343bb8332 0x2c342fd81890c0a)) (q (w 0xeec01f806d0406 0x32410a85fd03da 0x182427084f7178a 0xae43008b310446) (w 0xfe0cc844d0072 0x293a101c6890211 0xfb406d81f10462 0x111c1618007079e))))) (q (q (q (q (w 0x7b45da886f06f6 0x8542fe8b310292 0xe415c85ff007e 0x180418e844d0332) (w 0x7b401c806512d6 0x36c10141f1889a 0x7c40e3803100be 0x13dc10a81490192)) (q (w 0x66401c82b91662 0x5d401180f483e3 0x13dc0a4805d00be 0xae40f880f31662) (w 0xd12101c1990072 0x80c0e380c301b6 0x7c40798149042a 0x66401c82b909ee))) (q (q (w 0x13845868134868b 0x794051860903f2 0xd141b8836b10de 0x1ed405c802302ea) (w 0x30c1018c85038e 0x7b40f880f301b6 0x13dc22686010292 0xe415c85fd1662)) (q (w 0x2e601f8199042a 0xdac01280cb0625 0xebc382813d0182 0x14029806d0fb2) (w 0x13dc598803f0172 0xe40cc81490572 0xafc2b98a4e807f 0x11340f6803f0872)))) (q (q (q (w 0x4d639289548173 0x14740f2c54d0639 0x1b421986770c1a 0x4d43008b310172) (w 0x52422681ed0892 0x1401f80390332 0x8c06481748173 0x5243ec8705027e)) (q (w 0x13dc598805300da 0x4443ac85fa83e3 0xb4c0ab8b970bfa 0x7c45e280c904be) (w 0x13dc598806d0f3a 0xe40cc844d03da 0x2e605c803f057e 0x52405c81351125))) (q (q (w 0x2e601f80390332 0x4d601c82730501 0xafc13386e9149d 0x7c622681ed007e) (w 0x15340458a170639 0x5d4306879d03c2 0x18c08480230866 0x7c407980db0186)) (q (w 0x180405c80390292 0xfc09a8b3109ee 0xd640cc844d03da 0x1bfc2fc403f8332) (w 0x2e637a81268117 0x49a079c76f0bcd 0x104003419998ee 0x17e2101c0df03e3)))))) (q (q (q (q (q (w 0x129c003806d0332 0x283404e80a70766 0x8c01f868900be 0x17e403a88ea8333) (w 0x8961128308842b 0x2cd40ba425f8292 0x32b212fccad04be 0x138c05c427391da)) (q (w 0x10cc586840a8573 0x32b401485fb0572 0x87c2fc85fd09c6 0x9cc304825f0502) (w 0x9ce2328126843f 0x52412f8aad043d 0xf6656803d043f 0x1362cb804d02a5))) (q (q (w 0x8606f802102e9 0x287c65680db03e1 0xa3c09341f1843e 0x424219860d0aa6) (w 0x32b401485fb0292 0x30c20f8c1f1043e 0xb640ed813d1026 0x287c0a4803d0042)) (q (w 0xc1c65681f1043e 0xf40f8802105b2 0x87c6568149143e 0xf602d81268043) (w 0x43420b800f0469 0x10cc2ba8203007e 0x32b401080c30292 0xf2007c21f143e)))) (q (q (q (w 0x183401485fb0aa6 0x49a007c21f001e 0xdbc04e40218142 0x3c44a403d814a) (w 0x37c1ad8b3080b7 0x16e007814900b6 0x121c11782df02e9 0x17c0a4801f014e)) (q (w 0x16c59884f70d12 0x77426b409d801e 0x274119835f06ee 0xfc45f84a700fe) (w 0x1cc05380030002 0x17c0a4801f013e 0x3c59884f70d12 0x1ce007889500b6))) (q (q (w 0x225203fc00f1661 0x7e007807f003e 0x5d410d82f90bf1 0x22540a481050192) (w 0x18142a78b3109ee 0xcac01e81d90c1a 0x37c00f8149002a 0x10b448e86890866)) (q (w 0x1cc598889500b6 0x37c20c4015801e 0x27601f800f112a 0x182421982f10c19) (w 0x225402d842d123a 0x29600780731662 0x11fc22c834d0605 0xf40b78013093e))))) (q (q (q (q (w 0x324265827905b6 0x484119813f0c0e 0x13dc00f81490782 0x18041b78433067a) (w 0x10b448e8609076e 0x29430280011662 0x27400180730cee 0x225402d8689002a)) (q (w 0x154c06a4013801e 0x6cc25c86070bf6 0x10cc30682f10c0a 0x1a74598891d0c12) (w 0x2254039805b085a 0x225a009c00f0026 0xbc400986050a06 0x10cc30680df0006))) (q (q (w 0x16c216891d0c12 0x3c0398b31112a 0x21b43034013807e 0x10641e483c10366) (w 0xc17886050656 0x1a74219860d01be 0x180401f891d0c12 0x1cc598842d076e)) (q (w 0x71c007889500b6 0x19dc344836f0026 0x1cc44a84f700b6 0xe00781490002) (w 0x9e2009c0fb0bf5 0x14c0ab81430192 0xdbc50c83c0802b 0x1a00fc31106d6)))) (q (q (q (w 0x84407180cb02ae 0x52401f801f0626 0x38459884f70006 0x293a01ec00f112a) (w 0xf0418883bf124e 0x181c119803d0176 0x17f41d082c306fa 0xc19783150c02)) (q (w 0x180201ec3ff066a 0x8ca02dc315118e 0x183402d860703ca 0x104c2168433123a) (w 0x225401f80e1007a 0xf600786011662 0xdf4303897f0465 0x22541d084330c1a))) (q (q (w 0x16e00783150c02 0x104c11983c90ef5 0xeaa039c553007e 0x103460a809d870e) (w 0x17f444a807301b6 0xc72039c00f0bf6 0x2742ac85750912 0x183430080db081a)) (q (w 0x17ec161805b00e6 0xc19785fd007a 0x2760078895066a 0x7e00f80bb0781) (w 0x8cc49383bf0622 0x1cc306809d0826 0x13dc44a8149007e 0x16c19a8003065e))))))) (q (q (q (q (q (q (w 0x3c2fe803d0586 0xc5430083a11962 0x16e01f8418807b 0x3c44a84330171) (w 0x132c511823880e7 0x17ec1198607069a 0x1824178860500e6 0x3c44a84330c1a)) (q (w 0x13dc0a4805b003e 0x1a242168b31123a 0x1c1200fc00f112a 0xafc0b38295040a) (w 0x17ec018813f0516 0x3fc07080db01f2 0x17f427b8149003e 0x10cc306803d0c02))) (q (q (w 0x2254344836f0cee 0x2cc448e818d001e 0x3c44a842d0c02 0x181400e8606803f) (w 0x180401f84eb09ce 0xf34208409d801e 0xfc47140a5807e 0x37e24880a481ab)) (q (w 0x1f3207cc09d024d 0xff407c80a110da 0x225406a85fb0c02 0x3c00f84110792) (w 0x27406f803d007e 0xf400f80d50bf6 0x105a04ec00f112a 0xf400f809d01b6)))) (q (q (q (w 0x17fc0078895007e 0x7445d401f801e 0x17ec07081de807b 0x18140c1855d0aaa) (w 0x276007889502a6 0xf3406fc3eb0249 0xedc344809c81f3 0x225459883b30772)) (q (w 0x17e200fc01f001e 0x2c8424e409d80ea 0x17e411180750a16 0x49c26f84ed0c12) (w 0x18342a7801f00fe 0xf4c20940fb8c0a 0x1f5407a800681ff 0x13dc07d830d004a))) (q (q (w 0x1fc001800f0292 0x1fe0078895003e 0x3ee30081070c09 0x1814306854f071d) (w 0x1fe03f81058c02 0x2f1403487930bf1 0x3dc053809f040a 0x15ca083c0530192)) (q (w 0x8c0ba8c3b184a 0x1bc4c187d50c0e 0x2cc427b88950292 0x1c06d80fe80df) (w 0xfc005840b00de 0x3c44a84330006 0x36c061810881ff 0x151c374410d8866))))) (q (q (q (q (w 0x260c03780571322 0x3ac261810d000e 0x2cc427b8003007e 0x3c0a488950866) (w 0x3841a4406f81fe 0x9407a810d896e 0x180403584eb061a 0xc01f80ff00de)) (q (w 0x10cc3028b3109ee 0x1ae0078149112a 0x1be001803f0219 0x1cdc51c8afb07a9) (w 0x13ac03780db0186 0x13dc001803f0c02 0x225421986051662 0x2ec628406f801e))) (q (q (w 0x30c39b84130626 0x11a207fc03f01b6 0x104c20b8505062a 0x9e2086c555007e) (w 0x3dc374803104ce 0x181c272845b021a 0x14c4c187d50146 0x3ac07f80070a4a)) (q (w 0x13dc001803f00de 0x225421986051662 0x1fc007814900d6 0x244189406f803e) (w 0x51c0c281dd0196 0x9413c801502ea 0x14c3ea80a30046 0x22540a480070a4a)))) (q (q (q (w 0x3fa048cb3109ee 0x3ae01f80db0372 0x55c13c81670145 0x17ea086c0530062) (w 0x4860a480e1020e 0x29c04f81670029 0x48420b832f0676 0x1c0488053021a)) (q (w 0x1ac037840b01d6 0x2cc427b8003007e 0x7c44a84330c0a 0x5603f800f0292) (w 0x30c06d81490211 0x1434242856680d7 0x1ca037c54d0836 0x88c037407389c2))) (q (q (w 0x28f42fd80730c12 0x183429d81930c02 0x17e4277829e80df 0x1ac219860d00de) (w 0xd940c986010016 0x36c00f831306e2 0x1ae01f80150e6e 0x1a02037c43115f5)) (q (w 0x1ce300811103aa 0x110a03fc4c91189 0x1fc1bb80918696 0x4444d2860d00e6) (w 0x17c07f813f0866 0x524037831300d6 0x5439b80db003e 0x3c59880c3007e)))))) (q (q (q (q (q (w 0xa0a035c00f09ee 0x38406a85750672 0x74395406f8bf6 0x4cc248806e803b) (w 0xb0c00e897f0c1a 0x2c202806b0bfa 0x3c00a803f02a6 0x3c1fa8126803b)) (q (w 0x15d409b81a480df 0x2c00e803d00de 0x3c2fe803f00d6 0x180200ec01502a6) (w 0x156400a8153068e 0xb041e0403d8bf6 0x52401f80e10826 0x1be007806b09ee))) (q (q (w 0xf6037803d0c11 0x47c28481670d89 0x44460840738452 0x5d203fc13f0062) (w 0x1cc03f80c903a2 0x17f400f8149007a 0xc035800700a6 0x740078b3109ee)) (q (w 0xf603785fb002a 0x17e2037c7d70149 0x1fe51180738446 0xc4c1bb84c909aa) (w 0xd34133810900de 0x940ec860702ea 0x27c051845d0046 0x5c01881670092)))) (q (q (q (w 0x17f400f8149027e 0x14c00a81530c02 0x13dc001806b000e 0xf400e800f1662) (w 0x17e422e818e8063 0x2f140348047008a 0x3dc053809f040a 0x18042fe801f0292)) (q (w 0x1c029801502a6 0xf4598800300d6 0x3c27b80310192 0x7840d580a2807b) (w 0xc4c49e817504f2 0x52401e8417063e 0x14c00a803f003e 0x2cc4001806b000e))) (q (q (w 0xc406580c9003a 0x31ba01ec00f09ee 0x940ba831303ba 0x59c04f80a30046) (w 0x324065803d0182 0x1c029801d0062 0x3c0a484f71662 0x76035801f0006)) (q (w 0x3040a3816704c9 0xc659884f70292 0x64c0058ae712fd 0x5400f80310b62) (w 0x10cc30685fd0862 0xc035800700a6 0x3c00e8b3109ee 0x1fcc2e386068063))))) (q (q (q (q (w 0x17e44bf800b08ba 0x11c022806d02ce 0x5400f80690a4a 0x10b421883130bfa) (w 0x1ac00384330c1a 0x7459884f70006 0xf601882bf001e 0xd34264807f09ad)) (q (w 0x8cc00b860706ee 0x2cc427b80530016 0x7644bf800f0c02 0x95404f80a30206) (w 0x14c01882bf007a 0x17f400383130c1a 0x10c421984f71662 0xfc035801d085a))) (q (q (w 0x7c001800f0292 0x560078895002a 0x9dc029800b0285 0x540a4803f0232) (w 0x45c06180ac802f 0x540018007074a 0x7600784f7112a 0x4640e082fd0579)) (q (w 0x3c00a84f7003a 0x165417a815a803f 0x73c0d6859d04e2 0x5e42ae879305de) (w 0x11742fc80690c0a 0x225407882a3009e 0x14c01980850246 0xc62508b3109ee)))) (q (q (q (w 0x2474277804b0041 0x11c5d4809f0bf2 0x8c00f823b0062 0xb54169860102ea) (w 0x52401f801704ee 0x2cc40298895052e 0x4641fc85fb0382 0x5400784f7003a)) (q (w 0xd5c58e8952802f 0x1a5c09e800b05aa 0xfc0e080170196 0x46417e88950292) (w 0x13dc00e8053002a 0x181200bc00f1662 0xc4c3c9814b063e 0xddc10281a10d12))) (q (q (w 0x5f42fd8149014e 0x32c03482a30bf2 0xb4c0ba80230d2e 0x149400580c105aa) (w 0x4640028003009e 0x5427b801d00a6 0x24240078b31112a 0x1a400b860709ae)) (q (w 0x2c06082d50c02 0x14001804f0a4a 0x2cc400e80530232 0x7e00784f7002a) (w 0x7c48e822f014d 0xb4c06581750046 0x2c060869705aa 0xc0a4804f0a4a)))))))) (q (q (q (q (q (q (q (w 0x5408c8005112a 0x2cc427b801d00a6 0xb4c09e401f801e 0x2ee406040318192) (w 0x1e5406583b70016 0x1d6c04f822f0c12 0x6d402281750046 0x14c01880170c0e)) (q (w 0x13dc00e81191662 0x52400a800f112a 0xedc06587948067 0xf6011809f01fa) (w 0x2c06587a30031 0xb540a1813d033e 0x7c023803d02ea 0x14c00b80310066))) (q (q (w 0x540a4801d0232 0x3c59884f7112a 0x180403483828017 0x15c0cf83150a42) (w 0x292430388350d8e 0x3840d883c1088e 0x4f40658a75186a 0x1c08c81b50286)) (q (w 0x5bc02e82d502a2 0xc0a4803f02e6 0x2cc427b8895002a 0x1ea200bc00b001e) (w 0x29d4070893d006e 0x52400a80310286 0xdc0cc401d8046 0x13dc598814901c2)))) (q (q (q (w 0x2254219860d0a9a 0x283200fc00b001e 0x65c14f4033845e 0x23a430382770c02) (w 0x7c12b80330c12 0x10b421986890c1a 0x140058149007e 0x5c0ba80230232)) (q (w 0x13dc00a8b31112a 0x98c407401f801e 0x14ec47486070af6 0xcc304800b1846) (w 0x5c0ba88950046 0x3c0a484f71662 0x38449e4033802a 0xc441cb8032806f))) (q (q (w 0x43c52740338016 0x2cc444a80230292 0x6618c8018807b 0xc7c49e81070c09) (w 0x32c18985fb066a 0x7c0198037007a 0x5c0ba801d057e 0xc4598800b000a)) (q (w 0x5444a84f70232 0x49a023c00f0292 0x18040238027032e 0xf406583130032) (w 0x17ec12b85590066 0x7415f801f006e 0x5d4002800b1662 0x225427b81190062))))) (q (q (q (q (w 0x5c0a48015001e 0x5e420286048033 0xcf401b85fb03d2 0x2cc444a8149007e) (w 0x76274800b001e 0x3041508b970025 0x32c00e831306d6 0x81411787950c12)) (q (w 0x1d6c2fc8607013e 0x69c0dd81c1008a 0xc40ba80230032 0x225400a81490232) (w 0x2c0078b3109ee 0x8c031400b802e 0x1c08b803102ea 0x5400181490016))) (q (q (w 0x3c59884f7112a 0x91c107400b802e 0x2bec011831302ea 0x3d408b80db0186) (w 0x14c02f80070d12 0x13dc59880170016 0xc0078149112a 0xca44ed4003802a)) (q (w 0x7fa000c0010ea6 0x2e11082c905ba 0x17e2007c2170bf1 0xfc3014013835e) (w 0x5e2e88421002b 0x5200cc03f089d 0xb84301401585c2 0x7e23385f8803b)))) (q (q (q (w 0x114a011c2ab0ae5 0xb5425f4017802e 0x163c1ae402783d6 0xe944ae4031807e) (w 0x6bc2c7837303fa 0xde60285fc8067 0x300a01ec895002d 0x17d4624840307ce)) (q (w 0xd0c080404580ba 0x5e00b8149007a 0x19201ec56f1359 0x2d743bc83a906d2) (w 0xe043918c690402 0x1d400b858f0312 0x5c2d28926808f 0x13e1c8879c8097))) (q (q (w 0x13c0db405d8e9a 0x604143404f89a2 0x45c0e240638586 0x1a601f8b8880cb) (w 0x20ec011804f02e9 0xbac0f386ab0b1e 0x5c01c89410bfa 0x5c447802e8047)) (q (w 0x17fc0318014809f 0x1a4011804b0c12 0x122429e40238032 0x8c1d4871f124e) (w 0x5401f860300d2 0x27ac1c484b48047 0x88c1dc847b139e 0x5c01c8075007e)))))) (q (q (q (q (q (w 0x11641b08bde80c7 0x17ec11e80631022 0x4e42fe860d008e 0x5c01c80750bfe) (w 0x8c30180191662 0x20443014047807e 0x13e02785fb007e 0x69c45187c711a5)) (q (w 0x2dc41618351033a 0x26040ba80c906fe 0x11c025804f08b2 0x163c00c807511d6) (w 0x17f459884f70292 0x5c01c85ff0272 0x14c0e440478046 0x1d40ff80a3174e))) (q (q (w 0x1cac11183b9139e 0x17fc09c80470e3e 0x8c0a484f71662 0x5600b8039002a) (w 0x30042b984951655 0x5c44e892502ea 0x5d43e780068047 0x246c0118068808f)) (q (w 0x541fb8ae90032 0x662c780170072 0x12e01f84790459 0x12c2ff80e50c11) (w 0x6409480150032 0x541fb80170072 0xfc00a839c8033 0x13e00a86570097)))) (q (q (q (w 0x85c1d640198032 0x1b613f860480d7 0x30ec28e80050391 0x1be00b89eb0772) (w 0x163c48d802300c5 0x5c01c807511d6 0x13ac26f86010c12 0xfdc025828f0c0a)) (q (w 0x560278019002a 0x8240ba81d31779 0x5c01c82210052 0x17f444d85e68033) (w 0xfc00a86030616 0x52011c0170072 0x30a2025c017026a 0x5c01c8603016a))) (q (q (w 0xfc00a8023052e 0xe4c38840158096 0x18c037402382ca 0x342025c0170072) (w 0x15c41db849b0446 0xd8c21b843502da 0x1f400b80310816 0x12c1394031802a)) (q (w 0x52427b8b31049e 0xfc00b86f300d2 0xba2025c01503da 0x17fc2b084530836) (w 0xd2027c04b0bfa 0x54027804b1396 0x5d4475803480c7 0x2cc412780630062))))) (q (q (q (q (w 0xfc025807d009e 0x540f680170072 0xd609a80168063 0x342025c03100d2) (w 0x6410c847d0762 0x216411081f70e12 0xd402581d700fa 0xfc0f680310052)) (q (w 0x6600b8039002a 0xc600a81890881 0xa32025c4f700d1 0x5c01c803f049e) (w 0x14040488398809f 0x1e4562818b0902 0x9c25e81110652 0x8c025801905a6))) (q (q (w 0x5c01c801503da 0x5d410b813a804f 0x7b42c78023004e 0x5c01c8019002a) (w 0x2dfc24f40238096 0x1e40c58481065a 0xb4c61984bd0652 0x9e00a82a702e2)) (q (w 0xb54031ca7d0979 0x9c00a8175035e 0x2cc410680ce80df 0x9c037817f009e) (w 0x1adc0258023054e 0xfc0f680310c06 0x6400b8039002a 0x13dc4a0840a8047)))) (q (q (q (w 0x66a013c023002a 0x29f427b803308e6 0x7b403e8175035e 0x5c01c8027002a) (w 0xc6a018c0190046 0xce00a858f08de 0xcc077802d0321 0x5403e8175035e)) (q (w 0xfc00c80170072 0xb41278c60805b 0x6bc53e80311242 0xfc0f6802702ea) (w 0x5c00c803905d6 0x9e00a802300fa 0x112c03289f50815 0xb600a803f0b1e))) (q (q (w 0xb540d7806303d9 0xb40ba80170072 0x8c03e8019004e 0x2f2404c4023802a) (w 0xdd405d80110236 0x92423082ab111a 0x163c0b881730012 0x1742304011802a)) (q (w 0xfc2c78093087a 0x46a013c1af002a 0xfcc0e581d91156 0x5d40d780270132) (w 0x5ea008c0110b1e 0x94c36f402d802a 0x5400881ec8063 0x1f400c80170072))))))) (q (q (q (q (q (q (w 0x4601180150096 0x2412482d3151d 0x25a004c0150b1e 0xfc0ba81ed004e) (w 0xe401180110012 0x119400a8019002e 0x240ba802700d6 0x8c00a81ed0022)) (q (w 0x9e00c80170072 0x2ea403c86d7044d 0x1ad4115403388c2 0x1f40038959043a) (w 0xb404c80330226 0x8c00881ed004e 0x5c01c80150032 0xb404c80330062))) (q (q (w 0x163c0f6802700fa 0x8c0088009002a 0x2600b80390032 0x5402c836300d1) (w 0x4600480350032 0x440ba807d1711 0x5400b8039067e 0xfc00c8009006a)) (q (w 0x4440980168023 0x2fc2004c0190012 0x81c054401181a6 0x5e00482f2802b) (w 0x5d200cc22315a9 0x141ab827d0916 0xab2011c3870716 0xee403a8223023e)))) (q (q (q (w 0x106c0a9867c804f 0x107c0a98602805b 0x97430140318836 0x9ec00280e68067) (w 0x1d40008597009a 0x1c6404040018012 0x2f1402480530d52 0x8043be8723147a)) (q (w 0x115201ac0750312 0x109422940398746 0xe601c82910b26 0x1a01fc0090b21) (w 0x17e2024c1890486 0xb0c00a404b8282 0xac2fc401590ee 0x1365f585f88057))) (q (q (w 0x5d2027c0950c5d 0x9ac0ba40538bea 0x1661d0825b017e 0x5d2027c04f08a9) (w 0x104a02ec8eb18d2 0x70c118891f09e2 0x10bc49440638012 0x54c215825480cb)) (q (w 0xfac42b40698012 0x227c256830e80d7 0xf7c0028a4700f6 0x165c3f683210952) (w 0x2419281530052 0x1e6004828480df 0xa41d4800b12cd 0x1ee00180ec8017))))) (q (q (q (q (w 0x241cf89fb13ed 0xee403a82ce80fb 0x14ec3c440758012 0x2dec4bf407f8852) (w 0x180c4a081528103 0x2162042c0a10abe 0x182427185f90dfe 0x18142768b428123)) (q (w 0x7dc11081688127 0x1fc47c85d0812b 0x1dbc2f3806f0082 0x2522020c5fd128e) (w 0x180c0e684531802 0x104306898d0912 0x240488093012a 0x24042812705e6))) (q (q (w 0x1c7c5bb85208083 0x21409380410c0e 0xe52020c0290bf6 0x21d2037c0410ab2) (w 0x2042fc40858082 0x1244300860d09de 0xc12040c041010a 0x122438b81751386)) (q (w 0x1bc04280810da6 0x2062ac838c80df 0x118c048c0b70bf9 0x17ec0378041010a) (w 0x57c33940418052 0x1be30680f309e6 0x51405580b11631 0xdbc5b48193134a)))) (q (q (q (w 0x5743a48351131e 0x1a340978153064a 0x17e40af816112aa 0x182426f860509c6) (w 0x1bc222816b0012 0x8f424884df0c0a 0x1be02085fd0c12 0x1bc042c55915fd)) (q (w 0x24e265876280df 0x24179806f0101 0x206049860880df 0x2042f3816110b1) (w 0x1bc30380410bfa 0xa43aa812680df 0x1da433987888103 0x174401487550c1a))) (q (q (w 0x1c2426289548127 0x1bc020815f0126 0x20430284ed0bf2 0x1e1433283f28127) (w 0x8f404985e7058a 0x1bc2fc82210bfa 0xa4040860509da 0x1832049c00905e6)) (q (w 0x17444e5875500fe 0x18044c68ace80ff 0x1fc0fb85f909de 0x104014815f0ba2) (w 0x5ac049808100de 0x17f404989cb047a 0x206050824500ff 0xe6a049c1630b85)))))) (q (q (q (q (q (w 0x2439b40958012 0x26600485ac812f 0x2bca04fc0090d61 0x2434a40a38012) (w 0x29e004898e814b 0x23f2054c009058d 0x2433c40ab8012 0x2c600487ae815b)) (q (w 0x1d4a05ac0090ee1 0x2453940b78012 0x306004826e817f 0x2dca065c00905fd) (w 0x2458e40cf8012 0x356004885481a3 0x73206dc00901c5 0x2402b40e38012))) (q (q (w 0x39e00482b480af 0xb32075c009055d 0x278c2e840098012 0x1f6c0e183a11802) (w 0x263411f8603136a 0x20405c800b0912 0x114a005c06f00fe 0x3be30680ed8062)) (q (w 0x206428f40f18102 0x181c005852101e2 0x2e037807f0102 0xa41d481f712cd) (w 0x1f6c120846a81e3 0x1224078823f136a 0x180404985d10172 0x204020800b0e56)))) (q (q (q (w 0x17f2005c06f00fe 0x912020c0a10b9a 0x6fc2fc406f8142 0x2060de85f880ff) (w 0x17e2049c1870bf1 0x7f42fc40b98316 0x3ce10085f881e3 0x17e207ac21d0bf1)) (q (w 0x7e42fc40f78312 0x1de03b85f881fb 0x17e207fc1f50bf1 0x7cc2fc41018436) (w 0x26604c85f88207 0x17e2054c0a90bf1 0x2da42fc410791f6 0x2c605885f88213))) (q (q (w 0x17e2086c6cd0bf1 0x2fc2fc410f98d2 0x32e06585f8817f 0x17e2089c5650bf1) (w 0x17242fc41199162 0x47e4f285f88237 0x17e2090cb130bf1 0x22bc2fc412394fa)) (q (w 0x4a62c585f8824b 0x17e2097c3ef0bf1 0xbc2fc4087810e 0x33606685f8805f) (w 0x26a09ac2590bf1 0x79c130409b83ce 0x2600485f8826f 0x17e209cc7030bf1))))) (q (q (q (q (w 0x12cc2fc413b9086 0x4fe1b385f8827b 0x17e20a0c2c90bf1 0x84c2fc414386da) (w 0x1c603885f8828b 0x17e2028c0510bf1 0x1d42fc405980b2 0x17602e85f880eb)) (q (w 0x17e20a5c4a30bf1 0x1242fc40018002 0x1f603e85f88093 0x17e200cc0190bf1) (w 0xd42fc4027804e 0x5460018602806b 0xa3a0a9c4df00f5 0x18140a484ed0116))) (q (q (w 0x2c0a8855f024e 0x55e356800a8117 0x56e0a8855f0535 0x1824586890b051d) (w 0x55c005814902b6 0x22e04589cb0bfa 0x157c0458ae30105 0x17ec0ab800b02a2)) (q (w 0x2840c1400b8052 0x54c14e40298c0a 0x2c2ff85fd0586 0x93408f81948107) (w 0x13b4028809d00e6 0x52459883b9024e 0x183416b85d11972 0x17fc2fe82c30c0a)))) (q (q (q (w 0x20c1ca800b0c12 0x284136860501a6 0xa2406b40518016 0x22e17081508107) (w 0x1f204fc327013d 0x1de1ab807700fe 0xec41a880bf0a11 0x27c003407d899a)) (q (w 0x194189811d012e 0xa403e85fd0016 0x1de136807700a2 0x1fe0d38bed0235) (w 0x180c20d89250079 0xf403f87c2807b 0x1dc2ff82c3181a 0xa4136800b00fa))) (q (q (w 0x2a9c2fe823d00a2 0x1d2010c0170042 0x22a01ecb3100e6 0x8401e860509da) (w 0x5c005826d0052 0xa600585fe8043 0x842fe87271619 0x30543064021802e)) (q (w 0x14600585ff0bfa 0x272a008c26d0021 0x20ea028c02100a2 0x18b200fc01f07ba) (w 0x1d6010800b029a 0x5d203bc14d0c05 0x1754492801f06f2 0x57430183cb10f2))))))))) (q (q (q (q (q (q (q (w 0x174200fc02100a2 0x5d42a38c470106 0x17fc53089210626 0x1440ae860300ee) (w 0x7e010801f0016 0x13e37c8b0d009d 0x1de37c8b0d0bf9 0x2c0fd401f803e)) (q (w 0x2cc400f80a900ff 0x1dc00f800b0152 0x20e1a78490803f 0x2494493401f803e) (w 0x2c17285fe812f 0x17f4010801f00a2 0x225409e8096813f 0x7c005809f1662))) (q (q (w 0x2252050c0510042 0x2a600180e3012e 0x56404b8c090b7d 0x2c3205fc00b1442) (w 0x45403a80bf0256 0x27c00181510152 0x84005801f0142 0x8540fd401f80a2)) (q (w 0x1d6041800b003e 0x14403a88190df9 0x13c03ac01f0042 0xf141cb8b5e809f) (w 0x27e37e87010452 0x840288075009e 0xe12027c01f02e6 0x2c445988145013a)))) (q (q (q (w 0x1d6027801f0016 0x4cc0aa8745029d 0x2f443c583b903b6 0x20c37e87011892) (w 0x84028800b00ea 0x13e0278149003e 0x5cc027809f00ee 0x7e0108051003e)) (q (w 0x144a010c12b024d 0x7c00b404f87a2 0x13c09b8312803f 0x181a002c387000a) (w 0x7c03c404f80da 0x1b638f807a80a3 0x1f3203ac0ed0c91 0x49c020805109ba))) (q (q (w 0x403f40518c12 0x180c020801f064a 0x2f0c028826d0abe 0xdc01440018c12) (w 0x1b2000c6090002 0x1ba000c001003e 0x3c2694037803e 0x14604880008083)) (q (w 0x2cc427b80270e55 0x22ea013cae30292 0x14401b801f00ea 0xb4229406d8016) (w 0x14401b801f0a1e 0xb40058010805b 0x7c136802700da 0x4600580510002))))) (q (q (q (q (w 0x4401482e50bf9 0xf2008c001006e 0x44000826d0016 0x7c30384e70c02) (w 0x14400f8ae300a2 0x17fc07285fc8003 0xba008c00b0c12 0x7e074823901ba)) (q (w 0x9e1e5829916c9 0x1a2014c13f0249 0x172016c15d061a 0x2254003809d0f9e) (w 0xde065801b1662 0x442fd80030016 0xd2c013403d8002 0x181404e845b016a))) (q (q (w 0x155c00d80031662 0x39c06a402782a2 0x5d40a2813f070a 0x27408780270a0e) (w 0x181c4c384611662 0xc005803d0d6a 0x442fd801b0bfa 0xbc44a403d8002)) (q (w 0xd427b402f8036 0xbc00181491662 0xbe00580010bf6 0x17ea01ac011007a) (w 0x2b4198403d8002 0x2fb4026405181aa 0x17fc306803d0182 0x313a026c00b0bfa)))) (q (q (q (w 0xc4a02ec065123e 0x196032891f01b6 0x15c42ba83e90625 0x12ec25880b1076a) (w 0x3408c805d016a 0x42202ec03f00fa 0x19601e803500ca 0xe5c11a80c50215)) (q (w 0x15cc3e780d90846 0x180c0848a37124a 0x27403e800d00ca 0xf4026814b00ba) (w 0xa202ec079006a 0xd40898175001e 0x14428a80068053 0x1961e880de80a3))) (q (q (w 0x1e2c020832302e9 0x5c12d825100ca 0xa402881090083 0x134006801704b6) (w 0x13601e803500ba 0x92c2fe801f17e1 0x12200fc03d009a 0x13401e801f0056)) (q (w 0x41c28080988057 0x43452288ef0056 0x3dc01a801f0752 0x1c0200fc03d009a) (w 0x29540ba83a9001e 0x7c0a1814b0057 0xf402680f7006a 0x13401e80350096)))))) (q (q (q (q (q (w 0x183400d80c0803f 0xbc000801f0bf6 0xc01b401b803e 0x181c2728026806f) (w 0x2c01b85fd0c0a 0x9e000801f0bf6 0x9c07b81430055 0x17ec01a801b0296)) (q (w 0x10400340278002 0x5c12d8029005e 0x17ec013801b001a 0x6e0008035003e) (w 0x3bc00fc73b011a 0x1bcc17d801a804f 0x292014c0270006 0x183459883b90062))) (q (q (w 0x7c4e5802702a2 0xbdc00580290c12 0x9c00186f30036 0xedc0538312803f) (w 0x30c1718025066e 0x33c00380d91826 0x13dc0018149001a 0xbe2012c8951662)) (q (w 0x440a8801b0aae 0x140118006804f 0x9c1c5883d1242 0x3400d800b004a) (w 0x44001801f007a 0x8e1808604800b 0x17f4002800b0d95 0x247c1f58572800b)))) (q (q (q (w 0x13b418040279322 0x5c014c01b0c0a 0x2541058a308057 0x1c02b83530b72) (w 0x3e428a80270f16 0x25d4093823b00ce 0x181c0d480290586 0x3430284ed0056)) (q (w 0x7c002801b007a 0xb9400585ff0bfa 0x7c00585fd0bfe 0x96c029400d800a) (w 0x94303827f00d6 0x2cc462d88950c0a 0x17c4e181468037 0x22404b817504d2))) (q (q (w 0x1bf460f892716be 0xee462d801b0912 0x2c44a84f71662 0x52400f8005007a) (w 0x26c1414005801a 0x3740498282801b 0x440d181508037 0x2cc200fc0050cea)) (q (w 0x9e00880258016 0x1c0ba80cd16c5 0x2a5c0a2810101b2 0xa9411c81290036) (w 0x7c001800501ee 0x17ec0058895004e 0x22a00dc0010022 0x1824002860109c2))))) (q (q (q (q (w 0x17f2008c0170022 0x6c0028601180e 0x4630480110c0e 0x412004c00900e1) (w 0x642fd401b800a 0x15341aa80110002 0x6c00286010c1a 0x17f40008014803f)) (q (w 0x12c0d4800b0bfe 0x6c2fe801f0f9a 0x5600880010bf6 0x7e0748bf10bf9) (w 0x42fd80e10471 0x180430683a70066 0x6c00a85b9000a 0x7e00585ff003e))) (q (q (w 0x49c2a6851b0f99 0x13bc00d85fd0c1a 0x17fc00f80050c02 0x5600580150b72) (w 0x42004c0090181 0x2459840198032 0x2c2fd860d0022 0x2cc2004c0150002)) (q (w 0x2c2fd80090032 0x1982004c0150002 0x2427780150006 0x32001c0050c02) (w 0xe52004c4330086 0x16422a400d800a 0x342aa801704ea 0x17ec0088605000a)))) (q (q (q (w 0x3200ac0030002 0x271c004400d8aaa 0x81c43b40098ba2 0x17f45f882930072) (w 0x14300800b0bfe 0x42fd80150012 0x1812004c0110006 0x24291400d801a)) (q (w 0x42004c0050e4e 0x17f4001800905ca 0x51a004c00b0bfe 0x24944e180c900be) (w 0x307c49384230266 0x524005889509ee 0x4400684890012 0x8dc302400d8006))) (q (q (w 0x11437d8174802b 0x180444a801509fe 0x17ec012800d09ee 0xc004814902a2) (w 0x4400280010016 0x2001c2470003 0xaa400040058102 0x2e15880008013)) (q (w 0x2006c1170001 0xacc0004011856e 0x4e0098000802b 0x200bc0a30001) (w 0x31c00040198156 0x7e55480008037 0x2012cad10001 0x204c00040279286))))))) (q (q (q (q (q (w 0xae50980008053 0x2017c8a10001 0x145c00040318dae 0xd621380008067) (w 0x201bc3410001 0x21c0004039825e 0x1065568000807b 0x2021c1390001)) (q (w 0xac318400183c6 0x2e005803e8057 0x1163218a1d0c79 0x12600c804f002d) (w 0x12e38f812d024d 0xc5a01ec03d1661 0x2204015404d8032 0x13e002804d0092))) (q (q (w 0xc9452280fd01d5 0xafc01d4051800a 0x3aa008c04f0022 0xee00280f308ea) (w 0x142401d80fd1691 0xee00980050ebe 0x2541a589b30c05 0x3fc08180250a02)) (q (w 0x4405e80510076 0x12402680050752 0x5d409d80430006 0x4c0268049026a) (w 0x1462012c0050752 0x4c4093403b81ea 0x14e45d812680a3 0x14c145881905a1)))) (q (q (q (w 0x940268011017a 0x460968005009e 0x1409689d1024d 0x13c0088050809f) (w 0x460028025025a 0x10c05c80710f35 0x13401d81750006 0x9400880130092)) (q (w 0xaec5aa4003800a 0x2d0c01e40118be2 0x13400180258292 0x5415f8a4e8007) (w 0x48401540158006 0xae0018049009a 0x814138817701e1 0x17ec306828b05ce))) (q (q (w 0xac11d812d0bfe 0x293a001c003002a 0x562ff85e70596 0x5c02680250005) (w 0x9638f82e08007 0x16a005c00b0005 0x12a015c0b30176 0x18c400a403b8032)) (q (w 0x48c018803f0012 0xc005803b0092 0x1da406981ee8013 0x2d0c04788dc802b) (w 0x114008897e8063 0x44401584750062 0x22a4006838501e2 0x1cac17040118092))))) (q (q (q (q (w 0x183402a80110c06 0x2c00183851152 0x2400c803b025a 0x8142d38af88013) (w 0x542004c03b0012 0x24008c019004a 0x1cc00688a8804b 0x945a18b3109ee)) (q (w 0x2c00180090292 0xbb41524003802e 0x401f4009937a 0x602480030012) (w 0xea440180270251 0xc00080050026 0xe409440058092 0xc00080f7000a))) (q (q (w 0x17ea000c0170092 0xe00b8019010a 0x18c00f80b31151 0x1e645e882dd1172) (w 0x5d437e8c49001e 0x5c1d48141006a 0x160248019007e 0x1cc20d806108a5)) (q (w 0x140b9875f124e 0x400184890032 0x3dc01b40038092 0x602480010006) (w 0xbda001c02d091d 0x17ec00085590032 0x4541998422800b 0x641d484891372)))) (q (q (q (w 0x13bc0578875000a 0x2607d80010c02 0xc42c803312e1 0x2400280190752) (w 0x430384e9003a 0x263405740038032 0x6430384e90012 0x13a400e80030002)) (q (w 0x8c00080190c0e 0x400c860709d2 0x287c11281748007 0x4400140058292) (w 0xdc400d80068013 0x1bf404b817500ae 0xee405b8c5b10c6 0xbc0688046800f))) (q (q (w 0x82005c89509ee 0x1832006c1510aae 0x40068007002a 0x2459884f7112a) (w 0x3e00181510292 0x1bec0058ae3053d 0x1c05b860d001e 0x524000800d0772)) (q (w 0xc44a84f71662 0x155c000808d0012 0x12000c00302a2 0x5240208a1f100e) (w 0x329c0148b14800b 0x40018149000a 0x2e 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h79 h92 h95 h109 h112 h119 h123 h126 h128 h184
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have u46 := (R u62 (R u48 (R u45 Z2332 45) 48) 62)
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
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
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1180 u95 95) u119 119),Z2200,(R (R Z3969 u15 15) u79 79)⟩,⟨(R Z351 u79 79),(R (R Z1391 u92 92) u123 123),(R (R Z2645 u119 119) u123 123),(R Z351 u79 79)⟩,⟨Z604,(R (R Z1653 u92 92) u95 95),Z2904,Z604⟩,⟨Z951,(R (R Z1983 u47 47) u167 167),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z951⟩⟩,⟨⟨Z175,Z1217,(R u48 Z2230 48),Z4039⟩,⟨Z402,Z1478,Z2700,Z402⟩,⟨(R (R Z670 u79 79) u109 109),Z1781,Z2947,(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z1009 82),Z2011,Z3553,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1262,(R (R (R (R (R u45 Z2299 45) u46 46) u47 47) u61 61) u173 173),Z4073⟩,⟨Z459,Z1503,(R Z2749 u119 119),Z459⟩,⟨Z720,(R u98 Z1838 98),Z2994,Z720⟩,⟨Z1069,(R Z2059 u112 112),Z3903,Z1069⟩⟩,⟨⟨Z289,(R u82 Z1322 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4153⟩,⟨Z548,(R Z1551 u126 126),(R u63 Z2814 63),Z548⟩,⟨Z817,(R u34 Z1917 34),Z3071,Z817⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),Z3936,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1187,Z2207,(R (R Z3977 u15 15) u79 79)⟩,⟨Z384,Z1400,Z2678,Z384⟩,⟨(R Z614 u92 92),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2909 u119 119) u128 128),(R Z614 u92 92)⟩,⟨Z961,Z1989,(R u63 Z3243 63),Z961⟩⟩,⟨⟨Z187,Z1224,(R u48 Z2242 48),Z4047⟩,⟨(R u1 Z423 1),Z1483,(R (R Z2724 u61 61) u181 181),(R u1 Z423 1)⟩,⟨Z698,Z1791,Z2957,Z698⟩,⟨Z1038,Z2021,Z3641,Z1038⟩⟩,⟨⟨(R u65 Z237 65),Z1268,(R (R (R Z2378 u109 109) u112 112) u126 126),Z4077⟩,⟨Z497,(R u62 Z1515 62),Z2753,Z497⟩,⟨Z777,Z1850,(R (R Z3016 u114 114) u126 126),Z777⟩,⟨(R Z1074 u81 81),Z2064,Z3913,(R Z1074 u81 81)⟩⟩,⟨⟨Z300,(R u82 Z1334 82),(R Z2615 u179 179),Z4158⟩,⟨(R Z560 u79 79),(R u63 Z1562 63),(R u63 Z2821 63),(R Z560 u79 79)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1938 98),(R (R Z3093 u64 64) u188 188),(R (R Z827 u79 79) u112 112)⟩,⟨(R Z1151 u151 151),(R u98 Z2157 98),Z3944,(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1202,(R Z2217 u123 123),Z4018⟩,⟨Z391,Z1406,Z2682,Z391⟩,⟨Z618,(R u98 Z1739 98),(R (R Z2933 u61 61) u185 185),Z618⟩,⟨(R Z965 u81 81),Z1999,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R Z965 u81 81)⟩⟩,⟨⟨(R Z193 u66 66),Z1228,Z2258,Z4054⟩,⟨(R u65 Z441 65),Z1493,Z2734,(R u65 Z441 65)⟩,⟨Z707,(R Z1796 u97 97),(R Z2961 u123 123),Z707⟩,⟨Z1052,Z2040,Z3848,Z1052⟩⟩,⟨⟨Z249,Z1277,(R (R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64) u176 176),Z4110⟩,⟨(R Z509 u66 66),Z1529,Z2789,(R Z509 u66 66)⟩,⟨(R u48 Z793 48),Z1881,(R u63 Z3024 63),(R u48 Z793 48)⟩,⟨(R u82 Z1103 82),Z2100,(R (R Z3919 u15 15) u79 79),(R u82 Z1103 82)⟩⟩,⟨⟨Z332,(R Z1363 u155 155),Z2623,Z4165⟩,⟨Z565,Z1606,Z2859,Z565⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),(R (R (R Z3119 u92 92) u123 123) u128 128),(R u82 Z907 82)⟩,⟨(R Z1155 u151 151),(R u98 Z2163 98),Z3956,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1213,(R Z2222 u123 123),Z4030⟩,⟨Z398,Z1464,Z2692,Z398⟩,⟨Z652,Z1777,Z2943,Z652⟩,⟨(R u82 Z997 82),(R Z2007 u119 119),Z3496,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1234,(R Z2270 u112 112),Z4062⟩,⟨(R u65 Z449 65),(R Z1497 u95 95),Z2745,(R u65 Z449 65)⟩,⟨Z714,(R u98 Z1828 98),Z2965,Z714⟩,⟨Z1059,Z2047,(R (R Z3897 u15 15) u79 79),Z1059⟩⟩,⟨⟨Z281,(R Z1286 u81 81),Z2488,Z4119⟩,⟨Z541,Z1540,(R (R Z2804 u114 114) u126 126),Z541⟩,⟨(R u48 Z797 48),(R (R Z1899 u97 97) u109 109),(R u63 Z3031 63),(R u48 Z797 48)⟩,⟨(R u82 Z1113 82),(R (R Z2115 u97 97) u109 109),Z3928,(R u82 Z1113 82)⟩⟩,⟨⟨Z345,Z1381,(R (R Z2641 u119 119) u123 123),Z345⟩,⟨Z595,(R (R Z1629 u64 64) u160 160),Z2875,Z595⟩,⟨Z935,Z1958,(R u127 Z3163 127),Z935⟩,⟨Z1167,(R (R Z2193 u47 47) u171 171),(R (R Z3963 u15 15) u79 79),Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1181 u95 95) u119 119),Z2201,(R (R Z3970 u15 15) u79 79)⟩,⟨(R Z352 u79 79),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2646 u119 119) u123 123),(R Z352 u79 79)⟩,⟨Z606,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2906 u119 119) u128 128),Z606⟩,⟨Z952,(R (R Z1984 u47 47) u167 167),(R (R (R u62 (R (R Z3200 u46 46) u61 61) 62) u64 64) u190 190),Z952⟩⟩,⟨⟨Z184,Z1218,Z2233,Z4044⟩,⟨Z403,Z1480,Z2706,Z403⟩,⟨Z671,Z1782,Z2948,Z671⟩,⟨(R u82 Z1012 82),(R u48 Z2013 48),Z3613,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1264,(R (R (R (R (R u45 Z2300 45) u46 46) u47 47) u61 61) u173 173),Z4074⟩,⟨Z486,(R u62 Z1504 62),(R Z2750 u119 119),Z486⟩,⟨Z721,(R u98 Z1839 98),Z2995,Z721⟩,⟨(R Z1070 u81 81),(R Z2061 u112 112),Z3906,(R Z1070 u81 81)⟩⟩,⟨⟨Z293,(R u82 Z1323 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4154⟩,⟨Z554,(R Z1552 u126 126),(R u63 Z2815 63),Z554⟩,⟨Z820,(R u98 Z1932 98),Z3074,Z820⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),Z3937,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1190,Z2209,(R (R Z3978 u15 15) u79 79)⟩,⟨Z386,Z1401,Z2679,Z386⟩,⟨(R Z615 u92 92),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2910 u119 119) u128 128),(R Z615 u92 92)⟩,⟨Z962,Z1991,(R u63 Z3245 63),Z962⟩⟩,⟨⟨(R Z188 u66 66),Z1225,Z2252,Z4048⟩,⟨(R u65 Z434 65),Z1490,(R (R Z2726 u61 61) u181 181),(R u65 Z434 65)⟩,⟨Z700,Z1792,Z2958,Z700⟩,⟨(R Z1044 u17 17),(R u48 Z2026 48),Z3661,(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z238 65),Z1271,(R (R (R Z2379 u109 109) u112 112) u126 126),Z4103⟩,⟨Z498,(R u62 Z1516 62),(R u62 Z2755 62),Z498⟩,⟨Z789,Z1852,(R (R Z3017 u114 114) u126 126),Z789⟩,⟨(R Z1075 u81 81),(R u45 Z2076 45),Z3914,(R Z1075 u81 81)⟩⟩,⟨⟨Z310,(R Z1337 u92 92),(R Z2616 u179 179),Z4160⟩,⟨(R Z561 u79 79),(R u63 Z1566 63),(R u63 Z2823 63),(R Z561 u79 79)⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1942 98),(R (R Z3094 u64 64) u188 188),(R (R Z828 u79 79) u112 112)⟩,⟨(R Z1152 u151 151),(R u98 Z2158 98),Z3946,(R Z1152 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1210,(R Z2219 u123 123),Z4019⟩,⟨Z395,Z1411,Z2683,Z395⟩,⟨(R u45 Z628 45),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2934 u61 61) u185 185),(R u45 Z628 45)⟩,⟨(R Z966 u81 81),Z2002,Z3328,(R Z966 u81 81)⟩⟩,⟨⟨Z194,Z1229,Z2259,Z4059⟩,⟨(R u65 Z443 65),(R Z1494 u95 95),Z2735,(R u65 Z443 65)⟩,⟨Z709,(R u34 Z1810 34),(R Z2962 u123 123),Z709⟩,⟨Z1053,Z2041,Z3866,Z1053⟩⟩,⟨⟨Z275,Z1280,(R (R (R u48 (R (R Z2458 u46 46) u47 47) 48) u64 64) u176 176),Z4111⟩,⟨(R Z510 u66 66),Z1532,Z2795,(R Z510 u66 66)⟩,⟨Z794,Z1882,(R u63 Z3025 63),Z794⟩,⟨(R u82 Z1107 82),Z2106,Z3923,(R u82 Z1107 82)⟩⟩,⟨⟨Z333,(R Z1364 u155 155),Z2624,Z333⟩,⟨Z571,Z1609,Z2862,Z571⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u82 Z910 82)⟩,⟨Z1156,Z2166,Z3957,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1214,Z2223,Z4034⟩,⟨Z399,(R (R Z1469 u61 61) u157 157),(R Z2696 u114 114),Z399⟩,⟨(R (R Z666 u79 79) u109 109),Z1778,Z2944,(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z999 82),(R Z2008 u119 119),Z3517,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1235,(R Z2271 u112 112),Z4063⟩,⟨(R u65 Z450 65),Z1498,Z2746,(R u65 Z450 65)⟩,⟨Z716,(R u98 Z1829 98),(R u62 Z2966 62),Z716⟩,⟨Z1063,Z2053,Z3900,Z1063⟩⟩,⟨⟨Z282,(R u18 Z1290 18),Z2499,Z4120⟩,⟨Z542,(R Z1548 u126 126),(R (R Z2805 u114 114) u126 126),Z542⟩,⟨(R Z798 u15 15),(R (R Z1900 u97 97) u109 109),(R u63 Z3035 63),(R Z798 u15 15)⟩,⟨(R u82 Z1114 82),(R (R Z2116 u97 97) u109 109),Z3929,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1388 u92 92) u95 95),(R (R Z2642 u119 119) u123 123),(R Z347 u79 79)⟩,⟨Z596,(R (R Z1630 u64 64) u160 160),Z2897,Z596⟩,⟨Z948,Z1961,(R u127 Z3165 127),Z948⟩,⟨(R Z1176 u95 95),(R (R Z2195 u47 47) u171 171),(R (R Z3964 u15 15) u79 79),(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1182,Z2203,(R (R Z3975 u15 15) u79 79)⟩,⟨Z353,(R (R Z1393 u95 95) u123 123),Z2647,Z353⟩,⟨(R Z612 u92 92),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z2907 u119 119) u128 128),(R Z612 u92 92)⟩,⟨Z953,Z1985,(R (R (R u62 (R (R Z3201 u46 46) u61 61) 62) u64 64) u190 190),Z953⟩⟩,⟨⟨Z185,Z1222,(R u48 Z2236 48),Z4045⟩,⟨Z404,Z1481,(R (R Z2721 u61 61) u181 181),Z404⟩,⟨(R (R Z694 u46 46) u142 142),Z1789,Z2955,(R (R Z694 u46 46) u142 142)⟩,⟨(R Z1021 u92 92),(R u48 Z2019 48),Z3632,(R Z1021 u92 92)⟩⟩,⟨⟨(R u65 Z232 65),Z1265,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z4075⟩,⟨Z489,(R u62 Z1510 62),Z2751,Z489⟩,⟨Z722,(R u98 Z1840 98),Z3001,Z722⟩,⟨(R Z1071 u81 81),(R Z2062 u112 112),Z3907,(R Z1071 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1331 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4155⟩,⟨Z558,(R u63 Z1557 63),(R u63 Z2817 63),Z558⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1936 98),Z3075,(R (R Z825 u79 79) u112 112)⟩,⟨Z1126,(R u98 Z2152 98),Z3938,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1191,Z2211,(R (R Z3979 u15 15) u79 79)⟩,⟨Z387,Z1403,Z2680,Z387⟩,⟨(R Z616 u92 92),(R u98 Z1735 98),(R Z2911 u128 128),(R Z616 u92 92)⟩,⟨Z963,Z1993,(R (R (R u63 (R (R Z3247 u47 47) u61 61) 63) u64 64) u191 191),Z963⟩⟩,⟨⟨(R Z190 u66 66),Z1226,Z2253,Z4050⟩,⟨(R u65 Z437 65),Z1491,Z2732,(R u65 Z437 65)⟩,⟨Z701,(R Z1794 u97 97),(R Z2959 u123 123),Z701⟩,⟨(R Z1048 u17 17),(R u48 Z2029 48),Z3756,(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z239 65),Z1273,(R u127 Z2425 127),Z4108⟩,⟨(R Z506 u66 66),Z1527,Z2782,(R Z506 u66 66)⟩,⟨(R u48 Z790 48),(R u45 Z1866 45),(R u63 Z3019 63),(R u48 Z790 48)⟩,⟨Z1076,Z2093,Z3916,Z1076⟩⟩,⟨⟨Z329,Z1341,(R Z2619 u179 179),Z4162⟩,⟨(R Z563 u79 79),(R u63 Z1568 63),(R u63 Z2824 63),(R Z563 u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1943 98),Z3111,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1153 u151 151),(R u98 Z2160 98),Z3949,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1211,(R Z2220 u123 123),Z4028⟩,⟨Z396,Z1413,Z2690,Z396⟩,⟨(R u45 Z637 45),Z1746,(R (R Z2935 u61 61) u185 185),(R u45 Z637 45)⟩,⟨(R Z967 u81 81),(R Z2005 u119 119),Z3473,(R Z967 u81 81)⟩⟩,⟨⟨(R u1 Z206 1),Z1230,Z2265,Z4060⟩,⟨(R u65 Z446 65),(R Z1495 u95 95),Z2736,(R u65 Z446 65)⟩,⟨Z710,(R u98 Z1826 98),Z2963,Z710⟩,⟨Z1057,Z2043,Z3895,Z1057⟩⟩,⟨⟨Z276,(R Z1282 u81 81),(R (R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64) u176 176),Z4112⟩,⟨Z512,Z1534,(R (R Z2800 u114 114) u126 126),Z512⟩,⟨(R u48 Z795 48),Z1888,(R u63 Z3029 63),(R u48 Z795 48)⟩,⟨(R u82 Z1108 82),(R (R Z2111 u97 97) u109 109),Z3924,(R u82 Z1108 82)⟩⟩,⟨⟨Z336,(R Z1366 u155 155),Z2630,Z336⟩,⟨Z575,Z1623,Z2863,Z575⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1950 98),(R (R (R Z3122 u92 92) u123 123) u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1158,Z2170,Z3958,Z1158⟩⟩⟩,⟨⟨⟨Z139,Z1215,(R u48 Z2224 48),Z4035⟩,⟨Z400,(R (R Z1470 u61 61) u157 157),(R Z2697 u114 114),Z400⟩,⟨(R (R Z667 u79 79) u109 109),Z1779,Z2945,(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1000 82),(R Z2009 u119 119),Z3524,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1248,(R Z2275 u112 112),Z4067⟩,⟨(R u65 Z452 65),(R Z1499 u95 95),(R Z2747 u119 119),(R u65 Z452 65)⟩,⟨Z718,(R u98 Z1836 98),(R u62 Z2978 62),Z718⟩,⟨Z1064,Z2056,Z3901,Z1064⟩⟩,⟨⟨Z287,(R u18 Z1303 18),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4121⟩,⟨Z546,(R Z1549 u126 126),(R u63 Z2808 63),Z546⟩,⟨Z814,(R (R Z1903 u97 97) u109 109),(R u63 Z3036 63),Z814⟩,⟨(R u82 Z1115 82),(R u34 Z2137 34),Z3934,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z348 u79 79),(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2643 u119 119),(R Z348 u79 79)⟩,⟨Z598,(R (R Z1631 u64 64) u160 160),Z2898,Z598⟩,⟨Z949,(R (R Z1979 u47 47) u167 167),(R (R Z3175 u109 109) u126 126),Z949⟩,⟨(R (R Z1177 u95 95) u119 119),Z2197,(R (R Z3965 u15 15) u79 79),(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1184,Z2205,(R (R Z3976 u15 15) u79 79)⟩,⟨Z383,Z1398,Z2652,Z383⟩,⟨Z613,(R (R Z1656 u95 95) u128 128),(R Z2908 u119 119),Z613⟩,⟨Z960,Z1986,(R u63 Z3241 63),Z960⟩⟩,⟨⟨Z186,Z1223,(R u48 Z2241 48),Z4046⟩,⟨Z405,Z1482,(R (R Z2722 u61 61) u181 181),Z405⟩,⟨(R (R Z695 u46 46) u142 142),Z1790,Z2956,(R (R Z695 u46 46) u142 142)⟩,⟨Z1023,(R u48 Z2020 48),Z3639,Z1023⟩⟩,⟨⟨(R u65 Z233 65),Z1267,(R (R (R Z2376 u109 109) u112 112) u126 126),Z4076⟩,⟨Z491,(R u62 Z1513 62),(R Z2752 u119 119),Z491⟩,⟨Z723,(R u98 Z1841 98),Z3007,Z723⟩,⟨(R Z1072 u81 81),(R Z2063 u112 112),Z3912,(R Z1072 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1332 82),Z2594,Z4156⟩,⟨(R Z559 u79 79),(R u63 Z1560 63),(R u63 Z2820 63),(R Z559 u79 79)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1937 98),(R (R Z3092 u64 64) u188 188),(R (R Z826 u79 79) u112 112)⟩,⟨Z1129,(R u98 Z2154 98),(R (R Z3940 u15 15) u79 79),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1192,Z2214,Z4017⟩,⟨Z388,Z1404,Z2681,Z388⟩,⟨(R Z617 u92 92),(R u98 Z1736 98),Z2912,(R Z617 u92 92)⟩,⟨(R Z964 u81 81),Z1997,(R u127 Z3255 127),(R Z964 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),Z1227,Z2257,Z4053⟩,⟨(R u65 Z440 65),Z1492,Z2733,(R u65 Z440 65)⟩,⟨Z703,(R Z1795 u97 97),(R Z2960 u123 123),Z703⟩,⟨Z1051,(R u48 Z2031 48),Z3774,Z1051⟩⟩,⟨⟨Z244,Z1274,(R (R (R Z2430 u79 79) u109 109) u112 112),Z4109⟩,⟨(R Z507 u66 66),Z1528,Z2783,(R Z507 u66 66)⟩,⟨(R u48 Z792 48),(R Z1875 u33 33),(R u63 Z3023 63),(R u48 Z792 48)⟩,⟨(R u18 Z1077 18),Z2094,Z3918,(R u18 Z1077 18)⟩⟩,⟨⟨Z330,Z1356,(R Z2620 u179 179),Z4163⟩,⟨(R Z564 u79 79),(R u63 Z1571 63),(R u63 Z2826 63),(R Z564 u79 79)⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128),(R u82 Z906 82)⟩,⟨(R Z1154 u151 151),(R u98 Z2161 98),Z3955,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1212,(R Z2221 u123 123),Z4029⟩,⟨Z397,Z1447,Z2691,Z397⟩,⟨Z650,Z1763,(R (R Z2938 u61 61) u185 185),Z650⟩,⟨(R u18 Z981 18),Z2006,Z3488,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1231,Z2269,Z4061⟩,⟨(R u65 Z447 65),(R Z1496 u95 95),Z2744,(R u65 Z447 65)⟩,⟨Z713,(R u98 Z1827 98),(R Z2964 u123 123),Z713⟩,⟨Z1058,Z2044,Z3896,Z1058⟩⟩,⟨⟨Z277,(R Z1285 u81 81),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z4118⟩,⟨Z522,Z1538,(R (R Z2801 u114 114) u126 126),Z522⟩,⟨(R u48 Z796 48),Z1894,(R u63 Z3030 63),(R u48 Z796 48)⟩,⟨(R u82 Z1109 82),(R (R Z2112 u97 97) u109 109),Z3925,(R u82 Z1109 82)⟩⟩,⟨⟨Z342,(R Z1367 u155 155),Z2636,Z342⟩,⟨Z593,(R (R Z1628 u64 64) u160 160),Z2869,Z593⟩,⟨Z917,Z1955,(R u127 Z3161 127),Z917⟩,⟨Z1161,(R (R Z2191 u47 47) u171 171),Z3959,Z1161⟩⟩⟩,⟨⟨⟨Z172,Z1216,(R u48 Z2229 48),Z4038⟩,⟨Z401,(R (R Z1471 u61 61) u157 157),(R Z2699 u114 114),Z401⟩,⟨(R (R Z668 u79 79) u109 109),Z1780,Z2946,(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z1008 82),(R Z2010 u119 119),Z3525,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1259 u17 17),(R (R (R (R (R u45 Z2297 45) u46 46) u47 47) u61 61) u173 173),Z4068⟩,⟨Z455,Z1500,(R Z2748 u119 119),Z455⟩,⟨Z719,(R u98 Z1837 98),(R Z2989 u50 50),Z719⟩,⟨Z1065,(R Z2058 u112 112),Z3902,Z1065⟩⟩,⟨⟨Z288,(R u82 Z1319 82),Z2525,Z4122⟩,⟨Z547,(R Z1550 u126 126),(R u63 Z2811 63),Z547⟩,⟨Z815,(R (R Z1904 u97 97) u109 109),(R u63 Z3037 63),Z815⟩,⟨(R u82 Z1119 82),(R u98 Z2145 98),Z3935,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z350 u79 79),(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2644 u123 123),(R Z350 u79 79)⟩,⟨Z600,Z1646,Z2901,Z600⟩,⟨Z950,(R (R Z1982 u47 47) u167 167),(R (R (R u62 (R (R Z3198 u46 46) u61 61) 62) u64 64) u190 190),Z950⟩,⟨(R (R Z1179 u95 95) u119 119),Z2198,(R (R Z3966 u15 15) u79 79),(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
