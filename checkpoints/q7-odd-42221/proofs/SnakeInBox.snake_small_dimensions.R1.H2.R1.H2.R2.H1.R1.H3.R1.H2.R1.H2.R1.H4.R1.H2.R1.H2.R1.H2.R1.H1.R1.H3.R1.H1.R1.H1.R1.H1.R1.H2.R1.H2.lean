import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2444095 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044950) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8120508441) (lf 12986944728738600517664) (lf 3522841)) (node (lf 29139004465171) (lf 56630687899719) (lf 128108608659657) (lf 3490135)) (node (lf 1826975) (lf 53331750363153) (lf 110621361574202983892762670) (lf 15033171975)) (node (lf 11611234467) (lf 1794139) (lf 1711436586065690716) (lf 136350985551916))) (node (node (node (lf 73735) (lf 136354877866086) (lf 73735) (lf 73735)) (lf 12685058221) (lf 7181475939) (lf 3457325)) (node (lf 99516339626117) (lf 128106595131529) (lf 16040960235) (lf 3359079)) (node (lf 10805813393) (lf 51132995510293) (lf 13577312605488510992464) (lf 125354526933016)) (node (lf 130304812884139) (lf 53332555767837) (lf 14093884496544365527102) (lf 14227767363))) (node (node (lf 86321394720901) (lf 17248526513) (lf 129757741613220) (lf 3227973)) (node (lf 1269787) (lf 1925339) (lf 68726792429645) (lf 3252619)) (node (lf 55528357437477) (lf 1540295950055694406) (lf 9445818464107209818288) (lf 125354795368476)) (node (lf 1958063) (lf 139103322218701) (lf 141304224751841) (lf 131954818023496))) (node (node (lf 1187857) (lf 55530236715013) (lf 62129454243881) (lf 3342667)) (node (lf 121506572230805) (lf 14832738445) (lf 139104127590605) (lf 3539325)) (node (lf 1026919682631049378) (lf 48933972287513) (lf 2039929) (lf 15435874344)) (node (lf 1080961229026328720) (lf 69825498701911) (lf 3350935) (lf 16644694136)))) (node (node (node (node (lf 4630585349) (lf 125359358771296) (lf 4630585349) (lf 4630585349)) (lf 12617859226) (lf 123710025212121) (lf 3227941)) (node (lf 46731190542357) (lf 13826064583) (lf 136905372803301) (lf 3408225)) (node (lf 53328528777241) (lf 101553901283135817486237712) (lf 132507192058031) (lf 16643981319)) (node (lf 26941055131685) (lf 14832853147) (lf 1711436585126035516) (lf 109963242962996))) (node (node (node (lf 40134926082057) (lf 138554572243056) (lf 40134926082057) (lf 40134926082057)) (lf 16980091053) (lf 1876069) (lf 3473717)) (node (lf 954848893111279748) (lf 8560262138234951729288) (lf 62129722712165) (lf 3506535)) (node (lf 15100813465) (lf 1531272257522401300) (lf 13577312604388730732592) (lf 138548666662936)) (node (lf 8707709976289488486564) (lf 68725718556749) (lf 17181958366) (lf 15435874371))) (node (node (lf 112711552966797) (lf 17181409440) (lf 13208400242012188368994) (lf 3227975)) (node (lf 119857371906203) (lf 7315529805) (lf 132507057873125) (lf 3449251)) (node (lf 55528894341157) (lf 66526426882133) (lf 974947) (lf 138548935098396)) (node (lf 26941055115281) (lf 121510330736797) (lf 17249050849) (lf 14227767375))) (node (node (lf 3288473609) (lf 97926681079912863791333380) (lf 66528037642341) (lf 3293521)) (node (lf 8117414157133615939732) (lf 647239) (lf 8855504637150434525356) (lf 3441023)) (node (lf 1892515) (lf 123709622493385) (lf 140754200363224) (lf 17046683688)) (node (lf 4094074917) (lf 69825364418591) (lf 3514795) (lf 17047347326)))) (node (node (node (node (lf 4630814725) (lf 138553498501216) (lf 4630814725) (lf 4630814725)) (lf 68723570810925) (lf 141302345474209) (lf 3522857)) (node (lf 46732801187861) (lf 57729259987013) (lf 1080992019110461640) (lf 3514795)) (node (lf 88521357631641) (lf 123709085524113) (lf 8855513644349823500462) (lf 94568200896536)) (node (lf 90673421238059478307651620) (lf 1810525) (lf 140754468700348) (lf 12080300084))) (node (node (node (lf 110511187435657) (lf 139654889193596) (lf 110511187435657) (lf 110511187435657)) (lf 16980091061) (lf 13134550210374361710628) (lf 3277117)) (node (lf 1253401) (lf 745551) (lf 59930565189677) (lf 3375473)) (node (lf 11476967587) (lf 121510599237781) (lf 141303419347177) (lf 98966515908636)) (node (lf 4228259887) (lf 139103322218715) (lf 141304359002353) (lf 17046683715))) (node (node (lf 647215) (lf 565315) (lf 130857454854342) (lf 3424585)) (node (lf 33537319477269) (lf 5167947789) (lf 130307900350637) (lf 3187075)) (node (lf 99517413499043) (lf 53332287348761) (lf 811059) (lf 548904)) (node (lf 11215841098488869093392) (lf 8265136760400524181660) (lf 9482770506747171700960) (lf 15034081376))) (node (node (lf 5436219409) (lf 117111478853765) (lf 66527500738601) (lf 3424597)) (node (lf 4228128799) (lf 1695943) (lf 62129856929895) (lf 10469212167)) (node (lf 7046766629) (lf 119311307448473) (lf 140754200363224) (lf 11543371820)) (node (lf 103366241058964) (lf 1144036915530023070) (lf 3178765) (lf 126458065109076)))) (node (node (node (node (lf 13221601413) (lf 136354743648356) (lf 13221601413) (lf 13221601413)) (lf 1548469) (lf 9445746397716005126304) (lf 3309867)) (node (lf 117108525703317) (lf 99135754527523827993837576) (lf 7449976939) (lf 3424613)) (node (lf 15100813471) (lf 1794261) (lf 62129856913489) (lf 13892780056)) (node (lf 97318390292621) (lf 68725718605909) (lf 69826438225983) (lf 131953475846196))) (node (node (lf 24740957921293) (lf 139100905971885) (lf 128108474179749) (lf 3350935)) (node (lf 10805780629) (lf 1794253) (lf 62129722662957) (lf 3482023)) (node (lf 55528088969251) (lf 1540282755513507910) (lf 141303419314353) (lf 13892812828)) (node (lf 1450159) (lf 139103053766813) (lf 17249067257) (lf 13422477384))) (node (node (lf 1433759) (lf 46734412161093) (lf 57731273498697) (lf 3195211)) (node (lf 85837127663781805736280084) (lf 15906513101) (lf 132507057823917) (lf 3416479)) (node (lf 125906229502117) (lf 53332287332425) (lf 8121147479) (lf 14227767336)) (node (lf 11879686289) (lf 9298167940976408625308) (lf 3227907) (lf 15436734566))) (node (node (lf 11879587985) (lf 954875284611965060) (lf 62129453998121) (lf 3359063)) (node (lf 1319071) (lf 53331750395977) (lf 69826572574767) (lf 13422362631)) (node (lf 1400875) (lf 136904298930329) (lf 8389615707) (lf 123156845821996)) (node (lf 103366241058964) (lf 53332690018385) (lf 3260687) (lf 139652204838996))))) (node (node (node (node (node (lf 1335429) (lf 16643981398) (lf 1335429) (lf 1335429)) (lf 1540266) (lf 12986944728738600452128) (lf 3522845)) (node (lf 46731190509587) (lf 98530627489893313900199942) (lf 136905372803303) (lf 3359067)) (node (lf 1318945) (lf 62127843385361) (lf 132507192090855) (lf 15301640199)) (node (lf 15772000427) (lf 12765696389844770185242) (lf 1711436586065690684) (lf 138550008840236))) (node (node (node (lf 581639) (lf 138553901154406) (lf 581639) (lf 581639)) (lf 12685058205) (lf 6778806307) (lf 3522861)) (node (lf 117108525670533) (lf 8560262142083443769540) (lf 15906726059) (lf 3408231)) (node (lf 15100813469) (lf 1531274456747122756) (lf 13577312605488510992432) (lf 126454038577176)) (node (lf 130303739125901) (lf 68725987057741) (lf 14093884494345342271550) (lf 704579))) (node (node (lf 95117487743109) (lf 17248526497) (lf 1062977070777794724) (lf 3342661)) (node (lf 50029859659795) (lf 128657491869900) (lf 68726792429613) (lf 3375481)) (node (lf 29139809902597) (lf 1777753) (lf 9445818464106941382832) (lf 126454307012636)) (node (lf 1450033) (lf 123709890863261) (lf 17249050873) (lf 136352864600136))) (node (node (lf 2214731789) (lf 55531042086981) (lf 66527500755017) (lf 3178833)) (node (lf 121506572230797) (lf 15906480269) (lf 139104127590573) (lf 3359103)) (node (lf 1026915284114751620) (lf 66526426865689) (lf 8121032793) (lf 16107044904)) (node (lf 3557187603) (lf 53332690001951) (lf 3416479) (lf 16912449615)))) (node (node (node (node (lf 1409392645) (lf 126458870415456) (lf 1409392645) (lf 1409392645)) (lf 1392794) (lf 123710025212113) (lf 3408169)) (node (lf 46730922074117) (lf 15436726471) (lf 132506789388489) (lf 3440993)) (node (lf 53328528777233) (lf 132505178579145) (lf 140203907735727) (lf 16912449543)) (node (lf 33538393350181) (lf 1827035) (lf 139104127525053) (lf 12080242740))) (node (node (node (lf 79791760533807327459983364) (lf 139654083887216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16980091037) (lf 57731139264581) (lf 3506485)) (node (lf 954862087519248516) (lf 8560262142083443769480) (lf 68727060930667) (lf 3359083)) (node (lf 15100813457) (lf 1531274456545656852) (lf 132507192107217) (lf 139648178307096)) (node (lf 8707709976289488486540) (lf 51132995575837) (lf 140754603065566) (lf 16107044931))) (node (node (lf 918828892453707908) (lf 140750106263712) (lf 13208400238713586335814) (lf 3342663)) (node (lf 1286173) (lf 5436448781) (lf 139104396091627) (lf 3473785)) (node (lf 55528357404677) (lf 48934106603545) (lf 974899) (lf 139648446742556)) (node (lf 62125695672361) (lf 139103053717661) (lf 17249018097) (lf 14228774996))) (node (node (lf 5435957257) (lf 97926681115943859833552900) (lf 62129454227529) (lf 3342673)) (node (lf 8117414157133615939724) (lf 778319) (lf 9298240007368015970476) (lf 3473791)) (node (lf 1892527) (lf 136904298930389) (lf 17181909224) (lf 98967589650476)) (node (lf 3557072917) (lf 140202833862875) (lf 3547567) (lf 14227783764)))) (node (node (node (node (lf 10000343173) (lf 139653010145376) (lf 10000343173) (lf 10000343173)) (lf 68723570810909) (lf 123709622460577) (lf 3162411)) (node (lf 46732801122309) (lf 48933703852101) (lf 1117024664621465800) (lf 3539297)) (node (lf 10805829789) (lf 132505178546321) (lf 9372026984762365821102) (lf 98966247473176)) (node (lf 90673421184014633310388236) (lf 53332555817045) (lf 1153060608667254972) (lf 123157382692916))) (node (node (lf 83572548509828) (lf 12684992669) (lf 13134568224772871192612) (lf 3326269)) (node (lf 2214797333) (lf 876623) (lf 68726792478765) (lf 3408241)) (node (lf 1400995) (lf 990910679573102740) (lf 132507057856689) (lf 10469531676)) (node (lf 7449485359) (lf 123709890977949) (lf 17249067261) (lf 13422420040))) (node (node (lf 9961593105864873607174) (lf 581699) (lf 1908841) (lf 3457353)) (node (lf 51129505521685) (lf 7315628109) (lf 139104127639725) (lf 3219847)) (node (lf 125905692565667) (lf 66526426882121) (lf 1666398940256026674) (lf 13422362664)) (node (lf 11879702701) (lf 9298167940976811344028) (lf 3162371) (lf 15301640271))) (node (node (lf 11879456909) (lf 125907571875973) (lf 57731139051561) (lf 3473749)) (node (lf 6375612447) (lf 1827023) (lf 69826572574827) (lf 327687)) (node (lf 3288670217) (lf 136903762026649) (lf 140754200363224) (lf 13892943916)) (node (lf 12617949348) (lf 1843297) (lf 3162383) (lf 131955623329876)))) (node (node (node (node (lf 11074183301) (lf 138553766936676) (lf 11074183301) (lf 11074183301)) (lf 1548461) (lf 9445746397715736690848) (lf 3326251)) (node (lf 99516071190661) (lf 99135754527527676485877768) (lf 7449960547) (lf 3457381)) (node (lf 88521223381137) (lf 1786068) (lf 62129856716849) (lf 116558433779736)) (node (lf 130304007577771) (lf 51133398294557) (lf 14093884496544902529118) (lf 136351522422836))) (node (node (lf 24740957888517) (lf 139100905971869) (lf 129757943210180) (lf 3547567)) (node (lf 14563877013) (lf 1925325) (lf 68727060930637) (lf 3506545)) (node (lf 55528357404707) (lf 1540295950055702615) (lf 132506789224625) (lf 116558702215196)) (node (lf 16040468655) (lf 123709890928845) (lf 17249067249) (lf 123158724870216))) (node (node (lf 1695903) (lf 55530505183301) (lf 57731273498665) (lf 3244363)) (node (lf 88521223397525) (lf 14832738501) (lf 139104396091597) (lf 3441021)) (node (lf 125905692565637) (lf 66526963769429) (lf 8523800679) (lf 704552)) (node (lf 16174686381) (lf 1826911) (lf 3252619) (lf 16107044943))) (node (node (lf 7674638256168252833928) (lf 1026932878649892996) (lf 66527500509225) (lf 3408215)) (node (lf 14966595743) (lf 62127843418185) (lf 69826438324327) (lf 1695751)) (node (lf 58826892337187) (lf 136903761928345) (lf 8523833451) (lf 125355869110316)) (node (lf 3557105689) (lf 53332689952801) (lf 3293455) (lf 15033172054))))) (node (node (node (node (node (lf 1327236) (lf 16912449622) (lf 1327236) (lf 1327236)) (lf 1540250) (lf 12986944728738332016672) (lf 3178785)) (node (lf 46732801122323) (lf 98531217785703672605851654) (lf 132506789404873) (lf 3318163)) (node (lf 53328528793629) (lf 62128917192721) (lf 140203907735787) (lf 15435874311)) (node (lf 1053937981860438178) (lf 14967087323) (lf 1711436586065559612) (lf 139649520484396))) (node (node (node (lf 1122313) (lf 139653412798566) (lf 1122313) (lf 1122313)) (lf 16980091061) (lf 7181492323) (lf 3178801)) (node (lf 117110136348821) (lf 7969930299079227113608) (lf 16040943787) (lf 3424615)) (node (lf 10805780625) (lf 12544200349672429617172) (lf 111225344864161882050265136) (lf 131951596797976)) (node (lf 130304812916909) (lf 53332555702301) (lf 140754603065566) (lf 15033172035))) (node (node (lf 95118293082253) (lf 12617908384) (lf 1892455) (lf 3162439)) (node (lf 10671595675) (lf 1679437) (lf 59930162339885) (lf 3408249)) (node (lf 55528894308389) (lf 53332287348821) (lf 9445818463007429755056) (lf 131951865233436)) (node (lf 62125695688749) (lf 139103322218653) (lf 141304224686305) (lf 138551887888456))) (node (node (lf 5435957261) (lf 55531042021381) (lf 66527500754985) (lf 3211601)) (node (lf 121508719730837) (lf 8707854109071898083468) (lf 130307497500845) (lf 3383707)) (node (lf 1026919682631049348) (lf 66526963769417) (lf 1693419988264484952) (lf 16643981352)) (node (lf 1482805) (lf 69825498701855) (lf 3449251) (lf 16913129596)))) (node (node (node (node (lf 2483200005) (lf 131956428636256) (lf 2483200005) (lf 2483200005)) (lf 1548349) (lf 123710025179297) (lf 3424553)) (node (lf 46732801155093) (lf 1646665) (lf 136904835899593) (lf 3473761)) (node (lf 53328528744465) (lf 132506252353741) (lf 140203773485287) (lf 85772107743256)) (node (lf 59927477755949) (lf 14967070875) (lf 140754468831452) (lf 13893009460))) (node (node (node (lf 84122371432581) (lf 138555109113976) (lf 84122371432581) (lf 84122371432581)) (lf 12685058221) (lf 13134568226422340206660) (lf 3522869)) (node (lf 1302681) (lf 8560262142083443753096) (lf 62129722712109) (lf 3211631)) (node (lf 2885984291) (lf 14832836821) (lf 132507192074417) (lf 10469310492)) (node (lf 8707709976289488437388) (lf 68725718556701) (lf 17114710238) (lf 16643981379))) (node (node (lf 647185) (lf 17181311136) (lf 13208400242012188368966) (lf 3375433)) (node (lf 15944730714125) (lf 6241755205) (lf 132507057873069) (lf 3506553)) (node (lf 55528894275589) (lf 53332287348809) (lf 1007715) (lf 11543085096)) (node (lf 62125695672337) (lf 139103053652125) (lf 17249018081) (lf 704591))) (node (node (lf 3288604689) (lf 125907840344261) (lf 62129454227497) (lf 3375445)) (node (lf 8117414157133615890572) (lf 909391) (lf 9298226494919463764140) (lf 3506559)) (node (lf 15436464290) (lf 123709622493337) (lf 17181909208) (lf 11543273516)) (node (lf 33538661720085) (lf 140202833862815) (lf 3383707) (lf 123159530176596)))) (node (node (node (node (lf 11074084997) (lf 126459138850916) (lf 11074084997) (lf 11074084997)) (lf 68723570745373) (lf 9445746397716005191888) (lf 3195179)) (node (lf 86321931657349) (lf 44535120437257) (lf 1117024664621449416) (lf 3375461)) (node (lf 10805829785) (lf 8265082710607389065360) (lf 1974385) (lf 109961363914776)) (node (lf 90673421238059478307602444) (lf 68725987057755) (lf 139104060407996) (lf 125356405981236))) (node (node (lf 109960827576452) (lf 16980091053) (lf 13134568226422339960868) (lf 3211583)) (node (lf 1677893641) (lf 12175328519692063703106) (lf 68727060930661) (lf 3441009)) (node (lf 1351717) (lf 52232775721031) (lf 141303419347153) (lf 109961632350236)) (node (lf 7449600047) (lf 139103053766869) (lf 141304358969585) (lf 13893173320))) (node (node (lf 1302673) (lf 811075) (lf 62129454243941) (lf 3490121)) (node (lf 51129237020685) (lf 14027432133) (lf 139104396091621) (lf 3375485)) (node (lf 125906229436579) (lf 48934106505241) (lf 8523817079) (lf 647208)) (node (lf 132503030849709) (lf 9298167940976811278492) (lf 3187075) (lf 15302516836))) (node (node (lf 11879456905) (lf 125908377247941) (lf 66528037642313) (lf 3490133)) (node (lf 6375858207) (lf 1958095) (lf 69826572574823) (lf 11543085063)) (node (lf 7046832169) (lf 136904298930377) (lf 8523849851) (lf 116559775957036)) (node (lf 12617949332) (lf 53332690051161) (lf 3211535) (lf 136353669906516)))) (node (node (node (node (lf 13221798021) (lf 139653278580836) (lf 13221798021) (lf 13221798021)) (lf 1548445) (lf 9445746396616225063072) (lf 3391789)) (node (lf 117108257235077) (lf 99135754527527676485861384) (lf 7449960491) (lf 3506533)) (node (lf 10805813401) (lf 1744981) (lf 62129722695761) (lf 10201251864)) (node (lf 103915460059301) (lf 53332555767885) (lf 14093884496544902529086) (lf 138550545711156))) (node (node (lf 42334217805837) (lf 139100905906333) (lf 129757943210148) (lf 3178821)) (node (lf 14563942553) (lf 1794255) (lf 68727060930605) (lf 3539313)) (node (lf 55528894275619) (lf 1540295949653041222) (lf 9445818464107210014928) (lf 10469687324)) (node (lf 1433771) (lf 139103322218709) (lf 17249067233) (lf 125357748158536))) (node (node (lf 1695919) (lf 55531042054213) (lf 66528037642343) (lf 3260747)) (node (lf 88521223397517) (lf 15906480325) (lf 139104396091565) (lf 3473789)) (node (lf 125906229436549) (lf 53332287332377) (lf 8523800663) (lf 15033172008)) (node (lf 132503030833297) (lf 53332690034775) (lf 3285391) (lf 16107823216))) (node (node (lf 1220629) (lf 1026937276964839556) (lf 132506789404901) (lf 3424599)) (node (lf 1302683) (lf 62128917192781) (lf 69826438291503) (lf 14227767303)) (node (lf 1342130966160039970) (lf 1117015867454554312) (lf 8523833435) (lf 126455380754476)) (node (lf 8120606761) (lf 12986944728738600517712) (lf 3326223) (lf 15301640278))))) (node (node (node (node (node (lf 1089541) (lf 17046683734) (lf 1089541) (lf 1089541)) (lf 12617859226) (lf 12986944727638820388896) (lf 3211553)) (node (lf 29139004497941) (lf 98531217821735768159698950) (lf 136904835915977) (lf 3375457)) (node (lf 53328528793625) (lf 101553310987325458780586000) (lf 140203907735783) (lf 16107044871)) (node (lf 1417261) (lf 1810651) (lf 14020088513050138345532) (lf 12080144436))) (node (node (node (lf 40134926016521) (lf 136355548954736) (lf 40134926016521) (lf 40134926016521)) (lf 12684992669) (lf 6913024035) (lf 3424565)) (node (lf 117110136283269) (lf 8560226109437932765320) (lf 1941613) (lf 3457383)) (node (lf 123705863905425) (lf 1531274456747122708) (lf 13577312605488242360368) (lf 136349643374616)) (node (lf 6936768500368374268044) (lf 68725987057693) (lf 17181958382) (lf 15301640259))) (node (node (lf 95118293049477) (lf 17181409456) (lf 108203214782563847118798918) (lf 3211591)) (node (lf 14698127515) (lf 5436448837) (lf 68726792233005) (lf 3424633)) (node (lf 55528088969221) (lf 48934106603593) (lf 1007735) (lf 136349911810076)) (node (lf 62125695688745) (lf 139103053717709) (lf 17249050865) (lf 139651399532616))) (node (node (lf 2214731785) (lf 97926090784102505085681668) (lf 57731273269289) (lf 3244369)) (node (lf 6936696433977169445004) (lf 663631) (lf 139104127393965) (lf 3408255)) (node (lf 1433763) (lf 53332287234073) (lf 141303956185305) (lf 16912449576)) (node (lf 3557187605) (lf 69825364451415) (lf 3482023) (lf 17046683727)))) (node (node (node (node (lf 4630683653) (lf 136354475212896) (lf 4630683653) (lf 4630683653)) (lf 33538661785629) (lf 141302345474257) (lf 3506473)) (node (lf 29139004465157) (lf 44535120453701) (lf 136905372803273) (lf 3490145)) (node (lf 10625473221738958618640) (lf 132506252353737) (lf 140203773452463) (lf 10200875032)) (node (lf 59927477723173) (lf 1794203) (lf 140754468831420) (lf 116560312827956))) (node (node (node (lf 110511187370117) (lf 139654620758136) (lf 110511187370117) (lf 110511187370117)) (lf 12685058205) (lf 13134568226422340206628) (lf 3244349)) (node (lf 1294488) (lf 647245) (lf 68726792478821) (lf 3285391)) (node (lf 1351843) (lf 14564368581) (lf 132507191877809) (lf 94568469331996)) (node (lf 1433647) (lf 123709890978005) (lf 141304359002361) (lf 16912449603))) (node (node (lf 647199) (lf 140750106263712) (lf 16040927463) (lf 3408201)) (node (lf 18143888187405) (lf 7315497029) (lf 139104127639781) (lf 3539321)) (node (lf 88253503491431971867082756) (lf 66526963769431) (lf 1007667) (lf 12080021544)) (node (lf 62125695639569) (lf 9298167940976811344076) (lf 17248952545) (lf 1695830))) (node (node (lf 5436088337) (lf 125908377215173) (lf 66527500738633) (lf 3391829)) (node (lf 1302559) (lf 1712335) (lf 1957999) (lf 10200743943)) (node (lf 3288670245) (lf 136903762026697) (lf 16712007896) (lf 109962706092076)) (node (lf 11363464594523139899412) (lf 1008928926708908190) (lf 3227913) (lf 125358553464916)))) (node (node (node (node (lf 13221568645) (lf 131956697071716) (lf 13221568645) (lf 13221568645)) (lf 1423171020843745308) (lf 9445746397716005191840) (lf 3244331)) (node (lf 99516339658901) (lf 99135754527527676485877828) (lf 1925227) (lf 3391845)) (node (lf 123705863954585) (lf 8855446076609906966672) (lf 62129856946257) (lf 10201194520)) (node (lf 97318390292645) (lf 53332555816989) (lf 2089087) (lf 126455917625396))) (node (node (lf 1155085) (lf 16980091037) (lf 130307766132901) (lf 3277119)) (node (lf 10330573015638421438472) (lf 1695949) (lf 62129722662989) (lf 3457393)) (node (lf 29139809902627) (lf 12618104422856315822150) (lf 132507057660081) (lf 10469629980)) (node (lf 11879702699) (lf 121510733455517) (lf 141304358969569) (lf 116561655005256))) (node (node (lf 1433745) (lf 1613893) (lf 66527500755045) (lf 3162443)) (node (lf 51131384569877) (lf 14832771277) (lf 132507057823949) (lf 3391869)) (node (lf 99517413499013) (lf 66526426882073) (lf 8121147495) (lf 1695784)) (node (lf 16174686383) (lf 9298154428528259072156) (lf 3195139) (lf 15435874383))) (node (node (lf 14026940553) (lf 125908377182341) (lf 66528037642281) (lf 3539285)) (node (lf 10805829787) (lf 1712209) (lf 62129856897071) (lf 12080021511)) (node (lf 10920940892388331913224) (lf 123709622395033) (lf 8389615723) (lf 11543429164)) (node (lf 12148048020) (lf 53332690051153) (lf 3244303) (lf 138552693194836)))) (node (node (node (node (lf 7231862348606289805445) (lf 131956831289446) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2072765) (lf 6913040483) (lf 3440941)) (node (lf 117110136316053) (lf 114912455598217) (lf 109412288176133265261609002) (lf 3539301)) (node (lf 123705863938201) (lf 48933972254741) (lf 62129722499121) (lf 123155503644696)) (node (lf 130303739125925) (lf 68725987057749) (lf 14093884496544902398014) (lf 139650057355316))) (node (node (lf 9887797112474236461060) (lf 174826577051678) (lf 127558718357668) (lf 3195205)) (node (lf 972865490711117960) (lf 1925327) (lf 62129722466349) (lf 3359091)) (node (lf 29140078370853) (lf 12618104422856315822150) (lf 8892402629997261095088) (lf 123155772080156)) (node (lf 16040452267) (lf 123709890928797) (lf 141304224751857) (lf 126457259802696))) (node (node (lf 113261375897744) (lf 46734143692805) (lf 62129454243913) (lf 3293515)) (node (lf 121506840682651) (lf 15906611405) (lf 132507057627309) (lf 3506557)) (node (lf 810742502000967812) (lf 66526426865737) (lf 7986798679) (lf 15301640232)) (node (lf 16174686353) (lf 69825498701915) (lf 3326211) (lf 16643981391))) (node (node (lf 46730922074131) (lf 1630279) (lf 136904835916005) (lf 3473751)) (node (lf 14966579355) (lf 62128917192777) (lf 110620845065368920025317422) (lf 704519)) (node (lf 11745468587) (lf 1008925627771322520) (lf 2072701) (lf 131952938975276)) (node (lf 8120606745) (lf 106389051217826615441096736) (lf 3375385) (lf 15435874390))))))
set_option maxRecDepth 65536 in
private def p2444095 : Prog := (q (q (q (q (q (q (q (q (q (q (q (w 0x20ce17e83a5080d 0x189241ac1230495 0x1b12312c5f30da2 0x20e636b88378db2) (w 0x189a41dc20d0b05 0xb041eb483d8bca 0x2106118858e907f 0xad42ec86c10cb5)) (q (w 0x1b6433748438002 0x1efc2328752908b 0x212635c869a908f 0x176600085db0bb1) (w 0x1a542edc6e50d41 0x21361b9856c9097 0x19d2427c6d90dad 0x56421e48518bd2))) (q (q (w 0x95c194485389b2 0x215e1d3840090ab 0x178602985e10bf9 0x1140d645fd8c96) (w 0x216e35f855290b3 0x18aa42ec3490f71 0x17ac316462b90a2 0xf0c1d982c28c5b)) (q (w 0x2186253858e90bf 0x19f2431c4e10585 0x219e37488658d92 0x12434c3cb0b29) (w 0x1002435c15502ba 0x19e419d486d87c2 0x176c36145ed8bda 0x21c636486c690df)))) (q (q (q (w 0x1ba2439c01b0009 0xcea43ac6a50d92 0x1ba443bc5e50cfa 0x21ee37286e290f3) (w 0x27c43ec22503e9 0x220643581f290ff 0x7da441c4530add 0x221e04f888590d6)) (q (w 0x21ac444c22503e5 0x1a9636486a49117 0x166c446c87b0d61 0x213c359488f8a46) (w 0x224e36c86889123 0x225e20088958dae 0x1a3a44cc3730add 0x11fc2b5468f8d22))) (q (q (w 0x22761e585909137 0x10fa44fc4890ad1 0x1b4c32c48a1865e 0x228e02982b50bea) (w 0x21ca452c6e50d61 0x229e0f981f5025e 0x22a62cd887b0d0d 0x200a431c4cf10c5)) (q (w 0x170c3cd48ab86f6 0x1b2434c48ad8f3a 0x22c63e5805e915f 0x22ce1bd83710fe9) (w 0x15ca45ac5c30ae5 0x211436245738b82 0x18563698614916f 0x19ba45cc4e30b1d))))) (q (q (q (q (w 0x1b6430e48939126 0x22ee2f2868a8c3b 0x1a5a45ec4dd0b1d 0x230635988bf8db2) (w 0x10fa461c529086a 0x20dc34b48c584de 0x1b7435c86208d2f 0x180e2f586028c43)) (q (w 0xaaa41bc37b1169 0x1b7a155c2ef05e2 0x1ae433948b58d22 0x172412748c78d36) (w 0x232e35c86dc9193 0x18860ca86210b05 0x23362ba84c30b05 0x178c467c6c50ac9))) (q (q (w 0x234e28385a691a3 0x163211cc23903e5 0x163216ec2dd05b6 0x8e246ac4a70722) (w 0x15643ad48d782a2 0x236e31581ee91b3 0x6a246ec37b0ae1 0x229435048df8302)) (q (w 0x22961cf84068d43 0x1b52470c5b30491 0x8dc2c848e390f6 0x15a2473c3cb11cb) (w 0xf842cf48e9891e 0x178c337832891d7 0x23b62d785908bc7 0x163a477c6590569)))) (q (q (q (w 0x13d429048f18b66 0x23d6137843a91e7 0x81247bc17f0405 0x23e647b805f018a) (w 0x232247dc54f0b09 0x19d419548c98252 0x1b24338432b8bd2 0x168247ec6db0bd3)) (q (w 0xa5a2d0c5a30a8e 0x160a2d1c29900d6 0xc1429448ff8aea 0x240e20f842e9203) (w 0x17562ea86570569 0x241603c81bb00bd 0x132c483c4db0585 0x77c0eb805e9213))) (q (q (w 0x243610f85909217 0x10ea487c3490e79 0x2b402f49118992 0x245628184509227) (w 0x169a48bc4d50b19 0x120446249198a0a 0x247611885909237 0x247e0ad81530009)) (q (w 0x160a490c07900bd 0x12d42b289239072 0x1abc31b492588d2 0x8640f945f98bf2) (w 0x1abe1c480c88c6f 0x249e16f84a30585 0x5860b0800302c9 0x17c20b2c6e50cf1)))))) (q (q (q (q (q (w 0xad401f86570da2 0x15aa494c2fd060a 0x24b6244892b8b96 0x82c18c80fd0191) (w 0x10bc2a68582925f 0x5240a2874c9263 0xa6a499c453086a 0x10ba49ac47905fe)) (q (w 0x1b6c34d85870a9a 0x189c31485e50bce 0x179e139843e8bcb 0x177615a85dd0cb9) (w 0xca2171c2e301d9 0x4740764627811a 0x8d42e185928cbb 0x24e61bc856c926f))) (q (q (w 0xc9249dc48d0ad1 0x974194493d84ba 0x24f61ac893c927f 0x250620f84b9085d) (w 0x2444a1c3a11279 0x9742358434928b 0x25261bd856e928f 0xad24a5c41f0859)) (q (w 0xbfc203465b8cb6 0x253e23e843c929b 0xc9a306c6c90c19 0x170c2b548b7916e) (w 0x159434b890292a3 0x25561bd856c92a7 0x7d24abc4870ad1 0x27c0fa4959814a)))) (q (q (q (w 0x257620f844692b7 0x18022fac5f500a5 0x12d42c145eb8bd6 0x257e11681f28c03) (w 0x1a6a4a6c3671299 0x232e2c0869b9196 0x14a4b0c109080d 0x17a0e8c1d10c4a)) (q (w 0x112a312c1d903a6 0x224429449638502 0x10b24b3c58312cb 0x23f41934969915e) (w 0xc9a4b6c58712d7 0x9744a5496f8cde 0x25c61cf83269297 0x109e21284271085))) (q (q (w 0x97419488c70859 0x1a6c2174973868e 0x153c2a8858712eb 0x25c447e858492ef) (w 0x25ee180829a92f3 0x82a4bec4a70b29 0x198415a497f830a 0x26061d385848cc3)) (q (w 0xc9a4c1c091064d 0x136c2c6462b8c56 0x19f645d867c930b 0x22ee19b81650c99) (w 0x117c1408987852e 0x262e28384509313 0xc8a2f7c6c10bdd 0x1b2435a466f8cde))))) (q (q (q (q (w 0x244087498d8d8e 0x11a42b2498f811a 0x19024c9c5591323 0x174c00046418d82) (w 0x46c07645d38da2 0x15642b24995808a 0x26662ba859e932f 0x10024cdc3dd066d)) (q (w 0xc2415a806f072a 0x1b4c36886650cae 0x61232bc63f0c7a 0x19d4193499d894a) (w 0x7f43ae499f8d22 0xf6415c83d29343 0xf66245843a87a7 0x14a24d1c21d0491))) (q (q (w 0xb041e749a585fe 0x1442275c2df09d6 0x10f42d681c1089e 0xf3c16082bd070a) (w 0x15fc18e818709d6 0x269c16d8440934f 0x15fc18e818709d6 0x269e41c858889d7)) (q (w 0x1d8c3ad84bd132e 0x18144c749a988a6 0x101c18b86d100c2 0xa1417b82d70c8a) (w 0xf8c13f845d054e 0xcec19e899712e2 0x19e434486c50ce2 0x1b6c37286d90d92)))) (q (q (q (w 0x162414686d50dae 0x2fc25e855906fa 0x1d5437987630eb6 0x5400e87570ea2) (w 0x26a40978005012a 0x7f41e982110ac2 0x15fc18e839106b6 0xc741e9811d09d6)) (q (w 0x10ba153c9a10afe 0x1a643b1875f097a 0x15242c286db0d92 0x8440fe85650a8e) (w 0x12f440b43178722 0x11a43af44eb8986 0x1b6436283170ec6 0xa9c27585890dae))) (q (q (w 0x26841ad81fd0422 0x7ac19342a78722 0xc5e36d86c90ce2 0x19ba34cc1fd0ebd) (w 0x22d42c4466f8db2 0x12f43b146758cea 0x84418b8589116b 0x1b243388322862f)) (q (w 0xc5c153498f8db6 0xe444d0835b03fa 0x10bc2a48564854f 0xa9c387431788d2) (w 0x268a153c1fd03fe 0xc741e9811d0b76 0x7f40ff870f0afe 0xbbc2a142a7854e))))))) (q (q (q (q (q (q (w 0xaec41f49a385ea 0xbcc1f6805e907f 0x7f438749a98836 0x6124d6c1ff1357) (w 0x1abc055820b0006 0x1d405f80e5107e 0x10241f681bb1352 0x9342d485a70816)) (q (w 0x7942de81290492 0x26b40c3831d0afe 0x118c3b040e5854e 0x1d7a153c84708f6) (w 0x2fa357c149027e 0x7f43ab4847812a 0x26be0fe875a9353 0x2b402f81c108a1))) (q (q (w 0xc419e876104fe 0x114c22e807d017e 0xd240fe8565064e 0xddc4d489af0ab2) (w 0x1b5437286790252 0x19c436b86d90d8a 0x12f42c486db0d92 0xa8a4d8c3910422)) (q (w 0x26aa4d9c2db05ae 0xff24d8c1ff1362 0x15d41f0859b0a32 0x7f42b2875d0ed2) (w 0x26c44d785590692 0x1b5437286e301ca 0x1b5c36c86c50d12 0xe4410884bd0b12)))) (q (q (q (w 0x26d623a87529363 0xd244dbc1fd0aca 0x1b5c36c86c50ab2 0x26e610884bd0b12) (w 0x1b5c36c86c5136d 0x26de10884bd0b12 0x26e44db8555100d 0x26dc1af87b8936f)) (q (w 0x3941c889b11372 0x26de0fe87629363 0x26da4dcc3491001 0x4a41e949b19362) (w 0x195c13449bb823a 0x166c1fe849b058e 0xfc224dc57507c2 0x173c187841b015a))) (q (q (w 0x126c3ae83770766 0x2442a9872d0856 0xc9c19181e70126 0x1afc37186890ce2) (w 0x1b6c37286d90d92 0x15d42c286d50dae 0x1d5c3b487510eaa 0x14541c883490aca)) (q (w 0x15fc18e89bb051a 0x126e0fe875b03fa 0x151416f84a10585 0x84424d45538a86) (w 0x7f43b4449b9356 0x1b6c2c285750caf 0x8441c886c70d92 0x1b1e2ac88068d7f))))) (q (q (q (q (w 0x1afc24d46e38aaa 0x234436b449b8dc6 0x1b8e1af885c8d7f 0x1d6c19e82910645) (w 0x1b8c2b281fd0ea6 0x1b2433c86c50ce2 0x1b5c36d86e50db2 0x15d42aa85850daa)) (q (w 0x8441c8849b0cae 0x39607281ff1362 0x92a148c0cb07ad 0x86c125449b8206) (w 0xb8402283d68caf 0xaf41e7467180f6 0xe241024679856e 0x1b5e0a2877a8713))) (q (q (w 0x14a371c17f040d 0xaf41eb45f98bf2 0x15d42c243d7856e 0xbcc177841a90bb) (w 0x26ae28685a691a3 0x43c2f986d10c09 0xa3c19b45f380a6 0xf9c451428f87fa)) (q (w 0x32410243e787d2 0x181625085a687d3 0x19c60d680150ce1 0x19c40cb8075003d) (w 0xf3c00282db05ae 0x249c06f80e101c6 0x81447c83890302 0xc7411386790406)))) (q (q (q (w 0x60400240e18afe 0x155c22e8564879f 0x19e636c896e8ce3 0x80a36cc8390b01) (w 0x8cc42f88f98306 0x1612070c0e11352 0x86c122485f92d6 0x9142088246924f)) (q (w 0x15fc18e83d30436 0xb7c17081aa8823 0x25be1c285a885c3 0x15fc18e83d71225) (w 0xf5e20881d903a6 0x10461a483630e39 0x38607083d71359 0x3841ebc1fd0e99))) (q (q (w 0x21ec36140e181ca 0x196436986ac81cb 0xb0a32cc2b509fe 0xf3a4d4c4e509a2) (w 0x26c60d681a9008e 0x144ddc1810405 0x26fe1138095137b 0x7560ee81d500bd)) (q (w 0x120eec6e510b5 0x118c2b2485b808e 0x270e2a8842e9383 0x10d24e2c6db0b0d) (w 0x11224e3c6cb1092 0x73c45149c989de 0x272e290852909e6 0x27362388477102d)))))) (q (q (q (q (q (w 0x24e7c25d0531 0x17e411f45d78bae 0x13d420f84488bf3 0x274e2dd824c93a3) (w 0xfba4cec1bf1339 0xbcc1f843ef85e6 0x144e17a851287e3 0xc52288c2f50a21)) (q (w 0xbd4482431585de 0xc1e1738306920b 0xa12141c0230505 0x8c14342858046) (w 0xae010802a850f 0x9aa133c25104cd 0xbb4280426b84a2 0x13fe17684fe8a03))) (q (q (w 0xc22134c25104d1 0x115c481430985ce 0x265e1a7899693ab 0x1962213c255084d) (w 0xb9c494465985da 0x26262af89889253 0xa3a2a9c9a30aa5 0x177c000428f869a)) (q (w 0x177e2fb80528003 0xad2029c5fb00a5 0x1a0c1c142b58cbe 0x127e355849e8707) (w 0x127a1c1c6e50705 0x1ae4329449f8dca 0x17ee35c86a68bef 0x1952329c6b90d6d)))) (q (q (q (w 0x1a4434046558d22 0x194636486508cbf 0x1842311c63b0c45 0x1b4432246118c76) (w 0x184e36886128c77 0x175a31fc6d30c7d 0x1b4c47745d78da6 0x192636086488c8b)) (q (w 0x19a2304c6c10c11 0x1a1402946698d0a 0xad634282b480a7 0x18ca30dc6390c35) (w 0x18e400046338c72 0xa0e12982828003 0xa1a142c2530509 0xba4141428784a6))) (q (q (w 0xa1617482848507 0xa22143c2e9050d 0xbc4145428985e2 0x1cb40a287408517) (w 0x17c06282068c73 0x1d7c25a87628d03 0x74c0ec86808d07 0xc4c03d46818436)) (q (w 0xd3c3e746858062 0x1ed41b287d08d23 0x1a4634887d08d4f 0x86c12280ad0c49) (w 0x1ade28684508d57 0x15a235cc05503c1 0x5044a045698906 0xba42fe82868d83))))) (q (q (q (q (w 0x1b260e585288bfb 0x24d2368c3db0b51 0x15aa369c02906ce 0x23be2df86e58906) (w 0x228a4a0c473139d 0x5440f949cf85fa 0x276625c894693af 0x16424edc0a10009)) (q (w 0x241c3bf49dd846a 0xe40ca49df8ee6 0xf9445140398392 0x107c22541c987be) (w 0x278e32886b493c3 0x27962ef86490509 0x279e2ad84f50b39 0xa5a475c55d11d5))) (q (q (w 0x10ec228825704fe 0x14a429384a709de 0x19124f4c5f70ca6 0x97421849eb89e6) (w 0x6ee0dd851093db 0x72c25c82ff1185 0x219e43383369187 0x8dc07649ef8b36)) (q (w 0x214049884293e3 0x11440e085128127 0x27ce23f843c8a27 0xd7404483a1064d) (w 0x27de34786ba93eb 0x10ba4fcc8c10a45 0x1e3416149fb8282 0x27fe27084cf13fb)))) (q (q (q (w 0x193a500c8c7085d 0xa642188a03917e 0x19aa503c25d140b 0x17543314a098002) (w 0x116c21745d58612 0x13bc2284663883e 0x189a506c27f1417 0x4fc36b4a0f90a2)) (q (w 0x10c4507869c8daf 0x284611d8590941f 0x1652509c4ef0b4d 0x22342914a15899e) (w 0x28662ae8802942f 0x223e23084f5111d 0x148a136c26d07b1 0x10ba1ecc4f30952))) (q (q (w 0x166a254c4a90842 0x1e0a50dc4f50ab6 0x4d40a081f3045a 0x287e11a8248943b) (w 0x7c2510c3e50bf9 0x1d5c1614a2382ae 0x10d41318644944b 0xbf44f54a278952)) (q (w 0x166a4f5c5290a46 0x167a514c2ed05d6 0xe0a079c0f101e6 0x1f9a515c39307be) (w 0xbac2024a2d8b66 0x19041344a2f85ce 0xb9c17685269463 0x28d610681f89467)))))))) (q (q (q (q (q (q (q (w 0x17d251bc3930801 0x27ae29489eb060a 0xcea09cc139085d 0x13543ca4a398ab2) (w 0x1f544834a3b8f32 0x1f741614907902e 0x28fe26a84e1147b 0x137626e84e71479)) (q (w 0xb0a483ca3f120d 0x1f941614a3d8f96 0x140635685009483 0x12a451384b70c89) (w 0x289e2458278896f 0x228a521c1650679 0x29163e987a70e06 0x4e242ac07d10a9))) (q (q (w 0xbb429041398846 0x9441914a4785ce 0xb9c17583fc9493 0x293625d85809497) (w 0x276c39f4a4f8752 0x8bc116872e94a3 0x29560e1852294a7 0x295e42282650651)) (q (w 0x228a52cc15912bd 0x176252dc6f10e66 0x169252ec65b0846 0x108421645058a0a) (w 0x13fe35684fe94bf 0x2162356c42113f5 0x17a4192485983b2 0x213c2c24a618db6)))) (q (q (q (w 0x29960a8800494c7 0x29a60f98a6782ae 0x29ae3c484870f2d 0x25c2536c5b90491) (w 0x2992537c1f500fa 0x1b6a538c1f50036 0xbfc2c0829d0ca2 0x17a45374a73873e)) (q (w 0x29be1cf85810db6 0x288253ac5b90ad5 0xff40e381cf09ea 0x1a3c49a85290a42) (w 0x1b7436f86510ca6 0xbfc23c85810db6 0x29de1f0833a9443 0xd2c1934a798aba))) (q (q (w 0x29f62fb867294f7 0xba451989e30535 0x29842c04a7f85ce 0xca2530c35d073e) (w 0x294c4404a818696 0x1cc4119876a9507 0x29e4046879e950b 0x1b6c0b285e9064e)) (q (w 0xd2c1cf85810daa 0x22a645483fc950f 0x259a544c22d0491 0x7d2545c4bd0396) (w 0x130c4fd4a8d845e 0x76c116824e951f 0xcdc506859a9523 0x28362ae816510f6))))) (q (q (q (q (w 0x160c549c8910a41 0x15741f0859a952b 0x212436e8582952f 0x2a6e54784c31533) (w 0x111a54ec2330495 0x95c21d4a9f89de 0x2a8e44885229543 0x22342904aa591fe)) (q (w 0x12c4356488d8b36 0x244e0b589128d5b 0x10c2553ca7b1009 0x7ec424879d143a) (w 0x107c49e825d0ce6 0x1d9c41187c51036 0x114c241848f0912 0x2da554c3a10112))) (q (q (w 0xbfc20386930bd6 0x2aae414835d0052 0x10bc20385170891 0x17a42ed88490d16) (w 0x28742af866d0ce6 0x206c402841f154e 0x1f14243848d1046 0x114c0fd879d1556)) (q (w 0xe84084835d0112 0x20443b38aa91052 0x2aa62e5856c954f 0x201421888c71501) (w 0x283a555c79d143a 0xd840448aab028a 0x1f1440d841f04ba 0x123c24488230ece)))) (q (q (q (w 0x196a507c4530906 0x15b2555c2830c92 0x2a9c222849106ea 0x2012556c429141e) (w 0x2a0604488511502 0x9741b080890651 0x251c28f8176955f 0x19cc2fb829d143a)) (q (w 0x2a04307869d155e 0xa412e81fb0f3a 0x208c24387c506c2 0x283c4148453155a) (w 0x106408080ae8c1f 0x2240588a7b0722 0x157c19e867b108a 0x19fc2fb829b05ee))) (q (q (w 0x114c05b833d0206 0xa41b08aa70112 0x208c40282810abe 0x206c24687c508fe) (w 0x290c2ff4a0f8c1e 0x20142af8281141e 0x1f141b0847f1046 0x17fe307881b091a)) (q (w 0x2a2307c2810679 0x17342ff4a0f8036 0x6122ffc767154e 0x10d250ec1bd0266) (w 0x974239893d118e 0x2a9e0e085a69503 0x82c101821d0191 0x2abe014829c955b)))))) (q (q (q (q (q (w 0x1a3254fca9f0b49 0x16bc2b64ab18bee 0x2ad632f86a89567 0x1baa55bc4d50b1d) (w 0xdac2b649e993d2 0x2aee46383229573 0xcdc55ec8450cf5 0x2b061d08abf864e)) (q (w 0x2b0e354865f066d 0x17ec2254ac5888e 0x1a842234ac78cfe 0x2b261f083fc8d43) (w 0x1642565c36f12ad 0x12e42914acd876a 0xbfc23c8526959f 0x116420f8ac695a3))) (q (q (w 0x2b4e00e8278958f 0x24e1c9839d0125 0x273a331c1450cc5 0x15f42cd49cf860a) (w 0x2b5e04b81f495ab 0x72256cc57d1145 0x13d44f385a10af6 0x111c2ed864c95b7)) (q (w 0x15ec56c4add852e 0x2b7e449832295b3 0x27cc569cad30875 0x224e449840095c3) (w 0x91a571c2ff0809 0x1652572c1130c4a 0x1592573c5910a62 0x15242a686d98db2)))) (q (q (q (w 0x274622a89d095d3 0x11542ad84f512b9 0x19f633e833692bb 0x2bae2c0889507f9) (w 0x2bb6347828f0645 0x2bbe22f82810535 0x23fa43ac8750899 0x96414b4af191c6)) (q (w 0x12d4235896695e7 0x2bd633c868892cf 0x11ac53080b514e5 0xa7205ac4b504ba) (w 0x42442b4a6194fa 0xbfc22f88f294e7 0x225e44b858494fb 0x25e257bc08d12e1))) (q (q (w 0x13cc4514979873e 0xdbc2b74af989f2 0x12ac2bb858295f7 0x2bfe2f4832695fb) (w 0x1602580c4890ad5 0x2c162168b038a9a 0x169a4b2c9650b11 0x514481452d8a5a)) (q (w 0x72c4b24903896a 0x2c261d38964960f 0x228a54fc3db153d 0xff2585c3e307ba) (w 0x213c33d467d8cfa 0x2c3e2dc856c961b 0x2132588c025017d 0x9744c34b138b72))))) (q (q (q (q (w 0x2c5e23f856e962b 0x2c662c0889111e5 0x1a8a58dc1030489 0xe5432d4b1d8cde) (w 0x2c7e2c2858305a6 0x15e44cd8b0d0b09 0x10b450182969337 0x2c362da856a9407)) (q (w 0x278e29489e30539 0x2c8603f808b0bad 0x7ca50bca170b39 0x59419f4b23841a) (w 0x2c9e140833e964b 0x20d2594c69b11fd 0x40c12648358b9a 0x15dc25985829657))) (q (q (w 0x21be437844c8967 0x2412596c47d1315 0x2cbe124824701f2 0x1ae034806b0a51) (w 0x17a598c5bb0b4d 0x1652599c1210226 0x214a26dc3cd09b6 0x51421a485388fa)) (q (w 0x2cde23e843a966b 0x234a09ec13d0bb1 0xd7c19448d38b62 0x1c407a85de8653) (w 0x177e0d884070802 0x10ba59cc50f0b4d 0x20e447f4b3b8d2e 0x174c31e8266967b)))) (q (q (q (w 0xa3e1ee828e967f 0xe5e1cb83df07f9 0x2cc24bac9751199 0xf6c42b4b318a0e) (w 0x29762108a5c90af 0x7ca5a0c2ff07f9 0x138c478415582aa 0x23c63f0890889c7)) (q (w 0x218a484c0f71241 0x15344f748638fc2 0x15741a683e1158a 0x7400249218502) (w 0x2b7e56f83fc958b 0x1e7a39cc7390585 0x20743e387f9128a 0x26062ba89809687))) (q (q (w 0x1c6a44bc3a7112d 0x29ea5a2c091010e 0x5c13e4b47875a 0x270e4e181ee84fb) (w 0x13d447983f90b35 0x194c36a887b08aa 0x3f405743f98dba 0x273c28d849e9693)) (q (w 0xbc413e82a28a37 0x112213ec2b705de 0xcea4e7c41f08aa 0x13d44e786a90cbe) (w 0x176c4e74b4b87c2 0x2d3e27a86d5169b 0x16925a8c84f1199 0x2d3a5a9c2f505e6))))))) (q (q (q (q (q (q (w 0x1fca5aac5810ab6 0x172c4064b578b96 0x16e42e5882a96b3 0x2d762ad89d096b7) (w 0x15d45aa4b5f8bb6 0x11542174b55896a 0x2d8e25a8b61883e 0x169a5b2c3db0675)) (q (w 0x16bc2b54b678a16 0x17b62f6868696d3 0x1fda5b5c5c31021 0x172c4004b6d8b86) (w 0x2af655e833a96df 0x2dc61ae83e115ee 0x20a2315c62b03dd 0x2d2a5b9c5cb0b86))) (q (q (w 0x2ca45b14b4b8aba 0x17b42004b75896a 0x25c25bbc351073e 0x2ce5bb80b3157a) (w 0x217a55ec3910b21 0xc9a5bbc089075a 0x19d604483ad0cea 0xf425bcc4b51549)) (q (w 0xf840594b7b8582 0x145c54b4b7d8aba 0x1a2c374858107fa 0xe7c1f085750db6) (w 0x23f44b84b7f868a 0xe7c0f481eb0b12 0x2246448858083d7 0x11542918b4d0d61)))) (q (q (q (w 0x2e062ad84f5096a 0x10ea5c1c4bd11fd 0xd445be4b85894e 0x12d454c8b62970f) (w 0x112c55a833c9713 0x2e362af854d1717 0x16225c7cb490415 0x4241d38407112a)) (q (w 0x1a863508520880f 0x2e4639e82330eed 0x2e4e108814903dd 0x101a4c7c98f0b0d) (w 0x1a72203c36705fe 0xaec5bd4b958cbe 0xbfc530893c96f7 0x1a2c1ff4a6184ba))) (q (q (w 0xeb4044896c87ff 0x212e4258446972f 0x2e2a5ccc5750b35 0xcda5c5c459083e) (w 0x9844214b9b87c2 0x107c4b1426184b6 0xc04202496388b2 0x278622c89e0973b)) (q (w 0x250a5a8cb510dcd 0x13d449049438112 0x15d405a4b9f88be 0x7a447f40b586ce) (w 0x2e86106824483d3 0x2e8e0a484b916c1 0x2e963a981fb0f11 0x1d6c04383a114f5))))) (q (q (q (q (w 0x2b941b7872d0eb2 0x170c11a8a1f0ada 0x7a45b14ba78eae 0x1d345d387670d06) (w 0x19b434a86d51746 0x2d3421481fb0a2a 0x1d620f4c4f50ab6 0xdbc1f087670166)) (q (w 0x15bc3ad89510686 0x156c0f4875f091a 0x2e1c3ad40b383f6 0x1d9c57d875903d3) (w 0x2cc3b0848712a2 0xe7c5aa40b383f6 0x29ac3ca856d115a 0x2cc2b0856f091a))) (q (q (w 0x5bc2914683974a 0x176c45f86b116c6 0x13d425a89cf0d46 0x29ac45687950ab6) (w 0x2bec2b68453091a 0x1d3c2b086830f1e 0x1e520b7cba50166 0x15ac2468a6b1696)) (q (w 0x1e3c3c88b7d115a 0x2cc0b7834306de 0x1e42059c561174a 0x2d24102416f973e) (w 0x2c45a6c21f0d07 0x2e9e0fd879d16fb 0x1a3c08183e115c5 0x83435d82490f22)))) (q (q (q (w 0x1e5425a89670a52 0x15d423c82ff06ce 0x1e5a4b3c1fb0166 0x2eae23f8ba982de) (w 0x93e5428ae5049d 0xbfc51083e115d5 0x72c5424a218aea 0x95c00c89e301da)) (q (w 0x2ccc00280a30666 0x11e417f816b02d2 0xe4405a878f0f1a 0x12d451083a70e62) (w 0x159c5d48b170f2a 0x2cc1b380290dee 0x2ca00cc1fb174e 0x1daa05ac1fb1756))) (q (q (w 0x1cc40e181cb049e 0x12d451083a712ce 0x2e9c00c80b50f2a 0x1bdc059802906ce) (w 0x223200cc1fb0f1a 0x2e7c1f087971416 0x12d43c882890aba 0x11e417f828d0f2a)) (q (w 0x25443ce85750166 0x1e5a05ac01903f6 0x93e5cf8a971416 0x2e7c12789e90f2d) (w 0xd9c14687910512 0x15d4059847905fe 0x7ec00c89510f3a 0x2a8414e4967816a)))))) (q (q (q (q (q (w 0x1bb4289865509a2 0x2e7c1448797049e 0xbfc14685150b2e 0x259c0e5876b0f22) (w 0x25443ce8575016a 0xa40fd84790032 0x10ea00cc0b306ce 0x144c25080b5865e)) (q (w 0x93e1bf828908a2 0x144c15d84a115c1 0x2304479496788a2 0x2e62460c4b91746) (w 0x278e1d1839515f2 0x4344f18b4d0ecd 0x15741f08405020e 0x1bcc3aa80b10eb6))) (q (q (w 0xbfc1b386e90ea2 0x278e53c875a820f 0x41e1b3810710ca 0xd9c343816513c5) (w 0xff41f0875a93c7 0xbfc1b389e3020e 0x278e4a88766820f 0x9224f4c4cf0b1d)) (q (w 0x2e7c3ad4a0b843e 0x2cc00c81069543 0x1d940ff874e8033 0x8040fd879a8167) (w 0x2b860518004820f 0x2e9e25c81c50a45 0x2aae1f083df1555 0x64059c1070165)))) (q (q (q (w 0x41e1408a428033 0x2ab25d4c34d1005 0x32207ec20b01fa 0x81403d82e501be) (w 0x540ce8197033e 0x10ba021c043003a 0x146a0cec41f08b2 0x5bc3c442e58a3e)) (q (w 0x146e3f482c282df 0xa5a28fc69b0b0d 0x163a5d5c2ff08be 0x170c2c84bad89a6) (w 0x2ec6337864e975f 0x22f25d9c38507e1 0x8c455b4bb58b7e 0x2ee6099816c976f))) (q (q (w 0xb0a5ddc85b01d9 0x133c51f4bbd8fc2 0x137626984dc947f 0x2cda542ca531509) (w 0x17345ac4b3789aa 0x277e26e89de96b3 0x28e22fec0230bf9 0x8cc42c4a398692)) (q (w 0x9b626b826c90b3 0x262a515c57d1455 0x16ec5b3498b8906 0x9f613e82aa977f) (w 0x2bda155c4591295 0x1cdc52d494b86ba 0x26f611389bc94b7 0x240a57bc251167d))))) (q (q (q (q (w 0xd144bc490388c2 0x2aae1758aaa92f3 0x722521c55f1485 0x15744f741c985d6) (w 0xf9e17583e693df 0x2c2a447c55b111d 0xbb457c4b0b85d6 0x2b961198ae495f3)) (q (w 0x298259fc55d1735 0x9441304a6188d6 0x230e23c88c284c3 0x14b25cdc34514f1) (w 0x28bc2ef452d8a72 0xb9617382e48bbf 0x29e24e5ca471395 0x161436a834502ca))) (q (q (w 0x2aaa517c39f0aea 0xd645304a7984a6 0x230e0a088c294c3 0x2d2a1fcc55b07f1) (w 0xed42c64aab868a 0x2f06251820a9697 0x2f0e26f84cd1481 0x125e2c1570009)) (q (w 0x4dc2ec4bc7825e 0x173455c41378286 0x2f262478afa8287 0x125e5c0971519) (w 0xd1c42f4bcd82d2 0xe8c2c44bcf875a 0x2f4e265858e97a3 0x8125eac4a30405)))) (q (q (q (w 0x5fc0d34bd7818e 0x10f416d8a2697b3 0x9744c74a278882 0xde42b84bdb8986) (w 0x167c0da859a97bb 0x130c0a0862097bf 0xc961cf832497c3 0xca25f1c0c701d5)) (q (w 0xd6c36c432984ba 0x115c2b24be5873e 0x20e641c88cc97cf 0x27e25f4c25d1185) (w 0x3944754beb89ea 0x166c28b83fc97db 0x72228bc57d07be 0xc9a5f7c1cf038e))) (q (q (w 0x22c52b4bf180fe 0x2fce046832694af 0x16424bdc02712f5 0x16bc5fac58f05be) (w 0x2fe61bd828897ef 0x1f025fdc4b50869 0x1ef25fec81708e6 0x2ff65fe846d08f2)) (q (w 0x1d7c3b184550ec1 0x116c236881e97ff 0x205423088169803 0x1e5a5ffcbff1802) (w 0x1d7a600c79913ce 0x300e28a8bfd08d6 0x26ea602c57511d5 0x12d44164c07844e))))))))) (q (q (q (q (q (q (q (q (w 0x198a604c819104e 0x1e42605c46d17d6 0x25ac2c04c0d8aba 0x303e1cf835d12d7) (w 0x11c43fa4c11811a 0x24c2609c7590fde 0x18a441e88490db6 0x305603e86788c53)) (q (w 0x11b40a3826517f5 0x20540a28796982f 0x75426f81aa9833 0x2fae5f58b6083ab) (w 0x1e543a784710f35 0x1d8c4e688269837 0x1ad417f8520983b 0x307e4a3846b115e))) (q (q (w 0x27e2610cafb0511 0x27e625c8ba308aa 0x4743e883a70e71 0xaf415f82b70252) (w 0xd7c13e87b49847 0x3b213ec7cb0686 0x136450e4c2595c2 0xbc42284c27857e)) (q (w 0x14c41234c2985ea 0x66c0d08c291857 0xadc3ec8c2709da 0x12613c7dd057e) (w 0x30be0fc8c2d814e 0x1f740d0819b1855 0xd0c15186a69857 0x21c4216856504ae)))) (q (q (q (w 0x30c617882ef115e 0x309461181ff0e31 0x160410983910e72 0x1e3461886db11fe) (w 0x115c5f287cb185e 0x1f443f085750ab6 0x16ec2e785cb0fd2 0x1f5420f8c2b1346)) (q (w 0x66c0d184d90342 0xafc15b8181033e 0x1f743f284a7057a 0x1a9c4e04181984e) (w 0x18dc3c6419b8f6a 0x28720cfc75703fa 0x28720c0c2bf0302 0xaf415f818109ba))) (q (q (w 0x6862d88b528303 0x155c3f48b2d0fb1 0x7ca0d1c2f10aaa 0x2d4c3f445b19076) (w 0x27062d687e89077 0x309617982f50aea 0x1f6433182210f19 0x172c4d14c278906)) (q (w 0x23fc36d88af184e 0x16d42d549a3841a 0xbd40d289a30fd2 0xaf45e184a705e6) (w 0x268e2e58246834b 0x232c1554bc383b6 0x13740d28bc29197 0x6963ab87dd057a))))) (q (q (q (q (w 0x32226ec5bf0ad5 0x16c101820b0456 0x10a40d284ed057a 0x6960c082bf056e) (w 0x1f740d2892d0fa9 0x844440878c834b 0x4a44684bc3841a 0x15941a1869111a3)) (q (w 0x1b6c10088710e32 0x2f0e2328bc311fe 0x1f62613c8d10e31 0xbd45e18c2b88a2) (w 0x1ce2617c1a305e2 0x84410a878d12b2 0xafc15b8583041a 0x1f3a618c773057a))) (q (q (w 0x30c436d8871132e 0x1f642328be50f96 0x30bc2e787d11852 0x68e2ba87730346) (w 0x1fa4617c5bb16a5 0x136451f87e50346 0x1d5c25387dd057a 0x10520d1c1a50fc2)) (q (w 0xbcc1a1827d077a 0x1a442b2427d85de 0x22fc619c6c51863 0x1f54238855713aa) (w 0x22fc13e88ce986b 0x1f642ab89d5186a 0x1dcc27681411852 0xadc17a854303b6)))) (q (q (q (w 0x11c425382bf05de 0x257c3c6427d8faa 0x30d461bc135028a 0x171c2768c2b0faa) (w 0xbd40d1827d0b9e 0x1f7417882bf056e 0x6943f08757094e 0x9f60fd87188347)) (q (w 0x3b40ab8c230f1a 0x1402380a3034e 0x8341c883a70e72 0x22fc42789310b02) (w 0x15943e586c5186e 0xadc3e886a717ca 0x1c6261bc2bd057e 0xe4420c8c230402))) (q (q (w 0xbcc362884f0b02 0x309a611cc2505de 0x309e2b282010686 0x5a46128c371846) (w 0x12145a987e90aaa 0x4d42d84c2388a6 0x213c33189d50f1a 0x30cc2d8cc25117e)) (q (w 0x309c2d886c49867 0x155461187d91866 0x13b42298b530fd2 0x129c15f82b70fca) (w 0x6943f087570302 0x1f740d185310a66 0x309c61841818faa 0x5044ea88bf0d8a)))))) (q (q (q (q (q (w 0x13b65a987e90aaa 0x1ce43e583a11501 0x1f404b809f0fa2 0x1e3411881f51192) (w 0xadc10081fd0e32 0x12143da82bd057e 0x277c0a084ed0fb2 0x129c15e82bf0302)) (q (w 0x114c0d287e10eae 0x1f740d185310a66 0x15643e741818faa 0x60421b819e89db) (w 0x6060d287e10346 0x13b423e8bc30fb1 0x68e08e8248833f 0xadc10682150e72))) (q (q (w 0x1a9a0d2c2bd057e 0x1594242834311a2 0x1b6c20f88710fb2 0x1f540d288cd1536) (w 0x76c3f48773033e 0xbd42a084ed16a6 0x114c0c087dd05de 0x67e61282010e32)) (q (w 0x7d44cb820d1245 0x2f943e5809f0f9e 0x173c3f487d10aaa 0x1f74612819f0b76) (w 0x1e34100871908a6 0x171c420419f83fa 0x298a298c1810fba 0x309c20c86c50722)))) (q (q (q (w 0x13b417782f30252 0xe9c5e587388a67 0x1b14427885d0b63 0x1f6429987d10336) (w 0x130c3ea848b08fa 0x76c3f48773034a 0xbd42a084ed16a6 0xaf415f82ef056e)) (q (w 0x309422981810fba 0x1e3429887e5033e 0x66e100871903fa 0xaf415f82b70b61) (w 0xf8458d8400833f 0x217410687cf09db 0x1b14366884f0d1e 0x15540cf86910aca))) (q (q (w 0x16ec2e787e90fa2 0x14c43f2819b0a72 0x8040fe87190f1a 0x7d20cdc4530fba) (w 0x2a320cfc1f3141e 0x66c3f04531814a 0x275c002419b8eae 0x66c2e3853c8a67)) (q (w 0xbd417781810fba 0x1f542618c348a73 0x5a40aa87d90eae 0x4d453380050ee6) (w 0x16c60fa81f30136 0x1a9e3ab81fd0fc1 0x1f9435385b10f19 0x14f429f82410fc2))))) (q (q (q (q (w 0xbbc0c087dd0336 0x14f42e7853905ea 0xbbc0c087dd0336 0x9cc002419b85ea) (w 0x1c6410087568483 0x14f20cdc7e10336 0xbbc17a84890b96 0x14e60cd81810fba)) (q (w 0xf841408ac7066d 0x309454d45b18f9e 0x1dcc3ab8453034a 0x1f6420f854103b6) (w 0x6042e5853d0906 0x66c3ee82f505de 0x16c20d2c5390faa 0x14e43ea856d0686))) (q (q (w 0x1fa42ad848f0f6a 0x1f640d287e50342 0x6042e5853d0906 0x66c3ee82f505de) (w 0x1a520d2cb4d0343 0xd9c20f8a8f164a 0x16c61f082810abe 0x1fa42d881a50fc9)) (q (w 0x114c29c87d5185e 0x1ed424187d90eae 0x76c3b9853d091e 0xbd40cd85cb0a82) (w 0x1c643ee82ef0302 0x1f2a0d0c7cf0342 0xa41aa8143140e 0x1dcc0a0841f08a6)))) (q (q (q (w 0x14e43ea854103b6 0x1f443e782810eae 0x1ed424187d90342 0x6042e5853d091e) (w 0x1f740cd82f505de 0x6961bc88d08303 0x6843e881810e32 0x6060cd87dd0b96)) (q (w 0x2ba0cdc47f1851 0x6860d2805b80b6 0x1f9202dc0b100b5 0xe841cf873911ca) (w 0x1f5412e8adf0722 0xbfc5cf87d90336 0x1f2c1a289550f6a 0xf8402d8719109a))) (q (q (w 0xadc3e781a10fa2 0x20ec0c082bd057e 0x686533895e80b7 0x16020d2c23b15ad) (w 0xbbe191823b91fa 0x2f1a29cc25d096a 0x2a342d8c1f30142 0x1f7609781628d4f)) (q (w 0x1f740cd815502d9 0x1740f981f50036 0x1f720d0c1a10432 0x21060fa883b8036) (w 0x196a464c5c300b5 0x25dc0f74137826e 0xdcc2b7845311a3 0x60425a89790f96))))))) (q (q (q (q (q (q (w 0x95c1b9833291fb 0x11b45fd807d0f96 0x1f540a288fd145e 0x2a5c27a87d90336) (w 0x22bc0fd87190f9e 0x1b8436d887b0c5a 0xe9c2ba885d0daa 0x16e43e883d50fd2)) (q (w 0x23243f282130b9a 0xaf415f82b70e72 0x6843c6805b0302 0x1ed41a6833a856f) (w 0x1f6436a848702ca 0x60425a8b7511fe 0x1ed215ec3e10aba 0x66c24687d9173e))) (q (q (w 0x51415e419b8302 0x1f442b7819b0faa 0x6843c6805b0b9a 0x66e0cd856e857b) (w 0xe443da834d1441 0x2fc0768025005e 0x5a40028095008e 0x1f5425a8b810fb2)) (q (w 0x1f4412281c30336 0x8443b985cd023a 0x60437d82bd041a 0xadc0d0878d00b6) (w 0x66c2e187e48337 0xbcc17a89c100b6 0xbd45cf8c2a8337 0x1f444e0818105e2)))) (q (q (q (w 0x159c1bd83790f6a 0x16c17982f50336 0x1f3c0d0878d04fa 0x66e25d8bee80b7) (w 0x1a0a064c0cb0191 0xf3c0c241a18162 0x7cc0fa81310036 0x87c101805d057e)) (q (w 0x1740fe878c80bb 0x17602d87e10fca 0x100213ec11d0489 0x4da068c0d701a2) (w 0x7d43c640d78976 0x4de02d87e103fa 0xd0c3488129017d 0x1f543ee8317002a))) (q (q (w 0x21c40fb813510d6 0x12f42c186db115e 0x4dc106822d0ee6 0x309410087190302) (w 0x1f840fe878d00ba 0x26c5e3405d80b6 0x1e34100871900ba 0x18dc02d87e103fa)) (q (w 0x16c3f081fd0f1a 0x299c43587dc80b7 0x2f4202ec1f30036 0x16c3ab41378976) (w 0xe7c2ba8b1880b7 0x2f920c0c2ff08be 0x163a15bc4b508d2 0xafe2e182bd843e))))) (q (q (q (q (w 0xcca178c25d0c4d 0x15743fd42f384de 0x15742ad87fe85eb 0x189e12b8b84879f) (w 0x27ea312c05b0c49 0x10ba341c4b908da 0x1524341469188da 0x1bee37288008d07)) (q (w 0x93a38cc1c3048d 0x93e23f8b1715f6 0x1ffa3abc48715f5 0x1d4a37dcb6f0df6) (w 0x15743ad4773890e 0x12d454a478d83f6 0x212421647b588d6 0x9ee00b827a8f97))) (q (q (w 0x1f3e02d83890585 0x69c170801b01d9 0x12d421741a78092 0x84441842e1828a) (w 0xe7c29c47d18f0a 0x16c02f47d58a8e 0x1f6602d890a80bf 0xb0a355c05b0d55)) (q (w 0x16c34042c380b6 0x1f7602d89128d03 0x2b923f0c05b1665 0x16c48447e580b6) (w 0x232602d89a88fd3 0x1d3202dc05b03a9 0x1df20eac6af0dae 0x1d6a357c7770abe)))) (q (q (q (w 0x1efa36bc7610abe 0x1d8247ec47308b6 0x23f647e875308b2 0xffa484c3910665) (w 0xd9c36986510212 0xd8417843ff85fe 0x20942af880685e3 0x244e0fd87589217)) (q (w 0x16e43c681fb0ed1 0x17342dc88129353 0x242612b89089383 0x28924efc44f0b4d) (w 0x169a503c3b909a6 0x277c3b44a21965e 0x26a42b5878d03f6 0x1f3e26787ce8f1b))) (q (q (w 0x26a615588c705e1 0x92236bc1fb0dad 0x1e3436b47e58fca 0x204c3ea87c68daf) (w 0x20c440e87f91056 0x298e18c88628f1b 0x2b9623d84770f81 0x2c66410855f1005)) (q (w 0x2012138c2710665 0x8342c84b1b8ab2 0x2cce2ac8800965f 0x16445fa83b51779) (w 0x77c189855296a7 0xb862a482e09703 0xb0a5c2c5b311cd 0xc241fe427584ea)))))) (q (q (q (q (q (w 0x11ec23887bc9787 0x308e1dc859097a3 0x1ef2612c22b0409 0x1f02613c47508d2) (w 0x309e613881708de 0x1ffa614c3c70585 0x2c6658c85570ab2 0x30ae1dc83cd1779)) (q (w 0x2ca617c5b31441 0x165236bc1e50dae 0x93a618c4e7079a 0x1c72127cb1706e6) (w 0x259a619c72b0aba 0x242a61ac37b17f2 0x157440243cf879e 0x30de50c882e9217))) (q (q (w 0x30e612e83590645 0x2fa551caa30b05 0xc402f4c3b8236 0x30ee0188c3a987b) (w 0x2fa61fc0ad00bd 0xd343db4c41805a 0xd643dc4c438fd6 0x1f52621cc43068a)) (q (w 0x157c39147d586b2 0x2540024c458e3a 0x1cb4503874c988f 0x3126114858e940f) (w 0x312e27284d11779 0x313626b84c91779 0x1e0426f84cd1779 0x30cc1278c3489bf)))) (q (q (q (w 0x172c2e68b1708fe 0x20c2127c6d70b72 0x15743bb490b9216 0x1f7409286ab0fa2) (w 0x242c36b8c330422 0x2ca261ac5b90b86 0x1d6c3fe82e1096a 0x12d454c4b29900e)) (q (w 0x157440e876905c2 0x151c2b784531652 0x313e01880be9653 0x2ca217ac2f51025) (w 0x30d42e1890b049e 0x15745b74b298b72 0x1ee2594cb2916b6 0x2dbc3eac7fd0faa))) (q (q (w 0xdcc3c6855d0fd6 0x30cc48582f506f6 0x17341278b290686 0x1b5c2dc85c30b96) (w 0x30e2127c5b9079e 0x1a7411a8851157a 0x5145f484310eee 0x1ff43dc875b04ba)) (q (w 0x239255ec5490fd6 0x2d0c61c874b0722 0x514218869d10a2 0x1f1c3fc876904ba) (w 0x2ca60f28549103a 0x2ca42ae8abd1001 0x120c243837905ea 0x226c4a8856d08a6))))) (q (q (q (q (w 0x2af636b8c33109a 0x1e342ae87d50fd5 0xbd648582f51886 0x1f56415855d1001) (w 0x1e3217ac51505e9 0x15ac37d84830aba 0xdec44d82f5088a 0x2af42b6834306f2)) (q (w 0xbd636b8c33109a 0xbd617a89df14ea 0x93237dc6d7188a 0xb0409285110a5a) (w 0x2b40e083ef00be 0xf3c2b585a70b52 0x24e412782f50df6 0x17a127c24f0df6))) (q (q (w 0x30da17ac125022a 0x84454543cf849e 0x56c22046fb8a8e 0x1f72485c2770f1b) (w 0x1f724efc0991876 0x7bc03e80bf0062 0x84c2c086e10c5a 0x129c4ef8747074e)) (q (w 0x1f0c47a817113bf 0x151c2a5845308f2 0x2af636b824f0e4e 0x246c47a813513bd) (w 0x1c9c2a3854b0902 0x1e024efc6d7049e 0xbfc594c6fb0d56 0x1c9c55e89df0f86)))) (q (q (q (w 0x1f724efc6d7049e 0x277c3b24abd824a 0x203c36b8727157a 0x20b42dd88270b7a) (w 0x277e1e7824f0b66 0x1e0436b86ab0e4d 0x93c17f84790df6 0x1f0c05e87650df7)) (q (w 0x1b5c39389df1166 0x16ec41385bd101e 0x1fd41e785b3105a 0xb43ee49df849e) (w 0x2f3404e80bf1687 0x93c5948726986b 0xbfc23587650dae 0x1c9c61a88b30f86))) (q (q (w 0x20643fa88270dae 0x1b5c3938abd049e 0x16f440789df049e 0xf3c2d9882d0b76) (w 0x84c3a349df849e 0x1f404a8979157b 0x151c5e68b43017e 0x93c40186d70e4e)) (q (w 0x91431287809653 0x196a61ac20d0422 0xa140bd833907ba 0x18f4320863b0ba6) (w 0x6540c882d104d2 0x56c25387810396 0x1f7c21f843b026a 0x1c21487090f5a)))))))) (q (q (q (q (q (q (q (w 0x17a41918765088a 0x1b8436d81650c46 0x25e42c280850daa 0x2b45e68273186a) (w 0xe7c36b87270a8e 0xa341278803068a 0x203c594837d0902 0x16ec413831d049e)) (q (w 0x16f42d9882d13be 0x200a003c24f079e 0x1d1c048821312f2 0x1c9c2a38007023a) (w 0x16cc41689df0dae 0x93c1e785bd101e 0x1d9423682e0800f 0x30242c086db115e))) (q (q (w 0x277c1cf80071032 0x16cc4078827105a 0x151c1e785bd0b76 0x1e1278b19049e) (w 0xf3c003821f1441 0x12fc01e819482f7 0xdf61278a188673 0x27121e7c4bd12c9)) (q (w 0x1fd43a3883d075a 0x1f404e809503de 0x209c05f813f097a 0x1f645a187810eca) (w 0x152c0568bcd0c4a 0x20b436b87270a8e 0x924106824d02f6 0x209a2a5c007049e)))) (q (q (q (w 0xa244078b2d0df6 0x1fd4459836d0f86 0x20bc3b2817b105a 0x93c36b872706fa) (w 0x8743a345d38a96 0x18ea31ec3ad0c77 0x12f431e896d0122 0x174c05686250f02)) (q (w 0x20b42a3854b0686 0x209c124820d02f6 0x20bc003824d1662 0x93c36b872706fa) (w 0x11b454c82e08a97 0x209c2a58c091032 0x92410687651662 0x5ec41680070a8e))) (q (q (w 0x5ee127837d105e 0x20bc0bd8b3905e9 0x1b5c127872706fa 0x1e1278b19000e) (w 0x2b420bdc0270535 0x7f4003424f9426 0xdf611a88b885c3 0x1e17088d9000d)) (q (w 0xb860038c0d0f3d 0x2442a5c57510bd 0x18ee2ba88968ba7 0x2bb231ec47f12cd) (w 0x1b9c37688450cbe 0x2f7c32c859a8daf 0x1d6c51787588cb3 0x8e653382388ddb))))) (q (q (q (q (w 0x7d237dc09b0009 0x744a748b9841a 0x7659b84d504f2 0x24a13cc25d0cdd) (w 0x9e449f84210846 0x22fc42281450862 0x311c5dd409384ba 0xb6c00e48d9980e)) (q (w 0x259e1f08a3885b7 0x25e6011833d0dfd 0x20124e2c2e913c9 0xe844c1496792ce) (w 0x277e0858b9c9307 0x279611286fb03e9 0x2212509c4710ac9 0xee407440bb8176))) (q (q (w 0x28661408734910b 0x39a51cc3cd0a35 0x6f45dc4aed8222 0x1faa594c203037b) (w 0x1cea598c80306e6 0x174a5a1c74706e6 0x2aec21845d3875a 0x219a5cec41f04ba)) (q (w 0x1bec0fb48678502 0x302622b86be9773 0x2b02606c16f0f31 0x2e8c3c24ac18122) (w 0x1afc2c24c359056 0x28de1ef8a368d7f 0x1012622c02d0009 0x122c47a407180e2)))) (q (q (q (w 0x311662280be98a3 0x314e137848b0545 0x315620f845b151d 0x2bb262bc8b70ac9) (w 0x59453b4aed818a 0x316e5e5873a98b3 0x8241c7c38f0635 0x279411281f30262)) (q (w 0x279618c82c28413 0x317647a826d0992 0x1ddc3b78b9f0efd 0x31865cf87ea98bf) (w 0x1d0c3a28b9f0e69 0x219e1a6886698c7 0x258c1a682811585 0x82643f82089587))) (q (q (w 0x1594632cb250d85 0x31a604e800498cf 0x31ae231828118cd 0x21ec224854d1435) (w 0xd143fa4c6d8bb6 0x17dc3654c6f869e 0x31ce08386c298e3 0x1dba63ac27f0679)) (q (w 0x10c263bc77b04ba 0x1b4038426584ca 0x19cc2a687ca80db 0x1f2e21b858e80e3) (w 0x10d2442c0c71109 0x2aec59a4c7985a6 0x163c2c884a70722 0x208423387c29577)))))) (q (q (q (q (q (w 0xed46144c7b854e 0x51e0a382649853 0x27f2132c15111bd 0x16442c783b90996) (w 0x252226dc5bf09b6 0xd6404948df890e 0x7cc04d8a648127 0x26c5114a6583ea)) (q (w 0x31f604283269447 0x11ac12e8bb1052d 0x2bce2fe8af29763 0x1d4a636c4f518d9) (w 0x123447a4c7f86ca 0xf841a68b409903 0x160434d8b349907 0x7e234dc4b508da))) (q (q (w 0x13d44fc41f9978a 0x2216115888493f3 0x246a5e2cc630e79 0x5740f84c6390d6) (w 0x554002809b190b 0x3226246843c990f 0x9a2166c2cd18f1 0x31c612463f8c7e)) (q (w 0x31e62738594984b 0x2f8a645c54f03dd 0xb6c59b4be38772 0x19ac5e142db922e) (w 0x1c72335c5e10392 0x17443e4bc387c2 0x2874101405d844a 0x94421987a6991b)))) (q (q (q (w 0x5e41014c8f84aa 0x324e03e81f49923 0x276a64ac0cb0151 0x325e396874d180e) (w 0x7ca528c12f14a1 0x9741774a0f941e 0x326e47185809933 0x1a9a64eca2f0e39)) (q (w 0x5544ed42238446 0x32864ed8746993f 0x1d32651c13503e5 0x88c0544a6794ce) (w 0xae01581768447 0x1d6a652c349064d 0x116c4fd4ca78692 0x12e45f549fb883e))) (q (q (w 0x2ad42264ca98282 0x2ad61a38281067a 0x32ae37d81310405 0x12f4656c4f51549) (w 0xfa616083e8995f 0x21bc2b24cb1943a 0x31ac23182810b32 0x21be1cc85848b33)) (q (w 0x111a659c347164d 0x1592129c25304aa 0x119c3b24cb586be 0x394338446388c6) (w 0x2a645fd4cb793ce 0x276254cc25d096a 0x170449c4cb99092 0x32f600a80be9977))))) (q (q (q (q (w 0x211a54cc46b1531 0x11846544847805e 0x2c8e09a8b229953 0x2eea65fca6703e5) (w 0x9542164bbb980e 0x89c5dd4cc184a2 0xbb417589ee9987 0x1d9a662c7cd05d2)) (q (w 0x33263948cc783f6 0x15aa665c3b10585 0x164a666c4450922 0x13a2667c3c109ce) (w 0x2d3c47f4cd197aa 0xd1c49f4b4f896a 0x139426889fc99a7 0x13964358bb889a3))) (q (q (w 0x2ee60fa8cab03e5 0x1c3a655c9ff0b29 0x2f7266ac72708ee 0xa346014bdd8b9a) (w 0x138e11a84e29807 0x9925d4c3651751 0x157c4b142658442 0x271601189c492c7)) (q (w 0x2f8a659c55f1965 0x8f46184be38456 0x30c62dd8248847b 0x2dc2503c2df140d) (w 0x11544604b718aba 0x41e2af81069183 0x2b02561c55f1585 0x95452e4ac1868a)))) (q (q (q (w 0x174e10985d294bb 0x31b2433c55f10cd 0x157c55a4c6d8ab6 0x18ee109863a956b) (w 0x266a5f5c45517d5 0xd3436b499b872a 0x24e23980928daf 0x19aa021c0550085)) (q (w 0x171c5db466b9496 0x2cfe1a28b3e976f 0x2b024c1c3451305 0x11645ce4ac1800e) (w 0x32a60e58ca8973b 0x32aa021c2b90085 0x8a43974885910a 0x299c0f842298456))) (q (q (w 0x2f540c38a1c94cf 0x1e9c23484309957 0x112a66bc25104aa 0x5740fb444b8046) (w 0x14c43864cd98136 0x337614a817699b7 0x337e37585fb16b9 0x2ba5a7c55b169d)) (q (w 0x17044264ce181f2 0x339604e8c4099c7 0x2b12673c87b17bd 0x11f44a7843b02d2) (w 0x9dc04e833299d3 0x9c604e827099d7 0x2f1a4bac4c312e9 0x33b60f98bc7814e))))))) (q (q (q (q (q (q (w 0x33be2028ab10535 0x7d2678cc2d03e9 0x8414d4ced99da 0x28c0764cf38046) (w 0x33de4f981bc99eb 0x33e622f84610ea5 0x33e43b084790f7d 0x33f6212844699f7)) (q (w 0x10ea67fc31904e9 0x5244ba4d0189ae 0x340e1cc885e92eb 0x1802682c3b513f9) (w 0x12342b54d078aea 0x342e1b7856c9a13 0x2312686c059015d 0xa8c03b8033002a))) (q (q (w 0x3084019c26f0552 0x5443bf4077891a 0x123401942a3800a 0x8942ca403386de) (w 0x21b61a8886c8553 0xcf2462c5510865 0xd243c84d0f850a 0x344e1cc83229a23)) (q (w 0x345623783530ac9 0x10c2569cad30879 0x15d43f14d1794ba 0x15e44374d199452) (w 0x346e5b285a890df 0x25c250ec4a51439 0x1bfc4514d1d8bd2 0xe3c1024d1f8f46)))) (q (q (q (w 0x348e19b87cc9a43 0x312c3c04d2585d2 0x349e0fd875a9897 0x82a68fc7cd1a3d) (w 0x34a6252838f871e 0x146a695c2eb1a49 0x34be1138d2d97ae 0x34c63a483c31021)) (q (w 0x6fe25281bf0a21 0x10ea171c2e30b29 0x5b216ec2dd09c2 0x123c58644a59a1a) (w 0x1b0623086c09a1b 0x1002586c4831619 0x132c40b4d3386ba 0x251a483ca3f120e))) (q (q (w 0x7ec3ae4a3f8292 0x34de59c805e9a6b 0x2d1a68dc67b1a35 0xd0c2b64b478112) (w 0x19263248d0e9a73 0x343e2c0854d0d21 0x110269dcb03085d 0xc8468b48c99192)) (q (w 0x27f2190c39d0726 0x53409e43938772 0x196c2bc8b1e827b 0xe762988758829b) (w 0x340258fcbd316a5 0x12d42034b5384ea 0x345e25a87ee9a03 0x11324c8c3631321))))) (q (q (q (q (w 0xd5c3ad4d3d8bb6 0x350650a89e49a7f 0x1e02498c4c31261 0xe9c35f4d438b86) (w 0xf841a8833a9a8b 0x16840d88ad89a8f 0x231c66945a18b36 0xae416084e895b3)) (q (w 0x22bc2a886909a93 0x18a46454d4b83de 0x12344a44c8b9712 0x353e2348bfa9a9b) (w 0x1b8e11386e30fc1 0x35460c186810355 0x326267ec4f119f9 0x171c55b4c998986))) (q (q (w 0x354e4c68564956f 0x1c4242dcc0710b5 0x11145944d55980e 0x356632086669aaf) (w 0x356e2bb84af0b01 0x357625e82150b11 0x357e5ac8a2f16b5 0x2e726b0c1090c75)) (q (w 0x1a2c4364d6386b2 0x116c425866290db 0x2782331c007083e 0xe7c5ce484b8bb6) (w 0x24fc03f832093c3 0x295c45f884504f2 0xa04502432188e6 0x28c13b833294af)))) (q (q (q (w 0x13d417f89c09acb 0x11326b3c5230a52 0xb4421a4d6989ee 0x190a168c4c5032a) (w 0x1316133817d0c36 0x186e00385590f21 0x3012321c2351769 0xd3443c486790ce)) (q (w 0x2dbc3ea83e1180a 0x2d643e08b131056 0x21323eac84d1052 0x1f563ea8bb58b86) (w 0x2ae64068b591571 0x2ca26b5cb731099 0x2a3c3bf86ab0486 0x205c373841f117e))) (q (q (w 0x2dcc229848d1332 0x156c1b9856d15f6 0x1f5455c83e1103e 0x2004589882b0ec6) (w 0x1b9c42789809333 0x266255ccc050426 0x1d5e3f987d50eae 0x213228fc4c30a3d)) (q (w 0x4a412647d58b96 0x1fac39d8ab90fda 0x47454e49998b96 0x1fdc2e581db1332) (w 0x2a765a88c049333 0x2a743f685cb1271 0x1fdc4cc87750422 0xb5c18a49998fd6)))))) (q (q (q (q (q (w 0x2a7605688b0862b 0x75c2a0858b048d 0x93218ac315153a 0x13bc18a812503be) (w 0x198c25382be862b 0xc5410f8ae68a83 0x32ec3f882810a82 0x1edc4cc895111de)) (q (w 0xc562e587eb0eb2 0xc542a0c48f11b9 0x1f6412643158b96 0x15c405e8999815a) (w 0x2efc17a4a9d8b96 0x2a7429689d315cf 0xc5618a87f916a3 0x22c408a85cb0491))) (q (q (w 0x2a6a458c1df03ae 0x83411887f70aea 0x1edc239841f1162 0x2d443fc85cb0a82) (w 0x1dd43ac83150f1e 0x8c412348b183b6 0x219c3fb4d6d8b96 0x1fb43f583e11ada)) (q (w 0x1b943f888b11272 0xc543c78b510ff2 0xc562e585410f6e 0x1f5418a892d0fdd) (w 0x147c62a43158eae 0x1d5e1d38d5c8a3f 0x10b23eacae9085d 0x163a433c4b508d6)))) (q (q (q (w 0x50449848b18b8e 0x1b52498c84f117e 0x2ba62ba885d19ce 0xc061a6830107f9) (w 0xa724f8c09913e1 0x1b8c0754b51804a 0x16e42d44ce7844e 0x33d60238cf49adb)) (q (w 0xefc6b7cc07000a 0x84c3be87430246 0x35c6411820d0422 0x217a537c4b514dd) (w 0xeb46524d738a8e 0x21b62f4886c9aeb 0x25826bbc2191651 0x1841834d798742))) (q (q (w 0x35ee0eb824680c3 0x15b42b5837b0921 0x2b6656c89d89afb 0x16026bfc4bd0d91) (w 0xfba6c0c579072a 0x135415e4d8387e6 0x361e49688209b0b 0x6aa6c4c2370b1d)) (q (w 0x1f84371817f01ba 0x1e5c0fe8d869b17 0x87413e4d879aee 0x20546c3876084fb) (w 0x1f6407c82489b0f 0x15044104d8d848e 0x1e5c0fd81fd0e46 0x1fc26c7c7611aee))))) (q (q (q (q (w 0x2443918821109a 0x17940f781fb03fa 0x5146c788fd12ee 0xe9c6bb87970ec2) (w 0x208c3be8d870986 0x3634106821f0436 0x8740d148fd8e86 0x8743f082489b0f)) (q (w 0x23f410e8d7b11fa 0x9246bd87e091fb 0x7f44104d7b843a 0x1e5c3b088fd0b96) (w 0x7f43b048fd9aee 0x2640de892e9b1f 0x364610f8bae925f 0x35dc3cb81fb0ec1))) (q (q (w 0x24be4978d938e46 0x252e5bf85e91295 0x208c2dc88250ffe 0x24bc3f887230b86) (w 0x35dc3cb88fd103e 0x2c1e25e8b069b2b 0x15e46814d978422 0x1df44df87429a07)) (q (w 0x35dc3cb82110426 0x18ac06b81ea937f 0x340c1cf854f0aee 0x1f5c3d4870510be) (w 0x23f440f8d770f2e 0x16e441240d7873e 0x208c4df87ff145e 0x36543d4c7f10b86)))) (q (q (q (w 0x346c41247d7925e 0x1ffc1a28a2f0cf2 0x3644411839f137e 0x1fc403e8797000e) (w 0x1f5e3eb8d77125e 0x364a06dc0db0dc5 0x363c3cb47d78fae 0x340e410892f9aee)) (q (w 0x191428047d78fae 0x2bf447f85890746 0x168429345019b02 0x10144ef810515f2) (w 0xe5c64183e1074a 0x7b42c443a585fe 0xe7c25a89710faa 0x1b1442788bf108a))) (q (q (w 0x1ffa0f6c0070aca 0x4745dd49df869a 0x84c10887430efa 0x170c2b64d1b841a) (w 0x1fc41a287fe9b2b 0x366e1a887fe9b33 0xa8405f816705e9 0xccc13880050ade)) (q (w 0xd0c49788210fae 0x366c39189df0f7e 0x346c3cb47239b32 0x86c59449df9aee) (w 0x36666cb877d1a37 0x1e5c3df8cfb05fe 0xe7c47e881f1aee 0x59c02f4d9b8ec2)))))))))) (q (q (q (q (q (q (q (q (q (w 0x2fc01780ad000a 0x322261dc11d1876 0x4d40f58c19094e 0x24406b81e30c56) (w 0x366c1bd8c3b0e86 0x1f5c1cf89df0ec2 0x20846bb87970e46 0x364441140d7925e)) (q (w 0x35e497882101ae 0x10e405f88590069 0x47461d877d1aca 0x1d0c25384bd102a) (w 0x1b544c088ff1a0e 0x209441189df18b2 0x213458988990b86 0x207c6bb8797000e))) (q (q (w 0xccc3ff872311fa 0x35c3f887d706e6 0x35e6c9892f1042 0x91a0f1c8f70fc1) (w 0x8cc3f244398c4a 0x1f5e11a8bac8e47 0x216636f869d1a1d 0x277e18281cf0a51)) (q (w 0x17a594c21d1651 0x23dc17a407b80f6 0x18925d6c2350d56 0x2f41244d0f815a) (w 0x252467d4d65843e 0xe446cc4cfb88a6 0xbfc6bb879701ae 0x366647e881f0f7e)))) (q (q (q (w 0x1ea661d80990f51 0x2bdc18c82c507a9 0xc740f7808f0102 0x1ea43a183d30426) (w 0x22bc34881390aa2 0x160437086db0c5a 0x30642ba869b096a 0x16e42468825102a)) (q (w 0x207c382856d0ade 0xa3406b839111fa 0xfcc6ca88231b32 0x1d844418d770f2e) (w 0x15fc59483d2858b 0x35c162837307e6 0xb0c2678d8887a7 0x1d0c40a83b9079a))) (q (q (w 0x1e5c191898304ba 0x1a6e06b83911aee 0x2dec1f780590a21 0x28844b782371ada) (w 0x1a2c64188250b4e 0x208c2e1869b0bd2 0x1fc43df87ff07a6 0xb141a1837306f6)) (q (w 0xe4447e881f07e6 0x16cc2d440d781ae 0x35c6c78820858b 0x35e6c98d770f2e) (w 0x202a1e9cccb0b21 0xf4a1f7c0d70b9a 0x202c11a87d7199e 0x8445c143d381ae))))) (q (q (q (q (w 0x202c2e483d28d37 0xeb433c43d381ae 0x18940628ce68e0b 0x4a446c476190b6) (w 0x1ea606b880b1b26 0x17246c981291415 0x202c1bc8d028f7f 0x1d0a3ffcd9301ae)) (q (w 0x844109877d0f52 0x8346bb879701c2 0x83c1e9877c8f53 0x35dc3cb83c50e86) (w 0x172459780d71016 0x20d21e9c0d71016 0x216c4108aed0c4a 0x1fc43be87430f52))) (q (q (w 0x35c44df82110426 0x1e5c10683d31046 0x364c06b880b1aee 0x202c094824887a7) (w 0x1e5e6c983ef01ae 0x1f640dd85a707e1 0x1ffc20e841b070a 0x35c4058d930252)) (q (w 0x20fc080824d07de 0x4a420e841b043a 0x202c1f7831d0ffe 0x6ee3cb8d9301ae) (w 0x70c29d83cf103d 0x93417b845307a6 0x86c3a1877d075a 0x2f741f78129043a)))) (q (q (q (w 0x1e5c6c980d71016 0x1f620ddc8230376 0x6ec68143cf8202 0x24bc0a188208377) (w 0x35c40581bb0fe2 0x35c3df880a8287 0x11d465a40d78286 0x6ee67e83e68287)) (q (w 0x14f21e9c4b50a41 0x1c419143ef8992 0xd641cf853900e3 0x226c06b44c984ba) (w 0x124e22284928e87 0x35a241c48301ad 0x1114145447d88fa 0x141e28380d68517))) (q (q (w 0x1442228c45101ad 0x11140b64511888a 0x121624280d682db 0x35a240c48101ad) (w 0x11fc06b4487890e 0x1246222849088ff 0x35a281c50301ad 0x143c06b450d8a1a)) (q (w 0x113e22780d68a1f 0x35a284c50901ad 0x5ac06b416982d2 0x1df648d80d682d7) (w 0x35a153c445054d 0x27cc06b46b78d6e 0x1ea63ee80d68f2f 0x35a3dfca0d01ad)))))) (q (q (q (q (q (w 0x234c06b47dd965a 0x1ffe4c580d68fe3 0x35a405cb1701ad 0x2b2c06b4815966e) (w 0x20864a780d6903f 0x35a289c51301ad 0x2ce406b482390a6 0x20d62228c00904b)) (q (w 0x6f241fc44517fd 0x1dcc06b41bd888a 0x214e47780d68ee7 0x35a42dcbcd01ad) (w 0x111435748839356 0x226e2228b188d5f 0x35a00ec01d01ad 0x111463d463d8c7a))) (q (q (w 0x23be2228bc491a7 0x35a16dc2db01ad 0x255c06b48fd98c6 0x24be67480d69237) (w 0x35a2b4c56901ad 0x2c3406b4915922a 0x255e69b80d6929f 0x35a252c4450949)) (q (w 0x1b9406b48df91be 0x6fe22281be81af 0x346a372c4451af9 0x111467d498b888a) (w 0x11ac25a84c8888b 0x18ac2a7896c8993 0x153e1d680910426 0x144a315c1cb0a45)))) (q (q (q (w 0x10022b3c5cb0ace 0x17a4b6c3e501e6 0x69c0d6817f0086 0x11c06280df0c4a) (w 0x10e11382d705be 0x7ca06fcd170fe5 0x1dfc11980a10546 0xb5e4db87988547)) (q (w 0xc5641383150e49 0x1dfa4d5c3e11ac1 0x84c1088745180e 0x91c08a8624937f) (w 0x1e402f49f38492 0x91c12481b901f2 0x2836672800480f3 0x2602565c3e11001))) (q (q (w 0x2e541554b0d8426 0x2c5e140855f067a 0x2ac64a68ab10da5 0x1c7a528ca511519) (w 0x2dac4268b199a6a 0x87c5fa87ce9653 0x20323e7cd91057e 0xc8c42986731972)) (q (w 0x1eec12e8347173a 0x2cb63fd814912aa 0x2cb43bc823513e5 0x2d346c888090722) (w 0x204459487ed0f9e 0x2ca61c88d908f9f 0x1f3a596c37b1235 0x148a3e7c8110b86))))) (q (q (q (q (w 0x203a0c7c18f0316 0x1f3e3e789a19342 0x22f2597c4cf0b19 0x261259bc2350b8e) (w 0x1bec3c949858b8e 0x13544104b398f9e 0x7cc0978b3896d7 0x8c4100871f03ea)) (q (w 0x1d7440887cf0f26 0x2e0e59c81f896f7 0x5540028b391909 0x20443e787930462) (w 0x1de446b8b829673 0x22f611888bc9707 0x2e5612381150fb1 0x20441dc83cb0635))) (q (q (w 0x203c40885c31422 0xc6e3e7879316f6 0x8c40f9883b10f9 0x203c6c888109077) (w 0xcc40fa4a1196f6 0x1f3c3c988110462 0x2f361bf8bc59422 0x2dec40789511021)) (q (w 0x1b0411c877897ff 0x2ffc243848f101a 0x202453d86731092 0x1cfc3f680890722) (w 0x2f145e6875d0ff6 0x203c508831b0e3e 0x20443e7879316f6 0x20442e18bcd1a12)))) (q (q (q (w 0x170c2b68b7b101e 0x8e65bd880f1022 0x1eec3bc81411739 0xd0c1bd87ed117a) (w 0xe442b6884d0dca 0x2ce4404875d1422 0x170c3e787930472 0xc6e5bd880f1022)) (q (w 0x2e0c360c14113b1 0x97419186731092 0x20343dd83430fda 0x214c596856d109a) (w 0x2ce43ae88090636 0x8c450883910472 0x20443e787930b86 0x32ba11ccb7b101e))) (q (q (w 0x21ac450431b8396 0x24c430581768dcb 0xa40bb47cf8396 0x228610c8cec9023) (w 0x2d1a45ec3ad17b5 0x1fec11dc3ad0476 0x284645087ed0472 0x2ce64068b5901ad)) (q (w 0x1cfc1178a5103e5 0x2ce411c84b51422 0x91c3f482489423 0x27044128219040a) (w 0x8e450885751026 0x4c40cb899c8fd3 0x7cc10182470b4e 0x147a4cec2190263))))))) (q (q (q (q (q (q (w 0x8b439f8779075a 0x2672508c20d045e 0x8e24cec8131382 0x130c2c04a119422) (w 0x8e462a88af0db6 0x32a46bd880c94a3 0x15d452883ad0e7e 0x1d743f48239133a)) (q (w 0x1de2528c8a10fda 0x15d45088a5114e2 0x1d743f48239133a 0x294631b88a10fda) (w 0x2d646548a690ef1 0x26742ba8a1114a2 0x22843f682390fd2 0x220440447e98eba))) (q (q (w 0x285a3f4c2190fd2 0x118425e81cb09ea 0x26c0fa499d8aea 0x28463f4871f0432) (w 0x11cc21a832b0d39 0x355c46f432b84ba 0xeb4261832b0f76 0x1cfc03e88090ef2)) (q (w 0x2b5c0fa815513ae 0x8e409a8a11000a 0x8644ad87ed0eba 0x8640f987e90e3e) (w 0x17962f281ee8657 0x202c5fc837b0c79 0x2c9417d81ba8e7f 0x2a540e281cd0bb6)))) (q (q (q (w 0x23fc27a8cad0daa 0xa0422f84bd0aea 0x32b40e5875c8377 0x275e243856e8fd3) (w 0x52411c821116ea 0x28444e089549423 0x2a9c2884a1186f6 0x34a453a844f14a3)) (q (w 0x2a642ba88130b4e 0x8e4108884d0fda 0x28443dd81490a2a 0x1f3a534c7791632) (w 0x24cc3ae8d7f052a 0x1fb445786531132 0x23fc54c86db0dba 0x8e425e82110aea))) (q (q (w 0x28443dd846b0292 0x29a214ac7791632 0x2e3214ac2951382 0xe3a3e7c45f0502) (w 0x1adc0b58169030a 0xa243fd87cf08fe 0x27043a1438f851a 0x160c36a81650c1e)) (q (w 0x1c3fd8347071e 0x8e43bc84bd0422 0xc7440982951012 0xe3c58987ec871f) (w 0x32b21c7cb191026 0x114c3f445838396 0x12f4108856f1016 0x6ec3fd460f8472))))) (q (q (q (q (w 0xd0c5fc83730c7a 0x1eec1c785970c1e 0x145414a88091a9a 0x84400387a50e02) (w 0x6ee58c82390ef2 0x130c1a38b1701ad 0x20243f687fb0f76 0x2d64580884d0a82)) (q (w 0x8e43bc81bb101a 0x34520ddc9a11632 0x107c4ba42399072 0x1b1214ac21108ae) (w 0x183e509838f9262 0x1ade0dd8bcb0f25 0x80a380c1250f51 0x2b435b82191962))) (q (q (w 0x32d235bc1bb0f26 0x8640fa477988de 0x1eee10c82468f4b 0x1adc38f82010eb9) (w 0x6ec3c9832b101e 0x153459d85648377 0x356418346b78a8e 0x32fa163c2c704ce)) (q (w 0x219a3e7c187045a 0x1fa6339854d1092 0xbd405c816703f1 0x343c0dd822d048a) (w 0x8040fe871f0f26 0x2e63ae81bb101e 0x202a0b3c5b90499 0x6ea0fcc63d17f2)))) (q (q (q (w 0x1e4c0fd871f0d56 0x1fb605c875d0656 0x5aa2f2c9770bc9 0x6ec3f682f51316) (w 0xcac3c981fb0e3e 0x91a05cc0b90eba 0x65c34041bb8436 0xcac6c582448657)) (q (w 0x1f843128bd88e3f 0x2bba3aec21b0226 0x78c67a479386aa 0x1fee1f3833a8fdb) (w 0x10ea404c21b13e5 0x203622885130942 0x203e17482ed088d 0x1d52409c34f0f99))) (q (q (w 0x31944cb483983fa 0x268617582e9069e 0xff24f9c84d0e2d 0x1f8c17582e71652) (w 0x348a508c8390fbe 0x59417582e9000e 0x1f7a508ca110d0e 0x284405c83bd1b22)) (q (w 0x1f7a508c8390fc6 0x29c641c8a698ada 0xa423388bb0535 0x22ee17582e905ce) (w 0x1ecc3e68aa78eaa 0x27ce45d89f2962f 0x2fca58cc5c312a9 0x1f7c58c87171652)))))) (q (q (q (q (q (w 0x349433d88451072 0x113258cc00705d6 0x17ec58c87b308ce 0xba40038d250cfe) (w 0x1f243aa82eb05da 0x1f32508c7e31422 0x2c6650880b906a2 0x129c25c8c490ee1)) (q (w 0x2ce63ed87d30cc6 0xba4247848d0eaa 0x20e43ef85c105da 0x1f8c38b8b190ae6) (w 0x28441a188390fbe 0x123c2468b388ae7 0x15cc3aa85c3106e 0x1f7c3f182ed05d2))) (q (q (w 0xd343e645739072 0x15cc3d98a110172 0x20e467187de9633 0x1f241a387cc9673) (w 0x1ecc50887e31672 0x1f3258ccb190ae6 0x1ecc58c871706aa 0x1f7a2b9ca110ae6)) (q (w 0x2a9c3d94a118b9a 0xd0c1ba8b16954f 0x29c441c87df000e 0x29c638b88391422) (w 0x1f32350c41f0d41 0xd741cf808d157e 0x2c5e17582e9000e 0x1f6c3e984b50cc5)))) (q (q (q (w 0xbb4174848f091a 0x1f22331c8390fbe 0x1f7c3318afb162e 0x29c43aa80b91072) (w 0x19322b9c5730e2e 0x119c014829b1a7a 0x1d542b987b306ce 0xbb417482e7000e)) (q (w 0x15ce53880b90e2e 0x19f2538c4610899 0xde43e680b9073e 0xbac17482e70686) (w 0x2c4c3e48b178ada 0x15fc68c4b198b72 0x8dc39b487590ea 0x2e7c56087e71442))) (q (q (w 0x2e442687cd0f92 0xbac1748cbb0b86 0x35343d9892d0fb6 0x1f9a510c8390fbe) (w 0x28843f18b1910ea 0x1d5449687db08c2 0x1f7c17682e9000e 0x7ec3aa48759072)) (q (w 0x34aa43ac8750e2e 0x2e643f18d950686 0x1aa4352865f0dd2 0x1c3aa845b101e) (w 0x20e43ef82eb05da 0x288643a87d3083e 0x237455986630fc5 0x10c412e87b306f6))))) (q (q (q (q (w 0x51440786a3117e 0x2c4c3e4875508b6 0x1c51087e70b72 0x1f4c20f88390fbe) (w 0x34622b9c57310ea 0x16e434387e710f6 0x15fc1cf86639496 0x21d62b08a110172)) (q (w 0x346446ec5b90fcd 0x21d2510c8650dd2 0x22640fc487586ba 0x11fc58ccd4d14ea) (w 0xb9c2ba888c9673 0x1dc25bdc2eb05da 0x84c10887370e46 0x24e62dc89388e6f))) (q (q (w 0x2e42648b2d0f65 0x16e458987c91272 0x12d42368b7b0fce 0x1c28a8b390fa6) (w 0x1f3249cc7550ae6 0x2f7439b80b9145e 0x1f244a787e70b96 0x24e43ed84831132)) (q (w 0x2c543e647378ae6 0x1f4c42683430f92 0x11fc2e18d950f66 0x1f8c4a88453090e) (w 0xba417380070e6e 0x1c5a39bc57305d6 0x1cde3aa873703f6 0x2e21bac3750171)))) (q (q (q (w 0x21d62b08a1110ea 0x1f3249cca21066d 0x7f43ef4a1186a6 0x354c5234a218e6e) (w 0x1652596c36508ea 0x34641fe8391043e 0x1b0c366887b0d1e 0x11d45968565094e)) (q (w 0x2ce61b282eb05ce 0x2e2510ca210ea9 0x172405c436986d2 0x16de2db80b88b93) (w 0x2e22e0c5c10171 0xdac05c41238246 0x16f62de80b886d7 0x2e22e6c5cd0171))) (q (q (w 0xde405c45c58b8a 0xef61de80b886f3 0x2e21b6c36d0171 0x102405c45cf8b9e) (w 0xf161e280b88813 0x2e208fc11f0171 0xf0405c43bf877e 0xf0e1e180b88783)) (q (w 0x2e21ddc3bb0171 0xfac05c430d861a 0xfb61f680b887d7 0x2e2205c40b0171) (w 0xc4405c430f861e 0x104e20980b88623 0x2e2207c40f0171 0x103405c437786ee)))))))) (q (q (q (q (q (q (q (w 0x4a609480b8881b 0x2e21d7c3af0171 0xecc05c43b18762 0x46608c80b88767) (w 0x2e208bc1170171 0x49c05c412b8256 0x107620e80b8824f 0x2e220ac4150171)) (q (w 0x106405c4417882e 0x2e620d80b88833 0xf421bfc3f306fd 0xfcc1ea43d187e6) (w 0xfce1f985d087ab 0xbd2138c37104e1 0x12e451f441b80ae 0x28fe2308d688ba3))) (q (q (w 0x2c9a4f8c11d13e1 0x16e40984b278abe 0x26762ad899c8263 0x2d4a4bac21112e9) (w 0x16e43a142b98572 0x24e510809296a7 0x159a5c1c45f1acd 0x12d442c45678b72)) (q (w 0x2e362ad8c6a90b3 0x10722ccc55b0b31 0x150a5cec3770252 0x142602f87d90a12) (w 0x291c2a1c4770ea9 0x25f45e2c6cb0ca6 0x25f62e387db0462 0x292a5e6c34f1a3d)))) (q (q (q (w 0x1b344be868f0722 0x28b42aa85c90aca 0x1f6c2a18a210f16 0x1342e48bcd0b8e) (w 0xac41578051009e 0xef42c8497d8566 0x2f661a48d1e979b 0x1344098bcd0f92)) (q (w 0xac41578051009e 0x28843c582310566 0x328c18b4bdd92fa 0x1acc35a88bf10e2) (w 0x1f6c3e98543148e 0x163c25384cb099e 0x25f4510878b0462 0xec41614bff97ba))) (q (q (w 0x30662c88bf51803 0x28843c5823117fe 0x11c43aa4bff92fa 0x15543f887e69877) (w 0x129c52385650fb6 0x194c34588710b1e 0xb9c1c883fd0d1a 0x2f745ff859105d6)) (q (w 0x28843c5823112fa 0x25f65db8a448fe3 0x1fc42a18c3b0fb6 0xabc028804f009a) (w 0x28843c582b30562 0x1fc624389508a87 0x216a2a1c5430fbe 0x5941a04bdd814e))))) (q (q (q (q (w 0x2ffe2ac8d1e8683 0x1e2a624ca210f15 0x1d0a445ca211116 0x222c5224c638b86) (w 0x14415782b1009e 0x2f12635c2b3009a 0x347a430c23110c2 0x17244308bc59a2a)) (q (w 0x144027804d1672 0x1e2c15982b1055e 0x2f12430c5551442 0xabc028804f009a) (w 0x292a59cc2b30562 0x163c1c885c506ca 0x10bc25382250552 0x22fc3478a290a9a))) (q (q (w 0x1b0c36286cd10f6 0x11bc2aa8a210f16 0x1f6c2aa81351672 0x150c3d98c6b10c2) (w 0x4643ec82468553 0x15744c348618492 0xdac3e487cd04ba 0xd0c17582e905ce)) (q (w 0x193c1c882789453 0x1dc414b84a7126e 0xb9c5f4825d183e 0x126a13cc2ed05d2) (w 0xa453f8cef0386 0x9e43e4884d0e2e 0xd0c22987db1452 0x15b44a880d70eaa)))) (q (q (q (w 0xaa43ef82310b86 0xbac17482e7026a 0x150c3d98a210f16 0x7cc3c5427998d6) (w 0x1e2c11282791442 0x132c3ed42799442 0x1f6c5968c188553 0xb6e25382db099e)) (q (w 0x97414b8c711969 0xd7c17482e708de 0x291416d858e9453 0x150c3d987c91452) (w 0x14415782b1009e 0x9e451682b3009a 0x28a613c8a2c85b7 0xb0c2658b2d0fb5))) (q (q (w 0x164425383bd076a 0xb6c5148bf50b1e 0xaa216dc5430f66 0x1c5c1618a5b07fe) (w 0x256c1de83b50796 0x13c02682eb05d2 0xacc15882af00a2 0xaa61c88a210f16)) (q (w 0xffe17482e71761 0xffc514c7431489 0x1f2442987db1a72 0xe442c787550552) (w 0x1345fb88ed0b5e 0xac41578051009e 0x1f9c2a187b30566 0x2ffc16d427984f2)))))) (q (q (q (q (q (w 0x13c02682790fbe 0xacc15882af00a2 0x9e6510878b044a 0xbac17482e71629) (w 0xb6e0b28b268553 0x157c17582e91649 0x150e2e4856c87ff 0x150c1a18375154d)) (q (w 0x15b22a1c2790abe 0x150c38b8a2d86f2 0x9222a1c7cd0b92 0x2a9e2e48a7f8252) (w 0x15cc3c58b158462 0x19c413c4b2584f2 0x25f622b897c965b 0x1b0c59688610fb5))) (q (q (w 0x1c5c1ab833702ca 0x17242a187df164a 0x1e2c17582e90462 0x9e43e6855f0ae6) (w 0x13c026897c8a87 0xacc15882af00a2 0x1f6c13c85730f16 0x1b0c13c86710aca)) (q (w 0xd3c13c855f07fe 0x1d524bec7cd0a86 0x2cb613c8b2588c2 0x114c59684dd0fb5) (w 0xcda596c97d0fbe 0x2ce617582e9068a 0x13764be84dd0fbd 0x1ecc3aa834d13e5)))) (q (q (q (w 0x2ce43e484dd091e 0x107c40786a90cbe 0x9e43e6855f0fa6 0x1f7c2df8b2d0a86) (w 0x15cc3c58bb712fa 0x20dc3d944dd84f2 0x9e45b487e7173e 0x25f43ef85430f9a)) (q (w 0x24722dfc4dd0fb6 0xb9c1fe85c30722 0x1f7c2b9878b05d6 0xd441ff868712fa) (w 0x1f342a185bf0e2e 0xdbc6ca43ff84f2 0x1f244be87df0ae7 0x203c354865f1672))) (q (q (w 0x2cb444587d3083e 0x1f3413c855f0a86 0x222c1ff84dd0922 0x9dc299427984f2) (w 0x291411681590882 0x129c25e84b50ee2 0xb9c2ba8555111a 0x13c02682eb05da)) (q (w 0xacc15882af00a2 0x1a821ffc2790fc6 0xbb417482e7096a 0x23d226ec2790fc6) (w 0x11e43aa45338902 0x28843c588fd0f66 0x207c3d94543964a 0x11a423584550fbe))))) (q (q (q (q (w 0x296a2a1c5430fa6 0x1dc41c883bf1aba 0x1c5c0948a89082e 0x21c44c9834306ae) (w 0x148435986b5109e 0x13c02682ed05ce 0xacc15882af00a2 0x150c510878b0f9a)) (q (w 0x9e43f187db096a 0x1a861b5856c8b7f 0x1f4c2df88378fbe 0x6a40df85aa8b7f) (w 0x70c3b88159045a 0x148451984a7097a 0x9e43f182ed05ce 0xd0435841598fb6))) (q (q (w 0x1e2c17582e902b2 0x1f342ac85431442 0x1f6c2df86a10fbe 0x1ecc1a98c6682b3) (w 0xbac174815911fa 0x15642a18a210f16 0x16fc35087df0f9a 0xffc3f341598fb6)) (q (w 0x150c510878b02b2 0x5663ed86a10fbe 0x6a638b82010ea9 0xd061b5836d0fbe) (w 0xd4c17582e918c9 0x15a43ef83ff9a2a 0x10522a1c34102b2 0x347a186c30d0776)))) (q (q (q (w 0x144027804d0a86 0x1f4c15982b1055e 0x15a43ef8bff0f66 0xabc028804f009a) (w 0x5641a082b30562 0x15d464d8d188777 0x16ac2ac84a70fce 0xb0c28187cd0a7a)) (q (w 0x1f7c20a8391075e 0xeec40f8485061e 0x1f8c0ac8341061a 0x141416143bb84f2) (w 0xc341878415075e 0x34643f381590682 0x107c40786a50dd2 0xeec2ab87d308ae))) (q (q (w 0xd4c19f453d84f2 0x1aa432f82eb05d2 0x115c20f8557101e 0x13429e87b31a3e) (w 0xac41578051009e 0x29a43e983bb0566 0x227c3ef43bb8682 0x150e47e87b28a7b)) (q (w 0xb0a2b4c46508f6 0x122c20a8911075e 0xd04186830f04de 0x1eca20ac3bb02b2) (w 0x15a43aa45bf9422 0x1ba443885650ad3 0x14143f385551a32 0x28843c585bf04f2))))))) (q (q (q (q (q (q (w 0xeec0ac853d082a 0xd0418689e50682 0x1345ff415982b2 0xac41578051009e) (w 0x221c38b430d8566 0x28843c587550402 0x209461e4341906e 0x1c5c04f8129017e)) (q (w 0x34541a183570f66 0xfb443887cd0aca 0x148426e87e70d6a 0xbb417384b516f6) (w 0x9e43f183410fa6 0x154a1ddc159061a 0x107408083af0fb2 0x12140d4830f0252))) (q (q (w 0xebe1dd87db02b2 0xbac1748357067d 0x1056094824c867f 0xfb43ec833f0e2e) (w 0x197c3748d190fce 0x107c22386a90d4a 0x1f4c17682e9075e 0x56418682790682)) (q (w 0x1eca0acc3bb0fb6 0xd043e9815907fe 0x6a20acc7cd061a 0x1f4c61d815906da) (w 0x20e43c541598682 0x1f7a0acc83702b2 0x11d42a141a98b9a 0x1e2c0ac81a908ba)))) (q (q (q (w 0x1342348a451442 0xac41578051009e 0xcfe0ac81a90566 0x12d43b88a591489) (w 0xcfc446878b097a 0x1f6c2ba85551442 0x6a42de85cf0fce 0xbac17682e702b2)) (q (w 0xabc028804f009a 0x9e43f182b30562 0xcfe14487dc82b3 0x1b0c1a0c1651a45) (w 0xebe17582e90aca 0xeba1ddc81302b1 0x1a1a1ddc3bb0ad2 0xbac1748a4b0682))) (q (q (w 0xeee1dd8c488683 0x30ec0ac89a10f99 0x1345ff83bb0fa6 0xac41578051009e) (w 0x157c4eb43bb8566 0x144027804d1a3e 0xdbc15982b1055e 0x1f6a1ffc3bb0fbe)) (q (w 0x15bc5e4845309ba 0xffc1dd87df06de 0xeec3ef836f13ae 0xffc03b8a4487ff) (w 0x144027804d0162 0xdbc15982b1055e 0x2a5203bc3bb0fbe 0x1f6c25a84dd0a8e))))) (q (q (q (q (w 0x1f4c44c8bc908a6 0x256c46f820d110e 0xbb417380770e2e 0x1cdc3c582790fc6) (w 0x1f9a03bc3bb0fbe 0xeec3ef855d129e 0x144027804d1a3e 0xffe15982b1055e)) (q (w 0x1f8c17682e70f69 0x1f6a282c54704f2 0x1dc3d9850507fe 0x14162af8d1e87ff) (w 0x144027804d07fe 0xffe15982b1055e 0x144027804d0a09 0x141615982b1055e))) (q (q (w 0x141423f86e50add 0x13c02683ff148a 0xacc15882af00a2 0xeec3ef87370f16) (w 0x1e2c0b48cf087ff 0x14141dd87df0e6e 0x19f21ffc3ff041a 0x226422989871212)) (q (w 0xba41738373013e 0x1f7c39b878b05d6 0x1f341a683ff0776 0x14160ac80770f66) (w 0x1f6c3e986b507a5 0xa6c241847f0ca2 0x114c3aa80291176 0x1f8c17682e905ce)))) (q (q (q (w 0xffc1dd87df04f2 0x1dc3d987cd069a 0xf4e282871702b2 0x9e41e989390ad5) (w 0x1f341a683bb0fbe 0xffc0ac80770f66 0x1c5a03bc2eb05d2 0x9e43f188bb162e)) (q (w 0x56603b87c91a72 0x280c06b84b50fb5 0xaa412e85490abe 0x1dc3e482e905ce) (w 0x347c154c2790fc6 0x1f4c2af84dc8777 0x123c24684870fb6 0xf4e3e6856b08a6))) (q (q (w 0x12d42a38891148d 0x121c3ed87d309ba 0xe7c229848f091a 0x1f8c2b083d30352) (w 0xffe03b87c904f2 0x15bc1a18cc511b9 0x13761ff83d30a8e 0x137443a89490e2d)) (q (w 0x9e43f183d307fe 0xd021e9c0770f92 0xd6413c87e3073e 0x1f242b0856b0352) (w 0xd061e987b300ee 0x2bac56f86271489 0x21141a085471872 0xe7c1ac8a4b0d12)))))) (q (q (q (q (q (w 0xbac173856b0352 0xabc028804f009a 0x1dc3e482b30562 0x1ecc2b082790fc6) (w 0x1f445c42e787a6 0x211442789710b0a 0xe7c1ac8a4b0d12 0x9e43f180770f92)) (q (w 0xf4c3d987370f16 0xaa451443418a8e 0x6a469c87cd0abe 0x144027804d0682) (w 0x158415982b1055e 0xb9c22983d30f66 0x13c02683ba8553 0xacc15882af00a2))) (q (q (w 0xb9c22983d30f66 0x1340ac8d1e85cf 0xac41578051009e 0xaa41e987b30566) (w 0x13c02682e71452 0xacc15882af00a2 0x198a0accd390eaa 0x5640d4839f06b2)) (q (w 0x15841e987b30552 0x1dc3e482790fc6 0x56418687de82b3 0x7f4272878a8353) (w 0x5a43aa81590fbe 0x9e4100871684f3 0x9e63aa81590fbe 0x30ec0ac83af0fbd)))) (q (q (q (w 0x1f4c0ac87df0352 0x13c0268bd904f2 0xacc15882af00a2 0x5643ef80770f92) (w 0x1d54232844c809b 0xd2419b867f0bf6 0xbac17682e90f9a 0x1f7c2ab80770f92)) (q (w 0x28d2026c04d02b2 0x315a027c589026a 0x149a028c35b073e 0xa8a03bc4f7038a) (w 0x170c2e5878314de 0x2a0c3bd81e5150a 0x25c388835d0196 0x6a618882a482b3))) (q (q (w 0x286a13ccb950491 0x16435c42a387c2 0xabe097816c8553 0x196a158c04d084d) (w 0x13402942b3809a 0xb9e02685f480a7 0x1982174c04d0bc1 0x13432242eb809a)) (q (w 0xc3602685dc85db 0x12da15ac04d0569 0x1344514341809a 0xeee02689ea875f) (w 0x9821e9c04d15b5 0x1340e84261809a 0xffe02685f283a3 0x2972213c04d0bf1))))) (q (q (q (q (w 0x13442144b7809a 0xc86026832089bb 0x1682272c04d0ba9 0x13428044f7809a) (w 0xe9602683a48a03 0xc9a026c04d0299 0x1904159414d868e 0xfba133c267064f)) (q (w 0x53440343ef8a06 0x14f61c3851a8a0b 0x14222a1c201105d 0x14262e7812b0232) (w 0x152611781230491 0x1a122b4c16b00bd 0x77c41181250096 0x1ea45e58cd904da))) (q (q (w 0x11ec3cf882b0f8e 0x7f440e846508ee 0x1ea2025ca130aca 0x168605f826d8062) (w 0x1e7c2dfc21912b5 0x1756100872b03fa 0x17763fc8349100d 0x1b1c50945d58baa)) (q (w 0x15922eac81d0baa 0x221c3cf45e18d8e 0x201c1a487f903fa 0x17842ea82010e56) (w 0x12c62e85dc8bc3 0x11dc23d882b0f8e 0x175436385e108a6 0x216a025c2010e56)))) (q (q (q (w 0xf0416145d599b2 0xdd414445dd8762 0x5ee140817a8bc3 0x1f6402f812b02cd) (w 0x274a2f9cd6d07da 0x45405445f58a5a 0x7d400d87bb0fb2 0x8640f98d7b0492)) (q (w 0x1c6c0fd878f0b96 0x104e209824c8bf3 0x15b22fcc5f90eb1 0x172c05ec24d017a) (w 0x2b43ec46278bf2 0x17e62fc86270c83 0x2f4a313c219190d 0x3942cd4645843e))) (q (q (w 0x464095805e81cb 0x196e1c385908257 0x92412380f90c49 0x25c32e40f98442) (w 0x10e608c84388cbb 0xf42330c28908a1 0x360a331c4e90582 0x86409840ff81fe)) (q (w 0x18dc10c88408d0b 0xf845c646a581f2 0xf042c646b986a6 0x1c5e11882788d8f) (w 0x1cde38d82010eb1 0x15b23aac2191b19 0x88a05dc6a50176 0x21ac0fb84a50006))))))))) (q (q (q (q (q (q (q (q (w 0x1a942b5847f0176 0x327c54640038fea 0x1292111c22f0177 0x1c6a252c47f02aa) (w 0x1d6435286270402 0x86412446a58006 0x10d416385288ee3 0x169a163c6531092)) (q (w 0xef42c6478b9392 0xe6c1d582ea8f67 0x3404183230002 0xca421a8a5f0846) (w 0xd7c237825d085a 0x3602787d48003 0x104a027c5cf1521 0x3843fc439b8b9e))) (q (q (w 0x2f8c1db83ab9062 0xf241e683aa8827 0x276c3cf84130a36 0x301c10d80e719ce) (w 0x104e1dc8a388757 0x14f23dac4cb1b11 0x20c42c887d717ea 0x1f40fa879e8f77)) (q (w 0x1a744288a7b17e6 0xd0c403881d13f6 0x25442b6848d090e 0x1eec3c28d0b0ff2) (w 0x163c2c884a70722 0x20c410f88310ed2 0x5144cf88588f77 0x1f261ae839f011a)))) (q (q (q (w 0x1f361e483b70a35 0x20bc25a8cf71039 0x20ac20983ab1062 0x60c0cc8113018a) (w 0x1d84340862503b6 0x12195c4a70656 0x1c7a340cc070086 0x1a0428d471f8436)) (q (w 0x1acc4d24681818e 0x322433c84610f8e 0x1f2440e832b0f2e 0x70c1c883c306ba) (w 0x26c43b481db1056 0x311c3958d2f0436 0x1f44ed882f0f3e 0x81c0cc80e70756))) (q (q (w 0x301c10d871f1362 0x1f343fc84131062 0x14f2195c6810dc6 0x1fe2195c32b05be) (w 0x1da441887ed0f92 0x139c415879f103a 0x146c02d815702b6 0x31c0bf875d000a)) (q (w 0x362c3f080dd0e56 0x474371812301ee 0x1d84603821b1986 0xb6403d405b8656) (w 0x69c00981ad02fe 0x3ac06280050036 0x36c6968c070092 0x86c195876100b6))))) (q (q (q (q (w 0x2fa009c21b11f2 0x98c26e405b85ea 0x16042a6842d028e 0x6ea03dcd5b0272) (w 0x2cec50940db8b9a 0x118420f81410972 0x4c3a540f78aae 0x51e2bf82130fa2)) (q (w 0x2ec20d3c5cb01ad 0x83412442d98502 0x16e441282f48657 0x104e1b285648757) (w 0x1052036c3e100d9 0x1bc1fe44158b9e 0x18c032840480df 0x16442658c2880c7))) (q (q (w 0x1c6c39285c7057a 0x1bc20044dd843e 0x1e6451d88b080df 0xaf41c489068d03) (w 0xffa1c4c21f0b22 0x25c4037840101a2 0x1b8e1cf866d0d0e 0x1c6a1cec39d0e59)) (q (w 0x3554570471f99b6 0xffc200475d8e1a 0x142420c479780de 0x1f461f585a88f9b) (w 0xb8e16183cd05c5 0x45e093811700bd 0x2b62249c49302d1 0x31a43fa47d38122)))) (q (q (q (w 0x1f6e1c28d828fab 0x311c3cd8abd145d 0x1ee23eac6fb0faa 0x23bc3a547dd9156) (w 0x1f8e517881a8fbf 0x1f9e20f845913d9 0x2fa3f6c211145d 0x1e7a407c12906da)) (q (w 0x16dc2b64813986a 0x1d5c402482386f2 0x20e04182b0906f 0x6a2158c6490565) (w 0x6a602f8c3d18ea 0xace4c1809111b5 0x2e5a324c3611179 0x26aa41cc34b0986))) (q (q (w 0x11644ba484186a2 0x200c5cf87c29087 0x222e2e38b1e90eb 0x1e02446c3751235) (w 0x280a2c5c58b1b22 0xf843df489f91aa 0x317c3c248a3868a 0x1dda455c5cb0b72)) (q (w 0x22c63c284f5152e 0x1dec0ea84b511a1 0x226422988b11016 0x1b54370887b0c5a) (w 0x1e141d385751302 0x1e041b985b90b9a 0x27c3b5821300fa 0x1e0245dc0990e5e)))))) (q (q (q (q (q (w 0x350c3c148bd8b96 0x316434a893291a3 0x2bac1c8833304ae 0x15d43bb83e1069a) (w 0xdcc405877b000e 0x235644c84870ede 0x1b5459a89090b01 0xbfc46a48db8d2a)) (q (w 0x1dec24384b50ede 0x23561b9880b1132 0x22c62cb887b1161 0x22642e6848d1155) (w 0x22c434a89030ef6 0x17342ba874d11aa 0x22c42df876a9163 0x1dfc46888bb0f02))) (q (q (w 0x2c4c3c248b1917a 0x21343c087111162 0x1e02458c7110f02 0x258c24148bb8ada) (w 0xc8c33685db0ad6 0x1dbc580877b18ee 0xde41bd839f0eee 0x1e043bf88bb0686)) (q (w 0x22c43ba87830e22 0x1dbc1bd88ba91ab 0x1e0c45887750992 0x22ee3c0871111aa) (w 0x35b246ec56b0f01 0xa043c2867d07b6 0x14543bb8c5f0d5e 0xbfc23f8783073e)))) (q (q (q (w 0x12343b7835911aa 0x1e0445d877b11ba 0x1e0451688b10eea 0x28b438848bb8e22) (w 0x2b1c3bd48d58f02 0x1abc62f8b3f1602 0x24263b787770502 0x8dc3b58ac10e5d)) (q (w 0x9645858c2f0462 0x2eac4bd8a3f19fa 0x1bd433f85f70bf6 0x1dfc19e82810eda) (w 0xfdc58e433d8502 0x16942778add088e 0x1bd65638cb307b6 0x2c043bd8c77083e))) (q (q (w 0xa044848785067a 0x15ac22983430d5e 0x1ddc2b6837b0ede 0x16442c5858c867b) (w 0x30ba2c5c8bb0722 0x8dc39746af8462 0x10c410685510566 0x1abc3b581d51576)) (q (w 0x162c19186731092 0x1ddc22983430f0a 0x15b41bd8c770ad6 0x235419e87430ef6) (w 0x1c443c0874d1176 0x2b7a0eac8b10eea 0xbfc0ea83e11652 0x120c3a1877f18ee))))) (q (q (q (q (w 0xdec3bb876f067a 0x1d342b6856b0686 0x22ec45887750e22 0x198a0eac8d50f02) (w 0xcf66c882bf05be 0xdec2ed8b5d13ad 0x13242c0876f0daa 0xe7c45e877f096a)) (q (w 0x15d438888b10eea 0x23443c085b90f0a 0x3534455443183aa 0x16e4218877b0e7e) (w 0x22f445887110f02 0x1e040ea85cd03aa 0x15dc2788aa283ab 0x274c296856a8863))) (q (q (w 0x15de0fd81d489e3 0x1e042c5c5cd0ad5 0x1abe3aa876a8cc7 0x1dfc3c085cd0aee) (w 0x276c54647118e9a 0x22c63b5872f0e7f 0x15344a38b230b0d 0x17a44b988490db6)) (q (w 0x2d1c1d680890ce6 0x15ac24881691162 0x17340ea81fb0ed6 0xdac3ba87770a2a) (w 0x1e041ba876f08d6 0x1d34388877b096a 0x1dac10c84a48b0f 0x161c3a6866303f6)))) (q (q (q (w 0x12963c081d50162 0x1e042c3c5cd0ad9 0x2d343c144a5894a 0x12960ea80b1094a) (w 0x198e11887cb1111 0x22c2388cb7d03a9 0x22453048b1825e 0x7ec3b548bb8742)) (q (w 0x2a144ac48d183aa 0x253408488d58e5e 0x1dd40f284a503aa 0xe9c46a490991a2) (w 0x1e0c25287751212 0x235646881e50e22 0x35e41928a851925 0x1944422868b11aa))) (q (q (w 0x1c443c1829d0c9e 0xa425282ff06ce 0x23440f2847903aa 0x22454281f4864b) (w 0x1402484c07d03ca 0x269429081c71172 0x2bbc3a1877b096a 0x1ddc42786510ca6)) (q (w 0x2354344868b0d1a 0x1e0c3b6807d1212 0x129417f83670e22 0x234423c81d50052) (w 0x126c05b48b98f02 0x70c0e38501041a 0x1dec25a89a50a42 0x19443298aef0e86))))))) (q (q (q (q (q (q (w 0x1a343bb85eb109e 0x235434986890d16 0xd9c38887830eda 0x75401484a505fe) (w 0x2de45c878108f2 0x1c443c1839f15e9 0x276c39741c7894a 0x7d40aa81c71af2)) (q (w 0x75425282ff06ce 0xa3405b8c771172 0x234410c88d1064a 0x22c40f940b78e9a) (w 0x7543e4876b150a 0x1c443c1874d094a 0xc966858774838f 0x2dc3b78781038e))) (q (q (w 0x8340988784838f 0x8ec3b586750aea 0x1e0c25a87810f92 0x12940ea83510e22) (w 0x1d343bb81c7064a 0x4c605b876f0f02 0x4c43bd848d11b9 0x2de05b876f0f02)) (q (w 0x1dfc35785770e99 0x28bc3bb40b7816e 0x1e042dc8785094a 0x4c63888783016e) (w 0x275c2468b550ef5 0x1c443c1836f15f6 0x1e0405b88bd0efe 0x1e0445584a4838f)))) (q (q (q (w 0x11e45574325816e 0x11fc21d874d04ae 0x1a2c2538651064a 0x34044a684070ef6) (w 0x71c3b7836705fe 0x75439783a70212 0x1dfc3888783094a 0x2dc2dc8785117a)) (q (w 0x71e3c081310eea 0x1dd40e385310031 0x7542dc87850262 0x2dc45e877f094a) (w 0x643c241318f02 0x1dfc25281d50b72 0x33b43c080b7117a 0x67a0e3c131041a))) (q (q (w 0x2c40e38131041a 0x12940fa815903aa 0x1e142ba8131041a 0x1e040e387750b72) (w 0x4c63888783016e 0x4c43b58b710eed 0x71c3ba85b90f0a 0x1e0c25281d50f02)) (q (w 0x275a05bc0b70e22 0xf5c05b413186de 0x1bc4b683fe816f 0xf7c2be8a3717be) (w 0x2d2402c897e82b3 0x17245e6419f815e 0xef42e4890c838f 0xc9624a866083ab))))) (q (q (q (q (w 0xa721ebc20d1aad 0x109a164c2cf0592 0x87c13c449b92da 0x14064358636894b) (w 0x15de05b86370ed5 0x1daa2bec6410829 0x2fa2f5c0b70432 0x15c01881a910aa)) (q (w 0x173c43041a986ee 0x1a4e23d8cb48d1b 0x1dac43985eb03e9 0x2de2bb812f016e) (w 0x9222bbc21900f1 0x14342d645eb8b9e 0x1c462e485928d5f 0x16a07fc38d01fd))) (q (q (w 0x258202dc09f0062 0x4a405f438d874e 0xfdc290472f86ee 0x1dae18185288e9b) (w 0x35023b6c1490869 0x171c2c8476f8796 0x170c47347758796 0x128424a84508eef)) (q (w 0xb8c434879f181a 0x1dd45c2831910fe 0xa341448099023a 0x2cc389811d110a) (w 0x71c3bb83cb12b2 0x2cc38941c7846e 0x71c052809905c7 0x26b439341c78eee)))) (q (q (q (w 0x1dee0f280b30eeb 0x80c03981b703c1 0xf2c4f8823704fa 0x1ddc3bd88e70b8e) (w 0x2b5c38d41b7838e 0x8dc0fe82010f1e 0x7ec0d1871a838f 0x1fd45b686a50f1e)) (q (w 0x8dc2bf8759038e 0x71c3ac41b7836e 0xf2e489871a838f 0x1e3c1e588b30ad9) (w 0x71c3fa8b6d0d4a 0x6de0db857f0f6e 0x32320e3ccd110d1 0x171c0e347778576))) (q (q (w 0x11a43b641c78ede 0x1dfe0e689008edf 0x239c3bb81c7036d 0x7f43a941b7836e) (w 0x6de11581b6838f 0x1b1431688bf1385 0x124c002422b8d9e 0x10f4220826f04ee)) (q (w 0x6d4224427790d6 0x124e38f8712836b 0x62e0c6818b13a9 0x355a0c6c3df15a9) (w 0xc9c1354777844a 0x204c40e426b84a2 0x1e06350873a864f 0x107c12e889f05b1)))))) (q (q (q (q (q (w 0x2da16cc28108aa 0x12e42c78783846a 0x2e6c3a54785894e 0xd641cf8c988f93) (w 0x172c47448138aea 0x1e4466f8a9690ab 0x17343cf857509ea 0x15b46ca879d0b72)) (q (w 0x15bc535848d0f2a 0xc8a430c7990f12 0x360403d4869868a 0x211445f884f17e2) (w 0x25bc4fe407b873e 0x19aa439cbf70b22 0x2182335c06f17be 0x303242ac78910aa))) (q (q (w 0x22b2430c855051a 0x4b40a7487f8ac2 0xc8c3f48538825b 0x216a0a7c34704ba) (w 0x26405f87a9005a 0x2bac1d38731023a 0x21843c8834d07c2 0xbfc25a879f0aea)) (q (w 0x1e642e684c90f1e 0x21542b6887f0b96 0xb63ca856d0b72 0x1e7c2e580190f31) (w 0x173401687130b72 0x86e10d80b68a73 0x15b23f4c5390ad9 0x2394398486190fe)))) (q (q (q (w 0x2da44fc089110b 0x1d3c36088ab93ba 0x227c49f86731092 0x1c4c1a1887f0f3a) (w 0x21841b5878f06f2 0x2dc0a0874e913f 0x1e143eb8849086a 0xf0419189fd0ce6)) (q (w 0x97444f83910762 0x21841a1836b0f1e 0x1e1643f846b0f3a 0x1e3a430c3790059) (w 0x24644fe489f8d42 0x22e61e389849163 0x1e7443f83191162 0x1cc411b84da90ff))) (q (q (w 0x1f9c34e88511286 0x193c4a0827f0ffe 0x190c05b81410642 0x1d3c014887f0f1e) (w 0xc863ce86f706ce 0x107c140855f0de9 0x1e444a7825d08e6 0xdec1b987890f1e)) (q (w 0x10a401688610686 0x136c580879489b7 0x136e3a7879d0b5e 0x19b22d7c1db016d) (w 0x86a37ac3231096 0x111c35188bf18aa 0x14b412385a709de 0x1d3c3c8855f0502))))) (q (q (q (q (w 0x1e2422c841f0ad6 0x16d458087951a1a 0xc842f9452d834e 0x14b426d8713177e) (w 0x2c043ca8d0d0f12 0x93c3cc43218b6a 0x1e42127c5b90642 0x194436984db8502)) (q (w 0xc843cc824f0d6a 0x16e4195452d96a6 0x2dc3b086568657 0xcac2c489310722) (w 0x12d41c687310fc2 0x1e5441286bb0d1e 0xc843cc847905fe 0xd0c29686b3109e))) (q (q (w 0x5040bb432b8b72 0xa44768235016e 0x169c28689fc8be7 0x1e742f983b5078e) (w 0xa7412e878f0656 0x1af435a86110ca2 0x11e417f83430b72 0x1e5401483210f32)) (q (w 0x12d44d2432b8a5a 0x19445778790876b 0xa412786b50656 0xc843cc82ff0686) (w 0x16e42d3424f8e9e 0xa342dc8ccc8657 0x1642296c3210852 0x1cc4542823d0726)))) (q (q (q (w 0x2dc26488bb0f3a 0x8cc3f0824a847b 0xe344fb85208467 0x2fdc682424b896a) (w 0x92c3ce82350b22 0x8f43c782330e62 0xcac277850f0a1a 0x1d3c01481cb016e)) (q (w 0xd0c2dc846b0a5a 0x70c190879905fe 0x136c5a94233849e 0x1e7408483a71562) (w 0x1d3c0e580b709c6 0x1e641198795049e 0x1c8c39842338642 0x1d3c0e580b70466))) (q (q (w 0x16e41908799049e 0x360c1608a508467 0x8f62dc8d6d0202 0x21ca125c3210656) (w 0x29d2127c5b9046e 0x8ce119824b14d6 0x22c03f83a9096d 0x334c1918d1310ce)) (q (w 0x92e12e8845117e 0x189402b8185171d 0x10341f6816712ae 0x250414081691106) (w 0x193c2dc874f0052 0x1e3c3ca87850496 0xc843cc834306d6 0xdd43c487910dee)))))))) (q (q (q (q (q (q (q (w 0x16e42d480b10466 0x2d1c10e873082cf 0x1e744ff858c8657 0x29b433d88450656) (w 0x103420483eb1966 0x59c3a18d6d07b6 0xdd43c787890f22 0x2c3c2dc823306d6)) (q (w 0x35fc49886b282cf 0x12d41068407150a 0xe84442423385fe 0x8d4470432b8722) (w 0x19cc42486c1016e 0xeac3a7832b0646 0x97417f879d05b2 0xdec3c487910992))) (q (q (w 0x1e5401688610686 0x1e3c2dc83210f32 0x8d60b387131626 0xbfc4c483db0589) (w 0x176c54f8cb2858b 0xb662af828102ca 0x27a4597823707a1 0x32ca1c6c2bb0582)) (q (w 0x12b43548b0b0cbe 0x14442928447035e 0x157c14082ff09de 0x1934358897b0b4e) (w 0xa043c386f705b2 0x20a0d7c7990396 0xf6c6c18abf0702 0x16412785a90e62)))) (q (q (q (w 0xe340d785a70a22 0x2dc162825904be 0x1e3c37b84e30656 0x1e64222874f1626) (w 0x15b41bc83430642 0x157c6a687890502 0x1c4c11a87430f22 0x19f202cc5b902ce)) (q (w 0x1643ce839f0da2 0x15b41bc82ff0686 0x2c4c3c783210f32 0x157c6a687890502) (w 0x1c4c11a87430f22 0x215202cc5b902ce 0x12da041c78906f6 0x24aa03fc08b00fe))) (q (q (w 0x12d43cc808b891e 0x1643cf8575150e 0x1e3c041871306ea 0x21543c4879106de) (w 0x123c55587988107 0x1e441ba856b14d6 0x21543c4836f0f1e 0x1643cf8083115a)) (q (w 0x21945cd40838ac2 0x15ac3cc88ad16fe 0x1643cf8561125a 0xdbc3c7879106ea) (w 0x20c3ca848d10aa 0xe7c2c040838f12 0x144c250845082cf 0x8d64058538835f))))) (q (q (q (q (w 0x1e7a127c723036d 0x2b7a12cc0590032 0x1e543c7825d0656 0xd341f08743109a) (w 0x1e74456879102de 0x1c4c04182ff051a 0x158402c879f04b2 0x1e54264878e84bf)) (q (w 0x1c4c0418743109a 0x1e52162c25f04b2 0xdcc3c781f90992 0x20c14682c5046a) (w 0x16412c87130a2a 0x1643cf8c0d04be 0x8d628a8083051a 0x2ad212cc5cd1459))) (q (q (w 0x2da12fc45f09ea 0x1e3405b42c5943e 0x1e4412f808285b3 0x173444f80590f3e) (w 0x2d9420c425f846a 0x193c091829d05ee 0x92c1c887310cf6 0x1e3c0a7823b04ba)) (q (w 0xd0c1b5879105c2 0x15d425a80290fd2 0x1e5443087850e26 0x17343a784790dee) (w 0x20c02c879f046a 0x8d42e6825f0e86 0x53c4968798829f 0xa045638b3e846b)))) (q (q (q (w 0xdcc3c8878f0477 0x1e540418861005a 0x1643cf855b046a 0x19fc2fd8962805b) (w 0x2c9c04182350f2a 0xd9c02c879f07c2 0x1e4401687130106 0x76c2e581ba80b3)) (q (w 0x53c3cc81bb816e 0x116426d8a0483b7 0xd843a78029083e 0x1e5412e802d0e26) (w 0x76a016c083046a 0x8d43ca802d0282 0x172c02c889f0e9e 0x1e640d3814f0f32))) (q (q (w 0x1bc173402d829e 0xd5c3c8405997be 0x9aa041c02d0f36 0x2403383b5114a) (w 0xa1c2d1829b00d2 0xbfc17683af0c8e 0x1a61d18a4c80cf 0x12f405b8a850fc9)) (q (w 0xe940368731134a 0x1e1c37b8067075e 0xb43cd84750aaa 0x16740d88526829f) (w 0x6c62ba855509f2 0x76e1ca85171b01 0x1a3c32981b1029e 0x1b2c43d884f0caa)))))) (q (q (q (q (q (w 0x104c36186c50d9a 0x1e742aa847505fe 0xb428a83f30f36 0x21ec0ed414f8b2e) (w 0x1a3c362884f0d86 0x1b43c841db8d9a 0x1e1c37b83af0776 0x2f7c1fb81b080db)) (q (w 0x21ec2ba858100da 0x1a3c362884f0d86 0x76c36586530d9a 0x1e6c2aa879d0aca) (w 0x2dfc3c8406d805a 0x1e5424088f50f1e 0x21c403684a7096a 0xb43cd85550aca))) (q (q (w 0x25b40a787890f3a 0x15fc2ba839f00d2 0x1b1442786c310f6 0xd6c2b286cd0d1e) (w 0x1a6016879b0aaa 0x1012036c3e30675 0x104a0a7c3e301e2 0x26344d241b188ea)) (q (w 0x233211ac4750362 0x148a125c5551812 0xf1439c425f897a 0xf04698426b9482) (w 0x85433a426b84d6 0xc861a284ec853b 0x1f12195c7e5016d 0x260a1abc7b7073e)))) (q (q (q (w 0x19bc33d43819126 0xc6416f82c2871b 0x54c05b439385e6 0xf841a8889682a7) (w 0x2e721d2c5750212 0xd144f743ab861e 0x1fca1ddc57507c2 0x77c29f43e38bf2)) (q (w 0xeac1c280b887d7 0xfb618783770a12 0x7c2135c3b304d5 0x171c1c4440d8df6) (w 0xb241764389902e 0xa1c2fe8647004e 0x72453c8a3e804f 0xc1417e8449084a))) (q (q (w 0xb2623084f505fe 0x109623085db18da 0xe36003838d0675 0x1482072c0e50ac9) (w 0x16520d9c5290366 0x8544984445877a 0x112616d8686888f 0x2da22cc4d9016d)) (q (w 0x12042f3447591ae 0x104438d448f82ba 0x132c2e282bc89b3 0x132e2e285910bba) (w 0x121618784850a11 0x1772265c21f0995 0x1c3a26dc59113d2 0x19cc05b88490d82))))) (q (q (q (q (w 0xe442ee83230fae 0xd0c2e084cb0e4a 0x1c6c1ba871504ba 0x2b62271cd9506d6) (w 0x8dc0a4870d168a 0x1c6c48e85910e26 0x1c542e084cb0e4a 0x36541b5871d06ea)) (q (w 0x170427188ab09c6 0x1c8410f84da89c7 0x1c6a271c5c109c6 0x138c3ba44ed8d42) (w 0x14260e6876a89c7 0x32d2271c4e30e25 0x144e23489d90d2e 0x2dc0b18ca902d1))) (q (q (w 0x14b638787210e4a 0x6c29684390491 0x8c426d888903ea 0x10e62e484e30996) (w 0x163c2c886050bb9 0x8942e484390e56 0x87c6ab422589c6 0x136e25c86c88873)) (q (w 0x2b3a271c7550e25 0x4cc0b6452d8396 0x4ce2d38b8f0382 0x25ec0e780270a51) (w 0x2fd41e8402785fe 0x232405b416d923a 0x14e6352878e839f 0x8122d1cae71861)))) (q (q (q (w 0x122c2a245c1843e 0x13c05b4545861e 0x110444384d0809f 0x321a2e2c26f0632) (w 0x17162e2878f045a 0x12041c0830e25 0xd3c4d745dd937e 0xe841f083808bcf)) (q (w 0x5fe0bf80b68703 0x20022f9c1fb0ec5 0x24ec3e045fb9abe 0x20044c1814d06f2) (w 0xeb410980910bf6 0x1c945a38800829b 0x28b20a6c827029a 0x17cc39288011306))) (q (q (w 0x536413814d16e6 0x153a2fdc259104d 0xcf41a2882909d6 0x32c4048801016e) (w 0x10a42fd8827063a 0x20022fec763028a 0x2dcc5ad8213145e 0x17f62fd88270bfa)) (q (w 0x18165b98b0d16b5 0xf6c1f08d6d1055 0x18143a188011966 0x17a43e081650db6) (w 0x205c0a68d4d0cda 0x5362fd88270bfa 0xd141cf825d0de9 0x99405b45fb8502))))))) (q (q (q (q (q (q (w 0x17f64af80b684cb 0x1c92302c2010ec5 0x19ba104c6050412 0x265c400464d873e) (w 0x32327c763139a 0x2992006c8bf182a 0x13ac116c0b7045a 0x193c1cf86c5001a)) (q (w 0xd6c3928763139a 0x193c362884f102e 0x193e41487250c4e 0x189c40b8b331425) (w 0x4a43b846578ec6 0x1a5e31387248ceb 0x197233ac5bd0ce9 0x1d141c8827d00e6))) (q (q (w 0x111c00687a9041a 0x8b42758c55119a 0x205c4e686751056 0x22fc41487630d2e) (w 0x193c32b86c5109e 0x181410489b90e4a 0x88405b42098fe6 0x181610c88a68443)) (q (w 0x2da113c227016d 0x56c05b41d983b2 0x55e0ab80b682b7 0x2da0a8c151016d) (w 0x6b405b44cd899a 0x5860c38160835b 0x2da273c4e7016d 0x6ac05b40498092)))) (q (q (q (w 0x6160c381848357 0x57a0f0c18703c1 0x61c0b1415f830e 0x11e02380b682c7) (w 0x2da274c18709d1 0x60c05b44d389a6 0x74e0e980b68307 0x2da0ccc199016d)) (q (w 0x11405b4197832e 0x193e47b80b6808b 0x2da32bc937016d 0x23e405b465d932a) (w 0x1a5e49380b68ceb 0x2da351c6ab016d 0x296405b46258c4a 0x1aae4de80b68d53))) (q (q (w 0x2da364c91f016d 0x301c05b46d19376 0x1bd60c38a1c8da7 0x2da321c643016d) (w 0x10c05b46fb9aa2 0x1ce64c580b68087 0x2da3b0cbad016d 0x2cdc05b476b8fae)) (q (w 0x1dd63e780b68ee3 0x2da3c2c1871075 0x202405b478d9446 0x1c8e39180b68f9f) (w 0x2da154c1870551 0x242c05b40f981f2 0x1f8653280b68faf 0x2da3f2cbbb016d))))) (q (q (q (q (w 0x31e405b40db81b6 0x1fa646c80b68fcf 0xc9a009c013016d 0x61c0db4327830e) (w 0xcf60c3833c836f 0x2da3ffc1871a91 0x61c0cf44d189a2 0x67e6b780b6830f)) (q (w 0x2da0f1c1e3016d 0xdf405b45c58b8a 0x16441c3816c816f 0xdf6065831d0462) (w 0xdf43a282310d4d 0x824413882916e6 0x884453437d863a 0x55e0ab80048d4f))) (q (q (w 0x1f12404c1510009 0x21b453d48258b86 0x212e5a687289077 0x169a2fdc55f0bf5) (w 0x310c4f0423d847a 0x7ec395884d0bf2 0x35e06b87c7028a 0x150442ac1fb0e55)) (q (w 0x35e3b4881d01ae 0x17d2278cce109e1 0x13c42858a9d05ea 0x2c0406b84f18b4e) (w 0x13c62da84f081af 0x2f22a0c7e31039 0x2f62e580ad0fb2 0x153a2dac7d90829)))) (q (q (q (w 0x1a9c01645f58986 0x190e3c286428fc7 0x190c430c1fb0059 0x1cac418892d0ed2) (w 0x91a321c0bd09e2 0x172c3aa4867841a 0x17fa436c1fb005a 0x17fe353892b0f0a)) (q (w 0x1c72439cb4d0f89 0x1c5426e855b0476 0x21b439488530116 0x1d9c3218515017a) (w 0x137605e8b4c8477 0x24b440d423b8476 0x241c2c746438476 0xe22429c2371846))) (q (q (w 0x8ec321892d0a2a 0x2c0426e881a8477 0x13743b343898b96 0x7ec2a4802c89bb) (w 0x172c05e87290e92 0xb43c286a68c87 0x190c11281fb10db 0xe2426e8429017a)) (q (w 0x17fc01646438476 0x2f4425842903f6 0x8ec1b583e30712 0x15b426e86430a2a) (w 0x85441c423b8b96 0x6ee11d81bb0713 0xf8c0dd8b010f79 0x14542e58aa906d6)))))) (q (q (q (q (q (w 0x1f1c2ba80bd0e2a 0x1cd43dc84f10476 0x1ee20ddc5cb1af6 0x84c3f144dd874a) (w 0x1cd226ec4dd042a 0x1c542e584dd1af6 0x1f1c11d81bb017a 0x8541d241bb89e2)) (q (w 0x22e04581ba89bb 0x172c06b87550059 0x295c40340d78476 0x7ec01686a70282) (w 0x120c3b4841f0052 0xd8412e892b08a6 0x207406b86a107c6 0x2f4278872b125a))) (q (q (w 0x35e04585150b96 0x1a320ddc2150c91 0x152439e45ff841a 0xa6601482990502) (w 0x6ec14c85490e59 0x130c155869d0caa 0x15d42e5802d0d4e 0x114c1b0823b01ae)) (q (w 0x6ee045825d0906 0x36a14cc4c31351 0x8ec0dd82990b5e 0x1d0206dc4830116) (w 0x7ec016854916ee 0x172c24480db0ebe 0x8ec2ff80d70aea 0x172c2b5808b06c2)))) (q (q (q (w 0x6ee6bd874081b7 0x18b442488c51725 0x52426186770ce6 0xa6612e808d05e2) (w 0x172c06d86a10bf1 0xd9c2248a7281b7 0x36c2e583e10376 0x22c49680d70476)) (q (w 0x6ee0d3892d0ffa 0x17a436d886710b9 0x23414c893d0b5e 0x130c4654299873e) (w 0xe7c14c802d0d4e 0x36c2ba808b0b96 0x69c11d81bb01ae 0x67409a86368533))) (q (q (w 0x15d42c086db115e 0x130c0d3808b01ae 0x67611d81bb0d4e 0x1cf41f08ac30e79) (w 0x22c0dd81a701ae 0x8ec06d819d074e 0x36e14c85f90a62 0xb442185af1345)) (q (w 0x35c0dd841f01b6 0x86c0d3808b0476 0x107c06d802d1086 0x22c11d81bb034e) (w 0xd1c5c540db81ae 0x2c04390419d8502 0x22c2e581a7033a 0x2f42788c330e3a))))) (q (q (q (q (w 0x2f42e584ed01b6 0x85438f419d81b6 0x15d44ba8a9b005a 0x1c34595863a8377) (w 0x1a9c2d78723005a 0x24b4390841f0376 0x1c3c2e581a708ce 0xd3406b83e10476)) (q (w 0x2f406d871d033a 0x17ec39040d78116 0xdfc2b884890906 0x1c740ce80d7063a) (w 0x22c146823b0b96 0x1112045c0bd01b6 0x150a06bc21f094e 0x202206dc7690116))) (q (q (w 0x29e0fa85fd014e 0x173c3aa419d8442 0x6ee5a38806834f 0x1cd20e7c153039d) (w 0x316427a834d0262 0x236c43d873d152e 0x173418e8b43000e 0x2f43a284b508da)) (q (w 0x21342e187490aea 0x7f43a38b130e96 0xa6665487388477 0x8ec04e800502d2) (w 0x2f458987450e96 0x1c0205ec1fd0e8e 0x84411dc6a30e72 0x5a40928a0c8557)))) (q (q (q (w 0x31040b142f18f52 0x7dc3d48243025e 0x7de2b686a703ea 0x311203ac07504f9) (w 0x9f63d48169024a 0x1d4a1b0c7010d45 0x10bc348836788d6 0xb0c26686fa888b)) (q (w 0x11c07380c70086 0x1b4c3f48c47000a 0x22c3938043823a 0x84432782f48893) (w 0x109a241c6a3041a 0xcbc406448980de 0x7ec386432f9842 0x2c64278c72d09db))) (q (q (w 0x66a2a1c47f0116 0x7ec396419b8956 0x16e4045823c8b97 0xe7c6cb87ce847b) (w 0x11842b0856d1686 0x208c17f872d0a86 0x353439a808b0e8a 0x9622fcc5b909e2)) (q (w 0x17ee0458d4d11de 0x150c2fc874b09e2 0x18e41eb8b888a87 0x1d2c2ba85430e82) (w 0x1cd21ebc08b0e8a 0x2f439d8a9911be 0x15d41eb84f10556 0x1d0439686390e96))))))))))) (q (q (q (q (q (q (q (q (q (q (w 0x2f604587450a86 0x107c34a85db0f15 0x16e423680071206 0x169c2278a7487af) (w 0x1d0405e85b907ae 0x1cb404587450a86 0x28b42648b42817b 0x15b404587450ac2)) (q (w 0x1b041da878087af 0x182c30688bf0d6a 0x2f401686a70396 0x1cb4045874508da) (w 0xf5c386802902ee 0x72c2b584870e6a 0x504045874508da 0x1cb405e802d0d4e))) (q (q (w 0x7d400d885a87af 0x1734119844f83e6 0x1d1423680bd005a 0x8ce1eb872d0116) (w 0x1ec33d85b90f91 0x1cec1a183750e7a 0x8cc39a813113ae 0x11b425e87330de2)) (q (w 0xb4353808b0e8a 0x1ee1eb872d017a 0x173426485bf0e75 0x1cd41eb808b0e8a) (w 0xb403d870d11be 0x1a143a5407b817a 0xb4353807b1952 0x22c3a2872d017a)))) (q (q (q (w 0x223c1f0873c80f7 0x72c2dc874b0aea 0xb435384bd0e5a 0x17340458745017a) (w 0x28641aa8a428467 0x1c342c5848d0e6a 0x148c358873d0bf6 0x12f40e5874b09ea)) (q (w 0x1d0405e802d0d4e 0x1d14396846100f6 0x208c09943558116 0x1cf2099c23306aa) (w 0x194417f80290f26 0x123439a89a50d6a 0x1ec3a082330ad6 0x72c25e813308c2))) (q (q (w 0x1cb405e802d0d4e 0x1e921aac08b0e8a 0x2d0c1cf867900fa 0x269435983550e1a) (w 0x15b424683430e6a 0x158411981330ad6 0xb435384bd0396 0x118403d8741017a)) (q (w 0x4ce04587450e5a 0xdd41b585e10c79 0xcba119c08b0b6e 0xcbe405847f0116) (w 0x59c36a88a30e79 0x1d2c2ba832f0e76 0x2f401686a7097a 0x8cc23f808b0e8a))))) (q (q (q (q (w 0x1d04099880b0e86 0x4cc3a185b900f6 0x1d2203dc07b0e82 0x1d2205ec07b0b86) (w 0x1a9c3a1807b0f0a 0x13b40164133817a 0x2f43968133109a 0x230c3c18aba8267)) (q (w 0x1d140fd870d06f2 0x15b41a1872d0116 0x4cc39d825d08a6 0x121c39a87430e82) (w 0x1ec3a480bd0ad6 0x1d0c03d874910da 0x8f611e8133817a 0x1c3433185cb0059))) (q (q (w 0x8f41ba83790922 0x1d240458b691566 0x8f609980bd00f6 0xd5603d8b4d0e91) (w 0xd541ebc3791b29 0x1f7a1aac07b0e92 0x4cc03d87490ae6 0x1ee045823d06aa)) (q (w 0xd54099848d0fbd 0x2f42b5808b047a 0x1d04555873c817b 0xd5403d873b017a) (w 0x1d14099823d0e96 0x74c123407b8116 0x2f63c182c505ea 0x1ec3a381fd0e59)))) (q (q (q (w 0x4cc3bb87308267 0x1d1c100872c847b 0x15dc39842c580f6 0x1d021aac5bd0266) (w 0x19e2276c4b50d52 0x1cc433886c51926 0x8f43a4839f0266 0x1d1c3a5835506b6)) (q (w 0x168c3a2435580f6 0xb14386874b06aa 0xd5609987310432 0x16bc132c2650009) (w 0x321c3a084c30f1a 0x8f43a481330e62 0xc7450744f1894e 0x13c40fa81330e62))) (q (q (w 0x13b2278c1330e62 0x1d242788745097a 0x8640998731047a 0x1d12276c1330e62) (w 0x159434686c316be 0x2a0c3a0845717ca 0x1d241aa85750aae 0x1d1c1b184ed047a)) (q (w 0x4cc398821900f6 0x63c5b144f18e1a 0x1d1445f865309ea 0x159434686c50d96) (w 0x155c22b824b17ca 0xd542ba807b0e8e 0x63e276823d0e92 0x7d40f9815d0151)))))) (q (q (q (q (q (w 0x864278818f0e82 0xd8c0998731063a 0x2a603d87470e1a 0x1b2c3298a550489) (w 0x57627a85570aca 0x4a40278745121e 0x321c3a0845717ca 0x4cc3988557150a)) (q (w 0xd542ba807b0e8e 0x2a4276823d0e92 0x1ec4878746809f 0x5742f58744831f) (w 0x4a40c7824b041a 0x1d1c2ab845717ca 0x1d241aa857500f6 0x13c05484ed047a))) (q (q (w 0x13c3138740809f 0x13e09987310152 0xbaa054c5cf0755 0x6a20aec2170c66) (w 0x6a402f418f80aa 0x1b1442286c302ca 0x8f609486a28353 0x22fc54784c31605)) (q (w 0x884346424b909e 0x26e04d885a85d7 0x4941f481850d45 0x5ac0b480ad0406) (w 0x13c092c2190f52 0xb1438681330e62 0x61622c8820809f 0x2bda162c7d70009)))) (q (q (q (w 0x10bc216814b0276 0x16e02b805a8277 0x7d409982190e61 0x1cb4100870d013e) (w 0x4cc398804f0e76 0x104a03dc07b0e8e 0x11c4307413388de 0x13c616873a8297)) (q (w 0xa8e2ba82a2809f 0x1e7a1aac21b0da1 0x8040fe872b034a 0x5dc0358306834b) (w 0x20ac0e1852900d7 0xbb434682450cca 0x1ec106825d0246 0x10d41cf83a90732))) (q (q (w 0x1ab412584471262 0x18443d881410986 0x194c36288bf0d9e 0x8f439543e98d96) (w 0xeb4006835b06c6 0x213c25a801300f6 0x12c23883e90d8a 0x1f84395446f9062)) (q (w 0x884237882b01b6 0x20c4025847107d2 0x1f4382804e81b7 0x8640aa81f50176) (w 0x2074313872b06c6 0x20c402586c501b6 0xed446f87c6809f 0x20ac0e5846d18aa))))) (q (q (q (q (w 0x2ee35387690116 0x1f1c06dc4791349 0x194c05d881d1a9a 0x1d5c36d86dd115e) (w 0x22c41581cb097a 0x103205dc6a70ed2 0x5b43ff8155086e 0x170c4a8895b0b1e)) (q (w 0x22c05d88310462 0x1ea05dc0cb0d4e 0x96405d81559796 0x5b6546807a8177) (w 0x1eec1c88a810f8d 0xfa603e857f175e 0x1ec11785b102d9 0x315409887f882db))) (q (q (w 0x1f1c42888af0376 0x1d5c68088590db6 0x170c4188215074e 0x1a9c0a0808b1056) (w 0x3154243422f8ed2 0x340436d87c7115e 0x22c41582150eae 0xfa41988002881b)) (q (w 0x10344188231175e 0x12e4117856b0ada 0x20ac35387690282 0xe0b6882f0116) (w 0x101a198c6630ad5 0xcc441884bd042a 0x1a9c2b5848d0f8e 0x1fe2198c08b1056)))) (q (q (q (w 0x17a424681bb15f6 0x1d5c20386db0f8e 0x20c40ddc4bd042a 0xc40e83310b86) (w 0x20bc045882b0d4e 0x6ec353400382da 0x7c20ddc08b1056 0x8c42e189510f96)) (q (w 0x20c20ddc1bb1062 0x8bc2b5840d0f0a 0x5b400181bb103a 0xe41786a70ed2) (w 0x20bc00189c10aed 0xc05d872a8007 0xf043f34003905e 0x13c05387f88177))) (q (q (w 0x29e11080030ed2 0x55a091c12300f5 0x29e053888908ea 0x14c43fc81a5009d) (w 0x13a0abc0030ed2 0x29c00187690f0a 0x13c4ad87f8809f 0x13c100872a809f)) (q (w 0x13e00187690462 0x20c40258215071d 0x29c0ab807b009e 0xc3b4881d08e2) (w 0x12e4f4853c8007 0xce2001c5010005 0x3242027c1cb027e 0x1e7a053c191043e))))))) (q (q (q (q (q (q (w 0x1caa0abc00303fa 0xc3cf81fb176a 0x201c56c87c682db 0x170c0d2c955017a) (w 0x22c41581fb0e56 0x6ee001879f028a 0x215404581a51055 0x20bc001879f028a)) (q (w 0x2440dd41a58ff2 0x1e7c40e816d0ff2 0x20ba0b6c82f0006 0x12c2c841bb8b86) (w 0x12e0b681bb17ea 0x7e20b6cd57065d 0x7ec3958d4d1aae 0x20bc001879f0116))) (q (q (w 0x17920b6c82f02da 0x6ee10983ad0122 0x1f4457890304f9 0xe9c2c485e50db6) (w 0x1fe442683731382 0x12d40fd872b0376 0x2074117c46d028a 0x12c418821302da)) (q (w 0x22c41580030f3e 0x8bc415404b905e 0x5b6001879f0116 0x90c1a68b111269) (w 0xa04045882b1382 0x353440587c7100e 0x1fe4395884d06e6 0x1e7c03e8091010e)))) (q (q (q (w 0x8340b6881d0006 0x19440ab882f0096 0x5cc14d422f8db6 0x2e0c17f834d0502) (w 0xcbc42689c1100e 0x35343e3808b1056 0xc3cf81fb0e56 0x5cc28287f882e7)) (q (w 0x7ec3958d4d0f8e 0x19442f48653045e 0x1e7c2c486db0dba 0x8340b6881d0006) (w 0x5ce0ab882f0096 0x20ac25e821b0095 0x90e0ab882f0116 0xd0c57f417382e6))) (q (q (w 0x15bc3fc86db045e 0x1184121832f0b12 0x22c415817308a6 0x12c106816d103a) (w 0x15b20b6c157105e 0x1fe40b9c36b1382 0x20bc0b683a7075a 0x87c418416d82ae)) (q (w 0x12e0ab804b02da 0x2343e389550e55 0x133c40e81a517d2 0x308c2c8851b078a) (w 0x93c2c78bf5113a 0x1e7c11b85c30656 0x22c41585610006 0xe7c17f8b06811b))))) (q (q (q (q (w 0xde422987f90f8e 0x15b42b5884d12aa 0x1e7c0a3808b1056 0x12f406d41578006) (w 0xc9c4eb40db8396 0x36c3e38d4d06f6 0x1b6c36e88af0ca6 0x5b6045882b0006)) (q (w 0x355c04c837304f9 0x16241cf87f9043a 0x51c0ab89c102da 0x20ac25e80030f3e) (w 0x4c04688310116 0xc3cf885500f6 0x7f441740138096 0xe001879f0026))) (q (q (w 0x922009c6ab00f5 0x12d4645404b846e 0xefc03d408d88aa 0xe0018768828f) (w 0x55e10781b700f5 0x1ea0b6c22700f5 0xe9c19981a58132 0x95c5aa822f8722)) (q (w 0x166c3a685808487 0x22bc43d86db0d6a 0x1154121842d0d2a 0x156c2ba84b5083e) (w 0xb24293424389ea 0x1b5436e85db0ca6 0x93e23084f50ab6 0x1a8a14dc04715d9)))) (q (q (q (w 0x1f920f1c20d03c6 0x2e4408e885d0722 0x2c3403d809903c6 0x1a9c5f7802d049e) (w 0x1e8c25e84bb0956 0x19445a843278dfe 0x4743dc86b5017e 0x95c13788f30132)) (q (w 0x8bc1fb83f500f6 0xb24290432b874e 0x1b5436e85db0ca6 0x15d4193832b0b02) (w 0x13d42ad86ff0f46 0x1ee2164c80b08c2 0x160453e822f04de 0x197401a43278aea))) (q (q (w 0x21741c88ceb1902 0x26408e80bf03c6 0xb4586807b1722 0xc9c25384bd0d4e) (w 0x1b9c375884f0ca6 0x1ff440582c91436 0x78e2ba8b6f0eb6 0x1ec08e8227033d)) (q (w 0xb0a164c391074e 0xedc35580470df6 0x129c08e819f0792 0x4c43de419f897a) (w 0x1a3c1518c83065e 0xc36a86df10f6 0x1ec106819e864f 0xb241938b0d0b0a)))))) (q (q (q (q (q (w 0x15d425e86a7005a 0xc9c2c0419f8006 0xd2164c0030aea 0x5c44c82a100ea) (w 0x5e04c811d017e 0x5c01ac3a700f5 0x5c1994075845e 0x67c16440178132)) (q (w 0x25ec24d409980ea 0x21942fb86870dd2 0x15742ba867f02ca 0x248427e8281069a) (w 0xbe41d7419f88ce 0xd340cf8b268543 0x22c383876307c2 0x67c6a687c0833f))) (q (q (w 0xc5440b880b0116 0x158405881e30132 0x26604580750006 0x1d6a04fc09f03ed) (w 0x17920cfc7531906 0x51413e807d0556 0x114c04f802d033e 0x4c436f88990d1e)) (q (w 0x15d425a82430b02 0x26421480750006 0x2e841088624833f 0x78c574842683c7) (w 0x100408180f1015a 0x1a8a0f1c34d0602 0x2c340fbc07b023a 0x78c344884f0496)))) (q (q (q (w 0xb417088011596 0xc44c8491013e 0x2ff43e0870700ea 0x1d604587630852) (w 0x16fc01689750e71 0x22c3b1845b0006 0xc5403a8131083e 0x15840588099033e)) (q (w 0x31843db40758116 0x26603a800316ae 0x11b432983b50f6d 0x1d6436e88df0396) (w 0xe9c6ae821516ea 0x18dc3f7807b026a 0xb435386271796 0x47401a8402813f))) (q (q (w 0x70c5f782450206 0x36c1da825b0436 0x194c34784a9166a 0x1b6c36e86df115e) (w 0xd617f846d028a 0x1ec1c8811d0fd1 0x2c342c0820d0422 0x1eda0cfc5750c02)) (q (w 0x37c0cf803513ae 0x1bf4045880b0fde 0x78e3ac809f0f42 0x1b5443d82a30fd5) (w 0x1fbc06f819e8487 0x78c04c82431a9a 0x22c03a8b57013e 0x160c0f140758006))))) (q (q (q (q (w 0x1f3c25e82110eb2 0x114c29c808b0fe6 0x213403a80030ae2 0x1734426407580ea) (w 0x10745d980b88133 0x1d603a8586813f 0xd600180351a0d 0xd410682110fd1)) (q (w 0xe443f787a10dfa 0x2bac1d3807b023a 0x7e41f082ff01be 0x1edc3f98b31173e) (w 0xd0c2ba808b06f6 0x158403a837306f2 0x2f2c01640358006 0x2bac1d3807b006a))) (q (q (w 0x7e41f082ff01be 0x1edc3f98b31173e 0xdcc045856106f6 0xde41a180030aea) (w 0x1d41b9875900ea 0x1d62df802c806b 0xdcc6ca80350ecd 0x2e7c51640df8eb2)) (q (w 0x22c3db87eb0fe6 0x22c0db833c833f 0x7e42b683790f9e 0x2db404587f7033e) (w 0x2db44aa80350006 0xa64001419f806a 0x67c01a8d6b01be 0x15b40988824836f)))) (q (q (q (w 0x67c01a81b706e6 0x1f146a6881a836f 0x67c01a81b7176a 0x78e5cf8804836f) (w 0xc414881b1016 0xdcc01a80990116 0xdcc6ca81b7033e 0x34c0f74243833e)) (q (w 0x111464184050aa2 0x1aec31688bf0d1e 0xbfc14686bd0d66 0x67a069c34d07c2) (w 0x34c26d427d976a 0x11cc0a284b9041e 0x20145cf836105fe 0x26404588290486))) (q (q (w 0x37c001803504fa 0x34e03d81b7033e 0xf841a685ed1905 0xdcc00b8391100a) (w 0x264069808b1052 0xc00381b704fa 0x1f1200bc19f006a 0x5c03a403583c6)) (q (w 0xd40fc4017833e 0x22c4148017063a 0x1d640d85870006 0x1d204ccaa10ea5) (w 0xf8443b40759b2a 0x1f043dc80d396fe 0x37e18e8c430ab6 0x1ec344884f1619)))))))) (q (q (q (q (q (q (q (w 0x67e081811d114a 0xb40cf84bd0d45 0x60417f84bd0d4e 0x22c06f831d1886) (w 0x1a1c4b686e28303 0xcdc36b84fd02ca 0x28bc1f082811242 0x1d8c383880108ce)) (q (w 0x2c462180df0302 0xe7c0458575063a 0x5c03a80030ab6 0x2c3408788a481bf) (w 0x213c328868f12f6 0x1acc35a86bb050e 0xbb429386470c0e 0xf941f083df17de))) (q (q (w 0x1a9c03480071152 0x15d425e84bb0956 0x1a61ac82ff073e 0x15d40348a930b01) (w 0x2bca034c2ff073e 0x194432989cb004e 0x1b741f283e107be 0x15d42c08aeb0db6)) (q (w 0x9e1ac82ff073e 0x320c4b6851700cd 0x1b7c43d86510d1e 0x12ec2ba86d50db6) (w 0x189404a829a80cf 0x1ec3698245000a 0x15d42c28b0d041a 0x1b743298066821f)))) (q (q (q (w 0xb4003819f021e 0x13cc01384bd0d4e 0xbfc1ac806909f2 0x1c0c3d38c030ebe) (w 0x37c0fc88170f7a 0x22c18e80b10006 0x161c00b8075073e 0x22c6a68816804f)) (q (w 0xc1a280d280cf 0x36543fe881b000e 0x5c01380671a9a 0x59c127888e80d3) (w 0x1d60e58575097a 0x1d7c03a8d951035 0x1a9c03387030f4e 0x1a40168d4d11be))) (q (q (w 0x19e0018017004e 0x1dac05d8c010b21 0x17344aa40698f06 0x2012013c02700ce) (w 0x24442287051306 0xc7404c81f880cf 0x22c3b1801706f6 0x9c3af83790006)) (q (w 0x67c10886a280eb 0x1ff440d82ff0a82 0xb41bd83430f7a 0x9c1bc8003002e) (w 0xdec24180348177 0x66c5a040d386f2 0x194c3478a7d15a2 0x1b7c3ee87a30dfe))))) (q (q (q (q (w 0xd0c42e8a2f0dba 0x34a06fc39f09ea 0x7e401a80df0422 0x22c2b080030176) (w 0x9c1bc837b063a 0x2ee03a8017005a 0xc74045843903f1 0xff2069c01706f6)) (q (w 0xe440e5852913ee 0xafc6c887cf094e 0x2ff417f83e10b86 0x2ec06987bd0ffa) (w 0xdec1a1808b0006 0x1d603a802706f2 0x1e5a05dc5c310a5 0x15d41cf8bdf12da))) (q (q (w 0x1a1c37480bb1052 0x1ec59f816510ca 0x5340fc828107c2 0x1c1c3e088171002) (w 0x2c401682e100ea 0xc7400185610116 0xde41bd8343002e 0x552013c605004e)) (q (w 0x1a9c5178075842a 0x1f145f487668177 0x237c654876681a7 0x1a9c05d80d381a6) (w 0x1ee206fc8050177 0x2ee06f80bb0992 0x148c0c483e505c9 0x112c12981b5031a)))) (q (q (q (w 0x2d844798a1b13ce 0x20fc2ad841f09ea 0x22bc32980bb11be 0x1b6c36e85db10f6) (w 0x37c2ba81670daa 0x1a9c25c84290116 0x47c03d40bb84b2 0x9c069823a81bf)) (q (w 0x34e0018259002e 0x260c087cbdf0f2d 0x1f744bc896d07c2 0x47e00380b10686) (w 0x31f44b685d700b1 0x310c60b813907c2 0x1dcc66086f90f72 0x47c2b78453090e))) (q (q (w 0xb4003831d0ac2 0x594264839f0176 0x22bc2f486d510f6 0x59c36f868f0db6) (w 0x34c25a80170aea 0x47e0018259004e 0xf940da830503a1 0x286c4f388f30a46)) (q (w 0x13d45d189030896 0x194c08f841f08aa 0x1b742ed887b115e 0x12d40b386d50db6) (w 0x1c12c80d30aea 0x5c00180bb005a 0x68c19e40bb804e 0xc7404580bd043e)))))) (q (q (q (q (q (w 0x5c01383d70852 0x2ee05d85c30176 0x12e08e85c30095 0x534069cd8700f5) (w 0x15840458605005a 0x2dba08fc0170176 0x1f020c0c2111abe 0xe342ee825d108e)) (q (w 0x200451783e1068a 0x20a45ac839f023a 0x15840a6807b0096 0x1b9c08741898116) (w 0x200404983e10d12 0x6241a1837b0f82 0x1eac3b180b101de 0xe7c2ba80070e0e))) (q (q (w 0x1ec025882916b2 0x24e0458561029a 0x89c04986250489 0x22c0a6807b023a) (w 0x20a408f81810ac2 0xb40a6807b0096 0x5c01380bb0c0a 0x5e00185610116)) (q (w 0x9e00b89b7104d 0x173c3ad87ed0ecd 0xc01381fd0b8e 0x24e51788028097) (w 0x20b42e780bb8422 0x171c00180170096 0x7f43b34027804e 0x43e0a485f48097)))) (q (q (q (w 0x1d9c08fc5c70949 0x15920c4c10f0303 0x6243b184690456 0x83c0488149000e) (w 0x9b41564189935a 0x67e1cf85888337 0x68e1378319039d 0x1ea20dac3530eb5)) (q (w 0x29403d405b80b6 0x6de0458762814b 0x13243a941cf8eca 0x7463b3875f0eb2) (w 0x32c13541e38ec6 0x90e016879a83f3 0x10ba127c1c31655 0x200a135c4210962))) (q (q (w 0x57c513427d868e 0xa66045877a850f 0xa6e3ca83290f11 0xa151c7d10005) (w 0x9cc16c42bf96ce 0x245415c89e48593 0x2b945e884650512 0x33943d442d988a6)) (q (w 0xb961db807a85c3 0x9020fcc1f900f5 0xee403d424182d2 0xc5617080048603) (w 0x150202dc37100b5 0x304c20d81df1742 0x119402d87a90ffa 0x11dc40b847b0f7a))))) (q (q (q (q (w 0x15840fe8c1b0e42 0x1c5a193c57f08e2 0x1c84193881b0b8e 0x306c2388477102e) (w 0xc9e100856103fa 0x40605c8101013d 0x1ea2194c54900f5 0x1c841d583ed1702)) (q (w 0x205c19385cf0402 0x119423d84530f7a 0x1c52193c47708e2 0xfaa195c2010baa) (w 0x123c42d43318626 0x11ec19584650673 0x10a195c465064e 0x77c3d44043844e))) (q (q (w 0xcf60fe878e844f 0x191c00782cf0c7d 0xa14652832302ce 0x228c1dd866d0daa) (w 0x1e441cf835b0aea 0x1392142c45109de 0x1ba40ac82cf0932 0x804191806f02ce)) (q (w 0x1a1c36a886501a2 0x2cfc55f867d0cda 0xf8451788a30776 0x1554142827f0f22) (w 0x1e1c1cf835b0aea 0xc22981fd0dee 0x11dc238846508f6 0x1ea068c32b067a)))) (q (q (q (w 0x4bc143415997ae 0x2dac48b80b704e6 0x1e642e3881509aa 0x3440fe879d0f12) (w 0x1194193847708f6 0x173c6bd40b78656 0xd8c2e940d180f6 0x27f41f682e2850b)) (q (w 0xc3c1f7856109ae 0x2b438942878b9e 0xa1c2a287d90402 0x7f43c487990b9e) (w 0x11ec229832b016e 0x2de193847708ca 0x31743cc88870e49 0xc9c05b820103fa))) (q (q (w 0x2dc16c845308ee 0xa1e170885a816f 0x33e43e042d98252 0x11cc40c42e188ce) (w 0xc8e5fe808b0f86 0xc8c04583191899 0x140c67f4327816e 0x234c19386610876)) (q (w 0x2dc19184530116 0x1f0c23c8826864f 0xc9c170832f0657 0x2bea193c0b70646) (w 0x2f52197c32708a6 0xb7c1ea8bbd043a 0x87c58f42df8afe 0xcf605b832f0b8e))))))) (q (q (q (q (q (q (w 0x11b440c8a630a65 0xc9c05b833d104e 0x21ac059433d865e 0x40c65e43738efa) (w 0x5a420180050faa 0x21ec3478a970a32 0x84447f86d50dbe 0x221c1b8822f0486)) (q (w 0xc64625837319aa 0x1df419e882d0aea 0x200c1f08533094e 0x209c236881904de) (w 0xc19780b7064e 0xe36298807a86f3 0x2cc41684df09ba 0xde439383191006))) (q (q (w 0xcbc05b833d0006 0x1ec29880b2871f 0xc19e882d09ba 0xede19780b71006) (w 0xe541d18497075d 0xff40a78bbd021a 0x14fc17b830b080a 0x167c5ef8a9709de)) (q (w 0x59443286870dd2 0xf842ba87090f5a 0xedc2d78d4706a2 0xc2298c371006) (w 0xde419e882d064e 0xe3c19780b70e4e 0xcc43d4410d8632 0x21ec54b84ef029f)))) (q (q (q (w 0x10c03d8b0d0daa 0x200c086857508a6 0xc9c18c84df0006 0x2dc19e882d06f2) (w 0x8b41214043865e 0x10e05b810d0086 0x12116cc4d0a65 0x13bc0a782df04e2)) (q (w 0x233436a887b152e 0x114c116881902d2 0x90c10883790aea 0x43418c880300b6) (w 0x20b40218003064e 0x10e19780b7067a 0x9bc413846d1031 0xc404f82ad0b9e))) (q (q (w 0x114c3d480550622 0xcbc094832706d2 0x216a04fc043016e 0x9bc3be82ad002a) (w 0x114c413846d1032 0x10c1b4832f016e 0x1214080410d864e 0x10c1b4810d0b9e)) (q (w 0xdcc40c4101864e 0x404187882708da 0xc9c021809f0e4e 0x3142021c0b7065e) (w 0x209c04fc319189a 0x10c22d84611032 0x10e05b8327065e 0x40641685c71b09))))) (q (q (q (q (w 0x2dc086c77b0485 0xe141e78552829f 0x4a41bb83ab0172 0x24a138c5cf061e) (w 0x53c13882df8556 0x1fd400184530202 0x90c0218461104e 0x17ca080c501016e)) (q (w 0x1814121814f8116 0x22c00b82718e4a 0x40605b84610202 0x5c04580b704e1) (w 0xc2e2e6888c84e3 0x4040fd83390059 0xff428e8166864f 0xf8445186870daa))) (q (q (w 0xe7c2ba8453068a 0xcbc6318728865f 0x5c00183270e3a 0xc9e080830b04e2) (w 0x1ec3ab889514e5 0x1efa111c6a70446 0x88c00c433188a6 0xf841a889510fee)) (q (w 0xc2c19387eb0e36 0x10c001845304e2 0x2b12111c101002e 0x9c621e843b02d2) (w 0xc3c20c4327989a 0x84451785cf090a 0x90421f886b0486 0x9c422c84d5105a)))) (q (q (q (w 0x1fd419383870716 0x88c02180031006 0x90622980b70202 0x20b403d8c2510c5) (w 0x1cbc1f0832f1582 0x5400d877b1006 0x9cc247843f0486 0x1fd40018169000a)) (q (w 0x209c22981010086 0x9fc11180b70482 0x114c1208271035e 0xb7c2e741018202) (w 0x2204121877b04f2 0xc55b882d0fea 0x2dc080832b0086 0x88e10e807a835f))) (q (q (w 0x90c253827d0a9d 0x5c410e892f00f6 0x1fd419587c30432 0x2dc08088d30086) (w 0xb7400e4171835e 0x114c0b8882d0b8e 0x40419588d30086 0xa2431e401d816e)) (q (w 0x40400e808b05c2 0x11b4392401d8086 0x252c40d41018e42 0xc229856b0b86) (w 0x40405b86050486 0x11b43f7808b002e 0x11b43fe801d0086 0x20fc191830b003a)))))) (q (q (q (q (q (w 0x5c600e808b016e 0x114c2b58b7116e5 0x10c1f1830b0006 0x1814121810102e2) (w 0xc8c00b808b107e 0x5c440080b7003a 0x30ac2c841018116 0x171c3da85c7046e)) (q (w 0x6be2e3864482e3 0x90605881010ef5 0xe7c03d81711059 0x20ec40141718742) (w 0x1ec084808904e3 0x1a340b881690e7e 0x90412182190fea 0x206422d846d183a))) (q (q (w 0x2dc0018043003a 0x9c13c41718202 0x8742248bcb0486 0x11b460e80430fea) (w 0x5c4393801d1032 0x16d2013c101016e 0x87640180ad145e 0x906517811f1059)) (q (w 0x904265821d1059 0x9e42e3882c843b 0x200c10e820d0426 0x10c3fa807b0006) (w 0x7440c846d183a 0x40405b81710e4e 0x4941214043804e 0x5c439380270086)))) (q (q (q (w 0x74080881908b6 0x49c05f401d816e 0x3b403d40278062 0x9e1bb80268087) (w 0x165c3f785410ff9 0x13cc12f40b78afe 0xea4263858081db 0x1340078a308203)) (q (w 0x213c3378afd026e 0xae4161404d873e 0xc64137848b1222 0x49e0058928824b) (w 0xa09bc5a70005 0x118447e41718b52 0xcfa10ec8270656 0x87404f824191a6))) (q (q (w 0x90400e409f803a 0x3fc5e0421d824a 0x7423081870d5e 0x128c07e4187904e) (w 0xc740c388b30726 0x1df4625815f0036 0xcac41384610a66 0x16920c3c09f043a)) (q (w 0xbcc286840f0816 0x9bc1b48393055a 0x5400d81870a66 0x7404f845302be) (w 0x11842998c4b0efa 0x4bc10e832b104e 0xcac41384610efa 0x247200ac319043a))))) (q (q (q (q (w 0x193c02f401d8b92 0x57e33a82c2813f 0x61e3d6808b0f55 0x876393808b0e49) (w 0x1c1a0c2c6c90309 0x1f02120c7090116 0x5a13ec7c30116 0x2f4419140179626)) (q (w 0xae604588f084ff 0x1e3216ec02d1835 0x22c62642e18442 0x761d8801c85e7) (w 0x222a185c47d07dd 0x15544c843238116 0xcae2ba859c864f 0x14b2197c4b90edd))) (q (q (w 0x11b426d433988da 0xcfe23583b4867b 0x13a128c25104cd 0xd6c0f6404f841e) (w 0x99e1a58b9683db 0x18aa11cc5590471 0x173c1f6436988ee 0xde61a2838086e7)) (q (w 0x1a218dc4610635 0x173c3e640698b92 0xe1e25584308703 0x2e32072c55501c9) (w 0x157c639438f86a6 0xe562ad84248727 0x166214dc29b0485 0x25b402c43ab86a6)))) (q (q (q (w 0x36427800c80b3 0xa08bc1170351 0x16cc00141a98b72 0xede2dd8002876b) (w 0xa1dcc5070005 0x143c00143bb8a16 0xf062868002877f 0xa1e7c5bd0005)) (q (w 0x16b400143d78b56 0xf7e2cb83f08007 0x1ea1f4c59707e5 0x31403d40dd81ba) (w 0x38e071807a818b 0x1ea063c0c700f5 0xf2403d43cd879a 0x126024807a8793))) (q (q (w 0x1ea04bc09700f5 0x47403d4237846e 0x46e08d807a823b 0x1ea090c12100f5) (w 0x28c03d40a18142 0x25604a807a8147 0x1ea020c04100f5 0x11403d4047808e)) (q (w 0x44e089807a808b 0x1ea088c11100f5 0xf0c03d43b38766 0xf161e2807a8787) (w 0x1ea074c0e900f5 0x39c03d40eb81d6 0x2ae06580aa80f7 0xf42073c0cb07a9))))))))) (q (q (q (q (q (q (q (q (w 0x25400240cb8196 0x1a7c308817687a3 0x5c2014c0290d82 0x1240d643d587b6) (w 0xbc04a80be835b 0x13bc09b40bf90b6 0x13bc1ed83d687d7 0xfbe0b686d087db)) (q (w 0xcce0d281470665 0xe9c1f8c2ff1b2d 0x28e051800487e7 0x121e0c3c1026d) (w 0xfbe1f78047808e 0x81a130c28f04c1 0x3ae06280eb0332 0x6661218be70f29))) (q (q (w 0x164a147c5c7122d 0x9e414c43f5846e 0x2d321fbc5c7043e 0x1d621fec5c7094a) (w 0x175c27f440183fa 0x102e10f8322880b 0x7cc43e801b1929 0x22c0d380b283e7)) (q (w 0x1dec2e784e3034f 0x1b14509440d8116 0x233a125c4710496 0x15d435f400d801a) (w 0x15f4206440f8aaa 0x106e4d38564881b 0x1d9a212c5750db1 0xe140b844318996)))) (q (q (q (w 0x10ee1c18658886f 0x10a052c0a503e9 0x11dc3b343ef87de 0x2014083885a887b) (w 0x10f621e8564888b 0x1b0440d8cd90889 0x10f436186c5117e 0x1e7221ec7671636)) (q (w 0x1d9c21e844583fa 0x11261e7824c887b 0xee61dc83b7026d 0x4dc12683bf03c1) (w 0xedc12644618772 0x11143b3446783be 0x206423587c2888b 0x7c2235cc27183a))) (q (q (w 0xd3c3c841f1812e 0xaec0d780e688df 0xd3c56440e78582 0x1a3c4b6866a835f) (w 0x11ce361887b0d9a 0x155c1a78bed0331 0x337c41a41998486 0x8f223ac7950f32)) (q (w 0x1e7437388bf18aa 0x173c05c44838996 0x167c1ed80b98252 0x1e2423a830f0906) (w 0x1e542ab834306a6 0x1c4a23ac1990486 0x10343cc41a7834e 0x6641218cb70907))))) (q (q (q (q (w 0x66423a80828333 0xb1626882c48333 0x1e3c18c85c502a6 0x285c06b879c88eb) (w 0x155c23a81cb133a 0x4943cc84f508ca 0xd243c482430f1e 0x90c041834f06a6)) (q (w 0x32dc3cc40d78332 0x23aa0ccc2430996 0x155c0cc83e110f2 0x5ea0ccc0d70486) (w 0x10641f3878905ee 0x23fc1c882d30152 0x173c13c820d10ba 0x213c37b87870252))) (q (q (w 0x159436686550d8a 0xf6c121855708ca 0xcac2cf84fb09fa 0x1594361887b180a) (w 0x6643ce8cb70f32 0x35c12184650aae 0x5ee100871281af 0x35e3a7824301ae)) (q (w 0x6660b680c50409 0x10a169c09703e9 0x32ac1014047808e 0x32e3ff80ca8657) (w 0x22c48e858f17ea 0xf9e2e182310d4e 0x113a23ac1a90ad9 0x74c095444f8432)))) (q (q (q (w 0x91a0e9c2470492 0x121612481130c4a 0x123e10280c500bd 0x13d4338898d04bd) (w 0x124021449788ba 0x47412440498792 0x21f224cc2190793 0x1e224dc1630036)) (q (w 0x17242bb40798462 0x5c407f85c08947 0x181434c8794894b 0xfd61e283f48957) (w 0x1dac273865b0585 0x15b2258c783057a 0x6e412344bb9aca 0x14920dcc24905ea))) (q (q (w 0x87c0dc43eb87d6 0x139c0d641b9969a 0x6b400d8042835b 0x1160228121079a) (w 0x6e42e184ab1031 0x6e612c8720835b 0x17340b681230491 0x11a255c819079b)) (q (w 0x3ac31244d182da 0x18143ca80e10d2e 0x5b425581ad1036 0x28c26840eb8246) (w 0x48c0b686d10957 0x3ae07587ef028e 0x91a26ac1a90491 0x4dc26a8113120a)))))) (q (q (q (q (q (w 0x1c8226ac1a902da 0xf4426844d783fe 0x135c0b686d1023a 0x135440c86050f2a) (w 0x1e5426a881901c2 0x1fbc0d6881b0c0a 0x1e545b887fc89a3 0x3ac0d6881b0c0a)) (q (w 0x13440fb87210fde 0x484089809e81d7 0x12ac172815e813f 0x5b407580490da2) (w 0x3ac0b686d10146 0x1212075c16d013e 0x5b4327415f82da 0x44608d811100be))) (q (q (w 0x48c1e782230491 0xb9611182788237 0x173c1724485876e 0x20640fd81b885cb) (w 0x1d7c302879503fa 0xdec18d84748373 0x194c06d87bd11be 0x1fbc0dc819f0dba)) (q (w 0x22c00b881709d6 0x7f40fd88190e42 0x206c07582110ebe 0x3ae3028795035a) (w 0xdee1e7821b03a5 0x2afa23ac1fd1031 0x7ec39044ab87aa 0x365c0d487ce89a3)))) (q (q (q (w 0x18143ca87bd05fe 0x6b440d80eb074e 0x22c40b875f04fe 0x18143ca84d10372) (w 0x6a44aa44d78ebe 0x1e5426b84d109b7 0x1f3a268c75f0c0a 0x1a6440c44d7876e)) (q (w 0x1346302879509a2 0x13441098017016d 0x206c30287950372 0x1ff205bc0eb035a) (w 0x84c05b8721074a 0x18143ca81b909a2 0x11d407581ad1036 0x2de30287950ebe))) (q (q (w 0x2dc13f83670ec5 0x98c2bc815c81d7 0x22fc58285811ab6 0x66402f415d909e) (w 0x25c53341ad8c9e 0x213c0ae85888373 0x98e112872882bb 0x2f6a1b3c02502ed)) (q (w 0x1c6261825d00e2 0x82e09b86f50415 0x28921d2c4d31449 0x1fc21644758762) (w 0xd8c23484b50bc6 0x151c4b5407f917e 0xeb40448363001a 0x2006c469096a))))) (q (q (q (q (w 0x63628845117e 0x1c61d6821500e1 0xa72216c1490fa5 0x5b40d6429d86c6) (w 0x11a425a841a835b 0x134e12c871a89a3 0x203c16a829f04f5 0xdb40d28333083a)) (q (w 0x6ea0a3c1470246 0x9ee0a2846d096a 0xa7e13d814d0439 0x3ac16ac8df0e1d) (w 0x134c0dd829f107e 0x2dc26181490116 0x6ee08d824306f6 0x1d64087834b0eb5))) (q (q (w 0x46c05b81bb03f6 0x98a087c37b0486 0xd2e12c81bb83f6 0x43e121810f0ece) (w 0xe245a3854d1401 0x1c603887150f72 0x209a087c605021d 0x2dc121827b081a)) (q (w 0x20b43fa85770eca 0x5cc08d83cf021e 0x5ce0568624821f 0x1c9c1bdc1290892) (w 0x3e40594389821e 0xe2608783cf0712 0xaa410582a30191 0xf3c094824d0afa)))) (q (q (q (w 0x43c08d87270193 0x86410143898712 0x43c0598388881b 0x2e72087c3cf0aee) (w 0x16bc20a43118622 0x10764d687128713 0x43c1e7837b01f2 0x3e4064811a81f3)) (q (w 0x26b42bb871281f3 0x3e608783cf01f2 0x15841e785770165 0x1d9a07cc0f9021e) (w 0x464482410f8402 0x307208cc249048e 0xdee2b080b708d2 0x163c5fa84a109d1))) (q (q (w 0x13760fd824289a7 0x4661e78119026d 0x4621dfc3bf026d 0x2ef207cc0f9043e) (w 0x31e1028049018e 0xdc40888c4f0359 0x194c19e4111834a 0x39e07389fc8233)) (q (w 0x16420d6c4d3026d 0x32e5fa858f0196 0x8a42c78a070b21 0xe9627383a48453) (w 0x263c36d854d12d1 0xfb429044df8b12 0x2bda1f6c2ff15c6 0x1adc49144e39066))))))) (q (q (q (q (q (q (w 0xbfc58444e58aca 0x145423587c3105a 0x115c2ab895289d3 0x8541d3841a89d7) (w 0x179c27544ed8986 0x13fe25c814909e3 0x2662280c211033d 0x136c4134503876e)) (q (w 0x8dc1244505890a 0x121416b4507876a 0x14043ac44858a0a 0x14163b28767002e) (w 0x360419e81270329 0x72c108808d070e 0x1d9428387ad105a 0x188c36d86b509b6))) (q (q (w 0x5245d1869f115e 0x115425c811d0486 0x1d3c23780f6811b 0x1214046812789fe) (w 0x30fa046c0f9016e 0xafc1c3c2f508ce 0x209c233c3b7057f 0x273a283c4db090b)) (q (w 0x20b41da813709de 0x176c36d875709b6 0x141c5d18695115e 0x1d8a26dc243000e) (w 0xeec1c3450788ce 0xeee0fe84da870f 0x141c1dd84670f31 0x49c05b80f9011a)))) (q (q (q (w 0x3e405b808d09b6 0x12444a8408d8c0a 0x20b21ddc765024f 0x141219fc7c3067e) (w 0x145404680f90776 0x2e8c45786db0972 0xeee12181cf016e 0x8dc1da8279104d)) (q (w 0x49e045812689b7 0x14160a483a11ac5 0x136c282840b0fe9 0x102e121827d104e) (w 0xbfc45786b507d5 0x1f0c25c8ba30396 0x3e41da81270816 0xeec22d8243011a))) (q (q (w 0x84426f4127816e 0xe7c12e83590986 0x22c00b83e31052 0x116c121827d090a) (w 0xfae0d4856a86b3 0x124445786b5067e 0xd6428a8ba30396 0x2dc12183bb024e)) (q (w 0xafa093c08d01f2 0xcfe3b182bf876a 0xcfc0fe82bf0f31 0x1d3a19fc127057f) (w 0x13fc3c4836501ee 0x2dc04680f9067e 0x84427240f7824e 0x1d9c1b281490986))))) (q (q (q (q (w 0x155c22b87530e9e 0x13aa1acc1fd067f 0x1e243ce83650986 0x3dc19f814106b2) (w 0x23407c80b7024e 0x8640f8408d8c0a 0x164418082b881ef 0x3ec48241278b1e)) (q (w 0x4dc0b88249048e 0x87c26940fb8446 0x1d940d4808b026e 0x1d5c1118d5683e3) (w 0x22bc36d81f10ece 0x90c07c81cf1746 0x7ec39242b9816e 0xcfe0468b4c8603))) (q (q (w 0x3ea180c08b0601 0xeee3bd83598352 0x1b6c0fd87570e51 0x1dec1808ba3115e) (w 0x90c15c833f0776 0xae604680f9016e 0xcfe3a781ff0e1d 0x5ea205c08d0572)) (q (w 0x234205845b83fa 0x6a43b2408d8572 0x102e0de840c8573 0x8dc0d6408d811a) (w 0x78a0d6c3fd076a 0x22c07c801711be 0xd661ac8764881b 0x180c06c80c10415)))) (q (q (q (w 0x1c3c3708109010e 0x6a420683a70eae 0x83c3b281cf0ece 0x23407c81f106b2) (w 0x1bd400141f18486 0x564101820b9b06 0x88c1dc82450552 0xeec08e808d01f2)) (q (w 0xbd450543598486 0x1dec04683b5077e 0x3341c143bb8486 0x12dc0ca83dd0a9a) (w 0xa3417e88030276 0x23c0408623115e 0x1b8436d84e91b2e 0x11b43ab85e50daa))) (q (q (w 0xee4413829f0396 0x83c0a4808d0162 0xe9c05b84c30e12 0xd641dd882d01f2) (w 0x90c3bd824303e2 0x22c0a683e28277 0x5c10f80ca829b 0x6a4045835901f2)) (q (w 0x1eda065cb4d0276 0x1f121c1c7f707e6 0xa7c1d080911502 0x53407584b90706) (w 0x3e4058801711be 0x22c05b8149011a 0xbfc40f87148707 0xe9c14f89650e36)))))) (q (q (q (q (q (w 0x72c23681fb0e52 0x32c1c183010972 0x83c09d808b0352 0x2dc12181f106b2) (w 0x138a065c08d01f2 0x7140ca413b87da 0x4ec08280cf05ce 0x10bc3bf84230bae)) (q (w 0x23c0408cd7065e 0x22fc34786530122 0x1b34365822b0c46 0x159437986cf0d8a) (w 0x3e43b184b90bce 0xdec05b8149000e 0xff41da81fd041e 0x1182067c1ad0196))) (q (q (w 0xedc12683b703be 0x844492413b823a 0x1d8c25c86b7088a 0x3e42f3813b06f6) (w 0x52400380cb011a 0x32c4d680cf016e 0x111209dc0cb03fa 0x179c1dc837b09da)) (q (w 0x32c04680f9016e 0x23609d80cf000e 0x2b410540cf8e9e 0x804389820302b2) (w 0x32c07c80cf0446 0x11bc18b413b811a 0x1acc35a88bf10e2 0x1e6427784b906d2)))) (q (q (q (w 0x5041da83fd026e 0x77e4cb8790835b 0x6b43ce84470d8a 0x23409d80cf08e2) (w 0x181407c80b70196 0x20b40458828811b 0x6a41da882c8197 0x3fc3ed80e8819f)) (q (w 0xe12280030552 0x2f61da808d0179 0x2d3209dc08d03ed 0x33c3e740bd817a) (w 0x1e74664879d0096 0xd8205ec08d017a 0x8ec39440cf9aae 0x23435380bc835b))) (q (q (w 0x5b41e4870e817b 0x234115c2b903e3 0x115c1dc837a85cf 0x7b43a74317816e) (w 0xc5c0f883b70ec6 0x2f404680f905ce 0x70c11a41ed816e 0x1d6408882450ea6)) (q (w 0x1c08e876302da 0x1c3c3b184b50e9e 0x7b411581f1076e 0x2f404680f9016e) (w 0x23415c87ce8223 0x179c26841ed8e1e 0x135c3b141f1800e 0x1d3c1d3821303e2))))) (q (q (q (q (w 0x2f404680f9016e 0x44608881ed0e1e 0x12140f6c0170299 0xd820f8c2430276) (w 0x1b6c4578903011a 0x3e41d382130b12 0x7c405b80bd096a 0x1c9a09dc2430276)) (q (w 0x98438a41f189aa 0x12a45fd813906de 0x204457856d0e3a 0x1c6c32f868f0db6) (w 0x9ec42c85890bca 0x12d40f883a70426 0x1c9c10e81a908da 0x1c0a2813b0dde))) (q (q (w 0x2f404680f90486 0x34ea09dc111016e 0x1c4a0f8c84f117e 0x44409d81fd0476) (w 0x3741034111811a 0x2340b681a081bb 0x86c102413b8222 0x8160ff81ce8343)) (q (w 0x180c06c80c10341 0x81425a85890dc2 0x21c1098109074e 0x3e405b808d03f6) (w 0x21e088813b017a 0x21c12182010e9e 0x33040ae40878222 0x1a9c04340bd917e)))) (q (q (q (w 0x9743264087811a 0x171c11b8126811b 0x3661f187f48183 0x30606580c1104d) (w 0x2dcc07cc3c91699 0x304088c0cb046e 0x209c19187f48183 0x4ee0498086824f)) (q (w 0x90c06080d10422 0x237c13e40d1904e 0xe7c409821d0a3e 0x21c2ba80b703f6) (w 0x34c10e415d8422 0x3040ae85cd03f6 0x3460688243039e 0x69408e88b30b41))) (q (q (w 0x29dc40140d38fea 0x1c08e82870686 0x315436a81650fea 0x21c46686db115e) (w 0x5763bd80b70422 0x5742e781470ef5 0x3040e788270fea 0xc02060c0d10486)) (q (w 0x1734350415d802e 0x3040ae83e28343 0x30612181cf01a2 0x34612183f7104d) (w 0x5340aec1fb0439 0x90c18e80d1036e 0x49a068c0cb0182 0x3440658127843e)))))))) (q (q (q (q (q (q (q (w 0xf8c00b815c829b 0x90c068814d036e 0x7ec2be872681a3 0x2dc107851f074e) (w 0x53641380870aea 0x816043820f0125 0x127401e80cd0875 0xf643d8191032a)) (q (w 0x5d409c86ad0809 0xf8454b8bdf007a 0x200c43d8087016e 0x61c5c9808f0102) (w 0x83c0a480070482 0x1b541d385750986 0x18b436d88af0c46 0x53405b8b0d0dc2))) (q (q (w 0x22cc156403d810e 0x9fc018831304ae 0x25dc3d4843308a6 0x1c9c102803d0aa2) (w 0xe9c36d88af03f6 0x83c0a48087161a 0x53441380b70986 0x30406881cf0afa)) (q (w 0x90c3bd88270486 0x6dc0f6815c8063 0xc612180c10062 0x1d9c11b85c70491) (w 0x1d8a01ec763023a 0x9e201ec03d0532 0x2a9a060c2370b8e 0x7f401e40cd846e)))) (q (q (q (w 0x79c0ee403d8062 0xe7c177854b0856 0x21c2ba8555016e 0xdc414340d18bce) (w 0x71c2b280d10eb2 0xa54261811d0bce 0x1b6c43881330daa 0x155405b8211119a)) (q (w 0xf40ff870f010e 0x1de40e340d18062 0x1d620a6c0e10152 0x15542e7814d028e) (w 0x84446686db10e2 0x26b405b808703fa 0xf40fe876301a2 0x304171403d8062))) (q (q (w 0x1e6401885610f3a 0x1f6412240c1807a 0x8341c880e9018a 0x694237814b0496) (w 0x1d3c16e8be50f1e 0x130c3cc8555023a 0x3040438575016e 0x15841718031007a)) (q (w 0x1e3a068c031007a 0x3a62e781471a22 0x15920a3c5ff11fd 0x21c42aa82dd01d2) (w 0x2dc26181470db6 0x30406881a7010e 0xf6018803d0f32 0x1d8c4d681fd0301))))) (q (q (q (q (w 0x1222060c03103fa 0x25b455c83e115d2 0x1a3c1d386d510f6 0x1d6c2ba8b0d0dbe) (w 0x3040fe85e70de6 0x21c01e8555041e 0x47c3ce40c18062 0x158417180c10f32)) (q (w 0x77a068c0c10062 0x233436d887105ba 0x34405b8087042a 0xf601e80310182) (w 0x105a060c21f14fd 0xc6405680d187be 0x1d8a074c36d077a 0x15f43b1411f8862))) (q (q (w 0x51e01e803103fa 0x26b20a6c1ff04c5 0xf42418031028e 0x271c65a40318c0a) (w 0xf9450d403d84ba 0x192c17682e90af6 0x2db412341478c8e 0x1b43b283450446)) (q (w 0x51c14183e109ee 0x25742258253031a 0x7140b285db10f6 0xc1417e86950386) (w 0x13d420f8b6113f2 0x21c01884b91182 0x2dc1218149000e 0x5d616a876482bb)))) (q (q (q (w 0x5720c0c46d08aa 0x21c01880b71952 0x61e0b483d082bb 0x216c3d48041003d) (w 0x19ec45f843504ae 0x31bc0c3826d0676 0x12e446f880307c2 0x5841218149000e)) (q (w 0xa3405b818102ba 0x644258031010e 0x1ca200fc031010e 0x181400f40418b86) (w 0x1dec18e80d2803f 0x21c01887651952 0x57605b8243003e 0xd441118041048d))) (q (q (w 0xa0c1f084f700da 0x2574129818d028e 0x5942ed887b0896 0xbf40e181c50d2a) (w 0x11544fc8ba3060a 0x4c446084f5083e 0x1c018828d016e 0x21c0ae80170486)) (q (w 0x7e00f838d003e 0x8dc2e4832b07e9 0x57600f882d0083 0x5740b0c3750b0d) (w 0x2ec121401f803e 0x2ee043801f0fea 0xd746078b2100b1 0x13e40e484990e4e)))))) (q (q (q (q (q (w 0x277c19c826b05fa 0x11b46bf86830272 0x1a3c05d87650282 0x1b7c43d88af0ca6) (w 0x59c36a86db0dba 0x2dc25c87f5073e 0xfa438487ad0aea 0x145400f857f010e)) (q (w 0x34c3bd40bb8062 0x34c052824281a7 0xc743b28ca90446 0x21c05b80bb014b) (w 0x640ba40bb8062 0x90c0a482111712 0xc40438575016e 0x57600f80d38c0a))) (q (q (w 0x8440fd8c9d0795 0x5a40b14175810e 0x1e9431b80a102c7 0x32a446f81750486) (w 0x21c00f80b702ba 0x4c2050c0bb0062 0x5760a482111712 0x2840ae838d0485)) (q (w 0x7c2ba80b70176 0x17c2050c031010e 0x19401f817d0c26 0x18840c882d109f2) (w 0x4e43568d7f0672 0x1d940e5846d182e 0x1b7431188af0ca6 0x84430086e10db6)))) (q (q (q (w 0x2dc25c82430292 0x21c018801f0aea 0x1cc5a4807a807f 0x5ac1228ca103c2) (w 0x1d94654815502d2 0x2dc3fa803f0432 0x28409180310a2a 0xc405b80a5010e)) (q (w 0x2e2448d403f810e 0x181412181490422 0xfc03dc5cd06ea 0x2dc00f85750142) (w 0x352a00fc0870062 0x187c053403f907a 0x12e43fa8091007e 0x72c05b8141105a))) (q (q (w 0x90c10780310eca 0xbf457b40a1803e 0x2cd40478081067a 0x22bc01f86b30272) (w 0x5e40c8861f0c3a 0x20b425c821f0406 0xc423681cb0282 0x28418e820f016e)) (q (w 0x7c38487650486 0x20b405081d5051a 0x21f404d81f28103 0x50400f84b917d6) (w 0xc43b281cb016e 0x21c41680810462 0x26e65480b6811f 0x28604380310eca))))) (q (q (q (q (w 0x23c0508bdd10f9 0xc1a040c82d0102 0x14c15a80c31456 0x185c30c85d90cd2) (w 0xb4413584f902fa 0x305c09c83390322 0x72c2368a8b0072 0x12e43fa87650282)) (q (w 0x1b5438487ad051a 0x1b6c45786e10c46 0x85430086dd0ca6 0x15d401880b7003e) (w 0x1312029c081010e 0x10d416884f90076 0xce45f081910d5a 0x5040e5846d0272))) (q (q (w 0x194c029831d0eca 0x1b6c36e8623115e 0x15d410a86010dc2 0xc425c80870102) (w 0x14e00f828d016e 0x51c14189830eb1 0x112c4ae8253031a 0x7142ed887b10a2)) (q (w 0x1a5434e830505fa 0xa345d188c113f2 0xc422a841f09ea 0x206043855b016e) (w 0x204047c6050485 0x20ec4024081803e 0x20424389e28143 0x206029816100a6)))) (q (q (q (w 0x34ca052cb6d0d49 0x1ebc39481c90212 0x13c27c87f10e16 0x187c291877f07b2) (w 0x24401f868b0d6a 0x72c0a084b9041e 0x2dc65488df08da 0x14c04380310102)) (q (w 0x282027c01f0742 0xf9c42581090112 0x7c1d0804f0486 0x20405b8ca911be) (w 0x13e02980870062 0x121c0278b6d0ad5 0x21c01880b71952 0x14c0b080530102))) (q (q (w 0x22bc5d1808e809f 0x7c10a86010db6 0x21c2ba8031016e 0x1ec069804e8103) (w 0x13c2ba8053016e 0x16203dc031010e 0x178430a83a70392 0x94156817d0686)) (q (w 0x95c22881770042 0x10d417b84ef09f2 0xce40c88c8f05a2 0xe434181390d5a) (w 0x5040e5846d1516 0x1a3c040848700f6 0x188c30888af0ca6 0x1b6c36e86df10f6))))))) (q (q (q (q (q (q (w 0x85430086d50dc2 0x12e4043804f0aea 0x14c00f80b70062 0x5c00c870e803f) (w 0xc4029801f0043 0xdbc2c38605010e 0xc2012c053003e 0x14a01cc0870136)) (q (w 0x9401c801f0262 0xc45f480cc803f 0x9605b801f0f86 0x98c012842d1005) (w 0x1d945f4882d03f6 0x1f0c01880b70fea 0x1e41214025803e 0x1d945f485c9004a))) (q (q (w 0x1f0c01880b7105a 0x2a62012c7f5003e 0x10a01cc1490422 0x914650805f00e6) (w 0x2be4077816902d6 0xce41c883990606 0x48c52785811afe 0x83410a86db0d6a)) (q (w 0x5043608a99115e 0xe412187651952 0x1fd401285750992 0x1eb404380b70972) (w 0xc428a846b0e12 0x1efa012c01f0f86 0x153440183e1069a 0x12540a08c0b0d22)))) (q (q (q (w 0x14a435988bf0d62 0x11ac3b281cb010e 0x7c3e182ff0a2a 0x13e05b80310972) (w 0x90c4448bc710f9 0x7544168025009e 0xc92027c025105a 0x11ac1088b7909de)) (q (w 0x72c654801f0a2a 0xc404380b70eca 0x2284121404f809e 0x3aa012c025009e) (w 0x7c3a9404f8a2a 0x1ad438c852880a7 0xbfc3ac85d1115e 0x2dc25c8053046e))) (q (q (w 0xc400f8243009e 0x2512027c0250b86 0x1d4c3ac85d1118e 0x7c01880b7009e) (w 0x349a027c7670486 0x1d4c1128759085a 0xc405b804104b2 0x13c3b38025003e)) (q (w 0xc401080418486 0x1040d08087004a 0x7c0e84041804a 0x8402080310afe) (w 0x8601280870062 0x1a843a980390eb1 0x1042ba80210b9a 0x21c05b80310486))))) (q (q (q (q (w 0x863028025003e 0x1c5201cc4bb0049 0x1f1441280390032 0xc40438025003e) (w 0x35403683fe8073 0x320c5718bdf00c6 0x15345a68b3107c2 0x34e40ca86910032)) (q (w 0x188c45f868f007e 0x55c2b6816510f6 0x1af435986b50d76 0x1bf43fb8b6d0d62) (w 0xe417f8be9067a 0x90c00381410972 0x840e580b7010e 0x1ca201cc0250062))) (q (q (w 0x5c5a6803f8032 0x21c01880250072 0x1f1441280788073 0x2dc00f80a517d2) (w 0x9401c80310042 0x22240b4849a8083 0x7c25c87c517d6 0x840e580b70282)) (q (w 0xe604380390062 0x13e01280171699 0x184402788110e51 0xe417f833d0d7a) (w 0x5040128041002e 0x2dc010846d0396 0xd2c01240398062 0x2d32020c0390042)))) (q (q (q (w 0xe400f87c504b2 0xdac0528029004a 0x90c12c856d04c6 0x9401c85cd0082) (w 0x8423681cb0282 0x162014c031016e 0x1edc1ab8615063e 0x6443b6801702fa)) (q (w 0x22bc37c87150392 0x1a2437384f90c46 0x1b6c165806505fe 0x2a9431481ef0dc2) (w 0x23fc5f08a8b1262 0x154412a84210846 0x1c4ba82110032 0x9400f84b90486))) (q (q (w 0x8423681cb0282 0xa42ba80b70afe 0x58a01cc031010e 0x18dc10c81f50036) (w 0x8401880b71952 0x282201cc039010e 0x1be41638307010a 0x2c457876d19ba)) (q (w 0x1b7416580650c16 0x24c431481ef0db6 0x108c47f8be11516 0x25d4108855104aa) (w 0x72c0a0801f0972 0x2dc014857508da 0x21c01c80210062 0x1a9403883288017)))))) (q (q (q (q (q (w 0x9642b686a10686 0xe42e6800b0486 0x840a0846d0052 0xc425c801f004a) (w 0x1b44e2400b816e 0x194c27c877f066e 0x1b0c36580e502ca 0xf841a789930d6e)) (q (w 0x14541bd8555003f 0x12e4043814909e2 0x1d6c05b800b0062 0x7f400540218e9e) (w 0x155425c801e804b 0x32a40a0851506f6 0x2dc0058031010e 0x840128791003f))) (q (q (w 0x29fc0c482368043 0x1d9c3ad85c90692 0x12e400581ff04c6 0x9601080b70062) (w 0xf7c014c2a90499 0xef43d984170ffe 0xdb409487670b92 0xc428a80870eb2)) (q (w 0x84012800b029a 0x1d3c012c00b03fa 0x80406087128073 0x1e7401c85c90016) (w 0xeba010c021004a 0x2b8c07983ff072e 0x7fc17f86f30392 0x12a43bf81b304b6)))) (q (q (q (w 0x1a3c3298cc1065e 0x1b34365887b117e 0xbfc35b86c30d8a 0xdec25c83650266) (w 0x2c2aa81490a2a 0x9605b8031010e 0x17241de831901a1 0x4a41b68767015a)) (q (w 0x15540a485130eb2 0x2dc01880870016 0x2c012814d004a 0x1d3a012c00b03fa) (w 0xbfc3658653067a 0x2c2aa80b70266 0x3a201cc031010e 0x144c389878f0252))) (q (q (w 0x17243a781410402 0x84012879d0072 0xc40058555016e 0x13e45d34021810e) (w 0x1d9c02e8020804b 0x7c3c288048073 0x1d9a00fc0210072 0x10600f80210946)) (q (w 0x13e1a481171425 0x154027805b0fed 0x1f143d4880500ae 0x7c0108555162a) (w 0xc404380411952 0x98a027c0b70016 0x7c020804f0402 0x465a401f8016))))) (q (q (q (q (w 0xdec01280b68003 0xc4043800b0a2a 0x409a80f6804b 0x4643654001807a) (w 0xa1a020c13305fe 0x2c5409487f706da 0x32a4289804104c6 0x7c01c81410402)) (q (w 0x2c2aa80b70042 0x125a00fc031010e 0x2dc01889250316 0x7c2ba800b0aaa) (w 0x71c3c44021810e 0x13e65389248073 0x179c03e80270f51 0x18a42a889251726))) (q (q (w 0x52414a89750422 0x2dc25c80390e9e 0x2c28a837b0aaa 0x21c00f85750062) (w 0x2f941f486a4804f 0x15d42bf85550ac2 0x155402780b68073 0x7c2ba80310016)) (q (w 0x7c3ac8075010e 0x9e01385bf004e 0x13e013833f0015 0x9140e183d90561) (w 0x22fc32980210eb6 0x1b2c1cc83a902ca 0x109409186c30d8a 0x1c3c1b1829d064e)))) (q (q (q (w 0xe43a882190eb2 0xdec2aa80b70972 0x7c018800b0a2a 0x860278027010e) (w 0x9c3878d3f0015 0x249410a839c804f 0x13c010831d004e 0xc40058555016e)) (q (w 0x86043801f0aea 0x1d3c10882390eb5 0x21c00f800b016e 0x1fc38740278042) (w 0x97400083990752 0x159436286f30ea2 0x249410a839d036a 0x8401381b5084a))) (q (q (w 0xdec2aa80b70972 0x15d4018800b0a2a 0x3442000c087003e 0x86005800103fa) (w 0xd3c002812b19c9 0x1e440b4816b0f52 0x7f404180210f1e 0x405b80871952)) (q (w 0x861a1800b0062 0xc1c33385ef0055 0x182c16580650076 0x8542238be11516) (w 0x7c2ba851506f6 0x21c00081cb0282 0x9e05b800b0062 0x2fea015c1550041)))))))))) (q (q (q (q (q (q (q (q (w 0x2a2c36d8293115e 0xac10a80270c02 0x40a085750162 0xdec00f80210072) (w 0x145405b84b90016 0x1362013c0870062 0x400580270402 0x1ea2010c0211142)) (q (w 0x1c4c1a0866500c2 0xadc01e82010732 0x32a40fe85750f1e 0x22fc16684b91982) (w 0x35fc12581410d8a 0x8450986cb0ca6 0xdec0438555016e 0x7c01885150016))) (q (q (w 0xe6462d40278002 0x64c0be8619056a 0x25c06f8043006e 0x85410683910396) (w 0x330436786230296 0x22fc16686ad0272 0x9412581410d8a 0x8450986cb0ca6)) (q (w 0x9c01c85550002 0x12e4005837b003e 0x21c0188515016e 0xd04332806a804b) (w 0x18440e5871b0732 0x22fc1668cc10d9e 0x35fc12581410d8a 0x8450986cb0ca6)))) (q (q (q (w 0x9c01c85550002 0x12e4005837b003e 0x21c0188515016e 0x8040004027804a) (w 0xf4013402b8016 0x12e4012802b0e36 0x2c28a837b0aaa 0x40a08031010e)) (q (w 0x240bb4025816e 0x72c02081db04a2 0x353c35686cf0c22 0xdec36288bf059a) (w 0x7c12581410a2a 0x401880211426 0x21c0058555016e 0xcca004c025063a))) (q (q (w 0x24015849306da 0x353c12b8025063a 0x52c3628215117e 0x5040fe80211426) (w 0x2c2aa801f0002 0x604380b70062 0x1d943b385c30f9d 0x4f42ef40098002)) (q (w 0x2d8c29183fb18fa 0x13d41fc89e71436 0x22bc329868f11e6 0x60446f887b0bd2) (w 0x1b5436d86dd0dbe 0x12d41cf816703c6 0x1d4437987590a2a 0x15fc2ba81cf0eca))))) (q (q (q (q (w 0x2c435382430012 0x260438001016e 0x8a408483790eb5 0x1d6438782430b86) (w 0x43b286050ece 0x90a005c009010e 0x1d6438784b51822 0x2c2ba81cf0c0a)) (q (w 0x2604380b70012 0x1d8c00087710ecd 0x21c15586ec803f 0x1dd43a74021803e) (w 0x860008021004b 0x8438781e9010d 0x6843b24021803e 0xae2e48590804f))) (q (q (w 0x92018c04913c9 0x9e0138001135a 0xde09480010d45 0x3d42134027804e) (w 0xee0ce87128073 0x26b401380010402 0x90c0d0877a804f 0xdc0138001033a)) (q (w 0xf61c48762804f 0x1d9c3c183910055 0x22dc193402b8002 0x2241b180b7010e) (w 0x47c015803704c6 0xdc13182010057 0x12d420884248083 0x12601b870e8087)))) (q (q (q (w 0x21c02482850e9d 0x12601b845b0082 0x88400e83a50e21 0x13e1758762803b) (w 0x12400080b7001a 0x3601b870f0056 0x822015c76b0585 0x1554021405385d6)) (q (w 0x2dc0068471006e 0x14c02083ad010e 0x3601380010092 0x2da020c0270eb2) (w 0x1c6a021c08713a2 0x340008201047a 0x72006c041004e 0x40068767078a))) (q (q (w 0x127c008812c803b 0x10842548a5f09e6 0x18bc3188609061a 0x2dc6608001010e) (w 0xea436288bf042e 0x109449286c30732 0x7942aa8363064e 0x15d405b84b508d2)) (q (w 0x340008087003a 0x452981b90e1e 0x46000804f001a 0x43a7823d0ef5) (w 0x1ea2008c0110ac2 0x48c3c88349031e 0x1b1442286c302ca 0x5a403e8046803b)))))) (q (q (q (q (q (w 0x1e62020c01d0536 0xb4c3ce40478412 0x5b40e985c904c6 0x13e0b682d28093) (w 0x102029c001001a 0x155436288450086 0x173c02380870246 0x4006816d03a6)) (q (w 0x440fe8053004e 0x344450940418bb6 0xe4402086c28087 0x14c02186c5017a) (w 0x12d423880870aaa 0x11c05b82010092 0x340b681d30b9e 0x9c00881fd0002))) (q (q (w 0x81c0cb85fc8083 0x1c4c1228625018a 0x48c10081fd0082 0x44006800102da) (w 0x10606e81aa8023 0x10e01380110eb1 0x7f438d804f0f1d 0x3400880430402)) (q (w 0x74a006c0270002 0x435340118b9a 0x3401b87270166 0x7ec14f815e8087) (w 0x342e6808b016e 0x402186a7005a 0x1c3c133875a8093 0xb425a85750426)))) (q (q (q (w 0xdc1e680b70d4e 0x1240db8001010e 0x1e0c00840498086 0x1a9c01681fb0ece) (w 0x10c01b804904c6 0x1a9c43040438002 0x1fd401b871b0002 0x1d640138043001a)) (q (w 0x4ec006c043004e 0x435382430556 0x1e441708264804f 0xfa42d782ab0642) (w 0x1094253857f0002 0xe7c23886bf041a 0x284c366868f0aea 0x155405b800d06b6))) (q (q (w 0x57a01bc087004e 0x9e402340438002 0x213c01b8043161a 0x284c35f86c5041a) (w 0x15541ad82b708e2 0x15d405b831d004e 0x9e006839f010e 0x240108555056d)) (q (w 0x15d418e800d016e 0x9e0138021810e 0x1c9c0438b871005 0x11ca01bc00d004e) (w 0xadc377808d1786 0x11c421284c1095e 0xe7c36288451492 0x841ad8a130aea))))) (q (q (q (q (w 0x340438555016e 0x9c01b80210402 0xde00081f6804f 0x240c24388a30e39) (w 0x59c36a86db115e 0x87426484b50e2a 0x21c2ba829f006e 0xb40458561001a)) (q (w 0x8400080270d4e 0x1a9c01681fb016e 0x860008021004e 0x8400087611059) (w 0x54465040278e4e 0x2c26e888910fa 0x418e8021105a 0x21a021c00d004e))) (q (q (w 0x42404483a104e2 0x9e013800d0086 0x10e00080210359 0x10c024c5c30961) (w 0xb40fd80270002 0x2c00080270d4e 0x2e006831d0042 0x844b3402783fa)) (q (w 0x11a42b286c302ca 0x155405b800d06b6 0x1d84021c0870016 0x13e010884b0002) (w 0x1894002804513f9 0x6643688159091e 0x2a022c64f0cea 0x21f2029c04f0402)))) (q (q (q (w 0x7fc0274057992e 0x15c02240598016 0x14c021805902da 0x1b1442289f50002) (w 0x341ad84690aca 0x21c0058555016e 0x1dc41be4043809e 0x10c010800d0002)) (q (w 0x1b0c0b28966808b 0x21c2aa835b1426 0x340108043003e 0x5ea027c00b016e) (w 0x1e0c02285c704f2 0x40138047009e 0xc740108043003e 0x5c416400b8016))) (q (q (w 0x1c6a00fc7f70e52 0x4842b4402186c2 0x27c01840278226 0x1d74000816d0cea) (w 0x2c01b871b0002 0x17c0bf80408063 0x5b408981210c4a 0x6ac0718206806f)) (q (w 0xfbc06384cd0306 0x92020c5af02da 0x80401881ff0002 0x22c07540438062) (w 0x640db40458262 0x1d9404380010d4e 0x13e0188043001a 0x912029c6a70031))))))) (q (q (q (q (q (q (w 0x67426e4027804e 0x13c02180310002 0x402980d8809f 0x13c00680870016) (w 0x355a018c0430062 0x804012404382da 0x2c39b80010076 0x411d4025935a)) (q (w 0xf1c32b4025804a 0x340201dc00109ce 0xc400680b70426 0x2b343b58a24809f) (w 0x1d9c2e187830076 0x4c43878753009e 0x6dc000819d0486 0x13e0128765002e))) (q (q (w 0x1e0c01d8acd0055 0xee000802b8b86 0xec3b38213169d 0x2dc3b281b7009e) (w 0x21c0ce82430062 0x7ec01dc0250002 0x94000819d0486 0x13c1b08726809f)) (q (w 0x1c72029c0250002 0xe9c0f886891906 0x87438a801f096a 0xc4005800d009e) (w 0x674121803b028a 0x4c400b80b70002 0x21c0128053008a 0x7e00080530056)))) (q (q (q (w 0x7e00f80010e71 0x3400481fb0041 0x7c3fa86a7005a 0x86000800b004a) (w 0xc42ba82131711 0x240a2808701b2 0x1fd4353802d001a 0x40058025003e)) (q (w 0x12c2004c021016e 0x1fd400487f716da 0x940058001003e 0x23fa004c4290003) (w 0xb12005c4bd042a 0x410d83190da2 0x7e1e782a2801b 0x1e62010c1850001))) (q (q (w 0x194c22880db08fa 0x104c07286cb09de 0x186c3c4828908f6 0xf84121834f0aea) (w 0x1e62012c0010f22 0x129c62e842508ee 0x14cc2408371045e 0x1d3c1a7802504de)) (q (w 0x43c882430c36 0xae1b682d8804b 0x47418a4025804a 0x1df41b88757025e) (w 0x8d43628789109e 0x11dc3c8861b132e 0x12f43a781cb0486 0x9d419940318002))))) (q (q (q (q (w 0xf3c00f80c90782 0xee43cc803106da 0x1e741718361004a 0x21ac00040258002) (w 0xee24680008063 0x2022c26f0001 0x110c000404f88b2 0x15e220800080a7)) (q (w 0x9a202cc4e10001 0x9cc000405b8012 0x186245800080bf 0x2031c43f0001) (w 0x2451d4065899e 0x1b64ff800080d7 0x2038ca150001 0x9d4000407390c6))) (q (q (w 0x1e6628800080eb 0x203dcc530001 0x2b4c00040338066 0x20605a800080ff) (w 0x2041c92f0001 0x11f4000408588fe 0x2363be8000810f 0x2047c4810001)) (q (w 0x2dac000409798c6 0x27e37280008137 0x1a02052c30b0001 0x49400040a78012) (w 0x2d613b80008163 0x205bc9e90001 0x54c00040bb8a66 0x3066258000817b)))) (q (q (q (w 0x2061c6c90001 0x56c00040c585e6 0x3360d18000818f 0x132068c2330001) (w 0x5400040098012 0x1361168000802b 0x2069c2c90001 0x353400040d5851e)) (q (w 0x5a461687a48003 0xaa40574025804a 0x21404f856e815f 0x26d2012c025005a) (w 0x27e572876315ca 0x12c206cc17b0e9d 0x30c04640dd876a 0x2f605e8004811b))) (q (q (w 0x302061c77b0049 0x17406c40df8632 0x2d4018809a80bb 0x17602e80c28063) (w 0x90c18c80730061 0xc63bd80c300ba 0x20202ec0590585 0x15bc22885670942)) (q (w 0xc4042856b1842 0xfa4586815e8063 0x26e1b080308103 0x2cf205ac0cd0009) (w 0x1d8c2b280c3897a 0x71c0418353013e 0x1d6c10885550176 0xcc44cb40bb83fa)))))) (q (q (q (q (q (w 0x1d6c2ba85e707c2 0x1b6c438802b03fa 0x2ec25388ff0daa 0x94018809b0422) (w 0x2ec02580248177 0x320c04687c28177 0x1b7c0af868f074e 0x200c012808107d2)) (q (w 0x2ec4168021104e 0x132010c0310056 0x2bc454b404d8632 0x114404184ef094e) (w 0x200c043804d0512 0x23c0cd404d8aea 0xbfc3e1804506e2 0x1344138a8b05ee))) (q (q (w 0x1d9400a85750062 0x9401082110056 0x8601880bb105a 0xc64056820b01f9) (w 0x96010809b0062 0xccc06481730061 0x4a41e0824d00ea 0x941b6801f079e)) (q (w 0x172010c0210062 0xc6410f859500e2 0xcb417840218042 0x2262010c0310042) (w 0x860188021010a 0x1402012c2191771 0x12f4448402b897a 0xf0c4fe403181b6)))) (q (q (q (w 0x2a41878373014a 0x28f2026c08f0b9e 0xecc1e181f901c2 0x16441d8806c80bb) (w 0x1b62e4821f057a 0x107202cc0590d8d 0x228c3c840718166 0xc246ac805a80eb)) (q (w 0x1bc0b382cf001e 0x1b544348ca5035e 0xf84451866d0d0e 0x15d4047828d0f22) (w 0x843c7839f06b6 0x2f9425e815e801f 0x3c28a847707d2 0x843c785750aaa))) (q (q (w 0x11dc2b2405b8e9e 0x743c887990692 0x1e3c3a7805b009a 0x1362aa80710042) (w 0x1bb202dc0210801 0x1c401082ab03fa 0x1ea2026c04d00df 0xddc05f408183b2)) (q (w 0x1c408e804d0107 0x204122404d888a 0xa040c11d02da 0x1f41b4820d09de) (w 0x213c33c8653033e 0x1d3c08e86c50d96 0xe7c1ad8799097a 0xd242b2801d011b))))) (q (q (q (q (w 0x1e6423b80810f22 0xee4010878f0e9e 0x1bd4001401d8c36 0x1f4001c2230406) (w 0xac36d85e912e2 0x16c1ad87630102 0x7f41dc811d003a 0x174188402b803a)) (q (w 0x11240af83c103c2 0x8400e802b079e 0x11140b583b9023a 0x1d200ec071009a) (w 0x15d4010878f010e 0xc40af402b8f3a 0xe7c015879907d2 0x1d3c34986c30aea))) (q (q (w 0x1e24010878f0f3a 0x1982015c555003a 0xf6c1c084150a5e 0x21bc25986590722) (w 0x57c106810110ba 0x145404385cf04f2 0x1b0c43d85750f0e 0x1d3c34986c5109e)) (q (w 0x15543c480210f1e 0x3b427c87fa809b 0x72c12f84bd0a12 0x1e64527879106c2) (w 0x213c329802b009a 0x1b0c36286cb02ca 0x15d423d869306be 0x1bdc3ce874f0f12)))) (q (q (q (w 0x1c4010878f0f0e 0x1bc015c555003a 0x50a026c02b0096 0x15543a987630186) (w 0x844172840103fa 0xd8202dc02106c2 0xd7c2da8829087a 0x1fdc3d487c500aa)) (q (w 0x84015804d00b6 0x6c2015c01d00e2 0x20404680310a8e 0x1d3c3c48799073e) (w 0x74010878f0f3a 0xc6038802b0772 0xe7c0fe88b50835 0x1c108840106b6))) (q (q (w 0x20a41ad843c809b 0x20402687f70f8a 0xee404f80210062 0x46c038801d0056) (w 0x8543e7401d8056 0x145423b840f07d2 0x1d3c007835b073e 0x1c4010878f0f3a)) (q (w 0x24442f400f803a 0x84c1d3840106b6 0x3c02580210aea 0x11dc207400f803a) (w 0xd842be82150f32 0x1d3c3c883ad0692 0xae010878f0f3a 0x1b6c2f48d75135d)))))))) (q (q (q (q (q (q (q (w 0x100404883ad10ba 0xd840258031841e 0x1c4010800f0056 0x8541b0400f803a) (w 0x15d423d8d450057 0x1e743a7878906b6 0x1562aa80210f1e 0x1b6c1ad80911a39)) (q (w 0x83c02589810802 0x156010805506c2 0x11ec1af802b081d 0x1e743a78789075a) (w 0x8f2015c0210f1e 0x12c01580210062 0x1c400780550056 0x35741b0400f803a))) (q (q (w 0xd242b286c5109e 0x1e6423b861b0f22 0x1e3c1d6874f0772 0x153a015c79d0042) (w 0x7f43b184bd03d6 0xee402684010ac6 0xac01083610192 0x74007802b0096)) (q (w 0x142007c44f00e2 0x348200ec35b1ae6 0x3c015c021043e 0x12e06980bc801f) (w 0x13602f80c700c5 0xd84028c00f0219 0x16e007880280ab 0x12f42a780950005)))) (q (q (q (w 0xee442d82f5104e 0x16c1a28a2f02d6 0x90c1088765027e 0xe010800f0fea) (w 0x18a02dc1290105 0x16c055805f0036 0x9b4397808f0042 0x3c41680550006)) (q (w 0x24c3fa400380a2 0xfc200dc00f0042 0x84400d405188f2 0xe7c02888270772) (w 0x1f0c02a80210fea 0x1d94121882d0006 0x89c20a401b801e 0x13cc0b287fa80b7))) (q (q (w 0x1b5417d830309f2 0x15d447f8a8b154a 0x72c23c84bd068e 0x200c02d88270236) (w 0x843fa87ad0e12 0x8443b287c3000e 0x20b400180550ef6 0x16e00d800f0486)) (q (w 0x3242ba8bcf1005 0x1fd43bd805b0122 0x84400187c30042 0x3c416824300aa) (w 0x1ca001c02b0036 0x3e2c785910762 0x4a001c44f0005 0x4e0018085009a))))) (q (q (q (q (w 0x22c11180af004d 0xc46f80130006 0x841bf856e8027 0xc042856b0b9a) (w 0x128403f401b8026 0x2fe422885670576 0x15bc009801b004f 0xc04280210ad6)) (q (w 0x6e01083ca8027 0xde2015c2130a95 0xac39488050212 0x237c5a2801b0742) (w 0x34401680130042 0x15bc1a1856b0352 0x1fca00dc003010a 0x84045871b0032))) (q (q (w 0xe84015404d8006 0xac01f80ca8057 0x15840108b45009a 0x6a4068802d0026) (w 0x2142b783430ad6 0x15bc00d80270006 0xc04280210ad6 0xe00180970c0a)) (q (w 0x4e07f81bf040d 0x129c25e80790f31 0x47432082448037 0x88c6ab80028043) (w 0xa943088366804f 0xa015c2f70dc2 0x43201fc0330516 0xc205804d80e2)))) (q (q (q (w 0x2b40de8aac80ab 0x16e00180550632 0x19c36286710a0d 0x84c02d87590dda) (w 0x9c3ad874f069e 0x1e4202dc00300aa 0x103c1a7805d83fa 0x3202fc00308ca)) (q (w 0xd3c20d81fd0036 0xc23283a700ba 0x83410a80ce801b 0x11a006c00d0037) (w 0x74362800908ce 0x1e443c7834f132e 0x17c0fe83a70f0e 0x6c0018465074e))) (q (q (w 0x9c146805b001a 0x94001889b00aa 0xe2c1eb400980aa 0x1e403d80c50a56) (w 0x100a006c371076e 0xbdc29a85371656 0x286c413807900f6 0x1b5436f887b0d1e)) (q (w 0xe9c2ba885d07c2 0x6e00182430426 0x15a00ec7390005 0x12e06f80450096) (w 0x1d5c0e5802b160d 0x34413804b027e 0x1141b880150036 0x90c3b28213074e)))))) (q (q (q (q (q (w 0xacc09f801c801b 0x1b6c10983a711f6 0x1fd400ac9830bd2 0x18141218765001a) (w 0x15401380091006 0x20b2004c0030516 0x94004800d888a 0xa2c019400980aa)) (q (w 0xec37683ea8037 0x9c004803f0426 0xce0fd871c8057 0x84c4208a2f0e35) (w 0xfc015803307d6 0xae01380090076 0x2401586050059 0xc00d80088057))) (q (q (w 0xec05083ea8037 0x2241d081090012 0xac394801b0fee 0x60048001004e) (w 0x2641382990485 0xa4200dc0b105ad 0x1844d980b9070a 0xddc01380a9061e)) (q (w 0x26dc023402b8002 0xc00d828b0056 0x286c01c89e68037 0x1b540e681c510f6) (w 0xc6c0058aa50de6 0xbc05a8215097a 0x117427a8575004e 0x2a52005c0030036)))) (q (q (q (w 0xbdc05a8215097a 0x2c39782a5013a 0xddc01380450516 0x117427a85750002) (w 0x1d3a005c0030036 0x1a8c10a80310636 0x4a4013801b0016 0x12005c0030002)) (q (w 0xc6c06680c101a6 0xc640588765104e 0xa2c01540058006 0x1d9200dc003104e) (w 0x200c42f833514e2 0x1b542ed887b1436 0x24400d84f510ba 0x84c00287f5075a))) (q (q (w 0x156c2ba800b0486 0x160018055004e 0x2e09480c90d45 0x4005401b804e) (w 0x18140138055000a 0x1ca4087882c800b 0x14006402b800a 0x40b0802b004a)) (q (w 0xe540e585268003 0x1e440ff871c800b 0x9611b80f8801b 0x12007c21f001d) (w 0x2002c00309ea 0xa2000c0030872 0x84454a4029822a 0x28c020402b897a))))) (q (q (q (q (w 0xbe027803706aa 0x90c3c486b90f21 0x17c63f40318006 0xa9c1d38213081e) (w 0x1ae440240378006 0x7dc01b80398f8a 0xee00180010062 0x266c08581050541)) (q (w 0xe9c109863b0cfa 0x248427e84fb005e 0x118c5d4828107c2 0x20b43e188271006) (w 0x156c01d87090f5a 0xbe00180010062 0x8201dc001038d 0x1ae440080218446))) (q (q (w 0xdc402403f8006 0xc401d86b9007e 0x2baa01bc0030002 0xfe26383a305f2) (w 0x2ae431d8105047d 0xfc17686350042 0x24844cd84fd09f6 0x118c5d4828107c2)) (q (w 0x209c40185750422 0xdc3d6882d0f86 0x40268031005e 0x200a010c0030ab6) (w 0x7f404c402f973e 0xc000816f006f 0xc000802110ea 0x1edc35c87ea8043)))) (q (q (q (w 0x4010803f8fea 0x2d2c07340218006 0x8dc2e380d51172 0x5bc053806b0f32) (w 0x1f02020c0030002 0x2002022c00107fa 0xc02286b907fa 0x40208037008b)) (q (w 0xb6c00140378006 0x200c5cf81268083 0x8400080370f86 0xc000803f0006) (w 0xc600080308043 0xd6c1cf82ab081d 0xe40018001054e 0x8403880310002))) (q (q (w 0xb7c00480318006 0xc4010882d0486 0xc400087c3005e 0xc602280098006) (w 0x1c4c3b080050e9d 0x1b2c32986f70032 0x1b0c22e85db04a6 0x156c27a835b0ce2)) (q (w 0x7fc38a40378006 0x2e7c00640398002 0x2401880370072 0x2b8a006c0030042) (w 0xf4c1d781c901e2 0x1dc25f84ad039a 0xbfc53e8cf30a4e 0xc2ad84f5031a))))))) (q (q (q (q (q (q (w 0x1be40028752806f 0x94c0068761006e 0x21ec32a868f0ca6 0x1b0c36686cb0bb6) (w 0xc427a845d0ce2 0x842ad800106b6 0x209a002c0030012 0xbc002800907fa)) (q (w 0xc00080050f86 0x4743478856800b 0xe1c36683d70206 0xd9420983b70a06) (w 0x155c3ce87890f32 0x260018001054e 0x1c40048467136d 0x119c0868009800a))) (q (q (w 0x260028009104e 0x2400282bf00e1 0x209c2338b4c801b 0x260028009001a) (w 0x1b2c32980db0039 0x1e743c4874f0362 0x3600185570002 0x213c00e8107106d)) (q (w 0xd940d886c30d8a 0x155c00680270076 0x1e42006c0030012 0x72c29386b10082) (w 0x1e243a7836505fe 0x149a010c00308ba 0x1a3c3298ae3049e 0xbfc0d886cd0d96)))) (q (q (q (w 0x13bc010803b06ca 0x3740b8813707b6 0x155c22e800d076a 0xc00480050002) (w 0x164421b8072801b 0x861da821f057a 0xe9c3b280510039 0x20b400087c3004e)) (q (w 0x84004800d0486 0x1e72002c005001a 0xe4c338400980da 0x4006c75306a6) (w 0x14a00ec03d0006 0x75c29d8257055e 0x106417b839b052e 0x129c1c783db082e))) (q (q (w 0xe44427865511fe 0x159420786c50d9a 0xa9c3a983530502 0x4a42ab80010422) (w 0x1d8c3a785cf003a 0x1d8c26587670006 0x43ad8071001a 0x35a006c003000a)) (q (w 0x1e242ba87910756 0x340fe80030002 0x740fe8008803b 0x3ea004c005001a) (w 0x6c038400b8016 0xc6a004c0050012 0x209a006c0030422 0x13400280090afa))))) (q (q (q (q (w 0x76006882c8037 0x8f400e85c9001d 0x1402687650036 0x132004c0090486) (w 0x1400483cf0016 0x22c0a78724800b 0x2e002802d0013 0x1c543dc88410085)) (q (w 0x4024800b006a 0x3e0018005005a 0x665cf80190e39 0x3e001800b001e) (w 0x1c5cc88e30d35 0xd200dc00309ea 0x1ee41f0801b169a 0x3c0008005005a))) (q (q (w 0x2c00c80030016 0x170c012400f8006 0x6e0d080048033 0x7600783cd0009) (w 0x1b6c2f48b470f71 0x7410983ad10ba 0x1a43e2801b0f6e 0x1c54002800f005a)) (q (w 0x34439401b8002 0x413e801b0ea6 0x6e002802d0ac2 0x14007821b0021) (w 0x109c011844c8023 0x21ec50d89e701ea 0x1b5418181c50bb6 0x12f434d802b195a)))) (q (q (q (w 0xb400385750422 0x2c22f84f5000a 0x6e00180110036 0x760028cc70059) (w 0x87c6c880b708e9 0x740fd85cd00b2 0x14007802d0036 0x98c006870e8037)) (q (w 0x3c00580110036 0x1bb2005c005005a 0xd4065400f8426 0x8ec00540118006) (w 0x762b081108037 0x2002007c00d001d 0x22c1f1801d0fda 0x6c12c8017005a))) (q (q (w 0x4200ec00b000a 0x7404c800d0032 0x6c12c802d0ac2 0xc0058001000a) (w 0x3c21c8010801b 0x96400d800d03da 0x1584000800b002e 0x2e0018005005a)) (q (w 0x22c09b801302e1 0xc002800b0352 0x101c25e800d8436 0x24109870f0ea6) (w 0x4002802d004e 0x464308004801f 0x4438a80510019 0xe9c0008009001e)))))) (q (q (q (q (w 0x26002802d004e 0x1d6414083d51581 0x6a400087530eb6 0x5c01680270016) (w 0x3e00180050012 0x43dc80150f6d 0x2400b8027005a 0x1f3a008c00f000a)) (q (w 0x7b4007801100a2 0xb42b083a70012 0x9c002800b0352 0x2425287668013) (w 0x3e002800b0352 0xb45a681fb0e51 0x2600780050012 0x360c16081c10a21))) (q (q (w 0x340148171026e 0x140d480090116 0x12aa004c0030016 0x2d14003800d875a) (w 0x9642b68343004e 0x43a9875b0502 0x6a400481a10eb2 0xc002802d0016)) (q (w 0x1024032858c801f 0x1d9c02c8171144a 0x15b4004801f001e 0x3e002800b0352) (w 0x9640008ba50e29 0xca000c0050012 0xb4007800904b2 0x7ec0074011800a)))) (q (w 0x1c6a009c005005a 0x441408013001a 0x6845a280070002 0x9c016800904b2) (w 0x2c0d4856d0686 0x3c0dd8003000a 0x14016800904b2 0xc0a))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2444095 : (runProg 6 (evenMask 217) (s2444095,get4 s2444095 0) p2444095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h64 h84 h89 h91 h92 h93 h95 h96 h105 h107 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2444095 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4143 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u28 Z1414 28),(R Z2458 u64 64),Z3439⟩,⟨Z446,Z1773,Z2676,Z3722⟩,⟨(R u75 (R u71 Z749 71) 75),Z2029,Z2832,Z3925⟩,⟨(R u93 Z1054 93),Z2276,(R (R Z3179 u58 58) u64 64),Z4014⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4159,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u93 Z1531 93),(R u57 Z2493 57),Z3531⟩,⟨Z483,Z1860,(R u101 Z2729 101),Z3784⟩,⟨(R u96 Z798 96),Z2135,(R Z2880 u64 64),Z3954⟩,⟨Z1111,Z2342,(R Z3235 u64 64),Z4085⟩⟩,⟨⟨Z284,(R u96 Z1647 96),(R (R Z2592 u113 113) u122 122),Z3635⟩,⟨Z599,(R u101 Z1901 101),Z2770,Z3854⟩,⟨Z877,(R (R Z2196 u11 11) u41 41),Z2909,Z3974⟩,⟨(R u83 (R u71 Z1174 71) 83),Z2369,Z3302,Z4110⟩⟩,⟨⟨Z334,Z1728,Z2654,Z3670⟩,⟨Z685,(R u101 Z1940 101),Z2796,Z3879⟩,⟨(R Z912 u84 84),Z2238,Z3052,(R Z3994 u84 84)⟩,⟨(R Z1231 u84 84),Z2388,Z3328,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4147,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u93 (R Z1498 u89 89) 93) u125 125),Z2462,Z3491⟩,⟨Z453,(R (R (R Z1813 u67 67) u97 97) u107 107),Z2684,Z3759⟩,⟨Z771,Z2034,Z2839,Z3933⟩,⟨Z1077,(R u101 Z2311 101),(R (R Z3184 u58 58) u64 64),Z4022⟩⟩,⟨⟨⟨Z161,Z4163,Z161,Z161⟩,(R u93 Z1535 93),Z2541,Z3568⟩,⟨(R Z488 u73 73),Z1868,Z2754,Z3791⟩,⟨(R u96 Z803 96),(R (R Z2141 u41 41) u58 58),(R Z2885 u64 64),Z3958⟩,⟨Z1124,Z2346,(R (R (R Z3260 u95 95) u123 123) u125 125),Z4093⟩⟩,⟨⟨Z293,(R u96 (R (R Z1655 u92 92) u95 95) 96),(R Z2616 u19 19),Z3645⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 Z1908 37),Z2780,Z3861⟩,⟨Z882,Z2226,(R u57 Z2920 57),Z3978⟩,⟨Z1194,Z2373,(R u96 Z3306 96),Z4114⟩⟩,⟨⟨(R u7 Z340 7),Z1735,Z2658,Z3694⟩,⟨Z701,(R u37 (R u7 Z1971 7) 37),Z2802,Z3883⟩,⟨(R u91 (R u83 Z958 83) 91),Z2260,(R (R Z3099 u122 122) u123 123),(R Z3998 u84 84)⟩,⟨(R u28 Z1299 28),Z2401,Z3337,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4151,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1518,Z2477,Z3515⟩,⟨Z459,Z1821,(R Z2696 u84 84),Z3763⟩,⟨Z785,Z2055,Z2855,Z3941⟩,⟨Z1098,Z2329,(R (R Z3207 u122 122) u125 125),(R Z4026 u107 107)⟩⟩,⟨⟨⟨Z185,Z4167,Z185,Z185⟩,(R u96 Z1539 96),(R Z2565 u58 58),Z3602⟩,⟨Z546,(R u37 Z1879 37),Z2760,Z3826⟩,⟨(R u65 Z843 65),Z2156,Z2896,Z3962⟩,⟨(R u7 Z1137 7),Z2358,Z3292,Z4101⟩⟩,⟨⟨(R u7 Z316 7),(R u37 (R u1 Z1666 1) 37),(R (R Z2641 u113 113) u123 123),Z3654⟩,⟨Z664,(R u37 Z1912 37),Z2786,Z3866⟩,⟨Z895,Z2230,(R u57 Z2927 57),(R Z3985 u84 84)⟩,⟨(R Z1203 u32 32),Z2377,Z3311,Z4119⟩⟩,⟨⟨(R u7 Z344 7),Z1753,Z2662,Z3710⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z1997 71) 101),Z2807,Z3897⟩,⟨(R u28 Z985 28),Z2264,(R (R Z3103 u92 92) u123 123),Z4006⟩,⟨(R (R Z1335 u89 89) u92 92),(R Z2434 u107 107),Z3372,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4155,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 (R u93 Z1527 93) 96),Z2485,Z3524⟩,⟨Z479,Z1842,(R u37 Z2703 37),Z3778⟩,⟨(R u96 Z794 96),(R u121 (R u105 Z2096 105) 121),Z2865,Z3950⟩,⟨Z1105,Z2335,Z3231,Z4030⟩⟩,⟨⟨Z261,Z1544,Z2583,Z3613⟩,⟨(R u75 Z573 75),(R u101 Z1891 101),Z2766,Z3830⟩,⟨Z868,(R (R Z2192 u11 11) u41 41),Z2903,Z3970⟩,⟨(R u83 (R u71 Z1161 71) 83),Z2365,(R u96 Z3297 96),(R Z4106 u107 107)⟩⟩,⟨⟨(R u71 Z330 71),Z1723,Z2650,Z3663⟩,⟨Z675,(R u101 Z1934 101),Z2792,Z3875⟩,⟨Z908,Z2234,(R u57 Z3002 57),(R Z3990 u84 84)⟩,⟨(R u96 Z1222 96),Z2381,Z3321,Z4123⟩⟩,⟨⟨(R u71 Z368 71),(R Z1760 u97 97),Z2666,Z3716⟩,⟨(R u75 (R u71 Z736 71) 75),Z2022,Z2815,Z3915⟩,⟨Z1023,Z2268,(R u57 Z3111 57),Z4010⟩,⟨(R (R Z1339 u89 89) u122 122),Z2440,Z3386,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4144 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R Z2459 u64 64),Z3458⟩,⟨Z447,Z1787,Z2678,Z3733⟩,⟨Z758,Z2030,Z2833,Z3927⟩,⟨(R u93 Z1058 93),(R Z2299 u41 41),(R (R Z3180 u58 58) u64 64),Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4160,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u93 Z1532 93),(R u57 Z2497 57),Z3534⟩,⟨Z484,Z1865,(R u101 Z2736 101),Z3786⟩,⟨(R u96 Z800 96),(R (R Z2138 u41 41) u58 58),(R Z2881 u64 64),Z3955⟩,⟨Z1112,Z2343,(R Z3236 u64 64),(R Z4087 u107 107)⟩⟩,⟨⟨Z285,(R u96 Z1648 96),(R Z2593 u122 122),Z3641⟩,⟨Z612,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2771,Z3858⟩,⟨Z878,Z2223,Z2910,Z3975⟩,⟨Z1182,Z2370,(R u96 Z3303 96),Z4111⟩⟩,⟨⟨(R u7 Z336 7),Z1729,Z2655,Z3689⟩,⟨Z687,(R u101 Z1941 101),Z2797,Z3880⟩,⟨(R Z913 u84 84),Z2239,(R u28 Z3072 28),(R Z3995 u84 84)⟩,⟨(R u57 Z1245 57),Z2389,Z3331,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4148,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),Z2463,Z3509⟩,⟨Z455,(R (R (R Z1817 u67 67) u97 97) u107 107),Z2685,Z3760⟩,⟨Z773,Z2049,Z2841,Z3935⟩,⟨Z1087,(R u105 (R u101 Z2313 101) 105),Z3204,Z4023⟩⟩,⟨⟨⟨Z163,Z4164,Z163,Z163⟩,(R u93 Z1536 93),Z2544,Z3569⟩,⟨(R Z491 u73 73),Z1869,Z2755,Z3801⟩,⟨(R u96 Z804 96),(R (R Z2142 u41 41) u58 58),Z2888,Z3959⟩,⟨Z1126,Z2347,(R (R Z3262 u95 95) u123 123),Z4095⟩⟩,⟨⟨(R Z298 u69 69),(R u96 (R Z1656 u95 95) 96),(R Z2618 u19 19),Z3651⟩,⟨Z652,(R u37 Z1909 37),Z2781,Z3862⟩,⟨Z883,Z2227,(R u57 Z2922 57),Z3979⟩,⟨Z1195,Z2374,(R u96 Z3308 96),Z4115⟩⟩,⟨⟨(R u7 Z341 7),Z1737,Z2659,Z3696⟩,⟨Z702,(R u37 (R u7 Z1973 7) 37),Z2803,Z3884⟩,⟨(R u91 (R u83 Z961 83) 91),Z2261,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3999⟩,⟨(R u28 Z1302 28),Z2411,Z3339,(R Z4132 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4152,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1519,Z2479,Z3517⟩,⟨Z460,Z1829,(R Z2698 u84 84),Z3764⟩,⟨(R u96 Z787 96),Z2056,Z2856,Z3942⟩,⟨Z1099,Z2330,(R Z3208 u125 125),Z4027⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),(R u96 Z1540 96),(R Z2566 u58 58),Z3604⟩,⟨(R u28 Z558 28),(R u37 Z1880 37),Z2762,Z3827⟩,⟨(R u83 (R u65 Z849 65) 83),(R Z2169 u122 122),Z2898,Z3966⟩,⟨(R u7 Z1139 7),Z2359,(R u96 Z3294 96),Z4103⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u1 Z1672 1) 37),Z2647,Z3656⟩,⟨Z665,(R u37 Z1913 37),Z2788,Z3868⟩,⟨Z897,Z2231,(R (R u57 (R Z2929 u41 41) 57) u58 58),(R Z3987 u84 84)⟩,⟨(R u96 Z1210 96),Z2378,Z3317,Z4120⟩⟩,⟨⟨(R u71 Z363 71),Z1754,Z2663,Z3712⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z1999 71) 101),Z2808,(R Z3899 u84 84)⟩,⟨(R u28 Z987 28),Z2265,(R (R Z3104 u92 92) u122 122),Z4007⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z2435,Z3382,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4156,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 (R u93 Z1528 93) 96),Z2486,Z3525⟩,⟨Z480,Z1843,(R u37 Z2712 37),Z3780⟩,⟨Z795,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),Z2869,Z3951⟩,⟨Z1106,Z2336,(R Z3232 u64 64),Z4031⟩⟩,⟨⟨Z264,Z1545,(R (R Z2588 u113 113) u122 122),Z3620⟩,⟨(R u75 Z576 75),(R u101 Z1892 101),Z2767,Z3831⟩,⟨Z871,(R (R Z2193 u11 11) u41 41),Z2904,Z3971⟩,⟨(R u71 Z1165 71),Z2366,(R u96 Z3299 96),Z4107⟩⟩,⟨⟨(R u71 Z331 71),Z1724,Z2651,Z3665⟩,⟨Z679,(R u101 Z1936 101),Z2793,Z3876⟩,⟨Z909,Z2235,(R u57 Z3010 57),(R (R Z3991 u84 84) u107 107)⟩,⟨(R u96 Z1223 96),Z2382,Z3322,Z4124⟩⟩,⟨⟨Z386,(R Z1761 u97 97),Z2667,Z3718⟩,⟨(R u71 Z740 71),Z2023,Z2817,Z3918⟩,⟨Z1030,Z2269,(R u57 Z3116 57),Z4011⟩,⟨(R u28 Z1408 28),Z2444,Z3388,(R Z4140 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R Z4145 u107 107),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),(R Z2460 u64 64),Z3469⟩,⟨Z450,Z1788,Z2679,Z3756⟩,⟨Z762,Z2031,Z2834,Z3929⟩,⟨(R Z1072 u69 69),(R u101 Z2304 101),(R (R Z3181 u58 58) u64 64),Z4016⟩⟩,⟨⟨⟨Z141,Z4161,Z141,Z141⟩,(R u93 Z1533 93),(R u57 Z2499 57),Z3545⟩,⟨Z485,Z1866,(R u101 Z2742 101),Z3787⟩,⟨(R u96 Z801 96),(R Z2139 u41 41),Z2882,Z3956⟩,⟨Z1117,Z2344,(R (R Z3258 u123 123) u125 125),Z4089⟩⟩,⟨⟨Z287,(R u96 (R (R Z1653 u92 92) u95 95) 96),Z2594,Z3642⟩,⟨(R u93 Z628 93),Z1905,Z2772,Z3859⟩,⟨Z879,Z2224,Z2911,Z3976⟩,⟨Z1186,Z2371,Z3304,Z4112⟩⟩,⟨⟨(R u7 Z338 7),Z1732,Z2656,Z3690⟩,⟨Z697,Z1957,Z2798,Z3881⟩,⟨(R Z916 u84 84),Z2240,(R (R Z3073 u58 58) u64 64),(R Z3996 u84 84)⟩,⟨Z1288,Z2392,Z3333,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4149,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1500,Z2468,Z3510⟩,⟨Z456,Z1818,Z2687,Z3761⟩,⟨Z776,Z2051,Z2843,Z3939⟩,⟨Z1091,(R u101 Z2317 101),(R (R Z3205 u122 122) u125 125),Z4024⟩⟩,⟨⟨⟨Z178,Z4165,Z178,Z178⟩,(R u96 Z1537 96),(R Z2562 u58 58),Z3570⟩,⟨(R u91 (R u75 Z525 75) 91),Z1870,Z2757,Z3820⟩,⟨(R u1 Z817 1),(R u105 Z2144 105),Z2892,(R Z3960 u84 84)⟩,⟨Z1128,Z2348,(R (R (R Z3263 u95 95) u123 123) u125 125),Z4097⟩⟩,⟨⟨(R u7 Z306 7),(R u96 (R (R Z1657 u92 92) u95 95) 96),(R Z2619 u19 19),Z3652⟩,⟨Z657,(R u37 Z1910 37),Z2783,Z3863⟩,⟨Z884,Z2228,(R u57 Z2923 57),(R Z3980 u84 84)⟩,⟨Z1198,Z2375,(R u96 Z3309 96),(R Z4116 u107 107)⟩⟩,⟨⟨(R u7 Z342 7),Z1750,Z2660,Z3707⟩,⟨Z704,(R u37 (R u7 Z1974 7) 37),Z2804,Z3885⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),Z2262,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4003⟩,⟨Z1305,Z2418,Z3341,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4153,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1520,Z2482,Z3519⟩,⟨Z477,Z1831,(R Z2699 u84 84),Z3775⟩,⟨(R u96 Z790 96),Z2059,Z2859,Z3948⟩,⟨Z1102,Z2332,(R (R Z3209 u122 122) u125 125),Z4028⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u96 Z1541 96),(R Z2567 u58 58),Z3608⟩,⟨(R u28 Z560 28),(R u37 (R Z1888 u5 5) 37),Z2764,Z3828⟩,⟨Z864,Z2175,Z2899,Z3968⟩,⟨(R u7 Z1149 7),Z2361,Z3295,Z4104⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R u1 Z1678 1) 37),Z2648,Z3658⟩,⟨Z670,(R u101 Z1932 101),Z2790,Z3873⟩,⟨Z899,Z2232,(R u57 Z3000 57),(R Z3988 u84 84)⟩,⟨Z1212,Z2379,Z3318,Z4121⟩⟩,⟨⟨(R u71 Z366 71),Z1755,Z2664,Z3713⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z2000 71) 101),Z2811,Z3901⟩,⟨(R u28 Z988 28),Z2266,(R u57 Z3106 57),Z4008⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2436,Z3384,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4157,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 (R u93 Z1529 93) 96),Z2487,Z3528⟩,⟨Z481,Z1844,(R u37 Z2716 37),Z3782⟩,⟨(R u96 Z796 96),Z2117,Z2871,(R Z3952 u107 107)⟩,⟨Z1107,Z2340,(R Z3233 u64 64),Z4032⟩⟩,⟨⟨Z267,Z1546,(R (R Z2589 u113 113) u122 122),Z3632⟩,⟨(R u75 Z579 75),(R u101 Z1895 101),Z2768,Z3832⟩,⟨Z873,(R (R Z2194 u11 11) u41 41),Z2906,(R Z3972 u107 107)⟩,⟨(R u83 (R u71 Z1167 71) 83),Z2367,(R u96 Z3300 96),Z4108⟩⟩,⟨⟨(R u71 Z332 71),Z1726,Z2652,Z3666⟩,⟨Z680,(R u101 Z1937 101),Z2794,Z3877⟩,⟨Z910,Z2236,(R u57 Z3011 57),(R Z3992 u84 84)⟩,⟨Z1224,Z2383,Z3324,Z4125⟩⟩,⟨⟨Z440,(R Z1763 u97 97),Z2674,Z3719⟩,⟨(R u75 (R u71 Z742 71) 75),Z2025,Z2824,Z3921⟩,⟨(R (R Z1049 u5 5) u29 29),(R Z2270 u107 107),(R u57 Z3117 57),Z4012⟩,⟨(R u28 Z1409 28),(R Z2456 u64 64),Z3390,(R Z4141 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,(R Z4146 u107 107),Z35,Z35⟩,(R (R (R u93 Z1497 93) u95 95) u125 125),(R Z2461 u64 64),Z3470⟩,⟨Z452,Z1791,Z2681,Z3758⟩,⟨Z765,Z2033,Z2837,Z3931⟩,⟨Z1076,(R u105 (R u101 Z2307 101) 105),(R Z3183 u58 58),Z4020⟩⟩,⟨⟨⟨Z160,Z4162,Z160,Z160⟩,(R u93 Z1534 93),(R u57 Z2503 57),Z3566⟩,⟨Z486,Z1867,Z2753,Z3789⟩,⟨Z802,(R (R Z2140 u41 41) u58 58),(R Z2884 u64 64),Z3957⟩,⟨Z1123,Z2345,(R (R (R Z3259 u95 95) u123 123) u125 125),Z4091⟩⟩,⟨⟨Z290,(R u96 (R (R Z1654 u92 92) u95 95) 96),Z2615,Z3644⟩,⟨(R u93 Z635 93),(R u37 Z1906 37),Z2773,Z3860⟩,⟨Z880,Z2225,(R u57 Z2919 57),Z3977⟩,⟨Z1189,Z2372,(R u96 Z3305 96),Z4113⟩⟩,⟨⟨(R u7 Z339 7),Z1734,Z2657,Z3691⟩,⟨Z699,(R u37 (R u7 Z1962 7) 37),Z2799,Z3882⟩,⟨(R u91 (R u83 Z954 83) 91),Z2241,Z3095,(R Z3997 u84 84)⟩,⟨(R u28 Z1291 28),Z2394,Z3335,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4150,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1517,Z2475,Z3514⟩,⟨Z457,Z1819,Z2690,Z3762⟩,⟨(R Z779 u32 32),Z2054,Z2850,(R Z3940 u84 84)⟩,⟨Z1094,(R u105 (R u101 Z2320 101) 105),(R (R Z3206 u122 122) u125 125),Z4025⟩⟩,⟨⟨⟨Z182,Z4166,Z182,Z182⟩,(R u96 Z1538 96),(R Z2563 u58 58),Z3601⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),(R u37 Z1873 37),Z2758,Z3823⟩,⟨(R u83 (R u65 Z840 65) 83),(R u105 Z2145 105),Z2895,Z3961⟩,⟨Z1129,Z2356,Z3291,Z4099⟩⟩,⟨⟨(R u7 Z315 7),(R u96 (R Z1658 u92 92) 96),(R u83 Z2627 83),Z3653⟩,⟨Z663,(R u37 Z1911 37),Z2784,Z3864⟩,⟨Z885,Z2229,(R u57 Z2925 57),(R Z3981 u84 84)⟩,⟨Z1201,Z2376,(R u96 Z3310 96),(R Z4117 u107 107)⟩⟩,⟨⟨(R u7 Z343 7),Z1752,Z2661,Z3708⟩,⟨Z705,(R u101 (R u71 Z1988 71) 101),Z2806,Z3895⟩,⟨(R u28 Z981 28),Z2263,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4005⟩,⟨(R Z1313 u58 58),(R Z2430 u107 107),Z3353,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4154,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1521 u29 29) u32 32),Z2484,Z3521⟩,⟨Z478,Z1839,Z2700,Z3776⟩,⟨Z791,Z2061,Z2862,Z3949⟩,⟨Z1103,Z2333,Z3211,Z4029⟩⟩,⟨⟨Z247,(R u96 Z1542 96),Z2580,Z3610⟩,⟨(R Z568 u11 11),(R u101 Z1889 101),Z2765,Z3829⟩,⟨Z866,(R Z2191 u41 41),Z2901,Z3969⟩,⟨(R u71 Z1158 71),Z2362,Z3296,Z4105⟩⟩,⟨⟨(R u71 Z321 71),Z1712,Z2649,Z3661⟩,⟨Z671,(R u101 Z1933 101),Z2791,Z3874⟩,⟨Z907,Z2233,(R u57 Z3001 57),(R Z3989 u84 84)⟩,⟨(R u96 Z1217 96),Z2380,Z3319,Z4122⟩⟩,⟨⟨(R u71 Z367 71),Z1758,Z2665,Z3715⟩,⟨(R u71 Z733 71),Z2011,Z2813,Z3903⟩,⟨(R Z993 u19 19),Z2267,(R u57 Z3110 57),(R Z4009 u107 107)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z2437,Z3385,Z4138⟩⟩⟩,⟨⟨⟨⟨Z87,Z4158,Z87,Z87⟩,(R u96 (R u93 Z1530 93) 96),(R u57 Z2490 57),Z3530⟩,⟨Z482,Z1857,Z2722,Z3783⟩,⟨Z797,Z2132,Z2875,Z3953⟩,⟨Z1109,Z2341,(R Z3234 u64 64),Z4033⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R Z1574 u27 27) u29 29) u32 32),(R (R Z2591 u113 113) u122 122),Z3633⟩,⟨(R Z598 u92 92),(R u101 Z1896 101),Z2769,Z3833⟩,⟨Z875,(R Z2195 u11 11),Z2908,Z3973⟩,⟨(R u71 Z1171 71),Z2368,Z3301,Z4109⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1727,Z2653,Z3668⟩,⟨Z682,(R u101 Z1939 101),Z2795,Z3878⟩,⟨(R Z911 u84 84),Z2237,(R u57 Z3013 57),(R Z3993 u84 84)⟩,⟨(R u96 Z1228 96),Z2385,Z3327,Z4126⟩⟩,⟨⟨Z444,Z1765,Z2675,Z3721⟩,⟨(R u71 Z746 71),Z2028,Z2829,(R Z3923 u107 107)⟩,⟨(R u93 Z1051 93),(R Z2271 u107 107),Z3158,Z4013⟩,⟨(R u28 Z1410 28),Z2457,Z3432,(R Z4142 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444095 ok2444095)
