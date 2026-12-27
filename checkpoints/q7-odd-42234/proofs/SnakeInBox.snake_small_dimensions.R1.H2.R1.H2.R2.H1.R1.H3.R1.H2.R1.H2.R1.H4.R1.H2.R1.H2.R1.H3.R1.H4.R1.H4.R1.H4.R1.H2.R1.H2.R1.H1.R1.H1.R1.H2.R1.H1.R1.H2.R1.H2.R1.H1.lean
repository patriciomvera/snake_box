import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (lf 10994736874783114616866) (lf 125907840344261) (lf 135805189808295)) (node (node (lf 46732801155093) (lf 475141) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607917) (lf 14832738507) (lf 68726792429645)) (node (node (lf 14631026843) (lf 10201251864) (lf 14631026843) (lf 14631026843)) (lf 106115288719541) (lf 48384350666774) (lf 1974385)) (node (node (lf 55528894275619) (lf 128655746220096) (lf 55528894275619) (lf 55528894275619)) (lf 106115691372719) (lf 6376087639) (lf 141304358953199))) (node (node (node (lf 79791760605864921497911300) (lf 3309873) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686315) (lf 1646665) (lf 7047274537)) (node (node (lf 47832447000599) (lf 12885426183) (lf 47832447000599) (lf 47832447000599)) (lf 101716973740181) (lf 14027448523) (lf 132507057823917)) (node (node (lf 14832345237) (lf 125355600674856) (lf 14832345237) (lf 14832345237)) (lf 4228358203) (lf 48933972287513) (lf 141303419314353)) (node (node (lf 25841275035683) (lf 126458065109076) (lf 25841275035683) (lf 25841275035683)) (lf 292768064666533936) (lf 122610177917086) (lf 141304358904001))) (node (node (node (lf 112161730035856) (lf 3342663) (lf 112161730035856) (lf 112161730035856)) (lf 4228243495) (lf 128107668971721) (lf 128108608430249)) (node (node (lf 18143619768329) (lf 12215001142) (lf 18143619768329) (lf 18143619768329)) (lf 30790016876566) (lf 62127843418185) (lf 69826572574823)) (node (node (lf 14966595743) (lf 131953475846196) (lf 14966595743) (lf 14966595743)) (lf 95507501207548606221221916) (lf 122610245066955) (lf 16577781943)) (node (node (lf 127005875364007) (lf 138553095848026) (lf 127005875364007) (lf 127005875364007)) (lf 141300197695649) (lf 15772475619) (lf 3326217))) (node (node (node (lf 1187977) (lf 3342703) (lf 1187977) (lf 1187977)) (lf 62126769446959) (lf 14698537163) (lf 1071986469458690218)) (node (node (lf 7969714099905612644488) (lf 15436226662) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825655861) (lf 50583441154068) (lf 132507192090799)) (node (node (lf 87045020344130017658339344) (lf 13422362682) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244527) (lf 8389369941) (lf 68726725247036)) (node (node (lf 101716705222821) (lf 139654889193596) (lf 101716705222821) (lf 101716705222821)) (lf 1859787) (lf 1062977070778040484) (lf 3277077)))) (node (node (node (node (lf 73733) (lf 3326245) (lf 73733) (lf 73733)) (lf 15704883371) (lf 1630279) (lf 9076843046387410583718)) (node (node (lf 99516339658901) (lf 704517) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827497320592) (lf 15906513101) (lf 110016824868412175078228012)) (node (node (lf 6241394717) (lf 128653061865496) (lf 6241394717) (lf 6241394717)) (lf 106115288719513) (lf 48934106603593) (lf 62129722499121)) (node (node (lf 55528894341157) (lf 116561655005256) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117023) (lf 6376054863) (lf 141304358756543))) (node (node (node (lf 109962438246537) (lf 3211583) (lf 109962438246537) (lf 109962438246537)) (lf 11879686309) (lf 48933703852103) (lf 7047258185)) (node (node (lf 47832447049751) (lf 14630469639) (lf 47832447049751) (lf 47832447049751)) (lf 103916265447589) (lf 13893198023) (lf 139104127590573)) (node (node (lf 2214846491) (lf 138549740404776) (lf 2214846491) (lf 2214846491)) (lf 1548349) (lf 729113) (lf 9445818464107209818288)) (node (node (lf 56628003282983) (lf 139652204838996) (lf 56628003282983) (lf 56628003282983)) (lf 292766964886405152) (lf 6376104017) (lf 141304157569216))) (node (node (node (lf 1302673) (lf 3178833) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 8560262138234951729288) (lf 132506789159081)) (node (node (lf 3246879176145877778440) (lf 12886089792) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 100617327796375) (lf 114912858317001) (lf 69826572574767)) (node (node (lf 12819095703) (lf 105565330604086) (lf 12819095703) (lf 12819095703)) (lf 106115557138589) (lf 999920078253801626) (lf 1024091)) (node (node (lf 1384489) (lf 131956697071716) (lf 1384489) (lf 1384489)) (lf 9445602264933595545760) (lf 59930162274341) (lf 3260685))) (node (node (node (lf 1543675923) (lf 3195259) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 1053962173398221003) (lf 1941613)) (node (node (lf 7969822190145161560200) (lf 16107315312) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655849) (lf 121510599237781) (lf 140203907735727)) (node (node (lf 725166411895472272) (lf 15301640250) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738356211743) (lf 139103053766869) (lf 139104127525053)) (node (lf 128104447385737) (lf 55530505183301) (lf 1892455) (lf 3227927)))) (node (node (node (node (lf 73735) (lf 3309863) (lf 73735) (lf 73735)) (lf 3020251173) (lf 56630687948871) (lf 62129454243941)) (node (node (lf 98966516727957) (lf 15704342533) (lf 98966516727957) (lf 98966516727957)) (lf 12215287987) (lf 8707854109071898132676) (lf 132507057873069)) (node (node (lf 10805813403) (lf 98967321215016) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 729175) (lf 508967238012370992)) (node (node (lf 125905692598437) (lf 126457259802696) (lf 125905692598437) (lf 125905692598437)) (lf 1144019871287656622) (lf 8523603999) (lf 140203773386943))) (node (node (node (lf 630829) (lf 3178821) (lf 630829) (lf 630829)) (lf 15906218149) (lf 3837319128084159954952) (lf 7584161833)) (node (node (lf 100615985504407) (lf 16107044871) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163571348) (lf 16040714439) (lf 9298240007368015970476)) (node (node (lf 2080595991) (lf 105565196386356) (lf 2080595991) (lf 2080595991)) (lf 68723839311931) (lf 14564360344) (lf 2023635)) (node (node (lf 56628540137507) (lf 15704342614) (lf 56628540137507) (lf 56628540137507)) (lf 141300197744829) (lf 51683221241936) (lf 3219847))) (node (node (node (lf 1695903) (lf 3342685) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 1486237360290627659) (lf 1080992019110232232)) (node (node (lf 119307280507029) (lf 14228267092) (lf 119307280507029) (lf 119307280507029)) (lf 9076653869361651925158) (lf 1080978823360118928) (lf 69826438291535)) (node (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 6241869909) (lf 1040443)) (node (node (lf 3837174991453258285064) (lf 131956831289446) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1630405) (lf 486445941139210276) (lf 3211535))) (node (node (node (lf 1220629) (lf 3342715) (lf 1220629) (lf 1220629)) (lf 97318524526761) (lf 5436448837) (lf 62129722712109)) (node (node (lf 32437539397651) (lf 17046839422) (lf 32437539397651) (lf 32437539397651)) (lf 4362543157) (lf 8117540287063797563540) (lf 140203773485263)) (node (node (lf 2617548835) (lf 16912449594) (lf 2617548835) (lf 2617548835)) (lf 34638576148527) (lf 139103053717709) (lf 1153060608667254972)) (node (lf 8560081976655523119240) (lf 11953940561512800755716) (lf 57181517430822) (lf 3195163)))) (node (node (node (node (lf 1122313) (lf 3309867) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 15503794375) (lf 7584161895)) (node (node (lf 30238247673875) (lf 1187847) (lf 30238247673875) (lf 30238247673875)) (lf 32989107363860) (lf 7449747535) (lf 139104127639757)) (node (node (lf 10805813397) (lf 109962437656616) (lf 10805813397) (lf 10805813397)) (lf 833265998702641304) (lf 5973385289) (lf 141303419363561)) (node (node (lf 125355869667493) (lf 139651399532616) (lf 125355869667493) (lf 125355869667493)) (lf 35738356260913) (lf 69825364418591) (lf 1153061708313116862))) (node (node (node (lf 1679505) (lf 3342661) (lf 1679505) (lf 1679505)) (lf 3288719403) (lf 128106595147913) (lf 128108608659657)) (node (node (lf 1253401) (lf 11275477032) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 5436465229) (lf 62129856929895)) (node (node (lf 3468267126628559306774) (lf 119858847760436) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 35738221977645) (lf 423388948615217178) (lf 1728691)) (node (node (lf 88859811120685952352403462) (lf 125358956118106) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 141300197728441) (lf 50583441113120) (lf 3350935))) (node (node (node (lf 139273) (lf 3309933) (lf 139273) (lf 139273)) (lf 16040583343) (lf 129206509478091) (lf 131407546245323)) (node (node (lf 119307817394325) (lf 14630920282) (lf 119307817394325) (lf 119307817394325)) (lf 9076653868811560468630) (lf 1794259) (lf 110621361574202983892762670)) (node (node (lf 35736342732825) (lf 131953610063926) (lf 35736342732825) (lf 35736342732825)) (lf 1135012671898681500) (lf 51133398294605) (lf 13946306041454304903226)) (node (node (lf 92919941079177) (lf 138554169589866) (lf 92919941079177) (lf 92919941079177)) (lf 1663175) (lf 130307766132901) (lf 3326223))) (node (node (node (lf 46731190509587) (lf 10200743941) (lf 46731190509587) (lf 46731190509587)) (lf 132503030849705) (lf 7315497029) (lf 68727060930661)) (node (node (lf 10404369013426501156891) (lf 10201022488) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737953443865) (lf 990910679573102740) (lf 8855513644349823500462)) (node (node (lf 29139809902627) (lf 12885606464) (lf 29139809902627) (lf 29139809902627)) (lf 69823216672799) (lf 1135028616763703452) (lf 8523735103)) (node (lf 1400875) (lf 14295867589) (lf 135805324288199) (lf 3178785))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 286725) (lf 286725)) (lf 10994736881380318609451) (lf 125908377215173) (lf 9076870068535266394310)) (node (node (lf 46732801187861) (lf 12885426181) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607913) (lf 15906480331) (lf 68726792429613)) (node (node (lf 1286173) (lf 119856968712216) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 423386749323493398) (lf 62129856946257)) (node (node (lf 29140078370853) (lf 131954281152576) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372703) (lf 6376087631) (lf 141304358953183))) (node (node (node (lf 110512261243017) (lf 3326257) (lf 110512261243017) (lf 110512261243017)) (lf 11611234469) (lf 44535120453701) (lf 7584161893)) (node (node (lf 30238650327059) (lf 13422362631) (lf 30238650327059) (lf 30238650327059)) (lf 103915996995749) (lf 14027448519) (lf 139104396091597)) (node (node (lf 14832607389) (lf 126455112319016) (lf 14832607389) (lf 14832607389)) (lf 4094124075) (lf 5973385241) (lf 9445818464107210014928)) (node (node (lf 30239321546787) (lf 128657088397396) (lf 30239321546787) (lf 30239321546787)) (lf 292768064666533920) (lf 139652943790238) (lf 141304224686273))) (node (node (node (lf 647199) (lf 3162443) (lf 647199) (lf 647199)) (lf 7449468967) (lf 8560262142083443769540) (lf 132506789388489)) (node (node (lf 18143619751945) (lf 475153) (lf 18143619751945) (lf 18143619751945)) (lf 105015777091751) (lf 7583965261) (lf 62129856897103)) (node (node (lf 10671579287) (lf 138550545711156) (lf 10671579287) (lf 10671579287)) (lf 95509714830349899919622172) (lf 122610245001371) (lf 139654554501302)) (node (node (lf 100067236446375) (lf 139652607492186) (lf 100067236446375) (lf 100067236446375)) (lf 141300197630113) (lf 1892579) (lf 3178765))) (node (node (node (lf 1319057) (lf 3252619) (lf 1319057) (lf 1319057)) (lf 35737416605737) (lf 15772278987) (lf 1071986469458493610)) (node (node (lf 7969822190145161576596) (lf 15704342545) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558569) (lf 48384216432660) (lf 140203907735783)) (node (node (lf 106113677910173) (lf 14227767354) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244511) (lf 6241820701) (lf 141304224653533)) (node (lf 97318121808009) (lf 1017928978064261316) (lf 1044961022799544484) (lf 3326229)))) (node (node (node (node (lf 172037) (lf 3162407) (lf 172037) (lf 172037)) (lf 15704899755) (lf 47834058006599) (lf 9076870068535266164902)) (node (node (lf 117108525703317) (lf 14630469637) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827497287824) (lf 14832738501) (lf 132507057873125)) (node (node (lf 4093878293) (lf 131951596797976) (lf 4093878293) (lf 4093878293)) (lf 101717107875993) (lf 5973401685) (lf 508967238281003088)) (node (node (lf 88253503491431971867082756) (lf 13422477384) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551833775) (lf 8523604055) (lf 140204310388959))) (node (node (node (lf 368645) (lf 3277119) (lf 368645) (lf 368645)) (lf 12685025453) (lf 3837319128084159971396) (lf 7047258153)) (node (node (lf 84022336846697872777953286) (lf 15301640199) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103916265447573) (lf 14966972619) (lf 9298240007368016167116)) (node (node (lf 2214846487) (lf 139649252048936) (lf 2214846487) (lf 2214846487)) (lf 35738222026805) (lf 5973286937) (lf 9445818464106941382832)) (node (node (lf 56628540153895) (lf 14630469718) (lf 56628540153895) (lf 56628540153895)) (lf 106115691421881) (lf 6376103969) (lf 3162371))) (node (node (node (lf 1433745) (lf 3211601) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 8560262142083443769480) (lf 1080992019110461640)) (node (node (lf 3246879176145877762056) (lf 13422362641) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 105015642742935) (lf 132505178595529) (lf 69826438324327)) (node (node (lf 14966579351) (lf 109963377180726) (lf 14966579351) (lf 14966579351)) (lf 139101174472885) (lf 990912328639266970) (lf 1024059)) (node (node (lf 26940786663461) (lf 138553766936676) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595480224) (lf 59380608049220) (lf 3293453))) (node (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (lf 91880723694654925561987088) (lf 1679437) (lf 62129722712165)) (node (node (lf 1269787) (lf 16912449553) (lf 1269787) (lf 1269787)) (lf 3825655833) (lf 119311307415701) (lf 140203773485287)) (node (node (lf 864779649745649808) (lf 15435874362) (lf 864779649745649808) (lf 864779649745649808)) (lf 69823350956087) (lf 121510733455517) (lf 140754468831452)) (node (lf 128105521225897) (lf 55531042054213) (lf 61029808136231) (lf 3277079)))) (node (node (node (node (lf 188423) (lf 3162411) (lf 188423) (lf 188423)) (lf 3288703013) (lf 12027664488512367419398) (lf 7047274597)) (node (node (lf 116558702772373) (lf 16107044869) (lf 116558702772373) (lf 116558702772373)) (lf 1482805) (lf 1695823) (lf 139104127639781)) (node (node (lf 10537361557) (lf 100066832859176) (lf 10537361557) (lf 10537361557)) (lf 106115288604825) (lf 5973401625) (lf 508966138500743216)) (node (node (lf 125906229469349) (lf 128656283091016) (lf 125906229469349) (lf 125906229469349)) (lf 1144019871287656606) (lf 52232909938767) (lf 1153061708850118878))) (node (node (node (lf 9887797121271134814212) (lf 3195205) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 128106595147973) (lf 62129453998121)) (node (node (lf 10604445847) (lf 16912449543) (lf 10604445847) (lf 10604445847)) (lf 828761849185206420) (lf 16040845519) (lf 9298226494919463764140)) (node (node (lf 4228112407) (lf 109963242962996) (lf 4228112407) (lf 4228112407)) (lf 33539064504365) (lf 14564262040) (lf 2023603)) (node (node (lf 56628540203047) (lf 16107044950) (lf 56628540203047) (lf 56628540203047)) (lf 141300197744825) (lf 51683221241888) (lf 3227907))) (node (node (node (lf 1695919) (lf 3318163) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 1486246156383649867) (lf 1080992018976014504)) (node (node (lf 119307817394327) (lf 704529) (lf 119307817394327) (lf 119307817394327)) (lf 9076653869361651925142) (lf 1080978823360086160) (lf 69826438291503)) (node (node (lf 2214846493) (lf 125356540198966) (lf 2214846493) (lf 2214846493)) (lf 139100905971869) (lf 6241869901) (lf 876635)) (node (node (lf 3837174995301750308872) (lf 138553901154406) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1663173) (lf 128108474425541) (lf 3244303))) (node (node (node (lf 29138736029715) (lf 57349) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783085) (lf 6241787981) (lf 68726792478821)) (node (node (lf 32437673615379) (lf 92369177608216) (lf 32437673615379) (lf 32437673615379)) (lf 31339638497305) (lf 990910679573217428) (lf 140203773485231)) (node (node (lf 2885984291) (lf 17046683706) (lf 2885984291) (lf 2885984291)) (lf 34638576148511) (lf 139103053717661) (lf 139104060407996)) (node (lf 8560118005452542083208) (lf 13758963909) (lf 131407277777123) (lf 3244315)))) (node (node (node (node (lf 40134926082057) (lf 3178801) (lf 40134926082057) (lf 40134926082057)) (lf 7315234853) (lf 127007486189767) (lf 62129454243913)) (node (node (lf 47830433718291) (lf 12080021511) (lf 47830433718291) (lf 47830433718291)) (lf 30789882642452) (lf 6375989319) (lf 139104127639725)) (node (node (lf 12684894365) (lf 116559507521576) (lf 12684894365) (lf 12684894365)) (lf 864792845495894168) (lf 729173) (lf 141303419347177)) (node (node (lf 125356406538405) (lf 14227783764) (lf 125356406538405) (lf 125356406538405)) (lf 35738356260897) (lf 140202699612367) (lf 1148553160883421374))) (node (node (node (lf 1417373) (lf 3162439) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 128107132035269) (lf 128108608659625)) (node (node (lf 18143619768341) (lf 12080021521) (lf 18143619768341) (lf 18143619768341)) (lf 34638307581975) (lf 5436465225) (lf 69826572574827)) (node (node (lf 10805829787) (lf 125356405981236) (lf 10805829787) (lf 10805829787)) (lf 35738221977629) (lf 122610379350227) (lf 135255098540210)) (node (node (lf 100617059377319) (lf 126458467762266) (lf 100617059377319) (lf 100617059377319)) (lf 106115557105825) (lf 15504023779) (lf 3178761))) (node (node (node (lf 270353) (lf 3342701) (lf 270353) (lf 270353)) (lf 8781505959783715651750) (lf 14698520779) (lf 130307900137643)) (node (node (lf 101715094446217) (lf 15301640209) (lf 101715094446217) (lf 101715094446217)) (lf 1515577) (lf 1744981) (lf 132507192090855)) (node (node (lf 2214830105) (lf 138550679928886) (lf 2214830105) (lf 2214830105)) (lf 1135011022027194524) (lf 68725718605909) (lf 2072701)) (node (node (lf 128104447402149) (lf 139653681234026) (lf 128104447402149) (lf 128104447402149)) (lf 1728711) (lf 128108474179749) (lf 3178773))) (node (node (node (lf 46732801122323) (lf 11274616837) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607919) (lf 7315628109) (lf 62129722662989)) (node (node (lf 120407194837147) (lf 105563317338136) (lf 120407194837147) (lf 120407194837147)) (lf 4362543145) (lf 52232641372183) (lf 9372026984762365821102)) (node (node (lf 55528088969251) (lf 119859653066816) (lf 55528088969251) (lf 55528088969251)) (lf 96111964126363120197550110) (lf 1135028616763637916) (lf 8523604031)) (node (lf 25841543503907) (lf 15369609413) (lf 135805324288167) (lf 3211553))))) (node (node (node (node (node (lf 286739) (lf 3227941) (lf 286739) (lf 286739)) (lf 129204361732267) (lf 125908377247941) (lf 9076870068535266394278)) (node (node (lf 83417800140907063963435012) (lf 13422362629) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7084346957107568115856) (lf 14027432133) (lf 110016382146554406048989228)) (node (node (lf 2214830101) (lf 125354526933016) (lf 2214830101) (lf 2214830101)) (lf 101717107974297) (lf 1777753) (lf 62129856946225)) (node (node (lf 55528357437477) (lf 138551351017536) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117047) (lf 8523604059) (lf 141304358887647))) (node (node (node (lf 92369178460297) (lf 3277117) (lf 92369178460297) (lf 92369178460297)) (lf 12684992683) (lf 48933166964805) (lf 62129454227529)) (node (node (lf 47830836371475) (lf 14227767303) (lf 47830836371475) (lf 47830836371475)) (lf 103915996995733) (lf 14966989007) (lf 139104396091565)) (node (node (lf 8117414157133615939732) (lf 128654135607336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341803) (lf 729161) (lf 9445818464107210014896)) (node (node (lf 56627600613411) (lf 131955623329876) (lf 56627600613411) (lf 56627600613411)) (lf 292768064666468384) (lf 1144036915530023070) (lf 141304291885296))) (node (node (node (lf 647215) (lf 3195211) (lf 647215) (lf 647215)) (lf 7449600047) (lf 7969930299079227113608) (lf 132506789388457)) (node (node (lf 3246879176145877778452) (lf 1187898) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 105015777091735) (lf 7583965257) (lf 62129856897071)) (node (node (lf 12819095707) (lf 139650057355316) (lf 12819095707) (lf 12819095707)) (lf 95509714816837451367415836) (lf 999920078253867210) (lf 1040509)) (node (node (lf 126455515512999) (lf 126459138850916) (lf 126455515512999) (lf 126455515512999)) (lf 7121298999747529801888) (lf 1925347) (lf 3195149))) (node (node (node (lf 1450129) (lf 3162491) (lf 1450129) (lf 1450129)) (lf 62125695672361) (lf 129207314800843) (lf 1062978719843958954)) (node (node (lf 7969822186296669536392) (lf 15704662122) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558553) (lf 414379549934518292) (lf 132507192058031)) (node (node (lf 106113677910169) (lf 704570) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956091) (lf 105181121517887267174711324) (lf 141304224653501)) (node (lf 128104984289445) (lf 1613893) (lf 1062975421309026468) (lf 3162391)))) (node (node (node (node (lf 303109) (lf 3211559) (lf 303109) (lf 303109)) (lf 1417261) (lf 56630151028807) (lf 9076870067985174806694)) (node (node (lf 117110136316053) (lf 15301640197) (lf 117110136316053) (lf 117110136316053)) (lf 8855301943827363070096) (lf 15906480325) (lf 139104396091627)) (node (node (lf 6241361941) (lf 138548666662936) (lf 6241361941) (lf 6241361941)) (lf 106115288703145) (lf 48934106603545) (lf 508967238281003056)) (node (node (lf 88255274378863047984037892) (lf 119860189937736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551833759) (lf 6376054815) (lf 140204310388927))) (node (node (node (lf 368669) (lf 3309887) (lf 368669) (lf 368669)) (lf 15906250925) (lf 3837319124235667931144) (lf 57731139051561)) (node (node (lf 84023517438318590189256710) (lf 15435874311) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103915996881045) (lf 16040714443) (lf 9298240007368016167084)) (node (node (lf 4228128799) (lf 100067638165556) (lf 4228128799) (lf 4228128799)) (lf 35738222026797) (lf 119311307448473) (lf 9445818463007429755056)) (node (node (lf 30239724199971) (lf 15301640278) (lf 30239724199971) (lf 30239724199971)) (lf 106115691421873) (lf 6376005665) (lf 3187075))) (node (node (node (lf 1695889) (lf 3342673) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 8560262142083443753096) (lf 1080992019110461608)) (node (node (lf 88520954929301) (lf 13422960712) (lf 88520954929301) (lf 88520954929301)) (lf 135801968320663) (lf 132505178579145) (lf 61030076833871)) (node (node (lf 14966841503) (lf 116560447045686) (lf 14966841503) (lf 14966841503)) (lf 139101174472877) (lf 999919527894007962) (lf 1040491)) (node (node (lf 26940786647049) (lf 139653278580836) (lf 26940786647049) (lf 26940786647049)) (lf 9445602264933327044768) (lf 59380608049188) (lf 3326221))) (node (node (node (lf 1812127763) (lf 3277179) (lf 1812127763) (lf 1812127763)) (lf 91882494582086001678942224) (lf 5436448843) (lf 68727060930667)) (node (node (lf 17044376608787) (lf 16912621692) (lf 17044376608787) (lf 17044376608787)) (lf 35737953542185) (lf 121510330671253) (lf 131407411994831)) (node (node (lf 864779649745617040) (lf 15704342586) (lf 864779649745617040) (lf 864779649745617040)) (lf 69823350956079) (lf 139103053766861) (lf 140754468831420)) (node (lf 6789194545579406164104) (lf 55531042086981) (lf 60480119693382) (lf 3326231)))) (node (node (node (node (lf 319495) (lf 3195179) (lf 319495) (lf 319495)) (lf 4094042157) (lf 12027736546106405347334) (lf 57731273498697)) (node (node (lf 116560313417877) (lf 16912449541) (lf 116560313417877) (lf 116560313417877)) (lf 33538661720085) (lf 5436465223) (lf 130307900350669)) (node (node (lf 12684861595) (lf 11274764328) (lf 12684861595) (lf 12684861595)) (lf 864792845495992488) (lf 5973401673) (lf 132507192107241)) (node (node (lf 125906229502117) (lf 131954818023496) (lf 125906229502117) (lf 125906229502117)) (lf 1144019320927797406) (lf 52232909938719) (lf 1153061708850118846))) (node (node (node (lf 1286289) (lf 3227973) (lf 1286289) (lf 1286289)) (lf 8707709976289488486564) (lf 128107132035271) (lf 7047028777)) (node (node (lf 12215058583) (lf 17046683655) (lf 12215058583) (lf 12215058583)) (lf 846776247694688404) (lf 8781650092566125297862) (lf 9298240007367613317292)) (node (node (lf 6375596055) (lf 116560312827956) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 1794139) (lf 1859795)) (node (node (lf 88858040197222780681601030) (lf 16912449622) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197744817) (lf 51683221176352) (lf 3260675))) (node (node (node (lf 113261375897744) (lf 3178861) (lf 113261375897744) (lf 113261375897744)) (lf 12819226791) (lf 13893214411) (lf 1925227)) (node (node (lf 88520954912905) (lf 1187926) (lf 88520954912905) (lf 88520954912905)) (lf 9076626847213796245654) (lf 14698586323) (lf 110620845065368920025317422)) (node (node (lf 2214846489) (lf 126456051843126) (lf 2214846489) (lf 2214846489)) (lf 864795044384964764) (lf 8389369947) (lf 876603)) (node (node (lf 97318121824421) (lf 139653412798566) (lf 97318121824421) (lf 97318121824421)) (lf 1728709) (lf 128108474425509) (lf 3260687))) (node (node (node (lf 46730922074131) (lf 139269) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849709) (lf 7315529805) (lf 59930565189709)) (node (node (lf 10404224882845128286226) (lf 98966247473176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825639465) (lf 972894631594852500) (lf 140203773452495)) (node (node (lf 23092294615075) (lf 109964048269376) (lf 23092294615075) (lf 23092294615075)) (lf 69823216705591) (lf 1135028616763703500) (lf 2089087)) (node (lf 8560118009301034123400) (lf 14295834821) (lf 131407277777095) (lf 3277083)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3211569) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315365933) (lf 15503843527) (lf 62129454243881)) (node (node (lf 30238650343447) (lf 12214255623) (lf 30238650343447) (lf 30238650343447)) (lf 270246767524872212) (lf 7449731143) (lf 139104396091621)) (node (node (lf 14832378013) (lf 11274993704) (lf 14832378013) (lf 14832378013)) (lf 864792845361676440) (lf 5973385241) (lf 132507057856689)) (node (node (lf 125356406571173) (lf 119860995244116) (lf 125356406571173) (lf 125356406571173)) (lf 35738356162593) (lf 140202699612319) (lf 141304359002353))) (node (node (node (lf 1679517) (lf 3211591) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 128107668906181) (lf 132506789404873)) (node (node (lf 13745439023113) (lf 12080783412) (lf 13745439023113) (lf 13745439023113)) (lf 34088619008038) (lf 7583965263) (lf 62129856929871)) (node (node (lf 10805829783) (lf 126455917625396) (lf 10805829783) (lf 10805829783)) (lf 68723839311925) (lf 122610379350219) (lf 17114783975)) (node (node (lf 127005338443943) (lf 128657491050586) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728433) (lf 15772459235) (lf 3211529))) (node (node (node (lf 401425) (lf 3211631) (lf 401425) (lf 401425)) (lf 1450033) (lf 15772262603) (lf 131407411765419)) (node (node (lf 119309428007061) (lf 15302008932) (lf 119309428007061) (lf 119309428007061)) (lf 35737953558581) (lf 51132995510293) (lf 140203907735787)) (node (node (lf 4362346525) (lf 139650191573046) (lf 4362346525) (lf 4362346525)) (lf 1564735) (lf 51133398294557) (lf 8389501021)) (node (node (lf 101716705222823) (lf 138554572243056) (lf 101716705222823) (lf 101716705222823)) (lf 1859783) (lf 130307497435301) (lf 3195157))) (node (node (node (lf 29139004497941) (lf 12080021509) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 14027432139) (lf 62129722662957)) (node (node (lf 10604478619) (lf 109961363914776) (lf 10604478619) (lf 10604478619)) (lf 4362543129) (lf 51682952798278) (lf 9372026984762097385646)) (node (node (lf 29140078338083) (lf 125357211287616) (lf 29140078338083) (lf 29140078338083)) (lf 96114251527134608856825886) (lf 1135028616360984732) (lf 69826438225983)) (node (lf 58827831877675) (lf 15369674949) (lf 128108608413863) (lf 3244321))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3309861) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 11678351531) (lf 1026937276964864197) (lf 8781695141208057757862)) (node (node (lf 83418980732527781374738436) (lf 14227767301) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8855234388183685070992) (lf 14832771277) (lf 110016824881924623630434348)) (node (node (lf 4093911069) (lf 126454038577176) (lf 4093911069) (lf 4093911069)) (lf 106115288719529) (lf 5973401685) (lf 62129856716849)) (node (node (lf 55528894308389) (lf 139650862661696) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117039) (lf 6376087583) (lf 141304358887615))) (node (node (node (lf 109961364504713) (lf 3309885) (lf 109961364504713) (lf 109961364504713)) (lf 15906218155) (lf 40136939708425) (lf 62129454227497)) (node (node (lf 47832446984211) (lf 704519) (lf 47832446984211) (lf 47832446984211)) (lf 99517816152213) (lf 16040730831) (lf 139104127590605)) (node (node (lf 1302559) (lf 131952670539816) (lf 1302559) (lf 1302559)) (lf 279256166205571098) (lf 5973286937) (lf 8892402629997261095088)) (node (node (lf 30239724216359) (lf 138552693194836) (lf 30239724216359) (lf 30239724216359)) (lf 292768064398032928) (lf 139652943691934) (lf 141304291786944))) (node (node (node (lf 9961593105864873607174) (lf 3342667) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 8560226109437932765320) (lf 128108474212521)) (node (node (lf 3246879172297385738248) (lf 12885426193) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 105015642841255) (lf 101553901283135817486237712) (lf 69826572574799)) (node (node (lf 14966579355) (lf 12214288438) (lf 14966579355) (lf 14966579355)) (lf 106115557138605) (lf 999920078253867162) (lf 1024107)) (node (node (lf 126456052433063) (lf 128658162139236) (lf 126456052433063) (lf 126456052433063)) (lf 9445602264933595545776) (lf 1876069) (lf 3244301))) (node (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (lf 62126769446957) (lf 15772377291) (lf 1071985919098699946)) (node (node (lf 7969822190145161576584) (lf 16107044881) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4362543159) (lf 121510599237829) (lf 140203907735759)) (node (node (lf 106113677893785) (lf 14630469690) (lf 106113677893785) (lf 106113677893785)) (lf 35738356211759) (lf 121510733455565) (lf 141304224522429)) (node (lf 128105521160357) (lf 46734412161093) (lf 1062977070777794724) (lf 3211543)))) (node (node (node (node (lf 565253) (lf 3227943) (lf 565253) (lf 565253)) (lf 3288703019) (lf 56630687899719) (lf 1908841)) (node (node (lf 117110136348821) (lf 15435874309) (lf 117110136348821) (lf 117110136348821)) (lf 12282405043) (lf 15906611405) (lf 132507057873101)) (node (node (lf 6241624093) (lf 139648178307096) (lf 6241624093) (lf 6241624093)) (lf 106115288703129) (lf 5973401673) (lf 508967238280806448)) (node (node (lf 99517413531813) (lf 125357748158536) (lf 99517413531813) (lf 99517413531813)) (lf 864796144030826654) (lf 8523604047) (lf 140204310257855))) (node (node (node (lf 630813) (lf 3350935) (lf 630813) (lf 630813)) (lf 12684992677) (lf 3837319128084159971336) (lf 7584161865)) (node (node (lf 84023517546408279781031942) (lf 15704342535) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846777897163571364) (lf 14966972615) (lf 8855504637150434525356)) (node (node (lf 6375612447) (lf 12080070708) (lf 6375612447) (lf 6375612447)) (lf 35738222026781) (lf 14564360392) (lf 2023651)) (node (node (lf 56628003266595) (lf 15435874390) (lf 56628003266595) (lf 56628003266595)) (lf 106115691421857) (lf 6241787937) (lf 3195139))) (node (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 1663051) (lf 1049465172316979368)) (node (node (lf 84122774184073) (lf 14227767313) (lf 84122774184073) (lf 84122774184073)) (lf 7010591510958326464662) (lf 941365585509941392) (lf 61030076833839)) (node (node (lf 8191210140627843104918) (lf 12214517814) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472861) (lf 1810525) (lf 1040475)) (node (node (lf 3837174995301750325284) (lf 128658296356966) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9445602263833815416992) (lf 57181383196708) (lf 3162383))) (node (node (node (lf 14295127719955) (lf 3309947) (lf 14295127719955) (lf 14295127719955)) (lf 91882494649641645491191824) (lf 5167996997) (lf 62129722712141)) (node (node (lf 32437673631771) (lf 17046683665) (lf 32437673631771) (lf 32437673631771)) (lf 35737953542169) (lf 990910679573217476) (lf 131407411994799)) (node (node (lf 864779649611399312) (lf 16107044922) (lf 864779649611399312) (lf 864779649611399312)) (lf 69823350956063) (lf 139103053766813) (lf 140754468700348)) (node (lf 8560118009301034123428) (lf 11953868503918762827780) (lf 60480119693350) (lf 3162395)))) (node (node (node (node (lf 581639) (lf 3244331) (lf 581639) (lf 581639)) (lf 7315267629) (lf 13893181639) (lf 57731273498665)) (node (node (lf 1237015) (lf 17046683653) (lf 1237015) (lf 1237015)) (lf 32989107363876) (lf 6376005711) (lf 130307900350637)) (node (node (lf 14832345243) (lf 105564391079976) (lf 14832345243) (lf 14832345243)) (lf 864792845495992472) (lf 5973401625) (lf 141303419363565)) (node (node (lf 98967590600869) (lf 138551887888456) (lf 98967590600869) (lf 98967590600869)) (lf 1581121) (lf 69825364418639) (lf 1153061708849987774))) (node (node (node (lf 1417361) (lf 3293509) (lf 1417361) (lf 1417361)) (lf 1433647) (lf 128107668906183) (lf 132506789404901)) (node (node (lf 12215107735) (lf 10201735192) (lf 12215107735) (lf 12215107735)) (lf 846777897163456660) (lf 1712209) (lf 1957999)) (node (node (lf 6375858207) (lf 12080300084) (lf 6375858207) (lf 6375858207)) (lf 68723570860085) (lf 6376104027) (lf 1859763)) (node (node (lf 88859811084653856798556166) (lf 17046683734) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197744801) (lf 51682952740896) (lf 3326211))) (node (node (node (lf 1187857) (lf 3195245) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 120410416455883) (lf 495455339819909162)) (node (node (lf 101715631349909) (lf 14630469649) (lf 101715631349909) (lf 101715631349909)) (lf 9076653869361651826838) (lf 1745107) (lf 110621361578709332567638062)) (node (node (lf 4362346527) (lf 128655075131446) (lf 4362346527) (lf 4362346527)) (lf 1135012671898681516) (lf 6241869853) (lf 745531)) (node (node (lf 101716168335525) (lf 131957099724906) (lf 101716168335525) (lf 101716168335525)) (lf 1859781) (lf 130307766132933) (lf 3293455))) (node (node (node (lf 29139004465171) (lf 1187845) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783081) (lf 6241755205) (lf 59930565189677)) (node (node (lf 10404368998033204142098) (lf 100065759117336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825639449) (lf 990909030104334484) (lf 140203773452463)) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (lf 69823216672815) (lf 995415378645057692) (lf 8523735135)) (node (lf 8560118009301034107016) (lf 15369576645) (lf 131407277777063) (lf 3326235)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3260721) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3984766962290204688420) (lf 126457663258823) (lf 7047274569)) (node (node (lf 47830836387863) (lf 475143) (lf 47830836387863) (lf 47830836387863)) (lf 101716973740197) (lf 7449862223) (lf 132507057823949)) (node (node (lf 12684861589) (lf 119858042454056) (lf 12684861589) (lf 12684861589)) (lf 34638710399003) (lf 5973385289) (lf 141303419314385)) (node (node (lf 1368103) (lf 125358553464916) (lf 1368103) (lf 1368103)) (lf 35738221944865) (lf 139652943790286) (lf 141304359002305))) (node (node (node (lf 1679533) (lf 3227975) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 128106595131529) (lf 132506789404841)) (node (node (lf 31337759301653) (lf 12214255633) (lf 31337759301653) (lf 31337759301653)) (lf 34088619008022) (lf 5436448841) (lf 62129856929839)) (node (node (lf 12819112095) (lf 128654940913716) (lf 12819112095) (lf 12819112095)) (lf 68723839311917) (lf 121510733439179) (lf 17114783927)) (node (node (lf 127005875314855) (lf 131956025983066) (lf 127005875314855) (lf 127005875314855)) (lf 141300197728417) (lf 1876195) (lf 3227913))) (node (node (node (lf 663569) (lf 3285391) (lf 663569) (lf 663569)) (lf 62125695688745) (lf 129207314784459) (lf 1071986469458690250)) (node (node (lf 6789122479188201341064) (lf 15435874321) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772813337) (lf 50583441154116) (lf 132507192090831)) (node (node (lf 4362346521) (lf 12885426234) (lf 4362346521) (lf 4362346521)) (lf 35738356244535) (lf 6241820749) (lf 8389500989)) (node (node (lf 128105521160359) (lf 139654083887216) (lf 128105521160359) (lf 128105521160359)) (lf 1728715) (lf 1062977070778040516) (lf 3227925))) (node (node (node (lf 46731190542357) (lf 12214255621) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833321) (lf 13758980293) (lf 68727060930605)) (node (node (lf 14631010459) (lf 116558433779736) (lf 14631010459) (lf 14631010459)) (lf 3825541145) (lf 51682952798230) (lf 9372022478413690945710)) (node (node (lf 55528357404707) (lf 126456722931776) (lf 55528357404707) (lf 55528357404707)) (lf 96114251522628260181950494) (lf 1826911) (lf 69826371108926)) (node (lf 32438747488291) (lf 117111747322053) (lf 131407143297191) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2be44468887080614b40468ae495ef224c31e8aeb15eb1b8c55b49fb812e2bdc16d8af510fa0bc444182e110fe22044fd88851112145457f4af7952e2bd644489fb110a2be44438515001e0034538888f0fb2224c31f8af5111a18a42e74af58b76064c1fe85e293f728ec43c8b0313f52ad614183c695530fdc2f149fb91122b844fd8af7147621e401183f508922bd443e8889150e2c144fd8511147621e4011809701ce2c1c441815115522a0c2db888d096e29f24fdca3b10f2008c30789fb07ea11224fdcaf510fa2c2c170887f147621e40118097160a039c583888302ca183c20c888f0c322ad444984a3050627ec0fa4b0b95ea2a5a584c87f05c22a2a583c2f115152c16006800b05b60a6a57aca3b10f22bd4581c5050a5a2b7a580c6690ba2223257ac889147621e41888023012e03940468ae195f2221a559c27d03ed2aa62bf887702ca162c44b879314c21e5a543ca87110e2a3e57e8a9c950f2a3c16d8a3b10f2025c5598afd151e0b6c51d8879012e2224570852d110a2aa443e82f105c229c4441887f111e06fc5438880955328ec43c8ae10a5a22144448afd012e2bd443f8a8914e22aa257aca8f05ce220c51d887915c214b44428afd0fb2224c3d08ab695c3222457e8a8f05b6025c570887d05e20b84441887f11022bd44428aff94e2223c0df8a8785ae0e145434af5951e2b8443e82e110fe0bc444182db147621e404b802301ce05941db82d305ae1cdc39c89fb07ea105c22284a107c52b8616d8a3b10f2025c43b808d09ae038c27a84f3023a122c020818f056e0acc1df828f11060b9c43f4ab390f60ba417a82fb10fe21f4441828f153202341d882b0951f00340058ab3151d2ad63078613089a100c4464ab3947621e4007800b15c2141427188870a5a221455a87d91566225a570ca3b10f2025c43b800f00162bf42718887011a222455a889715c20394071815115ea2bfc442802914e2135c44784f30a9e122c08e80410fb216e40c78893096e0adc371827f046618fc3934aff947621e42018023111a21ec3158a8295c32b84559c8930f3a2aca57ec51111112b8651d8879061e0c444418ae110f52bee307800d00120c14187831110fe220c43d81d303a209a40d588930c6e223a57cc50b15392bde3238a8495eb054427a84f909aa153c4458af38b0216ca578c19f057929c600780090c3e29c2577c22f00812bae007800d15d62234576c62b0b9d2bae2dd8ae98832180a573c62b111a100c572c4d709e92b8600680090c622b82571c6690e1d2b8613481d295ab05440734a3b9112028443f8ad505fa28ec4414ad59112028443f8529012e2ad444b873f001600245708ad5110520ae3ea885f10552b861c28a99152d2b7e54e888695bb1dbc194829c95b718645064ad98b7a1cea56bc5690ee52ab61868aac95270c345494ad582be032a3ecc00f001218bc56747b9808e1ee43ec4ad3874e1c1c2db4ad1898a16da567c4c508611a7e34f8040959b0bac0654acb8b1e1dfa564c4030bbd2aee3518aba958f1cfc1c28a98958b1b042f64ac3837e1812560c6f50f252afe12a8054957b10242f64abb8d4a010255cc3ff09dd1fbe43387ee8fe321ac3f84a3b94760e1455bc897156b1d444404a3b94762ace44a874b110128ee43b88810ea21d543ab88971122222c39f879f0f2a1e5c3798a3a956311541f14aaf86961dba556c28307992aae15685e4955306fc4474aa78c3217ba552c3f909dd2a8e354804095431b8c3ca4a9f8ae21daa54ec00f0016138a54dc28f0e752a66147830105a52a5e545887c952b184c5414a9385060f3a548c4670a992a3e14d887c951b0d340204a8b801a002c14d4a89851e0c0c16a4a878ea2225a542c88d1507003c00685ce950310342f6480f90c6203a53fc79f0ed529f6201844c94f71a4c3b64a79882213f424f85ec94ef102427e4a758fa629ce431883e94e3103c2164a6f8b26104427e4a6d8dc61caa534c00f001229a2535c34b079d29a6216849508610cde19b829694cf122c0204a6587d6173a52dc48114b529862588a6094c71bdc258805494c3096402a4a5f895a297626c854494b7120c3b54a5989b2151a52bc45b0a89295626f840907ca0f8a529c6e70f3a1e4a528c0a9149f029c5014a4d8cd6292e35c870a949301c42704a4782ee0a5a522c1770bc9290e038829a9483028415f4a3f83560af251ec48f0cbd1e063b687810e7528ee2ce859b00a928e639e85c10e7528de3ca8a358e5e197a519c5c50cbd28c63d78006945f171439d4a2d80f6138250ac00703122852515c56d008128a633086670466120c0204a278fa228960198a238f621f12510c6b90bdd287e3d58006943b17142338664943717143334a198106285e0038a1580661eac509c8670f85284631185cc941f1f3c4338848941b103c2f64a0b8d361a640204a0988ca166c2a24a078e6e1ccc4fb4a05882e11841f14a03836206cc500c007008e1ebc43587d093ff1f4402349fd87ae0f4c32f49fb837601540308063116e27e618580e693ef06fc30449f587fa13d24f9c08d09e927c64a482fb122527be4d08619134927b628289e509de100c4f5c5110a4a262a4f4c9e912920bc449649e985c20b9c49849e793ce271430c89c893cf184c31189d093cb146c288899a93c7044c07e80490081) (ReplayFast.packedGroup 6 0x2ee44784b9796062e5c46c4c0d85221cea5d9c06700ca1adc36587290d1a239237fc06700ca012c0268bb30dfe1cb25d1c50f17452e5e3ce8b969817160428884fc94fb019c0308a7c981329dc2224c078a1e30162078c03898a10aa600c51f09bd2ffe2c08bc49487290c27a4bfd8b76064c31d85e297f718ec2ef4bf9857e294415e4bf785b62bfc535ca6b11791f4e3e9804697eb103c2804bef8c3e28325efc071012e037a581cbdf11b115ee28288d914aa00d401c854f0aee15ec5f7852d11aa23342c0874f11e22f1427e88e9081e1e7458188e117e71cf43c94b038dc62c0a5f8c69d16c12e3e03380650c1e2e3a5f7c74f11e222dc2828a550a9e23545f5c58116fa16cc460815f0e7e2faa5f6c097057e23025f5cbe9119129b6307861f0c5e238453688e897d31e7c4394be780ca018c1ae835f079a23225f2c58109fd2f8e26285b897c311144664bdf8e9223b25eec3f50c952f6e1f284de97b3025c15f4bd7957a0f8a5eac4670cbd2f4e0bb85cc96b72d6c15f4bcf979e22e25e4cbc901c12f461ad83c4979f2b9c470478b8f16197a52aca5517192f363a588c494ab295402680490ad216825e5c8ed0e8a23c25e4c4ed08892be603280630f3e2be25e3c6b90bd92f1626285250b612f0e334876c96eb10245ba4bc186ba1c3435b8794977f14a45c44bbd862a023418d4bbb830e17325dccb7b0ea623925dbc3e508892ed60c385ce9767019c032872b0ec61c9a5d8c75111892ebe02580370b8a2eb61038666975719a42e54a7594ea011a5d4c51d17112e9e040829a974b06ac2f74ba3898a16c25d0c187052d1bfe34686fe95fb148c57e4b9f8b82197a5cbc74f11e129ae032806305b60b9c53588c8970b1d144764a55970a234446a804d0092168429e8b970e5e29525cec1050b652e5e024804d0b4214f446888d5170a2e5c39b8a558a0e15fc2a78a5509f92e6e0d885ee972f2e145cb4b998b861cea5cbcb930e752e561ee83d7088d2e4e2e28b0c97230a3c2dd873a971f1cac39686e30d3a238430988dc971b23145c5c74b11d92e260af85b2970f10242224b85807200d429d857697070cac462450d8a1a2bf25c0c50b09fd2dfe04b84fe96fb028427f4b7b80ce019436e868d0e512de6134870c96ef0fac26f4b758d6e17b25b9c409088d2dc633585cc96df1adc3c94b6d8c5229925b5c3290ee52da60aa85b696cf15442704b658a9e13825b1cb1311e12d863ce876c96bf1e743b54b5d8ac213825adc0a1116d2d66262870a96af13143894b5586ea23125a9c6cb0bdd2d4618083ce969f0fa42e54b4d81422cfa5a5c06300c2012404682b301be0a3c05b4b498ac613825a3c3e509ed2d163348772968706ac2f84b4180e2138a59fc35f057d19d633a83ed0b952cf61f584e29677024c15b4b3986520aba59bc66b1463188c2e5415982b201f406247af86760a6209cc007101a21ac3d740ed82ba029c076858d06d204e23d8c7b114612cd60ae8a27944e011a599c2130e25284e0198a1310152cc60338065007200dc3718a6d0d661c9a597c21904260ea2596c369165702a415f4b2982ae0da41d34aff80ca018c17882e115fe2322593c07d05312c9626f88d0964702042714b2182be16da586cb0d11c92c7e19583a2963b103c46a4b1b8d6e2c660cf85ee962f0bc41958296962b29444604b138e9a2392536c06700ca1e745364b118cd62c12587c58b09f92c363aa88c496171f0c0194b0791ca1d1c4764b058c52210a50fc3e5088d1eb63d68a1e96072384580c40f09f92bfe57c88c095fb02042704afb8c4623a257cc38507992bde040829890870fac2e5435990ce210a1abc35900760d5a57ac4d50a8d2a7e3d18aeb151a1a8c54f4aeb8ede1db42b98aba95cf0c1c0df81f4951b0d3c5464ae5860e0b4256fc7930f2e0e24530462d8c5a2b7c48c8627131d2b7e319862512412ade01b803900ce1acc396462d8c5a2722534c9fb0d4e1aa45344a878b76178a538c9fb0d4a1a8c534c87b008228ae1a7876e93f71dac3b6834d10f52216179801b019518b64ca862d124d21ee2b78a2a90eb1b9c265872a90e70e143cb402b812e2a1c44189fb10f600ac17a887d05d221fc5638ab684df0d2c15841b98836180a015ca9711122bf44fd887b15be221431a8a87005621d40068009000621cc0e881d314e229a43ec823b04de206c3d687cf1016011c05481b895bf28ec43c8a871106222456f8af9110e14b41878097011a038c0b280e513f621ec572888f001a00240e8819f156e2b9c57a8aeb0c1a10fc39a84f495eb21dc37b86f500a92b9e43b8a6308722baa56fc9fb10f62bf45738ade950f27ec43d82fb0012003457b88850c6a07440cf809715fe21f45438af510fe0a3c16a4af5947621e443b89fb15ee00a404b887b110a18d4444851505f62be44438aff10fa023454380df02a2003400481d304d2224c007842d081229c444781d1033e0aec57a83a30c1a0ca439b82b0950f2a1c4fd887b15ee2214444851515fe21f400682fb0c6a00240e982691126003c2168409086212dc538888f04ba07440cf8a3b10f22bd4305872915f62c0257bcaf710fa27ec43d8aff85f62a2a57bc9fb10f60bec006800911122bf4572888f153a221c57381d304d22bda573ca3b10f214b40468ae695cb28ec43c86211506)) (q (ReplayFast.packedGroup 6 0x7e004801e803b002400e44c780be131a010c009004102160058084994701946514c2580ce30925f4c73f17d1134e03384d2899f019c26744d180ce1342143c065050d0a16032828485170194145428d80ca0a320b6c06302d905be031816e82d3018c0b4428980ca0a220b5c06302d5145e28b8b7c994708841444ca182be0bbc1d14c9f8046039a64ec4c90889326e23285c10dda197a64cc591189d325e2c5899a98eb075463a4c95804603a2649c4090c1132460c885e0991f10042f34c8d8d2a197c23f85de99171a3c34880409913282c3b647cf8f9e011a643c5eb0579321612282430579320e08682988f9700cc42987ca8aab15544ce4c818e4a12243954c7f8576031241bc853106d288e13580331446207241ac863106931f611e823b057931ee1948071053120ce435883298f319ac4d14c778046037a63ac4190c1131ce33c85cc98e300cc3e38863106a0fba637c6eb0f3531b63a689a28d431a844d4482b8d861b14023882b06f9283e2638a0f008d31ae111819c948f0ca45234c6987ca173a631c6c118c5319e233854498cb1d4c4d14c638b9a1c342f7817718c3097462fc19f03d931763a4899c98b728344c44c599346315e3a389a698ab0f9425b844498a71c340bb825d03d931462c584fe8d5b10042ef46a18e8a269a34fc6a10d3d1aae355803f0d59313e1358c4d808e1f3c40d483b90ce20ea625c6c10bdd31260df82d0988f189c5bc4393807a00ec35743918a8a08cc08a8a5b00810b5e1c9804f07210b3e16b8733059d2b0e3a08ac2988b103c2814c438142140a620c15f018930fe2b98571008130f62c485b71877125427e4c39807a00fc1aa4c378a0e137a61ac6130be130ce15982af023e024a618c38301620b4a612c489099d2fb61af82bc96ab0fac4c6483f8a322dda3e7c8670f9d1ff608f8aba8f8b1b8c47446ff817e2e320fdcb85017f23740fd8a550af6238446a856911a2279403380610a9e137c37f83e507d622dc29888cd088a113420485f50bf2190431e84e10a0213f445c88e90176028405f858b118223c45f4879b11920d745aa46ff91c223542bd856911a227942a784df07ca0fb41f584e10f8a162c37f88f08f8b01c446680b911c22264033806300c2015c43b84fd09fe16c42d98409012e01a424a812b020a111c06f84150c820b6c41e883f117221ac43187c50fba1ff4019808502c22dee0c18b1586720a5a37fc57b14aa1cf458685c10dd61e4c3b18bd483f723542bd856911a2279446e8a551132015c43b854f0c2630c429880b903f613842f68a790be2140427e824314a201a42c682c9808e02ac3ea885f0fd507ee46a84090af615a42a78a5513ca30c4297853111ba234403380610dfe232426f83e507da111c27081fb11e20b243e1c79d16f50b262a788d50af615a44f288d114aa30c4298852f08121bfc46488dd0c26137c1f6806100ce0f9422384e103f623c403884110bd22264032805710ee23a43268b0d162a13fc2c682c90bde067c5f68c3303da05dc2e6867d00661f0c43387cf008e098438885ad184930ce44c805710ee0c2c18888c1117a01ec5014c25833e184c44c806500c2015c43b81ed02ee173433e870900661f0c43387cf008e09040d983a7074a23041788329184a22f25f6c89900ae21dc0418079117a280c46087d1851e1cfc2e28bb2859301c4309889900ca018c030805710ee1adc36280470fa221ac3e28bed0b721c0c38385cd02ee30cc019810b01060ea445e82db05ce037c0f688c105920aca619c17700ca018c0308b2f04320b6c17383a501be07b4460835d059a1e6a5f6c05710ee16b40ae80330cfa099c3894b1580e215ec46a84110ad2279444c806300c2015c43b854f012e13ec03480df0b660b6c18581571182280c15e87ab86be23120fdc07111ba104405c86130bd22264031806100ae21dc2c584ff0b6216cc04b806902ae057406f81fb11d21934360830b162a17ba0fdc4211132015c43b87010c92131c45c88491096219c43587ab0f9e1f143ee8007008e00cc04281a5030207ec0ba46ff8af615a446a854f14aa2794618852f0a6217a4468806700c601845f688f10b16137c27f83e5012e111c270807101be0c2418988c10dfe19325f6c5e900ce019403180610f3e2fdc2708c3309be01c41f284470c9a0c4c1e680df15f20d745f64c338f3e2dee5bd8b0c97ef1e7c16d8bf715f22302618c8dd11a2019c0308049006a137c1f283eb119a111426c83d9185f03f42a64c2d816e039a615c669185309a43894be180ce0184204840f17c1309e30885ca984b0a3c1584bd98dd61e4a5d9c4d90e752d5613483a694d70d745ec46ff91e215ec2b488d10a36238444c805710ee153c3d18b550dfe2ecc535860f0efe16442c785ef09c201a45014a6b857e0b845354c2385c20afa610c5c517a9307e1038660943f287c26f4c1d87c21cea60dc2e7057d30660c981ec97cf0dd45f3835f11e21e7c4644c178102139260ac707074d304e1f5842a9823012401a80fc97d71d544724bc98d6e1c2a5cbc31307892c0e35c88e48af700d401c85770af6236452a806700c601842a78b03172e23a43a788f111aa16042888bc517d6233445b84fd09fe102404b8bc8981f061c14d4bf38f3a1b8c5f94bb980ce01841fa844c972f2c0c46c8b970e9e) (q (ReplayFast.packedGroup 6 0x2b22098c11d01d101b6098806d01ed36e6099812d019136de09b858913fd36d63db884e9a37346c04347e58fca02aa6d9c06909fd36c63ff81609477002c0048a3b018d36be20185e69b5b100c2774dab852e060c0bc8a169b5301b427f4da7830628926b9cccd1ae5369624e84fc9ae735cc6d1c751128935a62b4876f09aa35a41c84da192821b0449e4d9f8ede1db4354887a9b3b057c47a4d9b8a361f3c4ff8d6109c2137c1f68b0b00f21ec26b9cd731b331d444f04d979ac22bf26c7c5bd0bc135ce6b98d0d0ea21d5449589db1b1e243c179808105320a6c194818714f627326cac1a51b27007c0e84d8f8ea21d544ed892b0a36363c4c38871162e27340bb86930b7a1dac2f28d918a9e2f6a6c7c75112560bd428d81831aee02e447888ef116a225c3aa8a69139a338c0c38ba10b9a29942e7829b06520c8c1f684dd00f62c2c01987c70f5a216c3df81750d0e007c0d181d312ba097438483090b7205441e74d8d865632826c5c98706be25726c4c23f0486073a6c2c51b1b09361e3e789ff161635841f684e49b0b1f4c4ff8d61145a1eca683c2bf190a341c0564d838d8225fa6c0c56f145535fe386870b04be33aa6bec6270b9935ee1958d7982ae0e8a6bbc3351aeb020c14c4d739a1a1d443aa892b13c226a44ed85690ede1dac68c83290d260bb45d089cc9ae316f434b85e49adf006c2184d6d8cf6130c3854d6b830e17426b4c34f151a296c660854a9acf00cc42885649acb021c3ef87d287231dbc3b583910a8d3446685856d0ade34426b1c6db0c0535862b1855f1449357e17a81829abb154457e4d418abe35026adc4c50a4e16c26acc6870066216a6abc4c51aab1aec3854d5391be22b45134d518a9e16c2212c425084616c26a7c1610b7135360d481a51401352e0388d4986560a626a3c7cf10613516354876c9a87154c6a0c4bf0b6134fe1f28d3d8bc6177c11881969a771a743914d3984d20e820c1c33303060a5a69bc83b106134d6134886a9a631a4c6988c3f0ed534ce4eb84c5132534c635485bd0eda08bc697c3fd0bc934b6283850f131134ae25d8a269a5309a417683a086eb0dd415f4d2796fa2562692c5e10bc619a434e840313be2664691c63104d22d5a690c4d707fa0f8a68fc73705a5347604387b50fc1346e3ef87c69a3323c44ed8d13130d345e262842e9a2b017c02d85b69a27342c2b985711a23282c546876c91b3236402a4d0f87e2001c41c4d0d8ea21d5c4e14d0b8ed61dbc684c34f1415341e3f487d29a0b296c1f1848d09161daa681c1611a031edc3ff4cff8abe33f61f684de99f724e42c0893699f326742c0899a99ef33dc17d82f1122133de48b82f5126133d667a82e905ea24b267ac91105c2244a438c32b10e133ce3a8874f12cd161667985850b1626aa679c9b70b02270a678c2050cc533be25284af089533b61af8331074133ae26184bd144d33a63a389b099cf023c1a482b099cb339448982ff11ed339617582e911e5338e4e6862b125533860a0816899bf322c32f4cdd80a612ac66dc667044e081a66cc74b0e8e25b266bc4af09560f8a269c4a509a533563a487471379334e1b28375129133060a380fc8ce733044eb8673139132fe2de8ca3197d334625986fd0b47013c2d3459f8b4601442cf4ccf8e321c6c32f4ccd8e961d144b94a2f89ae28ba665c14b01653326292852911f9331e0a580b6998b170c3014cc383320ada014c06100510b8e171891305ca23ca171c2f905c623da660c66d0cf2271a65fc4d50b7a0ff423384f70cbe089c2a5869513c532f648180a112a132ee27a812109dd328e52a8567194532e63a48cb78e96259a65ac5110a522402659c08d01c532c61e983f9195532be302860d086e194a656c511126d32ae32f82270d6932a60c38336994714f42b5822700812d7615982b1045e0662438c2ed174121be1af82e3074121b623383e2844f197c113866690d7057c17c83a890d3088c0cb486786be0b8c51f4863830a173242fc50716b9214e2848b00905f18445624247848e328a00fc059003d007602c801c80430164010401f8022007a00ec011003900860088020806720bc0194007905e001a411c82f1045202641788088fdb20bc3f647c1905e1f023f1c82f0fc51fde41787f6808f214c02347c990be1f223dbc85f0f6d1ed642f87b4903f217c40f47b390c61eca402c86310091fa643187e88fbf218c3ef47bf90c61efa432c86b10c9215e4358856908b21ac422481590d62052401c86b10051f7643587dc8faf219c3eb481390ce204a405c86710151f9643387e48eb321b43ac486590d21d623ebc8650eb11f5643887588f9b21bc3ac40478fae011a3e4c7d5008d00ce3e680328f8f1f1c01947b78f9200ca003c7b7000d1ed63da80068f671ecc003482b8d8220aa622c5151889185630a884294a3004c5284a03802a280a538c7a314e132362de8c8c82b30bbc0ac4ab780ca2ada56dc6b915b5329e3088c4a95431cf45504c498e823122618c30918612e463a08b90994b185c5dd4b8f8f3a2e3a57fc2db15fd1f6629287d8815b004c056426d80ba09b20b0c05b02c1021e005808684d70174135418b801a062a0c6c00d031902be00980ae8157004c05541b7802a06da0dac0150369104e00b8412882b005c20a43f1801e0fc21f7c00f07dd) (ReplayFast.packedGroup 6 0x1ea274fc2dd167d3a760e6801c965b0b745964d75867635d22cbc597081613f258fc2dd06be2c7a74dc5810a2d3a6633c87609d2f070c306447387d211cc2154e958102148c5b24e938ad23a4626a84f69d1f0d0c746c7b710493a2e52884fe956b1e8c55a4e8994e61052743c7310f253a1620885ec9d0702a427f43418f6e20941a04e138c4e384a740c24d050d39fe2bf879a9af70d8c6bd4af785ee2bda56fc79f15bd2b2e3638aca9cfb142c2704e7b874e041c1d04e7988e211cc26f4e779ce60e8c0848e75820a1382739c10f1ce3042c2704e6f9ac239b604184e09cd71c441ce85b89cd30984642870c9ccf06ec1c082ce9ccb062458a4e63853617242724e618292037a72fc09702a2037a72ec269039d396e0d581ce90df09a44374e59881e2f1a72bc0e901ca04f40b54e55858e1832729ca2d03120604728c0831c9f0fb450b4e4d8a0e2df2725c1510b6539263768cda9c8f12ac2a54e45828205aa341c683067e1d82721c1890b991a5634b869500811ace01e803b0d6539062088a009c7f0d441a9804094cf1db43b5835106a6299a577c76d0ed617840918aee9c7b15fc27e4e3b8a2616246214e398326178271bc2690c621c4271ac2bf1c5a0da43e74e33860a32d250ac1811429358e2e08d629c63005c5128e2f893604dc4ff4e2d857e09041604e2b80e60a62714c0230891336e39b8cda9c4f1b6c3024ba185ea2e82712c1870c561732711c52b1add388614087289c3f05cc10882009c3b188c4904e1b80f61eca70cc22b050d0bbe1778af69c2f08cc1aa4e1581022cf2709c18716e12d061f28b409c23017c02e871095471a9c5514e0f87ce10aa706c01700261402705c033109938261f38e078ab2137a702c8711371380e0408c0e9bff141c27e4df38a9e2daa6f3c2f902be0e9a0d0c1a11b45371e0d285ee9b770f4c2774da790c628926b9c5471b9a13da6a7c6391b7506863a581a08fff103c21542f38cf619f40e6c7bf0f8d06863a889e1125623bc45a88971ae60bd40e689a90a36357c6e382f3139a338c0c38ba110e20a6c1918987010201ec53285cd0b9e1e8c23c84dd13be1f1c3db87bf0f661ffc00f817503a606843848d4f1a4b16c409785b885e71d444f08d731a4a1d444f081cd05e6171c49589a90a36371c6af88f111de22d444b8d730f4e277c3188da70a9e1d8c3aa8d0d09be276c43d83e50b7a35c443486610d6e37743e588590d1235fc2c689b69bbb130c23c870a9b4f24ac4ef86310afe171c6e38d5f13c223c447788b5112e1d5468689db0d2616f46418329151a11ac22f87cb0cca197c2a4885903f21adc0758689064e04dc6bf42f38ea235cc1798d258f46261c58b81770d3a1d544ed8d1d8b7a17942f0871913f92d1e22f89ed8cca197c129820685e71e9c1cb89df125626a4179890f0a36371c6af82f511e223bc44b89b709fe025c680854f0eaa276c34985bd19060ca454683b9052e37740bb899908021792179c2f306522bf42a78e02839b1d4449582f513c235cc5a387a3130e0cac5d089cd039a37cc2bf87a3130e0cac17a829900e22c5c0bb869d11e216142b485450a8e13dc3b9847f022a01041128d6b0f46261c47885bd14521c6469241cd8ea224ac4f08d73168e1e8c4c381cd1a1a135419582f50ad22e844e684db116a225c4db89ed162e0a640bc8db31a3a359e0ae810d0b65073617a832b11de22d444b8529177e057c58b82990b6e0e8c435807308e60d7c1b08363039a369c06487e713fe30f40574b478ea227844958d671be6379c4e68e05168d379e3a8892b1ae61e9c6f3890f1bfe16126f3c75113be379c702c5691a19379e3a8892b0c620bd42948de71be613dc03882990652380e6418d6b8eaa276a6b3c75112560bd46b987a713c2359c6b58751121e24ac6868dff85ea23c46ff856909aa0ca45468299080a380603884f69bff15a426a88f10ee61a9c3548041011637f61fe84f69acf1d4449582f513c2359c6b5c9cd030e0a6c0388d6b1a192d1e17a8187053601c45a34d6b89aa35aa6b3c7510a5224ac17a89df0c6227846b98de71ace0ca43b38765052e0a640bb80710bca1cd427b4d678ea224ac4ef82f5164e357c3ab892b0c6214a46f380b913c2136c17a88ef112e270c26a856909de13dc641877300e2276c334829b02ee16fc2f18dfd02aa359c2d94dfd925618c447788b5112e35fc35c89d50c7214ca6fdc0690159379e1f284031bce26626b5c569168f2d1c6b54df989aa15a42794df788f61c2a6fac4c512310bce1798af69be713542c24df180be33aa6f7c19f194d37b641e84129bd7197c6f4c7630a892b562db809715a9369e1798b271b4d34a61958d289bcf13146b74dd59baa15126f2c68b0bbd378e3ef80869bc308943304ddf8bca21a43324ddd88421314014852f15aa16da6edc4c30b6134062d985b1025605842618d009bb3143c6ebc4c5174604242db4d678b6e130c6b344c1898219bc3854d6b85ea2e843158d6b06522d126eac1470a95374e0b087c90ffd37462db84730b65373e0e0860c9b9b044c0484d17802e004468b88a29b970f4c2a24c838d261dca19ac3351905372634985e4964f0cd45934dc785ea35da6a7cceb1a9d371623e84ce9b87057c1d14dc1917a01526dfcd4d0bdd36f628889b68aab15842aa4dbb8b76)))) (q (q (ReplayFast.packedGroup 6 0x3e5e33e8b0a9f2b06740fb4f938d1a1daa7c8c1710b993e3e0e381ec9f1b01c414c808d11793806700829899630ff46584f8b826613fa7c4c06300c200d47c3c09501d13e1631d88b89f07226402b88771e5309847944f81838a0b3a7bfc30718912f3e03280610c1e18643188bce9b4b127c6d24f7d892e127c3854f7b8cd22c127bcc2bd118127de31d89f697832f041d04f7784d20ea27bac081116d2dce5b984fc9ee73ac42db4f71813a05540644f6f842e0e82382c6690e0a1dcc19483a09edb067c0f84f6b8ad215ea7b4c06700c2100c2234f67986e23427b2c51111a9382e39b872f060e0b4a6dfc1051c16131a604c84b098d2ee628a8b00961f15fc2c08f66958b142c280460b8e5e182a063c2ff0036031a53bc7410e7507ee2c584ff03f62b14587809711c2190445c860f0b162374033806300c229dc45b80e117720f946044bb980e2012c024804d09c623440468bb51b8129de470863d11d2190445c860f0b16237444c806700c2015c43b809b14ee11141f283f511a2137c271810d0b96173c33d8eec961f162c033806114ee112a562c1fb11c2019c03086390896102458749e38a9e137a0fdc89900ce018402b88771eca162c28881fb1602233456288d1170213f4204841117c2112c1f286470c86138c45c88e91b661b043bf81331b7d07ee0fd89e2958b2ee4321840311d22f845624f6580ce0184307861f1ec223324f1c58b0a221dd4024804d0b4e3da47b2804b009201343a788d9006e00e44f18af49ed3012c024804d11a213f45f083e507a6137c1ea85511ecf151446c4f6589e6012c024804d09aa1d3c46c4f63811a13ca7b0c44b07a211327afc3dd1ebb0f6432f4f5b85061c927a0c63b1e813b8639e8ee09b270b0405380a1057a04cc2f7840f190a39043e7817b0f76364a342c7470ac2137c51680830d0a1d8275fc2d51d7e0b4a7acc12101253d5e15982af023e08cc0204f558f722182421c66b10853d4e247812300813d4650583530edd3d3e31f8f4d837a18127a5c79f0dee0e1c3ca4f49904209aa7a3c7a305061cb27a2c98512e22fb44ad4f438b821ccc1478cdb09060f4c1ec86030c1a070c5fe8f418c7e1ad279fc08d05611746007800d0ba11d76178833d1dee28b43a382970eba35d4342c21b142a11e4019885b0d09391e26a8e4715e93cf62838f369e770b7415e4f398986157c77c4f3782ba158c2d94f3587b61122799c11f01213cc64d989651a5225e2797ca3f135d0eae194835d00ca01841d54c5f8cd21daa1d5c29707560e140bb8187118222e462f82bc9e5b171c05f82fd02be2e3e5b583a295f72e3c57d4f2b87460ea411e8f2984ce289a793c3e50a52057c05c84db1132019c03080570096012443b804d09ee13bc0388533018a032c210809f01363c9c46c858109fa30f45df840908ee155c1f78447106220e4307883b0f82105477880209e4f2c34024804d1e4e169c6334f2787ca13bc27b8b0d0a52057c03880c50142230404d80b90a66108426d889910ee3c9439f857f177e11dc1f788310f5a3ba445e828f145d3c962a2846716193c8e0258049009a135427e858111b1109e1f284db084e01c45c4c4d709ed109e294815f113221dc06280cb09f6026c2138b8908ee0fbc41888390f5a1f040bd80209e4319a43828f1d8ee60ca41d442038a0a0b6c0e484211e3a22dc18588d50406230278fc5c70526019403080371e3e3c844708c35033e06740f84f2185b6141439e8b0d0b821bac3028ac311aa067c46082bd06ba38f43cd4f1f88123c7c470873d161a170437586029e3f01840338409088e0f9403286130b96173c3348177161a07c40cf85ef102b1adc4fe4203965a141444c805710ee183c320864911c223a453c8b0d0caa3c7c5fc836706be27fc40a88650aa22f9426f8a2d0576394c1018e409e3f29e4596889900ae21dc2f68501186a1b1415d81b11d52366a78ec05710ee365e040815f1db6032c6cb87bd00413c6e0be8a249e330a64194876e9e2f28542e64f158e72152c52a854c9ca7394c2704f138a5a0242788c52d01c13c3e11282069e1b08ac1444dc385fa370a785c11501f93c26105823489d304842bb84ed09d21112783c223040d3c1628d84e09e0704641e54f0185c20a5a60cc30d18313bfe2e087410c193bf62e0873d0c193bee2cc836f0efd3be62c585b09def0cf43b04a1587da285277ac77318f731ec27b4ef19dda3bac7778ef09de7140424d84fe9dd717344318eea9de335344ff81cf042e2892777c1a91b1217ba776c1851dd705ec50b4ee983020a6a773c3851dcb0c1c1674ee381420312770c6eb0f293b7e3ce87949dbb1e8c3b64edb8672062414e4ed9812e0b6276bc33d052d165604f859509fd3b561318185039d3b4e1c180b29da312dc2234ecf881230d23aec75d09bd3b361308df09d971e743cb48738e7e21ca764c56109bd3b1e2a28ec58966197a761c6f10b361e6a760c79b0e321e5a75fc25503893af63d083850f293ae61208eb89d7705c414b4a13942606d275cc23b07413ade18182d09b9316f46e44eb58b72125c2634eb380d2285a758c70907513abe1348ead898a1c42755c139036d3aa619c82971d4f084c1d04203852e05d419c82029d4b01ec0374be3805a0cec14c83a9021a2f8c1364ea3867605741d14ea18dba) (ReplayFast.packedGroup 6 0x3e6c47885c7017e17ac1d984f700e2235479388c90f3e3c62057c42d09b6032447085290c22226402b88770bde35b40578ca50b9a172c385870d1f22062426284bd04760fbc418883910161eb43e78823006606d4051815904d502be06488e10c2214a46b685ed0bde3e6c47885c7017e226402b88770cd219f43b9876b06521e7c7158ebb1192057c7b98eb91942126c09b8e310fa639040ac87e9057602ba216c0c911c21844294842d0d6e35b42f685ef11a23e6c47885c7017e015c43b84730cd219f43b587730f3e0ca4464815f1ee63ae479683a91c621c242b185b888e7032447086110bda102446880b900ce018458285cb08e62332216c8d10192238430880b900ce018421685f509762e4c02580370cd219ac60f88e48beb032447086111726012c01b88cd10862c144728669183d12ee2e5847387ca17d2216c5290b8e02fc0cec4090096012402688d509fa0f6c1ec8b0e819302e406488cd033a10b431e84730f8a12ec37f47c58192233421685fd1f691bfe03380610beb14c422244bb91d20f941e98b37175e2392239c5f70bea3eca216c0c9119a3e6c478873d1f622e4c574419d833a2c32121cbe511b106767cd88f10dd6032446685c70dfe1cf405c8b93009600d426b83f5083228bc27b86031dfa0244320828f038503260ce88e9098a18a40648f9b11e21cf4121842d11922fdc3cf84730e161adc3ca835d070a3de2239c04d009601247cd88f10b8e1bfc3cf8aaf1b822fdc334866b0ee223941d58ee0885b3e6c4788243033a23a426285270b8e1bfc39e815f05fa16dc2bf842d0cd219ac47286eb0f360d745c7442d833a23a4262815f0a4e18a417e85b70afe3e6c47880c90e7a1c2c35b879b06ba3de40ce88e9098a057c293862905fa16dc2bf8f9b11e2090c39e870b0d6e1e6c1ae871304c230a445c85b90b8e2e4c01b8039037e18342048f2d08e621743574243833a23a426286290a4e3e6c478873d11da19e41218b070b8e10840ce842d0ca623a44768679098a18a405c8f9b11e21f14460870b0e2608fc25d47c5809206fc0598ee6897719540ce88e90cf213143148527019217a47cd82eb09763e7c16044bb8a4e10bc24e8f711f7110b60ce88e911da19e42e3803700721ad426286291f3623c439e8b930e161adc30187471eba2392121c70b0d6e23243d4815f0b6e15fc3c9419d833a3e6c478879d171906767cd88f10dc61cf45c9806700ca012c395863f1172090c30681c300ca019c7cd88f10dc61cac31f88b90e5219a431485cd160a061c46888bd051e135c0ce424380360bfc31485270192102412188c1085a102431483eb097623420cecf9b033a23c225dcf9b11e21cf45c981d10766061c54d88bc8487102400d82ff0c52149c2178be311a9067651c8b0c81933e6c478873d1726067c7db88cd0192183c31287c50c0903267cd88f1033a23041758fb7119a149c0cf873d1726019c0328ca90c1a181420482430c7e22e40d181a7003610bc25d84bf1b4e03240af8c43119219a43d087289b4f226402b8877013a02645004c439132015c43b815502b6369c4ff4be38142310c2d680c887673c8c46a4243833e2e4c7cd88f10e7a32a430684090c0a067446082eb1f6e233429385e90b8e015c43b88e9098a194c0e4842b07d20ecc472866b16e21c2c3898f910426090c0db880d1016200c512881b0316056c5f1826a8767067c5c98f9b11e21cf4654860d076619a47ae43b39f3623c432a8fb7119a23a4262819f17261cf4654860d0812067446085e90e16090c1d981551f7238ec46a4fb99132015c7aa43b39f363edc4668527033a230447484c5033e2e4c478873d1952183420482eb0e16090c21583e910ba23242e386050ca6019403085b70afe1e4c3cd83b317a607b27cfc89900ae027406085b71efa3d567aa86d890bb1c4c47886550e7a17a402b887702be099c2db85b90afe3df43cd86d906ba21747cf83a299533e6c4788fb7119a1adc37186eb11d223942628ae58cd61c2a0cec5c70dfe3e6c478804b009201347dc819d15ca23247dd828f1b8232a44624fbb95ca23240cf80b91f3623c41c2873d1f7e0b62654c1871f3623c4654829711da0ca43cf876e95cb3edc466819d00363e6c4788fb90a4e067c2e386ff0e7a057c064809715ca0b641ae83a3074e2314194833104d223b4474879d0edd2b960258049009a0a3c6e08871118906767cd88f11f720ae40cf85c711320194030804b009200dc43b804d11722b941478dc1118a06740f6830711920cac7158ebb1d7204e609c81b495cb22e40cf8f9b11e21cf47dd88c9070a2b927ddc04d0096012445c8fbb1b823e6c478819f0e7a3ef416c80b91f7f01240594fbd86ba36344624fbb9f3623c47dc8fb7119a149c0cf873d15120c0c04b82d106ba0e14464815f018a0e8c038832905613ee616d82ff05fa0bdc45c88c9117a0e141478c489f6f067c7dac4191f672e4c7cd88f10e7a18347d8c6eb16192dc63118b709f5f062410a82969f5b11e47474fab855e05dc7d4cb450b9920de41b88209f4f119c46c4fa5842e08741d44fa388f611d42dc4fa1842a09b27cfc10f14493e7610c85cc9f371dd42e3804b009201347cd87450b4e1d3c476874d11b202fc63388e49f37012c024804d0e9e136446c4c518a0e31427ccc177055d)) (q (ReplayFast.packedGroup 6 0x12405788dd084219440c98dc1085e2b6c47281e70bb205dc5c788f1018623044628b17066e232457c88ec8187013402580491b823c04194829b018623b419b88c4818702bc46e8c830a9e15ec2b485b915fe030c45b4b3191aa2384207860f015e23743228b3111822d0c45c4b31960e02bc46e864517262cc446a88e1171e23c40258049009a2ebc46c8bbb8b022ee25d7c73f1726136454d4b8f8a1e2e1e2c58b009697162c2814b31806e2c3e0cb85e4960f02bc46e869d17192bfe05788dd1726177c2f2864703ce14bc7c44afb95b62382574c6331aad109e04b8c50848702bc46e806500c218ec573421586220aca101c73d0e7506de1b58f3a81d3086410a81ce817f0f6466d40af9f3623c410188c10e7e06dc05788b71726018c030804b0092013405f80df01d2025c2828b0d11aa2f9446c82430e7630442338f1484870124025804d015e22dc0db806300c202fc074850504850bce72985cc817f3e6c4788427171a1e7c464804d0096012405f8dc105e201c417947ab8a222f92179cb83053102fe7cd88f10406230439f81b7084e2e3405788b71726012c01b8f65051e02fc3b282f3056601c404688d109c60f941f588cd11aa10b41698b0d0f0e307a216c06700c2025c0688b870a010bce05f8f9b11e2080c460873f17260a3c39d80af116e3d940db806300c2012c024804d055a090e12180de817f2e3410188c1051e06dc21685c7017e3eaa101cf9b11e2109c5c6879f11921eac10188b91f3623c42138b8d0f3e232417381b7015e22dc03180610096012402682f31b82061c15f8bdf05350bce7cd88f1084e2e343cf88c905ce10b43ce88e9040622e413483a106520e9c0db85c7017e02bc45b80371eca330c3b98071011a19a44688c290b5e1382101c8c51f3623c42138b8d0f3e232417381b7085a171c05f80af116e0194031806117ce0af415f819f012e07b406f8177162e22f41568fa8836f10b47cd88f1084e2e343cf88c90f3a23a42e380bf015e22dc032806300c2012c024804d05b6231457488c106be0af415f819f012e2bec45c83111b822c5c1958b1f02ee060414c8eb902ba07c4038806901c206dc10182f3119906de2138f9b11e22e343ce80af116e171c46880870a5a1f6c325880b0bd206da57dc8c105b6232444c805710ee21bc13481a706520cb41978b290ee633ac6154ae9815e22dc0258049009a0c141858dc110e222e21a2ce8d06892af655e844485e7146c2138f9b11e22e343ce88e9085a02bc02b887707d613142188b0505e60072101cf9b11e2109c5c6879f11921d6c1018f1e956f14b4279482380e20ada3f4c08d09ed1bfe2338cce885b3e6c47885c70c1e184c314862311c22334474873d166210646b144279f3623c4216860f0c462bec213442d971a1fa4466804d0096012437f8dc1085a22e42e380bf0ed619a45dd442d80921bfc05788b700c60184411831306162adc21688d1016e3c42216cf9b11e2013402580491b822bfc21688c90b8e02fc3ad8037006a2ba41aa877095d335d42e38037007219a43578655160e0a641958ae8960f146c44c805710ee01ec5838f1709bd2c1e26e85ca95d335d428d8f9b00ae21dc76d84e10abe15443e587cc956f3e6c478804d009601246e08aff0b8e02fc0388f1890473e6c478804d0096012437f8dc115fe171c05f882300e2013402580491e323702411c04d0096012437f8dc1015e22dc031806118ee03a404b850511aa3bcc27f857f0b1a02dc7cd88f115fe10b447485c7017e1cfc57c87930f2e232435b835d18be35b43868ea31f051bfe21688e91f3623c42e380bf006e00e41d5876b0ede232433486af0652231437f88231171090e04b88d509b2090a411c063015e22dc42188d110460c445c9806500c2012c0248037009a2adc03882ad03ee07b4320819f040e23842f786b70cce13842a88fa6956f018c05788b710460c440258049009a31dc04b88d509fe2f942bf885d91b213647924843862214b40468c9490470c4403185050a36325404688d08dff3e6c47882fb04d22f0443786fe8fd310b44748f9b11e2171c05f84c50ed619a43f488b9177622f41d58c2911911fa67cd88f10b8e02fc3b783290ed619a405788b70096012402687e911a2208c6e08aff0b960f9426b8f8d09ed208e3f488d10b8e02fc3b58669015e22dc1888bd316951fa62e380bf1ef61daa3e2c187003a1ef46b084de8f8706742224427884e23a237fc73f118117d63e784111c7502be0578b8c89770e8c1d4823d04d902be057842d11d111ce30985cc885b3e6c3e188f0884f3e6c47885c700ce019439586dd156d056603f84e0815f02bc5c640c9836a17c2057cf9b11e202bc17e8bf7119102be06488e11f3623c42e380bf0c2210b405783ab1192057c0ac85ef0bda067c21386690ee60ca41d483a3118a09a41ae835f1172230439f828f1d6d109e2e684270b950eae3cf8aae82b310b406488e10a52171c05f861102be3c842e685cb084e0ecc79388d4815f3e6c47885c7017e012c024804d1b8202bc0ac86690ed61e7c464815f1e410566026804b0092370405786b7085a032447085c7017e18442e685cb07ca05642f883ab1192109e21388d487573e6c47885c7017e1e7c3b7832907561e543988e0082b30f94026804b0092370406488e10a52) (q (ReplayFast.packedGroup 6 0xbd431c88e100ca018c01b803503560af41ae83c5079a1e7c1ad48bd90562e92216c1fb03922e3a0fdc1fb117a22e421682fb11912bee39f82d0885b2bec04b88d5085a3d9427f4afb83f622f445c82e911822314563875111e122f60fd82db0186233405788dd00ca01840c9864703ed10b60fd858b11e22fdc5c641fb83f61adc21680af11ba030c466864311d218e447086b911ca2e4c57f8661009600dc10341fb83f62324216860f015e237406188cd15d218e44708647117222f45d288c0917b0c044628af9171510b606188cd015e237445e88f107ee02bc46e8b93085a177a45ec1fb119202bc46e80c3119a2e4c033806500c6018401b8039117a11342ef8b0715fe1ac41d5834b1ed61e7c298830f079d22f60fd88c90bba0eac5c645dd815e237406188cd08060f9401a8039170e15f20fdc8d503f62e3214fc561186d07ee14f81fb118202bc46e8b93117a2bec4688b0307ca30dc2a785dd161b178457f8b0c8bbb02bc46e81930bba22e43b98329118a1d4443788f116be23a2581c0af11ba2e4c2ef85e3160e2bfc0c988e911ca22e43a682690c6223c442e873d11c12bee45e829f0e6207ec4608f65015e237406188cd080629f47b584f70a5a01c445b8a4b82be3b8a14fcbcd11da22f47b280af11ba030c4668b9300ce018452585df0bc6111c3348b0715fe064c20488e911ca22e427e874d04d218c42bf829f11e21c343b18b6e949702bc46e80c307ee233245ec1fb118202bc46e80c3119a2e4c30786470c8618e445c88e911c209a40d581cf10ba05dc2f283e50806234461b854f0ee60ca443788c483f73d9414781fb117a2e4c2bdc4d70e7510b657f8b1283f72e3446880af11ba030c4668b9303f6183c32386430c7222e447488e104d2217445e842d0af62d042f248bd8e7e2ba242ec66915fe2c0c386442d91aa02bc46e80c3119a18e447086471172190c4748269051e012c2ed81c5117a0c1475f842d10b922f646a88b70a62379c5f0835d1db2140242ec28f05620b44194835d074115ee14782b3056a0c14194886b116d07ee46a88d101862334033806300c215ec39f88f103f6162c628853109fa025c1828409149515ee468828f0af622f418288b702be217245ec8d10af6030c466806700c6018445e829f09fa2e0420480971497111c5a080de8af72e4c5d9857a917b234406188cd00ce018445b853102be113442e83e5170d21765c9804b0092013414f85b30aa22ecc46c481585ba0a5a061cb8d102a2c1c06183e50a4a2ec44788b5f0a9e3dac592481595d223a4317852510ba205447288bd11c2131406183e5163a10aa45ec0c30dd627f240ac85d179a23b440a8b5b0ee52056474885d0c5e22f433786710a4a02bc46e88151192131406183e51726012c024804d0652292c470873d15f622e431d85e11c7205dc6e08f01118206fc649842a95f7226402b887704d238dc17d83a90d7e1af4536c1571669292e56d88d4917b23a426288bd1496238245ec8e901860f4446a88151192131405788dd117a30a47c2485d90ba23a245ec62f098a2e4c56d88e10e7a2f24301485d8c5e149457f88e5015e237406185d7098a235442e8afa902b030c05788dd07fa2054476852501860f9476488d0902b29b44788b3111e2205445e8b8511d22f2c1a58edc970b205445e8525098a2ebc5c280af11ba0d2c6418b12975f153c77c88d4902b0a4c5e688ed14da23c45988baf102a23a25d7c8ed015e237403380650f461cb43228b8f8342231240ac8ed14da23c459880c316262054292862f01860f94262843111da29b447883971132015c38888d50b16165c27f877f0b6e375c060823d0266374a598c669160e2bfc47488e5098a18bc6aa4a6d815e237429280c307ca2e4c5368b8714fe2c1c2eb8b3111d21adc262842b08122bfc47286b911c21cf43014b878a9e23547b58f6696b73dac468854f01860f946004b318cd22c1c5ac88e88cdb01cc14d450f85e23b5a061c8d5172602bc46e80c30bbe2c1c47484c50cda2384287862f10bb2c1c474803700722bfc35886691726012c024804d176223c439e870b0d6e180c20484fd07b60f642bf85810f2637a446c466d818602bc46e8b930bbe2c1c57f88e915b6239214fc04b009201342bf858110b9030e30780af11ba030c31d863711d22cc42ec829f11ca19b4574cbb111e119b65c9804b006e1bac60f429f917200dc0cb88d51726018c030804b0092013457486710cde19b4476874d11e21cf45c3858111b22ebc26c88c10e760ba4153829f118a02dc06f8be716b52e1e262850f1132015c43b8bc51bae16dc2a78b0b075623240ab8e370d7e1af43e74ae9979a2ba44764b318c1e030c05788dd0c7622e431b88e911aa2e4c01b80390bca19a457f88e50d622cc445e8ae9898a1c2c6148ae90d6e232447883ab0f3e1cf452a879296631314287889900ae0bd438586b70d761afc35e88f118521cf4464879f0f2a1e4c1ae83850afe23046eb85b714820afc0958dd28187235430780af11ba2e4c4708b3111d2030c72c88e50bca2bfe05788dd0d262e32061cb310842194447088d50a1e02bc46e819303ce030c57f8b8711e12bfe026804b0092370417088c105e223240328063006e00d45fb8337870a2f42061c8d50a1e183c470840f166223a4262804d0096) (ReplayFast.packedGroup 6 0x12042e289ec91b30c1418889470dca245209ac03516fe2e0c2a782931a1a1d5c46b888b115204d4194834b06a238fc3b4897b187e11ac240899d0a3628dc1ae878d17162e145c686b704b21bc437588d913760e3430c895105ce13841d183a117360afc0ae82671d652e365c386628f1b1cbc3c6865e946f343451b87571a1a3b844dd851b1152222c46b86b70dba1bcc3788b8511b2186427085ef171a1e5c39f89ab12a22ebe53c8b9386be2e3e1738bf8971b049c44588d70afe2efc6b385b1135612f427f8db3140602ac04287dd0fcd2e2e36e86630f2a2e1e1288206826b00d43ab8b7f170632242b9899d0eda1a345c28121020629ec4dc86690a9e2e1c4a887571152222c46b851b0c46173426f817707da0adc16d84e11716247c186831112f6240c1af8e69177e01d415e82bf1efa3e4409a8a0097170b6c3ab88a911ae34343e1806900ea0afc160890306ba0d7c0d5830f1dc225fa5c3c28f056a0ac40bb83031afa247a5c2c96f0eae26fa5c1c0350ada15bc71f8c8896ff00d47a8876a96f700d42018dad0bbe178c65d848f046201025b7ca250f6201e4078806e96c71bdc3cd4b5b828603f2592c14d16492d0631b8604966b147c3148c12966318e430248b78c9222da592c1450a8d2c7601181ec96271d5c4974b0f8eaa24fa586c755125d2c1e0d581b103152bfe5858e690f9d2be6221844715d3008c2984add8dce1e4a55fcb7f05b109d613a872894fb1d444974a6b8e9a24fa52ac4a11b89287e0ab8df0942b141c2c085b085db25a40c3891485bb0b74176891291e315342a2811701f923b601d857c91d325bc33c896891cb18941f58519180523862f686170c22249a46ec8d10a9a151408b88d5890e15f2468c4a108fa1342466c3d30a9a151408b848b0af923260dd82d0918b0e2c37987949183092c0fa48bd8292298245cc02303ed22de01181f49133095c0244685852a1a1243bc2df1481182e3088c728c0f19dc72145798c16181a2bac575007a15e2342c00b0d0921ae68a8d0090bb18945ac47c3801a3bb2396c00d14291b963108ba48bbb005c72044a38d1634721d9c0151a990cde02d8dd2858b0f5c6584243911e354a0fdc2ed16f506e628c8d408187185c43140af89663372033c6e51e9d019600b8e2e80c71bac77e4061860e399a02bc5bf1a4101561278206809b1124251844c809706e4024c03500a900e601a8abe806f269c4f08c51136900d601a839703f6030c46680af11ba2e4c02b860f0c8e190c31c88b919ee23a4470826910ba00dc46081ab039e05dc2f283e5080610f401c4037806a02bc46e80c3119a015c32188e90c8e22e4134804d009601240fd8dc1006e22dc5c1886a806f00d405788dd0186233402b860f0c8623a431c88e10c8e22e413481fb10ba2e4c01b806111a2100c5874061815e237406188cd00ae00d4307864311d218e44708647117209a40fd885d172600dc030843d161d018646a84db015e237406188cd00ae14445d888f10e7e00d40fd864311d2191c31c88e11172018c0308f8900ca01c40708097058a2e042808e7f17c21adc1f28e370b52137a032c8d501862334288806700c2138c27083e50a9e1f0a02bc057006a0134025804903f6370458b88c480af2e4c05788dd02ee2c3201cc035009a012c02481fb1b82234428d8397062a138c7c48f74806b2324026804b009207ec6e080c3119a02bc46e8b93006e00e402b88b90c8e00d4468840314fa3da429685dd0bc6141420488b7160e2bfc0bb82f711ca1ac47b5874d076623c427b879f00e22b7201ac0af11ba030c46680571172191c464804d009601240fd8dc100ca018401a88ed066e23a412182db05c22fdc0fa88c111e2067c0df8bcf18962382121c8c9015e237406188cd00ae22e4323803511da146c026804b009207ec6e08b9300ca0184121854f0e5a05dc0fb85e306260f9459188b68e5b0134025804903f6370405788dd052e0ca43b78c830f3e2d8a121c0af11ba030c4668647006a23b419b88e900ca018439688c104860c1c5e788e115f207d4478819f18951cb605788dd01862334323851b009a012c02481fb1b822e4c03280610e5a05dc0fb85e306260f9460b88b68e5b0134025804903f6370406188cd00ca018c396829b052e22dc0388329062631dc53583c48bcf0f942f3419d838e07d201ac561007200d426d875b0afa146c05788dd01862334323806700c2067450f405780ae2e32396c04d009601240fd8ba71b81177606188cd015e23745c98ac880af015c46488c503921cb42ee8aff17d5177605788dd1726177c2ee8a7e8e5b07ec0d0433780ce019458387a30e59015e5748337015e237406188cd009a012c02481fb1b820bd431c88e10392232444c806500c6018402b887714aa230418c81ab05820af404b835d026622f4476879f07962314194818306e23c0414c817900e201a40708f110a0a234446a8d851c822c0e2c484fc917b02bc46e80c3119a190c474804d009601240fd8dc105ea18e447088c914aa23040d582c1057a04cc307889900ae1d2c45e4a55971a1cfc1c280af11ba030c46686390c86012c0268be90f3e29543b5879515fe1be2216c40309ed0cde46481fb00ca018c01b8035085a2c0c4608af9066d2c0e464842d015e237406188cd009a012c02481fb1b82))))) (q (q (q (ReplayFast.packedGroup 6 0x51407e502d89660122815c14d205302bc0245027941201227f6c4d51b953f767ee8feca04b0a644a2502392d21d444e64fdd87a63f74810804909b215141eb80aea04309646788b8c87630ec43b9501f92e61d2c4f04d999b3225c2797c94f1e5e247280ecd31056928ee3a8896490f328ec43c501b9346266c4c489a115b6269280cc9650a2e23e280bc1a112e540564a1901386562bda808c74d1301403e029838ea01b038418e500b851e0aca804c2ed125d401e4ae82e11289401649782ed0b9d400e3a5896ea00325b44b48b3712dd3ffe18882b0887710ec24284ce9ffb1d344c989cf177226c2701ce0312113fee0d58a209ff335d46ac4ff7851e09ba7fac59b14b93fb61e984d91faa15147f68ff39fde3fc63a8874d12d93fbe6b589729fdb1e243b54feb9326147c4d14fe992e2250c4c2887112513f9e66c8fa69fcb09a44be46738ce6272c4ec866b13b93ee64e689db166e277a7dbcfb91f6d3f8e4b18af711f13f8612c82510cc13f7e28d89a89fbb05340a285489fb7044c07e4fd9887a13ca7ebc5cb12d13f5666c8fd392e21d544ec4fd18d721b926d3c73f070a369a7e7ca8d0ee53f366988fcb86020aba7e4cccd0ea225c27e3c30f1e7d3f162e789ca9f87173c4e64fc193c2162c4da4fbf8b1626ba7dec9df0b1626ca5a9c9df13a22d4c4eb4fbb93a2103c4ca4fb98e8a1d1c4ed4fb793c21d344ec4fb5924e272471289409f671d0c39d4fb1855e0ad418880929f57267c4d18b3713493ea64d689b3166e26c2289cfa90a0e144c47f4fa9933614744804fa793ba26d44cb89d315b627627cfc979130625d44bf8adb13013e6e49e8937128224fc56d893295831cf45604f8d928224fc59b893a9f13280c15e4f858082117c5fb4f83828602da7bdc6130bdd3de63218ac898cf13646334f7586e20dcc4ff4f7183260c3415b4f6f83521b3c2f74d9386a21a943b64a75835617bc24e8d9305820af46428413026629d27b5c4d507a6152a370c56909aa305c3b58aa3022a047c2a583d309ed1b7e36f86e100913da61f9844708fa0f8a6aac0411a6235527b3c73705653d962dd86030c1a18ec0e14f5d831e0ada74ec15d02be3a721bfc82d06fd3d5e0828336943f287c1d34f538a9e1c127a8c60d0af216ec3294f4f8b7618ec3024d3985f634e2796c25503853c9e3a589469e4b0f4c2234d098f3a3422025c5bb00953c8e2dd863916f53c862628e369e3f29fc3b7834f15453b7e3748ede8977208425d4f1983760b6278bc38b1e2b0e340244f1183760b3a77ec4f701a213ba776c6410832281a771c30b1db52f8632086f517c13b6e1c68ed981620b3a4fbc5bb13ed3b5e53987c69a9b0c1c6a64eb7951a1dc2759c24b0e513a9e0a684b304b20122733c38307020122720c5c30c1901d603a87c29c7f1bbc37680489c7720143e34e2f8dc61e843cc4e0f88ce27b2624c28f060631226f4c28f060635326f3c32f1be1375e2df8bc8851307d40f982290511374e378879a91930a3c18188c89b8b1d2c4b24da78f521e4a5b3c51b16cd367e014852f01c935f6088816a9ad313f44d64d57840e198a6a9ce791c1d1da63b48d529aab02241584d538562022455d4d4d837e1d0416a4d418e421c6c11a4d3186920d1c0204d218e6a199c11380549a3b344c47d82e711ed344e17e82eb1291344648482fd1301342e3aa875312cd342657586a31a031db43b58571187d33ae3a0838b16c5337e1a58733055e1db45578231091e1aba66ec2691bcd32c63b7876b0d471a8c61f4ca98eae2592649c6f70f29012e31c804a99171d244d54c898ea626c25dec2af177a0ad262fc21d1edd312e10c8ea6806b00d46844c43806a3d4a56fc03515bd299e01a8a66987f00d471f4aa3806a2a8a34ac0350d2930ae01a8c88983f00d46894aef806a2bba1c8c0350721305e01a8d9e982700d468849fb806a27ea608c0351ad1300e01a8d0a980300d46984bf7806a337a5fac035187d1a7e01a869e97d700d464547fd806a1ff2575c03515d52aee01a8aba953f00d454f4a69806a29a2546c035151929c601a8a7090f700d443d4a63806a298a012c0350049009e01a802694c300d45304041806a0102514c0351451282e01a8a0a97cf0a5c14d85cf021611e43e34be38c2606242e6821d052d2f8620d857897bf184c2e54bd18d1a198a5e7c0350ad6159c02045158a2a2fd2077c7c701de1f4a5e6c89905b12f2e246848f09ed2f2601a81931c72178c2468f5697831cbc3988b7a976708cc11882b6976302241878cc2971700d4505866094af00d426c804110f6295a45ec0350e820b5430488bd0c0928de08b8b5a91b31ccc39b8609198a095c0e141d786d61dfa09ac03516fe28dc50581210ed21a343498669026a2e0c679896912e6075c399873d11b1075e09a8b7f170633cc4b981d700a6013c37985a10f25075e01a813516fe28dc5058b8319e625cc346869312d204843b4866903ae1e543c9814d009212ac0578cdb0b82236615a89e717a5075e01a813516fe28dc505857312c62e0c67989730d2625a44b3811d02421a6c3b486690d6e1bc4375804912d618544b0896512d6146c2c081d7071a052446c41d792d6146c3cb814b03ae23664a38b7d11f2236463b8cc283af0a3c16c82b50562075c0e24a37806a2dfc3b683511c7e) (ReplayFast.packedGroup 6 0x191401481c5201a40e42518a1d044a1db281cc64513ca176c2e9854f07ca082c81c8a9b20a540e6245911d20723504533500d8e661d0c167912d012a4032896cc3f20bd44ae5388a8d0ca243e413e8f0899a7334c6c550b1805242c2831c3e520c544a648e89af174a253a893d0f91fe5449626f89a4a247137c388911b898a262288ccbdd20d309d488b848b07a613648344ec99d9226c2886d10d186e26823aec8d3114e22244cd898b126e25e428f875ca21b283461b89889d9330dc4d14bdd87fa2f7476491170ad23f5436e89fc9d93446488b4ec5844a19926adcd5b131110ee4b089191322252c433897484eb445c88d82751d8a153c1f28fab04ea445c764887b22363b141eb83d10afe153c29d83e50bb60fdc21d859b0b3a0124891873d0dee324c3068767049e4432891d01b186e26cc5e2898a84eb09d421dcec51fe509d688b8ec910f6166c2ce879d087601243748274a23f0a3c82f4ec9a2363b1488b854f07ca279481887471d9144763a18c0ca2373b1481e91169d8b0f5c88b853d0916153c29d8a1d1d8a094c024859d0282446c4f6803b044a08842be911d21f2447c20386410a9e0f9482a8a672243413c3d3511f87ca29ec31d87a720aa413e1e2830f209e1d44873511d999e1db288dd1170a7a0f5c1298ec50092167488cc5692095380e492893f1c06268a842cd31210a0ad415780fb061e024a842cf0b2109445e1e984d9222e152c6ea8f0b0ee5324e39e8c928d971b2c4b4511787a60f5c8838fd49b9f1d046e7511592ba2df44875113926a061c48d51118f8e386c14c510f8ca6424639e9090a21b092411a510b9c9a23ea7f5c993139e26c47f58b0093e327c417382e9122d442625284b30e51441e26c8dd51d8e44161298048a207271c49f892512ae061c7805101895e12cc3064ce999d226d2878d0f1134943fe857894e9eef275c4c08f77124943f615a80dd055d43ee2b089a2a1f3197c12986fc8b47014c2d150f790ce24b287ac98112ae273c4338924a1e725fc1af89549a5b34b44c58519133543be87789a0a1e315844ee50ef8ac2274a876c73921d7152c6ea80fca1d31d544d150e792c630dc4b250e592ee30dc4bc50e38612338443950e1922a25ac3728946a1bf1dac3b98a8d0f4d437607e85489d93276476489a2a1b71d444b64d8b9b1625ca86cc9710ac2258a863d0c712d9435e0a581430a9143563a88962a1a71d443a289709d8f11947634273840a09cc11a4ec588ca3b12868c58b12c9433e4a282f1130d360e6c18982a19b0a3c18182aea197258c3a589a6a19316a438850c792c225ac4b28adb12dd43164b790c38eaa275a602cc05126d430670685ef14f206cc0234c059266301449e50bf935e2df448350bd93622df448450bb8eaa259210bc711042e1c2a85cc97f1eee248a85bc9dd13a626d46028996a16b252c4ac895512ae2b6c4a750b38dba1e623ffc94b129e13143ff50b1862a037a797c965129e25e41af8f2ea15f252c58089548fff252c3ff89549e07047c781478b8f1615127f1cfe3125d41464f288790d6e42bc461896912c625bc8288563215942be19390a5215242ac70890ad0d96254a856c5cf0b9619f471dce3b031542ae4c1835f12b14296852894ca153138c08684de9fcb3f9449050a7936e26a44ae8e4d121d406680c8946a14b0d7c4bb508ba1163ee2851c30d0565094e32f82530cc942863a88968a13f426c360909d8ea225ba84dc75112d533c63798cf0a133013c37e5093a1261d8284bc6f3040a198284ac74b12d5424e3a588e898df1cf463750918dee06f4306508f831e0aba846c2b103ce0ad2845c751200142264af836b128d421e2a290770a9542167ed82b4a10715fc840c9eb20fa41fe3a5896112ca2ee44b5507d936a274c5808996a0f71ce439882d905a20c1466550799ed637e483bc1471fb541d60e082d8a0e714944b0507192d20d944be506f8b361674024504792e224a44ad898505d20d7c823506d8f3a3f52365c35f12f91aee36586c10d76273a365c9d10d96275a835c251049608d2834c54d022e15f27d5cfab186e3ea2827c9a9209e137a833c58b136140b64db902b8e8a26d27eec54d08ca012229dcfdd205a174c29d8fe120563e9a832c53d0f22197a82ec74b12c53e9e26c8fa6a06b0ba451f50338e7e2a6a7d3c4672065356e6ad88fe8a773fcc81683fd07ee0f4481a814d1fba14ec2e9854f07ca1e243c8878f0b361cec78b8039009210ec148860d1d66299c82e874b1f4d418e4f290510e9640c2830c9630ea226a282fc2b5055e0c14049505d92c62584828850912c9416e0908123056940fe028903ea0b30c0c80550579a623dc282ac9e520a70684828c4df12c53f361478fcca09f148c285890094d31e7c534504d934a242c57e8940a05f0c14805502d9fba40bc81a814d0a7a408481689fca09733346cc5005a00a25a281ad0351fb94126823874b128e25ac51f8914a08f256c4e98a3f125141163a58968a08734c41584eb384b23aca820c1bf0c1940fe0298394a05f3f74817903d8ad23f52817cfdd09160f941e983d709b240bc7ea854d0c1e3fcc0a6887b09b2153c3c7859b00923c5c128824b207208d40bb89e52077173c81b5039987e303281bc4df133d40d626c83d3206740bc2a65031934e30dc4da502f822e)) (q (ReplayFast.packedGroup 6 0x45363a8914b92c220fc4b1514986560bc41d051478ad2319a8a2c3eb16da20fc58290a908f6450e10d8d5880b3017c02c88d3081e10ba8a0c4d509dd079e090905b03ce0ac2411c1771045383e2e28e0e96eb171423383e316ea2fda89fc01d086144ee2e2913788ce089a893c74b12c118564e589d3132e18544d34fd99e6e16c45128495109616d25b4c033144a21345b44f338da23a125b4c9ff098e2da22dac9ff098e055c2da47bb8e32193c7f887bb1d6e13547e485690d1a082c3b9913509de3a442968f329f7f24bc71289149e3b2f3c26a88ed011e3f6275bc68f08be13341ff856709212f9e106804090ab016c02e83a68f77426c78e87191fe2193c7e490a1225e1a34105913b0842183c3a889630d1a1954380851b150633fc88687bb17ce153c42a85b10da236fe24a85ec97cf1d6c38091351d6e2a0c67b893117c6061c5f38e2490ab153c43d84e10b6616c41068dbe8f77449c890851b19fe2a0c3a8875b0caa0bec42a8f371f7e1de41b791370bda153c3dd913d892a16c289dc68d08be13342b684909d6f1e8c75b5139899a124289bc92f226b30fc3b947bb8a361f3c3dd82fb0a9e21ec2d98bbf041a0e7400f8d9b02f6074a899ca75168544ae42484c6a21b345428d88ce9f7f1d443bf910d0da2446278ec7191fe2193c8958fbf1e3a162c48e512f8ea2245278ecf1d05f629c48974f1d9e3a325a892c15f0a523e8c2dc847117bd3c76346912500be016c02e851b14e216e4463854f1e3944963079127224210842c5858f0b221f4c5398413224944c626385b8a25f162c4bc512b8e8a3f02436c5c510d9449e0d486d30bdd44963bb85eca24711ec2e55121802e00542f8511d88be124207cc0f91d4910fe30783e5175610fa88cca25068a35e44ff511784460662886cc5f01853fe62c88d9a834b069420985f09ddf0fb434085ca9c3705742dc4be785ea1a1c42c87cb01060a6a42ac18705ea173c71284791dde2f9c368885506de317c7fc485585ea1f3c42a8be30d0d2f9e0c382f51c4a371c0fd8be71c360a6a842ce910a5a3732834ce6705a5419e4b0851f12c5417e17d82fd11e52d1e5a3905ea0c7117c86f4719a01a412c7f986930b7a1c645ee505f832a21ec6414ba5974a24525a3c22f0d2616f45a38c3ea0ab0b6c81d8ce4a0a7275c5ac89928e33412c806869d0e323fcc2de85e5032a21ec4f68c8308be30fa38cd04b201a3fcc34e85bd0bca1c643b58c17045e21ea828c54d022e1a524f9c52d13e5413e28289e513e632d281dc089056d27ce26a89f2948b19a4522503984d61c42476c4d5011e23b281bc2f505fe23d280dca45053540362eb843e9ffb1b043724ff5878e0f2c0b383189ecb11847fa4add8b362b7238cc5bd0c8a1c6443486609dcf13844d445d38ba63ff26aac74d139d2f7626c846707c6197c25890f891db2f3c27b47ff89aa2f3c27b8f1309dd1e061878d548a7713bc27b808d0a65128e0bc81a502e9101e2308048851700fc4764275a0b6417a105c43f04ea445c2a7853b07ca101c637873d1d82082c2b48fab080e09d429d843f0e7a1e5c105879f222e1d9c43d8c6f1d822d8c2ed863b05163c22105c53b087e09d42038c6f0e7a1e6c1e985f30bee1bd43cb8ec116c6445c245854f09461364024820b0a9a03ec0a1804120c60fd439d87a90ca609f47738291031e34c411a4407887e445c825856909161e0420386410c7a15bc26c827507a6153407e813b10f6153c29d83e51f56415450e8a67187e08848904781a22e412c2b4843f07a215bc26c827507a6153407e813b009e014443d848b0a9e14ec1f285db0c6e18ec82a8b9114ce30fc3d390850e663d9437d8a1d0442413a251c3fd20d110fe5ee84a307a6445c24584d904ea44642a680eb10f608342b78407087e10f42a7853b07ca183c3ff8b5b01fa013c09d87810c9a3eac4fe8a1d03f2089411082230eda1e7c35b81c913ca44948068293219a071c0f682db0622279481b91250d6e439c8728c0515062f7c7bd85cf0cf605c470890ad065e4142806c9e5206e025407090e721ca38446b68c05150617b42f7819f03da0b6c8068c37126a23fc1958bbf19422c9c75c8e30a01b266c49b9013120130164d08c37135d1e064f2840707ca183c760879d0c921cfc3cc8a670d6e1e023ffcbdd09460f4c88b84d904ea44642a6856f07ae153c1f280fd00a21ffc87c8faa8fff2f7425183d3222e122c26c8275223215342b780fd009e101c4f2887b07ae153c1f286490ffe333c53390528fff101c32489e507ca183c105905514ce30fc6a0817720751e068949037186e444c2e745d38e9a419a251c3f707a613642e98bdd04ea445c2a7853b07ca183c88c856f0a9a03ac07e8051009e128c53489e5201a1e043cd86b70df2449450e81f9180a40cc87387ff21c9316e62d899a8fff1ffc1af83272246137c1cf901a980b279487390e5180a0cac193912309be0e7480dd11b0b711e062519117223221ec26c85d30e66406c4fe8a1d044a1e0280dc4a307ee14ec88b854f04ea2f7488c900d13ca0f9426f901aa01b0fdc1f2860f0c8a3b043ce873f0f321adc88691288947445c88c856f07a6136413a854d01fa01442e9912717ba445c88c83f70a5e122c2e985db07a621ec2b784d904ea153407e8051009e44ac09d8b5b0a76) (q (ReplayFast.packedGroup 6 0x120c3e0d0871d21005638c80152141075e825871904ea192c3268f6322a5032e7e7845f210d01f62e6872d0b95005684d860f0e3209d4326864b084240e400a87ff0cd207244178a6b1de22f4c26d81d70e9a00bc4848bdf05ee056c03e852901960fbc01087c110712f4e0e481d717a6158c636482f8c1e1c6413a864d0c96108482590390ffe19a40e48a0b0206314c8aa81d78d822a0c2e68bdf1c221c343858ddd224220bc6538181031208ec25e80330f9620e4420881107de104c0eb81b498a7183c4a08da1117621f42e6870d1ada329c1098f911c751ffe3ff8ff297a729ac5e98afd18d92f4e3a6890895ab241c2a7856915fa26823ffc20b0e3209d43258ad517a600f422f87fe97a709d482590df15ab005481c904b0a9e15a486a8751125e2bf447c4acb91a21344253865e957b24bc17b88f883af173439680a718a1005684d871904ea193400a83130c96008c307915503ae19a463141d783ae4554360871904ea193432580150626008c3078abd0a5a2a0c7088ca721aa067c5e9866b1362162c6288f330efe025c528835d1dca255a55ec2750e321934325801522aa075c105831300462b2c8a089e518da3fe43358abd136212dc2c58ad518a12b2e0eb91550e3209d4326864b2096005401186c1072e0724307854f0ad215b443d820d18da146c7089121194e2af425b84d10e2216c4249823b1931075e8aa871904ea1934325904b002a0c4c01190390c1e075c220843d194e067c5e9866915962a342b6911c9597329c0cf8acb0ee52f4e3608c530b992b2e189887b0d3609f40f68c6b1439075e38c82750c96412c00a81d7151a0d3c01a856d08be082c3ffc491099243e439a90ea83af455438c82750c9a192c01181d70cd23fe20ebc1d70ee6412a0ebd1550e3209d4326864b209600541898023207215b443d869b04fa329c55e819f11a213440f684a718d6198a00ac1d71aaa09d45e983290c1e1c64325903903ae3bc435d8acb0cd208cc1c98041091a29ac2e687ff001a06040c490110c1e0bc47bd870b002a3ae402f882f0e9a26c424a89a31df6366a565c2750f4e1c64326864b2072075c82580230d763bc43a8876b159619ac4b64ef989aa318629684ee97a7075c6aa871904ea1934325903903ae3bc482587a70eda19a435d80230ede2b2e2a7856910f608345358bd31ff23dec5088505002a00345654bd39142231c44189771302146c5b88e5309bd2b2e3a689a31362162c77c8efb1e6e1dfc1b68df083af4554565866903ae426a55bc4d5156d075e38c82750c9619343078bd30d82008c307870d194e075c6304acb84ea1e9c565876b2095075e360830b0ea2257c4a389650b16075a8aac2752139427e3d3876e9ff31b04307870b096e2af630786c1087e2af26a4c2f11a9137be5058772959740e4825871904ea192c326860f0ad221ec1068ff922aa08ac84e8def05b60c2c54b909f159537be0118def03d9455e4bf82f1127937be84e8def2135455613a904b0f4e15bc6154acb9c221d4444f896b12be258c4a385ef06d62e6c0eb81b315953fe613a904b0f4e21ec2b7822f18552b2e5658ff8a2a71e9c5c15039a0723fca8a8c30d069615b443d818f04fa3f247e681c704aa093c1e38763046940e6825903906961c6413a864d061a192c3078f63229b2cec3b986690b9a05dc157873922870d2c15b913188ce421a59dc30d069615a443d856f031e2cea7b1c30d0696008c89887731ec6282c147808902ce04947c18c76a2632e0c1a5856d10f61d8c0c7827d1f9209cc7e681c6a073412c13a8fd98f4e2e0c7f94f638ee63ffc0448a0a97072e0c5bf4ef18e9a275a5bbca03058119e633c85610a3631cc27082950ec12bae0238df1104240e215dc2bb0efd283e539841285770d740cf809705763b944ad47718232046c158471f8ea223e2366c7a30ee20f3c0b38aba84eb2bac53882748ba714b47b142758ba61c644e68aeb04ea1b34194871f128a433c5d08299125601c421f8e910c1e19244cc875b112e23bc38089a91fe61954778855f22851c7e13a8aeb0ba61c644e686cd0e3e3fca366c54f0ad215b461f8ef084eb2bac13a85b58b6a1dba13ac5d312e6261c38c89cd13aa183c2a7856910f626a4106851b1de209d433a8b770c1e146c45a889711de1c04210864912560bec7b786cd1f86057419785b9141e0e8a7e1cb0b144a1f3c425815722613bc64d48973130e2514195914c84eb26a428d820d0a9e25cc3ad8987139a275413a8b7796ee266213ac60f1352146c2a789cd116a225c47787010842192449582fb10ce257413a83ed224a3f0c272890f02ee01c481742758a9e09d479b815d065e16e41d1849706c2283e1b18a0e84eb0a3c3e588590d0e17340bb82748b6b1c6c3b941a596162894778883b0f5a212c2da858d03491b3636685ed09363f628a6c945219e20fc14b8999030e19244954aeb8ba6407a3fec56915d61dac55d87fd022a3dac748514582ee0a727e4c30d031e07b23ddc2f11c01174e3dd86491f92174a38fc68d041644d45bf871f22393f267e487bb0e324284324914d0d1a082c8a284d5153e1dcc3b583290e3e447489a8a7d0ea23804178895ea28b19543ad86490e021d4444088c320ce25848a28962a28720fc5828a650ac6450a8a6c54f0ad245328a7cb011359) (ReplayFast.packedGroup 6 0x4740918bbc850321b47438799070e409c08b8fdc81e70a0407680150dba1c6c3468669019203cc56e87930afe167484086490f1a1d2c265904681e71cfc07990d90e96411c324861485030a040768beb002a1c6c346866901921354504878b0afe167484086490f1a1d2c8238049118b1cfc462478d9f7e25a23c5c4d50a8e03ec3aecfed06ad0a0600a86dd01da1c6c5f5868d0cd20324307854f0ad6075c0798add0f2615fc2ce82810842192467b8c210997231402442818c2a1e2c06540f38e02183c39f80f30842192414040f38c2a032c26590450ec203cc41f829512690d5e26a85471fb613da076c01501da0d5c34886dd0f1d0d5e00a875d01da00541ab86910b3a166c5e7853d19e201221abcc670c1e00543ce80ed09aa082c2b5835716ea274a1abc60f041603b42b584d516ea4252079d0450b9a1d2c3af892f1e02251a076c0ed0c92005436e80f30f1a066c56e8b5f10f615b413f84cf0e51066e0cd83568f1b005407980ed0c9234b40eb80cb0eba15fc5ea475d8dba1e4c3cc84670f19132e3ae8e7d20b903ce0768649002a1e7469680cb099603cc2bf81d717ab1e2c58089d28f172ee484a46918b8a119c88340f38dba03cc76044cb802a1e2413acfa718cd03b600a864f01da383c36e87a110da3884265869104ea1e52348c72f212e01221abc87b16bd03b606480ed1c1d0a0667b873f184103b600a86dd01da1e740cd8add0f261e542ce82810a7a2d7a140d0210091066e01d86dd0e5e2e2c1128b6081db005436e819b06ae0a2c076828115ba1e4c3ca859d20d60122140c72f0e62119c3c540ed802a0a2c1ab819b1a8208148378c668193005436e80c909aa03b438d8beb0d2215ac04788ed1e3a13cc1eb83d30c9e199c2a58b87022a1e546cb853281db032410580ed050223b601d88ec8503192410584d5002a0a0422f85670f810a06020827f0dba0a04150c22514390a060c790cd046a08140e380f305020ad42338cda8503023401381ed054228ba079c72f17a903b610580c9002a1b743278eb713e603cc01d80ed0f4221b469882811c4205a42658bbd84ea0f2a079cf1d008103b600a80c904161b740768a1b01e61e543c985c520c9286e26a913109ed03b63978de101d903ce00a86dd01e63b043c7c5c5194503ce00a87891f4d03b639787330e7e19841118bbc8193005436e80f30e361c745f586910d1e0324436834901da0c3454983c702320e1c0b68add009105b639982b081db1b74076816d033221b43c7879515ba09d23c7c7310e6640740898f030f1e151a0b6c349023a0f3c1e58b5105b60d7482440c9802a03b436e80f30e361a445f58669189e192429780c90196185469283291c8e075c6d087950f262e1c2bf859d1d4a025c635816d024a150c50d4c6b862231ac0724ea5988a2e044d04e4789b244c26d0c7310e6644c48464d978e6602247ff40c98d222fac38d86dd019235543ca87930a7a2e1c3334d5582461ccc0f34c6b83d20ada627c60f002a1b74079871b0d222fac3278421189e31aa692c76119331d2c86c4c6b833231ac26c85c508ce421c333854b170e04543ca82b70e7e0c6a635c08909b2171423386670a962e1c08a87950e660ad2627c19901da1b740908123056e0b6c610873f0f2a2b7478b4c21a08e42548228a830e96448446189152266251a436c3890b3a1e6238cc4d910d909d61c3804883af37144da40f3802a1b7461040ed8f3a2e0a065d127132d0326091873703cd00567f980ed072e005438c89cd13aa09d44ef88b5112e23bc825875b0c96108432681c90c1e14d432a81d7128a032c3348a0b020615bc06489a909aa03cc2e6818916d610fc27b8dcd15ea391c2d381271be21c2c38986c3189d03ce0458ab6819317340c0818917be01f41f68a250066203440e883d0faa2dac135870d0e261b0c6f880f31d4a0294051841301912dae36285ef04761c32065c0ed2096082c5b584d50ad2032c27b4b6b802a075c4a2904b135231ac487808105ee2dac4a2890f1d2a26a2635c1d701da1c6400a904b04ea192c3268c1318d60c4c011820b1f9e1dcc01e911d077e11047c34b6b96d64092636c29b0b92138a635c9df13aa21ec106860f1352146c4a2854f145a02e41cb89cd116a225c47784e1010626dc53c8bd319fe01f45128b0b0b1a20bc3d689ff18c706bc2f74bd390d613fa417c6c50e0634944ff41d781da005438c89cd209609d4326860f06960c340eb914c81db005438c89cd13aa09d44ef88b511de412c32584210c9a072430789870f4e20bc4ed866b0d7203b44a290cf166e28447bd870b02ee06040c4819f098612f4386825d04c22f4c1f78831136e314e40587cf165a06d25e9c8b5112e23bc21081c90a36366c6cb890f004607b4185895d165a26da076c9df13b61ae44e6866b116a225c47782930ffe26a45b886750e1a1c2c5e38a2104c2099c25e817103162004403880b10761eb43e787cb036a03b4209482f930e27344ea89df116a23bc5c18945219e10fc4178669141628445ef81030ade25cc195902500e229ac74889a894d701ec396482f970625144e6889711de10840e4882f121e14a46cb89a90ad21daa417c82f135215a477c482f939a146c3b58b83128a22d4477854f145a25cc6bb8b170e5a137a3ffc56909aa1dbc3b58c3f091a)))) (q (q (ReplayFast.packedGroup 6 0x79e30789e512e223ac45988951d0e1e643c989b51b4e256c53c8fd5054228246d08b93130901de015897101922774078864d0392192c00a81e70d6e35541cc895b09b6274c4e588eb11662254210860f087e35b42f785ed136a10445c98a51036601dc1b98bf918460bac4a189f3121901de4e588eb116601dc3e7867d10620fbc5ef43998e7e1e5c12c8f1483cf135401589cb12e203c4064864b002a1e643c989b506ba369c397895b087e2f542b381e71b4226141738a41121a14b44f984f51a96250a0f3c65d1fa900ae06480150c1e00ac39f875f13ca079c35b857d19320e620f3c0c90ebe00ac7ea87330e5e19340f38c668ebf3f5400a80c900561cbc39f8de11c8e1bcc02481270d6e1934738875f072e07243079093212a1d2c4b4889f12de230c4748b6b0c161c34385821904d612f46264e718d6e032430783990ebf153c6334399a08a424c84a874b0ebe448454185ed12de230c4af8965128e10443868399171d391e00a80c900561cbc39f8de101e2192c3cc8da11faa0d748228e47028a2bd42a790930e961d7c21f895f12ca251c77b82e7148224bc4f988f89c8f3e9c3ae4de180a21d742b38fd50de219762328caa8057005407887970f26096435b835d0c1e35540248389071a197401590950bde1d2c2f688c312ca251c2088a509aab1bc47ea4c1b827e0524073465d8e96257c60d894681e33f54307865d0d6e03c44e989cb0bda10fc5754c7396de19f42e682130e192bae20487188cc7020473140f1819203c432e87a9072e183c84a874b12c6436428d90931ce21adc4b4888112de230c4b1860b1ada19e410c83408cbb03243d480f10cc6193400a865d13a6272c4b88da10f361cfc4ad82a118cd2a4618690428543183c4d389b50a3629e439788eb116622542a7828b054240c40208d55128628f672982e1052e0c845fc465d81921ea4078860f13ca15f61cb874b12d222044b788c312c6436463986791dde1384849821902160d020f3c60f0a9e424c19482a10afa079c801874b12d2258c33c892e8543117c51e40f19faa198c064864b0c9a00543d4865d18ce36844e9860f12e227741cb84d509b610840e48bcf041a09f46f086b70de60124093807712b60a845484077936a272c2f684111ada17bc47588b3112a2e6c0d98a5114062bac3e780f1100220c403783ef00ee062c7e24de1979e36843cd872f226d197600a80c90c9a198c3d48de10cba42525ebc27d078919766338e470de601245e7827d0cba32d41898165078a0a8611982a08cbb2f3c13e820d0a9e049c35b839709aa0724307909306522a4432e86690e9617bc4b788c312ca251c0d9870d21823d2232ec54f21260ca45e7827d09aa183c1058bd70cba08d40bb90030c1641125ebc6b70b8a2f5a548c307078a04ec5484e478f361cbc6339137179d37863d48da1870e1c6e1c480488cc73f5402880c9002a1bc4232871b0cc6378465586b50e6a3682710d09513a5378601e848f21b9198e38d8465002a1bc4029865f0cc61cd41038da1851628226a0c9a7136a14344a1471b88ca005402884d5141215342b580fc8dff1ba41c387988193032432180150dfe166c2ce8d410d3a1e745af8b6110f615b411584cf0e361ca26a0c0c90c86420c37fc0c9201a005437f869d16be2d8443d822f17a316fc2f246ff802a2f4437f87990dba3f5237fc6ff1fa9316e0ca8bcf0a75313e87b89108dff00545e88ec10e5e1bfa5e8c0c9201a00547ea86dd0d162f42610c2fb162e357c6bd81791b092f5657a8e91028a3f6a5e8c5bd1fc2198478385e483371a340cd4bbd84a22f4429e8f9285031e7436e868d03361e4a077c80501dd03260648a7105012dd61ae87988f1b1cfc75e405991be0164465467794f2193e0548a268b6b2dd44c744cb8e8e41f20d2ca510be103ce87d89d881db03b44d840c9802a03cc14087fd0192279426584210c92193c2bf860f0ffa1c040d285b517aa33dc88689691102227c4b5896d12be25944b1878d122a24bc8028f370cea29e433b8f6f181e13747e141a58ffa1c042a7887b041a364c5ea81a4974321c448d41a599ee44344b48881113e25ac4b6895f12ca439c4b18915125e3cdc1f68a2d14f23dbc0d2464f8996192400a80f305020324327887b0d4a364c5de873f16c20ca4881875512d224545d0892e977b005407982810cb6132c064864f10f6364c10686490ffa183c4f287930d6e1ba45de8bd58eaa24fc4c0892510e2271a5dec881113e25ac461896d12ca01244b18915125e049c53c8f6f1b8e361232dca530e7e196a265c0f305021ff44f280c9099615fc3c5c78b1fd52dd68a789c48b6b2d7c35185b495bb394c58b478b8eaa1c764b589651602258238dc6e90091132e00a80f305021ff4064864f0a9e132a38acc5b1341196e02880530dce0e3c3cc464f8c9e1cc41c8464f8f261c545af44cb89961d544e389a3107e264a265d14b12d10a060648fd483bf0e2c3ca40f3819241b400a40ed9302242452589568193005436e80c901da1c6c38e868d17d603cc00a886d020619a430782810afe166c2658049070e1e5432787310e7e279468a81df0652349445989cb134e250c4da895b09fe029c03e41df878e0f2c7fa811103be152c32d825a8c9f13547818e9109e610f4299864f02ce185618983cc8997) (q (ReplayFast.packedGroup 6 0x31364b48b7112dd03be064864d03920254325802b002a183c07782931d4a39c46e585470a8a3134227904f1d82084414a8755175f26041738956852b08443aa89c713ae273c4718891134626044ab8baf06be42a467f82bd036242b2108c96912d625bc4b6866b166e2dc435c82950422195a760cdcb1d22174c0388ebd9a3a03b6076875514953ade4d786b91365292e4af894712ca292c47c4ea58f3e0c3466f87929ce303bc064864d005621ec1a8818f219a08342b4854f012a183c627c9e5189e3eaa6cdc4e112c5313e14a8755175f003c4e788e3115e26044d88baf12ad0a560078969113e25ac4b788c312c625b44a389650cd61ae45cd8b6b144229e46cd8a510b1a13fa077c0c90c9a072404a864b0056005430780ef1b960e442a3879f01d619dc62689e913ca39c419487730cd2193c4b4896f125e251c4b28c4f14220a54053806e9ce327944f4864f12c624bc8008e71161f137414c464f8eaa2c3c4c0895706be193a72dc35f1b3b1d544ab4c4f92d2227c4b788c312c625b4497895f0cd6396a626ce4718273c2c07e8b7587261dca077c095019200ac2a7856901de19a44f28fab185e2c3c3aa800f138e275c47188af1346394c508413b80a2403a077c02b002a03bc3cf89fa81df00ac43d85690a9e032404a80150c1e14d4077889b13d22a5c73889e51f562c3c09d898312fa228446389771826260209dc54f1ce22c3c09d832b0ece2dd41d18855162e313414c489b8e7e0e2c3cd40ef805615a42a780c90c9a072404a80150c1e36740248e4713d22a5c4f28fab189e153c2b48e7110f614d409d83290ece1e645878755162e271c0c080ee827704ec44d893f127a250449b8411178d39c64b4889f12de230c4b1896d125e257c335851b145a396e6ba807c9c8f1cfc1c6879a9b3b00ac2b78460989f260c4be88a1118e25dc4c08c131261226e617800f027624f445d889b125a2e4c49b413b985e0cac14c8c4f214a0d8c09d4c4f962e0cac42a83a3189b1d5408289c7115e29ac4d14c2f801e25a444f896f1186258c4b6892f1827394c5b8446180a211846174ad5a29236741d3413992d2220444f896b12de258c4b6892f0d72146c3358b7116d606047bd8a2d0271025601580c9012a19342de8693201a17945a388691439282658b8c4f127922764b5896f122a257c1348a08812b00ac04a900d0d26175470740958056005460284d9012a319a33bd0852281025600a86770de61bc4064802b0c1e153c2b4887b041a1a6c04a8b831bc2227400a86f3038e063c064864b15aa0b6c68e802303da091c50e4ad58192192c00a86f30416071c0c786b70c1e1c6450e84090872091c2f681ed135e25541888907169a25fa44ec6b712d2220444f896b12de230c4b18049128e146c0938f7b036206cc2f68d9b097a126c2d840ef85320d741c783a30c9e049c08280ee812b025433b413b945a227204ac02b0ad2183c00a887b0d36082c2b786f30de21adc064864b012a304c024887b0d36082c30784670e32153420484370872050c09d85ed01c22b52609c93d15d617b233bc02b002a19dc602c79f182519de26c867695ff44d422f865e81df2a5c72d88550742312c57f893b127a250444d8935126e062c1308cff14f203ba57fcc4b10aa0a6403580f70fe61fd43ef88050f6e063451e8e71115a26845358c04947b11dc891467780560724723867718ce2e0c3b1820b1ebe1c6233bc0150056451c30786770e5e31342338dea8c9f0cac8a4864f04720c9a44ec89d126224b41af8afe913b2a5c51e8aff162e42941af8d7509be254c44e88bf0e5928f64be897f1142231c4a48a3d12ed31361c8887b0ade30ac1128b8a8cef27944f485350eea1d6c32a8c4d0f261e6c33b838f1f4e2c9257fc20d152e215472d81771d4a24ec49e8941113624d449b892d186e33fc53c8e770b922bfa752c855041a4524195825d07460a6411a810503f20c9c07b87f30fea1f7c3db8e71138a33fc4d04e71a24239c426f83ed0f6a254c0d882bc9ce3267c89280868cef0d7454b82371ce2151c075864f12fa25fc45088c7129225dc498897917c60afc6bb8cff0ced193e54b88551cb6312c752893b127a226c49a8937125a33fc53c8e770c9e0afa752cc4b10aa452419583a305320c9c08281730402206440b88130f96201440d818d04da19ec2e583ed134222944cd8baf129939c61ae854f10f61d8c3b3906b02ee396c4be897f1142231c4a48977126228f64bc90e514f228f272dc855162e24f444d8937125a29e45c74e479a9600526f0c87b0ece369e0c790cc9a97352c6334d5584c236126a5c73f1f4e1e6a64cc98306562502626c969110225ac4618963125e257c3ac851b05e233fc5f18d750f6d2fe64eb89251c6e2602059c30501652eb62df85e501fa00ec0cb48e996f2257a145c051009e1be2015cfd511d200ac26c8c6705161972474c02b201a23a2504c9151cb6251a474c4d50cba1a5c6b8875f8446287232ec46718ce414470745d5832235c22beca030be110fe870896b12de1ae44b643998e6e1754157434181e22eb20f3c8c3068103c6232822680ef35c4784402b81e2032432680150c1e00ac4ee8895116623ac4e989cb12e201dc4d381e70d6e35b42f785ed1aaa0e644ad8b9b036626d42088a5117021634150cc7313fd) (ReplayFast.packedGroup 6 0x4256233866698a718442f685ef211a10446298830a11b18445068d6d07dd42167548b0aa103063414b4e7187560d2c73882aea01b1a4c5a38f63201a1792124c1f703e609240e34cf18a7a21ec3b18cf08d471e746c9887b0d462d7a6f2c5bd1bc941f61c588c8a0f329445104b2d965a3cec27e81b10bb941b61858f10977b2ef476f506b939a1a4c4ed50659e0e1982612c72b184a1c9282ecf0b0a953c7635c8f1ca0ab1ae44d142ef86560bbc43888f2a0a328b403e504989121342737c27d032240725a4c0831691390e67f8a751cde289253ac67d1c85185e30b8a749ca7185c72950438a16354a81cc28f2259282603b8a089d3b15a481c452b80b63a72063c52b018d2ec61a48bb08d771c0435d4f89857e02a40538f889dd7215488c4bd38a0e2f4a5b4cd1516d1394e2e88eea9aff38446bf4d53801e394a108d0370421316e26a8c5a9a4b1d6c69245098a12354a33bc5690ced2dae3088b6a83cf22040f35039a0f23fda1e0c3c121c53a760048e9ca06318bc5ab4bb180762ec279cc5071e7101de03b8e468cb71e7432d4a0589b22812813d05519e928562a88a149f9309f47e446bb8bd21aea598c5bb16612d8e39e8b628dff1e8437f4ff78ad245024fbc3011fed11be3a089f688a311bc228502589da3d627a5c73d1e95310e1198c42a043289458589ff18c61eb280ec3131171404657e85b10b7216340b0500f9bba0fc2805c7110b5a0e9a802c21304362cbc2d687129af30d8c6bc5001962e05dc178832b0532020c03d88a711a622247fd89ad1b1e1d544d84ffb8c322f8c03e81810cf6285a7fcc0830ac639f27fac5bf0bc5363e3498d8e9fdb16347f0c1570b65318e3628c629fbb1b1475c85ee9fb71b0c4ff4fc580f633fc5f18181142d3e9e7d38be3000a02946c246d386da1b4c3bf4fbf8c2633fc5f18a7916161f3c367c6cf0d0b06cc2f7450f8d0a143a7d3c61319fe2f8c6ac807c9e1316f434985df1e1217827c3c32b10293d8e2de8693168e1782768c4091da1323e3b28c8f187d349e28989b312163ef46934f5fa17e25527a4c4830d5d3c76335885c9013202434e8aee9537064c0fb81f304ee071a34bc5bd1535197634b865c9e130f4c129c2531e0e1992781c13b0f352d3647d835f11ed0b961728b4c9df3044c0494295852a25ba778c91d1c2626c2760c93b0cd624fa752c93b1222311c4984e718ada21ec61f82310ed9391e60b8809187d35f688e913498d7024c5d946a38d461dba627c255038d30be4ee86c113c1304e02890989787123c35a46bb8d761ae44ed4bad87d62662535c9b50a0e265c1f590b690bf26cc42f89a4946f05dc038900a90db13542b4839090131a9c2b6876a8ebb0a2c436464f8a8a28dc2a6443f8cde2c2a0c6c08314d503be404818a812b029c15f407790f61d8c0ca85e4805713640158015019202540778a6900ee0a2c0c6864f0a8e2eb4785875d051e10fa5d6c0c9012a01dc14580150c9e00ac0778547031a403435b8a690c1e2eb433488e91432430c5bc8b258eaa2602474c96f11d22452327c0c9031a0054015809501de29a421f801501de193c555c5bf2065193e00a802b01920254077900d00ee0a2c09c8a69031a21ec10686a913ca153c35b860f155617940bb864f0eaa2b5649f8b171301193e4b1892f145a193a555c5bf01dd28663aa89248c9f220444f896b12de230c48a8963125e439c6cd8dc71bba2862108c26915a9063601580c9012a03bc03b828b0d6e183c323818d0a8e3c2c86387730cd21d54829418d805603bc806887b0d52084203bc02b002a032404a80ef031a01dc327475d8ee62a8c2ec875c94133a444768aa310032aac3b9464f94d210fe21f875521e90a564e8898312b2219c493423995461dcc2f2822f06a901de03b80150a8a391c14a418d802a01dc015854701d6032404a80ef072229a480685c70392191c11c818d0326193c3cd872f0e66179455187650ebb044c15a464f8c8e403430780c90b8e005453480eb0392063429d852f1f060d745928fdb1e1631ac68e82f30eaa255c325c9b1148224221ccc15f12110bce4b5896f12c225b472c8964831b3e7c86390b506be063211cc1c901d629a42e3873f1c8e1e6c7ed835d031a08060c99058831b431c7cd8f9f05e20cac58b914918960c9c3aa8173047206341008813100101de01580ef201a21ec3548077032a2f4203bc015019200ac04a80ef201a01dc179887b0d5229a4307843f07321cbc2f281771412260c4bf891712923fec4c043998b7e3032179c56f1c8e226c230804880ef21ec3548a69201a191c0c885e50e5e1e4c3cd876706ba41ac03b825d03d60e648638f9b22923e7a14ac89b080d08460c88bd0827315a41ab40ef89b20324325864d012a00ac00a860f01de1e7c60889e507221e7c608854f10f63eac1a681391676008c8a84139985e2f0c3aa893f001e271c47188af05e6268a077c0c9012a03bc145864d0392192c30781391826151c2a280eb1fb6113c7c1875d13ca0844149829505b634746be8c76842327944f4864f0421304e09c80c9012a00ac307854f0ad221ec1068c4e8273032404a80ef051600ac09c8c130a8d04e615c80c90c9a072404a802b0c1e153c2b4887b13ca3eac09c8add86a2369a09cc1390eaa003c4e388e3115e24fc4d18add1301))) (q (ReplayFast.packedGroup 6 0x1f6c3e786c31d090cd626d856909aa421c74983e5017233ac3ad85350c3e016458088a712f201244d98965126e08dc2628bc505e210ac21883351af610343dc87d310a21efc2b2801d08f6348a675c8ad11be25fc4c889af13a224f44b59157009218bc262832b046e2f146bc8299021a10ac6d9840b1ac932fe30c861f1329328e13f818f03ed179e0ca85e680af40f42f980568d6326144a1819712e1015e02b8ca309aa015c2a280670d6132ae55180410ee608bc2f046b187a61ac2651cfd510db1e7c436488f80b2223c4568991139e26bc4e889c5098a19ac5e28dd915ca1c4c2db8a3d0d7a30460ab8f2881bb037402447bb811a0ada02bc5f300ad037637487a104f6309202bc0670b36107c06e87bb0a7a015a3ddc7bb1fa91f061888bc88f7703745348e9d0a660ff426a853b1d22022c2df823881bb40f42ce80670f760f947b587c101b930361c98e1681bb279c06e47c19e162dd466047bb80ce3f9c03384d506ae1ac629d90c71f36065c7cf43578f3e30420cbc32b0f7503763398fa90b9627144e4898f15b6271a033c06701ba044406e86eb197d019e06e8067022309d463740f18dd61cf43c98c6f0b822f3c2b480f109e21c6c3d4406781ba1bac2e0873d0b3a41bc65181971fd2019c08882c788ce17048ba8ccf04a23b820cbc59b0b3a03742e086eb194641bc26a81972322119c655854b007a33020cbc73d221e457206ec73d09aa065c06e87c10b761cec1ab873d0dc61e4c3cd8a070c0a1e841638c0c86af0d5c3e085bb09aa03740cb86b10a8a2f3c1fe914e8d6316ec1e985df0d6245421abc7c10b76065c26a856914d215141e983568f8340f43e04cd98c5e263a606c73d0f363c0c2e19164940f1cf48c247c1832e037426a854507a614ec7ea84d50a8a0f4c39e8bf310da1e7c749813900e2461435b85c307b21cec1488a070f8219a4760877306522f5667b82988f8337d47da45d78bae082a1abc4d50a8e14ec1ab80fb04711c8639e8145071a15342e183d91d2d17ce3fe8fd481bb40f406e44f18e7a1bdc5b184bf8f260e1c3d440dd9faa13540cb854507a614ec39e8ff71d262f5429980dd0f3617cc6758c0c832f1f0425f8637032d12fe3e087fd0b3a166c2bf804909e2153c5e7820d097d13c63e0859d0b361b8c39080491fd2463c39e8111805213542e19163198a1814843854b07a2070427880fd1f0614ec18a85330222037a390c7c10ffa15fc390854f179e083483784bf93d608dc7f480cb19b2345444a88b3136a26142d985b11fda057425f8d2a9fd31e848bc4fe599b23fa44e54721a0de1f043fe859d0e42082c7b586b301f91c863e085c30c7e1b8c39e859d09aa14ec39091791fca1e5466382550c1a0f64843854b09e203f4299811121611c862e1863f0ffa1b8c2ce873d09aa1e84390878919ee464c6e7860d033e33647a2519387b217f42a5825b01fa00ec10447fd8f3a1ff23e0d03d0f81463e39e86f7037a463a0cbc3fd032d1f062e191930b3a166c39e84d522ba458c1e887c0a32740f48c9519999b2465e4ee8bc5132d464e2cd859d232601228cac4830ee5464e2e18fd50dee1cf426a873b232242446e7865307fa14ec148519189aa0f441ec90871d25316e0b28b96832f16742cd873d0b76453c2f1915d18b6065c8378a63037a3d3a8c7c5c30c0946364be8981122e384c498518b978a263a5a6cb4d11f14626438891ca30f06f42bc51858f3605142a683d919893c0e37a8f02a0a70e2c83a4fe58716324a6fac62d20a61c2c3868ea51fca384c6fa4edb923a2e8c48c4ceb99d61bd42fb8edb0091460e0af88f891830a44517413b82760e3c01c88c0a30313548c04271840a09c412d5181a10e13ca8bfc74b12bd3bde3a58ef7125d45f61e983d70ccd0f861c78791028a15341f08c0ca2f7166c5605179870e324a7a6c6ef1e99458e2549162a2ef136423388f0a217442c4bb51758dde199a230c2bd12b1045e2a68545022e11828b9c6f7083233128b8c4fd129d45be25784b30c0545b627e89b2a2d726a44ef89db139a2c444cc5169935a254c43b8904a2cf26dc4a2895d10ee243a655c467195545968ae803914c218128b1c3d922b9457e4eb915f138d101e029805109b2101c2a251618c12180c12b86fa9c07106446c42e393020b8c701485d929621744a9515f91ca264a8aec6091132180a254c4ad0952180a8adc3d111b1456630e8b78a21725e48858948940b0fdc502515587ee34f2701ce03138d454e01381f6a2a3453c2ef84830081453e2f182310bbd41763b7834d1e9241728a6c891115e238c51348db911a22ac46d8a26a297182c4e642df85be2e9a8a0c279226f06ec0fa51338ade2aea896c84d098d44960cf817703e1448e2258449090a134288ec5cd0b9e19a41f28d7ca233082c6be510792c23abc48a50fb87ae1122760cec1128143de4a989570cd6256216ec92d129223dc16e8ba6a1df15bc43d8aa3192143ae350850721de138242fc85f13b91ac601e803b0d613ab626684468c37186c7564ae38a9e0e841d383290b5e2b8c3b950e7867237c27b9c6690a9e16bc3b983291ee543961b38261074d438e2628f290e2143862b190dd82b616ca85fd0bf0b6d43060ab85b6a17f1dfc1ce87109c37386c51250ad881e23925b4c15f1ba22da284cc2610e19) (q (ReplayFast.packedGroup 6 0x258a3ebc7d70f9a011c7f681330abe421250dc9e5046e279c862878b915644343c589a3112222bc4d88981138e273c4b68ad51ff20bc41958fc505311e2e886878b13e619ac5b88b371c26181c2e88a1b114e25944bc818d1a91286e0c08e0d1702410c5a487551ac21cb44b5880d014e06d4510478b914a266c4bb899f134219ac6528b71166e1ae40c08c5283071cf410880570f16060a504c9c713e71d544b4418383064312212c75512dd060e2bf89e5221a1bdc212818311572c3449f41838306224445789b11302271c4b68ad51ff20bc41958181031233fc8884183846e060c32081bd0af2102427e90ba830733dc456888d115626b44b4897d12423cf46bd8183184237c435e8e36915b2dc43aa82ec8f1718e48b9462d8c82461a2b3c641037a13f42048578884b1cf44d18935133e384c2b3891a85bb13f44cd421180ae27942bf878b00ae15fc456854f084a46642dd854f0e7a136443d856f1c8a1cec10885bb0dee1cf48c786051a7a07048ad421180ae16742dd86a90dee14bc2bf85d70c7617940148177045e21a41148c170f12096c0e08315185a41346ad901922160b741af82111db51096212860f231e18b2212c9e51f5644342d88d331196109450489f2884b2654212916c941319ac8c549f394122f144f989329413265458289c893e7462c5e28d170b9a410c4c548cba2362692456cfd50e7a167426c86f7115a232c3c48255132e18ec60b8f511e160f642a549978ede30343b548ad8dee1cf48c788ad0b76180c1e88d3c915b1cf426c8b990e7a167426c86f7132e22b2465c73d09b21bdc46585d70c7616ec11c873b00760824146825b132f070414848cb8e7a167426c86f70ca606f45cc88ad8e6e18341ec854b21da3c2c5ba486d933626944c48e5913411ffe4bb88ff22362c822f9c4e100e2392c0924067809e014c39e8c6f0b82459202bc05707ea019c2f986dd0ffe286c2f940d78796035c1e348518a5a38a23c7c02303e118f631e80c88be717cc03347838616008c8a046778c56249a033c05707ea019a10ac215127503c6027917680cf019c3c1867701e22f3c01586b10cee019c3c180f10ad2214435b8aeb13ce1e3a428c67700ce1ffe89d8bce8f1f17b471044bf897e1e6a18bc31703dd1e0e33b806720de1bcc3c7467789aa3a44843846700cd04e61c58f1880cf04e403387ff1fa904e67ea80570cee27cc03384d50ad2151c43681391d26413c03888510f061cfc75e485189aa3a4c0388057209e21b44f9873d0b861cec1478ebc8cef3f5433b80670fff13542b48dca8cef40f433b4783851605143cd467780ae135403385470cee3f52370c313193d107e26a8c61083d0c762df901a832f250c780895a80cf40f403381971faa015c20185bf1411065e7ea84d500ce015c201859d14d21b843c487850f061ffc2df873b10a222b40cb906f063a186435c8b18832f24fc4b68197130122b64a08983032e25ba428c93d12fe065c4b5431d89aa100c6d6852d0e6e08e4665803b05220824167825b063a07ae0f581e10bc51ffe31c85bb1662012c0de8d3c82ab05546f8435787160b62076c5ed13a5019e81e8fd500ae0fd426a805700ce1ffc3c183571d22421c076828f183903b62e98d1d00e232d4076456b88ee11c42d845678c8245ca267c41907c508564a986cb22d1080e61c877280cf16740338f6b19823c2c101406780ae3a44033811f04070e4c08bc7731fa903762e1820280cf13542778f131d21016635c8a210e1a084c583405780ae037436e80670192016408b805110a21e6c3978c670ad62f3c2b38beb099e0854330485180ae016413a411780ae016426a811701ba015c02c8c670ad62f3c5f5804900ae1b7402c82750f361cbc84b47fd8d1641942f046d9832a35c22fac0a105d638b42fa46b18b7a453a20fc4d51ae508861fe85de81bb088406e806700ae388435891270e9627ac65f841f12ca25bc20784c50c3e10aa358c9eb1c4232fc20f90b70c3f0f9438c422180b2015c26a811788ca045a06ec059228e015a02cc05900ce16742cd82210192037219ac79f183d088619a8cbf0b3a166c024823700b227ac19a8357072e15fc26991270afe27ac19a8059072e0d5c11b822109a722cc4cb89b513ba28342078c451bb21314361842f0b6e04ac0608336866b016403383571c4108865808dc480b3016403387fd21050856110872680b315fc02c80cb09a6085426a83350a75085602c857f01960cd410a84d38a9e465c5e29002866b01644f580671c42032c30f857f07ca41fc85b421580ce01642bf84d520fe1ac202cc05709aa15a402c876b0ede282c08a811f0a960f4c74940598ad21d6c26989eb00ce16742cd857f00ae195426a84db0eea14d43c283350a760f9442889e707a61b6484391810a6601644ca898f184e447433481770cbe40bc39b82150875016602c8b011112229c4bc8049136626b45e28237098a309c88e8a3d085616dc10d840d14d9228e18282d28db322b446f897f132226bc4e88049046e1b62428c5d71ec51b66262862f178a10ac6ec85b70816055c3dc885110c2159436c8df6866b015c033857f0b361674233856913d6460429984db0ad213548438e9307ca02e46758335132a228c4658975131624cc4b080490c320bc419582371af20a646b38db3010e) (ReplayFast.packedGroup 6 0x26944d089ef030629a462b41838d72267c3358b71166e1c34510908d0426072c41b826a8233001c7a58fd4800f001c0c180c902320b8c0eb8057133625944bc89af0dd21e7435181df126e253c195835f15ee40d44808a1900462c5c79d8279224917ce494890d0f06256a19fc5611e6e3fb43e7833f16150b8e7ea818300ae001c4f286e9046e15fc3ce86a314da077c171889111c626044e7896d127e255c5c0835f014e2cb20efc73f03bd0b8e02b857f000e1ba44f2818301921e743518a6d02321084380910d15d601dc2f984fd0822383454e8237161a3cdc3aa82e312d117ce69d869d096e35443b542e38c2619d43038033144a21344ff84c72181032e0658bb91c41046608c8057000e1a8c17141199faa001c0c180c90dd2166c3ce8c2504f2092c76f872f0e7e202408c44cb8eaa258a171c1830afe27942658fea8307001c0c186370e7a16ec02b859b0b3a459476f915d08122794146c57f04b5098e204825b89fa075a0c1c00703061a8c7ea41838e7a001c0c1863d22e5087e8c4893683fb279427e896483071cf4003818302320e2c76f8fe48233015c0dc81fd062a04643aa82e2823300a402b852f0b3a04620fec96912c240245b641b992ee258c4cf8ba112690466616816b0232331c6cf41838c7e463a003c00703d503a679b84c50372186c2068784800f096c003818300ae27942bf80e90c1e07f44e88cbf0c42249c0c9821f12b22df409c890a83fb183c30c862f0c62264449181fd043f1cfc83e41fd83263d7c09cc31100460922074c18304b6171c003829300ae279411b857f01d2268c45788e31302273c27f84fd17723cdc208835712ae136455540e984b6171c00381830526015c4f282370afe0a344d288e71162224c4c189d114f213fc5dc8f37012e0d5c4ac873f051e0e2c16982d902720b6c182896f033e249c485815f16d207f40748fa504c62cbc10f435796fa02a405389ff0fba20cc04284e30ad60fc2146c0070306015c4f2857f06ae0a342a1c4ff012e08dc39f828f07160b4c16c813905b60c140cf8a2112fe241c4918f37177e057c04f8269039e157c61e90b90432090a146c00706ae015c4f2857f221a2a7412d8183046e150c14685d98eaa251a146c4ff153a0a34210897f1ebe16d425e86bd1c6e1c44491825d0326191c18888b88b6b13fc0548e0d09fa3a243e9454393ca383427e84ff1f3e42d4054828d1e6e26440dc840b0ffe19c41214357800e060c02b857f13421ae42f68411119e221c4f28a21033e13fc04b8a5106ae253212dc00700ae27942bf89e7221a096c4d78889133626c44d98eb712f226b478e8f37178e2b946b6866b097a1c3420982671dad096e02b857f000e279c4f2910d03060a4c11b859b04b603bc54e84fd1702383420480970a86275c4c089cf138e3cdc53c8cff0ace255c39f828f07160b4c46483050c9a14c401291228acf02a405390210bba19f40bf85cc8a87109400389e700ae27942bf8183052603bc5c08097153a44342a189c514f22884528819f12a60d5e39f828f06ad150e00389e700ae27942bf8183052603bc5c0809709fa102454e823704b6443459b83e50a7a1cfc147838b05a604e4182864d0a620094224453d8eaa116e4b58947051b29e483c40ef934625dc4d289a1133e19ac5b88b370d7228848468b790e1a3e4441c826701dd096e8868f9f0b6a223c7f58a8310da13f45c08f370cea29e47dd866b0d7228845bc870d1f2229441338a12800f1cf402b89e50b3a166c003825b136618bc311898b051a26b212dc60f0e7a16742cd857f04b6116c4e4828d132a463c31a892688b71bdc314862b132a159c493425b8c1e1cf42ce859b0c5e18c43118a09051a463c48c400783061bdc39e805713ca15fc00389a3136226044b684fd1702102404b853d175e255c1af82bd033e3902003c4252176001c03bc75512bd001e0c1800700ae27942bf8b81012e14f439e86f709fa102426c8e0d153a44342ce859b04b616ec146915d212218342eb819f0072324c3d483e300ee150c22d9135187e19a455185d90206409c2f9855f0c5a1ffc5f6894a8fff13142058b570f0b30442db462d92c2348c48a425b970213f42048e0d153a1bdc79b875504b514f639e828f20a5096e11b8969189a19ac588867512c218b448a87c3185206140528df0800f015c2bf89e5221a1cf42ce859b0a6a266c4bb8963000e267c146898909b2096c5c88cc6851b16ec31c841922b9096e2dd805712c625dc37b873d13ca15fc2108bc5098a14bc3ff854f0b6e13640a88b91129a429417382bd033e18347a783d90052421c0704007914a221c39e866b166e1d2c2b5825b07de20e427f8007051a0e2c4a6428d914a221c04b8007129a0a3c83a400785ce0d7c05382bd1f22001a12dcbc51bb22d5c2b282671b69060e0c190c48473358451282119cf216c20c1c18303d742ec4d84183830607ac30c820995d6273a0f5c18300ae29b42bf82111436279454e84fd1c1a4434455857f170208dc0f58981139e25b4178832b0822404c6bc8299172601ec16441eb8afe2e0404b840900ae2bac35c8a2108221d540cf8a51128e1d1c39f838b059e0b6426c8fd30e6e0fdc1f1853d047200ec10481eb04b61e1460b876b065219a47f1906d11d107ae0f5828c95d71d544b54a6da1d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c054824d0bba1f3c26185d705260b8c1abc4fd0c3229e45c0856706ad175e4ad889511d6250c1708b49057a2c2c190817d032d03ce0658007180a075c00385c100ae279431e40e9800e032c02b8c052195032e07485b501d2075c02b857f046e001c4f280f301d20704064859d0572077c39f8e210bae1c0412d80cb002e10242088b8109b219fc30986210e960ae44e585f30d2e405233fc057221a2a741c5873f0c3e3cdc3a580970caa19fc464828f0d2e24a416c89cb05f6067c67f8ed51ab2394a33fc097057208dc4a18865202635ec16445d7a1b22efc461889f04b610442708b811fda20da2ced0cb03ae16d438082370bae388412d801708222a74886859c8baf227c461896b12e2436412d8411081e0a7c7f685b10f7215ac89641c193ca08dc3d488c51c42066c12d801703ae10440e085b592be1d2c4c241c1953a44340e0859d97260cfe3a5895a83832a744b7897121b23cdc14f8fed0b6215ac6f8833f0cfe34920cdc99b043e258a074c00701d2066c0e040e9800e171407441fd88222e4c42640e9800e03cc07489e702331a4c84b8e0e81d30464003805701e6279411b857f221a03a415c838b0fa207f42ce89791142220c4bf893109fa2e042088409012e219430f85b513fe0b242ee8afd174e05f46b045b59702025c7fc885311062284095809f1ba223ec83689171abe289450b87bd02f236522cec00701d2231467887d100ae15fc88685b5002e175c4d788890b3a26ca2ebc409002e0e2c15c8057221a08dc54e8b81012e175c208861f10ca1f5c4a08c991af62bdc164486585b63c4467b47d79e6e0ae411b88651af61f5a432c9ff05922efc0af855f1ac23ca419683a88faf025c0ab83631af2027c2db83a7065223d43848707190641b4752461f9b66187c27145d79702025c00b82b9046e27448ab893d0656404c6bd8299120e36cc83682c9124612f424e8e368b6b44348b684fd135e2224453859d926e3cdc178832b162e0a640bb807b1ff626b42cdc6931b1e175c2f241fd800e015c4f280f3023203a43e8857f221a1d6c32a82370eea14d4440889f12be25ac4b281fd125e13fc79b841105e21f5a074c0570afe001c886875b0de6195411b87750a6a0a342ce801701d225e44418983129225fc5c08b7d014e02a420885dd14a2166c5c1900d19e225f457f8cff1416040c2b3459b93fe252444189e912623e247fc8325066e05d46e88f1a81d3167429a877500ae15fc11b80070caa1d6c886828d01d2224c4d989d112b242ac20882e71f1103a600b85350eea015c2bf8237000e19543ad910d051a1bcc2da89af1112253c79b82e706be219c15e82bf1e5e06c42f580e910ca24dc5c1900d19e226b457f86690b3521964c582e711120cac40a8299200201a47fd8647135916d620480170a6a1dd402b857f046e001c32a875b221a0a343798a9d0b6a10445c9884d17064034678895315fe19a430f85ca909b2e044f4892d06562bdc14c8d7b106f36cc16445b58afe3cdc5c08a9d002e1bcc11b895505ce0d7c15e80a70f0624f45c1900d19e2271457f8cff0cd21ffc2da84bd0fbb12743854783802e0cac6948ebb1d55167629a877500ae15fc11b80070caa1d6c886828d22da13f48b889af1112229c4bc82e706be219c15e8f370362118449b8b83201a26b42f6859b19e21c122cdc5cd184e312c2b58e3a88c30d7c1738d7b1d52361436185ec851b227c4b58965128e13f427f84110152098e43289fe8233001c02b80f313ca268402b857f046e266c4b1821f12ee1f4408c840f1312233c443893505e20cac58b82991af605dc6d985dd030205e44cf891b0c8e363a10fc977119e221c4a690a505ce0af415f81b1014e02a42ee84fc81e7015c4f280f3000e087c204873d03820a3210fc73d058e358a0efc05721950706379879d177903ce003805713ca15fc07987a91dc20954131806281e7077c00385c100ae2794379857f01e6260c4b7916d0812018c6e7819f21562564173846081e7001c2e0873d00ae27942ce859b0afe03cc307863122ba3d3420484fd123903ce00385c100ae279437982370afe03cc1c5825504a2018c5c58409020615bc27e81fd22e21f744bc40f3800e170439e805713ca1bcc11b857f1dc233c43c1897912ca3cdc3ee894f03823bfc30280f3081226b4472898b0c82087c83d90328fbb229c44485c10e7a0b9c1af82bd033e018c30280f3081226b4472898b0c8210d410f891d223209a469c86690e262ca43c2c32d1be11e0e00385c10c7b1bcc2bf84fd0812018c127909487830f045f68953125a21c448943c1922a402472e41df80ae001c4b183c10812077a1e0c9770b821bcc0318dcf033e2534852835b85ce0af20efc05713ca015c08cce3d133503ce3498690800f07ac08c805713ca001c11b857f03be29c437487a104f603243c6872b096e31641e080f30b61046e1e383cd1a6208cc08d835a87830e5c5c08e0d09fa1d1c126c9d312b610442d885b716fa02a42b1833683bf3f548628007023215fc11b805713ca09e453489e71702025c0ef910d09fa383454e824d139e271c4ab8a7919fe159c171c563173a1382126c0070232025c0ef8a6913ce015c4f2853c83bf29a43cf83870b3a166c0ef84d91132093416789fb1b020f0482e8c43079509e61cb80571346) (ReplayFast.packedGroup 6 0x17400384f11faa0b1c033405d800e08e4061805d01de29a408c813b964a257a077c239000e030c02e80ef130625bc60290c281df015c4f2823901de001c06189e71c1a2a74015805d046e013c17986f3180a226c4bf895f118e25f44a490ad19fe29e44ba838b05260a341ae9035122e0d5c22d82bf05b604ec68e445b8b1a13ec053857c86af383454e83570ac603a21c5c949118e2a7449889e91c8627fc7ba8b2a85e7001c179838b1302273c1c3879f17d21e5c3cc895719be1adc372830d12490e2e7068a9d046e001c5758a790d722b6c5108e1103fa1cac4be84ff17d214f2179ce0d153a08dc00382f311c625b44e38981139e24fc7218be914f227fc4ab80a906e6308a179ce0d00ee0e1c3cf87970f321cc435b89fb072238443aa86690a9e25ac4978969189a410c5ef41fd9c222dc4335867502e21c340e5821304d6288c40e8ff91006062a061c6e90192134a02ec05d0232030c86241198b7a0462061c23900ba001c015839704121864061875503fa05dc56a8193032a43d4492887b09b21cfc44d828f05f609a40e9873b0a8a1adc6e5861b00320f744688447132507f607780071fea0f941e98c370a9e2972061c05713ca08e40778e0d153a18642e38007005608dc46182f312da108435c8a21178e29e40cf84090e5613fc04b845b0a860e2c39f804f00ae0b6426c873711e2455446883d320da14c4221405d81de08e402b89e5000e2a7470687d10de6226c02e88e713a225bc4ac82e717da04e42b384fc80bb015c4f2823913ce001c3e886f31136030c02f805b00ba384445f88c30e2616e4173835f1ea5030e29a823700ae279411c80ef000e00ac4f387d10de6226c3ba875b0caa07f413d8e0d153a0e5c02780c30b1a162402387cd0272254c67f90ad12960a341ae82c905b60bec68e89130277008c09d428d88ce175a09cc5891725030e29a8775046e015c4f2823901de001c379889b0caa383454e802b0eb613fc27e8f37051a10242088b9312a642bc67f813913fe3ca4512867d0b96030c38983e5122612dc57c413982ae3fb404f80a50b6e153c47b84b7223a05dc3e18139122509ee70688df12d627144aa8cff05ce0d7c1728bed057e241c0cf80a9014e09ec27e82c9097a102c24e8e370e222644491825d00460c440fa42c9953a0b244ff41fd953a02540fe878300b622ec45f8b1f11851e0e2c4858d072e27a47068a9d008e27fc3e687831276128c496478393fe2c5c721900512a636140d88bec83fb38341cb8d1509fa07f41464095872e27a44b58955127a0d7c5f6809504f61e0c27e47d1a18a08e402b89e501de279c7068397046e013c0298007041229e43e888e312da271c67f90ad0fae201c2c689ff10221cfc44d8899071602ce14782d101660b62408ca9d072e2ebc4ab84a386be128a403c29311c6383454e8237009e014c27f8f3706ae025c4ab873f11360e2c1478bcc8faf27944f38a791c1a2a7411b85f314351f46077805713ca08e44f38397041229e470682370d72288470887d105261f5c2c68047100e20443aa8969189a19ac7c88c4700b206d23ebc6b91c222a741cb84ff0a8614f23e8c9e513ce1ae47088a791c1a2a7411b8a1b0b1a27fc3aa89691c8624ba395c58d0f7227fc41c900f186e16a410b8d608cff2de471b86711be118f626090e28c3f07ec6f88e368be7238c4eb89c7127e163472189fe81df08e402b8237134203bc4bb8c0514e229a44d189ef03062692077c239000e00ac07786e909a71e742698e8704961c94899839081df08e4003802b01de066c02b89630de63d8c6c7889b126a05dc7c3894c8337015c53640ef80ae08e44b18007033616244678237114a268444380ef0de6226c5c9894c8baf1e643cd872f0e6237aa13cc8d11e4903be4d089a3134a1ae44f78397114a233c4cf80ef16e219ac709818118a62f7a0cdc057047208dc0cd8977180a29c413c419b8472015c4d089e5046e001c1cb819b11361bcc536456788223a2a269c6e90f3a1e62251ccff059339dc164427b8b1216341738a9d1c1a39dc42a87c913fe1f3c3fa80f704f60af410782e506462c2a107c32d0742083c19343238f921f842af84e1140202140b88b16859321547948a25065a0e8213dc96f12d2188c67f8a25200a19f42e6424d865a289211cc00709b21bdc5b182550e7a170c306804f07b223c2003c00720dd03a62838619178a137c2b584e1170213f45be8db30b6602a42088105066e03a46318d0e81e7141c79e82f1065635e457b8299170213f403d8411059202ac1b087e71d5208e2074c0a7082202a450186190a0e33fc2b386c50bdd032e00982c8800f001c0658c0503ae093415c80e900ae03cc4f282370afe09ec2b0874b09c213f45c08e0d221a16cc4b58db3082204ac05d82c884f715fc003805713ca032c60280f301d20934379878d072e277447589d3112a22cc4b884fd1702102404b8ac700c2187c4a1892916920bd46af827b0abe36ac50b8323094509ee44a8d4110d5093600380cb180a075c074800700ae03cc0658c05072e279437982370afe134c3d0827b01921cac25b84fd170238342d885610499134e1cb823705c615843a5889f12d6251c27084fd17022df42d9841101523d5a171c9dd11d6274c44a88b312e2256c30c84d3084213f45c08a7914a2)) (q (ReplayFast.packedGroup 6 0x3124147892519ba242421fc0b111450f06177873d071a1e6c35b812706c21d5444889c7071e24fc624892517f2311c33e8df102ba39cc7bb438f90e2404c492890906fb06fc77142ef802e004c28088a680db258c440889f118625b44b486230cd619d457288e90e1a12f46248f29169224ba00fc05713ca019c0038bf30e7a17a424986f50f360d7442a806d21d20bbc147835706fa08543aa89251122271c1348d3919ba39dc67f83a706520cb448487c71616055c18287bf0f9e0abc0bb81d31b12438c00f4357a2f6378420342ef90aa124c3aa8891115e271c49f8ad5030235ec7548d552291062e0df8be082730a3c6f481bf20b243341818c33019e3c340f6406d93ca21544b18881113e25944b68969189a33fc73b806d1622312c019858d1082105427e4067800e2fcc862800700ba1cf47818067009204e44f4818b13e104e6177813916490c8e33882650e190c5621f8d7e847b1f3c3d680a71de504e61778d9d00ae2794033800700ba2fcc39e8f030092066c1778e5b17da067c09c86b7062a062c5f6812704790c56093820317da08f673b875504790bbe4af805d000e1cf47818049024e251c4b68965113e220402b819b13ca019c18a8e77057a067c177818b122a18c40d381390d6e19fa09cc4d902710bbe15e81271186227c440892f04063aa448a81a703460bbc6d28d84862b049c4b6889f110216ec39e835d06ce1e6c35b82ef031624543188b791c6e441c33486710c72177c6f883e52151062e2dd863b21de38e40c58a5885df049c44f8881125e3fe4101861f1229080e2dd863b21de296407d8aa3040632aa0c5c0fb154504e639e805d000e1e6c7a7872080cf001c5f990c500ae001c39e8f0317e6279402e806714da01240938139115e238c4d8896d1302255c4e38baf06be188c67f82bd0c9639dc0cf818b06ae264c11e80230c820c44144423d93020d7c4578891124a2fe469c81a70f09062e1af8c851b4a0b2209cc07702720b9c2ec413980ba001c39e8f030092049c03382930a6a04e435b89f30c4619ac5b88b3715ca384410a870d188e12f410982610fa61ee44028847031611440b986568273015c4f2805d000e1cf478180490f3627cc1ae8127042a42ec036cb711896188c33585d10cea215473b8119144a1afc6d289fe80cf015c003873d1e0601744f48a9714da04e435b80670092049c455806d12da260419591030c820bba036c0771aea01b4754823c85df04ec4f48a971aea01b4754823d12da255c3258ad522920af4011817704ba3db211ec23d0c4627ca11ec21513e604663358ae51d9a1c32036c1190c460854036896d06be255a10ac01700262b1445341198d96254a036c66b15ca181c386823d1be1019e536806d06460124093811906be019c4b6413980ae29b439e805d000e1e6c1ae838f024e046409c87210e6a4634455831506fa27a41e0819f0c0a183465784391836085417788ad12d904e632084d9140d04664f28a6d027201b408c89331f1a0fac49d406d80da260208cc9e91a2e215408c89b112da457c4e389932292102c67f82610591134e3178631123112fe0af88fc894739dc7754461989617321f3c3e7144d0e2e1be867713910df63188e1c86af38443ec83eb11ca438c2058fa8866304e44e4862913290c8e87b885c85e7146c4b140f18b762d0202ec00701e2017212dc3d311a209e45748442832f186457541398c46336208cc75500cd01b64ba8b1112f9019e4b08b1112d101760f5806700ae01744f280070a6a00ac08c90cb02721ba437f889b1c4201b43a5829f07ca1d1c6f2896c80db08dc4758895116625c44ad898505ce0d7c1728bed057e030c73b81b1014e177412d85890f9e1f2419187f5161601b4107413980ae001c4f2805d00ce432c08c802b1c4204e4379889b097e1ccc6468197200616f411b86191c1a158414f84e10e960f940388a791186251c2f186b10bbe030c0208669008e1d84416832905e60b6c170816d125d0bce3b08329128e08dc3ba81c112be0df41c38a41206a23e448a816704ee2e5a0e0c177072e3bdc0c9889c832f16f42e389e5046e27744758895116625c44ad861901860704171858913fe0bcc1638197141a1caa163c2e905c20bac49489430f8224320cbc58912b622cc44a88eb0b7a08dc19084fb01422d0c48689290f82250c163819686432b142f582c085e705dc2f185e107ca19a461b85a916663582163c32106660af40d88d84838327744b8895b0c3222cc44a88eb0b7a08dc1cb82e505ce0d7c0e090471e8a243415f81b10f8213ec2308942827301747ea411980ce001c02b805d13ca08dc08c82c70e021ba437f889b0b3a388409c807980f2184c8224079a08a45fc14f83ed07d615842708e0d0b1a162454e874b0d06230c4a38fc305ce01e422d8b76827323ac44a88b312e2256c09c8984858f046403380070056015c02e89e5046e279c54e8e211faa1bcc44d84bf0e62237446682390ac2424c73990450ac238347778a79058e400c0f3ceef0c1619e410c874b03cd0b1e19886831fda230c513423993ca279c7068e21153a27744758971139629ac4ad90ad018629e44ff823905c6116c5628409088e110c298802312520ba430b4239953a0b9c251411980ae017486540ef953a39cc585821d1f39030e2c68e8280cf) (q (ReplayFast.packedGroup 6 0x2544aa85ed0812001c02b89e5003e03266338d910e31025654e875b018603a404a88c7130625fc4be821f173617bc0d98a5119fe0a8204ac75b153a03a406182e706be2fb442a80f3012a06b4064409593a209ec04a40e98186230c4b5895f043e03a45c7413b80ae1bac35b8887119e22944b1894d134217b42088b93180a25da07cc01f000e09d407c41198a9e39f207cc01f000e0a32079c21f153a2e4a074c35f06ce098a064ca9d11be25fc4b5895521e627141738e7719fe0afc05387b501661fd407b820e803f007c7ea40b38f8e2c2c3d9823d014e38b202ccff9145a137c3d687f9202239e42628d0e808b39dc67f86830f6e1f8415f8a41014e021200fc045003e29c4862401f83d6015c02e89e5003e001c0228be914d21e7c380875d13ce0124249802b072e08248908059134622444718957138e42b44c980b306ba40d449280c90e621ccc4fd83910cd2153c43d8b6b01d239f411885f300e2428a064cbe912ae238c448879f00ae2b7c12d8f8905b60b84478893f0e7239c2059c7970f321cc425688f080b3448438086b91442019c54e805921ee254c5b581fc80cf25343678182808b007c0228067000e1cfc0598a53218902ce003805d0e7e0f8478a8eca80cf019c0f5409f9cf6287a033c13b00ae279400f804504120ae4003805d00561094249819b013e25b40798067071e3d92033c04500ae001c00f82b900562794104805d084a124c0cd809f12da03cc1478619042a014438089c7215a33fc4c980b306ba03e42f7819f00ce0b6c17d8d11124a008c14440678c3233fc4718a9d1cee019c79482c9074e2b8c1d081a9073239f4194892500e23ffa033ccff153a16346bc8fed00ce2e0407780c9014a3e443d640f991c6124c39f86b70d8a1e4c1be82fb124a37847b240b38e7e1e6c58d80b281e7238c4f28a9d0c32085449f8ad505e20cac0798ff91af605dc07c8ff507ca3b242af85ab1e5503e63808fdd0be5027e2498a9d0c320854003802b0e021cfc3ad86b9178e28841ab8409033e1d54863809f052603e4723843f07821e6c48a88e906ba0bec7b7866f094503e6380873f00ae25a4626866b166e2b940bb88e907ca12dc86690591512110c1a980d10125027e3aa892f00ae124c30c8a21033e1ae41ab8e11153a0854380873f000e0bc43aa8ff9218e046422880f906ba027c101866f0629027e380858d1fda019c5c080c9012e027c47482d5061623e207cc7550c3228840cf86b9153a124c29a840705b2025c07c44518e6e2812203cfed0a9e101a08cc6190d720d5c4b4866b02322dac2c6878a887f015c52f887b0ade15b40ca9038884b1c041f0c73f0df23c5c3cd43c18326323c866438f9c8e153c43d87630bce30da1bec2c902ae305403340f98c3244841ab8e111ff2080c337902116161fbc07c40c98b523dca03bc19306220aba022c01f0eb6015c4f2805d000e011403b89a3112222bc47189b11302255c4eb8baf139e1a8c064893f1ff2087c4b683c117da3a7c4e381b31f4d01de85d8045003e015c4f285d9000e00ac1be805d15d60e3c54e82ef018610943518755118624bc1e080771aea3efc4b443c18d461e74404872f0e6a3b2c1f08792871f27a417386a3130503e67fc80f886fb015c2654045803e015c4f28045112222bc47189b11302255c4e7821f172625b210fc4111605065e0d983670579011600f805713ca42ec0228197042a2bac2ec80598d72384453c8a2115b62a7406181b314a227fc5c088030e5619ac5b88e4300b1011644388cf114a26844b18977129a2e4c0228589043d0d5e13386710e190c56794902115c628b2101ce11153a1c343858e791e51007e02e80070e7a007c3cf81798f2e2b0438d401f800e2fcc00f90c482730a3c21f401f803e04ea033c58d170204ac2db401f80ce007c0bc813905fa0bc467b818b11e905e603384d9172104e600f8067000e2fcc02b89e50272268c44888af11c626c44b6893f15aa3fe48098d7b1212062c4928d291abe05e41b08d851be236945fc418b8e7a11bc0df806d1dc6298a09cc05713ca007c2dd8067000e2fcc39e805d06ae049c1c682030f361adc09c837d0316244431882691d5e2b8c49984df0c7234fa0c5c85505de049c15c818b0c6209a47988e3706460e9c73d8a9d0b5a16bc0af8315170228b43f2437d961a0bbc0c586311c6e0c8c1be8a8b1aee0d846f8437d96f219a413485bb11022d248838df10c7209042f08177039d04e644388a512c624d448d8139065609a46af8e3706c22f541d48df10b5a359a1abc9e50e7a012424986f50f36012c1ae885500da134c09c82ef06ae24bc49989111a463abc134866f0d7e0e9c0ab82c886af0bbc2698855031609a46948d39074e39ec54e833902ae18b4883866f0d7e289a0c5c755122904e64b189351a52246a036c1bf1e9d007e033805d000e007c17e82f105f604e41c6806d127e0d5c492406d85b6015c5f9806d03160a3c1ab8049124245ec5b88177055e2cdc5888c3f0ece1d941f2891908ae1324248435786ae01220c5ccf71b8224ec0c58b11126504e616d873d0f361bd40248139051e312416980b111e504e667b837d11e901b64cf893512362dc40bb8138803f015c033800717e61cf44f2805d003e0124093838d0f361adc03690e907821d544e3838f127e) (ReplayFast.packedGroup 6 0xf9405b805102921bf41e487a51f561d8c6ab42c789a2014405b828f15210a8614681f5078a0b2c0e3428d80a6013c13b81f500720f12144c31300463254225844902ce121413dcd311eba0102107c0ed0626008c10781f504f6096c61881bb0503105c024427b851e096e0e3804f016d083e204809706260a0c13b825b077a0f0c15b8f71192a05dc10785050e720a3c66383d9082e193c37e858519b609d60888d6904c72dc4862425b812e0c4c011820f051e092405b82a3029205941e4420f862609bc8168ac50d423f1c1dd884281db0c4c011872f0e621ccc0b68bc904de2a4410781f5050609dc1d683bd0776037c12d80ed0092105c7b440ed93ce1cc439780b102961d0c00387991ed21adc2048cb901d9096e011825a841f1ccc548872f0e62008c10782750c023da2107c3130e6605b41a48347152209bc0118165075e0efc107826300a606ec12b8743000e16843cc426380aa1cbc0e380490e7e132413d84470962098a13dc3d3091a27b47db420f86261ccc137873d21a6083a13ac31302da0d1c02a83490e6609bc397802301be0b340e3825704c728a47ea420f80461904107825b8e5e1cc439984191ed22a42107c3130c82170c20c86030c12095c0df825b04de083c4f0425b8626008c39c8f691a620adc0c781d50082059c06f83c502920e52107c3130046170c39d84d709b226a44e189b70ab61614107424793c2182c4ef423d82ca31da11cc2f70cd908ce2dd86390bbd08562858c37181616c41f28ed0841f142c5f28e5f0b65082639987372081080e2de86950bca06544f684810081044e27581131b9a282c6be41fd8ebe383a0f5c31318ed079e15787371551077e28d89a28383030c4db412d825a04ac15f41b99c4a24920cdc1891421060e00c84308277001c7f941119fe2276a079c9a9175a2732075c22d04660f2a074c1950bc1038e39e8bd881931bcc44d40958c7638e203cc91705fe23ea02ecf7d18761c2a02cc2e117c63fe467f821f0186289a02bc1650c2901161f284e4803f420426f4007803e017400380450de2015c13a8ec280af11943978340808b015c04a801f00ba001c02280590e7e03a403c838501e61e6c35b81d713ca432c71080eb0ac21d2c4f280491b3601c407188f90a1a032449740e3861202c40b280e31f0231dc29740eb93ba186409d40c989b21a5a03cc007003e03ac02cc09503ae017403c871b00ae279400f8095008a01e4088800700ba03248658e210e96158407985bd019200ac1cb8057113e230c4a3804912de049c61b83e51b3601c402c86b710561e6c39985df191a1a5481a80fb02c624540a78a91012e308c49740598ac2186461b83e5113e22042e38b9b00b224bc2f1819317490446003805d0b7a03240158057219638841cb85c712b6368407981830e660b1c0cd821f12b6225447581111f11066e71089dd043e18644ad889511d60e5c362832108b60b8a0c1c0070056388410f895b112a23ac2de85c70f361adc08890351f1224a417082c712861ce432e8e388223277430c821f12b625c4459889511d60dc45f7872b05c5032638d8c6e80f3007c0228057012a279400381d7219603240158e21022226144b8895b05ce01e2088c74b1c4216f486c895f128e0b9c14f83e50bbe37942f1866912de18640e040c9803e025402285bd00ba001c39e86eb0f261ea431b87fc808b025400f805700ba001c022873f01d204441c280f30f361adc0eb8e2121960e5c077874b13ca279c06480ec8223001c00f804501d71cfc04a82750f363a843cb404580ae025402e80eb008a368404a81d701d6015c04a8007003e017402280f31c42077c1cb80ef0e96015c4f2809513ce3884077821f153a0854003802b11d627744ad89cb018633fc07c82e313fe116c08886b70f361cc446688dd047104465cd8c7281f31b1434240ef92e243640778e7c81e71e8485940ef92d2184c849896f0216079a022c9e503ae38842da90cb008a01e4173833e80f32a7419f82ef043e030c1af8bed10aa293c15f40459102227c461897121b2251c0248969024e184c2708c3707da1a0c10f80f3008a0d9c4ff87cf144a03bc79b8e9900f103ce33c850e81d7007c0038110808b2204461897121b2251c4b482e7008a138204ac01f012a001c378846504ea175a04ac095003e001c02e80eb01d226bc015896517d225e402b899b050226cc26c85c52066400449b40eb812a259400f8007129e03ac53485bd12f20444015900d1b1e24dc0bb8f8681d7007c0038275012a26b4003801f00ae279414089b30c4604444d7899b08ce175c35b813a812b007c003805d012a03ac074802b1e1103ae02b89e5003e001c140805d012a03a44f380f30d6e03ac10a80f9027717b4064c409019103e6003805d01d225ac4e28be912fe237c26c8c670b8a153c61b9033127a410c58b40eb80ae007c003828100ba025407489e701e61adc01589a5009226844cf838d0bde35b438a819f0bda1cfc3cb805717d225dc14089a512c6233c44384d918ce119c2e2864f0a9e21ec3b1854d0cca0b3c106903301d607e4783824705b624d40dc878f065623fc1938fdd164e38c45df40f3800e352a074cf1518dd025600f800701f21bac0158f09003e301400f8007050203e437589e700ae279409d821500561adc32a87750a6a)))) (q (q (ReplayFast.packedGroup 6 0x39603082cd01b20b1c15080e500a614b4282802b004608d4140819d203a2b1c15680d70f4a2d42166c2c70542039402980610a5a1414015831300460b2c63b8235050203b40ce8a99051e0ebc15842c780560c4c044816718ed0a86015831300460a843238a9b051e0e0c7058bc8854300ac011831302ca037c02780610a5a141411a8281203a067415682898706316a140c23504ba0a0c10789e7000e1a8481690eb09c60f94270844721e2158425b8c2f0e2106761898023033908d60a4820e81cb039411a8149009200ac011831301be09dc14682ad203908d6030852d0a0a083a06bc3130046328c06b804081cb0c4c030852d0a0a036413d80e5041f083c12d8cf881cb019c011814901ae09e426c83f30a8a121c22340d780461334068c3f3088d018601583130046039406886e100e202340a880610512035c150823502920a02150c28900561b840b2802306261904190804885033d842249123090a328c02040d780561b84011831301ca0344046806101ae10641ed83d90542054414042a18292151446a8f6085130a840308023062600ac072808d00e20344144800702922794163827d0082132422683e509c61a82163c2a100460524068901d031e136420b90fb1ed20102150c0d10046190420d844b0992010414fc18f04fa4072144c06100561b840a8802306260394046828180e208d213aca9b0b7e0a3c3e0423593ca0a04107825b1336267427d8c0a81af018401586e102a2008c18980e5011a01c42bf80d719de19040a489e5041f096c2d98555134d035e01586e102ca019a030c02b0dc20594011831301ca0234068834b00c2035c14f8041031e09f480e90390c820a240a4820f0b49035e20b80678b42001c2d3406180460c4c01580d106961b840b280670832105c024827700c2005406b88b704aa2ad200ac00714ae00540c7824881af00ac011831301ca023406886e102ca105c024827708120d2c06b838700720edc2c28c1903da30ac4f2817704e9035e01586e100460c4c0728165082e0124030827707ba0f6c20c834b01ae1e7c3a18235054e1cea11ac023062600ac07286e102ca105c02482770696035c3cf83dd07b207b412b824f0cce3fca033c023062600ac072808d01a20d2c14f8041031e3f247d887370e6609f47e6901d0c82071c12b824f04aa192411a879b0046071c12b824f00a62e2c8248bb700e20e5c80e860f0c8e279408884e300cd0a7e1f98449088a19242649049090e1dca144c053094a071c2228fc907e60102107c34b0f3e0eac08bc76d091e15da068c313011202de0b38c948057045c0688313004600ac14780b7053e0224066820f0696447c0c781e500820f141f98e67082e3272107c29f00e200ac14780b7041e045c0a4809705110a7e015828f016e083c08b814901a2025c1898023192a27dc0a88281850231744d340b781a2023426b84f51522122c2e9402b8056210c0b280b6805700ac05b428193ca0a0464589b485032b145f284091382155414f8c550b71052600380148057045c10780d1012e0c4c0118165029632540388089054210cc21a83d9029200ac4f28b64805727944cd802b050105260a480d321ae12444f282c70593096c86542c78756282c7f940679336268403389a4854305240698071012e0fcc2228487091211f486b828906961dca144c9e504b6266c140cbe51339096e16484e0822f0344189825b02ca3254044820f0162008c7b082a1049211240c782ad07ba0f6402084870912094c08b425b81a20b1c1448281041e0c4c011827703ea06ec12d42c7841e03441898023011203341508449082e012405b8277226d0a861f98d31008209f4150420f81a20c4c01186410642083c024841b0896129c87d8ac3016d083e3208313004603440a48165192a1064044844b08921214069cd3117ae0102068c0230a0a0344296820f0c820b34177805101a60ca41a58d3107e60b1a177c0230626083c320832101a203b4024841b05de34c419f82b703aa182439b8a90867f190457380b685df083c320802307e60bba190c1bd04ee07d2163c0970b8610647b4844709b2133416340d381a2083c32080ed0626008c06982b7051a01240a485c318ea0f12177c41b05c7132422342cda0ae10045fe420f841e0c4c068852d01a6008c16682e30f3e0adc00382ef078a079465c89a7136a270418ac5510b020852177c00705c61e7c2ba82b7031e1e243c3838707120e141da80491f060a840928441086e010425a84591fa90b8e1e48389070a02da166c20f000e008c18980d10596034c2968505012e0ca41a582cd058e0a0c3d08875116e2ab41c48038859b001c32482c7858e26d45f289c0858f1554849420f862603442968097041e0adc1a582c6859708043238a9a858f333401b420f8626025c28280d10a5a0b8c177817703260b341658d3113ee02dc0a48c5b03ca083c16342ef8e6e3d9c137817703260b2a171c0d30626008c1418649203a0a8469882cd099a2e52166c19302ee14b40688505012e0b8c1f982cd05950b8e068831300460d2c13789f70e7202dc0a48c5b03ca083c7b442cd80461924266820f088d0b2e81686a109fe00dc6288fbd22962752164c5550aa22702163cf83031e064c06880d30a5a0c4c0118d3100820a3415081250506153c13c82c7088e) (q (ReplayFast.packedGroup 6 0xc345d985c1141600d45fa826f056e05b439c8f0709ee0f448be86090dda075444c8163024a05141e24215861a2ecc1f08215080e0cd4505803517ea27dc15b812503ca0f140a2839487c318ec31f830d17661bbc0de83e11766170401a8bf504de05b439c860d07a213da10ac63f0c8218ec10a830d00921bb4203826f08c6336a203c63b0c7e0c345d983e197861ad42468b88842b0c345d9816302ca282c13d8bc3091a14cc27c403b80761a3480f403b842a0f0c4ae863f0db63d6c392898704ba0b9c01d89e107c2261a01dc6db0c7e0854392827f0e463d6c1e185c10bd2197c23e8a55008200ec16342158c7e1b6c2e0901f0d1a197c10a82c787b2180a10ac5c1203e1a3436d865f0f460f0c31f821514aa1c9c12e82c70822101c4a24411807a1ccc61f913520b604840f0816c880f261c4b9824722910b1e80f868d0db618fc2e0865f042a2954393827f08ba010210ac9b70786257480f87a3130e0b9c34685c10db6198431f85e9007608544878023058e09fc111824715e21e3a163cdbd136e1a3432f80411f0a11fc23e858516e508561728972807726dc4ae803b042a243c05082c70ee62fd443d89a90b0a2e02163c353048e459a10ac03b136e25744c382e7039222d444b802307e6251410a8773065225cc11a8b3f1d723aec1634215936e153c5fa887b1352270c2c2821487e700f461f8d9687c32574676897287871d040df863f0b82389a1e0c7510eae26dc00389aa8777267c31189a4862f1e3c18b43b7979e174a085c181000a3ba414b810b1a350ed63a88757075f261c003897a875b015433343998a2216ca1c8c64715910e3e2de8693070f1dac2ef848b15dd0df64bd8e05123d0d5e82a89a48683023c505433f99de448a177c15f0a4e16e2171cc79133d087614d82970216087474742cd852e17342e7829b021608747d642cb8d2616f46ef42c98e7a18ec2dd8608858f029c75542bb870a0b3a150c69d16bd0a7e2298538851b2ca487290e707510a26399872f061a2f22140c34b0d3a3b7213cc48b056a416c276857684eb01c40468ee684c7135c27942599886048c2e2825884b7310c09185c50bca096624583d31d8a010212bc00712a225ec4df89bd0dba1e3212ac8d7000e23ba128c58b0b0225740038950849b0cbc12642479b16334c844423d997a26aa11accd30579083e3a6874f137906768478040822319ec7cb40ef8aae4372076cb7f0ee60d2c3d34029887200a206ccc431a01035e51b84e281a7052c03340d189c626a2030c5bb158611bc1c18a60806f10641fb84468057010455186ac802b0b1c00a86410056106406b402b858e00dc020801507e6106416380370082005418980230c820c8401580ef047a018406c8071058e00dc0208023002a19042238489096e2ff413c80d106260c842e180ef099e1cc466286090d6e034c15681d5078a0f3c1c487a481a7018429680d1006e0054320901d04ba27b4339870f10bd03461638037008200540118641041e10640684037802a190414f4015858e0184296802b0626008c01b834b01da0054323843d086e044413d804101b2063c7e480d3219a313a088c34b06260444137824909024652088c34b062603640ce8277078a095412c8251070e07b40bb8111038f17145c5419d81b205241a58313033a071c11a82470b3e095c15781ed01fe1cdc39c814f076a341212bc24700a21bf401f81770222282c22e8d56822304441319022846b03641a583130092115412490fd03ca08d41e242498e6e1ce41f1423586960c4c0f283cf0f3e0e520ced11f03ca076c1e28a8907061cbc3988ab10091005601b834b058e018401583130046005413e82770082067406c820f07e62e54077844707b608d487e81d5048e3ecc1c182ce848f1e7c1c483c8846b0a3c1538248833b00ac189802318ee05940774015806e03b41a582c700c214140158313004607d480e819f02ee064c0c78041046a27dc1378c7702da067439b873902ca091c12b824f0b463da42048b8b002a279c2c28b5302222dc46b44235858e40740c780410626008c0fa80370696018406c828d046a03ba107c34b090e12243b940ed86960b1c030852d06260a0c3248a7115761b347a384870aed00de0158313006e01c463b815100c214b428280ed029232e44d389b51382154457940ed80560c4c01b807118ee0594163827b004603b40fa827701df0fcc077804881db00ac189803700e231dc0b282c704f6008c1f980ed007203be20b82e281db00ac189803700e231dc0b280ed041e07540778247058e09ec54c83c7033a1e9412b84cd0e4e1a3c7db424780562b1c0ce805304ae0954033879a81df00dc038820f03aa05dc076802b062631dc0b282c704f6008c16580610a5a0e5c1d783bf15320674029825700ce32043cc86a1205a38840778751048e2732107c02b062631dc15b83bb203900de1898023006e191c54d80e5851e375a01bc0e500c214b4282820f0812096c13a86a1205a43ac27090f10ac216ac4e589e1185e00dc15d8ca684eb0b1c32480d684b701842968505000e0b22107c0e500c214b4282820f000e096c4cd8c0b1339083e29685050d4240b427085ab09f90396030852d0a0a0394204820f000e1a8481684e109fa15847e0423583aa0a240e340e58626008c072864704e9) (ReplayFast.packedGroup 6 0x187448e449394fa2512247c751203111a634980fa878f123c1e483c7023a08b402042278b0211a47de41db8b82089c0ed437786ee32143bf44918a2213f41cc85b102c212543fc848990761052242c0071709120e083810f073111f64ca89d1177626fc0038fbd177111a600389be88b7023481744598ede15cc615434986920f120a6c14d22c9115e0468e5688ab05742db425184a2253a156c11f045e0ab41aa444199aa11044ec420f841e276c3a989c287cf097c1f38d6e88a31b2410b44478e3e243a221c75313ad11063a989c0887f1bc43798048849309244d440af8b823b84071814d015e019a21ec04901620e0c7c044399aba240221bc97b06ca259a219c795029a1e4a20dcd0b12da1d5c4de422b99ee33d416d822b122a068439f83850e9624a45f48edf083508ae48882f711e633dc67a82db0456001c21c422b923e10dc3998915034208ac3a48928845710cc3cf8be90f2a12cc0338165045510de48f84330e9224a421b84398342245221bc79f0e7e2fa46188435850e1e52115c3cd079210cc1158e81225e24ac39f879488670e14897892a884b1d040e2441b8f1a1b8c37380d31f0110461b08363065a379a203c5c114ed09e634985bd1b92166c13c43f3862240ea0aac5b302aa16c208bc1170edd0f8649b8cfb0b16001c4a24131811204c21edc3fb0bc90eb625f89748757219c4dd439581120c14158427984f21dca1a0c0070aed080e3498b7f14f6299c091820281d31aa4074431785160a1e259806684970f241e7824b050d0bbe1ef89ec858b0f0c7f7429d86163b6211cc523010219f4271808105ee3ba42e48239053a043c72742a78c221b0c6df870a8513192418b42838cc212b4332427784d2189c0e742498aa2270a118c4c505dd05a63b88168842b01240e1910083df08c40cc41e58e7230ca0edc5c10dd60eb4031416382c626e20dec5c107b20f820b6c5d1111903ee0038d99000e333206ac8cb0b6103363ab896280730c341a580fb0b86033401c869914161a6c0b383f301121e0415b89f701aa1e7c3b1812502da0f145c38145072a0404233917482db09dc0f281e30492050c06f40d5879e0f2413b81e503c6398412440cd86960c3414187a315762a4c08e86cc807303ec00a834b006a00e43cf80cd1ee205b2066c0fb006a00e43cf8089154600540b64039861a03ec2e1834b006a035401c828f037e37a462489f7219a033445e81e5079d03561a580070756123c2bb81211ee20e4a01cc0fb06960c340de863b07262abc247827b008209f41e783c701aa059481f80391f9106f607d81db0462064c0de86ae83b70d2c18682b701122abc247804104fa07dc06a83ce81f703ec1a5830d03b63dc4557848f04f6047454981350725076e07d80351eb22aba0dec48f155d05b68458ff101e503ee07d8de91da6312207dc79f006a07bc0b680fb0ec61e8c3cf834b061a06f41578739228604ea0dec63b0462076c26c8763037a08542a241bd8b4604ec2e091010092119c6ea416d8f3e03ec32080270c761d8c3d1834b006a0c3433487310e6617ec0b685f9055e3f2477c8177037a152c1e987191e9103ee3b187a30f3e0d2c01a830d0cd203ec39887330e8205b414482af1df205dc11881bd0a9608562338f48837b16146938a11135a267c4828e4d12a5058e31189be81f71d8c3cf834b006a0c340de85c114163d3410a82b113ee09240b1812501f607ba10ac035037a1e7c3b1830d042a1ce414782a7228607be2c281ee8493170402491631c9108560de85c1006a1e7c39d84d90b0a0f6c30481bf03df33cc85341bd837a1e8c3cf8035061a07540f785bb179107be5fe8737051e07bc1e8916083df1ce439b8051095245bc47885851fe2429a0eac39318d61aba0dec6990f3e3fca01ac03502361234241848f0b86135c267853a827f26e44de8b71137d046e1868ce71a62067201ac30d006a075409f811b07fa1234359827b011a0a9c10a411b827e00d40ea87370e720c345fe86ab0506046c241848f099e13dc04682a722a5046e09f803503aa2ff435582830d661ccc39b8739061a34c413d8041011a328c0138419099e180c8b18717023504fe01a81d50e661cdc39c830d153e04fc5fe839303de1abc13d8231011a06f20f7c7390e6e120c24784cf049106f6357827d03ee07bc01381bd0832133c30184a90df6001c234413f861a0ff424683930d5e09ec118808d042900d6186863f0c7604fc1f2848d058a00d41c9827b011a40941d5908a806b0d0401a42c58c8218ec246863f0d563d0416280350bee02340138fc8827f190409f848f04931ce429d413f8c76190431f828f0e720c34698813f0d560e4c357827b04fa02340138fc90bfa17dc1248407082211a459d853a8823014481f81690789101e39987390e6e001c3cf846919ae1e4a09fcd310c8218fc1868035011e02345058041004e09f47e481bd0bfa0924231804902361e941c48c6f19c20f1208dc3cf027e046a0eac035054e1ccc39c808f141602342e0830d042a0754020827d03ee009c20c84cf07c319643014215891a0fd402080271565075639985c11e9a1ce401f84831e860f8c26785ff004e07ca01ac5c1042a135c1f087331e9a00d45e581d487c30c341588a911886123427b41d5861a2ecc82b8a910d6a1b6c7a14035842a))) (q (ReplayFast.packedGroup 6 0x19a41a587730a9e171c03f890f061e00542c28275056e445c50e407f92ba19a41a587730a9e07044ae89a90cf619f44778897116a26dc1758e7d0b12028403f851c80eb14d42c24035a03e00b433481f706961dcc56b89c30ae2153c4db858518162f941cc85b10812025c0a884b7006a445414789f70236009427440358a5a175a016c9df0c46407c0fb8a110b9605dc01a8103005a131425e80c7021225141a58075121e056c2d9812f0b0a15a4090412f83ee407c1a58075121e05644d4410991de22d46a9829313320f944d481090a6a00bc47788b5136e1614605839904b20fbc0a98b6b1a8d04264e185691fee107c296857f136e243c0ad8398818f277c262899902060f942a785570ac6270c4d48e931fee0484789402d820600b44ef862314220e5c47788b50e261c2c11f80c70a9e04242ab85b7138604844a2818704d626dc40d858d0a4d04861a58def0275031e311870b0e2608fc0168a1102ee0e5c47788b50b7216c40ad81531efa243c023882104d638944a2834b00eb0c3c13a82b6806b277c3118a1102ee172c0fb839711de225c45a8035006211ac23b84711ada15ac2dc87131efa04bc11f83370fa6011c410826b1c4a05ec17f81cb128a1ecc7e6895d01320b0201ac9df0c46172c50881f7072e23bc44b88b5006a061c0c485b51616131425e883b00ea26a40c6872d09c216a44db84fd09fe029420a8b6b1b0d01d62628600806b277c3118a110b96407c0fb894500ea05dc1a5812112ba136c31188ef112e22d401a82db061a0c3c495890f030a1f0c3e38099106a0b041f781cb16ad00d60bb834b0242257426d8623072e23bc44b88b5056e01c40468035121e1f1c41a83ef098a16d43e18099018d04861478fca806b0d2c0bb820d042606145fa870d12561dcc01a830d0bc20adc0478dee80eb407c4a281f70696277c3118a1102ee172c2e380f300ea0614495830d002a0adc0f28973012600f4090913503aa44c468640758c46172c4d48b050b8e03cc4a28a1111de225c3e387bf069626a403a81770c460e5c477889709c2182449585b50042005486685af121e2b344ae4609869626a403a84e10a9e1dcc2e388ef116a07243e18609121e2ec4505841a8c1326a417f89b701362e042d580c480eb05dc47788b500e20adc186830f125601d4487460189b623bc44b8c708bff1edc0978db08bfb3754033854483ef07dc80f44e789ae13b43f441f792e607dc6864259882a34dc1f741f79fb225cc4c387a7128a433c19581f713520a6403882591a1a0fd47494259928a433c3d381f71352135c4cc87a7128a433c0fb89a912e6261c4ef841b1802273422c865506560a640388d7b11de22d412c84e709ee3a4c2a785851789139e26285250c460f94273842b0ed619a4613903116b2098424e8f5484b313cc12c84f483ef25cc4c3832b162e0a640bb807b03ee27346b5825b8d2629ec12d876a83ef261c4b98d77162e146c4ef88ef116a188c39684df0a9e07da2fdc75112cd17e6485898312b20b944d945f787a619922f9c28f1c0517ae1f28dc888bb02344fa43e3881211741f144a3894644a206bc0d70b9d179e74d894a8bc31aec4ea403b8b8e338c309803b13a917660388e7d136d175e1878cb28b6b1c2c3898213047e288a1d7c5810b160eba2d3c5a709db2fd41a884ec8b4f135c2d38aa3011e37f22d3c5b50b4e16fc40045b589ae13dc2d3c405226913b62b98bf51546065427682b50e6e34ba276cbf5032a15cc55184ed17a11696294858117ca02ec1cc45a38cfa284225cc5830aa612e42d845a18d8a3f6a22bc31108ad16761828f3e8b371d0439b8e548afb0ffc27a4575851e41a22b3c72f1a3d158636187031c3620ba2adc8bd05a1156632081488aab39f426f8a2d1ca114f63018409181514662c890c08a1f189426285190b16165c27e90bf0b6e1ffc36481570f9e044206cc45901b22dfa234c9611776259220dc13b0835082e287904a83ef2eac3b54113947a33f2076ccf321a615a426a875112de220446187751fe61d1429e855901da3a4c7fb8071210e117c468811315ea15fc0fb866908d2282c2ad89690206047c47686230b9a11644978abd05321e9c0c48397068615ac74641f78ad2437a076c56912de3fcc1f2855b01da1dcc3b5820b0aaa24bc55e83290f4e0a5c54683bd02ee0ffc202802703ee40222adc66908d228c44b4455999e6434c2b484d512de1dd47f9854309ee2adc1f289610c5e13144b2858b09d610c427f81510032025c06f85550cd211a47eb45558ee61dac1dc87a68a8715a426a808b210e282c831453d8ad2141429491811bf223e422f808b1416437a02ecda500b914be0df87411dda0b62293c49f047e1f3a291c4c90039147e3a789728a3b289471689fe833719f40cd450f800e32e2030c63b00c23dfa286c07b0535142e2e681810f6110a63a889468847108c21484de87cf14841f34507a242408202cc50b00b114063088e42822715a408944fb800e2f7211ac2b9046913c628f8e0883b71bac0ed44eb8a4a2b4210fc507043d134e28e90e0899b184453a4395851e0e521dbc4d5076d03e630880f889971bac5cf42f985f23972264c523164512fe2c385511fc10d261868348896b156423884de8963014c0278067019112b601189f8895302a45c044a3935e) (q (ReplayFast.packedGroup 6 0x3cd45bd46b198be027a356c2b310b21a2230bc15d02ae185a355c08d17ea1d9c35146a9851e1672351c3111eb9117626b845c844f089c4d945fd8ad217f22e9c4d70ba51a86023882104d91a5e3ef82848d2316f412985e48d1f0ab42f246858c8636ba341ca7f0eda15c4546467f8c5e13ac3398b568cf3022c092467788220ea2339c1570c0102961d980a508e113e629684f880db1d04036442d89ae10b2336c9cd1ef62752331c6c5213119765cd85670bd9195e580898c846308c4480464f8ae22fd45468d4480ff11c413a405b876609d2009c01300b601fa084c05b0211192e02d8d028ac3016c00985608b43004c02d85a087cf016c00983e68a1f016c009850e8a17004c285424d80b60932208c013082108e6009805b0471044602d81108c7b004c02d90508217016c08542cd80b60b32316c05b00263d52146c0130519069602d81a48c4f004c02d8e4e8c4b004c755421d80b608722fac05b002617d230fc05b1c7502ce009805b0165007e02d8013003d027e009809e8c3b016c00987fe80b3004c02d80588c2f004c02d863c8197016c065450180b6140230ac01300b6438a283c05b0a0d18460098d0e8c17016c511460980b63562300c01300b63ca20c6c05b0026063203ec05b002601f22ffc05b00262e4a2fbc01300b630822f3c01300b62dba1a2c05b06891776009805b0f85175e009805b0e5916d602d80131c69019602d80648acf016c2ee455580b638c2293c05b1ac11486009805b1b09147602d80131b0d0cde009833689f7004c02d8a0089d3004c6f844e78026016c68344d38026016c6db44b780261ec223bc0130f6511c600987ac8883004c02d89fe876f004c02d87d28767016c00987ce875f004c02d87b886eb004c02d87c8808f004c02d8046868f016c3db42b380b61f2a019c05b00650a1602d87c68503016c512427580b62c2a124c05b076508b61d7897883df1ca47598284805b00b44e640e5861a039208bc37512e1007600a830f003a001c0f7824906961e7c14081170eda059c116424984920072137c1a70366248a124c007046f08dc12441ef800e0c3c296808d04b20acc175826f1a620ffc27a84f90e6a310c240825308810076063801d0a5a0edc1a382ea803b031c00e90d3018e007400a80b9072e29c40f781fd0a9e21ec10689e50ea222044b289630b1613842d9810517a625ba0fec34b1bde320c5d841ef818e007486d80c70e9a00764f28015203e106c538834b061e007413a82b7168e07bc0fe401d8a9e007464189cc85031e8c1408bb1022d107e29682ea818f33cc06343fd8eae25ca1e7c91d0c6226ca1d8cf2712b50bae12c8fc68497092c4a3875712a1092e003842912b908b61e7822d0495096639c808d0235005e3178b588027229c00988a9002e302a009c013002e001c45a8511169509562a8899a849325c43a48966846f32e43ab89c08427179c4c541e78c1e177c4f341cd8c923d6a0dec667037a1982010c25122e1002602d8009039a0082008c05b001200445134155990e1dfa097c4ed1bf90396323819303cd017e181864701c9016e0aa805b00be16dc09782550b02234a097c05b00be04ba0ffc19303d50186776806083d70a3c1a58fca83cb0204290888483ab0ff4273417b87ea13ba0aac51111a500ee01d862313bd054e75a85b2829b45bc0a6413b83f217da097c8d30b1616da090c3f11a6e105203fc51b145a048426f4035897a160c2d8401da03e07dc2a7801d06961dcc334802c803b277c4d48945003a01fc4778897116a00b401a8239121d01fe4d485c701e6138a00ec9451352277c31188ef112e020426e890f005a173c33e81871ac21ef400e8035159e266201ac035005a407c3ad81f713be108403f812e806b26a480f802d0cd2171c0fb813b069600d44fb877301e601c42a784e4827726a401689df11de225c45a89450276243c11c82f70cc504ee4a289a913be00b433e86230b8e23bc44b80b90276266407984c516da1f14218413b83ee0c2405c89451352407c4ef802d0cd6276c33d867d0cd20e5c210807f136e055409d89b71ff223bc44b8bd30bfe054a0aac89713be19f4477867b13523fe40198111061202e433589db0cd21d6c1cb88b51cce0b3c0cf815509be2f4c2aa85c90b0216342c481750f9e07fc3ea41558a9e1a4412441538c4626dc61e8ff911de225c51685b30b0a163464d850713a904ee2a7824909b23b1c2b383b113f504be4a2895d200e02e44d4866b13b619ec33e8669072e23bc44b88b5136e07047fc81110f9631b4681882700e230f43e7823701f2275409782490aa2326c3e68049034205940f5412f89be007c2aa85c9068606b40ff8174821303bc04d850680ff407c4ef802d0cd6276c33481f7012e042403f8773069e2a345ad89b717ca270c26a845f0a9501fe04b856900fd046e1fa84f48213277c33589db0cd226a4084811b09be153c348411b93be04244cc866b13b619a41f2811a82432d24727411b89b2171423384cf09f5042604b807f93862f944db4035a03e277c01681f7006a01fa063cd0d12e501fe4d4866906961dcc2a7807f149227da03fc9a90cd20d2c3b9854f0cf619f444b88b512ba01fc2d980c709a60bac0aa8e2d01761382063c9a9072e23bc44b890f002a24ac174812d1cea340a03fc66b13b6) (ReplayFast.packedGroup 6 0xa3c4ce8cb104fe153c4dc8bbf12060c143b4872303de19245aa8c36867b0e5c78b835d0f3a259c178832b0742097419e868d0eaa26f214fc73f1d96196c78b425f81520afc0f0c1371701045e14f8758806f18e42dd8ac908361a2c26b8403099e196408b863908062a1c20c803703b215e20e1c3c903c20f2a08bc37f0c7216ec564825f0d3e1a7426b8b7b0a5a100c69e85f3011e23b427b8c4305620b6c18d81c31972256c4da890d0142256c08b89e086ff18e42dd840306fe0a3c69e437f8e8216ec2bd425f8c7216ec26b8b7b0a5a009401bc4d7080618e42dd8ac9006e133c25090488493011c1bf41f18d7e1102060c75312ad026e04d8957000e1d4c4a8409b8a0a0304489809b0a5a09440dec94b000e25446a18f2712b60cd44a4894f10fe302c87f84090e7a1bac2e090910c06183c31f895917fe376430e854f0cd21dcc7878660813714cc0de89550182244c28285c504a2001c4a788f712a221fc5f2859514de03bc04d83dd066a2524689815f056a37442a7824912a6097c3b98b5f065207c44ac425f8c2621fc334868d0b9a256459785068493105c1c841bd8182244c00389510e7a1bac2e085330c8214f44a740f18eae251a060c1bd12a6030436e81c90b7a1a2c330824f01e225547bc894b129e09445dc40f18e7a03c2060c1bd12a6030434983b08183001c4a881bd12a6256406085bd0a0a07241288007129e254460590ff08121cf437583c11ea1030631885bd0392141443f852d080623dc672894f04a216545f280ef0136105c6a785e512aa05dc5378249039e074412f8265018210d627485b6882f1a4c1ee41bd8a0a21fc20b895907620cd44a481bd0a5a23dc1288d3502be33742db8411128d06f620b81c90b8e001c4a8894b0ca606f44aa8bbb129d06f639e86eb0b8232bc12781bc882f0ec454f8d09129224b4438894687bb1d244ad43c1849e19821dcc28f080d070e39e86e301e23cb40e186cd1c5d0e6639f843510e50d2631b814c867b442432d427f8d3a1e5469d864503dd01e682f80788003000413f431d86d204b41d142eb85ce0a647548c2319420a140348de2813b02742da428d8b5e0ea4087828c856b16041cc4031806212e46b6867b0986154c38985b10b7208fc2c3815f04d6011c410429b8c26317c230429180d20afa13fc6b507e1098e1f68e0684b30ecc895424f849e070a118ce19079107d62d683a883e708c44c541f18c020ea203fc07b010601fa02bc38900ad02965ef8b6b0ad60fbc052883083c7260c17389588203307c19a8131069607c43b18a0b011e27dc0f981fd1f8e0fcc18781670cf21ce47c184f701be0f4c0f18349207e05142fe810083e7023c26b853309e507c6098834b066a2b5c06341bb861e1eea098c1bb0261075e481896705ee2c9a0a4c34d077a0ee47ca41318262009c4f581b7066a307c54f814901b600b43348ad7069a0ef41dc8f95202d04c60988335153e075c0dd899913aa26dc6038bbb07ca270c2a18e9283af11f44d941bb953e03b20dbc335018d04c654f860f01b60cc2058c08b016100e61a580390ee5036e2de8693044102de2df8f7881630c4c05b404d8a2232d44f289eb0a0a135c058804d195a096404684f508060ffc06d81d6823b008c188813108ad036e4d684d7011a13d41f28c3f056a3ffc0bb8aed123901361fa804c819f0f044b2404d929e0b8406789ad09ae13d4038811d009a1cbc39b80db0ab226ac5178c8881b70f74428404d929e0b8406789ad09ae13d4038811d004613bc65d80db089a0134243804109a209fc01182e105320ca414d8177203a07c44bc819f067a06dc4da89b70d4a2d8208ecc0f1239036e26b84f500e213bc4a782e1019e26b414c829b030e24742ac89ab0e9226d45fa80db0d36322206dc64105260a44194873b0e861db43cf897906562592067c4d7080613d465d8071037502c64f284d7196a27ac28280b104c632b408e81f308063c8c32184f517822dec359873701b6033c75f41f3923a26b40c3862b05ea07d208ec0b1123a07cc4bc82fb13d6279465a84d704c632b428282eb09ea32ec038811d037626b2175c0b1123a27ac4f28cb504c632b41e783e508062ed44d642638a0a38cc22e8259011a2d720f9c9e509ae32d44f5850503e632b4175808d0afa34c20f9c1f3135a02c41e789e50a0a247417a818703eb31a426b8a4283e732d4058891d13ca135c4f585050806117427a8cbb195a01c417a81bb863a2a8c34a8ce8823b0bec65a89e500e202346078cac816327ac2108cb50a0a0c2c01180b10c92190432389b3135e26b408e812718360a740cf8f7b186a1b0c36286b90825047608e89eb0162192437489e5196a14144d5802309ae1d244da84ef0ae22fd43a989b10d3617145658445082e0f64882411d93d60fd44f240b1823a279426b8cb513d6141405881ba823b32d44f589e50a0a022c373811d04c506ee011830b03ea01240dd81f300820ffc226848709dd02c665a89eb00460c2c4f28505183602c4297829d135e1acc0cf89ad07ea3b3c22441f580460fd402641f383e608a40fa46e98a0a27ac00389b713ca40ac1fa8ff68dcf0c2c64a420b84162702370c6c708811b3e35b8e7e8d9b014c02780668d970edc40781b48d772a3464146b994e60eda35ac03310711ace201844907ba))))) (q (q (q (ReplayFast.packedGroup 6 0x3b8420d41fb826226ec2cf806b12a202bc49c851105c20af40cf8c23015221dc39e839711160e2475380671e9e12bc5f089b90af2018c4c6860f0c7e26f44df8b370c0e3764275856b0c9507360c382cc825304c44dd814b025106de5e2849082f313a432585b681c704c44dd857f0296038c107414b8f3e3d2c39e817881c715fc09889bb0b0a1e7c0714131996e27042f480af03f626e4309814b084206dc4ce8131137a2a7c4df84c5149906de0fd89b902960fac2928613015e24e44458a65031206dc3de852709bd06de3098a65030e0fac291861314ca06040c48b0507d61494218847500fe138a0a5c1fb1372184c0578939196e270444581b7133a146c4d58cf313861e7c0e6850114f2095c4a8838517d21cfc1cc8795024e052c35b84410bde06a40cf8ee5123d095e07c8058839b32dc4e080af1272259c0fd89b9036e267467989c30f3e26ac68589bd131a17a41cb888b137e095c34686dd05c201640e6837104de0af20dbcd0b137a32dc0db89c083f732dc4e080c70f3e05c468589bd0d2629ec5468a5b09161a420e5c79f0d2629ec5468a5b08021a420b9c79f0c9e05c63cf8f1e827b14b40b840af846e04a405789bd01bb1e7c09a40af8caa106a035c967067a01ac4bd83850f3e3b8468589bc80d7259c06e80af02e61cf402689ab0afe01ac49c828f157d037609e8173009a15fc44581bf123e03740e583051206057c0fd81ef137e09a466e86770b6d07ee06e81cb060a240c0af8293037e247c0cf80af027a1d6c0b9804d135615fc44581d7137e18c413482f91ba20ea459784830689075e3ce8aa081bb03740e5c939034b01ac4b340dd815e1cf40b989ab0afe0a3c16980971702267426b80dc815f04f40b9857f06ba3c5c3c8878912ce07bc25780af00d626fc2cd8939034a240c18281cb033e06fc48f8d390c6209a41948f99039d04f639e817305b6075c48f81bf03c225ec09e8791039507861c2879f0576052c1cc41d785f60bd417f897b1272240c1c2879f07320a3c618417383ae06fc48f817319720bec4e08be912f505ce0eb81bf123e067c4b3873d04162fa45f9897b137e01ac318826912720a3c0b9879b039e0d741618177167234e20ebc96703ae26fc5f9833c83af259c0eb897b17d20cf20ebc9670e7a05cc3cd81cb8e7a170c78b841d0c19069603589390e02057c66e83a3123e0ca403690cd02f705dc09f417380d624e439e888b0d6e1bd437b8f170092312409c891f120638dc66e84111a6904ce09981e082e3135c0bd4169881e17b428186c3034904f617382fb05e2254448f8c49127104ee031841a825317ec4e1411d8d1a083a083c9ab12a2145c481404f86020a3c73383c502d204f40278575084a0b3a07bc4d71549032608385b8802b0054296811d0ba502ee0538566810f3e4415e406b872e01ac21b89c306be254439f874b13820d841b1835d162e05dc178832b053202ec380888b083603dc04383a9165e09a448f812913720604064857f009a04ea064cc6f019226ea09dcd670869032648f89510e7e222c3cd80c91ba61adc02485ef033e1b2c0da829d054e202c0eb811082531c0407b835d00e2363c6e4864707ca26342758525098a15fc21585b90f36019408686b702e503de3078d8f02c5021e035839d05e20cac14c81050e9627041cb843713860d7c4a8873f08361d541b0836306ba2c5c0bb80bb111603dc4c68087123e0df40fd8d8f1b9213a431c84030e2226ec4ce86c30bed021e035835f12a2057c481815105e20cac14c807106161b9c63b85051356025c04384fe81ef222c5ab84c504361c4435b879b0afe2f1423d8275068e0acc1d9884f10b212742b28b350d1101ae58b81770e962704178832b053202ec75483a3074234a448f82610eaa106c0b889b90b7a363c3498dc90c1e18ec32389bb131a01ac09d832680d70414094806b01ee1fd43f883750b422a020b8c151020a0cac445818102e2387c193812900d603dc23b87f282e3188c03882f11116206440b8813056604442e583ed07d2267423b898d00d201cc59f890312a214b437340bb818e26fc05d857f02e102ee4df832b05e20a241bf895106be09fc18e8b1705322fb459f8ea907423ae40e58069017609b21bfc397053e0cf63a589c085130e5c3a589c1163e0a7c4a8418b8e221c3410d84750501021e2bf896706560bc402685851af2162413f89bf010e0d741af836112a2134c39f879b0d6e0a241d4815f0b5616b44818e6b1c6e18640b1891f031626ea144c96706be25441b082f106560a64038827f137e35e4026839704d2099c1ce891f02e6040c7fc810d03ae26742dc830b098a2634011852d1cad05ce4df888b09d20a042dc847b0a9e149c00b870b133a26342168162810f0bc41958299162e3a8c75483a11b1a09840238819010e01ac19387551c3d021e1ba87f507661f6c445808701ee14840b9832684ff259c3a589c106560bc41cb870102e215fc063829f17e625444dd835f063a065c81a85891d521a841d0417192ce05c43a589c10ea207bc4e1426d815a09b440f87ea82e30cac149895106be0b9c1cb888b1356013458b829917da0e840bb8db3033e05c40e58eb904ba247c31282890cad07be3ce873f03de1e5436e841a83df1e741cb829f13561cfc78b8791094a0cf449c8d091b26) (ReplayFast.packedGroup 6 0x4fc61f83290b9a063c44589ab043e02641d287090b6e06dc2dc409982ae057414085a10bda171417783e28113031c083899d0a3632e44e0829300ae25ec445895105ce026404484df09c6153c2af856305220314194813f07460e845af815f137e02141338696818b041c4ce851b12a2026404484df0a9e32e44e08773083619a4349868d03de26e204cc05712f60d7c4b34089820e267402b897b12a20b9c063805f0a3632e44e0888b057e025c0448329187e0c741d183a10836342c235815102be057409a89030f3a0c4463b80df137e263400c82670c020fac262862f085e1ab43ee408992a2041c4ce805712f60b9c15f8097018e1dd402f851b197227044458967083601dc09a89b90f3a33fc1f589bf131a068c1888c7702a20e8c87289ab049a30f412f844080bf031c062866900ae32e44e08071023a153c083899d0a3625ec02f895109c60f9408c89b9027e1dbc3ce89bf1422058c17385631116259c20d8bed167e0d7c6f78f91189602243138099120504fe61f869908350316083899d00e2146c02b897b00be25442718cb9138204742a783e5023226e41f5898d05ce1dcc4b3832905560a941568bed06be03140cf83a30742057c12e8b1d1205046608c877308360ab46e441198d26106a062c107133a015c4bd805f12a20b9c038811d0a9e146c65c89c1123e0314094876f055e04643ce8177011226fc4818cdd0c620be40af8c7e8253015c4bd8cb913820ca44b3841b10de04d43ce89be823332e44e08773055e37bc5518abb02f5031648f8107133a015c4bd805f12a20b9c038811d0ac6153c65c89c111160aac18d87730ede0224334879d1bde2a8c4df8163027e26e41348c291cd2061459484e880bf01c408e854f020e267428d8cb91382015c4bd828f0e7e01ac02f890305fa057c062809703f61cec094891f02320a3c75f412986060f7c105411985561dbc3ce896703ae26fa02fc071023a017c0838cb9138204a44df805712f6247c13482fb00d626ec4ce851b0c320c1439f828f111626ac53c8ebf012e2e042d581b7075226e4194811880bf32e44e0828f0e7e07ec39d805712f601ac4dd8107133a146c09489bf0c320c14038811d111626ac53c83df0416025c28a8b81131a06dc02f89b884171cfc1478a8905a63c5c20d86f11a4107ee2e2841a836f158c2af85a90b1a180438987110cfa149c2d0411d820e3c144ce410780ae25ec08e808d12060bf408381fb04790476063841b12ce195465c89c11a1226fc08e8571187e2fd402b897b135601340db890303ae0b9448f8da712a106de02b897b023a153c65c89c11a123fb42768163137e1dd45fa820d0ae230fc4dc84d711161a8c48f82fb036e0f9427a852d131a0fa45d18f211a4616242b085c91b1218b20dbccb9138234244df805712f604745fa8571187e1a8c48f826905f613b40b189b90b9e172c0bb81b708b6254459f835f014e39ec2ee411d9356015c4bd811d011a240c17e8107197a07ee14780c7083604be39f8a2e823b135c65c89c109ee0f94097811d226a031c20d83ff08fe34244c684cb137e058c60389ba823b26e4334811d03df058c2e5411d99722704684811c83ab0a0460441a78c260bc477481811f222f8c6b385cf08f218220cec28f187e0e540ce40b3987e1a9c059832900ae25ec2df83fb0bca177c0bb81930552183c48f82fb034e26fc134886f1a72073c4a8835d033e2bea0d3c05712f604a431b83ab12a102ce39b82a307b501de4e180770e6e1ccc14789510166068e02b897b12a20b9c11e8b3e81672fc44df81d50166247c0c983f315461dcc2f283fb068102ce4ce851b00ae25ec1af82e7111609a4318903513762fb44378b291cf6067c0d381a3065a13a471b86b7166218344c689ab08121424059407793862fc44df81ef120601dc48f805712f609a417d888b1356013408c895106be2ca45f68b3f10de39ec0d381a3014e0cb42748e371b4a13ea08cc59d060a0e544ce82b1154601c408c877283df2fc44df805712f6075c48f8193219a254417289aa83af015c4bd815f0a52222c66e8d3506ba0d7c20889510b6e38dc39f86ce83a718c40e941b78cd211ac340867b138226fc61f8b6082770c144d5806b13761cfc28d8cff00ae25ec4458a79026204ec1ae82d305a2025c0cf8b810d9e3dea09dc3a118be39dc13a83b31d7208fc7bd413182ae04cc1d1412980ae25ec14f857f03dd041e02b897b00e2023448185291881038e2b583ee815f1cf45f9834903ad019e3ca8a5b1469015e10589ab0252038c09889bb0b3e1e7c39e806706ba2a843ca8ee1137e1adc14389bd027602bc4dc866b00ae058c3864057923e04c44dd806b04ba015c08340af8252167c09889bb0e7a1e7c033835d0f2a0a1c0938aa1137e02bc49c806b12a2038c1cb817302e226742a78e4d1ff206da09dc1290b3e1e7c09889bb00ce0d7477089bd0e7a1e5435b8aa1137e02bc49c806b12a2038c1cb888b0c620c8c70989b902e605c44ce854f1c9a083a033c0af127204c44dd81290b3e01ac4a882e1057a067c0fd838900ce12bc09d41fb83f602bc49c8131137604a42cf806b12a221dc39e879f01c60e5c4458aa10f2a3b844df86b7137a18c41918e13137205cc0b8899d0a9e083e7fc8bd283f704c44dd81290b3e1e7c071891f03f6)) (q (ReplayFast.packedGroup 6 0x31c04686a902f6194c0b787370e6601e40ed416f802a05b40a78d0908362fd4063808d02f61aa426b826f0a9e28e40ed40c7829e106c26b85c52066031a0a7c16d04de03fe3a783fc816b09bc1518bf50ae603643d381f302de02d416b80ff029d07ce2e286df17ee2e2c23182050091076e14a8f2f17fe10ea063c16d1a123324137854f055e031c2c081f3045905b60b684d70a7505b620d8c830ee619a43468331002a0b1c0b6810d0caa0f940ed83ef17be26444bf89d1135e160412243ef931e26b45dd89c483b70f441e981da858f106c3b980d90d1a1e9a157c5f912dd063e046818e855b30fc26b86a7080a16fc34784f680f3132c37582c6802b00541478079055a043439f8a2f0ea63442156c079088e0bf40db41e38eae23e203cc0790ae2023426b83f909ed06f64c382fb1255063e1ff84f880f3005414782db187e1aa415882af011e01040c7807882f70d44351401587e606dc68e89f102f60fbc00a85a705ce25744a5887f021a34240de8d4303c62ebc87b82ac87e70614173842887df08b4173825087d71d4c11f43e78d862a0209bc1371f150c961d78325080a2fd47e743e3a28a1792178c58708810bae1788ea305d50f7601f803d141617041e2413d951a15c409e43db84aa19921e6c145038d0f1e12f8a32878b09544f643c18ac6157c1a1834710490ec62af8ddd09c90ebe2dd8bfa875b1b2437042678b821bb413343a5874a197a1d5c74f04d90e9612a804087431d3c13742e184960b8449780071b450e6639881d686ff320c0eb825515190df612a81d6869f11c408843498d6e355a015c34f0055099e133865e8683104c2f6433d9e72162c288862f098a37642758ae10b2e13fc095864b08a20cda084c58102110bd614982f504550b662f089de8287050c16c432d837e3b92193c5bb0c7611bc1e885de844316fc11043258b7618ec648431b85120c6a18ec4c70b610c6e136804086231db43b5826d151905662b181588617075c83b8028860714b455c42ff8746016e0ae815700b50716182828f09c213fc0388097205e0b5406f81d903890be63a989ce85df1d4c4e342e5936219ac4d642e385c62692168c5c109961cfc14783df0e750aee311867d10c502ae24a8415107a210442287ed015636a429c875308da114a156c525098a115433f86bd002d0aae2a982ac83e319c4337815d0c2e0a040f842458a4a18bc2758157178a153c2628455021a350c3ba8c0b0816187430a862d048a1c12042c415010a1f8c42040e3898a149427582ab08aa055c15d405f8d8a1b0c30985a1076620cc0718bdf0cfa1c0c02f417f8a221b145b38a15097e3cdc6d9870309d2168425b817f14210b0e209883d108212dc63183ae85770ecc0888b56820f177c2f2864710d1004626285251c6e1c2c3888261002210341558587076e1efc15d810702be377489f42bb8b723e8c156c5570c010046262871104c2085c71b8525085e10ac6ee852b09d616e42c385830aae0042155c4c50b6e350c08342a98eae0432132c70d08ea1c42085c2650215062e68e818a854f1e7c34142a58a6a15da07fc53501fd0a8e29a859e8053152c014429f8a8e00a2144c56f005109fe2a0802884f714fc014426f8ad200a2136c56d0051099e232802884bf119c014425588be00a2126c4d9005108fe26a8028821718cc1f340038006042a00fc01f0531062e65a8a4a801b00340c540bb8ba2142a054c0a9017508f61c28398846f0c2421e407fa0ce1c72005c00b00fd08c631a8e22801f003c313421b801a187a107c00f0c210676182819c816314b4058420b98860f1a100c6471cdd07ee186827a83df154441f417b82f6279204ac5bb012904d609a80fa83af151401441c78a9200a20d2c1a505e206de1da895e834b001c53e90ce800f001c58980288347153401441858ea2257a0bdccb5002a27aa033c0fb0dba1e743468f9316c205ec1a68067151905ee3ce8f9302f61b740918355044a071a0bdc68d0f3a1b746c9876d16fe30fc033c06709022e320b1c5bf07aa179207dc0fb046d04fe07c865c82771b5c094c3af10c1047677889ac823308c41e6410d800e00a2083c15d0ce503864bc8e9b11f5031e2d885b3098a0eb2062c55112ed02ce4d6899b04aa20fc4c5409982ee3722044c2f11cc901de19d8ea305321dec6b340578c522d2467f8b0507d62db441f821b0992061c29386090f7a131489f4029805224e402b81a512f501ae6e885b304ea04343d7405f8b62115451e82748053031c044891f00d62544094805712f602644df826905f61dd402f8cb91382259c20d807717da2cfc1af81d710ce067c04b83a7120626ec0a8873d0b821bac0318caf0c0a00a4070406b813226fc06387751972270403589b912ce02cc03b4099818e32e44e0879d026a106a035c06b1206022448f80c703ae259a035c089123e031c03589bb0c420a3c02b897b020e267417d805f060a40bc1588177065204ec2e64089818e017c083899d1972270402b897b11160224147873f00d641641818201137605dc4dc86130b9e0fb44b3841b026a1e744df85a301320d74192836305a60b4404b819f0bde05d42f385a08133015c4bd80c7011201ac4dd8107133a146c02f8201137232e44e0905902ee0a3c18182b1083604d43ce89bf0b46184c2e783e507da) (q (ReplayFast.packedGroup 6 0x44c02b807717c60a046f641d5934a089c4d986d31e6607520f1c1f7001e078c360909a83ab146c11389b317723cdc67f8be303aa07c2007c41b0f4e17040078203071e183c31c863b0342076c35b896f220e257a0edc6930cc2197c43483d31b91003e007818503ed04d620d87a70269066e6ee84de801f07dc00787510442078c4b480b78a36106c3d381f70c461d3c12281a50336188c6b68a8f0a36076c3bf8f3706de0db405b41db8c4635b4547851b0b220f8403b877b0c02402a0cdc58f097a42fa007c22103c6106c3d381f7001e04d40d285c10d6e076c8508a8f0d921b1c28d8777033619f4102419b951e1ddc3bc86c90d8e146c0898a111896016c5694087961221f2007c1e303ee1b2436382210a36106c3d3800f12a626b41b5874f05ce030c79c8e77048a236c754893a801f2a3c0fb86c90d8e146c007867d0cf61c0c28c83ad00b6149c2dc400f8c4607dc363851b0bd2106c3d385d1001e253c01082511e723cdc2878087125a066c24481d8810f1d3c122400f8c46174436486c70a360dac17380870eee3cdc50885cb057e312c00781d901460eca122cb7f051209b461f8c2a845b221c026899b0b163bec3bf90bf026a0db46b684bd034a24d4220819b00ee0a02110c00521aa07da102c67b0e0607c602d85b683c742740fb41db8c1e2b0c1c541d99e6e09d42af8dda83af146c4bb41cf8aba39b20c7c92f12c2385447c418b80e203420bdc3a71f420e8a0b6c495092e37fa0b4c5c10e8219040df8eed0ab500565058015007e44d20a7c44107660a0408883ed184d04a648d911304ed047e17289b2822f321431640b787661804088870c814b00dc51d405f8ea2258201bc5990951005650583a4801304a436a400580120014154895e800b005400480070eea0694002805f080600dc052841b0d2616f46e48391020e079c0bb86610d6e10fc0938a8b162e25ac4b7891504d2456471b81cf097a06a40d582490d6102961508bf10d3a2fd4117868481231d5c234896a80bf00241548015034a0024048888112c241cc02f89648123106c00480670909017e317811f0219002608d800500121a7405b8091000a002400a805f12e6405c58b864502ee363c20d405f80be013408a87510e39027e5dd89b681230054249405f800a002431b869d0441002600287a71802106a002c091021a05bc0db8091021a1d5c00a8091021a001c0d2816d0836195403389e7150a1dd426d896b12de066c008804d12ca02942c0812f14de017c002818118c635b46e38a11001204dc00185071b721c2404f40118a4a0042052c4db0eb601344b2814f0b022f940978bbb14de36a46d980a502220a64334867b06b20ca43b983470a9e045a008c0110d8a05a20a7c04d12ca16045f2812f1776053a0b4c4c502d20f9c09b416d812204340b6816f8eae25a20b6c091083600540d2816d036e001c086816f0eae05ea05fc0bf041105ee375810d12ca302c26b84091472018c104819f201209dc48a416f80ce04344b789b310e2302c4938409037e018a0b6c41b002a024439e88c082af1d5c4b740a981f202a427f411f8b02047a09bc05b0b7216dc2ab828105e103be3a9899280d702740af806b0b6e17b4383828c813b16cc2d880350986016a035c15f01de16dc03584e9092a027202fc05f026e055c569416b822219ec2b08ea302ba0cec7588e6a82d319ec5a7414f94de0d3c052411f821a04bc3d58c0b1772047a097c15d0aae0ad208fc10d1a8613ac122840b0c3a04ac0f841158ea24342048c4d7012102fe05f873a81b31a341e3409181220ff43a78091883609bc08a80150d1a1dcc06c8355044a024427b825f061504560fb83a10f4e07dc08a84590ed6282c3a780d8822b00544cb40d9823e04540b784f6816b0fac4ed409187a60f5c33240798726024200ac079187e0d441a98571055a02d4046818f01b234241988015051e116c1828177025e025c0a784d7135a31a427b414f8f560432097c73f05a60b541c6819902d6076406f401581b2043400a80f78eae257a00ac0d9021a32a400a8079187e15c415680b5031e0364684833113d6106c32a82a9021a1604440896f128e25840b4824481b301e461f8351083603643d380ff0d3215c411f825503ae00a436681470dbe355a05ac0f7016a1cfc1478a2f083503de0db814f00f230fc07b8cb5084211ac1948015025e078c20d80d90e9e1e9c4b989b70e020d846bc807502be30f412c85b6829f01e461f80f707fe15c411f84f70616095420d411b830a261a070c5710135031e3a78999136e102c2c984fc816b01e41948015016a04346848cb5018e04bc5a680e102be21e41d4811b04a2253c5df8595187a0aaa097c3a302be078a07bc079187e15c429980f682370d7c0c540e1a15625ba063c0e1129102d603c82470652005405a81850ea2460c1d140b5930e370c487409b847e031c279407980f2026c046852d09ae046a04dc41b01360a3c097814e8137106c0b684d704de01e40bd83f5016a13d404d8757031723e474d896482f705b413780710eae062a0b6c41b1bde023c0bd8078829f05b403c814f02f7135c1fa84f682df0f4c014414f829e05b62a7826f0e9e261c4878075177d053e047909f15761dca063c23f1b760c2a03cc01502da153c1378bf509da106c34d814f1a12) (ReplayFast.packedGroup 6 0xf7c34840698326058a032c97f135e12fc023c55109c2160460587ab142a169421180aa808315444af896512de12fc2c08c0b0f5628545ff85a5015500f6004810d008200bc20d8693007a019c2e38f090aa22d9c26f83e50d223724227819313e2194479784210f5628542c082b5025601a425a8539020a0fc43ab80f50fee20e2020c005001200bc20d8693007a26844bb894d110e04344cd8a6f0bfe258a01ec5bd0dd6132c04a8661049e0f64031403b9d6e128a017c01500120434017841b00761cfc258803d0eae13844b28581056a16940a881c511f100f600484b10dd617041dc82d10d36081c1ef8666802b001400a800880770024086816f0012106c149810d000a00bc00a80f7001204340788009021a019c25f8a9d0076184c0ab875712ca16043d580a702fe04fa01dc4e1107e055c01a80cf1d36302c3d5812f014e0212017c009021a00142a88015819a0432006c315136d002600487570a3e002620d800d0012005401781a1000a003420d8009002a0694026868d12e6257c4b1892f21a225940aa813112d61b4c4b18b4912d622044b2807f006e087c32184411b1e0a040bb8b14805f191478440158b7a1a341018f09199e09541e991350db204d2004c11b001a106c32a8701000a1d6c01e8897135227347ef8973007600240d28945011235d4195829900f601f467f8608801300f400289a90836273401d800d001225cc0cd89d51fbe028c023835d06c60d840178f37002a153c0a1815f0b6212642f640158d1a44d400a825501b21adc36f866d028e067c0d9402f92e60d841b189cd0076275432a87010eb615fc00a854f051209b4020820d00ee17b424d80650766057c42b8849005e05743438b0502a501de24f813a802b1a3400a80770d6e067c33640a3807a003420d8009037a0bf406b890f0afe04e40ce4047851e09144d489cd13aa25cc051829b008e048c2a787671752243c18285d90561048e4e688970d1a1954380875b226a11ac12a860917be0f9489c80f2808f273401d89d5053625cc0518293112e1a3432a87010eb615fc0c2866d0bda067c24d8077051209b4020812302be06a40d780468247049c0f940778d1a44d4091801504aa0f3436f403d801a106c00482b90caa1c04002875b028a0d94838836d05e622044b1803d034a24bc0aa896b0c262d2403b8779022602247bd82810c12069c0bd40778b161df403b403d86ca258c1798365007a25ac309836f06da0d7434690d10ef23dec2f6819f028644d40918255078e1b7c0a381b3a0f600a20a1cf370a9e44f40af4123851e1a3489a801504aa048c36f81c70e62050a0afc28904da2f9c0db4145801a106c34686550e0206cc0a281b5034a1d4428d875b12d224bc440815e836b05140d9800d083600240da82fb05fa1d44346891511f2067401f8255027215fc3bf86cd069106d63ad8751036906de1d9851b152a184c0898274836b0a4c28d89691102184c14d811321a21b4c3bf8f370da20d1417f4145801a106c0aa909a82730954136868d002a048c0e386df0e62051409c403d8d1a1b6c2e083b90cbe09fc13d8015a26a00f40918735002906ce00290d483371a3436d85c10786197c0d08255077209ec89a413585120102004c0050012075c002800903363f7c1b581348337146c4a641358012146c006841b0d1a0014004819b1fbd002620d8655001a1c04002875b0012225c4c389a9139a257401d82e7036a27541238973053608d443381b10146011c1958113003e2c3c3048bde808f33fc02340a382ba0cbc1d14047843618242394009883619540068701000a1d6c09a81b5048e43540db81a5010e1d444a38969125e25ac00482bd057e28fc309829b19fe2d240cb81b1008e1824009877f17be01f426e86d1014614720bdc80d03e1057e3098cff05362d243048bdf0c7a37cc58740478b1e16441ba80470fd620840bd815f0b5637ec270419b992e1dfc0c2c6b7078d04d60c2800d048e001438081b521aa0a4c3ad8751128e25a4440896b05ce40d4309835b0366044c14d81350efe3cdc368805b033504d62c78591026906d6006841b02ab1a3436d83c6806f157c10840098b1600dc3bf8dff1b4a32140aa800882633fb46f9813081af00144d4851b139a261c00682db037a0bf4173890f12ba0b140ce89d50c2626dc06b84fd07ca03cc204864900463ab20cdc345056612ea0a7c5510a3607bc18e40778c2601da09ac04700b620840bd412384da0df2006c7a70836003410186930ed629ec0918355045e096a007c6930ed629ec09185bd0cc2197c1128a5b00810036007841b0f4e07dc002875b13ce00344418977130625f46c1897f0a361d3c12281a51262329c26680b70ea21dfc1668241169214040c08187101a207413581b50e220de427440b7899a329c28d858f0b221d441668b490302053c009823b2191003600789e7083619543d381f7000a1d6c09a81a5150a078c0ea82050a3602dc4e2893b1692066c3bf90bf0da60dbc11084bd088213a4300800d1629066e28d8b490b1e16443bd8ea90336098433182650d59066e22081f50a4e066a110c55f098639aa0fac8db0c02085c19c81f4816f00140fb841b001e04d40d287a713ce078c0ea80b7040b08b44cf41d593ce2a144e489d103aa25020f8ce25036901de28d85ed0b1e)))) (q (q (ReplayFast.packedGroup 6 0x4282009c013000607ac1a583950d52282c6f7805b222e06642e2803f0cca0a9412f405b80060d2c00983951bde0eac0ce40598ea2004c001803d03d605dc4fb834b00b225ac23986690e9e1dcc137828901250166009803d051e000c4fb8071080e03b44b18b67049900f620d90a10ea203b4009803d0c46000c18483970eb62204497805905ea4024166405992c60bcc44082b900b225ac3608ca70a0220a486889650efe04cc120837a80b3258c05c81690087259419e89608083000c7bf81bf065a1ce414e8e3f0072082413883d117ea3bf201ed0a1083603b401e81a10016402483088f9174e24ba01ec0ed0c46004c00183970eb600f454287511fc623e4497896312d62bf426683c0807b0c1c28981690ea2063c4b140398e7217043a080be8027427400990a0805f000c187834b1f8e02340dd85c5020200bc66191170ca6236434d83d90cc9004e001801500260c3c00e834b01da34b43a8896312c22db44118b3c805f000c60f81010d5600e2009c41b04960b843118a8300060e5c3ad801303420102009c2e1002a02e43118a8301da195400183970eb61d4449782f312c6015c1668113169225840c081890046004c2a783c1161e172c334802f0c8200f4052837702f1010649782ed059900f64f38003072e1d6c4b4896f125e25ac36080b6805f000c60181490ee5005608a848e801740dc115400980060e5c3ad807b0a1a0a6410c8342800700f402c8009021a000c07b4005896e0082001c02f0012001c00280030b8e043400a8b671aba154425f807b09be0f9400582b900821a4c2de8dc903ce05dc58b896f0086018c4b240438012043400a800b0572001403240418012002c15c802f000e043400a8b6700f612fc6ae80030b8e110c02086190ea6018c4d840418012043400282f8801700bc0048007034a043400a855109be0f945b3807b097e35745a48a97000a000c2e387750082195434985bd1b92079c0bb82970672002c021805b00c6253a02dc551006a0ce45b3807b097e065c2748521142a16e45cd839b09cd010e2a8803509be2d9c03d8d5d12aa025408b80211bba0a02005c009005e001c0d28003021a00542a884df07ca001454b80411b9205dc14b83390d2616f40f3865516ce01ec25f877512b227440cb8043173613ec25c800a808701dc01b85b30b62126402d40418aa2137c5b3807b097e35745a48443006a0be430c875312ae065c22083b300860764274914d0b0216e46ee847909ce0e743894005800600242dd80af000900ce2c3812d0b6500863f38441015a38b2002c009021a0014001855109be0f9401087530065008600185bb005e002434986eb004100ce2f485c713ae02544d84005800a002400880030b7600bc00486930dd6132c1e98021875e076a001c00513ca00bc0d28009000e0434002875b0042005454e81cf000603144be897f19fe28b426f86130c7a175c0194003801204340178021002a000c003804100d2019c1774069821a35742a88a2d097e271415c89c913ce26b4031c551006a137c2c087ab177200dc0658c63041d010600a802f0042000c0048007021a1d6c02080598012019c20d404184c6073c54e82b913ce154425f8a2d09be175c3a980890b9a182401a850700c900860108009000617a401781a5000e043402080670105010608685e905721d5c0208b6680430014001899f000a00bc0d28977001200844d2806714d9008608680110042018c2048c0b133500860cf81bf02510046632810c800700bc00480050eb601644f280670caa0694003810d010e00844f38003039e00444be8953139227142a884bf006a065c51684410086236c290809d09e206c42c082c30be1010e19c829702fa12da008c003039e279c1318011018a2d9c26f863d031a00ce1da821c8023098c0e789e7011215445b384bf006628b426f8013031a216c2e68687006a141c121895506ce06b41ad400393ce25dc4a6899f1342269404280110006065c0ae8557025e3a8c19d85b9075200d41b48707076e283c2f64003832e02140018035013a161c03f83b309d205ac2dc871301760e741cf82910531000e0428011032e28f429b827500d620ec00180690146010c59481370e0e0d02051c28109d2168438885b7073a0e7c17540698152302a010c1a500ce021c003810d00d2073c3ab8551145a137c010897d1306175c31182cc8043043400386eb0bd2019c01089c9135a02562a8803509be16046058bff006e0482010c4bf0aa2137c5168b67039e17042f480870caa098c02b85d7011209d414080330016212c42d883b04c6154405180351422105404a80208147154411389b3029e05b42d840958caa19a43438661006a07e41d981ad02e901a60d28067010e25dc4a6899f0776266c03389a50b821bac39e810d0b02302c20480630c06067c094835b0c820d9c4c4840b01c50166004800500b201a40864059805e0024003810d000a06946328a9d0ea6020c4c08957138e26c40cb805881071d4c2a888911302271c4d8883f09c230dc516858101060fb42eb8dff052e0ce450a828502da3a22042c1890672205203fc58305e101f64d0891b06ae1b92034c75303bd00be017803d800a2792017c009005e00f439f828f0836019c3498ad905a201a4784865100fa176c2008c3f04f101f6147873f15b2) (q (ReplayFast.packedGroup 6 0x32018c059083500ae00589df000600240028017013e275200bc06d00c21adc4cc80170cd20c9a014c4c50c36130410b8b490c15001620d800b202e00a405c80090b7a1a4c005894512ba0b84001839700b20c4c4d48fdf000a0064100804300b5006634980030622002c02c8fdf0b7a277c4cc8f09098a18ec00c80551906153c18d8289178a17542bf83d313fa0f540d18c1301f900164ef8897039e2d9c2a884df00f600d401983e5075e177c4ea81e70c8e26642628bff0b720014631833680530024005895d128a243c29480451352016480b40098016277c4e680291fbe00c400589df139a188c4a2889700060e5c3ad8009007e24aa004c00b13be273401489a91fbe000c004802b061202e44a28897072e00e401e8999004605a44db89d5005a19a4020854f00060c2418887730b8a0152020c623043e133467f8ff9145a2f4c2c68506807b195444b875b00ad00e618480b9112e0e5c0f781cf0aa226640b489b700ea27542668bd28053002c4ef89cd0052276c335804d005900a601580090016000c014826f047e405c01c8073020100e60018041080e0e0c1c08e3f007100a6005802b136e002460587ab0812025c80b800300520404058852d027a37bc256854f02a20ad2015c00b128a243c01589a905ee14a44ef89cd112e01a2015c00b121e14a44ef89cd005600c64ed866b005900ae0058945121e0bdc2948009139a277c0019017006209bc11f802b005a19a43b98ef507fe2a32015c26f005500c64a2890f05ee14a431188970006072401889b70b2a302c3d58409012e00a44ea8be314f20422014cd4d04120cb41c18e3e8013002c4ef89cd128a2574170802913b63ee43358009007a3f7c016403d939a276c1f280b5007a1414277875304dd00f61f28e130cd6225c00183970ea609bc2778e010a5a266426283e90026043c0644009801625144e6802913b6277c311866b14220b847dc8897121e14a401e89a9169219d430383470bae1d544128008807b002c4a2802913b60b847dc83e5016a1d4c1378ef500f213da014c00b13be2734311894505c2225c00183970eb600a401e892a8053002c4e6802900de3f7c4d4806b017219544ef8623128a2574170889700060e5c3ad831312e635dc02b8999004626dc0e0825719fe2754320832100ee0174334867d0222099c3258c6d009230f40388165076631dc04b8e2c80bb017408b870c80ef072412e8c7d1f2a0834305406f80d6002c4ef894505c2000c11f826f009a405c0e4831300de01ce0588303151a37ba037c26f12ba188c44b8003072e266408084c507ba2a343b98def0cd2040c0b3808b024a004c7c183e90306037a035c00b128a01ac49582e113be188c0c381a1112e000c1cb875b059901ae00589df0c462514170889700060e5c3ad806b13523f7c0e78b670aa201ec26f85d70eae0b32035c003062602e432a800b12ba0b844ef83971a3201344db80750f56025c03580b10a5a008c0738151077e16cc2a78dee80d726dc0618075112e266406384c5177637642758d43022e085c32540298016405c005890f0a52277c4e6894505c2225c01489a900d300b404082391cc500a6005894513be273431182e1121e00a44b98b27039214a44ae889704de26dc8b380a106e60dc4160806900d6275401685f5022101ae00185e907ba18945468b451f2101a60398e2b063e01ba015c533013500a6005890f12ba005674d89b68027131431180170e2632147d7860a80173fc40058003002a0074187834b0026320c2d3854f1a5a1d3c18d86d9032a0f9415b807109ca435200ad09d005200540058013000600ac03481a120c243443a6807721b6426c349806a80ef1b04184877f06ba2a9c0cf82cf084e2592035c3f7046501a6009874f0056002c00182010636017c20d402b802a002c03481a10056258a034c0290e9e004c20d80638d2616f4193806900bf000c34985bd19062a341a683c480533fc484e80130e9e1a4c1708015001600a40d09061122a24bc17989470056010c641854f00c62f6c119404380060ca4546829708020262015c0b900060e5c02140298b7a000c18980290402191c015405b8636320a014c0030d260c442de8d2d1e1218ec02f84c500320154641831b032209f41398f8e8033183c00c81e90bd610c200ac74f00263fc4137800300b2320c546840504aa0b2a005d09d002a004c001805b001607fc4fb81eb06023be40ca874f049a0c6c5c88029053e12ac06986cd1cce3e02005c41b00b6144c00a80130d2616f43a7802700160684830892f11f2020403580771d2a320a03bc00306522a3420083e280d72454318892f010222042de86550b8e1d6c0ed89610d6e079426280170762056c10b86ac804f16f43498003060e0c9c01386471b1e0644015c31b0055009e3498003062216f40138055190601a618d82890baa06441e981630cbe43e460984b301fa068a02ac003151a0d341de83db04aa015412981ec808b020457b82df06520112032c07d1299018e7fe909a808b320c0bb854f008a372202dc0130b4e106c00980030d2616f402d81010806041c3308cd10e9e08fc137837e80b7004c00180db0c7214cc3a7826f01c21aea015c02b190501662de869300060e441928100807f068417a81cc807b06840e64013a13a106c01e801300b2) (ReplayFast.packedGroup 5 0x4c18b80030f3e0c1c1c28be90e7e1e5425988c5087e300c06981410416382c1e48f0f0cca1204546401380060c1c5f481bf03c10026004800b890a0002004c0090016003600089e7150a0b840018007021a0e5c02680cd02de35742a88263003e00344a7804112a900362a88035145a35745a48033001a0ad44d785010041003619b864b01f20ccc4b5400b801207240008003000e04341cb814b0afe002c0068641018201343a989a3136242f40118314801b0b840268087016603bc2628d431bb228544cf894d05c6004a005c73d0006052c7a5879f0dd6170421990288013000400183350835001610988fc8003000c00589df000a0d2c00485c7001a26a47ef8015125618c400b89f703d601c40ca8b67049a0c6c6418773172226dc06889db05b22a8c4ea8adb06460ec46e381030002083a00bc00b13be00544958009000600141a5895d002e00644ea8fd113b6320c784831b0ca20fdc36c4019802e002c0068fdf0012001400c841b00060c3c1a58c8306361b640ca83e503160ada00cc0090b76005c005801512562574174800d1fbe277c4d48005112e243c01289b7038214c472680a102b215fc2c48ac5081200644cc863901d2448c225831b00a2014c46884a70732012a00cc631098a006c118810b07ca1c4c52281d2802f002c00a892b12ba0ba40068fdf13be18c44d480090b8e0014001855116ce137c1f2801713aa06ac7e889db20d616f46e485df02ee19440e8801d121e02f4160401793523f7c2e385e9012a26da00ac00b001a26a40048003000a0d2c0728f71061a01c45b380190835003600485a70009002600180050696002c4ef89cd001227dc038800d13523f7c016866916ca1dca006c00303d605dc4fb834b0d52023c5b889db0b8a282c6f78bf515ba088c1148283009d00260058003000a005400e890f00123f7c4d489cd12ba003449582e913be225c4db8e4d0142290467f8159158a38b415d8554802b002c0048fdf1352003449589df000a000c079899922d61314118890f13c607f2004c00b000600141a58009002d00360058003000a0d2c00680271fbe00a400a8772805326a4001854f051209b40fd807109ca024c00e80f2804f000c1a5801784de1dcc6de80158cd200b2006c00b07f90026005895d00120014001834b0016107c0178fee8013005448740058016405c0028009001625144ef8003002e275430c800d00623f7c0148973004e080418d805f1ad5009e0048005001a009c20d4029935227540e489df112e000c1cb899900c613144ed82d90e22288411d8028801b002c4a280090056266432380311352154457e890f0046))) (q (ReplayFast.packedGroup 4 0x24005810d0886000c00080091e96052c2dd800d00220e2400240118e7a0852002c001021a001c001800902e605c42a7814b0afe002c02685b1098616cc043879f1e961cf40068005017217a42e383970f2a1adc143812718ca073c04a864b123a26c41e78322800b15fc02685bb06322f1400285b30c7205440a68118801b000c000814b0afe00240b9804d0b761cf47a581710a9e1e7c31d814d22de01240a0800d0416310c1e581c303ba178c16483e50812137c16e400d80061e7c1c3400b80061e7c375800e8013106c004800d000600040058be90e7e1e7c1c2879509661adc003810d066a231411b8011133e35744824011802214c4012864d11c2102419f8090802326846ae8906801b000c000800b0f3e0e1477090c50002001c0048003009a002c5f4873f0f3e0e143ca84b31e9601240938ee10bd20ae4086811d008e0044000800300162fa439f879f070a1e542598f4b00920024770800705ea050415384d701d62fd4357876f091a31ea005c41b002a00040018335001a002a00ac001000e0024001810d072e17a40a5804d0afe005400b866921ee047c153851715c20b8c5a484430aa21eac04a867d10d5005e17787530371005639e800302963d2c3cf86eb0b8210cc10a400980020024009c00317d21cfc3cf83850f2a) (q (ReplayFast.packedGroup 3 0x1e7c0868009000a002c0068007124e27444ac87530dca275c35b800e801b000c3cf83850e7e08f43ca828b071e072c32840078002001c0018009000a002c17a804d02e605c42a785c7021a0e5c0088065039e3574060800d0b0200ec4d840118002001c00582f5000a0024001879f14f60e3c0218650801b146c26f8bc5006e0032005c0010012004c005841a801b16cc01981610ff620cc1f8400b85c2000c003879f14f6291c12d40058002000c00481710a9e05cc003879f021a3d2c0a5800505720e14009823d024e050408c83090a62009402685e90016011c21c400b8afe266c06a84fd0c72102419f40058002) (ReplayFast.packedGroup 1 0xfb0836000403380ff0002000c3d183110d4a2aec18d8a2a8003106c002800301ba0002002c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h58 h59 h60 h61 h64 h81 h93 h97 h107 h112 h122 h125 h188
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1027 u5 5),Z1731,Z2640⟩,⟨⟨Z437,(R Z3911 u93 93),Z437,Z437⟩,Z1204,(R u70 Z1940 70),Z2770⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u93 93),(R Z4022 u107 107),(R (R (R Z632 u69 69) u73 73) u93 93),(R (R (R Z632 u69 69) u73 73) u93 93)⟩,Z1402,(R (R (R Z2194 u41 41) u59 59) u171 171),Z2859⟩,⟨⟨Z854,Z4097,Z854,Z854⟩,Z1565,(R u48 Z2383 48),Z3242⟩⟩,⟨⟨⟨Z164,Z3550,Z164,Z164⟩,(R u70 Z1086 70),Z1799,(R u60 Z2656 60)⟩,⟨⟨Z484,Z3953,Z484,Z484⟩,Z1298,(R u71 Z1988 71),Z2792⟩,⟨⟨(R u70 Z677 70),Z4041,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u61 Z1432 61),Z2238,Z2903⟩,⟨⟨Z899,Z4117,Z899,Z899⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2430 u107 107) u112 112),Z3299⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3651,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u7 Z1127 7),Z1842,Z2683⟩,⟨⟨Z532,Z3986,Z532,Z532⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2023,Z2811⟩,⟨⟨(R u71 Z721 71),Z4059,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1502,Z2313,(R u121 Z3040 121)⟩,⟨⟨Z942,Z4138,Z942,Z942⟩,Z1632,(R u121 Z2525 121),Z3359⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3825,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1172,(R u97 Z1889 97),(R Z2748 u125 125)⟩,⟨⟨Z575,Z4004,Z575,Z575⟩,(R u60 Z1379 60),(R (R (R Z2140 u41 41) u58 58) u170 170),Z2836⟩,⟨⟨Z760,(R Z4078 u93 93),Z760,Z760⟩,Z1536,(R u48 Z2341 48),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z988,Z4167,Z988,Z988⟩,(R u97 (R u65 Z1685 65) 97),(R Z2589 u122 122),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3496,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R (R Z1055 u69 69) u81 81) u93 93),Z1746,Z2644⟩,⟨⟨Z459,(R Z3919 u107 107),Z459,Z459⟩,Z1213,(R u70 Z1947 70),Z2778⟩,⟨⟨(R u6 Z648 6),Z4027,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1407,Z2225,Z2875⟩,⟨⟨Z863,Z4102,Z863,Z863⟩,Z1570,(R u48 Z2387 48),Z3247⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3608,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u70 Z1095 70),Z1804,(R u60 Z2661 60)⟩,⟨⟨Z493,Z3961,Z493,Z493⟩,Z1306,(R u71 Z1997 71),Z2797⟩,⟨⟨(R u7 Z688 7),Z4046,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1481,(R u60 (R u48 Z2242 48) 60),Z2909⟩,⟨⟨Z905,Z4122,Z905,Z905⟩,(R (R Z1613 u64 64) u160 160),(R u48 Z2437 48),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3689,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),Z1849,Z2692⟩,⟨⟨(R Z552 u140 140),Z3990,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1362,Z2038,Z2815⟩,⟨⟨(R u71 Z729 71),Z4064,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1519,(R Z2326 u125 125),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z951,Z4149,Z951,Z951⟩,Z1636,Z2560,Z3376⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3867,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1181,(R Z1902 u69 69),Z2753⟩,⟨⟨Z579,Z4008,Z579,Z579⟩,(R u60 Z1384 60),Z2156,Z2841⟩,⟨⟨(R Z787 u112 112),(R Z4083 u93 93),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1540,Z2361,Z3204⟩,⟨Z993,Z1705,Z2594,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3505,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1063 6),Z1763,Z2648⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3929,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,(R (R (R Z1263 u73 73) u81 81) u93 93),Z1952,Z2783⟩,⟨⟨(R u70 Z661 70),Z4032,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,(R u60 (R u48 Z2229 48) 60),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z884,Z4107,Z884,Z884⟩,(R Z1582 u93 93),(R u48 Z2392 48),Z3257⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3632,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1102 70),(R Z1825 u164 164),(R u60 Z2665 60)⟩,⟨⟨Z506,Z3971,Z506,Z506⟩,(R Z1318 u122 122),(R u71 Z2003 71),Z2803⟩,⟨⟨(R u7 Z697 7),Z4050,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1485,(R (R (R Z2272 u107 107) u112 112) u124 124),(R u121 Z2937 121)⟩,⟨⟨Z913,(R Z4127 u107 107),Z913,Z913⟩,Z1617,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3320⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3749,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),(R (R Z1874 u5 5) u33 33),(R Z2698 u124 124)⟩,⟨⟨Z557,Z3994,Z557,Z557⟩,Z1370,(R Z2061 u112 112),Z2823⟩,⟨⟨Z739,Z4068,Z739,Z739⟩,Z1525,(R u48 Z2330 48),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R Z975 u148 148),Z4154,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u97 (R u65 Z1670 65) 97),(R (R Z2567 u58 58) u178 178),Z3384⟩⟩,⟨⟨⟨Z421,Z3872,Z421,Z421⟩,Z1190,(R u6 Z1918 6),Z2757⟩,⟨⟨Z586,Z4014,Z586,Z586⟩,(R u60 Z1388 60),Z2165,Z2846⟩,⟨⟨(R u1 Z795 1),(R Z4088 u93 93),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1545,Z2372,(R Z3208 u125 125)⟩,⟨Z1000,(R Z1716 u33 33),(R (R (R Z2618 u49 49) u59 59) u179 179),Z3443⟩⟩⟩,⟨⟨⟨⟨Z141,Z3524,Z141,Z141⟩,(R u6 Z1074 6),(R u97 Z1775 97),(R u60 Z2652 60)⟩,⟨⟨Z477,Z3940,Z477,Z477⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u7 Z1968 7),Z2787⟩,⟨⟨(R u70 Z670 70),Z4036,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1425 u124 124),(R u48 Z2234 48),Z2890⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z4112,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1589,Z2401,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3641,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1113 7),Z1835,Z2676⟩,⟨⟨Z527,Z3982,Z527,Z527⟩,Z1322,(R u48 Z2013 48),Z2807⟩,⟨⟨(R Z709 u143 143),Z4054,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1492,(R (R Z2298 u41 41) u173 173),(R u121 Z2944 121)⟩,⟨⟨Z924,Z4133,Z924,Z924⟩,Z1626,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3328⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3816,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1156 71),Z1881,Z2729⟩,⟨⟨Z566,Z3998,Z566,Z566⟩,Z1374,(R u121 (R u97 Z2107 97) 121),Z2832⟩,⟨⟨Z751,Z4073,Z751,Z751⟩,(R Z1530 u93 93),Z2334,(R u61 Z3129 61)⟩,⟨⟨Z980,Z4160,Z980,Z980⟩,(R u97 (R u65 Z1679 65) 97),Z2580,Z3390⟩⟩,⟨⟨⟨Z428,Z3903,Z428,Z428⟩,Z1196,(R u6 Z1924 6),Z2764⟩,⟨⟨(R Z604 u5 5),(R Z4018 u93 93),(R Z604 u5 5),(R Z604 u5 5)⟩,Z1392,(R Z2169 u122 122),Z2855⟩,⟨⟨Z847,(R Z4092 u107 107),Z847,Z847⟩,Z1553,(R Z2378 u112 112),(R u61 Z3226 61)⟩,⟨Z1004,(R u97 Z1724 97),Z2628,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1028 u5 5),Z1733,Z2641⟩,⟨⟨Z440,Z3913,Z440,Z440⟩,Z1207,(R u70 Z1941 70),Z2771⟩,⟨⟨Z633,Z4023,Z633,Z633⟩,Z1403,(R (R Z2195 u59 59) u171 171),Z2862⟩,⟨⟨Z856,Z4098,Z856,Z856⟩,Z1566,(R u48 Z2384 48),Z3243⟩⟩,⟨⟨⟨Z187,Z3551,Z187,Z187⟩,(R u70 Z1089 70),Z1800,(R u60 Z2658 60)⟩,⟨⟨Z486,Z3955,Z486,Z486⟩,Z1300,(R u71 Z1991 71),Z2793⟩,⟨⟨(R u70 Z679 70),Z4042,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u61 Z1437 61),(R u60 Z2239 60),Z2906⟩,⟨⟨Z900,Z4118,Z900,Z900⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2431 u107 107) u112 112),Z3305⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3661,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1129 7),Z1846,Z2685⟩,⟨⟨Z538,(R Z3987 u93 93),Z538,Z538⟩,Z1353,(R u48 Z2025 48),Z2812⟩,⟨⟨(R u71 Z723 71),Z4061,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1505,Z2317,(R (R Z3050 u107 107) u124 124)⟩,⟨⟨(R (R Z945 u67 67) u81 81),Z4139,(R (R Z945 u67 67) u81 81),(R (R Z945 u67 67) u81 81)⟩,Z1633,(R u121 (R u97 Z2528 97) 121),Z3372⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3854,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1174,(R u97 Z1890 97),(R Z2750 u125 125)⟩,⟨⟨Z576,Z4005,Z576,Z576⟩,Z1380,(R (R (R Z2141 u41 41) u58 58) u170 170),Z2837⟩,⟨⟨Z768,(R Z4079 u93 93),Z768,Z768⟩,Z1537,(R u48 Z2342 48),Z3198⟩,⟨Z989,(R u97 Z1687 97),(R Z2591 u122 122),Z3420⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3498,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R (R Z1056 u69 69) u81 81) u93 93),Z1751,Z2645⟩,⟨⟨Z460,Z3921,Z460,Z460⟩,Z1214,(R u70 Z1949 70),Z2780⟩,⟨⟨(R u6 Z650 6),Z4028,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1409,(R u60 Z2226 60),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z866,(R Z4103 u107 107),Z866,Z866⟩,Z1578,(R u48 Z2388 48),Z3254⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3610,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1097 70),(R Z1820 u164 164),(R u60 Z2662 60)⟩,⟨⟨Z495,Z3965,Z495,Z495⟩,Z1307,(R u71 Z1999 71),Z2800⟩,⟨⟨(R u7 Z691 7),Z4047,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1482,(R u60 Z2243 60),Z2910⟩,⟨⟨Z907,(R Z4123 u107 107),Z907,Z907⟩,Z1614,(R u48 Z2439 48),Z3317⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3690,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),Z1850,(R Z2694 u124 124)⟩,⟨⟨(R Z553 u140 140),Z3991,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1365,Z2043,Z2817⟩,⟨⟨(R u71 Z730 71),Z4065,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1520,(R Z2327 u125 125),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z952,Z4151,Z952,Z952⟩,Z1637,(R (R (R Z2562 u49 49) u58 58) u178 178),Z3378⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3868,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1184,Z1905,Z2754⟩,⟨⟨Z580,Z4011,Z580,Z580⟩,(R u60 Z1385 60),Z2158,Z2843⟩,⟨⟨(R Z789 u112 112),(R Z4084 u93 93),(R Z789 u112 112),(R Z789 u112 112)⟩,Z1541,Z2362,(R (R Z3205 u122 122) u125 125)⟩,⟨Z995,Z1707,Z2613,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3517,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1069 6),(R Z1768 u33 33),(R u60 Z2649 60)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3931,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1269,Z1958,Z2784⟩,⟨⟨(R u70 Z664 70),Z4033,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1418,(R u48 Z2230 48),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z886,Z4108,Z886,Z886⟩,(R Z1583 u93 93),Z2393,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3633,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),Z1828,Z2666⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),Z3975,(R (R (R Z522 u67 67) u73 73) u107 107),(R (R (R Z522 u67 67) u73 73) u107 107)⟩,(R Z1319 u122 122),(R u71 Z2004 71),Z2804⟩,⟨⟨(R u7 Z703 7),Z4051,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1486,(R (R (R Z2274 u107 107) u112 112) u124 124),(R u121 Z2938 121)⟩,⟨⟨Z916,(R Z4128 u107 107),Z916,Z916⟩,Z1620,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3321⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3756,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),(R (R Z1875 u5 5) u33 33),(R Z2699 u124 124)⟩,⟨⟨Z560,(R Z3995 u107 107),Z560,Z560⟩,Z1371,(R Z2062 u112 112),Z2824⟩,⟨⟨(R u48 Z743 48),Z4070,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1526,(R u48 Z2331 48),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R Z977 u148 148),Z4156,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u97 (R u65 Z1673 65) 97),Z2570,Z3385⟩⟩,⟨⟨⟨Z424,Z3895,Z424,Z424⟩,Z1191,(R u6 Z1920 6),Z2758⟩,⟨⟨Z592,Z4015,Z592,Z592⟩,Z1389,(R Z2166 u122 122),Z2847⟩,⟨⟨(R u1 Z798 1),(R Z4089 u93 93),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1546,Z2374,(R (R Z3209 u122 122) u125 125)⟩,⟨Z1001,(R u97 Z1720 97),Z2621,Z3445⟩⟩⟩,⟨⟨⟨⟨Z161,Z3545,Z161,Z161⟩,(R u6 Z1076 6),Z1778,Z2653⟩,⟨⟨Z478,Z3947,Z478,Z478⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u7 Z1976 7),Z2788⟩,⟨⟨(R u70 Z673 70),Z4037,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1426 u124 124),(R u60 (R u48 Z2235 48) 60),Z2896⟩,⟨⟨(R (R Z895 u66 66) u81 81),(R Z4113 u107 107),(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,Z1590,Z2422,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3642,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),Z1837,Z2677⟩,⟨⟨Z528,Z3983,Z528,Z528⟩,Z1339,(R u48 Z2016 48),Z2808⟩,⟨⟨(R u71 Z714 71),Z4056,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1493,Z2303,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z929,Z4134,Z929,Z929⟩,Z1627,(R u121 Z2516 121),Z3351⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3817,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1158,(R u97 Z1883 97),Z2736⟩,⟨⟨Z567,Z4001,Z567,Z567⟩,Z1375,Z2117,Z2833⟩,⟨⟨(R u48 Z752 48),Z4075,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1532 u93 93),Z2335,Z3158⟩,⟨⟨Z981,Z4161,Z981,Z981⟩,(R u97 (R u65 Z1681 65) 97),Z2583,Z3412⟩⟩,⟨⟨⟨Z431,Z3905,Z431,Z431⟩,Z1198,(R u6 Z1925 6),Z2765⟩,⟨⟨Z610,Z4019,Z610,Z610⟩,(R u60 Z1393 60),Z2188,Z2856⟩,⟨⟨Z849,Z4093,Z849,Z849⟩,Z1555,(R Z2379 u112 112),(R u61 Z3227 61)⟩,⟨Z1005,(R u97 Z1725 97),Z2629,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1034,Z1736,Z2642⟩,⟨⟨Z442,Z3915,Z442,Z442⟩,Z1210,(R u70 Z1944 70),Z2776⟩,⟨⟨(R u6 Z644 6),Z4025,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1404,Z2223,Z2863⟩,⟨⟨Z858,Z4100,Z858,Z858⟩,Z1567,(R u48 Z2385 48),Z3245⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3602,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u70 Z1091 70),Z1801,Z2659⟩,⟨⟨Z487,Z3957,Z487,Z487⟩,Z1301,(R u71 Z1993 71),Z2794⟩,⟨⟨Z682,Z4043,Z682,Z682⟩,(R u61 Z1443 61),(R u60 (R u48 Z2240 48) 60),Z2907⟩,⟨⟨Z902,Z4119,Z902,Z902⟩,(R (R Z1611 u64 64) u160 160),(R Z2432 u112 112),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3663,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1130 7),Z1847,Z2686⟩,⟨⟨(R Z550 u140 140),(R Z3988 u93 93),(R Z550 u140 140),(R Z550 u140 140)⟩,Z1354,(R u48 Z2028 48),Z2813⟩,⟨⟨(R u71 Z726 71),Z4062,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1506,(R Z2323 u125 125),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R (R Z947 u67 67) u81 81),Z4147,(R (R Z947 u67 67) u81 81),(R (R Z947 u67 67) u81 81)⟩,Z1634,(R u121 (R u97 Z2531 97) 121),Z3373⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3865,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1176,Z1892,(R Z2751 u125 125)⟩,⟨⟨Z577,Z4006,Z577,Z577⟩,Z1381,(R (R Z2143 u58 58) u170 170),Z2839⟩,⟨⟨Z771,(R (R Z4080 u93 93) u107 107),Z771,Z771⟩,Z1538,Z2354,Z3199⟩,⟨Z990,Z1693,(R Z2592 u122 122),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3500,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1057,Z1752,Z2646⟩,⟨⟨Z463,Z3925,Z463,Z463⟩,Z1215,(R u70 Z1950 70),Z2781⟩,⟨⟨(R u6 Z651 6),Z4030,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1412,Z2227,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z868,Z4104,Z868,Z868⟩,Z1579,(R u48 Z2389 48),Z3255⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3611,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1099 70),(R Z1823 u164 164),Z2663⟩,⟨⟨Z496,Z3967,Z496,Z496⟩,Z1312,(R u71 Z2000 71),Z2801⟩,⟨⟨(R u7 Z694 7),Z4048,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1483,Z2264,Z2911⟩,⟨⟨Z909,(R Z4125 u107 107),Z909,Z909⟩,Z1615,(R u48 Z2444 48),Z3318⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3696,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1146 71),Z1851,(R Z2695 u124 124)⟩,⟨⟨Z554,Z3992,Z554,Z554⟩,Z1368,Z2049,Z2818⟩,⟨⟨(R u71 Z732 71),Z4066,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1522,(R Z2328 u125 125),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z963,Z4152,Z963,Z963⟩,Z1638,(R (R (R Z2563 u49 49) u58 58) u178 178),Z3380⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3870,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1186,(R u6 Z1909 6),Z2755⟩,⟨⟨Z581,Z4012,Z581,Z581⟩,Z1386,Z2161,Z2844⟩,⟨⟨(R Z790 u112 112),(R Z4085 u93 93),(R Z790 u112 112),(R Z790 u112 112)⟩,Z1543,Z2363,(R (R Z3206 u122 122) u125 125)⟩,⟨Z998,Z1710,(R (R (R Z2615 u49 49) u59 59) u179 179),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3519,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1071 6),(R Z1769 u33 33),Z2650⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3935,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1286,(R u7 Z1965 7),Z2785⟩,⟨⟨(R u70 Z667 70),(R Z4034 u93 93),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1423 u124 124),(R u60 Z2231 60),Z2886⟩,⟨⟨Z889,Z4109,Z889,Z889⟩,(R Z1586 u93 93),Z2395,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3635,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1105,Z1831,(R u60 Z2667 60)⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u107 107),Z3977,(R (R (R Z524 u67 67) u73 73) u107 107),(R (R (R Z524 u67 67) u73 73) u107 107)⟩,(R Z1320 u122 122),Z2005,Z2805⟩,⟨⟨(R u7 Z704 7),Z4052,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,Z2276,(R u121 Z2942 121)⟩,⟨⟨Z919,(R Z4130 u107 107),Z919,Z919⟩,Z1622,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3323⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3810,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u71 Z1153 71),(R u97 Z1879 97),Z2700⟩,⟨⟨Z564,(R Z3996 u107 107),Z564,Z564⟩,Z1372,(R u121 Z2096 121),Z2829⟩,⟨⟨(R u48 Z746 48),Z4071,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1528 u93 93),(R u48 Z2332 48),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z978,Z4157,Z978,Z978⟩,(R u97 (R u65 Z1675 65) 97),Z2571,Z3386⟩⟩,⟨⟨⟨Z425,Z3899,Z425,Z425⟩,Z1193,(R u6 Z1921 6),Z2759⟩,⟨⟨(R Z601 u5 5),Z4016,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u60 Z1390 60),(R Z2167 u122 122),Z2849⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4090,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1547,(R Z2376 u112 112),Z3211⟩,⟨Z1002,(R u97 Z1721 97),Z2626,Z3446⟩⟩⟩,⟨⟨⟨⟨Z162,Z3546,Z162,Z162⟩,(R u6 Z1077 6),(R u97 Z1784 97),Z2654⟩,⟨⟨Z480,Z3949,Z480,Z480⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1977 7),Z2790⟩,⟨⟨(R u70 Z674 70),(R Z4038 u107 107),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1427 u124 124),(R u48 Z2236 48),Z2898⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z4114,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1595,Z2424,Z3292⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3644,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),Z1839,Z2679⟩,⟨⟨Z529,Z3984,Z529,Z529⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u48 Z2019 48),Z2809⟩,⟨⟨(R u71 Z717 71),Z4057,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1494,Z2304,(R u121 Z3036 121)⟩,⟨⟨Z931,Z4135,Z931,Z931⟩,Z1628,(R u121 Z2519 121),Z3352⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3820,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1163,(R u97 Z1884 97),Z2742⟩,⟨⟨Z569,Z4002,Z569,Z569⟩,Z1376,Z2135,Z2834⟩,⟨⟨(R u48 Z755 48),Z4076,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1534,Z2336,(R u61 Z3166 61)⟩,⟨⟨Z982,Z4163,Z982,Z982⟩,(R u97 (R u65 Z1682 65) 97),Z2586,Z3413⟩⟩,⟨⟨⟨Z433,Z3907,Z433,Z433⟩,Z1200,(R u70 Z1935 70),Z2766⟩,⟨⟨(R (R (R Z627 u69 69) u73 73) u93 93),Z4020,(R (R (R Z627 u69 69) u73 73) u93 93),(R (R (R Z627 u69 69) u73 73) u93 93)⟩,(R u60 Z1394 60),(R (R (R Z2191 u41 41) u59 59) u171 171),Z2857⟩,⟨⟨Z850,Z4095,Z850,Z850⟩,Z1558,(R Z2381 u112 112),Z3231⟩,⟨Z1013,(R u97 Z1727 97),Z2630,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3495,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R (R (R Z1051 u69 69) u81 81) u93 93),(R Z1745 u66 66),Z2643⟩,⟨⟨Z443,Z3917,Z443,Z443⟩,Z1212,(R u70 Z1946 70),Z2777⟩,⟨⟨(R u6 Z647 6),Z4026,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1406,(R u48 Z2224 48),Z2869⟩,⟨⟨Z860,Z4101,Z860,Z860⟩,Z1569,(R u48 Z2386 48),Z3246⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3603,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u70 Z1093 70),Z1803,Z2660⟩,⟨⟨Z490,(R Z3959 u107 107),Z490,Z490⟩,Z1303,(R u71 Z1994 71),Z2796⟩,⟨⟨Z686,Z4044,Z686,Z686⟩,(R (R Z1449 u25 25) u157 157),(R u48 Z2241 48),Z2908⟩,⟨⟨Z903,Z4121,Z903,Z903⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2433 u107 107) u112 112),(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3670,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1139 71),Z1848,Z2689⟩,⟨⟨(R Z551 u140 140),Z3989,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1359,Z2034,Z2814⟩,⟨⟨(R u71 Z727 71),(R Z4063 u93 93),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1518,(R Z2325 u125 125),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R (R Z950 u67 67) u81 81),Z4148,(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,Z1635,Z2541,Z3375⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3866,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1178,(R u97 Z1895 97),(R Z2752 u125 125)⟩,⟨⟨Z578,Z4007,Z578,Z578⟩,(R u60 Z1382 60),Z2154,Z2840⟩,⟨⟨Z777,(R Z4081 u93 93),Z777,Z777⟩,Z1539,Z2360,Z3200⟩,⟨Z992,Z1704,(R Z2593 u122 122),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3501,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1060 6),Z1754,Z2647⟩,⟨⟨Z466,Z3927,Z466,Z466⟩,(R u121 Z1246 121),(R u70 Z1951 70),Z2782⟩,⟨⟨(R u6 Z653 6),Z4031,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1413,(R u48 Z2228 48),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z882,Z4106,Z882,Z882⟩,(R Z1581 u93 93),(R u48 Z2390 48),Z3256⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3613,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1100 70),(R Z1824 u164 164),(R u60 Z2664 60)⟩,⟨⟨Z500,Z3969,Z500,Z500⟩,(R Z1317 u122 122),(R u71 Z2002 71),Z2802⟩,⟨⟨(R u7 Z695 7),(R Z4049 u93 93),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1484,(R (R (R Z2270 u107 107) u112 112) u124 124),(R u121 Z2936 121)⟩,⟨⟨Z911,(R Z4126 u107 107),Z911,Z911⟩,Z1616,(R u48 Z2450 48),Z3319⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3746,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),Z1852,(R Z2697 u124 124)⟩,⟨⟨Z555,Z3993,Z555,Z555⟩,Z1369,(R Z2059 u112 112),Z2819⟩,⟨⟨Z735,(R Z4067 u107 107),Z735,Z735⟩,Z1523,Z2329,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R Z973 u148 148),Z4153,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1639,(R (R (R Z2565 u49 49) u58 58) u178 178),Z3382⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3871,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1187,(R u6 Z1912 6),Z2756⟩,⟨⟨Z583,Z4013,Z583,Z583⟩,Z1387,(R Z2164 u122 122),Z2845⟩,⟨⟨(R Z791 u112 112),(R Z4086 u93 93),(R Z791 u112 112),(R Z791 u112 112)⟩,Z1544,Z2365,(R (R Z3207 u122 122) u125 125)⟩,⟨Z999,(R Z1715 u33 33),(R (R (R Z2616 u49 49) u59 59) u179 179),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3521,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1073 6),(R u97 Z1773 97),Z2651⟩,⟨⟨Z474,Z3937,Z474,Z474⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u7 Z1967 7),Z2786⟩,⟨⟨(R u70 Z668 70),Z4035,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1424 u124 124),(R u60 Z2233 60),Z2887⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z4111,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1587,Z2399,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3639,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1110,Z1833,Z2674⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u107 107),Z3980,(R (R (R Z526 u67 67) u73 73) u107 107),(R (R (R Z526 u67 67) u73 73) u107 107)⟩,(R Z1321 u122 122),Z2011,Z2806⟩,⟨⟨(R u7 Z706 7),(R Z4053 u107 107),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1488,(R u61 Z2279 61),(R u121 Z2943 121)⟩,⟨⟨Z921,(R Z4131 u107 107),Z921,Z921⟩,Z1623,(R (R (R u48 Z2460 48) u64 64) u176 176),Z3327⟩⟩,⟨⟨⟨Z315,Z3811,Z315,Z315⟩,(R u71 Z1155 71),Z1880,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z565,Z3997,Z565,Z565⟩,Z1373,(R u121 (R u97 Z2098 97) 121),Z2830⟩,⟨⟨(R u48 Z749 48),Z4072,(R u48 Z749 48),(R u48 Z749 48)⟩,(R Z1529 u93 93),(R u48 Z2333 48),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z979,Z4158,Z979,Z979⟩,(R u97 (R u65 Z1676 65) 97),Z2579,Z3388⟩⟩,⟨⟨⟨Z427,Z3900,Z427,Z427⟩,Z1194,(R u6 Z1923 6),Z2760⟩,⟨⟨(R Z602 u5 5),Z4017,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u60 Z1391 60),(R Z2168 u122 122),Z2850⟩,⟨⟨Z845,Z4091,Z845,Z845⟩,Z1552,(R Z2377 u112 112),(R u61 Z3225 61)⟩,⟨Z1003,(R u97 Z1722 97),Z2627,Z3449⟩⟩⟩,⟨⟨⟨⟨Z163,Z3548,Z163,Z163⟩,(R Z1079 u150 150),(R (R Z1797 u67 67) u107 107),(R u60 Z2655 60)⟩,⟨⟨Z481,(R Z3951 u93 93),Z481,Z481⟩,Z1297,(R u7 Z1978 7),Z2791⟩,⟨⟨(R u70 Z676 70),Z4039,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1431,(R u60 Z2237 60),Z2902⟩,⟨⟨Z898,Z4116,Z898,Z898⟩,Z1601,(R (R Z2429 u107 107) u112 112),Z3294⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3645,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),Z1841,Z2680⟩,⟨⟨Z530,Z3985,Z530,Z530⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u48 Z2022 48),Z2810⟩,⟨⟨(R u71 Z720 71),Z4058,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1496,Z2307,(R u121 Z3038 121)⟩,⟨⟨Z933,Z4136,Z933,Z933⟩,Z1629,(R u121 (R u97 Z2522 97) 121),Z3353⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3823,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1170,Z1886,(R Z2747 u125 125)⟩,⟨⟨Z574,Z4003,Z574,Z574⟩,Z1378,(R (R (R Z2138 u41 41) u58 58) u170 170),Z2835⟩,⟨⟨(R u48 Z758 48),(R Z4077 u93 93),(R u48 Z758 48),(R u48 Z758 48)⟩,Z1535,(R u48 Z2340 48),(R u61 Z3167 61)⟩,⟨⟨Z986,Z4164,Z986,Z986⟩,(R u97 (R u65 Z1684 65) 97),(R Z2588 u122 122),Z3415⟩⟩,⟨⟨⟨Z434,Z3909,Z434,Z434⟩,Z1202,(R u70 Z1938 70),Z2768⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u93 93),Z4021,(R (R (R Z631 u69 69) u73 73) u93 93),(R (R (R Z631 u69 69) u73 73) u93 93)⟩,(R u60 Z1395 60),(R (R (R Z2193 u41 41) u59 59) u171 171),Z2858⟩,⟨⟨Z852,Z4096,Z852,Z852⟩,Z1560,Z2382,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z1015,Z1730,Z2639,Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
