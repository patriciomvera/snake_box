import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 138550948364346) (lf 548899) (lf 548899)) (lf 101716973625493) (lf 46734814781461) (lf 1153051262549885104)) (node (lf 6241394717) (lf 8389107765) (lf 139103053717709) (lf 140204310388927)) (node (lf 56627600613411) (lf 117111478853827) (lf 1612349146651181126) (lf 3359035)) (node (lf 11879686315) (lf 129207314800843) (lf 13429720636300764741676) (lf 3211631))) (node (node (node (lf 1433759) (lf 138552693194836) (lf 1433759) (lf 1433759)) (lf 135252682408102) (lf 990910679573217428) (lf 2089207)) (node (lf 14966579355) (lf 1135011022027194524) (lf 139652943790238) (lf 3219847)) (node (lf 22542605918217) (lf 56629748359235) (lf 136904835916005) (lf 3227975)) (node (lf 4228243499) (lf 14027432133) (lf 139104127590605) (lf 3473785))) (node (node (node (lf 117110136283283) (lf 128658162139236) (lf 117110136283283) (lf 117110136283283)) (lf 136901614280873) (lf 12765570287955625000986) (lf 1153058410315186392)) (node (lf 11476983971) (lf 1441185969646010400) (lf 15369789603) (lf 3162383)) (node (lf 8560081976655523119240) (lf 1477220814650114056) (lf 16712016041) (lf 3424599)) (node (lf 1450033) (lf 14027448523) (lf 16040943791) (lf 3473791))) (node (node (lf 120407060603027) (lf 105015911211163) (lf 999919527894007962) (lf 140754468700348)) (node (lf 95119098552483) (lf 14161600707) (lf 130307766132963) (lf 3227943)) (node (lf 129204361715875) (lf 8560262142083443769480) (lf 131407411962027) (lf 3424613)) (node (lf 12148170915) (lf 114912791199944) (lf 16040960177) (lf 116560312827956)))) (node (node (node (node (lf 1597603) (lf 125357748158536) (lf 1597603) (lf 1597603)) (lf 828761849185206420) (lf 1531270608053633044) (lf 203416228479026)) (node (lf 10537361557) (lf 68723570810909) (lf 1135028616763703452) (lf 1153061708850118846)) (node (lf 96218610196643) (lf 125908377182403) (lf 13208364209366475784230) (lf 3309887)) (node (lf 11879686309) (lf 1679437) (lf 15906726093) (lf 3342703))) (node (node (node (lf 10403094675) (lf 126458467762266) (lf 10403094675) (lf 10403094675)) (lf 466997) (lf 6376022087) (lf 25233924152)) (node (lf 1319068) (lf 8523341871) (lf 7181475939) (lf 3416479)) (node (lf 10920724719606218129416) (lf 6912794691) (lf 15638257865) (lf 3162443)) (node (lf 7449600047) (lf 15906480325) (lf 69826438324327) (lf 3219847))) (node (node (node (lf 116560313417877) (lf 128658296356966) (lf 116560313417877) (lf 116560313417877)) (lf 34638576115739) (lf 122610379350219) (lf 2072701)) (node (lf 15235113123) (lf 4765294659) (lf 15772442819) (lf 3293455)) (node (lf 1400875) (lf 119310502125765) (lf 1925227) (lf 3391835)) (node (lf 97318524526761) (lf 13893198023) (lf 17114718415) (lf 109962437656616))) (node (node (lf 120409073901723) (lf 846779546229620890) (lf 51133398294557) (lf 69826438225983)) (node (lf 125905692565667) (lf 8338874188302428700867) (lf 125909316706469) (lf 3195179)) (node (lf 1053937981860438178) (lf 58829979639883) (lf 1071986469458690218) (lf 3408231)) (node (lf 1466515) (lf 5704933443) (lf 17248936145) (lf 126455917625396)))) (node (node (node (node (lf 1638537) (lf 138551887888456) (lf 1638537) (lf 1638537)) (lf 16577454265) (lf 121510330785941) (lf 1859795)) (node (lf 14832378013) (lf 139100906021037) (lf 6376087631) (lf 141304359002361)) (node (lf 127005338443943) (lf 125908377247941) (lf 131407143526567) (lf 3522881)) (node (lf 15906218149) (lf 6241787981) (lf 130307900350637) (lf 3424627))) (node (node (node (lf 945853788618653843) (lf 139652607492186) (lf 945853788618653843) (lf 945853788618653843)) (lf 8120639541) (lf 14564360392) (lf 25233924152)) (node (lf 3422855203) (lf 12819325087) (lf 6913024067) (lf 3547567)) (node (lf 101716705222823) (lf 127007486189767) (lf 128108608430249) (lf 3342673)) (node (lf 16040468655) (lf 6376005711) (lf 69826438324271) (lf 3441021))) (node (node (node (lf 1269787) (lf 136355146301546) (lf 1269787) (lf 1269787)) (lf 11584825526706189451290) (lf 121510733373595) (lf 208915598639164)) (node (lf 55528088969251) (lf 5033746499) (lf 59930162520133) (lf 3195163)) (node (lf 10994736874783114616866) (lf 128107668906183) (lf 59930565173291) (lf 3195229)) (node (lf 97318457409704) (lf 16040714439) (lf 131407411994799) (lf 125355600674856))) (node (node (lf 981886983952629915) (lf 4094124077) (lf 68725718556701) (lf 1720444884026638398)) (node (lf 125906229469349) (lf 55531042021443) (lf 130307497435301) (lf 3195187)) (node (lf 1417261) (lf 12175328519692063703115) (lf 1941613) (lf 3359083)) (node (lf 33538661834789) (lf 14698586323) (lf 17248919729) (lf 139650057355316)))) (node (node (node (node (lf 1679517) (lf 125358553464916) (lf 1679517) (lf 1679517)) (lf 104465954128038) (lf 119311307415701) (lf 17114800375)) (node (lf 8117414157133615939732) (lf 851282596235411612) (lf 140202699612367) (lf 141304291885304)) (node (lf 15503515811) (lf 1026937276964839618) (lf 9076843046387410583718) (lf 3490115)) (node (lf 3288719399) (lf 14027432139) (lf 15906676941) (lf 3375481))) (node (node (node (lf 5704687637) (lf 2031736) (lf 5704687637) (lf 5704687637)) (lf 8120639529) (lf 52233044189259) (lf 141303956185305)) (node (lf 3422904355) (lf 17114325167) (lf 106993846205060452603936802) (lf 3244301)) (node (lf 101716705222821) (lf 126457663258823) (lf 136904835899593) (lf 3473749)) (node (lf 12819226791) (lf 7449731147) (lf 13503584176538449985582) (lf 3359103))) (node (node (node (lf 87421711769747) (lf 139654620758136) (lf 87421711769747) (lf 87421711769747)) (lf 103916399648923) (lf 999920078253867210) (lf 141304224653501)) (node (lf 55528894308389) (lf 13624713411) (lf 1603340847750594596) (lf 3227941)) (node (lf 102815948431523) (lf 8560262142083443769540) (lf 13355938164155175485482) (lf 3514795)) (node (lf 3959840803) (lf 114912858317001) (lf 140203773452463) (lf 138549740404776))) (node (node (lf 2214830107) (lf 68723570860085) (lf 139103053766869) (lf 141304358887647)) (node (lf 1026919682362613922) (lf 55531042086981) (lf 1062975421309026468) (lf 3424565)) (node (lf 4094009381) (lf 129206375243971) (lf 68726792478797) (lf 3195245)) (node (lf 11363446580124630417428) (lf 14698569875) (lf 1153052362330144944) (lf 125356808634426))))) (node (node (node (node (node (lf 17314627618) (lf 139650460008506) (lf 17314627618) (lf 17314627618)) (lf 103915996881045) (lf 51132995510293) (lf 811091)) (node (lf 4093878293) (lf 8389107757) (lf 139103053717661) (lf 140204310257855)) (node (lf 56628003282983) (lf 125907571876035) (lf 1612349146651181094) (lf 3391803)) (node (lf 11611234469) (lf 129207314768067) (lf 13429788191944845393964) (lf 3244399))) (node (node (node (lf 1695903) (lf 139652204838996) (lf 1695903) (lf 1695903)) (lf 135252682358950) (lf 972894631594852500) (lf 2023655)) (node (lf 14966841503) (lf 1564735) (lf 139652943691934) (lf 3227907)) (node (lf 10920724719606218145828) (lf 5302198343) (lf 128108608659657) (lf 3408201)) (node (lf 7449468971) (lf 14832771277) (lf 139104127590573) (lf 3506553))) (node (node (node (lf 117110136348821) (lf 136354743648356) (lf 117110136348821) (lf 117110136348821)) (lf 136351858458792) (lf 12765561280206010400794) (lf 1153058410315186360)) (node (lf 12013854883) (lf 1441185969377509408) (lf 15772475619) (lf 3211535)) (node (lf 8560118005452542083208) (lf 1477224663142154248) (lf 15638012073) (lf 3473751)) (node (lf 3288719401) (lf 14027448519) (lf 17114718439) (lf 3539327))) (node (node (lf 120409073885339) (lf 855787295844221098) (lf 1810525) (lf 1153060608667254972)) (node (lf 99517145063587) (lf 15235342531) (lf 128108474425541) (lf 3309863)) (node (lf 129205167055019) (lf 8560262142083443753096) (lf 131407411765419) (lf 3457381)) (node (lf 12148170899) (lf 1728595) (lf 17248936169) (lf 119858847760436)))) (node (node (node (node (lf 13020446866) (lf 126457259802696) (lf 13020446866) (lf 13020446866)) (lf 846776247694688404) (lf 1531274456545656852) (lf 2023651)) (node (lf 12684861595) (lf 103916399665325) (lf 1135028616763637916) (lf 1153061708849987774)) (node (lf 11342766243) (lf 117111747322053) (lf 128108608643239) (lf 3350935)) (node (lf 12685025453) (lf 5167996997) (lf 15906726061) (lf 3482023))) (node (node (node (lf 14161191059) (lf 128657491050586) (lf 14161191059) (lf 14161191059)) (lf 8120639541) (lf 680007) (lf 25233924152)) (node (lf 1335331) (lf 69823216705583) (lf 6778806339) (lf 3449251)) (node (lf 97318121824421) (lf 6912860231) (lf 15638257833) (lf 3195211)) (node (lf 11879702699) (lf 15906611405) (lf 61030076833871) (lf 3375485))) (node (node (node (lf 172041) (lf 136354877866086) (lf 172041) (lf 172041)) (lf 11584834534455804051498) (lf 122610379350171) (lf 68726792364093)) (node (lf 8338730055520019054755) (lf 5033730115) (lf 15772442787) (lf 3326223)) (node (lf 58827831877675) (lf 128106595147973) (lf 61030211084387) (lf 3440987)) (node (lf 11879702701) (lf 14966972619) (lf 17114718383) (lf 116559507521576))) (node (node (lf 120409073868947) (lf 855786745484361882) (lf 68725718605901) (lf 210015244632158)) (node (lf 125906229436579) (lf 1613893) (lf 130307766132933) (lf 3309867)) (node (lf 1053944579064430763) (lf 58829979607107) (lf 1071986469458493610) (lf 3424615)) (node (lf 12550824099) (lf 745555) (lf 17248936113) (lf 128654940913716)))) (node (node (node (node (lf 368669) (lf 139651399532616) (lf 368669) (lf 368669)) (lf 16577405095) (lf 117112149942421) (lf 1859763)) (node (lf 12684861589) (lf 139100906021021) (lf 8523604059) (lf 17249067261)) (node (lf 15503532199) (lf 954875284611965122) (lf 9076870068535266394310) (lf 3547567)) (node (lf 15906349229) (lf 6241755205) (lf 139104127639757) (lf 3506547))) (node (node (node (lf 1220629) (lf 1867876) (lf 1220629) (lf 1220629)) (lf 466985) (lf 16644776148) (lf 141303956300009)) (node (lf 6644080675) (lf 17114325179) (lf 6913024035) (lf 3383707)) (node (lf 97318121824393) (lf 127007486173379) (lf 16712016101) (lf 3375445)) (node (lf 11745452199) (lf 7449747535) (lf 69826438291535) (lf 3473789))) (node (node (node (lf 50031738724379) (lf 138554169589866) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559979) (lf 122610245066907) (lf 1711436585126035516)) (node (lf 55528894275619) (lf 6644359235) (lf 59930162520101) (lf 3244315)) (node (lf 96218878664867) (lf 119311039013061) (lf 13355938164705535475786) (lf 3277149)) (node (lf 1466419) (lf 16040845519) (lf 140203773485263) (lf 126455112319016))) (node (node (lf 981886983818403986) (lf 8389107771) (lf 12839352759550854397980) (lf 1720444884026638398)) (node (lf 125906229502117) (lf 46734412161093) (lf 1062977070778040516) (lf 3309875)) (node (lf 7315234859) (lf 120410416455883) (lf 68726792478821) (lf 3391851)) (node (lf 29140480991253) (lf 14295916739) (lf 17248886993) (lf 109963645616186)))) (node (node (node (node (lf 1679533) (lf 126458065109076) (lf 1679533) (lf 1679533)) (lf 1107989974287270054) (lf 121510330671253) (lf 16712130791)) (node (lf 12819112095) (lf 1135011022429913260) (lf 140202699612319) (lf 3162371)) (node (lf 15503581351) (lf 1026937276964864197) (lf 9076870068535266164902) (lf 3178821)) (node (lf 4228259887) (lf 13758980293) (lf 15906676909) (lf 3408249))) (node (node (node (lf 46732801187861) (lf 2064508) (lf 46732801187861) (lf 46732801187861)) (lf 12416622761) (lf 52233044189211) (lf 141303956185273)) (node (lf 11208532131) (lf 17114325151) (lf 15504023779) (lf 3260685)) (node (lf 128105521160357) (lf 126457663250626) (lf 136904835899561) (lf 3490133)) (node (lf 16040452263) (lf 6375989319) (lf 16040943847) (lf 3383707))) (node (node (node (lf 102815008792731) (lf 139654889193596) (lf 102815008792731) (lf 102815008792731)) (lf 103916399583387) (lf 999920078253867162) (lf 141304224522429)) (node (lf 55528894341157) (lf 14161584323) (lf 1603336999258325028) (lf 3309861)) (node (lf 129204227498147) (lf 7969930299079227113608) (lf 130307900334251) (lf 3309923)) (node (lf 1378133375302656034) (lf 14027448525) (lf 9372022478413690945710) (lf 139649252048936))) (node (node (lf 1946378261) (lf 68723570860077) (lf 121510733455517) (lf 141304358887615)) (node (lf 1026919682631049378) (lf 11953868503918762827842) (lf 1062977070777794724) (lf 3473717)) (node (lf 7315234853) (lf 129207314784459) (lf 68726792478765) (lf 3309933)) (node (lf 11363464596172608667668) (lf 1744981) (lf 1071986469257216176) (lf 126456320278586))))) (node (node (node (node (node (lf 1335443) (lf 116561655005256) (lf 1335443) (lf 1335443)) (lf 846777897163571364) (lf 1531274456545771588) (lf 811059)) (node (lf 6241361941) (lf 8389107741) (lf 1135028616763703500) (lf 140203773386943)) (node (lf 1324083581899038754) (lf 117111747289283) (lf 1612345298024710182) (lf 3440955)) (node (lf 12684992683) (lf 981897982156300482) (lf 15906726117) (lf 3285391))) (node (node (node (lf 1695919) (lf 1785946) (lf 1695919) (lf 1695919)) (lf 1515577) (lf 990909030104334484) (lf 2039929)) (node (lf 999903581619609754) (lf 4228341807) (lf 1859683) (lf 3293443)) (node (lf 10920724715757726105608) (lf 56630151028807) (lf 128108608659625) (lf 3457353)) (node (lf 4228243495) (lf 15906513101) (lf 9298226494919463764140) (lf 3539321))) (node (node (node (lf 98966516703378) (lf 138553766936676) (lf 98966516703378) (lf 98966516703378)) (lf 1531963) (lf 12765570287405265141786) (lf 1153058410315055288)) (node (lf 15235080355) (lf 1441184869865881632) (lf 15504007363) (lf 3244303)) (node (lf 8560118009301034123400) (lf 1477224663142137864) (lf 136904835670185) (lf 3490135)) (node (lf 3288703017) (lf 14966989007) (lf 16040911055) (lf 98967321215016))) (node (node (lf 102815008776339) (lf 855787295844221082) (lf 51133398294605) (lf 139104060407996)) (node (lf 125905424130211) (lf 14161633475) (lf 128108474425509) (lf 3457321)) (node (lf 129205167022243) (lf 1663051) (lf 129207851638955) (lf 3506533)) (node (lf 1532083) (lf 696403) (lf 16040927441) (lf 1474612)))) (node (node (node (node (lf 4899282953) (lf 128656283091016) (lf 4899282953) (lf 4899282953)) (lf 12416606375) (lf 119311307530437) (lf 2023635)) (node (lf 14832345243) (lf 103916399665309) (lf 1135028616360984732) (lf 1153061708313116862)) (node (lf 127004935774371) (lf 125907840344261) (lf 131407277777095) (lf 3408193)) (node (lf 15906250925) (lf 7315497035) (lf 139104127639781) (lf 3359091))) (node (node (node (lf 12013756563) (lf 136354072559706) (lf 12013756563) (lf 12013756563)) (lf 3825639465) (lf 188022797254726) (lf 25233924152)) (node (lf 2617548835) (lf 1432213954964701230) (lf 6778806307) (lf 3482023)) (node (lf 101716168335525) (lf 12027736546106405347394) (lf 136904835915977) (lf 3342667)) (node (lf 11879702695) (lf 8707854109071898132676) (lf 61030076833839) (lf 3391869))) (node (node (node (lf 270345) (lf 138553901154406) (lf 270345) (lf 270345)) (lf 11584834534455804051482) (lf 121510733439179) (lf 208915598770268)) (node (lf 1351717) (lf 5570601027) (lf 8634112179769926238370) (lf 3490073)) (node (lf 58827831861283) (lf 119311039013063) (lf 61030211084363) (lf 3490139)) (node (lf 11879702697) (lf 16040714443) (lf 140203773485287) (lf 119858042454056))) (node (node (lf 837756402579759250) (lf 1548349) (lf 68725718605853) (lf 210015244632126)) (node (lf 99517413531813) (lf 46734143692867) (lf 130307766132901) (lf 3522861)) (node (lf 1053944578930204834) (lf 12175256455500821782594) (lf 1062978719843958954) (lf 3457383)) (node (lf 12550824083) (lf 680003) (lf 17248919785) (lf 136351522422836)))) (node (node (node (node (lf 147339658756124) (lf 119860995244116) (lf 147339658756124) (lf 147339658756124)) (lf 12819259559) (lf 121510599237829) (lf 1728691)) (node (lf 14832345237) (lf 139100905971885) (lf 69825364451407) (lf 17249067257)) (node (lf 11745419427) (lf 1026932878649893058) (lf 9076870068535266394278) (lf 3391811)) (node (lf 8707709976289488486564) (lf 7315497029) (lf 139104127639725) (lf 3539315))) (node (node (node (lf 3557007381) (lf 1884262) (lf 3557007381) (lf 3557007381)) (lf 8120639529) (lf 16644776136) (lf 136905775456473)) (node (lf 2886000675) (lf 140200551866543) (lf 7181459523) (lf 3178765)) (node (lf 128104984289447) (lf 113263121064130) (lf 15638241481) (lf 3391829)) (node (lf 12819226795) (lf 5302214727) (lf 69826438291503) (lf 3506557))) (node (node (node (lf 155035032059931) (lf 139653681234026) (lf 155035032059931) (lf 155035032059931)) (lf 105016045559963) (lf 122610245001371) (lf 1711436585126035516)) (node (lf 29140078370853) (lf 97322144410151951708749891) (lf 55531981545509) (lf 3277083)) (node (lf 102816082665643) (lf 128107132035269) (lf 13355938164705535475754) (lf 3342685)) (node (lf 3959857203) (lf 8781650092566125297862) (lf 140203773485231) (lf 128654135607336))) (node (node (lf 981886983952621714) (lf 33539064504365) (lf 12839492372788972978204) (lf 141304358953183)) (node (lf 810742502202319010) (lf 55530505183301) (lf 1062977070778040484) (lf 3375413)) (node (lf 3288703013) (lf 129206509478091) (lf 59930565189709) (lf 3457387)) (node (lf 11363464596172608782372) (lf 14295916691) (lf 17248886961) (lf 116560715481146)))) (node (node (node (node (lf 13691617436) (lf 128657088397396) (lf 13691617436) (lf 13691617436)) (lf 135252682408114) (lf 990910679573217476) (lf 2040055)) (node (lf 14966595743) (lf 1135011022429913244) (lf 139652943790286) (lf 3187075)) (node (lf 1035923583082487970) (lf 1630279) (lf 9076870067985174806694) (lf 3195205)) (node (lf 7449485359) (lf 14832738507) (lf 16980484301) (lf 3424633))) (node (node (node (lf 99516339626131) (lf 2080894) (lf 99516339626131) (lf 99516339626131)) (lf 16711622837) (lf 51133398278171) (lf 141303956054201)) (node (lf 11476967587) (lf 1144019321196232862) (lf 15772459235) (lf 3293453)) (node (lf 128105521225897) (lf 1646665) (lf 128108474212521) (lf 3359063)) (node (lf 16040583343) (lf 7449731143) (lf 17114718443) (lf 3408255))) (node (node (lf 120407194837147) (lf 105015911276715) (lf 999920078253801626) (lf 140754468831452)) (node (lf 10773132750418941878306) (lf 15235326147) (lf 13134568224772871192612) (lf 3162407)) (node (lf 129205167038635) (lf 8560226109437932765320) (lf 130307900137643) (lf 3375461)) (node (lf 1482931) (lf 14027448521) (lf 17248936173) (lf 102266661453876))) (node (node (lf 6241361947) (lf 68723570860061) (lf 139103053766861) (lf 141304358756543)) (node (lf 1026919682631073957) (lf 11953940565911115702338) (lf 1892455) (lf 3506485)) (node (lf 7315365933) (lf 120410416439491) (lf 68726792429645) (lf 3342701)) (node (lf 103916265447589) (lf 51132995625029) (lf 1153052362329948336) (lf 128655343566906))))) (node (node (node (node (node (lf 1597587) (lf 1638472) (lf 1597587) (lf 1597587)) (lf 846777897163571348) (lf 1531274456545771540) (lf 679987)) (node (lf 6241624093) (lf 68723570810925) (lf 995415378645057692) (lf 1153061708850118878)) (node (lf 1324114368627269666) (lf 125907840311491) (lf 1612349146650951718) (lf 3522875)) (node (lf 15906218155) (lf 1053955576194228418) (lf 16980484331) (lf 3309935))) (node (node (node (lf 13825851550) (lf 125358956118106) (lf 13825851550) (lf 13825851550)) (lf 3825639465) (lf 990910679573102740) (lf 3080313)) (node (lf 1319070) (lf 8523341883) (lf 6913040483) (lf 3350935)) (node (lf 10920724719606218145800) (lf 6912811079) (lf 16712016103) (lf 3490121)) (node (lf 7449468967) (lf 14832738501) (lf 1957999) (lf 3187075))) (node (node (node (lf 116558702747794) (lf 139653278580836) (lf 116558702747794) (lf 116558702747794)) (lf 33539064487963) (lf 122610379350227) (lf 1121531562716496056)) (node (lf 12013887651) (lf 1597507) (lf 15504007331) (lf 3260687)) (node (lf 8560118009301034107016) (lf 114912455614661) (lf 9150634525732254580904) (lf 3359067)) (node (lf 1369121227842879528) (lf 16040730831) (lf 16040911023) (lf 102265856147496))) (node (node (lf 120407194820755) (lf 855787295844155546) (lf 68725718605909) (lf 2089087)) (node (lf 99517413499043) (lf 15235375299) (lf 130307497681093) (lf 3162411)) (node (lf 837765199746654370) (lf 58829979623499) (lf 1071986469458690250) (lf 3359079)) (node (lf 1466531) (lf 6107603027) (lf 16040927409) (lf 125356405981236)))) (node (node (node (node (lf 1376393) (lf 136352864600136) (lf 1376393) (lf 1376393)) (lf 12819308711) (lf 121510330785989) (lf 2023603)) (node (lf 10805813397) (lf 139100906021045) (lf 1826911) (lf 1148553160883421374)) (node (lf 11745435815) (lf 125908377215173) (lf 128108608413863) (lf 3440961)) (node (lf 12684992677) (lf 5436448837) (lf 130307900350669) (lf 3391859))) (node (node (node (lf 14161240211) (lf 138553095848026) (lf 14161240211) (lf 14161240211)) (lf 66524279119913) (lf 136903762026697) (lf 25233924152)) (node (lf 2885984291) (lf 12819325103) (lf 7181492323) (lf 3514795)) (node (lf 128104447402149) (lf 127007083520195) (lf 136904835915945) (lf 3178833)) (node (lf 12819243183) (lf 1695823) (lf 69826438324303) (lf 3416479))) (node (node (node (lf 1261038684136964104) (lf 139653412798566) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 11584834534455803985946) (lf 121510733439131) (lf 208915598770236)) (node (lf 29139809902627) (lf 6644342851) (lf 1876069) (lf 3162395)) (node (lf 10994520702001000833058) (lf 114912455614601) (lf 61030211084331) (lf 3178845)) (node (lf 11879686313) (lf 14966972615) (lf 131407411994831) (lf 1376296))) (node (node (lf 981871590655615122) (lf 4094124085) (lf 68725718556749) (lf 210015244501054)) (node (lf 125905692598437) (lf 55530236715075) (lf 128108474179749) (lf 3309873)) (node (lf 1053944579064422562) (lf 12175328513094859710530) (lf 1071985919098699946) (lf 3506535)) (node (lf 1482805) (lf 6107586627) (lf 17248919761) (lf 138550545711156)))) (node (node (node (node (lf 1417373) (lf 1736788) (lf 1417373) (lf 1417373)) (lf 16577454247) (lf 121510599237781) (lf 135255098540210)) (node (lf 14832607389) (lf 139100905971869) (lf 8523604047) (lf 17249050873)) (node (lf 127005338427555) (lf 1026937276696404162) (lf 8781695141208057757862) (lf 3457347)) (node (lf 1433647) (lf 7315628109) (lf 16980484325) (lf 3252619))) (node (node (node (lf 5704491029) (lf 1917034) (lf 5704491029) (lf 5704491029)) (lf 991289) (lf 1794139) (lf 136905775456441)) (node (lf 3422871587) (lf 140200551866527) (lf 7181459491) (lf 3195149)) (node (lf 128105521160359) (lf 126457260597442) (lf 15638241449) (lf 3424597)) (node (lf 16040452267) (lf 6375989323) (lf 13503516619794991923246) (lf 3539325))) (node (node (node (lf 155037179543579) (lf 138555109113976) (lf 155037179543579) (lf 155037179543579)) (lf 103916399648939) (lf 120410684874907) (lf 141304224653533)) (node (lf 55528357437477) (lf 13356277955) (lf 1603340847750594628) (lf 3178789)) (node (lf 129204361732267) (lf 128107668906181) (lf 13355929156955920744490) (lf 3318163)) (node (lf 3557187619) (lf 184723389923404) (lf 140203773452495) (lf 136350717116456))) (node (node (lf 1286173) (lf 33539064504349) (lf 121510733455565) (lf 141304358953151)) (node (lf 1026915284316102818) (lf 55531042054213) (lf 1044961022799544484) (lf 3391797)) (node (lf 7315267629) (lf 120410282221763) (lf 59930565189677) (lf 3178861)) (node (lf 11363464596172608782356) (lf 14698569923) (lf 1153052362330144976) (lf 1523770)))) (node (node (node (node (lf 18120032302) (lf 136353669906516) (lf 18120032302) (lf 18120032302)) (lf 135252279705766) (lf 8117540287063797563540) (lf 17114783975)) (node (lf 12819095707) (lf 1135011022429847708) (lf 122610177917086) (lf 3195139)) (node (lf 1384489) (lf 4899528771) (lf 15638257893) (lf 3227973)) (node (lf 3154468903) (lf 15906480331) (lf 16980484269) (lf 3449251))) (node (node (node (lf 117108525670547) (lf 126459138850916) (lf 117108525670547) (lf 117108525670547)) (lf 16711622825) (lf 12765570287955625001034) (lf 136904835801273)) (node (lf 15235063971) (lf 1441185969646010416) (lf 15369789635) (lf 3326221)) (node (lf 6789194545579406164104) (lf 1477224663142154308) (lf 16712016073) (lf 3408215)) (node (lf 8781505959783715651750) (lf 7449862223) (lf 16040943823) (lf 3441023))) (node (node (lf 102814874558611) (lf 105015911276699) (lf 990912328639266970) (lf 140754468831420)) (node (lf 10773348923201055662114) (lf 13624729795) (lf 1603340847750348836) (lf 3211559)) (node (lf 102816082649251) (lf 8560262138234951729288) (lf 131407411962059) (lf 3391845)) (node (lf 12550840499) (lf 14027432137) (lf 16040960209) (lf 109963242962996))) (node (node (lf 2214830101) (lf 4094074925) (lf 139103053766813) (lf 140204310388959)) (node (lf 1368103) (lf 112713432342723) (lf 61029808365639) (lf 3522869)) (node (lf 90673421238059478307651620) (lf 129206509461699) (lf 68726792429613) (lf 3162479)) (node (lf 103916265447573) (lf 51132995624981) (lf 1153052362061512880) (lf 136351925076026))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19b2516c327127d1b16362801e945718843434a29864e23e647c8626944f147c2794a258c3e1a1a511c327144310b43a1876d8f161db42804a1f8b2e27724efc00700d6277a50ec1e50c2d286e310868e917f22fc2aa4a1986121436279850d05d1285e4cd8650942b15c427a4a1384da1942508c2790ca1283e1598688941b243c3164a0b92d21942504c9690cd5281e49587b093d30c744f44a058082082a501c9f70c2d280606c88d293ff25c433549fd8ae2135a4fdc7bf0ed71e7c3b549f98986159a4fbc005000e13324fac73f0f5e1e3a399c3e5064e0bdc2168733080927ce0ee84bb0c2d258e4b189da93e3036447949338c3a24ca4f7c9610f3124264ed873592121cd24f6c1dd0c2d27ae1f2840493d3169c28049e7854619ba4f2c23f043d1b0612086428d3b1a74360801e90cf1824433862c93c7046428e475f82321462354c62b0f361aa43af84d893c312a426c49df870e11824eec6930cbd276e1f2840693b31a4c32e49d791be07ea4eac4a913a725cc26c4711899a185a358c6b10e2127462d4850090d321a43b049cf8b52140a4e6c2390c61272e112862c9393077410549c785ea135a4e2c2ef063e0d024e1c3ed0d3527062b88664937f15cc32749bd895215d417c84d69377149c34b86429373077410449b78d2e1972441c883003d26d62ac8555071a0db24d9c57310e121de43b862c936300d40fb49178072245a4d7c3270a091a8608286df0d3f1a8434f49ad81fe140a4d5c22b03aa09bc0fa49a9807207ea35ac6b50029269e1f28039080d269617b84d693470bac1ae49a1864e10b24cfc5730c992676140865090ef21dc3cc499b8f5a1aa44ccc79b0c4d16de00f85b70d921d5c3c3414d82960534220843f00a6265e1b5836710f9265647f84d88e531e9c394429d85b20e6c18c429b853a005c14d499387e2116a4c8c6610cbe120c497498f894e12a442585bb10a12636089814493170e941d084f29313171c08b8514930f22d41c24985874e0c4a4c1c3a7063126062e385fe92ff12ec27b404f801a013a445c47f111525f62e483dd0bfd25ee198851292f3184421149778a5214524bac22b0c5925ce457862692e31efc4b7c6ab0c4d1c963c5872492db24043cd496b831e0072393c7270a011cf607f821e8d671acc39e842c92d323ec3d549678b7a22ea4b2c8e308591d063cf874092c71ccc21649618f761cf24afc7670eb92576305895b81e214dc27a4959895e255e19385008d9712f430b43b381e214dc25e858509e90ec61d883b28d4f007c35386ca92ab09e412649538c2615a24a8c6070811253e2d9866a929b08f4323494b80d609aa4a4c5990039251e47d875c928b1dbc3284943861e13ca497c59d125d1dbe43486f88e4f1c9c3b7494190d21cda49fc4a70a0124f625385049277044c28a489d83ca227249cc5d70d0d24de0dc8026926b149c3204933847a19121d9c3b30cd51bde3d786f692631ebc3af492f8b3e0072366c7590d9924b62d48508925718a4355c6ab0f391b3e3d386ce925319bc1df866c924f077c13246c3803e015c36186d18f521b42492c7b90de9248e47e866e924310b41de866a923f1e6424987b98d661ee4337491d851e099248dc23f03ca087248cc20309f1245e1f28408922b18740ee823d04391b9613986508d5b1ab437249138b460072488c5c30d11243e328879b121b1ebc3d648ed91da0492485c8df03e9242635489078f3618aa482c38308c11bfe35886fe8d5f1abc39d476388121ce63b1878b0e71240e39d86fd8eb21bf2480c7af0e6923fe44d86fa91fb1e6447dc7bb0f7123e628088f78ece1e6247ac3250a0123ce25384da91df23bc3dc46e18f2e1b82478c24b0e031acc38048ed8dca1ab447648ef8d661e6431648ed8f4218b2475c7a30e4f0d04357872691d3163432f48e7865610b41df850091cb10b433988e38e821e7c3df47218f2e1c82470c3eb09220cac21648df8c5a22b645686f691bb077430e823d043d236e19584af0b56140246cc1d504f207d23b3c7bb0ecd235e1d3801c91ab0bdc26d48d3894e136245ac39d11691c6e39487a70e35234627b84f50752166c00e48cf89ee13d41d48312919b0f4445e48cb8bb20f4401348c982ca15ba463c5bb0add231630d8616918712a42b98552918312a42b988710aa622fe3d587718f761dc245ec1bd004d22ee30c86950d0d22e62548558916f057c13548b5873e1972459c61504b2116a458c5c90d261a1a457c75f115b1ebc3cd48ab80721f92454c78b0ed921be4378002914f00cc20348a580b60992451c0cd09f1228604b8264913f01ac22d489d8566099244dc6ad0ec51cce399873c9133188430b48978c162256159868e9127079413248918c16159a34fc69f00051cce3598732911f00e40fb488d81fe088a445c47d003922261498592910f15a42b78193110b0e7c00e48838d861ade00a86a10d6d1a6e34e869b0005220626483830ad921fe01d887d8006005434d87a70d6921ee0f2826290f31cf435987990c4d21de35983270ece140243ac2b304c5164e2ca8593003921ce1c0849908b1218e309860f10c521c6140864e90df007c34f87a90d8521b6361801e90d71934434c6ab0f61219e3c687bb0f31219616e82d90acd218e089851890c30104211485f846e18aa42ec0890039) (ReplayFast.packedGroup 6 0x2c7e3f281d5163e0fac41c86270f361e643a2896111f610b433584ff0a3e20d258fc815105a0f94313879b0f321d144b088fb085a19ac27f851f10512c7632f88b5163112de41e85330fca075458d8ae5163a0fac40b8837106220d430d8643044a2b9c3df87370df21bc425a84b70072276c0fb869b08d2119413a86b4963b075440a882b07ca20c4414861b0c86089401c8ae70f7e1cdc37c840903f20bac066897e963712f42c6865d0cbe13cc1d38b19812e121a588c4310c81000e5788003162220ea58bc6b10f852c4641e8b110fc92c562578a2296232b940ea87cf104a0fac153826f044e19bc3df86f90de2295425280cd0b2e2c3629984f4906312bc2d487450f7a19aa25cc3d10669000e578883b0fca133c57281d5161a21643ed8831045e0fac315879b0f321bdc3a28961094a10b416989ab019a033c0018b131622215425c858d064e13e418788129627165c27a4b11895e147c4274b0d95ca2c343eb8ae70f7e2c3e3558974961b2b9457387bf0d562c2e582883896130fcc18482e893331d144cc4ae9845e2ba2583c2ab11052c161178628915b1e2c4568974960720dc25487449603149c3214aff8c3614b43204afd820604044374afb8c121bfc3c54af983aa1d1257bc6190d1505363898771029a1552576caed00a92bc657887e495eb15dc3a64af190662bc43e74af38f7a2b9a578cae5124a20f2577c2f90809249615389250f152bb6368886c95d708d411587c495d318ac3cc88fb15cf0a9c337478b84de1e2a572c83d09262092571c1570ad529e60b28a7895c30d4c1ab85fa95bf252400e8add862213e256dc1b70376032a56cc1170a392b5e0b28a9d0ad12b5654e856695a700941e58ad18ade1d5c0b34acf8a52144a566c3cf07960ba2565c3cf0675273e25789ce958b2b14564c8550ae6211a563c0a100d92b1642a8abf108d2b0e52e8ac18ae6135a55fc4a909ad128626581e10c2d1276250802309392af62f185ed0acd2aee1f984c90c2d2ae626285128f531ea43fb4a498f76122c20e47bb8846025420e47af83c60fd430b479188ee1e423d4c64f04f21f923d3c1810ad11e3e00281e30f1d1e7e3b7864e8f2f15a43cac4f90ea302f43a8479381b223623c8c44908f61d5c00e478f80821e361048207031e03da3c5c1d5044e03640fa478583ce07a40054779897a0fc4184875b87060ba23acc42f0a72191a3abc567030e15ba3a8c18301e91d3606b88d28e17188c52440158e16005200fc757003d000e3ab80028d771e1435d46a58f0a1a92351c7970d451b663cb86d883b71ea40ed47498f521de23a3c7a90ea11cae3d4872a8dd31ea437446e78f4e1b9a36ec7a70db91bc63cf86f08e8b1ebc3c746c98f5e1b2238cc7af0e911c0e3d787028ddb1eec37647138f761d1a0bfc71302fd1c1e38987068d8f1d6436347178eb21d3238ac7590e890b563c582d48c131e5430446f38f261822378c7910c111bb63c6860889731d6c25c42d58e2e0b52364c71505a91b1e38c82d483b71bc40ed46bf8de6076a0bfc6ed02fd007e364801e8d771b1c00f40158d7e005235cc6b900291a9635d801480071a9400146a38d46000a464c4cb119128662628a1892bf129c4af450d898a143255bc62b1071280e0168a0293bf0fe44ef4aa1897a2a82496c4af1259244630f89109493079c5244a778c4629da48ec1df123927ce31189f29313131c4c448c78986231a546c183151929661cd8a58956b025c2468ab380360a82558c38108b12abe1c0856c955b0e042b34aab87a60f142ff43c78bf20f1c3004aa987020f523bac78b0ee91eb63d6862a8df31e7c37c4aa787d625923b9c7af0ee52a9630c868895470c3427d4aa18b1e159c1cd84f28f5b1eb43cd4a9f8142099254ec5890b16007254dc15d04c52a660428650952f061c0b44a95874e13e235ec0150eae1af2549c49315230fac2164a8f894e20624a9c95304c51c7e3cb871e8e3b1ea438e4a8d817a03ea061c0c30182098a545c613097a13040b48262951325a432747ad8f5e1eb43274a878306098a542c5cd0d1d2a0e2d4866a950305941314a7f87d6205253ec30d09e529ee3df866a94f309ac131808b110d25262cd8948940700bc5014a778226086a53ac3f108f219844c9822188b2064c04588b500390866110860f043124ee311893a8ebf131c311875e94e70cd41e183d10bf529c615888cc94df06dc0b44a6d8906120400e4a6b8032006c14c4a6981460af2533c209040a024c0234a6584e61ff21d2c3a507c11b062a086c08f1f1e3c3044a6381ca13d2530c5cb056a1a2252fc53309f523fe06c88ff14010b9622d845d05ca0e1a52ec4a70952212252dc08b08bd23fe47f81f494b30b641c3495f8a02257c26b4a57812624ba4fac60913ea10b23bfc7a70efd29560ea81f494a7101439c84da94a3186434a864090d703fc282476190d61d82527c1dd040d293601c87b50d5e276a525c44d0c2d292608c82228e6f1e7c39b4a478f3e1d82522c74108591db63b687c0948715942304a418aca09aa51fc1e900d928f62d38568944b1a4c2e18a24947722a43a14a3991fa19aa49ac61b126928de4fd866a921f09b44874a3593361b92519c6230a2527be4f786308f3b1e7c3ce89cc9463189c4b684048e7714d44a146fd8e761bf40fb4a2f854e)) (q (ReplayFast.packedGroup 6 0x1efc125854f0cd91ede3d58713087d1ace1f286b28e0f1c1c3db4b998d5e1bca447c229111d2e5e1a582d706292e5616f83c906692e4e3b587411711240e4818408922716844894b9185e60cfa5c7c4af0e892e363c5882697172bac314400380061f925c4c32716af1404301842c9677186c2938646964305ec3274a958af6193a093c04d024d25e625981010a05250e16c892587360c52478cb7908491ea629189428d8710bc29c830f12f213da155c4bd152a12f427c84f50bc614d4432831284eb0f9c2024003800620f20d1c31f1675033e1f884790841000e00182ab0f9e1a5c41d82a7044e033c40b8275125219b40d18b5684eb089c13c81d50f7e1ef437c890d0e062cf4508824d08ce11bc59040cf844e0a9c1fd86c307f6089c153866f124a1efc3de88330df2243446c827511e2033406784370f512d5e13c81d5045a2dac37f87b71422119c5ab46c38d8610dc5724b878df207da5bec76f14212dae116888e8edb0fc457243258b660c943b6894e96770fb42164b0b87ca10b24e0cac708bd24ae5be845885570aac41c43ff8b0a13ca155c9c10f9e08bc5b584371256205c55b8b3b05560ffa495c3fb045e10dc49549c193821efc3558b0b0f9d2e161fc8b1383d2185a582c51f09762c4a4e0cb0510761f3c573848f13822b925c1c1e7165f132c30b49c190720fc423c845b16f2108421282eb12ea1e6c49889c110660c3c21a49c1845e2cbc596826d13812e06006834096ff02840184b7d8142117a5bdc11b0a392de6044802900892c1641c87cf045e205c0ea8039160a1e6c37b826f03ed2ca60ea8b2896ef16343324b75872e1ada4d8c0cf03f109de0ea827713612dce3d088a90a0d000e00187e482e709ec327817304952dc6155886c96df15fc3a64b6d807e026250ac39907c11e4e315879b121a1b92001c83d0f9e08b43e78a1503aa000c13c8825054e1e4c37a86ff0e0223ec3db824d0cde10ec5084793854e2db413c8a5504ea1e4c06680cf10662dbc3d4c82503aa09143d48a110ae20e5c23686b915ca19bc1f587bf0de2129427a85210d4612c441a4b6d904a20e45b68b6f8f5623ec572866e96db09e40ea8a110c521e6c3cc870311f6093421d866e948b0c9c5224b6b9072237c5b549438976250a5b5c839140e09e40ea827510722cbc41282450f5228441cb846d0d7a1dec4838b5915e216025b4c9690cdd285650a883c96cf187430b4a15942a10dc00187cf054e08b4361c1d504f224ac41c88f10f621eac37c870111f607dc126866d125201ec0d186c291e3075413c8a110c9e0e5c4788b3900fa021412681f70df21c1259cc4730d4a1d4a495ca0704f20754508864f12561c1459c8b65810a2d8e46f81f696730e5c0ea827908e61d3c3aa86cf16720052478c1d511e12d862d4884a96bf0dec1f04b3982e62ce25aec30f09f52d6e187841c96b3295413a80cf10f92c8613a86a50daa015a50ac83d00060a9c59d87cf086e2d6411681d504f2068c590866c8347075413c85b10b6a068c41b88350496130c29387050e0e1be43db8a550f26193c0668a1510652d663e78437045a075413c8b5712522c863df87bd0df224343818b3d04ea2844126846f16421b3c35a4b5783aa09e435d869d0daa2d5c508864f08de11c435a88f184ea05cc47886f496af07543d887ab0df21c04590824c96771f3c0ea8279107208bc5978833156e1e6c3cc890d0e0623ec327824b0cda15c42a781490b4e2d542b4883696432cf402b4921892e2482587c49712ca253a25acb0f0f610ffe11781d504f21e6c3cc890d0dee1c0c508864f1642295459e81f7072e033c1ff86b50d721a8c37686cf0dce12d459d400380061f92574c6b505e21a6a52dc6610cbe168c4454079895a12ac34f40038006091441e883b0f9e01e440b83f108f2296c1108839091e2ba203cc83d0f9e075421b826f044e01e44474b55897612f45a9c83516a316a441b4079844e09bc15381d50dea1bdc38088fb0e1a0934125866d0cde0b040d183bf00f21b0a1f4c3e90d3d2d3e17584f6969b12f427a4b4b8182059a5a4c6fd13b52d1e028845a968b06740d38122859f0b3c3a24b438d561c12594c24d1652092a5a0c2f709bd2cfe265815b0ad12cf60ea8277007607da1c6c555071a1562418c4f709e602ec4184b3b82a22ce602b8250966312ec2c28b30966f12f42c884f8868b00341a24b3583d200c2599c4bb1663147c27a4b2f81b2237c52a4b2d81b2137a595caeb12552ca60d186c28443198432e822108b529d62c9865e94b711e4330865d03260fc453a8a5b0b1a168400e808b0126117c2128b278796296252dc4790cc219740c983f114ea296c049801d116a117c0148ac694b7064c1f884790842109421783a9062a007416c8a5a964b16c43364b238b76144a3e1c7070f852c86117827583aa09d2200c1f90c06100426d4b1f87d21a6a58dc583002a1df2578c4b507de1d1251cca390c5128ce27b84f31063064407a482d93160f8213ac275102b03540fa44b78e521ad2001caf1000620ec41e84b715ca20543e287ed10572b9c3cec79d0f7d205657284b7163e2c6c0ea881507d61f3c41c8837045e20c455b8a33106920560ea88150f9a20b441583e5045e20c4315882914671e6425d896111f610b4335831d0b4e28ca359c6b30f31) (ReplayFast.packedGroup 6 0x32263338002855716141554bfb846e2fea354c22f0d5123fe11388fe902b089c40a4ba78b322e9a569c3d315a5274625789d094330fcc50c4ad9898e2b6263dc4cb18f531162e68c4497770b2c5dd487583ca21d2584c4bf16112d2e0d98b4a89cf139c6444c47817a311a4bdc97b004d33f615d8222896312c4194850099f70c3c2124b81864e2e0267cc74910d933de0f5861699eb24044f54cf39152255a678c57b0af2220a677c00d046604a2676c50709622bf2675c62103ca0acc10d4ce9800a0112673c03313b51e7e13c879e99cb08ec1024ce384f2193a670c61f0c2d337e0f286ca99bb02f407b4be1851e19925e0c1650ad10b161408bc117c1071e11e864283370b04162819b038d336e0028cda86b710cc1ad4cdb8176299a66cc03317dd25de30f85c312ed2ede2da866d034a334213dc27b176d243e487862699af077455d4cd59262135a435c76b10d51b7e0038044820f1b7c0834cd382ee05f41624cd1894e140a667c26b0182088a666c1dd1765332e2b984a9137e136413680cd0409332605d80f6998f051c0a280bb01f533162c3865c998702041604cc187d6124c4d04cbf80d6264a65ec3e5146132ee1428cb988e2194265bc46f05e6101265ac3f70c2d24864b088fb1241227e1fc889e996703ac1054cb1855216d43364c0d80aa0b2c2214941933a25046064caf84e6193a656c047041532ae1c18458995319bc33586b505522fda5cfc2f7194525461188b9f00722542653c2e3067532960bb82be826f088c09b821c9947189c45784da994310d42114c9f80d609a264ec57309b1326e235864c95331bdc4868289153207ea64cc4350839325e233864c992b09b40fd4049885e0122649c2dd06313246035845e991f27ec3364c8d85ba0c52645c3e51445322616e8c509363075c4d8451b8c16146a643c6230c2d321600f86e30209320e06c89950f15320630e8541047e190a63fc28f03be098a61bc61f186d2496432892498fb087c60d821c98f705942b64c73841208140498c7298f3077c1028c7785160a3400e4c7583c21304104820509ea13dc04983a918e7064c00e47898d4e1e22638c68f0c1615a2637c60f04ca09ac04b818500390fb63b3896116ae10b42d9860307da2f625abc76712c22d5a636c00f06b931ae1d5809700390fbe1f786a298d31c6421f8ba10cde0ee403d81a90d761b1443686d50d4601e402a81d90e892bb6148865e888b111421f807d15d9319e330865d052624ba632c593052e1982631ca470df22ef426d49c78afa271a630c66d125206744364c5f8c461454289832f18bb04640054c5b802a1df42c04c5989a62ef24f0c3f113c2264a62bc6150c1a087a5e7c363179e0d7a62ac0930089314e104802b14cd31461d48314989f124c3354c4d87360e12625c08b00d931264b8866e988f060c0b34c458986187c28e4c43840e082c12080f6987f007c35f437191ce0ca41b886c68247129c6208c3f168a048a61fc8d30e9a30fa091cafd10da048c0bb86b6968b040c5a285029883035c61fc0d110f930f606981d703f125b64b684088dfb00e437e4c3b940e19325becb7d11b130e626185d117c530de2e68688986b1a4c3444c338afe1d8e141864e8dfb0bdc3b186fc84ff09fc06d81fa9863118c4ce48ff84de075447f4c2f979a10b201ac289006a07ea603c11d0376301a37ec0d90dfa181446a4c2d8b5219b2615c1c1057d0ec61d883d6949b29344ce4c29892619ba613c6930d1530962df8566828714bc0a14c2388b230861e98566983f174c24c868e983b1a3c2f1868a983706e408e4c198236088a60bc3ed10dd30561948afc9827047411146a18d4206660d28198815b02dc05681f48333066415f4c11851e082a607c4670ca130361f38467080d205613f881482eb05d415f4c0b82c609aa06fc6d901bd30261dd8500980f06cc2b44c0582c60ad41354c0385020afa600c16904d10c8e24b832308592ffe297864697fb0bc43514bfb85022e7a5a4c03916912fe630586408dfb036437e4bf78b5e1a725fac57d165a2fce1c9864c97e306cc0b44bef87e210925f6c3b917d70b2c1b64be9893611621c8c38f072227aa03fc0830582020403f89da8107021c04189da97cf034c1f44be581b609fc0fa4be382c615a2268c90d0c9a24043a284d108091aa606c86a89207028c05082668daf2c7c36b80dc8dfb0bdc46a81f90c06240a205c6fd08151e7e3cf81f697c31ec43274bdf8b0e159a5eec60f0c26083431f851897b7085428e4bd995fa14125ebc2b90d112f5604f846097a715143234bd181b6034c01d8ae985f22ba24f0c3cb08bd164606d89e08b1f16442c7801c8b4b006400b85a4947728ec2824bcf85c20f0c19d4bcd86520cac4374bcb852a0a5c00e48d78cbe197414a829711ad25ae32f865d09ea025c4b54bc985220a4c536801d075219725e3c06308bd2f16132818504d5067e0cf80b5029d2f0e07884f497830a0411380d9177f291c37c84d9177b18140fa4bbb87160bea591c4c316452ee61438bb78afe193a5dac4ad03ae1d125d9c23d04352ec635b8baa975f13145d6c4c700152eae1dd886c8287044c11f814295a3184c5684495892a253a5d4c5bb0a292e9e1888a26974b12543354ba3892e253a5d0c3e708812e7e01c8b62973b02cc06f4b9b8e0a))) (q (q (ReplayFast.packedGroup 6 0x383649189e104aa0acc03183f1001211641b98381079a0f0418a85290a860074175866505461a642fe81891bfa251c7068e0f928e2bac5c5879b0f321aac49888fb1c1e214c616884c9c1f19b46cb851b02ee1faa706cc79044a382c318494790a2210c4258857185a251c28d4e0b8f32381e47d8e03906e380661688349bfb216442d86271be722bc5624deb9be238346cb8ca316c32d844284d97908216a441f49238012248c29f8533062d248e0f580090546365c260853509de14dc28f831300360e6c1d08c7b1bfa37ac24783d31be62f843328253019603fc41e89231bfe2e2c6d088509be700946fd4deb9b2e37f4004853506260e6c63d851f09de13040f582a308ba37ac13085a71be6032a6ffc627109537ce07f883d1c0e22a46f988349bfb14d424c85c91bd5365e012800905d60c6414e831700360e8463d85290a8637fc3088e051b2e0f4c6fe80fd17c237ea6fec3d3004a37f42478df103d60a8c12980cb01fe37ec5f08de91246189c4288da1109537a670087f09b2f002414e8e0505d60c6400c801b07420c5c29485431bfe184463d8df10546365c22e8de904c209542d38e0b019a380c706c66d0f7e291c35584db0c4e210a705cdf103d600141518cad019603fc5648e071c1322a428188349c0f1f043364ac99592216a702c4990b9237a26ffc45f08b2095424c83d31bfd380e42c8ca3108d380642c87db108e03646514dff804a37f63328dfb83a237e634c85fc959321643ed884715921aa43f84df7848208126fac4c7118937ce4e785078a0e0c9c4064b6783d62d9a6f8ca5d108212bc41f42178196085c30b4def8216032a6f6c4a91945365e6f683731b2d37b622e82550cc937ae27784c103d60024189839b074211741ea8261066e143c06549398c3e24e26f4c45907e20c6418b83a106960f526f3c293003937961a98de387420c4a6f0c01d06f62b526efc1df0ad2162454e8d3b98ee34ea092c0d9044e049247bccd111ee18a26eec0ff0232042c42787db1a5b34b44e64cab87ee32aa6edc1031bb316b42814dd7852a167c32f4c1183be30426eac3f113c2296422f4dd3884a00cc5b14dd18bfa17dc0d581810a6e0742384c60b15aa2a7449242ad8e120ab26e7c4bb0a4a1452029c05310f901c604580709b9b1a4c6ce4d99897636626e5c4bb0a462d6a6e4c0a103ca09ac54f818502d1371e03480269b8b06cc1114c358b9630d26e1c10f0445370621187bb008936fe087821890c714c419788629af3175c6bc4dbd835e17f245ec3d3014622f20c6c5ff0bee06340e846d98db21ae26ddc3831ab929de0ee823b14ed36e60ee823b1b69341e0ee823b1a0d23b611c800d11d936de2e081cd0bf52fde2b585670192059a5c8c5b117ed0e461c88b90962b16a458a4db58226358a6d9c5f50bda06525bacb7508b531861f8899316eb116403182c186f600720bbc2810e1e1ec43df8c03058221c44ce817718c202045ba4db18c2215bc3ab8b4a9b5f0fdc6d6c3f9001536ae11f800e95370a4454d45458a8a10bc11f86469b53315c085800a9b3b26446ce8da49b4f10bc29f8a509b4b197c32e84811795368e0c2816a81cb039427b4da18b5228dc4e74d9f8cc219746cec59d179512e628a84b90a3105860b080269b37185407382950415219e25788668a3b147428a852306692b766cd8295052e2b726cdc6150416366c20889130cc9366e30a804304153666291897a9b2f19946cac2930522007256ec611003a244c56e4d93852229b26c8c69318cd22fe25489bf0ae622fa6c7c32713e932960be8ca482eb05e40ba4d8d80de007404f829102b2098a6c5c8fd145d36261308d529b0f16fc6c2c5c1004d360e6c184c90996002a6c1c5670ada06dc6c0c5bf004d35fe1f288669afb036c469817d03e935ee29485c51af30cc42444d778b0e15aa6bac47b08ee007264ec4a9193935ce25f84c1001535c60c8820a9adf12646b6c49b004d205634f86b703ae20526b5c61107520eac2124c7381e22f0c27b83a918e535a6305860d16b5359e04b829e98db14b46364d658b2615a26b1c623043d358615a8263036e1a3a54fc0a3153d357e23b845e9abb15b42b381b702cd356e15d80269aab159c6aa856a9ab3182c34085669aaf16f456a856b0d1235562658d53836a059a6a8c47d08fe353e5e58a7498cb319432e4d4d812a081a5adc30f16b613cc27b87bb0756352e0c8801c97ff186c5ff4b7f8c2618445bf4d4987920b7c1c24d4780120dfc0b44d458c3614bc28a4d438bb21a3a6a0c0cd032934fe28f85149a7b148c28a4d3b80c609a269cc5a90fd534de051809f08b534d615d8d338572009a698c055088534be2e486869a5b23dc6684d2b839617f2694c0ff19a1349e04a80309a4b0f0450a4d2383020742690c7b10e6e27aa68fc11b0a292826504899e9a3b063c13140b9817205424afc3270b52257a68dc96915cd346647d87130cde19ac21f81a9077216da68bc4a9158134561ce83869a271fe406c87c69a23118422c808d00d9343e00b848c9a1b129c26b4d0b902e119c4124d09853a118422c808d074e1232683c10f0435341604982a09a0708fc13580c10239340615c85d50d1133fe1af836107420c62561c1bb004d164608f8c888a37152456145178aee1642244c51b0a2d121624280190911) (ReplayFast.packedGroup 6 0x397c7564ad384be22f44928ad30a6a397a751cc77041522f67518e47124a3ac47598e9904be05ac45e8301001522f64a188bd1d513ad63df876b12ad3ace15789249d63249412f816b1d5f32ac44f800a9d47249412f816b053a2d9c6488ad31d463ab67548eab87a6009a754c5670ad61844130845e9d4706f4432800a95a7116422e861104c215b2492c9251d46391c12f84e31c720af47518e4704be24942718e3902d63aa4569867d0d0a15a47318167030217f2754ce3913262ac403680171aa615a42de82bc9d47097c49284e31c7205ac7518ea781463a9656980269d47097c49284e302d632ac29a8e6695630fe455880269d3b027c00583f908b5399e72f8e6706252496492816b04be3a7472382bd02d6097c74e8e47124a0fc4750c873004d3a7e1f8845908b6250c7288e0c924b05ac12f8e9d1c8e0fc401281bd1c7a24941ab84211ca2264c15c84a29d3b0a745b38e3d004e36bc22c8ad307a6324c00d8d549ccf006c6ae4e3d837a2b8c6aa425f82d6097c71e8e67061239a46ea4e6784be14cc7334e9b93f630b2733c16b04be399c71e4e97913e3a1422c4e678566399c15185351d2d3a6601383cb19213a5e27181e5091e3a5c1fb86170c463a4c31387990f7220f274bce5f1cd93a560f283f7060e185c1088c7899230fe46484e67913e3a147334e8d83c62812393c851101e212c3eb84af0b520c9c006872691d7216440987db0fe2213c1938975001a23aa5cdce930c4e1e6c3d087990d5624343818725115223ec746866d1a722e046168b9b10992e0640687d5170221225cdcc2d0ff6075413c8b9b19c53a36401885510b6204c3f8884f03aa09e432784af064e14042a7824a962b0f9458a4e5f87360b641894e3d9d1a38f415e80250946397a01ec03d0061397e7468e3d057a009452c816b1cbd3a4e42c8851101e212c61683271d2327ec4e84e3d9c7a3a3e24c8d349d1b008c52c8b669d170754137824c9d13208c4018855109e1fc442c81d5045612bc6bf4e5b8006200a71ec25f09c605ac3108daf0c2e116c22c802d1d0938d62478e5a84bf38d41f88e3d02d637540358e8508b20954332825f1d0f0acc1f88e870c3a185c16e800a9d0f123c1518e5b85d6396a742c2d900153a0e72582bc9a27344c3ee4d399a721fa2740c84310a2215c407895f909615cc4af4e7f8b5219cc5c9cb930f7d39f62b987ac9cf7394473cc435084138f671a8e471c7a0af47258e3507e2009452c84589cef0b5c19a4e758f6632ba739c8530b522132737ce630bfa18e434c4e3d9c6a375404f8e3d093234ca731c35507420f8271ece351baa027c72883f108b20e6c16c8e3c9c9f17d42a180f90536065271ace63053a393c0b58e6f07ee38d2738c5a9191537a64238855095237a2737c29d1cdb36b422f8e6980d6002a50ec61d1439393e0b58e631c9e39a414e8b671c8a14fc2a0831706360fdc01382dd0036117c22c83d304be3994735c1d10bf939a615982a305d6397414e889f1ccf11641fb800a9c6722bc28d4e119c662b1433787bf0d5618a47084e658c66185a731c16b1c9e0a745b382bd053a009c730c4991cbf36bc22c4e5d891e396e6fe8e598cde395e3df86ab1cab189c41c4e5398961992727c16b1c9d39460148e2c9c9f36bc15c8021004a0a7425184589c9b0084725c02509452b16562885a9c9320043f7878b0fb139161aa83a1063538de1d085fc9247006400d829e86970d2c16b831682d738dc0b589231c8e38ea71bc16b1246391c01381b5126e391426084ef1c6d391e051809f1325391672284cb1c713916010892307e200240028dd500da38b400c8e3d9c1a0c52491c16b0012248c71e84c109de391401380690146117452c837b1c3539160f581b91c87057c0654e41856a38fe15b80269c7b248c0b5829d1c7a028c71d4e358cca095422f4df390b637cc71a4e3d88ba01a471dc2af004d38d64e687da924705ac49185351c6938e60de81b50ad138de0f380ca9c6b05ac0048319053a2d9c00c800500da117469a84a2928f251c42c4e338eba226c47d87a10cde18a442c492380120c5c18984c109de00641cd892316cf028c04f845c92470014013893700da06d422f8615019505ae4918b6702d60d5c01183f1000a27842108e2d811201b20b5c023124600940f38b6707e2001471684c109de38cc1e583d30ace05aa719c3f115620fc401180250982079c002816b93c201b400b816b042d38c600188009c5f23ec6164e2d8046248c5b38009000a0c5400c806d13c138ae42789af102538361ab842092ab07544aa4b67801238345b383731c3525b64b686269c5312bc2814e2791561022712c81d095e206a5b3c923004a008c5b382bc9c4720746d0881a9c430f943fa4e1f8c4e21425b3ce0d1246008c004800516ce01b400c8e1b8a6a0c4a706c923004a008c004800506320a7400c806d057a2d9e24c845c924707ac49189e107e209845b384c109de085a5b3c9230012383429f831500360e6c1d083f108b20f4c0f58b670c16031470d4e1d948e1dac70c8e169c37150401281d10bfa18ec10f4e199be2384a70bc841107e202470ac32713a1384e26d851b0fd603643ea4e0d9246278412a86651c1a0f2c63d82eb056637f424782a30cde1efc52386ab0cca0bac63d86271c2321444218d1710ad)) (q (ReplayFast.packedGroup 6 0xb477485470c46088c28587af13a93bae2d4851b10993ba62958e810c4e1e6c3cc893111f619ac6cb8e731dcf146c41b4ac5908e215442d8ac510d2267a772c4591d3e0a72641c7ff108621443eb88570fda12a42b98c829dc70a9c3fc498f9dc214a46848355057a1a641758dfd0f0a251c74f8463131d3b864a18315074e11624c7c41b1aea189c4c7879b121a085c76fc2a71001251e3ff82a7128d3b1615387fc857b05ac15e860d183a35bc6d78eb78c2a183408a82229d6703643f74eab88f2260a74fc4591d3e008c52c4e95948e1aac28d8e1e857b05ac15e8621183a126c24c8eb31ceb13340648027018a172c34485f5037d38062b9851b14cb226c3d08e750c4e1ffa15ec5290c3e170c4a18315062e1a2434780190036357c2fa849b093201b451f8005004e05b40df850b0c2d085e75c8651133e29920b5c21702d60b7415e83f7143905ae15e816b074e35026f5c1df1dbd35062998ec4857b0af410b8deb1a8213bc0b58eab11160a44184830305ba118c15182eb0a6e147c4ee8e951d262bac7008eb69dbb06d40d781949d5735040b583a7042e0af46f583090012123400b8063012e300615781e518013a1e230808d091937ae16e82d907ee15b471c886504c211840518eaa9b030ad424c80269a830af416e82d9042e05ac6c08d751d4e05ac6c08d75057a0c0476e8547039e0bac10b82d908f20fdc1598009000e0a8c0f28e871bfa11846f5826104aa350276ec217057a3b661fb82dd1cb307946434d81857a0b7416c821702d636044458e591d4f05742b64e599b02085c0b5888b08fe0e9c18d85431c8a0af416e82d705b20bac1488ea707ee0abc00382b103ca009c151865f0c2e178c10883d5091e011c1038e591bd1360615e83f71b02342275bc735104539761ea80269b03085c15e82d905ae391475382dd05d6028c72e8e391b02219272ec2a31cb93a9e15a82b7004e12642e483d4857b05ac1d382bd1b7b14dc2a183149737028c75b42bd82d63a9c23c83a7042e106c15e84ef1d46147c18784e3173635d417586991b7a0a8c15888eb1c02057476e4e019d26189c3d087990e4a23ec7008b809b7b00947318dbc857b05ac1d383150a520d545cd8ea71aea11e420d821705d61a646de8ed905793b7e0f580f89c1f184c2658ec8857b0a8c15881e50486383c0ae82bd1836087c3058edd8ada3b6e1c080269c1f383c6fe4ed99aea077c63b8ea30306039c76bce6904d12aa624c85d315513b562de85689d47077c7514ea782d62cd44c14ea591160a4452d4b9b8566085a342c6770c2d085e0b5821709c62e6c71c868500123a9c12f4685842e05ac34283f116691a16342821709c613bc0b58b3508363a94769c5371d993a964f6821113711a165cd821709c605ac3428ea48e0f09cc3838a108d0b112434285669da31ffc50887ec9d4b05ac5cd8ea504bf0fdc12f4ec38c2e12840f1800a9d0718844f6425f800e0e0c12f4b9b9d863a0c5cd4ec39d862e6a75fc3e510412e6e0b58b9b000e0fdc75f4ec7903a3b1c4114b99903e1ffc428884b0fda0f944f584af03aa2e62205c81f0ffe1f5c3f68039045a07542054ecf997a2082763cc2d10353af604a809704153a3e11d89b897373a940b58e8f042e13bc29b851f0a6611e4187841b05460bac7498b9b08f2118c0ee820b04da3af2752ce8f042e0fc42718eb2837b06f43434e8f842e05ac59ac53513092b0600189258fea388451847358e6a27aa10bc16b1d1e085c05184491c7a24947558864924b3a3c0b58217089238f405189251aea106c225844701460af459a4925874e260c64980091d49085e747816b15820d54492841b06023b1c10b4aaf9836087a15ec15b004e132c55742179aea11e41f8853f0a860af4765815b03ce132c10b80e71d9b000c3fb4ecb813e2cd659a800a8e0f1c1c1254ec98062002a763c16b1d1e2b041aa83a7172e16f45548d349d731b943fc4ac1874e2b0418d4e8f9d723a0c74742bd9d8e0af26dec1bd1b7922f600187fd0ff220042b988bc9d1f3b2474783f11d723adc15e4ac187e2250c7658314931f263c2fe81890316073c10589d4931f169c33687bf148e1aac313884310a2215c4c78ac093ab000c3fe87f910021ffc689857313a93b260b58e8f07e2009452c8ec91d97001c12f4ec982d63a3c0128e63074e3ae423c83150a7e3b1e0d781bd1bf13ae675c8ec38932398c7614ec58a7e0c52761c4990d0a19f40518dbd004d3ae674783f102d63ae40038ebf85b2097a75cce8f07e205ac6ba8479074e0bac18a82b91d7214fc75f4ec1940601b275fc4630c423acc29485c9099a1a1c06480bf0bea06541368ebd10861ffc42888570ae639d444d851a9d7b189c3cd890d1d77194441d4eb99d6e009a12fc25f08c13ade011809f14b21182759c6211d631e1430b4e8f82d60a744c1800707ee097c2308e8f1d07028c7414ead89b61d9640c8cbd10851abe3b2889b0d5e1e84723c62715a727ac40f4925853a260c003825f07ee118245ecdf10c9a1ec43d58a4711f62b1426b8d970cd9097e046809f00d905ae0b5825f124a22f427184ef1c722b4c1848e471d5a3a640054ead98c2264c0ae82550ad2179e2f3819495a7097c45e84e31c7224940b58ad301463a64756830300153ab656980a3124a097c45e84e31c72) (ReplayFast.packedGroup 6 0x1fa279ac6190d2a3074799c68909361264798c5cb004d2cd60ee823d1372185c05f878c94a700b44c28a3f8a7e0c5a51ac3e514a52616299802c82c3185422f892b147d00b60168161130a11e459a498582c200b42778535130a106c51a88389a37346c3724a3588c6189c3cd890d10763cb450989c8924b28d44924877900e20d441b87cf0fca12bc43b4f2d8ca2348613982810fb92cae69086e483432cac3d84161805a147c0d08161005a14d479781a102c23cb278dc7fd0fe61fec679c7a10b5212bc679416182c200b429a84e302d63c6c1f88ddd8c463ac20b0c02d0342058429b8ddc80972d8c3d0872500960d026eec65d0cca14d413684ef09c6178c55e85690736397c0a4818517960fc456f808b08b6123c79887ff10b21fb415381d51bba2b9a798cb8b0f421e64454896100061fcc3e387fb1006123c4d08b8903460c9c30185b317b105860d0802d0a3e14d40b08f2d1e5f3c8c42c4f2d907a189c3cc88fb106e37ce6f98e6690ef08bc43b4f2b854e1fca6ffcf291bfe189c4288b15901e2c5440f4f298f3223ec5a9cb530cd53c9e401885910aa213c3ed8b730fe2075411788669e4b07a41114f238ffe0a9c7494f2190b221544278627095e1e844548e2a9e330a9c3fd4b7387ca208a0b0c02d09c605841f88c2303422dcc7318d850d32395a5b9c02d09c605841f88c23034213bc3c28e630a6e147c29a869916e6395e6e8856896e70fc449585a70ac62dcc4c9848f1cae399c3df87410ed61aac313880f1712212a72bc8590fb6189c11a8f190f312dce033800b019603fc5b98e571ccf28bc3fb4b7390b2213c4098627064e2dca0b0c02d0a6a138c0b58e5f1cce159c2b680c10b7e05840638ee59dca24aa611c381184530861c08c209e3f0a9c3fb4f1d84561fc278dc70b1ccd33960ee8ce49e3328e44278813064e2d5a78bcc5508413c5603080309e27116c22f849914b13c4641a8957100d3ade40b89170fc906865f48eb682a3094412681a102a12fa624d802302d630743068be908b60e6c52c85bd1de93c3e01380611d3e0072785c81510d93ade0b58f0b07f23c3c24c800b1d6e009a787c60d18393c2e3108f0a9e1b01840054f0b805a138c7584f09812600c2783ceff004d3c1636c80dc9e0325b40428a309dff159c0db856c9dfb112c0184ef38baa2b8a76dc10f037d3b0e0768e8e9d5703840654e9f8baa055c2b44a858c3e2a12737cdc3004d383e3478bf708b1304e74f8dd51de210825fbc3cd14b1084e0c2820a819f3a7c6ea842109363942016c02d04263aac4ec8c13019e36f42a1801b07363b844958d8717ed304e30883f1198a0a7455e40cf805a3bdc294835702d6084c75589d9198a19942f18e0f0616033c5e58ef91de6024c14c8381167e06146b2860b0c26128c0108c129c1f3aac18c829d003611644958bf79c962fda109c02d05d6084c308861507e20fe418c8317053a006c29485430ace15b46ae85bd017a3bfc00c8923195937763e1824a931f09e4128455f899605842b44213931e00b41758ddd074e260c20d8d75062a36f41aa85291cde383c2d38edb08a2157c2b18eff1d86084c3078ec88427078407380cb0426082276dcedb0016019c230848f1e0a078c0184edb8996056c2b64e0f9cde1a6477a85fd0302383c2b44e6f8d32361c2fe818103963b6c2b54ddd931e00b46ee8dbd0a86006400d839b062e3b8422f8ef912562b1c0028d870ad6059c2108025039a39ba77dc92b06f6008477a80311cf637ea77ac05d00ce3bea6eec98f005a3bdc294835702d63bd418584210f0a3be477e85a70ac6157c780848f1e0a01046ee800a9e0b000c3ff88031e072bac51c4ddd8086377400e4f018f0a0c2c22d885d0052002c7668ddd81ce032c07f8ddd0ffe210c425885919a227ec5174ddd81fe189c3d08799115223ec6ee87f919a21fea6eeca2f1bba211a77ec2eb1dfa3bfe00187ff0ff2344c3fd8aeb0c5222bc4794efd8086010477dce7b00393be622c8ef108bd3bde4a185470b7627e277ac319053a006400d845908be02845638a3f000a361c6ae856b0c162d2c111498f805a263c1d38b97062a0d54554816b130635d42de8621183a126c2248ae3004d3bce22d885d005239ee59f800a9c9f3944105498f8f0a263a6e2c0a70131263e0b5802d0c42307424d85bd0d12263c1ab854310e6185c2658e7b1b8a0c2c210801d1ca2117c77785651c9d3bbe020800a9b8b0a740138dc50ad539ee00c83190842010c121821c931f250c18b845f17d239ea15ec84d13422042016c16b057a00b41f883170a5220f44c780ff0c2a3b963068222931f20e431387a1115220dc4e788348bb7008c01085db1bf500b64c78eab1dca00b429482bd107a3bbc41c4ef181423942777c48f1ddb189c3cc88fb1dd719bc3358e119d8a37ce2d48834805b263c7558ee502d6250c18a845f003219945638a6b005200b46afcd5f0a8e08ec747812f0431357e31186170a16088a4eacdf310b1263e4c782bd02d6357c1aa85290a86123c1758eed1dde2754708894693ab1e144ea878f0016086405d82090836010c5638dd49c23089470886290f361e6449888fb0cd6365c7758ec49ddf0bac6fe4eed93060c6414e845f00360284774c4a3004a0f4c6fd4d5f891e0bac4a18315062e37f400c8d5f158e)))) (q (q (q (ReplayFast.packedGroup 6 0x11641cd8dbd062e0424016816116ea057422d806908b20e040b585db04c6254c6f585e68bb7227c459818f0016132c53c8adb004d114e2de8c70862f00b4084816116ea05740b5887b021200b40b084590702116c0348b7502ba138c2b48ac309de227c45984530015042607e85db1a5a02ac3938df102c200b409a816b05d62b7c2478b2708be24ac4af86490f66047c2a18dbd062e0e243328bc904da096c2f185f50212009c1d786a10f7221444258e93055232146d047b99be2189c3cd87a10f3224c445488fb0f72385c65184d702f619ac0d488350b5233e42c146a190b23c743504109821206fa350c6290f4a1ac43cc89610f4222a4409848f1c56068c35047b392be2b7c07e85db0e4e04d4332848f05d609b46f487b30fda21443eb884314f6212a3d9cb8b0f3624c46f88f030f6634e426d80d90fa616a43ea495f81fa176c39382eb1592150c6fe8c3f1c862144407895f1085390e313879b0f4224c44548ee71c2d388e70b8e058ae620da5c0c5a713fd2756423885513aa216a564c5db0e4e04d456f848f01fa37c45648f291ca9254613687b312a221444ea885695bf176c0168d2d03d61c9c0b0816b1dc211646af835517ee056413182911c0925465c5879b126237c43d98e1311332a1c26d45db805a0584696813502d622644ec8f1300c607ac6b785cb02be098c15081cb0bb522660b0816b1c1e182c44c48eb90a2215c4ea88428e4f03f40b0802d026a0bac27184ef1a5a07ac29b85351132390c332826d05220a4c56f8d5f1cbe123c22f825b019603fc47587270c4e1e6c3d089010e4a2e046d08e2312a21fa2721c0fd09c613bc69688990a6a00b40b081eb02d6390c593845f12563a540ac826303163cd41e283d31bf13a560318adf1ceb123c6ffcdff1079390e0f584591abe29645fb81590782098c702c18b1bf1226601681611131357e22c845b0736018c00e489983d62262696c161005a3a5c5938e6c9307260c00e4cf380d209aa51fc5290a563bda1a5c4c31cb103f60b0834b005a14a47708943125604d42958c9100160c5400d80fd03d628fc2e28623079e278e26389e298c707ac51fc4c71c86045c013498385221992229c15901950d2e016816109c639620b0c16107e228fc299816187f20fc430a802d026a05ac0b08319062e391414e834b0036260c32e85430bc603f4005845300d209ac0608ee494f7036411385a918c629ea229c6150c1a33cc1ea8453199d33ce30a86111e6904be09781be93070fc40b0829d07f200b47a1816113060fc409a83170a860f8c1758df110663d1c5438e190eba1bb441b87e503e22752543ceb30fb1260e1f881610a520c5a0b0c51f07f2002c1f881350a6a397c0168c7b0a6e058441e867f906a20e441b85a910ed05861f885351cbe185433f413f82ca09aa09ac02d02d6077c0b08135074e106c6ba8c77150e3a8a09acf3d02c20fc409a8357005a106409f81df02d6357a09fc4ef027b0c447514135805a05841f88421008204d45d78e58826b05841f884210082002c016816107e205ac5f084210086010467989830736116418580110a8e24ac1d081df01c604fc70283d3026a081409e8df8826b151c0ff8df9026a08624c1c1df18ee260c00e4cf383be138c277831115be31dc4c1c26302b2002a09fc1df01c6009c0af8109039a098c0ff813e82c300b40ef816b02c20e9c4c18c7709de249c1058ebd00d6011a61fc85710b621345f4c853102233cc3134161987e0c5c29f81608bb704540df4161987e0c5c2948c3f005a391418b816b02c2150c5f485da93ab146c43489be916f215c3ec884d0b5222da3d9c8430fa2365c45b45db97c20bac6488319001631ec00d80190f6631ec5f085db13aa1844774845893ab2f8463d85db0d320bac4198c9103be34b44ea8cac9a5b009c7218adb035a17f24eac26d18f600946fd85a707a6117412d80cb01fe275442b87d91a5a21324eac9d5106d2fa661f816b005a05841758c91001631ec6f88e0517d23d1c0668e950c1639d27a3c833194620e274ac02703be3d2a4eace950f6226fa44dc0c504451ece6f88c9103be033407b8cc9017a098c13681fd1e8e275426d875d113623ec3d087b31e9a1164247866b1e9e16a44df884c9e9f21444e687d49e9b183410d4f4b822a390a7a4cbb711053d1e6f88843107e1f44423800b108202ac31387a11152376c7a2cbcd13a130fe0b5891509de2ccc61f4e439c86009a61fc02d02d605840ef85350cfe3d140f78245107a37fc2478839106a116431383e31b5e1e843cc80ab115223ec41b89d1185a12bc1dd82a9187e1bb27a2cc911e8731ec0054f35804e057c08a80ca916f08d451c467f97d214d418983a109de138c0168c9102d622dc30b84590cfe126433a800b0bfa374401381ad019522de3068daf183a126422988b7004d294e2de8de082c3077c1cd829d18ee13bc13189271d4601ac42e81591d0900b64c2802d14a63cd430d852d12860c541d38f410c7e250c00c83a702c205ac10e4f35805a294c1f889851e6a14fc6a089430032006c1d38f410c6a116422f892b158e128c0028a03004a16fc0b3856a9e830fc477c84209e7f046c10d4f3d82d6245231bc60f0c6e082279dc3f11df2375452c8f3980463942758c61d1d613cd6016816b1e693cde41f87d30f16) (ReplayFast.packedGroup 6 0x28745204637819e0d5429983a70a7e0c6c6ba841b0a8235042938447091e219444085a702ba060c4a886371669270641d8d1b0fed254672d80031cce1fcc5c987fa928f06cc5404355946a033c4a3847f111625444ea89c108960e9c231816b06a928d606789471116126424d86931cc6009c2e58d2a86ab001c24782eb06aa0c6c2948df1158e2b6c40f8b99108628d45e580cd03ba32b256dc6270f3223ec7758cbd10450d5624783030a3e2b1c1aa87990c4e3cba4a3c0cf074e2544246809713aa2704225844708c605ac1758adb063614a42a18a6510661abc4a389271c312b6e2478adb05ba0bac28f8a65113a3a0c5cc8adf93363cb256dc2eb107a299456d831b10661abc294851b1e52387a56dc3030a3e37fa4a8c9d5019e11e456d89c1061235d416e82d7088e118c1758951093235bc73185cb039617f433a861703ba2b7a5bdc627162b1e6c486821710752b7e5bd8adf0fda215c3ff827911d52b7e313879b121a3cb441d49518612254256dc16b019e112c6ba8ac783ca2f124eac9c105ba033c22482eb10ca308477f85a7004e27545634ac9957a197a563c49b091e118c41e866b0f7e1cdc3558e4694cb3b3c42b49d59382033c22482dd1dfe3084013849b08f222046ba818302ba0c04184841b10ca169c24784631dee3a3c4ea88570fde216c1158a3893ab3cb43d887ab0d5623ec313866b10b12706067816b005a0e9c4e08e1b063127062258d75136e1ecc5e249b783d6056413540fd83ca1c9a067c0fd07ee0b6406784588c731874666416182c22afc3f54161957e2cb43ea40cf82c226dc06746358c323cca067c0fd05b227540b0853f0a660fdc00389c102d603f416c816105ba04244ea85270a8214fc299848f05d6033c31c86351e662902067c16102d603f41fb82d905ba04244ea85270a8214fc299848f05d6033c520c9150436290470e87bf1dd5270618d8019138129064298811109a3b7c73f49d581fa05841fb82dd1439058607e82d907ee058422c41c99072189c41d879b126220dc68b883282c303f416c83f7000e05840e4845f1256394a4c1c851162a212a4a8c2eb1bfa38d47718edf1d8a12a42b98a6509ad0d5647d89611dd6204c427830796e626820e4c1c901fa0fdc16c82dd02120584003845f158e0064175830706aa14a4419883b128f380441b4355863610d4609430785ba0bac1848e831072189c3cd89011d6d072607e816107ee0b6449582dd0212117c0038ac70392005c183852b0d32392c1aa47b98c462dea183c48f05d6086c77689468437200c42d827313a90726184830309de001c16c83f708be24ac6258ef90a3e14dc24781c91dda3c8a0e4c9c91e4d05860b08d9101fa0b7410d81c885ff1f8406c87ca839303f416c83f708be018c0b081c90c920b74084892b05d60c1c1c482ff060a1ee425145638ac620323dccdf1091e0ebc3dc885110b2212c4078e71103d1ee63dc883c860f03f416c83f708be018c4c1816083930c1c4c1416181fa0fdc16c845f00c60b740848161125612640138e6305ae05ac2e581c90c3e2dea12cc9511b650726520848f05ba0bac6f881c91e8e033412c82ff1592215c410862707ca1e644b082bc959320cc41c86271c6621e212cc5cb003a05540e585fd032a19d412c8616839329042e58301060a151c0e4801c94830c1c520801c950306b40ca4a4182aa13bc2e581cb0bfa065433a82590e4d25466f58262839307240aa8eda82c31a640b048b39a7216a4140884c90f3203443c8563903a21241abc3e513410d5601381d1062d05860b08ed901f9086e1fb8e5882c303f416c83f708be24ac16e810902c2018c0b5835703be086c17f801d18ee098c0aa8181062e009a10dc1df091e05ac175854706aa009c0e6821b04c609b463b88eb13aa0e845c085fc86af03f416c83f708be24ac16e810902c2018c247816b05d60d5c17f8543003a37a44a8800901f2158c0138155039606522b1c317030221ea1abc0fd05b20fdc22f892b05ba04240b080630a8e128c1aace75062e0c140e7801c862f0f141e985fc843705540db8e370039058618183090a3e39d2084c3f71256308c78340fd81fa0584016813506aa042444f8459062e3b841ab829c82130d5408480fd02c200b40b58b271922117c12c85630cba18cc31d8e650436002a1abc3571e2d1c9e27186168d43186434a8a608ac70424016813502c203f41aa8b2708be018c5598d408437031410d4355821203f40b0802d02d60d540f58263019228721aac5270a66133450e410981fa0584084845907363502084c16b005a22cc084431789c62872084c0fd0a6600b429f89431cd903f60b5802d02120c5c4598a810e4e05ac0168109062e22cc35080fd02c2151c1aa8562916731ec22a813e8ac7158c73685e78c26115452045638bce0e6c6ca88b30bce11540f2826b02ba058c2b1801d0126002c77d8e988e4f0424016816b12be1c9a540cdbd073639b253dc6130445257e0f58a808e4f0c5c0848161005a05ac39348b38bb6002a393c72708aa09943d9c1ed00151a8618b810902c200b40b586a10e4e11544494727992224ac6c146a189c60c5c0848161005a05ac2f3839b08aa04fc2f3845503ca09ac0ae800b1e1200722f3c45f04b615b209fc1eb027d176e24d81ed00d6301474c431782c2)) (q (ReplayFast.packedGroup 6 0x3a43d98268930b36bc03486cb16ea11841bd82b118dd260e25e894712a322cc01349478b822f8a475cd1d01e922ce1c08c24839322cc29a88130a6e1f6c42c8855109e07242478f21064e189c3cc896116ae068c2d58afc860f2164427848f0c4e1e644b083069167072424785351166123c35748b39096203c42885a9146e25623b2c6270f421e6445488fb12c219ac4a785a9101a1f540d183270eca26822b1c9830c4e1e6c3cc8901121a23ec4b088b30cd619bc2b1884d1016206c3f481a90b5e0f9465b88eb08e2220c492c287152923ae4ed865100760a1c44148b391f6258433585a90ac51abe79486268cff15ec43e41c98a6a033c0e483f10cfe216442d86270f36243445986af0fe122ce1f88c31193119fe0e483f10a6a14dc067867f0d5f1abc64c8d7501e635cc27c47658c062f62357c1df07e20014035889f0082102c23b80f31d4518d65e28d748a0f0df400544ef86fa009a189c01b1a1d072641e88390a6e14d420a80cf0392227c1898d7313da13e41fb825981d6002a0e4c5370a6a189c3cd890d082a077c61f80cf08c6194413681c904b213bc27280f301d627b4227835489df3af4656425988c6077c00283f900d611841aa839d04b1072661f86270f362434231865104da1e6447d841503be1a64305860d039213e4075840b011a12341d184e304c60a8c157866d0b4e37ea271ca6f1ba1105641e831b107220d443b86690b5221e2155caeb17161e6435588fb0555102e230839d18ee0d564938269036a05a218cc31b0546079418c431b9d26266c5758b8b0f361e843cc87a50d56240445488fb12c21ac41558ec7109e21543ed8f211026216c3f88b73197612bc473810310e232dc34e8ca50d690c6618d83191096207c407885710a21fb474983e50552275419387b1161e32ec678887086372234790431997161e6447d87a111521e6c48686ab15d60aac11180ff06322134424881b0fd221c42bd857919760f94154892111050c664e788790cd21052189c89f0c16183430784f908b2116c031831301e603ac00e837700150c4e0668751053a098c1518e9315d618a44cd879b0f421e6435589010d5a1c9445488fb12c23b1c155884f10aa1f6c409885b0fe22dcc25788e715322d144388327072215ec44142ab8cda34e41558c2d02ee2132155c17710a50a760c782a084b331dc0ef80f318f2082c27c822500661304155825905463a4c314879b0f32240447d89db1d8d09660ef82228437063c13341c988c6182c30784f901e61d440c7826305460724426885310ae216c5c588fd185907261518e9313362e2c32888bd0f3223ec0e4899d0fe10726459866c82d7212c4e88850819f00b429380ce81fb0fdc013806908c1033e01680cf02d611e41d380fd0a520c6a0b5c02d01fa28fc17581c881fb147c016c0fd005a0c4c06740fd86aa05ac31b802d04360a7406783a706320fdc1aa840b08c2001c23f80fd00da00844458c9308c6096444081851591096618d8543063200241758df102de1abc12c88d7179636cc0668eac84b32b045cc40fd805a086c14e80cf074e0c641fb8355081611840348c9311163a9c148831b1c8a2e5c231816b05d6150c07e88d71be21abc27182590ec9138e42587d7108627c43f6425989b632f417f40fd8bc603f412c440b805a086c06783a706320fdc1aa8d088437033c016821b06270e9c31a42ab928e047210dc21b130a00b41aa80cf08c605ac18982ab06060bac29b88990d26277434688d704da169c2058cbd0a0e206a155c02d019e0c4c10d898506060e9c277800905b2222c003847f07ee0d54230806d004205ac29b811d11d6138c1558881030a197a271c53709c6118c17589ed15822492475c60f043223ac12149259e463a22475cbcb19590c4e10d802d019e118c1758a65124a207c59587fe843713bc0168355019e0e9c29a8e5f06260fdc16b8461011a01a400e821b0522296c2f985e301fa36ca45ec99d0fd5086e01685351cbe033c1d3821b0625219665e881a8a0f141c3b488a912021e845c58ad28a0f141c4ac880f197a2012283c851197a207220ace290a0d086e01680cf074e0d541fb8e86805b0d540b5802d0436186460e421b805a033c1d385330a7e1504646847907e2118c0b582eb082a287410d8915117a38444754415805a14cc29f8943019e0e9c2a08c8d1a8211e46ba841508c621947538abd0b4e24cc475ce311cb63cb44b48e66913316f4432402d82d600b41aa86378c42307209ac4af0a0903f60aa8e5c805b033c23c80fd1aea106c23182eb005a0c042a38135158a30fc74086270f361e8448688a91c46193209ac2dd05b221944408ea70b4e060c74788390c4e1e6c3cc890d11f63cb4733885a805b033c23c80fd1aea0fc41aa83a702d60bac01681351b7a18dc6f8895100d6002c0f5815904c609b44758b8b10661e6c4988e191131254623089b7178a07b474246379aea05744a88613099639a45e240fd819e11e41f8846302d6138c1878537061200b409a863712a230fc07e860f04c609b432887b113ab1dac3558b8b109621644078e1510a125466ba856d08a22b1a31bc3091aea0fc41d3815901fa39a463746358a6614fc18d435586aa05ac31b86950c6918de06783550a660e9c29f831b08f215046468527088e123c0b582eb0c6e) (ReplayFast.packedGroup 6 0x13e18384eb009e12f42c2833f07ae216c40185370b0a12f427587f103aa09e427c88590fb61fc411780cd12150f5e27c80f307ad0cfe275833f009e161425e84f901e60c1c1ebc0eb1aba0dec00e83830763077400583f9007b018401e434387e2010c51a433f860e013c2c2853709d60cfc1a1885685fb1a9c39882fc86871fb43ff81d504f21f5c25e82a7049608b437c88a311b1092e38287bf049619b40a48a3c867f0c1c02785850a6a14dc275833f0c4e12f41a18d8a871f0304603434584f20754125433f897a1fcc3fd87c70fba0cfc1a1c5a70f2d0cfe11786290f3223ec5d187a111520c9c676895685fb0d041a1838f07ad013e18385350a6e0bf442788591006216c42a87db10263c8408186270f361e843d1890d0e0622a436689590b56013c13986510c9e0e5c2bd854f0689013e486810301fe200c15182730ca2193c1cb857b043221b411286b7010a020402742fd8a6a0bf44268be910ad0bf618388390c4e14d429b87a111520bf43e987d51c2a1f2217ec5351e361e644b088fb0f421c943cd8703121a14dc267833f1016212451785af0b6209cc328864f072e15ec2a782fd068b093c03e888285fb16bc3348b71160e2e440d1871d08e21cbc17e83b106890cfe78d879911f61e8445487250f361c0c48684cf086e166c406832717461d9413986510c9e0e5c6c585b50cd21a9c39887550efa0ec42c0833f002605cc239860505da2f622cdc5a913a2273c33583bb182913ae275802c8ac70a043d6455d9336193a276c165001513865ba845d0c2a1574134431b830e098a18cc7730aa50c1e0e484ed09d613842c285370a6a166c2cc894900c60c64247831b18ee3a8c493804305463a4c35783068637123c03181e50ac6099454f8c0105463cd418d8d7513c1158e2b8826d18d6024c5f7856310b2216c78e87ac860f0c1c409431980c60c6463b892705463a4c31386818f32381c41e44159aea264a18cc063082a116c4c9860d0631105623d84148a0f182c29a850709ca130425f86130c221a0464c8a991cd22b3254cc017178a0a2c0358cac8d033074205844b05162b32283c2b30c16307424c84bf0c2635cc0358bc504ca0a8400c8097070e3242271c4af0a0a0c9c403421b83920acc10d429d9d32227a10dc0cf09f20a7407580f303be086c29a81c90d0231dc27185f3075a141c6d786170cea116a283c4571d05138e0e4850704d6138c6d7839908bd141e03580690a0e21ee3108a61004d1a060ef835500d6018c283801d1b5e002c1bb8a98853b033c27c821b0a6e07243a8887b01ea0a743404685856609aa14ec0f50ea20acc0f5829d04d51a060f580cf1592098c13485f30cee018c30b801d08ae0eb2283c5071cc1113e24c8d2e881709942258c1c843714d40e480cf09f21a0410d80f301d6113c59581df04b636bc30b86750815113e0ef835500d6113c22886170cee098c0b480251532002a10dc5370ea2086c07a8d7503d62ad41348263089e1a1210dc5370ea2086a340c0cf09f214dc0e48adb01e603ac3408c770746138c595c2b303be09ac2278e828d03077c1aa80630896113c00e861707462cac15a86811cd52cae131868d0b9605a256dc53703921d4443d80f51aea2ad4564c1eb04d2098c03182b51c8200740e885c907b617f243dc5370ea2072410dc18f10e9072606781c9043612f427c8ac5088e12f429b85e30ea215a2223cea50cb9086e41e821b0c26182c0e48535088e35cc428884b10f6123c6d080ff04460a8c749487b80d6227c4458e9308ab0a8c5e244478436139430981c9088e0a3c10282250c621e6426084bf001601ac48e82a31c0d111e10d84e5098212fc309860b039214dc067887b088e2b2432e86650be60a4c148801d075a11545698acd84d62fc41114ac99116112c1488bc5153e2a0676e8026888f008c012800b1d3201ac223487b898212fc309800b00d6227c223c88b15022f1210dc1c90a6e033c27c8ac50ea2086c4278855095e21ec07480bb1116197433285f30bc617d4149801d075a0dcc569844690f7072442c8537019e13e45628b8b0f4222a43ed884f0ea203d40c78a5b158e17cc2f1800b07ee21ec5668ac890f721ec569c2b11c752b2616383af06fa0f5418e8bd8843720e429b80cf039213e45628751043603a405d888b0cba19942f985e30bea0a4c00e83ad06e6111c540c2a31c162e2a223c1eb04d606fc6e3421b8a6e072406784f9158a1d4407a818f0cca2b1c540800b1206111c2258acd004e0abc10d4ac783da327a562cbe101e6222a540c0cf039213e429a853701ea063c3328a5b0be6178c00583f717161e8445480f5031e1d445408a9908a22b060f2826895330ce4174487b81ea063c3a8887a95030df41ea831d106a274441b4a6f98ee0992520c2a3026d28fe1018030946b35d421249f187ee116c22c806306ee00724eac46306ca11624c2c06b113e2f1413284611aea025c4c1c39d09190a76031829c8f671e4464c421b8ea2086c07a41c98f66072425e89470a6e033c4c281df09f203ac08e898301462a7c0fe8218930b12f44a388b30f2a261215ecebf057926162b68455004e028c0f2826a8f67072425e8947116614dc06780270f66077c27c80f301d626123d9c4bd1166251c01384f900d21d4444087b301ea0ac409f47b3831e))) (q (q (ReplayFast.packedGroup 6 0x404041871d055620d238ec58906f60f7c185847707590aae0808083091e0aac2c58d75082a21744b984a70e622fba155c7cf0f3a2734067810101060aac38e86691ccd1c7611a86ab0cda169c38e80031c6205dc3ee471d891e23cc231871c91e7264c655870517de3bd4716471d8f3620ec214c90d05871b943fb42ab846a1e8445489b1094e1e6c498890d0f32013c2a3810101060fec19e82ab054619a428084290dda074c42d8c771076228c38e88f301b21f92155c1010106123c33685a70586118c6ba815d0ad2184c155826d1d750b0e6558cbf1cf63182155cd7502ba26cc2b54083906a020c02781010a8e0b0c2c380cf0eaa0aac313879911f624a24fecd9513ab161c3324929925219ba4bcc0030ff124a615189291dc50aae3e78587019e1d541558978936711441344979939a20ac3cc87f511f619bc1518928855727343cc88fb05551d562c3837b07be11f41d642ab8cde129c2c386490a921d54155495f86f60f7c1d6492983ca219642d8a9b1bcd1d365e586648587013c419808305861f643e582370c5228e43cd85b30b6a243461981268b071fbc5438a011afa23cc17885828587020c02781010a8e205c34c89cd046a28e416185a7003616241bd83df1bf617f40d5856a8587129c3cd89310f3223ec2a4866f0e9a2dbc161485b84ca098c03188c28e9b1e8445489b1094e1e6c3cc88fb0a92253c33781270587257c3aa87ee824f243445184b6810704043cb8083106a1f3c11c8629102e161c093879b12621d3425387a50d6219242a48755194a0aae15587e4824f161c253879b126219242a487550fca049c17c84d7072e32f2093c2ab0f3223ec494812685570a8c15387f703be2f8454d888a824f1e8445489b10f361e94358890112f1020e3cb82ab0fa621344e682350f362434619881b0f4a1ac43cc88fb0f421ab4480849710b6020c0e182a9058619b40d3812690b7206c17c846f10c90aae3cb885b0fb21f2c313879911f61e844548bb70f36228c486890118660aaa42dc6270f2e20ec42d88168eb713243ad49b1820616d4668495f85463b7c0ef8c7704c6257c132815d01ee2174105497980fe220a485c82105f22994478c39709ad0aae3e082aa9187057400e48b78f4a1ac43cd890d050a330c32848a3921a24c42be8bf31a19216e3cc88fb0f3624c45b787c11252129c11087a111522edc486890101051f06253879b126208843cc88fb0f4222a45db890d120219a428083bb01051e5e02788328efb222c5ba477b86f60eb23bbc3950c991dd61448cb88e630bac4fe802c8dc7060c66e44b79976220a080c101106d0aae494808390da1adc23880830ca1088617c857d09ad040641a8221009e37c42d482ab02021b8c4ff43b58cd61ef43b9890d0f7e291c5048c9d0a3626fc461839302f2021c1da84b717d51b8e11b85a90c5223dc3cd87a10f3222a447d89d1185a0eec154801f0dc6041421480b70e891aa60ed86150ec915d63cd87a10f3224c448688a911f6327428d899f137e27445db81790726021c5d841019be208e408041db9262243466541018b5207bc31488f714721e6c3d08799115223ec4e88101020616a45d58a2f0852076a155c04f0fa208e42d48df10c521e8445485748443013c6f882ab0c92088442088490fd61f5435480d9045e15c431480cf0f361bdc39887551039160e11785830eee1dec35e803b13621a6a3aac0d9045e18a43cd893109b60bc435483950f4222a43568b450eaa16cc117869d0eee160c00981228eab036411786290f3624c426d82f1045e18a43d088a90a02140c51c83bb15f9088611088348e6311e45f78665006632522bac9d11bb60fa64bc8bcc844316a4155804f1e06123c1f483f108f2088422d85ed019e1aba1f4cb8b0f4222a44e7879911f630b40d285a91e0627443cd87730dee24c45758df1086e1cc42ba87c50fc22eac4bc82a707d2076e0ed87448aeb06941dd85170aea1f2c34e801f137a1ad4371803b187a04122bac517034a0eec15386a901b215d238ec6290f4222a451c850117560b2438e82fa8e631f4440c862707ca1e843cc89211152273c60a89d08557013c6f8843705562e2c3cd87a112621dcc4548731109a21144298edf0fb222dc73987ef139e274454382450552145c35483bb0aeb2eac26d85750dd21cac164819f06da22e2398c04f17161e6447d87a111521e6c37b890d12622bac398884110921fac3ea88bd176e2ee45fa828101b207ec04286b7174621b2398c731009e2e2c3cd890d0eaa16a4781848f07e220cc3b2c773121a267c4ea88c28e63013c5c5879b121a2bac49886f70eca0aac6f887308ecb37c442087eb0faa207445e8e130502036420181fa8e632e2c3cd890d0e621d563f489b3107d1cc65c587a111521e6c2d489cf13a23c0c0d284290e8a02dc5e6470580822fba027c04f10791b3636687048e5f1d041ab470581e6222c5bb46cd831e163425e80eb17960dec6ae46af87e223c20e4c7750f81013e02784eb0b2e072435786cd097a13e407980eb111635745bb837b17951b36366804f0b2e072429a8f228d9b013c2cb81c90a6a1b343138835106e16a46c546cd9e36189a357c04f0b2e0724769459b811a11821ebc6f7121a338c46c857111450cfe3cd890d0d5609e4671857104950c1e20a8d7511e1) (ReplayFast.packedGroup 6 0x189c3cc88fb01ba0c9657387f6824f049c41c416b92621d145f384da824f013c01680831066123c0938587019e0fc423c899308b21994655865d17de0dec2f1885d1dea0a447284127906a129c313879b0b0e150c0b581270c220f8c32e86650e8a178c55e856906f606143a6801d0526066e3fb81d50fc9049e31387a11152049c516880682d7150c23188071726205a06ec88b0b0e299406e4127891e11641bd85870e9a116c028862701ba1e6c38186690fee3a2c3f240e180a23a2a06ec58716561df414881cf01c100b6027843701ba00b4093884302d6215a093c02d01ba013c0418543086e30fc0938d97146e385a093cdf10336202c42486270f361e64498890d11f6271c093899f137e021c654419b9be2047c1da8325064e189c3cd87a10f321e9448688a3115223ec5ab86b1024e2edc4e8893d0cde03fc1518219003e21b4112823b0dde1adc69c88bd05020206040819a876b20342d4866b076a3a42093c57f13a605e4327402d9072013c419802d024e037404185430c4e1cbc41a879b12620fc4253873119311cbe23189c0805b25c409380dd010600b442684a70c4e1e6c3d0893111521cc4397866b0cde169c1518a09001601ac0f68bc51aea23ca397c3f1070627a4031847b08bd00b609383f101ba013c04185430cd619bc2d382a30c4e1e6c486872f005a23ce2a18bd88e5f35d42c588f2805b00b44a18bc7153912de0678c98824f03740278083024e212c421881f10ae150c40784b70e7e0d5a25bc543101e129c19282f71262243446a822109ae05ec25b872f0f7d12de33585b5096d28a64e38603196d27ee0f984088f83189c3cc88fb1e3219ba370c6e10ff11e5e57387f48dc325c457341279076013c419883501ba15d440b84a7064a189c3cd87a10f3224c445488fb134a2edc2bf81268aeb020c2a1880680af015c0a840dd81ba20e2160c58b13f503860ae8ac701c1037602780830a8603746f882c1107e365c5148808858303740278df10106150c08f84370582213442988111ce6189c190c79b0f421e643b988a911f6273c4e88c2d034a0eec5d583210d8a1cac37089b5020b02d408242c181ba0b0431344e1851603b40ef8204867f03b467242c1906a15d441b40dd809e20cc06e8a9d0b1615c4247804f0106150c16083f11aea105422c808912862fba160c6270f3624c44038835159a205a06ec7971592033c24782c101ba20ea160c3f11aea105422c837b10ba2fba06ec62709c22b245f1848f0106150c08f879b121a2c1c79684630fee0b0400584cb0f36243441a881701ba07545dc87c1067d2c1e56484e1091e020c5f48b0705830fe422d845900c20b02583c54303de1e6c5f1811f01b91b5e26588b3160e009a06ec931106a201c40b800b094e228c17b80ab134a23542bf80dd0dae1b6c78086bc97d313843cd890d08c60b0a09dc0951d7a04ec1034be3801213246dd4b078b82157a564cac9107527a6264838305d227a456a4ac99592033c0418543160e2f661f88c98960f1384564808308c62b7c23180ed0c4e1e6c4868a131d1a118c1f881cf019e150c5ec84c907060ba445983389593123c0418543062632ac0e7801b15922c1c0054ac98996056c3c28ac8960f0fe422d845900ce0e046c38b0697b3284c070c00b01c2056c0ca4bc993362e662318f2c972f13241c1875697270bdc65e4b718dca1fd259ac6e50fe526160f1802904151386247804f0106150c4c285710b162a7404280630c4e1e6c498890d09c22cd442244e18ae21934327846304da138259ac84d10222084566c2f71a192616027898510652a661bd8c7a930b020c2a18acd091e02140ae8a99091e02140e7801b07e22cac005806b03da261423083810d320f8441585fc959b020c24786270f4222a4566879911f62cac59a8b7516e205946d64b718c2a18442b4856d0b4e115c33682a304d52cd62478b2b166a05946d68b93091a0dec5b84b93812a018c0058b8183da00c259ac48f16562cd4246837b18f615b43088b719cd2118259ac063012e2b0256dcadb06f615b2595c4c9070622cc4a380fc960f0f846fc4adb83be34ec00e4acd862632ac44f883502ba002c26581eb167e3aac2d38d289593042c7554a99899603840f58dee94f3251c0134a658c22113475344b5896a26724fdc28b039e0574076819482d7212c42885a9076a19ac4fd816a947b009c0348a35978a1052504c4cb03d629e24d9c1ed130925ce15484b690d316cc1958500905716fc2e082ab8562009a041c083107104065b788691865020e0278083106502166ba8c608107013c2a3810101061c741f8808508f2161c06786650e9a2fbc5bc824318aa116c4f080050946393469b811d0431021602785470202020c38e82ab105615c42c58a9d125202143e9884d058a1fa2494cd7507e20d0c0218e0c90570aac02785470202020c38e80cf10561f4c426892900061fa43fd80d9045e18a451c879b0f32169c48686f711f619bc15188f3050233640fd4929847218a43cc88fb0cde0a8c3ce8f189057013c2a3810101061c7415580858f9e20ac5c58aeb1e061e6c2d985b510da20ec37b890d1262228c5b786b7050a1f9432880d9010a07ea415c6270f3223ec33782a30f3a20ac3fb48f388c635d4328815d04da254a3cec1df18ee216a155c04f0a8e)) (q (ReplayFast.packedGroup 6 0x102c14e800a88172ad400583f903da185c308806b14862b1a02bc03d005a271c02b83bd9116276202bc02d0b7a18843e0802d007a151c2058663138e033c4af801d0c422f8c2de85f500ae002c36b849b0576307202bc0770cce0fe4030887308be116c24d867d004e015c2b28b1280af2bac5c5879b032e1e8445486f71262152421b8569037e129407f87f71e6e140c28283bd0b720ca43c086d10dd21a7c0ec8057108a20843ec890b0b05015e3fb87030dee243441982730c9e35fc2bf80570fc1198e01e840b138e00b42de8621018e198c397808d012a1d5434440c7899615a42b380c714951cbe016803d0816271c3108be300160fe4331808d012a1d5460e84490e5e2af23aacbe300160fe42de8d530ad21cbe30980308cc7102c5208546881700f44e38547019e00b420586930eaa222c331440b807a271c01685bd08161b94031872f141e00b4540849b093216f433e885b13fb15a4309826a90b7058c013472f8c16183445989470e5d102e01685bd156a28dc507802d146e16f442d801906f62a64529856b0c22184c4fe840a90b700b451b8a810cfa112442d861315792a0601682b3183928de2de860b0c1e159c159839d10b5271e01685bd110e271c3498a15089e1a1c344849b146e11244ec4a379c7a009a50ac0170b7a182c6b2818513b9271e01688870b7a2cfc07c829b138e188422786870d12126c54049c7805a0c4c443829b0b7a2cfc07c8db302ae18846b78929995630740058e9d1561221e016879d8b7a05742b4856b05660cfe30585e7183900f601e83f1067e2a742c5847b008624a473c433f807a033c3ce833f0687005c1a1433f8a86033c1f8802d067e006c1bd84770dca271a19fc3f1003a32642de8b3f07e20cfc0c28881110e15ac005861308a20104018479d807a151c38e879d125200723cec02d007a151c067871d0b7a2cfc3ce8621142a28dc343844f159128561f884250e0a285251bc5f3005a16f459f80cf146e307c60e8ac98936295e2248ef3004d28de2a383f1005a19f460d825f0016010421181e319fa0ae41a88aa9004d1e76159879c942b3be41c1800a930b0adc532403d805a00f41adc5ed06b51f06344875b889e34d21adc5bd0c423404344844f1ab50a2e5298a15003904ee1fb875a807b0a2c3e0801717c600f41d8800503c2038c11d8a66807b00b42de803d0ad222cc14587c1002e2f8c00c813b019e0d6c36b849b1dea116c3068a5686b7003c2a38017005a354c310835a807b0a2c3e0801717c6184430984cb007a002a3e0c28b0276033c01687c114a60074305837b0ef617cc6ab47c1805a04ec2de8b3f0f82182c30884c9146e21cc4c28c1d0936341c01347c18b7a2cfc3e04a378a8e003c01685bd167e04ec067860b0c221324439835b130b2614699435b805a30743448acb0be60d6a4c2c49b1d391f0645985690ace3a7c0c281830706002c1fc89850e5f009c24d845a86e30f94419883506e21fda145c02d05160a34031889c851704ec01686e502ba0a2c43a46e5819e16f4529801d0c160dec3bd8ea90be61a2209dc02d02761a4c3e0413b88c600b451b88210e5e151c313879b121a1b9409d87f4946f118c016872f0a8e189c3cd890d027632f451b82f71d72211251bcb35102104ee0ef8a37012e04ea51bc3130b7a294c246860b0c22132c1bd856b02c628dc15b89fd14cb113c0134a3794a6182c60f8d6d18391cbe189802d0b7a150c3978a41146e22cc2b384490c42295e69a8c1c94830c4c0168a53091a290450ac60b06f6355a397c543062600b43978a151482023404b889c948317cc2a1800f0626033c01685bd14a612343058611099613241bd856b13fa3074565835a946f184c26580f71d7928560ef8ebd062616f4529848d0c160f7c5308e6a93fb19f46c48460938f3be45f748898b2611fc4448660938311f46ca865e91e711f432e424b854e09bc0ea824a8f833544632479787ee0fe46d4473982ca032a02bc1d504f2236406980568dc317f450a856a86e3129c3a281d91262088423886b50e521b8434d851b06e11cc62c48a988e5f03dc05f80bd15b51b8617883fd0e8a076434d45e58cc217b4332457581fe23da016c02d107910060f58268875b06ac2fe4325836a0992190c1d50dd9067e39c8a0082d711e44c88cc50cba24bc52b808b1baa2fba093ca9d0b822b8a041c9310dee10043a2402d805a20e2027c971145d00b641a802d009e020c6f8811f0aea049c21b86270b521e6447d83211505049e016883681bb067c4da402d9072049c0168083009e03740b586e10b0e033c12b89fd0032006c1bd877b192231ec2f2800b0992378212bc88b0892112c397416b864a05ac12b87c082d70c942c380cf02d6199432e8bef0be6178c04986270f3223ec3bd801d030a15a43058613148219ba0b5c5430e620c942c380cf075a189c3cc88fb0f2e161c3a686270f3223ec33585b5129e129c3cd816b10d91cc619282578c4e1e6447d8587019e19ac33785a70546095c43283ad86f60eb42f9865c84af184c2b482570cc9198e6ca8662864b161c44584490896189c3cc88fb064a1cbe148815d1d4e184c13440dd824e00b404180dd0c4e1e6447d866b0b4e19bc151872f0c4e1e6447d832482d7201c3f2819b05ee05aa397ccab113e0ed6504800a81bb) (ReplayFast.packedGroup 6 0x281400544e587e212f42de87b2876300b40b7803d0a6a126c24c848f0a6e13ac2f685e30cfa19d41d8854f09ca189c3d088a909c6152e40381dd044603fc01381151b5e3a0c25289af1069138e313879912c21e6c40386830f4222a443c812f10ee152c41a84e306ae16b42d585db0fc1153e426880110a61f644088027095e065c19382350c621e6c3d0879911522d5c28285ab01fe176c11181dd0fdd1396016803d0a6a0fc4275840b1d0612fc260843510c2002a205c6270f3624341f8840b1e590ec624d8499097a15a42b3855f0706009c0ab8a5307621e520b7c03d0a6a13ac016816f0b2e1a4c42d89d913ba1b94445847d0316063c1f084f90bfa182c30884bf0b963074013838717a905be016816f0c6d0e46357899284e303cc6ba8c9882df00b40b7875a82ff0e74230416f854600f429a853709d600b42f685e302de189c3cd87a10f4a240439288a90d62201c49484e5109a200442988210fb212bc11a8ddb05760ae401383af064e01fc1c8886d0d6e07140a58ca502ea09c40bf44e58be60a8c016803d09d617b42f185351252243c313879b121a1e8445487030cee20dc3fb82a309d60774272826d0c9e257c252861108b60144127854f1e21139615d81dd12be18442728e4f08b517ce151802d121e0ae401e8535005a05bc33b85e30be617b427582bb03ba254c4afc61709f209661fb83f904b1254e25f84e5066e009c75e898307a9243e01e86270f3614dc2758aeb15be118c3fb87e50e060f5c4aa8611168d05be41d803d09d625446ba84630bda05bc56f80f3121e3b720b7c03d09d625442f685e31252266c0b7495193262fbc04f8e5082df17b42318d751e5a1944079826d09f236cc260816e925312f471c85691217311c27c4895856a30d46c8860f1116112c5e243519116167c576433f867e17b454e806306a10cfe0b185cb056a251c19f856a8f8307b431a459b87021f042cd8872818f161c0634887836a35dc2248cc490b71a4c2de8587018e1a1a3e0ca9d116500f601e88388eb718843ad477b80823282205c463193100f6016877b0936126401e887b08151dee016840b0e5f0acc31b403d881600f46f8802d086e1a4c397867d0ef6077c313879d8f3624c44868773106e20ec419899f0a3626fc2b98c9d072609b4043817904c61ad40a487290aaa2fb42ab46e18dc2202231ac44b0c691dee0168693007a20dc41d86270f3624343bd88328f032fbc3c6820901ce35d23bdc5730eab21c43f2472f805a102c2f184538c422252205c02d0816114c24c849b0c42009c15c8c348dcb188445846e1907e0d5c40c468d87ca0c82341c7fb0fe638844d04453805a114c331c621089e18843438c1d0beb172c6ad45db8dee0754115826f0e8a02b460b45838f3624341da454793861d12229c02d0d26102e01e86270f36243441d83b58fee20cc7028cae86e320043f7835b84de08ac0ea8dd286a330143078a6085c70ad41da403d807a0d6c016428b8c423402097c79b121a32bc3cd890d10e21f7202bc3f108b63944212403d80ae04bc0b5840b005a00f402b812f05c6176c24d8499077a16f41a88543004e1b5c07c829b0212002c1b8868305150dc614d85bd0c423b7434443518a8e0f842fe81cd004d0b8e0168371025f015c067803d005a16f434985f308160a6c1a8854705c6126424d867d0dae176c084877b004e0fc4005812f003a00fc20fc435083d04be2fa866302ae04ba171c40b0be6015c1f880cf005a16f41718cab08b61dec2c142e388160d4401e802d0c4e1e84454879b0dee1a4c2f9805707e2033c2de847b1aea11dc59f845305c61b84426884510021fbc253826f045607544f481f700163bd401982bb0d191b8601e840b17911a3660e860f00610b8e0138aa911660b8c19b445380ae35d401681570572114a1a8c02d0d2600f4205829b00ae150c1a8849909361b5c07c85db0212009c38e800b0cc60074341c061007e3712331c1571b65176e24d849914ae35d21a8c0570e3a102c1f880cf005a16f41a88cab08b6160e77a8e5117dd0d46016863700ae35d40168693007a102c14d85430b7a2cfc07c8db302ae17cc12f800b1ab60fc40678aa907020d4423080290845102e02b83f1005a221c6ba8b750bb6042424d840a84af095c24c83e0877b006400d828a84af16f4343868d0c1635644598b5e818f28541de4057805a16f4063825700ae150c1b884990936009c0e685fd0dc20f840ab801905150dc62de8a2a818f095c02b8543007a00b421b86930c4e1e6c3d087990f4624344548961100e031c2c1848f0cc63cb43fb883304e6193c2bf8371102d198e42683571041042626483830211160e2de8c1d0c16183430788b30ace0dec1c1858308b63bd4787840a8b070e0c1bd8451091a02540488031014a102e36b800a818f00b406382bb0dad031e016867d04ae1a4c33b80c7057224a2063c5bd0626031c12f800b1aaa354c1fc837b08a215a400e86131a4d095e01685bd08161a4c2c1868d04ae27622c1c693056a26143068a150d061df2205c03d005a16f420585830d121a343058499093629e22c1c2b5056e26143058950881716f43ce840b0b061b9403189fd02c635bc60e860d16e9160e2de8ab512a6058c6b785bd14122cac60e800b0c1a26ca205c2b5056e19dc33e86d71656))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c3e30e81e5043a340c1114b09843a088c11f811c917f1f9441d881715f220f44198625009e20d4140861d03ca22fc41b8afb149a118c44f800b02ca2b4c1358a0900d23612583c66f0cd60a8c2d38a08917f07942d48573137e22fc3d887ab0292291c47d8a010cda1f3c151826b00d239ba57dc4c919692be6312804f14d318643508695089e35b45344969850220dc5418969137d2306231883708b216a41b288c094f30084034845b08c20e7455a8313091a09a404a8a7909da0e1c004816889db0e0c2764a698d2a1a8471f8af6809f013c41c43ff83ba254c63e416f897a0ffa027c04f02dd2616480890d130a1d12478c67d1b7e009a0b7c16f11e2393453489150fc92bb67268a6912292b8e07f863891e32b5c0b7472f9a0e1cba027c04f1071221e4438c3489c709bc447404f809e138c41a88f10fed2b6e623856891e32b5c25381ef11e2168434b8c8112f123c60f788f11075153e2ff83a50bf1138e027854f10360f943fd848f15ae138c4274ad7893612644d9c027135f186415c87d091e7320400147d18d2a172c344454f8fee26bc2a781ef1076000c370c6971901153e4d7854f0b4220ea2a7c04f135e205c247883b0d2a18640ea826f0fa210c452886450a8208942a786e10e7e1bdc44747d183aa186434a853f0c86089413783e5159a153c3e889b316d5153e13781d515621bd447981ef0cba33142b888ff0a9d2ac61378ab0959b1a5464049e9831617f22d0c6970a6627a45fc85a0935f26bc3fb4ac995ce20f2558c1d5111d26be40b8273135d2ab61f28816935f07541f286ed135d2aa601d8406809f07bc0274a9987ce31a2540c3f1150101ce002807294b7028c52d4a3783d228da4f1c62313c50efe1df8b289503304c20e427187e209c253cc06b17011c1e0ea870680e736340394a6786562c3a1aac1df06a9296e0108dc88b2307bc2c8459b8932166a52bc41b1e75294e0518e9c949712bc6ed479f83aa1e7a093c017024d0b8e2ea82e29487188c79f498f83aa263a12fc25f195529060518d80946f188467e4a2b897634f250ac61f1a8528162658ad68abf13042af49fd879e0cd22a2c61d0a891d6e0128d4687170e2c5f5468389762e9a16cc2d9189919c60c98c6a8c5716345a6404f809e1fda125c2a90b6a19c2027c16f13fa013c42d85871072205c3f2819b107a08ac3158d7f0d561294125404f8fee27f440b875b140a284c3f88683009d284e37286211a6a309a502c75b045618ac3cc88fb140a0a9c7014a0582de0e3c0ea8d7f1d1212946f886930b411d6e0b7884b0fda21441f281d5095e1d143de875b1be621623adc6930c421d6c61342578b0a095a4fec16f102e20e441d87e503362fea48cc4bd0b1a13cc48c84f48f870a9c51787c31d1519660788c7c8c6719645518bca82df05bc31986970f66320476649e98d2e296c2cb85a10cba12fc445818f0316297c6f28600938f18041e383e082df18cc348816e93670c8437a49af8dea223a2d0c5a10b2e25aa4c2ca1310ed260e0788ce492bf12f44f6495381d631d2491c3a709e5245e01c87370df2245c49181fa90f30a9c43c46338c6620ea494c61d047a10c432348cf81d6233a48cce5f11673bfc623856c8c67246411e81dd0c660824459845a92331fdc48c88f1902e066c13987e511e220f2491c0cd169d026e04c809b014d246634a8af71176172469a490f8c3a071a43cc27303aa21e237ec6fd0fd123ce2318b488dfb202c3e983e5045b08b437e48f1854e21e2459c46106260e746b38d4d0919229e319845a82df1864227816f117521e61148039170e05da271cae715f21ef2104c047040e082449184e28c6707741fc83f718ae18cc533404780520224023487783a6181c453820690c30eac1d186008eaf129c3ab47b38d2e375c4458d9e8eaf075457d45f58312062c105438f8bea00b44b3838f07e215043ab87f68f2b0fc4397475780061cbe30e86a88c6702ec005438f805a17d44b3872f0c6617b42f185410fee000c35486110ad20e3c46e472f805a17d44b385410fee000c016853f0d5f10c449946a9847a12840ee8c7c8beb20d42fa883d106e00b429f85331be2201c2d48eb51ccd1a3630e85a903ba1aa43b487bd139e30b407f82a317651a0e69c87f08cc720342d488128c6f20742d488228beb00b434a86628b43168447945f383ba088a2afc5a301d213e22a7c7d30faa12bc3e5868d0f89152e48c86648a0f03c474744eb8c420ae434744e58c420aec347437d8046001c1be806d08c1138e0c7808b00390e4e1c988f0888f2404673440b8ba62ab219fce5119410af62af8f0f0015086e1c0875682df18842fa868a805b00b441c403d8d2605aa016c03d005a05bc205849909360af410d887a857b0cfc013421b805a0af427585ed0cfa141c10d42bd8b2e0af2205c16f0e5e00b21dec2b700160ec61fc89b2857b1a4c2234257897a22ca0b7c03d0a6a00b40b784990936095c2cb869313b22774445847d03160f8479885fc84af00b40b7803d0a6a126c24c848f0a6e13ac1d8840b0c4e1e644b082bd04ae189c3d088a909c61884699854a84af12f42de8585077a095c72b440b8936126424784e50816009c31082b90a9d102e313879b121a0fc424c8339081632641a1827108c611244a484f90ca22c2430984c104da) (ReplayFast.packedGroup 6 0x27f430f83f10932126c4d384b71aea112406780270a1f0ad43e0800a819f170c2628a411ade24440aa81cb0bda06fc067850f05d112de30f849b093227f4013844f07e229842f684b6947b12ec72c49fd93fa0cca14ec61f098a0a72199c33308a60acc0f285d714792cae1f085fa958f2144421857310ad232e6ba8477089605540e583e1158e099a138c49b0932187c22784bb147e13dc595827101ea35bc46581111b9d27f624d84990c3e009c2ec811b13fa14525abc44f17b1285624c849b14292d36347809f0c4a118416f8ab8966b131419a4b018c321a5458049fd891213144fe4b2f8b8622ea594c2b9183113be68884ef16aa002a227c695089d0c1e1f8830691e3126424d88f095b30b5c7704ad788c6267a273c94309ce15aa09dc13b0e0a002a273c94309ce15ba270c24109c1113e56b8619089d2b5e4d786191ab62b5c3454a659e6e1fea50ac33516552796089823f1ac51a8659482df165517462e8856e8d1b118422c808d06f90eae081861b01fa1a84011849b056e01a44f28a850d220ef40f5826505ca0a341d543bd80d20adc24d802100460ef43cb83f703be116c17283130d191a8607e81030c361a543508a64934f002401383350bb22b621a8c5d900160cbc55c4333856a285214ec5d70666144a07ec10301fa269c26284c709860a7403480a303d90a761a881030a4e269c26184c7098a184c07e84a31c9a002c1e783c507a601ac14e84890f2e0c4c08981d118022b1e33885fa83db008400581ed0f2d282e505866a956b1b8c13449a781fa040c30d852713be269c4c4802701461c2a559c73f0859277e1e783d30a25269e6d78a1c8f2f1e5c135489f836206b428a41b7836606dc28a448d934e208a1d8c15d0b1615a20bfc1eb1be903f6081835101fa184426384c3175e01ac44f817f08c20c4c0128373091905fe035817f113d03f608185270c360ec45a680fc85cb2ad417288cd80322aca1d8c1030a4e186c6d780fd0b8a2ca42898461066639a207ec0fd0206186c29382b1076112362468169012e2b1a0acc15904d105fe0bf89de87632cac49b88cd0a2907262a981c90cd903f61a883b10206149c30d8baf01fa17141e885130666317207ec1030a4e186c07e81eb13122cbc01385bb00d209941d58019012e0b921d5c0a9014903f61a883b10206149c30d8b3500160fdc5b58b5705be03f423085c700c6145424681ad07560e8c2fd4b6b88b2116c0348b2b16bf0b7c0054b3587622cd454e800b00c636bc4824b5786a20c4c08185270c361464289800b0b8e2b0c1fb816900d22d5c55a826696af077c4624b55879a0f244f14b4f804a008c1fb84ef08b12d3608c83d0968f208c40987f10fb608b44234b3593ee30e40134b2f8a2a045c0608cf3004d2cae28c8ac30a252ca61e683c90a250f4628a83d10a31198e331880a96270f241ac4af98a76098a4a5c1ed12952a26544866e958b07440c0818b04c529f60048a3294f3322c534c6fd107d29360f2861d047e270449b821c910b28fc44284f2947f13dc0c884f293ef230403483b1027e002a460c021004623024d6c637103505160e6810f028923262608cf6864b0c9413448898c0217dc0d881d08f67193c398c8370ae620ca397c1eb165d138e3fb881709c61f92346c16904cd18962308d1508b5170674d89d08a77064c150412b91122322081c625009e29a408187b3025614ec312804f03be20d411e8833107a20dc41d868d03b6123c3de8a828b7f20cc41b8573107504ae312804f020604ac0ef84cb02ca17046ef85bf004e01a4134873118ed04ae08189ad0c16184435489ad02061324308860b0c4a013c005812b055e1cba095c9f11b0e077c013829d070204ac6fb86710ad6094c48a412b93e2009c0358611070211841e28d870a8227dc563855b0bf604ac46e49f780d6077c51f49f1856224524b1c3e512c517062e081631bbd26b6312804f0206077c30e8b8515f6002a48bc5330d2a243a1dec49b077922fe2cc8a7c8a7714ec0814659802e03cc46845a198ee007403183548a7714cc312804f03be08f430e89530c8e10c432c8c790b320c3452f44ed8a7609046394457897a163456284f9019e13d2081c835117e189402781030b4e168422b883d0c321a8434a88bb089e35b222bc5a70a6616a45aa88370b0a095c27a89470ace15a4013818300d213b46f083f903da29e47848a9e8207040c3df87b1102e22fc3f28625009e115c534883c88af1894027866b0cda2e8c24782a3055221b430e81e50b4220ec1d8899d10e232ec23183970ae21adc0b8857b13e220dc00586cb18f6115c09f4797978a05a2081c7e515f21e5c40b88bf107a1f3c29985a1044e20ec140876b0df21cdc1f28a670072269c48b81fb08de11c425280d50d6e140c081886c8f2f1894027876b0f2e12944d649e589360adc34549ad935a27023cbc23f0f2e28724e0c61d03ca279248dc61d123525a64fb8b849193270432e42e385c607b40358c0491830e0c07e42e38baa058c17184c9070615ba45fc625009e22fc1a8c69706a2319a45fc7e510762be441e88bf102e20cc01280230c4a013c41a82810c3a07945268463053a23244b488370ae626fc3d88a4714021f3c247823f0f2e2302464c3810b7e2bec464800a917f2be4312804f117e128c72680a10146)) (q (ReplayFast.packedGroup 6 0x20b42b484f50bf606ac6234057889e097c10a804b10b6215c2de83b10ffe033c1c783f11086015c011870908a2118c23d8d7508ee1fb47688a9d07c21ec42fd86f9039e1e2c3eb4057889e097c10a804b10b6215c2de83b10ffe033c1c783f100ae118c23d8d7508ee2a7415e83810b36084c2b5860b0fda052460f82a30e0d0af619f802680af085402583b100ad097e0258215019e113c2de802d083e114412f84bd0b0a095c0b786591542226415e841488a30fc4011870908f635d423b8a9d167e0f842fd818103160624440865284bf107c1d882150b7a012c02b847b1aea2a7412f8213967e0fc401283810d1a002c2b58ad10082311c109441f842a16f4067844f005a0ec42e8804b07e2114401185db0d1e182c384847b1aea11dc54e83e1083e15a2384ccab08b2116c1bd805d153a3bd22edc2150b7a033c227802d0762174415d84508ba312f42c28257105a13d42b485fb188e07343a8445188a208541d883f10c4e1e6c486825f173221ca12fc3b1019e113c01682150096015c23d8d75153a009c10a85bd0096097c347860b1d3d015e1f88cab1dc2015a12fc3f104be06bc770895108f611dc54e8b2a88a3113c10a804b10b60ec4067802d0b7a213440883270c4e1e8445485d10042114425e858515b613d2228c2150096216c067884d108a24f422880ff042a012c2de83f108c210541c1858b167e28dc005445187620854025885b0b7a0fc404f805d0d1e2a74384860b0ace11441b845d1889e0854025885b019e213431387a111521e6c37b83b1100200b42de85d1108a12f42c28257105a13d42b480271b6e1d422e8c85b10220c9c2a48667145a24f407f81a70ba2009c1d787890b7117463f789ab019a2a1c0e685d08763085402585bd010a225c1d843a581e62cda19cca2d106501160228bee825f181c126404b889e20e424c849b0c4e009c3bd879b121a0fc410a84990936113c067803d00960e943bc812f0b7a00b42ed879106721fca3bdc48f0f3225843d088a9074a012c19389a10c0618840ee82b9111a14123bcc811004e0c9c31387a10c42257c0ee82b91152211411180ff12790e96313803d019e213410a844f093216f401685db0f221fec24d812f00960fc43cd890d067332bc2b886d70016010473c412f819e085422784990b7a00b42ed804b09920e0c0848d6f0ade0e940d585ff0cea335a025c77b05d6085424c85bd019e113c01685db007a0ce424d848f0f221de441a804b004e201c31387a10f3204bc45489610ae21b5c00583271342180c2828621057207a4446404b902220043f7832712ea08ac13781d500951de608487790ae21f04313879b025e24c468688448f831fa4426812f12e91e4624d849906351dee10a84990b7a033c227802d17b2176e23d8d7508ee112454e83e109df15ac20fc1810bf50c6e1718026842b113c10a883884e335d410bc2b3083d085613880cf042a13bc1c7831b0bb6266c10b4679839e03b40a342179aea118c10b86510cb203cc26084bf04da194e746800a8bb70c6c23c883a84e30c6c23c84ef019e118c56f884d1022214c3f78801095e25d4193879b0f4222a44ac85050b5a09c2277c31b1aea0acc27745d180220502277c215083f07942298bc50b9617246e3431b883e0c6a25bc4b70c960afa199c333168625d220fc0cf089e00b41f8821508b611640318b5707e2250c74b8d5f129203a626080e909e90cfe0e58b2a842b126410a847707c235d4231803d089e033c24d802d083e009c407885110ae212c2e581cb067e0c9c257854f0bf61ffc139867d0ae2061c32981bf10d61ec220fc0cf089e00b424c821508ee0f846ba847b08c600f46b785cb03960cfc2fd894916f50cfe24c85cb056a232a10ac2150637113c1f889fd19310c1631388af1a1909c62d585da842b18841f88b57164e37546488215061223240054215819e0fc410a81df0c2e35bc16e84cd018a0ad4111421580c6033c227802d007a126c24c81e510f6009c33c827107c2085400e4271860a23340af800a842b072c2a785fb0cfa14ec18d41ad839e051c0c885fa82bf07ac013815f1c82098a033c0670c49033e0d684c3019e0fc410a8a8504be166c19a8c45057624da10ac1ad0b9a130c067861f089e126424d8d6f0f2206d420f8a14836b173426181b507060cd46228937036630dc2f68568836b130c2e88abd036a30da0d6c61f07e206b43e082710976185c30f85c30d1e085428a42718f8206b430f83f104e22b6477085c3157109c62e1827108f2118c22787c1035a033c30f83f10d1e2d3419f8b750ef60ae4277802696eb320c5b5ca4115d6241a19fc3f1035a1f045a68b35067d2d3630f802316992cd630f868f0572044c01383c909110cfe0d6861f0d1e033c22783f108c2027c19f47c18a3e1f02138c3f1035a11644a1844f193106b60d6851f04e106b601e844f019e2a0424d84990b861f04013844f0c3e033c20f8335091206b45ec831518a20e842fd441f87e213143508ab91df20b5c20f47c1807a113c06787c11503118c530cb151ca9290637b890d042e269e72488448f83113c06787c08fbb32bc3fc87c7058a1f72088c61f0bb2044428a8b35091109c630f84990936269c25d8271061228524feca571cf11f0621a8a80896f2434381887106673a2c40040cf8666) (ReplayFast.packedGroup 6 0x15ec2bc813b83ae21f2093c807134220d2073c839007a022424786270f32258402540898112147c2e5861f01cd0446359862c80d7172c15a806b1296249c0d58c7707be17ec338839f192103a62c186268113022407440f9903e207440c8e7d104103a630f80e902a626241a8811b05723c92074c03d0c3e126407480f902220ae461a8c8317161e6c3cc83e5121a0ed412b825e822f1fcc68984a9173d044640f87f510321f8445687ca81f3187c15a81e5183103a6295811081cf12ec68f40898c3e0774594406d89520c82025c835102e0d5c403404593b6205a01ec0450b7a00f42728045089e012c0a9806d011216f46ba847b153a009c1ee838109dd033e30f84c312f502261f88045007a16f43848ea100db00f402280418b7a13aa01ecd6f008a01b4022828b07e200f4025844f008a054c38e85bd0cea128404483010016078c02084211e2a2a7400e81cb15c102261f884a105c6012c212870502763be41a8833e807b01146b7803d00db35d42248126807b0114145849b009601140448301014e00f4036829b0cea0fc406780e90d19033e227804b008a1c7454e801d1d3e184c0674089808a02246ba8449024e35ba044cd6f01120a2c02240899ade19f401e806d0536126c02580450e3a16f404480e7153a007436b81571d3e065425e877901f103a60308b6c81cf011403683f1084a3be401f83830d1902261f885f103961b5c084801d001600fc212406d8936126418d804480cf001c033404581120114227804b02a60fc40748d7500da0c3c180841b0c42077474187070bea039c2e185c9099a34d444d40e78c42012c1f884eb0d1e17ec5cd83dd004d01b60748d7508f60224227804b02a601b44a4810e80db045c025808901d235d4022844f02a60fc43108e8300da170c2e585c9004e0aec34585e9194e0d641ae84171d86003a036c1dd0c42012c275868f0576009c0368969008235e40df820f0f0101b623d83f106fa0f746ba8d1100da002c2e8816d01ce0d7420b8e8f001d045e0748d75008a085a074c089008a113c025815307e2116422d80e9061e2964011811714ae05543108a031d0a312c0ee8e83017e082a0aaca5707e2012c22c8a5907922fdc187861f13c636e46bc8e0f03ba083c3c6411787e2011422c859b01d30fc4044804b008a116c22c844f02a61c141a180e90b86172c2e48dc712a2045c6b98884822f18840ee8e8304460b9c06284cc81d3011408b89511435022602580e906020c3c022803d089e0fc40aa81870b862fdc2e585c908b2118c013808900ce2e6c00586210f0a08560858222830f055402580e9061e113c01e8a8101d2055452b803d00960c0418782eb089e01140a983f108b2116c52c8051004600941ee86210f0a383c151818710720854313879b0f4a2c5449886b104ce005c2d280610bf6002c0e081d10216087c11284b70fd6146c3f34267861e3b0210ac30f037e10845758b8b0f361e9458a890d0d621f742b8864b18562b820c3c33310ad0556074804507e2045c5fb827108b1045e022845281d30554022844f0096054c1f8811708f635d40c3894901d228fc27d84bf0312002c03385c907ba17ea033c067004d061e0c3811708c6113c01e8a60837f044c6bc4187808a09c408b416d87ba2c4a0aac0450283172c275408996d6022208bc045072102265638140808b113c0258153008a126424d8027022e172c593808902aa0c2c6ea8c911e82018400e81cb0e362b820aacd750396012c18785cb0c420ae44b4811b091206fc1a381870bf5054e294802c82831fb43ff8843109623fc3eb4117808a0fc404481e30e0a010477e4115823625da044c49909360114013844f0c4207a40674045893612640138089008a35ba087c0f309f5011602283430096043c6b989490e75043e022844f007a043c23181150c42077415c821d044a2c5455b4115856a1142087c04517de0fc40878ef91d06015c173800a821f0ad40ef8621043a088c0ff81b304c5011624d8499004e0114044c04b0602002c02bc621057204540f38222808b35bc24c804b07e2011429a8d7309ee22fc51f8d7517de2de462a845f070e002407a84991aea0fc45f78b7908be0e1c004805702da172c15c877880af2de444e404587e2012c022844900ae113c0168d75007a022441c81cb08c6172c5b586210572043c3bc8a8d02a6061c15e8141001617ec309834f05d1015e5d78056811301146ba81cb0892112c2e5804b089e0fc415a81550c6a107c133861307620ba4338802d0bf60d346e04057842a25dc08b800a808b126401e804b089e0fc4022805717de005c0198c550112117c1c3800905ce22740b6835b0fda1ffc42b8ac704521e7a1adc5cb06e20d6c31082b90c2e074c3bc8aeb17161e6c4868a410fba192c2b98b630fcd1de60e68eda8e37064c0c88e8c8d1b1a3400547078ce235c2346c6211705194e01183811a21039629e80e486670ccc3f745db8a4612ec51f45d187920b7c312459b97ee114a1adc7eb06b61ff2287cbbb0e360e2a0afcc7702bd11460ef8634883f112c6ba89b70a1d0ec65d78214867f0b7c56542bd8572370a12fc80106421fba12bc8530952211210ac32f05d1084e2528ce11be1033e15c821d1b86090a02bc01906160112025c2150b7a033c02583b1071e015c25e858504ae))) (q (q (ReplayFast.packedGroup 6 0x5da1b8c66d162e300a0e0c1c10eb10d6e2cb89d886b3077463942e385c609d441742098a9e08240c64357953219aa1a8c2a315c50cfe3078a6e86770edc1b742e9847a06e2104c3e1003607420f4c017091506e629381e3067e2c040dc82e906760d5c247861b107a20ec16187f70f621eac39b88fb15ca01140198a2f0b4e07744dc8209040e063c6b38db508ba1e340f4800506a10d5e19d82e916020eac572433b83c606e41748b3b16020cfc218883b107a077468d87f706760d5c3d88737008a00cc6dc878c86af078c41985270c360cfc326899f0ae220dc61c84c30b7627c44bd433b8232358a174c34f1676149c0dc8b01067e078c19d8ae5107a20ec41283eb1a361fdc174873f0e82243438c87bf0ca21104614826d00a20a8c49342e987d607743c7861b085a0c7448a875f0562002c3c684c507e61a8420c82e88677078c19d84c503ba0d5a19dc3f10f1e0cec005435787e223121a8c5150a2604645af433f847a078c19f834f0f1e2ebc0ee8d630232002c1f988c4869f07744f2433f847a06e413883ab16022bb4231823d03ba06e413883ab0412229a19dc1e11be90cce0ef869718ce0a3c32f892f1d7a023455a431b96e60b96016832a85c7204417b884483c7078c293823d12a5078e25d85270c36078c003831b129a0b8c62f843085c70b8c0f185dd05c90cae1f28a7e86370b8c0f184bb0a4e1964341830907e6007427987bb008618f42128671149d0b8e293890e83c7149c48782e3063a12ec30d800b03c6185c1fc869515ca0f8c48a82a3107a25943374313804a0742172c5bb0976149c2798bf70c360b944a642e38c3600f42e284bb0a4e146456185c30b4e2c8c41e82e3047a243c08c81b90bba13cc5fb82e505d620ec4f889151cce1efc39b8313102e27ac2318b671a150c4e20684191d950b9650c830308610b8e30d894c857b2f14682826482b307ac0ac429d81e6007214dc42306c618441fa85e918be2f3a145c0cd03f509c6685883a84cf19c46d241098212215210dc3df043617141d485fa84bf129c4e94259893e00b4251421b86620f641ae41f1926232740698517121a12a44cf89bf072607c414487450d720fbc59c421787e60fd400541c18a7210bc6b441b1839613cc01281b1038217da0e5c4f3078e18040e0c353105906e630d89ba836b077c1038c790086352a0d0c9910bba19920b3c2290502119c5a44155897a163c27c80f301d635741ce801c82a7053c2ab41418b161e9c2fc412b81e613d2087c5251785043631082b30d15039e31085f280d7172c0734061869a1222016c44f0059013e0348624807b12ec28f8512805b00b401e806b021a0184027861f0b9a1a1c0aa812a80c304340358141005a043c09585d30702054c60f80610c2236c4205857102ce18b43cd890d1076065665787f682cf089462b40618702174c01e865310e611841898061153a35520aac3810986231c10d8abd169614520a9c3810c16183410d856f0ca600140b3412b805a050403586211ab616f4347410f80d600b442d410d80d60504016810d0c420acc60f89f7004d04360358141005a043415981e5183e2a6c432802711160dec034845c821b1834307812b0efa19dc54d40e982ba15aa035c8390c4e054c1f281b9036a00b4074838f032a1e6c3d0806b121a22a40ee8835076a043c2148463106e1fdc5c784af195e0554086832905d612c42a686c8821f24341f28621028200b441b8b8f095e009c15d81550d1e0ca42d3888d0a11043608686111ae6116c22c806106e62524087801c821b3a0c12c84f681d306d43108141005a06e40e585c30d1e0a8c15d8027053a03a423188370fee04343e78273046a18b43d687a50ae215cc3588833057e12ec6cc81c114e6144a074c5c30c4203a40b6815f023236bc4f981a11e5907a6263878c8397189c3cd890d0a3e0ed20dcc19510750436310868f0576043459a8e60836b188401e8195028200b422982b303ca169c34585e30b86172401383bd00d206d4004826b05ca0a3419d80bd018203244688ceb086637c4112823b0c5a003c3d08cff11523c420dac069056e09920cbc8b11ab506560168a12830f060c0b4416d8226373a086c4c7021a0f420afc4bb1a7d05060168140822b2344077801c821312a44fa40c789761472016c49b0932009c01e8115005a0b8c027885f007a123c01682e3022a013c0638153106a1fdc3cd87a10d662434454832b0652015c15c862105c615240cb866710760b0c65784630ae2042400581e9043a0af4111822501fe301c25285031afe16e40ec86a30f05054e01e8816818f00b4063815282af066c2714115805a175424d84990c3e130c08a811b036a14520a9c5d50d26221a044ccaf0fe900b624c803d0b9600b408186190fa21a5429381b9035e24d4244854f069a2602016c089007a00b4027848f02a6205c313879b0d6620d441b8329121a0f94257874502ab1fdc41d82c3195e076465d846f0cfd01ae3cc8835106e12bc03541538b961a4c073c62117ad01ae3f283210fed00b641c889501ce0224016843702a601ac31382b503be37c43ce406b80d6126c24c8d73117e19640af85a082a7126c24c8153171618b411288f110f5054e01e848f0112225440b879b0f322584585890d07ca20d441b87e510760ca44388b8f0eea) (ReplayFast.packedGroup 6 0x36437d86ff03aa1ab4304812519de12b403c81c3020d042609c80310a82149c0cf812101221a5c30e8161021226cc1d786e5091e26843a187150e4a22a44198327094e24f40cb87c5001a271457e419783aa1bca084c1090576169c2de8c271be215320b0c0310a820244001414d864e28ec4d0412180c2067c018853f0a4e150409c8697100a36740a640918d2e3672030c1210c3200c434b806b00c2065c60e40618d2e01840b083fb033e00c429f85270a8204e4247843112660242030c161024218641fd80310a7e149c2a081390d2e0ccc030810d0566123c34485a714f1018603080310a4e04e434b84a51be233142c385bd163a159a0b0c0310a7e201a090c0310a7e201c1fd81210d2e24cc018853f086104861fd819f00c200c429f8541027205840908b4682c3209c3e6822d0fc50486018852700c214fc2a081390d2e04846338ae508c620cc39986fc824300c4293819f0a7e150409c8493012329a41fd89a10e7e1bdc04887e70ff2075411482fe812326843a188a90e4a1cfc498832705ee129c0b0893d068223540908090833f01840b5c3eb104905862538d8e829b20243ef87f30f921d5c405409590321fd43e5881b0eae1f82030c0310a4e1a5c0b5810280931a5c266899080631a5c0188c671b3e1b8402486671d99012637086970062367c30e864300920254030822518ce167c2c385710272053403581d1048237c41e387f70fca1f3c47f8834829b1fc44238855100612a4195409580c21a5c30e8b1081231f1c0ea87c480c31a5c30e86410c861b8402480310cc209b46cf8c670b0e15c409c816b085e024478f806081231b8434b80310c3a190c0248641085e08942c38571027220cc04887cf1b3e1f94330826d18ce03643fb899514a902462528df10952215403585c3144a277c10440618cce2b9433782250f7e1ef438187e510661be45238bbf1a26034c06d816103aa0934403840b05ea0bbc02940318092167c34b80610bc200c430c8689035e32040e840318d2e320404880490b3e01844978095011a186c0e8889f0c22184c262803080c31a5c30e8643047e0182084c68901461a1a030c61d038e1a5c321813900920184084819f039626cc2cf8a6d0cce0c6c2c38df1044a24bc046888b0ce2118c2b8889d0576309c344848f0b4e177c106814d078f1f9c19587f8829b1fdc007831b06561fac3f1814d14421d7418e89a3157d0cae0ea83f8841b37c441488490ff629940a686f483971a5c30e86410092167c5368430833f2aac458410980c2024630e80490b0e04e46f881c70b3e29b444584630ae21f940488833065620d43e78ae514021d743b389610dda26c4064c1d7185d02463f887db108e213c0cf848c80c3042430380490b0e167c4458671125e023430e86970c8603240e381390c8202540488a6d0b3a10c41208ae5093a0d4c10684310546083c03085a70bbe19cc3df8741039610b21a9c80303aa1fc2084c0490b0e167c338892f011a187434b86430192071c3208095012229b444581390b3a10c4084824180d6170c512897d004e028c344410988620cac572849d12f20424106c241069a08342ff424197ba08345678ab90c2200c60188bac841b029422741098546083c03085a70bbe04240e5c31d18da324c28c410991ca0422030c0610bfd03260f28265056209a4600820f089e032428a41c78d2e071a033c241040d012630e80490d2e197432f80970c8619040e5801d031618044e3842f069a168c0818519041a185c3af8dae80931a5c32e865f012e182c3088641039600745e5818b0c0217e41e389c7085e01241a685a302062c8c22785c7175e2dfc03341cb8d2e025c00d84810746222420086c1053104e634b85330b2e072c1a9860b0c86197432f8097031600741d383a314be04e444443538b2e14cc34b840c8397165c29986970c02072c2cb85330d2e180430586410cba197c4308097138e00741a9818f14bd072e4c5896a8363072c0d884f48ba314d445f44b389661d1405b85048b97130c64345c58012130446745a38cba2c6432f41b1836206240e845a18976289a2cdc1d10bf50d560238c1082ab0d542c68c6511d2235c04b81548257168c095458f868e378a2a7c3d304b115362478a2287ff08f41ff451d897a1614586451b83ca29c411144b98012131c25c45098a7e191a1e8c3d10a3212e473b8a7c89ef1edc32644ef83be09a2275c6110ad20f342b644e5850226a2271c2af181513366ca86970902319a25bcdb90205128e4718cc088030eac370848487ef11ec081403f807e002a1fac3f7120906460b2840081cb0fd41f9800b0c220c3c07240f7832203da24dc5250935127e30a8c52893712ec6394427886a109a24cc5bb098616242fd83990acd017602e845e88bb119c41144518c46044c2958448889f171c2e2802688970cc4567444989862ea220fc4c315a906fe15c82bb037e009a20cc493154d104633581a90cdd103632e84f3074e25aa1fcc31b0dda1bd417fc1ef04de07d41fc8ab105fd102e5c687cc87f3223c40c43d994da10446cd43c9847a081a1aac1df051e197c33088e91226168c0468ebd01d60d521dec4b905c214621d8c2950cbd0ea623785790c990e7e06983ef0e890e463a783970d6a11cc0bd89a886fb0fac2498445085a0b441b743738456)) (q (ReplayFast.packedGroup 6 0xf5e078823b07ae31e21c3c59909f5064e0438b38809f0e1c02783f111820e0c264892b1aea0574753819312050e1e027800900d200840f282b10f2d028e398864c80bb216442388f7109d013e034804f082a07941588bc4809f013c0f283f1014618d402e892a809f0fc40f28023009e028c31a892b070e0064034826b03da03046ea8a9f084a33a40ff821889a7215c4df884280bb01a41328bc506f604fc02e801c8973232466f81ec88af12fc2608ed6887b15ec2bc86b486af1a9c3964221951e206a04fca670926119c3378a8308221a9c396809f12c62c2c2f0873f05e20d5a04fc4a70926119c194822106de13dc21f857f0e2e1ed44b94075813e01d21ebc59915450ef607888d709f50de65ae80ef14d906be2948981035e244202dc16502ba019402d837900390e7e2378aee86e318441de4345852a10941888bcb13910d06005801c85bf05cc48342d38a4612e42ef85dd0f510b3e0468ec88557130c2c28370825718ac167812b0b1a13cc45982ab0736397c536874c859f115c36641ab8c4614520a0c5690bf205040d581d084f309e4236846b0d7909e6328864d050a15f435e42779d620b7c2ee82d70a1905ce0598172846312f476a40b3805a209401681b1121a09e4328883904ee20cc3248271046209e4486865108da338c1cb87030dee075446c817b0d7a1ae437583410e8a129416780b307ae0bac18788070c5e1e84392834502a200341698052868b1c0c578855106890d0621e83ef015e263a169c2d3068109de016827710490d16029825084ef06c4486827919c619445dc8397107211b435c86f704f2075411589ab18b20e7a0d8c1730362243467187310e0615c413b42cf82f61b6416742778c321a5413b41218242243432484d284ef259c2de86890546028c1a2825902920f2c2b5417382e620f20d8c1b1024305cc09041b182e620f430e85470dee243413c81d50a661a545668643044a2364066851d104a1f3c41b827707d606c42b8865508d62bc45ac41b1836212943a245478a6605cc528883c86b30c9c1ac44d384e228420b9c90d10e226741cb8703054e255403e81d502e61bdc1a286bd0db61ad411488d9015e16442a382cf89a62e72166c2cd059d192e2368a0c8c370c0436f842283c708fc0f182fd020508e611c87da8c1f010c4894609895a18060ec86ec8bff1a9435c86d5181a1a8a02ecdaf012e024c02e83831d9117d600484cb070916762bc859c831f063c049801c8b6b26c42da82a9191d08862be876104410c36623802505b10af61d58ecc855712f4315858d116613cc16c830d0606009462383848537079414d836316f20f7415e820d05550f2601983c88bd3187450e81e51576085c0b2838509d617a22f9c79502050e162b4856d079a0e122f4c8cd0bcf2b4c13145df8c36177c51545e1961633d439f45df885e372c1878217017625fa2eac4c5098e3bba0edc23d03b5174e30e81e515f60fc430e8a1d17063abc734820d08be27840138a530bcd0dc62dd8568850f0a1c5908bbc844f089c0e182a90b620dc22afc69d17222e922a5cb79057906de0db8d230bf50f260ee83c8852f0a5c14aca6d052a157a14bc4010a96244c0218297084a13c44e4454b8baa174c2a582678982099a2eac401084a174e188874c8abf29b4079855f1391173618484f88abf29b407984831226106c27c855f04cd171e01787108a5f14bc49d43518986287410b8c7b16aa2b4c38541db83ba076c3b487bd139e0d44616448d801a1da424641a78a0a069c28045a381422c3a2cec57b15062ec44e841078a56041a2a6c6230c262f6a284c623023629ec3dc44e58c5e23f462744e3874e0c52266c94f0b663022120c4c3048112862508eee897310bc57f44b7817603d2246ca4b01a5107e01c807886b32a0c3df876b0e7a24b217ec3590a0e254c133c4bf1ddd067e0cf826718c9034e19387230e7e238417e408381a6020c5da440d87ce102e02a844088032b74075821687fb18b43cd890d08de1ddc39a43a999760ea435a8973172219b21fcc8a31e910f1e1178b2d09b637b458d817d18b1020e30186070105016602c8ec8877f142c1a7c1190667085c30b432b967a0efa17fc22909c9033e2e680ce83db01940f642f78b76107a037c5cd13f1017e43187848017017c005405980b2002a032c065001500be017800a805700ac00540298052002a003c00700dd0016002806e80eb001403a42f58fb223b440842f387ce11941798a3080830094010825900810a2e3d78abb001509063118b851706002a116c027041b0794271420387ca24820fac66509f609b414541cb8c0619341fe84d6838f182c309821f018a31f20cfc661090629d20cbc94503e906261f88d75083a10846ea830b10b905862178508828720d409ccb511079042678887e503e21da207ec34f01fa03ee084842f002214bc30d80fa824b113c24440fb847e044c0a1898d0972062407d40fd806212dc01680fd106620ec1da87b1106e12a440b83e503361bc2090c02d1079042611f8bfe820f044c24440958126063c101829881230acc57b40799a162502030c61513c9012611482330f8900c603080310092205a018c7f700c2067c018853f0a4e150409c869700f21abc04a4079824202440cf80310a4e150409c8109107e1f4c79b87e9001a) (ReplayFast.packedGroup 6 0x181c0eb8441087e282c03d83b903b5097e0ee85ca849b0c5c372422d9b263642107c2b7056a009c2e48587045a22c41e5820f0ad508b62c3860b0ad2083e129865e8413333c52d41f5944a170c4888107079e34d20dbc4bb055616ec0db40f58982184c3a880f508ae07a20f1c425006607d20f0cca502ea097a0edc99d0f561c4c20881c30d8a1b441f7840a8243152c21081210845059e0778b5c82430e9c245808d114104260f2804f07e218743978d870ba62aec1fb81091ae9040e24a869c8153124c25387670e260fb44d88869087e0ca41ab409f8ad2348c2fe40918d2a244203cc07b00a90116022883d0d2a0fec0548103104a01e429f861d0c8608f404887e50336059a022c667015220d4022813907f6040c6858825155a021468d841f0fee1f940ef823d0242027c6148b0710660a8c25e858509da301c31c41218f7e1ef43a0898509fe2c2a022c0a907f6040c1fd8d0b104a021420f8a0b189e1f9413687bf0e6e0f2402240a9824220941fd82e9015104861fd8085005a0eac41e82e90fee1f940908af280f30fec0ed87e51156078441e8079075621e43fb407987f601e441241e187f600b420f882483b7076c29983fb1251076e40383fb10660ba408188351a16021439940a9883e1f92047c08f0151052e3b886ed0aa615540ec836b06ce052c43e406580ca09920eac2f908ca27aa0e1c41110d9042654e815d021106f630e842f17a506c618485de835b10bc2a2800f06bd06261598a0882ff170c597859b0411055e01082b70f2d05160f08cb281fb166449140d38c26070a042c061001a1a545724061805a20f404287f700c203f441b80d3005a17cc00140fd80c200b441e80850fee0a9c139861d091e03f41c78835185a1ef44868173137e1f941ff883281fb0184016883d010a1fdc069c2e919110186016883d010a1fdc153800d0c3a1504069810300c2114408980fd02ae351413b851881a708fc0068649005a150441e80850fee0a9c139861d091e0fc42a28011028a034c5c1817f0c2612f42648ee103121f9433c83431dde0a7c62141898a8200443fb802d107a07bc0d883070f7a162c0e7866d028e169c62381ad1a4a15aa0bfc61d17061fdc016883d091e185c75881dd07ea0e0c3f2805115a2169c3e140d38a82151400883f1005a20f441b815702fe20d461687bd121a05cc4df80d282ff08fc2a0898d0bd614ba0abc83702ae20d425d80fc82af1504016883d091e16a461687bd02e61d94069c7e503c620ca042c02d107a187424783ab009e0fc4042883703ca28740ab844f01a6270411f8a4d018a08741e682a308c211647038e6908c61eac25f899f1065034e30e800d075602140ab85e3009e113c1f88a1d0f9e003c0e3863d047a1f9406981bc82af0eac1f88a1d0c3a0034042815702fe18ec29381c682ff003430e83ab010a055c3e783f1091e003c0ea863d047a1f940de8189002e186c069817f066239a431240d386be034a0dec7e50f9e06f441b41d58c3a0eac042815707e2287432381d5018a16420eac1e507e2123c0ea899308c2105c1738ec883ab079473484c518f9055e1d583f1143a079441b804f005a20f430e848f0a8208fc2a28a4d0022055c4e08db5043a0314151825504c239a47038457169e1eac56b883282af0fc42308415078206b2042c3f1009e123c0428d870e5e162c0ae8b97021315ac73483810459003630e848f0212003441b896715ca055c3fb83ab0c8210bc2464157801a20dc084848f12ce243c479400d99021f3c2a481090c3a243c0ab8641085e1f9400681bd837a034a0e1c4bf1cd228d20dec02d107a201c1f8861d091e000c3fb81e50c2e232425d84bf106a39a4193841508aa1702069c8330e620b12006c109121e123c572810d1a421fdc4128157190201240d881d50922003452a81970dea1be421d846d0e021ec41268caf054a33c2006c61d0c8210bc40387cf001a1c344128ae5121e012432180d9106606f41518d35041e0afc2e481c302be034c41a41bd891e2bda0abc109121e320424781bd15ca342c0868f2d0f621be40ab41bd805a0af2084c61d091e0ce4293853f0a6604243458687056e17240de4109906a20cc253861d091e2b9441e83ab07f6123441b814303b60422246c04f07e202143978d870b1605745cb81e50ad63b5c69289e88673123c19c8ae50a4e0e3a19cc7f70a4e20d4016882504e6123c4b3853f0a8214cc41b88070f9e20cc4df890d091905664038339106901ce2408a6d08f23654039815887bf1204536847902b617d21b1c54307be0d8a198c33107ba0d822f0c28319a61eb20d7c5290b8606bc0c643d38d2a024612283d30121176618485d88bbf12ec29982d30bb30dc475845a38ea223aa048c0910fed0f4e1598aa507a626bc2d1887a8b3700940108258818f187c01285d9018d16460f3821e8b1b071c30b435f861e0d7c1b183c3194e2f3c5ad42098d2a22ec10483c5031915e630e81df02ca0cca1abc35706dd0de629e848312260de21ecc3d9042d15be01285c90b3507a600d81e88aa3078426386168a8f3bbc21043e18986173c2b741bd8c3a096401381bd15ed0dc6311821702320dc2189c889138e0c4c1f0438786220e1a0b6c5a702d90bf629b823b05f9145629a8b5c8a1b046410f416d8c4605b227bc0e519f5)))) (q (q (q (ReplayFast.packedGroup 6 0x20d405e80110fee018402787cf0c3a20cc25387570fca00c441d808511ba03fc06986950c89034e217814d100d02f600887f700c2013c3e7861d102e011441d86910c86191421885390a5a20cc41a875707de1f92030c061006220ec0228817017a20d402780110fee187441e800302c20a9c40383eb064e20942e085f3106d02f602780110fee06e4580800280c300b40b5404f80221fdc30e80310a8220ec0228085102e08fc321804f0d2a0bf441e87e515ce05cc3de404f906600c441d8045102e021400887f704e6150402788350c3a190c0de8695100e20f419382a715122b9c68d83ff0afa15fc3df87bd16721d04381807d025e2682027cacd00221fdc41e80311076021457387bd02e60ba43f2400d906a201c3f28327005a20941f580110fee00c434a883b001a05cc5594029817a061a008c61d03ca0ff401483f100222aec1208108802300c441d804f00c208f439880110589013e01481e507fa18741f88617009e12fc2608e690f2e166c069404f805200b4018883b07fa079430e83f10c2e12ec0088061047a12fc2608e69107a013c15182af1c0e009c76487ab13c2106c01f84631292194452f826d01e901861fe802903ca18741f886170022018425d81c680c300a4018883b010a07941fe861d07e2185c016883d009e018426384c51cd2039415182af004e27842318b69014503960f28a430f2d0186008802903ca0ff430e83f10b1900460148031107600b441e83fd03ca18742a2823f12360a8c2a0801100c236d470387ab01ca118c6ba84e1039e22f40a3899f01de03a440440e592360a8c1fe85450c3a08fc014802d107a07940278a4d1b6a381c3ae83f10c2e27040628031107601841d784a5086e0fec4f080631cd2095425f82dd0e62339406680e509b203a641f8359108103963318809101a072428784dc8123025c1504029812200a4018883a80cf20dc41a84af1e21012626580e4805303ec02483fd00521cc430e80670f7e1ef43b5890d028605643aa823d02c1019e042883d0cde0a8c0428731107a24543aa87ab11f6050c335402981f6012432483fd03ca187455d8067032e17a42658029119a06b418589430742127419b80e904c6058c30e8b0881d30ac415780e8835b00a41fe80670c92065c2f486110c3a079455d8049035a06c420e812107460e7415882af093a0cdc07441b18c92019c0d68029119a0ff40cb85e90996184430e81e5157603ec024849d066e00440da842516f2152c10682690562009c2b28561036106d61fe801b0c3a079455d83a3073a105c76481b5047e18fc31e8888836b079430e8c7d043a32042a08cc704c217ac2b540e99b0e3972014c3fd00ce19240cb85e90996184430e81e51576012407481ad005200440da8425059e122a0dac3fd0c3a079455d803f003a31f40ae81cf0a820b4c0a3402987fa292430e81e5157608fc31f863d138e0c4c0c581e902ba09a40148424835b0ff430e8161085e14fc6d5829b0c8103a61fe80670c92065c2f486110c3a079455d80fb062a35040b08545085e36ac09082b1055e361c01383dd06c217ec6a480e903a1065e0338571153a1d543d588fb07fa18740f28abb107a0214583866f0666002c151855b04d5019e1fe823d00ce065c2c48c770369019e1fe861d03ca2aec02486110996128435481ad00cd06c61ed83d4835b079448a82551d91065e1fe81e50c3a185c2bc84eb15a6245207dc64907fa079430e80fb0b0a12f42f4833301d6147207dc83d009220941fe80fb106e201c41a808509462a0a07dc533035901261fe81e50c3a012402f85210976279417483d1036220c2024c3fd03ca187429380490892130c1a74049904a20f41a882e90eaa1eac38988fb0f621be452383fd01f601241228085189e1f9441987cf106e03641f585af095216c40cb84dd006a070c222846b05962052162c7e510660b143e7435187fa15c41a8873081230acc04883d287ff106461443fd806220ec022881687ef12540e142dd8c3a00241f9833305ba1b7c212422b84562f921fac6e310e90fbe0ee821f19b631f21a2c425068a0c44278874c87db161425e85690e76159c6928dd0879b132c5e042c9894e08ac0f080db0cd2328c34f82c9127d099e362803980720d5209ec26709d204f21e4c60309aa25b21e0c66504da374a1dcc4bf0b990eae15986210d26309c1048688845b1a4c11643a78d1222d4448420f8b7a1a4c2c389dd041e1a246ca82930c1622d456a438f8d56272c10e438583be1b2a039c48300e50016045800483cf188c0f3850c82af02840ab43678d2624421afc5c308a50d5e10183a905062a521aacbfd08110d0e25d8e590a4a0dc20b3c53d02cd0d060568c8486730d5448e433191860e1202dc16302ba016c01383750eb60d0218bc57d0d6d0c1e25384cd07f10826159862103ca153c050820885cf213c0168828855b18b43cc892107fa220a072c1eb0e71017e31184bb055a039402f861685a72de40c78268857b123c1838ae4855b148c25d830f055a07740f38a32855b188c25d861701cb039429182ad0c2a0af41698242857b358c18785db0a4625fc0898119096e0ad610b89f2855b0c3c10b80eb12fd0a7e10b854684ef007c156422d845a26420fdc4a7127a069c64241db8baa185a0cbc99d0ede0a040cb8b7d03f6) (ReplayFast.packedGroup 6 0x7942f340c18c46347a059c531037d01ce0f58072814f12ec087405b846e016a03ac2d70b1d01c62308824801b00345b0405d801a0172037c00d084d01960068c9880c30034121405b801a214202ac00d0d3100be0068856805b0034407402b801a10d2011c00d0fd9002e006884a800f001c011802f0016003441c802d104a199c41a827100a9002e0038023005e002c00b82c709920fcc02d802d107620cc41288350c4e1e6c48683eb094e26640e9846b08da0024310828b00561f942bf813a80b720ec3138e830f3624344ce87e48017002c0168825000e008c01788350cce005c313879b0f421e644548961107601543f288e1005a20941f5890d0cce1524236846b10662ee42538bb50d721ad4351877f0041002e2de8023000e002c017805b03ba00b4310823b043e087408582b30576085c7778ec900e2081a02ac83b0a9220cc253862707d608dc50b879b0f421e643c98c3b050a0a0c38c88a912c215f435a88e70d9e1ca43bf805500420dbc221405b801a20e40168825106a199c2a486270f361e843cc8931121a1ab4454896100b6238441d846d08d620cc3e784a7046a2dbc13c87870246008619480210961016e41d81dd142e09b402d83cd1dde0fd4105405b8c4e10a43cd4057842e3bbc14f84e3084500be00b802f0046015c41d402f801a002c0178c390b7a0f3403784c30c3e008c016844b12ee14a456780cf065e0acc16c8d4903ca019424c88cd0732030c099828b08660d8a02bc00b0b7a00bc1e684c300c2187c0118007005a2094313879b0f3224344b081e508a62274015848f04da285c138846d08d620cc14583eb100e1f942bf81a3176a21f2017c00b00de16f426185690c3e008c003802d005e2d2c060801b1a922c8c29580170c4e1e6c486805703ba0a2c13882c31075015e37b89a700831fdc05987e4805f002c03784c312ee2e54622400b801615c4011800d107220ec4cd819480172a740178613099613242ad800b0d0900be00b8571004616f4016862103ca0acc0c4802f00560e3c3d8402f804620ea015c64d0eaa0a2c13840238b0e27743498cc50046161c10785bd005a025c14c818b030a09346b284c9130e35da011c5870d26083c2de8dd70cbe31945e583a7073a3552010c1a70b71001e31085bd0b0a00841e68007042e337a003c5bd097a16142b38021041e001c1e6805b02c600b424280230d1e0adc129825d004e029c365837f06ea00ac04c833080470084107802d04e2199c18d8017097a16f42c2856706ca2094247843f12de1d2a010c4bd0b7a16142b3802d000e010462384f905b2008c02b85351cbe0e6c44c851f0042005c0a488250dca029c313879b121a1c0c31087850d1e1c9c15182170826103c41d815b00ea00740178099058609b421d824f0fed015e2c284bd09ea0c340b7402f8c4e1e644b0802d104a0fac0934021897a16f42c28567000e00b41e5859b05b2242a003c5850461001606982b303ca188401680050042088c02b81b30236098c13585c70116001a002c00503ca0acc0698621043a08ec111810b018a04c409b802f14b608240748258818b169454b8af8805f18840f282b3043a08ec1118113044a034c229802f0e621d543d886ab010b18bc00b402f908a02144264017801a20e2002c1e505661884111802d005e005c060800504d6028422985dd0219005e006862101a600bc2d2857103ca0acc10e8225044600b441286670f2e047454b8051002e170c48882630c2e114c2f685f10a7609b42478a5b04b207fc63b800f1ad6086c18d827101f211043a587170e6e1ed432782e2805f18840f282b3044600bc30b80c5023a142c262851103da114c01383c501872b142fd402f801a18840f282b3043a089411180ff01a600b400b811d1be20304061800504d609b405084530b4e00bc428884b09a61ec43b58502805f37c43178e090f41005e0f282b3005a1c2c3cb802f002e05a4131808b01c9005e159870b03ca00b400b80e5800e055c1af40d383ca0acc310822301a6030c43a81b3152e05a400d80170302079415986210446039409b81150c2212fc25c80270b92114c074c3c50bf5034e0f282b30c42088c06980c10366096c3cb40d383ca0acc135808b10762524069862103ca0acc11180e901ca06ec2cd845281d318840f282b304d6088c01684c1017600140508c1d09e90396310811d0b8600f422983cf14b6009a069c00d01162524310826d03ca0acc10e8223005a08ec09b810b025a13ec15082eb01a6085c0b384350241034e01686671a160c6c32887b10e6e101440b400584c6001413540bd85d63352032c1e500c9021600685a710ae188410e8223044a15d2030c56900b6159a027c621141d01162028407006e2ba2018c7eb0f161f52008c02d10490036030823d006220ec0228817010a02f43df80111b4e013c006852702fd00460088ac90fed02f6018883b008a205c00887f704e6018402787cf04661be411e819b0fca1e2c0fb88d9106600cc06685330d8602f425d85d912fd02f641d8045102e013c3e782330df200443fb8061047a1f9446c80cd0f1620cc0cd827303ee00cc36181730f7a02140068ac880c3013c00887f70c3a018405e883d006220ec0018045010a0ba440b883515ce05843df8a45100d02f658080bd01a6070448b800c81a7)) (q (ReplayFast.packedGroup 6 0xdac222400d801608dc006862d0f3223ec0f289e7004a049c007802d1b2a0a4c185842516f233a4050402d824e03940318264804b049c2c38665029a3652006c127001e123c09d806301ca0a446ca830b0579002e012800b107a005c0868217046e18b43cc88fb12c2313c6148a930b4e3cac18e832713c63c62005c83d00de0094016821700e61db408683e318ce00343df87411526268418e800b06e2178c4f1400d821a085c6278c29160e0a8c385800c80df009410b876d021a08dc31687a111521e6447d8b0718520a8c385815880bb069402e4025907a005c0378025046e18b43cc88fb0117039c614406f80de049c012800f0b0e1994535808b053206140c1806480df049c012802b00dd009641e8017004a049c536829108c608dc4778c290546313c334862d0f361c641f5844100a2224a012c00f004a161c3328d950526005c0a68157107a08dc316879911f605346148c4f0546169c0e7802b011e2de436f841d014a250c1d084e705ee058c19b8e5c829b044c0a681c7838e01a46c34025802e20f40e7800f046e18b43cc88fb03b630a41518c4f0b4e1e84454802b16f210740f28265052633a43cb80251cee14240ac41db839e003c0d0c02b16f208a420e419f92e2313a045c093011610944a1814c8307250c646856c82470434049808b01ef08a421240e79e3e20f2007cdcd001d02ee0588f04801f02ec007828f002e02fe0f580be8177003c5e580bb06161204147801703d6043421281ff01ce044c0918eef0156082431687a10d0222a41518f1f1006215417382a504322f3407f81348177003c5e5828f002e07ac01580bb017f18b43cc88fb03b620f205dc481021a01bc0fa842080df04340378420801f37340f580170176003c0ee83d914da18bc3cc88fb0f361c640cf8657024e118c41e83eb0926313c21f85a706ca15ac5ef81830c1607b205dc9d5001d015e5aa83e0801f3734007812708c6005c0f5883d0c5a1e6447d821f03b5003e02b820f01760a5c00b81eb0cc219940d085e50ae217bc2cf81dd0416081c11d80f7199202fc00782eb035607da007c00f084a0d743b6831d13de2a4205dc057041e0a5c00b81eb021a198433280e5084210942b885ed0bba0bac180834903ba082c066822900c604cc05d84891be218bc10089d30f3221047718e2f107d08a60a68b270275083e00b81eb041e049c41e82290c5a1e6447d81da8453005c1078463024e20f40f582238c62087e3cd87990e3223ec10dc3eb1852124c151844100a2249a107c04301c9076e78f8c2881cb24bc33240a7925e2f82037c10d01ce029c20e405783b603940378a6d0b2a0f7c14a81dd0c422aec015805683b703940378549024e118c00b883d100e0fac42f84930f3225846608d1881cb37340378295002e07740ed82eb0836082c06680e483b701bc1ec81db0056108a0edc06f052a0f640f580170c621e84454815903ba188c0ed415982860562072c8371bda20ca037c66501ca01ba104c6230aa1039630780e480df24bc021802b00dd08064238305109d07de4198305106901be037842105b631420fac11301cd07b655d84a1041507ae11b801683d3181c1248440839f00ac2104147823a051a0e6c5570aaa16bc1b641c9822615b20e3c063022a281409b4115822a13242b341bf8986173c0df41c38ace044c00e41c189ae137c25681791e0906fe08e8566837b044c0a341bb80c60532011c2370452008a0dcc3eb10cd06de0028800836b14dc0e685f883171ec43df818a8367180434d40fd8822157a07dc2eb0b4102563328095084902360ef828f17c203ec07e808d02c106c62608a62835b12fc18484f282930e240a4838c827b14dc09e4199821a39620adc05f02b5065e08789f2831725cc616413d81e2256c09e84fa822304b4088415b8976147c1b88e58829305246ca826282370d940a341118242007207dc4ef064a00a2023c28f18fe24740238207041608ec37140f590da1cac25488b9136a0b444e840e7828e3bc40a640a7964e296479c813a81431e5c2cd813a80a71c64029836b087d014e38c874517420764029409988c6196c43b402f8ae21f9401780991a6a0ae404ec1690d2603ec1d881d081330d9c017c007005e24443108d350bae24e41e7803d0b7d00be00387e5005e19ec04c8d350ae218842df803d0786029c28f86590add00be003802f013312ec2df402f8fca001c2b886210022039c07f811b0232170c347802f166616fa017c48f14ee077406680f50a26277c18e8027043a028404e8225040207f430b821705c2056c017833501321cc42e8829c81eb147c294873101e900be01781111041062625781991bb1061e25785ab11e9052e0a5879883030a0c35b417f89e613e429e875082d7181c69841098a3e0422072c40101c905a634981f482c310dc243415b886e12120abc4370939053622f8824828f1164412413b88b6209209bce69104904ce7868824826311dc412412f88f62092096c47f1049018e031882480d301a4412412b889a2092093c4791049048e1bb8824824311f4412411d8702209208ac3831049044e1bd8824821f36bc412410d87e22092085c467081904262c281b681f71a4c12640f98c460efa07ac2f5005d03a629b811481cb0a541a240cf8a6a0f5a02cc78500b1031625e812a8187) (ReplayFast.packedGroup 6 0x1e40c7805904b1006e25e858702aa031429a8abd0226397c3a683a50059006600b883d001e01fc07380611066003c03f87f7010a20d42c3862718921e6c3cc86f70e0623ec5178019046e024c3f240198c4e1e6447d8a2f0b4e04543c28c49091e02cc00c812d0242196c00e801b044a08d410280ed0f9d006e31387a50d621e6c48084a703c235fc0ec804480331d3400c80bf0c22006a022c60708c60112042c5870b76130c22885670006044c12f812b0e9901fe2c381c700fe0484089814d18f6043a03fc20d03ca36540c8826504d2043c158815d004e007408e812d037501e605f813b005b04b400e400f802e20f442f802d01ce247c007402d805a20f201cc3e7120200e2016c02d001e050c0cf402d801e01841f3802d0b2e0024582851f0976168404682eb046e18b43cd89011c4d003e41b8079095e018401688350c0612942cb8623160a168400780cd05d608dc316879b12021bdc20284630cca09b45de87e480f320f4030802d00f201fc11b862d0f3223ec3d088a90fca20d46588d7f03ae3d1203fc02d00f201fc4b88df280ff0184016859717c2118c0968121003a08dc079808f0c5901e63118b050976003c06682370c5a1e6c37b80790fca26ac3fb40798976147c3118e59021e04643af851b035501860048816801f03ac007402d802e00b441e4033926200cc28b89010952020c58f874515d210240f98dec807712a42bb803a80731c642038079174100b642f879911f600b401c8b5280a3080c2db403b81ae136201cc02d13fe00b441988370952169c0048aad10be188c00488170f361e643a288fb12c2074c573866f16161fdc151831d043a041c0238060805b124c0164033937a02aa016c837106612a40048aad092e00b441a81430c4e23e44cc879b0f421e644988773115223ec7148a2f196202dc5d580f5190a1ba457a814e805b20cc2548009102e00cc0168237033635fa016c03301ce1fdc419802d0cda031c3df402d892e002440b85b117221b1411b8085005a1e6c3d289010d6201fa016c74f0952002440b8649010a35fc3d281d90d621a8c01682f117961cd41c484748067125c0048aad106612a440b8649007200ec11b87e5010a35fc3cd879903a6075c480877311f600cc0eb84970b62099a01dcd9f1bae044201cc49700122ab441984a9102e192401c8051046e1f940428d7f0f361e640e981d712021dcc47d80338cda0a8c15481490d761b143a9803306aa0bc401d84750e69014600481df014e1e6447d80510cd900e624b8009155a12a440b85b1172219a43628099046e1f940428d7f0f36075c48080388133026438780c78d56029e4e680c681330a3c0048aad0952205c324802d00ee026405340c79b721f3a04cc62713321e6c480807f044a0262016caad102e1d3c254862713321e6c4988901137a1ad423a857710ee00b426c40bf824206f2059cc65025a04846a7405d84ee06a402e406f8d8a21b438c86f7176a08ac16481fb00de00ca006c187095e0f9c193800d15fa04d2056cae913f6136a055c5170d6902961f384691551028608b87fc812709bc19540258a7a141c0788983012618cc48983bc8037164c012801b0e99025624980fc811f1e6c2238c1080a30a8c023402d844a05d2012c5930385003e08789ec801b0bb41b5831f0d8d002e1b380b31a6a0f740d74009802e0024003800a8013003c005800d0012004411b819b106a06e441b4009804a00343fb800f001212ec00587e5046e18bc3cd86f7135603341dc84f909ea37743c2840f01f2085c33280cb018e368a012c59700110036116800b8012003c2cb802500160c3c39d85150c2202541bc8ecc8017009405f8025001a00242cb800b001e08dc2678127021a19941368a6b0c5a1e6c3d087a5005a1bdc38188a90d62204c4018e5b06a6213c4d5811f0a6e0f04066862b024608a442a801d00a206240c3817104a21b1405780de805b003c005800d004a049c08680090b2e199413682370c5a1e6c3d087990dee1c0c45488fb12c200b457387fb0fe6092c19389a11712068c30185b30a0a02b44374025801a00242cb800b001e08dc012830f0e7614d428a860b0c22184c260862d0f361bdc0f1837900c22abc2d1403383ae1a8a012c025001608dc41e8835100e18bc3cc89611981009600680090b2e003c11b8127021a0094332826d1b2a0c44212803313ae033428a81a0801708dc0048b05019a003400587f711be26aa006c00f0fc9002e0ad8009802e00240078237001a002c0038df1011e0042004c00b000e003400782370c5a1e6c41980a10012131c6ee83e303362c0a050c217001e003400580110d26284c48885c31a6a0f3c2a68213046e023e316879b07d601ce0cd8744801b08b4005c83d001e002c00b876d042e18543068237001a18b4001879911f619bc15182148017005c11b800b0c5a1e6447d808b046e18b43cd800b0f3223ec3818127001e00b4073866e805b123c3f287f702760a9c070400b907a0914005876d002e0036086821701560f8c11b862d0f361e6438c88fb12c224842088a9310da01bc34f400b907a005c006800f046e002c19e862d0f361e6447d802d185101be1688444805b23ec62781a90cd2258438c88330fca0fac5498bb512421b14390802d06962f3441a402d8352091441b8139065a))) (q (q (ReplayFast.packedGroup 6 0xfe1ca828318b5004e1538c28801b24343b9864d0aa6118c08d4003802e000c01a87e5050220f40068009007e1f3c0098629106e28343cd8799044e11b448688fb0abe10f43aa403f80120034001883d02da1392001c0350fca0a0441e8003102e18b425a87ad0f361e6435584710dee05dc15482030d3a0e42001c00d0012043401f8003147a1fda01fc00900be00d41a1862d0f361f940b987f6803310f464d86b480270aac3a88b30801b005c41e800d002600242678817106a1f9401a87cf05022734506879b0f421e642378471121a1bdc45488fb10e232c42ce8c5b01aa0bfa006c017107a047c0098019106a1f9440b8035050218b425a87ad0f361e843cc86ab08de11c44868773115223ec1b98cb1054600340a1883716a612bc492843d07522ec436e83b7125a04142ac400d806a205c3f284b508ce18b43cc89610f361bdc486847108de118c14087ad0012133c2a4802518b604fc1068287021e00345568d7f091e032200cc7e5006a0b7c3fb4013802e20f400c83fb0012133c316879b0f421e6445488fb106a1f9401a87cf1962004c2d483e913a100663f2883d006a015431687a50d621e84454879b0dee00240b987f7009e047c03c81e50a6e12f42c2816f003213d402881b1035a0c4430680ef1b0e007401f805880ab18b43cc88fb0f36002401a890d02e621c43fb857103ca0c3c027873b02ce0af4335866f0b4e0a8c0da8055151601c427b4079906a050c41b88071c52061c14081890681006629b85850d9606c410b40098032005a002c009000901ce00480d280e3002404840558012152a027c00900a9012e2bf8316802724344ce8871072e05cc38c879911f625845d18cb110da1cac3a387490b02004c1be8472805318a451c8c3b0f3610e418c40199066012c41a801907f600a400887e5000e18bc3cd8071094e013a038c1f1106d00a60258835107a1f940048029107501be0988589029900c608e80708053129c03780310c0e00a2037c62f0f3624345dc879911f61e84454830680db18bc3cc88fb0f4222a43cd84a71262243403587a50d62129c2668bb7060e007c14286ef01022832035c57f0c9e05e426c40678c521e6447d87a111521e6c033827d0c95019e486827b060d018e314879911f6040c35a8061850a192a029c6b5132e1b9c0a9404f87d60024027404b80a6012c3f2862f0f36243443880070e61014e004804b0fca0044003825707d618b4027c799064206da025c04b0fca00d4228804e80a317dc6928566809f1cc42b1404b80121f9402a80350ac615c439884c30b7615a42b381410a5234941d6809e808f13f4022c8fb07d6124c6278921082216da01cc0950d6900ce4b088fb07d630a46278323035216da00cc017046e205c419862d0f361bdc48689010fca00d45dc80190c5a1e6c3028607006500666bf8603095a006201ac00910750066255839f003100ce4988901121a020c3a28bb90eea02b2018c28916ca2832014c6270f4222a43cc88fb176e13343cd890d17721bdc5da8bcd07f207ec06c822f006900960318a9d038d006e6518d0d02f602ea007c1bf022a0cd43c289e3021e172a006c147027601a4013400b8ff21fd44d287f28013002c0078a1f06b6025c003800d002200240b083ab14d5002e00b8833003608dc005862d0f36003c006801107ce001c52e83ab00e5006e004800f0cce0c6c00580090442003411b862d0f32003c3f2800707560c843fa400b9066006c007800d046e1f940088693000e170c0b4804f001618b43cd8901014a18b43cd86f7014200cc018401b8012003c17288190012003411b862d0f32003c3f28693000e170c027881d00da1fd200cc87f079207e2006c017001e001c31380610f3225843d088a90f46003c00c801b002220dc41a88e1004a1f3c00688070d26287c1ad85970a6a375c44483a317950096014800f0fee1e6c0048667063620dc41a8b8f03b21e84454811f004a019c40385ad064e321409a402983ba003c3108009051e0acc43a83390052166c6b0401b8032165c00d402d83ba08ec24d40198032001c0074019803220ca00dc00f0d2601ac1b3809d1a69006641b801900c2003c3498d9f08c60024333831b1426123c00887f710be12a43cd87990f4a240438c87450c121ac40ea8405080e110421f81e900a60bc403d824706d21a7c2bb814b10da067411b82be8033077400780090566011a007c017107a003c32480090b0e00640168039097a08dc316879911f61e6c37b8901102e1f941f380a50036101417584f30b4214d429b8835100e1f3c24a8cb105e60bb4785401b801e12f43cc896111f600b42c3800908c62ddc00d866b0cde169c0738bdf0ad236541cd817f0b42012a01cc2370c5a1e6c37b8901102e1f9441983e7176a0114203840517a20bc44d586a30da6124c01c40458fca08dc316879911f61e6c3818045054e3a2c21d8ae6808b205c11b862d0f3624040ea87e5014a0f9c3cc88fb0f4a1ac43d088a90dee24c42498411008a20d424a83f70d6e01bc06d827f08060f1a022c79911f619ac208854909fa0142016c017107a08dc00c862d0f3223ec045800f0b0e2f84231828f0446006200dc4930033003c004801900fe006c766807f097a161c29b81b1123218ac279810f0ba222cc077830301d2047409681330cca) (ReplayFast.packedGroup 6 0x24c40088837106600dc4de8816806f08dc316879911f61e8445486ab0e6215741418df1106e205c02088348057002c0088df10e6209141fd810d046e18b461d855d0f361e6423180871262243447d8283006e135c26c839305d61ae435e80650e3e00ac19e80d105f6024c16640379be21cc441f88471082365c0288a828023152400d8047005e0fac01b8627002a1e6c3cc881910361f2c4518011015100de00d88230fb6211c427823908ce1cd44848631094e0be417880370f361e843cc8c4112621ab4454896109b22d14470804b10d900be0058031021e00ba008c01108b9011e005801b0046152411b862f0f32008400d82370c5e1e6c3cc88fb0f4222a438c800b008e283413680bb1079011e498846d10661f3c41e8b6f060d008e045810d00de009404b8ac104ca1b8c04c82110171006e00d800b008e001200ac3e708ce002c1228627142e28c43cd82850506243438c864d072a0054352872d0daa34c41658022808f001c00dc06b1be21cc400d811f0c4e15743cd87a10f321aac498890d0ee622a447d80a300ba021c233846f050600543968055008e01b426b82f113a6016c0e680af0141015618d8055108d01b603587310036157408f86270f36017448680a308de1e6447d87a111521aac023806d00f101564e98055133101ae00d8549023e017404086270f361e844548719121a24043cc800b048a0fac2338c0f004232ec14184050c9a0e542ff8c5b002a1a9400084b309a21cb436a810b077601aa040c07b00360204017c02f10790176411881900ba206a035c36f02d500ae61d864f010e0fec03580bf09b2027c35c80a100561c7c000833d05f5006e00d807b0016022c058855d019a09b404c40b18c4e1e6c498883311a620d2014cdf1108e21046cb82370051027e61d862f08c61e6c05e841c80371cc4003801a80bb08dc036401b846e027c39885490c5e1e6400d8021808a213a00dc09f0c5e1e84454879912c21e6c498890d0e62002c2a483fb023e0914058884707d615fc2be84a704f22384376878700ba008445b804b0d72006c436871f05f60c9c0d340b1823e01b4419409f8e62026e086800b0116027c0378025012e00741328043025e026a02ac0b10141006e02a801a817f01540e04003827a000a05dc21b000502e60f68002816f260c00140b58516000a059c5d5000502b62a880028157033c00140a78b8a000a052c33f0005028602a8f04813f0b04001409d9d46000a04cc2050005025e63b80028127015435f409193e6000a047c95d0005010e0218002811b082c001408b83be000a044c28d000502160fe8002810703ac001407d81e2000a03dc23b0005018e031800280f323ec40d8357109101ce40286371c4a255a031c031021e0e12008c46708d61f2c40c8011103604042da8062808f37c441f884105060106266818a807b025400c403180060094018402f80160094106802f004d00c60b28191099631dc2c481c8804f000c0058025124e0a8c1588c49004e123c018402f8006189c3cd890d001609b463b8a170f661624009c4630299004611a87ca801708dc01a8011001600bc03c400b808e00f4316879b121a002c03d864c8017004400585710b420bac008800b007a011c25d803307c6004a01ec003001600f40238041002100b60168002808f000c00580110a3e01fc341801d0086011c50380030c9e09b40a282b4808f000c008800b0ae22ccc07582b4805f015401740418a3e17140cb400b801601ca019c0030c4627b2005c007001600f4317879b0f421e6448689610066200c42388130f2632bc1f5857f0c12010425582ef063e068c21c82d4808311b40204033801618bc3cc8549008e0042007c807006620f2005c03d00fa18bc3cd890d001e15c432789311202020c54e807704e61fcc3fa87f900161f1c5148b4109563102007c0110b7600f4007408380220434041407d88a20042009c62d00fa1e6447d80128107097c00140818006043c071849e80ff000c25d865880fb18b43cd8901121a10145b8407b88ce0222009c4671046004c3fa403d80aa004401e802f00f3281c0ca403d8006013c00885290c4618b43cd8799121a23ec0ca857100f20ed425d802d0b421964444883d068e399c2d3803c80f314a426185bb08a203042fc87a703a101c600186230a52130c2dd845108922c8c0608119065e063410b8eef069a0d1c21140599b72000a008c03500b2001c02c80110c5e1e6c3d087990f4a243445489610d6220d43fb81950f2609cc2368837087a062403840738b0618ba02cc059006901c6470869c80cf07140bd812880b320f40278059106a000c316879b0f32243447d81951cce15c42d385a9106e12f41d985690ace05046e885351a49016601a883d00b220fc3168ee30ff21e6c3cc87a500e2243447d86b11d7232bc6168ca5072e316a02cc8350c521e6447d84a70f4222a42668bb70f3624c4486806b11461c0c3fb806700b215cc43683070dd209f4506807d00e6181c215815104a202d449e407392c21c0c25387450c1202e45e6824f0a0219a42164071854e22da02cc62f0f3624c4253890d00d61e6461d864f1a1a09f40c982f10d6a072c0d9405583de000a028c48f00190106235887c80470cec085400989760662001c023002e000c0038009006a18b43cd80730081)) (q (ReplayFast.packedGroup 5 0x10c04680cd00261f6c40988ed01fe057c28c844f14e22292009c51f00fe1a0c00e807709fa23ec0228011812a006421e87628013000400680090002002c28f84bb0116024408780830232029c3af88d1002206ac0448a7104c90026004800a800f00040068007005a188c25d851f0b7604240b780750a25001e003800c801f119c6078c97007e09d2006c013001a18bc3cd87a50d621e84454890d0002003c42788551976236c00a8a4b03121f6c13680b6801f18bc3cd83fb0f32243400d80790c5e1e6447d800f0f36243465d87a1115212bc2668014803718bc3cd890d19761e94358879911f61e843568001109232c41f282ad050617842ae8571194a0a8c00d87d5009a019a00dc00b011601ec047821c802720f42a4800d0c5e1e6c480879911f6243465d801308ce303c64b8021092a09d40be8cb10d3a0e5435a40138002161400584bd128e00c4087802704da025c0098a16802b1a74436843d18761eb42378180801b18bc3cc88fb0f4222a4000800b002a003440d8823135a207403989cf174612c40558afd0f95003600a862f0f3223ec41e800d0286313a006c10d002a20d4317879911f6002c3d088a90f361dcc1228cb116a620dc0a18ba3091e12bc4e784b1001a007c353857b0dd61cb406e400380fa14dc00183871292010c04e4015902e0004317879911f6002c00a804f07da169c627883c802b0434012806300de013c1f6882b0149003e1548b24800300d40028000800f002c04584c30c4602d40b2811903ce015c0248085018500060078731000e189c2ae879b0f32243447d80a3010e000423584670506208c01c881c8003003c398855d0c4e1e6c48680a3010e24c43cc8773106e20f44198001193a12a455f803b01a20e4c35a872913862e44490838b0aa500060438731106e20f44198c9d095205e41c986b501421ca400080af0399001e0078731002a08dc61d80070c5e1e6c486864f010e24c43cc88fb10661f3c41b883d007600f2003c00b000e003c39882371876118c0868623006602b405984c5026e03da00ac059000d003e00384fd0a92003c3138799002a00ba007c007046e18bc3cc801b0a9213f40278071001d006e005809b0045005600a80451045004603485291af60494631832f026d001e0088005800e00140054011805600446f887310036002c1228237005218b461d87ad13a61e6c3d0879908d611b41418773115223ec35a80370fb6213c42a80d11496014a01bc307012a2122015c0111be21cc400d802b046e18b461d855d05061e843cc80871152258401b88230fb6213c42a831b08de292c4738882806f00ac11b862d0f36) (q (ReplayFast.packedGroup 1 0x133c030800b1046119c61d82750ae203ea005c011001e2072001c0090c5e0004006879b121a1e6402f84bb0016022c28f80030d0601fc04b801d0c46) (ReplayFast.packedGroup 0 0xb8005006a08dc0018009000e18bc000800d0f3223ec3cd890d1202)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441063 : (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) p2441063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h32 h43 h44 h48 h52 h56 h58 h59 h61 h64 h91 h112 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u120 := (R (R (R Z4143 u48 48) u56 56) u112 112)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4088,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1309,Z2126,(R u120 Z2911 120)⟩,⟨(R u6 Z648 6),(R u32 Z1494 32),Z2372,Z3255⟩,⟨Z902,Z1721,(R (R Z2615 u52 52) u59 59),Z3589⟩,⟨(R u70 Z1086 70),Z1892,(R Z2776 u56 56),Z3820⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4121,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u91 (R Z1373 u75 75) 91),(R Z2166 u122 122),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u71 Z727 71),(R Z1533 u96 96),(R (R Z2431 u107 107) u112 112),Z3320⟩,⟨Z954,Z1749,Z2675,Z3645⟩,⟨(R u7 Z1124 7),(R u70 Z1944 70),Z2796,Z3862⟩⟩,⟨⟨⟨Z457,Z4148,Z457,Z457⟩,Z1416,(R Z2299 u61 61),(R Z3099 u122 122)⟩,⟨(R u65 Z830 65),(R (R u32 Z1610 32) u64 64),(R u121 Z2523 121),Z3382⟩,⟨Z1000,(R (R Z1823 u44 44) u52 52),(R u120 Z2691 120),Z3719⟩,⟨Z1163,(R u71 Z1988 71),(R u120 Z2836 120),Z3884⟩⟩,⟨⟨Z613,Z1468,(R Z2328 u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨Z872,(R u65 Z1681 65),Z2568,Z3501⟩,⟨Z1043,Z1850,Z2739,Z3778⟩,⟨(R u121 Z1251 121),(R (R Z2059 u72 72) u112 112),(R u120 Z2889 120),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4106,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1319 u122 122),(R (R Z2141 u44 44) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u70 Z664 70),Z1500,(R Z2378 u112 112),(R Z3259 u125 125)⟩,⟨Z925,Z1727,(R Z2620 u59 59),Z3611⟩,⟨(R u70 Z1095 70),Z1905,(R u120 Z2782 120),Z3825⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4134,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 (R u12 Z1387 12) 32),(R u43 Z2181 43),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R (R (R (R Z791 u72 72) u76 76) u96 96) u112 112),(R u32 Z1543 32),(R u57 Z2493 57),Z3331⟩,⟨(R Z977 u52 52),(R u43 Z1760 43),(R u120 Z2679 120),Z3661⟩,⟨(R u7 Z1130 7),(R u70 Z1950 70),Z2817,Z3868⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z4153,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,Z1440,Z2304,Z3158⟩,⟨(R u65 Z837 65),(R u1 Z1644 1),(R u121 Z2531 121),Z3388⟩,⟨Z1004,Z1827,Z2700,Z3735⟩,⟨Z1190,(R u71 Z1997 71),(R u120 Z2840 120),Z4036⟩⟩,⟨⟨Z622,(R Z1479 u125 125),Z2336,Z3231⟩,⟨Z878,Z1687,Z2577,Z3519⟩,⟨(R Z1053 u69 69),Z1866,(R Z2748 u125 125),Z3786⟩,⟨(R u121 (R u91 Z1258 91) 121),(R u57 Z2072 57),(R u120 Z2893 120),Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z4111,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R u91 Z1355 91),Z2150,(R u121 Z2942 121)⟩,⟨(R u70 Z674 70),Z1516,(R u43 Z2393 43),Z3291⟩,⟨Z931,Z1736,Z2633,Z3619⟩,⟨(R u70 Z1102 70),(R u6 Z1920 6),Z2786,Z3837⟩⟩,⟨⟨⟨(R Z417 u75 75),Z4139,(R Z417 u75 75),(R Z417 u75 75)⟩,(R u12 Z1391 12),(R (R (R Z2271 u76 76) u107 107) u112 112),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u1 Z800 1),(R u91 Z1572 91),(R u57 Z2502 57),Z3339⟩,⟨Z982,Z1778,Z2683,Z3696⟩,⟨(R u71 Z1146 71),(R u7 Z1967 7),Z2821,Z3876⟩⟩,⟨⟨⟨Z580,Z4159,Z580,Z580⟩,(R Z1453 u61 61),Z2311,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z849,(R u1 Z1653 1),Z2547,Z3443⟩,⟨(R Z1027 u5 5),Z1833,Z2707,Z3743⟩,⟨(R (R Z1210 u72 72) u96 96),(R u71 Z2003 71),Z2845,Z4041⟩⟩,⟨⟨(R Z630 u69 69),(R u32 Z1483 32),Z2348,(R (R Z3236 u59 59) u64 64)⟩,⟨Z886,Z1701,Z2586,Z3555⟩,⟨Z1057,(R Z1876 u5 5),Z2753,Z3801⟩,⟨Z1274,(R u121 Z2096 121),(R u120 Z2900 120),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4116,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u91 (R Z1369 u75 75) 91),Z2158,(R u121 Z3026 121)⟩,⟨Z682,(R Z1528 u96 96),Z2422,(R (R Z3313 u96 96) u112 112)⟩,⟨(R u91 Z939 91),(R Z1744 u66 66),Z2644,Z3629⟩,⟨(R u7 Z1116 7),(R u70 Z1935 70),(R u120 Z2791 120),Z3858⟩⟩,⟨⟨⟨(R u12 Z437 12),(R (R Z4144 u48 48) u112 112),(R u12 Z437 12),(R u12 Z437 12)⟩,(R u12 Z1395 12),Z2278,Z3095⟩,⟨(R u1 Z809 1),(R u91 Z1578 91),Z2511,Z3375⟩,⟨Z988,(R (R Z1797 u67 67) u107 107),Z2687,Z3712⟩,⟨(R u71 Z1153 71),(R u7 Z1974 7),(R Z2830 u56 56),Z3880⟩⟩,⟨⟨⟨Z607,Z4166,Z607,Z607⟩,Z1460,(R Z2323 u125 125),Z3199⟩,⟨Z860,(R u65 Z1673 65),(R (R Z2563 u52 52) u58 58),Z3491⟩,⟨Z1035,Z1846,(R Z2726 u61 61),Z3763⟩,⟨(R u57 Z1234 57),Z2038,Z2850,Z4046⟩⟩,⟨⟨(R u6 Z635 6),Z1488,Z2361,Z3245⟩,⟨(R Z895 u66 66),Z1710,(R Z2592 u122 122),Z3566⟩,⟨(R u6 Z1074 6),Z1884,Z2761,Z3811⟩,⟨(R Z1293 u58 58),(R u121 Z2109 121),(R u120 Z2907 120),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z4089,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,Z1312,Z2135,(R u57 Z2926 57)⟩,⟨(R u6 Z650 6),(R u32 Z1496 32),Z2374,Z3256⟩,⟨Z905,Z1722,(R (R Z2616 u52 52) u59 59),Z3591⟩,⟨(R u70 Z1089 70),Z1895,(R Z2777 u56 56),Z3821⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4122,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u91 (R Z1374 u75 75) 91),(R Z2167 u122 122),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u71 Z732 71),Z1534,(R (R Z2433 u107 107) u112 112),Z3321⟩,⟨(R Z973 u52 52),(R u43 Z1751 43),Z2676,Z3653⟩,⟨(R u7 Z1126 7),(R u70 Z1946 70),Z2797,Z3863⟩⟩,⟨⟨⟨Z466,Z4150,Z466,Z466⟩,(R (R Z1427 u76 76) u96 96),(R Z2301 u61 61),(R Z3100 u122 122)⟩,⟨(R u65 Z832 65),(R (R u32 Z1612 32) u64 64),(R u121 Z2525 121),Z3384⟩,⟨Z1001,(R (R Z1824 u44 44) u52 52),(R u120 Z2692 120),Z3721⟩,⟨(R u32 Z1168 32),(R u71 Z1991 71),(R u120 Z2837 120),Z3886⟩⟩,⟨⟨Z616,(R Z1476 u125 125),Z2329,(R Z3208 u125 125)⟩,⟨Z873,(R u65 Z1682 65),Z2570,Z3505⟩,⟨Z1045,Z1851,Z2742,Z3780⟩,⟨(R u121 Z1252 121),Z2064,(R u120 Z2890 120),Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4107,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1320 u122 122),(R (R Z2143 u44 44) u58 58),(R u121 Z2936 121)⟩,⟨(R u70 Z667 70),Z1512,(R Z2379 u112 112),(R Z3260 u125 125)⟩,⟨(R u91 Z926 91),Z1730,Z2624,Z3613⟩,⟨(R u70 Z1097 70),(R u6 Z1912 6),(R u120 Z2783 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4135,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u32 Z1388 32),(R u43 (R u11 Z2185 11) 43),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z792,Z1549,(R u57 Z2496 57),Z3333⟩,⟨Z978,(R u43 Z1763 43),(R u120 Z2680 120),Z3663⟩,⟨(R u71 Z1139 71),(R u70 Z1951 70),Z2818,Z3873⟩⟩,⟨⟨⟨(R u12 (R u11 Z529 11) 12),Z4155,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R Z1450 u61 61),Z2306,Z3178⟩,⟨Z840,(R u1 Z1647 1),(R u121 Z2532 121),Z3390⟩,⟨Z1013,Z1828,Z2701,Z3737⟩,⟨(R u120 Z1193 120),(R u71 Z1999 71),(R u120 Z2841 120),Z4037⟩⟩,⟨⟨Z625,(R Z1480 u125 125),Z2337,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z880,Z1693,Z2579,Z3524⟩,⟨(R Z1054 u69 69),Z1869,(R Z2750 u125 125),Z3787⟩,⟨(R u121 Z1260 121),(R u57 (R u43 Z2076 43) 57),(R u120 Z2894 120),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4112,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u91 Z1357 91),Z2152,(R u121 Z2943 121)⟩,⟨(R u70 Z676 70),Z1517,(R u43 Z2394 43),(R u120 Z3292 120)⟩,⟨(R u91 Z933 91),(R Z1741 u66 66),Z2641,Z3620⟩,⟨(R u70 Z1103 70),(R u6 Z1923 6),Z2787,Z3840⟩⟩,⟨⟨⟨Z421,(R (R Z4140 u48 48) u112 112),Z421,Z421⟩,(R u32 (R u12 Z1392 12) 32),(R (R (R Z2272 u76 76) u107 107) u112 112),Z3083⟩,⟨(R u1 Z802 1),(R u91 Z1573 91),(R u57 Z2503 57),Z3341⟩,⟨Z983,Z1784,(R u120 Z2684 120),Z3707⟩,⟨(R u71 Z1148 71),(R u7 Z1968 7),Z2823,Z3877⟩⟩,⟨⟨⟨Z590,Z4160,Z590,Z590⟩,Z1456,Z2315,(R (R Z3182 u61 61) u64 64)⟩,⟨Z854,(R u1 Z1656 1),Z2548,Z3445⟩,⟨Z1031,Z1836,(R Z2721 u61 61),Z3746⟩,⟨Z1216,(R u71 Z2004 71),Z2846,Z4042⟩⟩,⟨⟨(R Z631 u69 69),(R u32 Z1485 32),(R Z2351 u48 48),(R (R Z3237 u59 59) u61 61)⟩,⟨Z889,Z1704,(R Z2588 u122 122),Z3560⟩,⟨(R u6 Z1067 6),Z1880,Z2758,Z3803⟩,⟨Z1277,(R u121 Z2098 121),(R u120 Z2902 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4117,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u91 Z1370 91),Z2161,(R u121 Z3027 121)⟩,⟨(R u71 Z720 71),(R Z1529 u96 96),Z2424,Z3317⟩,⟨(R u91 Z942 91),(R Z1745 u66 66),Z2645,Z3632⟩,⟨(R u7 Z1118 7),(R u70 Z1938 70),(R u120 Z2792 120),Z3859⟩⟩,⟨⟨⟨Z440,(R (R Z4145 u48 48) u112 112),Z440,Z440⟩,(R u91 Z1403 91),Z2280,Z3096⟩,⟨(R u65 Z821 65),(R u91 Z1579 91),(R u121 Z2516 121),Z3376⟩,⟨Z992,(R (R Z1798 u67 67) u107 107),Z2688,Z3713⟩,⟨(R u71 Z1155 71),(R u7 Z1976 7),(R u120 Z2833 120),Z3881⟩⟩,⟨⟨⟨Z609,Z4167,Z609,Z609⟩,Z1462,(R Z2325 u125 125),Z3200⟩,⟨Z863,(R u65 Z1675 65),(R (R Z2565 u52 52) u58 58),Z3495⟩,⟨Z1037,Z1847,Z2733,Z3773⟩,⟨(R (R Z1237 u9 9) u27 27),(R u120 Z2040 120),Z2858,Z4047⟩⟩,⟨⟨(R u6 Z638 6),Z1490,Z2362,Z3246⟩,⟨(R Z896 u66 66),(R Z1715 u2 2),(R Z2593 u122 122),Z3568⟩,⟨(R u6 Z1076 6),Z1886,Z2762,Z3816⟩,⟨(R Z1295 u58 58),Z2117,(R u120 Z2908 120),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4102,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1317 u122 122),(R (R Z2138 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨(R u6 Z651 6),(R u32 Z1497 32),(R Z2376 u112 112),Z3257⟩,⟨(R (R Z919 u3 3) u27 27),Z1724,(R (R Z2618 u52 52) u59 59),Z3593⟩,⟨(R u70 Z1091 70),(R Z1900 u69 69),(R u120 Z2780 120),Z3823⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4132 u48 48) u112 112),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1375,(R Z2168 u122 122),Z3052⟩,⟨(R Z735 u75 75),(R u32 Z1536 32),Z2488,Z3325⟩,⟨(R Z975 u52 52),Z1752,Z2677,Z3656⟩,⟨(R u7 Z1127 7),(R u70 Z1947 70),Z2804,Z3864⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z4151,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1428,(R Z2302 u61 61),(R Z3101 u122 122)⟩,⟨(R u65 Z834 65),(R (R u32 Z1613 32) u64 64),(R u121 Z2528 121),Z3385⟩,⟨Z1002,(R (R Z1825 u44 44) u52 52),Z2693,Z3722⟩,⟨(R u32 Z1174 32),(R u71 Z1993 71),(R u120 Z2838 120),Z4032⟩⟩,⟨⟨Z618,(R Z1477 u125 125),Z2334,(R (R Z3209 u122 122) u125 125)⟩,⟨Z875,(R u65 Z1684 65),Z2571,Z3512⟩,⟨Z1048,Z1852,Z2745,Z3782⟩,⟨(R u121 (R u91 Z1255 91) 121),(R u57 (R u43 Z2067 43) 57),(R u120 Z2891 120),(R (R Z4055 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z4108,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u91 Z1350 91),Z2145,(R u121 Z2937 121)⟩,⟨(R u70 Z668 70),Z1513,(R Z2381 u112 112),(R Z3261 u125 125)⟩,⟨Z928,Z1731,Z2626,Z3615⟩,⟨(R u70 Z1099 70),(R u6 Z1915 6),Z2784,Z3833⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4137,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u12 Z1389 12),(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u1 Z795 1),(R (R Z1560 u15 15) u27 27),(R u57 Z2497 57),Z3335⟩,⟨Z979,(R Z1769 u3 3),Z2681,Z3670⟩,⟨(R u71 Z1142 71),Z1952,Z2819,Z3874⟩⟩,⟨⟨⟨(R u12 (R u11 Z532 11) 12),Z4156,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,(R Z1451 u61 61),Z2307,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z845,(R u1 Z1649 1),Z2537,Z3437⟩,⟨Z1022,Z1830,Z2703,Z3739⟩,⟨(R u120 Z1196 120),(R u71 Z2000 71),Z2843,Z4039⟩⟩,⟨⟨(R Z627 u69 69),Z1481,Z2339,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z882,Z1695,Z2580,Z3534⟩,⟨(R Z1055 u69 69),(R Z1874 u5 5),(R Z2751 u125 125),Z3789⟩,⟨(R u121 Z1261 121),(R u57 (R u43 Z2078 43) 57),(R u120 Z2896 120),Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4114,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u91 Z1359 91),Z2154,(R u121 Z2944 121)⟩,⟨(R u70 Z677 70),Z1525,Z2396,(R u120 Z3295 120)⟩,⟨(R u91 Z935 91),(R Z1742 u66 66),Z2642,Z3623⟩,⟨Z1105,(R u6 Z1924 6),Z2788,Z3841⟩⟩,⟨⟨⟨(R u12 Z433 12),(R (R Z4141 u48 48) u112 112),(R u12 Z433 12),(R u12 Z433 12)⟩,(R u32 Z1393 32),(R (R (R Z2274 u76 76) u107 107) u112 112),Z3086⟩,⟨(R u1 Z804 1),Z1575,(R u57 Z2505 57),Z3372⟩,⟨Z984,(R (R Z1794 u67 67) u107 107),(R u120 Z2685 120),Z3708⟩,⟨(R u71 Z1150 71),(R u7 Z1971 7),Z2824,Z3878⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z4161,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1457,Z2317,(R (R Z3183 u58 58) u61 61)⟩,⟨Z856,Z1661,Z2551,Z3446⟩,⟨Z1032,Z1837,(R Z2722 u61 61),Z3749⟩,⟨(R u57 Z1223 57),Z2005,Z2847,Z4043⟩⟩,⟨⟨(R Z632 u69 69),Z1486,(R Z2353 u48 48),Z3243⟩,⟨(R Z892 u66 66),Z1705,(R Z2589 u122 122),Z3563⟩,⟨(R u6 Z1069 6),Z1881,Z2759,Z3806⟩,⟨(R Z1291 u58 58),(R u121 Z2100 121),(R u120 Z2903 120),Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4118,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u91 (R Z1371 u75 75) 91),(R Z2164 u122 122),(R u121 (R u91 Z3029 91) 121)⟩,⟨(R u71 Z721 71),(R Z1530 u96 96),(R (R Z2429 u107 107) u112 112),Z3318⟩,⟨(R Z947 u67 67),Z1746,Z2646,Z3633⟩,⟨(R u7 Z1120 7),(R u70 Z1940 70),(R u120 Z2793 120),Z3860⟩⟩,⟨⟨⟨Z453,(R (R Z4146 u48 48) u112 112),Z453,Z453⟩,(R u91 Z1405 91),Z2283,Z3097⟩,⟨(R u65 Z824 65),(R Z1584 u96 96),(R u121 Z2519 121),Z3378⟩,⟨Z995,Z1799,Z2689,Z3716⟩,⟨(R u71 Z1156 71),(R u7 Z1977 7),(R u120 Z2834 120),Z3882⟩⟩,⟨⟨Z610,Z1465,(R Z2326 u125 125),(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z866 u2 2),(R u65 Z1676 65),(R Z2566 u58 58),Z3498⟩,⟨Z1039,Z1848,Z2736,Z3775⟩,⟨(R u121 (R u91 Z1246 91) 121),(R u120 Z2043 120),(R u120 Z2887 120),Z4049⟩⟩,⟨⟨(R u6 Z642 6),Z1491,Z2363,Z3247⟩,⟨(R Z897 u66 66),(R Z1718 u2 2),Z2594,Z3569⟩,⟨(R u6 Z1077 6),Z1889,Z2770,Z3817⟩,⟨Z1306,Z2122,(R u120 Z2909 120),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4105 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1318 u122 122),(R (R Z2140 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨(R u6 Z653 6),Z1499,(R Z2377 u112 112),(R Z3258 u125 125)⟩,⟨(R (R Z924 u3 3) u27 27),Z1725,(R (R Z2619 u52 52) u59 59),Z3596⟩,⟨(R u70 Z1093 70),(R Z1901 u69 69),(R u120 Z2781 120),Z3824⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4133,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u32 Z1386 32),(R Z2169 u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R (R (R (R Z790 u72 72) u76 76) u96 96) u112 112),(R u32 Z1538 32),(R u57 Z2490 57),Z3328⟩,⟨(R Z976 u52 52),(R u43 Z1754 43),(R u120 Z2678 120),Z3658⟩,⟨(R u7 Z1129 7),(R u70 Z1949 70),Z2806,Z3866⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z4152,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,Z1434,Z2303,(R Z3102 u122 122)⟩,⟨(R u65 Z835 65),Z1640,(R u121 Z2529 121),Z3386⟩,⟨Z1003,Z1826,Z2697,Z3733⟩,⟨(R (R Z1186 u8 8) u56 56),(R u71 Z1994 71),(R u120 Z2839 120),Z4034⟩⟩,⟨⟨Z619,(R Z1478 u125 125),Z2335,Z3211⟩,⟨Z876,(R u65 Z1685 65),Z2573,Z3517⟩,⟨(R Z1051 u69 69),Z1860,(R Z2747 u125 125),Z3784⟩,⟨(R u121 (R u91 Z1257 91) 121),(R u57 Z2070 57),(R u120 Z2892 120),Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z4110,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R u91 Z1353 91),Z2148,(R u121 Z2938 121)⟩,⟨(R u70 Z670 70),Z1514,Z2382,(R Z3263 u125 125)⟩,⟨(R u91 Z929 91),Z1733,Z2630,Z3616⟩,⟨(R u70 Z1100 70),(R u6 Z1918 6),Z2785,Z3835⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4138,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1390,Z2263,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨(R u1 Z798 1),(R u91 Z1571 91),(R u57 Z2499 57),Z3337⟩,⟨Z981,Z1775,Z2682,Z3689⟩,⟨(R u71 Z1144 71),Z1958,Z2820,Z3875⟩⟩,⟨⟨⟨(R (R u12 Z553 12) u44 44),Z4157,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,(R Z1452 u61 61),Z2309,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z847,(R u1 Z1650 1),Z2541,Z3441⟩,⟨(R Z1025 u5 5),Z1832,Z2704,Z3742⟩,⟨(R u120 Z1202 120),(R u71 Z2002 71),Z2844,(R (R Z4040 u48 48) u112 112)⟩⟩,⟨⟨(R Z628 u69 69),(R u32 Z1482 32),Z2346,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z884,Z1696,Z2583,Z3550⟩,⟨(R Z1056 u69 69),(R Z1875 u5 5),(R Z2752 u125 125),Z3791⟩,⟨Z1269,(R u57 Z2081 57),(R u120 Z2899 120),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4115 u48 48) u112 112),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u91 Z1366 91),Z2156,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u70 Z679 70),Z1526,(R u43 Z2399 43),(R u120 Z3301 120)⟩,⟨Z937,(R Z1743 u66 66),Z2643,Z3627⟩,⟨Z1110,(R u6 Z1925 6),(R u120 Z2790 120),Z3854⟩⟩,⟨⟨⟨(R u12 Z434 12),(R (R Z4142 u48 48) u112 112),(R u12 Z434 12),(R u12 Z434 12)⟩,(R u32 (R u12 Z1394 12) 32),Z2276,Z3087⟩,⟨(R u1 Z806 1),Z1576,(R u57 Z2506 57),Z3373⟩,⟨Z986,(R (R Z1796 u67 67) u107 107),(R u120 Z2686 120),Z3710⟩,⟨(R u71 Z1152 71),(R u7 Z1973 7),(R Z2829 u56 56),Z3879⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z4165,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1459,Z2320,Z3198⟩,⟨Z858,(R u65 Z1670 65),(R (R Z2562 u52 52) u58 58),Z3488⟩,⟨Z1034,Z1839,(R Z2725 u61 61),Z3756⟩,⟨(R u57 Z1225 57),(R (R (R Z2035 u8 8) u48 48) u56 56),Z2849,Z4045⟩⟩,⟨⟨Z633,Z1487,Z2360,Z3244⟩,⟨(R Z894 u66 66),Z1707,(R Z2591 u122 122),Z3564⟩,⟨(R u6 Z1073 6),Z1883,Z2760,Z3810⟩,⟨(R Z1292 u58 58),(R u121 Z2107 121),(R u120 Z2906 120),(R (R Z4082 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z4120,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,(R u91 (R Z1372 u75 75) 91),Z2165,(R u121 Z3036 121)⟩,⟨(R u71 Z726 71),(R Z1531 u96 96),(R (R Z2430 u107 107) u112 112),Z3319⟩,⟨Z951,(R u43 Z1748 43),(R u120 Z2674 120),Z3635⟩,⟨(R u7 Z1122 7),(R u70 Z1941 70),(R u120 Z2794 120),Z3861⟩⟩,⟨⟨⟨Z454,Z4147,Z454,Z454⟩,(R u91 Z1410 91),(R Z2297 u61 61),Z3098⟩,⟨(R u65 Z828 65),(R (R u32 Z1609 32) u64 64),(R u121 Z2522 121),Z3380⟩,⟨Z998,(R (R Z1820 u44 44) u52 52),(R u120 Z2690 120),Z3718⟩,⟨Z1158,(R u7 Z1978 7),(R u120 Z2835 120),Z3883⟩⟩,⟨⟨Z612,Z1466,(R Z2327 u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z868 u2 2),(R u65 Z1679 65),(R (R Z2567 u52 52) u58 58),Z3500⟩,⟨Z1041,Z1849,Z2738,Z3776⟩,⟨(R u121 Z1249 121),(R u120 Z2049 120),(R u120 Z2888 120),Z4051⟩⟩,⟨⟨(R u6 Z644 6),(R u32 Z1492 32),Z2365,Z3254⟩,⟨Z898,Z1720,Z2606,Z3570⟩,⟨Z1079,Z1890,Z2771,Z3818⟩,⟨Z1307,Z2124,(R u120 Z2910 120),Z4087⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
