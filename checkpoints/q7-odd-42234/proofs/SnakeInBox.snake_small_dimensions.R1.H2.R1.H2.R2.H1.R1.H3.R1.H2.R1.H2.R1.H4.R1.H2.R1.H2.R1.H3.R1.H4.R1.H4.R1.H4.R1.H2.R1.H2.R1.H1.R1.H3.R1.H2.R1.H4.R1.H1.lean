import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2397762 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131407411994799) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 15301640209) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 6510288983)) (node (node (lf 647175) (lf 3260675) (lf 647175) (lf 647175)) (node (lf 10994736881380318609451) (lf 117661166649416) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 117111478853827) (lf 123709890928797)) (node (node (lf 12282159251) (lf 3178821) (lf 12282159251) (lf 12282159251)) (lf 12953460909) (lf 8560262142083443753096) (lf 6913040483)) (node (node (lf 2214846487) (lf 14630469637) (lf 2214846487) (lf 2214846487)) (lf 106115288719529) (lf 53331750395977) (lf 128108608659625))) (node (node (node (lf 1597603) (lf 15638077617) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 123156577386536) (lf 56628540137507) (lf 56628540137507)) (lf 141300197744825) (lf 1008925627905638600)) (node (node (lf 139273) (lf 3260687) (lf 139273) (lf 139273)) (node (lf 7315234859) (lf 125358687682646) (lf 7315234859) (lf 7315234859)) (lf 56629748359235) (lf 6376087639)) (node (node (lf 10805747849) (lf 3162451) (lf 10805747849) (lf 10805747849)) (lf 33538661834789) (lf 1053962173398221003) (lf 59930162274341)) (node (node (lf 12819095703) (lf 11274616839) (lf 12819095703) (lf 12819095703)) (lf 279256166205636650) (lf 5704933395) (lf 61030076801067))) (node (node (node (lf 1122439) (lf 1925307) (lf 1122439) (lf 1122439)) (node (lf 6715398561535624495238) (lf 138550545711156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9445602264933595480224) (lf 53332555817045)) (node (node (lf 3422773267) (lf 3211553) (lf 3422773267) (lf 3422773267)) (node (lf 8707709976289488486564) (lf 128658296356966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023044291) (lf 1008928926708908190)) (node (node (lf 102815008792731) (lf 3162479) (lf 102815008792731) (lf 102815008792731)) (lf 103366442524820) (lf 14832738507) (lf 61029808365639)) (node (node (lf 1335331) (lf 14630469639) (lf 1335331) (lf 1335331)) (lf 11658617006051033448476) (lf 414379549934518292) (lf 13429720636300764741676))) (node (node (node (lf 630829) (lf 7449862207) (lf 630829) (lf 630829)) (node (lf 92919941079177) (lf 119859250413626) (lf 92919941079177) (lf 92919941079177)) (lf 13624729795) (lf 105180088500219139439820828)) (node (node (lf 14295408787) (lf 3178801) (lf 14295408787) (lf 14295408787)) (lf 11745452199) (lf 114912455614661) (lf 141302345490641)) (node (node (lf 4093911069) (lf 11274616837) (lf 4093911069) (lf 4093911069)) (lf 101717107859607) (lf 6375989319) (lf 127558852591782)) (node (node (lf 55528088969251) (lf 12214255633) (lf 55528088969251) (lf 55528088969251)) (lf 7084401006900703232156) (lf 423386749323591750) (lf 9298226494919463764140)))) (node (node (node (node (lf 286739) (lf 16040960177) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 15704342545) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015911309487) (lf 5973385289)) (node (node (lf 9961593105864873607174) (lf 3178761) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 126457259802696) (lf 129204227498147) (lf 129204227498147)) (lf 125908377182403) (lf 139103053717661)) (node (node (lf 14429905047) (lf 3162439) (lf 14429905047) (lf 14429905047)) (lf 3959857203) (lf 58829979607107) (lf 7181492323)) (node (node (lf 4228112411) (lf 15301640197) (lf 4228112411) (lf 4228112411)) (lf 12953526453) (lf 14027448525) (lf 15638241481))) (node (node (node (lf 172037) (lf 1153052362329948336) (lf 172037) (lf 172037)) (node (lf 88859811120685952419553286) (lf 138549740404776) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 106115557171377) (lf 51133398278219)) (node (node (lf 1187977) (lf 3195157) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 123159932829786) (lf 7315234853) (lf 7315234853)) (lf 56630687883331) (lf 6376054863)) (node (node (lf 972865490509791368) (lf 3244381) (lf 972865490509791368) (lf 972865490509791368)) (lf 33538930286613) (lf 5167996997) (lf 486444291670442020)) (node (node (lf 1318945) (lf 12214255623) (lf 1318945) (lf 1318945)) (lf 279255615845777434) (lf 6107586627) (lf 495455339819909162))) (node (node (node (lf 1122313) (lf 68726792364093) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 116560447045686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4765294659) (lf 51133398294605)) (node (node (lf 10403094675) (lf 3195173) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 8486466157489704943750) (lf 53332690051161)) (node (node (lf 120409073885339) (lf 3342703) (lf 120409073885339) (lf 120409073885339)) (lf 1499191) (lf 15906513101) (lf 495453140528414790)) (node (node (lf 6644080675) (lf 15301640199) (lf 6644080675) (lf 6644080675)) (lf 106115557187741) (lf 120960776315076) (lf 15906726093))) (node (node (node (lf 1679505) (lf 7382745150) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 128655343566906) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530236715075) (lf 105181121531399715324264476)) (node (node (lf 12147990677) (lf 3178809) (lf 12147990677) (lf 12147990677)) (lf 16040452263) (lf 114912455614601) (lf 141302345474265)) (node (node (lf 10805813403) (lf 12214255621) (lf 10805813403) (lf 10805813403)) (lf 101167352037526) (lf 14027448519) (lf 57731273498697)) (node (node (lf 55528894308389) (lf 1572881) (lf 55528894308389) (lf 55528894308389)) (lf 9298010295745849426076) (lf 423386199232135190) (lf 61030076833839)))) (node (node (node (node (lf 1204357) (lf 16040730801) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855876) (lf 98967321215016) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 864796144299262110) (lf 14564384981)) (node (node (lf 1302663) (lf 3195149) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 119860995244116) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377247941) (lf 9298167940976408625308)) (node (node (lf 118209782210711) (lf 3195211) (lf 118209782210711) (lf 118209782210711)) (lf 3691405347) (lf 113813212455107) (lf 7181459491)) (node (node (lf 6375858207) (lf 15704342533) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 123709085556937) (lf 1049465172316979368))) (node (node (node (lf 1220741) (lf 811059) (lf 1220741) (lf 1220741)) (node (lf 127004935774371) (lf 109963242962996) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728433) (lf 423388948615282714)) (node (node (lf 1204243) (lf 3211543) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 138553095848026) (lf 12684992683) (lf 12684992683)) (lf 113812943986883) (lf 123710025195727)) (node (node (lf 972878685320413320) (lf 3318163) (lf 972878685320413320) (lf 972878685320413320)) (lf 252230719546621972) (lf 6241787981) (lf 128108474179749)) (node (node (lf 12953329823) (lf 1572871) (lf 12953329823) (lf 12953329823)) (lf 1548349) (lf 51132995625029) (lf 1941613))) (node (node (node (lf 7379454313395251101828) (lf 68726725247036) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833174537) (lf 125356540198966) (lf 31338833174537) (lf 31338833174537)) (lf 5033746499) (lf 68725718605853)) (node (node (lf 46731190509587) (lf 3211559) (lf 46731190509587) (lf 46731190509587)) (lf 4228243495) (lf 57729796874311) (lf 436900847076114464)) (node (node (lf 981871590655615122) (lf 57349) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307680279) (lf 8707854109071898132676) (lf 495452590436827174)) (node (node (lf 6644129827) (lf 15704342535) (lf 6644129827) (lf 6644129827)) (lf 139100906021045) (lf 120960574849172) (lf 130307900350637))) (node (node (node (lf 1679517) (lf 17248821441) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 14362869846) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734412161093) (lf 123709890977949)) (node (node (lf 7822230220957683957892) (lf 3195197) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1369121227842879504) (lf 128107132035269) (lf 141302345474209)) (node (node (lf 10805813397) (lf 1572869) (lf 10805813397) (lf 10805813397)) (lf 31339772813353) (lf 14966972619) (lf 57731273269289)) (node (node (lf 88255274414894044026257412) (lf 14227767313) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 34638576148511) (lf 118761685827734) (lf 7449927727)))) (node (node (node (node (lf 1335431) (lf 17248919729) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 109962437656616) (lf 30239724216359) (lf 30239724216359)) (lf 106115691421857) (lf 123709622493385)) (node (node (lf 1695903) (lf 3326221) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 128657088397396) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412670172895966150788) (lf 6510338135)) (node (node (lf 12416376981) (lf 3178833) (lf 12416376981) (lf 12416376981)) (lf 92484965266054652776169490) (lf 120410416439491) (lf 57731139264549)) (node (node (lf 14966595743) (lf 139271) (lf 14966595743) (lf 14966595743)) (lf 33539064487979) (lf 8265082710607389065360) (lf 61030211084331))) (node (node (node (lf 73735) (lf 2072811) (lf 73735) (lf 73735)) (node (lf 100617059360931) (lf 123157382692916) (lf 100617059360931) (lf 100617059360931)) (lf 141300197630113) (lf 14967087323)) (node (node (lf 5570207763) (lf 3195163) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 138553498501216) (lf 15906250925) (lf 15906250925)) (lf 127007486189767) (lf 122610245099727)) (node (node (lf 50031738707987) (lf 3178857) (lf 50031738707987) (lf 50031738707987)) (lf 101716973625493) (lf 7315628109) (lf 1062977070777794724)) (node (node (lf 15100813469) (lf 14227767303) (lf 15100813469) (lf 15100813469)) (lf 68723570860077) (lf 414379549934633028) (lf 68726792478797))) (node (node (node (lf 368645) (lf 16980484317) (lf 368645) (lf 368645)) (node (lf 3837174995301750325256) (lf 12886425658) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 6644392003) (lf 68725987057741)) (node (node (lf 10182981046450943836164) (lf 3195179) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11879702699) (lf 3837283095438648967176) (lf 123710025212113)) (node (node (lf 1946378261) (lf 139269) (lf 1946378261) (lf 1946378261)) (lf 252231819058266134) (lf 6376005711) (lf 131407143297191)) (node (node (lf 11476983971) (lf 11274616849) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 52232641470535) (lf 16980484301))) (node (node (node (lf 385041) (lf 3195139) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 15436611686) (lf 58827831894059) (lf 58827831894059)) (lf 97926090784102505085681668) (lf 139103053766861)) (node (node (lf 47832447049751) (lf 3244351) (lf 47832447049751) (lf 47832447049751)) (lf 11879702697) (lf 7969930299079227113608) (lf 9445746397716005191840)) (node (node (lf 14832345237) (lf 14227767301) (lf 14832345237) (lf 14832345237)) (lf 1405154423445291048) (lf 16040845519) (lf 7047028777)) (node (node (lf 125905424130211) (lf 14630469649) (lf 125905424130211) (lf 125905424130211)) (lf 4228309039) (lf 53332287348821) (lf 16040943791))))) (node (node (node (node (node (lf 155655) (lf 1076488969238724782) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 15302008932) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 5973401673)) (node (node (lf 385055) (lf 3293443) (lf 385055) (lf 385055)) (node (lf 96218878664867) (lf 119860189937736) (lf 96218878664867) (lf 96218878664867)) (lf 125907571876035) (lf 139103322218701)) (node (node (lf 14429642899) (lf 3195205) (lf 14429642899) (lf 14429642899)) (lf 12953460905) (lf 1663051) (lf 7181475939)) (node (node (lf 4228128799) (lf 14630821978) (lf 4228128799) (lf 4228128799)) (lf 12953526455) (lf 12396576851988690042896) (lf 15638257865))) (node (node (node (lf 873787397950718084) (lf 1153052362330144976) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540203047) (lf 125355600674856) (lf 56628540203047) (lf 56628540203047)) (lf 106115691323553) (lf 1794139)) (node (node (lf 270353) (lf 3293455) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 126458199326806) (lf 3288703013) (lf 3288703013)) (lf 47834058006599) (lf 52232909938719)) (node (node (lf 14563942549) (lf 3227987) (lf 14563942549) (lf 14563942549)) (lf 33538661834773) (lf 1053962173263995074) (lf 486445941139456068)) (node (node (lf 14966579351) (lf 11275395112) (lf 14966579351) (lf 14966579351)) (lf 279256166205636634) (lf 6107619411) (lf 58830516477995))) (node (node (node (lf 1237127) (lf 1794235) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 102266795671606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933327044768) (lf 53332555817037)) (node (node (lf 5570256915) (lf 3277089) (lf 5570256915) (lf 5570256915)) (node (lf 1433647) (lf 138553901154406) (lf 1433647) (lf 1433647)) (lf 127008023109831) (lf 1008928926440472734)) (node (node (lf 120407194837147) (lf 3211631) (lf 120407194837147) (lf 120407194837147)) (lf 101167217803412) (lf 15906480331) (lf 61029808365607)) (node (node (lf 2617548835) (lf 14630838362) (lf 2617548835) (lf 2617548835)) (lf 11658900734477227884572) (lf 121510599237829) (lf 13429788191944845393964))) (node (node (node (lf 9887797121271134814212) (lf 901214) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335497) (lf 123157785346106) (lf 101716168335497) (lf 101716168335497)) (lf 111063963566275) (lf 105181121531399715726983196)) (node (node (lf 99516339626131) (lf 3211569) (lf 99516339626131) (lf 99516339626131)) (lf 12819226795) (lf 128106595147973) (lf 123710025113761)) (node (node (lf 4093878293) (lf 11275378728) (lf 4093878293) (lf 4093878293)) (lf 105015642742935) (lf 7449731143) (lf 130857387475110)) (node (node (lf 55528894275619) (lf 12215001142) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697964) (lf 423386749323591702) (lf 1957999)))) (node (node (node (node (lf 548883) (lf 17248936169) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 15704662122) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105015911309471) (lf 6510288969)) (node (node (lf 1302673) (lf 3211529) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 128656283091016) (lf 129205167038635) (lf 129205167038635)) (lf 117111747322053) (lf 8265136760400524181660)) (node (node (lf 100615985488019) (lf 3227975) (lf 100615985488019) (lf 100615985488019)) (lf 3557187619) (lf 12175256455500821782594) (lf 6913024067)) (node (node (lf 6375596059) (lf 15301910628) (lf 6375596059) (lf 6375596059)) (lf 12416622761) (lf 123709085573321) (lf 15638241449))) (node (node (node (lf 303109) (lf 1153052362061512880) (lf 303109) (lf 303109)) (node (lf 88859811120685952352403462) (lf 100067638165556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115557171361) (lf 51133398278171)) (node (node (lf 1319057) (lf 3227925) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 125358956118106) (lf 7315365933) (lf 7315365933)) (lf 56630687948871) (lf 6376054815)) (node (node (lf 972878685320429716) (lf 3277149) (lf 972878685320429716) (lf 972878685320429716)) (lf 33538661720085) (lf 6241755211) (lf 486445941139210276)) (node (node (lf 1297054836638056464) (lf 12214919222) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 12819341499) (lf 6107586579) (lf 486447590205374506))) (node (node (node (lf 9740061023700435124228) (lf 8389492828) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1384489) (lf 117659958689846) (lf 1384489) (lf 1384489)) (lf 5033730115) (lf 68725718605909)) (node (node (lf 10403111059) (lf 3227941) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 1646665) (lf 53332690051153)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 34638441930791) (lf 14832738501) (lf 495453140528414758)) (node (node (lf 2886000675) (lf 15301927012) (lf 2886000675) (lf 2886000675)) (lf 139101174472891) (lf 990910679573102740) (lf 15906726061))) (node (node (node (lf 1286277) (lf 17249050849) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123428) (lf 138550948364346) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412128323) (lf 123709890978005)) (node (node (lf 14295474325) (lf 3211577) (lf 14295474325) (lf 14295474325)) (lf 16040583343) (lf 128107668906183) (lf 123709890961569)) (node (node (lf 10537361557) (lf 12214902838) (lf 10537361557) (lf 10537361557)) (lf 855785096552431766) (lf 14966989007) (lf 57731273498665)) (node (node (lf 55528894341157) (lf 1573009) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808193998979228) (lf 122609976533143) (lf 7449960527)))) (node (node (node (node (lf 1335429) (lf 17248919785) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 100066832859176) (lf 1368103) (lf 1368103)) (lf 860289795624386718) (lf 123709622509769)) (node (node (lf 1433735) (lf 3244301) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 123159530176596) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7822338331541218279556) (lf 1826911)) (node (node (lf 7896026205551422750854) (lf 3260747) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691405331) (lf 120410416455883) (lf 106993846205060452603936802)) (node (node (lf 10805829787) (lf 15704563818) (lf 10805829787) (lf 10805829787)) (lf 34638710399027) (lf 14027432137) (lf 1925227))) (node (node (node (lf 1351813) (lf 679987) (lf 1351813) (lf 1351813)) (node (lf 100617059377319) (lf 116560312827956) (lf 100617059377319) (lf 100617059377319)) (lf 141300197728417) (lf 423388948615217178)) (node (node (lf 1543675923) (lf 3227927) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 125359358771296) (lf 15906218155) (lf 15906218155)) (lf 118210990497987) (lf 123710025195679)) (node (node (lf 1269787) (lf 3342687) (lf 1269787) (lf 1269787)) (lf 270245118056103956) (lf 7315529805) (lf 130307497435301)) (node (node (lf 15100813471) (lf 1572999) (lf 15100813471) (lf 15100813471)) (lf 33539064504365) (lf 51132995624981) (lf 68726792478821))) (node (node (node (lf 237585) (lf 68726725247036) (lf 237585) (lf 237585)) (node (lf 2066251531580122365960) (lf 126456051843126) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 5570617411) (lf 53332555767885)) (node (node (lf 46732801122323) (lf 3227943) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 44535120453641) (lf 436900846807679008)) (node (node (lf 981886983952629915) (lf 1105925) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638307581975) (lf 1695823) (lf 131407277777095)) (node (node (lf 3615787041520735256611) (lf 15704580202) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115557138605) (lf 990910679573102740) (lf 16980484325))) (node (node (node (lf 1679533) (lf 141304157438144) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 14631305306) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530505183301) (lf 121510733455565)) (node (node (lf 1237015) (lf 3277117) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 128107668906181) (lf 123709622460577)) (node (node (lf 12684894365) (lf 1572997) (lf 12684894365) (lf 12684894365)) (lf 3825655861) (lf 16040714443) (lf 7047258185)) (node (node (lf 88255274414894044227608580) (lf 14228267092) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 4228341815) (lf 999917878962077846) (lf 13503516619794991923246)))) (node (node (node (node (lf 1597575) (lf 15906513073) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 116559507521576) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744829) (lf 15101272277)) (node (node (lf 1695919) (lf 3162383) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 138552693194836) (lf 1417261) (lf 1417261)) (lf 8412670172896167501956) (lf 53332690001951)) (node (node (lf 14563860629) (lf 3211601) (lf 14563860629) (lf 14563860629)) (lf 1482805) (lf 129206509461699) (lf 59930162520133)) (node (node (lf 10671579287) (lf 1187847) (lf 10671579287) (lf 10671579287)) (lf 33539064487963) (lf 5839167571) (lf 59930565173323))) (node (node (node (lf 188423) (lf 2072795) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 125356405981236) (lf 127005338427555) (lf 127005338427555)) (lf 7121298999747529801888) (lf 14967070875)) (node (node (lf 1812127763) (lf 3244315) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 126459138850916) (lf 12684992677) (lf 12684992677)) (lf 127008023060679) (lf 122610245099679)) (node (node (lf 10404224882845128286226) (lf 3178861) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996881045) (lf 3984911095072614334532) (lf 127558718357668)) (node (node (lf 123708011454621) (lf 14228185172) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860061) (lf 414379549934632980) (lf 68726792478765))) (node (node (node (lf 630789) (lf 16980353213) (lf 630789) (lf 630789)) (node (lf 3837174995301750308872) (lf 109963645616186) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 3615931174303144902723) (lf 68725987057693)) (node (node (lf 10182981059645553156100) (lf 3244331) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 11879702695) (lf 3837319124235667931144) (lf 141302345490653)) (node (node (lf 4093878299) (lf 1187845) (lf 4093878299) (lf 4093878299)) (lf 279253966913847318) (lf 7449747535) (lf 130857454854342)) (node (node (lf 93469629776035) (lf 11275477032) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472861) (lf 52232641470487) (lf 16980484269))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 15705047146) (lf 58827831861283) (lf 58827831861283)) (lf 97926681079912863791333380) (lf 139103053766813)) (node (node (lf 10256632915856606773254) (lf 3277119) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12953460911) (lf 8560226109437932765320) (lf 9445746397716005126304)) (node (node (lf 14832607389) (lf 14228168788) (lf 14832607389) (lf 14832607389)) (lf 106115288719541) (lf 8781650092566125297862) (lf 13282128667113555558440)) (node (node (lf 99517413499043) (lf 14630920282) (lf 99517413499043) (lf 99517413499043)) (lf 4228309023) (lf 48934106603593) (lf 16040911055))))) (node (node (node (node (node (lf 286727) (lf 17248936173) (lf 286727) (lf 286727)) (node (lf 125906229469349) (lf 15435874321) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372719) (lf 53332287332425)) (node (node (lf 647199) (lf 3326211) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 123158724870216) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 139103322218653)) (node (node (lf 12282224791) (lf 3227973) (lf 12282224791) (lf 12282224791)) (lf 7084346957107568115856) (lf 58829979623499) (lf 6778806339)) (node (node (lf 6375612447) (lf 15033171973) (lf 6375612447) (lf 6375612447)) (lf 12416639145) (lf 12396644407632502292496) (lf 15638257833))) (node (node (node (lf 1089541) (lf 1153052362330144944) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 126455112319016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197744817) (lf 52233044189259)) (node (node (lf 401425) (lf 3326223) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 128657222615126) (lf 4094042157) (lf 4094042157)) (lf 56630151028807) (lf 6376087631)) (node (node (lf 14564139157) (lf 3277139) (lf 14564139157) (lf 14564139157)) (lf 29140480991253) (lf 1679437) (lf 486445941139456036)) (node (node (lf 14966841503) (lf 12080021511) (lf 14966841503) (lf 14966841503)) (lf 279256166205571098) (lf 5839151171) (lf 495455339820105802))) (node (node (node (lf 1368199) (lf 138554170359994) (lf 1368199) (lf 1368199)) (node (lf 8486322021408760414342) (lf 12886392886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9445602263833815416992) (lf 68725987057755)) (node (node (lf 3025491222364862709779) (lf 3293473) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3288719399) (lf 138554169589866) (lf 3288719399) (lf 3288719399)) (lf 7896134315035445444742) (lf 1004422578034032798)) (node (node (lf 102814874558611) (lf 3285391) (lf 102814874558611) (lf 102814874558611)) (lf 103366241058964) (lf 14027432133) (lf 56631493189671)) (node (node (lf 2885984291) (lf 15033171975) (lf 2885984291) (lf 2885984291)) (lf 106115557187765) (lf 119311307415701) (lf 15906726117))) (node (node (node (lf 1286289) (lf 901182) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 125356808634426) (lf 128105521160359) (lf 128105521160359)) (lf 1613893) (lf 105181121531399715726917660)) (node (node (lf 117108525670547) (lf 3309873) (lf 117108525670547) (lf 117108525670547)) (lf 16040452267) (lf 110514274869385) (lf 141302345490593)) (node (node (lf 6241361941) (lf 12080021509) (lf 6241361941) (lf 6241361941)) (lf 104465954168998) (lf 7449862223) (lf 1908841)) (node (node (lf 29140078370853) (lf 12482723857) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697948) (lf 396364601467912214) (lf 7449960551)))) (node (node (node (node (lf 548899) (lf 16040927409) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 16912449553) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 864796144299327662) (lf 123709622509781)) (node (node (lf 1433745) (lf 3227913) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 138551887888456) (lf 129204361715875) (lf 129204361715875)) (lf 125907840344261) (lf 9298167940976811278492)) (node (node (lf 118208171532435) (lf 3342663) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 12175328513094859710530) (lf 6913024035)) (node (node (lf 4228112407) (lf 15435874309) (lf 4228112407) (lf 4228112407)) (lf 12953526441) (lf 14027448521) (lf 128108474212521))) (node (node (node (lf 565253) (lf 1153051262549885104) (lf 565253) (lf 565253)) (node (lf 96218610196643) (lf 102266661453876) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728441) (lf 52232909905947)) (node (node (lf 1450129) (lf 3277077) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 126458467762266) (lf 11879686315) (lf 11879686315)) (lf 98530627489893313900199942) (lf 105784551419033653416149022)) (node (node (lf 972878684649324680) (lf 3342685) (lf 972878684649324680) (lf 972878684649324680)) (lf 270246767524986916) (lf 7315497035) (lf 130307766132933)) (node (node (lf 10805829789) (lf 12482723847) (lf 10805829789) (lf 10805829789)) (lf 12819325099) (lf 102157552558725185994768402) (lf 495454789460115498))) (node (node (node (lf 9740205138888510980100) (lf 8389492796) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31338833174565) (lf 119858981978166) (lf 31338833174565) (lf 31338833174565)) (lf 5570601027) (lf 51133398294557)) (node (node (lf 84672462880915) (lf 3309861) (lf 84672462880915) (lf 84672462880915)) (lf 4228243499) (lf 44535120453701) (lf 436900847076180048)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (lf 34638441930775) (lf 15906480325) (lf 468430992672604198)) (node (node (lf 3422871587) (lf 15435874311) (lf 3422871587) (lf 3422871587)) (lf 103916399665325) (lf 120960776315028) (lf 139104127639781))) (node (node (node (lf 1417349) (lf 17249050817) (lf 1417349) (lf 1417349)) (node (lf 8560081976655523119240) (lf 13423345736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505150531) (lf 123709890977997)) (node (node (lf 14295670933) (lf 3309881) (lf 14295670933) (lf 14295670933)) (lf 8781505959783715651750) (lf 128106595147913) (lf 141302345474257)) (node (node (lf 12684861595) (lf 12482723845) (lf 12684861595) (lf 12684861595)) (lf 104465886920854) (lf 16040730831) (lf 7047274569)) (node (node (lf 88253503491431971867082756) (lf 13422362641) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 122060287959238) (lf 7449960495)))) (node (node (node (node (lf 1597573) (lf 15906709681) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 102265856147496) (lf 30239321546787) (lf 30239321546787)) (lf 106115691421881) (lf 15101272279)) (node (node (lf 1695879) (lf 3260685) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 125358553464916) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8412634141899923931268) (lf 53332690034775)) (node (node (lf 10805764245) (lf 3293515) (lf 10805764245) (lf 10805764245)) (lf 3959840803) (lf 120410282221763) (lf 1876069)) (node (node (lf 10805829783) (lf 16912449541) (lf 10805829783) (lf 10805829783)) (lf 34638710399019) (lf 15101206733) (lf 61030211084387))) (node (node (node (lf 1613957) (lf 6577340466) (lf 1613957) (lf 1613957)) (node (lf 127005338443943) (lf 117659824472116) (lf 127005338443943) (lf 127005338443943)) (lf 106115288670369) (lf 414381199000682522)) (node (node (lf 1812111379) (lf 3277079) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 126458870415456) (lf 11879686309) (lf 11879686309)) (lf 127007083520195) (lf 123710025162959)) (node (node (lf 50031738724379) (lf 3228003) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524872212) (lf 6241755205) (lf 129757943210180)) (node (node (lf 123708011454623) (lf 13422362631) (lf 123708011454623) (lf 123708011454623)) (lf 33539064504349) (lf 46734814781461) (lf 59930565189709))) (node (node (node (lf 368657) (lf 17249050861) (lf 368657) (lf 368657)) (node (lf 3837174995301750325284) (lf 128655075131446) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 6644359235) (lf 68725987057749)) (node (node (lf 46732801187861) (lf 3309863) (lf 46732801187861) (lf 46732801187861)) (lf 7449600047) (lf 3837319128084159971396) (lf 436899747296051232)) (node (node (lf 1286173) (lf 1089543) (lf 1286173) (lf 1286173)) (lf 279253966913945638) (lf 5436465227) (lf 131407277777063)) (node (node (lf 11208532131) (lf 16912449543) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 1761367) (lf 15906676941))) (node (node (node (lf 918828892453732484) (lf 3162371) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 15033958496) (lf 1400875) (lf 1400875)) (lf 55531042054213) (lf 139103053766869)) (node (node (lf 30238650327059) (lf 3309885) (lf 30238650327059) (lf 30238650327059)) (lf 11879702701) (lf 128106595131529) (lf 9445746397716005191888)) (node (node (lf 14832378013) (lf 13422362629) (lf 14832378013) (lf 14832378013)) (lf 3825655849) (lf 14966972615) (lf 7047258153)) (node (node (lf 95119098552483) (lf 14362001425) (lf 95119098552483) (lf 95119098552483)) (lf 4228341807) (lf 122060220711062) (lf 16040943847)))) (node (node (node (node (lf 1335443) (lf 17248886993) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 117659019165736) (lf 56628540153895) (lf 56628540153895)) (lf 106115691389105) (lf 14564368585)) (node (node (lf 927837191354318982) (lf 3211535) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3020251173) (lf 119861129461846) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 6510338127)) (node (node (lf 10805764233) (lf 3293521) (lf 10805764233) (lf 10805764233)) (lf 31339638579237) (lf 981897982156300482) (lf 59930162520101)) (node (node (lf 12819095707) (lf 1105937) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 6107603027) (lf 59930565173291))) (node (node (node (lf 319495) (lf 2072763) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 126455917625396) (lf 127005875298467) (lf 127005875298467)) (lf 9445602264933595545776) (lf 999920078253801626)) (node (node (lf 3422740499) (lf 3277083) (lf 3422740499) (lf 3422740499)) (node (lf 15906218149) (lf 128658162139236) (lf 15906218149) (lf 15906218149)) (lf 118211393151171) (lf 1008928926708973774)) (node (node (lf 10404368998033204142098) (lf 3309933) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 14027432139) (lf 129757741613220)) (node (node (lf 15101075617) (lf 14362001415) (lf 15101075617) (lf 15101075617)) (lf 68723570810925) (lf 396363501956268052) (lf 68726792429645))) (node (node (node (lf 368669) (lf 141304224653533) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 116560715481146) (lf 97318121824421) (lf 97318121824421)) (lf 13356277955) (lf 68725718556749)) (node (node (lf 10537312403) (lf 3260715) (lf 10537312403) (lf 10537312403)) (lf 12819243183) (lf 3837319128084159971336) (lf 123710025212065)) (node (node (lf 6241361947) (lf 1089553) (lf 6241361947) (lf 6241361947)) (lf 279253416822489110) (lf 6375989323) (lf 130857454854310)) (node (node (lf 1351717) (lf 12080021521) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 47834326425623) (lf 139104127590605))) (node (node (node (lf 253959) (lf 3227907) (lf 253959) (lf 253959)) (node (lf 10994520702001000833058) (lf 16913006716) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681115943859833552900) (lf 123709890928845)) (node (node (lf 10256777031044682629126) (lf 3309887) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 106114751766697) (lf 8560262138234951729288) (lf 9445746397715736690848)) (node (node (lf 8117414157133615939732) (lf 14362001413) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974313) (lf 1712209) (lf 15638257893)) (node (node (lf 125905692565667) (lf 15033171985) (lf 125905692565667) (lf 125905692565667)) (lf 11732412989545260630046) (lf 5973401685) (lf 16040911023))))) (node (node (node (node (node (lf 548871) (lf 16040960209) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 15436226662) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372703) (lf 6510288981)) (node (node (lf 647215) (lf 3350935) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 125357748158536) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 139103053717709)) (node (node (lf 14429708439) (lf 3342661) (lf 14429708439) (lf 14429708439)) (lf 3691421747) (lf 58829979639883) (lf 6778806307)) (node (node (lf 2080595991) (lf 15033475168) (lf 2080595991) (lf 2080595991)) (lf 106115288703145) (lf 114912858317001) (lf 128108608430249))) (node (node (node (lf 73733) (lf 1071986469257216176) (lf 73733) (lf 73733)) (node (lf 88859811084653856798556166) (lf 128654135607336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197744801) (lf 52233044189211)) (node (node (lf 663569) (lf 3178773) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 138552827412566) (lf 4094009381) (lf 4094009381)) (lf 56630687899719) (lf 6376087583)) (node (node (lf 828750302433935496) (lf 3195229) (lf 828750302433935496) (lf 828750302433935496)) (lf 33538930286629) (lf 5436448843) (lf 468429893160960036)) (node (node (lf 8191210140627843104918) (lf 12080701492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 270248416591036442) (lf 5839151123) (lf 495455339820105770))) (node (node (node (lf 1630343) (lf 2072701) (lf 1630343) (lf 1630343)) (node (lf 8486322024707362447494) (lf 109963377180726) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1597507) (lf 53332555816989)) (node (node (lf 10134659219) (lf 3178789) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 8486430125394151096454) (lf 1843297)) (node (node (lf 120407060603027) (lf 3309935) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 14832771277) (lf 61029808136231)) (node (node (lf 3422855203) (lf 15033491552) (lf 3422855203) (lf 3422855203)) (lf 106115557187757) (lf 121510330671253) (lf 16980484331))) (node (node (node (lf 1417361) (lf 770110) (lf 1417361) (lf 1417361)) (node (lf 101716168319113) (lf 126456320278586) (lf 101716168319113) (lf 101716168319113)) (lf 46734143692867) (lf 105181121517887267174711324)) (node (node (lf 117110136283283) (lf 3195187) (lf 117110136283283) (lf 117110136283283)) (lf 12819226791) (lf 119311039013063) (lf 123709890961617)) (node (node (lf 6241624093) (lf 12080685108) (lf 6241624093) (lf 6241624093)) (lf 104465954168982) (lf 14027448523) (lf 7047274597)) (node (node (lf 55528357437477) (lf 12483436602) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401632412) (lf 423386749323493398) (lf 61030076833871)))) (node (node (node (node (lf 9518817198302440767492) (lf 17248936145) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 16912621692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 864796144299327646) (lf 119311441764553)) (node (node (lf 1695889) (lf 3178765) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 117661971955796) (lf 129205167022243) (lf 129205167022243)) (lf 125908377215173) (lf 9298154428528259072156)) (node (node (lf 118209782145171) (lf 3162443) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 12175328519692063703115) (lf 7181459523)) (node (node (lf 6375596055) (lf 15436128358) (lf 6375596055) (lf 6375596055)) (lf 864792845495992488) (lf 15101206735) (lf 15638012073))) (node (node (node (lf 1122437) (lf 811091) (lf 1122437) (lf 1122437)) (node (lf 100616656707747) (lf 12886376500) (lf 100616656707747) (lf 100616656707747)) (lf 106115557105825) (lf 423388948615282762)) (node (node (lf 1712273) (lf 3162391) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 128657491050586) (lf 11611234469) (lf 11611234469)) (lf 98531217785703672605851654) (lf 123710025195735)) (node (node (lf 972878685320429704) (lf 3277151) (lf 972878685320429704) (lf 972878685320429704)) (lf 270246767524986900) (lf 5436448837) (lf 130307766132901)) (node (node (lf 106113677910173) (lf 12483354682) (lf 106113677910173) (lf 106113677910173)) (lf 855787295844155546) (lf 1744981) (lf 1071986469458493610))) (node (node (node (lf 13490266249) (lf 8389361724) (lf 13490266249) (lf 13490266249)) (node (lf 22542605918217) (lf 123157516910646) (lf 22542605918217) (lf 22542605918217)) (lf 6644342851) (lf 68725718605901)) (node (node (lf 1220629) (lf 3162407) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 40136939708425) (lf 436900847076180000)) (node (node (lf 837756402579759250) (lf 3219847) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307680295) (lf 15906611405) (lf 495453140528185382)) (node (node (lf 6644097059) (lf 15436144742) (lf 6644097059) (lf 6644097059)) (lf 103916399665309) (lf 118761551593620) (lf 130307900350669))) (node (node (node (lf 1417373) (lf 141304224555201) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 14228652116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042021443) (lf 139103322218715)) (node (node (lf 117110136348821) (lf 3178813) (lf 117110136348821) (lf 117110136348821)) (lf 1450033) (lf 119311039013061) (lf 123709890896033)) (node (node (lf 14832345243) (lf 12483338298) (lf 14832345243) (lf 14832345243)) (lf 1515577) (lf 13893198023) (lf 7047274537)) (node (node (lf 88255274378863047984037892) (lf 13422960712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148527) (lf 122060287959190) (lf 7449927759)))) (node (node (node (node (lf 1204359) (lf 17248919761) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 12886278184) (lf 56627600613411) (lf 56627600613411)) (lf 106115691421873) (lf 14564384969)) (node (node (lf 1433759) (lf 3293453) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 126458065109076) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412670170696942895236) (lf 6510338139)) (node (node (lf 10134659209) (lf 3342667) (lf 10134659209) (lf 10134659209)) (lf 3959840787) (lf 129206375243971) (lf 59930430972003)) (node (node (lf 12819112095) (lf 16912523388) (lf 12819112095) (lf 12819112095)) (lf 34638710399003) (lf 15101206729) (lf 61030211084363))) (node (node (node (lf 1105927) (lf 7047159865) (lf 1105927) (lf 1105927)) (node (lf 127005875314855) (lf 119858847760436) (lf 127005875314855) (lf 127005875314855)) (lf 141300197695665) (lf 423388398255423514)) (node (node (lf 3422724115) (lf 3162395) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 128657893703776) (lf 12685025453) (lf 12685025453)) (lf 118211393167559) (lf 123710025162911)) (node (node (lf 50031738740763) (lf 3309923) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447589) (lf 7315497029) (lf 129757943210148)) (node (node (lf 12953329821) (lf 13422878792) (lf 12953329821) (lf 12953329821)) (lf 68723570860085) (lf 51132995510293) (lf 59930565189677))) (node (node (node (lf 630801) (lf 17249050845) (lf 630801) (lf 630801)) (node (lf 3837174991453258285064) (lf 138550679928886) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 5570650179) (lf 53332555767837)) (node (node (lf 10182836931262867980292) (lf 3162411) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4058562945784431853606) (lf 3246987285079943315464) (lf 123710025212121)) (node (node (lf 2214830107) (lf 1106053) (lf 2214830107) (lf 2214830107)) (lf 279253966913945622) (lf 5436465223) (lf 128108608413863)) (node (node (lf 11476967587) (lf 16912539772) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 52232775721031) (lf 15906676909))) (node (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (node (lf 58827026571307) (lf 15302393956) (lf 58827026571307) (lf 58827026571307)) (lf 55531042086981) (lf 121510733455517)) (node (node (lf 47832446984211) (lf 3162431) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783081) (lf 8560262142083443769540) (lf 8302034753247350751392)) (node (node (lf 12684861589) (lf 13422862408) (lf 12684861589) (lf 12684861589)) (lf 3825639465) (lf 16040714439) (lf 57731139051561)) (node (node (lf 99517145063587) (lf 14362484822) (lf 99517145063587) (lf 99517145063587)) (lf 4228341791) (lf 1777753) (lf 16040943823)))) (node (node (node (node (lf 1597587) (lf 17248886961) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 119858042454056) (lf 56628003266595) (lf 56628003266595)) (lf 106115691389089) (lf 15101272265)) (node (node (lf 1187857) (lf 3244303) (lf 1187857) (lf 1187857)) (node (lf 4094009387) (lf 123159664394326) (lf 4094009387) (lf 4094009387)) (lf 47833655337027) (lf 6510338079)) (node (node (lf 14563942551) (lf 3342673) (lf 14563942551) (lf 14563942551)) (lf 31339638579221) (lf 1053955576194228418) (lf 55531981545509)) (node (node (lf 14966579355) (lf 1187975) (lf 14966579355) (lf 14966579355)) (lf 34638576115739) (lf 5704933443) (lf 61030076801099))) (node (node (node (lf 581639) (lf 1925339) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 128654940913716) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933595545760) (lf 1810525)) (node (node (lf 5570224147) (lf 3178785) (lf 5570224147) (lf 5570224147)) (node (lf 15906349229) (lf 138553766936676) (lf 15906349229) (lf 15906349229)) (lf 127007486173379) (lf 1008928926708973726)) (node (node (lf 87421711769747) (lf 3342701) (lf 87421711769747) (lf 87421711769747)) (lf 103366442524836) (lf 13758980293) (lf 1892455)) (node (node (lf 8265006124671624773776) (lf 14362402902) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570810909) (lf 414377900465750036) (lf 68726792429613))) (node (node (node (lf 630813) (lf 1153060608667254972) (lf 630813) (lf 630813)) (node (lf 101716168335525) (lf 117660227125306) (lf 101716168335525) (lf 101716168335525)) (lf 13624713411) (lf 68725718556701)) (node (node (lf 12147925139) (lf 3309867) (lf 12147925139) (lf 12147925139)) (lf 16040468655) (lf 3837319128084159954952) (lf 123710025179345)) (node (node (lf 2214830101) (lf 1187973) (lf 2214830101) (lf 2214830101)) (lf 105015777091735) (lf 7449731147) (lf 1071984270166769830)) (node (node (lf 29139809902627) (lf 12080783412) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 52232641372183) (lf 139104127590573))) (node (node (node (lf 385031) (lf 3252619) (lf 385031) (lf 385031)) (node (lf 10994736874783114616866) (lf 116561655005256) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 112713432342723) (lf 139103322218709)) (node (node (lf 10671546515) (lf 3350935) (lf 10671546515) (lf 10671546515)) (lf 11879686313) (lf 8560262142083443769480) (lf 9445746396616225063072)) (node (node (lf 1302559) (lf 14362386518) (lf 1302559) (lf 1302559)) (lf 12416639157) (lf 53331750412361) (lf 128108608659657)) (node (node (lf 125906229436579) (lf 15033573472) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405495) (lf 53332287348809) (lf 131407411994831))))))
set_option maxRecDepth 524288 in
private def p2397762 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bc61fc1bd12e113962fb86f106de30fc4b0837709ca259261fc0f30bee17c42f785750de20dbc4ad8953187e1b9435b812b013a03b44b2837312e231164b48c43880a310656f836a987f03cc2fb85f10bde15d4378836f12b6254c01289850c1625d4259804f025e04b40b8819901da03840df809d12ca008c213822d06e60dac4b44c3d8ff61d6a378cc3d0de225945c7896901e62dcc4b68bd712e12d3e2f885ef0aea03cc5b98b4e987b1bc44b28b8f12d20e0c4b84c3b8eca1d9c280848f131130e6079802b0052009c1988257060e084c4b48bad06d930de3d88734986b1f8c4314c3388ba1722618c965005600a4617c385171a25a25a8c0f3005600a40138b4b06622dcc12b830712da084c5a88968985b1e144134c2b84261d8a614c5fd173d309e3c687871815307e34a86ce981b03b4079895b12a600942f885ef0b9e1734271857508ba152c36d84c7092a1e042728051071204a40ba8c0c9837081c39b4c15891e174a378c6f10bee305460d8b9f12f203b430d861d130a25d460e898d184e307c4b44c2781e60da4109823712c21de45c14c2584260d52611c3f31761307e60f8340984326443d98988983f2ec44b883f3078a25b260ec02d004e1db459d4c1b8bee25f430a8611130a25e460bcbef182d303e5cf897c9787256c4a98b37130217c42f786bb0aea0272378cc1501e61bc45e18b9f12f203b4095897108660d025e1c0f3005a00a44be8c0f12f22f0c2e089850caa305e4ca886d12e1303e07980ed025617342f781a90c7e1b7434986cf13091bc660a80f3181e25f430085fd130a25e4076812b0de21732607cc1501e6305c60784e581e6256c4a9802501da04b42e785f109ca014260bc0f3182e25e43038609130a25d460cc04f025e1b942f74c1781e603b409685cd0bde013c36d89750c16261260ac38912e1304e3ba89891823123c2e74c0f92f2181c4c28bc110d626044ca859d005a00a432585be981b06640df4b4f92da2d3c1b34c0b931a2d744c44c0981120ff4450894511f523c64a788f0980f2dcc4b64c05840a1e2c3e2873696971dbc3bc8b4a978b15645e24c03870e2e9a5bec38716f9135e2be84d696972d2c4c64bef805a00a45f74c0187620cfa5ffc3c5067d2e4e10e8b9297fb0e1c181843a97f724cc443c089110e22925fcc3b707452fde43385df09b52fd632a864117e7265441d898097e311742634bef8caa17025f6c7d500e92fae3f7886297d31f144134be7840a2c825f2c48f0e692f8e3ec87db02e201d25f0c7d910592f7e3ea882c977f1f645df4bdd8e021d225edc4a717b31c043a64bd787fe0d9a5eac2370eb92f4e1b7836697a312ec3ad4bcf8fe221925e6c2e701392f2e24e874897931a943f58868978f1a743698bc58ab6218a5e1cb3713022f0635785ee977f1f6c03a47518fca1d425dec48b0b912eee1878354916f253445b4bb990ce15944324bb7811204f444e8bb5929e22e25d9c3ed17631a644334baf8a22118a5d6c3ed10cd2eae350886697530f5c1bd843e974f0c0c2214b9f805a00a45cf4ba5846e26325d1c7090e952e862488074973f166c2de4b9d890a17225cdc7df00e92e660eb8292972f1a4c4314b95898217d25c9c76f17052cde0168029166d2e4635b85ee971f00ac0148b8d860e0cc25c5c69710cd2e2634985ee970f0dec1b34b8596ee1d6a5c1c02b004e095a5c0c6bb0be92dfe349886696fb0c0c2224b7b8d6e02725bcc7e30bea1a4c4344b778fc621925bac3d900e92dce1848b71805600a41984b6f86fa0da25b6c4890b912dae3e9873696d31c243f2874896cf19fc2e44b65870e08141354b63870e2d861e28b5e96bb1c045ae4b5f840a0cfa5aec02d00561c9a5adc645109d2d66252874896af0b444324b5592b200044a880890456227c5a9c94b11a52d461b68b4f92b6254c205840901392d362f0856310c52d2e4ba8b4989762cd25a3c48f0a012cce016802b005212ec59a89790b7a20bc3938b32968b12742f04b4389761d825a0c02b004e096a59fc89f1217252c4854b3d8e1220d259dc4a709b52ce63f2886496630dec5984b378b3a16f259ac60f0be12cce4c4877f0ec12cbe0168027165d2cc61eb8444965f136c2ab84de91bb251446e4b2d86120edc1964b2b88ea1c9a594c7010e492c9e24885c5068a0f54592c3d300e92c8e2ce883496431cec39b854d0fae01d258fc73b0e6e15342494b178aee2c5a58ec2eb16371fec04e4b198e061ecc3d24b1785d6027258ac7030f592c4e06785ba962307741964b0f83ba1cf2586c21d06a92c2e43c800e9613034c2dd4afb801e07ac57d46798cf201d2583c6170be12c1644e8b0380c621ec4484b0190ee034c57fc875001d2bf60078afb80c621d44a6888e95ef2bdc44d4af9921e2bde4a6891895eb1d3455a4af3894e1d22578c887123d2bbe1f9886495db12ec2f64aeb88ea2a12574c51908c52b9e110822315cb003c0448879129e2272571c89d01112b86187883495bf08cc04e80a901562b761c2812e95b704242f84ad9846e1d8256bc0ed0b9d2b3e5668a45159e0dd41028a1695ab17dc56585c9091e2b4e5698a9f0c162a02569c6010c062a12568ca470c06292a567c36f067e2b365228373145d2b2e5648a8f0c022a4a564c6070bfa2a7a563c031019205ac0a7808b00e9) (ReplayFast.packedGroup 6 0x1abc5fa898496a325c41c48bc295bf17dc4b886dd12c203cc4ad8953004a2b7c4ba80510ef2182c4c281bd188e17bc0978693071230e44b24adf8bee25c436e896101e6256c4a98adf06ea0ddc4b48965170e101c202809d096e2cd42f989790d6a181c4c24adf8bee25c421c80f3005a00a456f89790c0e26145e081bd130216742df863f0b2e1bfa58ec18d06a62d5256fcadf0dba25840798b49166a263425b8b1d16a225a44b2837f16f5304e30885f0981b1ad437a4bf38c3a03b46094be78ede2d74614898912f2123c56bc61d15ad2c6e3fe8b1a978703cc30b8b4f16f71b744b0876f0dba2584079802b004e2c744b483690426095a5a7c98d169712ec2f84b1d8dba25840158027043a095a56fc6170dba2584079895b12a61d945a5876f12f2263430384bb130a1d6c2f987fd0ff62dea36ec0f3169e0dbc58e896506e625a456f89750dba25f43018c50974b03b430d812a969f2c744b28b8f12d20e1456f89750dba25f430180f318a12c7656f89750dba25f43018439005a00ac013838b12e22c74614897901da307426f898d0afa0c0c3c2882d189208141a14b1d974a0f540db8b7c8dbb1b7430889790c2a26142fb8adf12ea2f0c5f78bf28dbb03cc4ad8953163a1b744b28be7169e0dcc4b889690be217bc2ba86b7188602725a7cbe70dba25940798b8f169e25a25f3cc410dbb03cc58e8bc113022b7c4ba86dd12f22f0e3048b36974b256c01287650ee62f9c4c446dd87162c7407980ed0256173436e85ee963b30344b2898515be25d43058bc301e600b401385f1093a2e941b9897112d22c7426d4ba595be25d43058bc3093a2b7c4ba80f3171e2e946278968981b26146138adf12ea182c0798c0c984f2f0c079895b004a03b409585cd0b9e17bc0ba854b033201d40df820107a60d1a5e1c36f071630c256fcc4512fa314c56f4b65860610f256fcc4512fa305c02780f316ca2594617812f187e2b7c61380f316ca2594617804f025a03844b88c5906e625a461d8481178613f261dc953004a30ea5e1cb6512ca31144be8c2f15be2614300804f01e604bc4b881b1035231545e1898d16ba1b4c4c4857d168d31660798c5895bf03cc0278b6512ca30bc09680e112a600943b28c5b06e625a456f84fd090230ee607802295bf2d944b28c5b06e625a402780f3185e04bc4b881b10eca254c62a898d187615a41818adf04e1316e0798b6512ca30bc4b88c59971e25a45eb8c0698ab256c4a984b9013a08d413882df0eb931165b28965009e03cc4ad89530c2e315409785f10bde12dc0cc809d12e2311462bc373171d31565b28c4192ca30be015802906de30ba5b2cb6512fa3104629c5f70c3a2e7e5cf897898931ec4395898898832d944be838b009e03cc09680ed182f30a44bc4bc3837a1a644c24b6581e6185c2f88c4101e6013c1c58617025a03b44bc8c17130a181c06f84bb131a2f0c5ae809713121e345b24c4181e6185c2f8876501e6013c1c58617025a037c0978b65033217ba60bc0f3009e0e2c30b812d01be04bc0d98c170eca309a60bcb6509fe1b8c2f94b6592b6254c01284b70966027401186f183ee1396116826e887303cc4ad8953004a1bc41b784e516ca25e421c896106ea0ddc4b4896512e22e1c2138b9f12fa31040288c17025d31064ad89530de210e44b0837512d225c4079837712ca2e1c2028407013a185c60cc4b70be110e65b2897909ca03cc4b88b9f12fa10e42f88c178c2a31044c24c0f845e0da221cc4e516ca25e421c89650de20dcc4b480f306de2e7c4be8c0f12ea12745d28c4e963b03cc4ad89530eca1db44c682370eba0dac2038b1c981f10e44b28617183110e65b2897909ca303c5b2897909ca10e430a8c17130931065f7886d132910e65b284e501e610e4606c5f112ea12745d2898d098231044ba80250eca1dcc4c48205163d2e963b68c4088731bc41b780f3009e04bc09680df0be2013c378836f12b6254c01284b70966008c0fb8971087206c4134822d01392d96378836f01e6312427286f106de03cc5b2897d181a186c30e898512ea2e944b28373183a25a44c6823717660daa5d2cc0d0c3a25d45b2897d09ca03cc629896916de30745d24c538de20d34606861b130a2d945d8897c988300b401384da981b2d944be84e50de20dbc0798c4112ca0dcc4b48c0d12ea314660e8c4f931a313611b8368981b1bc46208c0d12c931061b780f312b60094076812b0b9e17340ba854b00ea08041a14b658de20dbc07986110bde31044b280ed16ca1b940954c4181e618442f885ef0aea127427286f106de254c016802706e625c44b48c1912ea310409580e101d6136c4ad8953004a1d943b9876d1312263459084c103f2008a620c199084e310260cc6f1181b0dcc4b4897106de03cc027812f084e0d9a5b2c0f30c2217c42f785750de20dbc4ad8953004a03b4606812d0256173c2e6804f033205d422e854b013a06fc2638495087208d45b244e58de203cc4ad89530bee13944bc86070bfa18244c2897d12ea30644b0837506ee25a44b28971170e101c202809d18971ad425b85f2983313944bc860912ea17f44be8607130a17dc378836f01e63062272c5f70de20dbc07984e512fa1804301898512ea311c0278c4992c20dd41bb896912ca25c45c380ed08360d02623c36f01e6)) (q (ReplayFast.packedGroup 6 0x22744a788b9122233ac4f9867f198a283a675cc7b0b720564294813b0a1a0e7c3cf883499d30fb44344ce78efa1cd2672c0f3024d338e3888834984f27ec032806913fe1a2c346861113ee18744f7863f0bee168c34a85e1094e281c613886d13d5309e2fb80af015a309c3b2877d14061b3443185e1099a1f8c41487b10f8e21443954c27815e02b46134ce18f16276a66fc5a30bc533763f1882899b71f944314cd98fa620a266bc3f310cd33562d186950bc5334e27c89ee99a303cc1ab47538e6a1d4c2314ccf83d2276a666c0f30bcd332666489da999702ac05485f701da0e240984cc99766281a663c3b710a5331605780ad10c6330e4258cc18fc632fe3d88828997b0fb465dc3b1087532e605580a906de0dcc4ef8611196f03b40984cb58f62212a36bc6d7141e1a4c31f80af015a023c045886310961f8c3d888290db618e43604cb387fe279a658c84114151b5e36b808f011619d433f86c0995f1c243a44cad888227aa655c307065932960678ca4995304246094ca781da0e3a652c4650b9d328e0f48b288daf01a403286d70c721a2a64cc1e90e4d217605780ad105621744134c958f621c8a59fcb3f0111324610e874a8daf324435789fb13e6167436b86930c7e32644ef89eb1942278c183862f106a3254505879f10c5325641c8c94994302ac0548c9f82120e0c0974c9d815602a41b78c96993720f44f34c998db6325442d883d13d62cc605680ab011a022c59884130881325e084812e966302b40558b30992b324403480650d221abc3474c938b363062648c08f011618e43624c8f815602a41b7812e991b07a419a4c8b8bfa32262cd85e2990f033c63d4c8588ea16e2641c7e3104d32062cd85b898ff1dcc5954c7d88ca16f263dc59b0b7531e61878c778b3620d263ac23d0ec531ce11e876098e31674637c6410b7531b605680a90eca1dd413989da98d31a644314c5f861e0d5a62cc4a70e99311e05680a9046e09a2570c3cb13cd21fe1bd844490a321fc4ed885103d231a44ef48d388e61c8a43bc5a515fd21d6284863690a3077443f89db03d2277c42880ed0685214662f887f13b61dd40f489df03c2079c0ee8a0b0bee27cc62d885113fe21d46238c5890eb282c43f89db03ce07840f489df18be1dd44f98c5b10a21c0c2cd81dd10ea2b84507487593fe27cc38187b3185e234a428c70313e6166c0ee85f710ea16e42dd8721019e0d0c1a28ae10762214450748758e06166c2fb899b12b6027c32a8657141e018c447887710ea2b8462c833f08de0f4400789e718d70c5c41a4ae1824a0dfc1a28ae113c5317e43f89db03d2277c4fb8c5f18d30e244f54c6793fe319632a884a98c721ac42f4c618f66213262fc87f13b61dd40f489df03c2079c0ee85f71416266c4ad809f0c2e184430a89ef13e627fc23a8c5b0686033c2e085bd0cae31762cf85a115f9316e38187b508ee1c8a62cc59b0b7a033c1a14ae187a22b844f3487f90fe281c0ee80ad01521e141398c55871a27aa629c3ed06d921e64a78878961703b4310487b90f611bc5854b05960a0222628c6930d9d311e23a88d38c3e27ba43fc1dd14161c0c3b38c4713be078c0f587e50496266c4ad80ad0152027c3a58749042609b43c789ef09421294431886505a20644044889d113e21ec43f887911b22444469800f044a0c341f9883504fa16ac627c7ad0f4e14b42854c479416311c624c38713d5311e38180ad015209a41098c458fca1d2a621c0f30be931062cd86990bc130fe11b836c987b223c0314c3b815a02ac1b7837308760ffc4f14c398762213a618c3b7109d30be3b98bf6984f30d44154aff90ee2bfa60ec3ed0762110260cc4a70bc12fde23a872297eb219443385650d3e2fce04487f3114624c44a34b0782122c1a5f3c78316361d6a487c94d121d0f9622f853f09310f8e1f2806f07c52f7e0ea836106852f0e2ca8bde97670e0411b827096eb0f6c5ba4ba58a92151439a4b9f8ffa08ec3ae4b9387020d925c7c1bb0d0a1be25c1c4c318792dee2a780750d0a1f825aac54b09252d462608b510eb617d43fe87fb022202725a8c02109821d6c3b087fd04812d3e2a5849895bf17bc27385f48cf706540d084408cf319ec33c46dd8ae6159c4154439871a06f4097405981e625c436e896100b20ddc4b2837512d22e1c1f68b4f15be25f40168027087225d43bc8bf6887303cc4b886dd12c201641bb896506ea25a44ad8953170e1014203809d07da2b7c4be843910ce2ecc3498985037a162c599c61f0df92c761eb8340919f12e43ad405980b22594599897080b32b7c4be8b4f0dba258458e89750ef201644ac802b004e00044a8825704b6307459782c505e2238443b889b119e022407c822a963b25c456f897d169e2d4461489790c3a0e2407980ed025606f44c281a90dba25845f3802b004e095c12d82c5178e2c745d84b518dba25845a78adf12fa2fcc5cf4b4f92e20e2456f897d01e617f43008979130a06f45d24b33971e2dea56fcb5515be25c436e896116a225941bb8b4f16662dee4b4838318b12d4630b89710dba2584079895b12a62d441ba8969170e101c2028c1901392cce0798b93170626341098b32969f185c36e896101e61dbc5a74b5592ea1b744b0877915be03cc0168029004e136c24e8c1312f2170459b89810bea) (ReplayFast.packedGroup 6 0xfec6d4c69f10cd357e5b08a951abe1ecc6b34d5f9526212c3228d5e9b4f0fe45824da5860e0dcc6d1c3bf1b42213a588cb110e7136860b2832e912f018c49888969b3f1a842d185e09b3b20bc3914d9b8c8a2a426ccc8250a9220aa6cbc0f306b122961c688a49b2b36345494d9398860d626c8c1bb0881363e3808a9490f321e40074d8d984e357a482c94b1209362e16382c506a936261d88d87819e0cba6c2c94f12052296181804f114a1b74524843d07620f14519830706e60cb40ee878f04e535fe0278126914b0c0c4524d6f8fc62f9e24e875a914b1b74524878f114a0ec41e2843314660c1c6ac832d03ba2bc60278272914b2f9c36e8a491afe175426589f1137210ec0d48d6f10da21c454d8a9318d21a645e38d4b17620b5436986cf011219644528af10b0535a6027827097cf0c0c6b48a97137635fc2ea878f01e627cc4388a931596361434c87e31ac6179c0ca849d17cd35a66bf88711ad236166348a929aff2a3c4f989bb1afe2a5c18187870976185c027827109fe08d42f885ed020e15ac04e4d8384421c343a54d818b221bda6bfc9f312f635f4181878f087a0ec41e583c9078e2a6c03a8593109a1ec44164d7d90e22a4c421884115222a646bdc69719b52bde2c18af7011135e623287269aeb06a43694d6f8bee2b2c02784389adb35bc3a44d618762213236ec38106ca08dc54b86dd14fe1db41c08365042608dc54b8d6d0e961c246b346dd9ac22a3c4dd89f307020d941198bd7022202744bd822f021e008c25e8237152e35d43b287670606163454a848308c613dc2b986dd0a32184c413886d15222a4c3d88a9b1aef19144254d7587020d9411b8a9712f626ec1178d61151e27cc1198bd7022202740878023097a35d41098d6d0e9535d63808709152a2a642418d738a36118a6b6c3811ada0d926b8c5a3152135be41785e49ac30e041b28d611adb08dc6b5ca971ad31f946b3c8411531359643885971055358e4f9897b088610ec43683b107920f1c54d884d00ea1ec42c988269ac3218c3508d5f90862a426aecb611465356e24687349ab30dbc1b98a33078a10ea5f6c7d717d924264a689089aaf1c94395870508f1355611b83649aa70c3c1f983a29aa32bbc522440f847a0db2206c40f012e10326a7c4a70bcd353632d884f02c21b3a6a5c3fb0d56219a6a4c4c50ad215dc4134d4788162c5a6a2c6890d0e01d26a1c6830d0a01d26a0c42d08360d9269fc07100e60f8269ec1a5082134ee2fc8c809a731d9c3a64d37880e04141b34b1f963e34d601a873a9a6715242cc4bf78e022fda698c1f90e6d2f360228bcc9a5f00c401a85ce8c0b18142ce8c849a5b0adc1f04d2b86120c1c5214d29834217d2693c7010e062b02692c94d1135348e22f851e9a0300c401a85d0911f281c42b8a0f14062fd4374863f111e27fc33589f30b3617f42dc847513de212c3c18d00911f215c5078a0317ea027c4ad863f0c021a64427884b0d9a1b3c6348bb102c20aac3d987bd178a0b5403187f3111e25064a689409a43022407d88a1128a22d268fc309065934763d9884a9a37084c3a64cd3815e02a424e84a719a52fa605780ad0fea2fa264cc7010ed632625fac9f710ae2fd268cc60f15d9344e08485ee99e327fc33589f297eb283c6788bf500ca01a467c869110e618fc42783b11a26279c61889df06f6345e07683409a27210c3744cf1941e1ba405780ad011a023c31f884b0f6232e44148cad907e200a5faca0f0c7e2fd405780ad0156212c42787b1076220a43f1886507da32b265cc0af015a1ec4414882d0fea1df468b8a0a97eb278c507806500d232e46788d130dd219ac4ff863f1096343c3d8873f133602bc056809f07e60c3c57783550fc60b4c4138bf50efa345e3d98a0299a30fb46684cf193c61ba467883f31a1d345638487e5192132e603280691972344e67c869099e333c45034d0f9086279a678c6e910ca1f946784d07860e0dcc1ab4cfb88ea1352678c83f141521761c6843a90af20ec374c6d7015e02ac03280690dd22174345868f10ae1bf2667cccf066121766788a0319f619fc4ff86e913f61b5c4af80691a0e343c34b89f70bda17bc26084bb092a173c06788630fc621743c289db021203b44f189df19720c1c688c1e90661343e67d867f13fe27ec4cd809f0c7e168c34a860110c618bc31886cf10ce178c2af818702ae0b54686c0891142342e4a288c30355342605780a9133e023c27f8501090213225e5cbcb0bd9341e683885719f5341e6838a069a0b02bc0568d049a0f33ec33f89ff13f602bc056869710c634163f187e510521f1c5054d0399a217ba680c0af015a1ec43d988270fea282a67fc2310eb933ee36b86e900ca01a434680af19f5327665c8c9d13c533f620d833e99e301940348cf10d1a1b5c05786e919f702ac37e8cf990e227aa678c85719e133de1b7813099e7168c34a86010bc133c66788cd8968f02bc0548b4699b302bc0568cd899e31f8c37489fb0dae02bc0558cf319e133d63c48be499e721ac37e4cf193fe309e34b88628dd3309c374861513ed33be10287810e751ba64fd86a10dd133b63c4882c99d71c0c3924cc586a61d3a44fc89f011122e625385e48dd3309c4fd85a30dd217dc4cd809f0c7e18bc318886310ce17842f182d50ac6063422880bb0112))) (q (q (ReplayFast.packedGroup 6 0x24de4c78936926b262c49a493192c624c2493c96f124d24964c18924813b257c04e492392be248a490c95d124101060178040806f255401b48ff804a23fa028c02f00a1009e05080268097028402540278072009a025c039009502764ab809c8037006c04e40198032027200bc0170139008e4df8022934726ec011499f9366008a4cec9ab0045254e4eb8022929f271c011494d93a6008a4a5c9b7004525164d38022926f273c01149359396008a498c9a30045249e4d78022924b270c0114923933e008a490c99d0045024e0498022812302440114047808e008a022c045004501060208022806f00dc01148ff92a6008a04ac0950045010e021802280c723fc031400f91fe003a044c9310111220e4988882923b24c448e491592622452462c931118922564a28894910b25144424881928a2202489c94512251c4e4a587129133252c44c487d929621f2465c94b119522ce4a588b29157252c455488d9296223218cc94f063124464a7892691ef253c48848d9929e2362464c94f119122a64a788a89143253445048e7929a23da46bc94d11ad22be4a688ae8e2724d438948a3926e1c4a2d6c9250b59228649085ac9133248c2d6431991ce0c62044c8a301112256450808880c7226403148939126018a442c89500c5003e442800e9107220c00748819102003a43ec87d001d351e3818b22964f00d45934d398c06353a5fbc76917ed2d4600d8b5095cf00f45734d37808e3522699c7011a712cc61eb8b308ea31c243a84d23808e351a651c3831a6d2e3e3b58ca2895f21bc5c740fd807603f2178c0a505e106ae05181aa81b300a406c41f1805607c20f6c02b03d907ce01581f283df00ac0f740fb807603ea113c03d044d089601e8224845300f4114422b807a08aa256c03f095911ee01f84ae88f300b423d404d805a11e2013c0270099012e013804a81b700a406d4585814e16122c1c0a70b05035e01480d697e302bc6994be98efa2fa25aac04717e12d3e01a8b54963700d45a744c9808e1322262c0470989131e02384c6892f00d424b4051808201422ccc0af0b3103c601880f0860b02b41824b17808e2c5a123c045048d090602282408227010c0894493806a124a108c033042106fe05581be848b01141224249808a0922121c0450485126601a8498892b00d424a449b806a126a107c033041d082e019820a841b00cc106420980660822452c53f1a450f9601a83e4913b013c097442d885a26ec4f98401080602744528d6b06062c6c3c2889d105536fe26187629b5f06f437d4d95894e367a6bec1bb088935ae21683ed1ad621926b1c1b7088935662bc856b10553096412856d105922962168871152622943c289f31376100c200809d07da2e0c5d88a8e96231f8c612875c914b35f454b489b809e13fa36ec3ed10c910b6181842c88fb11743b0442d914a29fc6ac8a97085a11f43b286dd149226ec4f9897b11361dcc54a87fb16362c446b1838714660c1c6ca83b107920f1c1968bed00ea077441685450e7136564f9897b088206bc0da8bed105a2e942cc4d63885a229453f8d59152e27cc4dd8b1b113606c42214b6187f2219249cc04f026110b6216847d0eca27cc4bd889b127229fc6ac8a970ee62a54181882510562fb41e4844103762d845c18d329ab31db423e4939885a11f43b289f312f6210c5488d5907920f1c03a893917a22a3c6aec6a110c524e618189389ab30c0c44d877a96c32a4c6348a8e96230dbc1b98d5c92731d944f9897b152e1d9c2c98a9517da209a44dc42d10e23652216c30308fa10b43f1876511360f244f9897b078e366403a489d8ad21d6a44dc42d0ef70e3421e442d8fc611f43b286dd149227cc4bd83030ef60ec41e283c9085a10cc1e38a331ab201d4183889b14fe1dcc54a8bed104e1514588489b8fc6358a3bdc86d15361b745248871152627c44bc89b90ef60dbc1c38a33060e36ac6d68d67112336cc3f58089113a253c448889b1b5d1dee23e877b0ee62a544388a930c161db44368a9b0dba292418189f112f226e421d8b61035228cc18383731b6636ac5e38dad01122274451894f126222444a38daf0fe6226e3dd87b900c51dee36e8a4910e22a4c4368a9b06061f8c23e876514fe210c4208a9115321a5c32287e50fda1fac54b877b0eb610ec25d81a915961b3a3bdc24b13e225e44dc8387146636ac044889d1136253c4a68891127236bc3d9877a9b7b123439c4dbb8b462a3a6dcc5950df5342e3e487cb00e911f61c68d0b08fa2a4c1818da69b6f05944274da7837a110a23ecd0b0dba29244528a7f13e225e44dc89f312f6182c181843d08860ec41e283cb07920f1c0d48a33153601d4183837308fa0cb44268525055236ac6d98865178e369a692cd25011135b62538d6c9b1b134c2f34caf894e32ba685c38d10e22a4c6858d8c9b6b06a436a4d5f85520cb2685c6dd149221c4549886d1536229453f8dab060627c44bc8d5f14660c1c1b98db308fa06a421d83b1109a213c19686590552240e0318d0b112911f63058db3060e0dcc6d687e31b56092c4f8897913722f1c044889d1136253c4a68891120622246d787b11b6a2a543c588270afa1b5432c804b09ba137c224847c9b6b1ef43df80629b67196c6d8c3bf109d36be426884b077e0ef432c80629b5b0b5416983549b57) (ReplayFast.packedGroup 6 0x20943ae8737060208f41044e339c6619043e988230afa1b3271bcb450eb538d671a8a39146e386c7064e35861238dc2d18e35106a178443187410efa2ad271bca910b3620d42f088630e821df45564e358612168c4338e3507ee0fd439f8b3d107238cc4e88a0902ad38d6184886707ee0fd441c877d1c6628144e681569c672a4454b8a990b462cf2718c3f3161938be1f983569c5b15dc2624e2990722a2a389c5af08b21c546f2871315622ae45208aa71452168c184845510691c4e3898a39146e28bc4b389df107228fc70d87d30e6e1cd42488b7510be309c6a287e3056a209270dcc270fca1df451e47139bca1c4c43187e310722a943f28e1b15451c4e6f28e290e26218c3f18839144e1c2470d8a248e2737943898e289c5712242314713905e1c5443187e30e262aa43008839155e1c2455685e11c0b1df45f3471386ee2dcc43383f507ee218c41785af08aa27144fe8839156e1c3c388879f0fd618dc44f813910f911561bb8b7310ce0fd41fb8863105e18042f085e31c0200fc22a87410ac6381c44f81df1c0a1c4a714c3091c52385c50f4e29861220d42d185a50b4e26044e089f910ce218c1fb83f50fc620e455787e50fd62ab444f877d10fa1d740ef827b1c43084c0e94e1b8fa61df439a88230eb6123c2488e0f8ad2166222ccde5072211647078abf14762aac55085a306122acc50089c9144626242d78601106a17842f1886710c6158c22a818d07ea227c703883903be2af4702c87d0f3e3812707c39108b216bc6f28e0f15622ae45208995154e28a42d1860103d2386a707cde51c1e28744be89f5137a28d41bb877503d20c2441c832d10ce218c55283b507660fdc1fa87030fd638563928ae30f6a2c0a707cde51c2a28e44b289a513ba28dc4e385a31c1e309c41a8315062e17842f188670ac606341fa839f113e18dc228887c9c2b37941848e151c4226044e089f9143e07a41bb877510722abc392832d1c4f219c43187eb0f6a1edc1da8e2587ee388e1fa8b049c430c2470bc5a31069385670a8de50e06385c70fc839155d385e3818e171c3b20e45134e1b8bc2178c70388669c2f18040f48703105e16bc41c8e169c330ec41964e1790ce26442f08e070bc538561848aa90b4620e455b8e138e0620d2708c0d9110222b2707c7031c1b20e451f4e0b82722bf2704c8ab1125381e0c68e01007e0fd44318563112a349445688c31c0e18c436781350355381e18486470c8630f41d9833301660362702c0bb0c6d2cfe01f83f510c6158c59f847a9c03029c05186d288b311641f68e009c0727ec00d8017003224926fbc981138227e450f81e906ee37da007c479001e241a700cde510cd37fe18488349be337c409d4dfd87ea055a6fdc3f51a4137e6459889e922706ac2868913118537de18488350662347c382870701aa034c1d98aff187a37a63298de788ee16e22aac701106911666f28acb08b2298c52e89ad13ca28b45308a5f0c8216746138c7b0c6218bc2f188670d9a0354069855488b337946f38de907062b2c22c4df5917e06aa0abc59d0c821b343678bc5112a230c0d581570c61116622c8a6314ba26b44f28a6114be19042ce8c270b7618c431785e310ce1b34367815f016a15560c3813b0aaa0b546f8cbb515c5116622c8df11442288c50d8a11143a287c18485a3134225844ec886707ee0fd46f9c641106a16ec318862f0e0a1c1c36680b50aaa2b926f8c377146628e451b86410b3a309c3188867026e0fd46f844599bce219c43183f707ea37c41848b7308b228845118a1b13b2268450e8a1f0b461784320862f0bc620d42b185b90b76112c059870715c937c65198a39134a277451b8a350c8216742f085bb0d9e18c42b1815f016a2b8c45480d688b3219c1fa83f710c60c246f88a95139228045598aa11556168c2f08641106a18bc2b186cd08b21e7c2938ae311ee14326f8cb730612219c1fa83f70eea07a419683b1076a0ecc21f843d03520bbc12a825b042600f4050836b01e637c45488cdf151d37c66f78aa9153e16742f14def8d9e2f1c3298b049bcf379c6f6ca1706ee28ba6f3c86714de285c5178a7514ee29c4539859b1bcd37ae6f5837506ee28aa6f5ca1106e6284a6f4ccd710ce29245258a4f142628ac5288a4d0b360ddc6f3c30903d2190419683970c6137966f18aa90d422a7a6f1c6970d322a726f0c56b0aea13fa6efc4ef09e6209a6eec0ef07aa0d026edca550f6629426ecca210c1628626ebcbed00ea124439e4dd585ca0ba40ed4dd384761d8a6e8c7830eb5373e2ba857108c5373602380430be1372e2ba84c8988b1c246224dc79b8e29626e4c3f31489371e66b8a449b8b349c6e1c7b30e4537064a689351ad71c0c3914d35806634d235fc03300620d0a35ec6bf01321af26a7c48b09f135260548050939f08541ac49ab9356273c42549d78b9e05e42e449d3821e0d9a4e7c84d076e28e43228a369397253c3008022936f00744db49c79472180451a49c380e2053a4dfc047008a1d8a4d7c1d7135d26ee0f48b2c936f039c4d9c34306820aec10549ab9356212a4d7c2af041126ae531864514c1269e0f38b28934717ec649499f8ece2d72011c97f004526764bd89a292bf25cc4cf495792d626724a9c99712a5253e4c3894e929b264c4a6494b92ee252a4a2c9671289)) (q (ReplayFast.packedGroup 6 0x1e1148459000e37dc55c4e238fc62e5a6fbca9314422aa46fb8ab306ee16744fe8985138a0c2473a8e230d261a943538e810662077441c8ab70b7617dc3048a851cfe390c2df8ab508ca1dfc39d4e8195522a4c2ce89fd130a271418480d3106a39f473dc6a70d4a397473d4e7f94421d943b78ab509762f443e987fd0ec217cc39b81d50212090273ec839156d39ee38888791cf62b8a711c86719ae0fb45278e3d14e904de2ce85b90c6218bc4338863026e14a42af8e229ceb288471989fd130a2714324864d160639d435286a710722b8c55b8e7b87ea39e63f688649ceb27f44e2886710c620e41fb83f5156e1fac5714df786ee16744fe8985138a0c240f488351c660cc438287070e021c0c06a80d3156a2adc57f8c3d0c9211dc2dc8609150a37ce25d87830a4f1fd43ad4007845211646f980070d2e1a7c34e8a91130227044fc8ab11bee181c5558e7515c6227c69288bf11c2149c7198e3b0b7216ec06a8b030a5e396271dc6570ca62c0a719c3771c1b0c247194527911a2a4430389f9138226041bb8309105e167c2d0887d03be0cc468f80d50b660ecc0d58b030daa15f42c085271506009c178878904a620e472481cb155e1f8c3d640079be638ec3038863000e37dc5558ab10fc620e455787e51c1a2ab26fbc3770c0e0c240f487751bee244e19885b5905e16d4393400790ce0fd41fb8e0110c60c242ce864102ae20d431785b90b761b3c00380810f3e14a406a89129c7737cc54d8cd710c638ec73c8a949c771f8c41c8a990fca2a5c3be8e3a9cf326e44f889790eea389c73bc839153139d61fa88650fda387a739c1df03ca3172738c59f0b422bfa727c777165537ce1848a291436287c2ce869710c61f8c6f98a231072289c59e8a251c1b1df47274df38d2e219c1fa83f70c0e16744d0896113b237ca389c109025508a622c871304522ae45108ab3147207a418483770eea20e455b870310eb18444fd42298e2608a451d8a41146e383434b8a11145e1c0c4ee89a512ca219c66b886307da0fdc1fa8a2b0fd6227c43a831503c209ec0e9821307060d9243ace6b10660c5c1cf887510f939ae72e8835194b16ac43e42298e2611641148ca51cd62afc737c839157939ae73586971c3e2ac2735c1e906ee0c243ba832d10ce0e5c7358ab10c2239b25c7c1e90e022e3c5f5872715c614dc5814e6d8662033c2e689fb0c7e20bc3184e6b83d20ddc3ba86110662033c2e689fb0c7e20bc3188e1e9c3b1f0c031893e994b08a470e8a2884531c4c6528a23143e1a5c4d0896113b235ec7368349184e39ac3f68b5304521c0c18488351cba16ac43e81e304f6074a736ccd7142539ae34b8c270fda1fac44f8e6987ee219a652c71308b232945588abf0d2e1dd44ca8a0d13aa389e0f4870306ee1c947138d1e9cbf28144e68b04994b0c242d785d506ee329434b8aab130227e438181e90eea20d43928727065a0cc405c87b50f6e11341da88a1187932966528e5f0eca1dd43b78e511575397e30783770612218c3f28e5f0e06399e0f489fa9cbf2aec3c18e50994b32943ba8e458ef22a1a652c377061216bc2ea886719ae218c1fb83f50fd6329455589c113f22a0c38181e9112a20d43938331017211a42d64ca587da32941bb83090e0607a4392832d0f621e5c1d8839710be18fc3194ca594a238f453b49fb8e4e3294198471388b21c4c34989fb138a2ae44c289fd14422aa451c88390d4a1a9c55b8e451a32397c55a4e4593fe27f44c289c5150a1de47218ab50efa391453a4e658c22344a4fdc7130d26116434b8a1f156220e455789fb1a32183c556876f17971f943848bca93f727ec41c8aaf15061de47328aad0efa39145394e658fca1c243a48e63893a398630885ec9cbf1dbc7214e5d8e1e396e2d488349cb306ac36a4e4386121c2441a85ab0b5238fc3a587e9113e21f413d81df03a538fe10d821715c9386e30885c88e2711643898ab910722adc70d8e3999b62ad270dc77d13fe218c3f18a7517a23912389c4590e26335c52b886707da38f453e47138e2628dc41c8a3f1c3638e2389ce3f0e26390a72bc6431ca9390e43187e30fca1f4c66c8823104a394c1808d351c851c4e3898e3e9cab1604366471390ce218c1f687e30fca1e247148e531c3a182c1bb87129ca720e453d471399b20c243088d2f0e2618fc6a2885b0d9e0c040d484409ca334645a48bd10af2068c3604e459a6a1f4c5c187351c8e12444168b750602351442f4e3f9c7e218c3f18e451c9f2f443ad84c31c8e3922726c73b0e6a392e15e82089c931f4c4114e47974a1662722c8630fc6263c5038a790fa6208c41283011c8735145d28b7510bd1c4e38985cc9c7f1df471f4e418b92217c2488b749c7f29e44338cd707da294c71ec3831c6b04241b34e33876607941964dfd84b609640e1822a8e271724067872d065e0ec442f44599bca11643898e3315362ac455c89d5141a2a9c2cd86410bf237f2719cacb1bca38cc54789f5137a2a7454f859d0c8237f63188867026e37f2719cacb1bca38d441c8e33147e38e666b886314561f8c3f28a2f1c7228f2719cde5159638d441c83091c7e168c7198ab7167a38f455a4e3f86122a44557859b167a38f45564d6f9ade218a719c5a30612218c3f18e331c7b218c3f18e369c7729245378e398fa6) (ReplayFast.packedGroup 6 0x25844ec83831dde180475e4eef876e30c46d9884d1a3e19641548ee09ddb02cc2d385e29dc32c0c7708ae29dd7001c75d837715a93ba6180882c9dcf230457181ab1dcb15fc3694ee38362049a770c69d08d62f1432c89030da53b7e3ce827e9dbb04240964ad5986218fc56a8edb86120edc4f88df714023b6c2fb860b1dae27b276dc0a1014e0cbc06785d108ca123c4f6877909bd3b3661886591b660fd41fb8309076e347c7068ecf03be2c0c44b83a715c6237c34e827f1122218a56acecd15a93b461fa83f71da13b3618486991db22dc47664ed9807e00ec30085e69d9b30c432c8db30c023b3276bc48f0b913b5668f8e0d1da7077c57e4ecd8d320fd41fb8ecc9d97169c05d85e295ab30c432c863f1b660fd41fb83b71d9625f44de8df715422b54768ce0d16062b8c34e8ec89d970fcc1f68ed11d9626c471e89a89da325c471e89689d9730c432c83b7109a36cc1fa83f70c460c2476586c910c6224476883a70542225c49e89bb0f813b461fb83b71d9f0c24706832f110a02d445e813c9d970fdc1fa8db3186219647658ecd9d9238345814d879b0e17322d6c009001a16b2764c8c11d922b8a765c3f507ee1a745718e3316053b265e281ab0da53b1e0c186ce9d77001c75d8e8b1d8b0c241db884d074221943cc883f156d3b0e3d0827e9d773aec0034b4d8d522d32760c5630bc13afe3548bea9d773aec7458a209d7b38d450e4ebb87ea0fdc3118e8b138a26144fe8eb386ee0c241db8c31109a38cc68f8e7f065e14e40ef80d30b6630f4449887d106a22dc46b870f027a09fc1d34e8b8caa30c2235c69d1d15073e692846b15c5001e00381cf1d653ae63818a3e81a3181c6928ae31c763a642dd85b908ee11bc61e80d110f13ade23a84da9d6b1e0c5e84c5f8c2e17bc079810918be28aa759c83b148111ae61e846b10f13ac647b8ae290f73abc41a8727062a21ea757c7070e0a21e20e7c007039e20ec55c42298fca2ada0e7c00704523abc0e74e998b3e168443c4e2183b20a420e7ca2906ee073a6fdc3f71bf5073e5148623039d2e260798b88839f29f44ca8a0d13aa228c68f8995141a181c70689d511463a941fa83f71cfe37bc34e8ae31c76349461e88891d2e0fcc52b838307da0c241d88e21106a10f40e782ef04a616e423880269147383473f81df11463a641fb83f510c237ba710c59b154e20bc7068e7f132a28344ea83091d4a0fb41fb83f307ea0e546f78a570d3a0e0c0848e971c420daa757c83b000d3ab60848b4a9d571a646444ea99d4e08f42fa86b9049d2d2e30b8b4a9d4f08f4261824e9d2311d42de4def8c0e3a440d58dee9d4b0c24303833101a6383473f8b7110ca219c34f869d1d4a3a5c6928ae3111222fc4708c3d176a38ec0d5813d0daa0ea42c081cb004e0bc41294ea585920b3c16982530752095409e8779117622340134ea38142029412d4ea188ea1ddc2dc882f16553a7e16482d304a93a6e1678b049d2f181c74b48a38c0e219c34e869f10ca39fc0ef802b06123a6c0f281df03d200ac18486531c7639cc44b8ae3106a1fb43f882cf1146113c1d0832b0b793a6e5848e9b0b3e16e474ec44f10693a6e440887d117a227c09e82cf07513a663038e7f10c6219434f869d07ea3a5e692889f15c630f471d846b161221f274ac6071c1a39fc4b889b113d221946a883f51a4a2b8c45f8c3d1c7606ac08486d50bde160430b8a6c96131684584446b8b3e11ac2dc4df986ae36b46fc80fc9d27119439e4e91917e23046928e3b1d172f143664e8788ea1caa742c70315493a0623a85c09cff0c241da80d5065d08a6003883b0451389e0cc8440849f006c00b8044845328a454d8e270d261a645538e7f14521a6434e869f0d260ddc71983091d02218411483b5065e05641d14229954e28a41bb8a0d13aa2a6c12783311d0a295c1ab8dad016608a2742caa71cca2a6a127c7e314520ddc4ca8a0d13aa399452b835706aa36b40798213043a093c5718ac3160634643b185ef151a12742fb858109b93a065538a9b15de399452b4e4b8f4e14b43d64e27953628a443187e31c4e2afc74087650ede1de45618a8d091e1d7439d873503aa392a740ca2906ee219c1fa83f710c638cc3118a0d13aa0c247408e87065a0cbc0ef80cf1d223a145628e8b15c62fac7448ac29d172ed446c827f074e02d409e4e85953628344ea86230fd63a146928677117e3a2a748c86707ea0fdc4318a0d13aa05540b2815902be3a141d386d104fe2f1446c8ae29d0f335c52b886707ea0fdc1da8e869d0328a40ee8e810fc628344ea87e50fd62b0c692877d11c21d74178821304a93a1e4318e8717d61fac5618ac51d131f147414e87953628344ea86231a4a22fc7438997158a3a24747c7c50e793a2654d848f151a182c74449978fc6265c3f28e85158603943be875d0e7608f424480449d1b1f4439e4e879536188c7438e8b8b9a17dc744c1ab0ccd3a1e33b8e811d0b283c4cb87e515862fb4741c77d0e6d389e4ca8a0d13aa1dd47138e81907e2b1273fc76f0ef22b0c68c8a8c9ceb1c0c3da87a69c2b1c0c3f68e149bef07a468f4bb783d21caa333c995141a1b3c369853100c624b43334459859e2eda114c0d91156227a003c229000e29045198a39146e19042ce86970c6218bc4338863073e20d441c879f147d)))) (q (q (q (ReplayFast.packedGroup 6 0x2b541bb8b6b1d16286a5b5cad506ee055c78b83771dde0dcc43383f507ee3bd256ac15715aa26844b089d91d7a219c5dc869f1b663a6a56ac1571d162dac56a8f091df22a4256acf0b1d162b525b5c15716d61a5c6fa8ecd1ded37d62d78ad51db52dae2d7886715aa3c3a4d5c49d1951199e3be8b6a82af055c3338ab8917f127c22d46679c76001a22ac6310a5618da0abcf3319ae055c2d7800708aa27545068995145221cc52b8383117e399455386011d92199a45fccd714ae28a443383ed1356335c52b886707da16bc31186671c6a2a9a333c377141a275443383f507ee218c66b86011c6637d433381ab117e22bc7798d249d4b1dbc5c74e158fd638524cbc0cf066207740f48997157d115600384551e6d26ae71a86bc88ab001c799845510c6219c1f68cd71e7e3a9441d86bd135638d41c189e912e23b243058f3b1d5a29e43f28e529d930ddc43383f507ee37d476886430d9e11ac6864e078da614c43674b73847e1d8a22ac3771e66219c0ab85af0612001c41d8ec9135618042d1883508aa2dcc2f085e303d2381a6fac86707ea0fdc18483b51b4237d41974f3f90da291279dc86d14d93cd610e8bba9e671a6434e869f0d26055c1848f3313aa28345148aa706ee399452b83f315de36b46fc835706aa022405f80bb043a251c41a83a90f421fca799c697000e20ec4d54f2783be3b6606c83309d9321b45388e651b9136861848da09c2b07a43ba8e1482af001c0ab8ab91c7721b453a4def8efe2f42364c7070e0a14e457e445986120cbc1d183a101a6062c22c4157800e1b246f7886707ee0fd479989d91342287c50d860702ad37be34b8ab1135721b453946c9800e26ac3648f3b1bde3cd26d0c3b51b4137be32b886707ea0fdc1f68cd706ee181c7198b731c0237bc4d48ed9137a38f44d846c98d9220ec51448a387520e8c14f82cf1c762b8a364cf270c461b244518a0d10da27a275dc49d09b9228e34e830906ee38cc5b98e3b11460fcc4d48f2c8d931b2436586990d263aec05089f5021217bc2fa8617093a27b43bc84dc9d771a7431183771c662dcc71d8ec91e5a20ec4ea49ab800e26ac79f8cd7142629244f08eba9e7f0c2434f869d0d323cfc4ec89a11436284c3038deb07e62bbc5848df89e7f3cd479f80a70146181c36a4f3f8c460c2479f88a3914600ec01e835d1351228e1bb8b7311453cfe1f98dc910da295a79ec1df066126ae00389ab1e773cdc5144f399bf6178a79bc86d142d26ae00389ab1e673ccc79aca9b10da29ba799c6071c023aee43383f507ee0ddc7198e9516e63aec6f749ab93563c9e41d8a9a9357001c30389ab1e4e3cc605380a30da93c9e3118ec986ee2dcc4518ebb93aa3a9643689b091470ddc4518ea49d2b0ddc73f49ab8d3226ac553886d14e126ae4d5836f0706218434e869f0d263a524d5c3ed1c69001e0038ebb1d9228e451b869710ce0fd41fb83ed19ae28ac32283911356213c15583bb145e27744d289651e4e28e2797c3b9109a0a841d04f2d87ee0fd45714f2b8afe128c26e4f298f7e269a717c30f1c5d3c8e2028f1c9d933aec76480069e37219c1fa83f7109e212c366846b077214cc5824ec99e3628cc4ee89a512ca28e479186590cb63ca466b886714560fb41fb83f5145e0e0c71a89c71d922c0c78cc3b9109a1eec78c4f298d261a6451a86111cca28ac6f58d03861e0fcc6814f239e3628cc4ee89a512ca28e4427884b07720eec5178f2319ae219c51583ed07ee0fd4793c3831cb23c9671a89c69e4727744d2896514221a4c34f8699146a39945158deb061e0fcc5778f230c1628c468c8b0d14793c8e6d68e589e3728e478d8a370d2e219c1fa83f70c0e27744d281569e4314f42cc4f1f909e212c1dc83bb1cb13c764ef8017003600644a24f1b94721954425860708d6213c1dc83bb1e36219c34f886513ba26944b28e590fda3c6272cc46b1a4a3b8445f85331cb13c6e4ee89a512ca0fdc1fa8ae316061ee478cc83f147d3aee75d80071e320ddc7884d9b8caa366a788cebb000e3c4478cca211e2f3c2450f4f119d76001c7888eeb9dd62aa478ac3b7061230c4313c3a30c4e219a775c3b71a3e077c184832f1c1a37dc55489fd130a27141c889ab186214e4328889711be24f47758ed51cba1f02789c64b18613c4675d80071e1e3c2477bc98113f23bda6face0108d61b3c692815f1be93c3e7848ecc9e1b05d40984ecd93f227044c08ecc9e173a2c5488f098c8a30c20c3c187017604f2783c7010ed61c9a782c1891d9d3bae05a80b9074e20d41668ede9d773aec31180071dd628841bb8efe9e071984442892a9dff0edc4fe8985061230c44268da11df714e4330892d1c1a018a775cebb000e3bac77d8a1b1dfe3bbc4334f01803224c2777ceef1bd53bfe433869d0d3e36cc4d0896113b23a6e1db8c31109a19641848d1f074221941548e9a9df70ddc77c8edb9df6188c618863f1db63bdc77ecc5712d13bee3118c310c7e3b6c43386930d323bdc732897c9c13382406c4ef993e225e431183771def0c241db8c311b660e8c43386590d3e3b3a775cebb000e3bac77b4e558cb2395277bc3f307ea0fdc50d8ef594263bbc43189a112c22764448883f144d3bce2b18ef18bce178405f80fa9ddf1a4c34c8e6514393af61f98a1307ea0fdc1f68a171342) (ReplayFast.packedGroup 6 0x350c18084410dde39de61a88289c2b0ddc1f983ed0612001c1c88e151b0e295c53e8871037a0e0c22182b707d21a0407586ff0df238d47bd812b0b1e04143624d878cfe361a70ac3f307da38a433f8e149c53295c53e899790e23da2331c301105114ee1f683090762198c4cb853a9c2b21ac7b286d710be2efc5c7c0eb0b992cfe2828e24932f0ddc5b8466392aa266c4ea89b9136221ac33f885f177e17340b8844110361bfa29dc3ed07e60ec43cf8863072e0ecc1da8377061214ec3318f2d1c4a22a422a85ab0b52036479e88788cc70ddc3f5855f0c6e18cc2d1863f1e9638a42658d491f3221ac42f87d31cdd14ee1f683f307621e7c43183b3076a0ddc1fb83090d8e39dc7ca8f2d1222198c29d8b3f1c2a3e5c78b899714ad2cfe1fa83f7110e252443183b3076a0ec43f98ea51ea51e7e54d8a4914de21ac7b4453b87660fd41fb808911ca0bc41da8e2510c60ec41bb83f306123e543cf8e151f2e033c19881df0a76180c7d0453b90c61f941fa83f7113e2d4c44a88b507e63bc45c78b3f10fa1de42d38dfd106a134c267853a971f0fcc00585a51e711e7e44a88b5110e252443187f31e661dbc5c7879f094e3d0273bc86307620ddc1f983f706121fac2b18e771ea607a419880cf1e66295c53e8713154d3d4e1f98f5309963ccc6a48f9994ae29f4793cf63154d39de1da837706123c9c3018e7706ee3e5471481e91f313c9e77885e1116222d42d385a511523c9c4404e299f3638a476b8e6e9ea73d4c7ca8fa09cef39dc54d4fa18f3e3c5e435885f10761f4c555479f95622afc78b8a8c8a771e543cf853a9f3f08ac7cec2f104a93e6e55f8ed715193d4e7a98a9a9f330cc40678f978b9a3e5633f866b15613e4e0e2829d04fd3e4623d85e49f1f07240f74f8d87421e644324f8b98620edc426853906ee36841fb83f51c4a1a947598efa8e2706f43894f898c9e19447124f878bfa37d2389c3830e253e161bb83b706120cbc06785cd1f0718fc6184f238b46180c61885e110c6059432784a709463c8a7c0c59b14353dfe271845d09293df67af8ae29ef719ac2e64bfb97f61ab27bcc3b11a3d3dde35b86b5049d3dd62328f73819e16f259fc3f7167d3dc60de86f89edf00e401e89c91edb07a412b4f49865e033c30d85cc9c831a4c720830916e21b1c41c8f33151627445048a990d4a1a9c3048e7f1e91390633f8e41015602bc37d4e4190722a944c9860d1c8212bc5cdc7dd17353d763508f5c9ed73a8c0f48a009ed306f41c1843e9c8319fc7204f6788e213527afceaf10691b5e36b8f5e9ecb00c401a897b0cfe174a36bc0ab015e1b5c37f4f63837a185464f4f619c4a141431a4f5f815602bc37e4f5d9076260a7adc67f0b993d6601f803b0bc93d5e41d89f89eab22240134f5390762a427a8c027058b096c12b82c505e13d3e031891e9e9b18dc3178139026a192457e4f4b83d20cc406785cc9e932254571892f0d5a16745818f4788e23d1632485b89e8718546894f418c063bc279dca791a3229c2799c83b1c3d3c7e30c8f178cd63b5a576c61315d93c3e3a4882f0bc13c2e32d8ef98776213a62fcd4d1caa30f202ec5f90bc1001e77c884702ae27744d289651472001c439805d1e161a4c34f869d0d3228d462f8a3110ca3c3c5158deb061e0d5c07985ef114618445194f0f8c161a6451a869f0d2627744d289651e1e1fc47328a330caa3c7a787cf0f1479317e51c88651e2e37ac62f4f178fc627744d289651e2e28f43f287f1147e3ccc5198655109e212c1dc83bb0c0e3962799c60f0bda17bc25984b7021e04444a28f1d04720bec202828d05d93c2e433805d9472017434c8f0b14693c96154884c9e330ee44264f1793be1e0c25d8b5118e617d4087894480bb0fd41fb89dd134a259451c805d0c16353478d8e550c8a28dc78c8ee080bb28445188f1710c628c41f98a2b07ea0fdc1f689dd134a259451c805d06de3c946a68f1b0c7e196432a8ee114660ee430e884d1dae1efc51d405d87e628ac1fa83f707da27744d2838300ba1fbc692889f1112238445980271e663cde12c825705460bc2799ca2b04261d1c1b58109138e3bc451a405d94620fcc51583f507ee27744d28965147a3ccc692889f111223845a980271bfa0bc402e80611e453cce3c187e313be259c2a9875d047a08fc651824e9e470fd41fb88871c4a25241dc87f30f76213278bcc3507e628ac508876f147a1dd451d876513ba26944b28a3917a21d744e3823d1a9a3c6c32a8a33091e3932451c60711453c3e0848f0f098617d2451c30f06ae37e42d080b30176228c2dd4f0f870638d42038f229e170fb41f98e3d14553c2630b8d1298bf219c5d8869318be28d277cc1571df22902782c70d042e1d2a77fc45f0a7e125277cc00710da055c5174ef78efe2f9277ac70f10693bce24f8ec8915f22bc57f849f1de138467768e109ddf033c2e84eeb8c1e172276fc0b301f93b6e30885cc9da30b1c12c4ecd8cea17320e8c1d11dbd3a6e44b88df076e0c2474d4b458b362d1274dcb2d1e0a3a6a764c5a50bc13b16014802b06653af673289f49d370e9c0ef827e9c7704b40978171037d37d62cd85e096d71f1439a4ad590f23cb20abc15715aa27144c289fd14420ddc775862316d62a4c76283f707ea3aca5b5c5af06ee188c77f4ad582ae)) (q (ReplayFast.packedGroup 6 0x3da6038806f0fc13d862538f538ee21d3279cc4a909562b921efc3dd07be01d2799c7c510453c8e22e84c89e2f0b2c0e5827c9e27081439b4efb8e4a3bc6418832c8fa314a402647cf840a1f443e7833f068605dc03a4ed593fe006400b894e95f7078c57d4ecf877a3b163df884c9d671c1c18588349d4b00fc5818e949d370e245ff4e958ac206445714e7386ae0b441ac4e6f8b4a127c2f24ba18b9a173c0bd8ba0964b37745924b3f809e13f2397c72f0e62154243dc48b1dd501460288007167e21ea736c0190036010a56ac49f09462b5259fc3b707ea0fdc1848c311d8a2cfc325861f1cda27b44da8eb2967f0ddc6188da106120edc1978ec5109a38cc363861f0c2a186c54789f1137229fc77d8f8b1e4521ee003839100a2211c43d83e310e20fcc1f68e73167e35247368e6f148d39ce003839100a2211c43d83e310e20fcc1f68b3f1a923e147394e7b837a04c2739c3e3149239be1c181bd088604c415b817707d12cfe1c88847167e0f8a6fdc6a517d534d635a8b5490f70144003887b1a6a0fcc1f6861f1bf534d643d805107e60fb40038d351bf739b453688711bf539b61bb83b707ea0fdc18487790c1238cc74a8c31109a3b14197864b0cba16cc2db88351c823b3c74d879d074d34d602883f507ee34d47898971136227a47594d3580a22cfe00388710b2e30c431f81bd0dfd21ee0038b3f10f60fcc1f688710c3634d2714c7f50eb92cfe02883b7000e1b1c714837713d226c44b88df714ee30c44268b2d1c1a368477d8f890f6207747c58beb167d390e1bb8df69c53001c438805107e60fb47c28d349bf73da452345d3806200d42e94d359ed22922606c58f18191e7e2bb8b54826f11942e4405187e60c2400380510bee04dc1d8879f13aa28344ca8a5714fa0ddc196832f03be033c30d8a9b01a6187c30a81bd070635245468aa7024e166c0798c890bca1aa424f8ad4915f1244673479f90d60ec42fb83f307ee0c241bb8e331bee2dc4196832f03be34d474a80d30f3e29dc4e4898b1402280c1ec8b750c3e18540de8d430a4a16545438aa10df630f434988ae8f3f0ddc18483b10bee0cbc69a80d3065a07741f987d31d061e7c4f489b114f2187c30a8a6d14e2166c2538ebf1bf617923cfc37706120ec474a832d10d607743e98e83076220e439b873d0f3e1d943c48465006a2dd42928e411c5200fc01c84db1369390605380a109be27b2714c309065e034c5b88e731daa20d4387870b158134d61d883771bee34d430d8a949a6b0ec41bb8309065a07745b883f70fa63a0c41d88390e6e1d9430d89f113722a5c5488a990fca390c66cc6a510c51e7e047808d1006336209bc3f307da04dc714453b85e237f209bc79f07e617dc7198e9506ee0c245b883ed0a7618fc375866f161234d453989e91362167409b8839106a39ec53d4d358cde1ba443584410602350c7b4896a8a770fcc1fa8e330a7621ac1f6885f0fa6260a43dc61b14dd1e7e1f983ed0c361e7a257c1e90eea33aa215c6a115410146003842b07e60fb41c884af10f6283c52b8a7d10e206f41c18443056e0fa40bd81770dfe04c42cb805090f70ddc1d88df707e621ec43586d714ee262c1ec8d35037a350c70ac5950dfd21ee42d887a9a6b2dd4017803112d62f8e0de8383026121ee3e9830906ee0ec441d883910f629cc53d859d17c521ee43587d30dae0ec419681dd0e7a00d45ba85950dea1bfc349842f1ced12be1bb83f307da12bc6fb8e2910d621ec4c1ca771ed2294243dc86b0dae0c241bb83ed0fa620e442f89830b3a21ec53d8be3906a0cb438481dd167f3a0c53c487b90d61f4c42f863f0dae16bc5f18789065a077439e8465006a2d3c2dc8ea508ba18242fe86930bda2a02257c3f307da38a41f983f5076612bc29dc37706121c540f4877516e20cc47b780d30b6a21ec41a88d111c61c1c3808f9e895f21ac36b839707660ed429d8693167e29dc4c489c913162804737883b095e2efc555885f0b3a1a9431f8f60967f0ddc43587d310be18fc41c839707660ed41f6830916e2260c2ce86a50c6a20d469a89e913622cfc53d4d358d421a941848b7110d60ecc1da83f507ee0fb45f187890efa390428287091cbd2f8e43587d310be34d46a1830108821bbc41649838cde21ac53989831a8606f418084408a770ddc435839707660ed41f6830916e2218c29d863f0cde361c55587d317c5361e2ce863097c729cc4c18ea48a77217c41d88390fa62aac55e89c9140216743f584551c4910ae003837708561a4c29d8a9b13e625ec537886b095e2efc6c38df7152a2f8c42d8b750b2a1bd26c3ca9b07620ed41d9839517c62a544bc89b913e2218441d883915222a643528e751c492f8e4358a6f12f627cc4bc89b913e20fdc1f6883910762a64548885f0d4a350c18084410dde20b43b2877d1c862a5a29dc3090a762f8c1f98a570d260ddc184832f019e3dec55886a11cca2a9a5f1c3771b0d14ee1f983ed07621a4c714886b0cfe3d947ad86d70df22f8c42f442b86ee0c24003842b141a27c4435867f107627e46c3837706120ec41cb885f0fa628040f487751cd910ae1bb83f307da001c29d8df71c2a2a6c4f9897b149229bc54a886b0fa620e475283d916ea350c2ca86ff0dea10ac2178365178620a43aa82e90af2200a752c86b10be) (ReplayFast.packedGroup 6 0x25141bb8963006a262c01780330ece1c04809861d0c2225dc4bf8303094e346c1345013802200540098fd9133a0dbc35f894506ee258c7db8987059600c401781311dba174c0d4897f0c7e1a643674fb78c363eda808c2cb07fe25bc4c38013002200544a2901102ad401632a8c809fb325cc80289871fb20dbc0098011002a00cc018833d128a0ddc4b19011202620cc18f85bb0caa228c4a9501185960054009801107da219c5d888650d2e008c4928109107e0da44c982370fca24da7ecc36f002a004c0089011128a0ddc4b1900f12a60f2c4b7830920260b2c0178033082e3f641b18268a02700d44c582cb002a004c0088d5506ce24dc084870118ee25fa808c3b1002a004c0088fd1201a254a807c3b1201b195442750058b5e0dbc00a80130022401449b8ce512bd40164b9836f200a258c3c28fa0a017166c2f249678686259a672c2cb005e3d8c73d861f19c9061630f8e7a8307060c0c28866a0130e0c803c10917ad40060848bc18c2a2f027f2c2e7048539ae1748242806b00d40198e6b1fc93f8642089269d1f084c1b64e6b92e600540098011200224c47f09007128a4024782803500661cf439d8e8f0f621f4c3c4899312a625dc384884b109a0edc3a4874b0f4a0ef41df84a1094a14ac73550099d1e1f944c95007859600c4019837b068540161b783771f99400e31f884aa003004c00a80112002257a672c97b12ee00c4017897f0c42166c25381bd19ca1792800c2cb07021e2c7d04fff86fa0d0a735c95d12aa00944498c3d11ae243c78b87ad0a1621f41868e6a9ffb0c4c2d088349ff7155c2c24ff987160d0a2acc6d50ab2160a7fbcd6106893fd623a8c2f105e16f27f9c21306b53a3e01a80331d1d3fc6325884e9fdf167432585ba9fdb18442e74fe38ac21d22769c1e51da53ec635484a30bc11b264ae8955004a320439586c90e4d37064338bb917f50b2e165897292d720f449342cb859600c4019896b12ce0f141a24d0193160054009801113261ecc6e0496b859625ac00a8013002234044988fb11fc6262a7f5c3b11fd318fc4274fe78fd634927f1c03500663f8c7f2c98f0efa1cea7f1cfe1006a00540098011006608746228e8f12993f8601a80330eca1cea7d8c015002600447d88f649fbf218c2af86369fbb0fec1ab818f10cd3f1e3de8bb71f6714d44254fb19f66212c00a801300221ecc7d84fb386e607a4183832d002a004c00888491f4e1c0c7d8c841129934067d9863f1a023ec47d982cb002a004c008897b0c96210c4924fbf88e614c426a4fb7871a39ea7d9cfb105960e444b58035005e0054009801100660c0c7db898710e23ecc4a5878f0b2e09b46b284fb05d21d641244fb7802a004c0088fb70c16252c3c78fc69f6f0dcc183895d12aa0094427884b1b6636ac23583bd0f623f744c587bd1f6d3ece7d9898b196a3f727d9c24b06e60c1c4ae8015002600940088773109e212c76783bf0f621ef43d98c3d11262c0c4a6888d1f6620a4412857d0f0a24dc38088351fbe0cc40f187211f7e012c26c4fbf92ba255401284a509422bfc05f83571ce63efa7efc70111ae0c1c4aa802501720cac393846915fe08840e98355059a0a027eec03500661e2c39c4fb18596005400980111ecb20f44a94f5d806a00c47d84b658786221447948a390da2d92165c96b12de0b2c00a80130022254c7e8894506e63d944518f5d130d3f1e1c68fa09ebb06f40098011002a3f444a2837307e60c3c4ae8955006200bc012835706aa03cc0938fc702520e344bb85f70c2a24c44bf82150432166c07c80f71eba21a42f08563093e2b927e7c83b1249228e1f9895d12aa00945d88da910ca2ee44514f658026004400a8fd1128a0dcc1f9830f006200bc4ce8f65130e055c1c6835701e604b43088bb112fd3d9600880150026267430d8f64859725bc165896b1fba259c7e783f3061e25744aa886519ae2ee41ab83551b5a063c04488df061e0fcc7978031002a004c008803306860d141c383b1126221341d082151f1a09fa7eec6c706e60edc1f9830f12ba2554012884d18623cbc4328cd71772189c6d085391fab11647814e7b806200bc73d42cb92de00540098011130e3f544b7896b07e60c3c4ae8955006200940198343068a0dbc1d8884f1e163cbc1d08dab17720d5432c8c3d0596349220ac343082a0d127edc44b0a153f66018802f083210540934fd59faa2512763c69b1d8d3f5e07c85e29fab005400980111d1630c44ce863f1a013f4e44288f307813f46018803307ae0d127e7c36f06e63f3635f89669f970c3c59e4fc9967a24da6d4c3f71b513f1e018802f037a187c0944fc58a5e14c46404fc382ce058c63d4fc181aa16ea7dfc3fb15c53ef611a82f705d93eee1db884c9f7308cc202836a9f6f2c0c5718fb587f236b44324fa988d6218c433895d12aa009443082d51a9a3ea43674fb392ba0054009802500221f8c3fa886510c624dc1fc8ea50ece2f727d8c6750ba13ebe7d5884a9f5b16c441a4fab906a1c6c2dc4fa983062c127d0c02f00663e827d3c7751f4b07a43924fa38342049a7d0c30304e53e7e3ad87610ffa09027cdc7050e0e2bfa76ec031005e3b727ccc131025a06540df4f9781aa3e5623b846f15f93e2e32081a90d9d3e2630685cc99d707ac6754f85843a1c2c1ac80f710f9))) (q (q (ReplayFast.packedGroup 6 0x35344258c691d7e2ec43df87bd0fe23b1c582503193be40be07685cca05b1c9c41883309e4713fc7918500a05734cc253878f13dd2e661ff837b00de40a40b58171075e10ec42082d917320cfa814c37b0681409e1818824a047290c68a8a68a0430da47f28366a02b0d0c19f81772029407e19f901d879a0f3c03a501986860cfc39b873b02ee153480ac2bf00e9404616a86991d56166c0c685e10ac62fca7fac69910c617842b1847a82930f240a4817c9fa3153c0bd8074994b16a46524fcf8c7a210c0c98169029d3f363fd86b50af53f2616d88269f6f0c5441a4af78d2e181c61385b908ee11d46c3886708d61b340c482d515ed37c631b862f031205746f84fa98b2e186437a4fa1893a129c5258f778c1a17b27aec7851e2308d43ae48d38f7a234a473c3b7077a0ff44738c3c8aff395436686cf0afe05845824edd93c6006400b801b12ad3b66436830310593b263048ff49d53165c43886fe9d4f00b4015872a9cf7018c49f87c09cdf1c747784c2b87e62bbc1aa87e3185539b62798b4e964b1124764401180222c921efc01107bd375e0088f769b9b00447364b9b80222e6a3e7c0110f9d2e860088ba09b6b0044753424f8022093a6a2c0111d51350e0088dd681270044049409180220242021c011008502560088094808b00440224d3780223732023c011008d26fe00889be9a5f00446a24bed80222fb2685c0111a8534060088d0a96f700445bd4bbf80222efa5bac01116e919e60088678964300445904075802201d2672c54d092932ae30e812895f705b40a7499385320b024c7c7e315dd262e157829092e7181c2dd441f87ae107c4b9498787ae0e2421e496f871225ba4bfc20b068925ee41e841292ef1a5c66b496f8022248c41d892510da0f5c04880450086024c4bb8303060225ec42f883d1a8a20e4493896f133a0cfc1a0836d129a1674105817912ae01d4187854b0e6a1df47e4497b8fa6082c19f497790da0f5c41e896f087925ce0b8834092df0da4209496786e632aa4aec1cb044d251634c86cc8d9311dc2378afa8a1f1fd43af445b8a1e116a35fc5970f0613ea2e9c5e50ac2178a19ec21b1d3e1d2a165c7f10e950b260f381e115f900be1c083ff1aa900960f1830b066100561c0836a80270c247094011802a004c008802505920b2c2fe8023005e181c4c38f6312e50b2600880150026267401285f71a5d00961658025070625ca0cac8070df506163c28bd4813b1ddc0ca406d898e17d2035c57d1b6900d60848d130bea185c26340338ca2213a018c6a710cd00960358973004a1e3c7d04025802a004c008893100da01ac4b98fb7059600540098011013a249c1ff803106ca25141098025030a261a018c03100660f1419e4025806a262c3ba895d004a07a47e38ecf1b66095444b88e505e20b241638864813b01b401a898b1f6e26ec7e6406d802a004c008895300d625cc0c289870026004400a89731fa20b2c808836701e604244bf84cf1d5624947ae899c80d700c401785d312f6259c4bf806b130e188480c812c80d7174c4bd80150026004404e896712fe25cc018802f19ca06f44c7812701e601ac4a984cf1f9d01ae0098011002a25cc01a898b12ee3edc3b286bf128a166c035806d12de0c245968fbb0e3a20d2036c2cb07fe265a035c847006a262c23a859b0b7a004c0088015128a034c640816512e60b2c036806b07620fa442683ff1aaa1efc49881e90d91259e1658edd0ba602743b282cb1c6a00d44c5897712f611d400a801300220fb4433896712a63f3c34b8615130d259e01a801500260044680883f124a16744aac64b0b71174e4aa85d292c710fc40f843a92ab407c16545d38d7e25cc16589550ba603cc80883668ba70054009801112fe1afc4a285d312ed255630d8e7a8ba739bc2d78fb7006a262c4ae8955002a004c0128011099e24947ae89531d9e258c2e9861b130e1a646d985e318be395444288330b4e2bfc45681e31db1258e0088013002a3d744a98035131618fc335884b130e1ef434c8fa8899f168c80a419583d234444188b2a813b25cc04e8fa112c50276018803312ce25dc7db803513161dcc4b98015002600440f4901b203a11d4239899d013a2ca4392898f0e0640844a68ecf1a6e1f1c4a9409d806a262c0f4831b049625dc3b982cb002a004c00887b12046264c3d9895310da133c4c78f1106ce0d94109823f04aa0bbc6128443032a0272788c31b05960ffc202840712de02743fd90131e21133e01a898b0596133c1098365204b0fb459c44cf8ee6133a811c011002a004c01a898b12ee11d44ce824b0ee60b2c69b893720460d9410984cf9a66133c12b502385960ffc202840712de027400387f710e2404a69bc2cb002a1fd4293875d04260954177901f1a6d408601a898b059625744aa801500260094008882f10621c1c3808703065a0cc44c7894d02c6149c61e849d15fe02cc2f28023203f184476e501d806a262c0f48015002600445db87271e0e1ec4381898f129a1fd4293875d093a084c26a82550afa0bbc413501b88d21c14393501981e63aaa80bc49d1a65405635085e2a027163c4114fd99112012a7dbc973002a004c0088fb7202624da7dbc36f002a004c0088fd9133a1afc4a2837712c63edc16590111aa9404e00a801300223f644ce836f0d7e) (ReplayFast.packedGroup 6 0x332c31f87250e46214409b4ccb93d6417c4f98ccb10ae283c33789ff1096213c68e87bd0f7e0ec4505846b20c20dbc1bd89e320c6414c4f350638cde27fc6d5899b013e256c7858aef061e30f46d68d24a0c327ac33789ff015a02ac046808b011e10ec1f68e3710cd417e42b8a0f20a619bc42b8a0f13fe195430389e70cde27fc4cd809f011a022c4ad808f1a3a3c2c5058f1b1c6f1a5c71b485793d6215642a89eb07ae215c436885e96630e2468b4855907a2154598505d8a7214cc36a505b907e1b0282cc6931a253b9634e8ee4a093412410750578e021d2a755c5f91d5541563d9870318c21c941d881dd067d414e33789ff011a022c04788411086282c70190518c8a3472827c365209b0754105504b90e620a2824c0ad015209cc0ea8270a08f09cc13881d5041d411623084c6a087070c3924b0f8f622c3a820c0cf065e03b44ef503f8d26335a312c6250f4933e605780ad0f621ecc413877d140519be67c866ea07b266c04f8c088daf00740a7466f8dae19bc50780af015a02ac37d869313d6218c43387e307da20a422086e98f62358236bc6d713e619ac37446d78dae02bc055808d0116023c2cd859d13ee2fd470186150d5e1bda36bd03d0c7e1b5a81cc867197306342f146d78cde283c4f586d72072187c4f7861513ee02bc05680ab10e236bc349886718320fb450384411972358281ec9eb0cde283c43880af015a02ac425884f0f620ec44148441206b1f8c36e46d793d617dc43886d6a063197c427500b8cba11c42dc4f5f819e03cc0944f4f87023552760c5651d813cf60ff83449d9b210c7014e37907e380a337c86b0cdd2b663c08ad89b6f1df441c88028cdf20ec36b866f015e02ac37d808b011e1854362466f8cde1ba2684c0df024d33c61b6826506cd338605780a9091e13ea669c6e917ea18042fe8cf0999f0efc6db833499671ecc3924c9b8c5e1e5c4314c379e9e160a5f3c91b0b052d1e3018c1895ab192c425488f8d2630622efc307061232cc4f145dd8bfa402a24fd03d19a6281c2ef877d093d156e1858f3c893f2b540798cd3015602a4046808b011e280c447903110ce127c419855b069a27ac097812907120e340678ccf1e39156e56a849f0bba20cc6698a070bbe1d94501888f20622d1c4f78be713e6219c43182d5031a0234045808f13c630dc78e8c9b0ab6135423287850b96276c0678c549937266c04f889f11663d0224fccd3140e280c4479031168e27bc56a886710c60b543f1818d1336027c046808b12b6023c7d885e115c6227c24e849f1936278c61b87631e3a08dc75989db10fa0ddc0f480b3061a0cc264dc99b12b6323e07b83511ebd30de669888f20622b5443383ed01e630ce1bf83668bbf2d1c4f78cd3140e2b542ea808f0bbe280c447903117ce27cc43187e30eb630cc2624be781e602ac054859b08ea34222efcb4719a6281c2ef903110c61f8c5f38b6d0baa023c262875a97cf27cc2cd8e368bbf2f9c50780af015a18fc42587b10bbe320c43145df97ce283c56a863f10961ec437486990bbe27fc33589f319c2119439a4be78fa62b540798c8f011a022c04787350e6e11940ee8c371e3a3b344f98be7019e0cc41848c9a9d9b02ac0548ecc986f1cdc39a846501e602ac05481ff186e27cc766c59b1a1316f40678128986f122449180e717cf173476686e895ab2f9c68489f30b362b54669808d0116023c43186a10d3240c470189ff0c7e223c33785b9141e119461b884a97cf34244f98ad519a62f9a819c131025e031c0894be78fc6166c5038be70bc9342656a80af015a342431f86e90cd619d44ff8a0f0d32218c3f1884b0f62209a684cad519a6281c8188d6f0bcd2b566698a070efa1d945a38cd3140e0234045808f111e40c42f385e3099e322c41785a71c0627cc56a878513b52b56669888f2062219c56a85c898ab0ddc6884ad593de280c4cd809f12b6119439381e115aa343a5a3ccd3140e1e0c6698b47111e40c45018a070baa02bc054806909fe140424e845d093234242f085e7106603cc05580a9011a022c0478129025e033c0768f1d066207a462a89daa06302bc05586930d321bdc4ff4d09815a02ac054808d0116023c1b7812f0262031c08980ed124608f478e827106ee276a5a3ccd3140e02bc054877f168e13fc28089f3093a1194670c59b015e02ac2f086930d3227fc37b863f0b71334e2ea80af015240d4669903d206233844f78d0913e6166c2f0849d0f1213fa670c99b015e02b404f895b094e30642f38f0f105e169c2d287e30fca1fbc433874d141606343e28e3f19c2209a818d03d140640c481c863f10ae27fc8198a0e9a131cfc2ea87891a1140f6300903913fd334e2ea8cd3206b1cfc05780a9011e1d943b68f2313dd334e34c89ff0116023404786a11c0602ac34980af0dee19ac4f9859b0bfa19bc507863f0d521aac4cd809f12b616e42328cd30b76212c42781630a6e0aac5818ae316af1fc45ab874ea06340e44ff8699140640e44ff86010ece40d438081370e4e40c44ff87010e7e17540f181e913b640f425389ef0f1e342281ec99b013e256c2f085e70e9a3c3c2d385a505a61fbc5d8887d2077063444f503999f21b5a81bc5830da540d6046808b011e27cc2cd85e119a611942dc86550c82283c41d8e02a0671a644cd809f12b6)) (q (ReplayFast.packedGroup 6 0x1dbc1208b43140d127e4ef846518da19bc4ff80af015a0dec670882d10da283c32a884f093e17026c4c0cf0681277e03289df140533e632a8d3a9963123c4f94c67813e27bc032878914052fa61bf834293bf338439a499b80ca280c39d8f750685256e06785c0813f027c4f548558f163c4a04fcc6713be215433789ff1336027c046808b12b6023c507806717d2282c3dc87bb19622194431869d0d2e380c42189e719973c2c7124cb180ce1f8c3f28cf9140d2fa60328a0317d2281c33789ff0c16019c4cd809f011a022c4ad808f1962218c3f8883f1c06191442786cf0556060c2bf4cb18cde27fc046808b011e38da656c6970c8a1b32633cc6719c2283c0328a03015e02b4046808f10da20a46db882c98cf19bc4ff831b011a022c0478c6702ae279c665831b0cde055c4f380670f62019450180af015a209c3be8a07195a1f946584cad8cde27fc046808b011e32b2665c7e3195b309c7664c678cde27fc03387b100ca280c05780ad011a022c047878b104e1f8c6138e03195a319c6654d0f8d32179a682c10906fe0da2670c06514061ec43e98067141d334e00f814e99a303cc7554c6780ca280c05680a90f022eca033c06713e619bc6334c4986122cf2033c66f13fe0234045808f00ce3c746bb8e031f76343a563c69d17d523060768ff880cf01945018067040a21341d88c49067d01a61c3833e80cf0194501866f13fe0234045808f00d2276c46087650ede281c3bc89ef091e338425d8be9096a147c425863f0c8a1744701866f0116019c047806910861b0c563863c99430a9c15282549183230450389db0cde27fc04f808d0116256c047884d1096196432d86451c06210c41f89e7141631141dc87090fca086c3a488631d4a2192460cca10cde27fc4cd80ad0156027c4ad8cd113ce230441f8a0b000e21344258f0b1b520ec41dc865913d62c0c1bd843b07da21945dc87ed15c5230633789ff011a022c04788c099a319bc4ff808d0116023c42188c09943212c426808b011a023c33789ff0c8a380c1d889e31b560194501877d17d2282c6508ccb93c62bbc6874ca18cde27fc42380651406266c05780ad013e256c3f187ed112220ac41389df10e603b465083890e660d1a664c1d7041532f62e08cbb819e0d1a650c66f13fe18fc32a89f3193b03b42e84c6d8cde27fc2fb860719a640bc4f94c59845e0d92623c01d01e12fd61c5861d01da24e2570c767165123066bb8e0290af36742dc4851860e0d622efc7072085127e06783b1068101964288064826f1fc443282d120ad031605680ab07020ffc21d406593d6023c046808b026e3c7463680c5093e27dc2ef89f30cde27fc4cd809f12b601944f183731b56215c1c689db03d20cc406a80d30b6a20d475788b1118203f40d58e73178e2b8a42bc08f011a022c09b8f1d06e627ac63680c5093e27dc2ef80ad015602a45fa81dd03d2276c134821306aa0d641f680f3087636240934065893e27dc4f981370cde27fc4f58715015602a403380650706328408481270c2e2f5c06780f113de279c00e8475000e083c1b385c1188e0fb432a8a0710ca283c4368d048bbf177c1838e3d13c5127e4f9808f011a022c09b8f1d0cde27fc34c859b19162ec44318b4d093e0d440c682d5061240f224fc59b0cde27fc34c899b013e2ec443188350e021c0c80840c598da023c046808b026e3c7433789ff0e2a02b40548067093e184430e89f713de1a647798cbd10ae0dbc1b9837713c6276c0628ae103821c1c1078c4704d2281c1098c58818b169c7768ecb1832031450380f318992b86047808d011604dc78e885706ee0dbc33789ff093e18444fb869918da18744f78ef313d6266c4ad8aff10f222240258f2b193a283c5d8899b015a02ac04f83ed1e5a2b8421d4c9d811e023404581371e3a19bc4ff809f12b63b3c62f48578cde27fc047808d011604dc78e8c6d093e18444fb86990c3a27bc7798cbd0b5e215c64e8cbb13c532f633789ff0d32266c04f895b10660c341858bb110c62d342f1887d05aa40ea65dc66f13fe1a64047808d011604dc78e89eb0e2a02b40558cc9197a276c0ab81e913ce0cb41ff8cba9993023c046808b1e3a266c033895b03ba083c19683310382058c7084cbd815a02a4623827304d2281c109902a993b215c047808d011604dc78e89eb015a02ac054830717ea07740f489db04d2084c1aa835907da03cc21d8127076241025fac307015a02ac054896706620ec4067843b19a2049a42bc66f13fe127c30889f70d3231b430e89ef1de616bc047808d011604dc78e89eb1336027c4ad838d0706276c4f181e9060e259c19881631dda036445388a915fe08541aa83f907f63b9a24fc08f011a022c09b8f1d13d602ac054849f13ee2fd442b4c6d811e023404581371e3a27ac33789ff015602a42fb86070c02334c4f989f710af327c64e89e3060e215c1c68f4b13b5215e05680ab015204bc09880f3208232f41ab4851826e27ac38a80670eca1dd44ed838d209231b209bc857141e19bc4ff808d0116023c66586451c0621444f18cc9107e04da762c3b91d8933264f580ad01521d943ba876719912146045808d011e215c507866f13fe332c3228e0313d602ac1a48843107e104c505813718c21dd41d88bfd13b504de42b8a0f14161ecc381905f13e6) (ReplayFast.packedGroup 6 0x3fee26d8ffb09bd436603a84910b9102b63ae823f0159435e3c3875ea1ab15a426250d38c3641a42e650d183fe0d0a867c343068226cc39790b8a19b35240975015840e405439e50cb8c0e31ba864c7f9218f0be44134fe78fda3f9a7b3cfc51ecd43161c18bd6a1871e1476c50c181d20d0285fc61f1a0a042471a8ca31896027a85ec64b0c6942ee40f8813058142e61ea83d300e942de0758074a16b0ac414a50b3847e0d92858c3a9074a0c5418b83bb07722bf2857c1f90e7542b63408d00a15707dc19f4e2d8eba38b43b04b9390ca2bbc1f68a4b06ca2e4c1bd90a9943a014451a428d851a0062853c81d0df10f1e1e483c700e942963bf80aca1470cfc6538344a1430ffc1b2509f894e1a84541509d8d422d1a5f9c86517722fca84dd09b14461dbc55d509b8ece1dd45124fd1957e1dd4514406580ca3f4280ac0652029407e032901ea033019480c43df80ca0f7a6ebc0651bad37360328dcc973701945cd47cf80ca1f3a5d0c065174136d60328db49a8b01946a24d4380ca350a00cc0650031005e03280168037019400d4d2f80ca34ba5f6c06517d9348e0328d229a1701946854d0180ca34025a8c06516a12dee0328b7a977f01945df4b7580ca2dd233cc0650cf12c9e0328b26964301945904b1780ca2c5a03ac06500e942661558fd2a12f1d9c0f58b2905560cb284ac7830ff612e43af50938e021d9c3914c97870a325a848c9d113921f143d7508f80ca19dc33980749173180c45c508d86fe0046076801099671c0c659508b8576083a844c3851c69421e15e8344a10b15d42bc8c74a10701941028f130e76153480a50819ea641fe4188358a0fb293c10e8ab4a03b019480e401180ca345c1a1801120f70aec83cc17b07cd41de074907587120d02839c6990c0219546348db30d9e11ac433818305aa27aa838c6551a3941be7f88a1ea0db185c2f64195900a0652780c06500363c025bcc06506d21d845bc875ca0d7007c00e849900e6083a834c0650cfa1a0403a45ff8bfe3062833c0650032005c00d8926a0cb1a6463486551b563afc3f886cd1a9a213c4258ae31f8a0aac581506380ca123c76b87350e76275c2a782bd00e93d4e10e8f52a0c315bc230851c96871e1c5a1505f821e0db26eac1f91ba92bde320859d15ed33ae0cd8cea902f1be440b86f69f9b130c2c78fcca0a71df43ae4cfb8c121dcc67d50498096136a822c7671479410e16e8826a08312dc2f6503d8fca28fa6b4c78f1ad140ee4389026a0570c3c5915011843a08840f64ff9837a1bf27dcc78f10593dd617a88289ebb0c042224f4d8e0630ba7a5cd6b147d3ce6032882510460c042ca8d0b16ea217a795c10d01213c862b38f209e530fcc187835c9dcf03fc0484ecd836a1be2765c2ad06093a5603286e3037634044144e5f84662e4a71fc0c1027538de118826e9c4308fc3ae4e118aea027a6e2c6ab10ce06342f44d9d90ce218c31782d50abe2fca6cdc7031b85365e253876917b93436516830f1455342653281e9142933ae065814e99c3019400b8dcc99a3366c549864b155132c624b855098db041c2f74c67837e05c4027812c9877019400c801b002e254a615c4c9179b13f427f854509312de60d08b16941f0ba40474a0b822217ba047c065011d281e1878c2a80a30c6c02841578636055a501c7931b8927fe3db8cea93ef16747a648e7877e239a028c24b00a10b2601582c88d9300ac36449f3807e3ce24f7c03d1c7d27ae0518d0c93cf263472f48af8faa22ba4d3c76b134d278e3b58f2893bf1ff47ae49db8bfa31ea4cdc03f1d29262e1c08fb8924718347ad47d188961f420e8c2a103a1233e1708e208cdf15bc822449f83ae262a127c4fd0ad21402062c0650032005c00d8936815f019400c80170036257a056c8cf0157019400b801b003226fa054c0e10199027e0328bcc811f0064127408d95363aac553408b84121cf2033c6570b75019604f89ef00ca280c03389db0f1a022c4f98ce11335022e0328a03013e27bc03389db0f1a27ac04580af141d022e33789ff00ca280c04f89ef0f1a023c046808b093e3c7405680ab0152195449180c513c60c1c1c6827304e207741098331019e365c6bf40c5811e0234045849f1e3a30c44f38c390189248e33789ff0caa023c046808b093e3c7461889e7187230ea033cc671246283c33789ff00ce1ec44cd89f30caa181c047808d0116127c78e837700ca280c39b873503ba119459689e70b721674766499b813e27bc0328be51405248e125883d13ce127c3378006815f02bc0568ce110da20b224fc0651406127c0ff8c6713ed127e24f809f13de019450189230906319c4ef449f893e266c4ed837513c60dbc05580a9020234224fbc0651406338439b499b893e0dbc04f89ef00ca280c05680a9040a1e34139449f98ce27ac636809f13de0194501849f13ee277c247848313e6281c2cd8923071207fc4cd4a0793e627dc4f5866f13fe02ac054838901be3344093449f80ca280c04f89ef19c21cd465880651406338439b81ff013e27bc39a848312463c4c4ed808d093e2de44f182411b3a281c10e8c45141621044f38db787e62eea6cec09f168627ba5bcc9eb013e27bc0328a0306f6043c4e9902107da12ec5bc8dee893f27ac670849f00ca280c04f89ef011a3c4c39b89db03fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bfc31e816b0c363dea8dac37b13652cee8b791b51676104a8dad1ab0c7613d41f68b7f22de0fb423287651cca46d48db85cd09e6456c77f838303ba18f4099886510ce0d0c8a987e514d22b148bb8a3ea36f05ac31e88a508be3bfc04a80e7233546d68b784650eca1e0c3c28eff0c7a05ac1c189b3000e29a45328a2d1a12452a8d9c5ef0bda338408784bd008d46c627191a0a35f29ec8d6c7e514f146ae8b784111677458459d51a98f0646a28b7c09922dd2cee04d88a5167618f28d4c763234311742624b3b8c76025c0b585cd09e617dc16e82e705d6026c2d783ed08ca1d9431191a116761b1c306917110e215143798495003e11740a7876302aa05b43c88b7d1a4e39048b3915b0e4600ac154915d14061ef45348a3f1e0630c259dc4f30bee0fb4232876512fe20a4210841b0682469c3c2886710ca456c0ee8269009218448a987e515162cec55251a7800e29a45328a6b142a28b48d2c7b3095d468631d809702d6173416e82eb0136186c8d051a3958a1f9456151a192fe412a8b6c38b068125fe27885450b3118ee421897f16de462c1f284f522da06744e184f30c7606740b5841108260fb43c1878f1fca46842bd880b0dea466c1bd90cea3433384401842106d145b61f2916ca3371e0c8cd519f90da20a20b5c0c902d545ae2cd8b3c92ff462c17382eb0ec60b7404b8b6f07da25fc8b5917116fe0f9431e89c323371e3c8c8516b8eca119441d83e523361e3c4e1916aa33b2a2c3048a98a33721948ac916914f9270e24b849b003e270a4bfd16112fd2dbe2788545093525fe4bf840d16de462c17382eb0ec6025c1f2863d23321e3c1c384970682007c0b551998eca11941f68b6f1a4e0bac3c884f108420cfc8ca81dd0e4d2dbe16e82eb2172106c2a2882892ff0b9c175883b05ba025c1f284f507da10148cc807100e60f9c8b5814f19d603245b7897ea33320ec1f284990936007c27984f1105221cc5bf91979f9e1bda1f3c07100e60f9a8c5c4e308ba125a27ac84309e942160fd82c089eb13d48b7801905c6027c842873103b545be0d2819d231618f2842c83f210a025c8b784f3003a13d445291610c7a05ac2e6516f89ea229404b8021003a45bc24a5195957643c659c8abca10b13d48788731210a462e41f88a4a1e313d487884e308ca0f9485b9085107e006417583ed0032374c0ee876522b545c64388828a1e3008424b84930e6214fc842d085216f06940ce863ca10b006404f82e303b513d64219171231613cc27a84e3091620fc04c809b082610441f6809b013200742e6816b210a463c87886b1216e4642878c5cd231e465285bc22f070243c40fa90b6a32b1e3c8c888711f51463e8c080ef03f601d2842cc75210a15cc31e416b82d6053a8c5c0991086026c209841122e20fb48c58731092246048c791950d6220fc3c59190a32b20fc04c809b0826463c00e809b013210441f6878b2322163c43886fb1f9e108c2b98828a1e3076c8788268a327001c5355191800e299c59c8a68a31f026c04c801d107e08f40ed9085052a01bc0a7863d231b15bc2b98c74a31702644218021003a0fb424a80710a7e053c8b5517786122fe28b8c02122e245dc28987890925462637a84270ded461e54c8709152d461683e8a20a3072a646228a96a30342e48bfc37b067d45f652f859b14b945ee010801d0c7a053c038849322f313cc27185eca2ef210c8b880210f12124c04c801d22dd45d65629173988a2b0a8a7d14f152945c6421809907ca0074010849922df01c40a7916d87da45ae5bf863ca2d3349c8b15167957a2a8455d8a8722cb129c5b451638e4e280c51f81e9144d45863498bac8843108420e8828a2bf1ecc7d3515d958a2ce4561515b9a4e21943939159957a1f9455d5157860a412a8aacaa70d322ae28a8d1511541454e55a86991545349e6938abd0e122aea8a8c6991565453e32a8ab2a29b0e2c19f514b8e061c9a8a4c3071619451e4258a6f0caa29d28a2c5450925450e021804506da0fb4049809501221b743f180ab018a2ce44a680470086219c34985f5107e008c5d58924a2830aac582513f8336032c089513d80e201cc1f44ff990e23fe21f8c76720ad0fbe1f783f115c544ee1028387068d44e610d87e90e9538564388e14a26f1014221513586061e1413851338fee1fe467042d99052208c16c82ad0f160c12898cc810b72167454e512f88fe13ec29e8462a25b01d485c90c09c6f07dc71b512b8a9642e2599c597166544a63c59082a24f186488b5125846243fa891c75b0ec61e0412051218f0207e458f511f8c2240ba88ec6111fda03b42e6854b1a5e0f7c88dc201068d3fb60768feca2331e043ae4e0b826a382a86bc4bb21ad445e3bf9062a22b22dc09d5113821244461c1836aa083183c820510f84660daa886c5d102361722885c2f704d1442611b8b42a20f04141b551058982011a881c3851a9204a2880ca0f0ec143fe3c08760a1db130c203840521d943f62608762a1f70e0462650f9846e0e043c290f796f23d3a87ac2dd105143ce697885ea1e30bf414a50ef880e027c1bd840519c20da2876c01921c143ae40087ff19c143a63fd87fd19c1439e4658892a1cb0ec45ad50e386fa3552870c4c10986005c02350df8036005c00c8022a1bb08fc6da85f4a1b714442bd854508c5) (ReplayFast.packedGroup 6 0x7740ed826512c60ec489e91a714d6354c52b51a7a0ca41548d349b79dfe1d946a491e90b8a474c1c489b71f9e049a8b4d16914c941968328a50a3d31d948c7d02f23a545a66cd8a68a0cb29546ed8d6a994f207c3b291e909e61e3c24585cd23a62e1c8c780e70085207e23287650932125c1f280710f061e3c8bc863d19d62b2c8e98b87238e207c01589892296264240fc81f140628044e48a5115762a5455090651565207e50489d114aa2a9454c8ac120ca2ada2bdc415194e47bc232876523da47dc27984e309e21e0c3c786f70dea29f4405881f0af640bc8b48a768af712641f280730c7a3f3c2bd8193003a005c122829705d947de8f791f39dfe125424b85450c3618f437b8193167547b63b2846523d21e0c53d8a77140629f28f5ca2514ce014451e51e99dfe125431e80710a8a33ac1b6836704ca1e4420787570eaa08fc022857b029a005a653c76523e6329c27987830f1e29f48e991eb205e47b2653d1e923e61d942328eff092a125c03880730a8a152c1f3863d0266329c3c2916714fa47d669387231bb6479c5018849234f354c5344ca79dfe18f43b28465234e1e4465385c5068a077410581d5003a053c04c91a923ea2dda653d1a71676173404b8ca722ae0cfc5bb81dd23eb372453d914b14c947a620a91e923be01c429f854b0c7a33ac67851e9a3e61d9420a91f509e61e0c8e991e90c7e479c53e51e9a05e119424c83e500e218f4675836d042647a455f8ac3158a1f941f851f5882a3bfc24a879100e201cc2a2854b0c7a33ac1b68755047e455a8f9d1791dfe125424b80710a9618f467586110bdd47c60f48a40a3df19ac58d51ed88ca47a28f5c63f23cd47a653d8a03152a2a848a79198a3cf29dc68e8a7aa3cb1ac42bd441590861052171c2e305ba0b028f1ca470c16293a8f0ca5106e628ea8efc78b0f1e12528eecaa50d322ada742ce851541475e0d08ce0a39f2c3452a4415907e1052736c5c31cd946461ba8b0c89eb19c403a4415882a18e427a4f359536166c5534993a3361a42210d1cf1531105620a84f510761084244848308ba1cc42a5863f07da11943c5877d2322264c20691d71e6a46ee30a85ec9e6b37ac8dd8f351862476e515903d15dd475e85c8389067d264e1f691910ce201d4010863f23b640048dd91d7109e0ec487a8301080a264a8ddca5d14b646ec2fd8a5ea3b740041bf833f1872475e54d8a8d154e17ec64051cf96722a5a8c8c6912322466e0bc919aa11b02648e7441589ea475c2e384210cd61cc41f6878b0efa4644846841508194236335854b07da464433a908ca3b342e489d51d7884213d43c48b4ea3ab001c8ddca5d22fa16e28cdc17b0689108641f8420a2b706840ce80cd012143d61db8a2e9e6b29ac52b8ac31e6a28a2825d0b9068110861f68b7f084124de17590f4884324dc82584f109ea152c3b286750cd646ec84785c70f061e3c8ad91d32172466c2098099100610841a0519b8a960fb48cd90b92051456e1f691d4a09713d42a58f7f126e170c2f6876508ca19d433591bb211e171c31f83ed1dfe125401088670532412c4bf80991042104420991d70f0a456c8a981dd05820ec459c884f1589475e8da91d2a0970a648eb83ed06022ddc825857b01561e143b184070481475e1f6876523ab21cc5bb8829056a0adc17f834523a7001c5348a6514d647468b78cb2a37713d42a58f7f126e19d4847866b08ca026c17582e705c60b744bf876320970fb43b2904b22b6198c0ee91baa39f026c20951c3957218045534937907624da8c5c301233d31e66408a94926f0fb45bf846509ea152c1f2918b16de2c6c24d84f3126e17b431f91b107da1e0c5bb857b0036349c1f6884b2386101c8ca8ddb0f6629a454c8c791549470e1f6886514f61ecc8ac493789ea152c24d84f3231617b4232863f126e46c654d8aa72333166c2fe85b8926f13d42a582eb23160b9c3b182dd05c6126c2328b6f07da1d943c78829126e21c48cc919a926f18fc8ad887303ba19c403a8c39058113d641f84f48c7740741a245678e4e299466b8a5089eb210c27a4023933a008c4a589a3126d13d641d863b238613d439883ed0eca1e2c3be856716fe46c4209809b114a0fb459d863d0b8a04cc20a915c8acf0fb45bf8566a377106c16045678c761df43c591c309ea46c439883ed2376159c8c851cd958a2a9c56191651519472e59c8a6706120edc7c68fbaa3931e641d051c7958a295c5618d151451471659e8a66a38718ec27a91c322c246c4209809b114a1cc41f6863d02d610543be88a50c7a04cc3b2878b22bb219481e8d2b20462fe48ae502394ce408c50a51c3a2c213d420291b10c761cc41f691bb0efa1e243c5919110e236bc2a2858f0036124a8e0c6030bfa29fa8dfc53f08be124a8decceb0c7946ee8c0837b0a7e0d0c0b5863ca37342e41a244f5a2c213d48d8c099114a42da27ac63b09ea0fb4208809b05d60b9c452863d2372007c06591bb23621d8c8c451bb8bea138c3be84c6a373104417382eb012611743b183ed231146de08485f4a31329ec59c8a78a12300fc8488b69139918ee421863a9ec308747b0463b907618ea8b7cd091459159e30d916f167622942b3918896772cec31e503da07a28f28d5c373065d2cee0b585cc8c770fb45bf863b23562cec438916f1f52)) (q (ReplayFast.packedGroup 6 0x218c52386931f41008e11c82650f161df43c480a9107e1cc43b28023237e124c03882470a8a01cc73b86930c7a33ac2fa84c70aee026c8ab9023246a001a73bd20f19b62f065348a271c622952123c6af0c7a33ac5e0402384ca1e2411c877d0f1620fc232876500462b4c1f1900522a648fc8118c450426091a011c765107e09943be878b04721e2424985450152008c8118dc9231108e6132877d0f161e24054883f082a08e473b8b3b235a001c5348a670fca218c8f5c6931cc946b641f82650f121df43c58239082a02a488f8e779cee1a4c357914322f7001c5348cdb14cd450e1bf8e349cef124c03891bf22f618f467585f506da131c04d8242847309943be878b0f1202a441f8731082a1d9473b849104722b4c1f19181000e29a452d8a6314ce297c25386990fca3c3a1f1ca7b235a47e211cc76508ca1e243be878b0c463a3c1a4823910e20f8c2fb8383037a1bfc410844287c71b1c2d78e4107c624bc433861b037a1a4c37c492fa3d623ee3f2870916d23114431803f05a215840c88895125e23ec35683fd15e628640288a3087c739044c88a69158a2a945608a27151628fc7198377094e3eec61884d50a66487a11cc3e30e62186c2e680eb01c2350c8a181190472076404790bb0b1e1ac437a4e8f8c3640ba73bc2650efa1e2441f841508ca1d948df849300e239dc56990050d26454c31e8ceb1d1e48fa802cad310c648fc3f28ac315462a5c8028ab4a47f2b145528ab7200a2a6273bc2650f12124c2a2877d015220fc20a923f004721c46d786930d6239dc0115243986a45c2011c019002e008a91fc49300e246fc91f8693248346bc431523f8eca18f46758a7b14f23a3e3f287091d1e1d2a91ec575098d2cee357860d167622942b785eca477299c7dd8a3ca46b46fc91a52398c2a1bd2034d0b900d148d631e816b24670e241a150918d2618f25c9c38306cd0a560658042829b001c53140a9907e099439884150eca0264452922b0f121df43c584c717020a542489091015205349199022848f091c16cd153241d091e62287e5230a218c34c8b92829b1acc43881b5246902a604b82650f161df441f8099114a48ac3c484c717021d9420a8731052a42441238803029a18f4359897f10e60b640ed80a90121053604b82470266053404881db216a428c8ae8dc9204542466519090a32f29a46228a66a123025c3be878b01322294915841506da090c00e81d90426200c3c4817f0e2a11943b2919712fe455c569829b1c82424453d91f9188a3f9c4c68ac315122ad48a98c5ea32f1acc7e79197103a48d630d86f8a32f1acc30d9196852b0264452922b098e2e0404b8465092601cc2a28295246a091c0ed8091029a18f4349902319ae218c90787e514a948d69159235244e2b4c5c3800723aa48de5358a630caa2972913c871244d48d604b8073052a026440191570d6618f40a6809103b6084c53d8c4514f148ae0d1922aa467001c918d0b9166148be527922d8d32292a915c19b0c79489e35992270c7948a635d85eca44f064c37d522581d6434a718c30f06ea38c200ac043008a0052911ca630d32297a910c37d067d487e6d08f02a43b0e9c1d182cd04fd486e5b889648bff2a5c5478a930bfe29fa90cce0113f9485e54f8655151d485687381ec9ba716f40b285b8937f02ac6e989be818f031c02152138caa2ad2908ca6515de2942907ca6719ae294a906c1f504d132ae0fa81da837f32ac096838d037d482e0a68090a413080419f5207986a1d8a902d0f51099480e7dd8a3882330db408c836484cb20fc1325201836a3aa28f7c00723dd47fe1db83a6a3fb17c40638d36a3f7040402151f994e231a453a51ef94ca28548b78f0714cd37360b583449a1b2a9c5618c19151913c66958d0c892f0d9c1b2804304723382132c83b04c910d61f98a4884cb1054232876504ca1a4c24b8dcd09e613c43c1918f08ca47bc35986b10d2610d273bc87105f639da21ad16910e23aa473b843505f647de67083669b9b099424b841508ca37343498765136d46a63fe82fb22e1373635786b10d6637343c88cf119c208cc1c283649b9b46a400b8dcd011e0db28d4c7fd047e46a28c1c693231d125e1328693082a11943b2849709e6138c3c1878f2306463a8f9c375144d460e31c8465160e474c817837f15960d9c1b28101042601148c18bdf019e47b62de859b15422a9c5018aa4a2d3218c53d8a770fca280c56144978d2611943b284950a4a125c3c29169231f47b42b38866a2d31d94349908920cb2b4c6938e4110ce218c8ac87270e4600ac15491a3140627445348aa515822adc75f8d4d1c49125e3b284650d26125c4db4ca794b6182c53149b790ce207e2b3857b94d60fcc52b4567a0ca0fcc8b44497892e159c2e291d306fe2fa41b281d51365159e31c918e84cb15ec232876504ca152c7368b1b0b8e47bc7bf849523be17b43c18d2723a642e48dc834103ba0dec39391510acd09962bd841504ca21c48f984f309e21bd2132c765103e0994279878f231d0996653881f08ca1d9477f84950c7a01c467589b70f0a09948f690650c22459c5018a69154a308c55b51ed94d62b0c5628a5723d31f9457751a7a0ca2ff41c383b1234e354c53242658eca349c31e807119d604cc03985cd167617bc06480970326024414a91670e4e) (ReplayFast.packedGroup 6 0x1df41d2866b0f0a46b44db44158f7a212a1d2c7830935008e41d8b07024a152c011849b0f1e20fc693863922f2210c2328765074a1a448e9924903ba466a1d2c46500462c1c092863f0a9618e424d9179167613cc5b78ff8804720ec41f8b071086008c24187310c72049420a87650f16119431f8993167600842a583a50ce201d485483b1214d42a6180887108820b04377829905ca198a4c9c45d0bda18541d2c54b13260e92853c84f2361419637784409f9f286c10e8a489f43466454c4f4b97461d3c2538a8a9b9b163c8f24b0b8e121d32583c1250b8618e42a58b0b160e3dfc2f64c799516182c55b4bf9808e010c2f94b0b824a19ac33a863f08ca1d94583883f1086008c24091cd1096459c3de87b323ba4192583c48924a52bee5448609152d270e6ec837523c525fe68e8a3e8c7318e4092492f949e1954524481fa49a2ada2b3cf4b1ad62edc513445f85f611020a7ca1d154634545254125a4a6207c41d883f108610542328765024a053c3c4847f090245e43c1878f1a4e47bc92489b703ba46047d0414f88be20ec010883f108618f400f8fcf08ba11943b28c790ace1e146a4814f013248ac4bf8b8123a626dc1c490cf161604ba0a7c14f00de082c58391d28acf1d94232883b0c7a04cc7e78791138648ac5c08cf1239a463c49791530ace469c59c84f114d22fe451f49c388ca2bec0b589c30b9a18446e6500586060e0421d4dcda39a459c5018a7b0606217263cc45f1076008441f88430c7a117400f87650e6212243be878b074a2c1c04b922b04862e041b68fa0960f2bec6e643a588ba11940039237194e455c8db91d4824b494c00f845f103e3f3c73b84f3103e494c00f845f1f9e39dc41d83a5004220fc421845d082a11943b28c7924562e045838785200a429c24d807307ce082c0928a7724ba29ea853c61b1ced401673b92270c362dba583d22b0c7a04cc41d8465125e489c2a28b069cef429c37b4b078f2218f43b2883b245633c40998b07076242e493491cd109a159c8bb921f1b371ecc5344c798c7a210c0b5814f138601bc869492f8eca1e448e68cf123ea459a1d2d253103e11748dd8465082a494c00f802108be117440f883f10861cc42418489090e1df43c58c79107618f40998fcf0eca188c73b8097028648ac14c824300ea0db48e3892f1b360ec442690231b920e946a88d530f3229526cdc2c12176366a497c7650d8e21c458386f9217217dc8ae88611c82408c577892f14a939de3b28afb02d62c1c1a2918914da29ec8d78a79195e42a452f4c799f9e46ec63c4d9b90421bea63cc62324821d943638871160e1be485c85f724e92c1e92a88711042110240fc83b107e210c349925308ca1d9473b9243103e1e0c8b4876508ca20fc73b87830f1e47bc240847f0d26117463c8b07230531e6693918f249207748c0481fa486494c421883f1cee10543b2881f08ca26de53b8a7d1b3629ea40fc76508ca20fc349845d136e40143c2923115a6474c433881f18f20dec5c380f3247e41540468ab8a00b1d9441f86930f22401493086bb22f6006a922ca7f0c162a4a4dbc83f0eca12144db8785235948c635c86bb24e146b691891d2936f1d94232883f0d261e448d686b90d76006c72f89b6a35b11943498ad316fe41948e691ad109e14e44265243a4a6210c41f8e770d2611943b2924309e61e0c8b481bd1d51490e9298843107e39dc22e846524861acc349876524e61d948b45243a4a6210c41f8e77082a1ac4359801b107e1a4c22e84650eca49cc3b2879122f7397c8c74e778d26105423287650e62120c24484870efa1e2c92192411cee46048bd52438d26490493086b300361a4c17d92450dc6490a922c6b30d5e1b1c349862324de42e44319275233a1f94922527590c639044338c93125e1f941f98a66a4e71a4c358927180361ff45b989b6a4df21c4358844105f6006a936ca3303d2286a62fc7f31282317a935c6091509324e5458a9915822a948ce8c92a4d328ec5208a03147d499e522926586ea285a2b5c56b0af220a2931ca250fca289a8d6cd271c82459c43187230e4e280c16a87bf109200ac4e88aa5151646b455b52618d261ae43589004a4bf21843a7525da29635ac3d991f0a4b72af451f8a2714aa07a44b352598aea15e43b15257860e2cf28f8d1f1145149564388daea4a7210c0115251878a2cc2927ca770f6629ea092c345024a0cfa926c6551531492e8ac8862a4931c9c63ccacb157e2a848a78c78a48f04dc58251ed952a2a842fe91eca48b2a243018aa2a43f4564908519587e64652909ca11192228aa8ded1bd0bdd46161328a969cdb485c5534265a4262b0a011c83b04ca1df40118e6d0a96099439884650eca1e243c58b4f0b8e18fc847866b230a487c8dc800714ce20fc31c8bcb14d148d624e8b68a43f18fc90f8007245b091c535521f8c7e0d141d8884f14f94616569829b1c8246148dc800712da26b452d8a6b14c6299c52f884f18d22ec434c87f1235b3b1c2bf518594fa30e41a28246967729bc8cc8a70848f213c11cd0f514b102a60828ce0804720ec1328765107e02a43c4877d0f1608e401182471676447c8abc0072045091e1238fa1a0460b645e087e5188a2bbc431922d2309091e7479023238e091c5608a53147a0fcc8e5424797822da459c87e507e6))) (q (q (ReplayFast.packedGroup 6 0x49161bd8364a4870c5c1ce89ef08a22c52918c84313c9489e1c98c6114f91eb647b88d90f590c6641d833914461f941cc8d270f221d94311831910c62bf48a891ed8c3219ac81743198636132c18c51ad90e2465e0de8b3286332a5455f89c9140226243f28d2710c62da489c8d151e0a2ce42b0899b0322361474c889f106a242c8cb831913e60e4c8068bfaa32f2a5455f800b016e12b42ea89db23da197423c50f58796217a1ccc83b0731264e2cb86130de91eb618c800b0a161e943d687b71e2d1f4678b87ac87330ce43b2839913aa28345618abf158a28a48d18a4110c60fc410d821d13262da21ccd0f506721e443b283990fa22af451f8a2706ee26ec4218a68a2c71a4c34c8ab710e240563358fa895fb218c8cb87488fa3349c80a91ad069216bc69384cb0c461f9457e916319662d7468e8c61163214d415381670fa22404483890f00c601ec7ed5197893a1a4c8cb4afd8fca28044e48a231476218c5b4913913272ce42b0819100a230221cccd27073228244e88991157a2b0451f8a2715320ddc7d381e90f621efc3de916313760cf42378993156e487c5528c7706160c346678afca43f188c2ea921f0fc6457a4c9c6070caa36cc58488971126237c43e82811325487e43885970c261abc33184f50de9457e43187491e0a21942b0819101a22fea1cccd27073240565128a3d22be2aea1ccd1ad0692349c3f28843202a0e6490f50158fca349c80a83998f66458c6598d1d18c21e9c936916f073216c459e50159476405453288710b2e184c3578f830de9487e3f289891402288c51d8a95154231dc2cd85fd10c60c345a686ab188a2da425489eea02b1f944c48a231566453c431869f2272405459c51ad908646b28fac1e9196547465118c9114a143d687a8a7ca32f183c2f650f58672465c87a8a77142e390c517519786721d9453d884323a229da80ac84b109e34743dc8a0111ce28ea72cc0f3170d2f0630685c8911f223c92a4b718d26495231cc4b3008d0ce63c4878b067220ec421883f236e1d9431c8bc106f640545b891a31cb2463e8478c9c9cb320fc4218765236e0ce43c587890c7220ec5e0837b202a2dc48fb9197140a27344c68a8915822a5c3f687eb0c12396455a887109ea469c8fa8867231e213c426865f0cba1eec71251f5956a46be3498daea34f21c41bd85951042163c85c90ef0879465e41f884310762f041bd901516e247dc3f287f1141227444c8919d1532396455b91972002324a72cc65518ca3c2c6d4884f077239628cbc693107e2a64545837b10e213d48008aa51b5e433c2c780f322af43bc1b3501580e64052848c59500e93d2e52d860914b92dc641f884310762f041bd886507da2dc45618865107e210c1f683650426465c5b88ac11c6a469a5b8c365042620fc6228f4b1c6a2a9231cc83b108620fc3b2863886732dc441d8843107e46dc3b2878b0f122f0419c873d0fae2fb48ab91ae8673081c0ff8843107e46bc84791570ba201d419c902119d6031c28a9091248146be41f91af23e947de53387e514d147d641f91f5142e29e44d889e912e229ec5378a6d0e1244e47828b6910ca4904250899b1d3231ac43c51f5908620fc5338a6914b6465c65782131a0a297a5e0cbc1238d2dc63c5883b108620fc3b2878916e229f28f7cdc914b147a65798aa48f9f08143e7873ca3c703a41a34d6d8e161d22587cfbb161e2cb2662c603094e33146b651dd94620dcc52351d594660dcc524495f8122257c049837b23ed455e0779156a39b221c48f91cca3a70edc18483a09f0b1c347c24ed184363b428e6c4db09ba14bc2c251b18cd63a3a725c3b907760e547258e24a31f29e41dd83b9131a273450283ed07ee21847128e55156a21c48c751a7954621944318a7907da0fd41fb91530d5221c48c7884f109a18fc29c87bb13ce197c7478a96a31f0ec41dc83bb067e10fc4f382070376149403a507d942a0dd45214bc1a04646c45e08ac114a60c3c1ba83f306aa41f47c6884ca0fb2b045298aef139a281418791b106ea3f747f383f31e5e26341dd91a7187a463c32e863f0cb22a5c747907c97832f0468a87e516d2311459c896913c2291c65784a509420fdc52589ef062e2cf42d08fed1f9d46de3968022a363289451391e91425469e50289cd131a2b0452987b9061e3f745778fe718793f5629c8f028c73188c5b88a0d15862b148c991c70d8e0d2431c4b718c4646b41a48b7113ba28b451f8a3d000e1b1c31c4b71a35a0d2431191b1000e30c47dd86c70a72469c5b889d90c72289a5b8c3b7061201447198377167221944338bb916e2368450489d11fa946c652d8a6714d21f945b48863195e127434991b714bd46b681191ad147e28f45158d15142146b68d691a7944a469c56051ad97821f948e58aef00a2284a8d3c0512395463e42591c6a30729fc32a8a84a2f72a342538aa6a2f3162441451698816102400c515d90ce454c59c91dca2af423c2e85111871244b2867c59b117142a600c801b002e437c301894a89eb19b427a50a78c2a3fe2036c01b19c201b25b7c3ff2221117e200845e967717ec60c4b07877a213a31dc2070c7526de0ef89938616085c0e948fba48a181c935463991f62ce2279c615037a39da1f5cb4d13cd0e9615d83ea824b20ec01181250a9611943b2883f1086) (ReplayFast.packedGroup 6 0x31768d1886297ef029c05089f5094e137240ec309076e2bf46188ec510ce3cb471288d902ca057419981e324391f46469882f20151dee19285bc83db3b1466541c38cbe3be2034c5c10b72035462e4023867203443c7824b0eca188c41f8d27004628044e48abb22b22a1c55e8abf188a2da459c82d10ac2266c2508191113e236447b8b53189e072c11283f31e2e1eec14f884c804720fc19c8d2701a21e3c12587650c46008c4ea8a0d15862b1454691a3188a2da459c82d10ac2266c2508191113e236447b8b53189e072c11283f31e2e1edc14e87248047070c41f833901a2349c3498765004607b43d88813102a3da4426884b076218fc03487e10a8618f44218ceb0ba205ac0ce8cf10ef632f2034c7b1109a01a43e8884310391f464218a3f076e29a2034c84300d107b601187650c46210c3e8918f03da1ecc40ed23b0f663a9c63087e5244e2ce43d3839513c907b63c78a691d8a07b41818a7a8fa31d943c788430c460a6c17f806903da1ecc6598c6103ba0ec416082750f4e40f443091ca83db1d9450489d113222b045458a69147e2bf409b81ed186218fc18483b715fa264450485af0eca1b1c3e88f03103a29ec6d0815d06de0e8c1f68da680d301cc14d820117ee31841d8922100d232f68f7918897ef28244e88991158229a457e8137236249e434e869f1e162c123e8c69314f621c48b886f50fc618348f441eda4f21a7434f924c838720fc19c8d2701a21e3c3b286230386262450089c9157645645438abd157e2a546228b69195e2ce41688561094206444cd8bfb11b223dc32a8c65109e1eec3dc8e4b0a161f420e1c339107e349c068878f0eca188c42181ed132a27545068ac3158a2a3454d8a6b24c231145b48b3918fe11d462d86090f6e070a1ccca6d0c1229ba0f6cd2704960e649388d2707323e8418d81ed11f62fdc93c869d0d3e3c2c8388c6517de28244e88ac10f7e491a0f6c31b0732349c12586c7197a32cc6308d1d054e07b265ec6c70732349c5458c7f185e07741548cbca4e349c493b8655151628fc6178ecf24e949e655a8ab7130a27f491352778f663a9c61789ed244e2a220e1c2d10386158475292771e5932f618d8d27049632f40f68399952e2a644f88979244d07b60f68ea7185e27b45449227151507b632f8fa10f662124504899115822a2c5348c3d11260e6409b8b2b11ae232c7c981ed062a0e8265ecd1d1872479c5458a99233a0e1c23a8cbca4ef3a646e952758f661ef4504899115162a648ce84750cbe2c0c445891b24e7012c7fd52719a3a213c5458a99233a28fc5958475065617025fbca5b14ba48dc5338bf724e2213a65dc1dd197549c63de88fb14b629744b689e508ea17040b19098a4df21c45be526b8096137a934c38d037a1112930cac3151a2fdc54d494f933a19544a7525d84020b02929c7ef09561d22842c24306d50a261449084a49b36cc5825243a4920d3c41a4f01802e3c028f6c6d322c724642c1515fa43227c430389fc858f3a7c43282c705a2095282bc5830da940c61bd84b7096643bc4e984969f67086c3f890569f3b14e43914cc9a002291264ac66d0aa12bf63de8fb321252b5e01f803d0e990e663808fa1026e2d74430819120ae1d2401e85610731280e4ee83771ed50e669218bfa81a320fc06843198a6e212a0f0c3bf2061034619c87910eca349c1cc8319157a03440f0802315ad105632c841480471d942328c95004507865138ac1157a349c41d81e091fb0abc66441e195322b144c889d114120c6c7d08a03156e28244e8899117d6219c43187f114f607845528c8b0bfa31dc2cd818d017a17841a8808913e623f418a83fc9407181c63286551a9a3c6c84c884e83c31abc8af40d186322b0419c8abd0732349c3c8883b158a1a4c513876501a247b455b8699154a07841ba8afc83c31a4c8f68ab70d322a940f08a270eca183c5018afd9cca2952501c21d0e9a0d6c24e80f30be507863b2886115fa2a948b18a7a81a304dc4f18693132227445048a991f4203441b7837514aa07845dc92431e122a920f0c99113a228241f688611c6a1d2455285612485034654c8fa1026e278c349899113a228243118a7b14062ee49218aa522be2adc34f80d10112078410b88e51f39490e35585fd15c62c0c90fc65f1fb5457e438859713c6487c30987b120061bd2068c69f01a1280e54c89e31322274450488611406457c32f85fd1fb73f0c4274fa188ee1ef43914a03953226444e88a0910c21d248af8ea508ee19747d0431987320ce43c887650632289455d8fdb248626344e68a05063632cc5018d1d18c2079c29a816711e72214479886310ce1fac71283c09fb72aec3b286231fb6490e41d8ac29fb71a4c4c689cd140a32cc5018d1d18c20a9c31f853502ce018c61e89170f5a2c647f386ab0d3e2a8c55a8a790c26165c43886f48f5b15747ed431987320ce43c887650fca0c643d68863107627644b08a29244f32cc5018d1d18c22da409b8b39054e14d40b38ea48f5b349c265883b0f5939d641e89e48f5b2ce45b48b5d0fca0fc410b821d0436218c18d87ad1cea2784506837b20a939d60c88561043a086c01e8089113e23f448583fd2492490c41a47ad8c4627a40c88561007a266c44f88d91216492441a92270f5a018413e8e74a49315842ec84530959)) (q (ReplayFast.packedGroup 6 0x80c03a469b8d363f5a7acc03b1a41155e32a859b1a9a37d46458f590d9a1b3c2ab9376a21f0dbc8878dec82e710f422183c721720afc0b983e8a6ef06044f5537594b237fc5175373956a1db45425371a6962a249b7c77315754cde3c39336a6db2ad45498a8513462a7a9b5cc3114854da61808824a6cf16344134b3f8c3a2cfa9b2c23526c7013c13653618f06008a9afcbed19e90bd617a878f045a07d4135535d870a013c97e4f6b93ba3dac4ec535b809e3c8a9accabf1e0e28a2843c065210d2f7655f8bdd158542be3c690aea6af080c135489d871a22729aac1ff0e7914be29a852f0d994d4e5628703157d4d4625a846297b72a345538bdb157d4d3e54f8d9715653dc630d8f70a69b0bfc1008272990715f464141fd83fa1cda9a5c7670eda2a1a9a4c0ed068d4d1e17f8273057a209a7b0cac1154a2a2c7b08a26a68b0e2c8415343957e29047d38a28a6830bf421d825f05814cfe1d88ded065d480e9018a6295d32ba400d485d8362217299ec7730eea286299dc23522314ce625a84f6a66f08d43af5335a3421d82999c1750b993c464008f10a6631314989532f8ae611849895321973e00622fcc5f926414cb62ba85790eb54cae16f82db0eb94ca617082e50eb94c9e23a81e914314c6e659931aa64b1d6441345f995362ae42fc8aa6a6474c4c04f8b170eb94c868aa85e1154d4c7e02280470ec12ba625f8ae898832a6455b8c4115494c7600d801925fd4c6e7438a8aa63328ec1838a50a62f44044df5315952a2a848a88df4a6271d84507875a8ae715cc2b7875aa6231d742bb8760a61f0f1c21f52aba5562a22899d1331a021eba986c7090f4d4c2e6c88beca6130adc4165307857a083a982c0211c9905c60b88444a397472c52552a9a5522a5a981c99113a228245825301931227245008b04a5ff011c02185f4a5fb0be497dc23304e11da65618abf0e021da297cc82d10460b7c18252f78f6628fa97ac11119c14bce427884d250e1ecc8a747698ed22caa978cbed0e694bbe1018736981f042460752ed8a9a126a975d2490ea14ba64a487f2a5cf0c4c43e4d5b8faa356a972c06f040e2c8280fd01d203e0d0410380e900e94b8e39e81250e6d35b62548d6c84b7222461e802703ca096a970c0f710a14b7e6809170a5bb081496392db84e609bc16d8248a5b321c417d87c50ff220925f8c82b17e220924a5c017003600644a55279961249e288ec2fd04062bc244dc61f0b2e226a5f0c59317c1019e06a806691231fb44484cc58eda33120dfc04f037d42f63638156a0ef0f5483b4ff5871644725ccc59d21790f3e1e78b989e37380478d44598aca11622bfce010afd3d9e3008ff4837f18740df4d579d4e355a2fdc5fb1ecd125e1bd8496a5af13048dd5081843a420274ac767026d1b963728e949f671dac7d9495f812a257a890c021224144e63849138a17f0dfc85f5103a20604aa79cc8711e71351611f8d44a4ef186c93b49b78e1a26da8c5c7db231547fe18491fe8e271854389455b86ee156a6dac23f1b69463e436918e9cbf101472f47ad8a521eb296ac31b15994b4e1bd8b1c80cb0afc0324af1871a2bc23e6c7cd0e6d1fa63f4822317454b4634c8cdaa59f02d490e52cd905a30942cc52cba58e0814139826f05ee0922964c205244121de2d38876a58f07fc80c52c58a961cd2961c4a90ea14b0615a882ca57f07741a352bd83fe2c7a95dc82d10561f2c40152b9905a0b7c4014b1390662c4c1a052b78a9e151c41652b5800e299a959c2e704914a2e00b928a9df33be419f52b183aa01127c0cf8114394abe6118a1c892f43bc24b4435886a2972956c7e515494aae3f28a8aa5531f9454c52a7856a0aec22052a5861e1552951d2550b2a42e2950c0f706ad4a7e103873ca53b08147ff529b94de4a6663b8a7082db05b403a4f9d8a6a3e7294bca3b0e0228f294ac0cf13b54a4e0dc86f69d1b080c74647cf870e1f3a948c197034204ba947c3872095419e17e843a9f9f29747e78bbb14910f3678e83b720cd0a1e1e68286a51b2a6c2fe8aa697ef28145fb89eca517006400d8934a51317444d9834303f6423a943c81f15894a165338a5f14b645f460c5283a3ce453c40f8a6f20e229d2940c1bb0df549fe1c68442a4fb0edc721527b8206010a93cc70116521b24391426985760adc134527781d63dea93ac61f071603a40dc8938a4e30c943935209a41201d2895cfed23d244ac598526190864842885c22d22154936031892d0cc90a3e14781daa4971964425524782e205cc1a0523b81720362913c86d10be11140db8bbea3d318748174c6b9ce231ac57f50bb893a2f62143c28703f642ea713c1a51c4d3a5617d87f91d29472e2cd8a48a31f1f6c1ec885e9df307745954ed580363b52678c3c708021102489c913106932fe66d8abc98bb11d47204b5d91b223dc78b8c4e91e7222c93540239076008a40eca5f061228d219cca63061228e2068c5370f85008e41f80230672492c011883f18ba1d9419c80d10f1e008c41f88431a4e207450289cd131a2a245608a670f66234c6658c611f760eec479481d8eca0ce40688023107e210c6938beb15fa2d746658ad72482218c43383030fc61f948fb83f3141220740f68e2514aa28fc55b83bb10e221348d38cbe99d7169c41a4ccb8f7e1c9465ec2a71099) (ReplayFast.packedGroup 6 0x10e6443890d0b3632242f08d21001611ea1f2cbd515b2101c58b40cb809e0e348ec8045060644d4578808f0362032c03782bd055e0aec1019341088a4a440d0861d024e03c483583e50eb2139c9a343e589f6203c6e840cb809e0114181838d226a2bc411880cb03622ecc8ec8075041e0f9495884b5090613ec21c927f088a06840bb81268873203c89143e5871a03749de40cb80e201cc2c9820f091a2fb499284fa808b0e3402780cb25b610e43c391d91c6e11fc03a8303226a2bc41f2808f0362049c06f8045096a4ac21f2c59307ca1fec2a6882688ff10e43c38cee887309741eb92db0872187430f838d06061e3c41d8bbf244e3b642a3868a84bb0e3423f80cf0f1e0c0c12e8d6889d72a6c5538ab10c82307a12ec34108fe033c275825d01960e346bf92db223610642198b8717f20ba46cc44eb81960e346bf8347085e2bc223fc4390c2e187430f85f7071a013c23f849d09d64a741818d69042618e45518d33154118e69c9859b0c7216ec98a8767230918e62dd931517b24612275c43908fe13ac1c6804f01be048c31c92fb03ee0cec02384b100361bc412e8c2b04914bee1818af09bbf1e349a2447f88fe037c96d838d009e1e3c181827115e20754022447fa5b6377c23f809b01960e346bf878f06062fe45c3841906814b6e065838d01d206dc6bf512f8f1a420a6efc0cb009e0e340d88127012e1e3c1818af117f20cec615c40710b92fe61c6804f271a09c223fc38d009e11fc06f801722360bdc3c78271141e164c413854d09f518e6065804f071a049c17b93c706762bc223fc78f009e0e346ef8045871a013c9a68075071a013c18185931ad213ec23f80448873032c1c6804f025a30ac44e80df036210e431c8ddf17f244bc96d912f0c72032c44e81b1009e0e3409680ed0f0e4ea48ec801b17994b6e3c78f2309fa15149a68074a25f1e3c065889d009e0e3409680df185610e431c81b11bbe2fe402384b50036262c79192db0402442e2c9807497f317cc2598bf899df080417e8af08c73032c027838d025a037c3c7838d009e0c0c2c6827115e213fc0ea84b1008910e602784390f1e378221cc0cb113a06c4027838d025a037c21c86c31bbe18e402780cb113a06c421c8cee9bbf07dc885801899df17c43614c2b871a03a45fac1b71271032e3c780ca899312c427c411b81fe4f2c2dd40ff8b3a166c54e40cb81fe032c1c6804f02360264083810503624b2c5fa84c9004230aa264c11b01960e340d88939009e03fc08292db03420cec5fe411b81fe032c1c6804f02364f142648ce1096e12c49e1801d02020924378c30304e1132606593c501fe0e3402782f715e209c40fb82330992040c25985eb25fd046e07f80cb071a013c07680df01d2045408f80c7023613f425884b319c2044c17b92fa823f00840fb92c709ca00649e184b71799046e063847f217201d417e93c881ff032c1c6804f0f0e476407f8ce109724f1427f80df0ada2f545e8811281ff1e1c1c6804f1c6e032c07f81a10362024449c84b501d213fc27e85452172419c03a40cb871a013c37887871c6e032c04c811f225e42e2065c04f071a1bc43c391d90236185c30e8ce10972032c85c8cef1bbe0d1a677c78723b2338425c8cef1766044c00f84990b1a13ea065c6f10f0e013c06583e4a3b308d417b8270a25f03fc8978090823f046c3788787071a013c71b811f068e4f1c67080ff0342024421d84b51bbf09743b043e58972161c27d40cb82361bc46778787071a013c71b86170c3a187c23f854d0a96010c9de80cb163a0d041f287870bee0ec48ec90e91bbd476607982f7279a3384996863c99df47642468ceea79b4f345538ab919aa2ac29e6ccd1109d4a7694e878d25951bc608f838d009e0c0c3c78d6915e207549e490b903ee4f34021847f009e1e3c2c986f109f54f361c6804f02021e3c2c986f103ee13ec2a68303104e09c41748248a79733443208ab0a7934f1c138843b06c609229e3c09b012e0bdc138809f08754f161c6804f127213fc27e81b70a8a446e85c911b00e91bc61c6804f278a040c25b84b3020e010c3788ce0a78b0e34027830304e22bc40ea84c9194604041198ce109624f0a264c2490136025c26453c38086044c9e0c1f7045e09ba264c4c9003e044a9dfc1a108254ef607f81b11afd44be25a912ea777355411b8b78a77332cc0f189ff0e0634746308f9d06420efc41a8893194a3c0a9dbc56d0af21bf2277d32b104d0b7e9da873501360b7c2778822a76b1cd4612882d09df13bc72353b38bde041c98e53b194863eec51553af90d63ea29d6c38721054eae13e87aaa7531e049a253a794e217f453753a5827a48729d1c7811e254e863dc87bb1125253600d8017003225329cfca990bfa2a929cec70314ed4e6e7098a76a4ff06c493f537d94de4df453a539988c213129cbc7d7104d4e563be875aa7272a5c6998a94a63b005c98e5391827a07141d3538f843a09629c6caf103aa09229c5ca4b06e628d29c4c7032705174e4498c3d10fa174c07b8e72a70f04f41d34449889216f29c2c2af05254536102914ca7070c1c63b52e383ba4b8a9c0c237223130ce0828c328ba7349457f80f70ba54dfe01f803b0bba26f2575ca9315d62aca9becc6514f94dee52e860714c54de61d8832ea6ef013c96e4fd79642)))) (q (q (q (ReplayFast.packedGroup 6 0x33840478ed48083006400d801700da267424c8f010ede248401b8ce1011e01041e68391166a383443181911da23b561fc84589da323e444f83fd043a34da706c0190036005c036899d00820f3459a8921006e338404787ef0fe2227c1fd845996de255a1e6cf1d03c2126478083770036006400b8921006e249c1e680511e2a219422c88668083006400d8017124200dc706886510ce2ee43f88693113e1aac0204e0d89323c043b7801b0032005c490803707da257c76e821d07f20fec69b889e966b2ce4854406d8036006400b806d166a0c1c1878f1d24a2249a59acb3500d934de5f587ef0ac21d3a59ac4991e021dbc68a894d0036005c00c919107e63f82165c83106160c3443e89ef0596227a036c01b002e00644ab806d0b5e1264780892111fe338404784971e3a0ddc59a883116de249c1e690bd00a23c548bb8e0d18623eec19781591fa92cd66ff8b6f124d2496419882f0ede3244430919080db005c00c801b166a437c2d1892500da4f6a59ac06d129a006400d80171a6e4bfc306905a80db1264780876f0e7e006400d8017008e338466d8b690d26176486f8b3500d9331610e83750ede1d2c418835906aa0634385874f1e0a331407b89f315fe3d54768494f994a20d24a3c703101d24c631a852d10951f3e34980408933005405740ab855a09b2020d31d21bd005624c8ed51396005c00d8019128e25bc61d80151dba0e1c1258041008a252c4a7892715de0fcc7b287e312622e2c4a6928b124a02ac3e791b72595253e4a380451296005c00d801912de30ec24c8ed513962d8c928894f12693d9657787e30fca02ac06249478036006400b8f1d128e0dcc00a8956928f3c7424c8ed5002a3b7418380170032006c7b2892510863f7495d83f3124d005624c8ed50036006400b801507da251a95dc35506ae006c00c8017124200dc4328bb117721f8c6fc80ab017e03143a188349ecb126476a89cb0036006400b80370d2e2e2c43183ed05aa005476e83071fba335c4938f650d2e19146d9901588d627ac3674b078c8a2c1a24cc49921be185424c90df0036006400b8d36991f165c3c784fe8d7f0c0c3c78d6489334f7400c801b002e011c020808f27b24aec64787870ebe24943f188630d260c0c43885970d7e4054416854d09314aee020830310e2165c3c7827104da4aec1c3820ea7b34f743c693d8a7bb4f743c293d986064f62287c7850a1d4f7e3f189be991f1a842d189cb0032006c00b8047124223fc01b808f169a2eac43184cf07da06343f182d5002a1d7c5718edd0f02323c49a53dd9296272c06293dd1b2a380a9eec94b018a129c3b68b6927b720fc4a653d98036006400b8041011e0e3413853d781d606e40944d4f8b22353a854c8411299272e2fb80190036005c4e5899d0bfa4f724e5c5f70032006c00b804719c2272c2f893d693974f642fb801b0032005c8548d37139542a62fb80190036005c023804127b64f7c69b90a8a7bf165c27c53dd9a6e437a9edc0c527b617dc00c801b002e010467085c7025206f405753db88ca17dc00d8019002e40bc78e93db21521e243c7893519323c029edc0190036005c0238ce118254f6600c801b002e011c67093d9129642a43048c1313394f662fb80190036005c023804119c213fc2cb8ed51396181c59a899ca7af006400d8017008e010485489cb0b2e1e0c27f52078bee1722009c59d00253bd62d28ef4928f006c00c801710ce2ec434992ff21bd24c63b980190036005c498894f240e4f6449088ff006e36ac9eb86590cb62b8c0448b03128e1efc42682a7165232cc3f952079d2a481a9ecc7ef240f481c06253d79b56006400d80171262253c47f80371a3a212c427894d0556481c0628e950afe1a5c41f8924929f1dcc36380170032006c4ce894f08ea213c2dc85c10762033c2da81dd06563c741a38387015d481e00b80190036011c04793d725fe1a4c90353d7802e006c00c804719c2023c86f8bb118d20fb43f1875f0f06252c9eb836d12ad4f5e6348bb105aa1a6400b80190036248447f803719ae36ac49380af27aa3b3c9288f1ca7ab39546a68ee0a7a712742f953d18c2612ec2f953cf8a8a152c37d4d818c362db208fc67d1b01040e30b804f0716041c081811f008d4dde3b28a790ece1db453b937714d94f3626085ef2797041c081932100854c7e2f581a32625417e9969313034617c25e5c8630d262f2a6eacb4b1d6a041c8744b9995b2130411b878126224e0482f931f081e375497a46f18b3a3fc442585b90556058c29b8c3d110a018c4568907127e2e649e680d706464f2c3788834a79b002c05b8faf08f12e662ce85b90a6e11d423387c12796035c05b80b5106a1e6c5cc53cb8b7214dc584863915fd4f2613c83a0a78b1a5c55853c3a12a33829dec92f14ad4e7622e8f9ea7272a7c2cd8a92a71b4e7453d4d719ae203fc54753419bb6295a992caab15621ecc55752fb9fde16f496dca8d08ea2afa6b8c0ff1ae14a7653e864b14dd47666e48bbaa30b026c18241ad820a06b40748126a26b212c427852d02b64262835cd5114b135fe7788b2a9a43081c03a4cef804230ae0ea8e2c983f1f4c67a4ae5894212945724bb399a22ac455c86411535203e1838b228de33e6c38787c08c733acc1858ce30f81139e230847f8ae6147a23dc1a30d85) (ReplayFast.packedGroup 6 0x254e522810d14f6210452c830f23de01048c88a1712a6155453b4953821a29ec42091ef14b21f1442a8f15145d04360868793108e188c3ca8a710c7e4a743228a750c1a1724232895314da3b5c245848114ee148c3d98957212629e24abcb491a321e0c7e6931e92a71e4c42386230f2a29c431f929d0c8a29d4422860d0b92119422c834f12a629dc38187731b85254e3ca8a711f12033c3068a450efa2e0c4a9931f0d6e17c400b93232642277c994910501ce032451783af060e4cfa4a9c77d0f2a29c4493c60d0afd043668e884f109629dc3dc87b10f26211c31180410f2a29c452289e912e221141c8810d14da33d43c48a6f0e6a119464d86930d2e16fc53a816315da426492b8a78821b01043ca8a7108b20d3c3be810d0bee15fc3498c9a8aff2e0c9e685ec821b1ec422c834f0efa1cd423287b90f7601043ca8a71148a27a44d889710b7229bc457810d14ea183464d86930d4a1a9c2f780f30afe21941fc8ae3160605541df807525ca28ba2bfc7e310c23fcc3ae410d8d2e36ac2ec857e80831e545388a45136225c44938a59108220f44218a7b14fa29cc2ce8a6f12a629b402085f70c1a29d434b86451aee213c2ec8dab0f7615fa020c79514e21164417892714b2210453d883d14fa210c53985a90b56254c536834f12ae04342f78693106629144f489b110c61f8c3f587ed0eba3f74109889500820d624abc9e913621d943c2877d142e29dc3d9884b0e4a234c32882c8821b11644938a59108629cc3ca884114f6254c536834f14e229144f489b112e22e0c98f85ed01e620cc7ee8e7306b2084c3ae87e321d2218c08686a5220a227c0e08ca492a716745378a7112ae254c53c8f3b16921e0c996931e92a71f945e587650ece418c53b492790661e5422c8a4513d226c46e48d51177238bc7ee80bf1bf11e5622c8a450f2a29cc4218a59124e176e66b85db1c5d249e522879514e6210c52c830f23de20fc53d8459167a20d453c870314ee1df45888d508f2b168c52289e9136225c43508b650722210441e8a7b14fa2eac6a58d5d248217643f187eb113e2e2441a8e5d271a1c444938795272a21f453a8953093a03dc8938b3b0bc92e26188831310fa14246f84b658d42371a59dc60314d92cd65c48e2e95e7187c0278c8e959f1e24831496f8fa621524a7c1d504811d0e30a8b9088b329149328acd0e8603b4460820121a6116453e883d10763fd452c8de519ad1166566874301da291493288c10402434c53a836f1a2e0ec422c8b5b14e5116622c8acd148a49941b7894e8e8729149328acd06de29bc4b78a7d08b21d0c4a7c83f108647bc53d905514ee4ea48c4474394de25bc53e8a730e86167494e8a6d0c1216e423a894e92df29149328acd107220f441d8a7b14b229cc4b7902a937f03b441bc61b1eb51d0e5398a450e8629f441e91ef107a296441c8bab14e2335c349869723122bb453a4743959a29149328ddf14ee29cc22c89bf14f621048f78bab106e1d0a4dfc36f20a920de6ea8a7088b329149328acd06de1d949bb8837268a29dc3b98a6d1baa29c41b7804f269a291422c884314e62eac1a684ce88b3375453889df268a29dc4238a4514b247bc5d58a73107e29ec3d9899d26fa187c44d859709ea335c25c869308b206cc37b499da11e47a24b7c7090e0629e49d48a7692d71e2c9a2494f9fe229dc1d88ace8e87296453c89e9136225c46fd88651716219c5d587f114ea1a4c3538a71113e18542f780f30e85040e2598102802340bc7f6854b00211d0e1878f290e8608844a7434f948a0d3c8c48b8b10ce2eac4208a750d2629c452c86151a050d3e53c876d148a47bc4208a7b2482311434b834f14ea1db43f2870915e629c459e8bcb0b3a1834537495f83c60024012832d02c63822224c8791d3211224abc5a30b3a29c43078a6e92a729f44a6cad514dd252e0278d130212325c0cc8c66926b4e045cc823715b22c5c0d083689267041c5a449278c8a20bc492c84b0f371e6c3174921807600f442889a88bb3218c16a8866892f0e241eb843e818b0e345d340af8c021b3a023c59d0d422cea01bcd5d1495006e2a685c8803323f419f4017815e30ec24c8f010bb2125c4a691a5251600dc06280190036005c023877d262d23fe3dd83bd10991f3e32e86ad8f72212a24bc841092d176622c80af18760fb424b8841002e3c7400c801b12be0e4401b80c509323c04023892111fe25347cf87650efa1e0c49a894b18c23474659870311a6059c0f38fd2892f1264780801b0032005c493845907da01441f98f1d12be255a22cc01b002e006401b80c5008e4f7c43243cd86620cb40b182ab16c902be1e684991e02005c00d8019015e25bc78e886500a225aa1e6c7e3002e006c00c8037018a011c4df406d8a5e16e201bc037015d010645a80fc806f006400d8017006e254c4b584991e021dbc00b801b003200dc4a9896f1e3a33840478e3112ae20e44a6870916d237fc62987e510d217643e7403789323c0400d8019002e01b44ce8037124e0f34718849712ad00de59a803719b642a201bc0410032006c00b806d133a272c24c8f010ede248447f803710c206447828e0d08b20dd410e89251922331469b88310e16221c1ac887d126602cc7f785bb0caa1ab222cc01b0032005c670808f08b1383600c801b002e)) (q (ReplayFast.packedGroup 6 0x13c441a5417837a0e0c2214dd79f3a379a3edcd051e8608cc6eb40158606165c3c786bf105a1f1c3e987db177e2dec7ea81bb0af2389c22082eb002950565e187d316ea3a0c42f82031a15504e3b98d6aa7a31adc08393d0a823168c70943198cba0c648cc4b0595fa3a54582540f830606aaa06c69f03061b3aa05c78107ca3d3a378c6f11fdd50261c286171295501e18680d3066150164178833122511b675787250e46078c236540383f2325a9e4c60f20c54d46241935087df0c3c43e8879113e0fbc9e454018976184c78e4f5b9eb619fc0758b6d17364ffe78081fd01c14ff602193fb827e03329ddc38127754fe630d85cd16da03829d7c3852775046e2d7811a9f0b20c47c251d9869247629cec02127394a8618392a09e8f18247a3510f8ede34520a5d10f1599039e33f93ae8123039c0484145828a024209fc13f0121043e0a5809081e3043c04840dd81ba0242070c0e10121037e06f80908193032404840b18162024200fc01f01e1054600f8150803b00740a84113803a044a9fbd29d14e54fd625b86170be53d1e2ce8f46a7b30e1c9ec4c1581d61a0460a4add809e2b72351c6a327e703e464553f183fe076a4e9c9d318b202420a3c14701214fbe96380e306814fb60ba8440a7d7166c2fe8b4ca673120c99c53e9837a187c37b53e78c26312a9f2c3d7166125ce4198972a24b18dc22a850c8b6320bc42585b10e45448e89291229da70cc42de8b251da5420607492d28aaf18042ec85569ea70dd466290811ea603e441788311f0a3b046d6889e95d303b49694101820a040457453e382c2059c0574d5f877a357c42653e181264e8a733c0ed17d11dae183870106e21dac73353df81e6133a9eec083010a1fca9edd0ed080e1d846e4836321b94f661ea843aa79b06949914f9981da3e62114c22915694ed6588875e95d32ba404853a989821d6a9cdc17705760cec1f0538da65a1b0a9bec1cb189d2d0e1188b42a3a345648e846eb8dd63d729bbc68316e94cfe556859d152d4c7650f859d14354c5e039806f0d16463a988cd271069431604c809710053ae650a83091421356e5138a1922ca2872066c0cd0121042e75c8a3a8087042c021442b88562aaa48ac2e905b6209216fd3b505be1cda3d6c55d04fa237c48a80890d4e1eb26a2c1bd10e2111266acd050212328c6a247958f12356a1f4c3e90f2a001c50a479587d228846f58ded07fe0dbc71a8a1d0c021e5450f90c501e633523cac3e90f2943364138431104541be51387b314451e56003884314290fa65088ded06de37ac1b98871037a44dc1f487950c3641a418084450886019420380170b1e15ac37e4795837a0fa47ae8a1b037a0fa431f8a1114521e5421f83ff186228523cac1bd226e328c00b858f07d201943ca83ed082e2ddc8b84795876228a40de8443056e13d483743e9837a44dc50887952622005c2038105087e110c15b90cd0c3e35240938177218a0fa2866c1bd1d524332988ca29037a25844ec858f0dfe1bec30a861b0d261ac450e8f811436287c32586310c5e213c4258bab0bb214b40c488e68f2b06f489b8ca3002e163c37f86fb0c2a186c2bc8f8122c210fc3ca83cb0fb2285479c88390612289c59e8835144a1c0c3be8a22a60b217c20b856aa26f0bec89b4f5d90b63d7468552ff837a21b41c483d7088a41dc1808bbf1a164af2965c1bd0c3e1bfa0e6c70d106a07343a64c638cfe318a8f1c38b23c54af61eb92bb90de217a958c69914693c360748f0ca51f008495e417187ae2efc40a817106810b7e16f928b856a0c1292bc0e924ad4a061f68b8aa4cb21ac68592f910be16541ef525786fe0d02071c0e301211f7e3ef8c1aa4132e9497c514589c245128dbc5750346005a893c2370f0a2de46aa51078f0a44161be93baa1d30e1488350dfa6221d8471691a1260936fe010801d25621d5439b47f98fee1fe400b446d90f211b458147ff8ffe36fa86cc1a5002d42a6075817b0b99417e0b089ea8823026404d8410a0b70fb46aa502b9462268c51a40e581ca02427f9c7f107ea21927f0ca4f19ae298a7eac8712501396e41f90610f5d32ae3858e5a815707d40558caa9ecb12d47aac48109ed200600b823b051a20041764f3b89823c762f686b51e2b17c498f85ec9e0341a486c4edd8e6e1cd4103849100e93b5607786810b993b4682f85ec9c1b0af41054dc9a65a4c4a6e1c781210535465598697155534a675389889a0721345584c978462076a647c801002d319e201801698a701d434582fd24d12f2e0d28d2897131e14181826a812703b45c440918122024a5d3c5a30bc902561c38ddd21724822049c0950126005a5c4c38706824a3c032854d0ba1143e109850e8f931fd403987c9104e14f44208b890f5d2e461e3840308812e264678e2896cb06f430f889c967708dc3c28e2896231ff43fd801692af375c2fa4953843a34ca3cac86f16ea10fa22cc4b91ba104362e485cd091603bc03a404188b22914020810d14e620fc4218a7b14b20c3c59e8a7923b2084c83587e320a64e6a086ca45021a29f441e8a5923de1e5453884591b8e2e2c717869314ea03cc1a7c6150bdd043622c8a4513d226c40868a7b108229648f7830f12a629b41a7873f0fea4764109875d0f0a285c10c8fdd17e5254e0868a7b0f2a29c44a98df314f1) (ReplayFast.packedGroup 6 0x4145888dd0a8771ec41c28237212a1e0c6aa8c4d0342005c58882dd25fa4cdc2748826a86f328c53b53f58f661ef44e88a09132207b4534536fa6964dba9e5c3030f62209c8b8878f18be093432286970c1635342ec86cf030640925d7c0951cbe0e045c38c59022203c400b84bd090a2eba8ddc6bb0d72005a580c825184a200a4c1cabb0f662b0249ec30120d118e68dd87b12026165c2ca8871204e20946a4830100ea18e461d86810c364f5c0d18f708c732af43dd87b9140226240aa8897127a45cc2cb824d0c06211c0468c3d1a9216540da817f10e227242cd8fa325ee18e45808a6508060f1c4c18fb1060e3ed48124b01876e0c2477a8b01065d3e8e1c490b901d23e8c21f501390e22c4480993caa3771ec443891bb09864f2c9fa834f820e0d3aa1ac10f241621128ddc7b123764fd643886b50d6e4f2e588801705f620929e2c31119c54d9e0fb8b889d8f0e1476352198a8e16628f2c4c109864f2a877cb11104d3b1e0848c4c8a77180c67e8c5f10ce17642358e551d8e353481244d18c0633f462f92191a9a395429d846b09a1317e9e28ab28a7733f430185392432218c32d84d10fd62f1c4c88abd0f7e2214461940e89a3180c43185d910ce211c8128da903060fec0c686d32682179c69c84d309a2317c55e898914ee2aec53287bb27422c0c0178b5311c614ec8374c5f8f661efc4c88c5ea04b392c55e87bf2605392e3dd87b326010406438858f23ca1ac43318513020133f62ea869927e932564388c950cc6040603a84f51fa902363d8836f286a0234837902506ea4d0467e8ca31622392c8a18b8721660d948b980f3002e08f48fd84bf0eb611641268603099e4c9409281009c9733f4046906f06ea4d04a1a902519462c441b787b107da43bc72582951a9209348bc8d1718764d9c3048cd51ec64c94668859d0b722e2c57553678f6250d48128cfd011a41bc1ba934119462c448778e4b22f20a541f6836f22e62eac4338bb1264a1a4c9b381bd27eb4f148a85179a172105c8bc53679a2e21fc9fa83010b1e13d46d74e4ba86a023483783752682409467e90ef07da328c588836f0f6221c420d8427084a345c72593f50f064d9a9facc3b22e6166c5658d490c4204c40678bb115d616f2725c08d204a0dbc8378375268250d420d8d171876109c67e90ef194634140848cd521da08f4992859d0be22d2c86e85f71a92049c06780df0b7a11946e74cfda04a02348378375268250d41b787b11c96450c6828fe503aa33f468291431fca0754674810927ea105c19f53f5984a15ac9fa8790a78b1ecc55b4e4b811a45cca1d909b1a4e409418d9435286e30ec60b937f0b364fac81c93c510923f0c8cc91750a6e2af45008abb22b242647258b38a78b30ec9bf9173182e213c979863f0cbe06f49e25437811a426c1b7902520de0dd49a08e671a2e07741d89436a8770dbca1a808d204a41bc1ba93410bee180c2fe8601049a30ec7338d1701da0f4c85c904d09160d942e583ed20d208a443254398916173aa1bc0ed1a4e213c31f91e90ba235e48b353c5a2ea459c944c61f1d5145d63d987bf14122c1456050398d5640e28b9caa50f662a82812c08d20de0ddc97b4c3b95321ecc54a424d95161ecc543408d945202341bb8a40811b28a4046837526810236562943506de1ec41268871157202341f68bb1171621945538ab119aa468a046cab922862a9c8e1915525a2218c56187e306ce03cc267808d0bce2ac4076849d0eb60494944424d86de50d41268ce91b9a455c0828c3b216644dc8d181bd204937362028407002d33a68779142849b0934a1a8fd10f6237346748d0527ea084c2bc829522e933a6562917319d1373612694351fa204246e65173954e026458885791586465c9688ab899d32a9c2c6836f158a1ec414a88231586468c01193250d4231141098ce906d53736553858d06de1ec48b98295104637348d1802304264c941b286a119d145ce3f18579232e40968aa88629b9b2b143d8829522e50936a1a836f1a9209348128aa719462c449a987b1278a42cc5c38365002e03cc11e91fb097e373454d80ed136537366e68eab157137365468603286a0dbc5eb85111b9a133c99253c5951a2a9c3018ca316223f441b78abf07da43bc9e2858f22e2105c68b8a9b1e6a4b6c595836f03ba3dcc1a353c597622ae2812cac522863d8c8768cd5157232a49928bb3278a2a6c2ce8c9a849b2b14561824d204a450a126cac306de2afc5468fd114522a9c30184a7049a2a6c73380ed03ba3c1c232928917b7367c992424d95862a345ed824d0ed150d69278a7ca5ef4bdc51d4bd790e242e421f843d03760f3e1808074852b1e0c2c6882282a30f141e7837b07fe2f5c1b2801d075e0b840ec938517fd00760a8819b0039054614a819b02a13f8e30684c30bd923ce5f587ef1fc514c65bc836480c3018429c853108da2edc479526b88ea1dcc304882f0e4e30bc0f481eb03c639c44448c3d0a6649aaa19c781004546ae5168a4309e246aaa18c61515b550be1b9942d860e3f72a15c7ef16b150a63c28303204e209c4388f20a84f06f443880c4a84b29641a4837320fa01145164f9793b616e45848f96a8471d6c24e8cf2a8430634433541f83aa0822a0ec7031df111f658f847d0e754b763c692dca837078ca028eb2a833))) (q (q (ReplayFast.packedGroup 6 0x4948b9842b16221d6c261845993be005a1fec84700b24d0447c830f07e6317c39f83fc8857211c02c934111f20c3c1f98c5f0e7e02341fecfb508b104964238c5f18464d02080c84726820dcc62f8b9319fa18046348c571a9635342ec89211c02224455e87bf1dc10206423805926821cfc3d887650f0a1e0c837808d07fa0204092851f08561a4c2918a09157a255458880170aa6156c08084d118be210c9fa49558a462824423805926821d943c1878520de0234040851f0e7e05fc26883f3165d148e423805926821d943c1878520de0234040851f17261ecc291817f12aa40943f5926092ab210c47c83f3061e0eec7c6452388561a4c423805926821d943c1878520de02341fe80810a3e1ec40928b931622005c2a9855b0202409462f8f0b165d10ae42380592682020466b8b2e810310ac1fe8523002e05fc42393250f0a02343c1824d00b24d0439f8b930bb2218c66b88f908ae409403d8081178a158c3f58991157a1efc67d88931876494497b925b060e257c4248ca51b39115e0298651109e056c319863108ae157c3cb850d13a23ac2215c3fd0a46005c0bf8847264a10ac3b2878520de02343c1805926822e4c34b86a518be21c40da851f204a369432892f7109e0ec4379c389087d147e7da83f9061e219447c87ed0a3d148e42393250a46317c34b852318be211c3c1824d0c16154c02c93411a9a1b765c98dab0db9148e2a98847264a01649a08b9310e2148c2ec886707f64094328884f02b618cc31885030b463f348b945238b1e211c99286930d4245cc96b8fcd0a46150491c456f8b3a128e23a895488570ff43d883ed0946100c588801710ce1a4c37987b30ade354421588710b1e4b5c7e688290a46108c2a086fa8adf1e14423808d07fa128c02c93410806005c2a986f316220fb4433855b172621943f68e4b1b4a4bdc3d986930f6204940808c5f22a2196c261884f0bea058c079835712e6494461d41018b1e04042b78c948de71d943c2906f108e02343c183fd0946100c588801707da219c2ad805926821cfc504851f09a1156e423805926821ec46a586a71b5645cc9928c5f0986040228fcabd1f6a0b1c419830703ba1c8497b83c5071249441a38c3b233a3dca251c3ed0f0a41bc423808d07fa01649a0873f11f2128c4e88a090a3e2eec10c8bf28a3f05fc20944a3908e4d0447c8b93061e0fb4209817f1f1a2ee47da83bb1c950ff64238785011a01649a0873f17260b0c1fe83ed08022ee447c830f1fba409402983bb1f1a134222ccbb910ce2e4c34f902500a63c2c2ad84d087fb0bec04d884700b24d043d8845922e60ff46d583fb285e317c43392f710e246a434986a70b2a4b5c99290b90a3e110442186f30dde06ec8de43fd908e1d941618783049a2e4c1fe8c5f0c16128c8128d4d1e161a5c9928b2f908623e6534855b8f662992268c9d117e5128e305807b01021a74597886327aa1fac3df8abc87fb211c161805926822e4c3d891a90b2a128c1fe902489471ec48d48595108e01649a08bb909460fcc43086a5264a210c6cd921088b3211c3c2808d05861e0c126805926822e4c3d884d11a9646a42ca8459204a1aa4251c87105f6335c43187eb14d206f4678445989a20ff66d292f707122f5a02cc7b1108e016422c855b22e6493c0c2808d0c0613441fe817f0d56219c81c818d0b46179c992849d02022dcc00b43fda086211c02c84590ab6493c0c2808d20de45cc1a48b930ef213445c092f71ed63dbc1fe9025077e2f6c42786931b42302443343fd89461aa45dc8f4100a20ff445988f89703016422c855b030a211c046917309a2410c5c98b81204a493c1bd87b100b211642ad8185108e02348b984d110e2180c65181bd202644dc8d380171fb61a4c3588867264a0fb472c84ce9fb706f44388ff90df6186c31f8fdb1875410e42387b100b211642ad924f030a02348b982c309a2176434986a1264a328c00b90130202163c2b7812519292f6e43883bf03c2213c61d863f1ee12e06301884709462e045ed4b938f7a1ee455e4b81a7d646c461d455b9702156c5c98db502120db25c9cca3249d2e062ad90ed249d22a635a86b7002d1b7e3c282370ebd156e92781090ab51b762ec90248ab71ec442385f50be2156c62f8b9307da373435c8b8b2649156e35b86b50dbe46a400b4459962211648b981110ab6317c35b85f5162211648b98111287d156e4238b1108b245cc08887e3184e4c9436e8b8088b3211c58887e3286e1ecc4328d5d07da4c944218a6908b208dc874445987da41bc0288c3325ed0166126805901f71fec22c4059849a016425a87830eb61f8c9898ead22e631a462f84b50f063ab48b985970c3e13dc7b2846518764664927863f2401016612680590f0631cca1d80fb01be0dfc4d940fba87a03ec2ad836681f73ab48b983ed1b9a03ec5d88c5e80b3093402c855b8706493a07dc61f0b2e1e0c3d8855b081603ea2adcb112086005a07dc1b3034a1bdc31f824680b3127402c861f0b2e50f43c1836706d2373411e809f279a06cc20586f7025618fc06f824680b350f47569173287641bc62f83490c0233f45d88f871a9a179c2f083ed007602fc02c818d01f616941b388b106fe22a443c92f701b2156aa1fc7e30dbb1d6436e836ca87b1e0ca1e84b9096a041499091faa87b) (ReplayFast.packedGroup 6 0x7448ff5041861220d44ec899912b201541db88cb1f1e347c1b989e913c2410443e870d1d664092820c7050e164096500940b14093e3e38e8f8e91bb192c7dd807900ee014c1db830906ee014419791d322ee034c2d9813d106a22f446e81d0a0231de426d4e9d889a3a727edc2fb10e206f46a2844300ca24da7e6c07300de1a3a7dccd051fca38d27d5c77d00453e6619189729d030ddc584877503d23b3c42594051d023eaa7c6c78500453dce30b84f90a0212ec0114f55a1a249ea792c7071f6d3b2e46681ee9d6308dc1354e8190660c2c7ca85b8815342cc05483669cb303842e7453b8f7214ea725c2bb02ee01d26d8c591091a14026d2cf2b27f5366e18280731cb535460768ba099fb06d45c84cbf9b0a11e264fc59d1679325624e8d9e98bf29cc3228a7c987711bc393406b80d610ea61bc3bd1e4a3bc2610cca91cca15d46e68e3484d3373400b9067046609a25edc10904ba39944c586b5002d2e861a1820717420d025ddc0d900124b3a5c9c4a714d92e069948ecb104d2d76244873c811701cc3ee808a96972d2c30b84bb1bde1dfc08385ed0af244023edcc0f0fb52cbe3288892941701d483486f50a8a17224e5c2eb23ad260e1878d468de3192c378495587163e62272c125249d07de25984b7009e17dc081812d025e037c0d981f709ca272a47cc04f2782165c30f889b0a02117434ac0df23f604b222bc4b31ea90b4e35a904084bb1adc505424d8e9a0b4c3a4418186fe345a092c69504ba159422b8181024a317c126860b00b22e4c8ac8e950d3e409432d8db31e16213c97b88f902c649447408c3a84bb1a5402c8d2708ae06049a5812518be093456b8b930e961d24252825d1d2a1a7c43287b30f7e40949fa8a091b663c2c4cd8c0925ee2324808925118fe30ea34ac45703024d2c12680591a4e50ac22b81812696049462f824d0c16353412e80591a4e2b5c610917508ae0604423812518be09344338dab07da06349a08d39070638d48b9425d957a1eec500845700b2349c6108b93285645646228b6919b62ce461382d109423a944cd8f0b16b906060928c5f108e115c34a8767157a336c34f8ac700b2426c3b2818122e62e4c12e86dd25ee478498c93411b663ed4725493381c204b2408c4b309022cfa36ec617009e4d7464f81b11a26378400b46958996049462f845700b2349c6108b9315ae2b1c34a8abd14021eec66d8c4516722da434f82d11d4a221c785890d2486302234ac12518be115c56384cb18422e4c3d987bf14121a5431c8183160a196c0b0884e8d2b049462f884708ae2b1c0c0917300b230843038c3b22564bdc6d991751b5236ac47c9009268118e674a8ac70c721a7c5828d250cb6246482b46399a9a18e20c0c4cb024a317c22b80591a4e30845c9860119fa06046a692530bb231a4700902522b2060c3df8639986e1b4a0c0c12519fa115c3b38cbe817b1a54322884f055618042d185e327c602bc79888350c62060405e8c3d073644522adc8710606147a29dc7bb19b62ce47528b688a470dec5eb451f8b2e3ee2268c6511b61115e02c898287fb3fa437d412590e206f41fe8c3b08ae465c0928f71060218fc2688c3924d1134602c87b10f22213c4128b0107620bac22044578f62016443881bd0d260ff461d861b08ae218c3f184d10dfe13d6331906889a3186c43885950b2e163c3c88d49104a0c0417d8075002e068c9eb445790e206f43498bad01890ff61fe8693108e1344992859d0c962e4c43188670bb2361c31781890abe115c81244d18d2621c402c87b100461acc358801705f630d441243fd837a21c402c87b1108e465c1fe802309a201cc1808b01104a33c43f182eb11f2505c577934089a30ff4126860900b24dbc61084f50df61be42ca861500ea45cc9bf916702aa166c9f5903922e90ff61268609108e01646938c21264a3fc4325859d1fde20d42dc8163016e0c8c23a80d7157a280445593a0824b41a47b8405980b2493a080c77309bd02064998b1080b304040408c5f00b21804303860b22e630ec499824c80b3020462f8847024a1f8c02c9341108e13449928aef165d020642381250202020402c83fd268110ae35b8c6c87fb06d443887e302fe2e4c3d8884715de218c43288f90d260fe40ec86fb0dfa20b431f85f70602213c83484f518764c947f786a502c640920ecc1b510e220442ca8b90824b04040bf80970102211c02c93410e7e1ec40928c5f10e2409c411882520de02342cb86390b2a0c0412687b30ee601d44e88a090a3e2fcc1f683f311f20f1c0a083af052607643ae41258d8e040404080590f62211c291932507fa18fc32a8c3b108623e409291730d764ea468c842b2852156c31e43fd908e148c99286c70a76210c1fe453b8202026404088470f62023418188270362032c7908599049a151c29d922b216e45cc35d93a9034e156e67f920a8a47156c42380592682134634b86451a9a11ac36e4101810201645c987b1108e2c448098c5f09a24c94322852311f2255400b8553170245cc080853b25ee09342c68295212a209c9e58437129e2ffa5c0c955002e02045c1495596221ec4040901318be156c42384d1264a0bec413857d1959156e300860b22e63ad41264523908e01649a087b10102404c62f84d112ee4c92268c7b10102404c02c884311f2)) (q (ReplayFast.packedGroup 6 0x21044f2883f10720c3c4fc8a0d07e6189c42747ff819e1d9475180a501420964109877d04963dac02a805700ee01e403d805326021ffc07689f1191e1c842de859d199320fc4fc4c8f9d921e0c4f647ff97ba27d43ff80ed13e2182430389ed13fa12ec9e88c8f0ec52f762fe8bbd81da27c228dc755047a08fc06f80170a361ebc42088cf093e01cc8c04bbb8142029c26e4b2f90ca218c0c88b2f17762b8c4fc8d5d13e92eee4e08d5d13792cbe35486a515392c3e8d18bdc9333213459485b107760ee479292148ab31564367491d836a1bbc3fc917091970e246a2479d80ea41a45de462b97da1f5c91245a58d022c820f7c6191d5101f62d2824b03de078403e45a5876e000c427831b217a37b40ab879d177507be1db8003109e3eec3d880d90612092c03e865b02ba368432883a323fe0dbc96a8a7307da071453789b114ea186c71a8a710b4a382453b407d80063eec1db884f0a720364154802b11ba0c244428999117a20d40f783f713622c3c03e8009272107be1db884f01b2474c8bb81c50c5601f209ec66b1ee1030e2c78ff8800703640ee83b706120c6c7dd884f0f620aa429c80030cb619440ae8da10f3a0e8c8ff836f07d20fb40e283030266419c4e28aa91f1a38d41398af119922a7c0248a8515a64dcc2d28ab303de1ce44668465123a3fea001cfbb076e213c29c80d9055200ac46e8309110a224c44b88bd1196237c59781570496266441a8003161e01f400481c507420e9c1fb813c80fb03647dd82a9076e213c29c88dd0056225c46f88931196221445e830903de318490e80c3027a020c0c48f928007000c03e8005138a07bc5ad8c6127492cbe06c802b1f760edc42785390552237444288bd187a0c2418d86c710e206f43ce8999165e20d41f480c507da474c8bb81c5018618ac781813d00fa39c2704d0011ef51696154802b18c21c7490e883511be169c2d2888299930e0475847718ee245925ddcda1165f0c2446e80d900560edc4278fbb0a72266441a82a90d8e0cbc2d98f03161e3d244dc479d81b23eec15483b7109e14e401588dd061249f4028837722ee0cbc6d08e7b199216cc3ce4b0f81b23eec15483b7109e14e401588dd161e2cba4acc1270256187c6a448bb837a0ccc6a2479d8c563c0a199c58f184a20ac6ac80650329036618483b7066600a446e8fbb109e14e40b289590e2a22ec06c88851cf622f445688350f3a0e841d38189016a2eec09e4cc99f760c2441a80510f3a474a06cc309076e0ccc42781651f760a841d380b51e5e062406c864b027a2ed432a83ed0f76347c46e831b06ee0dcc1f481330b5e0fb44238e0920de4fdc53d89b119922cec7968a711d7e29e2704c6550b5e0fb44238ab7138a2cec796826521123afc90b413386360ddc1f48373216d036618483b706663eec15083a7016a04cc797818907da256442781650f62033c68f884706360ddc1b983e901b2229c45b813d0c462d6c70490b7949e509c5224e099c1229bc5d9906f8606419e43894169c131e2c39b873503f212248fd80cc91770c241db8333109e05947dd88dd0b6602e470482a11e5e0e9c0c4862b027a22ec45580d89c1302e42d981650a7200a4704495986120edc199884f02ca00a44ac85b3017203641db884f1f7614e446e8309114e22b445b888505423cbc1d383f70c5604f24acc309106a3eec2728793076e0ccc42781650a7200a468f88dd063625644e48e7b06ee47841508f2f07d22cec1d38abb016a1c343858881110622f445688df20ce2eee7f880d892b30edc42781651f7614e401488dd06123b3c7598885112e22f445688df1776487432581e1076e213c7dd83090b66034c41a813d03122562833c3f507ee07449c34959a3a645dc4ac81d0961f0edc42786511f7614e446e8309161e419a7c9cf9323a5419e4cc88349e930edc427863f06123d2282bc701154141063b68cae9f1f2cf455a4f838f16409a587c62b194a07148ff49998552439c7c74959810604f246ec3b706122374067805700a601e403d805500ee2c3c980833303c626644ac8fbb109e3184272871d106a20fc4fc862b194a236c90e48dd80ae014c03c807b00aa01dc587930124fa27641db8309208227e45ad89fd11ba0dcc4f089e90e2627d42d188350e021c0c5028b3b141123761db904113f22d6c4fe805700a601e403d805500ee2c3c98088dd13e20c245969057106a168c7c189f4a0af1c747dd50438f0a409a820cb0f1f7631f641f84e4961f23744f883b7061231f44fc8fbb109e1ec431f8b0f13fa40042e685f70146029c30889f520231a643695001819e4b8c1994b0f876e31f4427863f1f761ec446e89f113f22c3c1bb89d92866186c6c0927727fe3dea587c3b7109e18fc7dd87b1161d3e0e7c18f8898fb3eec3d88c310c7e19144fe8b0f06ee0dcc4ec89e113d21e2c1818871282e30946e64b0f91ba27c467a89ed014201ec03c807700ae014c02a83b706122cb41978b0f03ba033c232849109121cdc7418f8923be279c4fa89d9094e180c80848dd9862192c4fc865513fa0edc18488dd0b3616cc4fa832f20020dcc4f048dd91ba276418483b70c963eec3d889f90caa27f441a904101a60cbc199837303ba1c744f08a01200250cc4fa87390bfa31f2820c309106a3eec03c807700a6410445d88db027a) (ReplayFast.packedGroup 6 0x31e0278f62818717dc1b780a513b217542fe860313e227b4022804f037a2d944ee813106e603ac4f081050186031c08f906904d2162c264411f814a27640278b65037a04c407580c32219031e06180c7045e083403a811f0b22353c28087871b95083617e920c8187122c2408075018e0bf4117920c814b02941bb837513ba27844f480c313ea08342fb85fd0c0618045ee89f113da27f43a3ce090301083606189f50146029c106901113f90dae7ae8ea8841b01dc03c805500f6014c02b820d13ce030c4fa836b26061dc44f689e900ee01e402a807b00a6015c10689e719b60dc634991ac86d7029403b807900aa01ec0298057041a279c3b780c313d220e45068bf70c3e06f4754863f10e20dbc1b583ed187210fa1b5c0c313d201dc03c805500f6014c02b820d13ce1dbc4388bf710ce1a4c8cb40c3814a27a41ba89e106ee27741b7807700f2015403d805300ae08344f3876f049634148a18ce91f72084c1f681d51c522834622886714121a4c3b186150185029603b807900aa01ec0298057041a279c05280a10ede0dc45068259043a278410989e907060dac4fa8d05200e148e3af89dc86d701dc03c805500f6014c02b820d13ce1dbc1b588670d2627a42ea86a10d3227e450189fc86d701dc03c805500f6014c02b820d13ce0294050876f04b21f343a3821d13c2084c1f688610a4627a44fa83831f0e0dac4f880f30bd2179c69c85a30c0227b44fc89fd0b2e19ac43892ca8f9b01dc03c805500f6014c02b820d13ce1dbc43186930f9a175463486a113fa27e44f48a0390e204f48cb91c117ed1f3603b807900aa01ec0298057041a279c3b7886507da02940508259043a278410989f50a47444c4f4437193d2015403d805700f2014c03b837113ba20e4981820d13ce443c4f0876f0a461d161eb917e86e301dc03c805500f6014c02b820d13ce1dbc12580a501420c6c12c8ea31ed60dc40ee89e10e8a21ac3e6474584961d143e6c9fd217a39d23a2c07700f2015403d805300ae08344f3883b107a27e44f28a030e8a27d43e9807700f2015403d805300ae08344f3876f0c2a04243e68e931c811d162d18d9f0e8a37fa501c7d3140627d42fe860313e233d44f64a038bee1f4c10681090f9a1cf46898d3528611f363e985970f12312c72487cd25710dc603b807900aa01ec0298057041a279c05280a106e24e3a3afc8dd13c9094e24085c8841b015402b807700f201ec029825326021dd4501820d141a094c3af81dd00aa015c03b807900f6014c98087751d460dd44f089e925a620ec97f80cf01da33244fc89fd18e227c2106c05500ae01dc03c807b00a6094c98087750ebe07741068cb32605148e0ee8ea284a7094c4f687790ebe0774751877d0ebe0dbc1bb837513ba27844f4820703fe328c8888b11174a1f543ad90cd0e6a0d0422e80de84a7092c3af82530efe37443b087fd129e3ab44fa8eb104a6092c3af877f0ec237443f187fd129e3ab44fa87951e92218c35089f91086279443283ed00a227a429189dc9e9327f434c915e84a7094c25d89f51d63445c2fb86191b4327f41a9c6991c01094e4f884bb13ea166c2fe875f0f2a12d424e81dd014a02841a989dd040e07fc03a80e31d62094c2f2821301e63682758c36f06820f544f44da1896a414c9fd8b1086a712ec4fa859b0bfa12743af81dd014a02841bb82530bca084c07990530fc621941f6835306da27823afc05500f6015c03c805300ee0834981875f13ba368450691a514021d7c4ee8da1141a1df4741873b0f623ac43bc8f489d6311943d8875f13ba36845068eb11e9327b424789f111ba2794425864b1d93210c4fc4eb18142029c26f86090c1627c431589fc9b431d7c4ee837700aa01ec02b807900a601dc333930103d21dd4751475f80aa015c03b807900f6014c6d09301041a1d7c506930318c20ec47584da19b421df475dc0e916411d7e3af8eb1867e0e244f44e2986de1d7c19f4da1a46627a2664cc8f13fa2f745de89f5217e27b25dec60917791d7e1eb89e8868b1394425420d907228341258345041a27a43af80a1014e1d8c6d08527093a13744f684bb13ea367c6644da18bee36844f68d490c1227c41c481bd196d36862fb8da1280227d45ee83891a2e382685c867d0916172a6d0c5f713e217f44fa84bb17a24f446e490eb0be51d8e4fe8c8f0ec5306e4f887ff8caa3cc23afc9e9068a08343ba8779140227b43e2879518364442106c20d13ba01ec03c807700ae014c02a8e8926021d7c10981e9014a02841bb82528ebf0d14714420d868a092c4d787ff041a08440ea8073057a1fd472d875e8a371f1428d8b6a8fff092c4d7834516d60d14399851b8fea20fc3d7853f20c2149a1a2c839068a146c4fe837713d227743ff8c8f8c16181c30089ed13e244ac4fa47ff941a1d8e4fe8f310c8a332228dca0d068a0dbc02a805700ee01e403d80530efa4c043b2824b0142029c1ba837713d227844ee851b0bee187c30d89ed13e2189e23a84de8a37328c0de86270f621e0c43891a7226e35247fc801717c6146c92c4627909a212c1d8818113e2192c66443458efa1d9412580a501423dac12c8345042627843c1862713da180c68289f4868b1df43b2824b1ed63a8c0ee87ff0689189e3b280a1014e1fd43c187631d7627b21a2c3450762)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x27d405289d90f160284109820d13c2030c3ea8d99122a20b42c9854513da1ce430581f9040a380412489dd0d261d641838d92820302944ec878b0fa63b645d280a1014a27641818c25204e283c76c89fd259a2dd433d8e2706a62b7c4fa40a78b2a430a051c58f1ab21bd2050c0a513b209a43c280a313fa09a405289d9140209a450289f5014627f430a8ed1093a040446e89ed0142029c3b984d908ca1d745048b671419282646e89ed0ee602944ec89e9071a09a403d807900ee015c02980550fea4c0c65981dd1711040613480a313fa23744f680a513b227c4304810114032eec500426993d223744f682690c1227c42fb80a313fa02944ec838d037a0c0c6a28a0316ea0f1c85c85231419280e33e8e1484d301dc03c805500f6014c02b89e704d2281405189fd014a276403d807900ee015c029805513d221c45de83ed167228245bf88650fc6409c3e28a0326012ef605189fd014a509c4ec426980ee01e402a807b00a6015c50280a313fa02944ec878b2602280c349826910cd2d961f69426940b23744f686030baa02944ec80a100f601e403b805700a6029c02a8a0526021dcc5fb84dd093a1e143b04a0591ba27b430180a313fa02944ec80a1014e2d9426e876d140a2eee88c87e310ca09a61f6826896cb02944ec849d094e43fc5024b178c363d6a051c35311ba27b4305820d13c202944ec80a1014e38043498a031402028c24e84dd0eda281488c87e315de1a5c76489e4814723744f6860b1c021a4c05380a30daa2c5c4f886410caa27e441d8a0c962f39844fa4a0393ea23744f680a1014e1dcc08084dd1cc627c21a9c60106a5237605289d907ca27a23b8c1b30dfd0f9618183e4802b156c00a87638fb22dd21f2c38d1ad109a6a1389e8841b27a410689f50ec636843b1820d13ea09a405289d90b1627b43b88a050f020f9483747718eda129c5dd458b837a0e0430f878d16ca013c49c911d020a36c403a817702f24f1c00b858b1bc24fa23b1c20d13ea09a405289d90bee1d8c2fe860313fa27c44f68c150f1a4474780420d814a27641c0820d13ba1dc450688dd200e27923b8ca030ee227f2501ca03141a2c5c10689dd07fe000c4f24a0380ee01e402a807b00a6015c13480a513b20e0449a89e7041a277441d883913f220f498189e50e120c245018b2313e1280e05289d9093318345ed426984d227f45018498962f029484489d89407280c02a805700ee01e403d8053260209a44fe820d13ba0ffc6e689e5162e279c380858f1bfe2ef435a86b113ea168c4fc4bbd8bee3fe258bc0a521f22762501c05500ae01dc03c807b00a64c0413489fd041a277405289d909320ffc4f2807d141a280c50290fb01e604244fa84cf1ead280e10689dd07fe279403e8a0d10de02944ec83810e7e1d9c1818a030fb22efc5ba8d7c940737342c780a513b20c0c203855b22e215ac4f68bf7162e04042f6860d13e11266052906f13b109a650180a3014e1d8c3698f31093219544f8420d814a2764050807b00f201dc02b8053014e01541be820d13d201144f68bbd09be11941349301020227c468b80ed0ba20ec41eb863f109e2832134c20d014a27641be826913fa27a410292211cce1d141d889f1201a28325dec0a513b227a402289ed0eda1dcc81241018142029c23a81008f9b0df4897420d814a276410689f50c0217f44fe811f13e108362fb80a513b20df43ed89fd191e182c10640c3818627a2106c94b13d9030e06189fd041a27741b989e10f9a280e50687718ee21a5c7ab47cd841a27741b989e1018627f41b787cd0d3212644fa89f1200e195461889e48f9b030c4fe820d13ba0dcc4f087719c021d8e05289d90c161d8c3c789ec8ec702944ec86010c1627d436e89ec89331a4c34c8ebc841b030c4fe80a513b20c0c1b7820d13c21264506874507ae420443688a304022efc6e691110b121d8a24cc0a513b201144f68c8f093201c43e6877107da450c8718bf6893302944ec8c8f012a306a106c0c313fa08344f280a513b201144f68c8f06de0d241f98a032172126450687710ee61f34500820523c51266181886d1146111484681b70362166424c8bbf126d280e06189fd041a27941f98349014a276402289ed191e0c0c1b780710f9a1dc450683d710da1f6421e8445244e42340d88547126e12623e6c0a513b21d943b98a0117da3c4a3b8c0a3014e39045d886d508ca27d432a8fed13e1083605289d9008a27b4647807b00f201dc02b805300aa2d8c9289301041a27c23b1c0a513b220a441687e31f1a309c4fc40c3814a276406189e106e627744f481bd060621c4a1388cb0ebf0fb485c85950c5a2dfc37d462d8a9e337443244c990e20c0c43283ed18062f5c21e81b507621fe4426812505fb1e2c5e140c386de030c13489dd13d202944ec807b00f201dc02b805300aa0c0c43894271a8a0fb41ff8dcd0762279445d83090f161e147c6930113ce27e43808dff074618b44334269814a27643ed811f05fa09a45009083014a27643b2878117ed0bf605289d90f1e029447c89d884d327c44f6820d8ee6317208fc0ed023d030e06189e8823f230410090d2818717dc1b780a513b2030c4fa811f13da18244f88bdb13c20dcc4ee8bbd205e3b5433e911a823f02944ec811f13c20dcc02289dc823f030c4fa80a513b2) (ReplayFast.packedGroup 6 0xb6c4de49ed93620f5c598800293d300ec01f8601174d26e64de860b076e26d24abc9c50c020b6a49ac03d00721de412b435b86061e14a0a4003936226e40a589cd000626849bf83b7136a0d6c4e4838d126a255a1adc609007200fc1ad4957807600f44d48f29135a000c4d0895716c623724f0c14b139a1e14a0589a906e64eb44d249578006268401e803b1e520dcc4d68b631349000e001877513921de44da89b9029627345a5937e92970c04685474f994602b658880ac8e731e542f4d2e52221000e4dc937f02962734001837506ee26a44d289b1021233546748d052286270404d84c3047a0fb44ab8b8b1389000e01e803904ae07742f489a90e7226947b789b1201226b40a589cd0006199c4ea47398bd226a401c803d04ae07740a589cd13620dec3a289d50e7233544e04739937230047f845e9807200f412b803b1e5221444d281dd135a3a6c4d844e982961e144e643b78f0e12ec30b8ed086b71dcc75b42db807600fc687414b829626a401e803f05b627141ad837306ea26944d889a1008a27e44e4934b17b10d6e01e803f1a6627241ad89a113da17dc303860b13722b3c4da435b807e00f469989c9029626a401d885113c2269216dc14b13521cfc01e803b05b60edc3b6876f0ece26d44d089c9009e13a41ad83ed284e26c2274c9a906de0dcc96e89a4876f1ce401e8039007e1d445ec874f13a227243f187c51052208c177878b13420dd412c42db8bd226f430a814b135200f401c803f0afa165c4da876d05b6137426c875117b2182423289d1139226e43e28fed20d21cf44d28e8d03ba0dcc12b89a085b71db401c803f09ba136430484650b9226e20a5c2db0bd226f41db87ff138a052c1f684e913b238d44d0836f13d913a61db85e9137a1ffc4e2814b07da026c274908913411ffe35a8f428297052c4da876d007e2da44e88b8b107e2702274c2db0bd226f439f824b13da090c1bb8d0513490ede27483b7134113a60a589b50eda0b6c39c803d007200fc26e875117b21d3c2be89d113921f8c3e2878b1045052e16d85e9137a042430b894b27ce052c4f689e91342272456e81b3002e3d0c3ff869309d127661c28c0e929717a44de861715b612dc1db89a1070a42246e6894a876f0b6c2f489bd13da0dbc4f88e3485b717a44de803d0bee0b6c1db89d9138a181c4dc8ca9091e12cc7f68e59134a42bc0ab9063135a1d944208c4513a127661db85e9137a042439c93e713b2005c0d989fd8d6e2cca4ecc5e9137a17dc16d83b70ffe416427447ff8eca1dbc9ae89a089d31ce401e8c4510c627443f185970f123cca1dbc5f70bd226f439f803d136a1db43058609138a26e47328ca90d6a2d547f685c9134a18fc33f89d5109e31141db89d885b700f401f87fe82970dbc2f489bd02121ce49f3814b03661adc09786fd09d217ca0a5c5e9137a042439c801713e2450c0a5911305b6505a4f8cdcd136127b63b78739007a00e401f82590ea22f643a782ef13a227243f187c5104a20a43c489b50afa13724ecc9d9135927864fc89b0922b0dd448a49dd86ea3d0c4d4473993e200f401f8739136227c44ee89a5007a00e44fc89a1140227f44da89e103ba081c4f68a050906123403a93ef06de095a502c9f1007e2dac5b489d093db27744d289fd136a26c43ca90b893c327f44da89b113ba26944f689e09403014c38a89b110da275443889c513e200f44a887891f5626d44e0860b0d2e19146228d4d1096213c72b82ab1cf527864ee89a5136227c44fe89b50e7612348c0833f13520dbc4f049fd936221c44e289f1007a00e401f860b09b61d442328b6b13a127e61c38b5f13eb1e2c10283d5164127c64d889dd134a1d943b6876f0ece26d44d089c9040a0e1c5af89eda1721f546de49e9807a00fc69949e586fa1f6a4f0c03d007641fc56b49dd936200f401f886d13aa000c4d6875113b321044e84915a28626a246ec921134917a646e89c10b4600ec01f86a10bd1237601d803f11ba27143008d0e91bb00ec01f8915136a23742ee89b8922b00f401d803f0eda1d3441788b891bb00f401f8f1f0fff34cc4e4473997b227222b6c77f09762f4427b856d1e2919ee18892e68bf3112c6c288f708f21ecc2864397872e219a291ca490bfa292a1a9c053191603dc9f588670bb20d447be405d953a0174548420d94ba29ac7f88a60820347045408609151d030e9588a38814b1e3c81340a183623b9c44e407b95de48bc431407984e209cc118908a80ef3cd42fc40578e76117458f40558cba379a029c05500ae01dc03c807b00a6040498080a513b2148c98180a113d20c0c421883d13f228348288c6113fa0ec4438926881430284109820d13c2030c1a9452381860284109820d13c221041a9cdb713c909a64268c1d10c909263e98b7518c5040608080a513b21e2c0508213041a278406189e9060621c45e18db713ca0f1c934410193d227f405289d90f1604044368a0d0a460d4c4f889f504924f244f642498142084c10689e10186182c700869713f236dc9184101814a276418189fd0202283412482690f62148c4f88d7713f202944ec809513ba01f491845238c0e1ffa134c9fd014a27641818101141a09241a989f50f1602846129027122a20b49668a0f04d246ec71390e513f109a656f867b21720f1c291424986a6)) (q (ReplayFast.packedGroup 6 0x10fa092c0ed16620f4c86940d98f6235da01dc61f037a21c47548ff9087e00fc84681a50d8900160228005143600ec2fb8607144206f47548045071200ec2fb8005143617f450e8607007e2882053c841144d00fe2cb8ff91fb622a201ec1bd071221bc1b5403b808a00141c4803d024a00ec5148b1d067e41dc06781fb00ea20ec02280d9014e15242a78a2110de4b2a01dc03f000a011450d813d007631f4425413d80a6000c50d89610279049601e8389024a0d0209ec6f1143d04960678045007e00f40028a1b07120cfc1058e0d056a036441f88cb10762884514808d18c9036698e8a1f1436029c7f785bb144228a431f92bc814f286c50f931d18dd00fe01e8389067e081c3ca9110807b001402283d714520ec450d884f007718fc32a8a21007306f49444005808a0e2430e80ed16622c741d890b91452122c7f485ca800726c40028039014e000c4d48375008a2682001c0a7000600f400289b1007600fc8958e67030226f415d899d174e2702053c03906de00144d8814b139a26941bb8373134226a43c3823721ed00f601c836f000a26c40a589cd0bee00f44de8601138a06f405389a506ee0dcc4d089a90f0e24e411b8b790231029e01e89bd0c0227142fb8039000a26c400180ed008a26841ba8747135100f601c80051362000c01e89c5027a44ac4d2403d800600e400289b10296273489589b91d5a37aa01cc0051362000c0a589cd007226f48958ead11b900e64ab80050006052c4e68619222e03644d0803d007227243ba825905de07e400280a713aa26c40a589cd024a1e0c3fa8d6483f303644d08a05134a001405389d50006400c8f440d9800a26c42158045134901fe71386fc800b26d406c89b1000607e44d2809313421de405389d5000a0dbc1ba89a91cce37740ee8bed1a02272465989d0800b014c4da80d91362000c0fc89a5012626843bc87b1014e275403f803d0072001401d895104ae09640ee82a305e2238c46481f109ae26a41ac883111a62c0c42581671099135e00181f91cce26920fcc0a713aa26c40a589cd09ae26840fc89b109ae26840a589cd06e643e44d444d786ee26d43bc80d9014e27544d880030296273401e803900fa26b412c8f6f12420bbc4578bed07fe0e0c1e38437836e10ea215c0a713aa26c40a581f9139908261e98b30827b0ddc09e89a083f301f44d6802f124104f6001860d13620dcc5ed89a881b326c44da80d903f227144388003007600fc10489bd0c0617942f385a30d2604f44e04209936a03640fc89c50006183421589b501b207e44e284370412005a21bc0030296273416dc6b51fc508260a589cd136a03640fc89c51362404c3c289a1000618344e48773007200fc8d4857d0b2a082436c85c908ca1362104c0030c1a27243b980a713aa00f401c803f0bda27747bf85c90c7e212c12b872109b107e64e480030c16029c4ea82db137a1dcc01c803f09ba15f426d8465041207e427489a1086e18fc425872114123fb44d244379c36000a104c0a713aa052c4e687e30fea218c4e886cb1a3907e64d8803d0072208c41382ef084a0c0c4d0825906ee24544d240d9936a052c4e68039007e1df4741873508ca171c4e2860b0b862c440fc84d70006052c4e6877d0e6a122474188af13620364411882715be0c0c21b807527de08222e1c9b50b86000c0a589cd0efa1cd42448e83115e26c406c81f913d226944f08edc93d307744d8800303f228244d0820300ea27860d7893481b3052c4e680031d06077445780a713aa03644d845c7829627343be85c300061cd42448e8303ba22bc4da80a713aa26c480981b50b8e01d40fc893501b342e41e389a501b226b20fcc1dd03f207fc56b493581ca04fc0be45c7936221c400183010576389c7b845c38006052c4e6877d0e6a171c2e189e11d06077445780a713aa26c449a89ad165a17a44d249358006052c4e6877d0e6a171c2e189e11d06077445789b513620f1c4f6887115be27148478935138127864d8800306de2e844d2837713c2268249ac6970296273449a886713d226841f689bd1e262e6446e4adf83ba052c4e6877d25ca080c56bc9a5134228261bb893493db052c4e680031d0607743be88af014e27544d889ed202641a40da830125ca11145c889a506de2cb44d649ed8006052c4e6877d0e6a170c2e38e8303ba22bc4da89b1259a0c0c18089a11a9201d449a817519ed029e4d880030296273405389ed14123bdc43688af0efa2dd4506d2cd10be0c046974a098fa6029a4f6c0a71362000c437867f13da27c63e9885e93db029c00189b11076270433f803b16ea0f641ed84911e02481c30684cf1379029e4d8800313da271433f886f141a27c442f8b75141226840a580a71399283650489a1136227b44e2886f13921dcc00a89b493e31ec44f689c5000619fc41e89ad13e22694184883b138220e44e889c90e06000c41a8d6b0b4611945e089bc941327c44d28377140927c64f689c525fe26c24f6c9b1000627b44f889a106ee0dd44d28ae9135127c60a589cd09d226e450489a506e626a476389f09413000c4d8814b139a3fd49289105107626f44d689a9138228061f98baa93db27244f689a5140224824dcc14b139a18044dc4a0593921dd47b74a01807a00e450089a10eea3db2500c9b10296273427493ba93e3) (ReplayFast.packedGroup 6 0xa1c0db80750bde045493d81fb068d0a1e2ea838909ae4b1c05f85ef020e005c20082fb08750a161c486c10bd606c40d2812b087603a41e7424585c606dc03a81b1023a00ec2ea814b000a01141c487830f120c04122843d050a1b0400b836b0802127405f42858c2e12dc1b58287057a15aa122c3010f06001401d8765023a06c40db8617029601141c48813084e202c122836b0d261b042b88287055e1ebc66b828520450a1e2158346850b0ebc00e85f0848b202c3c487830baa127425b80bf002e0a1c142824505d90b8e01d86170712136425984b709da135c0978131020e03a400b807505e607ec21d844510260b8a26cc03b0c2e17b41c48693089f2eb44b1411da6c20e2408e844f217200ec30b84d9245213a400b88430baa052c00280451baa0bec21d83ed09d620fc97285f109ba03cc188835689d7430403a44e98c2e1ae42f644dda13602ec81144d98076185c2ea814b000a01141c4849d097612cc01184d7258e210c05f444f823a113a26bc0df092f49ec095444f908600ec6ea859326c200ec30b85d5029600140228389089e04ac24b84f7093a12cc7aa80be892f164c9b08045071211942a6848d107e426c6938341068643340ee87e30e4e4842227c59326c2185c2ea8795017e127427f8449822e17c205fc053000602fc1878aef19ae0fcc05d8fdd0aca00246fc40bf94ce29944a98a148177014c001830f15de335c1f98e2f1f6a3f742b28df9011202fc05d88df106a354c1d4829f1d85047601d814b008a0e240db81b126c2210c22484bb096612dc00b82fb023a048406f92c72136113c2c98f730a9a20fc413898f2045113e85c807503f60cfa08ec389209606c401d84b7002e0bec9b08843036e185c1c48593089e1a4c2f7811d1ee614fc2a591bc889f0d042198c351b3111269b086170892164c27f811d0be111261c490b90682185c215c1150be10dae30b85f3022a0d0214ac83b07ae00ec30b912b071221b498b834122221f642c9885f0a960a5424b893712f60c4e0d28c6c852b185c0d88121022a13e42f784b70d81082606f834083f31e2439c403b83f200ec104899c8077014c00181f90076052c00280450712132c5658295107e0dac73692871a960c4c7da8ef508562a4c54d869918d2196c32c87eb1fce27ac8f6442b80a6000c7da8d4b18ee4fac2cd8c290e221c24443889f121a135c43e4313a50e39b45658833169a0d44549831315710d46419869917620d442f1431380a6000c18983111066352c565831b1852197c21583f906a2349457185e5114e035c224442b80a6000c189883315960c6c43287ed1fce4d84453873901ae13642de436b95960dac215830f089e0ec41e2884f14d51366029800306260c4444f8ae30cf61124237931489af03dc7c8444f962610ae00180531fba3ed42158a9f157226149f58319109e212c90f91408857014c0018fb51fba11ac692889f15c62404459842b12fa28745538c65089e168474c80fd139d113e2dc8faf1d3a14dc23c442b80a6000c7da8fdd08d634944808c77128a166c6148c810d32113c7e2835308f10dae5478a931536352c34c8258852b20ec0fcc03b029607e45658de5052a21b466b886707da20f424b8a6114ba3e2c531429580062b2c6b88de51766219c2ec83fb052a2ac45538a9b1572361c5a6813d09d605644f5429580a6000c12c8a93155226143784259800617646a6901483f318740768b31287242e201dc871007500f602985fd1852135a01dc03d0856164496585410a9e19f431f861f037a1bf412c8045071207e401d83b1108a1e5426c82950f5e23f41a180cf109e0daa26cc693186a433214ac7f9101a069422141f9871207e401e842b0b2206f430f86fd0d264b2c2a7867d0c7e0f1421f8403002e15e414a8341019e210426c89db152e336c54c44d99546336c552442b8c3e42e45988259037a3aa47e69110872f38bc5308a5d0bfa133a12cc25923590dae55389db15350bbe1d083a902b6061a12cc3890d621acc00b81f98c3e06f42cb8fdb1d51052e0298003000a01141c48a1303f2295c0a5825905de213c1d88b31072e0dac34986af10c6219c2ec8a4b2396148c2158ec12072302226bcfc3213110ae0298003109e0eec524884b05560ec44b48a4b2396148c4ed93eb063240e40678e2516060d1c4328ae303ba3a7a1cbca4d06d6014c0fc8a5705de213c1d88b31149216744b4831b0d2618bc318839722690dae8d6825885df0964151c61f037a18fc754425983f2096431f91e9277909660fc8a57109e0ec412c414b808a284c3b28775029509661c481f914ae01145098b31277a293c0018053149225a430386f1149a11ac4278c650f624d8415141f987ae0e2441d8a4d163a2cc40678a49027a293c01ec61f007904f62ce90ca800b00141ba813d071207e45988259149a20ec1ba8a4f26c229243038a57277a3194427846b0f620a8e1a080cf0b7617048e584650a6e1cd40298003055625a42658a511bb637cc5298fb30c72060c82f4259800a0dd409e8a4f1662292430383890c8216742dd825914ae033c58e42599b123fba0fcc00506ea04f452783b107ae0f4c52b81f9133a2d6c52641f9800a0dd41eb8a57027a0ec49de884e82971ce4528413d90e200141ba861f007a295c1c481bd232e1a4c7548feb175a))) (q (q (ReplayFast.packedGroup 6 0x35440768d1717d226cc2e7817b03f6122c03a46c390822a922c3caa509fb210452f422f95a61e3c27e8acb15a617dc117847a89fb2b4c56585f701d64ccc635447b809e0e141278017046609bc03a848b0a02151c2e4422f95a6013c1c28acb0bee4a440828c3f21d204b45519063042608bc55080e10902405c27e4271820a2b72127c04f070a11ec03a824f090209bc11791fb126509be13782b504e111ee24585870a0106666f0847b0d8606640974c6b870a24e262ece651499312e4208aae8bc704245488a9d0bfa35c454e80f30bc61a4c8d68a7291f31e3c47c439394e606f41c48ab1143e1dd45488393149a00ec5418d4908ea18243e883970c2a04c406785c10b7a197c417859f0b420b2463f439795222a0c3048475143e0dd40de838913022a746b891311a9616f431f8003019e1a4c4ac8daf01e6163c2ca839721722f5c22f8c66872729cc0de8a91069244dc1c98a831a9211d43048f6322622a746b8863f0b7a033c4ac80f3020a178c00b86930b1e36ba1c9ca73037a2a4400e8b330c3e3aa454e8d710d2618fc9f585fd20723ebc43385d9109e0e4c4d84c3da2e2163c2ca8cfd002d30c632d83529857084c3f1905282a7064c0a94c1d89ba2d4c1124c1b83663b9c0944249983e0922607cc2b0e6d146e3be851a8eab233c3d787551cd528365ba92ba8103020475a42498fa621b4457877d16ea09245064c098f124f22601c6930c7a3792600c90b09b92fee031890697ef06947084bf381e240825e6cbcd0a192f76487836a97b702442e64bd18136025c9984bcd91ee13a25e0c4c11c552ef697c92cd230a16621b0c36101992eee0379397056a2c825d3c8ab08552e86076837f0c222e825b3c78b16bf0df48414b5b9a424602596c0650ba12c7e4208a6a962703bc94f8074960b03cc7174b038ba24e6c39e4aff97062c44710801695ef03ac0be4ae9907a2992573c61d0b952b9641e8a6095c72a9c3068ab895bf28c47dd8a5a83cb07941de896695af26343f2899094130a9c502c1670b8527de8e88aba93e728fc1b98a5493df1ed41e64263825604a4131838e93db1eec3dc836a93d718dc31988810c8e10aa4f4d27b0bdd27860ff8e9a90f320c41ba899b10f236b426e49dd89da13724eacaad18322a0a4e8c4f91179273e6c78a96939b415c55149638c6218bc66b8962939313ac1b5499988ea2cac39182a912a50d4e26c836a8007000c1a9405380a626624e2c0531cf5270600180531d01240e0298902937b000c029926a80c3000c02980608de3000c02986f08a77014c29d49b98006014c6e049b580a6000c7cb43ef8006014c1f7446d80a6000c23649b18006014c60449ad80a6000c58249a98006014c7a949a58006014c76947ad8006014c3d649a18006014c93c495f80a6257a4cec00300a62b924cdc00300a63312165c05300060b2a21cc00300a610e24bdc00300a63e524b1c0532269255e029800327710f3602983cc92a7014c90a45d38006014c2e9495180a63d6243bc00310ed003e001800e928b014c70e425b80a6096a490c00318d507b6029800303d92456029924c921b014c7e948e780a6000c5fd48dd80a6000c8e6406980a6000c03448c980a6000c5f948a780a6000c858489f8006014c705489780063e6a44ac00300a63f9a449c0532131224600180531b39221e0019072910b014c0018af69107000c0298df09103000c652487d80a6239a164c00300a60b22364c00300a61b2243cc0031f092036029899a9017000c02989f68e8f014c4f9473980a63a92365c0031d3119ee0018e708c73000c75745f38006014c74b45eb8006014c79645c780a6000c71245c380a63c0a2b6c00300a63b822aac00313d5073e0018053039d15260018f1a8a7f000c0298df88a7b000c44144f98006220227bc00310f113b6001887c89d7000c57f44e98006014c57144dd8006014c44f44d980a6000c69244d78006014c443448d8006014c44a40898006014c044444f80a62212224c053112d018e02980628857014c44943cf80a62c0a1b5c05318790bce02989ee85c7014c0018890855f014c573429594ea1a645384287a07a2192122d33d1c8a288a106c20d00b30164425420d957e2a6c9a992db0e4d052e3d785411cb504763c19400821b41a430c810c822f014c0018603094e3d4a01fd0691f1100ee1c4803b000a00760de8617007e3aa2002c03b0c2e44ac0a58005008a132c14a811d003a0ec485c83c50a4a083438a848d0ada000c5d9884f1562265454d8ab914d62b0c09e859d0c0e0c3c65588350b72045c38680b3001d08361d885d5041a0ec45d9884f15622a6c55f859d1e4a02ea08bc84f06b228a410e8ac2817f16742aa401d87120cfc12280730076185c0228389003a082c24682090966118c29e84f908920d0200ec03b225604742ea814b000a01141c4802103fe075c0ea801d20ea0a1c08b849d096e02fc3608403033e0eba08bc6930c2e17c408a8117089e2f32143c617097617c492c81070d810a160d88107025500760eb81ff048a01c408e803b0c2e17540a58005008a17bc63685ed003a127425d84b7017e005c20083ae848b0a1401d86170be20a1c01d811d048a185c08386c11bc2045c83a4287850a41b401d4285807604741228617029600140228389093a12ec25984b7050a) (ReplayFast.packedGroup 6 0x35d2688cc8f0fca21b45df81b707b633f40bd8cc725fe4aa4931903d06ee33da647d18f10da323c9318d0f16ea01d442f87b10fa645646938fa720ee28f2687c86d0fb2217c1eb83cb207a47dc85e8229037a1b9c70a4c8f90da1f8c181838d244e0f5c5ba83cb207a1f646cc91f71052008c3c583090b2a15145568d270452323c54b88350b92168c3088aa299fb08a443687e319fa498c181838d018a489c1f68b751b32008c5c58aae99fb21b41258cfd0fb2217c1eb83cb207a055c8fb4cfda31e21b45ba807510be1ec43e991591a4e3e9c83b8a3e99ef1f8c0de86e719ba4aac67b8e15141a1ec43e991591a4e30ba67bc1bd10da1f943418d0b1eba2dd418083890706110481e8a5507da452266ec5971d5233568c58d0a99932b5c66a8a97155a18246648b2299ab1f948e74cc9905e461c2dc85bb1d3a11c433a87110e1a2b02373c7e31992342c373918a9993185430f817b037a21b456b87e3199214943ec859510be3ce495e919f0df60ec41e58023207a0c0c34991f71ae2498c18483771bfe347c1978e330392461c649870f0ce9332630f92ab10da2dd450687b10fa64564693936f25fe40f46638fa524c5331e181926882f706f433f861b1406463c0bd4cc59b6e085405d4ca58876206421f4c8f90da16bc36387e310be0f5c1e5903d23ee001c18490270f16008c693933f106919e6436802326d219e263ec8710f160c0c98590268d5b19643564c719d9e0daa637c65113d915ce2b9939898db06cc082812e8eef005c2c786b5214d13e623a87771ad504d609a80d709f222b261fc02d005216fa608c021098d2fd634b88670bb22b1c31881891361256e232895a82b302d40ac813a97d326bc1d74b8f976a13a259fc9550da12b4e1dd85c6959f3bb444b4ac995362ae45d98604939b22541b54955978a25524ddc8970e4d255626c9162927315d41b481a5013d24ce353886892030754121476b8faa4b12344c075217205e41a0467581a603544e445879e421eba257c389269108be542934f156905d60c689b0829b12f46b9412d81c249ec096411981d605d2050cd1909761aec6e4400595922b4c26580a10c02261400289c70156046422385f71596053467a8ab30902173c06781e90eea3154418830b061a3e9c39384eb0a6e2404026414d9596046456984810bee275c3d880ab000a271c050860117da340455984af156d04660558005138e02843008ad3159617dc08c814d045e470c2c38bed1a022acc8d28ab68b0f08bc2a787b10c7e01bc0758587198e298a2c3cc1110821f82117c689177d053608c863f000a02843008acb15a6053419c8cf5107a02ac00289c70142180455981e90eea0ddc4c28ad30996470c427884b077e0ef43de8449079e23944458f50829b04640558005138e02843008ad3159617dc0a6822f156e161c8e191a519ea2aca2c3c6751552168c2e7848f1c262aca117c839015600144e380a10c022b2c56991c306ee33d455989bb045d053600289c7015602843008acb15a6033c075814c82332b2c2c380e1159603ac06780ab000a271c050860115a604645278307029b31549af8ab28233001405580a10c022b4c125814d156a1dbc0038a630ed60fb408c8213188a1b0a3b5cb390d87210455b414d847a046484a91690299161e050860115962b4c2fb85cb091e2acc2c387030156092c0508601156e0014003822e8b0f02ac00289c7014218045658ad30bee172c2478ab303d21dd46bc4175871a2fd2055c0a10c0217dc5658a2102ea02ac2e4417b971e01d20b4c12902d20332055cacb01562b4c245807501d6028430085f7144205d42e640ab8bee2b4c56580a10c0228840ba8ed7009e00144e38ac902f6470c2e685c908ca120407080ab1082066e03e8a6281572acc51084e50b0e066c05545878462424c55a419b956e26143b2895682f702843008a75231e05d60ba838d02f505d6569804f159617dc0ba819b00ea122c2a3878f0a01066e0bd8ad3009e17dc3c7819b15ba032a0cdc0a10c0205ec569878f223a2acc027819b03ba0f941098acb156a1c043b38d79156a2acc85d8b3e83371e3c17f827282f702843008a7482eb03ac0ba8938800b02843008acb15a617dc0028a21009e0e2c022819b23d100165658ad3049605ec050860115a6001453a422f9082298a050cacb15a617dc11780a1138e00145384563809e0e2c0cdcf0d12a90286525830706e62b3c55080a1143a1dd40f4819b154e27ec41c8e8483372b3c0508a1d154201f48d285868143066c05080cf0ed502863c7846514962b3c55080a1154627343b3872703ba1dac2e6832b0c7e158c109936305fe34bc4278aa68ac70dcc3b383070e9a0fc41aa88511b5a158c0c68edf04df22cc26e40a18b9a122c050893300e902863c3804f149601bc05086c304dd02862408373042608c442880f3037e0284538476b8ed6292a56ec4b90b1a13fa3b5c78f09161dac03a80eb0b9a24ce0ba89390d870e34538419b94960c1c1b98acf1542173c06786c3009e17244eb819b0a02151c03a876b85fe0dcc183833103ba2bc453846c39a2228720cdca4b159e2a843c78783143a1dac55141938326066c097422f95962b4c2fb822f02f6271c5678a1d153e1b0c41e90bd14bd1b0e5508775154e01f452f91f50d8505ee2fb902f06fe)) (q (ReplayFast.packedGroup 6 0x29341ba8a73143e00ec6de81bd150649bc4fa90b9155616543b98052838329cc08d817506de162c0e087db072735247b141c18b5e35c454e858b150629cc08d81bd02ea16d41c98aab038229844c093eb2016487c81c88710cf2178c26c84d706d625241dc884f109a18fc63786fb0d26268c3f988628bc73fcc2ec8aad0d261df492a876b0bd1162e0ba811b14e616d41c98aab06de162c85f8a9d037a16bc01c85e30c7e321c4ac45b58bfa182454e871d1505014e50f8303023621c40e08a6102ea0c6c1b7898109921afc415882915061e143d887d100a62ab2264c7e309910e4e53988470b5e046c0ba85b510e20e4a2daca730692070453085af023605d418d836f04961f6c0228379153a35c454188eb08ea46646e98ec51a5d07065398175023607040de83c524dd070650f837514e63444526411b82ea0dbc554895b143e0dd45398a4d0236147c54881c1200e37942ab8a9c8383046c555817512b6287c1ba8a4d0a3e2a441b7884717662aa43038775201e16d423a8a8310961c6c23787bd09ca1efc4c08a611e160dac49081c11e4a35c46f98fb88a3f2aac5398aa9130249440768b311cce46d453090b903aa14946828de5000a35347628da90bb215b208dca73155205d408d83b121724034548820981da1244668411b82ea256c50f8375149a29cc554836f108e147c1a0833f24ae060406781ff16b62a44104848702363ee40848ce9228643b46e785f492b72aa40ba8847136e2a445d986071a6e2aac1028a73109e212c1d887b12276256c39e4da1840a30e49104d3782ea34dc3b98a83008a29ca6afc91f0ab134de5398aa9136e2a443038847176605d41b7884f076216d423a8045150516d62dc85c1019e4afc2da49b782ea26dc5268a7301da357c69b884e9abf49445308aa90c7e447c6118a9c9a6f0ec48b64cd19fd217424dbc36f02ea33445418b6715561dcc82a8aaf136e3492668c56302e926de0ba8aa906de260482a8f0b1d8a2abc6d48b3b155a236638088f31359158e022861d0ac647a20bac36f146e0ddc1b98a1f11b226dc5268a73146e05d4138c61d023209c4668447b8c3a0464138847a99a318743c7847a84e306c41384175949a29cc6688aa915062934539807d14c2401c54e8de517622b1c69c85d902e90c9e3928327109923661b98a4d14e60dbc46c9007132d338e4548f4291b326dc46c4cd1955a00bc4cb49b794e60ddc50f8373149a41bc1ff899780fa2982470c3031a892366548884717662a74427832913b522d62ef831106a91c7685f803a8ac3058c486451f8c0e2cc454843238a660f3a05bc84d0552260422788ad0b36147c191871d0b7a20d405b8da08a3f0aa422488cd138a07c40e3871118ed0c8e4c0884d05521c8422489c5119a07c40e38ce281ff01f453085af076229cc1ff80ff132e334207fca7300fa2984584900903c2260454e80ff22620c6463d842b064620d474e82818e1a13b20e7caad060e23846af83071f6a50bc53981e10b5e260428f8221050213a46978b09039d0a0653989810502287c5638dbf1771147e4c08281143e0c1c7da942f03c2214445a8beb0fde34dc563856107e21db4554875115562a0c4388aaf06061f1428f48b58b5e1364274848d06d634bc45a8319161203f2140c3071f6a50bc0f0807d0b5e1dbc0f2821d1a2a34dc27488d91a5e0a0458489b7039d23861838fb5285e29cc55686091b82287c3b7821d1a6e136444488e1004e3cda6e0d42f060e3ed42fe8607137236fe1f69427155136f63048db180762a0a6d7c191191536862de8dd301ad36765a6831906a5364e1c680dd024d0a4e14983ae9b1f2c448524d898efe18748314b7990863792596cb1120a50a4e994829289072cb41a0436386c62de2078c77f097604440788483265e118a6c2cf9f0eb61d840ff8dbf2372153439d4d7d975628d26bcc7f5104d09b6027826d26ca08c400b80e1183535cea06846b13610966a06825882931ec45f6884b1aee4ec407581b70c7e05245264d6986061f2404a4d63860610f45be9027032e2c423cdc6450c5e14143228d770f3602f25ecc70117b2093460e49318c9e24c26acc4690e4515266a686cd1096213c2a485331125353e5f686629a6b1f4c333877d040e4992697cd2f0c9e192c4bc83ce9a5f2604548865d079d34964208a609a431ec43e387d3155e3d345554c6f98de192c32f898113d931be4bc8c6f1521343e3098d0e9a2f28cc8a18a8e9a2306f41bf83c507fe21c421f4d0f89761e0c6398f3b01e217c267ec301172133de1838e729993168c6ff8a66991f2ab44218a669737275c5cd48598a0a192431746e7871a358a33cc37b0b2a163c6e68bd680471f8c43680230c7e216433c8c8f19fa06f40bd86e7198e342c7ae92a919ba498c14d830106de0e241c192ab088233dc81e8a5307da0c1c6644cfd8046323c42c863f10da1f8c1148cfd06060e340528829088a4aac2be81a90c161b5267ec023191e1f8c42c86791a1e33f41c4868916624c5a687c2290046323c3f188590cf218fc34392a90c0e33f41c48341019e16ec99f859d0fca2aba67ec007107a47da647c8590fc60f5c5ba83cb207a151c34191f7233e08a418190bc804721b43f18c8f0fca344442f8b751a1e0c0c81380a51052008c2be8595155e08a463c8cfd0d2e) (ReplayFast.packedGroup 6 0x10642d3481590e20e5c51b837306ee293450f906f037a1c6c6e693050b4d1d8e0ba8397146e2c443b1837306ee293450f840720dd1d8e0ba87f5155e15742648ab1155621c41cb8a370be2217c50683b10796165453090c31bee287a2f8c773130218fc33f8d0b15220a6c30484752836316c03445a790e236e450644c995561dcc0ba87e30d8e218c2d38aad0fea13222d3c86503221dcc3808d971d2a23cc473455d90e205d41cb8a370aba1d943bc876d143e2ab4181835b162220b455881d9132d15762ae8aaf0b4e2ac441e8a610ec617c455642fd86060bf22f8c1750fc60e5c51b8caf16d22a7424e85f106e650c452645f18c2a50c42f88b0514991d8e1cb8a37107a2984265887102ea1df41ad866704922c4439a8a1f03ba0ddc68f83b110be328c9ce8b4e8b4f1574557887102ea1f8c1cb8a371302014c2d38aad0efa404c0da88630d2601f447f8a610806076437d86fd0c7e212c42787b907620efc1e7843f070618545268b2f0d070c1c7da45a78e1205d43f186c7195e2e8c3a484a510c621942c8c19105a2239a2aec397146e20e43714175872e28dc2ae8ab102ea1a0c55742f38b2e1e2441141758b4e1d8c556817505e6164463e8a1f0aba2ac41cb8a3700fa1ea63b791390e1223cc68a8b3919b606444d8476382ea0bcc2c88c7d0aba2ac44388397146e1df48098823104a1654180807500fa29840a08be91d051bae81c889509d2218c43282cd0839169e2ae8ab102ea21c4179859117da06ec220881510360bec3d88c7d072e212c31f86fb0d2622a466d8aad25961f5c86f875b265a507c8d0873a8b23157455886c7155616442d38a830dd613262648aae8dd70e5c51b855d0dc72ac4341c07d1a49169e2c8855d15620e5c51b86bf143e01f48fa8c4b14c116463b9877515061afc50f42f38aba2ac41cb8a3705e616541e3899685e70ec417987b10aba340a179c3b10aba2ac40298871072e28dc3638981104620a43b28303085e0bec50f884f00fa18fc53086fb0dfe0f1c4268693115217dc2928a9d05e62aac0f48ecf1cde0cd466787270b6e170a179c8670eca26043c4877d15062ab44ea8d391de62fac253882f0b4e0634179874c8abb21c40ba855d0d062aac3e98f390f121df4541859116ea216c2ca8829085e0bec37f88a9153a2ab4349861b1ae22d1a2c8c7d310e21bac2c8468382ea157443886830ec61bac371881b08811d8e341887102ea0e5c51b8cd510be1ec43e38bbf155e06ec381844106063e9c50f468390e20e5c51b83b107962dd453085950fb220a41818e43143d1576438855d16ea1a0c2ca87d90df610bc414455d90e215743758bbf10363642375c59510e23ce4506882120c915764388cd510be3f545df441d8f4e1ea4387852b0aba2f742854175872e28dc20e817506e60ddc5588a4d143e1bac6e6471b90de19fc3428d0b0d060f6462946eb90de0c0c2c791710ec6331a20ec397146e1bac558841d0b1e16d44cb441d90e21bac558841d07da45c43d8884b0c7e46bc43346eb883a0fb4375917119aa2efc5bf8fd48dd70fb42c78dcd149a1bac2ca8b748dd705ec5488397146e0c1c43785971506348479c885f0c7e1bac5568b0d198e287a375c6090efa1e145558a1f03d23a822dac40118cd107620e82dd072e28dc2c788211036005c79c8403132e2ac22c8ccd513e110768b0841c884b20f4558441d8606287c1808423083a10941cb8a3713021bf437d85f70dd618fc8348ab1152201f442581e114c21ec44e083ff10462aac526877d039d13263818aab11a6260455784e5068a31842da8cb2872f21c42c88397149a19e44d48303099245c4415871b0f0a1f6c9378aad07da06ec59c8d01155d26a62c88397016e29324add21f1b391bce55587671559185e3bc876f0eea2a0c5568d8915550e5e1a48871072e1f8c4328aef07da29841e287db0c2e1bca3edc303070e10f2149c14505251bce1cb87e315de29841e2859110ca0fb443884c9143e1f6c0da86f289930e1c26447db8ff22c443ed43978b220e5c38d88ca8fb72ab468a8aae8e370ec485c884d0b2a1ec48b84397869221c44c0830305f6287c38d8a8312b61f6c54e8603024a0e5c6b88aab136e2ab44ea909f135126de3be928f0482414a4adc3030e36352417d830110e2163c2ca801700ea06d47d147db85f622a4853471b869200ea30bca1f0ef236c22dacc2f1411164697f8ab08b1727e450f451f908e26045548bb30a9102de08d8a1f0b162a0c3bc80b7105e35c468281092286084c65183ed10ce1a4c2fa90dd093a1d3455640b782362a4428f80b70b2202dc08d837b108e18fc5d981bd10e219e492a9161087d02de029811b1522147c2c58a832016287c3bc8d49063626041d8900f109a213c554863f0cbe3d8c54e93eb207202dc33c9255058e1a4c6ce84d710c6268c3dd92e88b17046c30b858b187216d230bcd710bc733a430b84b715b516d608d8a910a3e162c2c8c5bb019e40a22c5c11b108e18fc01c8bb28a3f181c2da8aa882370dec6ee811b0a3e08265988b5b0762082208dc37b037a03b430d8d511cce32dc81482bb209a352485c90691a821644965405382ea046c0298a91024a29ca0e0c0950cfa19e44388e150dea070420c8c59173a2f6a0e0c095060610f46e6801b0ad5014e08d81750382)))) (q (q (q (ReplayFast.packedGroup 6 0x212c4278ac70f620ef467a89ad155503fe6a6884b109e2b1c2ec86cd077a0c8c27440c982ea2aa402e8a3700a61954303873f109e0ef40e780ff149902de1fc8bce81670aac477891912760f0402f816302c2046c3e0405d81922ab405b8a4d00ba2abc0ba8aa9108229846d58ac701922ab40598ab1016e29340ba8aa913023c2c71889a90b15046e2e084750ab1032602e8aaf0e7e02cc55880b71042293205bc0c901662ac402e8aaf167602da064c0b315620c6c0ba8aa913022ab40648a9d000a37944e08ebf0a3e152408d865913f22aac0f6823e81932ab40598ab122860fb41ff8a61136e2aac4fc80b68167017470f40af816613da02ec05d015e05444fa886d07ae1d940ba837b220a287c3bc86170eea2a0c98b8aab0fa61e54344885e815f01744fa81750192001454e831b15522ac40578de51762147c1f690e3023502be0a8805d82ea1e4c02e8aab015e2ac41a28c6119662ecc1d881dd095d02be02e8aab02ea03243818a9d15520f5c0a9874503ba1c9443687b110be379431f8bb1015e0fb40d48ba882a729340ba80c9153a2aa441e81c880bb054c52681750192001418d8aa91bc60174558851f16ce046a02ec0c902ea2aa46f18a9d25a2218c55687e30efa09243ad8d71093a01720a9c17501922a7455481530393308c5304153884a1c540ba80c9000a2a7418d8aa91302014c356815304962d8c530830f1e1603c477a8449119a07cc0e48711278a09ec6b881d304424f8455641c99e1603c41b5830f10ee08ea0a9ca1f02ea03240028a9d1552054c0e481f106a205d4064800515522a7402986ad13023bd411d823f94c20f144238175071249441a08a9117664a5211dc69b1e1603c42e941f182ea2aa435680c9153a26046b8887724a2298478580f106d507260648311042a1c440e9883504f608ea0a9c1750192001454e831b03ba08fc0f881c9106a054c11dcd7124a229820f8c2dd0e2a260411d81f110ee231a16ec7bb197908fe1878e9b14c108ee0ee81751552014c35689811dea2cf4556820b0f623a0a105c69b1096213432d82a70ba5054e0ba80c9153a308c55440f18f763c62064c15304162ac43c980f10692032418d823b047e21149ca877d16c61ff43b08d85129e3aea11fc31b01e2054c1058ab104762ab44fc8d15143d08ee0ba8aa91b561ab43c9898115560d146308cb30cb60a9c1b5890d112a2bba105c0f106921e4c41e8a610192082c50f8375207e310c717420b907a0f5c1c388a307da42345e58865002e277c011415381e20d240a8c76500762a0c3bc8773143e4eb455540c984162ac40ba81530f26032424e823b16d22ab425d87fd20a62a0c5559325068a05445d9838713aa287a11dc9f50ffa414c2648aaa8417054c105840114c20bac16e83ed02ea026c07885d516722ab443684bb17e21e1450f83751989082e0a982fb10da261a0a9c49d02a612ec55689f516d1054e0a98aad13ea48d20a9ca830192130c70181530416287c1c39366841703243bc83890f26082c55581510e060f5c19f81dd03f631fc3928a9110da1ec4879420b83fe4fc419f8bff2169054e2608a831e56054c6a4838901be3b8a0a9c3871b86082a0a8cab115561dcc82a40c9893a03c40a884c309821d6425d8757150603240478153143e0e1c118908304172aac3b9870304164154558420b87ae2c7419f809103ba31fc5484153950603c41a4824b048235240ba8aa9071206c408392c7025e2aac3088a9120e213e467d8ab10f6215f443688228193084c11a82e104760b9c50f8d4906ea0324530830f06b203cc1c480df024e03340db815281930f141d780c920e90546109849d041503c652689f1042603c424e815104172ab44fa8b0a82a30dec26184c1047a08fc870804322ad03c63c98a4d02a203c44228175149a27c411b823d0e8a33a465487fb262e4e5410540f1955a27c41098c4513ea1d944f88a4d18e608dc11f8a1f0ef21dd45418aab1b1e03c45e58b8693eb2ab43b3876f0b17162c55549f19a0a29324eac6170e0635ac7d384651fda28da4e0c17515522ec454e49b782ea2aa44c088670d3e1a7478589a99d8a26b2410c8211a49234e0ba8aa90c16001468c8a8290430c3c1f9805302ea2aa466b869f102b3ed44644809831a36ba24fc49f1d05201e33d8835061a25ec3b1d2710b791c6e25386f389b23f6446e46e18c360dfc6a8417582ea29ca129c25317b517c641286e1104d13263ba87670ee6287c55690d715050e5e1c180a882eb05d41cb8a370d8e260443884c90f62201c3428ab10de618fc38d86fb1faa06d42f88d0117da2c445578aab1a4e21343928aad15fa27fc8498a0506423eb238dc693186a05d2342c807101221c43ec8bbf16ea1a140dd84410df60bac0d28579002d1bce65a84c88be313240ba81bb036a2fb458886f28abb210427244c989922a0c0ba87e3172e46b2264c397146e1574555877309922ac43b18aad0e0217c450f81e90e3619fc5958a908e370e5c51b855d155617c450f81e909922ac440a887110be0ec41e58d1f14c117c6a13855d09922ac4438871b10be0f2c0ba82eb104217c42d381a5082517c60ba855d09922ac440a8aab10e20e5c51b81b508321fe442f85f1155d20862ae84c915622054555887102ea0e5c51b8dcd0fee15e455785f110be) (ReplayFast.packedGroup 6 0x142c688ad118211945a284fa918329d453e8cf914e122b62c6940914e2013c14a800506de026471d861d14de29d46fa849d09f6119469d8323033320ec029408f907e37b45668233011e37b45668a2f281229c40cc8a7d00fa22b42058a58915b2f4c566489b8332102c53e885180fa296241fc36f159a37b41b4935d28122086002873f01e60414670858d052a29c464488210c3a29ba3d3c787189a4bf49e141999bda2b341b78199224e29e20ccc19914e909be3b684a71e1e3d043f787f104dd06669688e5283271e3c9ae804f0f4e29d4a04800514e2066414a88210afa16343698017035204149488193034d2086027878f09f213fc04c849d199a38ea3d3c78f26ba013c6368597113621ac00b85770aea208c72493470dea1f1c5bd46e39e8622a411986e28eb328cc67a8a308eaf33d4247861d13ae2fb238fc577141e200c175836c8dc704241c283688dbf209c41182fb10e51af652b892f109512be93d84ae86cb0d941bd8381000d1a6e2e484652125190e8c88a428c2f262c2028b87000d17ce0168979233225f22c5c62f0c6a062c71f45739482191451c45598ba247a424a453fa81223ea28fc5730eb50216042911e8a0b2b0c52b92a5157d13e63c7935a89bf349c3d38a27157a3e9c51f44c989ca0c42257c0dd0199109626b894888032a9c00291550bc102167f6854b010a23047fa901d20f50e9641f805286b327ac321863286af075c9c24351981e437c5e8824081cb03946d2432394de190453a401b8a9e006a188cd7714e90b864d783a5075d0b762848505139109ee17f82c0847f0f3c5f3423b8e8e0c3467541cb844a072c0068c4e83a74174925405380a629ca0bac23d13662e5406f415397720c3c05d80090a7d046e65f84e881ff20bc38f85bc81af09fc17740c98b72170441785a101ae22b422782a705561ca2042c0ed22d90136297804c80bb0c34276405382362ac402e8a3702ea014c03e8a61010a176434181d31bc902160ba8aa902362ac402980c9155a054c07f805d146e08ec6d98981155e1ab447f8063123e1124472842b16a60f3c03e8a6105e208fc0bf80850d3e36ac0c18867149a1b4c0c6802f0b06287c8d287791bfa2aac269877d0bce2bfc54e423f83921a74274423b80ba28dc08d86e283e71a7c9ee886283e307a4163415382362ac402e8a37132e05d408d815302fe1a4c558805d146e2aa44c08841155e0726171886282a71a4c0ba81530d82154c0e48aab02ea046c558805d146e2aa44c0886710c60b5403e8ecf082a36cc53083cf09d236ac0e9d009149907260ba86c10af2054c0648aad09864e520a9c1750d79046e08d80c9155a01740ba883d21f2072208dc11b149a335c572411b82ea1a4c6f2811b01922ab402e8a3706e60ddc5268a1f046e042488990ed0be9046e0ba86931bca046c62e805d146e03240ba8aa90d3a1a7c183883d14c2055c1f98db71c5e3ed412584e909ba2ed45a9895d05dd046e02e80c9155a1a4c07f81751bca2aa434e869f10722abc08d81531556074c5268b99000e2b920e9ca9100ba28dc0648aad0d2603fc0ba8aa90d3a1a7c4c083071f6a13a426e88b303a620bc388870f00ce17cc27b80d3280e0a9c19741d391ee017451b8307152205d4554869d0d3e1a644c08ffd106a167c36580fd06ae2144430937c82a72a4402e8a3701922ab40ba8aa913021c0c0a981d3143e29341838fb5106a13a436581e318fe0edc54141d380ba28dc0648aad02ea2aa44c0870302a6287c017910914c22a0c73f89bd1bfd054e38181e90eea50143939407283627fc033897a82372abc02e8a3701922ab40ba83ed10ca1f8c3f684e909ba2ed45a9811b0986054c52683ff0dbe07260038a6082a7310c683411b87da032402e8a3702ea37342da8a4d09e22984683835502ae0bbc125895c81ff05d4554860711a62a42064c0c9156220f40648ab100ba298408d80fe80d31d9c3808b2b03d2012c3b387011656078c0f58c2f08ea182c26f84db0a66128403486750cae26f42de40ff81922ac470f8175155203fc555876700ba28dc5308309039103fe07f80c915620174530873f02ea001c0a98a830f1a20e443687d306064c5c0528b0117c20bac5ba807527da217a0e4c7e50e1220d43a48cdb1fe636a45638c012491054e02e8a610192046c55840ff94c20324558805d01fe2a0c08dc839155e05d4554876d0e12001ca1587e5188a2da459c8ff31b52092c2f58aef183a072c25088f7189d03fe0648c1f1561032602e8a37132e05d402e8a37155226046d98ac701922aac20a8ecf135a0f3c34f8dab0306246c4338a4d031a046c36985831a72402454e40c982ea2aa40648a9101fe2b1c1c8815315061db40e4869f03a621045578b39188a07b616889b083a705d455481c90d3e2b1c02e8a371b66260405b84e910822abc35688ff079d073e32c85550da9072666d8c4a82a705d43c4848f16d63bac5578de519b503fe0ba8aa90c7e03fc34e869f01922a4402e8a37130236cc425884f0f620ef44d68aab02a6293405b84e9091a0f3c4618cf51506182ca07905c82a7032454881750c7e03fc8f58de481ff0324548839102ea017451b8aa901fe2934433811b02a317646b9411b82ea402400240ff82ea2aa46d581751552260407f860b150605d455489811b66)) (q (ReplayFast.packedGroup 6 0x4ff411b8305002e2c442c7882695ff18342e4825d002e2c4456e8aff16e63dfc1278d3e965b0dfc80f4b1d8efa4b0474149219f6e2482586c07300de1a3a376c6ed10492b763be8afe8ddf21c44168c250dde2b72585c66d0ce201d227fc4ff0aee3c8a572c1b516212b766e68440929721c42cb87890f2a20b44a58a0c95a7163c2bc882285fb21c417e4ac985f60ba44144ab18efa404a172c2fb05ca20a2557c58f0d621bea51bc70f146d2ab61fc84d89557165c6764aa98f1621c418181b517862e42548d0b90b2a429a530c143046528de3888674934b1194673495f90e2331a4a4c79525ca44b249ccc110be91a367f684890c223fb4817854b0d1a466c0b781ff095d231e654923d1cc922961bf92c712f522763be939d0e6920ee7cf9313022223323f3c81316a21aec57f408b890e022a3cdc1b71b250d5e1c68b8883af1e6c1ab8afe82833a0c3be81fd03ae4c8403a8141075d1e6e7cf86df06af025c0878357075d1b7e58886df21c11d663be8759130234c414947819b1222bc3be87610f021df439a8e831b121e6c8d08cef1f3d1e6e04d87fb129e1d723c0c3c71d061df41ff8bd1143e0d5c1d7810f028a2c449988075272a15a45dd421f8e1231146c19253043e072a3b0c4890e691d663c092ee8ea7160c366473b8d2e1522345c89510c914c643690f4896321b41e584612186217c3fd921888fb1aec35c801682eb0dfc8a1824f1a0a042469e817482f321b41eb874525a606644af885f02f21a2c039904d1a0911864369042875b12a46fa43118e121f9c5ac427b8f160bfc0fe88250622080c13d431185ca0a6217cc8c726bd099e11c8ff0801f1c443878c7b190221646c380b5001d098e51c86070c161d6212fd4271bd506561b78da680ef168c3cd401f832e068404c93af003e2274027840d0252210c42083ad28061e54290898126a2037200fd3af268a0c4c0cb819d034a068404c801f08060e34948812b032a1f4c3e28bed00ee21140bc851f04650656741873504c24cd203bc30317da20141c6844502ee04aa00fc1a1032e098c189819d034a026400f807704be098494840779d06199c39d8e8900ae2c843d888a5272a05e40ca8233062229f200fce2d0ec21d742068461003e12748d08753107a210c0bc87b1032a0c4403b4263825604a4131826708f90b9e04f8b2c84db042456d89391a25083e3c1853083eb08f429841138bee4e9c0028d890b2e2bcc027895d0a02122c0fa906900ea06e446080eb18d61bdc0d191b702260be4107894883eb2bcc25c804f0b2e3d9417f826d057a07d441380e118362c42127cd0505ce450a0c9c08f159a37b44d2808f159a37b441d8a79145e28dc1b785d514c229b43c7804f15e6187c2cb8f230aee12c46e58193268e29f45488aa9049e41a49494aa98baa4e9c6fa8a6e953b06e433886f695231a84541c07d10862962530c08f159a28bc1bb883b14f237b451b86030eda1b1c530882f11e60934379c6f314e71aaca108d3894c3180c3b68c1911723ec40c78b570de529363a6824d183a00244a84a37893a50c45798b9314e126963718a7080c3166c4d2405b80b60182000c30b0001162e419858a92bf1e1451b45578d32155a1b1c59d25f50d7e1af836292bb047c2b146c5a67625720d6c37f0359188e31186c48d1b188c34648458c462112360c6230d811a3e311868e8d17188c34545218c46148228ec6230a39014e9058052828f051c02945198a32014a339c67300a519de33b80528287050c02945158a2a014a35dc6bb00a51ace35980528d631ac402946af8d5e014a338c67100a519b633680528cd719ac02946b98d72014a289c51300a5210e4218052902700842608f9e80c314d4030462d8a8e18b212dcb4104b507de1c581f6800300044af4171902605c2341c3730d0528de1c38d62943f0084607446d9d4e11b2504cacb188127d642392f293e3188c56449eb87722b4a0e0c387038102860508e50849f187412748bb90e222ea3a7c7830e9d275620d9178938321b498240118c2200424dbc6110afd26a67a59284932f2b2c91f453f8a7e2b2a4c3c60919091e7630c879c93031e2c7eb48598b3a216233ac0290ce917e629b85f892f70dfc7dc48f986fe23e236ec78f0db925769c091228f0f21bc7ae40cb8f0e032a4a9c02d12f525263c39364923700ac4a9400f805a003a1cbcdcd072d046630e811891df1e0c56e48d38f0e4eea22bc60f08ad23361bd9156918f187460a477f8efe4ce200ac86f00291e363c6911c91870e1c88d48c18c364f5a302c6410c0922b63c7935c869f1adc1a7489b89964dba41fc45d228913ee027861f18da13ea41dc36f159a1e9e6f687a720b62192410cb1103091e9e56687e3030918f64208a5889f708dc02787a6811f2b346f68a2f011e29e411b81851d8e2c44538889b21d10ca641c9240811f0ca40478a7d19b6394a047c329145e29d40478a6d0c16211c03e8a5904b2210c62f4329945e29d40478a6d0c161db4566836f0d260a54732810914de17d424e84fb0c7a29f442783290b760da44178d1a8c7b023c3498295159a04242fa849d14da1db45b48e5289f729bc53a83230caa014c41d8a7c846718f4029408f9bda1e3c6f68acd28120dbc41f82331042023c6f68acd281229c4027836f013238ec30e8a6f052a) (ReplayFast.packedGroup 6 0x28e4055860b23ba1e3c1f281191baa20445788bf903aa025c93d80e1037d029617480a4884f19fc30d85c9092228321edd3eb1a9613a200fd1d51bd601e41b98acd06de0c0c00f8d4514720bdc8068a4085ef0c0c6a28a39107a0f6a00fc07906e62b3400f8a3905ee29041e583db945a0fcc433869703310bde8ea807906e6007c8068a38857b218c64186cc803f475403c837312ca2b3412f8871037a0fb41358a41109a3fc4427863f0a72197c55785b509e228b44338d5307423cbc4328bb903160b3c1a9400980f237ac566836f0f620c0c0b683731482002451c8d611a8900266f5807906e62b340b68a4112ca007c8f0836f060604cc8ee87730f62092c305841b1096213420a8c650c7e196c8ea82bd08ca11a417b8d0113e632cc153891b121a10ac00493c51846226217bc0eb0ba10af6391872b0e0e0a9c48d427387f20fec2b642618c962aba0b6c303177e21b41ed4133809e1e3c82382bd04e5015e4208a2c803f1f142138deb00f20dcc0998acd06de40f4181878b17da06dc17b8057003e10ec12f83fd02ee28b409583f310ce030c8f28ed0803f1e2c00f82e680af0dbc5668deb00f204cc1b98427207a1f4c52082f717da055406587d513e61fb43f5858d002e05fc2aa805723ba47543048deb00f20dcc566830304be28e4310865518a205b202bc0cb22422fb43e9878b06061f8c0d086271a8a18843ad93a92232015c130879a8c4f1ba4520458d9bd601e41b98427207a1f8c99d42f797da06dc3ea83030c5628e42c6861105ed16365f680eb036e04ac85489d7194a1ccc0d0809f171110c64218a2c884f219403c837306de2b341f683f3145a0ff65f681b7079232920b6c1b110ba041c15f816d034d0f6e1ed86e682671ec46f5878b0fa62fb43ea87c5026637ac566830300f20dbc1b988bb147104ce4f981551bd61e2c5668303013601e41b98a4107fa2e0c5fc813323b90ff656681b700f20dbc17bca3502932ec461183ed145a0f1c21d41338c16259451e903d0eda1ab4426930d0fd236ac14f856c80f337ac03c878b159a0c0c2c68969145604cc52b83fd0d8e052417b87e3104e10c4529842708b216640bf87c905c627ca218c3fd0b1a0bdc8ee860b0266295c3f2841b16e5109e0a48deb00f21e2c566830305ee1f8c41385690d890bde1fe813314ae28ac61382f682930ff40998079159a1ec43638a5702921af21fec13314ae37ac03c8acd060628ac1b78a4f1a8a0bf41fe41339bd601e43c58acd060628ac1b78f3f0fa620940cc87e3184e293c09981bd04d635121fec3c7172d00fe78080eb007d0f661d8843107f9065630a8f3a80f32b341b780791bd60c0c6a28a4f0b1a47743058195244e295c1ec841b8d2e191412c43d986de01e45668deb060628ac0ca922714ae0bde03e8843148506568f0858d23ba0dbc03c8acd1bd60c0c6a28a4f0c1628ac4b4863f032a06a40d88ee50d9e1b5434f857d05ee228c52b8ecf109636cc1a287b1135a1fe46168a5285ef2b340db863f1bd60c0c1f6842705ee2efc5bb919e85ef295c6618864832b0dbc03c8acd1bd60c0c515844510da295c03e83451082290a03cd1e1145637ac56683b100f21e145298701032a293c09981bd04d6295c7f48871037a2eb43498e770df63dc430a858f239616d4a0c426b90e22dd41ed83cb177e4ddc2ca908d126e43642d34195832a294c41c89f31af6066203cd1e100f2294c380858d23ba1dcc5668deb06de0c0c1358f3f0fb22dd41ec857d0a8a151c2ca8d99208e293c3f180490c161d24253938b1c36189a135cdeb159a0c0c5158a57032a293c09981bd10e20ccc2da8b96832b295c1d88a2b00fa213c5218645108501e66f58acd06de01e40d881b7086610642178b11208636645df817280f347846f58acd00f2065406283ed1bd62b3418183b10b1a09ac9668b750f62213452b426b9bd62b341818b771b3106565668431076228ac4368a5700fa318452189f30f920f1a03cd1e11bd62b341b7807905ee08d4135908b15a2106c0ca4ad1812e026c991441b959a37ac17b809701360ec4437841b14ae200463089f280f32b344388079009216348ee91e10ee637ac566825f06060ccc1f68017034a2b445bd86fb1ee215f4313c62723a92dee0328b7710492b462fb831315a101e66f58acd06de0c0c03c4b73874a27ca2c6cb731bd62dec3ab8a2b06de2b342c687d30f621af22c6c7570f1a0ba43c783e5009e0c0c13981d51f06209c436858d0b26295c9de80cb00ea4acc0db843b07924daa5bdcacd1bd60ba41b7878f07ca013c181827303aa28ac8f0904721164c1c5bd42e987ca1e3c18182e917f21fec0654b7b96f6013c181878f04e607749a3858d0196294c52b8ae109ca21045cbc07d14852e4e3c78303013616348778bf896f70f9402783030f1e09cc0ea8f3f1146111405292b303622c425b9cdeb159a097c8d68af317ee0f923ecc86d06063b643ec8bbf16ea1b9a5b1c5a30c0235742ec90391ece3b046004b5986360ddc1f44b578c9a16e2045c021257a022c5064b51a1664bd41b34b4785f218345b688c6968b165c4148823056e1e3c18244e390d6217c30689230b9205dca188b550f3a165c271930896832c440c28e21002e163c9458826965f1df417c88af0ec23a0c15d8e4b00ea00fc6778e2d17a2))) (q (q (ReplayFast.packedGroup 6 0x411451d46498c9219d2435c96f1a691dc63e9886b0bee04042cb82f3163a2c44685877092472a643818a94923b29bc53d8a7714e229149c48a2e9237294c5518a0114cd22fe3578f42881342242048ce291771b8c6f641ed832207b2459c6af0bd903063a384e9018223dc892489b8b36219481c938303d9226629b8539190120de25d933711522bb23ffc46f13b91fce38286748fbb20d43bd8b2a8f1b017419640af8c12166c7798c891d223c9405747438b36000a396c6b3002d11de2ce84771e8919fe35593f28ccb374c3324425884a1fca2bcc6931e85138e2338509117d057e0af832e898f210453d405d86160172240c00508bb365454f4329984e066214ac49d17b1046600584511105039e0cc883d02320a54073832914ea0f845178a59107242f4763924087c3371c194c69714e90a1e55987731509061644d8d58823320e441e80e7052a06643f787e3050e371c1f08185000e2962073c11901ce0ca4491867f1a1e0b4c27180eb177d0ca6306867f0b92248c41e8adb0ffe03ac22e84c7177e2bfc63140e7907204640cc80e706521f4c6318b2f07c1039e0cc861b10d619fc07385970dfe06e40d98bbf0c46318c04d857916890ca60cc867f0c361724232832887c30a1c92043df946228d451e83dd8b464272194c295107a20e408c8a2f050e218c5368a7714f61f8c3b98703229607a4158818506510ac650e8eb91c2d0a1e3508a7083b71cb45cd41198cfe0a5430d828710d620f407385970dfe06e40d98bbf18c604641f08d2d05620aec24088370ad620a40708a0f03b50a1e33f83df1db603ac5df8c63107a0a549cd83b1019e47bc41c84f100120f74333832f050d0f7614a883d0cfe3b6c0758bbf18c634fc70d8009092a0f7422e8a2b145a2c1460943df907a47bc1ef4687942228f451f910f14550f7e14a81990c3619fc6be85cd07bb20f414a84f10012033c0758bbf26f2318a1e8c31709ed0a563ee83df0d0e447c3a1878d07ba0f4452c8a7114da180c4df8a75052a2ec46d48c231b8e09bc1f68e6706fe29e4871904e838f071c48d41e78f6e079a1cec317073a2c54284850713b91fbe6ae88630d2e2a7a3f4ca750d2e49020f3c1e70e491f760c080408f372e2c5d58a9e8e8703b43a1478d87be0f443ee849116051d0e2458ae68dcf47bc362c29510cd1af60de861b140519be01c893d282d189e0c88cb88c3b20cc1cf863089b7113c49544c3827a2ae2211c1bb08464b7a24bc66d161642e418087cb123a1112234d0ab012110ee9238bec818b06c4181882d259a03142a381a5033a08ca20cc8710cda44f455785b4855f0abc26e8f29116603f2035c78b00d50d2e261875a85ef1e141819427207622ec58889cb0e8509ae1359426844721b420c908d0826217c90c8936832b4edc61e41198c3a1722064cd830e961d24111899c8157185421d40798c2a22a40ca89e880d71d8469880e1092d007e588875a801300248ee807906e6007c51c860b00d628b40558a410097106c421401f803e0ec46f58acd06de2382004cacd1bd6002412f804a80d704648ea801f00f20dcc0558a41077637ac02583b112ca0024566836f0606351451c86070caa097c8ee806b23c211d43b98987105e3e84064406b80962b3403c83731bd602ac520811923aa007c1d8836f06063514004825f0f0a28e4303865500d6391c4c7882685d3155c51a406b9a8a28e41c887fb211a01ac413425f819602645c9411980f20fcc00f83b106de2b346f583031a8a012c3c2807906e6219c34989b7018502ae6f5807906e62b3400f83b106de0bda025c07906e628f400f83b1001237ac566836f0606012c3b2876d0ece47748f0804f05d21e345fc93c7104e06dc885404b80f20dcc51e804b13e640f408c8ba2809737ac03c8373003e0ec41b78acd0606351451c800904961e4c05591e10f16098c17b8a4108362b1c6d580b709b2222402581bf23aa1d5c3b08b6b1a62477407084650922136c4c084a70cee3b6c9c541bf89ae24fc26c865518ca0aac05987c11e16155482e40ab8f2637ac03c8373003e0ec41b78acd0606351451c89650156475430382f714822bf432a8c651d2a2b1c6d587bf09b20dac0a4c3bb016502ae6f5807906e6007c1d8836f159a0c0c6a28a39015620e4520841b074904661a58864803f01e41b98965023205248f084691472007c51e903d0fe21fbc41c8a4115fa21344278dab0f7e30c200fc14923c201e41b98469147237ac5668009003e046412f81bf23ba182c3f18303104e11842be8a41195a31845b941bf809e18740df44699bd62b3400481190fc640ec12fc14923c2046400f807906e625946f58acd0f0a28f481e87ef107229042c68a39037a186c12f887108d20fb44338bab0d2619ac37c458d909a213c6d587bf0cb626b2234c01f2716184408c8deb00f20dcc3c2903d0f1e2b3418181490fc600241b781bd22e2351450190a900ea0ac43d78eff0cde386c36c85ec887722a49d941499bd61e2c00f80090ec237ac69880e102321f8c03c8373159a0dbc1818825104e21c4436857d147202ac520884f0c7e174476d8491146a030c6ba8148837f23bc065411982322b3443283ed04bd046603c837315de28b408c883d1481046603c837315de28b4423884f0ae6210a055cdeb159a0c0c03c83730496) (ReplayFast.packedGroup 6 0x2a046ff8a3508bb0f5c77c43cb84da20e418980bf002609ac00a81990bc2133c6938329008e2a2c52d8a8712ea2b6a1adc5e107be0c243e3426b862609b40098381060621b405f8199099e09ac55d8ab5152e19044c38a890f1e2f845ba9281114509ae136883903320c4c135822922b222149544313a1f2004a135c0bf000a06641358313184e1172135c73f10720ca40098381060621b405f826b07ae21fc9238bbf1cbe2c02135c73f04d501a603486cb11150ca6009838107960ffc45143138f1e309c542426d802605ec009883921f2349c0cc883d017e27441358a3d19922a8a135c26b153e4ab4613426b9a4e168c13591f71bfe40f2135c5a316f609ac51d8dff14c909ae2d18c27130a2b6c53140c5837a09ac66340bf802621b418180c5017e1f4c3c58ed9022a2e8c091c01310da1f4c6128e46822b004c436878b10721f4c7c1835b09610316009886d07ae0e1c3ed8b7d107a107c0cb8bbf0682217c19f82011a16048c0228ad1044502fe06287d9017e004c181886d02da18441c68ba3022a09b40098611022a0c4c0cc883d10da423436082230bda11145aa885b1c350456009886d087a110c5ba885b1c363b6c2a2811510521e7c60940bf802620e43ec80c5004602fc1948a92817f1f6400980c51072008c5ce90090332309c05f4b9d8026008c0cc8c2717392e8e36e80a4817f2acc55a8339017d2e765598a39156a293c380880e968b465452847d9802606f40b6838d0c2a1e1c70a8a0c8f8f167498844b180260c0c436868516023b64175859516ea41945064461836a101c22140c580260c0c4368785018a277c5c18017136e069493f40c5876e2e740098ec700120314549842d14922d1452e40c5973a004c3c28ec70f8e21b40b687d90962118479084f10fc62c440628ba317532acc528897714c92e8e2ce8e1316f52e76009816d071a0bda5cdc5b508811f1e009886d0fea1f1c8214b998c3214025cbc389036e03a40984b938912051a5c4c4dd1102239a057d3eb015e17aa5bdcc27156d240612789011a092dce6e680a8855f0c3c3808ff3106a3ff42cf82ae968b335c34f8b14965f454466b40038b3636ac0014b1794ca29746178a5a962b1754488caef02a70fcc0a9489f8c721c8a405ca55167a294a3d1d1c514d10fbe18486a11bfe3bd45078e3310b21c4440583cf113e141c3d185eb07510dce1b986a107e60c1c9e28ef5141e216443486a301ee174c3f583b307dd19964888831062e375c27b846f0cca4662584ca330b3628d2390c7b10e42386442f44cf8b3a36ea07bc0f7099d109e0fa8e0c83b7004c213861b03b62c5a4e8d3e5002522c60ac8b0913a103f645884e901fa33da140ccab050220d207fc67501fe0cc2582cb3d15452be61be8dc288971904036c6970b3a5034448806d0b7218bc2ec8dfb08962f322c1caf90b052b36a0688908fd31fd482946539492181c52743238e021d9c563941b106a1b2c27440e79b52054a009c839002501b6329806c80270c8c00980e703322c143f485f711f62b2c4aa853f02122d2c4d28607144208a455a876f10c61a4c9e98b68934b2c5454947e983320c8c3e9801301ce29bc56686410b3a16e44d287e882b316740ac4b15a552309a582c199002620f41f04af1934a16e24c7c30f131d255654c8607156d0c963f18e04805700ac4ff870328360c92016c02d049e11f2192c67b106a0c344a985bd064a452a0f3c70303cd05662dd81591b0d0c8e0cc8af10026039c2ec8a6f14ea29ec53b832310b2181c30286cd281a25523a9c6410c0e18143a94b039c722ada57fc5d90c0e166c81c8eab106a26c418b895095e3066434b8acd802629d2016cd050212084c85d85f48057316c5664029805a00a4015902d12c92b9e77e896492df30a44be40f581ea1362435ca6f0c0e29d23bdc8350ef61ca2009c83900251f7e30a8ad08f4f316c4ff8e7f0cf60daa3b1c30d12a61d8a3b8c7b1177e1c8c0aa8952873b07a42ce87031c260c2c18689ff0e4e283c4a94013802620f40cc80e714de1674020839d14f229ec38493750332039c537859d107a29644b8896f0ee2285c3b2878914da1f9459e8315062e44e45b4899d07ee24ca3b8c96f0fa61f7a1cec83d0fa6039c333877d10d62d040cc87a7073a29bc53d8a590ee20d3c5384771945e339c23281dd0d4216746ff85bd1a3e21641d98a368af3466431f8f7910bd0e762fb825d0ee1004e0208013033220f452c8a7914f6039c537859d14ee25c46938adb14e21f942ce89710af20e7256dc7e50d420e7641a8f2510d20fd41fb839c915b22b46714ad1a2860dfc1364acd93fe0daa507c59d0c9a3f02500ca35207a35724f9caa50d42324a364c7b1177e1c9439181550d9117860808a97151e365453f44558d62200a009c0e7107a0664009804108aa20f4883817488ab066441e80e708aa004e537801314f511560208199107a039c883897114de29ec53b8a5914e24e9c50b86a10bc20e7e1fb83f50eea1c0c2ce8e13062a0c5c1cf86371b0e11541ce87970a12193416487248bc329dc0209107142e039c5378a590eea1a84381859d1c260c5c62d88690bc21f8c24e8dd114da11d42718b2b16ae0b223d3c36f0f4d27a65d58a8e937f1f8c17992aa8fbf1f7c932498fa0d630ac1aa401394ee29640098a2e9257)) (q (ReplayFast.packedGroup 6 0x4544c48a3b157a294454a83830b3a1e1c01c8d49150e3d8c3048aa107de2ba208ac83d0eea019c00981bd10de005408a8a99147e29545348b5903d20e0c1848787007235245458f6308ea2c8c74285790f62159a08ac77500ce004c0de886f002a04541b7800916b244dc3c38a33145a092401c859d146211d45ab8d4708ea004c0338039037a21bc18a83171946005c2c786fb0ae21c0c00981e718b61c9c3b882c9141a111c658411580ce004c0de886f022a17dc124832914920e0c89b878700721be445481008653351c30485fd09e20c2452d881d04db0e0c00e4249802606f45158a33070618243c38039146104563818775002606f4437811503d20e743938725149229741c183090f0e1c8208ac7030eea004c0de8015145628cc51683830b3a316c3c38e1300720c5c6a48a311ec611d47278a350b72138c32682c8818b1a841cf8baa80cf03144e88066818b045400980c500ce065c41e883903320924136801310da0f5c3e9885f0c7e065c41c8199002a2a4c0b6859d15e10926009886d07ae1f4c42f863f107206645278a551492167461385b90fca11946738a52822b004c0628067032e20f441c8199022a2ea4124826d8d2e2e2c66b826d086a25b409e424995262adc4c18a62832f00ec47d4115949e29543298a5114921a5c320859d184e37a4a0687eb112a24643a94067802a03140338839002620f408a824902da0664194812282db2884527816d156d045603387d3107a066441c80c5002a045456588fb0ca6098c4aa8b4b065228840b6d10f1569045641e80150246045441e81991072031400a8697217a09b4573813d14b9045603388390fa620f406284f1033200545108a4f14722a4c55b8a630b3a2cf455a8ce708ca02962ce93c51cba16f42dc8e330c91019e062801500ce20f405285f702da048c08a90bd14c9045641e84f11072002400a90bd14d228548b7811482db02942fb80c500ce20f42788839001200545598a2114722adc0f481158eea1c0c4fd40a5818a20f40cc8839002a2ea4052811502da048a052c0c500ce066441e8ba9002a048c004883d09e202940cc883902db13c40048015108e1a5c85e826d15ce28548b787030eea452c0cb8724814b20e400a8ab3144228e455b877502d9019e05281988057019c015421d9f0207a4a0241798d3a1fac43141719a4e27da052c17102f220f4052417982f208746ea88fa843b05c40628015000e20e410e844b153108760048ae7002a211c09e8a33152a286c5248923060e49b44f78fa6827b1a5c43187eb0bb22e2c320859d027a35cc6c3862f281a4f1405a850913b905e60b880c500120054423909b02f21e4c19c86070ca625e45198a951436273c54b83071f4e49b410e8c9918aa259c29b8ca102c6251219cc015213603140048c0b02e205e43c988470d2e112c0038a33152a29244e7926d0e4a1c9c18381978a5e0f320bcc0130046309a0b8c0c51566293c51c8a93060e351c73e40c5818a004c1bd89d125a6033c3a2883907ae21b40cc8171000a05e43e9820710be1a243ca854b19ce065c189ca9f156a36545424179802603140cc837b13a205c441e92d3019e20e41eb801502f20c4c12283392502004c1bd874507ae21b400a9245087a0c04826433995662adc549941d15090c4e3a7801282f3133c0bc8197984e04f495441799a4e2acc4c28a9f14c62adc56d8ab482e3031400989d10e8a00540b88159120105c600980c50e8a0054480801306f61d1400a817902e2109a062c83d002a048c0628197062620e4009883d033200541ad8015018a065c189883d06721df485e8a5f04d6297219cc313107220f40cc801506510c4e41c801310da1f4c41e8199002a288454f8a6314720ce455b83770b462cf455a82490cce339c54981dd08ca15e20cbc83d002a048c189819701890d6e1248328832f20e441e8199002a065c194d0bd23ee309a189c8390026031441e833914c60054510898503322adc189824904522ad460f8a850e121dbc59e85ab0b523c143a49139062213dc4ce85eb12650c4e41e833903322a4c2ce8f8f032f004c0accca315b9031641e8015024600545ac819910720d240ac8ab314422adc19c877503d21c0c0628913152503165598839156e0054510877506722d64062816d8e0607a443a4159802a2d6442390bd0d2e29944b68a1514d245bc38188631f4e1fb43f587970f6a2e2c1e689b11066062431b4123800e28b2062c83d033220e41a480c5022b2acc55b8a9f06725042062c005002a1a5c0038a6914be168c3f788670fda1fac05fc627136102960028015000e297c0ac8a5c802b005408a80bf002600543e9878b1db20c0c0528122817f004c00a87d30f163b644368303184a0e046e6843d174a2dd2052c01310da05b40524015802a02fc009886d018902fe41e80be82b31a843208bab281a17640ac8d73176a0f6a05fc199002a02fc0cb8a9f149625dc52f4197802a065c0cc8ba909e220e42d186a11c2609b652a8cd714d109ae34c8d6f1f0d088e5978a50832f004c43683d716fa1f6c20f883d032e2efc111801310da029200ac013017e0e04136832910720c4c693826b002a4dc40cc85e107962aec5338a8906b6117400943cb84da20e418980bf002609ac00a81990bc2133c9b88d2706520e041e58aa114be) (ReplayFast.packedGroup 6 0x28943c782b1809e13fc35f8a78852b004c0cc829506de29f45ac88e1007201942ad42958026009c56187010ece2a9c79a928d0332506c41a925320720c1c158824b052a2bca158c0130e02265451491f118760b2a154c6130b2e264c37f86e51151098676781e11f42201c1b541998026009c5208965033228c430482b104c109b643881bd198e3fac37c4199802628ec0138a3d033229041368a2b04c20e94325859d002625945208a2f06e2258a136c26d145d071e39390930552071a130c013147628f4520892b1d2a2bf494b896509ca40f41a28ae1109a219443187490cbe0a9c39c4199802629044b28a35161217f475f921f207226b43df8cbd15c1032e31f8260804f004c01380a5953628cc1ad807d0331009e00980a501960f24013860907ae37541cf8a8d150e25d411b8a1887af004c01385fd01960f2405287f502024a34550897d046e287435f8a70846f1dd40f4941b1d9e07847e3940706d6254c4dd402781960f2405280271baa0e7c122809d00fa0ca406583c9004e3754052839f048a027403e82371baa0e7c6a488411ec6296c8b782391afd02760098abf151a4b6ca0d809c873f1fd43c28f1119fe01e204ec013145247c404e8bb716563a8480d8ef10a720aac33a4257a07236720f8c68303e2284a013c027014a25bc158423787de0e9202dca710b360c649f59039079e13a43418a44804f004c06583c9014a2a9c55f8f35046e295c1838027151a4b6c3b991991d6620d42de870501aa034c02d867503d63bc4155872a804f004c05280cb079208dc52b87f50996009c35f8a7c804f004c1838abf132a3f4451491f1106a501c44b86391112009c12b821907b508de0098abf132a1e4c59d8fd1145247c408a8a8d013a2cac74380d51cde22641558944822b1fd41d28c951ba1032e1cf80131482259415880a58026029408a85f70c12032c6ea8a8d150e467427287031f4e28643c28ed123ca2b541ce40cb802617f42fb8101273e4a345508e850f663e9c50e804f11de032c9d34115814a0f2411b811509ca0f5c4c48fbb14ca1bc442143d7814a0f2411b81150c2a0f5c3c28ec71da247941ce83ef95ce1bc21ebc3ef083d04560098615158a4d4c08a87851d8e3b4452b91e5101e0e7635785ee822b004c55f89951fa228a408a839d0797210c53543c987ae064a11bc3c909ca029411b8989157a2a842cd8319109a0ef41df86f127d60f3c1b586eb068908de1e484e5014a0f2c20f823709ca21341d8895f123908de11b806710422134874840b0471107e272824526364c9c2b343cb87de2bcc25c80cb079624721f7c3450c7e00e453d91a5142d0f2600980a5154e2b149a98f3500260f2453e83d78012019c5ac43c980262afc36383c907ae4b6c54687730fb90f5e009938314ae0f2e1c284fa8793004c55f89951fa228a48f8839d1f4e384c3da87b7061626d439389150b6e059c646439f8bfa182451a8dd5146102960098a41014a0d14518863f007228ba1bbc07d14b90dce00993531bfe29aa012c3071ffa20d43e780250b3e27221adc0131536139454a89231f4e286c7dd8a5d085a29ba194c84114c90ac637883a484931abc57641db92ae01f454c819990822972052c01314762904272810b185d022e1e48b9a80cf21c4181838108c2208200ac84314c9004e009801507ae019c05287d3257a342c011c3011195005603380a503b6029403380130fa6252c0cc883d1072005412484f1004629742ce87a3113a0ca41a882b08047004c03380a5107a092427887d31296066441c801501160d443438023144e286c64f8a2480470054052801300ce1f4c4a583511072008c8ce817b0c12291c8878a8880470054052801300ce1f4c4a5835110de20f40de93771a160c04220908d07da066441c80230c2a02ac49b86d90bde03cc6838a490b3a202a1a8c89d169e339a045c067002606f4052883d049213c43e9894b033220e400a808b141a38542fb8615099e0ca4343880b0046289c7e58a248047004c0cc84cf1072202c1a88991154a2b04011899a86a3133c59e817b154626341b943298efa0d42158c067002602943e98a0d0b2a21bc42f877d235220b4454842f0b4d092600a80a500ce004c3e9894b1a920664437883d107206f41c18f63194644dc3c384cf0202005c2d389c115a61a4c1b3877d01e6092464989a919be0c24582424987be0662052c067014a4bfc009417b9492443c54b40a58026019c0bd8839014a066208ac70328361e9c6ff40a5802a04540528a23144e28444a38a1a814b04541a48009049228ec55e9319152a029457440f58b6a005c0da843e814b2624033910f15760ac4543860916461c4438783f3014a283c7198471179236dc717842b06d6086407a84ec8563187c1944249907a019c08a8349001213c41248a99147e29a42ce82b10bee46741949310856307a42ce8775283637fc23b8e330fe60cc2124c34909e2019c00981bd001200541248d4714ba443c1588a96867320d40f4870303ce1c9c68f833108e60ed45d3923a8653004c0de886f0072165c3c18cdd1a161a1477442b183d2384c26786151baa0cc47178d491ebd09265198983145904560338015002606f408a8a23144e284c5088a1b0e060e0c3c380391a9209147b18b2305620c343648530822b019c00981bd002a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b3c02a802906e101564188054805f004c013800311f603d45468ab90ee6181404e802f14ae36ac0a4821d962a0f2a0a4c013157236ac4ca91550e862a9a017c0131d8e2cec0178f3506e503d60098a4112ca28e4518865518ca11d44c3940d09ca1efc3de884f105e20cc2d0859f18fe17042358163135a0f3c1648a3d09d228447da8b3b1455000e00980270006023c07a8a3315362d64216837681eb000c0048027011e03d451d8b590dba03fe0098aa11566221c55f40f5804e000c047800902922d6407a86dd159503d60138003011e00240a48b5911a603fc0018027011e00240a48b590dba000c0138149011e00245ac88d301ea045432a85f3043a1d9c0f0940d13421efc56389ac843b1954551859b1f5d045632a831f12e503d64c28ab50dba1c049c980f5153d03fe009834915861d9c38086dd22aa3cd455393eb10ce37fc09b80be8007000c0138a93152a132c5378013153628cc6d9841512f23b3c1e788e30856223403e8a5d085a286c93687751ea1000e00980270292000c55f914f1566016e7458a65008f21041a24003804e000c43580270006052402d80d51d9e011c90d805506e21d9c53c40d5802629f202dc0270006052406a91471d9e13946f9805b00aa4a6202dcdf312de0784767883306160c344a985b9022a016a06ac01314fa000e01381490996000c0158607156a004c38087670c0e261455c8acb046e288436e8ecf03c223cc329942d135900ae009802b1d9e0784023921b00aa0dc43b38ab504ca1054a06846b047e240c36a404780260784767883110660c2c186804712a61d9c13285b88057004c4ca8ac315721d9c380941b026e00ac1918835212e1a7c0c1940d0cf6381c32b836a8057004c3b38309060e0a2c5358025a012295a001c0270006375456540038026009c0a4802b2436035400181e11d9e015441a80ff1be644241a2892f250e16cc0124055905e1c1c02a40ff802631dc41a8e6d0b3a0e941a2400380560354013921b0e7e132c1db80131572455479a8aa70bb2000c9f5903908710356013921b0292132c06a80ff1be6139411b83c881ff0ac4767941b04c2087402ac70500aa03fa06ac01324362ae47e88a2923e2506c62a832d12265014a0380d50e0a37a444b825b054a19d2015c027029220c44198309060e0c2c186802b06b63b3c0f089530b721dec49784e5022b3ab400981151cd90d6e0098a6b005e295a015c01302920d6c6f9802b1fa21dd427283c998ca2882015c013106620c40148047157200ac562435b80260a2c7e882b18eea28842ab8a1c8517004c18388331062011c8aa8ab9154e09b643393eb15fd05260098a41147231940098a410caa181c235884f14761efc3d984e5281a25942ab8a351be624ac51e8137135a13640a4424d90e206f489b8ce282670c0c1c6813283b721c42ad87b115aa212c357863f132506665b48c4516720b443a34047a83620d476781e10ec5009e0138047152a004c363897914662a6c54b876703b505c63a38bd881fb3acc74a8ecf15fa01f435084d117560dac4d6888309d611446e240f58ece3a5447988351d6640e4183830d0e8e25442f240cb8c9617cc37840478026009c363819901fa262455f8abb06b64dc4543860900fa299402385d50de218543578d1314a202dca178a77137221c40de90a704da0fb437c859502e219c458583c71a020a2c18092a70581011e9b88a8715762a848b3879314ee004c55f804700fa299443881bd0196509c6638419078d032e0098989157e18242cd8ebf094e06f44389039049a402c03e8a6503c22d645118c37022e271412b8a5110962134161838301960ec407a424d849a0ac21adc0fd004e06642cb835b0eca426c1e48613009e2bcc28084b3163600e453b43c9804e066407e835b21361d942cb861f009e13fc35f8a7686b7004c55f835b154201f45328a7710e246b40de86af11523fc41d8845e86b7004c2658abf157626242cd85fd03c20d6c385870d07920c6461b80630cea241c23c85bc86b7004c2cd8abf0bfa40e403e8abb1d7e262415887f111361d2a158c59b106a0c341859383047625442ee40fd8d8e009c0cc80fd26e20d6c1588701052a4dc403e8c0b07ae09843048f4b03c23b3c9b88c0b0e0223cc4d6942f148e402453643d7a83600243718b5885632634544860908ea0ac441787070e0a3a443e88ecf0ce90d6e00993710d8e265454692db15861c04158c60918fe07a40f187dd137a19ec02f8889123249ca14ad37102020a54158870126e2078460582611d66166c4de8a8085632a8c4c68a890b3611d40f089871d22197406987dd112e31c214ac0131e6a2a3496d8ac30e021f7207ec027052a03f43b38775056103f60138199052a03f41e480272836302c76781e1046e0ac43808afd1d2a23cc224836b135a235433d942f044a20d4699849d15e63ae450b900914250ac630f8597144a1e3c0278af30a0212cc58d803914f103f60098ac300261c043b389950baa0f24a0d88f3056220d42ce85a10d961abc7848a57285e03f2158c01306120c1c5358a57201229f214ac1990792187c2cb8027052a0d6c3b2909b0ece0ac21e4c19316b246b457983e517ee509a1b8d41b04c10d6e30f85972836302c11b835b0e0209842fe93a7143a21c40de86bf276e13e21adc61f0b2e) (ReplayFast.packedGroup 6 0x165c7b28b43051e20da0ecc5a30d42326c44840db80261ec487c8a57014e2ae434b830706061e144ca8c270fc6209ca178cd70afa009c546860b1cae1b341e6864703d627344a240a780260c0c3c28871207620b43f18b1103b22bbc5354049805e000c02480a701b629da0f8cd771565036e0098abf13121cfc03e884b14ca18fc322864f0ca22acc426803907620ef4543836b017a2a8416d8871037a117c05540bd8c06168c1328627175502d60098aa10d42168c55f8ab3000a191456640a780262afc272806980fa0ca2024c02f0006012403480a70eea091405e80b5142d02f66bb8a20816b400c01c40a78e7e16bc425864500fa3a9c4ab808b014e2852045c84b0ca23a9c3278ecf0892239446a836b079e07a47d380db058e20bc44b942f171a13a405a86a51fbd01a60098049005e3f4451491f126861cac417883126a61c0c383870518aa3bec05e80131452022c03440bd802614d429484730c5e2a343508df3154d022e00983b3163d01a60098163132a11241b588df11ea13ac1e180b500a20ea443282cf04fd012601780030b5e012403484e5017a1dd403e808a817b1cfc01487bf0f7a134422488e511aa285c06d868302c901a60098a7d009300bc39f80030b5e02f403480290092139403e81f1011605963df84d10f7a112447282f1085623541e787b303d2036c12a8967285e085442484e911021a944484049802600a439f91f114ae0c1ca178049000e2ae41e686970f6a14dc29c8891105e1c9a024c01314ae2e344b38163055650bc3418a290e7e01243da8ac5119221042bd40bd80261ec47e88775048a1c5c27287bd12c237cc0858a1d017a2882034c349005e1cfc00185af005201a426884e50f7e1ef403e844911aa239404580db83d20b1c1788255000208aa045c841142901a60098029069247c40458069000e2ae45358697171617646b99009238501a60098a290f621cfc034810b151a352406d80490f6e029479340db8026059419a833102b620cc06d863082cb033c30d8be2821721c43c180390b2e3ba48344069802621c43d887b50a6e14b456287270fea20bc034862f1a92036e3508f268093004c2d78945089210ac38188e50e4e0b14232804901b62a3480d805d06720f3206dc7830b2e2e62045c01323e200a429c808b000e2ae453583cd0d2e309c5c58833061a176406d80f590822b1206dc69702f21e5c441408b8026036c29c863f0b5e1b1c01c8a8d203619a4045892905561e3206dc16502ce0cd2045c4db0cd100be06d80f50116042c0098a41005600ba085c24b1476042c3b980271461042e0098a2b14762594520873f0422212c4268167021628e432c82811d8a10c2085c01314822134425810b1475096e1f68d90811728bc00980db0f0a092c07a8a2b14762904001830304b6022c3b98a310516212a147cb491e562c42145c0130c7e15cc0f7c1ef15ca1afa045c01312ca290439f884b0ae6193c3288871109a0a0414d82a71d8a32cc5168a3f0fea1f2441580750b1e06ec0454281879e2434468830f07e636dc7da88b5044d096e00980db06061e1407a8a2b1476259452087b109ca1ef46bc87f50afa40ec51c85730d2e213c66b86d102c2224a06dc0db142208441408013148228ec42687751096042e4b280030b5e1b1c12f83a502150846009802b1481079e1f98fdd1029036e5178013147628443ba80f514562594520873f0006036c425884d0c7e15cc3278651007228c412d8a350c1a0a2c14d82a71d8a079c65082110e5628b451f8213051e11943fa90fd01c2172a145ccc51219036e0098a3b142203d451589651482000c27287b30f7e1ef406d884f0516001c51c88930d2e36ac6a681610bb2182c59f428b80261fd43d8896514821cfc43880691462029414583bb00ad0a2e662889281b7004c5088a2b12ca290439f85af0c7e21242b98651007210ac51888ab014a036c662884123550a06421812281eb03d45174265814a22546ae41338b2e1e0c5c040f5947643e450887750026290407a8a39024604cc6bb88428267004c2ae8a4081eb004c5088a3b14821cfc00181331096213431f80391a9203d4130c871070606f430d9137155e31b400b425f82ce1c947ce82a70b8503d60098a3102ce2594520864f01ea096e0528bab1aba079c3f585c7121908de17d80168267004c4388a3b14821cfc3d884e50f661fd40348a311a9203d405283a481ff014c0d340f59ec628d2052c6030b462eac6ae90391f620b5421240698b2e1e0c41140558b3a0a02017d205086100ae1d284e4804f234c099825e8007004c0528013004e00ac047800900062afc51d807d01fe40245324003804e00ac0478009000623ec0178b5900aa43e49b888fb052a078403e8c0b00b6195408a8faf137a402452d405ba012298a02ac02b004e000c47d8009011e00bc5ac90f900262b0c3808a8d157226543b481e3063a01a441a402f802629044b28a39146219543b98475130e41c4a06882f147e215c7d085c1109e1efc2358163121a26b40038b3b147900ae009802700562afc8a78ab300b628ea015c013004e000c47d80f5046e00bc015937108ea00a402a8ac315721c0409b87dd106626f41918657281908de06a80550ee629b2017c027000623ec07a802f00aa0a1c32a9071013b0d1403683a480ab)) (q (ReplayFast.packedGroup 6 0x10aa0f4c60d1d9e05fc0da86b7135a1be4268866a82cb21c43fc8823104a163c11b40fd80fa21045334077a136302c03b870111e601f427e909b18160e94045c7010b4620d418680fc80ef16bc51281e9058e0e940b2808a80af036c02b8015147a284406d8e31145601dc51780030c1a09743fc80bf0725044e9b48074817f21c405f4077802a28f40018a35145e28447188a2b0226352451886031b2a01da089ca111c62044c515413b8d263ea2089c871235a458433740f590660c5c81c874709ae13a46cf891708b613da06dc0a7002a1b1c00185af01ea036a085c36b05ba235c9d540f589ca349c84d8fa712c2255c51340db89ca005451e8a3f142240f41f8886309be086c10b9093134e213458c8865072a1eb205fc2a9215a165c27a82a8816346b401c866f20d237343e583010ad5029e009801515861c045148a4121364d0c05880130f262b0c51491f11e0e14dc5208b1f002626540538e33128902c60098ac30e0223cc09b91a310c62194648819100a226c203fc6190f06165c01c810b20d20afc15c882b162206d403f40a7876a390a024c4c714b100be327884a80530fcc59a8866804f220441a4015802a0124013884310a200ba013c0d5002b004c024802f000600a40138abf0f0a0c0c05380b10102095400a40b18026029c55990f914a22afc4c48aa122a20014015884d1a9a0ef44258bb10cb209ca053c013157e03d400acfbb0029009e0148049005e04ec05380030f0a0c0c013808104aa02fc00180810baa43e43c285af1d9e10546d98113060e36ac341921b06d6136434e88630fc64ea467f80b1112e20d4450844d03de1c8a05fc8432405009e87c80a7000616bc0028ae71d9e00ac42683bf017e1054013820b1496036c523420b9b561a0c2b640bf814e001403e802b109a212c76790f915ce1cfc00185af149e2a7c50286830a6a009c1438a8512ae097c7df8ab7105e127428780be8277004c0248029005e029c09d90f914ae2ae40098dab043904ee00990f914ae455466b83ca814f04ec05341ef8ee6210c56f411390864ec205fcea720722d3446484e913624b8444f40a78026000c335878521f207bc52b80a70f621a0ca1780bf0d5e249a05fc013151a1dcc52b8307132a092c39f8aa70c0602fc10985df06ae089c0ee88d111aa406c19884f701121aa477640bf8026295c5b2835480530124017802900262afc050c07d002900a60508007009200bc01480bf0006020412280030056212c31f81130e561c9423288311dde0cc2089c8431a1102fe009800700920f2a026c013060e0092014c0a1009200bc39f80030b5e001405f8ecf0056212c4268167009a1dcc0148113140a0dac06d8941143a07a48fa82c703e615b2089c4151f8e288206dc773109a212c0b38ecf140a0dac21586991de6017406d8725159e0cc206dcc6917620b540f18877041640e443e404d800a213442581671d9e036c3ba8961143a2884026841506d624240898729105e1c147b3411383c61c6419088771069036e002884d1096059c767802901b628740f48fc717f6355a06dc84d1096059c767804d0e562edc39181e3064228844178705082a2ec463490390ba60b5443e404d82ce14d4502842b0d322414592804c817f004c0508005000e0124017873f23e22a9c8aa88630bb2219c05f9343105e1c0c81c8b4d084902fe0098995074a2b143da87eb079a20cc18380be81430124050802e816b1abc7b840a1800619ac2d78039048a0284015884b1d9e00a436380b5109a281423983a50acd02d64ab83a515150286009866b007235248f8801310e219ac0de82611ee22abc52b86930d66259c66b80170762117c53540778cd60982024c0db14ee004c02480db0f0a2afc39f80030606044c559869700ee0284543860b02bd01de0098ab30d2e2afc4c48aa100ee02d2089c01310e22afc07a884d0762331a06dc0db009200bc115811309922cec42083e082271b1c00185af02260844306827d12e229b453d877312ad09f63c28f3b0fea149c7888cff21c222a479585ee822709fc3b98a6d0f0a3b3c268828b109625c453881130c9e09f42d18d5d1756189c4e6428b8f6609f213fc6c70e7e000c2d7802912ae09f453680a514e109f63c2873f14e2044c08c422b81b600bc024813b00061e14181822b0ee609f4040828704aa35da13ec3030f0a1fbc002879b10c2057c0138a8484570c0c3c2813b0e7e000c2d780290456020412a8d772406255c36142558f6213946bc87f50f92383c3ad422b8fde00143cd886102be255c08c8a9e82bf35dc32287b1057904ee181887101ea21341d892688233168c3508d5d169a40e42ec842481eb1e143d884e50fea40ea06dc0d50026012406d8773004e2a3206dc013009243e452b802f0d0650bc18380db0f0a265439f800304aa2ae434b8b8b184e335c2bd87e302322a9c9d48cff0162009c546860b1cae03d409d86470d9e05840af40f5802627fc07a413b88da113c1b584e9117a225c2af813b0e4a078c1ac411997161a5c2d1860119e608ac5a6811916c509560098683285e0c1c4ca80a704aa41a414d87cb26a62b14392883503c6168c44080bb11b6137413e85070f55095600986c70f0a1cfc0f78a8d04562a9c5718f3b19ca1722115d4110149036e024802f01b60352108c7850c32) (ReplayFast.packedGroup 6 0xf1c03a88c1227e2bda186c3ff037a1af41c1930e861722545b084d885e336ac171886310ca1a74556401380261b7a170c01316190b76009943483af004c0eb42db8026130a16ac0130d190b3e00988448593004c34742bf8026141215ec01324590ae600982e08563004c4f842a980262b8a153c01322f50836009820c811b004c04642a5802641ea008c01300210a56009929c851f004c1b1428b80264b6a143c0131e6909fe00993bc84fb004c8e14173802605ca139c01326a508fe00990788477004c946422d80264a1a115c01322a9089e0099192844b004c8d1421f8026343210ec013238d086e0099236842f004c2bd42118026265a105c01307cd07ce0098fd083e3004c7b441ef802626520f5c013158907a6009887283c7004c52b41cb802629020c8c013153506260098ac2830b004c55c415f80262a3209dc013154d04b60098690816b004c3f040a180262afa034c013145100960098a6a802b004c0f88abe8003004c0128001157e005403491591a4e2af4272808b90c6189442540698026000455f8069147501de09d886280af19ac43880b480931a5c0af40278c1e0c0c027838d07ca11ec4088076804b004c0008abf014228ea000c015000229e40008027002a1d9c6058a2f002629f40128db314e9009653a87670e02332c46c807d0d3e336c0244001804a000402b876700fa1c0466580151816009c00185af15fa23cc74a812d1b6623642158063089e1a7c0c18dab11562d4c485891710ce336c1f6818d031206142ea81910116072c0f185ad108208942728d332126114c25684cd0c161b4a0f1c5a90c8a143431941cb94d2290c50a838113a6111c28683a50c8a18ca0c8c003004e1d9c00a8c0b0e02332c03e8afd11e63a540968db311b21a7c0c18dab10ce06340c288350396219c1f688430321072e3228bf4832338f4278418599b6219c0028d730da6191411f8d39074a2a92096c76700fa16bc4ab86c314c5042e32d86970b5218cc6a686d10a1a182c2c140c38ece1c044798afd1472332c06189c7146a353446c80fd80c6060c539891f206d015e0138a3900021d9c00a8c0b004a015c785865b008e28b202bca390ece1c0466588d90d3e36a44318a2d108240f2000c025000616bc00a8027147a3b3c4c68ab5082a36cc02b842b000201f4647400180022202045c8332476315202bc015004e28f402b8ab480ef2fe4116812c80af263403e84151b663b3c53383cf1286210c34b90510c8a07cc448404da0720faa012c013004e00540018a411586013402b808b01fa210c0098767026e1c044798ab91af601dc6d5802481fb004c5618767011620cc84b81370e0223cc55c8a6b1b52123404488bd11be03f452b857b1b6e38bc59c8b8b01af088406b40fd80262b0c3b3870111e604dc55c8da9091a022c2ea824b0b5e0d24053879300ee16b44d58bd880ef16a403b40a780262b0c47984dd16a6135c48b8ac5234635ec0e58c448117004c56187011bfe20d4535830714ae0e04850821307e221048d1405780261d9c09b8ab9154e4b4456280570b460e9202bc701106a3acc1868056809b004c00a8ac30ece009c09b8701148226548f89343000e464c9ac8537079a20cc185830d009a015e0098995154e001420090390e8d009e02b80150006009c04587671816029c06dca83145d029e3b386c70b5e03445178a5912ae131a045c027002a29e2013c0a70ece022c0138057002a000c60583a50ece1c0466588f301b613444d686a716ca219a06dc0d1014628b2068c0bf00670eec01940bf9d8a1d9c38088f315fa26b42e38030814f015c00a8a3d004e000c03e8a67014721c466386bd078d022e02b84e50006022c30680a3109618fc34d40a3804e0c0c02b8015000616bc4c68a3d1582034400a8ac1147a2634001808b0c1a009c18180570b5e349c43886c712ae0d143b293710c7e359405187e310062c641618629014d022e02b84e5002a349c36380030b5e02fc3b3884b18162ca47ce884d054e28143b388f31402022c4ab8aa4817f009c1818057002a000c2d7898d147a2b0455180d10d42176405f40d189ca1b1c4ab8ecf068a21343b29371140a359429587e3163102fe69385a3014f139403e8eb3106a3b3c1a284d1061a193c085407780261c043b3899509ae137449f805d106a425c44081e31652034439340578026005452080270006035400986c704962b0c3b38701026e015c03b8013014e2a341d280130f262b0c380876711e604dc06d8b290e4e406c29b80fd0026265426b84dd127e017405f40db80261e4c56187010ece26540f180fd091a137406d88bd1102017c2398f9d106a37fc2c5852d0e4503f6009942f0dc6295a06dc01303d6078c5618701132a135c26e893f11021f0c41a818500b9029e43882a9215a156a03bc0130d8e092c56187670e0204dc02b8013154e2b0c380876711e604dc12586c700ee19ac053917b151a180c37940bfa12e1f0a053c6190d7e48043fc407780262a9c5b28baa80af004c561899523462b14587886310ca12743498191101a23dc02b8aa715c617b202bc8f309ba2d4c6ae821f0475009e05380db00ae0054001802700fa18f2013cecf2136302c36385af10e201dc07e870111e62bf40f487f9017e1e440b287b11a02212c594884d02aa170c0f18321004e))) (q (q (ReplayFast.packedGroup 6 0x1c05c829f044d02e6005805d000e07b430380010e2a19546328bef058a066c05c85488337195442782ab0aae181c5f787151b66066c0f28aa320120bc20f2c655109e3e646d982ab0c0e11aca06871503ca0b3464f826283cb181c0f242c58c0e19544278c65055611aca068bef000e285495a8a2d0ede1ea46d989c50a6e41742dc85c1105e0cac19e855483db2a5c52e8a1b0f52359a0cdc793138a14dc2dc859d1085017602e8a75001601740cd886b14de03540efca2f0caa213c235940d17de0e447cc8a79108229ec8c487090fca35ec0ef419b94ea28bc03180d50caa091a031c37703210176005819b072210b41628acb12de018c55a8a39030a2a7c9c981e106324fac4208229156e1c2447f8b3d113610ac961805c835340e40f080b7270630dc6ce406380160b14565819b085a0e4418180010f161c5403181a90192155c02482cd146906a656587930896210a031c00b033610b41628acb12de0e441a483ff1082032432a8c650aae213c23582ab146a2a8c55283b1077e07b4356900500c61db40d48d5e858b066c005842d058a210455b8229130a061451c8ab5160621940f087cf11fe0dac8048a4f060e02dc59e8739065319ec1108750858b00043c583290312210416243298c0e0c0c19442cd98ca195442782ab0c0e11aca068bef03c23e6417882630e121f9459c81df967a01340ef89b10b3e243c1668c4e84c7181c5f789c514aa417405b85548337002c0cd826305c60cd4174ca3305d2072a19acacb061201f40c4813b045606446fa88630e8231da171ca5d004a155c52f419b9472066c0c242638016098c17189651466072c51e8a2d147e19543038c650a9203c43dc869d1e160c7e2e38b3885c7092c171807d031207ac11287091b523fcc59c8aef014e085c3b686dd02bd0b8e52e821b004a4dec4b68a6714d25034384804d03921a740ef884f167207b448484d91f321db416892eb1069098e18180010f16002c3e282e30396098c18f42e38f260b8c03e81910c0e0b1a171c79314ba4dec163c44b0749077e6d986ad067101366d982c680170134005800714b2035c0268a750016001c0268a590002210460481df03120b160f58d7b1085077e42186970c8a218c53d903d15ae0b8c955860b2819073e1d28a68809b073c005800700020cc4026884101910136000800b000e073c1988335009a2ad45428481108501360008331108245740268a35207a31a2026c005009a2b1c1aa835b0f52315c6d58f6110f22a92026cdb3000a26348a98a8915462b0451285d91caa23fc0e4877906d60f3c0268183031a21dc47186d30bce077c26982c486b70d543d48a8b154a29cc34c826e86ab289c9688a1c866b00040058007091e1e245b5832d0002002c00381cf000a012c19841e586920792198d22312da299c52f8a1510c6219c2ec8beb23ee1f1467a8a5b14e6045c4d841cf8016001c0e78a3d142228b4420876f147e40f480487092425073e0058007039e089c0c2829f831201a43b78ac7108207ac68a81ec839f00040e78841053e0cb655a8ab70f52288214fc001039e302480488410e2a0a7c77e82f1158e0c846d580b709b224ec4218d77160e32b46bd85330f810c8652a87a914250bc66d98ac114a60b1e47f86ad05e20daa14fcc790c1637643d48a8883cb210c0a8c6970c8a05445c541cf92da299c5318a151b661ea45638a690f8a33d452d8ca7053e290c6d580b703ca13a41e78581039d0a7e533876f0f5229a43e28cf5053e2d74463429f8692077416383a50c8a35cc5c540d790820f8a064c1890456336c0f5400b801628bc00580d50016214453a8841248202e634b8842801700043c583030016072c51c80b9146a00146348049074a40f205cc00b147a28e40e5830300021e2c05c8a2b019228c43b6860b00922b1c05b8dab0112135c24688df122e22f406b8391074a28fc81e8709188a2da435684a10a16313c3d287bb1e2d035e5158a3d039628b427891db07e636dc71787931e5e035a064c355000102e651c81cb12ca0c0c000878b201228b41aa8a310c1601247858ac71b523fcc274806b074a28fa035c0f10d5a0f3a005c30300021e2c0358189001608ac0028cdb10c607ac3f187c516d6209c67a84650afa057c153876d09a9002e0358189030a07bc000832103c60c1c19683f3042e0fec1fc835502be21043b681eb044a1c240bc8c270e9620d4064808909ae002c05c88df122e313c197829f1e2d0cb60c28b8b16720c8e1d281ea8643061480480250642122424788c686430d240c4878b04962dac0f587091b523fcc053876d066a183c0af406b860600043c5832306420cb4000833109220e34308898101d606dc76d806b0c7e32d2198c0010f160cc21acc6770ce601d2198c61106610d563c593c8864301f41908d2b12da299c5318a4314d247dc4318ac71b461ab434f830b067323fc1b543218eae1e2c03e83030642298a191c30300021e2c1919009065b21040028b7906590cd63c5833193ae4bc20a2c3ff07021e2c1fe8d310ec247ec07080cd0e6a05142488980865b2c0c194c04910850c8e03e83230f16299c531876d14b6123c5b591f718d24f2452f432386920c0c3c5807d14ce298c56381ed14d21f145f28321994e0c7e02483a483db2ce466d81ed18890c7683481bd0d7a) (ReplayFast.packedGroup 6 0x46b40de8383282e437c21f8301283e0f6440d8e828223000407fc66b10e21df47b8862b0d66404a079c173004a000407f81e31c5e03cc30a839c81ff1df45c186af00ce2b746e687e7036a044420780fe83533c748f2839c82e7000436382490d5e1df443881a900c605cc5c185d500fa1f3c47f81e1180e3d2c52d836b079e3d0c521942f06161a0c44a89b9178a218c1f6880d284e28543bc84d508ca02ac5cf8e4c83531abc0bbc66b1ee105ce000815903d601f453441598efa146c3e292d9093d050692081e112e2291453d9189060e1a0c3e788ff167a1ce4194836a81b735241c8805d12de036c3d48a8b154a045c867832101e60ffc43881bd07062dbc89b8127087e090c0bb8c4681b705046ad405d94361ea454c40579086015c005805d02e604f4080800101b6072c0c4819102be04ec1438025054e1db42fd8e7f02aa268c7d886ab004a07bc7f9815909d201a471983ce81b7040436380db12ca28cc51e8a2d146a2c24518921f1fe60c642538ebf207222e43b6848d09d2135c12b81cd117a247c1dc81870b0a213426a82a108ce0f441d3417380ba015c005813d000205cc0e58189050e00940cd8c4903d5066e43887890b2e1f140268aab036a1acc180819a82e721c400087890b2e05cc4b28a33147a28b451a8b090bfa487c81c8ff31b3a0a6c0788b0b147e01340da86b30df505ce03e887122fa299c4b68a5f14ba17f40d48a43035e47dc0b2886505fa0c0c2ad838107da05ca0d7c8710f12165c3e2804d0e6e06d43598407254e066e58586fa80bb017451780e500bb175400586c700020e940ab805d147a28b4518903d147e1c243b68749094a060a02ec0010016055c1d2805d0312057c11281eb0e121db43a58213033635247b1821c833721c4357878b060606f430a838d0df24d5c585418390c621947f983f711cd01761d2805d02cb01f45338a150f5229a202ec00b10e2000418181650f622fb40dd805c82cb0c0c000878b001621c48138b0105d6509a0abc8710d5e264c0ab867117d905663e288710f160c0c813804d0fc606d443283ed042e0e04221415790e21abc4c98aab06022c2a02bc84300ad05560c4815f0276089482081ea82871dbc0a0c76d1431015e02b813d81ca28ba094c62b00b64fe2072c85101a9016e3c58d3080af0004005805705f2016c0c4815f054e1db45b4832280b7002c02b866b00020be402d8d49108603944b28a3d146a28c4508811704c228aa072c2f901b70e9406c405b8016015c00082f900b60e9442180d923b628b206cc07d14ce296c52f91f7208229a202ecfbb23ee09a202dc3030cd60e040de8871155e3734221404d8f8a0592005c04d14ea0134005800100b601740aa80d480bb013406a800100163624457805b009a07a43be80db1706166402e8d770f622c7497c405d8d2e1df406c805c81b7001420d40d98efa22bc4c08b831082277c29080171782039406c8d3080bb371c43187e317a9016e02680d501b601360058001009a28e40c28985025201740038a63033e2adc02d8a93027a2b2c378413d952606144c28ad509a227b40379009149d016e0268001001604a402e8007033e2adc4c2818514721cfc6c48a8509a223fc017806f017a293c02d8a9e80df1a0ca17889519b21362017c9ed005e0daa02ec985030a000402e8a9303361bc202ec985030a28e4000877d0e7e22bc6c48981150a43e402e8a4f060e01f45318683285e01bc54f80a50b462d3407b8ef5278a2772037c8af078e2604181877d170621044ef85210b6a005c5e0806f035e1d644028b90825301340c28a3900fa210c531404d8016000402681ef0396050434b81290322181c320806d027a0e440ab88672816085a094c04d02821a5c000800b0efa2e2c43187e3028604a4a11813a825336246a488af0efa2e0c9ca8e47177601d430881b701d64794094414387da22bc181898121f2085c1e3838d086d01be457898100de1df49d4884119fe0a4a0a0c04d0002002c0a081590efa050c0c88da9030609ac09d4183962a502c0f14141809a002c0a08159800e050a0a0c001115e1df44c090f9074a19dc0f181410276308c0a1c843004905065c189df08fa005c0a182331086139c5038024809b002c0008141009a05560cd841a809b210c02640b99532155c552404d828202e400380010016048c4b6819f05c60564026414181720004005877d115e36240cf8155078e210c6bb87b10f021d847418b830b6a391c0a081d682ab000400580b9033e001c0aa8d890efa2854091896d14b636cc3bc804d14d20d2435688ff02a20f3c47181df2446297c86f81c910ce17641098183031a3cdc6c686d283bf1df456e93db0fce044435d840f0bde393402985c50199067e28d89af1d1105566c48d49115e1df42fb8005194e2e0c1e38ed10b6a479442185ef0d82067c0d883af025226bc0758b208173002c0aa800103360c0c3be8049074a210c0ef8a2d1e16502c05c41df980e502c026419b95962d2c47d415586060004005877d115e260487c805d02aa00043be8049074a210c05ccae7009a28b45158a3f1b522bbc07886ad1399013603e8a43009a29a202ec5f7000a3b441c681b701d64794095400b817229d4005805d017229bc00380d50c0e19540ef82bc8173017400380b914c6210419640b980ba)) (q (ReplayFast.packedGroup 6 0x34c07981a900a2002c0b7810101b605fe4c686f1152d036e00080831082036a0b7c0d301e601440058001029721c430d830d014606f435e8d49078e0c7422f87d70602065400b40f380a2015c00580f30223100c08886b7036a21c430a8107214e1be40d3859502de0b22088c6b7036a21c43068a030df224f45c840f381a60144005800101e606240af876d2012020c420821c81e70144072c00b10e218540de877705f6117c67883b11fd23852069c00b10e201441c8805700021e2417c80e503de06240c880d3027608ec35080f30f8a01342ad82f302fe01a43f1876f1e0a35b415188b081e70004069813b0d420be411d81910b3a06240f7822503d6020c034876f167a367c25584a90596202443440e58016000417c805100ae03cc08880e500bb002c0888001155221c41c8805d15aa1ec417988412189017617c8871151e017435087c5186a0bca079c2f901a6022c072c98d152e03cc551408b81a61e2402682f9099621c41c8808b01ca2b543d889bf1aba2a943d48a1c81cb21c417e855b06061afc1e38bed0fc6096c43240d38f1221c4069801d01ca0f1c21492b681cb21c48d681bd08be22a2045c391085a0172028c05101aa0144517807d14b2014602880570016000438a808b12ca072c51e8a2d01ca28cc32580ff146a0444518876d1e8e212c0b2884f02370ee41dd89c4822306d443889fc81ff192c18c8bab1d7e27ac42740e5947a06d4438800105f228c41ee8a350d6e183412e8a030df228ac3408e3113022842045c0510016015c000808b00fa0624072815f07ba0d3c09d40e581fe01f443881b50b2e039411d813b032206240f780390c7e044463d87c5019e156c179861f235a01a43f181a3133604ac1c181e281ff06d443886c705f201f40c4815f07ba04ec15486b71406097437c81e30d0226047188068811706d4438802512da022c07f8a5d0b2e039452f80f38bfa1bc2072c6b70c261bf2045c02514ce06d4438800105f203e435b860d0df218fc079405180ae002c000808b01ca046c02881ca817738c40f1405181aa06240af83dd02760094184863f00a2018c2ce8609164616ec38680cf01761c4c0f140518312057c3b680250d0241a45f68051076207241808871009a1bbc13d821c80a31a045f683091a3e07742d2878b00d20144432886707421f8c112869304ea052c7bb411b81ca022c31f80570016000438a811b12ca28f45168a310eda212c42781650f6228bc1dc83bb147e271443887f91e8e0f747c18a33146a28448348e310cc628ac36c8e6482370394045863f00ae002c08d824682e7299c3b68a5a823701f431f8a6701fe03ce834884f06020ec443881bd24d235142208a1507060fb4278864281cb002c000878905f203cc07281cb0222013406a4111804a0c2408840e580ae002c00082f901e6132c045863f0e2a039451e8a2d146a28cc3508319175646647c383f507ee3afc254811a81cb002c000808b0c7e039442840f38016000402b80f30396009406a82f90322167418481890f12013459e81ea81e7002c045863f00ae03cc51e824700020be45198a2d12ca1e2431f804d147e05943b781db14210596425884f07763fcc29d40f380fa000417c80f301cb1e240268165196a156a045c05701ca022c1ef81730353062409d83dd02bd05ce03e80f994ce297c1ee8a5a8117022c517808b01aa022c072805702e608e400580011f12033c5a384f1065d022e07280570016000438a8871011625940e58a3d145a28c43b68ff301f228cc7a38ad51fe20ee41dd853b138903e63068f890b922db46068b550922147407c8b4723b5022e0728057001600040458189004a0c240d4819116461c240f5804d03931e2c6a480691c623d8c0f141a990e218347c485c916da30345aa84910a3a03e40f5860d16da0624463812903c6443c034408b8016039402b808b02e701f407fc96d14ba3d2c378408b90e200043068f890b922db46068b550922005c28e82c301f201f45338a5b0eda134404540f98f8a1fe43d7828d23f9022e4b68a6723ee29a4384853b0115039607c8a2f01ca03e607c800b00020be43c48057009a280407f830900fa04460c4813b032245ac0f540ff94be47dc6ae40f9801600040698a2f0002002c069805701f201f406a40f980020be4079c02504ce2972069c6130b2e21c475486f5037622a45f682fb1555015e4218056810721c417e83c7198d015e02b800b0106034c5178a2d0002056451f8a350396259400080ff022204045198b0901e20c649f5921f207236742e38e788107015c005808301aa002c02b808310a1034e000877d010f18540d4408381060004079813b02b2009404381910222057c11d8287061207ac0f786c702e601a477a8dff1cfe38cc3888fb1039218fc48a8471035e16f40f180d31c5e36dc27b80f9043213a20e4c9db190211c451b41af870606f44388aaf16e505ce012800102b207ac09d81ef10e21c5412590f9198e078c10b83b125420c2477a93c51a3e0e8429e829d1d9504462cb8871235a00e4359867116162c446a74087800219ac6c488710efa06f47b8862b1b024fe455786b31d0613140ea93b481070444079800102b201f4031896f03c229a48be8a5f0f9e23fc2fe836b04ae020c04387ed061621944318a4307da1a4c03388710efa) (ReplayFast.packedGroup 6 0x73a045c84f0c8a194455a8985017e2aca03fc5630001019e53c897114ee296453a87671d8a0182032c31b0001018e25f91fa80630fdc018405da43e095a02bcd771096192c549404b97de25e2005ca4b0aae2922004cc1712f9001e3558e688007054453140018002064c00080090016001c033887106de022c0de8003226e01fc30d86bd1a9204c463680eb1622005c03a858f0602198c37f80651a89001e000808f0002002c00490f916b228e40e58007145a4024002804a801700040c980630396015c51a8a3d12ca002c363800100120d2402e83e90ede02640588b09146617f43788ebf243e210c81c8a2d1fe613a45da80c30d2646b451884a72016433c46e83cf12a2061c12883b9062e497c1d140c380c628f4005805710c640ac0cd903c81630004438800906920be451880b100dd0266005887100ae018c51a8003013202c634986a102ed02660318a3b000628f4000800b0396015c51a8009069201bc518803900fa18fc4bf406f8c0601ba03ec8710161018e005800116b2064c02ec871060600040049427198e06f46e683330b1e1e2c001861b276e1bfc03291708017015c0058a3d146a28e49588005000200241a4805d00de28c202ec05d147628e43ab82e880bb072c4b280c280b72a7c9b98ab5150a2adc1148cae801700040048057011e026402e80c900022d64004808f0132015c02e805b000a002c21680d91085002e02b800b0002018c03e8a6314d245f408a8b3c80bb2d6402d800500ba06140c88793058d01765ac805b1082017206cc96f0de1017603e82e314c5016e1a481450eae016c06c80aa80b71d5c0a2878b06061f145b587610e6e016c24891fb01c2080c4c0898b05224ff43fc858700b902660008b5900ae023c004800304e24dc41a480ab0132459c2728d27064d02ae002822b02760624037815e81331e4c03e809914ce2a8c54480a51085026600283490106210c0a884811509020e0028a5f2446296c037ca7304dd015e02b800100120dbc12688bb001101763e287f9104d015e0378001011e00241b781092012017402b8099039628e451981230c0e1e2c1818049010502660008009011e4024084805700ba01bc1b78b590dba23ec0418099030a26143788a92813323ec04c81890322028e61387e50895026647d800100120d2403e815081072764181878b021211f42fa8e351b9a15dc25e8569104e2fb40a384ae80df017400140619e1636a446c405d8002023c004836f1841015e04780091316185c5ac8a2c80a31914549400f958226445528a551516045c513400b80fa299a000c00101560174051805701aa29bc9d383ee80030264055805701460174028800b0002020c0cf84cf00021c5403781ef039604ec11d819103c601a40f583070d42003c0af8b230e1e1c4450788590d4603dc7d88061146e13dc2748dad04320fe46c5827705ad003e3508307099600e431f800f18ed01be06e8ae707de28cc54c8a4911fe1344037802e81bb06f426785f70202148c9cf8ea9235a18fc34980e50bfa037451a40e5899e28cc06ec307124a20d204cc0ab00ba028c02b809923de04a406e83ef01ca28ca06ec0dd0bfa056206ec377146502ae09e80ab00a20174051800100ae002c06e80010202036c09d8d5d064a367a06ec77d0282165c07d861f0efe02b4082840b081e0db4054810f06c2037415c8b2082832f5456c83851a46355209ec0ab027904a65d5813a80c7018c51940ab8002002c04580508133002c00080510252015a045c06710e206f41c19137011602641cb408b8efa2c4400b875d272a163c11e84bf104647ec5f680dd12b10176051800100a2002c02e814101160e3c6c48d4902de06cc055416f915e1df4588861b206606e45f68b2100ea07f415a8bbb0dda4fe20acca5f00fa28d20a0c05d0002028c028800b0efa362430d862b0ec23a0c50f91fb168203840d9910280bb014400080a300ae0174005411397da044a01bc0371aba2bbc52f405d80ba04a60ac82ce8157025c6c4877d1a9202ac4a790de8157186c3be8b210282068c460404d809a0b3a051c0010016014405580a300021df45c18b11002e4c4c9908def2752277c995812902971df4413883f19cd04a63ea84931c9902ae3be8b830252025c05541418efa3a0c2d2881682531df45c1801726562c4431585f1136d039603e896d0de22972051c0970efa2e0c055405d85f2028c0b7814a80a3015c02e805101ca044653c8a7107ba29b2072c05100ba015c005800101aa0be406dc971274e034e3788a6e8117002c069800080a3002c1a7805d14f2036c045805d00a2015c005800101aa0394537897114da03ce30486f081cb03944208a6d142e291453d876d1a29039630a803f0c5632a47328109168e210438f88a90db21b6c7ba40db81160174028805700160354000840901a629bc1f7860914d9034e094867d0d022602045c05d145e017453c80010016017404580510722285c3d484c681170be43c48597115a2bcc25b8017011629e406a814114dd022e3e290c880bb014402b800b0002034c0e58a3d01b628d41ee8a3100ba022a06dc00b022203940e540d380a2015c00580d301e606a406d819502ff04040bf81a707ba25d43788a7e834f25f43788a8e832b0004554816f9a9206d4438830d0d7a33f418e40db80ae)))) (q (q (q (ReplayFast.packedGroup 6 0x1745338a5315462a5c33f830f07e631dc381881480bb027403e80030e021d9c6058ccb1d2a23cc02e86c701c2039c00389ad0776070c42780eb1491038652f8a43021e45f452e867f12b501763b38e950e02332c60580030216018402e409d8002000c03e809d024a019400287ef0f3621849078fe1133e038204ec001004e0272073c1591495029e000861904a5027603e8003014e0b64001807b1d8a1d9c4cf87e5074a018455b407d800601f455d8a651542262404e8a9501fe17f42cd81c31fe6095c07880f6813b000c03e809d00022aec55083dd150e039c350837b1bba218c3f191591a0221c433c866320d200e2073c06515421a844c48ab3000a03863228548813b000c03e8aa114ca2aec04e8ff31d7e001c26b892d01ce038207bc3a51579039e1f6819281c3000436385af06f600ac5eb884b109a14941dd8660813b000c5508ab318d20e948ac407d80020dec001809d01c22634551807d152e0c642ab85fd0b362ad45a68ec50386171c12b8bab10ce21943f68693158221c433c849724a901f600080e701ee0004551837b20aa029408c8ac1151201f400240e78002039c07bd09b12ba4dc2073c00106f641541d28ac081c31d9c605809d0ece038202eca9f15962a4c9c9805c81c3034457e87011996018409e409d8692000c533896d14be1c043b38afd19963a54929809d024645f452e85fd00b9027652f896d14c600149118bb11a9a03f44d840038006038453b800301c229e404e800301c229642ea876718163b140a2806102b22912001c09d000617540c480250142039c0c881e30e021b1c18788350b3a0562070c09d0baa03dc36380e1157629944c48a51028a05661f9830f02b2335a070c0f70d8e027400185d501c2263454b819f0de205ba0cfc00100762bea0b7ca6714a60fcc187920f02b33ed45dc815881c303dc57e819f0d8e1d9c6058afd01a205bc070419f80ca1c043b38ccb181603dc04e800314ba043c0ca816f1096213432f890c832b01947f885611fdd05be27280010d5e21c40de83890c2a125c37c410f800200ec7a540f78002019404e8003032e03dc55d8ab314ca29449088a95229e3fcc6d58ac70fca06fc42740f7813a000c0878a67156a294c54b8ec50caa3c2c6d5841508d60c3c07b410f813a000c2ea87010ece267c74a8ccb11e6042c0878061149e3f8418781599fba239a04ec159013a057406a415982de29dc0b78a79013a1b1c3b38afd181605640b78a5883270e9487840c7a136031c9b84177800219e4438837b08c21ec427287f9105105be0ae809c82c30004309825d206222ca0aec00106f609320acc0d1027b00ac070c7670e02332c425884d21260eec502846f06d616c4490409d8006027401280d5031202840c28191110a03841d28224813b04f484d809c827b000c09e8a7914ee1d9c8a38a7714f2302c0a0c7bf14b2018453a413d800202740229370813b000c0858c0b027a2aec5598a95229e181c0b2809c827b000c0858c0b027a2ad454b8c650c0e41c416384e4827b0004068802c821701945338a5d14c6086c532937b1d2a3194563884f1a3a02cca0684d88007042c0018189004a01a406180ba803721c4000860d1daa097400d8dcd080a1ad460691b3141619f40fd91808037000433c837b0c1a3b549228bd700e6006c5058ac91151000e001813d02a6050452c4153804e000209ec00302470494000410b8006042c0c480a10e021d9c01281ef0d8e17547f988f30246078c1878cd71b6e3f7441a82211711048e24c80d482170004001860d0246042c76a813d26e21e740398095028325c453c80d114ed04f6605813d0006048c08585d50282051601880d114a2054c90841418c1a00a4529413d8002000c306812302163b5412e837d027a1d949b8879d0b2e0b4c1008457002e3ffc17a8090827b302c000813d01a2070453b413d8002070453c41238002049452c410b8002000c013c66b1d1d000e2ea800301ce009c085909b1816048c55d8a231c622942091cec5022a2ad4529920f082a3c2c6d4830f1f6a1a741a941159d8a01845108e31149d042e000909b1816299c5218a1514c629944f18dab158e26b432d884f07622cc452c40e7804a06140f1821701ce2192033c56326e1009e00180a700ce042c08a8765004e4dc208ac115156625dc52841159816043e0688ab50d2e483a085c00102164dc404a867310f5042e0008387000602661d28c0b1a4e02645a240f79f6a279a075c15d1aa5039600080ed223e19dc33988c2814f0194533896d1486298c53287010ece105466588f31b5626b432d884f068a34740b0815b074a1a5c08589628007000c0c480a1030a1c043b38137014e030a070c3f110ca037610980d987da0d92053c0251b520d2412580a701aa00041d28b8b07da2eba001c003018502c6322873a811702c404540c38002240473340b18002426c605837b074a139469383450132213455d8ab3157a0eec1dc88f30cb20c7a045ca6700ff285400ac7a9039d000e000807f26e2302c1be8349011e000c04583b10682019c23480b109ca349c04c80148163000404a8485029a37345d74003994e000a047c08f00ce0004605837d012a14941d284e51a4e02644268abb157a0eec1dc88f3063d0266000905515822adc6658060811f00041be8a6520aa) (ReplayFast.packedGroup 6 0x1ec434991431a0a3c240848855082224e47f240278002009c01b8a79007a01ae8f78b3900d500f601b803d014747e43f2806b874a29ea01ec0011742000a01bc001006e00940c4800313f201a405d8037031200f4001806b0146057407f81a8814706440c28607014501ae0008125000200dc00189f900d200940c480bb006e00f40c28697000601fc09d827d01ce168c10f403d800200dc0128189000627e403480bb0002000c01b802500d602e40c4867901fe042c45f815f16b6040409d8287007902e6000818913f201a43b78e3103c606241d2822503d6219406e8c4480d700040c489f900d203ac05d404d800206f41c48615025d00f6336888e806f0004035803d00061c544fc80b901e2013426780c9023604040048031006e03cc32581c315aa3fc42dc83b90a6e27143f580f482370004001803d00d602e4078804d019221c44fc803701e61f8c56a87b105e5032600089f901fe044c06880c8822741dc00040c98002019407880ff020219e41bd834910e22fb45ad80c90a964954349886310ce1f8c1f688230e620d0c0678fef1a2e2a5c0378a7e819300045ad8bed001200c407880ff0cf227e438a9355019227cc089863f109605940ec8aa28227133c92a85510d26140c431862f0c964aa2064c5250f26032431f884f0236212a064c0010cf20dec92a85510a2e15c46e68623012e010c842404d8002000c09e80370fc6044c0dd83d501de1a0479e85d10912032449a804c822700044388bed0286124485c811300ea03241808289059d050e0008bed26aa1cf4103906900ea17442ca80910aa2145c167413d800221c41bd86791bba2fb45ad84910cfa4d542e885510122144439e8dcd067610fc21e81b5046d03c6002879b0fde0fcc430813d01e203fc267936d0bfe2fbc058413d949e25a405840f180020dec6ee820881cf00041bd8ddd26bd02e6000800313f202e40fc80d08173000400189f900d600f405c81430d8e039c09e815501e6305c08081c327d60e942cd8319000e003c0a280f10fda36720aac00110e219ac1d2815517da055c9aa81ff0922350c59390b906020b04141816d0b1e005c3598ecc82db21c433184550de9055e0aa814d17da055c064c0010922122439880c882af0004335873d0ba22c4c04885950a2a1cba0aac0010cd606ec1ea80ef02fa174479e8b92829b00045f68edc828b219457785c701e229520a1c00100d602e400189f9007a01ec16c87e5027a0e94007413d800200ec05cc001000602e4438867902162fb45ad866d24aa1a4c35886b310c6373400b87e305f62b2417282ec82170004438837b00e206ec3388bd7155e373205cc00300d600f407580ff074a042c4b7805b0aae195405c81651545045e000837b258e2e5c5f68b5b0e6a121c34a410b951e2a4c9548c6881ff00041bd8789129103ae000837b1bba2d6c2488673193901ae000806b000627e406880eb007503d61dc836b138a03864f5868a81a3050c5448779144901ae03580d1007a000c070815d003903ce54b84351f9d007600080310baa0e2400e8911148e25a40798a4881c300042ea80e1032e00c420d8911149d038600089f906f603d44d280e11fe103d600080570f6227e4000837b228633a448087f713aa0cfa035c03d0baa01ac36381590006055c45f816f148e03d41d28a5481eb1f94188818280d7034401e800301ea01ac4c68ab5152e483c5298f0b1b52319434e830f15de3ed426c89ed084901ae00080d1000600f407a89f90baa0e947f9816d1e1636a456384e9122225a40358a5481fb213c070c3b101c103d600080eb13f203d407bc7d5000201c41278ce9120225ec651847d0a261cf401086d7169e08ca07ac0012172495c5ad40eb800227e43c488a481630194058407f800227e41bd8ddd16b62fb4039849126aa2fcc3b082cf0a2e05343aa8dcd248900f6032800300fe297c0758a5d063203d456a803d1fe103d652f80eb14ba0c6404ec00114ba297c2fe921f05c6298c4b68a6713f2027450a829b0f522c2c534819b14b626a408b8693148619e492a40eb81d6054c17c80f881d700044fc833080ff25b400180d114ba01fc3258ff115aa16741d882ab01d6043c0ca85370b7103ae000837b25920386480833e80ff000c0008a6713f201fa068c0c10005032604891b8818300041c486111aa10276032800112da24344268a670e2a27e44e287a914290176000912b194d000e02e80d500ba29dc02e8a7900ba000c38087671816332c04e8a5914e2001c46c81c314dd0276000805d0ece1c046658c0b000602740308a71000e23641dd884f0c7e3a3c53a409d80ba296203bc30f0bb620d202ec05d014206243808003027600940f7807703220a1c11d807d906a3c943b3870124a60c5c81c8dd71fe606643ff80f480ef017405081890ece1c04001813b004a23cc03e80770352168c3508bab106a0a8c30e40778006017405081890ece1c04479807d0cd621c41d2822500ee055203ec13b004a001c0c48ff301421c040f78185000a08ac06492d1074a168c6cf88351e4a12a4060405d8002000c03e805d15762994550898914a2088c18783f32322288c1818871024a49a454a90b901fe335c336859516e1017603e800300ba246c02e809d00fa000c38087671816332c74a80d101c1017604e807d0006)) (q (ReplayFast.packedGroup 6 0x59600180e10039043e02c82ce81c3000445790b90efa04fc03a80ef20e901663be813f0a36233c3f440558ca20152020c00106f60da45c385f5080e36d200ec0410102007402c80a589ca29ec5368a771e9a29ba02cc01d008213940408a7b068a016453b80010c7e35ac2328c9c80b329b43b98a76803b029402084e50102000c39f810f048a0164694803d109a0eec1dc801d01c2192c327803114fe2a3c132836a81c302940408041021e091401e84e5109a0ec400180590c7e35240708087800221c41c488cb037a0bec1808aaf087e005c0d086b3024e49540749090803b0104040810f048a00f400180a500b209146a484e5010e015c7b1801c810f18fc07080870d5e13ca070c4e5109a0ee41dd8d29229e460c1168703185e097c7ce81791b5203841b5410f8002000c3c28387014a01042728081109a0ec49d78345021e2384091d14f0ee6460a087c00100060e1c12580a500821394040873f007a21341d883bb0772238403284e5109a34a4425822d04fe453c8c18d6b08e60a02049c0010f0a024c1c3861105ee03b42bf8285265a1b02085c4e5014f21341d88b3100010296000804109ca048a01ec4e51a520d14426816714d229943818f9d0079010608783a50f260204001873f0082029408080a6814b043c04083a500821e4c001873f02ca0294085803110960764538410b8c7e042a052ca5b014a297a0b2c00502c905d67a58a5b14ba15bc5324041821e0104000810f00062cec0ba4123909a0ec4598410f821e000c1d2879301021cfc0918101099e04640b78a8109462a820b7ca7f014a2a3a0b6c7f50f0a0c0c81d87c9104e383c29341238246043c002808100060e943c9873f02cb106c54f80a51509055e00087851ad1038e0008d010fea1e144ef8b8319fe4ea400b80e31b49043e1d2806b010205940ab879302da1674325801d021e296c6428a6482db000c39f8a5d012e29220b2c00100d60e941bd824d02af02040a9c8fb028701440a181458b3a30fc378414388362a4a028c64b00a104ce3498816813f00048a18d05047a027c06f915a812f0c3c0f340918d723c22040c0970f62024408d894d000202042cb811b028602440a98003012e375430f81330f6205145f6877f037203a4338884d076205f479e814682671ec44a680011a0203a40dc87c50f6210340018a9d0ce21acc35886ff103220047068ff6812f000c040811b02a604cc04887831baa025c0ab813fa5ca000204bc0010102187c0018dd50236054c09980910b2e1e0c0ab879519ce3a0c3bf807508ca07fc0b284cf012e18fc9d385b914dd025e00081b901be1bdc04b8305104e2c44773813f02560cdc0be40978136025c3114165953a1acc3588b1109de005a0abc145052a479a0a2c4e5274e29ec0a2884a8267165c3c187f51af2149c099932b1b35054e04080030f06054c0ab804f8002165c30f8ddf0716013c9a685010a9a02d20abc00102a6020493a8d0082a70204001810d8002165c3c1861f0716013c5798e3711de12d40ab80df1835029e08c8a708123000c040811b0286024405382cf02a5029e00085970f06029c6bc810d056e0ad485140a78002186476a8d008123000400180810b2e1e0c30c8f650236050c83587e3014e41a410082ff104e0acc8438c970121029e3c18cff014d055e58890c7002d055658586b314c105164268167001229641dc8a7114de001c2cd8d9d0bb21fb413c841c82870004001811b0102165c3c1861f06fe02b40fa8097036630cc0828d3d02561bdc06f863f096a1dfc2938344827b00045348a1514ca1dd482a4081823604f43738081023604f40018df3250637bc3f1906a8103046c09e86e70102000a09ec001023607a40018783027a050c8a387b1028a4a0c57c8ce725ca4be427091f90fc64e520a2c7830fea2cec2938e21104a208c1828593055a396a0a1c13d023607a40018783097637cc941914715b21ec416f8ed0827b000c3c180011b12158c076837f03ea26ca005c00b149d010e000878306f607d429380fb015a12d402188cc827300043c1837b03ea12ec8848001170620ea08dc00100061d3c01d41118c7e0d12085ce8f000103ce00080ed17be46d2078c96b0001039e000837f1cce060407681ff054a40842e8848923f503768948000819307e400040bb966e1bc205cc00101da399c0c082bb21a5028e08f800080d700041c4801080ab0eec429403d80ca299401bcccb1219000e001803701a9000e01b800314f1009e6028a7a8007000401b802723de000c52c8a45061e464450b8c052311009e01b8a79004e00dc0018055007a000452c897114f60a540b2876f1b42285a01ec00300aa009c01b8a7b0fca309c01e82f914e90156013803700061c543c9806b14b225c453782950b3a213c42583b9077627144988dfb00623fcc09c839b00aa1372035c0030f8a33d401ec001004e00dc0018ba10221009e01b8a79006e01ac01b8a79004e1dbc3b280370006285c5af8000804f02e40138009074a00f43638027006e028c53d92411d7e1f943848b69188a2ce43558a6f1ada175c16884d70f9e487c48b853b0a161e9205cc03d0d8e00dc00185d5074a028c3b6876f14da00043e68a16814700dc9208a7b0e12311459c88f30b2100f601b8a79014601ac0008003074a00dc01391472482) (ReplayFast.packedGroup 6 0xc4a028c0052136302c05880499566298c019808e807b000400a8349005627e4181824b000a00f455a8ab314c6261454f87010ece168c350883510ce3afc792831707ee0fd40b8403d809202c43b28c0a8057000400a802b007a03ac07f86211a921c545cb83a516b6149404e805b009700240028f0b1b52012c34c869d242e01ea025c25910c61954954403d811600ae000801513f200ac55a8ab314c6261454f87671d8a001c46c81c300522a4a015c00113f20054000806504960d240028003008a0de49b888e911d623b44628c0b00520b8c6d48f0b03562f1c0e984d9079e3fcc7628aba805300040c083b10056213200ac0030052014401e804308360052021ca2106ea293a00ac029007a0144001806b0096005478580430e2a36a403b869d074a01fc425807b0f7247cc52a407f903e19540bd8a1a80f7212c07a884e8087000401e80510076034400a8c0b00862ad408a8ab280870144014806b00f500f60008051005227e401d803d26e2302c3788043086a020201ec00100ca00f44fc824b00a200542ea803b26e2302c03f8ab515262acc5758a85149e3f8438088f315fa070c15781c713320fcc0c7822106b901fe000802913f2014401e807b802a01dc02ec69d00b901de12c8cd704fd00f600089f900a20054001836f007a4dc404c403d8c1e00f2028c02900ee01ec048807f00a20004001836f01f90246000909b1816030c8a186f107da02065c58a9280bb0e9402e407b800201dc00a80c3049e34140848ce91202024423e82130aa603442fa849d074a01ec07b918080ef0004014801513f21b749b8808100ed023e05f8ab48103302c378804300ae2a5c54a8a930f7e0182021c0010c22010a03bc00113f2005436e9371011e000472f847d00ee154c6828109042617d424e83a500f7349c02e8af480ef000497a88cc80bb13947858345109a195440f8659077236a44bc807a80530004001802900ba00ec4e1405d8002065c2fb8043a05e3fb42a58094807b00041b7878f012a164c24584571dd6173c31f8c3908d100a600085e3000223ec0848ce91cca15d46094015800201940018a6712da298c014801520fa290c4fc942514ca05cc3808ac7016e106c2c680e5007a36ac52e821b162e1e4c26c80b2802b00040148a6314ce0d2402189f9142a054400a4043869200a45318a6714ca1d9c0a883a5007900a602e937a803b000409281bd0322049c067828e8007000c0148059059e0074001802900b207ac012804303c6085c4c7830f03de05e4070806903222ee45778fb51fba36dc717848d09d2085445e86cb05de1e8441a4043800600a400e80d50efa04fc0708191032604ec1358185161606ba014c01d00520352020c22b10cd00a600e80a1004a000c39f80290322010c0af80410562167403b81e3061e384c04b40778142057c30481ef0e7e057487c813b00d2031408c4041814206440af86090ee60a2c39f80410d8e02040f18159012e1c0c03b4081800221c41bd81af092e18fc336820d0b8242e465d40418322057c0c28da900da010458a81e280db061405081ef027608ac0578bb0808304240204043803a00a40c880a1004a000c040806d0086085c08e8128808706440f780431a1e234c0f5813b018a01a2036c59d0142061430386970c8201b45c587030c3a20d2040c191014207bc04086c7074a09240f58273027608ec1438c77061e0c549f581e3000e234c0f986650bd639e42744081832202840c28da90102078c58a8148810306141a4804304e604e409d822b04d900a6000801d004a000c08d815f01de00a4040812500020284433822b074a07aca0984651fd900a65c58bab030a04ec154801b0052078a077c00107da085c7a780ee81030004092801d004a000c39f81851b5202040f18217061e2bbc04b8e2f17723ed43cc8b8f05dd0206000801d030a000c87c808102762ec41f680efa48a03cc5c3408180020dec008407b86d6171c34540418c2e11f4020401d8006007402c82cf003a0204077800300b201ec0aa817d109a0ec40a38a4520d61f8c829821323b229620a3c001028e495c5f6414780021df49478ce7237e051a0bec07b228d0556000801d010203bc001877d251e016409f807b0f624e8c67391bf021e051c8f7800119ce4e8c3be88650fc63e7c829883f1f9209020a3c77d027e2c2c7418ce716821acc0aa823300ea121c16e410f83d248245de40ef81de0074087800281df0004001801d01021df409f8059115e01d407786770ba212240a381ff1e7a1ba47414147828e033423f8233265a4c7c0d1933082cb00042e885cd0e622c9a03dc003003a0164167801d0102000c0b281791a9201ec425884d0c7e0ec4043801d0102000c10d811704fe36dc6158aee80f705940018081003a01643be87b10e6a11948df818302fa066442783bb022e004c0048211001601ec4f683f31c5e0c3c3cc88b705dd004e00081170efa1cd48df928f02f22e0c41d881306a2391c00982dd0d7608ca0ccc7b10efa1cd48df8183103e212408b827f07e62bbc18791c8832b068c466419380020dec5c193db16a1045e000837b02f235243be811716e62e0c310417d810223ec4b68a5d14d2086c3e787bb02f9060e3be8735027e21c455886b3036a05549e7807482fb019442785610b8105e6000877d2759))) (q (q (ReplayFast.packedGroup 6 0x3400c802503221d3c036815e80330054003800d21f20014001836f0e9e002400d801910ce000487c874f1a9218845cb8b730ff6328c013918d0dae300c1d28110804f00045cb8ca316e646d4000869301be05ac25f851921b604b460140198002000c1b78b7307da49145c3823d003247ea00dc6f101622a4a00cc4bf0aa6000c1b7851908c6126c1d28525027a27ac4fa40158002001c001836f1bba00544578b5a802b001c0068003002a08ac0778866802b000487c836f1bba2dcc65180ed0302399c8da83b111fa08f48c6836922660234426400d800e000c1b780011c6a328c682810907da219c34990dc800f000c1b78015000e499c8f7800d0dce006406e8a5914f229dc5228701061e4a6a00cc001023e499a006c0010006499c1b780190c2a00343c582051e264b9475d8347164208fc0dc813310cd003600080030032499c06a80a300361854125897114f229dc53787670de20034579878f02060e7200dd26707320004579878f03ed00662ea80d50032006c001926706de037200dc86b14de29644b88a7914ee29d4522865510ce503434e82ae8033000c00c9266800f005400d8027005a29c405c93a701aa29e4003876f142d001e0018a791d7e305c01a86c7069229645378a171fe6001c378859b243e022424684e911be22f401c8a6d094e433c80588dd12a2061c1e78251062e0ee43a6884d03a20e9a01cc0010f12165c30f8795074a4b9492080750d262a7201aca79182e3afc52c8a7714de3b147f9800715fa487c1a9402d8fbe0002013c00100360d24001836f0496009c0c4811f11f2279406e819102be04ec15380a126e23afc53985dd0e022932013c001005a009c125801b002a000c1b788f901ba4dc453c8101001200360068a6c805b00044f2801a801b019452c8a7714de1c0459587d11d8a070ca1588d91332171c00681c510ce062c45340278002047c00dc01501aa005400d8027005a29c4018ca750aae29ba016c0e70002000c0c08e67054a082c076836f136600842ac4027800225ec12791430042104469e80348037005406a801500060dbc0168005004e000400d8b6700ce0004605804921ca0602016c01b002a000c1b7802d01ba00c4a0493708063302c53c894d028229da016c0150031006e00a800306de006c29f802d004f009c06e8a790ece29da013c001002a29e48fc80310fca009c53b4031a28e002438087bf14b2018454f8a93272601f2016c0150036000c1b7940901ba00a61d280a4803700045b3802880330214000401580020054012818900060dbc00c81e3042e0dd403489f90142006c092802b050e0afa00dc1ef030a2b1c5c5886704561a6434f80e5055e064200cc0150312000c1b780250032057c00d815d00460f7409d401b80020d2400a818900060dbc012801902be1db40c280ab1a0a450c10983ed188a2e2c1914019800206240f7803b01fe02843808019024a1c748d680390046064409d823b050e1a4c31f83ad00ca20d44ed8d87062e0c5409a4019800206240508701008a426c01d8349030a00640c88885005a2b1c09d822b15fe2ec200cc001008a00ec0618b311cce08ac1e9904d01b2219a00ac001002a006c0288019007604940bf4019800200541a480510036049400c810101962a5c5478a7f0d4201ba00cc051002a00c400081250072032484d81bd10e22ccc349800300aa00f4000812505c221c41b781bd0f620234035854100f610fc20387f900321eba03dc001082e218c3f187af119e4912035c001024a0b843444055975a419a028c00100620054438800306de014401d81bd1a92012c6a2875f0885012e00082fb0602012c58592a3010d0146001836f002a008e000867910e206f489b804b0df619b458590b90045012e358872c8063000402580310036005401d8125284e04041f6886701961a84547404b80020054001836f284e23841f690b90cda16545bf92548063006c00a8051000227e418181770cf221c4001836f006200f43b2804a806300044fc830302ee19e443881c1012a1864292937101f2302c426805500620ec41dc836b24de1f6c1f6886517561f8c44a84231549014600a800113f20c0c0bb867910e2212c426863f0762495402887da809721341d8804a80a31ac46e6401b80020054438800306de006c028803b0c2a06f46a4805b825e041c3bb82fb088a110c85c83ed0c5a3852028c15d0029012e41590350879006e00a800306de006c015c0010c2a06f4a1388e10056069420990b90b2a3f6c70a402b80022a44470401b8002005400d830313f2031c0bb802b007b302c4258ad50ca2297454a80bf152d00ae000801b13f20c0c0bb887102c221341d883a50fb6349c1f688650842456461792aa802b000400a802b0076016c00a802b00a200f438a80050006010c83e8da91e160b647f98ac70aaa074c1b7806b074a012a035c00101da0d0c1038359000205941a083d5029900f600080030076034416c907d007a302c1ba811514a10146000802b002a092c4fc803d8002001401d9371007a2ad45598a4f1fc22a7c542822f026e352c2b2871a807b000403282d9158e0014001803b26e2302c01e8f0b1fe636a426c855511d2074c1bc856d061e0fcc797403d8006488c52f808314b6219c1a68d3880570054015803d00a203fc02dc0050836) (ReplayFast.packedGroup 6 0x132c6ea8a6f002b001c0328ad51fe20aac2ce864b187e000c1c88a4514f200544b180b71bf6017c35384e911e20f02009c0010f2a2cb2008c00701aa00440018005008e001c14a40118002004c00180111d1d005603282ab00060e445378a79148a24342ce80b71bf6258c0b1815b0d4e16fc31a85f909d1004e0028003008e002e003800a802318fc023400d881630ca005c64514e9001e000800b000649440c880070712407c1e2834113c2037c24380cf0faa0324673800505b606f4438843f08be100c3bb81a88017000400383890006407c1e2834113c2037c24380cf229a49443ea80c919ce35240068005001606f4438845f087e100c3bb817e8017006c7f78978800f0004001925107120f14003800b014200446a4800d002606f443888cb08be10fc20187770276009c025401382be0ac400240118002000c9288191072200ec1a490090e9e344409d822b03123afc645886310ce06343f889b080170004001800724a20e241e2800b1a92003400881bd10e2232c22f843f07da100c3bb800900961bc44f4401182860012006c001000649441e288fb020206f4438804d08be041c3bb400b8002000c003925100761d3c688909b108201946058003072213941a28d27109a453c7ce8167006d001e000800324a20e241e2804511c2001c050815f0562210a003c003085a23ec05d80059086000e000800306de001c006800524ce370c0018005001a001c005801324ce035405180110045004e000800324ce004406a836f073e028c6e180a4802300043c29275021a3404027400b801a00148f7800703d21b9c000800b0006499c1b78dc316ee00043c293a919fe037c008820b22d900463c280111056208c17f80e3016900461a585988017000c93383b70dcd0016000800700060dbc0098005037a002c3be813f258e00443fd8b11002a16543ea876b19ce495424381a301be256200ac001037a2f5c03a89cb01d22562008c77d10e200442ca87d510450046000877d0bd1002e0008011001a000c009803b000a04940de88711a9200a41b780190096111422183b121720fb4426859519822192002c013001a000c014800720fa00440218005008600a40058375255d001600280e10006106c1d2808d014d004e003800306de004c000887106061e14a1388e1217216546cc92b71622069492a4013801a0044003817900260054181800306de00ac310802d002e1f8c588886507da007442e4017800e05e4009802b00060dbc00680110c4200b4010802f002e4bb42a18031005e001c0bc80130056000c1b7800d0022188401680170a864bb40198001005e001c0bc80130056000c1b7800d00221884016801509ca005c2a7854306061e146cc802101be00d489f8057004900d6000812b086645b2012d38d0465005e0178303000e1e1441385450a8e0094009942900060dbc010800d002200ac310802d00e60a5c0388179002e00c60d880310067000400a800306de118c24e8a09068a048c82a914e8063000406f8ee70255005e3c28017046a3ef49da83ed21aa334c6018866805f00040038179001a0044009800306de00ac310802d000a00843c290b9005e07c405a88c3025a08049a680cf06ae048411a8ca50826147c1f681a5033a08cc14789e8805f000485c8303104e166404d908d05322ff40db925d00e900b600083030f0a05b468080e9036e4f640958f11277d00ae0068011000e05e400a81570215005610b804080270004006803a80230004006800306de005401d8d49002221c40de861500b50046000800d0076001c008877d027e030402c91110faa0b3c00940118002000c0068015008600a483e8011032e01dc20d805c80230004001836f002100a6034837503c500963fd8589104d00761d889f4802b0004003800d00060dbc0158015032e1e1400e801f820e479400f401d80020114001836f004205e4125801d004a06140f18217014206440af828b0ee62e2c43383a50d261a7c0f585f515de225424e888920910086000823126cd00760008179060601143c28255003a116401084c12752388c2fa40218002037c066805700a500763c28b82802b024c072400d8002001c001836f001a449c00e80150efa04fc96380211a9200a405482e706be06cc0d6895917da01d406f848719cd00a6000877d258e1fec208939500c60d9a010c0010efa4b1c2cb861f015a1dfc0d9810501be04aa00ac003001a001c00a801d017203540108023803200a2010c00106de1e0c30f80fb015a07d405481b3020a0fb409580df096a2e1200ec001000e000c006836f002a449c00e877d027e40640108d49021e2fb421d873301d204c4241862080430dbc07d80a907da1b1200ec001002a000c006836f000e449c06a8a71006203b40c08e671366082c1528021047a083c24a8c9c802b0004006800700060dbc71a824f082234f40848b95013d00360008007001a21c433c80150efa04fc089807517da1dac41192550ff606545884015802a001c001836f001a09343a78023003200040c8874f0516000c1b7824d0276008c2678b730ff6026c87c8d49020219e400e85bd1902033c31f9255236e31d48da4027a7be007200cc101000e1cfc0ba800900661bc45478a7f152a05bc05e8ec5005d00560008125001b001c00a800d01fe045a006c015000e)) (q (ReplayFast.packedGroup 3 0x1c002800f0efa00540068017251e0064537810101750066000877d01e22e0c30a881300f2007c78a80df0ffa4cac0b48bed0295005e000877d25ca03b4869400d80021df41bf8b2d20321f540068b40802b0004008800f0efa4b94002801301e2001c08787b10017002c425400f800a004c001801101e2001c00b801b002a0074420800f24821a840a74015800e29bc325801900290076000861501da3fb401f84910c75006e0008017000a004c001801101e20dfc370817f120238d41d5833e803318240a240178002001400980030022001c0a982d501ad004e0028011000e1d5c06d80070022000c00980050eae) (q (ReplayFast.packedGroup 1 0x143b280d10016003400b928f0032040400480d31085002e008800301e2004c0028765027e001c08787b10016210a002c0010026000c00880f11a92) (ReplayFast.packedGroup 0 0x800701a900060008013000600440788d49000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2397762 : (runProg 6 (evenMask 217) (s2397762,get4 s2397762 0) p2397762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  intro h32 h58 h59 h60 h63 h64 h76 h120 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2397762 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2845,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z4001,Z882,Z882⟩,Z1562,(R u60 Z2229 60)⟩,⟨⟨(R u7 Z294 7),Z3323,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1028 u5 5),Z4103,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1721,Z2368⟩,⟨⟨(R u76 Z503 76),Z3632,(R u76 Z503 76),(R u76 Z503 76)⟩,(R u120 Z1204 120),Z1851,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z691 7),Z3921,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1406,Z2022,Z2677⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2904 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,Z4040,Z913,Z913⟩,Z1620,(R Z2270 u124 124)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3386,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1067 6),Z4125,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1749,(R u63 Z2394 63)⟩,⟨⟨(R u76 Z564 76),Z3697,(R u76 Z564 76),(R u76 Z564 76)⟩,Z1274,(R Z1902 u69 69),Z2560⟩,⟨⟨(R u71 Z729 71),Z3945,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2074 57),Z2713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u125 (R u121 Z3149 121) 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z945,Z4061,Z945,Z945⟩,Z1637,Z2330⟩,⟨⟨(R u1 Z385 1),Z3470,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1105,Z4153,Z1105,Z1105⟩,Z1786,(R Z2432 u127 127)⟩,⟨⟨Z609,Z3818,Z609,Z609⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1940 70),Z2606⟩,⟨⟨Z792,Z3961,Z792,Z792⟩,(R Z1502 u32 32),(R (R Z2143 u58 58) u170 170),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u63 Z3231 63),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z980,Z4081,Z980,Z980⟩,(R u65 Z1679 65),Z2351⟩,⟨⟨(R u76 Z451 76),Z3545,(R u76 Z451 76),(R u76 Z451 76)⟩,(R u71 Z1148 71),Z1826,Z2469⟩,⟨⟨(R u6 Z647 6),Z3905,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1356,(R u7 Z1976 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z849,Z3985,Z849,Z849⟩,Z1528,(R (R Z2191 u59 59) u171 171),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2889 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,Z4005,Z892,Z892⟩,Z1571,(R u60 Z2237 60)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3351,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z4107,Z1037,Z1037⟩,Z1727,Z2374⟩,⟨⟨(R u76 Z510 76),Z3642,(R u76 Z510 76),(R u76 Z510 76)⟩,(R u57 Z1223 57),Z1869,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z700 7),Z3925,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u76 Z1413 76),(R u120 Z2040 120),(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2909 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z923,Z4046,Z923,Z923⟩,Z1624,Z2281⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3413,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),Z4132,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1760,(R u63 Z2399 63)⟩,⟨⟨(R u76 Z575 76),Z3745,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1281,(R u6 Z1912 6),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z739,Z3949,Z739,Z739⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2081 57),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨Z141,Z3178,Z141,Z141⟩,⟨Z950,Z4066,Z950,Z950⟩,(R u1 Z1644 1),Z2334⟩,⟨⟨(R u65 Z399 65),Z3489,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1120 7),Z1798,Z2436⟩,⟨⟨Z616,Z3825,Z616,Z616⟩,Z1322,(R u70 Z1947 70),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u1 Z802 1),Z3965,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1510,(R (R Z2164 u105 105) u122 122),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z4085,Z998,Z998⟩,Z1696,Z2355⟩,⟨⟨(R u76 Z459 76),Z3581,(R u76 Z459 76),(R u76 Z459 76)⟩,(R u71 Z1155 71),Z1832,Z2473⟩,⟨⟨(R u70 Z661 70),Z3909,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1991 71),Z2650⟩,⟨⟨Z860,(R Z3989 u32 32),Z860,Z860⟩,Z1532,(R (R Z2196 u59 59) u171 171),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2895 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z4032,Z897,Z897⟩,(R Z1584 u127 127),(R u76 Z2253 76)⟩,⟨⟨(R u71 Z308 71),Z3373,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z4114,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1736,Z2381⟩,⟨⟨Z519,Z3663,Z519,Z519⟩,(R u57 Z1231 57),Z1879,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z706 7),Z3929,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2048,(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z928,Z4051,Z928,Z928⟩,Z1628,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z368,Z3424,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4138,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1773,Z2410⟩,⟨⟨(R u76 Z579 76),Z3756,(R u76 Z579 76),(R u76 Z579 76)⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1920 6),Z2583⟩,⟨⟨(R u76 Z771 76),(R Z3953 u32 32),(R u76 Z771 76),(R u76 Z771 76)⟩,Z1481,Z2122,Z2753⟩⟩,⟨⟨⟨Z190,(R (R (R Z3182 u61 61) u64 64) u190 190),Z190,Z190⟩,⟨Z959,Z4070,Z959,Z959⟩,(R u1 Z1653 1),Z2339⟩,⟨⟨Z428,Z3500,Z428,Z428⟩,(R u7 Z1127 7),Z1805,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z628 u69 69),Z3895,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1334,Z1952,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u1 Z811 1),Z3969,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1514,(R (R Z2168 u105 105) u122 122),Z2786⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z3310 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,(R Z4092 u32 32),Z1002,Z1002⟩,Z1704,Z2359⟩,⟨⟨Z472,Z3599,Z472,Z472⟩,(R (R Z1187 u32 32) u56 56),Z1837,Z2477⟩,⟨⟨(R u70 Z670 70),(R Z3913 u32 32),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1377,(R u71 Z1999 71),Z2657⟩,⟨⟨Z870,Z3993,Z870,Z870⟩,Z1546,(R (R Z2220 u105 105) u123 123),(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2900 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,Z4036,Z903,Z903⟩,Z1616,Z2260⟩,⟨⟨(R u71 Z312 71),Z3380,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z4118,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1744,(R u63 Z2388 63)⟩,⟨⟨(R u76 Z556 76),Z3689,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1237,Z1889,Z2545⟩,⟨⟨(R u71 Z721 71),Z3939,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1433,Z2059,Z2704⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u125 (R u121 Z3136 121) 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z4055,Z935,Z935⟩,Z1633,(R u125 Z2305 125)⟩,⟨⟨(R u1 Z377 1),Z3443,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4145,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1778,Z2419⟩,⟨⟨Z599,Z3793,Z599,Z599⟩,Z1309,(R u6 Z1925 6),(R Z2590 u113 113)⟩,⟨⟨(R u76 Z778 76),Z3957,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1490,(R (R Z2138 u58 58) u170 170),Z2761⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u125 Z3192 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z976 u148 148),(R Z4077 u32 32),(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1659 1),Z2343⟩,⟨⟨(R Z443 u12 12),Z3519,(R Z443 u12 12),(R Z443 u12 12)⟩,(R u71 Z1139 71),(R Z1822 u164 164),Z2463⟩,⟨⟨(R u6 Z638 6),Z3899,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1967 7),Z2639⟩,⟨⟨(R u65 Z830 65),Z3981,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,Z2181,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3319,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1019,(R Z4096 u32 32),Z1019,Z1019⟩,Z1715,Z2363⟩,⟨⟨Z493,Z3609,Z493,Z493⟩,(R u120 Z1196 120),Z1847,Z2484⟩,⟨⟨(R u70 Z677 70),Z3917,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1396 u12 12) u32 32),(R u71 Z2004 71),(R u60 Z2667 60)⟩,⟨⟨Z875,Z3997,Z875,Z875⟩,(R u63 Z1552 63),Z2224,(R u120 Z2836 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2858 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z884,Z4002,Z884,Z884⟩,Z1563,(R u60 Z2231 60)⟩,⟨⟨(R u7 Z295 7),Z3325,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1031,Z4104,Z1031,Z1031⟩,Z1722,Z2369⟩,⟨⟨(R u76 Z504 76),Z3633,(R u76 Z504 76),(R u76 Z504 76)⟩,(R u120 Z1207 120),Z1852,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z694 7),Z3922,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u76 Z1407 76),(R Z2034 u56 56),(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2906 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z916,Z4041,Z916,Z916⟩,Z1621,Z2276⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3388,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z4126,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1751,Z2395⟩,⟨⟨(R u76 Z566 76),Z3701,(R u76 Z566 76),(R u76 Z566 76)⟩,Z1275,(R Z1903 u69 69),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z730 71),Z3946,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2076 57),Z2719⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 (R u121 Z3150 121) 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z947,Z4063,Z947,Z947⟩,Z1638,Z2331⟩,⟨⟨(R u1 Z386 1),Z3472,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1110,Z4156,Z1110,Z1110⟩,Z1789,(R Z2433 u127 127)⟩,⟨⟨Z610,Z3820,Z610,Z610⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1941 70),Z2607⟩,⟨⟨(R u1 Z795 1),Z3962,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1505 u32 32),Z2154,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z985,Z4082,Z985,Z985⟩,(R (R Z1687 u105 105) u113 113),Z2352⟩,⟨⟨Z453,Z3546,Z453,Z453⟩,(R u71 Z1150 71),Z1828,Z2470⟩,⟨⟨(R u6 Z650 6),Z3906,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1365,(R u7 Z1977 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z854,Z3986,Z854,Z854⟩,Z1529,(R (R Z2193 u59 59) u171 171),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2890 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z4006,Z894,Z894⟩,Z1572,(R u60 Z2240 60)⟩,⟨⟨(R u71 Z301 71),Z3352,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,Z4108,Z1039,Z1039⟩,Z1730,Z2377⟩,⟨⟨Z512,Z3645,Z512,Z512⟩,(R u57 Z1225 57),(R Z1874 u5 5),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z701 7),Z3926,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u76 Z1415 76),Z2042,(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2910 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z924,Z4048,Z924,Z924⟩,Z1625,Z2283⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3415,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),Z4133,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1763,(R u63 Z2401 63)⟩,⟨⟨(R u76 Z576 76),Z3746,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1286,(R u6 Z1914 6),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3950,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,(R u125 Z1458 125),(R u57 Z2083 57),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z951,Z4067,Z951,Z951⟩,(R u1 Z1647 1),Z2335⟩,⟨⟨(R u65 Z405 65),Z3491,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),Z1799,Z2437⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,Z1327,(R u70 Z1949 70),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u1 Z804 1),Z3966,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1511,(R Z2165 u105 105),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z3304 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z999,Z4088,Z999,Z999⟩,Z1698,Z2356⟩,⟨⟨(R u76 Z460 76),Z3582,(R u76 Z460 76),(R u76 Z460 76)⟩,(R u71 Z1156 71),Z1833,Z2474⟩,⟨⟨(R u70 Z664 70),Z3910,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1373 u123 123),(R u71 Z1993 71),Z2651⟩,⟨⟨Z863,(R Z3990 u32 32),Z863,Z863⟩,Z1533,Z2214,(R u63 Z2820 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2896 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z4033,Z898,Z898⟩,(R Z1586 u127 127),Z2254⟩,⟨⟨(R u71 Z309 71),Z3375,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z4115,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1741,Z2382⟩,⟨⟨Z526,Z3666,Z526,Z526⟩,(R u57 Z1232 57),Z1880,Z2511⟩,⟨⟨(R u71 Z714 71),Z3930,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1429,(R u120 Z2049 120),Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z929,Z4052,Z929,Z929⟩,Z1629,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u1 Z370 1),Z3425,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z4140,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1774,Z2412⟩,⟨⟨Z580,Z3757,Z580,Z580⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1921 6),Z2586⟩,⟨⟨(R u76 Z772 76),(R Z3954 u32 32),(R u76 Z772 76),(R u76 Z772 76)⟩,Z1486,Z2124,Z2758⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z972 u148 148),Z4071,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1655 1),Z2340⟩,⟨⟨Z431,Z3501,Z431,Z431⟩,(R u7 Z1129 7),Z1806,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z630 u69 69),Z3896,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1339,Z1958,Z2626⟩,⟨⟨(R Z814 u145 145),Z3970,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1518,(R Z2169 u122 122),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3313 u124 124) u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,(R Z4093 u32 32),Z1003,Z1003⟩,Z1705,Z2360⟩,⟨⟨Z474,Z3602,Z474,Z474⟩,Z1191,Z1839,Z2479⟩,⟨⟨(R u70 Z673 70),(R Z3914 u32 32),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u60 Z1379 60),(R u71 Z2000 71),(R u60 Z2661 60)⟩,⟨⟨Z871,Z3994,Z871,Z871⟩,(R u63 Z1547 63),(R Z2221 u123 123),(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2901 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z4037,Z905,Z905⟩,Z1617,(R u76 Z2262 76)⟩,⟨⟨(R u71 Z313 71),Z3382,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4121,Z1057,Z1057⟩,Z1745,Z2389⟩,⟨⟨(R u76 Z557 76),Z3690,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1269,Z1890,Z2547⟩,⟨⟨(R u71 Z723 71),Z3940,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1434,(R u57 Z2067 57),Z2706⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u125 (R u121 Z3137 121) 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z937,Z4056,Z937,Z937⟩,Z1634,(R u125 Z2318 125)⟩,⟨⟨(R u1 Z379 1),Z3445,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4147,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1780,Z2421⟩,⟨⟨(R Z601 u5 5),Z3810,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1312,(R Z1926 u166 166),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z781,Z3958,Z781,Z781⟩,Z1491,(R (R Z2140 u58 58) u170 170),Z2762⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u125 Z3194 125),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z977 u148 148),Z4078,(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1661 u161 161),Z2345⟩,⟨⟨(R Z447 u12 12),Z3521,(R Z447 u12 12),(R Z447 u12 12)⟩,(R u71 Z1142 71),(R Z1823 u164 164),Z2464⟩,⟨⟨(R u6 Z641 6),Z3900,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1968 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3982,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1523,Z2183,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3320,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1022,(R Z4097 u32 32),Z1022,Z1022⟩,Z1716,Z2365⟩,⟨⟨(R Z495 u12 12),Z3610,(R Z495 u12 12),(R Z495 u12 12)⟩,(R u120 Z1198 120),Z1848,Z2485⟩,⟨⟨(R u70 Z679 70),Z3918,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1402,Z2005,(R Z2670 u56 56)⟩,⟨⟨Z876,Z3998,Z876,Z876⟩,(R u63 Z1553 63),Z2225,(R u120 Z2838 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2887 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z886,Z4003,Z886,Z886⟩,Z1565,Z2234⟩,⟨⟨(R u7 Z296 7),Z3327,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z4105,Z1032,Z1032⟩,Z1724,Z2371⟩,⟨⟨(R u76 Z506 76),Z3635,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1210,Z1860,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z695 7),Z3923,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u76 Z1409 76),(R Z2035 u56 56),(R u120 Z2680 120)⟩⟩,⟨⟨⟨Z35,(R u120 Z2907 120),Z35,Z35⟩,⟨Z919,Z4042,Z919,Z919⟩,Z1622,Z2278⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3390,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z4127,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1752,(R u63 Z2396 63)⟩,⟨⟨(R u76 Z569 76),Z3703,(R u76 Z569 76),(R u76 Z569 76)⟩,Z1277,Z1905,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z732 71),Z3947,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2078 57),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u125 Z3155 125) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z948,(R Z4064 u32 32),Z948,Z948⟩,Z1639,Z2332⟩,⟨⟨(R Z391 u137 137),Z3473,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u7 Z1116 7),Z4160,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1794,(R Z2434 u127 127)⟩,⟨⟨Z612,Z3823,Z612,Z612⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1944 70),Z2610⟩,⟨⟨(R u1 Z798 1),Z3963,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1508,Z2158,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z4083,Z986,Z986⟩,Z1693,Z2353⟩,⟨⟨Z454,Z3550,Z454,Z454⟩,(R u71 Z1152 71),Z1829,Z2471⟩,⟨⟨(R u6 Z651 6),Z3907,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1978 7),Z2647⟩,⟨⟨Z856,Z3987,Z856,Z856⟩,Z1530,(R (R Z2194 u59 59) u171 171),(R u63 Z2817 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2892 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,Z4011,Z895,Z895⟩,(R Z1582 u127 127),Z2250⟩,⟨⟨(R u71 Z302 71),Z3353,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,Z4111,Z1043,Z1043⟩,Z1731,Z2379⟩,⟨⟨Z513,Z3651,Z513,Z513⟩,(R u57 Z1226 57),(R Z1875 u5 5),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z703 7),Z3927,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u76 Z1418 76),(R u120 Z2043 120),Z2689⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2911 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z925,Z4049,Z925,Z925⟩,Z1626,Z2289⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3417,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4134,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1768,Z2404⟩,⟨⟨(R u76 Z577 76),Z3749,(R u76 Z577 76),(R u76 Z577 76)⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1915 6),Z2579⟩,⟨⟨(R u76 Z766 76),Z3951,(R u76 Z766 76),(R u76 Z766 76)⟩,(R u125 Z1469 125),Z2086,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z953,Z4068,Z953,Z953⟩,(R u1 Z1649 1),Z2336⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3495,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1124 7),Z1800,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z619,Z3866,Z619,Z619⟩,Z1328,(R u70 Z1950 70),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u1 Z806 1),Z3967,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1512,(R (R Z2166 u105 105) u122 122),Z2784⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z3305 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1000,(R Z4090 u32 32),Z1000,Z1000⟩,Z1699,Z2357⟩,⟨⟨(R u76 Z463 76),Z3586,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1158,Z1835,Z2475⟩,⟨⟨(R u70 Z667 70),Z3911,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1994 71),(R u60 Z2655 60)⟩,⟨⟨Z866,Z3991,Z866,Z866⟩,Z1534,(R (R Z2217 u105 105) u123 123),(R u63 Z2821 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2898 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z900,Z4034,Z900,Z900⟩,Z1614,(R u76 Z2256 76)⟩,⟨⟨(R u71 Z310 71),Z3376,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1054 u69 69),Z4116,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1742,Z2383⟩,⟨⟨(R u76 Z554 76),Z3668,(R u76 Z554 76),(R u76 Z554 76)⟩,(R u57 Z1234 57),Z1883,Z2541⟩,⟨⟨(R u71 Z717 71),Z3935,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1430,(R u120 Z2051 120),Z2701⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z931,Z4053,Z931,Z931⟩,Z1630,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u1 Z373 1),Z3427,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4141,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1775,Z2413⟩,⟨⟨Z590,Z3769,Z590,Z590⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1923 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z775,Z3955,Z775,Z775⟩,Z1487,Z2126,Z2759⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u125 Z3186 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z973 u148 148),Z4072,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u1 Z1656 1),Z2341⟩,⟨⟨Z440,Z3505,Z440,Z440⟩,(R u7 Z1130 7),(R Z1820 u164 164),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z633,Z3897,Z633,Z633⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1962 7),Z2627⟩,⟨⟨(R u65 Z821 65),Z3975,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,Z2170,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3317,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,(R Z4094 u32 32),Z1004,Z1004⟩,Z1707,Z2361⟩,⟨⟨Z486,Z3603,Z486,Z486⟩,(R u120 Z1193 120),Z1841,Z2482⟩,⟨⟨(R u70 Z674 70),Z3915,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u60 Z1384 60),(R u71 Z2002 71),(R u60 Z2662 60)⟩,⟨⟨Z872,Z3995,Z872,Z872⟩,(R u63 Z1549 63),(R (R Z2222 u105 105) u123 123),(R u120 Z2833 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2902 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,Z4038,Z907,Z907⟩,Z1618,(R u76 Z2264 76)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3384,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1063 6),Z4123,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,(R u63 Z2390 63)⟩,⟨⟨(R u76 Z558 76),Z3694,(R u76 Z558 76),(R u76 Z558 76)⟩,Z1271,(R Z1900 u69 69),Z2548⟩,⟨⟨(R u71 Z726 71),Z3941,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,(R u57 Z2070 57),Z2707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u125 (R u121 Z3138 121) 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z939,Z4057,Z939,Z939⟩,Z1635,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z382 1),Z3446,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1102 70),Z4148,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1783,(R Z2429 u127 127)⟩,⟨⟨(R Z602 u5 5),Z3816,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1316 u89 89),(R u70 Z1935 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u76 Z784 76),Z3959,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1499,(R (R Z2141 u58 58) u170 170),Z2770⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3198,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z4079,Z978,Z978⟩,(R u65 Z1670 65),Z2346⟩,⟨⟨(R u76 Z448 76),Z3522,(R u76 Z448 76),(R u76 Z448 76)⟩,(R u71 Z1144 71),(R Z1824 u164 164),Z2465⟩,⟨⟨(R u6 Z642 6),Z3901,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1973 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z845,Z3983,Z845,Z845⟩,Z1525,Z2185,Z2796⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3321,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1025 u5 5),(R Z4100 u32 32),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1718,Z2366⟩,⟨⟨(R Z496 u12 12),Z3611,(R Z496 u12 12),(R Z496 u12 12)⟩,Z1200,Z1849,Z2486⟩,⟨⟨Z682,Z3919,Z682,Z682⟩,Z1403,Z2011,(R u120 Z2674 120)⟩,⟨⟨Z878,Z3999,Z878,Z878⟩,(R Z1555 u32 32),(R u60 Z2226 60),(R u120 Z2839 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2888 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z889,Z4004,Z889,Z889⟩,Z1566,(R u60 Z2235 60)⟩,⟨⟨(R u7 Z297 7),Z3328,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1035,Z4106,Z1035,Z1035⟩,Z1725,Z2372⟩,⟨⟨(R u76 Z507 76),Z3641,(R u76 Z507 76),(R u76 Z507 76)⟩,(R u57 Z1220 57),Z1866,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z697 7),Z3924,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1412,Z2038,Z2683⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2908 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z921,Z4043,Z921,Z921⟩,Z1623,Z2280⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3412,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z4130,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1754,(R u63 Z2398 63)⟩,⟨⟨(R u76 Z574 76),Z3743,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1280,(R u6 Z1909 6),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z735,Z3948,Z735,Z735⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2080 57),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3158,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z949,Z4065,Z949,Z949⟩,Z1640,Z2333⟩,⟨⟨(R u65 Z396 65),Z3488,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1118 7),Z1795,Z2435⟩,⟨⟨Z613,Z3824,Z613,Z613⟩,(R Z1321 u122 122),(R u70 Z1946 70),Z2613⟩,⟨⟨(R u1 Z800 1),Z3964,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1509,Z2161,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z991,Z4084,Z991,Z991⟩,Z1695,Z2354⟩,⟨⟨Z457,Z3555,Z457,Z457⟩,(R u71 Z1153 71),Z1830,Z2472⟩,⟨⟨(R u6 Z653 6),Z3908,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1988 71),(R u60 Z2649 60)⟩,⟨⟨Z858,Z3988,Z858,Z858⟩,Z1531,(R (R Z2195 u59 59) u171 171),Z2818⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2893 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z4012,Z896,Z896⟩,(R Z1583 u127 127),Z2251⟩,⟨⟨(R u71 Z303 71),Z3372,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,Z4113,Z1048,Z1048⟩,Z1733,Z2380⟩,⟨⟨Z516,Z3661,Z516,Z516⟩,(R u57 Z1229 57),(R Z1876 u5 5),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z704 7),Z3928,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1423 u124 124),(R u120 Z2045 120),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z926,(R Z4050 u32 32),Z926,Z926⟩,Z1627,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3422,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4135,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1769,Z2409⟩,⟨⟨(R u76 Z578 76),Z3754,(R u76 Z578 76),(R u76 Z578 76)⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1918 6),Z2580⟩,⟨⟨Z768,Z3952,Z768,Z768⟩,(R Z1475 u89 89),Z2117,(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z954,Z4069,Z954,Z954⟩,(R u1 Z1650 1),Z2337⟩,⟨⟨Z421,Z3498,Z421,Z421⟩,(R u7 Z1126 7),Z1803,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3868,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1333,(R u70 Z1951 70),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u1 Z808 1),Z3968,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1513,(R (R Z2167 u105 105) u122 122),Z2785⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3306,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,(R Z4091 u32 32),Z1001,Z1001⟩,Z1701,Z2358⟩,⟨⟨Z466,Z3598,Z466,Z466⟩,Z1163,Z1836,Z2476⟩,⟨⟨(R u70 Z668 70),Z3912,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1375,(R u71 Z1997 71),(R u60 Z2656 60)⟩,⟨⟨Z868,Z3992,Z868,Z868⟩,Z1545,(R (R Z2219 u105 105) u123 123),(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2899 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,(R Z4035 u32 32),Z902,Z902⟩,Z1615,(R u76 Z2258 76)⟩,⟨⟨(R u71 Z311 71),Z3378,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1055 u69 69),Z4117,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1743,(R u63 Z2385 63)⟩,⟨⟨(R u76 Z555 76),Z3670,(R u76 Z555 76),(R u76 Z555 76)⟩,(R u57 Z1235 57),Z1884,Z2542⟩,⟨⟨(R u71 Z720 71),Z3936,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1431,(R u120 Z2054 120),Z2703⟩⟩,⟨⟨⟨Z88,(R u60 Z3072 60),Z88,Z88⟩,⟨Z933,Z4054,Z933,Z933⟩,Z1631,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u1 Z376 1),Z3441,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z4142,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1777,Z2415⟩,⟨⟨Z596,Z3773,Z596,Z596⟩,Z1306,(R u6 Z1924 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u76 Z777 76),Z3956,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1488,Z2135,Z2760⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u125 Z3187 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z975 u148 148),Z4075,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1658 1),Z2342⟩,⟨⟨(R Z442 u12 12),Z3517,(R Z442 u12 12),(R Z442 u12 12)⟩,(R Z1132 u151 151),(R Z1821 u164 164),Z2462⟩,⟨⟨(R u6 Z635 6),Z3898,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1965 7),Z2630⟩,⟨⟨(R u65 Z824 65),Z3976,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,Z2175,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3318,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1008,(R Z4095 u32 32),Z1008,Z1008⟩,Z1710,Z2362⟩,⟨⟨Z490,Z3606,Z490,Z490⟩,Z1194,Z1846,Z2483⟩,⟨⟨(R u70 Z676 70),Z3916,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 Z1390 60),(R u71 Z2003 71),Z2663⟩,⟨⟨Z873,Z3996,Z873,Z873⟩,(R u63 Z1550 63),Z2223,(R u120 Z2835 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2903 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z4039,Z911,Z911⟩,Z1619,(R u76 Z2267 76)⟩,⟨⟨Z315,Z3385,Z315,Z315⟩,⟨(R u6 Z1065 6),Z4124,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1748,(R u63 Z2392 63)⟩,⟨⟨(R u76 Z560 76),Z3696,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1272,(R Z1901 u69 69),Z2551⟩,⟨⟨(R u71 Z727 71),Z3942,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1440,(R u57 Z2072 57),Z2712⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u125 (R u121 Z3148 121) 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,Z4058,Z942,Z942⟩,Z1636,Z2329⟩,⟨⟨(R u1 Z383 1),Z3469,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1103 70),Z4151,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1784,(R Z2431 u127 127)⟩,⟨⟨Z607,Z3817,Z607,Z607⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1938 70),Z2594⟩,⟨⟨Z789,Z3960,Z789,Z789⟩,Z1500,(R (R Z2142 u58 58) u170 170),Z2771⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3210 u122 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z979,Z4080,Z979,Z979⟩,(R u65 Z1673 65),Z2348⟩,⟨⟨(R u76 Z450 76),Z3524,(R u76 Z450 76),(R u76 Z450 76)⟩,(R u71 Z1146 71),(R Z1825 u164 164),Z2466⟩,⟨⟨(R u6 Z644 6),Z3902,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1354,(R u7 Z1974 7),(R Z2643 u113 113)⟩,⟨⟨Z847,Z3984,Z847,Z847⟩,Z1526,Z2188,Z2797⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3322,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1027 u5 5),Z4102,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1720,Z2367⟩,⟨⟨(R u76 Z501 76),Z3613,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u120 Z1202 120),Z1850,Z2487⟩,⟨⟨Z686,Z3920,Z686,Z686⟩,(R u76 Z1404 76),Z2016,Z2676⟩,⟨⟨Z880,Z4000,Z880,Z880⟩,Z1561,Z2228,Z2844⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2397762 ok2397762)
