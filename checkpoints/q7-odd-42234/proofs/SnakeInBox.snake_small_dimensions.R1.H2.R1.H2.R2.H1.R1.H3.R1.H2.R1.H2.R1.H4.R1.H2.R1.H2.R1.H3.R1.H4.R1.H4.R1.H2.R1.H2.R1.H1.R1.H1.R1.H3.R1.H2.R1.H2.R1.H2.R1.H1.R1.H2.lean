import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203706269886) (lf 155653) (lf 155653)) (node (lf 30239321546787) (lf 10200743943) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187741) (lf 8389353501)) (node (node (lf 647199) (lf 3408153) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 105563317338136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11806208975238511067168) (lf 1603340847951921188)) (node (node (lf 18143619768341) (lf 3391811) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030833321) (lf 139650862661696) (lf 132503030833321) (lf 132503030833321)) (lf 40136939708425) (lf 130857655943338)) (node (node (lf 4228112407) (lf 3424627) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 14027448519) (lf 132507192107241))) (node (node (node (lf 73733) (lf 141304224555201) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 15033171975) (lf 100617059360931) (lf 100617059360931)) (lf 35738356244535) (lf 69825498701855)) (node (node (lf 401425) (lf 3227941) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 123156577386536) (lf 11879686309) (lf 11879686309)) (lf 141300197728417) (lf 1071984270166769830)) (node (node (lf 7969822186296669536392) (lf 3178833) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 126458870415456) (lf 1482805) (lf 1482805)) (lf 128107132035269) (lf 139104396091565)) (node (node (lf 35736342732825) (lf 3383707) (lf 35736342732825) (lf 35736342732825)) (lf 106115288703145) (lf 62128917192777) (lf 9445818464107209818288))) (node (node (node (lf 1630343) (lf 3260675) (lf 1630343) (lf 1630343)) (node (lf 89464347826474012186542088) (lf 11274616849) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96111964126363120197550110) (lf 1008928926708908190)) (node (node (lf 1220629) (lf 3178801) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 136351522422836) (lf 7449468967) (lf 7449468967)) (lf 13624729795) (lf 7584161865)) (node (node (lf 120409073885339) (lf 3342685) (lf 120409073885339) (lf 120409073885339)) (node (lf 1499191) (lf 138554572243056) (lf 1499191) (lf 1499191)) (lf 129206375243971) (lf 132507192090831)) (node (node (lf 1335331) (lf 11274616837) (lf 1335331) (lf 1335331)) (lf 11584834534455804051498) (lf 8855446076609906933904) (lf 17249018073))) (node (node (node (lf 368669) (lf 3244301) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 15435874321) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551833775) (lf 1153045214564909216)) (node (node (lf 1677910035) (lf 3359035) (lf 1677910035) (lf 1677910035)) (node (lf 35737416622121) (lf 119859250413626) (lf 35737416622121) (lf 35737416622121)) (lf 4899528771) (lf 136905372803241)) (node (node (lf 499741) (lf 3408231) (lf 499741) (lf 499741)) (lf 104465886920854) (lf 14027432139) (lf 8855513644349823500462)) (node (node (lf 2751766563) (lf 15435874309) (lf 2751766563) (lf 2751766563)) (lf 35738222026797) (lf 136354006106264) (lf 140754468831420)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304359002305) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 12080021511) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021037) (lf 8389402701)) (node (node (lf 1433745) (lf 3522841) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 126454038577176) (lf 3020251173) (lf 3020251173)) (lf 141300197744829) (lf 1892455)) (node (node (lf 10330320810210796666888) (lf 3211591) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8855234388183685070992) (lf 15705112648) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 99135754491495030974873608) (lf 7584194605)) (node (node (lf 10805829783) (lf 3252619) (lf 10805829783) (lf 10805829783)) (lf 66524816023577) (lf 14966972619) (lf 132507192074449))) (node (node (node (lf 1122437) (lf 141303419248833) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 1916935) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356211759) (lf 69825364451359)) (node (node (lf 1450129) (lf 3227943) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 136350717116456) (lf 15906218149) (lf 15906218149)) (lf 9445602264933595545776) (lf 1908841)) (node (node (lf 32437539397651) (lf 3391829) (lf 32437539397651) (lf 32437539397651)) (node (lf 29140480991253) (lf 138553498501216) (lf 29140480991253) (lf 29140480991253)) (lf 8560262142083443769540) (lf 1135039063399170220)) (node (node (lf 87046201075363972919820304) (lf 3506559) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 136901614280873) (lf 123709085573325) (lf 24831082546))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168335525) (lf 12214255633) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405471) (lf 1843297)) (node (node (lf 3556941843) (lf 3375413) (lf 3556941843) (lf 3556941843)) (node (lf 11879702695) (lf 105565330604086) (lf 11879702695) (lf 11879702695)) (lf 4899512387) (lf 7047028777)) (node (node (lf 120409073868947) (lf 3408225) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307680295) (lf 139654889193596) (lf 34638307680295) (lf 34638307680295)) (lf 129207314800843) (lf 132507192058031)) (node (node (lf 2886000675) (lf 12214255621) (lf 2886000675) (lf 2886000675)) (lf 11584834533905444192282) (lf 188022797156374) (lf 16711884985))) (node (node (node (lf 1417361) (lf 3162383) (lf 1417361) (lf 1417361)) (node (lf 1342097980676988962) (lf 16107044881) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9371810785588751548574) (lf 843875)) (node (node (lf 2080563219) (lf 3178813) (lf 2080563219) (lf 2080563219)) (node (lf 62125695672361) (lf 131953878499386) (lf 62125695672361) (lf 62125695672361)) (lf 6912811079) (lf 1117024664621465768)) (node (node (lf 10805813397) (lf 3539303) (lf 10805813397) (lf 10805813397)) (lf 31339772813337) (lf 15906513101) (lf 62129856946281)) (node (node (lf 3557105701) (lf 16107044869) (lf 3557105701) (lf 3557105701)) (lf 68723570860085) (lf 14899962058) (lf 210015244632126)))) (node (node (node (node (lf 1204359) (lf 141304358904033) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 12482723847) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139101174472885) (lf 12839492374438240419868)) (node (node (lf 1695879) (lf 3277083) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 138548666662936) (lf 7315267629) (lf 7315267629)) (lf 106115691323553) (lf 13208337187768711561254)) (node (node (lf 10330428900450345582600) (lf 3408201) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959857203) (lf 139651399532616) (lf 3959857203) (lf 3959857203)) (lf 119310502125765) (lf 8389500973)) (node (node (lf 12819095707) (lf 3375485) (lf 12819095707) (lf 12819095707)) (lf 101717107974297) (lf 16040845519) (lf 132507057856689))) (node (node (node (lf 1105927) (lf 9482770506746634698944) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 16643981319) (lf 1384489) (lf 1384489)) (lf 69823350956063) (lf 123710025195727)) (node (node (lf 1812111379) (lf 3457321) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 102266661453876) (lf 3288719403) (lf 3288719403)) (lf 9445602263833815416992) (lf 7047274537)) (node (node (lf 50031738707987) (lf 3539285) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782372) (lf 136354877866086) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8560262142083443769480) (lf 62129856897071)) (node (node (lf 123708011454623) (lf 1089543) (lf 123708011454623) (lf 123708011454623)) (lf 136902151184537) (lf 132506252353743) (lf 16913465524))) (node (node (node (lf 7379382255801213173892) (lf 3547567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 12885426193) (lf 128105521160359) (lf 128105521160359)) (lf 140200686117047) (lf 123710025179345)) (node (node (lf 86321931657363) (lf 3506485) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 126456051843126) (lf 12819226795) (lf 12819226795)) (lf 5167980613) (lf 66527500509225)) (node (node (lf 1286173) (lf 3514795) (lf 1286173) (lf 1286173)) (lf 11437233557518980268054) (lf 1679437) (lf 131407411994831)) (node (node (lf 6644129827) (lf 12885426181) (lf 6644129827) (lf 6644129827)) (lf 105015911211163) (lf 188022797156374) (lf 136904835801273))) (node (node (node (lf 1417373) (lf 3293455) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 16912449553) (lf 102815948431523) (lf 102815948431523)) (lf 1581121) (lf 6913024035)) (node (node (lf 87421443301523) (lf 3350935) (lf 87421443301523) (lf 87421443301523)) (node (lf 91882494582086001678942224) (lf 109964048269376) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 113812943986883) (lf 131407546245323)) (node (node (lf 1302559) (lf 3342703) (lf 1302559) (lf 1302559)) (lf 66524816023607) (lf 5436465223) (lf 62129856913457)) (node (node (lf 99517145063587) (lf 16912449541) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311925) (lf 14698496154) (lf 141304358887615)))) (node (node (node (node (lf 1597587) (lf 141304224751841) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 13422362631) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401697948) (lf 6510338127)) (node (node (lf 927837191354318982) (lf 3293473) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 102265856147496) (lf 11879686315) (lf 11879686315)) (lf 106115557171361) (lf 128108608413863)) (node (node (lf 101715631349897) (lf 3539273) (lf 101715631349897) (lf 101715631349897)) (node (lf 3691405347) (lf 131956025983066) (lf 3691405347) (lf 3691405347)) (lf 128107132035271) (lf 132507057873069)) (node (node (lf 14966841503) (lf 3473789) (lf 14966841503) (lf 14966841503)) (lf 136902151184567) (lf 62127843434569) (lf 141303419117745))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 57728186064937) (lf 17046683655) (lf 57728186064937) (lf 57728186064937)) (lf 69823216705583) (lf 140202833862815)) (node (node (lf 10134659219) (lf 3244331) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 123157382692916) (lf 3154468903) (lf 3154468903)) (lf 6644359235) (lf 66527500755017)) (node (node (lf 102815008792731) (lf 3473751) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608667668) (lf 16644915320) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 113813212455107) (lf 69826438291503)) (node (node (lf 123708011454617) (lf 1089553) (lf 123708011454617) (lf 123708011454617)) (lf 9150449853405299277976) (lf 132506252353737) (lf 991288))) (node (node (node (lf 630801) (lf 3227913) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 14630469649) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 105015911309471) (lf 123709622460577)) (node (node (lf 702645114753925252) (lf 3424567) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16040583343) (lf 138550679928886) (lf 16040583343) (lf 16040583343)) (lf 109964384813188) (lf 136904835915977)) (node (node (lf 4093911069) (lf 3457381) (lf 4093911069) (lf 4093911069)) (lf 104465954168998) (lf 7315529805) (lf 140203773452495)) (node (node (lf 11476983971) (lf 14630469637) (lf 11476983971) (lf 11476983971)) (lf 103366643761306) (lf 136903761928345) (lf 208915598770236))) (node (node (node (lf 253969) (lf 3211543) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 92369177608216) (lf 129204361715875) (lf 129204361715875)) (lf 96716463925156082222497824) (lf 7315726373)) (node (node (lf 711652314142883974) (lf 3473729) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783081) (lf 15705047104) (lf 106114751783081) (lf 106114751783081)) (lf 927851487757353094) (lf 130857723322570)) (node (node (lf 6375612447) (lf 3457393) (lf 6375612447) (lf 6375612447)) (lf 35737953542185) (lf 6375989319) (lf 111225344864161882050265136)) (node (node (lf 810740302977712260) (lf 139271) (lf 810740302977712260) (lf 810740302977712260)) (lf 95509714830349899919622172) (lf 745549) (lf 140754603065534))))) (node (node (node (node (node (lf 286739) (lf 141304359002361) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 10201653272) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472891) (lf 794701)) (node (node (lf 647215) (lf 3424537) (lf 647215) (lf 647215)) (node (lf 1053944579064422562) (lf 109961363914776) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11806208974138999439392) (lf 1603338648525766692)) (node (node (lf 13745439023113) (lf 3424579) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607917) (lf 119860189937736) (lf 132504104607917) (lf 132504104607917)) (lf 57729796874309) (lf 1941613)) (node (node (lf 6375596055) (lf 3473779) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 14966989007) (lf 141303419363565))) (node (node (node (lf 172037) (lf 141303956250849) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 15033491552) (lf 127005338427555) (lf 127005338427555)) (lf 35738356244527) (lf 6376087631)) (node (node (lf 663569) (lf 3309861) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 126455112319016) (lf 12685025453) (lf 12685025453)) (lf 106115288670369) (lf 127558852591782)) (node (node (lf 7969822190145161576584) (lf 3211601) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638579237) (lf 15705309280) (lf 31339638579237) (lf 31339638579237)) (lf 128107668906181) (lf 1135039063399416012)) (node (node (lf 53330676293657) (lf 3408255) (lf 53330676293657) (lf 53330676293657)) (lf 106115288703129) (lf 101553310987325458780586000) (lf 9445818464106941382832))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 11275477032) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96114251527134608856825886) (lf 1144037465621479582)) (node (node (lf 29138736029715) (lf 3211569) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 138550545711156) (lf 7449600047) (lf 7449600047)) (lf 111063963566275) (lf 7584161833)) (node (node (lf 102815008776339) (lf 3318163) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772796951) (lf 139654083887216) (lf 31339772796951) (lf 31339772796951)) (lf 129207314784459) (lf 132507192090799)) (node (node (lf 2617548835) (lf 11275378728) (lf 2617548835) (lf 2617548835)) (lf 11584834534455804051482) (lf 565269) (lf 17249018041))) (node (node (node (lf 630829) (lf 3260685) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 15436226662) (lf 1400875) (lf 1400875)) (lf 140200551833759) (lf 1153045214564843680)) (node (node (lf 30238650343447) (lf 3391803) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695688745) (lf 123157785346106) (lf 62125695688745) (lf 62125695688745)) (lf 56629748359235) (lf 132506789159081)) (node (node (lf 10805813403) (lf 3424615) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 13758980293) (lf 9372026984762365821102)) (node (node (lf 3557072931) (lf 15436128358) (lf 3557072931) (lf 3557072931)) (lf 68723839311931) (lf 1794139) (lf 2089087)))) (node (node (node (node (lf 1204357) (lf 141304358969585) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 12080701492) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021021) (lf 8389402653)) (node (node (lf 1695889) (lf 3162395) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 15704719384) (lf 7315234859) (lf 7315234859)) (lf 106115691389105) (lf 61029808365639)) (node (node (lf 10330428900450345598996) (lf 3227975) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8855301943827497320592) (lf 131954818023496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12101532526851584983048) (lf 68727060930637)) (node (node (lf 12819112095) (lf 3449251) (lf 12819112095) (lf 12819112095)) (lf 66524279021593) (lf 16040714443) (lf 141303419363537))) (node (node (node (lf 1220741) (lf 9482770506747171700960) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 1917063) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356211743) (lf 8523604047)) (node (node (lf 1712273) (lf 3309863) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 138549740404776) (lf 15906349229) (lf 15906349229)) (lf 9445602264933595545760) (lf 7584161895)) (node (node (lf 50031738724379) (lf 3424597) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538930286629) (lf 139653010145376) (lf 33538930286629) (lf 33538930286629)) (lf 7969930299079227113608) (lf 1957999)) (node (node (lf 88521357631641) (lf 3539327) (lf 88521357631641) (lf 88521357631641)) (lf 136901614280857) (lf 132505178595533) (lf 2072825))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222823) (lf 12215001142) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117051) (lf 6510338129)) (node (node (lf 29139004497941) (lf 3391797) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 109963377180726) (lf 12819243183) (lf 12819243183)) (lf 5167947843) (lf 66528037642313)) (node (node (lf 837756402579759250) (lf 3440993) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307581975) (lf 129207314768067) (lf 140203907735759)) (node (node (lf 3422871587) (lf 12214902838) (lf 3422871587) (lf 3422871587)) (lf 105016045559979) (lf 22952001558) (lf 141303956185305))) (node (node (node (lf 1679505) (lf 3211535) (lf 1679505) (lf 1679505)) (node (lf 1342104577880981547) (lf 16107315312) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 9371810785588751483038) (lf 811075)) (node (node (lf 3691175955) (lf 3277117) (lf 3691175955) (lf 3691175955)) (node (lf 62126769446957) (lf 136351925076026) (lf 62126769446957) (lf 62126769446957)) (lf 6912794691) (lf 1080992019110232232)) (node (node (lf 12684894365) (lf 3342701) (lf 12684894365) (lf 12684894365)) (lf 66524279136309) (lf 15906480325) (lf 62129856946257)) (node (node (lf 3557138469) (lf 16107217008) (lf 3557138469) (lf 3557138469)) (lf 68723570860077) (lf 122060489179290) (lf 210015244501054)))) (node (node (node (node (lf 1335431) (lf 141304358904001) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 12483354682) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139101174472877) (lf 1826911)) (node (node (lf 1433759) (lf 3178785) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 139648178307096) (lf 4094009381) (lf 4094009381)) (lf 141300197744817) (lf 13208364209916567142438)) (node (node (lf 88520954929301) (lf 3424585) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187619) (lf 123159932829786) (lf 3557187619) (lf 3557187619)) (lf 128106595147973) (lf 13429788193594314162220)) (node (node (lf 14966579355) (lf 3391869) (lf 14966579355) (lf 14966579355)) (lf 136901614297269) (lf 8781650092566125297862) (lf 141303419347153))) (node (node (node (lf 73735) (lf 9482770504547611443392) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 16644104312) (lf 26940786663461) (lf 26940786663461)) (lf 34638576148527) (lf 140202833862875)) (node (node (lf 1812127763) (lf 3522857) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 105565196386356) (lf 3288719399) (lf 3288719399)) (lf 1597507) (lf 66528037642343)) (node (node (lf 10404224882845128286226) (lf 3359063) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782356) (lf 138553901154406) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8560262142083443753096) (lf 69826572574799)) (node (node (lf 106113677893785) (lf 1106053) (lf 106113677893785) (lf 106113677893785)) (lf 136901614182553) (lf 123709085556937) (lf 2039929))) (node (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222793) (lf 12886089792) (lf 101716705222793) (lf 101716705222793)) (lf 140200686117039) (lf 141302345490641)) (node (node (lf 99516071190675) (lf 3522869) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 15704965174) (lf 16040452267) (lf 16040452267)) (lf 598085) (lf 136905372803303)) (node (node (lf 2214830107) (lf 3375461) (lf 2214830107) (lf 2214830107)) (lf 11437260579666835849238) (lf 7315497035) (lf 131407411994799)) (node (node (lf 87650737709102135901454371) (lf 12885991488) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 104466222637226) (lf 136904298930377) (lf 1153058409375531192))) (node (node (node (lf 1679517) (lf 3326223) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 16912621692) (lf 129204227498147) (lf 129204227498147)) (lf 35738356260913) (lf 7047241797)) (node (node (lf 100615582834835) (lf 3375425) (lf 100615582834835) (lf 100615582834835)) (node (lf 91882494649641645491191824) (lf 119859653066816) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127007083520195) (lf 131407546245291)) (node (node (lf 2214846491) (lf 3375473) (lf 2214846491) (lf 2214846491)) (lf 31339772715033) (lf 6376005711) (lf 62129722499121)) (node (node (lf 99517413531813) (lf 16912523388) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311917) (lf 122060489179290) (lf 141304358756543)))) (node (node (node (node (lf 1597603) (lf 141304224751809) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 13422878792) (lf 100617059377319) (lf 100617059377319)) (lf 9298010295745849426076) (lf 8523620447)) (node (node (lf 1187857) (lf 3522851) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 105564391079976) (lf 11611234469) (lf 11611234469)) (lf 141300197728441) (lf 131407143297191)) (node (node (lf 6789122479188201341064) (lf 3162443) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405331) (lf 136354072559706) (lf 3691405331) (lf 3691405331)) (lf 114912455614601) (lf 139104127639757)) (node (node (lf 1318945) (lf 3506557) (lf 1318945) (lf 1318945)) (lf 101717107875993) (lf 62128917192783) (lf 9445818464107210014928))) (node (node (node (lf 1122439) (lf 3195139) (lf 1122439) (lf 1122439)) (node (lf 89462576903014139050622984) (lf 17046757502) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216705567) (lf 140202699612367)) (node (node (lf 10403094675) (lf 3260715) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 126455917625396) (lf 4228243499) (lf 4228243499)) (lf 11880144576919061954627) (lf 66527500754985)) (node (node (lf 120407194837147) (lf 3490135) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996881045) (lf 16913350780) (lf 103915996881045) (lf 103915996881045)) (lf 120410416455883) (lf 13503521126143398363182)) (node (node (lf 7084274890716363292816) (lf 1187973) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1531963) (lf 8265082710607389065360) (lf 8121024568))) (node (node (node (lf 237573) (lf 3293449) (lf 237573) (lf 237573)) (node (lf 8560081976655523119240) (lf 14630920282) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866551) (lf 141302345375905)) (node (node (lf 810733704834072708) (lf 3473719) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8781505959783715651750) (lf 139650191573046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 112163408068740) (lf 136904835915945)) (node (node (lf 270365) (lf 3506533) (lf 270365) (lf 270365)) (lf 104465954168982) (lf 630853) (lf 140203773452463)) (node (node (lf 93469629776035) (lf 14630821978) (lf 93469629776035) (lf 93469629776035)) (lf 104466155389082) (lf 136354476007624) (lf 17249050861))) (node (node (node (lf 385041) (lf 3227927) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 98966247473176) (lf 129205167055019) (lf 129205167055019)) (lf 11806208975238779568176) (lf 7046996005)) (node (node (lf 819742003801809030) (lf 3522881) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 132503030849705) (lf 131954281152576) (lf 132503030849705) (lf 132503030849705)) (lf 1035941177349128326) (lf 130857723322538)) (node (node (lf 2080595991) (lf 3482023) (lf 2080595991) (lf 2080595991)) (lf 35737953542169) (lf 7449731143) (lf 13577312605488510795824)) (node (node (lf 810742502000967812) (lf 1187847) (lf 810742502000967812) (lf 810742502000967812)) (lf 95509714816837451367415836) (lf 1024091) (lf 140754602934462))))) (node (node (node (node (node (lf 548883) (lf 141304359002353) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 11274616839) (lf 30239724216359) (lf 30239724216359)) (lf 103916399665325) (lf 1024097)) (node (node (lf 9961593105864873607174) (lf 3473689) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 119856968712216) (lf 1417261) (lf 1417261)) (lf 106115691421873) (lf 1603340847549022244)) (node (node (lf 31337759301653) (lf 3490115) (lf 31337759301653) (lf 31337759301653)) (node (lf 132504104607913) (lf 123158724870216) (lf 132504104607913) (lf 132504104607913)) (lf 12101532530700077023300) (lf 8389533805)) (node (node (lf 6375858207) (lf 3506547) (lf 6375858207) (lf 6375858207)) (lf 35737953443865) (lf 16040730831) (lf 132507192107217))) (node (node (node (lf 303109) (lf 141303956250817) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 15435874311) (lf 127005875298467) (lf 127005875298467)) (lf 35738356244511) (lf 8523604059)) (node (node (lf 1187977) (lf 3162407) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 15704850472) (lf 15906250925) (lf 15906250925)) (lf 141300197630113) (lf 1071984270166769830)) (node (node (lf 7969822190145161560200) (lf 3342673) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834789) (lf 131956428636256) (lf 33538661834789) (lf 33538661834789)) (lf 128106595131529) (lf 1135039063399415980)) (node (node (lf 87045020344130017658339344) (lf 3441023) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136902151184565) (lf 101553901350691461298487312) (lf 9445818463007429755056))) (node (node (node (lf 40134926082057) (lf 3293443) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 12080021521) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691405495) (lf 1144037465621381278)) (node (node (lf 1677893651) (lf 3244337) (lf 1677893651) (lf 1677893651)) (node (lf 91277957943850287122169894) (lf 139650057355316) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1613893) (lf 8121032777)) (node (node (lf 120407194820755) (lf 3342687) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638441930775) (lf 138555109113976) (lf 34638441930775) (lf 34638441930775)) (lf 120410416439491) (lf 140203907735783)) (node (node (lf 2885984291) (lf 12080021509) (lf 2885984291) (lf 2885984291)) (lf 11584834534455803985946) (lf 22817570836) (lf 16712016089))) (node (node (node (lf 9887797121271134814212) (lf 3293453) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 32438747504683) (lf 1916945) (lf 32438747504683) (lf 32438747504683)) (lf 7084410014100092207262) (lf 9445746397715736690848)) (node (node (lf 2080579607) (lf 3440955) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446959) (lf 126456320278586) (lf 62126769446959) (lf 62126769446959)) (lf 5302198343) (lf 136904835670185)) (node (node (lf 10537361557) (lf 3457383) (lf 10537361557) (lf 10537361557)) (lf 35737953558581) (lf 15906480331) (lf 9372026984762097385646)) (node (node (lf 29140078370853) (lf 1916933) (lf 29140078370853) (lf 29140078370853)) (lf 33539064504365) (lf 6376087579) (lf 69826438225983)))) (node (node (node (node (lf 1335429) (lf 141304358969569) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 12214255623) (lf 56628540203047) (lf 56628540203047)) (lf 106115557138605) (lf 1024077)) (node (node (lf 1302663) (lf 3195163) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 131951596797976) (lf 3288703013) (lf 3288703013)) (lf 106115691389089) (lf 13208364209916567371846)) (node (node (lf 10330428896601853558792) (lf 3342663) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855301943827497287824) (lf 136352864600136) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12101532530700077023240) (lf 68727060930605)) (node (node (lf 14966595743) (lf 3187075) (lf 14966595743) (lf 14966595743)) (lf 106115288719541) (lf 14966972615) (lf 141303419347177))) (node (node (node (lf 1351813) (lf 9482770506747171700928) (lf 1351813) (lf 1351813)) (node (lf 8486322024707362447494) (lf 16107044871) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823350956087) (lf 8523603999)) (node (node (lf 1204243) (lf 3408169) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 139649252048936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9445602264933595480224) (lf 8121032807)) (node (node (lf 32437673615379) (lf 3473749) (lf 32437673615379) (lf 32437673615379)) (node (lf 33538930286613) (lf 15705358438) (lf 33538930286613) (lf 33538930286613)) (lf 8560226109437932765320) (lf 69826572574823)) (node (node (lf 106113677910169) (lf 57349) (lf 106113677910169) (lf 106113677910169)) (lf 106115288604825) (lf 123709085573321) (lf 2039989))) (node (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 12482723857) (lf 97318121824393) (lf 97318121824393)) (lf 106115691372719) (lf 6510223393)) (node (node (lf 3556974613) (lf 3424565) (lf 3556974613) (lf 3556974613)) (node (lf 16040468655) (lf 119858981978166) (lf 16040468655) (lf 16040468655)) (lf 565315) (lf 66528037642281)) (node (node (lf 981871590655615122) (lf 3473761) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579666835947558) (lf 981897982156300482) (lf 140203907735727)) (node (node (lf 6644097059) (lf 12482723845) (lf 6644097059) (lf 6644097059)) (lf 105016045559963) (lf 22951804950) (lf 141303956185273))) (node (node (node (lf 1286277) (lf 3244303) (lf 1286277) (lf 1286277)) (node (lf 102816082665643) (lf 16643981329) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588483047582) (lf 811043)) (node (node (lf 3691241495) (lf 3277119) (lf 3691241495) (lf 3691241495)) (node (lf 62126769446953) (lf 138550948364346) (lf 62126769446953) (lf 62126769446953)) (lf 6912860231) (lf 1117020816129196200)) (node (node (lf 12684861589) (lf 3285391) (lf 12684861589) (lf 12684861589)) (lf 35737953558569) (lf 1062963875027697860) (lf 62129856946225)) (node (node (lf 88253503491431971867082756) (lf 16643981317) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738221977645) (lf 14899962010) (lf 1720444884026638398)))) (node (node (node (node (lf 1597575) (lf 141304358772929) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 12885426183) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472861) (lf 6510338139)) (node (node (lf 1695903) (lf 3211553) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 98967321215016) (lf 7315234853) (lf 7315234853)) (lf 141300197744801) (lf 13208364209366475784230)) (node (node (lf 119307280507029) (lf 3457353) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187603) (lf 126458467762266) (lf 3557187603) (lf 3557187603)) (lf 110514274869385) (lf 139104396091627)) (node (node (lf 12819095703) (lf 3416479) (lf 12819095703) (lf 12819095703)) (lf 106115288719529) (lf 1712209) (lf 141303419314385))) (node (node (node (lf 188423) (lf 9482761497348356702400) (lf 188423) (lf 188423)) (node (lf 31338833174565) (lf 16912449543) (lf 31338833174565) (lf 31338833174565)) (lf 34638576148511) (lf 123710025195679)) (node (node (lf 3422740499) (lf 3162411) (lf 3422740499) (lf 3422740499)) (node (lf 4228259887) (lf 109963242962996) (lf 4228259887) (lf 4228259887)) (lf 4765294659) (lf 62129454243913)) (node (node (lf 10404368998033204142098) (lf 3408215) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363446580124630417428) (lf 139653412798566) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1663051) (lf 69826572574767)) (node (node (lf 123705863938201) (lf 139269) (lf 123705863938201) (lf 123705863938201)) (lf 7084382990303170461848) (lf 132505178579145) (lf 991336))) (node (node (node (lf 237585) (lf 3178761) (lf 237585) (lf 237585)) (node (lf 128104984289417) (lf 13422362641) (lf 128104984289417) (lf 128104984289417)) (lf 140200686117023) (lf 123710025113761)) (node (node (lf 99516339626131) (lf 3359031) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 131953610063926) (lf 12819226791) (lf 12819226791)) (lf 630853) (lf 132506789404873)) (node (node (lf 4093878299) (lf 3391845) (lf 4093878299) (lf 4093878299)) (lf 11437260579116744491030) (lf 5436448837) (lf 140203773485263)) (node (node (lf 11208532131) (lf 13422362629) (lf 11208532131) (lf 11208532131)) (lf 104466222637210) (lf 123709622395033) (lf 2072701))) (node (node (node (lf 1679533) (lf 3391763) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 17046683665) (lf 129205167038635) (lf 129205167038635)) (lf 35738356162593) (lf 7047241765)) (node (node (lf 100615985504407) (lf 3408193) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494649641645356941328) (lf 123158187999296) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 127007486189767) (lf 130307900137643)) (node (node (lf 2214846487) (lf 3408241) (lf 2214846487) (lf 2214846487)) (lf 66524279136297) (lf 7449747535) (lf 13577312605488510992464)) (node (node (lf 6641602578041397330052) (lf 17046683653) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570810925) (lf 794715) (lf 140203773386943)))) (node (node (node (node (lf 873787397950718084) (lf 141304224686305) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 14630469639) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808193998979228) (lf 6510338079)) (node (node (lf 139273) (lf 3178789) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 109962437656616) (lf 12684992683) (lf 12684992683)) (lf 106115557105825) (lf 130857454854342)) (node (node (lf 7969714099905612644488) (lf 3195211) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840803) (lf 138553095848026) (lf 3959840803) (lf 3959840803)) (lf 119310502125705) (lf 139104127639725)) (node (node (lf 35736342749209) (lf 3539325) (lf 35736342749209) (lf 35736342749209)) (lf 136901614297257) (lf 62127843418185) (lf 9445818464107210014896))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582308) (lf 10200743953) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823216672815) (lf 140202699612319)) (node (node (lf 10403111059) (lf 3309867) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 15704948788) (lf 7449468971) (lf 7449468971)) (lf 13356277955) (lf 57731273269289)) (node (node (lf 102814874558611) (lf 3539287) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148056213) (lf 17047568510) (lf 12148056213) (lf 12148056213)) (lf 129206509478091) (lf 132507192090855)) (node (node (lf 8264866511433774596240) (lf 10200743941) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638710399003) (lf 8855378520966094717072) (lf 8121024568))) (node (node (node (lf 368645) (lf 3178765) (lf 368645) (lf 368645)) (node (lf 8560118005452542083208) (lf 15033171985) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866543) (lf 1153045214564909264)) (node (node (lf 810733705035423876) (lf 3506487) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1450033) (lf 105565599039546) (lf 1450033) (lf 1450033)) (lf 112163609419908) (lf 128108608430249)) (node (node (lf 4093878293) (lf 3539301) (lf 4093878293) (lf 4093878293)) (lf 101167352037526) (lf 7315497029) (lf 9372026984762366017742)) (node (node (lf 1351717) (lf 15033171973) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 123159866572952) (lf 17249050813))) (node (node (node (lf 647185) (lf 3277079) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 100065759117336) (lf 129205167022243) (lf 129205167022243)) (lf 11806208975238779568160) (lf 7315431461)) (node (node (lf 819742003734659206) (lf 3547567) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 132504104607919) (lf 136352327729216) (lf 132504104607919) (lf 132504104607919)) (lf 1646665) (lf 1071986469458493610)) (node (node (lf 4228112411) (lf 3359091) (lf 4228112411) (lf 4228112411)) (lf 66524816023605) (lf 7449862223) (lf 13577312605488242360368)) (node (node (lf 810742502202318980) (lf 1105937) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115557187765) (lf 745501) (lf 1153061708313116862))))) (node (node (node (node (node (lf 548899) (lf 141304359002337) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 11275395112) (lf 56628003282983) (lf 56628003282983)) (lf 103916399665309) (lf 794653)) (node (node (lf 1302673) (lf 3490073) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 123155503644696) (lf 3288703019) (lf 3288703019)) (lf 106115691421857) (lf 1603340847951675428)) (node (node (lf 31338296188951) (lf 3162439) (lf 31338296188951) (lf 31338296188951)) (node (lf 7084346957107568115856) (lf 126457259802696) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12101424440460528091144) (lf 7584194637)) (node (node (lf 10805829787) (lf 3539315) (lf 10805829787) (lf 10805829787)) (lf 66524816023593) (lf 13893198023) (lf 141303419363561))) (node (node (node (lf 565253) (lf 141303956119745) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 15436144742) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956091) (lf 6376087583)) (node (node (lf 1319057) (lf 3211559) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 131952670539816) (lf 12684992677) (lf 12684992677)) (lf 7121298999747529801888) (lf 130857387475110)) (node (node (lf 1269787) (lf 3375445) (lf 1269787) (lf 1269787)) (node (lf 33538661834773) (lf 136354475212896) (lf 33538661834773) (lf 33538661834773)) (lf 128107668971721) (lf 1135037413930401964)) (node (node (lf 87046200935750735069642768) (lf 3473791) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 101716973658265) (lf 114912858317001) (lf 811059))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824421) (lf 12080783412) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405487) (lf 1144036915530023070)) (node (node (lf 1946329107) (lf 3309873) (lf 1946329107) (lf 1946329107)) (node (lf 11879702699) (lf 102266795671606) (lf 11879702699) (lf 11879702699)) (lf 4899512387) (lf 8121032745)) (node (node (lf 120409073901723) (lf 3375457) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772698647) (lf 139654620758136) (lf 31339772698647) (lf 31339772698647)) (lf 129206509461699) (lf 132507192058063)) (node (node (lf 3422855203) (lf 12080685108) (lf 3422855203) (lf 3422855203)) (lf 11584825526706189451290) (lf 22952001606) (lf 16712016057))) (node (node (node (lf 1286289) (lf 3326221) (lf 1286289) (lf 1286289)) (node (lf 32438613270563) (lf 1917073) (lf 32438613270563) (lf 32438613270563)) (lf 9371810785588751548590) (lf 1153045214162190496)) (node (node (lf 3691192343) (lf 3522875) (lf 3691192343) (lf 3691192343)) (node (lf 35737416605737) (lf 15704997946) (lf 35737416605737) (lf 35737416605737)) (lf 56630151028807) (lf 1117024664621465800)) (node (node (lf 12684861595) (lf 3506535) (lf 12684861595) (lf 12684861595)) (lf 31339772813353) (lf 14027432133) (lf 1974385)) (node (node (lf 3020234789) (lf 1917061) (lf 3020234789) (lf 3020234789)) (lf 33539064504349) (lf 122610245001371) (lf 210015244632158)))) (node (node (node (node (lf 1597573) (lf 141304358969537) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 12214919222) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557138589) (lf 1024029)) (node (node (lf 1433735) (lf 3244315) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 136349643374616) (lf 4094042157) (lf 4094042157)) (lf 141300197744825) (lf 13208364209916567371814)) (node (node (lf 10330428900450345598984) (lf 3375433) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3691421747) (lf 138551887888456) (lf 3691421747) (lf 3691421747)) (lf 12101532530700077006856) (lf 8389501005)) (node (node (lf 10671579287) (lf 3219847) (lf 10671579287) (lf 10671579287)) (lf 101717107974313) (lf 16040714439) (lf 132507057856721))) (node (node (node (lf 1613957) (lf 9482770506747171569856) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 16107233392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823350956079) (lf 105785658228184424664121374)) (node (node (lf 1543675923) (lf 3424553) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 100067638165556) (lf 1433647) (lf 1433647)) (lf 9445602264933327044768) (lf 7047274569)) (node (node (lf 50031738740763) (lf 3490133) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638464533) (lf 131956831289446) (lf 31339638464533) (lf 31339638464533)) (lf 8560262138234951729288) (lf 62129856897103)) (node (node (lf 123705863954585) (lf 1105925) (lf 123705863954585) (lf 123705863954585)) (lf 136902151184553) (lf 132505178595529) (lf 2072757))) (node (node (node (lf 6198790635083801870468) (lf 3514795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 12483436602) (lf 128104984289447) (lf 128104984289447)) (lf 106115691372703) (lf 1585320401457250336)) (node (node (lf 3557007381) (lf 3473717) (lf 3557007381) (lf 3557007381)) (node (lf 11745452199) (lf 123157516910646) (lf 11745452199) (lf 11745452199)) (lf 5167980613) (lf 62129453998121)) (node (node (lf 981886983952629915) (lf 3490145) (lf 981886983952629915) (lf 981886983952629915)) (lf 11437260579666835947542) (lf 1053955576194228418) (lf 140203773485287)) (node (node (lf 3422904355) (lf 12483338298) (lf 3422904355) (lf 3422904355)) (lf 103916399583387) (lf 188022797156374) (lf 141303956054201))) (node (node (node (lf 1417349) (lf 3260687) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 16644186232) (lf 129204361732267) (lf 129204361732267)) (lf 9371806279240076607646) (lf 6913024067)) (node (node (lf 84022336846697872777953286) (lf 3309887) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91880723694654925561987088) (lf 139650460008506) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 98531217785703672605851654) (lf 1117024664621220008)) (node (node (lf 846764701413228692) (lf 3309935) (lf 846764701413228692) (lf 846764701413228692)) (lf 35737953558553) (lf 1695823) (lf 62129856913489)) (node (node (lf 95119098552483) (lf 16644087928) (lf 95119098552483) (lf 95119098552483)) (lf 35738221977629) (lf 122060489179290) (lf 1720444884026638398)))) (node (node (node (node (lf 1335443) (lf 141304224751857) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 12886007872) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401697964) (lf 69825498701915)) (node (node (lf 1695919) (lf 3277089) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 100066832859176) (lf 7315365933) (lf 7315365933)) (lf 106115557171377) (lf 131407277777063)) (node (node (lf 119307817394327) (lf 3490121) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959873587) (lf 15705260122) (lf 3959873587) (lf 3959873587)) (lf 119311039013063) (lf 132507057873101)) (node (node (lf 14966579351) (lf 3441021) (lf 14966579351) (lf 14966579351)) (lf 106115288719513) (lf 53331750412361) (lf 132506789224625))) (node (node (node (lf 319495) (lf 3162371) (lf 319495) (lf 319495)) (node (lf 31339370061863) (lf 16912539772) (lf 31339370061863) (lf 31339370061863)) (lf 69823216705591) (lf 140202833862863)) (node (node (lf 10109040946669330530323) (lf 3195179) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 7449485359) (lf 119858847760436) (lf 7449485359) (lf 7449485359)) (lf 6644342851) (lf 62129454243881)) (node (node (lf 10404369013426501156891) (lf 3424599) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464594523139899412) (lf 16108044400) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1486237360290627659) (lf 69826438291535)) (node (node (lf 123708011454621) (lf 1187845) (lf 123708011454621) (lf 123708011454621)) (lf 9150418326558640242840) (lf 132506252353741) (lf 8121024568))) (node (node (node (lf 368657) (lf 3211529) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 13422960712) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911309487) (lf 141302345490593)) (node (node (lf 99516339658901) (lf 3408183) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 136351656640566) (lf 16040452263) (lf 16040452263)) (lf 112713432342723) (lf 132506789404841)) (node (node (lf 237595) (lf 3424613) (lf 237595) (lf 237595)) (lf 105015642742935) (lf 663629) (lf 140203773485231)) (node (node (lf 11476967587) (lf 13422862408) (lf 11476967587) (lf 11476967587)) (lf 855787295844155546) (lf 136904298930329) (lf 8389500989))) (node (node (node (lf 918828892453732484) (lf 3522835) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 17046839422) (lf 102816082649251) (lf 102816082649251)) (lf 35737953509409) (lf 7315677221)) (node (node (lf 100615985488019) (lf 3440961) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783085) (lf 126456722931776) (lf 106114751783085) (lf 106114751783085)) (lf 127007486173379) (lf 131407411765419)) (node (node (lf 4228128799) (lf 3441009) (lf 4228128799) (lf 4228128799)) (lf 66524279136281) (lf 5302214727) (lf 13577312605488510992432)) (node (node (lf 774711505958748292) (lf 17046741118) (lf 774711505958748292) (lf 774711505958748292)) (lf 68723570810909) (lf 8389402715) (lf 140754603065566)))) (node (node (node (node (lf 1089541) (lf 141304224686273) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 14630838362) (lf 127005875314855) (lf 127005875314855)) (lf 1564735) (lf 69825498701903)) (node (node (lf 270353) (lf 3195173) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 119858042454056) (lf 15906218155) (lf 15906218155)) (lf 141300197728433) (lf 130857454854310)) (node (node (lf 7969822190145161576596) (lf 3342667) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840787) (lf 139652607492186) (lf 3959840787) (lf 3959840787)) (lf 119311039013061) (lf 139104396091597)) (node (node (lf 53330676293663) (lf 3359103) (lf 53330676293663) (lf 53330676293663)) (lf 136901614297241) (lf 62128917192781) (lf 8892402629997261095088))) (node (node (node (lf 1368199) (lf 3227907) (lf 1368199) (lf 1368199)) (node (lf 89464347790445215167578120) (lf 10201735192) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823216672799) (lf 1144037465621479630)) (node (node (lf 84672462880915) (lf 3457327) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243495) (lf 131953475846196) (lf 4228243495) (lf 4228243495)) (lf 13624713411) (lf 8121098345)) (node (node (lf 120407060603027) (lf 3195229) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163456660) (lf 136355548954736) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410282221763) (lf 140203907735787)) (node (node (lf 8265006124671624773776) (lf 10201636888) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064487963) (lf 8855446076609906966672) (lf 17249018089))) (node (node (node (lf 630789) (lf 3195149) (lf 630789) (lf 630789)) (node (lf 8560118009301034123400) (lf 15033573472) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866527) (lf 1013431976446263456)) (node (node (lf 1237015) (lf 3522871) (lf 1237015) (lf 1237015)) (node (lf 62125695688749) (lf 109963645616186) (lf 62125695688749) (lf 62125695688749)) (lf 1630279) (lf 136905372803273)) (node (node (lf 237589) (lf 3359079) (lf 237589) (lf 237589)) (lf 855785096552431766) (lf 893005) (lf 9372026984762366017710)) (node (node (lf 29139809902627) (lf 15033475168) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026805) (lf 136354476007576) (lf 16980484285))) (node (node (node (lf 385055) (lf 3375385) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 102264782405656) (lf 837765199746654370) (lf 837765199746654370)) (lf 11806208975238779502624) (lf 1603340847951921220)) (node (node (lf 1253401) (lf 3359043) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 138551351017536) (lf 106114751766697) (lf 106114751766697)) (lf 57729259987013) (lf 129758144315562)) (node (node (lf 6375596059) (lf 3391859) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 14027448523) (lf 13577312604388730732592)) (node (node (lf 1368103) (lf 1187975) (lf 1368103) (lf 1368103)) (lf 106115557187757) (lf 8389353549) (lf 1153061708313116862))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21264f687ad138a037c4248c2313ba209c40c8823101a27444f889e913ea30d420f8c7297b3265445648498f5a271400089bd004a008c1cf83b107661f344e489d113820c3c19a88c91196214c424899f115a23d45ec89f5085a30543f481ff04121cac34f89e097b30094010880b13d20bb411d834b10062f6423d4c898c363212643c9a112a5321621687ea9907186c02d8c8197a6171a63fc98b126d31f64d0893298f70bb41224c79978e254a63ac6a90da62fa44f04c638336048a000c0df000227b407389c918c631d2476c86f12da23b263bc4e90d1931d600087b913d9301e1c187b897b30fc44f84bcf8e8a1fda2bac5730ae923861d08c3e90e70e84603484786ee1ee21dfc085108e21ca000c0df0002039c4e48bd906c62f3c4e889ad139a0efc42988e10f5a27143d5831106b627c420f8c3987d20f0a61bc95f1342243a5ecc0e701be27243d689c5187227441cc89ad139a0c4461b8bd898731eb44e2802500461eac61c89f098e710b41ad89c898e31f0c1ad4c6f82920f6a459c851116531b639b87e6915f262c4574c5d933e214c4a986828003037c07389c9000231744f64be9804e00945f44c5d98c61ee2612c71f0f491c8638f8720877b1144607410787121ee2000c10701ce272406f8001083e30b44e283bd184a2742617cb6311990ef620f812706f631741ee83bd185d31ae5b1892a8003037c0bd810701ce27240008363179e27444d689cd077e214c4be87ad138a0dfc18889c106ba087c4f086690f5131a63968c678cd21a32425c6690d210efe4938c188003049c01180210222220442488cb0f5a271462e83dd0002212c4fa40018042008c08887ad138a317444088491196009400089d1073226b44e683bf066926b6222835a90d7087c34f484b909627341df8bd89097116c1ea40018042008c088887f10a6267c441884b11ee0004240405b8c361faa000c05b136a00044d687eb0fd218ac31282b710d531963ac87f698c70e2c1c189c1138a2fe410f89e118c31ab43da4c5f843e2fe262ec02500460084088833918b731444404c5985aa02625e7c37b179d2e665cc899e98af137c3464c5598a223d2629c64f0aeb15d43f348e991d20fe2628c99511952f66012802317b1313e4888955932a2552390c72100ed221e4a88886989331244e24c4d87ba0f52625c8d5134223ca445c98d111531263d689ec98670664236488d8fd615f43f4486b810a04d44358133931e2232083c17b020e30cc09989dd0f72308c4f64c478e0a1aac5e14c4198822322099c05b136a000432481a9112620e444581330f7227b462389f1004a30dc3d68bcb1389311e01280230f5e27141888c3c988b171c2bd87e698871ccc3f34c4190a6267c3f54c3f860a12ba61ecc37066930ee31885490bdd30ce0838025004630cc4f687ab13e21eb44e28c39986e0fc419c4c3791a2213c4978c18986b009401183f10672232446588cd10a62124425899f11ea265c3f4847b0eda1f62619c1070f7130c62d887a0985f0f544e64c2d87260d6a615c8cf048222c642688b098531ea446489a112f9309e20183d4984b0e641ad4c238f56308630289f0983f087c1ca835e983b1d143fc4993932a264a604c3991811306e10f835c9833009c01185c4982f208c3f4872d13d130560128023061e0cd41a68c1396fa2322608c84912c1303e1c6835a981b0e54605c45106bd3026228835a980f0c142584c05873a0d72601c54b0be5234e42888d298030ebc5ffc30504bd2ff64648853133e1fa25fdc41300ed2fe61c7835c97ef213c4974bf58b8a25644bd892c97e725444684929932a24a25f8c68317df2eac4674bed9342267a421c84302692fae273868c97d319a43414be7907222d41344be5866a23445f1c84f125e1712454c98911512f861e08bdf90a623825eec02500460cd25edc849125217125ecc335179d2f5e427891697ab13b42e3857d0d192f4e49b898b1349242e436898912152f460428bd110d522ee1c688ba97a320f445b8268979f1eb44e248bb882212c2421c891108622ec1344bcd87260d725e5c31107d20cc25e4c30f06ce082419a869111922f1e4d0895e978b134c3414bc38cd21a025ddc58f17752f0613e8700977f086436d86a2977b1cf43804bbb85b202625dcc80b0fed2ede2b285f0976b1d2c5d9c8050fed2ec607680eb16d12ebe46d896592f625925d6c1490bd92eae42689589753039c1a74ba784120d325d2c4e916092e8e3fa83d4974321244658332973f201439f87f8973b20f40648b9b907600225ccc853124d2dfe00481eb16fd2e5e22e83da972b102c5bd4b938df61c04155856500ed2e4616a81da971f1eac5944b5f86fa2d7a5c6c86b1717019442fc83d10bd2e2641c80c9106f20dc0044b878a961bfa5c2c0c91707033c5c0c00916ff019441b898d10b92df64d088d496f71c7438d807696f315245bbc63b0bd12dd61fe83d496e710dc3f44b718e0a2dbe1f887d896db134c5824b6b8a8a130a5b4c20b041a2d9e00480851076263c4354b6590d602125b1c84b132d2d863da87b90d660dc457d4b5f8d661eda5aec6bf0f6d2d6e026825c96b31acc3da4b5795761acc55f4b5586fa2b225a9cac916a30e1c54b4b4f969a2b241be8aae969b0dac1b88ab296972d2c59886ab167d2d2e35686bf165d) (q (ReplayFast.packedGroup 6 0x42a6f0cdb10ee9377e0db84ac907720ec004485f80ca217c4614ddd843a1a8a6edc3dd07a524de4c589370b95376637285d90fa5375e05d816501b537560eb81fa9ba7013408d4dd183b20f4a6e7c4df0d3937364cf87769b9701342ec81229b931d3c4004dc78e561a72476c20b0ce21a3a221c72f0e62021447684429b8b09f41e94dc387ba12a26dec4df1b7937060c38163037936fe0cd864e9b7b16542954dbb87ba1f626dcc7050fb1349e3828db292bf349c4af4db78dca1f4a6dac8290b721e8a6d9c7771b631f644c989748e4b0f6c1e9816717251c8e39180750e49241e4c689069b5f19a4396868e9b5b087c1ac49639316258c3474dab8d8633ba6d4c317086e0f0a6d3cb730fd236962138ac888d308941b0446788d2024c2334da3887e368631687ea9b3f34a45b94d9d81ce17326cdc7a71b3334043f44d9792c6262c4d287e89b2b2a845928b2b15c60bb4213847a9b27186432785710b8d364622780f506b5363e57383e315f136362b485ba9b170db418b8d8988420d324bfc97f0f51361e38a8aa4989f313c2854c59807e31626c2c74d08ba1fe26c1c4d31611360617d874d0f4535fe23187fa9afb0c441878ac69aef07a46bb8c869af728cc04c4d798cd22cb2608c4e90d5e1ea4608868c90d326344344d7797de0cc26bac4bf0a9d35ce3468c790cfd33fe3d48cff0b8d35c63da8a6e90fb0214077886f12da21f26b7c311066135b606f85cc9ad7116c1b04d699aa6171a6b3c8030fed35961878ba89abf0bb43bf492b931624aa4abc98b12ad220e4c588829a03357c4d349179a02245a68ec6690d623472489c98b1225358e4cb88d9069d237e47e88de9ac31aa43da4d5f92ca1a326aec41f0959356e3a787f6998b19a43828cc49ab31cac37d4d5783d20cd25e7c805179d35562e3868d1aa7259449c4cfd8d521b8467e4d51883e0d626a7c9a70efa25e64bd897899fb33f43474d4d89d2352e2d0850497e734b42e3492f925e2fcc1994d49884e1fa26a3c72d09d2351664087e69a87340c1a74d4196fa249a69fc34f17620d32436c86d010922ee1c483770706294c52588bb148d34f639e8a6699f702ac05486a919f534ee36887bc9a731cac3d04ccb8716332c5214d378d72298a69ac8091931253e4a8894e9a670e642574d2f9a5e290a698c0df0b9534be6598a629a5b31f44a34d2b933a234c1984d298eea267e4cf8d27934225ca692c7650df1293e2228a4e9a471b2c3da4d21861e0cc268fc7770e561fe2643c1e91785235664388d49a3b07a43414d1b8d7e1ed268cc2330eed345e381867e9217242c0424d15819a0cd2689c2090d1d344610487a90d1e3046608897e9a1f10b46428d0d869a269446cc98b11b1342e4d28d099316258a683c1e906622fbc5e24d058e561be453348bb8152029c45d4cbf997e1ed2681c93b1a03254446e4cff926a26544bf4cfd8412290a67dc7a30e8a1ab45314cf98f6a1ee4354838b1486332c6308a6299ef1eac53983f103d20ce263dc1e918f533d63d68a4699e71eac537484f909e24ec2e54cf18f5a29ba499c0e70b95214e49380e710a624cc2e54ceb99d60cca677c2ed0eed33b605480a5073a32c2675cc7d119133a639587f6999702a4052836306ee332a673c2250d4d33962a785e891f702a405286a90d8e0984521485190a223ea671c54f0be1338630d87e696c72d8c4ab4cdf8b421dd266ec5a10efd336e1c684b099b30d8c3dc44d189a219fa66bc421069d335646a89a110fd14062e6850102192e6e0d080cb021520ee4c7883a907b20f42668b9a971b2e340424c37986e1412669c30f069d33460658332999f03342e2485d90ba019265fc0ab01521aa435f8cbe999b184c3314ccb84be087c5254cc988a2331e10f8cac998b134c33f4cc397ea19fa41cc4c50a5920de41c8836998313a42e34cbf8f4a29aa65ec6bf14d532ee0668332997303340f4837f0669246e4c6891a883312fc2b184da882f10640388416996f19a4598873d167132d619a833706c60f742584cb3872a32c610f825e97f710545fd4caf8e92088c34f4cad872a0d62655c1b70cc1328e65186c10d862a72654c7490f45329e034806b01561c9c3d24ca58d922c42088c37f008a0442651cb0b0d922a9a650cc9f160e1b245514c9f8d5e1ac454e4c9d8b1615fc3d147ff88a61d343ff4c9b8e9616bc3d14c9988a21fea64bc3ad0372048a64ac5d50cc92f6627a869c91972f644654c938daa1a7a648c3050951323e1be87b8991b1e94166879a99170dc43dc491592f62452624c6b90f6930f60ff86a69847137c3534c21886e016a60bc6ad0f6d305636387b692b310b43f4484d83fe1a7a424c6cd0f6d00064f68849182e000460a8959109a24b460c400186c6000461189bc982f21244f68c49182e2744413881b1842277260bc36301be0d941bc89c913821eac1ad835d13e2107c10f89e10c0a2774411880d13d227d45b88c17186b2fb44c8484993da212400089bd0f5a271461e8c351916274260ac7ab13e21aa401380251829322e06f802500461eac60c89f1125e213c468833517960c3c4e689ad139130d661e8c230d52009c01280230f5627c41f88c350671308e3e98c230bae277261ec39f13920c3c0128023187931ce39f8bb8986b233c4268959182b31d4343870513d1) (ReplayFast.packedGroup 6 0x27f2728c31111f92e3e5c78e509cd320fc4474e678f562d22732c43910f92e3e5c78e5a9cc71eac5554e619baa397e47e89a2971f17d45c74e5d834a211444b4e5b8f562c7272cc31118a223f419a8d6f0cd619b406780c907ca20dc301885c9caf185455b4e519ca239565938e538bea2c6a620c4271882282a728ce4f154217d454f4e4f8d8e1ed2726c7b91c97392c1c3837d1529392e54d838115653926724837507022aba724ca9506d62a5a723c3810f71282e1ef8a0a9c8b391430d8625162539165958615163d390e18b834c9c83160c2c685309c7f09f4392451f8a3e148c3cf4e3d9c7a2a5c1c58a7c9c7b0ddc1ba8a789c77064c0a64e3985a60b5c0ed4e3784461a9a71acad715d637545a34e3384fa37d437d4e319bea1be2717c0970b121c0414f827e9c5b1b5434e4e2b8b1a162426140fb832e03ea714c58d09f5388659185f7162d36966d28e209c4f109c21b8ac89b4b1fac6ea8da49c4b37545694e238326052a710cadd190a2b1a70dc705166d375621b87ea8c87024c322463f8c86025431f4d77812202343224c698f0e1e3437c4c4b832e03e2613c19701f9014e0528052947728ec54b836f14f128ee1c2836d14f928de00b82cf04fe01a40084a33941e2aba517ca8501ce2b32515c309054a289e14c86fa944724fc2fb8986943f0fa43828a0f185e1f6250dc0730295285e020803f0d4d284e37c829f0e5107d60eb81f4941f07a45e54a0b86220de4503c1e90661280e210836d08f50a7e37c829f0e0127fe0d18385090507d614d81f493fb0c5c210836d04120d344edcc4b08f526ee0f38bc293671ac46bb49af8d5631a200ec9eb003926364e9898c9317272c4c5498993e626224c3c9df130d26164f78984930727dc4c1498193ce26024bfc9d712fd25f64e3897c92f726fc4bd496d93c625b24a8c9c312a1250e4e78942927f276c49f49a1888a309a04cc9bb013124ee4dd893a923b26e448e403b805200ea018c9b1006123c600f88f0932b00b46ea498f858e386a029c02900a5013e014804e80a300a40284049813a0122023c09d008d012e04e804a809300cc02440478066011a025c033009502664d98098802b005404c401380260262008c01101310076517801c931b285c00e498b941e00724c4ca370039261e511801c930b28cc00e4983947600724c0ca2b003925fe50d801c92fb282c00e497b940600724b6ca2700392546503801c9287284c00e493f943e007249dc9ff003924764fe801c811f023c00e408d811a0072020c041003900fe01f801c807700ec00e403180620072478c9af00390246048801c807b00f400e406591e20192042c943010900264a180089133250c44c485b9286216a431c96d10c521164b68844908325b4420483f931220fa450c989114121ee4c4887a90b3262442c4905931e24fa481c98f123922de4c788b6913f263c44f48b5931a22d2452c98d114922fe4c588be90eb262c43a48fd932a25fa25dc995097502de4ca80b691c72654471489b9342226a437c9a110dd074e47e81d290cf23f443348e791fa239a444c8fd111121c64a888709203254449d42c592f60b123d4c9870f5123fe4c287a8917f26043d4489b92fa1ea243bc9830f5112ee48084ba90eb240c25d4871920a12ea437c8ff09750b1645f82c483a7226c0e940b790ea02da433c877016d0216438808490c721bc042406590ce0192430c86100c9211643180648013211400448419082002241fc83f0011110e39684429a0f1b246834d738cd235ca5d8c03517612da601b8b689c3f1ee45934cc58d6a331267bc37919ed2e6e1bd8b9a994f02a46534dd9876637626d7c6ab1b5d372e1d98dca9b230e5c6c84c878d62321a67dc80519f51ffe40987fe995720846554e1d86d61ee2179c0a105e50bc605082f085eb028417a41a5813e06920d4c09f0351069e04f81a685df028417741ed804a07b2077c03501dd084601b8210841f00dc1074213806e084a277c03909dd168e05185a28093008402440478042011a2d2c0a30b49012e010804a9bab0a6c6ea4e1b8152386a6c6c0ab1b1933b636d8cec8b8302ac2e044fb808213ea27cc04109f1136601784d880a700ec02945bb815616ea2dfc0ab0b7d16f605585bc81b300ac06c40db8056036a184c0a906110c1e0548306861b02a418641bb814e06ea027c03b009d014601d8050837b029c0de4bbb80822eea07cc03d01f103ee01e80fa845b00fc1164229807e08a207ec03d01f9037601580dc861702a418541fd805a07f20dfc0a7037d08be01f822e845700fc11544db805e136a26ec02f09b907ee01681fa83ef00b40fb41f9805a07e20fac02d03e937060538dc09baf00ac6eb4d758ac635d220cc02f0831386e14c830a9c33068c1bd847c9c2f01d420e4e15809a048a709c6630cba06e42f04e11933e1fa2707c1b3096138362c885830f45382e3ce85850f49382636287b49c0f15242f44e058a921d4437c4e03809a14c2700c04d024937fe37a85f09bfb0cc4466c98b119937ee0b184aa9bf3064c1ea4df78b6e198a6fac7170e3201da6f9c27507a521a643480849be318cc3fd4def8c261fea6f6c6390ff5188631087ea9bd7057c199486580ca250c4324de98c4a171a32cc6590f49379e3ce85690f4537960c684ae9bc7264c49a434b8696))) (q (ReplayFast.packedGroup 6 0x3b9c5f3c9a5134622fc4c988e30fb20f04306860f03a20a2c5f34ee79442277452e83e9111a218c0428869112222f477387d90c1a183c388885c9dcf0c444cb8991119a22fc5ef83c307820744134806103ca04d45c7c0c9066d222e4d289a3119a238c75a8e8d078618345c7888b10b92f86746828b17c22322622c0cf066d2e3e1888eb50666032409a40ef865a107c21d84370872109c5c78605154231141bf80ee90f3259443b40ef959e29744ee8a2106220fa40f4860d0c1e3b9c4cb88cd18fe22fc19b866d0cd6032441d887916ca03bc31585ca9dcf2a1c57a839914be277c52e89dd14421f643888b2310ba21a42b7835b06b2364407986450bd2152c01e822100253b962ec8ee38db21f4a770c6691a0d3b7e36f87d2988b2a8452e89dd14420fa450788c911a631f45f6899d0fb21834307871110ba21a43158c449dbb18ac6408c6c971f2e3c76dc60515412e3e3028b8e9cdb0e0470f432d865a39b276cc715157920f6737889b0d060c7441e4e6f8cda19ac41d4dbf8c36172a196c32d1b7e2ca20a9c37907be109c18888c911a231445ef8bed17ee23d41e183c10fd21fac23e847b02fe0af42be815305ce21a4449885d034e03342ad85c49b7f2a843d58b8f9c8e2c9a196c311171e39bc5558b49065a2a441bf8dbf15fe109c70c4dbf83d20334188837f180e2d146df833311a2221c4648bed119e22c402d837f14e627cc1dd841f086e2b641cc835906b607fc06f810b033612ac25782dd05460b2411e841b0d62059c59985f10bda08940cb85891d6139964688887119e2454066804509a60444326850e9b7f07a41f283dd019a0dfc1888335119223445f6894f00b627c45388a35083e10ec21b843915b23b141cc861f0aea36fc2554e5983b209fa196caab13e228d418885e31cb20d8c1b3837915b22bfc1968d9103d2186c732805b134a268c4668c7f117e238c19b85cb0cda19ac1e180cf019220fc0bd888f0269399653989f113e629c451a8311083e10ec21c835906b6037c2e5893518a223f419b866d0cd219ac064883b16663b645b24c5388763992196caab1cb20d9c56c837915fe0d8c53989f113e629c451a831107ba0f941968d910c36314c02d89a5125631fc45f85c50b8e172c334866b1d3e134c06f8b33121213bc1ae8ed9844e08942b78eb098a7186c20f843b087212ac1ad819b01be172c4808c7d1352251c6298ec49cb32aac72c8ec995fe109c50588c917da016a72ccaab0f722d141d889f114e228d472c8ea39d92016a72cc9f114e228d420f843715b20d6c30d80df1cb224d42e54e6f971e39bc7514e1987be3862751cea315593b36580842115b53ace44d89530d0139be3d58eb31cde2aa47248ecd0c361fac4d28c7f0f6a318435486bf15462a9c2e384df0d3a1cf45524ecd870629e41b18311083e0d6c1ac80df01e6186c2e58935120223f44d486690f6a1f9c55186a90d8a1cac112869d153a13cc4a84e6f9d660d8c3d5836707020de41bf8afd1db2186c3f589a311c6269463f8a8f14da28c453789ef13da2b5c18883bb0b9622fc2e380df0cda19a43358b3916623b6c766817b01d20f0c41f86070c0639ba76dc2af1b220d741128eb10ea238bc7034ecd934a22fc3358669125629b45188a6f15ae3b3443d844d089e15bc6bd4ed9951e29bc4f78ad706220eec20f861b1d9a1f9c3958d9106b60d6406f80f30b9624d447e866916722cc41128227007a3ac42a58e2f0bd13b5e5bd8b389d9b269463f8ad70c36243673985ca90f70efc436890d10f603bc06484ef1d87134c2e24eb38f563acc76187b91d993b4e04e80a104893b36769843b086e10e453789ef1d96186c3f3872b1d9a1ccc59f8b390e2a1be42a18bfb0fc13b360f48ecb0c361f9c5368a3113da0c44042886d16ca22ac4b78ecd119e232446888b117ee226c336866b107e3a7c0648ed58b8a226c33686690ce6084c39d82e904793b4e765805a9da3049c2f64ecf856e0b0411e4ecd94da28c44f68e8d1ade3a7c1ee8b650fc21cd459c8715167d3b2e5368a3113da3b2672c89a29d8f0f7409383c29d8b3a7c5b24eb38f563b0c30d85e31d661fac2138ec49d673acc762c7b915f93ace4d288cd1d1a3ad418889ab10a2268c471842707be3adc23d83c3078235bc19982e11d653b0e3dc8aa89d8303242e24ebf89a61a1a75ec72d15ed3aee1d8839914f92f9e5f3885c9c33033470c8c5506653ae613986fa9d6f0f7c0cf847c9d6b0c441f38dea9d6703240e288429d630054008803e9d5f0114287459f8e0e167c3ba4ead83d21a1a755c5891ae939b654a8ac30f5639b2754cb271c8e2a82753c73d0d393a9647389aa9d471eac750ce47168d39660f48e589d3f181c3018b8a9d1b0c447464e9d8e5a2dca442c91511093a6e6098a0a9d331eac58d4e97819a29e24b5c3870f6d1c4e389806512d53a5672487b69d2729845128b8c9d232aa473f8b3e9d1f0bb423d4e8d87ca07941984e8b848a090c0e182129d130bb43be4e8797a61f9a742c85113553a0e18b836d06993a062748d549cff0bb41bc847a9cfb10dc1a74e7b91fa39e64d187e69cef163c27c4e75887610e45c64e7381be0d6a738c131170139be1f28860921700e421c87e70af6242c2774a5b94b600540088013127d39b67278ac09cd7232450549fd85da) (q (ReplayFast.packedGroup 6 0x391c59f4e9195fa0f7c7484f2790423c965a28b411e470e044244d4f8e6a0b8c6a74f218c1639d278fc3eb1a331c343ec41539b5e1c1468c8bc281df03bc0a98efc9e3b21a443688c111523a2c78dc2f305223c4e1f587d89e231ed4560497192e21cea077c15315861eac0774d4f9a9e1fa2077c15315822b0c54a80ef1e22392c40f8abf0d9a1ed2788c1530f722b02750c2091c8536563848776840719c4101868e82a70204445808116921eac0a9476f8b8e09963b7850482a702047508aac810303bc040826515423654412815315e93b5676a81a682a7277452e8a2102a6282a6cac26501de02046ca8b2907d22a8452e89dd14420c445928f131e321fac44687e90e6a3b2c4cb8991119a2f7c1e1817f1e222d9278cc3e91e2f268c4c98db883a307441344f15919a0cca789c0ef010209946ca8b2516522a847898f15132e18ac4668a2113ba297477f83e906223c4278ac3e914ba277451087d90c1a183c386862b1ce93c4e132808101de365459483e9154229744ee8a2106223b24765899713222fb43f387331dfe27745108f11917e2e3e0f48b8f1cdd3b2e1f48db89217219445e83e90622242a764c3e91192234c5f6899d0fce1f64399860d0c1e1c3473a4d959542297451083110776206c40b8af5084e0f7c1bc8d9511ee23d447988cd11c62fb47468d6f07860f043f58bd1911a1fa40ef817f057a2f42751c99311ad099630282649c330dfc65d4c2f985e0cca680c039006a174265cc1e9066d2f9e4668cba92172f2c5f3890a921b1cdc2738d0118d9232e174870d0eed21ee0118025066d1dbe63e890e8b2f0dec70c42658102398c04080ef0f563b244128b4104ca186c4d4894f134e25e44d189a518fe11c44f88a71146a21ec5488ecb0ede2c3c2d086cf0c061df4327860705c60ba45c58cb90b2d1dbe1d88c7f062224343b7813316651dbe36c88cb16761d4c3a88a7313e227cc5388a350b8e3a8c26f83670d462b64112876e921b31fc20f8437121a2b62765ca71146a1cac39987350e5a2ccc4658b0f0b42193c3038f05197305d42e548cb8db21a7426f85c690f7269446683111971099630d8825168211c44f88a71146a0c443f58dd50fce107c21d843915b2099439587330e5a218c59988971e222c3c4658ecb129624ac63f88bf0b96171c25c887a9e2329cc4f986d90d3a1a7c27984f5044a089c4c48eb101ee0d6a783c4b909dd3b2e2d0864f1e1a0692465c6cf0b4201141bf87e70e663bfc46588cd12263aa42678eae91971b3c2d089771d3e0ba4465877e9d530dfc6688e8d171539fe2138e6d87be39fa631c4270fd52e7678385e884cb0e6440d8ad88103020413283e48edf364475843e58c0a2c9a132c2651cda2a82132c60501033aa43b780ef04ca2aa45a28ecb06c60de41bf8afd103e186c59f808106222cc4133c9a3026719a447e40819ca61a242f18607151e29b451889ed155226a44a789a311c6269463f88cd0622171c2e588fd0972037c6318081026602cc74f83e503ca0f1c19b82671739318e27e85a100a6176c631864e9d971dbc07782651d962aa2040c895121202042774f0f934a23346abc0cd1aad09961328e471555099672387b50f72392c40f86bf154d02064d4894f134a31fc04082649e1b16840ad864e9e1707fc6114f09808a142a783c1930be13c160d28ed590c6225a72ec2270d4d2fce47188f4921739741e3476f9d5203bc30d87eb084e242c5558aa91536181c40f8aa7180e1f9c3968aa314821fac21c843b140a1ccc4318897084e1cac0d287b50d521dbc34e864f09be2fca485c90b06fe1fac213843908761f9c6ea8311019a301c5a289ed146229b457e881f167e1ccc5b2886d010a3a7c454896f03ca3a3446788c911a222c45fb8ed492171f9c3f58427087210ec6ea83110c0e391c5a289ed146229b457e881f167e1ccc5b288631d3e225c1f281e5034a242c19b80c918a6172c49a8e6f11f9242e3f3872d0fd610ec46488d118fa226c4a785c70c9e12e42d0890a9e07157c5c54cd186220f9c6684e1986223862196c2630df503be19680ef1df93c061f587d905160f0277fc43b08722d924ddc711137539f618b8e7c9dfb181455c4efb8da21ed277cc5610b753bde5238011002a004c4be417b8c0a3bda077c0ef065a05ec77bc5fb162505ee302832c816705ec05981349deb19a4358868297cf05f45f342bb857609a2465c1e51d1a0a4446582449de7004c4a84ef1802626125f0c31117c107160e2828904d13bbe5b187d89ddb02bc2e5461f9716187c5b24597912a2d940d285970c9d39760ef82688c3f187c2ba86091cba193a775c8d1110e0432774c1df17013b9e05985ca97cf0c447468333108a02c4448813481df0cb4077888b8c0a2caa132c1a51b2503be188832d07d203bc30289dd14ba099403f862d17ce1faa132cea91542297c52e89dd0bc60c441f48ee7055e222c1b3837906fe2b3c57a8a871dd21fa44d1899311c61f641e183c10c1a183c381826304ca21145918b8711221bec09a86ff015a162c4c38d9100253ba61578a5f13be0c441f4872b0e6a1ce415e8b2516420f04369869d0d3e239c112899d0fb236443818eb10b021e6a445ca5d13ba0c441f48ee911161fa2774c31107d20af41e088e5119a283a773caa114ba27742f1831107d2) (ReplayFast.packedGroup 6 0x10e4213885f0bae174c5468b0b1c32033431588d110d2221c44981110c1e06a20abc3e906221da42eb85d3096e077c0e487eb134a268c4668c7f1326238c43d87d91e3e0f0c38581571971072618883e903be07241bf8a01137a314c54141c986220fa40ef87b30c9200040e48997132223345f68e19140224da0efc09f147a316c52a4001804600840008bdd1dd626f20e4c5fb07d21f6478f81c90e1610ec796884503be225c01a8033140206a42e5810f111224f225bc3e9062228b44f48a69151a2c2c1bf8e19019a12dc02288cf1192234444d8997134a22c463e8bf70fd637543f385c70b8a10ec21c84270d1615ec27f8f1c8ed30fa478b8ee91e2e3b2c4cc89790ed2028c05086c30e0a1dfa3b4cf171d96265c63f8d011d9626445f687e70e660c441f48997119a21ec4ab843908762d940f486c30e0a2e3c34041df87d21f6478f81c90e1610e46688ec90e66242c75287e6839310e421b843b06223ad40ab88cf119222c45ef8bed078e1f9c39687330eda1da40e48269117a22e473180848393077c0e4823c9e2f0fa418889e914d2217c3f589a5134631fc4c988e30fb23c041e181570abe32e642288910bf632e242fca6913d2107c21b8439084e2b5457d8399104e1f4c354835903fe217c1bf8a8d037212bc25582c905460c2242fc1e907d2283c46788d31162267411e87d905223c6c307860d10bd316e0668e1918b6044211cc77504721dea65cc0b30b95314e49b89a5134631fc4c985c709ca353a49bcec9086e1f9c3998cb91a9e03244cb8c53126d3a4674882e89dd33c5c3f54e918faa1ec2731c8a900663a2a6a7cf1f19a132e61f4831119713346307860d1ce9133e473899c85d30ba42678e6299771714482cbf711fd2216172847a91070dec65d44cf85d20c440778883099e1eac51a8a7116822bfc21383df06f23a42431c57f0b79133e3d58b41104e11c426786130c5a18ac312886306fe3342431c8270d8627c45388a350622192443188cf119223445d58bed1136221c7878ed70cda19ac5b2883b120a2214668ca9113e706e43304885819203844f9810a90c71b0c0f489f114e228d418883351e6603345b28eff152206e479d8d4e899f27c45388a350c92175c2e98a91161e12dc066862d0c56269476b8b6510c6225c26788d1110e04440ad81a8899f1b3c066837f1d6a3aa40d4859d099e04444428eae93e7056c308488385d227cc3d58b411e5a2bfa25bc045019a0dfc188892b1106233445f85c5021a0cd46688e8d099e12dc0708ee89e5f13042c384f89e5b0de479b49f385d20c4407787ab03d227cc2eb85d315223cb458749f39e521b0c0f489f114e228d4413831113e626944d18957119a31fc78788fd0cd619b479f8f2f00a60d8c1bf8a91037234c40914f3f83d227c45388a350cd219ac3368b331e5e1b641b187d293e729cc4f9882707761fac6ea87e7083e2b64395872d16760e645998359044e3cf651584af095206dc20d829d17253cb61bf80cd17cb134c5f24f2b8fce1cb45964f298f562d02174c2e91e4f2aa4791cd1b154d32ae06085c485d30ba46558f3506223caa748cf2d1d1d32ae1748f27195603bc7488f231e513cee2ca86649e731db411e4f3383d20c447468eb5066a2e2c0648f0f1cde3cc65d588769e53184c3128b1b1c262ce479885e89e4b028c050877c9daf10e4769c7350fd13b060f48ed29d233c8c58681e90d9e29b451889ed0622134c74889a512ae24ac46688bf1e1e3ab42e283e70cd619b43848b889d232c342698a6d146227b418887eb0fce10ec21c872b0e5a1ccc5b28b311e72137c2e38cff126a39bc4948ec09c6b029c055866699572cfc58583811a750ba67488f27062203bc1748f291e462d1453789ef0c26189458d81e919561754547837f019a0cd4464889b0cd22ce459885ed0bd215242a1854b17f61f845bd86f102c604fc09d8663130a145c71b8012995729bc4f78cab0cba16cc5fd8ed70fc1212601c80350b9920f6434885500910ba67938f291e4a03bc1dd883d1e462a3c0dc884905d2268a424ca6f13de1fac3f38e35083e1cac59c8397095612bc20a8b93058e28aa174c0ef1e460c4454785d509fa255462888fd109226944d388af12f20ba2622c06512490ba654781b914da28c44f683110c921b0c0f4866b0cd219b47878f2f06c60d9c1f382e91716217442b88a7124620dc02480c9196a0cdc16e83dd047e12ac109841f0106168c6a742e985d21c243bf85950ccd0f9e18883e718893cbe1888e8d1d6a0cd45c4cb8910b93c3e26a87071d59212607781b914da28c44f6831107761fac3f38e35083e10ec21c8733072e2d9425583dd171d20f6188837f107a3c3c3f5483d90920dfc188883d1e1e1f9a41eca6d146227b41bf83110e663bfc06686c303d20cd446788c9175631f42e580e1107921261bf88489e573cac7998849146229b457e84271e5d3cce79a8b3f1a762c2a795cf351e663cdc7954f398dde1a7279bc4271d1e3a143f54f33967e2bec58586d112d53cc62a485430b793c9e0778f271d233ca47988f351e66314447a8e909e6b0e041bc8afc9e673ccc7944e9190923a42799c84914162bf2798c4271e462bf2797ce9107be3cb647b88f511e623344718bed1d1a35bc5e8c3c317a20f02747c3df1d1d3cae4248afc9e53)))) (q (q (ReplayFast.packedGroup 6 0x3e3e005800d001e3d247c6c7ab13113e2e3348cfe8d2f0ec434b4f89801e003400585d70ba625ec4eb8f8589a6358a7a4c9cf0912272c4f38f49138e3e147c3c7ad13dd3e164e587b906c60ddc4df86970baa3dfe70489d69e93003c006800b1efe3d247c1c7b913093d267bf83e913ee10dc18b800f001a002c7a485d712f63e0607380cd19a13d264138f7f13ee10dc18b8f49001e003400583af12a20ec44bd8f7f062e283c4648b7d17513d261f487d31e5a0c844fb800f001a002c7a4801c8d2f00ac01486969eff00ac014836306d20dac4df89ef1e83175c34b49e78c0a277a244c9e709123dfc225845308aa02640068f409eff002c006800f13ce1fe440788131ef73dec4c24f7391be0d42244c9e70912272a79dc48d0cc137b607685ca89130034005800f091225f43fb880f1ee51226015802d10021fdc244848f067d279e4f384551e7637b44e3800f001a002c4ef87af1efb18144c44f7b9a3600727bbc1471eee17ca79dc9cb1e76279a7bcc1470bd93dde37b83da9eeb13a46ce4ded902a37b279dc00f001a002c79d8f739c3a261279dc455001e0034005880f0ff618e431e8a238f56288c4c449e793ce3cea7b8c40307a53dbe1fe83d29d6f0b341844621884a3ada21dc43b0c410566240815908f53db640387f69ed705840ad847c83bf18ac0ef48638372198433185d510c53da63ad80989ecf086c226835e9ecb09ec37d4f63885a0d327aec029005a3d727b0c63717693d7e31c80989ebb0c141304d398e9a1d2c04c42438cd2082472188d711b62554458891512ca19fc121850f0d1e1c0c16e85951a713d6e335866d106d39960f48e6506693d660378029005a097413082c906153d5e007800d00161b4c370896d1a3a25427aac6a9001e00340058827101a208c4e989f7003a054c3828b6f13c6265c36d8f5398a625427a3cf4700393d463888f4f8cd619b45c04f499e9207227a6c2ed14053d2e47f89011b393d2636d8f4782a625b2675c0cd19d624ca7a2c1e90d860bb45e888f708f53d0e38a86f893cf1d5c4f34f419c5e279a79fc69f0d4e3cf636c84f89e7702643aa89e69e6f112c40787fa9e671c1400e4f2d801e003400586d30dc21b7c4b689511dc2275a793c4d5099a2e0278ec89b13213c6e0158029035a03d408d4f1982363c5e0c681be9dd701cc03887269dd317346a9869088eb082407384e90d7a01146ce8939127a22c444488df0486043c23a83529d931b7c2994eb589d613b45b34e91869e398e46f87a89b63235c5edc0cd17b535061a88d410b89358e066892f925e17126a8c5b90a61353e25e84fa9a8b16e43334d0192c21a3a668c34f17432e8446b4cb987aa0a741ed4443861e1aac3348c87136608244a983f1178e2df43478351069a06042214c5b87c627f2629c3f106f207a45e84be1885a0c3c6b18b6e97bb36ac4aa897497a3255c4668681171f1e9c1984b7f831a06ea4f9c4d313833cc433f495f94be004c0088986926f19b418988be8ed30fc41bd83390ed2248e0f18b7e921736bc3f481ff1aa1232e1fa87110fb10d26336831311f9054e38286690d561cb40a987e706921a346b989611a12009c2ad8955132625dc5e187d91e4a1dd40b0829300ca15d4325892509a6168a1a4c72d02a61fa4485841f0fce1aac3348705124625dc4ba89571a12264c5e1867f17d236bc3ec81ff0ab6058414988cb0f6a22fc5368349064a2924522839306b1232e01c88ca92471cb40a987e70af213a401c87e91216061435587051e4a1dd443489210aae192c2d141538e5a1aac3348705134a268c4d389571a12264c4bc8bc30cfe2fa46d781530fb23c943bb82930386156c15981611716219446188a305de2dbc0f648cb9716232a485c72d0d561c1415f82b51b5e257c3bb48cb8af221ee0c28b6490bf0d3c15f83508edb087c1ce825c8ed3030c18a83328e1b0fc41bd88cd12ae0ce419880cb01861e9c18986810d061c3c38884c917011c2e009801500791a5e0dc81248d1713942e345038e7a1a7a27fc715167112de2db866685d30c0c3d041c981de0ba40ab8aa7039228144e08a4107d20c4478c87eb1dae22347658997132223345ef83c1078605fc0428b65117a071419b80c91cde22fa0e4caa7140a270452083e906220eec20f8437084e2a5c54d8f270392175c2e98a79153a033425b87e50c56353c4cb8999125623344bc85c5066e3344386828d1b66140c3bd44b7819a077c6a7899712563b0a0efc73309ca35120e4c82707322a9c4e18a430faa1f4c1ac81ff0e0a1f644cb8d091b5e2a8c11386971e7a2a920abc2e901de3a440ab81c903be0fa418884ff096e028c05086c30e0a36c43bf44ff90f6234c382899d0fb112de1f4831103d21b0c38287d9132e26444ab88cd18fe2f7c5f6868107863b5c446817f109208e65c78b6483bf055c3f281c907d20c443248a1f1d96265c4cc899112ae23344bc8bed10f607a4361870507ce3c9478788cb04723ab45c5857509a6248c2d141c982ae28b44f48a69039212dc2eb8a8d06fe077a25bca6913d228b430981df06f20dfc57d8a8d104e27ca0efc3e90622077c1f483110fb218343078be11716283c4648bdf17da0f041e187e9111a05fc15e8b6483bf265c4c888cd17be2fb45e58e8d17a107265348a2d02ae0fa418886490876) (q (ReplayFast.packedGroup 6 0x25f461389d306f20dec4e189bf1fb225b47ae8fe318763f76372897e9ebb08e4036802b0052118c78d835702363d740904f1b80de00a4016825704ba1b847e74c3b8d5e19a411c835b06b2037c0ff84e91dd1309e04c893506c63f5c4f7823908a2203c1ad80df1fbd2f9611c836308a20d641ad880f001a002c00787ad12fa25ec1bf89c31fc6093c257818901f10266006800b001e0d8c7eb89ef0f5a25f411c8be513ee30ec4c68451101e0d6c613897b06fe270c04c81970ff5309e11c8363001a003c0058c3b131a11441ac880f1e3602643fc800d184e3f1269cc2391e3611441ad880f00de1f4c08b87f9095e34e475b409984720d8c006800f001630ec4c6845106b2203c10d87fb0ff2164404c4c3b801a002c00783630f5a25f41bc837b138626fc7ee8fc10fa61eac2eb89e713112f96006800b001e0d8c7eb89ef0f5a25f411c806d005600a40168be51876274c1bc837b138626fc7ee825d1fd30d5c08d812103163d762eb81be98772f94006800b001e3f5c4f7823900da1114226844f029602643d589890c0a17ec4c089df187624fa5f2c00d0016003c7eb89ef0f5a25f47ae895106f20dfc4c689bf17ca3e327aec2391fae27bc1b1835906b6003c006800b1b5a3f7410d896d1eba00740a98f8c9ebb0034005800f06c61eb44be82391eba274c1bd89bf0f5603d44c4809916de1c0c2fd8981127e3f9e2a487410df13f960178029001e00340058dbf0b9a277c26f84e912fe174c2974fe386c608e41ad80df1fbe3f064058fc09fc30d8c11c835b01be0034005800f0f5a25f41bc837f131a26fc34b89df1b7e27dc4078fdf9bde172a7eec00f001600347ec896d12aa1b84372801d13ae3f6e6628f8c9fb308e4014802d0edb1b6c3b64fd786c63f5611c8029005a31844f18e4f1386087c6b0825c9fa708e420f845100b627da7e8c5e90b221be20bcc7550c7620020bbc17702f21faa7e7c2cb06153f3640087870ff53f2e22d88009f930b541154fc7822e03e27e2c2d704553f0e17683f11b653f064078f589f7f11ec3ec8fbd932623d27ddc22b06c13ede40984510ff13ed615f82b308f53e1e18d88fc918b22a44624f5f8ae21692666c7af13111dce3b984829397066c666423984723ed21a5c6371ebd08e611c89c70696274c4e583711f0d3ed611c89c70f723e1a7d3c2ed0b421df2135c3ed06620a3423d41d383a60fb413546a5843a1a9211cc34b13a608e44ef8c8f13de3df6007800d00163df27d1c28917013e7639f88349f1f1b5c34f4f69861e0d94748c4211d2138ee13d83da984f1d647b44b97859e1bea503c8a9042125be16c846c84733e3c3d582388e7709ec5cb42399f1e08e44fb880d06420d2c037806d001e00340058989083a1cec1a589d3139601b4007800d0016107c21089430ff60f543198e3a8e770d2c4e983f11f1e08e44fb880d001e00340058f9d137e175c7d183b312a2272c1878365005600a439d847d0336047461386608e770fc447b88cd140d08e67da800f001a002c7ce89bf1f1e175c7d183b312a2272c187834b13a60d94190806f00da10b47db8989083a3ee44468da304721cec1a64239937226c41f8801f11ae314411c88fc8e77003c006800b1f3a26fc7d183b312a2272c10489b913620d2c4e9842d1f7222346d1808512de1fa41f88365005600a47d3811d033611f447a899316e21cea7dcc3f1085a0c3c1b289a51356233446c885106620d341198fae9f6f1eac7c74fb5801e00340058f9d137e3e3c2eb8fa3076625444e5830f0696274c1b2842905c208141a688d911ee3ece7d78f8c9f6318946874faf87e211ea7d6c3f11f193eae1878365085603b41a74deb87de37aa7d4c63710221fda345c62b0d153e9e4e5830f0696274c1b2800f001a002c06f80fd031e0d3c0ca842107aa250a7c7c00f001a002c7c789849f4700ac014800b024204940c480fc9f3b002c006800f0696274c7ce810713093e76007800d00163e747d0c9df1efb1eac7be4501819a358c19988c911a231f444385009f3b272c073830f0696274c1b2800f001a002c3d5898907e203347c48ceb0666184c46488d116fa221c1a7810b085a066c4fb8f93901a19821a5c00f001a002c7d089ef06963e32732c0cd1cc93d26007800d00161b7c36c8f469dbf043466a83509a030824680434b9f4227bc1a589bf17cb18144ef86978bae1a5a244c8251dbd0d2e4e5800d0016003c7a48fa113de1eb44be830f091227dc2388369019a3e8c4f18fa912a2225c4bf86d906961c0c38289eb13021cf47ce86fa912f07a45f2434b861e0da406681e9066a23245be8f93119a265c468888717da26e44d8801f1f4e232c617820507ee181430688451716225c5b281a9069622327d4c0cd06d20c3c014802d075e1b6c12e81ff0c0a277c41387d30ba6275c07384d31a813e9e4648b7d01ce0d42617cc2f0fb13e8e0a989eb1f46270c1d78fa58dc23d727d1c669019a0da418781e918520cd27d0cf490056003c006800b005a3e3c4e383fd067e0d8c1d08f9f982a25427cec27b0e7a3e6e114869e9f3308a43534f97887e0d3c0c187ea9f2b1c3c2ad8eac9a330fd468c4f93887e038c1a74f8f9c3a272a1fcc3f911d721144754c91903e32427a4c9cb001e00340058f4913123e3c4c287af1c3a25f27c8c6c50f75) (ReplayFast.packedGroup 6 0x1fe2173c8050ff104460228eaf1ebe142a00fc06d001e0034005802b0472007c4e38393130a0e3c7cf406f831e03e2017c7850cc500a636b886a803f00ac0368239001e0034005801f131a0e641ca8f9f1309007e066832101fe01bc4f1802b00da00bc014800f001a002c238801f07da15744678c5112f222c447a811112a20ee417389ff0fa2277c4bf85d30db214cc2ca85b90f7a007200fc471019a0c8407f802b00da003c006800b0d2e08c40f483b9003e24c44698fad0671007e066801f0b891f4636484d317ea026200fc69708e200ac19080ff04620ee43e480cd00da1a5c0f4806f13c611c4015832101fe08c41dc800f00160034269897f0db2007c4ba88ad005e00a429985950f7a27ac2dc8fa08f7b07a403789e300da0bb4361877d047a1cac426401f9372007c4948c51066a0ce41f785c509aa26c234bc9c30223003c006800b047200ac1ce8f5480df00ac11c800f001a002c088839d00dd15761f681eb06710446007800d001601bc3de89df001e003400589510d2e274c015806d04720e4c1cf897d12f603340d1855d110224d44a4811112fe1f44302861b131227dc7ae88031bdd1f46015802f0052171c32784df0b2a14ac3e8852c8f7b003c006800b12a21ac434b89d3005601b411c87bd13de0e4c1cf897d12f6033468f4f0981ca189c2e545538cfe154c29b4d398d6213a42698f089a3f07a43588669005e00a4007800d00161eac3e4898907e20ce44678bab190e2f14382897f13d62f962dc8ec88abb07a44aa8c51190e3bd419c8335052e0fbc2ae49e787be0c444d9455d9372007c2ae89b1899a26c442e4697805608e4007800d00160e64037cc61130900b63158c6c805700ac11c800f001a002c016806f13ee114434b8be5001a08e42288359101e279c36c822b05ae1fe24f3c80f047211441ad800b1a723f4a34bc239005601bc4fb845106b600b40058fd513de1b947e08dd91fa501be7ab802b00da003c006800b00de3e0c007800d00163f647d28f468cf3054c00e406f9eae00b4015806d047201bc007800d0016254433c801d02a6278c34b89ef0f5a3d2468f897c8d2f003c006800b12a219e400e86c30d2d225e44b822a8cf33d5c016802b0cf227bc24485d313cd3d5e036800f001a002c4c487ab1f051a5e03687bc805b01b4007800d001600b435486970f7a26125cbc14b0bd9275e13f86fa912f0b5c5cb4697805a00ac03686971efa277a34bc00d0016003c3d6897d13ae1a5c4bd84d3019a2fd4007800b001a1a5c4bd87ad12fa033426986a91eae007404c89c31fb23f6c4b6409983d2225c3d38bc4805b275c015806d001e00340058f7f13de1eb44be802d12a21b2404c84d31efa277c34b897b019a171449488ad122224b45d58f588133002c006800f00561eac4c487ad12fa00b44a8806d047201bc00e809913c6347e50f8943088a26b41ac82270612347c41389e69a3f002c3e984af03123f1a04cc00f001a002c4a887ad12fa08e434480990f56262450f8153128627dc22287f91f8a0d62016c2390052003c006800b005a3f647d2826112da007416e86af01321eac4c4870502a633144fb895508a225d468f4f5983d2003c006800b1d5a3bd438189e313021cf4753869f09be07fc282823d0b2a0b743cf44c9899219ac34149b19362007c18a8313106d00ae007800d001600ac7aac67913092f965f289848f331e641304f538c4a172a4e7c5b10f351da60d1810a8cf301b43dc45758aea16921a5c855008d00ae007800d00163e347be89df001a002c00787ad12fa274c036834b13ee00ac4118f55003a3d644e786c312a100ae03689d31efa277c1a589f7001e0034005802b12fe174c7a487d2805701b44e98f7d13be0d2c4fb800d0016003c3d6897d07e226e44d8801f09a600ac2eb897b019a1714493892d126224ac63e891511a6265c345833916de2dc446586790c1a183c0328769124a1384796c5a50a0900ae269800d0016003c3d6897d005600a43e986a9139e27ac7ab86d312a6256c4b68c7d17ee171406689bf024213a46b649cf801e003400581530e0a2dc44f189971fb23d4a1a5c00d0016003c3d6897d07e220341a589cf06223e243e98f2d003a287c5b889c3132e3f644ab896d198a3f721a5c23908b61fe41ac87fb05ae0d2a7e9cc4b0ff53d7611c841f08b6165c4e74f1b88622e3261dc6250fd5309e40287fa97cb01b411c87bd18c21b1c4f18dad1385242e30a85ca8133003c006800b1036203c4c4815313ed01b604c8997132231fc6848bed1fae27bc4858c2700da1a5c5f24c2786c6003c006800b1eba3f844fb89c31fc63f64372896d1876275a5f2cf1b00d9242e006800b001e0d8c04c89971fae27bc3d6897d047226445f68d0918fe25ec1bf837b138626347ec8fa517ca25b400e890b13ed02661b18239001e00340058fd713de1eb44be809912c2268c61389f71fa625ec1bf837b138626347ec8fa512da0074485c72d12153f4e61389f70132268c4b089351fae27bc7ae841f00da1a5c02d89de9e373f4c4ef406d801a002c00783630f5a25f411c806d005600a44e9837913863fa478d4f5d801a002c00783630f5a25f411c835b06b2037c0ff8dbf13be1a5c4e9837913863f644b68fe51b5e1b844f54c27813224d4006800b001e0d8c7eb89ef0f5a))) (q (ReplayFast.packedGroup 6 0x2a440b87a10f5a20ba49dca731496067c521836d12761ee4537493b9496067c521870319ea20e61b681e9061e0fc46958b6e902f1cac39e87e914c6269433486b10412258a0cfca4b015602a40cf8a6b128e1cac49d8a6f0dc21e8c3cf88170e0629cc67a842d1072265c5b74b5d8152029413081d504bd25ce130825f03aa07ea49dcc8b1495019e04380671276005c13e814a92770224034893b029209fa4a3ca4b128e322c5374947949610b43f4819f14d61b84525842d134a33d441cc8d9119a02a40528365061e32f40ff825b04be07741d98d15147d067e525819f14de0dc45ae419f949601ac52f861b033e28fc49984e598fe11de4d28c88833f01ac52f861b0462292c216809b136e03fc1d98fc10bb2295c2d086c109a613944a38973121e067c327850f08ee011c3848e9f10ad13960358a5f0c362fb463e87ed1982171c3958a6309be1b6c34e419f80d6297c2d0861b13f6026c4a3897311e6243c7b5864f0c06143c282819f008e139442a883910d21cd43be4a4f85822d924a2c6251981140600b814a80d7140403585d70baa3e8453746cd8c5a2d92035c6cd14a638d4413806a91770d8c3db46cd8a0222ec2ea8a570d9a29bc4a28d370f6922ee366806b80d629ba366c0a70a02175c45d8a730d9a29dc055865f0c261eb4044808701163bdc527839f0766292c5218fb91909293e05380a500ce049409180b901b5251628087b90f6a322c1c386a914963eb4521483993f6026c4db870b85ca1c2a366c839101a29bc40a8a53102229ac28087b50d521acc3668a631486322c7d68a4a8a03140453b8945107322ec53980ab014e3f7c3314501928a38d405580a9014e140453586630c2620e43f3872b0f46293c51f85d30dc21b4c52b8a4314c634e42748f65121d20e605580a7128a198c309850114d638d44d2892b18fe172c2e384df1072174c52b8cc114c61b4c7538a66907328fc05580a514de17843dc87b5020a1aa441c85c4949f251471a85e114de14045358a3f0152029c08387b90f6a294c1b186a9095e36d420f872b0fd1140651f850114de1ed43548cca8a031d9c45d8a73128a38d451f80ab014e174c3318a570c26351c5318cf114a61eb405480a70112021c0458ef7149e292c0738933061e0da449e850111be0f746ae8ba8949f022c04480871dee1f8c05480a719da0e640e48a4f095d33c651f8a570c26351c531808b010e02243d68ef706f6033467b8a4b19da1f445214945947e22ec539894514de20344138a7714a633c45258cf519ef0dbc06683f1061e2e847f54cf1928a29bc4138a53010e022404588bb14e628fc6978a6319da290c6788ef7019a33dc45d8a7310463f8267bcb6f132e233467b4cf1928a33c2697c8bb14e62514537880d14ee208c0a98a6a928b28fc3dc838906ee294c525882914d634bc3da462f877e25143174fed81ca18b42e54d2f8152029435486b30d9a34ba665c7b90f6a332c3598a6299bb26943f3457d87c61f622b9c5730afa1dd245dc8bb103229bc40e8cdc9fd710b45d44cbf8a9617a245dce35197e1eac5378feb117628fc2ea8a571a463fb27f7c27f0e013fb6533871514d53fae3d58a6f197e299c38a8b5d14d53fa61bf8d62997f32fc67942518d4e1a7412886ee99bb346c535447788ee33723b9c7730c9d3f961b0825106b53f8e0a483d89fc31c145354fdf8112021c04586050bf6297c3198a5a9fbb05242f84cfd9b2e33f27edc36713653f6633f8fd792aa24d27eac31106fe26ca7e9c8fd11ae2ea27e4c0fb017d3f1e6e882289f8b03f408e4fc1814e02940438fa49f5b02a4052821f0736097a7d2c125024602e407e406b80d63e867048a5680d7358405580a500d614c42998f9f897a136a6a7c5311a9e14ca7c4c8ab041d3e0e182879c9eff10544e54bf386ba3f241ad4a0388420c5c5018bf30781101e13e86fe880b1014203807697231bc41548b910e493df613d83d305b21bea15ac2b51da53d9663e85c69ebf10040a0816e9ebb0c545c04f5985b211bc04a87629eaf058c0a64f5592ae23345c786829e931b5c7a3c21d0d3d134638784d09d9f13cc3514eb188aa1fea71fc8091c671d6c22987f89c63292c0098011002a262a6fac81f060a1e9215bc7e9111a05dc15b8b649bdf2bfc5768d8915b135de2dc88290ccd347e33b8b8e987b1cac61e497b947e004c00a801112f533ee1878f8a997b0c3c1b2834c97f7134c6614b9599f632f2385c2eb1719002e005870a9727002c7584b7b801638ca50bc00b1c7d023e005808e93ef002c6bb49ef801638c2046c00b011900f6005803c8123002c048403f801600fa020c00b008127ae0058a168e4b002c39249e3801637d2390c00b0e41277e0058bfa80ef002c03b49d380162e4a4e5c00b16f5271e0058b9488870d9c22149c38c4a1f9a4dfc29b04fd26c600589b0937305a4256487b8ae621ea4d8c72b0e5a285c4b649498c5a10c43f6492389aa1334491484d8b721b5429647bd8b9a15e42e54785840e3b3c34742978b96272c08541e183ce07845c041618b8a07a403684cd066a0ce43d3831502c21a0441f829710c108e61ca84451b5901b60f18313066900ae06687d0803f174c244400f8dc21f4a006c7531ec9002e005800f001a08e4015801f137e0e6c4a8839f130a01b460a46978e9e) (q (ReplayFast.packedGroup 6 0x1eac7178b33021633543fc873f167533563d58b290f5a2b0c66a8f4d1d6a2bfc2298e929d6b3d341ef8aed08ba3a4e6d5874b1d261fda66ac7ab19aa2cea6b8ccff0f5213b427588df1a7d33563d987ab0cd22ca46b88a770f5a2b0c63981991d6a36ac6c2845319aa2bfa75ac7ab1d2718ec7a24cd598e60664309873f061e11c41b28465012e0b4437d870313662aac3708d8119aa36326b8c41f0f561eb4561846308a2118422d8dab15fe2bb43a583df06221fdc2c487a911ce0f0459d82630e01042e3d58e2f16521eb45618b3316823ad40858ad91d263da46b8845108b63d226b8c7ab166638bc5948b411d6a042c56c8e931ed20f747b387ad15861fe43fd872b0eaa35c46d5822b032e37441ad8aed07323c3a749c39d1d261fe43fd835906b61d540cb8d209d273d9c3d587ad1586107c231845108b636ac57f8aed0eaa1fdc2cb861315223c147494f698f562ccc7178b2916823ad40858ad90f5a2b0c5558f69083e114422d8aff15da0de4747ca0b18aa3a3a7b4c7ab0f5a2b0c55581e91d6a2ccc7178b291682042c56c8f670d561fe43fd872b0eaa35c46d581ff0456065c0c9835303b20d6c4b083db06c631446b78aec9ecf118461b410b8f561eb40858ac29e9b115422f8f4995fe0f7c5764f0f87be2bfa732c7550fed30de3ab87f882171aac3348e650ff61fdc20f872b05b21d546d5845508be2bfc576810b07be2a444fe8aab1bb22c3c27484d30b4230dc3464e65861e19a43098f0f09da13ac73288769e730ec42554e658c263c1458786ab0cd229c44f88bab1162259473289330b962a445d88dd90d1e2aac1b381e91e72321a732c93d11be399420f87f90eae1d546d5863d1e8b17d458e4e65861e29c451a89f11a7e1d7c1b38e649e1f0c3c67f4e659cca2aaa782c6ab09d2134c2d0826584ca330275ac7ab167533561878ceb152237647ed8aaa82170d9418780e7019a068c5d48cd5021539966ec8a909c5f1eac599880d1c2238bc3fb82d91cca36ac3aa8b3a9d2737645874297861e039c0668369175223744438901052d39964068e2f083e1eac3d68ac30f661154231818b08be2bfc53b8aed1afa0d941ef8e591f022a425d0cba1175139662eb86609c6b30a45054e2f8f5619a453889f10f5a2b0c3d986130c6e06646d582af08a6118422e8aff14ee2bb46be83651ed20f7c3d488fd01da03ac46989351ade078c67a85c69c231eac40687f90ff618dc31c8dab0eae2cea6d5c0670026005400889889ae3019c30987ab166619a41ac8361073a1f243e3839f1556013c62586b11d0200645878d6589f6357629785310ace136a69ec195177534de40687f69a5f01341304d2b809a097a690c2d714d7019c53544438e0a110a0abc23102ad33e61bf8cf883931f8c0e4408186420202682c36f1fd533ae1878cea8ebf0da46b2475d8eba025c3af4cfd86f23d120abc7e302ad0266364809899f31b2473241e1804a0782491c025124511d61b6847499eb00e475a41c986420722040c7e301012f861b28be099d70da46754cf3813e3c12678c9e11d25279e1bc89e699db1b0c7874ccb8b2238ba4ddc6b11375329e3a48f4890f7028c43d4c938e9e1a9a644c3951ecd316614581d098af0b3c72c49bf83ae26fa615c96d17b31d54596496d80ce004c008801512d92e561bc8a1e931b019c0098011002a26325c9cbd916b901be05e806e96bb019c0088015002627aa53bcad90f562b5a539caa9043e2cc2537c06718b129ae0098b9294cf36fc5a44a63911224c252fc4371c85295e1f88a5386ca3482525c45b06b1291e0228c2b1a29290e3988ec4947f0fa461749fb819a0da419949b787c63d324b4c3e90fb123ae2168cbc88ef3dcc4b4406788ee1eac03343fb91d60fea054cc570a55019e0338d7080d709f437d4067815229bc0358a3f00ce29dc35486ad0d7e1b1c5318a6b14863eb44098a4b1916294a054ca6f00ce29dc6b886a90d7e2e5405448fb842e0d62071c01701b502a60548a6a8157179c1ea40a980ce29dc05580a90f461cfc653406b80d6297c47d80e292c71b9429948fb99f233ca326c30f06a1067e26084f8811719b40e186808113006c27c408788a232b2034c7451925019e0458089010e258c77b819f14de301c51f87b512c6067c537806714a601a435486c714860eb432688fa92c71ebc23bc47714e524ee3958ce090731c3c5c648179a161fb223bc06b0c0a297a033c06708ee1aa40cf8a6f0d8e1ab435f8a4314c629ac69e886a8c9b2d740fd4477833e35c21a9c6690d1d0c6e0fe81da86330e7c07c419f80d6297c3d580e38c0a29ca053c38718290296384885c813710b433486b10412365c347406780ce1eac525819f14860db460a8a6e80cf292c0cf8a4306da10b40358a5f08e21f8c05580a914e624ec033870514d6299c40b879f0f421aa441787cb0da61f3436f8a6314ae19a4104864d0e6e1ce423b842d13f6029c052809b136e23646848f6306a61a4418c831b01be138c091883f147e038c436464d8da633f4531406794ce021c044808b00d6297c5258a730bee296c49d819f14860db4216883914d61b0c4a3872b1a0a1bec2a580670c9a321430985ec8c9b0bb44d389ab12f221446af864d0901251e7088daa907301ac5258a73033e290c41c8a47127610b423887e30156) (ReplayFast.packedGroup 6 0x15242a185ed032229bc34f87c50db216f432e500da05236ec3df869f0d3a0b5413287ad0f562b0c2fd9007156e161c80650299b761eb43d58ac304ca2aec0a98ac50fee20343d58efd158536ee3d682651b762b14814902fa01e1fea814c7ad0f562b0c6dd8ac5101a3bf26ddc7ad0f562b0c6dd8ab3157a4094382826502a62aec3a88ef720522abc80787ad0f562b0c0a98abb205b09943d68abd0f562b0c2fd9007156e17b42a5818f20570514234808ca0531eb43d58ac304ca32142fd89a3156e264c2f6857d028e2ac26ddc7ad0f562b0c55e90250e561c141329029158a054c55d87511dee40ac6dd87c90f86181455c81b10cc136ee3d687ab158618143f38ab91346209c0d889931b7612aa815c265201d40a63d687ab15862af481282650eaa203c7588ef6a04f0e6481150258ea61d5c3a18abb158a054c55f5023832e06641ad502185320c1a80fc0670caa06dc4f187a0a03b086c656501b8da6402a80cc7c904bd405e6a48c350af9405610c825c9fd7134c7f55013844e1a7a808c8fd13461fba132c7ad0f562b0c3028264a01f0b643d687ab158617ec8038ab70b1640362f681911ded09961328ab8a017066434f869d0b1a29ba804c86b155d401e3d687ab158617ec2f48ab692fb019c0a48141028e15242a1854b1dee01dc4be82791ffa1bec16c8e39054e0f4a7fdc9570f5a133433f88750d52137c275869d15753f660e782689e7f18b43f581810ba107463d682650fee2b140e887eb083e3f620e8c7ad04ca3cfc55b85ed024e17a43d58ac30c1e18341578a45138a268c4c988e31ff6107c16886fb0e061f647fe8ab10afa0fac5598865089a22f4557831711fa07441e44ffd80ce152c2a18141029201dc5c8808e9ff7268c4718993134a31fc3d682650fee2b1479f8ab70bda17a42a18ffd024e1eac5618cd515623fec559857d084e0f8c381832d07893fee0338ffb095612a40db82f700ed3ff6033816713a609bc03b4ffb87320ec4557893314f53f6603387ad19aa2ac46ea8c63155e2acc1cc8359059e0b2425484af02d6274a79fc7ad0f5617ec56142658f5a1eac5618265158a18cc7e442658c263fec3d68f3f15761eac5618153157e208c1328fd91ffa40248038ef6a01318c47e450078f5a1eac56186351f913ff63d687ab1586054c55f82fd05962acc7fe879b0e06400c66a8ab1200b15f461a8c62a0071eb455e5001932615f27fec7ad0f562b0c0a98abf058e1e4437d8abc9fb319a43d187a10d521b7c3818ab509a63f6466042658b2a16e455a84d309d21abc1324f3f9ff6184c3d68f3f10461b4c34f869d09be16347fe86351dee329c1648a950f4616542dc8ab509a61b243b74ffd8f5a1eac7e48ac29e7f1eb43d58ac31ff62af479f8fc98bf62ada79fc7ad0c2618c431a8ef71e7e26445f687eb083e33545588c631baa2acc557822707320d6279fc7ad0c6218d477b87ab15862afc38287d907ba3ff438086fb0bce150c2a583d90e522ac403882a9054a15f45598fff12fa3cfc41387ad14de089c25681b901ba3f227ffc22303b53ff63d687ab15860b3c13d82d1058e1a7c55887bf0f8e15f42548ab29ff71eb43d58ac30b223fec2fd8ab70c6a3bdc3a98abc9ff7164430987ad15763ff47fd8ac50c723bdc3ab8abc9ff71eb455d86690e561eac5618153157e1f9c41189a512ae342434684df09d22ad42e986df0b721f4c29485311ff6131420c867f0e062af43d287430dfe0a6412983069ffb184c35486af0d561ac455a8abf152a174c4118dd90fa629ec1ce83af155e2acc4998c7f134a3ff46428ac49ffb164431c874d1ded3fee1cc83b1075e2abc53d8a95041224cc6a9868e9ff33fd455f4ff78a9613e27fac73d15793fce2dc85d30cb93fc626984e91fd71abc6b94fe18dbe3f827efc4551fbd3f862e985289fbf3bdc3aa8abc9fb72ac418b8aae9f8318145614cd786ca335a7d6c60515e93e865748a9915ca29345638a1108853e060f48a98946728cc54b4f7386ca0de454b4f69832a11927a6c70515d13d2605e814a9e8b019c3fd8d3d0fed352e36084d31a953c3e35786ab161538be55f8abb198a2ad23b9c0670022002a28ac2d10e01042e28a851b0ad902b63d587ad16662b0c4f88a3514e238bc594810b10162d0405685f5163a3c3c3b98b0e9e1f1eac717810b10162ccc0568b290f7e1f042fa8b1d18f6074c29485e90b0e130427d4eb584ee0f4a63dc5e910df15fc2b085be8ee71aac33484e909a616842828911121e181c3018955125217a434185c50a6a078c0f580c910de2e020e9c4190bd102b6405880f0f821f0c3df87f30c261eac5a086ab15fe2ca433487ad15863c1458781d301be065c2e58935127224f463f895512523144458888910a2252c303876915223ad40568c7b033606fc0b5816307aa170c576867f07be1dca75ac36506f22b645558359009a086c7208daa98f702b40608e01024a2aac0218c7a815b065c5388a3513e21714036855d0bea180c2668b1d02c2217431d8aab106e36ac05680fd1d27086c1ac4769819a0dec3b441d38f561eb456189f1146a29c457f86130f660d6c0e98a7699ab019c13d8724885705b420e41d386ca0c3c3348cfb0f5223f46b884ed09d6234c49a8421085210ac2e5886d010a03ac5d8883f117a078c0e983308217))))) (q (q (q (ReplayFast.packedGroup 6 0x410616b8228a07f006400b84db00ea07ea81ec72d102e36ba81dc6ff0df20b4c13f4d9585d6365281cc0670026004400a8942a06f0b4413f503592ce240430d8cc0a05b082435e8690801f0ebc412800ea013161c260854c9ff3006c2a3828090cf019c2a18d9900ed04a636d869e818f2e2c41d80c70252219a7e4c75b10013d260c78f488f2719843c9865e9e5b05041ec4d2b8dc634aa76cc377155d12660e88ac10f6a126481686bf1ff22aea74ac1990da306442f6449983a22b043dc87b51d2a1b443818ed915723c441b186a903a22b0424c8ac5083e402c34f869d201220a47e48ac31e5a2abc7248377060a29ec3d18db50372160427c84b114de13041ee81910be61f6455b899117da30ea796c6a90d3e113c7968a6ea0132d348048e4a9db31b440e88ac10f6a3a543028ed9158540b60e88fdf98c22b02368c1d115821ed43dc8e950d523f7c3688ab91e220744560900b0d3e1a7416a85811dee40b4227886b1c9540b60c881d115822abc7248b4d1f06207c56185f720591b4635485b9156a1ae43688abb152a21ac5578b4d200f20a47c14fdf83a22b043dc87b50d521e6c3cf8493169a392c557886b1e23318455d4e9583a22b0435f8abe8933126455e47df860a383224cc1d115821f7c3fa84991ac2402a24cc7df093216243fa86f90c6e2ae47888e9515853c460e88ac10e2a2e065a587b489331f7c3fa81d115823f7c24c8aaf169a2e043db47df8fbe12643ef8fdf155e07445608b4d03a22b047888c1715751f7e0e88ac11e222aec3ef8bb516b22afa7efc46308c23bda788c7df179e2afc5abc1d11a362b023efcfdf08c6118477b87df0eb23cb478847df8fbe07445608b570f693f7e7ef8aae9feb0fcc175847a9fbf3f7c0e88ac10fbe2afc7fa8abb200e0744560845508a63bdc3da86a90d961a7427a8ab49feb07445ac8ac09fbf0b647ef8ff4a05f06e43324ff583a2401c56047df8fbe3fd45615007969a1ee27fac7f710223bf2796c6a903a22b0434e886b09ea2a543688ab49e2307447884e958bee2de455b4dbb8e961fda5c0c1d115821aa4356900b157522ee37187a48fbf1cfc55e449988aa114c77b4487890e3b643f0448780ce07445608dbb15761ab43348a45138a282420187df13be2ac42a885b7117606e40d88487093a126453d87a50f421cac796865d1d2a2abc1ac81ff1a420d4c2c589610ada255449484c50a4619fc34184d9052a12cc47e85c5063a0c7c0af8b809d2b074456086ad1d293cb60e88ac10b2234841ac8aaf1d2b0ddc3dd48bb80ce277c2db87df03a22b046dd8abb0d5a198c74a87a10b2222ec257900705b23bda74ac06713be16dc33386630fbe07445608abb0d5a0bf418284971d2a408c77b85910b123cb42b685230dd936ee7fa8dbaa01f0664331500780ce06c425884af13be06646fb4dbb9db23f246dd86d70d521e843f082fd0806121424e84970cc6074456087bb1c92408c1ac82251dee332c55e4dbb80ce1e3c6dd4fc99db23cb6033879b1b7716dc4ef87e09b3304ec2f642658e0616543cd41d18f5a2af41328dbb157e07443698ea70f562b0c3029007201e2ae426088231fe613e20e8c7ad0f562b0c30287ad1b762afc1328ab9104607447f98ab492fb16e432e443980ce094c02741d18f5a2ae455e82651b762afc6398ac5157619a43d58ac3148a282426986af09d23b740e8900f1dee05c421c8feb0cfe1ce4306895b077e2f5c4928f2c88731eb455d87ab158613a4357897d08723f224bec265200d10e63d687ab15861c443878abb157a09946dd8abf18e62b1476e8669148a2714504860f0bda21744be8869156210e439c8d98a01f09943d68abd0f562b0c2fd90070a922ada0e8c7ad15761eac5618abd04ca36ec55f8c73158a13a476e8823148a271450482af0e860744312862d156e0efc5b28869123e40d438086fb0e0640bc8078ab0a06b019c3d68ab7157a36ec55f874315761eac561826518e62b142748edd148a2714504827b04de2ac481787030e1e1c4437c885d0a86054403b502f89d21abc26986690cfe2704306895b063a0c7c29b8871107540b62f68ab69df315fc77c502593462dca807c97d0bd936ee3d687ab15861c143b38265157a18142fd900715722adc2a485430a9617b44be8ab1205e2b140a98abb206a1b642e9900f0d3a137c6dd8ab3104e40dc3e9836307322abc2e68ffb886e0c5c6a14dbb8f5a1eac5618705205e2b140a98abb0c0a2ae413287670bf62adc55e90070a92150c2a585ed12fa40d42e9900f1b7618b43158ab1024e14d452289c5141215f421383e3132e26445f68bdf1dae0f0c43687a7063a0c7c7fd883ea01f1eb48178ac504ca401c3d58ac30bf62adc55e85ed12fa2ac42a4860515721cac812900f1dee40b40c38aaf0cc22dcc41389a320022aca81ac5ed09f216f481886a3206a34840c386630f82197a817c7ad0f562b0c3028ab904ca203481787f6a06f209c3e9839907622abc0738a7aa05310dc18b8354a01b03c40464dbb8f5a1eac5618dbb04ca40344008ac520521c143b38abd0c0a17ec8038ab9156e15242a185ed0a9625f455890350ba6401455988270cc207440d88ef6a06b16f4818903389f21a72818c7c50f7e1972806d0291b761d9c13287ad157a1eac561900d0c0a17ec8038ab9156e) (q (ReplayFast.packedGroup 6 0x1ebc3d58499169a1aa42924b4d969a2b5c1b28afc969b2d345aa45ef8a26131430986a921d61a9c3d690f08a4b1edc59c4467845a119c29285ee9437286c2f845ef8832446c35485ef226a449450d85e90c6243ac36f86d90dca2cec3d69116a26b10642f845ef88322ddc50d85ef2265286e00a80111436136a899c015226300444c0512f903e1e82233c4670a4b1eac8764467883217c42f484670a49444e36c9126a21f02ec8894525883217c42f4852501264494309841f098a1aa487686e5167a1fac4d289a312ae264c59d910f03a120be04980970c8914960499125083e118487686d90dca2cec0938e1b03a23e846be90b688cf024c89285250a460b2c16a82d9012e14843d087f30dbe119c88e864488cf1aa43f98b3908ce20bc32b87b706c60d7405e80f922260492896ce1b0fb144ae5b1857ca253054c59f512589b2137400c8a1a8a4314842b384dca217159c3d045138a2612f426c50f19af21aa488386e12249424e13b81da8637117422f8012845b442c116801b083e131435484db0832136403a84070a2617a40cc9093002629bc13b845d1c6e43c437286df22521ebc18d51298c26449e6bc9125967a1fac4d289570cfe448e70d8b3aa2430f342f840a7955a029c580511f85b20b4437d510b8036136c20c80732215447641487a0a217442c88dc199032217aa885c01722154466231846100254446888911781de2bbc572911582a62ba2889c165029544460778aec98730c4461c510f9c3625a47568a9882d30484091816901b53bce7798aa0a0e71144839510d81de2b9a116c22d012a106400b801b09b601cc885c14b0be117be31d85eea21326943f55107967a1fac4d2910592ae43ce6bc8683157a07a4552422d845a006c87991038dbe136287dcd791c363cae59b8b3d21f63caa880ca3514e22ccc5558ad915860576187815ca1ff2d2430d8b28a1fb054c30d8b20888729d451c8aad166a2b142218adaa1ef2d0c30d8b24a1cb2cbc2748b0a845b43cc872801b09b6106426c80750ace144c36c86e521ee18c420385f107a208b43d681fc845b025c11650fb934a43e64ab867e845b184c0ed822d088a1eac0e88b3b21d243bc4d18f2b111543de203875d0b2543d630d8b26a1e71064878c40721d943be3028b24a1db1aa4875c7b5167143a670d899321cf2dbc7d650e58c76074a871c40b00ed43865b4834ca1bf01dc2a189eea1bb0b5423650db831e02f407e50d99666435e2fd8b14a1ab13a42828bd711fd434e039807508354346414902e886b10cc21a8b649307004c4c144b7905212da867c5670ccd433617c90cb889a12ba864c3050dae097a863c7410e861dca862c4d70a5a1584261501583e2405264ac5b91929430e0608124a1831ebc56c50bf83e60cfa738c12b1ce142f620c852ca177118c31c8800a173064c1ed8473053a0a0285bc3e912d242d626783c2a1670e5c1af42e78e9a0b9a858c21b010d42be2308463002942b610d835ea15718dc7b650a985f2095a826c75920993e3e3a28f8ea14f152c37c50a58bf62bfa851c3f108f942861cd80530239427e69086a2a13b0e5460d509b888a0f5284bc21f072a1b5c84b509993be1f8284bc57b198d425616587a09307004400a8982a12716440cc82d9002542462278a6f071a11343b9835ca11f1d4c3a88772a11b1d1c3a48772854b1e8c3cd82a5060d22864508860a117152c81d508988c62002843c38f1b5942163a78980a1071d2c69045398a72164c2b384c2a103103c0de507f9da20f0a185c25f04ba0a84185507d871e3a4a83dc69f044e2e4a83cc58109f141de113846106b141d63ac875b0ee541ce41a87f6a0e3014c09148678c6a219a3b4c2fb0f3d0fe60738d1519d6181430386030ed207ac1fc4faf85920c22781c39713591036207840d00ed0ade2f685e90282150c03b415b87e223dc4cb89a51f5e11f45b78291056e056c7814d3f91b222fc3378d3e98ab11ec62a8330a0df0e7c1ce804e9be710246f9506da0da2a041b88a7ca0db0e241bb8ac8a0d72a2c1c48af896ff199c5bf865ca0d3282c3348c289cef1a7c73b86a284f309e400950678dba13e2832c75b0ff1418e3ca8660a0c310041ff8076a0bf102c2048076a0bb116c525880106c20e6c625505b888a0d6282cc27107a5415e3fc87fb05a61644008503787a240da82ac7410e860042829c6ad0d8e2a8a7bfc6c71555019e0338f7e9723019c5c8400b80ce002a5bdc06716f5285e0338a1693df019c4f7401380ce004a008c0670021005603380148e4b019c39249e380ce278a390c0670e41277e03389de809f019c027405180ce01425ddc067177501de033807693a7019c4e949cb80ce272a4e3c067138d414603383d307aa09d40a08076a09f1b543a3904d89ea1a82825c06714d6004400a801300821a82824c74500d21a7427a8a6ea08f0a9c0fd4ef180ce00547784d7b80ce18ec31e8d7aa08b1fe46908360a0872d0c2168afa9de72b3c1048b209bf30dc43db440580ce101269ec2ab05520cfa474c0670db214b429485d9009d1e0e03389cb0df500be3c1802e8f0b019c00a8ef28af7019c1ae86a31a7a1a7a239c1991bf105761b382090d6219a40f4868312a625745e38b7d1166234c1a98691069a0d443c2823d06620cd42bd8181051e11cc0ae886911d1) (ReplayFast.packedGroup 6 0x47940558df1240a2622055d20b045a27f46e291e501563f748ec91d6a417440c8f252098ac64142903c5f1079e1bfa902c63d02921cec89f42db842a0b6a901d13b0fcd48062f485ed0ac6050403b51ffa3de1fa289eceab227947f601e803f06c60dac1af898aa3f7051c1ed51f98b1a16443534e39a126088c009427184e2076a3b0c7fb0ff218ec71c8760a2bb457455551f7811e02440469138a3eb410c56a4e139052384a8f9caf7085a2b428f8c27d07b547be569842d15f147b65698c8515f147ae3d691e4a3d32eac4cc91e7a25a2cea4c4c989130f18144c351e58d5227f420c8fdd21da101c3da89848bd7051c31a85eaa127424c00951e3880e02448b8c6f923261d924fed1710f5627f28f0cae723bf0c5c56950fda36e03e287dcb3d16762cdc87e90faa3af023c048808d0cf134968eb8bf1844e0d625cacaad158a2fc458049fd972a45c426c86df0dca1b648f0911123c245c426c86d90dca1b7c29184db00e610642908b95045a131435489fd104e199c0dc8d2523be47767ed91dd23b63e82692c39923c527f68f0917109b21b6437286df0a46136c03984190a422e541168d2513fa475c8f1c35b1e9217c28f0c7ad22e1477e5778b49166a2d0c56d86690e0a0c5c4e051dd9fb62bb45998b4115562b0c56c916304121cb45b983671a19476e0e48abf15762a5453d8aaf04121cb41b984371a1a2dca62dca951a262aba4fecb3b18b62b9c0e4914b157e2aec54a8ab313fa2aba692d1931fa2349262dcaef166a2d0c5568b0118b62b6a8ebc7cd073e2dfa5cad17123ae2e548ecc6d909b1475e3d591709f433e845584eb795462bdc5058aba972b08b48b88df1098a1aa426d84d900e601d436f86e5172a203c3d687fb0ff2434c31e8eb7095212b41d881bc972b37c48e087ad17292fc638289e6972b46548e98b950c0a2aac57f8ac30cd207a45f88a0a972b2ca45508ab9172a2bd28eac6051675474e8778b40a32b46545994df1901a37c28e8cbd31981473e3968d489b1708246c54d4d96662d045948d4d161d473607a87729d7b318c75e87e6a397342c5b951c98f2e12ba8e3ca6b0ee60d7a8e2cae903922afa8e1c0bd00793b367668aeea3832bb48dfc60515c546f6572842715ed46de0cb91b6a37710b456e51b9a1ea2d1a8afd15f167946de0c785eaa2df45bc6a48ce115c53f462a48fd084df09bc8dac2f705593af675e8afaa367263481c8c631305462e8d88635231617b28d8c5490c6217a28d7cb2118ee2c128d6c933151146ae5468ad521ca3672148c77d05221dd21e3cab9199e2a1a15dc3c705760f0a8d4c3f115b9469e39f87fca34b095408d4dfb82ce37ea8d1cacb19822b428d0cb3b233f181459149b982da26e28cecc8b159d466e25484ad075a3702450c8a103d9466618b8ad6a32f2d7471b89eaa2e345c487640b9817200f28b8c41922e217a2712ce2515cd46563028b20a3271be416986fea3230dac1c18a7ca31f2b946ea8ad08cf300446d5896d002619e44c1517189b61064039807522e146365618ccf1521462e049876522d946260498764a30f09bc37d5185828a0232005c00b19fb086c1ac8361073633f28c1c75b043a1a9a8c0c15315a945fe0a98afaa2fb0be4254517b92d22ae28bccadd085a2b1a750cea1134945de0d88d769d4b3a941e0517587d20f1a8b9c2790df545c62f88e23002e40ea8b6c13b028a45b403b409b813638c28b7cb0119c22bd28b4c5e922d217c28b6ceb9011945ae5998cc1161d3f6e6be8fdaa2bf2c8c8af805a84430d6c1ac803d04421dca8b4c193221d459e3d780eea2cb089c1b0400b8022002c5358360a2c72bb421b8ad8a2c32bb42138afea2bf2b9c2138af8a2bb07a4561515b85fa1e828acc0110295455e3188592a2ab0b4416582aca2a709d437f515195862b643af8a90a29f447c13a86fb0dfe15243b243d187a217ca8a3c095228d453616c87f6891b12342478664a05f2054817514b87d20f8c5594ea191b21edc5758aa916623a8456b509585b242528a4c61b1645451e04b846ea28b00548a1c0132261119e87c89968887110c5a1422d845a119c20c86ff07a217c28a0c6df0db21d9250dce07002108b61168a1b08cd44a65a38b4522522cc250dc4192236450450d8ccb0bd1286e20c8a1aa2830b6437c4d75975a35d42f4513f802216247ee513d9fba260289dcb2d0e5a2cda85bc311216d44e63b18b5c9e77123c79d513795d62d1c0e48ac0a26b1fa459e512795d62b0418883c2a2432bb45a481c91585445e23a8a7ea2270c441ef83c2a20f441c55e81c915cd441e0778aeea1e3025c2324d759aea12fc0484f819f022ac2875cadb06d62b126b9c4e91ae53e661b58ad299fb02f407c4bf393321ed42be8afc96ab363c896451387e233f2233c41908ce144c29287bf21d917be0fc82ac8a4b44843f045138a4a119c20c911b0a2608b420f84c50d5217bc8768b5503a6184c5f990eb002a164489386db1f3143ae30984c50d52444c26c50e9802200725f9c5ef21da074c30984192236107c2228bf3002a18c40e88b3b21d22cf44d187ea97e7106426c86d90dca17c40a487c7007a2fca5aac22d0a4a43b42f78419083e131435486e10da617a430987ad220d17be20c911b16ee44ca292c4670832107c16c82d5088e117422b85e90bde))) (q (ReplayFast.packedGroup 6 0x115c7f3922287a335842bb86ed015649d43d78ac107761f540ae83d121c505765548f3503d22bf45988ad723ca0574104830f197a235c62892898b860cd20ddc613037646e2943c2b7081209d47f189851b8a3ae41e883d9028e25ba2bbcd610aee2ce2853ca17214e26121e8c45908ae488c2a4874107a21bf22bbc5770f612e0e5a28a6d146227b43068669170626946369282970723347aa8937117e0ce4266831517054a162038dc50a864182941c15b250310bc78d527f919a056a778c73709da1a322bbcd61168a2cc43348aa90dda15dc77883e4a39707fc1ac515b888e11249114ef18b723bc44148aeb239618d431892230e86456a8e5c5b924e2103441486a924d60ba4181872b0e821d0c91181b119b62b5c8e58d128aef2d143348aa914da28c44f686a90bc62bf45b1927f25022bac8028c630e1e26944d1860f1a120194430891f250614dc2bb87370d194a0e33488fd063e0c7441f84cd09d621d2940cb451de20f92937c45908ae488a778c5b924e249bc7788631245949fe93f85b524e149fe5a2861316c629b451889ed0d523bc4575842707c6183c3068b8b1fb226944d18d09040e18ac1e24fd9884e29b4518888d0fd21ce43664b6393762d8c1f943c592aa238c4dd8865171622f45b2817f078a3f641e14ef1880a2eb465f85e9130a152413e922107b2051c77852418282490293ec049048949ee8309050a4f30c7c67a5277813e0284240478580221e1293ac7150a8616d42b650e3a0a237cc871527398da39d43f5521993c64862938c717015649a21f9c71107e61f62103c2070e720d4a937c40520a149b62af867e85d316e4414926b0e320ba2935c077036e4892934c71724c9499e01c80370d2106ee38a881d0b721f84912865d02d617542f685e9030e150c4ef81baa4cb150c2b64d178d52131468b80aa9e37183c78d526389aa1c3c33f4c9583723252930c4030fc1497e0c3816303754976848835aa4b716dc03b5259870e0e2453c52578c6a17b292ac60f0c1a21725f3cbe702b5494e0708cf4a4a303cc01e524f8cde1a32926c7031ab1492e55a836b1595492609f85ec8aab0efc49285549ab323944d283c10fd2098c6ac524787d20c441e045a587020e2c53d45558a1614342aa85a4834306845c6524595320dd45635243a0c2426a920d061247f17c437a83d8a47b1fac3f391f50e5a47ca87ec36106b20e5c87e523b905612c290acbed242947968f28b46a47348cc58752378a9e3f7291ac5e70986023a919c605160944fe89f8baca46318ec6dd522f88b2115c009522da23e0664911522b8a96130c37c858f22e148a6203827d03b6152437d82d70ec9489e2f685e9028214fc03b427187fe374413844a18cba128432f52258cc6149c330522380223bc2910d11f243f1d0c66a50b3888a42ca906c44724190bce43488c105e548762a28014a4370f541ec82d10501291e1b3830f0412291a90cc2e900ed485e5328a2913ca056c59d5209854e1072900c14916e9444600a81470be505765188a6d16620574554510795fa0fc45604e239c4e3b32692c66918ed0f5e83083d693fb07a47aa476195be2a745838acb1b162bc225fc63b0c7a419400a415d82ba2b5a116cc53132d02ae05584bf24021eac11685e88a430e7c87e422d815612fc4c49201045a14846f891a08a4334944fe80ab097e262490087610a42441c37286d90f5a4442290c761097e006429091070a4617c471181630f7e199a883c093241143e66bc90f896ab264c5aa8b3a8ec31aa490591070dca1d82883c7ad220d1d8636d8d790ec1482e318863500293cae3df90649a4b34949054dc38f7e12a2692c0ab097e2e743188015131208b49008df113fa184c26286a91b86349436d91231af23caa692c4bf173a18c400a8df10be2050430984c50d5214843e287ad23d22cf49018d2523d948568f68b3ca3d3448c4d2895720b3485455e4dc38c26209c8f486db075e0be46e19058a3d3448c41384c50d521f1c0e8921307ba47a490acead1549484e1e982c7095148461b1920f96122a9455e802b1515483617e84ac93fb48043d589fd241702ac25f8989234127f690087ab015648044fe84bf0c6a1b7c904d1250be127f605586350c6200549008823097e17c40a089fd045a37c48c986d30dc21b7c30984c50d52482432a84dd00ea482c3d6841d07a5482e41182fd0f5a1e843958b3d220a3372904c8230a421f143335063a0c6197a902c2cf05a61a9a900c0ab097e262487651eb87e2341a8f3c0e70c9946d61ff826d2369479656b842d15f93e667cc8abca3b32d4c89ec37106ea2a6a4fec2c713f9442e14c83d2a1f709b41e94eab8b0616443d049fd84da0b4c885807693132e747e8919300290b6e17c82da8157074c8f287ab01551d865968b3d16122c8c89d903518ed02ae4fe898901563aac5ce91e523d608b489e90fb0c76004c88191d90f7e1d8415384d90dca07f2881c80b1b0943ee8f2898901560f748ec86132416416659e913b0fce3ad64d1899323cd35d65698ceb1515262605591e513fa08b43d589891aea416490049899d563f745ce89890c76260475a801293133aac5ce84c50d52440c89e8dd107a609dc009858d0b2218c435390fa815702ac4fe8419240d02ae8f289fd045a1eac05592090bd102ae11689fd1b8a) (q (ReplayFast.packedGroup 6 0x8ba054cd611662057459f872d0cd2473c5608a6d146227b437486e7211602a45af8b270d52178c87a915b0e061c6c4e581510366355473c84eb09da2bac0a08f5f2486030456b8cc3016e24d44b085cb176236ba05bc4d5061e19a473c8955178607ac491884501d602dc4488dbf026e31fc0be89a50fd9456e0ae86e90dce422c5af90f516622cfc396804d0d5202ac93485271cf22bac2019265080e41442a4915aa4d343d45988b3f0e5a355426f852b10de101c912caeb1cf3394473c44079fba101c915898493af037c091476583f6095c17c84930eca438c4eb50cd829202425afc3ad009a20840dc85d5192e489431886351f4a43343b940a981522ce40548b2d02ba473c0548b3715f22d7c55e40a9a39e422c0ae86e71ac22cc459f8afd015248fc4e39240a47f1cb4334923f15814906055905f0a8613fc9328fdd0a32130c4c240a982ba358459f8b310e5a19a457e91cf1582422c0548833245a272c68b923f95d60c4472f8d48a45b1f8484540a982ba2cfc598872d0dce1ba4026908b0d521754916870313961c7491f8aeb1a9226944d389571a1225e4054523f82820adc3188635244609ec1ec522d966219a48e78ac102ba1b9c055910f245646c48c592231efa2bac18888bf240137fe9008ae89a2f05046ff8f2c81531dd42ca86a90cd21cb468b80a8a4332bdc1be8abaa403109c1ef83111ab1473e3d7908aa33717541d380d7036a3802887c5b324c942a60a98b2492830854854461180ca25043085107932a095a876c27d03b5429e5a08aff239e2bb2845c15d1ac244a282ac5b30cb9407e201844723360f520aec15d202335845a34fe38f2a2ce27eac31120213c8679681411e370b441ea4d998622226a5c1c2fd0e86407a51bc38d0bd2162c88e8d3d221e17b24afc8d706991e5638a8fe70f2a1f842f88b9d240e464c20a91588f2b1c542a190988a4b00544af43e5a0c2111c256426f874207cc12b415d82ba43b20ddc8570f0105760dd815d04de3584598866907ca14945758795134a1ebc5608311117d1e562928aeb0e2a318c6ea8b8315fa2b5c40f8305072a408c75586448a4b1c540558a370a8649947ee87950f1214948534a378e2a417c8288fe724590f960ae86e31ac22c34598826f03760f948e88cbf15d61c546318dd50fce1fac57e8ad70e56107c40f8305072a23ec25783591fce1bec2f68985030e28da1f2c3e5056d102682f87e084df06ec38a86131ac22cc433490f5103a1ebc1378cbf0fc22b041ee89df15fa4a1c5758311084e22fc6ac43e586021c541f284091b313ae6571831115713a863d78aba837706ec8764b838fce1fac6318dd50e56107c57e8eb915ad1436051809d09d214320ddc1bb02ba1b8c35485e31ac227b45188a6d16622c345a28669121a2e0c5608cdb126a3a8275cc395060a1b8c1378829095e12a40db81b1037201dc90c8051054e16c412b821b14d53a866608b0c99b7134c334895513262f1493188cb0c1e078c42e8861123614dc47e8315107e138c25d4b83968a1b8c5868cdb1d4219a457586a90dc62c3448689551326498c78991d114da28c44f687eb18c6107c7908afd17062c9a66dcb450dc62c3466d8ea1926a330266dc6a90dc62c34334890d09a625545e292630cfe0a5438191d114da28c44f687e70fd61cac39c841f1e36429c9008afc98bb0ca42e24b8384de1e1e18283a110521034254426f8b6e49c20ddcd61167235845a28b310cd205743718b0d0d52134c3c381bb158209bc465871108cd09be575831109a619a4306826f11473cc4341426f94da183c4f6885d116a0c441f486690c26078c45f88e51da20aea0ddcd61168a184c3028b2719b635845a287870c0a2c9c309826f1d4202ac0dd426f9ac21e1c5a291b9050a0c84575815d0dc62c34598866914da27b430982310d5209bc4cb895709a22f1445f860f063a2282137c28506422bac3718b0d09a629b44f682310d5232fc1378afd170615f430789850e1e21940e08eb911461cac0f68c5d1a911e1e6b08b450c261814593878719b71e343c78fd513c51e1e3c382b6857f0d4c15f87e88f0f0f943028bad164e261475c8cdb0f0e1e240a38663031632e26ccc2751fc615dc4c241bb837601dc6cc924913093c4e3888f129fb315f457c4fd58cc6058c2f64d999b32336e7f38cdb00253a8600d908a99b71d0c8b94c41905221ca2bbc1ef04e60ab2137c1f3060201c403a83a1105210342bb86ed04de0cfc50d80d8970717b48d88145002241548c34781808e143a376c3ad037212c22bbc829036221ca27fc543080d0f962a58fe724424442174c1410be506ee2db926882bb35840ae84ff1ac22ce46b081bb168a05743c087910f1a1c0c59886ed0d52278c38b82e907ca2bac8028afd15522cc40db8d770baa2a3c2bb8ac107d23f522bbcaeb081e336c25884ad15ae0d8c20f8ea11ba90ba60a88aa9168a43d43098aeb14da27b41748afd16c615f44c8860d17da2e2c7ec41bb9ac22ce46b0815d0e32278c38b8b31155206ec0a086a90aee490456081e9168a2bf45b191071e6a2e0a2bbc405247d06ee30982b682bb358459c86ed0aee02ac93a815d103e42620aecd610dda15dc0dd8aa915fa05745758c4107a31ebc560415d8dda35842bb80ab24ea1f541dd87af15820f440ae90e30332) (ReplayFast.packedGroup 6 0x244448789551ca22f1c63e8c7509a219fc5048a451a4a081c660860f0fae1f941e252b794f629e495ac31103d24abe44d89531789418e0dc85d720c547860ea803ea39715dc1938c730dc2441688291c09b3713a476e842707c619a44b0896712aa23f448084d10c1e366c6608739078944d6334820709d244d2110d091044144d6933902d0d1a292439b8b8ca20b03bc7e6c7ad0aed0c9e19387bf0aed0c9e2bb86e11f9a0c9c57390f38f5a03ba121c045086e0dcc1214327965a15dc1938fcd0dc21b7c35490f3167543e649491e0a1e72c242698b3d13ca28a45328aa515f2363c5b184e91dba43cc38787ad220a2af41bc9282a1e743e4739c9970fb11ba626990f2864f15dc37086df0d520c9c59686e916120e642748d791ce628de8e58ee8864f2cb42bb86df0dc23f3489a83270e56107c51b51e1a55e171251bc5770dbe1aa451b5135a26a1ba45965135889a113c8a246e99af22c2457384e9154a1ba456943279f9a2cec88b8326946f2c246bc8c7712ca269c89a43278aee451c2d880951af21b8436f86a91612134c33181b7092201dc88e8a370e0643cc4e08cc31756266455e83270fb1445e29d85e89f9b445c2bb880b0fee1d343fd92310dc21b7c35492b123c23f342319119215e00444c351e18e562cb46bc91e12569445e2bb880b0fee1d3491887fb2562445c898c463223242bc89851178f121d34395880b1af21b8436f86a908ca062c33285d7165a4ad48ef8a9915be2b1c88b8adca56b21dc3d4896511be31dc3b040c7862e19a443b87a91382259426a84cd0d1a1a3c47684ed041a2ec40638b64a56311548a252af82be1842844c5b708193f961b38ac08dd30c5c43c902c8aef358459c92af2112358429387550eae488c22a857710121fea2bbd2af0a4e358484487550eae488c22a8b310cd248943748aeb167e2d143828cbf0bda17a40a2813b031e150c37889851fca01dc56b82ff062e15dc1ee8f1d0fb14abe6b08b39255e1ebc95852b3997e46142f652b19ac2422429387570eaa488c57e8b310cd248943748aeb15820c442f68e95024e063c7f28ad7117e10844729112a55f35848448afd166219a491286e915d62cfc5a287050afa265c95785270eae1d5491184631662342439586a90f620e3c1ac81ff06a542266b09089167143d6067815ca113149c958929f2111334607580c919a1422695887af1ac2149c5bc85ed15fa2bac8448ad708420c5c0938b310cd22b041ef88bf11ca0f0a844d08921e94ac66b09225167e2d143828aeb0a4e20045bc85ed20e6049c0c88ad7216a488c2298afca177114c22a9222a16b0c5c1f1857d084242d2839d073217643d687a8800a55f2b5c18b88bea55b0b943988d26a5572acc68a8a80a553162c2a752a795f62b546c58aa6a54b2ea454552a381a60232950caf906e22b4a878c09521e1210e2308800856310845d4417388f611f4158817310854a7e40487f6a4db156c936529d902a326294dc8151d614a662a4829ea0e741cc400529785b2115481c896d1c620c5c334889a9fa31fec16c8fd0a52b15245095293a38e03d47f25291831606540914f338022004c799528f874207c419f528da1c62b52945c45308aa36aa943c2ff094d49d60c4835aa4e32bb456c8317113549a66c58baf205945665d6808c82c7061c0b19158a06f2bdc5728ad107c640da921c18b08c94906231846124624512912cd610a4e4894921924105ce35ea921cd610a4e48949218d7b1672499638a911ea487149c920cb39245b20144c4522b8e9a1fe27f3c9e31fcd443e1f1841f221e2b5c18b88bf11ca41fa912c527239e20443198d6113122ce28e7cd6123172c9c8adc6051689443e23184612462488a196c3e31326238c2be83c10e060cb287ac4612445438e18b88fc8a1b29842868a54a117366455a4fcda4623f3281bc3170785404623087f89f9b1fdc7e6874d1fa3118c6d545c38b861a0a7afc1b70cc537fe1d684ae9a2f117450b808e96bf452c3ec49898e7e1fda419c54b13111fce31e86d08dcf1fcc81b85f28c9725944bc873106a60acc3bb452781524042203c527024905760648922816f05d40d340a99ac22ce46b08b3102ba2cfc0548a8f239e2b0484586a91a2e2c9c20389cb0e3a1b9c03387030e5a19a405b864b15d5123e334848e8c9739e472889750c961dd205bc0cd02a21c0c3348a6d146227b42f18141056e426c3098ad7198624cc05b89348dcf2cfc57e923f16be272a203c6e70156345c6b08b3102ba2cfc3968669239e2b0484586e9080e37fa247cbc3124619fa203c4070a96101c2a1848e8dcf345c0ae8d61167e2cc48e7908b0dce20cc57e922d248248fa6ffcaeb21ea39e268bcd611662057459f91cf158202a484586e71bfe272c0a8871d0e361c0c324872d0cd22a3c5368a3113da1f5435485e31ebe2bf4410841524d6345c30992249ebf03343348cc309aa1cb47af893512c225d47f68daf0eee0acc175885d1de221a27afc37b019a31442ae86109bff422c6b08b3102ba2cfc3968669239e2b0437486e70156443c9158fd12316488c88f90e315d6394473c89a30c262dcc2f68cfd15ad2d7e4e38d16891f3f444ef90510892123a3b2cafb1bfe2afa247c9df0fc241447be848f14de453c009913f00761d92054cd6101522ce209bc2cf03b2)))) (q (q (ReplayFast.packedGroup 6 0x46540b188250fa607442f691c1062203642ec8dc10c0a28d45388a910cd2181c0668e51113624d449388c914ce333c07089231a2a32d41bf83051555036691c84e90c0a43fc7c540bb8176059406c4c5b9692458c7ed89f1146a29c456c8aab21fe2b0c33483671ae130ae6eb811a97b343fc8b54577954e2ba45978abf15f63a6c95341638aee1eac0b14a4381de2b92193c3111579058e0b18ae516663f3455d83e90622290c2bb8c5b1be220343fb83270dca2c1c2698bd9101a1fdc16c896d08c64a6c0c58ad115ee19841b285d71ac62a22193ca430aee316c6f8880d0fee0b64395816316660c9c59787051f9a2aec3548aa31f862bdc94d8c2a98b7058c8ca4a4382c63f3455d8163166a058c5998ae5064e2cbc5308a2513c215dc354870512d2265c4ab892b03921b9458384d31d7e19fc0f5860d0b8a183c0648f4e93ff0d9c1bf8a7c93b7276c65e49e78ee600440b4483d9fb62ac48ed8ac48b8721e463b428583c605ca0b1cfcd107a3f6c0b183270aee170c372828515da2aac56c8ac306ce082459d8f4b15fe3a6c6f742858aee1b947d08fdb0d52279c4ff87fb0fee107c39582850a2527fe406880f21c90a1638286690dca1aa44ff89c1117e226c47e85d320aa009c472895312c249ac6239267050a316c61c8c8714822a5c30780c7025a248a4ffc8fd12c21a3c3028ef293cf19a45748e351a02203c67445c382c615dc19386a90bc6170c4f88a7116822c3c5218649101a33a487c45c382c615dc7e683270d52279c4ff87050b862b7c26991c11a6e35ca4ffc9ff23a634de3958d3693cf0c9c0b18577101e1fdc3fd8453107a279c7e8d12b1cd7162c2f449e79cd6468241ec1630aee3f3419386a90bc6356441e86491be2203420f87f7220a1b9495d8aed15562b0c57f8fd113ce1d5489152bb8e561aa4289ce350e0a4adc54c8add0a262ac295bd14b0e0a19a45af8db3132e255c68488bf188e1a3c1888233152938d63348ae9154e2afc57d83111c69441639592b70e5627fc38285c321173fc456f49ff8cd22ba45858abf1a4a0c4443c483d8d52422c27e86e5220a2bb451a8a7116822aac5948ac322ba2bfc334831114160de417683df119e23246288c551162259463e88f5084a108c1228bd513fe20f2882d1d32382439638286690dca1aa45af899712ae311c33f9263099a34243349267117e3ae418f8311152a291430381e0a1171aa452191d3237e170e382866916be265c4c88957198a422a0b1c57702c61b9419386a90bc6170c32490e52516353463ac1d107d20c446228b4318ea2c2a872d28b1fd7448c59e913b1d77054c58590e51fd5170e2bb81630dca0c9c35485c292bf4aec6a6416382c63f347ed91050aee0c9c5ca88270dd6174c82a926b050a1aa40e88f311a9a3aec5a18aa715aa19a41b38209086e39444af41638aee0c9c3758fcd172a44141cc88270ba641549358071206219842f685ad02c63d24226835a9e632bb44f88a3514e22d045558b4922ba4ae418886691ca21ea444d89611346234c4a982071de20f9c6768e7510ba1fbc31688689d770c4433481530e0a2ab47988c86988b19a40a9870513e62c422bacd4d1d7635345a189e914d22c2c55f866909a60c4472889c121aa268c38885590c1e31142ba45c39486170c44552bba3ba2ab456d8ac506ce287a5cad2bb224235340a98b94a57747145a152b996821cb45a45189812a462295bc9f114e22d0487c8b0ea56b209c254528d95da2d245948a9115fe2b0c8b08596a51727c45388b41161e2d2439690f8a4ff004c87452698ac216f28e5c4d3162143e62698d251ae62584384870721f147261758d26a26b2ba48728a8d15aa36749468934a2574a6c94b8015002600444a9801d198a25fa75dc70502a62c4475d8b00a05b150c2f44d4da22a2bba521cb290cd22d045388a3513e22c3c2698f051a9a186430e8911121e25545e38bc50cfe349414a8a429e97203c3fd87f70eaa4a2a680caa715aa4a346804ebba2563312735c80f0ff61fdc22984550eaa261e0088013002a261a6acc80f1931170e0a991d2864f170c5998577064e31cc7e68ae515760fa418885770dbe2c1c2698b350dc22a8c0778fe91512418c66dcabb14c228944f08aa315ca2bdc8de8eb706f249fa2e1c577064e31cc2e1866915de1b7c58886e1155a1aa43d692b51589170e2e185770cd21b7c5878aed0dc21aa43d68ac322ba0c4495745c38aee1b7c19391cb0dc21aa42e18fcd19b627345268a9914222b7c56e8ab11f0213a42698b6306f20fc476e8f550c1a4a0a66dc6690dc21b7c66d8a9d15e2422c7358ab499b7452c3548c7589d2134c33481d10622394467f89c1117e25843818d250fca356248cc3171e951f5e48088fe8487134c2748e270cd21f5c69c82431222243c48c89c9159225545f68bc718fa214451d8b6309a23dac79f91348faf2a049348a7c8b8719a42bb86df0dc2014c35485e30b8627345268a9914222b7c2748edd0f5a2ac466d8911126a258469c85cd205a29fc06f8ebb0372175c09145c38cd215dc36f86e10d521eb43eb8a9d21162ad44a988c906220fa40f485c3066d241641186df0dc2014c1d881b90bae048c3328fa5032a47223ebd0630cd21b8435484e909a63b7495b87d7152a0c444828cce8faf134c33486a91a72) (q (ReplayFast.packedGroup 6 0x1c141f186c109a615f4307860d132e26444ab892b119a2fb45ef8ebf0cfe17143d3866b0cda02c45688513101a2cd40ef91bd1dae40141e0862d051233c2289c5130f5a175c55d8ccf151102c62be899117be0f8c21090b5078202c47d1447582ca00040168f0f08ea20342bacc751fd511d6000802d0c921eb42ba87ad005a19242f191050fed0596000802d02c6174c0b28b2f15ee1c141f1857d132e26444668bdf08ea144c40681d1166a0c448de907e88eb1c1456882439da242d20b2c02d0ba6000433484750cd200b4000824302ca00b42e9800102c61f4c1d983ab0aee2e5435587f70e564ada0b2c02d0ba600040b1816513c228945308b2f15ee2a2438283e30fb2265c46688d905622b44289880d166a46f40e8876587c60c441e345138fa61eb41ce8eb685630c5c1b782b082cb00b42e980010cd2059423ac173048720343d681d122960c4445f8997225a2d7c38187050eca2d0a0b9c001005a058c3e987ad073a2e5471a8df10fee1aac20f872b0a2505963348001005a1eb48a58fdb117e23940b28df1083e41fa0b2cfdb117e265c5af870516862bec5468ad519ee2afa000c02d02c6208c0b9836300020e647f983a5075e0ec47ed824302ca2ac41e2ca9914fe00ac56f41658cd2328444d88fd1bde254c464890f126a2584661926317d228cc286884917aa059421a8a9d1d522ad2121cabb15462a240158b06800300b40b9824307260e741cf800115622a6453f802b19b500060b9824320de0e7c1ce8393005a452c0008abb15462a24188802b1fd22c1c26285d317c900060b9824307260e7c016836310461ecc0b183c503a235cc4be8000878b05cc121839d005a174c650839322960e7c1b188230f66058c23a8001138a28245228ab314f62ad45628a9509d2109c76e8d391b36244448782070c1e18341e28f6488eb208c6f88c732481090e016817306c6090c5728add158e19a423a85d707560ecc4be8ab11fb62a648f58ade88eb2b745728a7f08ea336e56f8a978ba625f223ac4d309d211d46ce8a99126a0ea44948ccf1561090e0b9836304862bdc5688421062e2a5c5d48a8907560ecc66d8b3518e62cb254bc3e311ae23644c988fd1af231cc59a924d0fb1090e0168173152e19a4411816304860eac1d98fdb11fa235c4b0897d02ca1d82121c66906c6208c0b18d8b12fa090c74d497d904625f26c5c8231be22ee43a68465193f062c3304a97805a05cc0b188230ba6175c74d866906c6362c121c9191c4e330c7ed831707522b2c54b8c9f0485362e1b188231be231cc20f91df198719a447e88d712c22ea40b28aca82e700b441181630fa6174c2eb805102e62b9453f8adf19862b743d681d10cb200ac54c4cc390461f4c2e98adf0d5e134c27486690bae29fc5088a4d139a01446c58ac703a235cc0668ccf06f62bbc661892b0e1e1c4476e92829b171abc274866901ce367423a8ee9126a2a640ff89551b160972015c37f005505ce016816310461f4c0b985d70ba601443d681d106220fa432c8f4f15462a2458384d31fd13d3e0e883110cd237bc78ac0cd07d20c4444d89271322232466789690cfa0cda32cc30504be09840ea904703f612c415486589d3729f418b8dee82e700b474d817292332c445498adb09d2246274dc16310461f4c2eb85d30f661eb40e8914b062235cc74d89e1144a298457b8a89166a46f41e34e9b862219a40008def06f621e45784def8cd22a0c43cc87902c90006188914b000237bc5408f8515e137be33483111e2a0c445498a01147a2a0c2138dee9ae7208c6f88c73177248c42308463172d05ce2f1802d02c6208c3e985d30bae35cc57b8a8915a22c1c1f1842106de0c5c5d484d311ae2364494899311c623f447b860f0b8a40dc78083c10cda03140b94d738f5a19a441187d30bae174c3d98fdb1ae63a6c5628ab3155e220453d4e9ba2963a6c7a58adb14fa2b244e48a49141a389c1e34f4b86ca0da45404e9ba29619a40008e9b1e2b033461483329d372a4c5408a01147a2a0c7138def82b634240b24d739be22ee43a68cb58da21192016c02d015a46fc0168d7303a232d41f48def13221f6438291d29bdf203c0e887fb083e1fdc6ac8bdf1872049c2f9858b252d35ce6b980ad0059362e0ee8bc49ae71eb465a860516422c9457a8eb9157219a469bcf1d16e1340618881d099af0c5c7318d8a996b00b46398c13a33e02b25cbc011002a17a49548073172d00b60168c1318b72ca459090a91655304e8ca802d0f5a181457692b9158619a45f3cb4921fe39e2521c5d9009a074c63d85329073056c46c8cd6878f0dec5f340d99e2a056a016c3c716422cac33480d915ea2ca45718a5d144227743d68ab91d72394445f89a3132e45bc0168c6321ce183c1f987390c5a20e2440c31711fa235c68243c7a32a1eb406c860515da2d2487f8aff158619a4132cc63035339444d140d98f5a03641b183af0732290c0d48b2915c62cac55c8aa1159e3bcc50784371826390a0d4c60518b503663d6882508e2058c3e980d9165227745108a5d15c62c845958ab91d720fa43348e511136220449a8961124e2324307860d02ca48e42ec8a87078e03347f68e19066e2a840ee81eb12460c141308b8b01c2010c44a81a90211059633488771756134c3578d2521aa19fc395826481b3) (ReplayFast.packedGroup 6 0x239c4b2893501ca2cfc8948b4b0e0a498c212929d0c1e2b5c5c5848f17aa10d40758355041a30e40968b6481cb23f449a887712ca226c43f88c9124e20a41448b0d192a16e454780cd1c32333c199833715521354307836303ba19ec07283050cc60384130819b008604220e0c001166219a40ae832f0faa00045758afd07be19241888b3114da27b40b185e31bde2cfc5a58b391c062d1c4e288070e561d5c3aa8d7324462c340b892b30382387c547888306f6233c4688c511756259444388f524da109434688710c22494c5cd4e1f8baa06bc3304e03967e0c8491f4def87be0c4440e828911362c3446485b9110619742ea8a8e865f00045988669065d30962ea85b91c050cbe0008afd00022bac5a28311113626445b8800115d60f7c188889b13221f642af860f117e26940ae8b31167e28c453689ed0e222ce45c5832f168e352463187390c5a345c5b2432f8e7e204488787fc82bb0004598866900022bac197815c90eb16d4612432f964e2cc453689ed0c0a2d146cc895310ea1d9c7288961169610ec1974d9b968e46e45d0c72d1cf110ee2128e9e865f28c45368935134610ec5ea832f16c9109638481eb17850cbe76b8731168e1a3c69a820d15ad05760008b270c0a00045988aeb0642109458684e90bc62bf45938a3114da27b45a28ba1167e1ad42698d4b122225544948bc50b8a03240af832f02b92e862f1800115d619c49168ba0878f0fc41e34d2fa0fa34ba243c821090d1d961878764998706646614d258d5e34926c9c74f101a1fdc31986370ff2066453786a716ba0b44380911f0aca40226c5c34f01da03ac8704161983205821fcc36907f135ce36090f8816310b40584659905219626acc7e322dd276e1b289da9a730be480f4d2f874e4a4a243c7af090d345e2768edc9a031aac9564221871a0882482c90509190bce05082f299fb111c9094cdb812633f233cc0150cf1330e04990b898eb1bd47fe4c6b904a3fca5c8c27d1721055e19081569707005479946578cae2e0a103c6b1040d3116850811e98231b548244a3f862228fa3cac81f0f292f963ab8d16979318e494d426f85fe09ba5a6c31122e9293e2dc8fe094370eec711457588e215d24e2c6331ed926161908b4c92bf163427c491b812e3fe20c3c1871ead10ee4d189350c3a10ec2e58b4701da34d456b4875964e18145a28b3f0cfb207c7f140e597aa29b451889ed03ba078c0f481eb15522e2c42e8305106e192c2758a8f0d221a342e680e5149d192e1d68d2e8907027c0508482884b257c00081630bc627b45188a6d16622c9c5608afd0ce22cfc2128a8f174219f430386690c9519f656083631e6a2d34554804d0cfa21d4079835b08c6118450d4875997e261233ec8fb042e1184185464b8bc6188659f83df06222cc45368a3113da2d2c0ae80c90666233c46488d118a22eac4b28c7d17ee23d45ea85c50c42192c5e1870910e23b12325c1eb0cfa192c762415d87be057446788c918a22eac4b28c7d11ea123c5ea86030c421c2442e886910e31cc47da868e82bb0f7c18883331ade07ac0f1815d0c060f7c42e8b8b123620dc275887511ee188443889670d221a347da872f8e5e2d92438c90110e2171c30c853690eb13ac63f8d0910ea2f5429b497d9a362bea4afc00112be25f23f6c42f0e721fb24afc001138a257c91685e30ce22e546478f108ce327b45188b31164e2b0457e8b4723720c441ef842718c626944d18c7f117e238c6df866f0ce2449c30380b31dce39a25d0c0011671271600089c5164e2bd455c837d1c3d27164e28afd172b318457b49c5938a3f7c55d49c5991e456a4becaeb15ba323c558495f80022be455e8c8f167100063d58000923346b4568488b8f4a382c2dd46b78d6e1af435a8aa68d6f2c2c35b8a9c90f3222c5a4483da31a20e62ad86108ecb03341b48ba08b2f175c1d987d28aef109c3b245759e960dbc53d442587be0c440d1837b0b2e220c2128423119223446288c7d129e23d46c9848316ca0bac74f4173a32626fc37f4165a1e22002016c6b1179100060008b3315da00b432481630bc605cc41381650aea2c3c357928b1a020a222bac8270cd22bb47f985d316821f4c355836307320e941d7927115863cc455588c91d19059641386690fee05943d68d590e562c3c7ed8c1082e70004599866915da00b40b18173169215d485389a31ca207422bacb3310462a5c58782890622144e3d68ac2851319a443c4173800202b2058c31706ca20e2000c02d0162209c000816302e62b947a68d4d0fee0594395908a82e7058c01680b1091a00040b98b2f05122a243828b0709a607441f48ccf18d61f62246c8270bae0ec43e94475862e0fa41b48d628513209c0b185d302ca1f4c59a8399074a0ebc1d891dc82e700b405888270002058c0b983990fa6174c6ac8f0f0ae905ce334802d0162209c000816302e63c3c14487d3074a0ec47ed9135188a37c43fb8453091a161489542898cd2209c2eb913502a624646f887f708a63f420b9c669005a02c4413800102c6174c3e98363074a0ebc1d88fdb02ca20f43d4895f11a6283c5534165904e174c3e98f3b1be102c6000802d01622b947a68d4d1be220343fb872b05b23fc456f85d302e6490c5728f931a9902c6000802d02c6059423a89e1144a29845978af7160e))) (q (q (ReplayFast.packedGroup 6 0x316a701cd191c061ecc32b863b03a631ec7d6860516422c943348e270d562dc422d8fcb132e1fec395858f1a121f043df8529235d380e8ca8d190f66195c7d68e2708b6181459287050d562dc44cb8c5315420e74525835b0436380a713c6690c0a2c945678b71061e3c72711c45d0eae3352701c7731bdf18f47bc4de5861e22fa6dbc473197210ac05f4d998fd61f9c20f872b142d34663d58d991a3216243d9865723423f9c0a085f09b331eac68c87b30cae4684174c54905d23f9a68ccd190f561ecc32b8db70c8a20bc2398193032e06641ed8cb90be21074039816d017e36626dbc7b30cae1eac7bc832f2342488438c82b69b372c0456d8365061e0fc459a8aad167a26cc38192209b3336642a7801b050136662a5827d011934663d587b30cae440c40592311a3218f41974d199016440c3fd8c730636117c8994c37a3022b625d0c5d71f4928de94087ea93c31df438385a28cfb0c5c730467184c20974164822e8caf02a432b8b2715821ebc8ad465781520742263c9331a060ac2132c7030f3903962be8fac815303940848b3115d6131c13286690c662d1c0548b310c662d1c31a86312446184c32b8ba1167d195e728893519822c3417e8db50e862ce2132c10901ca131c3198aeb1662184c3348b4704ca2bf2263c109166219a40848b2715d62cc407284c70cae462c33e8d9b167d195e31d8d7b2176456c4048c37167118861cd90ac898f04245938aeb15fa03942f183210ce218145a284c70c0e35ec310836306f2261455484611d25131e6bd8b3903834994173410981ca070408484c70cd22b92263c6330c6218d430984c70f5619a44b68b3516660fa432b8b2f039236e44cb899118fe2fb42e5918f01be322232bc96d104e184c190891705fa2a246758ad1073211346bc8657095d14de1d78db6898f1eac3d386330c6218d4309866913c229844b68b3515ee2ccc15791bd200a1fac306860f1346264c4718f01248e219445e8c58821303940e086330c6218d4309810915ca2cd472889a3098e14dc3d58b328a6f2b9418888ff17ee0c8429b891718522a24583891f89a6333a29bcae5166a0c4444d89911ca2268c53089e1144a2cbc4b48e790c1e34643f5855f0e6639d2263cc6315ed042607281c10c6618c431a861302122bbc81c84c70f5640e4190853715be13a467f8fdb073211341ad835901be086c51b86bd153114de576832118524452263caef0bc61eac56e82af149a27345088aed1b322b7c2748cc119fe345c49a8c7f06260c544d2860d0fd610c41df8b65123e20ec29b84c709753666576911515ba2bb41578a4d139a32343818b6f132e264445f8bed06260c543f5843119ea3d92084c7ab021135166608b088353174c6a24109862203940e086330c6218d430983210352209c0848b4911fe226c47e890112a6268c6608b0f0ba630a45a092b90fde458c1cc87d30d521b942128f309853245c36f8c28821318d431886330c260424188889b11fa26444d1860f12d2232c3068705145a27a453492731685042619081a9122e0422614c5d30b72003c4dcc04f1a9d245e413848d03720ec42eb8d710dc2014c7d28125024603cc3b980db05fa11344dc410982121b7c1888cff1e2a13a45414109904e0c44144889b11fa26444d1860f12d2232c306870302122c4452a89d5143249ca084c8270ba616e46bb8109091119661d78659001d20e6614888283530c44190883911fe226c47e89011322268c6608b5f23661c0c48b8c8d03521c145a14c8d90461b7c2dc8c8c922f2bc46318b1082bb0bec0ae41c183821eac6cc450f922e143a6ccc6692329363641283af060a383432281991bc935ce3d591c090e31e8c6c6879c865f14943028daa838307043d59194838303940e08871065e35cc3d58d4d15d935ce438832f0c261eac6b98605164a2e845954d73a5722f9a438c63b0c7a203c438852508a61fe43ab8b2290e3181405647df88a630da197c7ab23821eac30987df1ae20c441978871161d35c61d885d909111f7e3d586131ae635c418886130fbe288452e8a871652033472883e90f52226c49a88d3124e172c19b8ccf01c2183c49147df86220c8441286130c0a29c451a8a9119fe39443d4889b09d224d44698927161e299c8c686070dbe03844918d15204e0dfc32287df155535c66b88a8716522b3c1f48cea9ae30c4430289f114e228d45a48a9122c62b641b48d709ae7184c31d863d192a25ec6b98e31073211448e34d73802600540088ceb07d226043ca8daa992b114c5d2c80b245525fe2ec804d0dca39043228197031a372a0d4c1a91d79128e0088015002625fa0e0c0e50382128c5cdc7ab15d921c62748cfe894703940e0861309461eac41ccaff04ca2d22251c0e5038202b221ac2a30f4107063ea91c103823eb4188860511362c944c88b7083831f548e086130622070445f8605134a2bd46318b2a865f0c443028ba519fd07068cf863b0c7a202c39f87f90622226c302899111922bd429290e714160b2c3818aa102bb1b843ce40e580022cc433480e48213128c3d240e583820574324800115d62cc453689ed02c6178c07287d5104236644a989270cfa2cfc5a584250bd22ce481689df10c61f8454789cb199e054441c40e586222cc45188a6d13da2d141f4889b0f5221dc47e895311be) (ReplayFast.packedGroup 6 0xe7400588fb23ae151429c84dd0985435607487ab1e2a3db24dcc8270ba614dc24689b885ef16cc32a906105ee3c8403b4271932a01dc13891b523ae424c33c50c79f6a33ac85dcf851521094e36f8dd904a63e843d187a505a616ee77585ba9f9725bc7e5846c8bd71b7c6ec82531f421d0c3d145158a8617ac4b7851508d942e67ee883323c542b678a846ca153447c8a7846d0c6a0ada853c3f105da08244ed50a196022b6c5628a931f9b0fc43b2483d93e22d245388aff15b22b0c5488fcd0ebe0fbc1f688d7125220f24accaff1586256472fc30f1cbd3f3657f842d1f99424e2d684f1243a455a845cac912662a02824c6351e3507d65d68097197e023c84981f51cd339a49044edf92f6128c4b68ef71c621e1407380cd06d2011418782091dbd241648286351741196641186e10cb2165c0284cdd967a33748f650379fd626948ff501f87ba3ff63f58c350fb13fe658491ed1fd626927f9c06f07b53fae4ab86e89dc32cd45888b0115b62b1455683f116560c3c7704a379f46175c32e490d8c2618c431a920b002236ac3c2898d0026128c4b6898316c61ac44788031123a19a4660890d0c1a31fc4d28a369fd32bdc7f88af09fcf25ec3c284a300563bda7f1c30705320a8c1e9409b8f0a263404d896c9fc30aa40fd4fdf89fe43ea7e8c093012e0b4c69083db07a6096c0a092089f9b2b0c3b28a909f970b2c3d14fb595b62b146758a929f47198c92f85ec84db2eb413b826d244e023a7d0c98d1b56260c718897b19ee3bda17bc2f707c93e4e413848d076206e42eb8fa504ab1bac12a84ae9f170ebc8be4ba1876206e45d04f33966a2c445a18cc11fae3312717cc37247a26944d18957132638bc18788bf0cd22bdc5b88b2e99bb269463f8cdc9a8b0e746028a6f06b533766a28b2c85b7480c4d189931e6507be0288c37167a1d744f986a905b6418403b8cfd05fe487413081ef23ad0b6e03a853b19ba19e4223827705b5396641381b91cb127ce6bc91231f162aec583830f13e53e2e89d91231d753d761d881b90bae047a250cbad197e475c13e85e301d2192478e927b250a1c946e285690e061cac1ee83fd09423d742eb8f851ce6255c4668e2f13f70c3c4fd4f859512054c5464f6d975a17a48d882b71eda004c5c88f7d054e48a2799cf3315f13dde8f9815323e93db665f91d69ebb2cd47f88b109eaf45fc57b4f4fa2761fa279dd13b0fd2268c4c98af916763cce5b78abc9e6305dc23e4959a276256278ecb331e1e3c7261bcadb186e2b4278ed28b16653c6e7018147175a47c40464e03812602547014f15828e495a788c44b0ff52e364f28a2914ca2e32780cac315b20c3c5618ad915223bce1b48d149dd30bec76ec21b04bd346659986691a31366e6cd8b489d8b3c6c1ec4d9b9b36260a749c457243d39f63d2879b059a0c1a67ccac915e22a0454d8ab3061e33e2730ca9115862aac0158b0e9aa72c3c26991009a331abc5e24d0d85f6097a66ec1fb0ce1334e18783c68b7f14c429785670b7d32561a78e7d2375304e5e68a6f18591b3e535830a8d6f1adc5978aa30d9e2c1a5eecb2d157a2cdc5ee8aa497b3115c7494b2b86ca0db454a4a4386ca334a4ddc45708b219e24c3c2a703f9225e15481fc91130b3412f45bb87a613fe155841c88770aac5db41bd9a1a1fa2074c7ad1a3203a43d588250f66195c0de8c95246210ec19741bd837a09963d591a0837b1ecc32b8d1901d21d9c3d584ff232a06f40e8847104ca28845958b29159e2a847798669061e07a4358836711fa21dc45688d712c22eac44442658f66195c68c80e90f5613fc8ca83bb0c0a09920dec825060a1b841d78d8d05d20adc2f6807500e21c641ff814724421e942588a6b0b7634ac0de4889840e26ec11e834d1de210fc1794265904a2b0c4f890ff0cd2261c6b88b0f17b2134c357893522023a044aa83050dc21cac132867e89ff34643d98657088a0e641ac835b24f601cc03a871709fe437c44b90c70dc236347bb40e98f5a222460980e8930f29c456c83f91521222668c87b30cae1eac074880f16f21cec730843b130d03a63d58c5b0c0a316c68c87b30cae0eec5998ac313e22d2487f8a71146a2d0495c8f05161e354c61b83f9152203a455586e512fe290a074c0e919b90fe61878933126a24f4628888907f1354e5a48445073226b41ac80df03fe299c6a98dae9d6f1aac3608b06976f2edc3944d198f5a3462754c40500ee050490d4e358e7605e471a896c9ad729ac3b98d6b1c611b9e37387009d3f32e41404e9b88520b942404e8d89d6493a0f2c85510ba01240f282449cf3436c0904e6982820f6a21dc63d0407117c3fd40e98d56186c3348d5509d613b44ab8c7f1a121094676843b0c0e36fc103820310c22d94074883e9b2b255421d4bdd97ba321a6c5c30f085a0d946c54d198f5634643d986571b2a2aec5618abf02a62b1455e873b16f22f9477b4e6196f21cec6d58be588be38d239dcbe502921cea71ac14723e2024c31e8e0322b1389e22e845f1319380e2a5911097cb1d5c13d8be50a961c026cacd191c062ca459989f1146a29c405692b9168219a45a490ff0d56181c6aa84eb1c4d1fb633486ab1aaa13b44bb89a50c061fb44a488691b2a2172713c6ab0cd21f9c4d28957126e22fc21286031eb9380e68c8e030c0a)) (q (ReplayFast.packedGroup 6 0x2af45698af9166e47bc55282ed13b509c613680950bda05040df87ad1bae2eb400084a10bd617a4048858702ba2efc29087c504e2014c7e245eb812e025490e85e88b2f2c445628aad00562a4a290c22519ce11a41ac858b0a4112865d68751197e285c048426d8002165c36c85ed02821eac3d68f79175a128489c851504da13cc02083d324123ffa2cbc7ab0f5a3de42f68141037e2eb400084a10bd244e413683d3241238e48fb84c10a2a13743e287c700a62fc47d282708a532eb478d800d002a004c02083b48a2b1a8c34e82d70ec5137636d8ddc89432eb40008f1b197e0bdc36c83b50082110e50b875300250ed684f919685ef13e48cb8753065d0ba634f822303b247ec82542db8d4e465c0ec91fa84ab095457c427184aa33e457a42559476483a129c6a31a421a72005c6db09f22efc005415d8b16161c34e41098d3e163c351400b89f200fc351400181d2002c40686331be2000422e845f04aa026e00587ad0f5603a431980011be2203479b815d0ba6094c22f845d0ee6004404d84dd0211057600587ab01d218cc40687f70e5600046f88e6b02b909569188c7303df0c6c899415d88be1174251831b002a00444b68dab003a1c147f8410988be117420f8ef71c4e35ac6d58fcd12f5026e22f845d083e3bdc18d8e271ad60054008896d1b561e14853801c80171ecc0e881090f5a07443d580e90bc6002c413809b02ba184c318863503de174c6148c370cf20bdc4dc87c719fa0f7433381b9218d07be0e881ef088e25b471884a309d233ea0f7c7ad03a21eac0f78659122e3f9c90f825483df209c3248f1d186e3ccc33c8f931f0a33ac1ee83d31f1609ec12a415d801603a441387ad0f5605742e98c6b20aa07bc22484470cf2094e2d6865c83df41842f68bad04a60f4c0a381410eba1c8c138415d8016026c3d681d101d2057402981ef120a095417482b70e32094c91084491dbd095655289ff241d094e2a2927a83df0eec005809b0f5a1eac0ae8d53194203a461b844313e63db422484a082bb002c04d87ad03a21eac0748659186e0c3c0ae841f08923db46bc8b3d117e0b6a0aec5e301d2192400587ab0f5a196478e83af0136209c2f68bad028e05047c9815d20c201dc17f92b482bb15140f785e8813703a44138445073226b41ac815d013618c431a91c681370e6422280e9104e14a404d81b90baa415483084aa82bb0b3c16483db095e06e4037409b8732111407488270f5a17b42948dd7091a06e42eb906304aa0492005c7ad0f5603a40058823013618c431a851502ba174c36f85b90fa6353c12983b5023206a2129c6df1f9617ac129415d8a2a03a404d86350c62184c00583bb0f5a07443d5815d121a32846a98d9b1ff2487c910841f0e06278c7fe83dd1e41057628a80e9013618d431886130016208c3d687ab0c921b8429c80511f420bec2cb86e91f9643744b785b704b6057415487268dd30bec37087ad0f563f444ac8eeb02b9165e2f1921f244209ec20f870313c620f4850901f1e591456074809b0c62002c41185150ba61b7c2dc87d320de353a28ac0e9013618c431a851500161eac4868e9308ae1eb4584859706c60e7c907459786b207fc37445158a2a07d204dc00b0f5a07443d580e901362a5c2cb89bb19422cf45848af91fd640dc7b98cdd0fca485a4ddc59701d2002c54b809b0a7201444dd85390dc2208c2f6814724be11b486e866105f640624ddc5390dc2208c3d687ab0bda051c0a089591f4216c451b495985f63f443ce8de71fbe1c9a2cbc0e900162a5c2cb89590b62025c41185e92062162c1524959813603a478a914508ae17b4005882312b214a492f87c90cc125662cb809b01d23c548a28457073e0d640ff87ad16121ba665086e912a62f1c59684e91095165e0748f150016208c28a853903ea16c47d145298bda01bc1ad41f58ee6351204dc00b07761eb43d580e905d215140fa82b704ea1c648a98b8724421bec20c84fb0e56293c29485391aa63b847bc809a8a73208c37085968a530ba47bc8fa083eb1eb40748e931e2a00543b98a6b09f6136c6a2835d149e0e7c7f3400b83a21eac074800b0c2607d48918b3b167a480c4d1899316de3d5a28ac39d17b107d631a87ab0c6219e43d6853904f607d428a90a912de312a0fac3d307b605042f384ff2171002e3d587ad03a207d46bc800b186e0c3c2948b43160234dc5a44529986e35e44ac88bf1eee0b6e4d28f4e801707d43ae82db001603a43d589bb0a521ade2c385e8801703a43d58f1503ea1d7416d85ed175a002c35b45298b5a174c8ab8419206214a235bc7ab167a1eb459d913b22462f747ab400b873a002c66d88fb2126475a0fac7ad0f5603a40fa85450d6e42b485482d918971ca41558a1318ea3b1235bc5450bda2eb40a09051197e13fc904922923ad151603a82b689bb01341d9816883eb03a43d5854501d21eac78a87ad0bda13748d8867904f633541e98d2103e915168d889ba89bb46c400542db8f561eb407486490bc63c7426e86130c6218d479986791c5e14e489182da8a73115c66a827b1a4231bc1b08359073e312a26ec5e301d219243d58f1d0f5a074486a875d167a448c89d8f3b1fd2107c2168b6f0bda2eb461b8997028e31fc29c839d09ba0d6c26f8d6c8a7344ec89186b71fd63aec58344dd8f56) (ReplayFast.packedGroup 6 0x16242c88e05253208a43808a2b176e11141cc83cf1b8509c61368644821700043d687ab0c62042c36d86d90876014c53587731fce42cc5d0410b8c62256412984430c6217ac2bf40ab8f56000408586db03ae07e43d680ab0f7e1f1c1388631234109c689c8e39130e33f2055d1a10002042c36c81d703f218c489c8447015647dc27c920518dd02ae0eb800103f218c489c810b0e4602ac00c82710d3213040eb800103f218c489c8447104e042c36c86db00a6184c87e81d10f8e2e8467e83dd1ae909c622392050986179c29f83d6821700040fc826d12b244e42948c6f0592094c0eb87ad04e2006c71c822307b60f4c2f390610e46261c1d7825f0216002a138c00103f209b44ac91390a5231bc12980410c8a12f427984c107a600040fc81d7091a209c3d6906107fe07ec39182710ada194490887d283af07e400081d70da61eac1368277003632bc0098147033211cc8f887ad146e338a13bc00103f2075c369826d0f561eb413b873d1d4e0b6c86f814113d615122ddcaff085a2b622a2c9590bd6412a13bc00103f2075c66186d30f5a09b43d5895904ee1d7400883198a5231ba13bc6d304da256400a86450e9214a416488230b761e72136c58d0b221a720ebc7ab03ad07f65a186c11621075e0fe81f90c2600043d6831903ae1aa436d86d90f8e09b40a38199204647c42a2426d800207e40fe87ad0632075c36c86db0d52074430980131c7209dc21d898707a648bc13641d783ae024c0a3819923e21d8c17441d792b2004c71c8277087639a40eb431980021eb40fe81f906321aa436d882f087620f40a3896f1376023241ec011002a2412417c82f00020c6436d86a90f5a07f40fc883d13e610ee006875304f61c042f3843b1d8927ce31a920b002224164c68ef716ba36ac3c2801d0e562e0c7e1483d83f218d400083190db21b6c35487ad03fa184c89c883d0d3215143e3845706b1151655e826d967615148918b6f160209b48f6483d8632000439180ab03fa07e4902883d18de48d41ed483d922e20f218cc31903fa07e4322890500021eb40fc814713d725bc3ae89bb8a962e724b7c197033236da482c319105f07e4417800103fa07e489c814703321ba674f83da863300040fe81f90c6a094c4ac857f063217ae3a9827b0e0231bc2a580408aff18d490580110eb90c6600081fd03f218d44ac91390a5231bc2bf8bf1063245922bfc1f90c26151459d8ddb22590b2616682c90d3d151690a89908a530b3c169869e83fb1eac00081f90b22163434e86d90db647e404b80950f5a14a444b822508da07f2294c00103f216342c8869d0b1218c404b80950a8a3814509856b0a5115163188097012a1c8c0558529894244fc4fb4329958a2b6c3af8a9284db448c4d191e91326134c5b78af083fb07fc6e883dd22462cec3ec899712ae328c0fe41f983f209b419485e90afe40c2245c48d104e174c2988537009d0ca6000890d03f10bde4ab8685065222fa0fcc00103f21b4c482800103f21b4c17b42db84ea1c6437d42b78036005c04984490ec60b6a0fec6e9239641620ebc1d503ae1a7c48b83d283f307e413682b700021eb42f681471c72122c36d86d903fa01d42f5448b8bda051c009822304ee38e43d687ab0a2a256417482cd07a6122c1538827091a07f41d7825f0fa61474028448b803628dc67241f98f560adc000848b0e461b6c3d68bad03f247dc2949227236a3de489c4529891600043d686d90db6014c15b826d0f7e1f143e386610a5217b46eb8e7924bd14a629485450bd917ae2de90308a8b0d645f8814714d514a648b845703162d72245c00105ef2eb42f542b784da000417b848b0a520adc3df87c50cc2062c0098e3905520032294cf1b0885122e17b8001056e25bc78d8529055238e217bc00105ee1b6436d86a904da1eac2a282b70f5a01c42458bad01b626ec4f58753211e3d747f349eb93761cac3a98ef71b56263400a878517063f0c00e49bb93d6152c509448b9c06456217bc7ab0002151417b8bad0eba152c00a875314250bde1368e95209109b600082f70da609b44f98017003632bc4dd80950e8e04245c9869d043208940ec907900a611b407e87ad104a1e8c248848b090a1f4c1ec8c2b0bb928de0398e16942f2bd45678cbd157127ce00082f70da626ec3a3815d0d3a17cc27b90cc93770bdc13680010da625ba44bc549112d0bde3d582f71c0e468244bc75117810f362c5858719cd0bde00089bb0db60bdc1e6801b00021eb47bc8e3903fa01d467243cd800226ec36d82f700021eb47bc80131c72225c00642f78f5600044dd82f70e4609b436d87ad03f217b40a38149079a44e48fb9155244d0bde00086d90f5617b40a38149197e0bda4ddc26d000225be7bc895984a629bc5dd869e922f0b643b1483d85aa1a9a136c26d00021b4c41e890d82ba17a2272d0ff16522bfc56c84e50b8d20f600086d3107a24166578f79002520f65d680010da617aa3aec03f00821a8a2f5c5e90bda051c12984c1008114860e984a189ee2daa138c3af043a0be412c426d800209b4250826484db1eac8d085ed028e09b43d58bad000232fc15b83ff1b8a00fc02089eb011e1a8c8a082f684db09b40008097012a09c436c8b930ea204240ff84f5175a17ac04885211ba22efc1ee875d0f5e46823aecb3d0dd3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70419d918b03ae1d5c111822717b1088e0eb81c113020cec3ab863d0c761ed43dc86a906c6094c25f85290d3e392471e86fb0e02088c2a585e70082034c69e8bb6867720243ef41c1867607040eb873b0cae253663091948b932e546308c8b15a107060eb81c106762d2c0eb873b0676161e3da86568677075c19d81c12316075c65387570f6a1ee4354913d0d3e089c5a9433b83ae1cec31e863b0c260cec41a869705aa256488f8c930d521c0c26f87b515fa2bac5a285c707c6378c3ec433b86762cfc0eb873b15d62bf459387570c26161c11386a709be172455487af1582282c7b288c88b93075c11387570d4e137c34f84610e762bac593863b0c26421c36586dd1582244448789150bb62c3427c83df0622314463e894d0b42152c44185c90c9e45a454780df033631122c3c73b15d6184c56b858711e6243c50f8aa92306137c3654a1f8e760f4457546cb897e1b746a58b0c87a3108473683d08b0f31f45be8ad70b8e108426f8c93230607fc7418aa88677075c3da86a9097e1ebc72641d783ae0cec000880f1c650cee59c833b03ae114c2c382e70e9a05ae40982fd244a379c3ce8cd9095212bc830840d055605ac20d458786762cdc5ac8b2c86772ce40eb89810d71075e365874d03ae000480d8ba483af161c0eb865718de1b2c91287b918c22bdc0838371070e2a245688ca11545075e59c86cb08ba31bc2c392250e9a18f40eb8a1f0f721ed41b1905305f62b9c4dd80fd009a34ac5b58261059e085475483d300e60cec78c4c6f9672161c614c7b5169f1ab43628b0683af1b2c31d81d70d961d3472687b9169e2b9e10d905c8b0f161c3d78b391852467c3dc8aff06e22b6250fc74d08ba052463783d5058e10142da879f0aca3f724b7c82f0f69075e00c845d02920b9c0eb8ec48b0f1b2c2c386d712dd1b2e59b86cb037e00043d68ae715f22af450f8ce51549287e176831107be07a41bc8a1f18aa2cec20f880320c933ae46c8c7f069a3c2c2e34ce7843a04a2672c6db12dd1b2e35c8b388d4b1b7435246b38d662c1c3658b2e99c7024c04b89591b91337640987f699b716bc3cf4cc398c24862657c21f2099328e82987b699430e6c0268ee898eb01346a74c698d8e2a9a625c985169e2b0261bd1911db229ea615c3ad1c29052e039853f011a052a614c461044e33641ac4be58dba3d1a5eec4f309852f666b0869e9783114c3ab87fc977f2f949114bbb997e17a42f685430276278c8b64bb99e3e3ef47fa4b8787220d6a35ccd1b166d1ace35986b916152dae18081f304c1293e4448ac294770c0413082a90f3d28ae5a787b893ef05142f649f388aa2d724f5c74f13d6152c27c8c9314de0b3c34b878d0df527ae1388c6905a21a5a4ddd06d0f711a8695087b882cb20040b289588b0f393459c42ad90020ab4230821f2096161c35042ad92de1192124c2ff094e092415649878eb63f243fb8453106926064098e3292df1d6c7a34905a2f62b8a444caed22262bfa250c4a1002920f656c8cbd15fd20be36286c715391f3e2f4854f0bda01cc7a447cd89821a723e5c6d1100105963ac81648f871d145dc45ef88c24192141c2830bdd1a6657f8aab15da3a3c56146558c7618f400a45eb8d9e3484444457f8c7631920fcc6d303f11516407863d1d611486136815d0be512fe3a98f46888713e4129443b843e0e741ebc57b1b590e4e5588add158e33dc53f431b82ba130412943198db6087c1ce81290d462eec6d64277958e24cc53f42718ea61c020dfc0ab1bde06fa0fcc745209506fe055800104e206fc1a0845b04ee07e400c8149175a31bc1ea863b20ae35ac40190770e760e4c0eb427788b611a4112907514961a7c3e687f883f302ac13881bf08b60d0400081f907ae18ec6b590770f9a41920fcc271037e0d04055800103f218ec6b5875b202509c60558001101e112c79b9065097e1a5c31d9142837f02ac00082770c7606fc36c82e904e2004422e8f2a85d3006c00984f90eb638da138c0ab04ee03f400081bf0db21b6c029863b0876117439d90650f961f343d68270856f324c4c041bf815609dc31d8001056e06fc008845d06310ade009831b0eb60ba212ac45d20c906fe0f780ab04ee110c07e863b000214843ad845d0e76023c34e87f909821a7c3d6821d00a617c412a81411bae06fc78b82b6888702ac13b863b0002110c290c0150eb9110e3ad808f09e61a7213bc0ab00020cbc5d6827707ae004c3df8c6487af2eb400080ab065e0f5c21dc01507cb42145ae43d780021484048432f88ba3f2213bc7ad03f2004c00080ab0eb203f408482191726225c13b8c64856f1f3c08d41bf8282375c0df811c84ef014c3e087c304e305a412a41f9815600043ae81f912b23f2400a41f98eb213dc34e41ef815600046c9880d0c6637c4632845d03dd075e51b9236815707e41388635000202ac36981d71b1a06640a38093204e09dc39e91f11f3509de13881f90c6a0992138c1d7000202ac369882503f209b4322826d04e2004c2bf42718e920bf46548de70caa0f92055c1f90156075c0cc827124f6150c5ce427183f202ac0cc81470126075c00086e9012602543b1801b056e3cf4174410b85320a02055c0ab0f5607e4000843b0216225c009410b800207e40eb80ab0f56042c138843b065e1eac21d86db23f2) (q (ReplayFast.packedGroup 6 0x372423088968d4301a440888150987346c56a8c8b15f50a0e59c84c3050648c435c428389860a0c034914502d62f24350430d80d218cc00a801306191a666458ad28caf41b460b463d88b61fea261c06910221ae2250ca9b07162a02102c2ed040a3b54240428380d218cc14184c309422ce2261c4610ff5128603486331a362cdc3ff86a0882f1d6c3fb43cda2962ac2156c7b916710a0e59c806910222e0403488150c661d6c42186a1167105e60d68dfe82d718f46bf414b8e9a4042034c179037e01a40b58001029637243a787f7101e32d4703889682970ab40b5814b0da21fea0a5c3cd0fe2052c0bc880b055a06fc000816b03a631ec14184a0865f375c08f4283812a0a0c3e7902b0bd90a0e36c84f3087623a20a5c3cd0fe205e440582ad0a8a025419781bf000201a40b581d3094217b45ce819f0e46063c0a2813b185a11a420b808d0986052c03b82830a6b1b6c21d44a1865e05e440582ad0a8a06fc0b591c10bda049c57c912315a642d459d43cd855a05ac3e542ad855a05e4000806902d631948a242ad82f206fc0348535101e11943f8880b065e00040b581d3094217a415683cd22310c362f686570bd10ab639181bf0bda17a432b80910a7604fc03b82ad0f5a105c14142ad837e000436d82ac85070c3414146578022052c2a7453582f20004034816b0d322002197c7ab02f10cb648085cc856f238c8cf8a4e82f305ac1978e07065e05e40b582b70cae2c9c034915b065a225c6e49223032232fc20f874f15d648b42f98b3f0a6a1ebc5608ad7062e2bf44c283df0c0e1e3466883df18a20cc41998a6d146227b43018a0b155207ac0f190f510ba4acc41b8f5b0432308c25d478d862e235c47a8d891cda07fc554869f20ce1a9a15bc16b065e381c15b46e79e3e4952196cdc90e9e27ca15bc32f00d205ac3738897056e11443c642b782d601a419786e7112e0adc4c08463065926064008f9d0ff51b9e03486e70b92260422a832c93030cbc37385c902d61e363c68b80906b1cc44c0478d9026469a373c2b702f20cbc034816b1b921d3c5ae87f708aa32fc7b4818b106a1b9c753869f09f21e344f5caf50c0a2bfa3c6ca2b0f7226ec1b182af04324a8c6e946e78e9e1b5436b878d09f21bec64981d904510ade19782b702d6381a15bc32f056e05ac03486e7112f37243a7846316b90ade19782b70e9e05ac373d22d17010ade15b816b253e01a40bc8e9508c905e6197806902f22de45df4179865e01a40b586e70682116c0bc8f1b1ad51b9e1978b790dce117c22580691c62322c71346e782d62eb41978f1b00d21b9c71a817910020054009873f16b20072373cdc90e9e117c3fb8b5d0a92225c94c86e6865f2ce41978586936f192c0ea822e8b0f3184596432f82d60cbc2c386b890bf2b541b58abe8d97218442e883f0d9603ac42f45878e8a3372197cb390b0e0cbc4a6497d98c22c822c3c32f0d4201a40b58d610b0e1d140b5880108c61ed44358c11105d161e41a8c6522621fea156c80108c60ab45bb432f80d205ac1978809136e161c59b87f70ff611545da8b968b0f25f40b5832f0ece2d2c2c389b790123c424c3cf2518321ddc3ba85570e152606106835292fb01a40b5832f10121fec63292b090fb118c88c90af21d10cbe59c8af90f720df419747bf81ea2e1a365c869106e03ac3de46998eb2451232ac219021118ee31d8c69167d18ee36186bf155118761f28b3f0c331b1458543e58d7e1b04586416589a62c32034c069000205ac0df80930eb63f243fb846108a61efc0b243d18fb6447a19dc8e307c641fa197c7af15790ba65718acf08422bd2034c06905d2195c39d8b3885d301a40b582e90e9a1ffc42185c885d301a45c041d78c3a37b2034c1d7012605ac7e48987065e1d6c229846100d20ba459c40699f920b54049809719c601a44f542e98f6a1aa40b242af86e22d420ebc16b055e075c1748b810cad0ba639d8b3903ae2e0215bc16b10010abe3a68bb283b721bc85e41d782d62f3c71f81d712fa2bf20ebc75b02d63f2416a832f03ae0b445e7833b07a20f945758b3f03b60adc59c41db8c3218741578a3114da21b442c8b65012e1d6c16a846115ae0b4420f8093011e256417486a909fa2f94554836d05da28c44f686030c7623dc45788d903b60ac40ee927c8c773dac1f0d2770e162e2c1f0847a87cb025c0498d6112b1075e0eb86a687a30cec0b58fc908c20b545e783e507a2137c6498b3887a33f242308ad7065e2bac5e78b3f0b8e24e449e891510a22ce436583d115510f966458d1b15a90cee0b58fc908c2467459342b7a4921e0a0ebc4c10bd105ae31d863d02d619545358011002601040eb82b70001075e31e863b02d635ec0eb832d98c225b2113cef717f21e120ebc16b0caa18f431d81c18022004c1f2416b83ae05ac196800103821a5c3ab82270f7e1a7a196c33b03ae1cec0b5800103822e9434b880f100647047d691d30002088c3ab86050659179e01a887c865b2b3c550831708420cb44db433b83ae05ac000822303821a5c401880f0e762bfc5768ad9155610841b681c1174a000434b88031682088c407873b0f5a1a62196c32d11e9088e36d84be838300043ab863d0c760b54168895919261c0436c8ff682d7075c39d82230cae070419d84530eae05ac5c0422383ae) (ReplayFast.packedGroup 6 0x104428c83ad009a0c142d7825f0c9614c40ea84f1007d14665a5851888231aa428c426f8172013464b826f1c821aa436e86e509f61462137c0b9185606b40268c970229045e0f889410025045632080690c89044e1d680d703663802078c26f00ed02e61d6841101ea149c06b81130ce202e42d685b30ee6113408b40b9822a02e420887af0ce21b9437186a901e2225c81784510c6e34ba338c0f101721b9427d86e30d521fc2293c0f101721b9427d86a9022a0eb42938e00882303c405c86e509f61aa408a83ad009a10447d28527837214663da8e5489f701a4293441181721b9437180f1022a0eb40268095035a380406b84110a3213ec26081970cbe46dc3d788e88823065408b81970dca1b8c35484110ce214ac43791b70fe312443da8e528ce310648db86a90f5e1ed4288c17b168912465938d1b164910462d9865e817303c408a804d01720254208801b1ac9104608a83ad017206b470080f101ea013419ec33d0ce102e60788115075a013405c8e0113121eb420887731c8213c42c7887d002e03cc3d7822f04be0c1425284910ffa2312208c115131203c41d6804d05f2192c12f81f10436200205cc0f1022a0eb402680d301ae044c43c80b9082214bc278877301fa0be476e44118172135c206807705fe27ca078c115075a013436e8a1f01e21dcc27a89890a62034c2c2886b01f903c636e83ad009a405408a80f1032a06b40468e0109e6035c298852f0ace045e206928700ed04561d6804d0ffe1b7480a8115012a248c4e2840c822b01341d687ff0dba287c2088115022e17542ec877309ea1444206882b0fe20cfa415c40d0dba287c3b984f5196603f400c87af09b612c429685af105514463ff86dd009a144428f4a1f843a0be412f49c581e2023427990c4924704543ff86dd075a013480a8117067e27143b980f1032a023425384f30fe3091c351451f89ea169c2964511822a1ffc20886dd075a013480a81170baa176426b85110ad600f43e580f3017a1ebc28f833f138a1dcc084869d048e1d1c91d451f88321b741fe87f104be087423784af1056423428f47f1860a17c447444118ffe1b7408a85d50bb20eb403487f1067e192c208830511d305ec5a08d1b16891fc63ff86dd075a013480a85d50fe2104449182f9048e23a2491c0690dba097c10e892308aa065c6e4817b1675248e83a8b928fe31ffc36e83ad009a405408b89c511d2091c25884a70fe211545c948e9a09a1dcc0788ecf01191ffe47483ad0bb2175408a811712461ffc4048a1f16960cfc0ee806901be289c3da8b3f16362cc45938c471fae242a513cb3318c22d123ffca1f067e07cc94784b109560be4225845508a21dcc86d816f00ee169c3ff8ccb0eaa14f47a28592943f204c439492391d201a41d681170baa176420891cf12460c144098c9b1a56238422a8a6e92472d2c3da8b1b0bf62d12474c5d911d2045c1d6804d060a1b8c695864b03aa27cc20681f10bb2287c01e87af09ae231402686e30b6a248c2964a1f8bb20eb402680f30f5e231437185b5124607c4296856b0f5e2314182879f04be0b5c11749f3938a097c2538357045d271604b809305f2097c53784a693130eb40268e010a6214bc0d985671303103485f807692470eb4026892304be192c0ea88011b2203cc10d877309e221f2400c22f012e024c40049238f5a0c14474c7af118b2d2c44bc7b5225121f601e887981fa210e0f8821704b9200627d801901f91ffe5c08b388fe7346c5a147cf832a11ba3e5c0f1035a374a3a6cdad043e15ea39dc32103a11b4669685ca8d430c1c16382cb07a518ce2a287d30bc600040558aef0f56074421d8b4915b60fa42bf882710462c047668b4306ca2ee45b88705147e265c4c8899d216a032406788cd17be21445298285248d15fe3d588788a8b0e741d782b301563b3458083a9158a2b6c1d98a9315de0c361ef876485672c7c3d585fb16910a0e0e182b3051a084446282ee840b248c2e241c786f610b4682816b91b2056a063c1590efa15c410240698506031c0348633101a00042bf84171b26071c0b591448507031c0348633101a00042bf84171b2606fc2a2830c838f01a406381bf0c6600046f8880d082e32d2063c0690c660a0c0638755138a445c3e587f6818f1a8406380690c660a0c3fb87fb0eae3a5491140c78d4201a4403873b15d62d1440a8811050618cc06390730da21d34395922302e22cc457e83e3167e29b44f68b4b0cd21c146808bf30fb22eac4b28997188e1a3445f81c724f1090e1b78a8e818f01a440886a1100e1cec5a288150f9e18cc121922315d62b5c57e80c7196a2002063c17107c62cfc3958b4b23922cc459f8a6d146227b45a58705018d1f3e350824324460a0c03486330fe63722121c6a115ae1a8403488070e762bac40a8afd168a0a0c3ab86331002447c38182428e771a84141873b177d1a8614180690c661a8473282830d42346c03486330f9e2624034863317822f243c647cf85061a8468d87cf00d218cc7b3816b0fee1cfc3c647cf80d218cc6ad89890f9d1c6638c8a270f391f3e5978b6115a91a8614186a100d218cc3aa9117100e1f2e40892948d4301a440a8811050618cc350874d1a362bec43e878d0f720df41c48abf0f7e2a323c6c01524fd089e3b98a6b044d1d363ab88428da3))) (q (ReplayFast.packedGroup 6 0x2d448e8031085a0c3c4d881c70b3e1aa40f78a5b0c4a30ec7d8829b134a269c4d580ed18fe25e442880c70b8d07be0088013002a0ed405a852502d207044c181ef0392250a0b4c1f51c620c8405a85250026004400a803b0ee6071c4bd83b30bae05a20e3c30f0382260c020898d002a004c008891d11e200c40e38f8c838301a44a64175862241a2087cd690d25032e4438901021e172c0cd86130cc1010605a8525019605d40e0896d0f5a01043548ef70026004400a83b5003a00ec3b984a30a6e1e1460481e91c622e841b3820912f6090462380ac89470054009801112da1eb40208ef7076a00ec3b98a6b09461bac2748c97181a25ec7188d9d0cf324d42698bda8083209c00980150022010401d848d0fa60ebc6ae8fe682eb004c0088015076a05d42cfc7ab0eba475a0bac0cb0f8e05d214dcf530c4a3a1a0bac3b5002a004c008803b0f5a1eac33c89e70db21b6c7f340cb8f8a02d429285d30bae1dcc5358175136e032a0bac015002600444c1875d0026005400880b50a4a174c25183b5003a25b40008a5b0c4a351a065c0150026004401d8a6b0f5a070476f83af022502d64c481750946004c0088015076a00744c180cb12da1cb40088013002a0ed40ba84a3019625b400e86ab0169032e36c875c816b260c30d87e7134a3424746861b0026004400a83b5003a247447880310ee629ac3f38d17134a268c4d3895718fe25e42e586690d1e2ec44c58bcd1dee167c1a484251ca223f44a180b5180a0d841ae88370f0a11141b1839f10ba07a44c6829b019625ea0bac013002200541da801d02ea25b449f88e9130524fe0098011002a19240348a2282eb004c008801509fa05d40058950838300540e041758026004400a83b5003a1b042d0891d11e200c426985f5127e01a44c1861b1362077c3f389a5134e26a44898c7f12f2253c3018eaf1b7e3e9c0ba49b78732302a4c4c0690bea296a4a6ca5b0f5617ec6d549418dc230021dac013002a004402089410da60ed24a0c013002a00440008a5b0bf63e32113c5d3044d03662168365061e0362113c6df1aa108863dc8221044e2632110c7b50d520d8c00a8013002200ec535822112da346c35d878d17fe2542110c363002a004c008803b14d608844a890c90d7e0072110c0150026004472383751dee08844c54227802a004c00887b919160e1c1be82271315248e03882750f0523a62749035135d0fb64ca898f04ad08061bc82ed03d210b4642830f1a1e269462a820112ae233445f83ed07de33b419a866b1711231682086a2912f2b6c5498b01098e2bba43ecd4f1c82197229bc8270ba614da43cc61b0c2a2b6c0348acc90572f447394577949227245068a7d15922abc2bb83930bf606fc5664801a09e1dca3ffc4df1d4e2cea3f8c5fb162d1f2e20f83d30ce1159e27c9079012e159a338cecd143645e2325c5fb0b8a19062698b0e8b7f2b342168af28acf1d1c152454f859232a2293c0f50356035c08d4519947e46a4617442b997210ac1ea44fb9b4e45e43f4449181be047a0fec1fd1c122d1a052c707014907f62bf81fd09fa472c190849109f62c0459a86590da612342cb41fd89fa472c495895714ea28e44fa8b4303fa1eac5a4860d0e0a19fc343866d0cd607ac5c285c4892312441f88e66892313f48e588cd12ae124429c8aad06f207a46528b8f17891246495849089f724ac4ab86690d5e2f140f48aad0a7212466678a9288fb07a4361870517a10ace05582b285bf138c2738b6684830c3c4a9895d16fa22cc469864d0482040c19a41758b423c34327817519e6069444a8b8b0e120b7c3bf428d97861ddc045828d0466228219ec17b163a0a9e2fa8b288537314447e834906720c5441b83ef10b903661f880d884df05742a741a188f611f417081a08493065c08a411384be097417f81fa81b724d42e340b9809a0eb450f803f060a43243258a6b035a02e403882a905360a9c12484b12522065408d80db207e044c34d85171475044e296878b1c5902e6026803f060a0eb4864864b043207ea01fc3ad009a02e4137833d0dba287c80a84fb00ee044c18290c90c96124453581ad0236034c01f84f323c112462da851f0e8e15ac3cf4113809a0cf436e83ad143e146406987cb0022044c2ea84f50bb21ebc34e875123aa124228cc26f09f601dc19e83ad009a1b7480a81130bb2149c28c84f31ef5149e26b8f7a8a330cf41d6804d0dba405408985d91ef6044c026833d0dba17540ed8bdc89f70cf436e8640867b1ebc19e441190121154255433d822617542ec894d231509be05c83ad01ae06cc6e94117875a01344db825e807f0eb40268b6b00ee0eb402683050b6a34ac29684d7007d044e05c83ad009a325c0898527022e104413780e909f60cf2208c1170a4e02e461581ad009a0eb436e8a1f002a3572137c26f067b353c29785bf0ace2dac03b426f8dc61b9428c4117817201341d6812101a609bc61581ad0a4e045c64b8041098217a419e86e508210cf605c8c2b009a0eb409080d30a4e06b408b804109e60054644833c8a4f19c413781130a4e1fc417f911700ed1fc633880b9009a325c1d6812101d213ec069811304be192c0ea803f03e613c486280768ce3044c02686dd09ea14c42d380770c8307cc17f864a8a4f0c840e880b9009a0eb409080d3192e) (q (ReplayFast.packedGroup 6 0x117c00a447d86f22dc41f8847d132d2f667ab8afe954742ec5494a95a14a2bca523c7550eae005250fca85162a2c0c55b8acd148e2a7a2bac5751e962aca4cdc2d11cba067c138494f862223fa477c437170d22662108b868dfb35e447e463f959a164e5818a9f156e026454242e7886e2ea20a5cf6105ce052c0e3454795e6109c57040bf817e0232278cabd15f2220c54542e785ce2ec461340f78ff206643fb403d81ee00f2220c6251629106e3fd8455002906960dc8829096105de0a58bc081e7106c7258e4906c63c8c0bb8a9f01e62a640778451154217dc5558bd91a6903ce0bb8a9f08362a847258e49088a03cc7b885f7155503ce7248e4b088a0d8c54a838314f23c8c07981a517e236441ac80150e9208948fe83cf89ee358434e41a586c6392454a838314f2392c22280f3079e069413e8aa4834b392c724844502ee3c8c20d8a95070629e41b181a523f90f3e13d8aa4834b2a8c54f822b06be292c06f80f5155a18fc6248015153a16bc278829b0e56164c2a38aa482ef106c54a838314f2392c724836300d203bc54c844501e6106c0348e491c962a540778a99088a3c8c0bb909b0282069450f8aa4834b278c552417788362a840348aad1c9603bc54c861b1e460f748308403155605dc0d287d91322266c5f6894f0f6a338432786a90e5616541e785650bd22e748298115105e163471643cf8f3e127c3cd41a5834a150c55241a58e0601a42f485f1173a19142c883cf0dfa2a920bbca9507060dac20d8aa100d22ab472580ef1532100c555906106fa05dc4d1899307ba1f643818aa50a86481a0bbc61b00b60b0c0bb844111de226430581a4943f371441991fc8e3f2ed43fc40f381e60d6a20dca951c960d8c7248383083620a440a8aad03922a6438f8a7903722f7483084011b223c0c1ac80f3143e053455291b106b200546908cd4943f0f6c0ec82cf04561ba48fe8015211e13dc29e85a9143e164c2b58e2a97bb129c8858faf06b1106e53c81b9152a106c38f84af09560a8c7d783590e3f11442228aad03922a6220dca7903722f6c38f8bdd002a113c07a84ab095e0a8c5f085d500a6046c0b68f0308352f860dc8d7720e12f7655581b90b62198c31885fb153d1c7e0dc8bdb17ba00542d886630b1216445f2891d0e3e2f825f2cd870fc212147554be18df22a925eec1b9089e24742db90230cc52f6e17e90ca978332645e48bc097b33edc3a5824906b52f460dc85d50ccd2316462869c979b20843f04bc18c6e00525dfce570c3601a45624bb981ce0dcc7fd8932976f066408a40d581aa02325d8c63717612ed62c88114861312ac25882cb06112ec631c8014975b16340cb8014865b0cb447f43d7843e1b5c1eb4ba5803639da433c94716791d063a0874300290fbe4338b9c80db157419a806d06720c541f78f26972f19a45cac66d04212e263f489a30bf6264c6dc8b18970728bc5798be1159923561b388d4899720ec2658b8a91ab0c3c64388d5174d1bc638a86f10e861d045c18014970f0c5c7318e42970b17ec58f4b838316066488d802f06792de66308b348653265c4c888d917da1fbc1944b778df6162c37f4b618df61c042b2854c96bb397c6424b59833200525a9c4571c752d4617686c304792b9e04a809708d50a3635584250e120a32535c72d1385296e22f845d0029293e1878ef28857375c2154a2b84fa0f62513cacf1baa2b8a511c8291ebd17ae22a845300290c2e18580930bd5287e84786f9001a14f400a4a1b84da094a4f9c0970ea23fba4c4c565201226224f3c1971f4927163a88753002926de2248014812302443da4247936e271425482f9048e1a7c0848762938b062c8a38958936f12c425582471eb21a7a4d8ca9306ee2b6a4d4c3771519263635f8b18931720840d8900f0955023e8489086811b02340474619934a3082048c3e50c31023e048808f00292626378869c92f7158437c496d9d4615f24b1c7170b6e1e6a4a8d061089212b24a6c1b90baa30aa4a3c21f0dae140a04cc0cd03d20d9c1878d1517de02623a4c7490e8e00524a1c6630cc216e42f0493f8c4a2c7248ec82113be12aa478c4f51c5922de3348a8b1b262a22443cae515ee2b441588a888f8f318459947858d862a7a3b9c6c315551d7658c8b250bee2d02375c5b91b011b3e40a8e328d270a64184464d803601d42b5903a8063175402680308b3f30ec5e98f528af32c040348af2896b20ec25a85c48a4b11842318caf0029131e01a80370c9a2832161c7e705861faa251c6d30db607221dac3ad187d0ea645b883b02620aea1d2c0150c6e3992120c6251d0108861d281f5904e1f4a0f7c88313f62b220e3c463002907065798a0b153d05a687887f90b221fea063c4d3150502d6026896280832b7c54184c7159500ee63687370af21a4a018c5b90dc614c200ec3050dc636d200ac0110442488a008c013002200540188ef7199a1f5401d87850382260c020898d0ee600c477b8c131c6210b40098011002a0ed400e8b831362251a01dc0311dee070402083b5002a004c008803b07521b3c36d91d6806307044c18041131a004c0088015076a00743b98a6b02d21e14018898b136202d41b0841f0fd102d64c58379003a0bb44d5885106c2107c7d94031808226340b4878506f2004c0088015076a007417681c11306) (ReplayFast.packedGroup 6 0x1e3656387ab15da17ec57080010a6a191441186d30eda0e7c2eb87d28edb1b4c41181d1009e0f1411385d30b7206a427a865d0a9e063481c465b8f562bb40e88ae91a9a11f45728535153119168df8ac715da1eac3d78aeb1562191432d8e471531021e7db8d912106021a32dcae915da1eac57587af1562196c1be8add212e1d8e6308ae48cb72bb43d586558f722baa322caed0f56346c5754643862a032419a4633900e0e4c7b385bb97621fea0b4cbcf0dae30740b4824c8aeb22ac10844cb9cde1a0433f81e3099514fe35f8ad4899f25a426792468a5b200c3fc4519965216845a041a1870a0682146c063051914563558d9482d70d940b544e58fc61392072c7d501c902463d9809089bb0c3c66842e7862e0b9a212c0690c6505363558424827b1aac41a408d827a02320a1c14301190346068808c81a7034c04641498292023200cc0190299005e00b814c81f3005c07c40fd802e03f2248ca850bf62a4212dc3a104b511d604d8a8c88d32c7456c9151152223740738625109d110e2dd8b48879b27a45168a6916822d0c04d8abf151a2b548218cd315f5004640787df0fee1fec3aa845500210eae06080df02410e9648c91a30b9633040738a8287273d9c23183a4865f2034194845f08ba0e92194c80d0ff61fe43ab8bb081cb03948e0431b897e061a179c1d115810b8e8b1915084f33b5c1718dcc827f04fc0464013802609e413842999d8a00520c3c0150ea22e4a05ec4451ee226842018cfd095212ac6fd8693053201dc4d688fb017a023414081870e3620ca137c6490c2a09bc87b409b8f5602ac04d8b190bf62d0213bc62523a230ea137c069163100ee3588209115a235c4b089a3047a3e5c103803b05e505ae0b58cbc81b30db418783288163292c22d880d0ff61fe431c86371a4102ae0558b250c0a3ca2055c0b1125609bc413881916821eb457d899704ee2d0c55f8b6f0e0617ec58c80ab15d2480470d40b183a209bc058881b104e474a058cafb064209bc13b8b4314d228b44f480b1098a134c58585d90f562d0441885fb163202ac8e283b30a6a02d40268ad50cb6430c06c40b18b8a03047948afb064209bc13b8b4314d228b44f487d50bf620c458c85d701562ba48e284a30766002c29a84bf23622b543c680b1035e1242137c277168609bc3d58b410f5a14d42fd8b1901564712137c277168629a451689e915aa0c6c57d9043065e0d8c1d983ab154e2afc187826e865f3ca419785d721dd0cbe56a831b04ee410c57d8b4314d228b44f487ad0fa62afc36d830f06ca2a9c194c1e904c90c6e1d887ab1dca2c2c8e987ad091a2afc36d8aa700a60d9c18ccf4101821f4213bc2771e510b3618781e91d6509de13b8d93166d0ade2eb83b1091a06e436c86db1c662f240298bc11f4909de59280690bee2c62137c1e91e5209960ad83f11bf9096e20784a6849b06644ac424b9dde1a1a123cba5022507ee7f081fb00ea222a0a2c57514fa2abc1bd8ac8825321e4567400b80021b6c0a28ce710d601a405580010db604a4005801504961eb43d580690a42049c123424b8db618c4486400b80160ecc12585d7035e18d43d685ed031e0cba125c0690002051409486db01561eb40348b3d0ce21a7c34e81ff09be457c4d288d91906285a123cb3d0ce22c8c15b89a300b5051600587ab0e56051429c91a0828b000429a81290016000436d8069015609942eb86330f5613ec5aa89a282531eac00580010db612348d0400b80021b6c03487ad001604a41d78825060a329c0a285371b1a17b42f48dc1193a12bc0c88014828b003c32c85dc82531eb400086db00d202ac3d5812900a205141ce821f0eda32c45d282a103f5051655e814515de2a4c5a491cb08ea2b6a0a2cb3b15f22a2c67b8ad282531eac3d6800b00021b6c03480ab0252174c41185b90fa605143a486350cb9051634f824b0f4504a68cf928c80171eb4000806901561eac005853522462a2c59d8fdb157a033457c837b0a31002e00580170f5a000403480ab028a09941d786db104e14dc0288535025209820a2c145104e09920a2c2f9075e002c00086db00d202ac3d587d30a6a05142ee831b07ba091c0e98c7b13ee005427a8109049a14b2123c26d0c8a06640c684aa828b1b6c00c80690a6e0514136895f0a29051629b80190db617a42f6815d028a110a094d047048d002e00086db001609bc132825b02520874166425b80d20004005826504ee02ac3d68fdb0f56448c36d872b0632137410e82c909e6014459e825f04b60d8c1d781dd0ce213ec4d289a3119a23644c992ab22a244b45b783cc8633000436d826f059b482c2f4427780021b6c034831910d602540498762801700043d591230f5a1b6c03480ab011a195410c869f0ec60b3448b809304ee002c07c846906360f7419483af094e37042f64329a51a452c8df400b80021b6c04682190d3e1cac32a80690156002c07c85370ba611a431986710fd226944d188d9132645445af839284ef000436d808d0caa01a410c869f0ec6024c48b872b0f56448c3d680ab0c2614fc00580f90a6e11a444b91ed0ce2269419488d918fe45445af82768a7f000436d865500d2086434f86430ec509be034853f04dd0c6e59e91491d6a3892137c31b0f9a09ba18dc58b0ec64aa4049831a882f1fec632841717bb)))) (q (q (ReplayFast.packedGroup 6 0x1d1459e818d15a61a647dc8abc8dd31fc40c68ad31c3617743a28b3d0e5607e459c8b730d6f06fc0ad46a5891a0cf234cc1f90f5a2ce22eec1f91672386c2ee8823233d17760fc8b390bba056c0df87f08bbb386c0fc8b390da61c0c3ce82dd031a2b4c2ee8b3d086e181459187ad157a0fa434c8a8b091a2be434f81ff13b51a660fc8b390f5a2af41f4818d0eca2b4a2eed19f1c3607e459c86d30e06202c3ce82c90595160e4088d8505972ec43fb41f983f22be40c6869883f306343ea8ad303f238243dc8abd161200641bb803f151507e670e8ad2831b386c3ea818d0d4a00a4552801911e207e41cc876303f21a940c684fd1c361c0c3d686d3073220943cd87d30d3a160400a87c31b2217720fcc7d5031a0b2c552801903f223c228dc58d0d6d07e616581f90d4a063470d87ad0da62af428d9013002a1ba40ad858301dd1ba628d8e1b0da61a940c684fd05962434809801500361c0c22c86d320263f8c374879d031e31c2486c6d32065146e70d86d30d4a1a7470d87ad0da60b2c0fc818d09fa13dc2b38823164603bc2fb815b037e2c5a165c6a50a3507e670d8703121a118c230801503f22ce416587b8921b386c38181f90faa1a940c68e1b16723edc57c8c8f157a421c55280191a7523c669d8b388d4b467c70d86a50f5a2af43a4818d0a6a160e27e80530b0603d42eb839f035e048a3e1ce1b0da61f5432c848d0032483a352c18d1c122ce22c1caa500562a2a165ce1b0e8e1f540148018831b386c584818d055b1d1c478418d96120b2c70d818d09e61a948cf8227055a013a0c6cb090b060632352c6a51671160e3ea8e1b233e0ab42c18b38855b208c1cf8ee4831b2c248cf82cb009e386c38185b9055a1a9459c8c8d0ba6208c00a8ec9031a433c26d42ad9c360b2c3ea8019152e0ab2352c7d50b070b2c00c87b88597386c38182cb073a336459c451b8052386a165c21f209e1b546d68c1b032a00543a482cb1dd21a9428d879e83f31b4c40585ef0e8a1f0c60e879b08c6160c0fc473b80d21eb40df800b092703bc0ad43cf90521d244e78749002a0bf43ce43758e921e7a00ccaa50e762ce41ba8ad3122e273400c9123121a28446c8836317e200543a48c0f06b208941e792508033448c5088917154a1cec59c837515a624344e68d910e921c0c84884930032285a249c90d154a1cec59c837515a6273450890912246245c6c887490e06124c52586d519b5292e5528a179df62c22508c73b167227de82987b493d317546bb473b8e762736552890d122e448c3818abd06ce0e045698b39104a27343698d910e921e6c809869d0b0200524e6cb3b154a2af41c08b3912b300043f84919889a113c00a490d954a2be41c383791219245e5458aa506fe0e2c486c1d1167123ee414840d095612a40db830300ed1ff65d887fc80331b542d7879a802f00640c780168033470c0c780188aaf217405281eb0d0d132e2bd83588377018c2af855709963ab40dd43bd82b62bac1de8e0915bd1cde39b8bea8bd7204c39f87f90fee1be42c485ea91c31cf443cc5030e32315a40dc6d7060a3e0c3cf88291df10ef61de86a9103518a631484310fd50ef61de8ae502b631845754833902a42c45e0481b82b61ed457543b5837220a41da46558e2221821dec3bd103620cc0ad865490670d040ad8aeb06d60ddc9228ab1007e29fa40dc15b15d6322c56e4763889a2fc21dec763158e19141de8a988f93184c332476d8b7220a42a7874917250ef60ad83bc8c8b087c66383950af507d61cc81f4896716245db40f9832a03e20adc15b0c9235ca0adc7ad02b50f1607080c502d71714531810c82b72b8c40d8ab102b61b4c36d86d915d22a6402983c502d604962eb88271cb206e41d882b70246199c09281970b06191a0b5cadd08fa2e6a0adcae302d6056c2eb84b315ba21e45588a7f019a014456f881b158e3f6c1b480e70f920f1412384d303fe3502259c15b0bae2e6c53f8ab10bf62b84034864515dd056e0b58ab1103627345268a110f562bb42fd860f0c1a2b840348aef0eda2b7443c8ac70ce23f6c419836502b609940ff81c3119a236463f869f1cee3eac39584b30d961fa4742826a8c8b33dc322476d891a209c3e983af078905ae558881b139a293450885d30f562bb42fd860f0c1a2b840348aef02d62b7424688270a6e29fc3e98a99019a1db432283631e9a3e04574830f0d860b345278c2f0cd619b446483f517da2df463e8da30d9505ae3d58aed10f205aa44bc62b188521e61a0864482d717ec570806915de11c4558881b139a29345088ac70ce23f6c1b2816b04ca0f1c0ff81dd14fe1a7c39587e91f722a641d98b5a909f037c2e8483587260ca2419caef158e27345268a1115ba19c40b5481b80022b842fd8b9a845b08b45b7481983720e5c257480f82961cfc38a8b9f223e03dc23247cd8d821c240f38ebe877b393c5754189860a204c22883bd0f9a23840c490808f9b11441ca84a88ec719145758add158e1f343dc836306fa0e1c5588a990ec6200e843821f0dae15ea3e6c64515d6346c574478d8862368232dc735085e1fa2322c7ab15da191403485fb15c119163d58aed03a2191456385fb15c2000429a878d0cb62b741cc8827024a0f142e98ee2824b209c00085d71cb23b940dc863100a60494333926922d1) (q (ReplayFast.packedGroup 6 0x2e12058c58b0ba61b643d581d1030a07d40584185955a07440f483210b161b643d58b490c9229d451c8adb05660d9c058815b091a0fa45e58a931f6a1d9446480e70bf606142198c7d0f7a18ba34cc1bf1709162e36c85d3023245dc3b6454d904e03ba26dc6fb0dfe162c2a642278c4a2bca0d4c3d308b2115c00a41198dbe208c2dc8699023201d42b58e7c82331a6426d85d30dbe208c3e981a902323e7c113469989b6174c36f88230fa616e476481190ccd136e2dc88230dbe174c02782270a6612f434c84da8c9707f456245258a4a421a296cd67049a14b22f7c069067913c62c68d6683f32cdc2f787ab167613c40fc8aa503a211f457c8605091a2c8a0fcc7ab03f22cea31cc78d17a63fb22f7c7ad15161eac59d8abd019a17ec58b81bf02b6448c0058a3f06fe2a922c2c431033a428a2bcc9ad00de426a282cd03175113c63d584f10af201a489185050db6014c3548b3716762c245528b3d0e6a1ccc8ea8b23037e134c0ad858515161834307812515f2363c802824b0c5a079c5c64585837e056c5848069167a2a9453289e51452134c306860f0b0a265c4ab887d0f9a21722c2c6e71e3e21a443e8e750c5a44222bcc7f11675143623e81d08a0b1b64278cb3b22762cf403480411c4111de95c8b3288bb0fa44fd445b8e7a1bea22ac4cd0d05035606a80be882f1d0c37d40a788e21ed46308c8b014e1afc59a8adb10ce2d0a1d2c6dd19610dbe30a861b0af10cbe5358d0b1b5d0ca636e886a85a714a4810879e84ab26ec56b40cb900e0952062cbb10f8502c65a48b01168611f455640ad8e621cba020c041018a2034056875b0eb223c45d880ca815b01040e880ad06522ec43fa875705a635e400c81ef1ce622fc188830f02b602c456943298082031440687fb05b2327c00a85850cb90b362fd8acc83df0f741f483d302b5032e64f801480831eb4020409b8e0a15f2020c80d064e01a406582cd06521eac0e880ad0ff21fdc3098bb108a6010404d866921b1026e229806902b622fc4a7889b132e2404464809b0bf6070204dc3e9101a1b946ec908b16e207bc3758474808301a486c8669117e23f44cb88d7065e1d84578804116e214e404d432f82b619a44a7890119810ca64068296859b203419382cd1fb50c9e3fc87f708ba2ec2166c80d106a02c4193815a852f1fdc8088bb08197032c14b42b7a15603dc8088014852f364c40687f7176217bc56940cb8196364c40687f90fee402c36d8aa4819708c41a0880d01962cac48b8367056e2aca065cd93157a0a5c3d5880d0fee18e480586a90da61b640654297901a1fe2065cd93082e056c118805322460d04062880d01960b3423a88b716762e8423e8af88197039c59d8a0f1612234402280ca84a7082423b8d12830706c400a40b1901a116c058863d0ff20e7c31c8bb10c6e0b4c4ac40c58f5a0314194880d030611842318bb118ca00520c1c0c51b260a5c0ad83290bae20340e887c515a6094c1b4818284a703146c985d71515060e7ed841f01ce2ea446b88dd157a314448089330b9a184c26f8c6504a6115457c83df09e1040e33484d317c6253a062c7ab065203142308463002a2ec4406883508a20a5c2e986490ade056c6bc8dbb2246060c49a810316762be41978b2f19822c2a197c57d132e255c75b8d830cfd060e891815b1676264c7ec410380d2244449a8961167643643f18b09109235e427485cd03061abc28682c10bf618ba062c0690f56031456685fb15b103162eb85d3052e056c062832f074a19a418b836f02061bf21d2c935074a184c639890c865f1eac03490d8820731cc30983a4818b0ca420f85d30bae01a40628b0715122b44269810311ae1d7c3d68aba820724a46678ea121b103162eb85d3052e056c1978f0f0cd2237c081831711fa0a5c0ad8069101a175c2e9832f1e1e237c0818317074a184c3348329083e235c48889610a1a2f5428289d516062a0c31380e711fe0cb41aa8bf709d61eac5b480c50c9514166748d24820719a45658a7d09a613a42e6893d12222584282850b1a4a040c3b58bfa927b19a44aa88fd198a43047ed48df8cd2174c49a893912aa24544b2836f1596134c2748d250a0a1dac33f436f926a0a5c871815a865f2cbc56a91ab0cd20c5c3eb429786520cbc22d84170ba6175c14b89671202243459642978652117c22e8015101a2ec43fb874b0b0a116c197841f0bae0dbc5468ad5052e400a1b7c5d3082e0ca4225845d101a2ec43fb832f15f2175c20f845b0e56267c5968a8b121a2b4c35a893d06de31dc46f87a72549267e2e9832f161125667f9904486530ca403487f11c21245e4ff8a7b06e62aba486cb0915163dd456948f1901a16ee83285ba882f203412ac41704aa2ec245dc15b0392074243ec957125619fc2e280c51eb5210e677899f13851f0e5ee87fa8ec71b7c2dc85d30f4a1f4c21cc43910f91cee02688430b7217546128533097a034c928812085831a44160868c8dd310c4798469980e616dc5bf41f980161fc200cc1f9167200644ac45dd90520c142ee41f998c207e22eec5b9117507e600c8b2c831b382458440199c3607e459c86d30fe2177457c80191516123439d40198faa063456981f916721eb455e830f0dd2269446687f1001600646ab8aa48bbb1ba40fc8b390fe2002c5528e1b0bba) (ReplayFast.packedGroup 6 0x1d2c062407b860a0eb46954079811a01da02ac0550f7101661c7821f210e1b742bd4057843e3e3a02acd1b14d204245288371149201f403d807900b2015402b829d013a290403e807b00f2016402a8057128e2e32084c23f021229141c18a3d06d6292404e8a41060a0d8c03e807b00f2016402a80571c12295402683a5053b31846784109813a29041828363021228f41bb8a4918c2298410f808f0dae32c4827805082130274520803f021108fe68d8a68805f0c1441483b51232358401741099c12295204ec10914da01e403d805700fa015402c809d19e21aec3da4109821208ee3d58a7082130274050c0010e49027603e807b00f2016402a8057171a027405087ad0f6a29b2050c6c7014229b2051c1bf14b102863d6809d8eb629c405080a3047629a438286c30efe1d6c5388a45047629a40f486c30e0a1424050809d12ee22bc6298ec1047e29441b1836703fe2924084891906b108ee14e857f148a1d6c53885090462140c29481ff03b208a411d86eb14a20fc424146eb8eb629c4284850303fe08ec45686eb149a111484d8e4714da06fc1cc8825135a1dae6fd8016890722c447c837909050a762bf8a45053a14242818c570eb629c47238a6d037e1c962fd8a588aff1cf4522875b14e214243b587250afe08ea392c3dd0142027c45688b10dd623e4526872513a6107c2008a5106f211e23b5c5090e7a29143ad8a710ed607fc11d88ad0dd629341ec8bbd0df6278c0a08988847707a4050809d047608fc1bc838106fe1b245288a6d147a35c452a476b8a12140a3adc75b0ec31eac536475b8eb629a436187b707021ebc522475b8a1208c43d58a6d0d8e157c40f896b14a115fe0ff85028abf1cf438a86fb0df21e743cd8719058e158484c83068a1314246b08a6c8a131aa4050809d0146074436986d90f5607a45348a5514e21c142698ead12b625744aa8bd7116625d4284823f0ef2137c61e45458d4e423c1ae451b853e27ca248c9c314390ad615a82ee88eb37a458e44258746069215dc6350c6200520fec0b10fe62d1a0fdc27b088e0f4a0c2c2ff00ed02c62bf81850ba602c43d58b4903f62e120c2c0b10a8a02c40c291cb0afe1eac5a481fd168614e43d6886715262b1432c8adb061e0da458083f11ac507f63d68ac516222d2438281fd1526014405881850a6a2b6c36086db23960da406685c5124e24b45be8bab0d0e077412e81ff23cd07f605881850db62c442bf848d0f5a2c0456281fd16dd07ee00086db084907561d78825060a1b844a087ad04c207540fd407f88ea01fa0bec11b023e1754029402f837216c470587a31c1a00ba09ac7410df501fe1888c5107d20cdc4c983e902be25a42af80230dd6238c18888cb069221144328891117a0aec2fd89930c1e25a44718311019223f409a817d248e30e403f8c5888eb264c4b483110cee23f2229c8150fbe20541658bc90eaa0052164ca3113da2d9a044c79b0f3a1a7c34e85b10b720b24044822885971fe43fb84531761093640882ca815709340558b85049a10ee3ea8041067909360558c5113260fa403480b100021b6c212824d00d202c400582230db6219c39e8ea715b6146c4fd898315262e745dd85d90a96257a126cecb168504ce136824c80ff01fc09a40ab887602ac4c98ecb21de20944c9843b1d9643bc18883e918a204cc00089931d9611d421d87d5077625a48d0870308bb1cf443c86fa887702ac413813300021bac6288993125225541f48311064212447658475091a1f4c2e9843b137a28040638a8d1506196453c860d0b8a23f430786c91d5a03247a8443b98a21244413831107d211d43e985d312520c84066845d1c321cc421d865915a91cc67618a9c88eb1b4c36d84751c322a9a248c363075e0ec424840ab826600040e08c51132624a41f487d506220c844f58ecb15f61b4c41187310fa60d8c1998a0f019a2a6c0558a808e63174c2eb8af1123e2a02099c1c10faa2a54099817a89230fa41888333141e3a5a099c1330bf631444c98491091a1b4c7658b1889230fa41888a8508ba38645668535153d04ce86b831102650706471899316de109c381924704c61cc400c847118a20fa41888605110617ec0e0845b0001070662887d503822c4c29c84908e63264c1888c5107d22dc4441847485972f243a087df05951cbe36b8f8281571b6c29c848d01561c145af46fd8a6a2922375c31107d217ec4c9896918a223f437580c90cee0cda375c31111fa264c4b4807b00f2015447186eb111e22e409a8c5916991bae18888fd13f226d43358349107d0cfe0348a1c83ef07dc19f46e58a6a0002053cb01014e2d1a35ec66d063a226a34ccbf1239a0d6a26dc01b09b5089e113908a8c5f1f9c31787e88cab2bfc548844315b21fa407389a50536236458e82b10d6d192e1038739085e365a220c4410c4a054c58e42218ba60882317c6250b7d165e369850285a70b4c37d40b1816215fa0fec1fd132d10ce35e8c4f1de902c655684331686208c317818503a207a436987d306c602c48e58ca50f5a1eac5a48b1114ea27d451c85970fa20e7c24680c9019e2b6c580830f07e2295c68388cf0cd619b45d5883f1d5a183432a462f8162175c3d685968867399c382869902b602c458887ad03a2192c4cb8968856706c44a840b1816206163d58b490002))) (q (ReplayFast.packedGroup 6 0x240442441818daa153a089c0550b8e24d42fc8955125231440b040fb95ce11ac16c899a816b2efc55c40a984fa09d40a181390a8201da050c7150f56207c3d78ac1014202d405487e08143207c38a87e101421cf438a86f90df6100c4ef841318ae150429e84f90d4d02d63d58b0d103e1c543f087ab09a62cc433487af1582100c575831101f602d4182889b1552254c68e40fb8f56277c3ca85b71ca902d602a87ab08062bac4ef87951d321c543d78ac1062215441ee8b310d5e134c33489ed146203ec8978b470e56394444d87a912c2254c47387370d1a1a3c34184e3038607ac73883a91dfe0f0a054c9df0e2a1eac2da80a1166202a455486e31be9028639e80a081531eac07d8b4708062bac18880b503d21ac405488a281f71c542f540a9816a277c201855107ba01543d58aeb0d6207a4344831113da1d9c3ea88bf0152226c72888e51d32254c464893512c2189407d868107ce386419b82071de21c4c064828b0b960f040c085e681f70c3c1b381e91136232494440dd8dc63e0a050c81f014102d640f87ab196e19a45988b3901431b5438a8f830abd01c604e82230db61eac0e887ad0a6a028c0898537030e08fc05087c1016a1cac34e869f09e608640e0807101ba03ec19e41d3a012284a07dd185017e03ec2f640718146044c05087c1013a1eac0e887ad0a6a08fc05a872b00e601c4394829e838306b48068c2a816b14dc05881d5037e07044bf81d318f602d20eac537067902863d580a3022614dc04e85350f5a074405886db1bb2028434e872b047607060ad81d5134a268c46c80ab05c5028636d80a3075e1f4c0898dd90f5614dc04e85350f5a0744058851d01421cac34d825d03ba0cf40df815b0382075415dc07f1345028608980a30a6e1eac11f86db0446061c1d787ad0d3e0864050826105fe0a7c3948565173a0cf214fc6db0d3e044c05185370f561bec11d8c56847f044c05183af0db61cf424488251d4e0c1428b87a28227028c3d686db02261cf44128ea7060a1964113c8710b021e8a089c6db01460ebc1138827091a014404e85350f561eb40e880b10446044c166829f057608fa14fc29f22c611a2166c11301461b6c113848d0a6a1eac0e881bf053e2b643208a9110a6333a14fc5fb145e2a1458186790b95044e05183af0db61eb4113848d00a2091c0ff809d0a6a07440588113037e18945178acd150a2c0c187836909a636c41a841138c26028c1d786db0f5a089c2468051048e0864413809d0a6a07443d580b10446056c11f81130ea2057428d411380a2091c10c801503620b34395869d022613e4260829e859b0b3486984ab083e11a41f48b88859b16f4331423f848e0864816823f0ea200540d883ef05fe12c48238260847f1a7494a819f1425089e29a81d10f56027405886db044e1cac34e823f0c2643fc3f28e4521ee1c140df815b216e049c601852109f108fe36d809d016214d4113872b0d3a137c06d87ab013a02c429a86db044e1cac34e84df19021fac0e8823b02b602ac8b1423b837e0cf2113c0550f56074419e81bf02b607544d289a318fe02ac8b189f1146a2b645948be721fe2c3c1a48c830b96181c25c851901d620dc5a086c1014a367a0eacb7302521f9a0e0d16317fa3c020d5c65903a9044e089827f0d361c044c486fa828b127c12f82610432411a051c6db01461a7439586a303fe14d404e87ab0f5a3a9c1e681d1016206ac09089a3132608fc11d85d91bb201342988d5d1062194c65f40a38f56027429a87ad03a202c436d80a3028a06ac28181ff038206fc113829d888611a2113c2cd152a0c3c0a283f111d6235c4c98c5111fa347c3ec41ab828a02c41e681ab0e561a7c0ff81c1037e08ec4cb88d918fe089c475857715b107060ad86711afa070457f8ad9061a2a420e0c0550156235c52f84c7159227241e38a7c83570f3432a81211346264c05586b70355028e26f8535013a088c36d80a303821a7c0ff829d0a721eac05884e51f5a074418588d7126a23ac09485c686170744055815b037e05ea14ec4df0f561eb40e880b1079a08fc4cb899112ae236463f8bed02421cd4399829d088620f214ec055061623ac50a89d115e2368c14e430b80aa28344e48acb1e7e0a7630684d30d8221a43078556847f1eac0e8823b037e056c3388d7d1d9601544f88a3515fe2b6458783df06ca22644ed84dd1a1e077c73782e50d9908ee0d58b1d15fe2b6418783651f61070626f87ab0f5a0744058872b0e7a1d441e684f9024226944d18c7f1326238c0e081bf02b619c405584e51112482c0938c02838311d40d5cb711529048631781bf09f5028e1d986db009a13cc27a80a30e7a042634d830a814701341d985d90db6088c0c392911bb21eb43d5809d0d3e08648068dcb024206ac0d7842b106227bc4f184190df602d44df8798814326547f086fa813b1b6c3a7809d013f01042f7409d8d3a13c42964055847629c402a8a6d0142015453681d1013a290402a8a6d0dfa027c528823b14e2042404e8a4100aa29b436d80a314b206fc52680ab07d210dc4d18765184228f42468a5c814708ec2fd8a70813f042411d8a7100aa29b404f842d06ca428c47a88f303822fb45268c3b014508ee02a876082130154536823b00aa29b453a80410c0a2972062c1af0ccd01f640885831b0a) (q (ReplayFast.packedGroup 6 0x30c4118b170e821cf422481b1162a12b416e862e8c7b11a43d680c301621eac58e8ab7031e03642ec8b1310460acc16e862f162a1b4c044462f8f5a2adc2348a9f031e2b341b3830f0bb22c4c06185bf03d219a4104823d11fa22b2159d11d0b6216dc1598014831f176458980c30b7e208c2348a9f0f5a2adc58b87ab163a14a4579822d0e06063c22c84570e8200542d882db0445063e4118dc507a60f5413a827b0d42187c1158361031e1d0461880148c3f1b4c39e879c81871eb455b87ab163a17645898469153e2c6423e8af3104e030c294c399135a11143b5909a818717645898469153e1eac58e87ad156e2c6423e8af3162e02c40a98b150e0a1e140f48acd06ce20ac061841f1b8a187c31786d9118a07bc1ea84f509e614a40a180148c5f1eb4234863e8c3f209c0dc8f3881871eac58e87ad156e11a454f81e901622c643828785159a0d9c41583f507ee1764589847d15e6209c0a98b1513b2030c542848d03720ec436c84ab00a611245d040c383d21d7c46b89550d0219ac06146118e0a0bb47df45ef88d22a7c2c586d3160612342f5c02b150916fe2348a9f0d921ac4581858b1629030e1bf87a70cda030a06ccaf308d22a7c4ec8acd0b7e03622f3c733067d17663d98e990c0a2c72234c7ab08d2176458a4469867a01040588b1d02a62c6441186e10f5a2adc29c868908d22c0c2e985370ec61f4c381839d170511a619e804101622c740a98b190a722a143d68ab7019a19a430689d909fa134c3578bfb0cb2333c68b871115e624ac1bd84688bb301c458b44b3887a3b4a0e7c63d18e6073a099c1331ab50b163fc84b30df104ce0998696839f3d9c3fb846b0ff5072e0e581cf0589174618d88a9041d04760d7900d023916d64ef8bcc8b072f6c00a446b88d61d540e3446ba31211aa2bfc3a7217d15de08a8015229a1fea230c2191749071e23081c68aaf07e459c4555880a3b122a7cf9916710b261ae835b03fe0b22296c1c31135148659391b90c2a01a458d451d91520c6a28dce4915523f9456b43a987522242164c41f059114661a882c6852b134c5e2867f052a142a220c30d058d030e0f4895518a23e5419a82e301860dba164c81706a5044e3128441163100ce019811280ab015416441bb806601540dd451780aa155a056c03300aa02b201dc0330075036602a803301b1099602a803304c90a3602a828c896b00cc25a40a580aa029216fc03300aa0b7a036c055006601b228ac03300aa3c9a102c055006608120d0c03300aa0682100c05500660802285c0551141142602a851489f300cc02a86ca87c300cc1f044f18066261a272c0550dcd0fe602a83f8898f01542f344b980aa1c4a24fc03300aa1fb20f2c05503c9124602a8d8a891f00cc02a870a89130154308448380aa00cc247446980660154941443980aa00cc2aa442d80663d6a215c03300aa34fa1fdc05507f50586019805502c10786019805503c10fbe019887a87cf00cc02a870c879b015467a43c7806639ba1dfc055006639d21d9c03300aa187a1d7c03319e500260198008875300cc4204393806620ea1b7c033107d0d460198836867f00cc02a8b64863700cc02a886c861b01540198868861700cc02a83be810b00cc02a808480cb015403242e380aa2182166c05517150b1e02a885c853f0dbc57a428b8a7235c408c4247835e208c2eb81230fa61e240cb8664847f0abc3db42238f4242541834207840e2cc207cc35d01f20d62110c73f1ece0e4c3fe420795d62bf45548cd715ad070e8cc8aea83832d1c5758b3115ae19a433e41878dba0c6a0b5c2c70d2505561e083c902aa02ca047ce4f007e023c3d78aaa821b3d4c1a28c3a811f00fc3028aa1037217546bb8f22806b06e44f44033806628c40868a01006a041c50a4035806a28b40198d1b146100d60198a31021a280401a8a050382289460387b91c1228241bb8a19141a087c827808e821b00cc518810d1a3628b2086c033146204347048a18821b07045128035140a1b5c0198a31009a1ee40868a15007e0c145048cb3047d04360e08a250dae00cc518837d06e22824506821f18be328482791cc806b00d401986c7146100e66c880378e9241ea01ac0330f6a28c2019c03318fa2122019c1c1144a05ac50c86d9006600d443f8037142a088c29b82210ba612345028a0903ea28044ff80cd021900de01b8035038628340c38a210f5a2824187836506a2237448080350072173c485861b040d061e0e18a0d008228e40e8803711d6061c46e41c388e226440e08a2502d6286411187ab0f5a14d451a8a0902322dbc3828a2c82d700cc01c816b1402134c0e18a21109224e448a850b0d921b0450285391459081e19f8a3882d705ac1b184fd01fe01440e08a250f5a28241bd837f06d228545028a0d0db6087c123416b806600d4269816b019a081a11fc36b1419081e3d68a088383081c0e08a390082088e51081c38f56181451a41c1844607043568a308383070c50e81c114421eac2fb8a34838300e40e18a1d006a18942e88c7f134a124411181c10d121cac3968a2d10461abc3588a19140a174c2dc85390fa610e43d142238386287401b803500721ed451882230ba224e44b2884a8447189430a80b1008228820e1c1c3040f318451841c38d1200020e0c03700721aa44258967030f) (ReplayFast.packedGroup 6 0x1712092cb3b161e027c04c86e515561b243d6915d037e056c5618311000219045a4812515fe45841bc83df14163d5446788e511ee2eac1e08e7f1d5a098c5a0822f8e06116a092c001045e08f436980990dca014c3d681bf024a398211ec0990dca1eb42468e60845f027c04c86e50f5a06fc24940998f5a09940df815b047a02642eb822f013e03ba132c23d0132175c19e422f845e0994320826f045a2c72137ca9115b2039c04f8b491ea624d449487ad231908be1328a9115b219041174265847a175c0e7825380020cf211ec253047a073c555423d84a6027c5a48ad90c822c3c4f886c90a2609940df801704de2bfc2fa8b29167608f45a0893f040108f641186d30a0607fc0f48367061e027c5a48f6311ae236c4aa88b11d5a2cec11e870305ba187a137c265037e2b6404c851306ce0cf41d8823100a60c6458742658a2608c41298099013e2d2456c815b04ca2bfc1d8815b0642153425187d284cb07a41b38b0f0d92027c5a4864107be282c7aa88c9167623dc5be8e7f14be2d040ff859684a7026456c82531556074404f8001002e2ccc3348b490c822c3c4f8830f02c623f444d8961067a17e44a985391a322d040f581e3135e138c13c4253813e2ccc3348b4915b2190411882090f5a2b0c880836711dd08be28980cd061e058a116c0710015026656c8a910c8202640e880cd061e058c0e7c0711675058e59986691975026658787ad1556026456140e9966611dc3348252813b0564032c5a300ca2492008c22f0c2602740088e4501d206fc0ad87ad00e203ba05ac4d317ea3afa04ec22d1c8a0a7c04e826502c6202c0e7847d0f5a02d20e7c26f1649027604e81cf046208b400f81631c8a202c14f87d50cd21eb43ae80b50e0a1aac5b883f1132e2664680895712f2311c5f4857303c634243138de5117e174418a83cd0d2102761168e45013a08ba13cc0c9019e1462116c163053e1f540348831016206fc0ad822d025209e437080010f5a02d405588d711d607fc281822e84f306fc13c815a845b06fc0ad822d04f301a4879422d80d2058c3ea883101d2251c11741638c2608b41178c731c8a1adc117822d0c2631cc72280b1053e0eec21382790252058c18b872b1ab20cec4d142798c2631cc72287ad01de251c0004163853e08b4309822f18e602c4722816302521eb405a836500020eec281871903fe315c52f845b11ae1c0c80041cf839e2c82132c1cf1541091e0048574845b08bc0e7829f048e056c116861313ba099405880690ff61fdc6ad801f083e1d5c2358b210c4604a418b87ad157224141b2842b132d0996123822d053e056c2be899117be109c3f18e450c263b4461c81d0848f06fc3098e450ff61fdc22f85770eaa08be0e78b22845b073c3828b24839f186c30a80b100d2007a0b1c163039e186c05841cf82c601a430a801e82c70a7c3098163039e08b43fd87f708be1d2c2bb422d837e39120e7c7d5164a073c62d86130ff61fdc22f85770eaa2c8a0e7c6db0a1a2a820b1c61302b6073c72281630db643ca0e7c29f02b60f8c3098069003e08b411787ad1d721ea42f288e7078638840e782e8845f19a4590422d8d52184c36986db164a2a841768ce91a4d089e18286d7044e1a72115c32d12c2088e1a3884a83f72bec1b88ad4831f08bc09b8416830313d42d7853082cf0974150825e81871b8c39d403b8daa1d140c082a4803f396c21d801788d2176458980170f0a16fc58c4017802e056c0588469153e1ecc4ec8e99163a007c57985470f5a2adc0f4831106f2099200fc1d101862c642ec8b13003e17bc58a401f802e056c3d980c31d322c741f4831108d22a7c0f484711632176458980b10cd200ec5668399003e4abc58140c38f5a030c55b40d98e6a09e2061c01702b602c423487670391005e2ec8b13016211a454f87ab163a2c5c3d68ab70186063c57980d908fa2c6441185bf045a1c0c00b845908ae1d0400a85b1086a088a00bc18f15e6176458987ab163a02c43d68ab708d22a7c23e8b190b7e08b4381882301b2030c51b8b1703f6187c0b3807704ea32e44e984db002e1d0c7dd41678f562c74058818f15e62c5c2348a9f0bb22c4c3d68ab708fa2c6441185bf045a1c0c06180d903f6187c58a864b0e1e1c4408c8b0306f207a44ec815102ce0b348f88b5304560d641cf8a85008a0f9c47b8585067e139c269843283f70a8c7f1841d02ce2d4a0c7c0c307ba11a454f87ad156e07a43d58b1d0bb22c4c41383ff031e2c643c2870510560d8c1bf8367150a2b3482d84451f5e20620c7c0c3080241842ec8b13104e11c41ee87ad156e2c5c3d58b1d016211a454f8767031e07ec24b824712c62dec3698b1500760bf4115905b159900ee0f4830f06ce0cc44d98c510e2200ea123c469003e014c5818a9f0e82091c2f541fb8e2e16dc2df882708d22a7c55b81e9223a187c3d287410dbe06c469984af0762287a0c7d0610e2e112422384850e820aca061c7ad156e1eac58e85d9162602c42348a9f0186063c56680d903f61c0c317841f11aa2c54369858b091a164a317c0b10f562c743d68ab7031e036406185d91626208c58b81fb13c606dc90684691f8e12b416e87910c5e140c58a41fb81621eac58e87ad156e063c06c8b170c7e07ec31e463f81621eac58e87ad156e063c06c85d91626))))) (q (q (q (ReplayFast.packedGroup 6 0x255c4578d0912f21a0c12289af0efa13140218dbc81b71ecc0008a76818f318456840ab968a2b644238a9081474964250409f841a10a41a640898b6216dc4148787081a21cc0c581b714de03c2010c021004a0912020c085118d00ce1d68e0e805b0e342db85b1123223ea015c7ab0b0e2ce200dcbd31bd1005e21b8fd2802305740cf40018f5a0002005c62d03ce1102000c0110faa002c02081d1005a175c0198053002e208c01580010da61f4c1b1839f013e022434f869d00361c0c0ff82d5059e159c0f784c10fb21c044cb8eeb119a236427f83d30f96056c7ed834d1465027e0058041005a005c41185d700021b4c3e9839f002200cc029802b03a202c43958121134602ac2fd815b037e007a00dc69f0d3a08a400d856681031bec81087a080e306bc07a81228057208c2eb848d03720ec4091802b00e24a440cb84af0f2e4342038c3b10372208c2c18ba08057175c0dc88230b62199a00bc03300160104058802b117500060008016805b00cc00b81d1002206fc0ad831107d201c44cb8957119a00b44de8a8314f2031c36481e91d5a2f1426483370e221c3c3368278805b01c4016899680e306fc0ad800103a2002c02080b11d9625a48e287030032208c369845c805b074406681bf02b60fa418880111256233470c87308023002c0168011023200ce0198016805b07443ea800b008200ac04080b102b602ac03889a3005a00040898ebc8103002c020802b0a6e01c645d80b0805b02c429a807103f20482015c1bf002f17ec00f40118dbe16e40168c6b091616344dc400f8ff6408c38f400b8c0a05ec0058069016206fc59287050022005c51389a313261eb4482400b801600040bd400b82f600440058069037e02c43d6815b157202ac49a89a30056172c2e380df09be003a015cc6315e9003e6b88a8712662b3c1cc8e2d06b6113c3a4400b9646002c0bd8001037e1b4c0ad81d11d4e02ac26f801101b5002e0bd8b25037e056c03480b10e0a2c143608b6d13ba00440ef860f0c1a002c3f58a27077e1b941f58aa103ce092a005c705134a268c4ab892b18fe264c33f85c502061392002c7ab013e2d240158005001e1eb400580810516162c29a80330539020600781cf013e2d243d68ac3010208ec576400b813e001400787ad158600ac36f8b4913e235c44128a91019a00b459490ff00162aac8ae837f01d22b641cc81010f4e0c4457681bf135a028c06f893514cd040619a88c918fa1ffc2e340e997720fe2005c02b001e0014016807100160cf2016c5370b15003e01580050dbe2ccc3348253051616e42e98a910f5a074406680e9001e07d42458aab22ba2b6426f802c81d3094c002802b10461eb42e986df0fa60a2c04f8001169204641ce829c81473144728833915da0f742944005800a06fc04f80330f5a4482019c22d0001005e0df86e511750016015800503aa001404f8b49127e005c5a08aab0f5a1dcc56180a3152203341bf8033166611dc0748ad907320b2406f8f53126a25544948c5119da0582074c37f01ce0c3c07440338056027c3d68ac301462a440668aab002e2d043b98b49127e0dfc01984df000a1b646e3809f1692005c015829b067a039c2e981f515b1028e015809f000a005c05181010db21a92080cb41013e2d241978b328147001404f80170146209c15340a383fe00ac00283b1013e1eb45618aab169224fc7728b3308ee19a41048ad906b2416c20f8fd502b5001604f8b49127e001457f809f002e2d240158c8518c6270c3f58ad915da1cac23b81f9083e366436c87ad1b8e404c27981d3172628dc003c14307a9001657f8b41013e2d244d289a718fe25e423a80050e6613b42b88b331676028c55587731d11001604f8017134a17e45a485fd18fe11d426f89a712f2255c57f8b41005613f44f88101059a1c24175810516661b6400284ef120e24846e3877b0bea168a002c09f169231fc23a892b13e2001400384cd0cd6049425a4101813e005c4d2892b0bf22d242fe8c7f08ea269c4bc8957168200ac27e890902021c2408284ef099a19ac2e2812585ee144a082cb41169227c495c828d065d0406484809f002e2d244d28c7f1ea6037c23a89ab10a2269c57f893f168227c416381011522049456c844301d603b4216848f0cfa22fc5ae83fb068611ea080c2c7125618e4070848f067e10b439a842f117e072c28a85c5020a0404240412592ae027c5a0802b09fa0e7c0928b3309de14d43d684cd0cd645743b98682824b2d045a492b90d560b22015c7ad0055040e776842c813318a4161833e80572b0c081805322ba0674092833d161e0264015839f013e049400b86411692175c41181630fa61b4c68c419d961e2aac3648053013200ac1cf809f024a005c3208b4913e22d0419e85d702c633b434184c90f9a19b413c87d10b8a0de44938aff18fa06e44eb8f5282c7254c11e895a8207026404f8125002e2c3c5a48535166619a4357810308ee0902081c02b024a14e419e402b813e02643208b0f169227c454880510f5a2b0c730802b019a1714493892d12622f1c5d588510a6a2ccc0b18d190cd21abc0818313062a07740f5832506462bb413281ff1b5e212c3478b4109c61ce40d5839305be2bfc461819d08620bc423c4265873a0d6412b905b083e0b7423d8afe847b31f45fb8f530756) (q (ReplayFast.packedGroup 6 0x1a455e42af855e09c41b682a482db0eb4258816d023d0bd636a84ca856b089426541bb8eee15643be41b5836a197a001c6910582174400184c683531754026852b0b6616b41f6905f0351017e02f81ba83cb186c0f24061856a0bd202ec06100b901b60a5806c815301ac05443e78722149a1f2c5e30c8d053e2f1814e803f17c400f43c38bda007a1dfd185003d05260a4801e827f04fc00f413b8276007a0a0c141003d051e0a3801e877318d400f43b78c62007a1d8c549003d0eae29d801e851b152c00f42798a86007a103c7a7040d06ee2ad81ba83cb1cb424f40e98c3603a202ec05d0519008601081e482d31f1c132414589360512036c81102d1009e013806c80731b5401c4023804609e2061c391018506260bb818881731b7405c43a5804e1452012c0250a150e86226901c83031b540c0439f8dba14921cec6dd0c890e661c6925c8707158c3264177902605da1bfc3a113010df63718ca080f309f403c41fb83f609ba15bc807056d0d9e29f8270829720140a54365a49609521afd0eb01610d6e835822886af3dfc13240f381e60a921a6c0091f110d2e02685d500e2087c026834a867b392c1978363067a0df41c18a8118c22bdc1a68afb02ce348c5784167809a1b740b3434d865e392c19e837d18c22bdc4a38af8868717a400f433d9c960cbc1b18ab3071229ec1a1833d1c122ad40268cc306971b7460d81671dd220021a1ce4b065e087c661433d99860cbc1be838914f603d4725836318350cee2f9801e842f085c1af4167843e0e940b38fcf1b5908b63718ca1102208b219acc610f72031e063837715110aee1ef8ea481570aec6ea4001800202aa198c0010a9d0cbe0008c4a864b000428d4323800218ea18cc0010a410c5e000852c814f000405341c38002070a02ac00100a9070600081c0861700044a142f7800218720b2c00102c90bc600083e485d700045c042e9800249ba16fc00123c90b560008e1285a300044c242cf800244a2165c001226d0b260008a7284a3000412842c580023cd2161c001196d0ace00085da856300041dc42a7800220b2152c00115510a860008b26853b00044f6428b80022bf2143c0010bbd0a0e00083b684e3000456b426f80022cfa132c001168909560008b0c84a700042f0424d80022a3a11fc001166108ae00086ee844300045a5420b8002462a06dce0915950046008869c80d301a406d833d0e2a201406d873f058a2eca0fcc0690bee007a06dc73f10221fe403e80db049a2044110873f21e207d40fc8af6840f19ac33684f883f3000406d873f1022093411090f103ea2cc456883710002036c3dc8b3083eb01a46ad8199176229bc1688c9304e213045b040db8002107c126881104421a241298a5b101e036c2dc81f915ae070c57e8aeb0cd223f410388d7056207d454741f98d5a0884126825314b607e45638df915b907e61108811049a107c1298a5b101e036c2dc868904160c5c6fc866911fa235c0fc85d5041a47645d38a9a841b1b8c63a420b8b722b243db823f048607d6371804d0baa353a06dc00100d2007c06d80ff0c9208ac12a8c1713da070c5868afd15d62d1435783e30cd22e1c0fa88fd113622fc106820b01da03ac47a895311ca13441e083c30256099444982c7034e0a1c23c4265916a0d440e284c884ab000460b8ad6845700041158ad718922b2a115c2550d5a0dc456e8af1062e19a427488fd04550956000898500d2007c4f681c3161a2bf45758b4509d21abc1f1836d0cd223f444d88bf12c2254c472884b09a20f0c105812b0529036e06d8243800241b456b824315f9036e06d80010cd2195c0e18fd3151d094e39f8fa8847b000403485108443204411040a981521bea11dc0010f6108ce1c48a92845b16e42ea8bb10cb908a60008b3883f3000432b8afc83eb0c5c74841d584660a0a007c451001d056e034801e82331f5c2e5401b803630ea089c15b15d502c60588b46805f0f3418a88fc803f007c0178ab6820b0c541b7401f803e2c6c0828c8f15e5041608c8b15003e2c6c0178ab703aa044c1c08a9f043e1ed46638919131a413c08241d5803e2c6c01781d5156d07be4048e3f18ca106a0eec919198d075670e8acc83a7100c404844b1e221fe45da819317450746186834b087100ee2dc88110075073e1858970839707a45a841bf8f3a194c3cf41ab905237dc2da40a98df201e613d82750152005429e891b00f1067e2b4897a830b20844ef891d095206dc0c2419d90421f8433181b71395062e22389b682bb2054165402f805e05720bdc305074212a20b1c70f0599058640a86cf17920b2c3ac801482bb1ebc58e402f803e2c6c01787b882873b5c18684e4820b3824581402f803e2c6c0178e4f153d00be0178363003e2c6c0a186a90d8a1ab45818b1502ba2b34843810518bd057600f8b1b06e20ddc579803f1509050e00f87b5163500be0178ab6824b0cac3ec402f803e2c6c1b58acd07022a7c1be8af3005e2c4c08c8b1504722b8403f89a30f6a1aa4664886b12762c7a017c01f16360e0c542836b159a0e0454f837d15e600bc4c687b4805f007c0178b1a82430c140d24119803e318458d4113803e1ee458d410586ae15ea081c73d0f3d040613d801481b7036c12a40058cd2212c16085d08003000400240f18cd21cb436189a5134e) (ReplayFast.packedGroup 6 0xcc3f040ad82b6010c1378477065e010c12a837505e60c3c0b082f1047e19a40ae872b0b8501060208043065e0cc4229823c80c31ad4097812b02620b3417180ad11da0dbc33784e30d190106021826f06ea0bcc0198125064a0cbc1af81d50372010439585570e5a08fc091806104ca09bc38286f906c63cbc08686a7000e09e412786fb0226116c13184ce82471aa4030c0110df1010617b832f06be010c132825504de0dd41798325046211c438280411bc21dd4195897712ae3afa020c2650e0a095414e85990b3a096402083f7059a01840b2812280c312cc3f383ef0fd101063ec8db313222fb425987e900c210fc020425984ca1c141fa81eb02ca092a108c21921d90756021820a80d718141504007801a01ac37c83b1051a09e40c5801520c2001a0d2c7350bcd06163a8843a82db184c1a140b981521be204bc0b9012a025a0a9c6f905b602a613c8076808f051c3a080a880871104192837506d604941978363060a010c0d28ab91f821264648404386ea0dac19780471586277c6b0832f103e0c9418288750085011e1ba836b1dfa0dd41b5832f09320fa2019c125064a0cbc1b18047060a054c01980439c120d92012c67f0d0e19b414980248067010c150832f064a0494023803308d503f621e843f0765010e0928047030a04941b1832f064a011c1ba82f3061e0754182815300660ed40d28829055603f40dc826504aa3bac20086f1022601fc488893502da198c2ca878f12e60a24021823f1b9e141a0b6c6130ca233043d186d7047d03f618281a510520aac1da81b9096e1e4c3338077033216c43c7816d14de096407e904683ab0d8c1928125008e0cbc182815302c906164f1822880670c14390881f006505be034822882a70134371897305520982092c375186e0da41794123934a268c4ab8993024a1a1a076c68b016a172c7a9861310c60d0a05ac0ed01d60152023c32f088205bc1af8471064a08c41ba82f30246054c17b8255061e09bc14e8703030a0a6c023843f0c5a368c07689a5134e255c46688d918fe34244bc835501160b743968211114e229405a88c10efe0bbc0ea828f0d020cdc77683c685bb0cbc1928375088209bc091825505ee05bc1af847104620bcc0a981850e0634943ba8211016a229a14dc5990e6634a444b41858e061cd425989a712f2337c3bb82a105ba208437680670451011e197844102de0d7c238832504620dd4179812302a60bdc187826f0e060d8c186833f118202d40238877117e2eac4bc89a50d021dfc0f58060808f03fc118830d10aa011c18d88a9067e0bdc12a829d08e208a41e38b9713961c6c0758151075e0a6c0c28165083e143c1aa429b85420c64368864e816b110409182f704aa0dd4179830f04de0a74381859d02ca270411483c7139603240a880b503d60b320a9c2f704aa0c3c137829d0e0609940a9829b17da2df463e8da3112e12cc186831b067e2304454847d0656078c0f587d9042201844cb8db3117e0f1c07583550fca172a23ec26f112e0c34460833f04ca0bdc12a829d0e060594125868707ea0fdc4aa8061059a25d42ce877e8537254c4c887d906563afa086c26504de0a742ff8601021a254c4c888cb0fb20b1c195829b0d0203ac216429b859a0a6c39a8733067e10fc2cf410d97da31f4086416f88820cbc0ad816f0e46114c13284118bee0a820b7c32f02b611041b182291396019c0d98411148e057423b412388820d8c197832502de048c23cc2a108d317d40ad4123809a06e440a85d5024505be192804d08820cbc1b1816f0baa075c23482ce83af06e4410812282df0cc40b7832f064a0dd4220835f04161c0c1b189cb00ce1c740eb84778bea0a8223ac6690e5a39ea0ebc1b3009a09bc068811305420a7418c8c21038219f44d289a70dba31fc4bc89731b7e075c16e80eb0efe1ddc1e3859b0e6a0cfa0b7c44102de082a1a2c1b301a105be19282a106be0dd4179830f065e0d8c1a2892911fa08a433989cb00ce06cc2e280c11ba6436c0b74345926a268c02d83451b7d11ae302826488d301340dc85d5129a3e9494881970dba198432f81450b664a1c39440d1828228ac0b780d1051a007a1fcc3f90029117e179807f022617ec1fc42ff8ad216f2155c2ff05561bb222ec3b1068500ce20a803288b7107c21b84a720c2044a22bc3ab06851136008834288970ec41db8342888709e41a141ab9052277c20a84030e4216dc8a3909516b206aa091c12313ce19821bac37506ca3824138437584e20dd4220cd1b10bd10ee1d886f886eb0cbc1928271186e0b5c1b186e3009a0c141ba897285af01ec371830505ae045c3a380b886eb01343718a3b0b5e02e45688c6104e1025e3718305012e16bc1ba81168873208433344358282007a1c0c321070203ca219c4eb06a110ae82f83d4860f05241e142978ff60a5c3a581c6854716e43d0879b05461b8c1834429802a1d2472e415f82be122220ec5310b1e353a20dc1b10e91105e0a383b907850ffe2d883b70cc50da61b4824c87f73b1c1e1410b888a0f4c82d8cfd0952374408542b185620d621fcc14707a90eee40f9260857709c421b83bb05160aec6d2414f8326053a014c2f305a20b1401482a487e320443fe43eb900e16ea1b6cb5706d907d63a78807215607d434b43e9986e0ed4192436d957e))) (q (ReplayFast.packedGroup 6 0xa2c17983df062209540588d63125e0934067805f043e0e6c60d80a906b1017e335866d02260bcc1ef81df053a09c40098765028a13744a9890f06a2017c28b41458cd619b40898bed16fa1e3432d831b016a22a45cb9028827b0a743d782f3024630ec312801b134a17f42708957125631fc49b85c50bf23bb4095c3510a2d048e0958923024602e41dc83b70816050414c412b8ea61d44098812a826f0294278413187720052097c4f1091e1c24032c0650ef9048e0958923024504ae3a98751025300540a383c2824f02942d1848f0efd04968438c5f032a03ea05cc9cb0171048e1a18279051a417c03b8307028228aa08bc229166e348c58441059fda093207ec8d7182e221a07cc3130209038e211888481b719ac12340c199261d3c10c822b0d39027e09e8baf013d02fe0a083d4815b09e4023801e81570e6c0b340a981ea03ea03fc323073e088203dc4270b3d01860308e0915e101d618c829f06e204a2030c37101b5016e15791d90515010e11280f880830b0c37d403384f21bfa003c72b04de155c3968007047d004e0218325065e004c1828033024a01ec030804300fe0c6403a815b06be004c1ba825500821cac198873d047e1f9c274805b13490106020833080b731fc68480a90b9d0106009804300660c9419780ab00fe01d40ad8043065e004c050826504aa0c64150835f05e60a74019812501fe0dd4238832509d201043548609015a252c4cb89a50c16232c07e805a815b31fc68482230b9d0186021801300660494192832f00c2004c0218033064a0cbc1148669058602ae11f809790361be203fc043065e004c1b18325024a04840dc807502b60ed40d5826505e6025c830811300fe258449a89110066177412a88290c920d7c3b380ff06ea08c4055872f200e08fc35484e9109619a416083470e6e074431685ce8157010c197801306c60c940928121037201d40ad83b503560994179809720c2044c03f89a3228e107c1af872b05b21fbc00a861303220f0a054c3470d29025e41490d307fe062a03ac043065e004c03a826501420cc203ac0430152044c03a841080f7025c371807b022e08540c7822880eb004c0218033024a0c94197836302420ed41e58075031502a6021837505e6004c0b7835f0c4a02aa049c28d0df10106182879f0142099418282f31df2024c03985ab0152044c020872b13dd02a6182818b13de1d043c5817881273be4445878b0df1018604b82d700f604dc37d8228808301fc81240138082010c00980b102b617ec1324013866201843098043024a0c94009832f063218944a690db07850186021804104ca1f8c0928325002601341ba832f06c601840dc85d5129a3e940ca81971c3e197c2d982cf0dba0514943807708be268c2fd8dd501a2044a030c043054211ac020c125064a004c026804306ea00cc197836300820a8403089df0fc220241af8331063217d404980bf0382034403b928704ea2ddc0c5409380820a8402686dd030e04340d68113015210dc00f8c8309be076a03acb7704510186092804300260c94049832f0066010436e82a1009a0d8c19885f500ea043413c806081270cbc049880906be010c09280330026010415080ad0c26185c1a18279066102fe197880900860c941b18495094a02fc7b881c0817f04dc88340ad808608fc197809310120d7c137837505e60c3c23a4093865e00cc3f0840300ea01cc1928125002601341b180930ac602b419881730dfe40ec09b80e304ba095c291849d1c0102b60218325024a00cc02683630dba018411440938066024c2b68043065e0494009804106620a842fa827881270cbc09280330026010443785a7012606b400a91930661024e009832f064a0494019804110de01d41b1809306621f84201807500e601340b986ff207604dc071840704b9024e1978325024a00cc009804110de1f84201804d06c61b74198806182e61bfc62b825c808320845e68bd10b66277a009c04300660cbc02080ad00c2048c1508bcd13be100c009833107061362009c35f00860cbc192812500662f3420181130026049c31281b91042277c1ba843707ba0bcc18783630662059404986630ac2067c37f872b04c63a943f74093837220845e689df0806104c20a8651029e15b42c4854107ca024c0cc8197095e04ac13f80bf0f06030439585c517321fba095c0e3234a1182093c12500660cbc0dc8821179a277c2018413082a0d8c33084390ac216a41989193207600540718197023d004e1978033179a100c20989df008608a40c282792076007c1a181930025048e2fa80430c920184056835f008200cc0928375064a0cbc1b18331021a061409185c10fc2277c13c801f068615b40c99124824719240868113086e1f740c2812702ca048a093c2f90ea60f448c39193094e09e40d98076824700540d680a90786184c0cb87eb0566269408f892b195502a60c9813b03220d0c94380a8821b100c003800d0ea2062c1fc4061815a0d7c020804304aa09bc197823f00c2208447482a080c3010c11f80ad06be010412a837500660494197810d07ba277c2018113086e0184137823f0e5a095409185610b5245c411441238372198c30991d10fdd01862a8826f0e5a1ad414e82a10b423a744d289a3134e08a468488e312f236a4148812700c209e400f410d8082) (q (ReplayFast.packedGroup 6 0x2b420440498e7a1c5440e800d0fc2417c2db89630dae0202017c7af004f004c3dc402186e22b6a00dc37100231b14565400983fa01ec0088649003600841458113005e35244d2802706c60124041834104de35244d38979134a34244ab89a3053a13f4118804b044208fc3348daf1d1a017477888fd1ca20c7418f83510012227449088ab03da083c5e182e513c1012e36e874c80930d8c14581c30026090c15788bf009617540268669139608fc36e80490df61bfc20c852f16ee0422024c98f04be09840f98c56804f0084137828b0036044c0178d491356214400884fd0c920124041802701c60f7c0324027868209bc1458d49135621444d28d0913460a741188027044208fc3348daf1d1a02a447e4027846231fc49589570516109c137829d0dba087c05586a3049a041426f85c70b9a18ac06f80e1067e0c3462f83c700aa009c17940498516044c6a489ab10a2269c4bc89a511b222bc213829d038609c40de88bf192a34140e686690cd603ac1e38857112a012402f82470d860bb467786770489017e1728e9b02b202da017c02104de006c008872b0e5a1ccc39a823f005e269402f808d00c723640e18271117e32543368062805f09bc396823f0e560044017805f80be01963d782f28097090c8cd82ae805f09bc39a873305161e3418688930636216408981a5084e1cb4395829d002213f4324809904e2019401788f30d861dc4240815907c2012c0d384d5078a0f1c4404099847e0044046c329010500be13787350e660a2c3c6830d034a00bc11880838f5e0b2a032c2710386044c5be86bd11363254031c66b016900be0898427053a00bc4a9892711e6015644f8f6b014a0f8403184d50cfe1714343866d078e03240f6402f84e2070c0a2889a8043004417587b506461afc046401b80f6004427e8649015e0a74145826f00421ebc1798055134a268c4d389ab12ae2364684897910a2006c110823f0cd2319c6d78e8d1de2137c0ff849104e2019404c802f069222fc06783150baa0e4c453820f05da07a4078406585e60a2c1b1837b058a0934152804d03520fb426284190cfe1c0c37f402f85160bcc13784fd0c920a74684823f0cd23bc404c8e8d11b212446d78957029a0d2401788bf08620c541c988a7041e0bb404e401b815e00843d78055134a2fb44d182f3051601ec008864902460d2403880cf00ca0c8c01380ab0f4e19cc16f801a80cb0a2c4d1834900e2033c07f86250d12269446c88af04de13f40328083010a0d0405582a505da07a45a882450426012442d88aa819f269463f88cd125609347a985fd019a333c070855d07490216145829d05be09c45218cbd04022d7407580da80e30a2c1bd82d1058a02141264065935621444d38979134a31fc46c826f05160a7427e807108623eac7848271049a02ac15282ed10860564032407189fa0a74145807104dd026621782e502b21ddc032c70900c901c64d38979134a24ac2fc85fd025d0156179826f05160a7403d80111386048c110823f0cd201541b1837b05a20b1412682a50baa013403880990ade18ac77884ed05d200544b386211202213a04cc01100f6270c1b182d10246088404c896118ce36bc26f81ff035210641a18435076e272c8b840999292270c32d802e80ab270c091823f053a0152032c1bb00c9015633489491386196c44b830d063600bc4b089751d1a03e444d8927119237ac09b402f867e240c18d866912aa0d2447e802f01f213342a984ba804302bc137828b053a01ec00886490e561cb43998735047e048c3128055134a23343d782f3126e017c01083230d86009c19487a70cd619d41388d0f0c86091a02fc2d1058a0ca41524021934a0bcc49b89ab10a231fc46c88af12ae09bc396823f0e6a1cac14584fd00be10c47d58f0904e20ca415282ed03d233b40ac8b5100422294109405f934e25e4137828b053a13f42fe805e810b02ac152405f8e6a1ccc18685f900bd0156312823f04de0a2c27e86291876321404c8085061a107c16f88ab10aa1ebc19482f306460a9417681e906f201544568e8b16a201240ff80ff0561015614e895518a20d2432183c708aa015204ec77d03760272057c7af067a1ee2046c08d0f7102a618e831f0699023657d836303f60e241a58a8c80f71ae41144027851624ac46688bf061e09c4055824d019a0dec667867b004d017e4908126803719ac336892711e623242e285f904d6008a008c09102ca0bdc13780b104aa0a2c14e81170036107c16f8431084e10bc08987af05e6004411f872d0cd234944b08955125223f462e8bc480230bdc09181df061a01ec04689c30e561be4797805f002102364d285fd12ae17e428b407b9396271c6e283d507a604e404686f304f6005427b869d00bf09446d6822a8037024412a816504de02c414e86490faa006c11f872d04ee34947f889610e121c1c494815f0b89006e048825502ca0bdc13780b105160a7408b813d0226017c61d807b003626942fe84e112ae24ac2e285f9015e1ebc17989370255017e048811704aa02c413782f702ca04f408987af05e60b2c0ab80a900be1c1c3848255016204f4089828b05e60f7c188829d0c921f5449780cf0911017e12a80b1027a044c1798311138202a412a80b1027a017a054c28b06c60dec1688c1b1b5a02a4126405f8226) (ReplayFast.packedGroup 6 0x1ebc1798165199e32b484e89271232037c63e8f530895008e01d802300cf1754041402380f6008c114405582ca2702011c2f7001200ec1d681b9104201ec0b280230896015400a82f9096212bc033911e804701ec12a80090f5e0bcc138830f02c202c41378625018a21dc44d89c119fe2eac49387070e1213845e285c503c6008a062c07b00120584058862504aa0eb40dc87af05e609c41878013104209bc336866b018a100c04084ab179a15bc3a8841f0e3633ac4d287ef0e6a03b405a8d42818b01ec0588009075a06e41388821053a09bc08984370bfa031437684ab179a0be48a382ff131611ba062c66b0cda0c3c00483dd13be13744978551085a008c28b81eb12ba234c5c7403b80f609c43d7801305e60314114824d0f5e0bcc138830f002600240b080b1030e02540408113086e00ec3128054818b01ec12680c5045103263128118818b039c004816101620594667892716fa31f41738f530246044a060c0090806042a05fc0090e2a0c1440f8395074202e43a080150b6244ba05cc1b1089e12ba05bc07b045101f64aa892911fa180c303807c816720cc007c00910120e5400740af88a60022054c00903de38fc0b088090e9e04cc0e980f70dba00542c680c1199501ee3d78d1b157e01ec5538381182901ee004802f01520bac1cb807a81531ebc68d8a8d180e2afa053c9190d31029600484451ee1027e3f5841f1a62307a03cc009088a26846f98f7104f601e40a38141002a272c03b86f90b22110a04ec9cb021a002204cc00908060d1202fc0090806017a036c7b51a361ee44d4836680bf01b47be809908e62ed402f89230171026622e812881170c6c0458a0680bf00242018141086a0f0c1d8805e80db00243ed89cb1a7201b421a83b10029020e0418008811b16940794085801202042d6843881030024410818b01023dc2041c04d075a075a03ec07d0b8901c600488210806111405e8f710fc20e540b58070810301b4080407f82ae2e5452f407d8a2e0324216407b80960242038cddf1395015602a800880db002420184490fc20f5409c89ca80ab0ee422183c30b6a04ec4e5403b8a0a24ca004c009007602bc23c403b801200ec02a863304510156004803b05160a743d7836d04e2004c187805500d207d403d826f044208fc089809f0cd2226c45f842107be254c46488e5066635bc1e08deb0192071424188b501490156114803b80121ebc19e803b02960154036403b80761ebc004833d00e201a4036407b900e388c1938bb10406291a038c03b1af21ebc004833d100e01c403e8fdb11fa03f43dd86a920a62d3c02685d50b72360420e820d07e202542324071867a01b611087ba807700240fa80cb0f5e0cf435c806d007620bc3dd40658c6e2ec40e3907c80bf11cc08a4055856e0fac3ac81c680830244014c07f0f6900260048029015e11da014c09900520024057828b00821ebc179806500aa044c18880b1084e017c11f82670fd5017e02a805f0225010605780b1051600a404c871505be09c43d782f300260c3c032807102260f7c3f582bb134a268c4d58263119a238c428804114a637ac1358da91f0e0a12038c02901321c54056809900521c5402380710856447c61940718e2a011c1e1405f928e459a02ac715008e02b45a9905f07aa0f6422c8275002a01dc1d88434805302bc014823f0cd2088402a826f00120a84145829d014e0c646aa87af09d60bcc30381e512ae053430182e301f211d2014c0af00120a842fa8065010626ac42889a518fe236446689a3015e1ebc179800905420a2c03d80a70c0e36fc30189370052017c16f842700e2044a02fc9c502e2238c179829d00be01c408991131ca23b9c059866b075101c64e28751028e0ba4040405f85e60a741388013061e2d741358206805301ec057828b014e00a420f842700be044a014c00900f602bc3d786890052019404189ab10a22694179826f05420a2c053807105ca11ec24083dd07be066c0d18113049a248c06880b88107015405380650fcd02061ed86f7003d019600480af06310156057826f00120a2c03d80a70e561cb439a87af00520c6402a89a500ca002405380af05e609bc150807191b222bc11f828b190624dc26f80850d4e07fc0e582c880530bcc11f826f0542004c03882c5005209540b282c90b421a9c26f83190edd015600480af063201ec0578009014e1cac145805500cb107c213811308ee017e49180b9081602fa02ac7eb014d01261b1804a80531aa4435832280130024057828b0162026401480490f5e0bcc08983df0622109c11f86690e2a207445f88e5134a39440ba83c1126a0a9413180810106017a024c009015e02c404c871524420154014823f0f5e0bcc145881d0ece1f543f083dd20be15442db804905461cac3a0817100ca175406240658cd2093441c824d019a0dec312829d062a0c4c06787ef085e0f346f489350bfa24a4628820506710126334829d04aa05944a286af126a17f44aa808d0d0607ac25c40298f5e0bcc145873d009200a408984270622019204cc0af045102364aa892911fa31743424083877204d2040c625128a1fbc12a872b0b721b8c3cd40658f5e0bcc38a828b103a1cf402486fb0226098c47083df07821aa436a86d711ca05944fe82a480bf1c5440e87e107f60ef202ac715103a)))) (q (q (ReplayFast.packedGroup 6 0x1ee406d8c610231036e00b80db018630a208dc23316010466544838915ed0426042838700f1036e08c8080817f1d044f187a0810331840404007800e02fc4fb40bb802e0bf4063810921120b5203bc017022e01cc41482fd0606031c03b830b01da127400a83ab0676036c05d81f6822f005c016882903722f6c33180c7876e04c205fc7b9017e045c63080c6819f005c20687871882451c16c8182817f17ec08c8b790f720d8c18280cf1852005c00e872b0bba02fc414811b0aca048c0bd8919076e0472091c3dd0fb226445f6816d0fcd046e00b80730f0e046c1db8918817f0c140dc80be823b01cc22b811b802e0dfc05d83c2823318144be4117802e00fc6144115959e0ddc543410f95420e2c543402b82c200aa071c017071a303c5f8806f07860ee4071410d8d8a2bc2084c01710520e8c21281b905fa0c0c1ff84ab002a06541dc811b05aa035c92d41038d8a48ca080c125002d03f604980fd00ee461c13983bf002903f6049813b22e604fa07cc73d0dae113204bc73d012d016602c801680fb005c2dc85d5074e01345b585330ad601f2079c0170b721b542ea83a7009a00c480a818109e603cc069811c81ef040c180873d0df6315c28140f38e921da400a40f18daa140c11280371d4e13cc1dc83bf078503be00b821f071e0bd204fc6d50e920f3c6da809f05fa0c0c03b80150ad6147a076c82903620ee418540e9802e007420d8c4081c72eb450d40e1802e00e414386d50bf619140278181073201bc12483c281bf005c36a838d056a3a9c156803709e600f41cc40dd95f6041c546406580ca204414b40db812a0edc280833a80e7005c414838d00e606dc47d83ff1231034637481a0819f005c0168829071a02e438180190e821e82066c321002d032e16681a481933354062c41708960052060c21d1a1902fe41483ff123212ba05ec147189902de1dc8428800f001c0b44001800e0002059c007154502be0038bd88153001c8d040a5800e0b3a050c00706ad027e0038eea813b001c1534099800e2b62046c00704c902160038afe8107001c5484081800e2cca03fc007161d01f6003872680f7001c3944079800e2aaa038c71102c5019e20b818680bf0bec0df405d851a1c02025c6d70e06006439e9006808f1cf42dc86d505a500ee0d28776805f001c105402b8e8a204c11340278e720afa011c14113c6011a00bc0070475004e1a1828d060d003e414873d0daa16e46da89630e320bf403b81b714460ffc09840099676001e3d780070046005c03d802702260024201807b015e02c4179800f054a0c8c137882100e21f8413889cb0e3a0c3c00981b7061208fc141802b0baa0212015c0810ea2002441084030fc2272c0db800f0e3a0c24115825104da16040ce4027802e01ec0038023015e02c4179800f0391008e05b80178012001c4108017004e028401187b6804f0024050800f0d52157c8294017802e08a2011c00f00120e042434017800e002400b800f157a0e0401a8f911611005e0078aa5001e023460a40078f5e001a009c72d0cd23442003c017054211a400b82f30542003c152801304e20a7400480b100460284137832306320b2c074824d0bea02644e5809d000e08fc104903d1b5e043c21e843f12c213b4284833e804708a400bc02700271ebc0048017103e008c0098403088a268405280c1072e01bc6e08361241a12b40ec83030501004e01180130012005c40f800f005611441b68c1d0702328a015c00f2219008e0098009002e01a438a83bb001e03bc55883810f71004e0048013002f01ec23c87af00f608a403d800f059611dc03c400f801e00bc00b400f8046003c01590970011008e0078009072a0c1440f80230e82113c93a84ae804702fc38a8009060a207c3d080dd1df23d0a00bc009001e004e0508228801f01ec0048013001e02cc058400f80f608a403d826f001e08fc396866904420a7400b82a1063217d46aa805f09d6044c3f38475134a269c18f831d12ae34244bc836f0c060d4c02e860705c5005e03d826f001e08fc396800900260e54334822110421ebc05e82f3022639444b089a306a607fc656841f12321fbc312844a802701ec114807b002602c40ad80af08ed004e3f1807b001e004c15083190bea017c0e0401380f6003c110802304e208fc33487af0026019c3d782f3061e093407380c90896020400b8112804701ec11f826f04aa008c05880af05420c64782402389d219a4004872d11d23fc46aa824105421c0c30984430b69003e011803b00120e5402582f700f6003c058823902260c64150829d04de059403f87af05e60c4403e407f926a268c04f403b80f608a401180a900f602c401d827106320a84344829d0012020c6df893301d6093401f82f300260c3c2fa805f0226308421b867d134a268c336866b078e2364471836f114e297c447807f05720552041c07b054231fc4d28c21022617d402f403b80f608a403d8271004602a4058808301fe01ec150826f04aa168417b8319053a08c40b2803b0bea03ac02f8113184219f44d2842d122621543c04083804602a403d827101620934073803b80f60a842fa8dbf00be31fc30c811280470024011839d00f6008c01d8229001206e410f8395104232b46c889190a8a47e42c08662807701ec0118229049a087c00481610162) (q (ReplayFast.packedGroup 6 0x18b4315833e80070004089801d051608fc33480b100060934038888104e101c6000801d0006020c008828b0226018400286130056112c1a183c3051a01bc038801504360d72038c02b0322085c1df4005800e0004004823f0cd202c46319005134a1c44387860f18fe22fc16385c7063e0c7421940038002001c0048011016200741458113084e0f8c11f86690006070c18b81c1117e2644316862b11ca26942be860f078213ec03882bd067d000e000800701fe08c41a0807d04aa1abc274860d1a2e02143168003063a183c00240038cd221dc001832c800b00243578669010e31e40024085a3a2318a041c5fb000d007600385fb003900ce05f8228803b0004008806d0039009e00f803310520124085401d8002004411f86690162044c0418271038610dc00e82a50d62082447e8b8712c20dcc348824d09d200d412a401d800208a40008083038609c40088649047e19a40588767117e269418b88fd121e24d44b08027049a03b40738741065a00742748254804f000411880ff007e095435784e90d16009c6d181d08107000400882290092045c0168073105203b405f830500ed01b600f822880c300041144037800e00243078f13058d0046003800100d50026000829c800f0234000c01100020214004810701050006003808900221ed400480a104720002008c011001200dc05187b8806f004400480611c7a1ee2008c0110f6a0bdc044800900b201b2008c0890f6a004401b80ef021a041c0474037801226ea008c089000e08e401b87b9011e1ed41bb8010806f17ec0038089055a329c0c58015028e00da047c7b500121b145414089811e02243dc408f8012018419a40898f6a00243568118804300840624061800e00cc00480490af100c601882108043111c13d808e80130184010800909850186044800900c10226044802100120262044c00905d500960668024802f022400b402d805a005a048c57f002d023e7b78016810f033414a4081884a005a03fc399002d01f6061801680f3034c00b403f807e005a034c3e7002d01968cd801680af405400b404f881a005a025d087002d01261c680168083103c00b403796ea005a019c3fd002d00c60f8801680570e3c00b40298722005a011c3a7002d006e1d180168013006c03480090072006e011801b12dd008e00d8023004247643dc40238036001c01189f680331c0c02380188047005c36a803708b21efa00dc0230bf6006c011c0210046048c3dc40238052020200dc01b0056001c0c6801f802e008c00f80c504f21552015c01b009a1b8c03a85d50b7200c429984bd083238a41a14029802e0e9c401401b804200a401587b500361ee2015c0290f6a005c1d386a90e9a2d3a014c02b0042467c00b8007004600cc003802300520f6476283d5186611b419d81950dee0a3437a807902a500ce13e8a2b080a1c5c019402b86fa467c003802300520f5422c80150762007a014c017000e10140038717015900860148061002e0084014c02912de023c00b4029802e00fc03f8017000e0ff41d18121007e027a003c02b0052001c68d80dc800f001c03487b900560d6c014c0170056001c3dc802923b20104014896f0f7200ac014800723b20d8c3da86a920a600dc15684630d3100a63dc802b0052012409140298096024400b802900ca001a025c017000e00a4116839f05d500a601480910052001c02b8c288053005c0038029002e001c1cf8081000e01a48cf4049800e00e62fd815a8057001c01587b9007238f4024817700c101263dc802b0072001c06d81f9021d00e600b809500571ee40158039000e056c2fd804e8057005c01f8091002e00fc003802b185100e600b8039000e33240c482ea8073005c0038cc9007e021c35987b4800f001c030807d0f72012c01c8243000e012408d80af071202ca01cc7b9009600e400387b50d7e07ea01cc04b000e00e404cc0ab012101f600380908097001c025806186461ed2025c00700c2012c03640618072001c1ce80908097005c00380208073001c1754021807e0242003c7b9009600e4003802123b2090c03a80608037006c0864075802e1b5c8cd80f313c601f2010c7b90072012c010800700c2005c3dc91d90dae048c1218363009a01d4060901516d6369413f89a313260394117919e8097005c01c87b9009638f404ac08f12dd012e00b8039000e1ee41b186d7060a025441480971362013c025805101121e8c3a480cf0362094c25b404b809603a400e83dd0e561d243ec809901d9025e00b8829060a1b5c01f83b5024210342db8de70e92066416a40958f7200e404a807f012e181408a409f82061ed204bc007012a1ee41b18039056602a400b83050dae025c4f180d70366096c08f84bf0f9d01fe704807e813330d44e14095802e023c3dc8039022a1814027407981aa005a027c09906ee020a01cc7b900720d8c00383d7009e028c4b783630daa16e42ea82ad006e1a640d781990cbd013e3dc803906c6001c1eb81091c9e3b6a01cc0070f720d8c03c90970072010c027896f002e037c04f8095089e0e6447d803d09ae13cc4264079800e425c0708e4f00f10386003909701c225ba01cc007212e00e44b740db80f20e2c0414007800e036c2e44123810a0dc404c402180422c0206dc0db13ed047630981b48007259400140db800e) (ReplayFast.packedGroup 5 0x7c0038001001e181403382a08047001c0048005132e269430783f30c1a368c065401f800a001c000800f00060074145805904e21b7400c81130386026c1f19017200a265c4c8872b063223645ef8d0507820934131804d00460194380805d13a61bec02b827900f2024403d401d8002001c00e802100d50076000800f002e001c02c8271007e093407384fd0462044c0e1801d16e626944d18c7f117e264c3de85cd1e0e241c3068036803b0014000824d01ce1cd4399801b11b231fc45f9029020a14745cb401b800a001c0048997134a368c0a14019800a1c1400340178d12003e0038039000600040524005800600041374003800e17ec000815b001e0a2c0088017049a001416f800302ca08a400082550c92056c058801f004e00ac15240038002005c126800504e2003c121815b051602c40088003003201b40894019800e25b417340038002001c00885b900061b5400787030452006400f80f6800b00041148001000e005c126800f0516004400e82a5070a000c00f80f1022609540b283e3008a1b241e2801b0e06278c002824b02a219ac30681e08037000412a80030e7a1be40c28f2f016e0004003800902b602c40018947003e0a9408983850d920f8c213801b0afa092c4c8899d03ce2fb4428860d111a034200dc0030e7a0d0c13c83b10e061bec07e83c2802f0004003801102b6003c14580b100061a243b38017003609c416f80610e7a007c0138113054a016c01482630df61c0c85a9005202e05fc31582bd039d00a600380010516044c1f181c304e2280c1e082e111ca238c03189a31119009e000800704e2056c05880030d121d9c00f811303860f8c0138703216a15f4802901702fe264431581cf17be0af41e0402780061cf436b80f900be031a00dc001002e00440078229000600a40ad873d128e007c22580530d3203ec07a81af00d205f41ae89e3044a024c03c4017800e0004008800f000601d400c82290002001c00180750baa16e4145815b0162007c023811313c60474802400f8002056c05880270022192400d824d001e09540b28051002e0a94036802b80020024003827106e601141e286c90ece044c0e1843705ce3f4c46d842d122a24843068110802f20a400186d7060a005c3d180ed0e91003e00080110006003c114401b8002004441480030036025c01a805301760204020804f0b6e0b541dc8032804f00040018049002220a40138073005a425c03b80b900650076001802b07ad000e000816f000e17ec0088003000201b2002c00708ce15f2001c00100060a9400e80010516044c0008007001208fc058860d0c962d8c30782cd000a))) (q (q (ReplayFast.packedGroup 4 0x3c024844b1232029c0714015800e005c2fd8014802f000c0028001000e044c058870500260c8c152828b013a109c04d83e305da26644ce861112f221441c28d5f08fe09342ca819b005e40142ea87c8802b000c00080070012001427e811301621c140098323054a036400a8271038610dc0088649002e26944d189a711b222fc4c988e312f219ac336860d006e183c78988b506a20b3413480eb079240a41a7812d046e00ea00bc003000e00240008005086e004c1918705054a03646d18897061a050c00d8921133226444ab88d9117e25e435e866b016a40a41a78237046a1dfc34384d50b45005600780490022112c48c80a700fe2fc4021806f018e005419d828d0079004e0038039000e17ec0018001000e02c400c8231003a0bdc00b81650c0a0a84010844b003e0b7c00980270fd1004e0078001000e00c430282a10896007c13880210516006411880230c1a183c4ab8013004a184c7fe401f801e0004174804a802f000c000801d05ee02c4089801f04e2070c0b28017000e00641188b73004f183430789a51346255c4c980250fb1005e00180050002005c399873505ee00641188055003619ac336895711b231fc05a85cb205218b4045401f800e0004007801d0c0a0a84080800f0896077200ec00f00020164058801d05be) (ReplayFast.packedGroup 2 0x32439589c5017a349a004c0070bf6000c0028001000e002400a82550c0a0a84009822b02ca044c058870506460a9414d80d90c1a183c00c801705160f8c802800b04950066003800500060004089801306461c1415280d904aa0a6c13881c3086e006c02a895711b219ac3368ebf016a40a411a834e802f)) (q (ReplayFast.packedGroup 1 0xa2c005841f08960ba402d80c50c220f740078753001e000c006827b1d8a0174380814904f22e4403d400b800600040078005000e004c15282ed0646) (ReplayFast.packedGroup 0 0xc2001c01c80070bf6000400280070012004c15280110042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h43 h44 h46 h50 h53 h58 h59 h61 h64 h106 h107 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3263 u123 123) u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z900,Z3943,Z900,Z900⟩,Z1510,(R u46 Z2339 46)⟩,⟨⟨(R u7 Z296 7),Z3433,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1053 u69 69),Z4019,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1612 u64 64),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨Z528,Z3623,Z528,Z528⟩,⟨Z1202,Z4101,Z1202,Z1202⟩,Z1803,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3837,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,(R u71 Z1991 71),Z2886⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3306,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3963,Z935,Z935⟩,Z1535,Z2392⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3491,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z4040,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1629,(R Z2643 u113 113)⟩,⟨⟨Z577,Z3689,Z577,Z577⟩,⟨Z1269,Z4141,Z1269,Z1269⟩,Z1837,Z2794⟩,⟨⟨Z751,Z3881,Z751,Z751⟩,Z1412,Z2028,Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3323,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z975,Z3981,Z975,Z975⟩,Z1555,(R Z2430 u107 107)⟩,⟨⟨Z421,Z3545,Z421,Z421⟩,⟨(R u7 Z1129 7),Z4060,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1679 65),(R u50 Z2659 50)⟩,⟨⟨Z616,Z3749,Z616,Z616⟩,⟨Z1322,Z4163,Z1322,Z1322⟩,Z1884,Z2835⟩,⟨⟨Z792,Z3905,Z792,Z792⟩,(R Z1450 u61 61),Z2062,(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3375,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z4003,Z1003,Z1003⟩,Z1578,(R Z2484 u110 110)⟩,⟨⟨(R u43 Z478 43),Z3589,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨Z1168,Z4081,Z1168,Z1168⟩,(R u43 Z1748 43),Z2691⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3786,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1935 70),Z2855⟩,⟨⟨(R u50 Z849 50),Z3927,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1483,(R (R Z2273 u106 106) u107 107),(R (R Z3208 u110 110) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3294,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,Z3947,Z907,Z907⟩,Z1516,(R u46 Z2343 46)⟩,⟨⟨(R u71 Z302 71),Z3439,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),Z4026,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1617,Z2594⟩,⟨⟨(R Z549 u44 44),Z3644,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1212,(R Z4108 u53 53),Z1212,Z1212⟩,Z1822,(R u50 Z2766 50)⟩,⟨⟨(R u71 Z717 71),Z3854,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1394,(R u71 Z1999 71),Z2891⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3310,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,(R Z3969 u53 53),Z945,Z945⟩,Z1539,Z2398⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3501,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4045,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1635,Z2647⟩,⟨⟨Z586,Z3708,Z586,Z586⟩,⟨Z1277,Z4145,Z1277,Z1277⟩,Z1846,(R Z2805 u114 114)⟩,⟨⟨Z763,Z3885,Z763,Z763⟩,Z1416,Z2039,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z163,Z3331,Z163,Z163⟩,⟨Z979,Z3985,Z979,Z979⟩,Z1563,Z2435⟩,⟨⟨(R u42 Z431 42),Z3563,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u71 Z1142 71),Z4064,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u50 Z1696 50),(R u50 Z2663 50)⟩,⟨⟨Z625,Z3759,Z625,Z625⟩,⟨Z1333,Z4167,Z1333,Z1333⟩,Z1892,Z2839⟩,⟨⟨(R u1 Z804 1),Z3909,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1454 u61 61),(R (R u43 (R Z2192 u41 41) 43) u44 44),(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3382,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4007,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1583,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u43 Z487 43),Z3598,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨Z1176,Z4086,Z1176,Z1176⟩,(R u43 Z1754 43),(R Z2695 u114 114)⟩,⟨⟨(R u70 Z670 70),Z3792,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1378,(R u70 Z1947 70),Z2860⟩,⟨⟨(R u50 Z860 50),Z3931,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1488,(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3298,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z3951,Z921,Z921⟩,Z1520,(R u46 Z2353 46)⟩,⟨⟨(R u71 Z310 71),Z3446,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z4030,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1621,(R Z2618 u59 59)⟩,⟨⟨(R Z553 u44 44),Z3653,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1223 57),Z4112,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1827,(R u50 Z2771 50)⟩,⟨⟨(R u71 Z726 71),Z3873,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1404,(R u71 Z2004 71),Z2898⟩⟩,⟨⟨⟨Z88,Z3314,Z88,Z88⟩,⟨Z951,Z3973,Z951,Z951⟩,Z1544,Z2410⟩,⟨⟨(R u1 Z373 1),Z3512,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),Z4049,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1639,(R u50 Z2651 50)⟩,⟨⟨Z599,Z3715,Z599,Z599⟩,⟨(R Z1291 u58 58),Z4155,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1850,Z2813⟩,⟨⟨Z775,Z3897,Z775,Z775⟩,Z1420,Z2045,(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩⟩,⟨⟨⟨Z189,Z3339,Z189,Z189⟩,⟨Z986,Z3989,Z986,Z986⟩,Z1567,Z2466⟩,⟨⟨Z448,Z3569,Z448,Z448⟩,⟨(R u71 Z1150 71),Z4071,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u50 Z1705 50),Z2667⟩,⟨⟨Z633,Z3763,Z633,Z633⟩,(R Z1346 u59 59),Z1905,Z2844⟩,⟨⟨(R u1 Z811 1),Z3913,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1468,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3098⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3388,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z4011,Z1035,Z1035⟩,Z1587,(R u57 Z2503 57)⟩,⟨⟨Z501,Z3613,Z501,Z501⟩,⟨Z1186,Z4090,Z1186,Z1186⟩,Z1773,Z2729⟩,⟨⟨Z686,Z3825,Z686,Z686⟩,Z1382,(R u7 Z1965 7),Z2866⟩,⟨⟨Z873,Z3935,Z873,Z873⟩,Z1494,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3302,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z3955,Z928,Z928⟩,Z1530,(R u43 Z2387 43)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3473,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z4034,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1625,Z2630⟩,⟨⟨Z570,Z3660,Z570,Z570⟩,⟨(R u57 Z1231 57),Z4136,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1831,Z2783⟩,⟨⟨(R u71 Z732 71),Z3877,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1408,Z2017,Z2905⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3318,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z3977,Z969,Z969⟩,Z1549,Z2418⟩,⟨⟨(R u65 Z396 65),Z3521,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1122 7),Z4055,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1656 1),Z2655⟩,⟨⟨Z609,Z3721,Z609,Z609⟩,⟨(R Z1295 u58 58),(R Z4159 u53 53),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1879,Z2824⟩,⟨⟨Z784,Z3901,Z784,Z784⟩,Z1427,Z2054,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3353,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,Z3997,Z999,Z999⟩,Z1572,Z2479⟩,⟨⟨(R Z469 u106 106),Z3575,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1156 71),Z4075,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1743 u106 106) u114 114),Z2681⟩,⟨⟨(R u6 Z647 6),Z3780,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1921 6),Z2849⟩,⟨⟨(R u65 Z830 65),Z3921,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1479 u89 89) u125 125),Z2269,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3424,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,Z4015,Z1043,Z1043⟩,Z1608,(R u50 Z2554 50)⟩,⟨⟨(R Z522 u107 107),Z3617,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1194,(R Z4097 u53 53),Z1194,Z1194⟩,(R Z1794 u107 107),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z695 7),Z3829,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1386,(R u7 Z1976 7),Z2882⟩,⟨⟨(R Z895 u114 114),Z3939,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1505,(R u46 (R u42 Z2334 42) 46),(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3291,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,Z3944,Z902,Z902⟩,Z1511,(R u46 (R u42 Z2340 42) 46)⟩,⟨⟨(R u7 Z297 7),Z3434,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1056 u69 69),Z4020,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1613 u64 64),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z529,Z3625,Z529,Z529⟩,⟨Z1204,Z4104,Z1204,Z1204⟩,Z1811,Z2753⟩,⟨⟨(R u7 Z704 7),Z3839,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,(R u71 Z1993 71),Z2887⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3307,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3964,Z937,Z937⟩,Z1536,(R u43 Z2393 43)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3495,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4042,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1630,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z578,Z3690,Z578,Z578⟩,⟨Z1271,(R Z4142 u53 53),Z1271,Z1271⟩,Z1839,(R Z2800 u114 114)⟩,⟨⟨Z758,Z3882,Z758,Z758⟩,Z1413,Z2033,Z2910⟩⟩,⟨⟨⟨Z141,Z3324,Z141,Z141⟩,⟨Z976,Z3982,Z976,Z976⟩,Z1558,(R Z2431 u107 107)⟩,⟨⟨Z424,Z3546,Z424,Z424⟩,⟨(R u7 Z1130 7),Z4061,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1687 u105 105) u113 113),(R u50 Z2660 50)⟩,⟨⟨Z618,Z3756,Z618,Z618⟩,⟨Z1325,Z4164,Z1325,Z1325⟩,Z1886,Z2836⟩,⟨⟨(R u1 Z795 1),Z3906,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1451 u61 61),(R u46 (R u42 Z2135 42) 46),(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3376,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z4004,Z1004,Z1004⟩,Z1579,(R Z2485 u110 110)⟩,⟨⟨Z480,Z3591,Z480,Z480⟩,⟨Z1170,Z4082,Z1170,Z1170⟩,Z1749,Z2692⟩,⟨⟨(R u70 Z661 70),Z3787,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,(R u70 Z1938 70),Z2856⟩,⟨⟨(R u50 Z854 50),Z3928,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1485,Z2276,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3295,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,Z3948,Z913,Z913⟩,Z1517,(R u46 Z2345 46)⟩,⟨⟨(R u71 Z303 71),Z3441,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),(R Z4027 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1618,Z2606⟩,⟨⟨(R Z550 u44 44),Z3645,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1213,Z4109,Z1213,Z1213⟩,(R Z1823 u44 44),Z2767⟩,⟨⟨(R u71 Z720 71),Z3861,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1395,(R u71 Z2000 71),Z2893⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3311,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,(R Z3970 u53 53),Z947,Z947⟩,Z1540,(R u43 Z2399 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3505,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4046,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1636,(R u50 Z2648 50)⟩,⟨⟨Z590,Z3710,Z590,Z590⟩,⟨Z1280,Z4146,Z1280,Z1280⟩,Z1847,Z2806⟩,⟨⟨Z766,Z3886,Z766,Z766⟩,Z1417,Z2040,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨Z164,Z3333,Z164,Z164⟩,⟨Z982,Z3986,Z982,Z982⟩,Z1564,(R u46 Z2437 46)⟩,⟨⟨Z433,Z3564,Z433,Z433⟩,⟨(R u71 Z1144 71),Z4065,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u50 Z1699 50),Z2664⟩,⟨⟨(R Z627 u69 69),Z3760,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1339,Z1895,Z2840⟩,⟨⟨(R u1 Z806 1),Z3910,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1456,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3095⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3384,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4008,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1584,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u43 Z490 43),Z3602,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨Z1178,Z4087,Z1178,Z1178⟩,(R u43 Z1760 43),(R Z2696 u114 114)⟩,⟨⟨(R u70 Z673 70),Z3817,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1379,(R u70 Z1950 70),Z2862⟩,⟨⟨(R u50 Z863 50),Z3932,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1490,(R (R Z2324 u105 105) u110 110),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3299,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z3952,Z924,Z924⟩,Z1522,Z2382⟩,⟨⟨(R u71 Z311 71),Z3469,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z4031,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1622,(R Z2619 u59 59)⟩,⟨⟨Z554,Z3654,Z554,Z554⟩,⟨(R u57 Z1225 57),Z4132,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1828,(R Z2777 u53 53)⟩,⟨⟨(R u71 Z727 71),Z3874,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1405,Z2005,Z2899⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3315,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z3974,Z952,Z952⟩,Z1545,Z2411⟩,⟨⟨(R u1 Z379 1),Z3515,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z4050,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1640,Z2652⟩,⟨⟨(R Z601 u5 5),Z3716,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1292 u58 58),Z4156,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1851,Z2814⟩,⟨⟨Z777,Z3898,Z777,Z777⟩,Z1421,Z2048,Z3052⟩⟩,⟨⟨⟨Z190,Z3341,Z190,Z190⟩,⟨Z994,Z3990,Z994,Z994⟩,Z1569,Z2469⟩,⟨⟨Z450,Z3570,Z450,Z450⟩,⟨(R u71 Z1152 71),(R Z4072 u53 53),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u50 (R u42 Z1707 42) 50),Z2678⟩,⟨⟨(R u6 Z635 6),Z3775,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1347 u59 59),(R u6 Z1915 6),Z2845⟩,⟨⟨Z814,Z3914,Z814,Z814⟩,(R (R Z1476 u89 89) u125 125),Z2266,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3390,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z4012,Z1037,Z1037⟩,Z1589,(R u50 Z2544 50)⟩,⟨⟨Z503,Z3614,Z503,Z503⟩,⟨Z1187,Z4093,Z1187,Z1187⟩,Z1775,Z2730⟩,⟨⟨(R u7 Z688 7),Z3826,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1383,(R u7 Z1967 7),Z2875⟩,⟨⟨Z882,Z3936,Z882,Z882⟩,Z1496,(R (R Z2328 u105 105) u125 125),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3303,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z3956,Z929,Z929⟩,Z1532,(R u43 Z2388 43)⟩,⟨⟨Z315,Z3486,Z315,Z315⟩,⟨(R u70 Z1089 70),Z4035,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1626,Z2639⟩,⟨⟨Z574,Z3661,Z574,Z574⟩,⟨(R u57 Z1232 57),Z4137,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1832,Z2787⟩,⟨⟨Z739,Z3878,Z739,Z739⟩,Z1409,Z2019,Z2906⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3319,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z972,Z3978,Z972,Z972⟩,Z1550,Z2422⟩,⟨⟨(R u65 Z399 65),Z3522,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),Z4057,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1661 u41 41),Z2656⟩,⟨⟨Z610,Z3722,Z610,Z610⟩,⟨Z1312,(R Z4160 u53 53),Z1312,Z1312⟩,Z1880,(R Z2829 u53 53)⟩,⟨⟨Z786,Z3902,Z786,Z786⟩,Z1428,Z2059,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3357,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1000,Z3998,Z1000,Z1000⟩,Z1573,Z2481⟩,⟨⟨(R Z472 u106 106),Z3577,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1158,Z4076,Z1158,Z1158⟩,(R (R Z1744 u106 106) u114 114),Z2682⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3782,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R (R Z1371 u89 89) u123 123),(R u46 (R u6 Z1923 6) 46),Z2850⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3922,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2270 u106 106) u107 107),(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3425,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,Z4016,Z1045,Z1045⟩,(R Z1609 u64 64),(R u50 Z2557 50)⟩,⟨⟨(R Z525 u107 107),Z3619,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1196,Z4098,Z1196,Z1196⟩,(R Z1798 u107 107),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3830,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1387,(R u7 Z1977 7),(R Z2883 u64 64)⟩,⟨⟨(R Z896 u114 114),Z3940,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1506,(R u46 (R u42 Z2335 42) 46),(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3292,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z903,Z3945,Z903,Z903⟩,Z1512,(R u46 (R u42 Z2341 42) 46)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3436,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z4023,Z1057,Z1057⟩,Z1615,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z530,Z3629,Z530,Z530⟩,⟨Z1207,Z4105,Z1207,Z1207⟩,(R Z1820 u44 44),(R u50 Z2764 50)⟩,⟨⟨(R u7 Z706 7),Z3840,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1392,(R u71 Z1994 71),Z2888⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3308,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z3967,Z939,Z939⟩,Z1537,(R u43 Z2394 43)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3498,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),(R Z4043 u53 53),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1633,(R Z2645 u123 123)⟩,⟨⟨Z579,Z3696,Z579,Z579⟩,⟨Z1274,Z4143,Z1274,Z1274⟩,Z1841,(R Z2801 u114 114)⟩,⟨⟨Z760,Z3883,Z760,Z760⟩,Z1414,Z2035,Z2911⟩⟩,⟨⟨⟨Z161,Z3325,Z161,Z161⟩,⟨Z977,Z3983,Z977,Z977⟩,Z1561,(R Z2433 u107 107)⟩,⟨⟨(R u42 Z425 42),Z3547,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1132,Z4062,Z1132,Z1132⟩,Z1693,(R u50 Z2661 50)⟩,⟨⟨Z619,Z3757,Z619,Z619⟩,⟨Z1328,Z4165,Z1328,Z1328⟩,Z1889,Z2837⟩,⟨⟨(R u1 Z798 1),Z3907,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1452 u61 61),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3378,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1006,(R Z4005 u53 53),Z1006,Z1006⟩,Z1581,Z2486⟩,⟨⟨(R u43 Z481 43),Z3593,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1172,Z4084,Z1172,Z1172⟩,(R u43 Z1751 43),Z2693⟩,⟨⟨(R u70 Z664 70),Z3789,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1376,(R u70 Z1941 70),Z2857⟩,⟨⟨Z856,(R Z3929 u53 53),Z856,Z856⟩,Z1486,(R u46 Z2280 46),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3296,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,Z3949,Z916,Z916⟩,Z1518,(R u46 (R u42 Z2346 42) 46)⟩,⟨⟨(R u71 Z308 71),Z3443,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z4028,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1619,(R Z2615 u59 59)⟩,⟨⟨(R Z551 u44 44),Z3651,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1214,Z4110,Z1214,Z1214⟩,(R Z1824 u44 44),Z2768⟩,⟨⟨(R u71 Z721 71),Z3866,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1402,(R u71 Z2002 71),Z2896⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3312,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z949,Z3971,Z949,Z949⟩,Z1541,(R u43 Z2401 43)⟩,⟨⟨Z368,Z3509,Z368,Z368⟩,⟨Z1105,Z4047,Z1105,Z1105⟩,Z1637,(R u50 Z2649 50)⟩,⟨⟨Z592,Z3712,Z592,Z592⟩,⟨Z1281,(R Z4153 u53 53),Z1281,Z1281⟩,Z1848,Z2811⟩,⟨⟨Z771,Z3895,Z771,Z771⟩,Z1418,Z2042,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨Z187,Z3335,Z187,Z187⟩,⟨Z983,Z3987,Z983,Z983⟩,Z1565,(R u46 Z2450 46)⟩,⟨⟨(R u42 Z437 42),Z3566,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u71 Z1146 71),Z4068,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u50 (R u42 Z1701 42) 50),Z2665⟩,⟨⟨(R Z628 u69 69),Z3761,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1344 u59 59),(R Z1900 u69 69),Z2841⟩,⟨⟨(R u1 Z808 1),Z3911,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1457,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3096⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3385,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1032,Z4009,Z1032,Z1032⟩,Z1585,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u43 Z493 43),Z3610,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨Z1181,Z4088,Z1181,Z1181⟩,(R u43 Z1763 43),(R Z2697 u114 114)⟩,⟨⟨(R u70 Z676 70),Z3823,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1380,(R Z1952 u110 110),Z2863⟩,⟨⟨Z866,Z3933,Z866,Z866⟩,Z1492,(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3300,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z3953,Z925,Z925⟩,Z1523,(R u43 Z2383 43)⟩,⟨⟨(R u71 Z312 71),Z3470,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z4032,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1623,(R Z2620 u59 59)⟩,⟨⟨Z557,Z3656,Z557,Z557⟩,⟨(R u57 Z1226 57),Z4134,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1829,Z2781⟩,⟨⟨(R u71 Z729 71),Z3875,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1406,Z2011,Z2902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3316,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z953,Z3975,Z953,Z953⟩,Z1546,Z2412⟩,⟨⟨(R u1 Z382 1),Z3517,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1118 7),Z4051,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1644 1),Z2653⟩,⟨⟨(R Z602 u5 5),Z3718,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1293 u58 58),Z4157,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1852,Z2815⟩,⟨⟨Z778,Z3899,Z778,Z778⟩,Z1422,Z2049,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3351,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z996,Z3991,Z996,Z996⟩,Z1570,Z2470⟩,⟨⟨Z453,Z3572,Z453,Z453⟩,⟨(R u71 Z1153 71),Z4073,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u50 (R u42 Z1710 42) 50),Z2679⟩,⟨⟨(R u6 Z641 6),Z3776,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1348 u59 59),(R u6 Z1918 6),Z2846⟩,⟨⟨(R u65 Z821 65),Z3915,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1477 u89 89) u125 125),Z2267,Z3158⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3403,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,Z4013,Z1039,Z1039⟩,Z1595,(R u50 Z2545 50)⟩,⟨⟨Z506,Z3615,Z506,Z506⟩,⟨Z1189,Z4094,Z1189,Z1189⟩,Z1778,Z2736⟩,⟨⟨(R u7 Z691 7),Z3827,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1384,(R u7 Z1968 7),(R Z2880 u64 64)⟩,⟨⟨Z892,Z3937,Z892,Z892⟩,Z1499,(R u46 (R u42 Z2330 42) 46),Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3304,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z3961,Z931,Z931⟩,Z1533,(R u43 Z2389 43)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3488,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z4036,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1627,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z575,Z3663,Z575,Z575⟩,⟨(R u57 Z1234 57),Z4138,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1834,Z2788⟩,⟨⟨Z745,Z3879,Z745,Z745⟩,Z1410,Z2023,Z2907⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3320,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,Z3979,Z973,Z973⟩,Z1552,Z2424⟩,⟨⟨(R u65 Z405 65),Z3524,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1126 7),(R Z4058 u53 53),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1670 65),Z2657⟩,⟨⟨Z612,Z3724,Z612,Z612⟩,⟨(R u122 Z1315 122),(R Z4161 u53 53),(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1881,Z2833⟩,⟨⟨Z787,Z3903,Z787,Z787⟩,Z1431,Z2060,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3372,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1001,Z3999,Z1001,Z1001⟩,Z1575,(R Z2482 u110 110)⟩,⟨⟨(R Z473 u106 106),Z3578,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1163,Z4077,Z1163,Z1163⟩,(R (R Z1745 u106 106) u114 114),Z2683⟩,⟨⟨(R u6 Z650 6),Z3783,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1372 u89 89) u123 123),(R u6 Z1924 6),Z2853⟩,⟨⟨Z845,Z3923,Z845,Z845⟩,Z1481,(R (R Z2271 u106 106) u107 107),(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3427,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,Z4017,Z1048,Z1048⟩,(R Z1610 u64 64),(R u50 Z2560 50)⟩,⟨⟨(R Z526 u107 107),Z3620,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1198,Z4099,Z1198,Z1198⟩,Z1799,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3833,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1388,(R u7 Z1978 7),(R Z2884 u64 64)⟩,⟨⟨(R Z897 u114 114),Z3941,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1508,(R u46 (R u42 Z2336 42) 46),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3293,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,Z3946,Z905,Z905⟩,Z1513,(R u46 (R u42 Z2342 42) 46)⟩,⟨⟨(R u71 Z301 71),Z3437,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),Z4024,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1616,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z533,Z3642,Z533,Z533⟩,⟨Z1210,Z4107,Z1210,Z1210⟩,(R Z1821 u44 44),(R u50 Z2765 50)⟩,⟨⟨(R u71 Z714 71),Z3841,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1393,(R u71 Z1997 71),Z2890⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3309,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z3968,Z942,Z942⟩,Z1538,(R u43 Z2395 43)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3500,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4044,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1634,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z580,Z3707,Z580,Z580⟩,⟨Z1275,Z4144,Z1275,Z1275⟩,Z1842,(R Z2804 u114 114)⟩,⟨⟨Z761,Z3884,Z761,Z761⟩,Z1415,Z2038,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z162,Z3328,Z162,Z162⟩,⟨Z978,Z3984,Z978,Z978⟩,Z1562,(R Z2434 u107 107)⟩,⟨⟨(R u42 Z428 42),Z3550,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u71 Z1139 71),Z4063,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u42 Z1695 42),(R u50 Z2662 50)⟩,⟨⟨Z622,Z3758,Z622,Z622⟩,⟨Z1330,Z4166,Z1330,Z1330⟩,Z1890,Z2838⟩,⟨⟨(R u1 Z800 1),Z3908,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1453 u61 61),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3380,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1009,(R Z4006 u53 53),Z1009,Z1009⟩,Z1582,(R Z2487 u110 110)⟩,⟨⟨(R u43 Z484 43),Z3596,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨Z1174,(R Z4085 u53 53),Z1174,Z1174⟩,Z1752,(R Z2694 u114 114)⟩,⟨⟨(R u70 Z667 70),Z3791,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1377,(R u70 Z1944 70),Z2859⟩,⟨⟨(R u50 Z858 50),(R Z3930 u53 53),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1487,Z2317,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3297,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,Z3950,Z919,Z919⟩,Z1519,(R u46 (R u42 Z2348 42) 46)⟩,⟨⟨(R u71 Z309 71),Z3445,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),Z4029,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1620,(R Z2616 u59 59)⟩,⟨⟨(R Z552 u44 44),Z3652,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1220 57),Z4111,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1825 u44 44),(R u50 Z2770 50)⟩,⟨⟨(R u71 Z723 71),Z3868,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1403,(R u71 Z2003 71),Z2897⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3313,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z950,Z3972,Z950,Z950⟩,Z1543,Z2406⟩,⟨⟨(R u1 Z370 1),Z3510,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z4048,Z1110,Z1110⟩,Z1638,(R u50 Z2650 50)⟩,⟨⟨Z596,Z3713,Z596,Z596⟩,⟨Z1283,Z4154,Z1283,Z1283⟩,Z1849,Z2812⟩,⟨⟨Z772,Z3896,Z772,Z772⟩,Z1419,Z2043,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨Z188,Z3337,Z188,Z188⟩,⟨Z984,Z3988,Z984,Z984⟩,Z1566,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u42 Z440 42),Z3568,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u71 Z1148 71),Z4069,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u42 Z1704 42),Z2666⟩,⟨⟨(R Z630 u69 69),Z3762,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1345 u59 59),(R Z1901 u69 69),Z2843⟩,⟨⟨(R u1 Z809 1),Z3912,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1462,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3097⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3386,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z4010,Z1034,Z1034⟩,Z1586,(R u57 Z2502 57)⟩,⟨⟨Z495,Z3611,Z495,Z495⟩,⟨Z1184,Z4089,Z1184,Z1184⟩,Z1769,(R Z2699 u114 114)⟩,⟨⟨(R Z682 u110 110),Z3824,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1381,Z1958,Z2865⟩,⟨⟨Z872,Z3934,Z872,Z872⟩,Z1493,(R (R Z2326 u110 110) u125 125),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3301,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z3954,Z926,Z926⟩,Z1529,Z2385⟩,⟨⟨(R u71 Z313 71),Z3472,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z4033,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1624,Z2627⟩,⟨⟨Z560,Z3658,Z560,Z560⟩,⟨(R u57 Z1229 57),(R Z4135 u53 53),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1830,Z2782⟩,⟨⟨(R u71 Z730 71),Z3876,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1407,Z2016,Z2904⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3317,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z956,Z3976,Z956,Z956⟩,Z1547,Z2416⟩,⟨⟨(R Z391 u41 41),Z3519,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u7 Z1120 7),Z4054,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1650 1),Z2654⟩,⟨⟨(R Z604 u5 5),Z3719,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1294 u58 58),(R Z4158 u53 53),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R (R Z1876 u5 5) u53 53),Z2823⟩,⟨⟨Z781,Z3900,Z781,Z781⟩,Z1425,Z2051,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3352,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z3992,Z998,Z998⟩,Z1571,Z2471⟩,⟨⟨Z459,Z3574,Z459,Z459⟩,⟨(R u71 Z1155 71),Z4074,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1720,Z2680⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3778,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1365,(R u46 (R u6 Z1920 6) 46),Z2847⟩,⟨⟨(R u65 Z824 65),Z3916,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1478 u125 125),Z2268,(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3410,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z4014,Z1041,Z1041⟩,Z1604,(R u50 Z2548 50)⟩,⟨⟨Z512,Z3616,Z512,Z512⟩,⟨Z1191,Z4096,Z1191,Z1191⟩,Z1784,Z2742⟩,⟨⟨(R u7 Z694 7),Z3828,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1385,(R u7 Z1971 7),(R Z2881 u64 64)⟩,⟨⟨(R Z894 u114 114),Z3938,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1500,(R u46 Z2332 46),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3305,Z35,Z35⟩,⟨Z933,Z3962,Z933,Z933⟩,Z1534,Z2390⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3489,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z4039,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1628,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z576,Z3670,Z576,Z576⟩,⟨(R u57 Z1235 57),Z4139,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1836,Z2793⟩,⟨⟨Z749,Z3880,Z749,Z749⟩,Z1411,Z2025,Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3321,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,Z3980,Z974,Z974⟩,Z1553,(R Z2429 u107 107)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3540,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1127 7),Z4059,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1673 65),(R u50 Z2658 50)⟩,⟨⟨Z613,Z3743,Z613,Z613⟩,⟨(R Z1316 u89 89),Z4162,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1883,Z2834⟩,⟨⟨Z789,Z3904,Z789,Z789⟩,Z1434,Z2061,(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3373,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1002,Z4000,Z1002,Z1002⟩,Z1576,(R Z2483 u110 110)⟩,⟨⟨Z474,Z3579,Z474,Z474⟩,⟨Z1167,Z4078,Z1167,Z1167⟩,Z1746,Z2690⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3784,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1373 u123 123),(R u46 (R u6 Z1925 6) 46),Z2854⟩,⟨⟨Z847,Z3924,Z847,Z847⟩,Z1482,(R (R Z2272 u106 106) u107 107),(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3432,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z4018,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1611 u64 64),(R (R u50 Z2562 50) u58 58)⟩,⟨⟨Z527,Z3621,Z527,Z527⟩,⟨Z1200,Z4100,Z1200,Z1200⟩,Z1802,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3835,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,(R u71 Z1988 71),(R Z2885 u64 64)⟩,⟨⟨Z898,Z3942,Z898,Z898⟩,Z1509,(R u46 Z2337 46),(R Z3262 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
