import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2477269 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260687) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 125356808634426) (lf 125906229502117) (lf 125906229502117)) (lf 105015911309471) (lf 69825364451359)) (node (node (lf 1302663) (lf 3293511) (lf 1302663) (lf 1302663)) (lf 7315267629) (lf 118211393167559) (lf 56631493189671)) (node (node (lf 118209782210711) (lf 3359103) (lf 118209782210711) (lf 118209782210711)) (lf 31339638579237) (lf 13758980293) (lf 7315693613)) (node (node (lf 8117414157133615939732) (lf 17046683655) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 32439015923739) (lf 52232641470535) (lf 16980549861))) (node (node (node (lf 1089541) (lf 3522847) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 126458199326806) (lf 127005875298467) (lf 127005875298467)) (lf 1441185969646010416) (lf 122610245099679)) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 128106595147973) (lf 7047274597)) (node (node (lf 6789122479188201341064) (lf 12214255621) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9002857884217955877012) (lf 6375989319) (lf 1957999)) (node (node (lf 10671579287) (lf 15301640209) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 991305) (lf 16980549869))) (node (node (node (lf 1368199) (lf 3195179) (lf 1368199) (lf 1368199)) (node (lf 1044936280432230564) (lf 128658296356966) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 14161600707) (lf 6778806307)) (node (node (lf 14161240211) (lf 3359083) (lf 14161240211) (lf 14161240211)) (lf 16040452267) (lf 58829979623499) (lf 16712016101)) (node (node (lf 120407194837147) (lf 16643981317) (lf 120407194837147) (lf 120407194837147)) (lf 105015642742935) (lf 12396576851988690042896) (lf 140203773485287)) (node (node (lf 1335331) (lf 117657945423896) (lf 1335331) (lf 1335331)) (lf 8389107757) (lf 121510733439131) (lf 17114718399))) (node (node (node (lf 1679505) (lf 3391803) (lf 1679505) (lf 1679505)) (lf 102816082649251) (lf 8412634141899923931268) (lf 134706081112293)) (node (node (lf 47832447000599) (lf 3539315) (lf 47832447000599) (lf 47832447000599)) (lf 3691405347) (lf 981897982156300482) (lf 130857723322570)) (node (node (lf 2214830101) (lf 13422362631) (lf 2214830101) (lf 2214830101)) (lf 8120639513) (lf 14430134467) (lf 1657385143260479568)) (node (node (lf 801734203301724323) (lf 136351522422836) (lf 801734203301724323) (lf 801734203301724323)) (lf 1564735) (lf 68725718605853) (lf 3350935)))) (node (node (node (node (lf 548899) (lf 3227925) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 138550948364346) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 12913288357382309134366)) (node (node (lf 1695903) (lf 3244363) (lf 1695903) (lf 1695903)) (lf 11879686315) (lf 127007486173379) (lf 13208364209916567142438)) (node (node (lf 7896026205551489900678) (lf 3473791) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11363464596172608782356) (lf 15906513101) (lf 139104127639781)) (node (node (lf 4228128799) (lf 12080021521) (lf 4228128799) (lf 4228128799)) (lf 11584825526706189451290) (lf 122609976533143) (lf 2039929))) (node (node (node (lf 565253) (lf 3277089) (lf 565253) (lf 565253)) (node (lf 15637733541) (lf 139652339056726) (lf 15637733541) (lf 15637733541)) (lf 1597507) (lf 140202699579551)) (node (node (lf 5570224147) (lf 3277151) (lf 5570224147) (lf 5570224147)) (lf 3154468903) (lf 128106595147913) (lf 7047274569)) (node (node (lf 828750302635278472) (lf 13422362629) (lf 828750302635278472) (lf 828750302635278472)) (lf 31339772698647) (lf 16040730831) (lf 7449960495)) (node (node (lf 14966579351) (lf 15704342545) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 1794139) (lf 16980353213))) (node (node (node (lf 7379382255801213173892) (lf 3277107) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936280432214152) (lf 136355146301546) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 55530505150531) (lf 7181459523)) (node (node (lf 3556941843) (lf 3506539) (lf 3556941843) (lf 3556941843)) (lf 8781505959783715651750) (lf 12175328513094859710530) (lf 1925227)) (node (node (lf 102815008776339) (lf 17046683653) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552431766) (lf 941365585509941392) (lf 140203773485231)) (node (node (lf 6644080675) (lf 128653061865496) (lf 6644080675) (lf 6644080675)) (lf 103916399665325) (lf 122610245001371) (lf 2089213))) (node (node (node (lf 1679517) (lf 3375425) (lf 1679517) (lf 1679517)) (lf 837765199746654370) (lf 1630279) (lf 134705812644005)) (node (node (lf 84023517438318590189256710) (lf 3424633) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 92484965266054652776169490) (lf 1679437) (lf 1941613)) (node (node (lf 6241361941) (lf 14630469639) (lf 6241361941) (lf 6241361941)) (lf 136901614297269) (lf 981902380672499858) (lf 1657384043480219696)) (node (node (lf 55528894341157) (lf 109963377180726) (lf 55528894341157) (lf 55528894341157)) (lf 8523341883) (lf 16980353243) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3227927) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 125357748158536) (lf 11745419427) (lf 11745419427)) (lf 1144019321196298398) (lf 14967070879)) (node (node (lf 270353) (lf 3178833) (lf 270353) (lf 270353)) (lf 11879686309) (lf 8486430125394151096454) (lf 128108608413863)) (node (node (lf 1677910037) (lf 1089543) (lf 1677910037) (lf 1677910037)) (lf 101716973740197) (lf 8707854109071898132676) (lf 139104127639725)) (node (node (lf 6375596059) (lf 12482723857) (lf 6375596059) (lf 6375596059)) (lf 103916399648939) (lf 122060220711062) (lf 16712016057))) (node (node (node (lf 1613957) (lf 3309861) (lf 1613957) (lf 1613957)) (node (lf 15637880999) (lf 136354072559706) (lf 15637880999) (lf 15637880999)) (lf 5033746499) (lf 1826977)) (node (node (lf 10134659219) (lf 3375461) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 1044949476249747652) (lf 8121032777)) (node (node (lf 50029859676187) (lf 14630469637) (lf 50029859676187) (lf 50029859676187)) (lf 11437260579666835947542) (lf 14966972615) (lf 8523735119)) (node (node (lf 2214846493) (lf 16912449553) (lf 2214846493) (lf 2214846493)) (lf 8389107771) (lf 52232909905947) (lf 69826438225983))) (node (node (node (lf 237573) (lf 3522869) (lf 237573) (lf 237573)) (node (lf 58827831861283) (lf 139654620758136) (lf 58827831861283) (lf 58827831861283)) (lf 6778593349) (lf 59930162520101)) (node (node (lf 86321931657363) (lf 3408241) (lf 86321931657363) (lf 86321931657363)) (lf 11879702701) (lf 129206509478091) (lf 13355938164705535475754)) (node (node (lf 837756402579759250) (lf 10200743943) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813337) (lf 680003) (lf 1144045712696983726)) (node (node (lf 3422904355) (lf 100067638165556) (lf 3422904355) (lf 3422904355)) (lf 139100906021021) (lf 999920078253801626) (lf 3162371))) (node (node (node (lf 385041) (lf 3547567) (lf 385041) (lf 385041)) (lf 1053944579064422562) (lf 56630687883331) (lf 1099008067021611172)) (node (node (lf 100615582834835) (lf 3187075) (lf 100615582834835) (lf 100615582834835)) (lf 12148170899) (lf 5436448837) (lf 7315742765)) (node (node (lf 10537361557) (lf 15435874311) (lf 10537361557) (lf 10537361557)) (lf 12416622745) (lf 5570600981) (lf 203416228479026)) (node (node (lf 11611185315) (lf 126456051843126) (lf 11611185315) (lf 11611185315)) (lf 8523341871) (lf 16980353229) (lf 3195149)))) (node (node (node (node (lf 1335443) (lf 3195163) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 138551887888456) (lf 15503581351) (lf 15503581351)) (lf 4228325425) (lf 17114587343)) (node (node (lf 1319057) (lf 3391829) (lf 1319057) (lf 1319057)) (lf 15906218149) (lf 1646665) (lf 127558852591782)) (node (node (lf 88520954929301) (lf 10200743941) (lf 88520954929301) (lf 88520954929301)) (lf 6936804533563976614036) (lf 6376005711) (lf 1135037413930598572)) (node (node (lf 86441664369572614550798358) (lf 14362001425) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911276699) (lf 712729) (lf 208915598770268))) (node (node (node (lf 319495) (lf 3227943) (lf 319495) (lf 319495)) (node (lf 15637880997) (lf 128658162139236) (lf 15637880997) (lf 15637880997)) (lf 13356277955) (lf 122060556337312)) (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 1044949476249747592) (lf 136904835915977)) (node (node (lf 50031738707987) (lf 15435874309) (lf 50031738707987) (lf 50031738707987)) (lf 101717107957911) (lf 1712209) (lf 61030076833839)) (node (node (lf 10805829789) (lf 98966247473176) (lf 10805829789) (lf 10805829789)) (lf 68723570860061) (lf 12765570287405265141786) (lf 1720444884026638398))) (node (node (node (lf 630829) (lf 3473719) (lf 630829) (lf 630829)) (lf 129204361732267) (lf 125907571876035) (lf 13134568226422340206628)) (node (node (lf 702645114753925252) (lf 3359091) (lf 702645114753925252) (lf 702645114753925252)) (lf 3959857203) (lf 120410416439491) (lf 131407546245323)) (node (node (lf 2214830107) (lf 12214255623) (lf 2214830107) (lf 2214830107)) (lf 66524279136281) (lf 5839151123) (lf 7449976913)) (node (node (lf 12013838499) (lf 119858847760436) (lf 12013838499) (lf 12013838499)) (lf 1135011022429913260) (lf 6241869901) (lf 3227907))) (node (node (node (lf 9961593105864873607174) (lf 3342661) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094009387) (lf 98531217821735768226848774) (lf 1892455)) (node (node (lf 118209782161559) (lf 3416479) (lf 118209782161559) (lf 118209782161559)) (lf 12550824099) (lf 7315497029) (lf 68726792478797)) (node (node (lf 12684894365) (lf 16643981319) (lf 12684894365) (lf 12684894365)) (lf 1116994424628740248) (lf 1761367) (lf 16376283314)) (node (node (lf 125906229436579) (lf 139650191573046) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 52232909938767) (lf 3326221))))) (node (node (node (node (node (lf 548869) (lf 3293455) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 126456320278586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866551) (lf 69825364418639)) (node (node (lf 1433735) (lf 3342663) (lf 1433735) (lf 1433735)) (lf 4094009381) (lf 127007486189767) (lf 13208364209916567371846)) (node (node (lf 6715326495144419672198) (lf 3383707) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33538661834789) (lf 14832738507) (lf 8389501005)) (node (node (lf 1302559) (lf 17046757502) (lf 1302559) (lf 1302559)) (lf 11584834534455804051498) (lf 12617996332616565440534) (lf 16980549813))) (node (node (node (lf 73733) (lf 3178785) (lf 73733) (lf 73733)) (node (lf 127005875364007) (lf 128657222615126) (lf 127005875364007) (lf 127005875364007)) (lf 1441185969646010400) (lf 140202699612367)) (node (node (lf 1812111379) (lf 3391835) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 110514274869385) (lf 66527500755045)) (node (node (lf 720660063086346376) (lf 12214902838) (lf 720660063086346376) (lf 720660063086346376)) (lf 9002857885867424645268) (lf 7449862223) (lf 7449960551)) (node (node (lf 12819095707) (lf 15302008932) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 598041) (lf 16980549821))) (node (node (node (lf 1630343) (lf 3244331) (lf 1630343) (lf 1630343)) (node (lf 1044931881714614408) (lf 136354877866086) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 14161633475) (lf 7181492323)) (node (node (lf 7748434236364146507923) (lf 3391851) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226791) (lf 58829979639883) (lf 15638241481)) (node (node (lf 102814874558611) (lf 16644087928) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552530086) (lf 14027448525) (lf 131407411994831)) (node (node (lf 2617548835) (lf 119856968712216) (lf 2617548835) (lf 2617548835)) (lf 8389107741) (lf 121510733373595) (lf 17114587327))) (node (node (node (lf 1286277) (lf 3440955) (lf 1286277) (lf 1286277)) (lf 129204361715875) (lf 1026930679425286276) (lf 130307766132933)) (node (node (lf 47832446984211) (lf 3252619) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 1053955576194228418) (lf 130857723322538)) (node (node (lf 4093911069) (lf 13422878792) (lf 4093911069) (lf 4093911069)) (lf 11511308765289750364184) (lf 14430134419) (lf 1657385143260479536)) (node (node (lf 1351717) (lf 138550545711156) (lf 1351717) (lf 1351717)) (lf 4228341815) (lf 8389369933) (lf 3416479)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277077) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540203047) (lf 139650460008506) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 14967070935)) (node (node (lf 1695919) (lf 3293515) (lf 1695919) (lf 1695919)) (lf 11611234469) (lf 127008023044291) (lf 13208364209366475784230)) (node (node (lf 7896026205551422750854) (lf 3539327) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363446580124630417428) (lf 14832738501) (lf 130307900350669)) (node (node (lf 6375612447) (lf 12080783412) (lf 6375612447) (lf 6375612447)) (lf 11584834533905444192282) (lf 122060220809414) (lf 206716307046456))) (node (node (node (lf 1122437) (lf 3178789) (lf 1122437) (lf 1122437)) (node (lf 12416589991) (lf 125358956118106) (lf 12416589991) (lf 12416589991)) (lf 4765294659) (lf 9371950412022486253726)) (node (node (lf 3422773267) (lf 3318163) (lf 3422773267) (lf 3422773267)) (lf 4228243499) (lf 128107132035269) (lf 8121032805)) (node (node (lf 828750302635262088) (lf 13422862408) (lf 828750302635262088) (lf 828750302635262088)) (lf 34638307680295) (lf 13893198023) (lf 8523735143)) (node (node (lf 14966841503) (lf 15704662122) (lf 14966841503) (lf 14966841503)) (lf 4094124085) (lf 52233044189259) (lf 139104664527069))) (node (node (node (lf 237585) (lf 3375413) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 138554169589866) (lf 1400875) (lf 1400875)) (lf 6778560579) (lf 7181459491)) (node (node (lf 3556974613) (lf 3285391) (lf 3556974613) (lf 3556974613)) (lf 1450033) (lf 12175328519692063703115) (lf 59930565173291)) (node (node (lf 120407194820755) (lf 17046741118) (lf 120407194820755) (lf 120407194820755)) (lf 855784546461073558) (lf 1728595) (lf 140203773452495)) (node (node (lf 2886000675) (lf 136349643374616) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 120410684874907) (lf 2089209))) (node (node (node (lf 1679533) (lf 3408193) (lf 1679533) (lf 1679533)) (lf 1053937981860438178) (lf 56629748359235) (lf 128108474179749)) (node (node (lf 84023517546404981246148614) (lf 3449251) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12282405043) (lf 5167996997) (lf 7315742821)) (node (node (lf 6241624093) (lf 14630838362) (lf 6241624093) (lf 6241624093)) (lf 12416639129) (lf 680005) (lf 811091)) (node (node (lf 10773132750418740527108) (lf 117659958689846) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 4228309039) (lf 14832853149) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 1204359) (lf 1204359)) (node (lf 12282290339) (lf 126457259802696) (lf 12282290339) (lf 12282290339)) (lf 1144019321196232862) (lf 14967038159)) (node (node (lf 401425) (lf 3244369) (lf 401425) (lf 401425)) (lf 12685025453) (lf 8486466154191170060422) (lf 131407143297191)) (node (node (lf 2214797335) (lf 1106053) (lf 2214797335) (lf 2214797335)) (lf 103916265447589) (lf 1695823) (lf 139104127590605)) (node (node (lf 4228112407) (lf 12483436602) (lf 4228112407) (lf 4228112407)) (lf 103916399648923) (lf 999917328870719638) (lf 136905574121656))) (node (node (node (lf 1105927) (lf 3326245) (lf 1105927) (lf 1105927)) (node (lf 15637733513) (lf 138553095848026) (lf 15637733513) (lf 15637733513)) (lf 5570617411) (lf 1810641)) (node (node (lf 10403094675) (lf 3391845) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 936859236700815496) (lf 136904835916005)) (node (node (lf 32437539397651) (lf 14630821978) (lf 32437539397651) (lf 32437539397651)) (lf 11437233557518980268054) (lf 16040714439) (lf 8523735087)) (node (node (lf 2214846489) (lf 16912621692) (lf 2214846489) (lf 2214846489)) (lf 33539064504349) (lf 12765570287955625001034) (lf 210015244632158))) (node (node (node (lf 368645) (lf 3359031) (lf 368645) (lf 368645)) (node (lf 10994520702001000833058) (lf 139654889193596) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6778626117) (lf 55531981545509)) (node (node (lf 99516071190675) (lf 3441009) (lf 99516071190675) (lf 99516071190675)) (lf 97318457409680) (lf 120410282221763) (lf 13355938164705535279146)) (node (node (lf 981871590655615122) (lf 10201653272) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136309) (lf 679955) (lf 1076488969238724782)) (node (node (lf 6644129827) (lf 102266661453876) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 990912328639266970) (lf 3187075))) (node (node (node (lf 647185) (lf 3391811) (lf 647185) (lf 647185)) (lf 1417261) (lf 56630687948871) (lf 1062977070777794724)) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (lf 12550856883) (lf 6241787981) (lf 68726792478821)) (node (node (lf 12684861595) (lf 15436144742) (lf 12684861595) (lf 12684861595)) (lf 16711622837) (lf 761925) (lf 2007251)) (node (node (lf 12148056227) (lf 128655075131446) (lf 12148056227) (lf 12148056227)) (lf 8523341855) (lf 16980353181) (lf 3244301)))) (node (node (node (node (lf 1597587) (lf 3244315) (lf 1597587) (lf 1597587)) (node (lf 15503646887) (lf 139651399532616) (lf 15503646887) (lf 15503646887)) (lf 4228259873) (lf 17114587295)) (node (node (lf 1450129) (lf 3424597) (lf 1450129) (lf 1450129)) (lf 15906349229) (lf 44535120453701) (lf 1071984270166769830)) (node (node (lf 101715094462613) (lf 10201636888) (lf 101715094462613) (lf 101715094462613)) (lf 9002857885867424759972) (lf 7449747535) (lf 1067481769849749676)) (node (node (lf 10805829787) (lf 14362484822) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 8120885321) (lf 208915598770236))) (node (node (node (lf 581639) (lf 3309863) (lf 581639) (lf 581639)) (node (lf 15637717129) (lf 136354743648356) (lf 15637717129) (lf 15637717129)) (lf 13624713411) (lf 6913040483)) (node (node (lf 12013723795) (lf 3408231) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 1044949476249731208) (lf 16712016103)) (node (node (lf 10404224882845128286226) (lf 15436128358) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015777091751) (lf 5436465229) (lf 69826438291535)) (node (node (lf 10805829785) (lf 100065759117336) (lf 10805829785) (lf 10805829785)) (lf 4094074925) (lf 122610379350219) (lf 1720444884026638398))) (node (node (node (lf 9887797121271134814212) (lf 3522871) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 102815948431523) (lf 125907840311491) (lf 13134550210374361710628)) (node (node (lf 810733704834072708) (lf 3391859) (lf 810733704834072708) (lf 810733704834072708)) (lf 3557187619) (lf 129206509461699) (lf 131407546245291)) (node (node (lf 1946378261) (lf 12214919222) (lf 1946378261) (lf 1946378261)) (lf 3825639449) (lf 6107586627) (lf 7449976881)) (node (node (lf 11476983971) (lf 125356405981236) (lf 11476983971) (lf 11476983971)) (lf 1135011022429913244) (lf 8389369947) (lf 3260675))) (node (node (node (lf 1302673) (lf 3162439) (lf 1302673) (lf 1302673)) (lf 7315234859) (lf 113812943986883) (lf 61029942616163)) (node (node (lf 100615985488019) (lf 3441021) (lf 100615985488019) (lf 100615985488019)) (lf 12550824083) (lf 7315628109) (lf 68726792478765)) (node (node (lf 12684861589) (lf 16644104312) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 6376054855) (lf 16980582645)) (node (node (lf 12148121765) (lf 109963645616186) (lf 12148121765) (lf 12148121765)) (lf 69823216672815) (lf 69825364451415) (lf 3162383))))) (node (node (node (node (node (lf 286739) (lf 3326223) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 128655343566906) (lf 1368103) (lf 1368103)) (lf 140200551866543) (lf 69825364418591)) (node (node (lf 1695879) (lf 3162443) (lf 1695879) (lf 1695879)) (lf 7315234853) (lf 127008023060679) (lf 13208364209916567371814)) (node (node (lf 7895918115861830975622) (lf 3408255) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 29140480991253) (lf 15906480331) (lf 8389500973)) (node (node (lf 2214846491) (lf 10200743953) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051482) (lf 122609976631495) (lf 16443547829))) (node (node (node (lf 172037) (lf 3211553) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 136353804124246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1441185969377509408) (lf 140202699612319)) (node (node (lf 3422724115) (lf 3440987) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 128107132035271) (lf 57731273498697)) (node (node (lf 828750302635278484) (lf 12482723845) (lf 828750302635278484) (lf 828750302635278484)) (lf 1499191) (lf 14027448523) (lf 8523735147)) (node (node (lf 14966579355) (lf 15435874321) (lf 14966579355) (lf 14966579355)) (lf 846779546229620890) (lf 991257) (lf 16980484317))) (node (node (node (lf 9740205138888510980100) (lf 3260715) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936279761125512) (lf 138553901154406) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 945866985711370435) (lf 6913024067)) (node (node (lf 1220629) (lf 3441003) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 58829979607107) (lf 16712016073)) (node (node (lf 120407060603027) (lf 16912449541) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552530070) (lf 14027448521) (lf 131407411994799)) (node (node (lf 2885984291) (lf 125354526933016) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 122610245066955) (lf 140203773386943))) (node (node (node (lf 1417349) (lf 3522875) (lf 1417349) (lf 1417349)) (lf 129205167055019) (lf 1026932878448541828) (lf 130307766132901)) (node (node (lf 47832447049751) (lf 3375481) (lf 47832447049751) (lf 47832447049751)) (lf 3959840803) (lf 1053962173398221003) (lf 129758144315562)) (node (node (lf 6241394717) (lf 14362001415) (lf 6241394717) (lf 6241394717)) (lf 12416639157) (lf 14698569923) (lf 1657385143260282928)) (node (node (lf 55528357404707) (lf 139650057355316) (lf 55528357404707) (lf 55528357404707)) (lf 4228341807) (lf 8389369885) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 1204357) (lf 1204357)) (node (lf 10846928735012479320070) (lf 117661166649416) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 860289795624386718) (lf 14967070927)) (node (node (lf 927837191354318982) (lf 3342667) (lf 927837191354318982) (lf 927837191354318982)) (lf 12684992683) (lf 127008023109831) (lf 131407277777095)) (node (node (lf 1253401) (lf 57349) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 15906480325) (lf 130307900350637)) (node (node (lf 2080595991) (lf 12214255633) (lf 2080595991) (lf 2080595991)) (lf 105016045559987) (lf 122060220809366) (lf 16712114409))) (node (node (node (lf 1220741) (lf 3195173) (lf 1220741) (lf 1220741)) (node (lf 15637815463) (lf 126458467762266) (lf 15637815463) (lf 15637815463)) (lf 5033730115) (lf 1827037)) (node (node (lf 5570256915) (lf 3342687) (lf 5570256915) (lf 5570256915)) (lf 7449468971) (lf 128106595131529) (lf 7047258185)) (node (node (lf 1269787) (lf 14362001413) (lf 1269787) (lf 1269787)) (lf 34638307581975) (lf 14966972619) (lf 7449927759)) (node (node (lf 8191210140627843104918) (lf 16643981329) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124077) (lf 51133398278171) (lf 1139544861982818492))) (node (node (node (lf 368657) (lf 3391797) (lf 368657) (lf 368657)) (node (lf 58827831877675) (lf 139653681234026) (lf 58827831877675) (lf 58827831877675)) (lf 5167980613) (lf 1876069)) (node (node (lf 3557007381) (lf 3342703) (lf 3557007381) (lf 3557007381)) (lf 401455) (lf 113813212455107) (lf 61030076801067)) (node (node (lf 120409073901723) (lf 1105937) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 712787) (lf 140203773452463)) (node (node (lf 3422871587) (lf 138548666662936) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 999920078253867210) (lf 2072825))) (node (node (node (lf 918828892453732484) (lf 3440961) (lf 918828892453732484) (lf 918828892453732484)) (lf 1053944579064430763) (lf 56630151028807) (lf 130307497435301)) (node (node (lf 84023517546408279781031942) (lf 3473785) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550840499) (lf 6241755211) (lf 8389501035)) (node (node (lf 85837127663781805736280084) (lf 15301640199) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711622839) (lf 6241804357) (lf 811059)) (node (node (lf 10773348923200854310916) (lf 119858981978166) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 4228309023) (lf 139103053766861) (lf 3178761)))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 128656283091016) (lf 15503515811) (lf 15503515811)) (lf 1144019320927797406) (lf 17114587351)) (node (node (lf 663569) (lf 3342673) (lf 663569) (lf 663569)) (lf 15906250925) (lf 8486466157489772093574) (lf 130857454854342)) (node (node (lf 3825410071) (lf 1089553) (lf 3825410071) (lf 3825410071)) (lf 134702859493557) (lf 5436465227) (lf 139104127590573)) (node (node (lf 6375596055) (lf 13422362641) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 712777) (lf 2072701))) (node (node (node (lf 73735) (lf 3162407) (lf 73735) (lf 73735)) (node (lf 15637815461) (lf 139652607492186) (lf 15637815461) (lf 15637815461)) (lf 6644392003) (lf 1810593)) (node (node (lf 12013707411) (lf 3424613) (lf 12013707411) (lf 12013707411)) (lf 11879702699) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 50031738724379) (lf 15301640197) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579666835849238) (lf 16040845519) (lf 69826438324327)) (node (node (lf 2214830105) (lf 17046683665) (lf 2214830105) (lf 2214830105)) (lf 68723570860085) (lf 12765570287955625000986) (lf 210015244632126))) (node (node (node (lf 368669) (lf 3408183) (lf 368669) (lf 368669)) (lf 10994736874783114616866) (lf 97926681079912863791333380) (lf 57731139018789)) (node (node (lf 99516339626131) (lf 3457393) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 129206375243971) (lf 13355929156955920744490)) (node (node (lf 981886983818403986) (lf 12080021511) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825655833) (lf 6107619411) (lf 1144045712696787118)) (node (node (lf 11208532131) (lf 109963242962996) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 999919527894007962) (lf 3195139))) (node (node (node (lf 385055) (lf 3424579) (lf 385055) (lf 385055)) (lf 3288703019) (lf 98530627489893313900199942) (lf 1099005867796758692)) (node (node (lf 100615985504407) (lf 3375485) (lf 100615985504407) (lf 100615985504407)) (lf 12282388643) (lf 7315529805) (lf 59930565189709)) (node (node (lf 14832345243) (lf 15704342535) (lf 14832345243) (lf 14832345243)) (lf 136901614280857) (lf 761877) (lf 2007219)) (node (node (lf 15369281699) (lf 136351656640566) (lf 15369281699) (lf 15369281699)) (lf 69823216705591) (lf 1135028616763637916) (lf 3260685)))) (node (node (node (node (lf 1597603) (lf 3277083) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 119861129461846) (lf 100617059360931) (lf 100617059360931)) (lf 4094107697) (lf 122610245099727)) (node (node (lf 1712273) (lf 3424599) (lf 1712273) (lf 1712273)) (lf 8707709976289488486564) (lf 5436416071) (lf 130857387475110)) (node (node (lf 101715631349911) (lf 12080021509) (lf 101715631349911) (lf 101715631349911)) (lf 9002857885867424759956) (lf 5302214727) (lf 1135037413930401964)) (node (node (lf 10805829783) (lf 14630469649) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 5839069209) (lf 208915598639164))) (node (node (node (lf 1122439) (lf 3326247) (lf 1122439) (lf 1122439)) (node (lf 15637881009) (lf 138553766936676) (lf 15637881009) (lf 15637881009)) (lf 14161584323) (lf 7181475939)) (node (node (lf 14161207443) (lf 3424615) (lf 14161207443) (lf 14161207443)) (lf 11745452199) (lf 1663051) (lf 15638257865)) (node (node (lf 10404368998033204142098) (lf 15704342533) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015777091735) (lf 5436465225) (lf 69826438291503)) (node (node (lf 10805813401) (lf 102264782405656) (lf 10805813401) (lf 10805813401)) (lf 4094074909) (lf 122610379350171) (lf 1720444884026638398))) (node (node (node (lf 1286289) (lf 3178809) (lf 1286289) (lf 1286289)) (lf 129204227498147) (lf 125907840344261) (lf 13134568224772871192612)) (node (node (lf 810733705035423876) (lf 3424627) (lf 810733705035423876) (lf 810733705035423876)) (lf 3557187603) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 4093878299) (lf 12482723847) (lf 4093878299) (lf 4093878299)) (lf 8120639541) (lf 6107586579) (lf 7449944113)) (node (node (lf 12013854883) (lf 126455917625396) (lf 12013854883) (lf 12013854883)) (lf 1135011022429847708) (lf 6241869853) (lf 3293443))) (node (node (node (lf 1433745) (lf 3211591) (lf 1433745) (lf 1433745)) (lf 3288703013) (lf 118210990497987) (lf 57731273482279)) (node (node (lf 118208171532435) (lf 3473789) (lf 118208171532435) (lf 118208171532435)) (lf 6863008549520194945170) (lf 100344827939109294114947140) (lf 8389501029)) (node (node (lf 14832345237) (lf 16912449543) (lf 14832345237) (lf 14832345237)) (lf 33539064487979) (lf 6376054807) (lf 16712114405)) (node (node (lf 15369347237) (lf 117660227125306) (lf 15369347237) (lf 15369347237)) (lf 69823216672799) (lf 52232909938719) (lf 3211535))))) (node (node (node (node (node (lf 548883) (lf 3522835) (lf 548883) (lf 548883)) (node (lf 56628003266595) (lf 136351925076026) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 12913148743045081579550)) (node (node (lf 1433759) (lf 3195211) (lf 1433759) (lf 1433759)) (lf 7315365933) (lf 118211393151171) (lf 13208337187768711561254)) (node (node (lf 7896026202252887867526) (lf 3441023) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11363464596172608782372) (lf 14027432133) (lf 68726792429645)) (node (node (lf 2214846487) (lf 10201735192) (lf 2214846487) (lf 2214846487)) (lf 11584834534455803985946) (lf 122609976631447) (lf 1135043461982748852))) (node (node (node (lf 303109) (lf 3244321) (lf 303109) (lf 303109)) (node (lf 12416508069) (lf 138552827412566) (lf 12416508069) (lf 12416508069)) (lf 1441184869865881632) (lf 140202699579599)) (node (node (lf 1812127763) (lf 3490139) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 114912455614601) (lf 8121032807)) (node (node (lf 828746454143238280) (lf 12483338298) (lf 828746454143238280) (lf 828746454143238280)) (lf 34638441930791) (lf 14966989007) (lf 7449960527)) (node (node (lf 12819095703) (lf 15436226662) (lf 12819095703) (lf 12819095703)) (lf 855786745484361882) (lf 8120770585) (lf 16980484285))) (node (node (node (lf 13490135177) (lf 3309867) (lf 13490135177) (lf 13490135177)) (node (lf 1044936280432230536) (lf 139653412798566) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1613893) (lf 6913024035)) (node (node (lf 1946329107) (lf 3457387) (lf 1946329107) (lf 1946329107)) (lf 16040583343) (lf 12175256455500821782594) (lf 1117020816129425608)) (node (node (lf 120409073885339) (lf 16912523388) (lf 120409073885339) (lf 120409073885339)) (lf 828762948696850582) (lf 14027432137) (lf 140203773485263)) (node (node (lf 3422855203) (lf 126454038577176) (lf 3422855203) (lf 3422855203)) (lf 68723570810909) (lf 122610245066907) (lf 140203706269886))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (lf 129205167022243) (lf 1026932878649892996) (lf 134705812644037)) (node (node (lf 84022336846697872777953286) (lf 3408249) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959840787) (lf 1053962173398212802) (lf 130857655943338)) (node (node (lf 4093878293) (lf 14362402902) (lf 4093878293) (lf 4093878293)) (lf 101717107974297) (lf 14698569875) (lf 1657385142991847472)) (node (node (lf 55528894275619) (lf 102266795671606) (lf 55528894275619) (lf 55528894275619)) (lf 4228341791) (lf 14832853197) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 119860189937736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1144019321196298414) (lf 17114587355)) (node (node (lf 139273) (lf 3375437) (lf 139273) (lf 139273)) (lf 15906218155) (lf 7896134315035445444742) (lf 131407277777063)) (node (node (lf 18143619768341) (lf 1105925) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608667668) (lf 15906611405) (lf 139104127639757)) (node (node (lf 4228112411) (lf 12215001142) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 118211594469526) (lf 16712114361))) (node (node (node (lf 1351813) (lf 3227941) (lf 1351813) (lf 1351813)) (node (lf 12416508041) (lf 128657491050586) (lf 12416508041) (lf 12416508041)) (lf 5570601027) (lf 1827025)) (node (node (lf 82814444134824463330082835) (lf 3514795) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243495) (lf 128107132035209) (lf 66527500738633)) (node (node (lf 32437673631771) (lf 14362386518) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579666835947558) (lf 16040714443) (lf 7449927727)) (node (node (lf 1318945) (lf 16644186232) (lf 1318945) (lf 1318945)) (lf 4094124061) (lf 52232909905995) (lf 2089087))) (node (node (node (lf 630801) (lf 3424565) (lf 630801) (lf 630801)) (node (lf 58827831894059) (lf 138555109113976) (lf 58827831894059) (lf 58827831894059)) (lf 55530505183301) (lf 57731139264549)) (node (node (lf 83417800140907063963435012) (lf 3375473) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 401453) (lf 120410416455883) (lf 13355938164705535475786)) (node (node (lf 120409073868947) (lf 1187975) (lf 120409073868947) (lf 120409073868947)) (lf 3825655861) (lf 745555) (lf 1144045712696983758)) (node (node (lf 6644097059) (lf 139648178307096) (lf 6644097059) (lf 6644097059)) (lf 139100906021037) (lf 999920078253867162) (lf 17047716088))) (node (node (node (lf 253969) (lf 3522881) (lf 253969) (lf 253969)) (lf 1053944578930204834) (lf 56630687899719) (lf 1099008067021611204)) (node (node (lf 87421443301523) (lf 3539321) (lf 87421443301523) (lf 87421443301523)) (lf 12148170915) (lf 7315497035) (lf 7315742797)) (node (node (lf 10805813403) (lf 15301927012) (lf 10805813403) (lf 10805813403)) (lf 136901614297241) (lf 6241804309) (lf 679987)) (node (node (lf 10773348927599370608644) (lf 125356540198966) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 8523341879) (lf 139103053766813) (lf 3178765)))) (node (node (node (node (lf 1597575) (lf 3162395) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 136352864600136) (lf 12282355879) (lf 12282355879)) (lf 4228358193) (lf 14967038111)) (node (node (lf 1187977) (lf 3375445) (lf 1187977) (lf 1187977)) (lf 12684992677) (lf 8486466157489704943750) (lf 130857454854310)) (node (node (lf 84626873552489231146975240) (lf 1187973) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 103915996881045) (lf 5436465223) (lf 1135037413930598604)) (node (node (lf 6375858207) (lf 13422960712) (lf 6375858207) (lf 6375858207)) (lf 105015911276715) (lf 991319) (lf 68726792364093))) (node (node (node (lf 188423) (lf 3211559) (lf 188423) (lf 188423)) (node (lf 12416491657) (lf 126459138850916) (lf 12416491657) (lf 12416491657)) (lf 97322144410151951708749891) (lf 1712289)) (node (node (lf 14161191059) (lf 3457381) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 1044945627757707400) (lf 15638257893)) (node (node (lf 50031738740763) (lf 15301910628) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579116744491030) (lf 8781650092566125297862) (lf 61030076833871)) (node (node (lf 10625473221738958618640) (lf 17046839422) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860077) (lf 12765561280206010400794) (lf 210015244501054))) (node (node (node (lf 630813) (lf 3424567) (lf 630813) (lf 630813)) (lf 102816082665643) (lf 112713432342723) (lf 13134568226422340206660)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (lf 3691421747) (lf 129207314784459) (lf 13355938164155175485482)) (node (node (lf 1286173) (lf 12080701492) (lf 1286173) (lf 1286173)) (lf 8120639543) (lf 5839151171) (lf 1144045712428351662)) (node (node (lf 11476967587) (lf 117659824472116) (lf 11476967587) (lf 11476967587)) (lf 851282596235411612) (lf 1810525) (lf 3219847))) (node (node (node (lf 647215) (lf 3227973) (lf 647215) (lf 647215)) (lf 3020251173) (lf 98531217785703672605851654) (lf 1099008066820014244)) (node (node (lf 118208171548823) (lf 3391869) (lf 118208171548823) (lf 118208171548823)) (lf 12282388627) (lf 6241755205) (lf 59930565189677)) (node (node (lf 10805813397) (lf 15704580202) (lf 10805813397) (lf 10805813397)) (lf 16711622809) (lf 1531274456344330260) (lf 1728691)) (node (node (lf 125905692565667) (lf 138550679928886) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 1826911) (lf 3293453)))) (node (node (node (node (lf 873787397950718084) (lf 3522845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338427555) (lf 125358687682646) (lf 127005338427555) (lf 127005338427555)) (lf 3825606689) (lf 140202699612375)) (node (node (lf 1204243) (lf 3473751) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 114912455614661) (lf 1908841)) (node (node (lf 88520954912905) (lf 12080685108) (lf 88520954912905) (lf 88520954912905)) (lf 9002839869819446395028) (lf 6375989323) (lf 1135037413527748780)) (node (node (lf 12819112095) (lf 14630920282) (lf 12819112095) (lf 12819112095)) (lf 855787295844221098) (lf 8120885273) (lf 1711436585126035516))) (node (node (node (lf 1237127) (lf 3162411) (lf 1237127) (lf 1237127)) (node (lf 828759099600830600) (lf 139653278580836) (lf 828759099600830600) (lf 828759099600830600)) (lf 13624729795) (lf 6778806339)) (node (node (lf 12013756563) (lf 3457383) (lf 12013756563) (lf 12013756563)) (lf 12819226795) (lf 50033081294923) (lf 136904835899593)) (node (node (lf 102815008792731) (lf 15704563818) (lf 102815008792731) (lf 102815008792731)) (lf 105015642841239) (lf 5436448841) (lf 110621361574202983892762670)) (node (node (lf 725166411895472272) (lf 109961363914776) (lf 725166411895472272) (lf 725166411895472272)) (lf 8389107765) (lf 121510733439179) (lf 17114718431))) (node (node (node (lf 1417361) (lf 3359035) (lf 1417361) (lf 1417361)) (lf 129205167038635) (lf 918844288368394372) (lf 13134568226422339960868)) (node (node (lf 1237015) (lf 3473779) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 129207314768067) (lf 131407411765419)) (node (node (lf 6241361947) (lf 12483354682) (lf 6241361947) (lf 6241361947)) (lf 66524279119897) (lf 14698602707) (lf 7315726385)) (node (node (lf 12013887651) (lf 128654940913716) (lf 12013887651) (lf 12013887651)) (lf 1135011022027194524) (lf 68725718605901) (lf 3326211))) (node (node (node (lf 1695889) (lf 3227975) (lf 1695889) (lf 1695889)) (lf 4094042157) (lf 127007083520195) (lf 61029808365607)) (node (node (lf 118209782145171) (lf 3539325) (lf 118209782145171) (lf 118209782145171)) (lf 1482805) (lf 14027432139) (lf 7315693645)) (node (node (lf 14832607389) (lf 16912539772) (lf 14832607389) (lf 14832607389)) (lf 34638576115755) (lf 5839052823) (lf 16712114357)) (node (node (lf 15369412773) (lf 119859250413626) (lf 15369412773) (lf 15369412773)) (lf 105015911309487) (lf 69825364451407) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p2477269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eca5e0c56702a12efe1b68346977b2af432c4bbb84421a725dcc2210d3121be27185d48fd31fa44374bb78e6a1a0a5dac2df066129c653888b49767026c04b836d04912ec604d8097043608fa5d7c7350d092eb639086849757113c32b4ba98bee17325d3c0e1174b0f8c1984ba38de61e6a548ca9106612e8617782f1003d1bd631e86f508a6195a5cfc3ef06692e7631e86eb0d56195a3eac8f30fa92a7654e807897370a0c13e842697330b5c1984b978dae1b4427784c6972b1cd44064b938756108a5c8c35d171f0b641d58306971b086c1a547ef8fde016a539ca7311d11abe3578b8b88a2195a54cc2dd0fa71f4c54c4b89877e1e725c3c0cb06112e1612682510b6a16cc09a8139098a130454a4b8387d21ee2442c8f111090f6e21d850108c90f661ed806707b12e0610d824696ff087c34c4b7d8abe17d25bdc50b08bd2de6285846496ef19d449b45ed8bde17b25bac4830d292d76240858e9647084c1a34b218eee0d1258fc613163712042c84b07840a1a72573c221068d24363188128916f0814197480d87de1ed208ac2050d2d000645b89410002045434f86c10d7624d449c8ae9116a1f9447d8a8515cd0cb63db832981d61e6208ac34d01be0d3c49087930eea1df43bd8345068e24d44a283e1043624e43e58949150a2c34075caf511e9000648e88b7128200041a68b0701be03ac4908b1b16422b7a075c69f06521b0435d8b2f126a24e4494863b08de2ba45b886868003250445b834d123a2c1c08a8001121a0cb4075880d0fa621741b1432d865a2d7245bc941116e247406f8b750f9a1f2c4a28949163e0f841f783e912422c8c4924b75822a0ddc48c4b7387de1eda44ec8eb11392dbe1ba8b078efe1e4a196c69f0d821aec5b7893512720cb431d872b160e2ba25b8cadb116122de3bf811512320dd43c980df116e248458d83e116de2d725b6cb6d127122de3bf811512320dd43c98b7116b91f9e45b87b50fce24225b8c3ef16df1a7c36086bb126a24e457487eb16192db6574893496d708143444b6988de1a0a5a1c5191685201645687e180f21f844024b67876a0e12590c3e1040a2c825a0c55f16812d9621c849096c71cec3d94b5f85ae0c2a5a6c3690f252cc60a783a6822b04542d289408fd72bd4458411596be248408a80df0fd62d345ae47eb8fd62cc44a44b5f822a2d7c1f78b5c96c32d6c3ce4b5f8fd62d763e589488fd71fac48e87cd163e25123f5c029004e2bf434f86c10d7624d449c872b0c761ed448087eb1162196a574c029004e2ba25adca71109d2d663958b578c761a0a5aac63b0e562d4e350868496a3086c34b4b4f85e6100c1d04b4d87c20fa44928b4b85e60db41a24b49890a1a525a3c2c301192d16426886a9687146c3d9484d91f221325a0c60b0b1922ce47c88b2967f299c3958af8967b12142c84b3b8e6a1a2a59cc853120621a259bca67166b1f944744b3395ee299a40bc8f1102d2cc62d287cb12812cbe3628afc965b06ac20a4b2b8f6e148c3da47fd80f204f43fe881991e62062594c6fd0d422b5a593c7310f652c961e683a096470bcc1a24b1f804e00941df830f1096213458f884e96431a7c3e5894904361b043628939126a24a4586846f0c76242455b8686963f1fac3f187e5120221ac47d87b508421d6c3cd4b1d8f0a07fc361867096370bac1b4834496330ec43ce4b178c16173a58ac71500d92c4e3ce8b1191ce2c3e47c88f6961b1cac3da4b0b8c2e1632584ca8f10952c1e45986850fc622ea582c5f70b192c0e39086969603137c2ea48518fd2214257fc2eb06ca0d1a44cc8f911312bf63bf8afb86e61e4a57cc7b515ef239457ac90312012bce37e893495e32b6c4724aef91d223ac4694aed8c3e164a575c46d0d052ba631d865a95cf1f344a2483991c620e242fc7eb10bd2b96013802506152b8e242869890ff238c43f4ae188d21a0a55dcabb10992b7e1758369068d211640e88cb10892b7616c83b5060d2b6e48188b895b3114432d4ad78c761962087c2d71202241c3f587e5109621a442b83090846043c1984ad58542094a569c6750ce2143422f4ac38a662b0a568c74d0a660232567c2670dcd2b3631e86eb0da12b2e10a86bb0d312b263bf8778958f18f437986ce958b23d4460c90311812b0e163808c958314142e94abf8eee0e4c2e74abd91662aee47c88e6957303940718a7a956f235c45f4ab583c619da559c4070c521f1a558c14f0b9d2abe3f388b6955b038419847d78fae03243ea800a95571b043374a93801607a45494aa98ace159400f45ed8bda01b2553c3d115152a9617c82fb003d2a8e37186e7053614140364aa188fa163a54fc2c303c12a763fe87f180b61f5c3f84a9b8e461a1254cc7d100152a5e26f86e4952b002c549c05b0fa223c43f74a9191ca2a3e4818852951b1aac32c4a8b8e221c3c0364a8989ba188c2e64a8787ea1ed2542c6fd15070efc3cd4a81890a162a53fc47b14fb13642224a7b8412082c53cc00b00f21f5447987fc94ef1ff403c4a75818a030a539c79914e31f9447d4a6f88761b82536c36b025129ae10a869894d303e42c74a678d4e1e2a532c21b0d31298e355878a94c3011c1224a5f83fe19d252ec6a713b9296e4f4859b13d529661a6831b14af0d5c1ae89d094ab295451d86a11485295635586a7146d) (q (ReplayFast.packedGroup 6 0x1c5c035871898db03043bc487b91e221ea635c21b068531a63ba879298cf0b7c1fa838498cb08841a5441180d2019c38d440f8822021c2074c638c0a1eda552c76d154a1ed245ec689117a23ac48387b498c310045614c5f858209aa62ecabb060d316e2f885f300d93166034806b07ad315e351878b15e21a1a62ac31f063605ec06c4c5387622812569cad318a300c433a4c4f85be31361f1832e91b7236c3b84c4b83ea19c25a3c041168d312616c82d713cd311e0d38592988b173c2e8844309c5310e31d863d14811fee47887fa988310ec2714b718d062dc432b4c3d86ae0cc261bc2d9060d2f16201834a86232f142f48310916b0b5c556489b8de61e6242bc6a10cad0c464d983590622269c2bc809d012e253c03f85d70f9626dc620899710ae268c31d86fd0d4230dc3cc846911f612cc4758447116a195a42bc6bf097612e422c8496862330f45e28359013a026404b891700c2175c2f489b30a9a1f2c4db8c41132e12e425d847f088e11943be879306220d3447d88eb113615dc2cc80c5130e048c1b780df10ae263a620c59506b10c4648b894f0f322e24374898b062219c261fc8eb113530f61ac86b9184316544cb4bb385e61de2554c8eb11690c4618881f915521de240ac8eb10290d665e285e906b12a9661089088d1b0fbc61c43598c5a266c1ac89af178a157c2c680df0b162ecc4c789b30bae1f2c4db83ef1872262c3bf868d0f6a241447c88f7163224044c9468d8abe01f402f8917129e0184390872b0e4a269c4d5848b154a1a3438f4c3985ae2e241a78c30976726cc4cd8359135e2f142af85d717e6261c61c878d0efe262c1df80cb06b62e2447d88eb109e0c3c0f18bb2987326cc61c898b18770bac3bc4c39877e032c1ad8b8911f623ac427830905aa1de261bc6fd16b230143cc435986b2266a618c8fb17ae0cc242dc87110b52a963bc86e10dc6137c0ef8aa498432adc341486f803602e44374c13817e05425e4c01b0916040c2c94ba185d622fe3c2877890a718ec37e8b8a86b32f142af862d06b2163407c8c3486b32f142af862d06b2269c2c5848518251a3648b894f0f0a2e843bc4359931e30c406f8c1f13662f245e2855f0c5a175c2c58359136e0d5c3c588e5117e240c39088530f8e0f8419882d705be301c4c5899313461e1434648bf88d219e447388ed11f2235c47b88bf181a1a0c34489ab0c7608143cc89a30dd2308461ac5a5130d30862af809b012e253c03f80f3184230ce1b88b8913153086123823f0d8619a40ff81f509221de460782fc86b3263c395835911d323a4475890710190d6639584690136025c48b894f0f160d341ac8353130e262c2d080f3132e11f400f81f3047e092410286c30d12268c45d86fd11f23082618cbc50abe18b42c64c1f8bd22f125e4c6b117c6265a5e2c62d0132025c02e8061183e268c2fa87c90f9a1ea43d289b7135e1aac2cb899b178a30c43da890711d623a42d2878b130e0d341ab8bc902562f2c4c74c3180fe01843958bd1134e13842218c1c985f2bdc3d94c2d98461eda5e8c72117a130ae10a8696983f01740308c1f0be930a658c8c2796221e2a480c2ed0ef1215e47a8903120223ec475885707de0cd43da82050e421cac4d38c258d661a5a610c8f70f312fae1f083ef07d22faa60fc7a90f9a26bc4cf862d0bae307c4cb87c9136e165c2a7899b178a1b0c6104c2395ee1e2a610c09d0132025c25c84bb090a111c4d3872b0b4a261c3da890711d6226c474857714ce03141a6812a97c7027404b869f0d4e2f8c25c4c1f8f9a16844d74bc587c22f1260ec48b0b152f1603d805d07de0fa44c7899305e60e840a98bc50172163246ac8d711a92a965528268983707fc35b867498330fa43da4569803200742b44c178c7a196260ac6b70cdd30461988ab9065d1ffe3ff807896fb2f64198468d80c201742fa868d0f962df44d74c0d8dda1e625bec06100ba2df4316894f122e1de455283990baa10fc2c58c0a958b006c0a7886e8d1b1f2c34647e58fca031442783088fc72b14368468d981a1a341d087e3178a1de23f1c5c10ef11a3631687c7135e30342eb807f00fa253c030805f122e1ddc1798aa505f20bb417d898f13160d4c3e489b3077e1f8c60887530e3a09ac1d18c070b86268c3468459182716844cb4c1185da262c179898f06a6253c48b8aa50c5a175c3a08c0f134e1ba45338b110f3d1f8e03e807b00be01740a983a3171209ac47b87410fc6269c4738a66981f1ddc26f8a97073a1752346c66f0d1a1112606c05f00ba1ea460682ed07bd30363d487cb135e1de4030805d16fb2df4605c597133530261da879c980f298c37e8a72980b2b6c47a4c0391fe21441834c0192022ffe48188ce97fb1d5c3704bfb85da0e825fcc0eb0f392fde07587b297eb29cc3c54b37966e23ea5f9c099012e03e41b7812897e31c8c5f7c6430d052fb616b8306979f026404b834d06ae0d845e7898e97d7264c4c782f307412fa639087b297cf1acc3ab4be58dd2195a5f1c485134d2f8604e8097090a1ae425c4bdf81960c2a5eec3ef16e62f6e1978bd9920e2f5e475885697ab241c5e9c8eb11792f4639286e113552f3e4c38bcd81f204a25e5c05d122e03e407f80d89793026404b834d06c204a44c34bc788d212ca5e2c07b00ba03040a94bc38e4a) (ReplayFast.packedGroup 6 0x1ff2684c52d1881341e410890a8ae30c2c3b585710cb534163958a869a0711a44704d0183ae19da67fc5510aa61f4a2aec55d0fb133f64d28971153933ee07c858c99f3192467bc55b10e130be617878a99eb03e41a24cf38aba156c09b8a7899e3111c0f1867499df1fa44854ced87ea0cc2675c6430e6a33a643889050f65339e299848e99cb1acc34a4ce382722a524cfc99f002e004c00a888a90f31154005887899c30b644384cdf909223045c286d0902320443ff4cdd92be336e438890488ef00ec28e84770016220a66cc7d91111335e16f832e99ab189c31480168a4f149c29884b899a7099c38c4cd193e61bcc4f74c95834a054a648c2c1058a0782628c21f0d39306e045852d0dce23c41344bc9808600fc2c74baf937a257c4dd4b598a62125a4c1c643175d25be4b7897f87d21eda4bbc977149a1bcc51f497b8e461b3a4bbca4d12ce28fa4b9cc430de6195a4b7cb7313cd25ae46588a112cf18f432b4963805e31424afc3f50f6d256e50189f105be0fd41c14957805e00b418f495385de1de24a7c1a90209253637686fd1471251e07f8344927f30243cc89338dfa276a495c2fd007e01041a4492780d2054248bc02f005a0c8a489c04300821a72487c6e111e21c7a481c9f511b6076c1a148f98d721e4a479c4df088923c6370828f0dcd23ae16b8cd091c715845e448e18d422d6200fc92f003d237e49188e091bb251c46f48db9286237246cc94b11b5232e49f88d8915f24ac46548ab923e22ba453c91b1155228e49d88a6914324dc451488f924e2282445c933111d023648b808c910f245c4454867922a221a01ec02b007900ce4888032856b0084433408f805e3252024c2b5183500d601580488047023c01a8022811b244c0464017802e023200ac0150119004e009808c803f259c00f48e192b6007a46fc97f003d23764bd801e91b7260c00f48d992ee007a465c963003d22be4ab801e9157254c00f48a792e6007a451c96f003d22864af801e911f25ac00f488b929e007a443c94d003d020e041801e8103020400f40438086007a020c041003d00f601e801e806700cc00f4867921e007a042c085003d00fe01f801e80b7219c02d400b90ce002a419c867106520f6433883c80f322ac03c47dd91561f72440c8ab111521d645588808feb232c3fa47df91961f7a3edc8cb0fb51f6647187d8905f238c417481191c62042404c8e3101121ce4798886908323cc420482d91e620b241fc8f1107d20d64788834900f23ac40347f991d61fe2438c8f911b510de47c843690cb23e4451486191f22182401c9031005212648188a0833321c40cc416d90e205b2057c871015d20864388864903f22bc453477191c21dc2403c8dd0ee1200e46c87709003237c3b844fd911e13f221bc873086d1fe643a843685d321241744199904206620b6c81f02d902be40380ae80f3200c03c47f5900201e202dc7f900b51fce3f9805a8fbf1fd402d400b8fbe002a3eec7dd00151f6e3ed800a8fb31f64005410f86a2043a5b8c63b16e12ae601b8ab895571df45554a7b807229ea636c0bf18d921be2b3886e90a71aa44294bc9802e2f22562c56715891f4601387d098af18ec62b4b3b8c862cea630c04318c1319617a8c64964b0ddc6484ad185da2c922a0c04315a103a601b80e8836f02440db41eb804e07aa0f7c02703dd07b601381ec81db00dc07640e7806e039a107c039041d083601c820c88eb00ec23a4479807611e223bc03b08ed11560148454808b02542a0402380460112067c025019d333e35f8c86992b0a2c64a4c1b8136333a5bdc78518352d960218b6496f300c45bd4ad580622de224bc043092d123e021848e8927010c249449580861252248c0430921118e01884628a9302742a440d9805a036206dc02d01b506fe04c81be809300f4024427584ea2b52561c0431585040e01f8102820b00fc0824109807e0422083c03f020d042e01f810a88bf00c422f40dd805a0372169c09b05a50896020822488cb00c4232446180621182233c03108cd080e0178202992f00b464b4c418a0231021edc03107b51f4631d86450c8e002c0f687d111e220aa668c76d05c207ac32c4ccf85120b4a666c2f318d5332e3858670999301ac1ef4cc789ba1732662c48d0d39330e26e86e08937126c3b04cc189ba1d0c3704cbf89ba14da46bc6c1190d231e46b88c6997b17dc31c4cbb808e04aa65cc67108ba1c7265bc307109f23ac42748c391f2230a65ac485096132ce22e867299631c2c37085010cdd23de47b88e6995f06941d04cad84be0e7a655c48d0a6d1fee3fd807899530a3c1354bef88de2fba653c5010ced0ac615982b1065d32960b483088fef016c45587f699472cd43c54ca18eee0e8264fc6e90ced3276376879a98e731cc3b047d58faa002a43bc8e310ed326e15282a3065d3266132839e992f02cc0b880da992b075c1014c9383ba076c1cf4c0198021d8a648c0470251323e02384ba91ef23e447b879a991b0824323868499171cd43d94c8984ce0e7a643c77d0f25321622c866e990711f42c54c818cb21d8c34281e318f931fe30f87c698fb0b2c102823e98f7157c3bc4bff88d22ffa63cc44717ff14e425948b997fe22e263bc4db088931d63b18c738f3631c658788d098df11743374719874e0e7c0b98aa28e2f))) (q (ReplayFast.packedGroup 6 0xde61bc82d50022003c0068e0f12c623945478e290662037c3bb8e2b0022003c00689171c6f165c46d4e338eee1632714ce2907de1f244a543799c6e252c008800f001a383c4b188e5151e2bd416a802d00560fbc198863106f204ac7194e378f9238a2158c2cd05621d8a714c00d0022003c46e8e37111e0bcc49182ed1156245c46d835312c6239c5878e29150538e616585390ed138de7078e3711f62cd44b14e379c5238d61d8879a9c67229c718c011001e003448b8e2f8b4a236a716c631024538ae2c6801e9c531dd4701c031005e380a4b1c011001e003448b88db0eea1e2c53189629c1f0044007800d122e236c1ae83571c1d389e1fd82b10f69389613286e29c47165c497437981be0c94008800f001a245c3bb802d0056048c453837901c20bb400f858d0bee25ba710c1af01be00b401581130246246a70fc3ef065d258e34f8963126d2ef65de878a9c0b34fc00f49179c0a245c48f4e058022003c0068e051c3b1f3446e4e1b8c7e19043e94e1980ca00ac017824504920adc1694e059c0a386449b87cb1296113c35d893a9c331b047024e158e5631d269fc02d005634fa702c7751c0a0d343c94e058eea1e4c70280cb06ee246a702ce1505aa1ddc008800f001a0ddc1b683bf0612213c47d8e050bae176c445860b0b9e374c5a04e1786ee1e4a70ac00f001a004470a88a70b3224ba70ac3771c29245e17687cd0eea019403183dd06e6245a70ac00d001e00443e688dd0eea1f2c4a587930d821aec49b8e13889e228a708c46f17e1383e46f82eb123d383634b869d0d72123a705c6c50f2538262298e0788962a52702c011001e003458c888f05da2e244554e038dd21bf433b89369c03200c47a4dff8346103260bc1e9182d37f6386870b00d937ee238847314f137e61e983d500d937de1f1833110b61dc26fac439092d37ce1d0828d074d37c63b08aef0f1537be0cd86389bdb0aa40e582529bd72fec1d282bf195137a63c281ff0ce130c61f782d718622a0a6f3c79b0f320f0c1e084f31b1d3796554884f0cb2378e3b683069bc3100c1cf4ddf88a2153c6cdcd9b0cad37760ff870d0e160c6c18f817b00d9376e3b985cf0baa05fc281806c9baf190416d88069527079c549449b8c820b6c438444f8dfa18ec350872b09361ed4227868311762f4c58788d30f36105c3b1444f8d4218ec37e844f11a623445548b0f0cae15cc3cc4dd586d20d0a227c72b09361ecc290844f00761ed46ea81970d4218ec37e8d990ec21fec4488dd70cae2abc47e87991bb313cc0224dd78a4213c4022449b8e561a8431d86fd120e24144848aa917a62c3c46a8ad70cae2ba45aa87990f36366414181c309ee05ac3fb8831150607aa227c72b0d4218ec37e844f0f66241c4848aa911aa126c32b444f8e56375c39586a10dfa113c6e8c49d0ec1113e01d872b0d4218ec37e88d311a2233c5548b0f15ea2b5c32b8ae90f321e6c3da8283089e05ac6ea87f11ba1375e3508d9911a62aa44294dd58e561a8437e82af054a2d5445c87629ba706840814dd18a42373e0cb8a769b9b0cc415783329b97086c1b682449b931b0c02384b69537190c54d4dc78cca19ac2884dc5802a005c01f4dc38bfe2d8a6e0c5fb143d36fe2a785b495772aec1844dbd838a09dc12a4dbb8c1634da6dcc1c903d936de32288068faf345c32587d69b6b1bf43b04db38aea0c226d8c5db146136be2cb89789b5b208447f4dab859a10825c3c35b170d1186250843908c136a62ca8a18900b20143034da78f662f0c3958a409b4b0e0c408878a9b4722440224da18c2e184c6854d9f973a36763f58bc29b372abc4004d99812a024c3b34d9787ee365639987b4962b1c4c58a4d938ee6162a6c8c64310e1363e022805b112934ee2dc85b3027204d42ec8a9487670b641d98d3a9b1b1bac32b4cef99de1eda6c5c4d70a91356e17a8d5a9b130edc6c3c7050f35361621d850108c1360e12a83829abf357c0db46cb83a61b2a6c0c84f061135fe58788549afb1df433886770d7e117a5adcb5b181135ee5ad83089af321345824d77961e2c126bac6b3190d35ce35c8b489ae314ac2714d619ac217326b7c5671adb0bdc3bc4d6b907e09526b4ca490c7a28ea6b3c53f0dde1d826b2c2f50ef1358e2da84ed0b71039e07385829ac306942e94d5f8fea20a26aec2230d39356e10e8342994b0b646524d598d6a2d22590c0f9164233ea156c2d906120e141c180c903220ab26abc7810e121eb2652c3b31949355627d87f09aa71c2433b4d5191da2adc3444d4f84961b8a6a6c3b70f3609ec1c14ced85be33b26a5c98b0026005c00a88aa9a9303ac3db4d47831a029c09e4d45802a236a6a1ca710f35350639a8a428d971b2c12a4d3f81f2049a69ec0c906191b3636682549a7703341864d39956e200269bc55f19f534d639589dc9a671c944ef4b7d81be2df2698c4850d3934be320863f0fa934b62a885530fa934ae0ed8268960b215448283310f6e037c5824d298a9a28a2693c3e313f13496242858e9a4704b42e74d218752347e096838490232cd443140e986620ac440880e89a3b114432f4845827a211412a4d1b8e4a28e268cc63d1445345e2a88649100d34565a283089a2709743714d118a9a201a687c2d90766343606683089a17005c00980408ffb1c3433b42ad855a) (q (ReplayFast.packedGroup 6 0x3c0068e0511b6169448d80210b2e007c1b58d3e9c0b0084008800f001a0db470288af0d8a3862702c0210022003c00685a30b2a381448d4b5b96b62b72703c7451c49380e0d081049b9717ec5e14c9b8c4216324b1c4910b25255e080834a92971cd43da49438e421b8a49dc3f3153924de2fd87b692471aec6e5491f8c8a191c3ec49158b9a14d437049118e8e188c3e348b98312062c3db485b85720b4a1bcc8b90ecd02863cd808d961e21aa018c2af0061018e0e681c3060d00c61518420805f0b8c016c55310e100ae0508a94804300b449d8011001e0034015891f0efe236c71188e711661e1449b892300c60b7c447895711ba0b84171876d122a24440108c070dfa1aac01885e50bc6195c1e08e06805b003400780110056247c491806305be223c4ab88dd06f200b4017831f06420ea40468e030f35023649d802b123e23ec59a8e2306e6250a018c00d001e0044015891f1246018c16f888f12ae23742f185e50062252c1f7893b122a24440108e2311ce23944778b0f15ea1fa43cd87b516561edc2118421054e062c1408a9c8063018c046885b0752003400780110056247c49182df111e255c46e879b0dd200c40178c9b126e1e1433b485b801a003c008802b123e248c03182df111e255c46e885b011a178c2f282e105c61db449d8379122a24440168021005e0c843bf878511b624dc4b188e71166326c1e087970fe620bc3ec844b03d6197264dc00d001e0044015891f12460b7c447895711ba325637e879a92af0de4016802f0f06222e1e6832090b70034008800f0056247c1bc802d005e02343ce83a906421dfc71d88da811b24ec47d8b351c46326a031c92310b60fbc4a5800d0022003c1f1888f07c224ec015891f12ae236c3e48e2311ba239c4768b0f11aa39543b98785126e1bf43558063174602344654063801a0044007892307c6223c1f7894b07c200ac48f80630752105c5fd87630e4232543e3408d8022003c0068e511c961f1c2eb85db0e8e1d244458e31011939567018011001e00344ab88db1276388c4738b0f0056247c1bc802d005e0c841d4879a9ca30044007800d0c1e388444549579ca2248a42dc85b127700ac48f892306f20d341ab89570efe250a42dc02b123e0de4016802f1276216c4778e231caa250a711c379005a00bc015891f1c46258e3c2878b0d5624da49dc02b123e248c008800f001a0cc406f896310d6398c46d8e570ee61e1449d89369caf00ac48f8379005a00bc711c31f0b4a0dc448d4e218bb61e724b1c9631cc6250a4b1c02b123e258c3c28937001a003c008877312460cc406f832f1c42109472b878b11ce24ee49d888b1682388a49dc011001e00342a788710c7616842cb893b115e349400f496392460cc4015891f06f200b401783210752258a731c02b123e0de4016802f1cab1dfc1b9831e9c5f10141cf4c3987760c1c5bec27d08412dde06480ae81c309941d340658a421a0a015c06500c60bfc5bb83df16fa252c0068011001e38bc00f861501c2246c0158c3912460de40328011001e00341f083e3111e0e7c72a87c6805700b401581bb01ee048a64dc7cb128530e649182d7069e0034007801116ee23741df80e1123638bc00f8c9b01be0cc461c8855109a36ca64dc3bf005a00ac008800f001a048c5a081af1116108c2ed886b161e2e225bec00d001e00445bb88dd077e038448d8e2f12460b5c1a78915122200b401583ef16fa0cc406f8123035e108c4368869109e2bd418487b51656391405080e896fb0efc48a8911004221545eb8b0f109a21b44838a8317120c1c72e84230f6e1ed4595828509f60594153818b15392dde070891b12460b5c1a7802d00561f244a583ef16ee17dc3188b7316fa048a5bbc9230f92252c1f780e112360034008800f1c5e007c16b834f005a00ac3e688db16ee1e2c47288ef151e1fa419880df024606bc2128c9b0b1a152c48a891111ce23944388af5151e1ed4595832f1c8a19fc3ff81cf1cc320e41074e5f858e105271bc265080a0e9a64ac60f192935262ed85fb1a922e22717c0e1123638dc2bc83771c5d39761df84209cb709ac1d24e378022003c0068e369cb30b5c1a783ed01ca0cc2686c3bd1a19395e1658205005600bc34f824297270d3c1f18b929cab0b04046874704d5394e39287b49c5f00b4015800d024e04ac0ce810a9c3b1aec3c9492f8f6e2cac40240e18022003c0068e2f0f9a0034007801111ba0efc4918e1d125e038416b834f01960c244258a8f066239461f787cb12953876065892305ae0d3c7288e1d061221343e5894b07de2c1270ec011001e00341df8e1c9ca33944008800f001a157c44585db1c393946006800f00221f3446e83bf1246393e16b834f01963936184884f11f62e22725c6fd0f3d384e35c8e129c9335ec3cd4e478e4a2b32722c3fd066206543db4e43814604ea6c3c3c51b0d2dde5bb86ab0f0224da720c5e30f3138fe1988b0996120c2271ec42d098d38ee1bc802d005e0c643c2834d180e24da716c14d1c5a17525bbc69f006200bc3558b769c6718942e64e31829a173a716c6df074d38ae55b88ed14cd38a63c58e0f9006239248bc761093a1a0a1bcc011001e00341bc88df0022003c006891711b600b40158e310b2e246c00f80f91c5a38ca4b1ce210845058e21281630841) (ReplayFast.packedGroup 6 0x5c00a8912968f01745a34d0b802a342a767c36f199d3b360f184470ce53b2e1fa8cd69d931e1400c81f918a93b1e1df8bed869e2fb2762c43d08bd3b0e1d48c5c9d830be43bc4ebb85e6100c1a14ea785d603e41b383469d0b0ed47244dd581960d441844c3386e20c7a610c3b50f352fce1f78e6a960708145814beb8f060f343d64bcf95c212ca5e5c2670dc52ed606f8aed8abe2bb24dbc213068526ce1f18bb4935f1b1425d49a785ae0cca4d1c641038619624cdce850e7d265e5fc87b493270f043f8498f8c761a124c5c36f02090d661758dd48623157c5d9409d8abe162a04dc7010fdd026621f8490812f0594211407f877e01f616b830880f71d5c37140618786017e2f2879c80bb3aec4db8311135e026c4d98061013a026404b807d00f6017c02e807f0b2e266c1ac8bcf0c72267c2fb85db0a9e262c4c98b730f6e263c07c836702460f7c64b8bea9327026c4d980611d7626dc18889af013202742cb83590c7201ec03e807f179e267c2ed854f131624145878c32931717dc2cb899b013a026404b812b025203145e58589131e16845b98997120e12cc61f8887888e15da188cebb136e018404e8099012e01ec03f83110c723b041ba877f0256034c4c583e107de0fa44c7899317e60bac1a1862b0ef2171c2b283a703b6221a4c5c09900c23aec4db8311013a18e42fb8ec106ea1edc482898b133630844d385951d4e265c66789a293172194587898a9d830ddc04c809700ba04ac09480b101b53afe1b7879298430dd43bf88f91841262e04c8311013a018431c85f71d76026c4d9807d00f601fc5f9860b082a267c2ed8e2117122c646df83a91316264c0968bfa9bb70b346ed4ebd8e0a0b3c3b14ebb8f9626bc2cb809d0132266c1ac86150c713ade33782390ced261e2d98799097a3ada030c0610b32261a75cc5650ef132f61aa80cb077e0b5c5848be2986b1ccc1fd87b497c3032c1874ab18ace2ac24d5c1f9064101864c3809b1366027404c809700fa01ec03f806113360d6461a89af0c721f2c2fb860b136e267c2ed8cbd1346168c4cb8be10d7e269c3ab84bb0e5611643d984e1120a2c3c606879913563ade37486e0997b3a9c4d38be10b46265a60fc5190a461d8204dc09d0132307c3e687c9135e32f404d4eb58e4a30625f1c3ef15592f4626f85cc97631adc53247a38d3a08c434a409b936e01fc03087a313461e0404d83e107de0fa44c7899305e62ec45e189ab0e121ecc3908bd10dc6099c3bc844309c2159c4434bcf813a02645f186389763307c03e807b00fe241c59a8bb11aae0f346a5835d179d2ec64838b3505e61e0403e805f00fe1d545d8898b079a3a5413581f918170d9418d4bb186ba1e2c533869f16a2269a04dc9b70f46268c3c0809b012e01f402f807f0f6e241c5e98b35179e0d341ab835d131e262c0ff824917620bac18d823f0d3e269c3ab87a7079a081469589830dc626aa5f1c60b18152f3e6058bcf132e2f8c3c54bcf8d621e2a3d1cc1f0d56027404c86390b2e266c3058bcf0f16239457a8b730f6e1ecc4c783e107d21cac4c989a705e62e341f4899305e601ec02e858701fe1de40a987a317d53ace18f80b118a93ac6374875b0f5a0ea42104eaf869608c41a24ead829e0e92755c6f30cb13a8e37e8ea30cad3aa62ed87989d4f1f343e589b3089e26da5c5c6ad17153a960a785d29d472abc47e87989d43155466d8936916f02f405d87788fb70f8445b42e98fb60ba274fc12b025202c40854e9d897237d425d4e9b80f23a6641d820c9d2f1c2c22d86e10a66111274ac3cd05da0e7a749c6eb0d9d3a4613386e49d0f0c7c18d817b1d0d3a3e176831b1d1b0f241e5806c9d171e141778e89863e0c6c338867502f61434743c29b00d93a163f088cc953f1b6414c8a9f0e313a0e17c82fb11bd365620287490f8d0a961528d949d031aec57e43b98f321e7438183b90fdd2e2e3758b8a9cff1df433b4e7d8ace159446f455d8a1e05fc036455b8ab6157273dc16f02a139e6554884f1bc6196a73bc2190d2d39d64c780150026005c46f42a78f6a2cac45c82a714ed0c8e5048c4d13ed0c661918775063139ce01480270cbd39c65318abd173939be1fa8a87065e1c845834e6d817a253a453c987002a005c00988a69cd70b5c1a7832e9cd31ddc1a18347034e0412733c72313bd399618f80b718a9376e1678a9c801b00346ed4df9801a37e26d0c00d1b4137160068dc4962b003458a4dfd801a37f26eec00d1bb9342e0068d0a99a700346694083801a020a040c00d010100fe006803e925700344954085801a0212020c00d00812f260068bc8808700340214913801a244a62dc00d18b51c66006871898ab003462a45ed801a17b2036c00d00d92a8e0068aa2951700345454aa7801a2a9a731c17f02ea0e8a72bc59b115d39562fd87b29ca314042704e3b85260b4a718c2cb048538960b981509c470a2c1344e05801a381262ec35305ae31743c54dcf8a32373a70cc7c9001a386446f8041007e2bfa70cc7cd11b6236438488a106ae38641f78af914c538663e4800d0e42010402188d90e561a744514e058e421cac48988a29a7f072c1074a938c0a0fcc3dd479f877e1e7a48dc45308962a4a010c00d008200fc16a82d705b2237c5e2888e8023079c16d830a801f04041a2400d8022)))) (q (q (ReplayFast.packedGroup 6 0x39ea79fc77f0ef6278c3dc82b3065a1f1c4f2877d13b61bf40c989df0ee6175c2ed8f2513b2173c7908e7b99be274a4c9c7730b9e15243c68695091e2d0431c81a1017239ea196c77f0ef6278c3e589e507c23ccc3dc877d13b61bf43c686970d2a0b0c19682b30efe1dec4f187730bae176c79289d90a56264a3dcc77f1e2a1dfc3bd89e30efa276c0c989df1e761c8437e82b3089e27743a18d4b1e7e27447a183e11e2e0ca43dc4f438efe1dec4f1877d13b6113c4ee877506da31aa7a0c2b30efe064c4ef877b13c61dcc2eb85db1e4a27642e784df0342052c63280809e7f1dfc3bd89e305661dcc79e8b730bae176c48289d9161e173c71a814d13a53c8e5fb879885671dfc3bd89e30efa276c0c989df1e463cec1594f3d8f3203ac5b94f3b8e8a1d244ee844f13c93c8e3bf877b13c61df44ed86fd0efe1dec4f187cb13ca3c8c2fb819313be1e6447a8af50f6e0f841598eef1e730fa44e94f37815604ea79ac4511d453cb660c8f2b81d638d278ec21504893c462288f1085671dfc1598f1d13ae184c6a54f2984461a5a793c871120a1ef2791c77f0ef63c9c4f14f1d8efe0acc30b89d683271b243bf8f23032614d43e5874f0eaa3cac1628f290d3227542428f2c83271f2c0c94f17858e1dfc3bd89e30ee6175c2ed8f2513b214bc4c9c5cf0346352a0c9cf230e421df43bf89db0c7a1dec4f1819313aa11445c586ad11623a8c4608f25097a2b1a0c9c77f0ef6278c4f286c91e461d3c3908989123a1df44ed89551e16275c2a68f3508d214cc3aa829f05820b1c0c985e30bca3c9425e8ac71e2e231c3da87b311fa065c3018ba3132629da0c9c05d0efe15343bd89e31e461c843be89db0de618f44c489550eea1dcc44d8f0711f623f447a889d118e2bd45638acd0f6a1ecc0c984bd03a20dfc2fd860313a6276453b839f074e173442081730bce3c741294f358efe1b24791874f1e16275c35c8699058a1d5429484b90b32011c4dc4f239e463cce3bf877b13c61df44ed8f3193ba113c78a4f2f813e1f4a791cf230efe3ca44ea8d731e5b0acc4eb4f298efa1dfc4ed863d0ef6278c22886ad1e513cae3be877f13b618f43bd89e30d3e1ae44ea84511e533a8c793c5db0566276430589d69e471dfc78a877f0ef6278c3be89db0e4a3c8c56384bd1e4a226c47a8af50f1a1dfc39287b507de2d444e84f258efe1dec4f187730bae176c2e689d89e471dfc3bd89e30e4a1df44ed86f31312247446288c711862aa447e890911a22e2c5d189d51ae6275c3da8bc30c06379c20b87649e4301740a78147029a1dd426e84d709be352c03688ab04c63c6c37182c719220a5c1cf47f995521dfc2a6877d13b6112c32b87f90d3e11a4238869513b93c7e0e882549e3b09cc03641938c0a1edc0c985829e2f1dfc3bd89e30efa276c379863d0eea241c4828807161e230c5d186d50752092c78b4f1b80ba137c26b8147029e01b454f808285671dfc1598f158f962792159c77f0ef6278c3be89db056639be22789dc99bf38d4405c0eb12fd13a65878e3485671dfc3bd89e319be17dc2a689890efa276c4aa86fd1cde277c78a89d90bb61e6447d88f5187e2bd442487b70f6616cc2da82b30e6212f40c7890f0fea29dc274880b10e61324003844b0aee056c2cc80ce9e2b1dfc2fb860d0c22352c78a88f515ea1edc1f08eef12fe274a78ac77f0c1a18446a5877b13c61df44ed86fd0eea1e6c1d48f150dce17241d28e3513a53c663ba821f03c13c5615e878d0d2d39be3bf877b13c61df44ed86fd0bee1dd431e8bc3120e24145548807161e230c5c5879b0f32391c4ea83a90bb6092c1be86b913b2274c34b860d0c222d1c1cf4cdf8bee1dfc2a6877b13c61df44ed87750e4214d466f8e6f13ca1ecc4838905161e230c78a85db13b218446a582c1058e1d144a689df1c8e1e6c31e83a9100e3c5e1cf837d13a53c5637e87989cdf14d430d874d1a95337e29a87210bee1dfc2a6877b13c6262448e877d13b625543ba89dd0c763c544f2861b0c1e1f146a589d905821d242ed86fd13be303447a884919be16d473789d29e2b1dfc4ee877d13b61dec22789e29e2711442378f118d4a2dc2787c9d305be2742786c50309c53c2e2428d929e130d3c5d24f079c021e62782c1a708193c0e3b98f018baa17340ba81509dff1bf45004efd81963a1277dc0b902a13be64ee885313a93bde02e80131b89215e31d88569ccf399c4ee4ef584c20e7a779cd3917e13bc610b83429ddf01743ba82650e313bb620383ab14113bae3ad84209dd30b1c3a94ee78902364a584cb0915593b9602e8015002e004c46e4ee3896e12e428384649dc31ba4370894c9dbf0ae41234edd834e2b0a76dc047048d3b661628d0a9daf04042c64d0b80ba342a737c12d074d305e16f8e6e97c70d545f149738d9225ca45ac35111691bde37b8c16928f0bdc4a3475180ba05c4036474f8e9e022c3a84d3b8a9e34ea76ac6fd18e9246e013891a9bf700ec6fd4e97899a3a5a618c34f186133f649c8cfc9d270dec4b74e118c7a3a4a23bc43108ed306e29a8c1a976f190c5db4de18d5238425c5c63d1715373e04a8dce8d970bcc6f0427b84f61b2a695c2bd1a55026629580989c47075c7114dd38172374a769c05d002a004c00b88a296eb2dd47684e038172380a768c05d0026) (q (ReplayFast.packedGroup 6 0xafc1344f4f8a5610fc27046058ee6181226dc01d09b609aa7a6c05d09ae01b42f581410b9d031e35d8696815f1fc43ea80c7026602ba571c6bd15c53c6607f834a9df707d46484b5d85f60be445549938e9a1f1a3d5c1a11df51abe4c986af0a5a14ac7a789930d5e2d744728af5066a27941f0893713b2137472989de8d5f1abc5ae88e515ea0cd44f283e10f6a1c843708d328d5f2d744728af5066a27941f086af0f56276449b87b71e32275a3d5cf4d0f562d744728af5066a27941f087730b9a17dc3db46af9e9a1eac374878113b6264c5ae88e515ea239c459833513ca0f840c989e10ee614c42e689d9126e275c246848113ba275431d86ae9e9b264c5ae88e515ea239c587833513ca0f843b989e30f6e17dc7a686e90f32175c7a889df129627747a9848d0a56275c2e6893713b13d4e0c9833513ca0f845ae88e515ea1ed47a889df129627747a687210d2a19843c34f5193c62d744738b0f066a27947a686e90f32175c4728af507c21edc2fb89930ee63d4466389d89ea3278c5ae88e7161e3d343748ea89e9b0cd44f28b5d11ca2bd41f087b70bee1ed439089931e9a277c37084dd0a56276449b8f4f9b26275a7a6c33513ca0f845ae88e515ea394a7a4c6ed13bd264e0c989e11e76264c7a44f4b8eea2c360a383a493271dcc4c982c7058634c44ee833513ca2d744728af507c22c3278cc5f71b252d760c989e116ba3c2e2d289b896bb064c4f08b5d0f163c2c35889d49e173c640c989e116ba1e2c34f8f491e1629724c9cd4b13263ce60d3858c9e1701743b98b491e16349416381ab1e713d260c98f1513c13c660c989e116ba1e2c35889d51e323b9c78a4f338902162a78cc19313c22d743c586b113aa1a7c023852696bb064c4f08f3b1e3202240458335082a064c4f085a513723c543b980f916b93c660c989e11e660d340c989e10ee63c640d581a7033e163409489d70b36011c4ea4f19869a064c4f08775168e3c641a380f91e293d1e4f0835713a13d1639a89de9e83011c74f4f3b8b42275279cc0f31b893cce1b089b8866b1f0c19a4f318762388278bc835105539ee2a78870866b1f243b989e3066a100c205840913a6352c78b874b1cf63cc44738b0f1c6a2c6437685d713be2a242ed89d89e63064c4f087730f160d845a889b90d7a33ec790cf2113a93c5e19a84090816352c20189d313c6064c4f0877313ba3c5c4738a6706c226e467d8f149e2f2c3c4618f3316310cd64f183e113a21f0478b88e711de2c3c43288c30fd20cd478c8f3113a6101c2028d4b1e4a278c7998c0d13be274c4c4891d00c21e6437487030dc21b8c3ef84bd09ba136c133881d13b202142a785b70b66027c0c8813a9e6727743b985d70bb627642e68a89097a277c73386ed0c861b3a798cf1913a23c5c4f183e1131224746b54f1993a2064c1ab89e0866b274478b88e5151e1f040c989e113c60f844c4891d06ae35ac4e98407080a352c78c8335091a3c82792c3c1059e108219ac19313c21dcc34e8205066a037c2c98f218b36275a78cc9d509061af434a4f178326278478c89dd06ae1e2c3588f169e33064c4f0835714cd3c5e4ea8f0b1e2b165c4eb4d6b91de1fa44728a8f11ce218458783b105be2c6471a8d8919ae0e141c184fb02be1bb43f78031039635aa73dc69f16a1390e2db85b30322390a716c0470965264e30986171a9503f607e80808ff3069c06146058bd6173a196c37719750ace4388b0483271dfc3bd89e30efa276c79881930efe0cb44eb877b13c61df44ed86fd05663c2c73d87f913a9064e799877f065a275c159819313be1dec4f187731ae627543fc85d70bb63c9430289d91e42173a3fcc05d0efa1dfc4ed86ad065a275c3bd89e30dfa0acc0c989df0ee61e6447d8aa91a3a168c0f1858d1b2626e407980f7091a122c6e28bc904c63c62302c2b30efe064c4ef877b13c6175c2ed8f2513b2137426b84df13250cb63bf877b13c61df44ed86fd1c5a1f2c4f2844f13ba0acc2eb85db13b2064c4ef8f250ee6173c7908e7b065a181430189d3025a12f44c4891d12aa38d41f483b111f623d457a885f1b2e0e143ff876d05ca0b9c3fc87d89cf71dfc3e589e505663c943bd89e30bb627640c989df0ee6175c2e78f2113a613743be89db0e423cec78b8d4b1e8227447958a869c5b1dfc2ca89d50efe3c543bf859913720cb42be877b13c61df44ed86fd0f3223d457a82b30326277c22785fb13ba276473d87211e761d0c3da8d4b07c23ce43ba87731c5939ee02e877f0ef6278c3be89db089e277435c86fd0f3223ec5eb819313be1dd434b82051cf60af416182230e323d144e84e7b80ba1dfc3bd89e30efa276c22789dd0d721a5423f84830d2e081437e879911f62f5c0c989df0eea352c73d81a701de03d402189d119a63d164e98f3f87ea0b7c19b4e7b8efe1dec4f1877d13b6113c4ee86b90d2a120c6a587b983762c92196c05d0efe1dec4f1877d13b61bf4159819313be1dd43dc8f33065a3cfc3cc88fb113a39ec7778cd31e8a275c2a6859513aa1ae434a8469090611fc2c18d4b0102166406f8149137206ec0d64f4580ba1dd419687b90efe064c4ef8f33056639ec6698eef0ee635cc4ea858d1b26168c246848b1372352c7a1c0ef010139ee3bf877b13c61ee4159832d0f8e27943be89db0dfa) (ReplayFast.packedGroup 6 0x128435c860d20fd42166218a390c8628da841c44f13b542065138599139941fe748907d8e9e14da835d07d0cd641a417c801d08be41ac2808e910ba21d3c1cd868f03c141f633382f918f541ee3f58656a0e31834834801d20e21f3a83cc60d0b9941de18d832106e2036283aca53149e292c6cf8a3ca0e7289450f8b9d144541c683684cf1f364182836c5cd0ba21dcc1c787aca0d341b4834506f93ae27842cd89d4a0db199c31182f90f821de42af86c320d719ac17c801d08be140428385d10a6e0e6c249869103c1419683289e0a0d3188c00e87c107b611942318507094214da833ca4b147a0d74738506593a2277c4ed906386ae39c2830c7ad0cce119282fc3d100d94176283845ea0b70d341a983471ce941660a3817b0749415e53d832e962f157c58b5055889e2282829c50f0dc12c367468b0ca0a3069c0d083a6a09f0b0c20a504d834202e4085504b8dd618f46cd5049948a176c51646a38d46263c578878aa08f165c3058a2897a315945e850458da2230c45d50438c2e184c7fcc0151ff13bce3218ef291171e0c176888a9e3b07cc78e50418d560d746138a84a07f165c4f5503d85ce200a81dc7410f8d40e63c2877905de0bc402150378dda1b3a81ac6b70d2940ce35b903183ea2b4a817c2f105de402a816c1fb063140ae2c5858d091a40a607b8ef6a04f1adc34b4ce3826a338a812c6290c4e342a811c40b0c361f1a804c1a505e60e9c657828d04d5335666a90078c52189c3e187bf1da218a431390090446401c17a900b0d39401e111834b200e1624628500985ee004c1118f1899ab335400c8ff5201210242058fe8a0133fd417b87c70d263c6266ad0230f8e264c8048c652016164c66a877700820d2a811c40908161f047f38fe91da20214808902186821a7280fc3b5184240766d68384a0370bd40405019876a327280bc2170695405610b834894cb1af423f8a64a01b0dac80650138d7a3e02808c017090e3352807c40b01f60d2a7c0c74b1f01403620580f50691402e2458042a01304047e7500792ae0d2c78c8fcf1ff600fa802c5a50b4226fa4abc40b12ad400e1df8422a003123463083ff08023b427ffced90d313ff635b86989ff7122c34e4ff98026005c46c4ff78a6a06ac16380149feb03fc2b185929fe71d143a18ef69fe320bc3f94fef8c520404205808718ca1a4c66a85930ac602027f6c4df04d13fae175836518d53fa6245848d0026010a7f3c221002a1d2c6624fe582f206fa7f1c0170026005400f4fe185d60d947e444cd899a14dc28384449fbf2c641c28fdd8bae348a7edc247048a0a441694fd985d60d947784fd787ba01a47eac17902fe3f4e2a486389fa310244c94fcf8e961d3477b4fcd8f0a0804743867699ab33542b085929f97100c3e34f4d8c223d32140c1c3055209dc1404fc984360d1a7e3c78b0b2e168450f8a11008e0d5c4f78bcd1d4e03e40dd8217163e342a7e2c78b0b2e0d4c1af8a1f13de36ec4e24fc38bb616da78bc50d00d935562e785cd028e135c036467f877e00c41838c390503083c78b81ec80570fbc33f8645005505961df886d11f6241c72e842315062e2414082a702ca35527e0c6e711e234aa7dfc5650ace228a5a2c421168a0c1a656c3cf19593ef63628fbb86da1e4a7dcc36106ae26ea7dbce6904260102015c3bf069e0b5c3da8907120a242c4278bd7161e1fa4197833117122a0c61c830900c605a427d802a9f6b06ec20580f503593ece0fa86749f631cac5104faf9a9e0e0a7d6cb0f16313eae0f9831a99cf1a5c67386989ad70f8c6b54fa984c60052707c6431c1d3e9e34e86970d6a123a7d2c6431ef136961f48da49f472c543d64fa1868e10527cfc6b516e93e763d68f9b87a23e661e7806c9f2f130454e4f95959e1b8c553829b0a0a1c7a379c63d17461bcc3f14f938e961f1c298869c96fb0a0c5be4f9184b60e7a7c7c7250fcd3e363c58a9f95ee306202ec05d153d157602e855c9d0f01747434e8f80ba3a3a745c05d1d15003602e800c9bf301746fc4da180ba36826e2c05d1b892c5602e8b149bfb01746fe4ddd80ba3772669c05d19a5005602e801480270174009401780ba005a66ac05d19a9318602e8c6098b7017462d471980ba1c622f6c05d0bd9150602e8540806b017401a4ac380ba2b0a036c05d00d92a8e02e8aa2951701745454aa780ba2a9a7c5cf89147a1dec51d4f898f021df45274f87832627843c28a3a9f0b01743ba839f0742097c0a3806c89f30c1c185865b02ce13e43f94f838d4607a456b8287060d3e06241869a9eff01746858013002e0054021869a9efb18ec3518656979b0dac5e64f7b86ba299a7bcc2d906ba383e7078a669eef1fcc09787fe9d5718f47554f75852e080a7b9c3a71ee305cc0a94f6f86d633d27b6c2990641351602e80171a893dae02e8f6b0c52189c0094f6b80ba18a4313801519aa236a744c05d03fe1e147444f698b2e28a27b3c76d066535ae1ab8d6b0f153a3602e8e8c9ecb1e046584f6387c635aa7b0c05d15161b8a76ec05d068e1a6476e869698e331c43b04f5f8a5e3d762af85d515da17340ba87aa9eb702c40814f59880a0e7c16087c6995f06ac6574f5797aa263a7aac3ef0f752ef63558bbc9ea7017400980171c3109a637286e1058209a2447c05d002a004c00b888e9ea3))) (q (ReplayFast.packedGroup 6 0x4464896845ea22b1fac88a8926a267360448351319416291c4f28a6705b22aea897ca3b14a2293c2278a42a22b0f6c8529115225e434c60d85cca25f0f6c00b8465225b01ac1345115858e1b826b6c08511b6166c3058fe2924f249c3608d6ca2072f544a54d6d8fd6249c3358d6d222a440c896912f0a5a43b4894512fa25a2ac48958565225144b62af860b22572ac487b85cca22b022c15f82b921a2310475285d301060e3c0a3845b222914b6009852d1d4b159c7524e579cae007a894c8db224f165c00f512580c619fa80cca071492293c80c89e0a2472944878878aa2231534888512185b2407a84cca0b2132294a88fc7551da1447600f8e5711b5446e2af90e89a6734cc4f251198a0210ec22f50e78b1a439c04e510f8e56280a84cca4d203227926b6d103124e199c3f59099081e104c04590d11882443c3d685d302e635b40a85117940e278416c8384a22b0a74036510f924e1b048874da99b52289a889ca1b0b2a28a2888c6ed1445443e84c87cea21b0bac7598346a21729445248a17144a290c4a5846f17aa2eda884c6ed1409441e3768a4ca1331f0c84c510593fa167c4de510381123104852510185b20eac1c250ff8c8643f666d894aa1331fac84c90fd0aca159c8688081081943f62e785cd0346310487dc08b0819426649386670fd6102c87d85650ace43dc2e8815100d2426287dc7790b9e173405f90f6a1f3183c2e650f7988210ec04250f59452286c2cd8a50a1e70bac18f5087920e2aa45e98657210d3d167a289dc97b3292c4fb89e3144e29144e68735116a2f643de50f193f20d4c4f250ef85b2217c5b350e98c3a005c0098bc8a1cf03fc2438042a1cb128421c848ea1b302e4082508994961cd4522506d86e20c72493d0d90f9a249c1ed90d921121fac223906d0f8617dc85290e6a1b3422449383db214a1fac86c90e521d243ac876c60d002d43ae3628462a1d30f6c55885cd0aca384e23188dd11b2384c45050e5a1b20f6c852844721ca17dc873c60d1ff2005c0098d451196367c45050e5956217342b2855f21a6438e46d90e18b2e3f8a86cc3db214a42fc86d801700263bdc2318aed1fc6165c3628d44a113249c1ed90bf0fd60f84223869f058e0b0c20283ff21a2174c2e6838f073217dc84487ad0ef61a7486c50dd944616644e450bd86ba0d3c4fa5089a17e111c34f90890d8a17dc30590dca11317dc34f860b21ba1a7434f90df217a1edc3bf906b120e078c84450df949a25dc5148a47143622c456d8de0a1bb418c6c687b7120e2aa483985971ad1429e2cb85a1141931b63c68778924f1fac63683db214a104c1ed90db124e429a86dc6230b9a434e2b285670109429e30785d0924f005c009892708c931b61ed87eb21a2174c853808721a61dec6368e250f59434e1ed87eb21a217343e185f705860b1c1f084470d3e434c86cc60b210a363686b87b7120e2aa483985971476363452450d79452165c52850d582e61eaa869d0bf0d39429e3f590a6a0e3294483889e4a13f02cc84f50a787b643442e985cd0f86021c85390c4a1a315942b38082a19f28f46c68a4aa19b25343cd50cb94e238d2864c597144d431e2d08a1492ef25dc52950c588c6119c00d8926a18712ac2838466a18301a403583dca17f128421c8462a17b421434f90bd147a294c52587b70dd641ea85ec94d21721edc483890515522c3c32b879b21770efc4ed50b9947e27944bb8a71150941c651f8a4d13f20d4c73850699436166c5145047929a41c451e47eba0d2007482387eb0cd642ac85b8015029a06ac2e88c4109ae099c22f86e30d6a1d5a85bc2f9058642d613081e0a157101420380148fd7411c834801d088e11941ed846300d212b425090ab03563fdc00a8c510d8a1faa838c6eb14951fae0d5801507fe10141308b470bee3a4417c801907c21a7c3f58beb01b607840f182390c16042c093906320e242bc859ca25216316644e550af9f721e2a838d08511ce23944598af50cb641c43dd5063a0c629423f5ce910bee0f8434f87eb20c61edc4838aa90b2e182c8395063947e293483189f8a15b0d3418d50aba0da17440a68015080a429e36287cea08f41a485386c3208d42a62d289bca1470b1c15f86e2a08f41a485384a1003a111c23283db214a01a48518019002a054416385d10dc242a42e987730abe314436290470f5a07cc62c504783c60f8434f90850fd642ac2fb865b11622bd43db90468fd71fac52850ab943e28fc2cb87eaa15300640a887c30ba1429e00e846308be19ac03485012147428c852c1ab03461742851c019002a2d1c0a882bf0ba61ddc0f050a18816102400a509f82e2054284ec16f0c71426e16c8b66a11727744eb89df1bc22752834c01d211641a426790998d86117a0bbc127025205dc06d50958c861a12834d0690c1a425284bc54d13f94256044801d003242442e850938942162a848c15100d205bc22f908f895618e2845d06901120f6c00c801d08ca01a40a8908aa11b188c2e8508b8c1a1742844d08515522f4c32d90879472287c51b8a1108de2eda3f5ca491476290c527894b0fd625ca6a0cd41149141c651c8735146d3eae1b98faaa0d70dcc18d5069a0e241a435f860d20d541fe83f8a288b3b2864513859d139941fe50d859d139d41a68389069003a11941ed84630a0e) (q (ReplayFast.packedGroup 6 0x442a8e5c1a92395473e0d08b40a39b282c52991071c69472e0d085d0922b137448a51c986ba2792605c2eb181546e688c845f225a1b8437291b700d200648dc80890ead471e0b98c12a1ab182c2af85cf21aa16428d5c55f011246ac31085cea38b41e430891ab0b9d41e626e9078a2871b8c76c91430ead465e71987cea30f0e0c0c7813ca1231ddc1a58d0b230e0102847c7c7232e1742719d0910c4a38cc2af8567211e12ac31c81bb2167450485951c387120e141558254a11f117c88c80690a0e460a719d0910c4a173c719819b211e44628e0c013028a469c03651bd95ca2472848c3130c1e46f42b390910ba246fe3619118a37b183c18986670b9a173c88c84ab0c7205bc6098778a30f1ddc10e834aa0e71ddc64890d09bdf446489691b7002936367f881ea86272b546f7856721860f6c2328069230637bc232806b00d20f6c2b38ad506261b8437291b904d10c4e8398def07b62b542b3846500d205442e885f708c612b43b990bf0f5a157c3bb8397088e1a7c30786310c1a316418990851b1a44161b291848627157c2fb85670eee3a4c88f8ed921a232448c383131d3e167a7e2c2df13e93a4e7688c51122537be56a8e931ac2361425586111bde173a55dcabb0f153a4e7e28ad5072e1a7c232846307b601a425685cd0ba6460460987ab0bee18343058dc50c62048c2cfd0b30b3e2394857459f95ea4414749859e816302c401f4d9f9b8a363686b8d8d23320fd45038a011b3e28128ddc6bd08c546664f789f31b3e27d2839d0732332159c56a846521860f6c034806b0dc21b9413491b9230718448c151b982a23ea429a85d0a36f1b8416086e4a36b280454389eea0ab004c7728ed3002a41547fc51b384b2020c8d8c21103c146be0098ee51da6005445086fd1ef946b60f881e0a357021c3ab918aa353021c3ab51a78e92469612c86e2a347052c04051279476293c8938a42a0370bdc80d51a18dfa3082839c4470d3e411c8cc855f0ace2b54232846321860f6c03486bd210a460c2fb860f20e537166e290d9842e0d0c1a5836b21b1467e3a682190d3946763e391970b99466e22789eea2e742f48325073a1ae45f43d98907155241cc32b9172a3333f143e751978a5e31028cac3ef13cd464e1da8388a3233ea4371518f84ba1b928c5c1410296462c036518d97aa30628c0c5cd2302174a8c5cd130101462684f83209e1f312478751878eee0d2c1a183671cd946161a28343007e087477b51838ba237bc0a85181834a427a651c34d194537160098dc51a160d2a8bfc357217a27428bcca0907ea27da4bbca3f149a294c4bb8a71113533464f789f319a2259a8b8c3e91401457e1f48a02a2730fa450450f987d228127e2cad507b643e23f5d1150f3a226c6294397872e142c3f5915f0aca10ec89c8fc522e2199c3359178a2fb1cac3928a40a2e345c41cb850b0d8a119a8bdc60d0a6d45c68af91710cd6199c3f5856522723f1421d83970a1645e62f5806d0ef20e641c685d521da0afc15c829ca2ef16545124e5b87fe0bcc72d51718fd6457c8b891398876159437290a314de0e6c2ea81ab227145c61cb85e90fd6457c2b28fc5072e142c86184390876111c31685eb00da45c43e74d6d9476292431e8d6ca2e315942ea8399071e0e6c34f840522d2005c29b87210e961de4842878703f60a74165904722e245d650f91738b2e28ea8b8c657116623443b1516f84be1b927e2c1ab1f89346668c8a1ea2db292450b8a43144a293c6068c051bc145ae51389e313ee22d44e64cbf8c461d1c65f51698c3e027289fc2ed227d459e851825f0dc61b9426e8756a2cb1bb44f95163961e45865c49154a2bf0e5c8a38ad48b7716ec37085350ead45761d88dad18111f162b2801b09be1f123f5c7eb0c5a0e5a8abc5eb00d944268ab91090f31456e2a68a26a2b30bbc1788bc88fd70e5c3f5801b0aca10ec3e251579812455660689dea2a728948a8c595142d453e4fd914d8b2a27f20bec17d02fe0c828a5c36521e545265258a19144e378452247eb8fd60e5c8a3c6c316f145162f487cea287078404151418b4a165c4e051398a6a005a6d6cdad0705449e31d8ea2a22b2c6450050e985ea0bdc04247c58f8a17527e2c089034631042ea4d6d94763a8c52747eb872e17a43f54c1b9f8a276a3f5c3970a160f6c56a84670d8a1fac3e74be78b2e288a493ca270b2e293a3f5c01b0f8a15943e185d48f8b05d40d18150872f249c89c90a318361fac1cb87c5035614b45f386b50d7e116404287570dc244a42e290e897cf1f140d58c1b124e44e4851852d072e1fac88c86e10a6a005c4578be71ad91f164939139214619ac60d87eb17a22ac488a9135010a00fc02184d71afa35142c89126872f44e43338c1b124e45043e286e10dc617141cb8778a283306c20389272272428c33587eb17a22ac488a8085007e010c26b8aed1afa438a89fce8d0641167e514859f139d44f61ab878aa273306c49387eb07b64294752911522721b843e28535002e118c042913b0c1644a289dc6b90ead44e61638a6f010544562e8839b0dc935b60098d6c9837249c88a90a30fd644e40d58c1b002e44b435f81ab0026005c88d9128a273249c88a90a30fd62f4489684a10d7e44d4663803f226f16448944cc78ace331c0095135834602042b385cea25b) (ReplayFast.packedGroup 6 0x35147698d4b06ba2af68d78abd14cd430e34891bf0b993e4e0a383de92e728fc526897314a508f6909919d0626430c17c869102320e5c7c98d091ac208f41cf8c93011e482211ec3130d220e5c08c905b2426430c8ce8f931a12174c3638d61072a12b43a782f90032183430580151b8a084482682c9047a05dc8594f9385f23e4c903519d8d220e5c307919ca43b292452789731475419e823906711ee1e2a90dc5a5139d484e18986670d223b0486152098c1a42d2903c5cd0b9e14040a3806ca1d743ac4fa5129a2fe1e2c47388ed11ca2c3c55b8af5225245f43da8a71212a46ee1f789f2a25327945268b7914a543ae5249209149d430e82d8691062604641cb869f225617dc6848ea511b622ac45188cb217e183c46c8735185d42fe01f8041069a0d4c1a488dea11f05341d350618d220c4c2e68d550a020f3c830505b8d6e46ea822ce05185d30065e1872518013e4e12d839f079e1f3a668c2f919a139f62d289c899a342d410f8014997f096c0f04691997e43ac3484cbf8d22159c2af83130d7e446465f8e91211d32fe34887cd0d2219ac6be850700d601a42af8cbf0d7e124c88c831302320e5c34f8cd10f961d3c3bb91d322f642d41ef8c928fc71bb43f18c9c99a3159c2af87770a9622ac02088af007e3efc00f88cb069611bc73e82d71de532fe35986b908c51a463b98313197e1eb47c9869107b6159c66886e10dca46e43df904499a33e4c3488313217e0f6c86185670eee04641cb844719a2416c3a791d322f6128400a808f046a439611482c8a0b71f2465f4cd191b622ac020803f0106228404280811196416c7384cbf9f261a4423184ad217e0f6c861856702320c4c1cb869f197e48048dc874f23a645ec82a84a104c2084411a82c8997f157c1ed8567225211940358069088e32fc01090850a964394250808b0c4633445278a3b13c229241df897299a318e40df83df05a6324c11f834d06d61e2c83288e720ce22cc43882d719a143963bb808f07be0e7a010c5670eee152c46d88ab008200fc04180851f7e0084465905b1c1d3e4e34891ba94e30fbc4f846918ace157c53886b5211e29c434886b5223219ac18983971d223e4c3e75045872a17427c9c777197e41146498f9321691a462b386b50abe423c3b983130f5a1ad422f8507223219ac2b38777072e3a4482291d321ca18342e8839503c21a44347917aa08b1ddc90983a703c2171c34787c694e319ac2b3855f0d8629c4822908f915e165400f5045a2320c4c74891d30232117c283806b00d2157c2498777072e1a7c250917b0e420f7c837839f0496423c5278a17144a290c52486431bc21bb4822513791861b42847d08f223b0d743c5508f91ce23b45878ab72292481c5bcc3bf193929c6361845f0a0e157c24991190cd6159c18987c923a646e43a7917b223a12863bb8a7082fb099c1d3411986260bb41cb81190a162b545bc8e8d0cce19ac25086bf073e2fec190831b02fa053c2de875101b2046c12d913694e3005410890b48233046423186c514e132fe0a68625211d29c608c84630d7a32fa4b9c97314e22e8a902c3ef13e944a67489128997f0c4c1cb920523a6046423184ad08ca01ac0348beb217e430c75282ed088e1a7c65f92011d2207cc3a7917b2435474e0a691d2a43742d41089054997f44b47528beb0c1e17342e88639029a1f1c0df8cbf243607cc86890db0ea5486e842904706e21c8483982d3047e08148ba865711622b6c4c78a432433165c51050e38b2e287a65fccbf236e3a4487141198d820462909c39504c2423c8469212a42f4344135521591f62f4c54d41198d6e0462872c55f0cd6439490a50b5a16a005290ace9320e6447a909c62500294846509859b1441483e4fa83ef221504661898beb02321f3a8dcce91010a047e37091b70ead046618983970d86117c034850700d646e41cb92051d4a19ac33382ed20ee0ea45f5869f0c1e17342e88639029a0e540df87c70dca0dc46199073023e04641698eaf047e081452d920724124836527920b8b422862904cc9d11f62f4c59a8a9b227a290a903d0c71491296e52d89f4a40b0bb428083db1d1a199c335839f17f644fc0a7875104be096c87b5203a3960412900c083010a020482a51ff889e2802189c31323f643aa8fec72b0d112ff68db891517f947ee3608312a303159c8c051f994e2195a8fbc749002947d61f189f0a3e70c8418d837501b147c63bb85d31ac2304a405c80b163147be50391ed963203ac60c51eb8e5630628e8c79d07622e244e951b9a2d231fc2998490a32f0ec48a3c3bf13a537be17888da862737bc8a38312a20b1e743cc86ed18a541a61a681289bdf0c4c35b8dee9c6744b48534def9c6637bc18986c30d3e41a452891d1223244b2834ce331bde0c4c8cb86670f5a1b0c1cb874f0cd6199c34f911908be141c62c912d092645ec834910522fa296c474c8e92279460e57a880ca20b0bac8a583652302159c8828eaf01ea3eda896c55f0c1617326f7d1b906261b0c660911908be44b46f780690a0e00648c151b9862638cc36191b8a3d327ec2cd89fca3cf239457a91e59832478e2cb89fca3c30fa44fd4e578026395a8efcd0b1dee0d228eec6ed0ec5476e52891d98b42286a8ebc35d185d475605c803ea3a718442e84d279a4e282a8e8ca0707d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1594834c5cf0b9a051c269806ca0cf2fc452550658bae12f42e65063829e2ac46f99044a0c3051c44d400d8eea37cc0064a7f94fe0212006c775001a0e8282dd0450b9935160098d449caf005400b8e569d070bcc7414c99a1463262822c5e722ad258e00b8ef712c53e6626c80849f23136400b4d6d97f60e9415f826a9a131f644214abf935225d449e81651495226e14b83de8c0f157c2ea814f04b6095c021848708c112b65218bb7149104660a881190a16342435b815088c3159400b814d0ba9054608c85e902a10e5e2d289c082a30464285860708ce1b1430381190a1611942b2801b08ce12b41ed8461157e175c223869f0baa17ac3e79169072e1eac0a8819b124e449c8f18b1911f62cd43c5906921650e5e1cb81190a16181c2328565157e11843e791690bd601b41ed8467095a175c223869f22de411c842806d124e42cc6b68e8d03f60bb41b8839f05121f1c11f91750e42081432b88b1155e2b6c47e898f113629026b6c7871766249c6b6906522e60efc8334ef5877e2782303c6c1023217a4303497387d2349a333ca051416280c5ca89e68c0f181c8fd8459087210ec2b2801b157e04642eb83970baa04b40ba81510112021c3338f5d1b3a2a5c125892722a6478c1d88b1911ea25cc42f82d5071136763a987c6984f2c4489e46678c0e47ec21d8565157e175400d811902ea054404484590872175c08f866721ea45b4493917d23da478a333c1750f561642303c6070f96199a335c7770b8237ca333c6670bd20462333c6c30c0e19ac3338abf0232142c2eb869f2232117c00d8565087217540ba806d22de45a46138e8d05da41da613d06f22da0d748b68927157b1e2c1df8b128c0f1b0430348ad9d1a0bb48f94607823217a455f81190a160e5c303806d028e05fc73183a10eee0be417d85d521ee137c26e82651792020445646078d86181a456d0e11a89181e08c850b0bae1a7c88c845f22de159477a860722a6249c837916106ba309a303c39702322afc285911908be45bc2b28d9d029a10e477a86670bae16a42bc83110d3e48348b0860711f645f459a91228c0f1d3c34f916111f623f447a8b3511aa2bd489183130c0e005c12b82d105922af410283a9225243aa303cd990f6a065c28985370a721d9c3b08607054a1bb445689750fc13bd617689729c672e244ef43a3a2de097c2e184dd0d2237cc82283a29c4b010c01f85909b3b17543488df305f643da55fc62d02311a4617c825b074d046608c801b0aca10ec3488abf1b3a173255fcabf0ba6358463683931c49384e29a87549b3f183430880169b3b046421d823d0d221f2c30585f7088e1a7c36286c10d76411c8429113210e369a6cacc23141a168c4e04c238b2a16644df4c1b9422168c4e2469182321a4421d85650b9925ae71291888d23046421d856500360e5c348896b0ba6358411e8e250f5a1dd4333860f088e35842e990c50bee183430586bd0d3e42146cf496b8c1e1f3a348c60f12d60e5c08c801d087210ec11e869100d615942e981471846115c3638d950726111c2fb8beb1ac21a7c306860b002e086486b8c1b21b21a748b991990e421e2c4728af51ea936563d68775073e09ac15e82c10d3936161f789d08d23046421d85650ba6051c4b58d61072e01b41e787ad0eea1a4260dca4914761bac60d4c238cce116c7cc87ac92d7183c08c843b047a15942fb8397088e1a7c4b586b7208e361422b8c231fd6418c7198c1a984741d4823878721722ecc18991731846306a6c2c6b71a131af42334c1b949228ec6ce896686272f0c189496b823210ec11e85650ba6051c6b085f7072e111c34f8d090d8e115c4b5806d0752306c17686918d220e7a60dd12f210a411c3c38c1b120e369c838831121ad306e5548b350cae306a684c119087608f43a785650ba6051c6b0839708b61834036801705a22af41c9897296bb16844f44abd84ae439414e469184ae43b2311caf506272dcc4f9423d8aca358448a91b7002d046611e86910232173436083da823308f43e683130c461a4455e8d090ba60e4c0a3811912e6332423249738cce1de24b5d08512e645f43d98907120a2aa458790cd219d188e55e823d0d220c4c08c8397157e188c895920705f23e42311c4471a123a946b08b5d0c4625ac17c8ef5002925ae34f88cb1156237437686c112d62abc47e8a8296bb2d7417c8c6c96bb342475286c11c252af655e83130d2236541ed8313047a1a4435f9060957b08f43488313072e322455f8abd156217346aa8083010a097c37187cb0eae44ec3598d84957f1dec3d64abd847a1f2c1cb8313191208f455e8abf1d4a384a55fc5c91b0a0e8435c82fb24012af6360823d847a416c348831302320e5c34f8abd157e08f4348891520b60e5c1898abd2186046434f8b5ca1873a442e4817ca17f317446f4c8985f2322255fcd950a02183c6ca85c902fa24542fb9045074e097c132806d02f642fc55f852ca17f236c45588a311b242fc3958c2ea08b0bec1c8807b810601ea5aec60f0bee047c2e483a105f62d7446d88d9217e4112830d1191b2b174c1ca86e482fb0be40be4abf8352030a55ec23d20b61a441898119072e111c55885cd0b9e355483084dd029a097c8618abf073e0be45ae88db0106228c85f8abc957f097c0a68ab1157e0a5c8a1814d1b2a) (q (ReplayFast.packedGroup 6 0x3565e8806924660f543c1831b064208c406a81711c32174436e81e09ea717a4034923307aa019c176814720be2c3485f82bf04ce18343088f528ccf1a7c1b8804719764a1484286671bf23f346fc8547008e17a42598f170f4e144278bc4cf09a6125a333c5e90f061eb4374866703f63c5c9434667a2fa302c18d82ed23e2199c25e8905118638445f3528783c607ec32c806d1162151c56d84b31a064862942c5e90f062a2c08c92850f5932ee1b880d7037a32ea942c5e91bf21e9c941c54723314a063c187ad20da035c545527f8f9e0e34363927d8abe182c8ac878318f549ee2af860b22b217a42e7912d0f0642e426b8df924661c445458751028a0c840f98e24a1eb43d4645527983f601b293bcb0f0f36018443883c10fe6071c41781eaa4eb251c4db9200a4e714e43b052718b4a271a7dbc5650ace3eda74dc7b510e20abc0e68e9aa4df0d4c5cc526d84ce0782935c35d137147ae8f58a08a2b3320c8ac52699cbe243a933d07720b20c82932c44f144d40f667f903d0fa5498e10286a2997f0be465f5261800a0b940e2838307120f9c09e525f85f20e927a5c7751e96051c92ec2bf0741496e16c8802978317345e085d08ae322cc426857110e1496600c80d8a4af0bec3bc49b785ea26da92ac2d91575494e1b889caa4a302142714fed803a3fb2927c1f104ba0a72926c4df11e1492e71280f30b1949260c88804a48f2c648ce52458b422842831c4d71d211fe617d90630ff2004a586c2ed161a01b2921c5bf22dd490623484ac99a70be4669523f85f6418a49dc3f1127548f639d84730d0548ee4c7820506853c7e20083ff1a890e1e1c38f1f070942e626f90b8a4730bb4746922ea46f02440498424a46b145c341505fa45e32b482f52338f0637e43d652318b2e2662917c3a1073e051c912418b83161092916c9f71a6e2732915c4fb0cad48a66dd92278b4a2732912c25f00d9025e47787e911ce2c3c1e180970f39488e01d80390d0d17b62f68d54a4271cf48dfc3f10f69466626b851097cb16944e2405f878e017a0a8c69f088e2f940a8493b80c224ea383c4530e0e195a885c51f1c7943d639a878b0d46239c47688e5156e2bd45db894b172a14841f8819700f21ffc41d887f041a43d40e68870a1eb14842c0843308e93f3628681509eef2adc4768fc69ba3066c0b7c16f037d371e3918dd09acf01ac7e6438d871a371a2f7cd671eed0e3686d87cf0bde1c243c08677071a1b0c0fa81fd047608e413485ed09ae355c036817b02f2466409590b29eef08042f68d569acf0a5c38481f91bf2135c13445efa37e29241c68a07148617bc192917d0d3e0fa460c8907120a24245e9886111aa12b44c18d6713c21b0c87a910a9acf26b44bc89410d3e0b6488083ab07060aa40e5824d0d86083450b88391ace11b47bb51bf8bde1f3c3c090db237e07fc60583d5162a19da8dfc6c3071a484c48391bea4274664908cb3517a648447bd908aa41f30644e951bf871a3e6436185a123c117be8be838d0f9e436c34f91bf1486281c52489f507ea1b0c3218a87142e442c483890517ae2f4c43088c3095a1a14235846d241e484c3748b150d9e17bc25e912ca42707fc3c08676a41f281c4d6894113c229ee16f91011e1206340538a7aa37f0e3434f86c322fa199c4838e5b966a46fa58bc8c324421732333cc190ccd0e363e7838d0e122c543898665028e17bc1e88b1705da222c5688deb01ae42dc650841521ea42ca650c0890c22311258bc7cf0f020e3458a83d10bde051c38487150dd21a7c3618b1705e60c441d283a104960afc1f084011cb6442c00a860d0ba212f48be8ca1120a230c3698be6962f484c58b920ea44312f43675213a2fe484a650cf991942369a909d2130f15487e4638908a427239457a917d185e3e64650c5f707c232842e7520d9a46426a6e8c8fb11fa2f4c46a8dd117e148262f285e30fdd481e2ea81751bf937760ff87851bba19da902c0f1007d47ee06b8318a3b7191434151d7983e14844698bd3176d46fe3c591af86ae2d7255ac84d161e308456e86e9156946762d089faa333182c8c4c55f013a163404c91758b9a17542f587aaa2e702642c5516d8bae44b28abc78b0b4227541a989e89287218c48383830f6a092c4a1513b876a0b641c150f58abe2e8286dc66302a142fe6aa85d10eee1b741d250698f6e1ecc3958a709f3345f43da4ec3a40a2942296c52d15610e8e7cc90da871b04643e78781071a19dc87b83a30bda355c1e8806d09ae3a948dc43a3852e459c1d18d569b8f1b0c8ed438d871a29443e7878102321a7c33b81e32246279436181fd21ea17b418887ad1d8627e21c6c7cf0f02046433b838d0d8607d40fe8a170bda1eb41e8806d1b8e236c558860b22ed3e8620083ff00290e363e781190f0219dc89181e322fa1a7c36181f503fa08a411c85ed0f5a0ea41e8806d1b8e41a41f0838d1f4217dc30587bb120e2f4c8eb908a9f432ac489a8083007e3e82834d06905f6159c3bc5069810a020404188ab23be42fa6e3c56520d2134c3178dc6a2530be41d382c9029a0052756c2fb1d59448e5f582010bd943de2b290eaa1db159c46d50eb89be11143708533023d4396748826703c2137437182c50ead0ca619487b4a187220442350b988fa1112843d161229141d683286cea0e3) (ReplayFast.packedGroup 6 0x2c412c86e91516055c78584990d3e3dec5ffc72b11ce23b445988d5156e2ba456b8f7d1b321d8447081e909e22ffa68fc3610f152ffe28b8d8e84b302c406a838d0d8e1a7c2d48b17210a45f48a28bff12e224e44ee89c714820d7c375878b1ce237c45de8c2f11ce0964278851903ce230c2a58e1110e238f421682dd19b12ffe24c8f0b1ef645f447688e511aa2adc57a8d99244616944e4835d21e92c5e0588b1721652f3e16b8e9a97531eb43b990f7238a24543ba8f851932459c00a852d0bda00f431784b2962f0e3436391450162027608c855f21724a0c30591c50b9e05bc31c84a50139181612f8eac89f30af40ed8224895b2f54470425991ce23944618af51c222f0c25e8ba88463053c04240b1846202c452486eb148645f41c686c7008e03543e7869f0bd2096460c894b140e0f847618dbb06d60bcc256839f1f36151c3d381190a223c5c25944ad849601240478acd047e23141028bd31305096634f84f884631a7c1c686c709320354058908522fa16a411889dd14820d74375860484630e34363823101aa02c48be80470f9e2ffc37589df1ef6239c47688e511662adc57a84ad1832151c7cd8a0484631a7c1c686c709320354058908522fa16a411886e904b22774520835d0c0b39c43c58df1185e239c2788519118601143678891110a38f212cc6e917fd08c63e785e9016245f41c6908501aa1a7c3d6877304622774520835d0dd61e2c61788e70bee2c5a118c38d0d8e035405887cf0bd2011c5ff86eb13be3dec47388ed11662adc47084ad08d2151c2a286370c5e31142c58c970256048c1b5904c816303543e7838d0d8e02c452189e104b208c2219c72b0c7627844bc8941140e0fa416c8c19120e24144278bd3100e21845aa88e10866445c1c180ad03960aa43ee883b108e08346de8bec84b31e9c2f4872b0c7604649418f9b140e0b6460c890717a6201c470854d08d2435451242318162290c395838d0d8e011c3e7869f0bd208c43748a8b0e2209645038c1909f3241c4848aa917a623545e74259837a051c85f81810c1a18440688d4504ca0e943bb82f90ba6137c04142318f9e17a4521863b01aa27841c686c702321eb494187730eea43dc83c91c51a8a326450382d904622aa45e9880711c212b42a684690c5e364c51240b181620ea406a87cf0d3e16a412c86e9154e2ffc3024259871a1b1c05883a9228a011c06a87cf0d3e16a408c92831f36181439584f907ae06f40bd812b02460d341b580df0f16239457a8a8f1832274c12c89e68c0b26944b889dd22be280c1ae82d90f162aec47388e5019a21344308af518321edc59582ac89f33694395863b05260a5c47388ed11ca22cc46a8ab715ea2a3c5748d9916aa23841028469047e43541b58c1913a627f44f3923d08e20fbc55c926e84b30fbc93740b1a28a03543e7838d0d8e1a7c27c8259037a02c4374860517fe27748af8a0306ba0eac16c878b1576239c06288611a3e06025ffc38d0d8e011c06a869f17fe36963c58c811b7645fa640cf7b1e292ffe395869f11ce23b445988d5156e2f3e3b08539095918160de806700d2011c34f8147217e182c30686110c5e0b441a6878b11ce23b44598ab7243212b634f863b0e5605445e742d182523a7c77b82f307fe48ba058c259037a01a4023869f02321eb43b9877521ee41e48e282d101620d341b5878b11ca2cd457a84ad13ba08c450144ad8e56098e60c880d13cd02c6094812b1dee0344058826322850b460348f4b1f0a3bdc536841484b31a7c54581190f5a1dcc87b907917fa135c03691c505a20a74125825f04b2352c447835d095913e61c687cf01aa451436380470d3e078c0478229047213e40348067037a080c095801d03b2031482c84650c0a1ba45ff89dd14060d741d5925497ff18ec3958ad7116222cc56d88d10d062ffc3b04605837a04ac0b880670f5a1b8c37287730c0a14bc3ab8f4d0c163fdc6ad8e9e89f3078c54587ad152e1dcc3ba8bfd122a3d8426b87210eae01b464c90a304e607c41a1808322fe3c3c04f878b11ce23b447288b3109a235455b8af5237a366460c895d1406274c4f3863b15ae13e432d844b191a1f624a1c35d13b90b46388804905a23d84372852f0ead12b61d582d91b4908c61f483ab05b2250a06ac5a90d3e0bfc1188c8113960354256836505d61f3c2f48a490dd6290c395863b0f0638641e68a071832241c4828aa91186196436781e3097a43cc8c08c549c331f3c3c18e19181512b652486eb14861cac31d89f51d860d544a58907120a24244858aa917a6230c46a87e90cae19642568c8d0d9e1d842788b7d0a2e07ac71e8881106138661c687cf0f061eb42088a490dd61b1c34f823b1f9903561188c8114861cac31d87cf071a1b1c34f85e9250a01a47a99233140e1ba460c89071552054432c927b03c60352640c38d0d8e011c1b8823114861cac31d87cf0d3e167c52486eb228a38641e68a071832241c4848aa917a623546404e1994921bac0238371148618ec3c187ad08223864512854d1f9a302c18d8ec305aa43f27e6ca430c76078c0fd865900da22c42a3850d15b649042594e198abe44b4305850522b21c6c333c1fb0635167e65d928484631f3c93f838d0d8e199c85940d580d248cc1ea87830d3e302c2cf85f717a2035417882ef1c31))) (q (ReplayFast.packedGroup 6 0x2648b44fcd89be2f449038fec8ffb07f43fe4f4b890245a261ec7990dd219dc0ff910895d346448e08082931f07e4040497b8c8625ea3f5c4dd11e115b66fe8b94895f41d43cc44a589ba243a0dfc69f037e129486485a5227a48b2252c1bf148a28f431d802d14121fac25290c88953408c2048ee4894b239454788ed156e291434f855f22d2163423480df0d061c843e383e10b023b9420489f705be30f20dfc7eb0d3e263c0df8717208e046434f802d0d8e15b43c5834d210a263c25287c70e421d4c15d8087058a12a48b48da5190242cc25786371fb23a7a254c69f08d212a4341823f1176078c4598b0f165243341d88a00894b1a7c3c5834d005a12948f18be7190242cc3918e35008e32ec7c188fd1eee18d446392211781129634f878b069a00b42af858122d216347a58b470952129415c84091e7208fc8bf81fb208915b6842898f11ce2c3c5e39105097a175c89685cd0ba215b43bb856515d23ba43a980871b892ba68118ae90f8d263e4d28939140635ac4f892190b4a36ec4e341bf805a1fac363869f037e1d243e0898f0f160d347a590b319023e1489e903e9f8f44f473a4f85a3be03d41758eae9e97157c2c68ef7020203dc857498f8e921c8434f88e711da22cc5878ab71f0a15b487187490e421a7c31d898f02a21a0c102846905a23d2c80d83431d5e403c11c803f03c21b7c12e904523953e164768ab711ce2c3c34f855f212642e42c691691e9604042348b57092d3d56551828d07b915b624b856d11cd125e49a89a1140235ac4f741bf805a1fac363869f0f8e06fc7aa878b21660d34640804719763ddc7c186350c6e2f445e0849707b636927c1cf7702523a7c2048ef69eef067c0d381289eab1f1c4738b0f0ada24d44d08a01222a35ac2eb89ef17a2408c574c4091e9515b658788b315d23d4c5878e9b150a15b27a9c6fd1c6915b631d88b313223bfc594856d1ef93d2e44788a11c6906fe363802d0d3e157c84990b90b0216348b48b471dee12a425282b908123ce42eb8f4b0f1642bc1a6917f037e07cc11f4f4b91ce2c3c74d4f398b9e18e43d581bd1ba53a6e3cc879d07623bfa70cd0290b19228600980150dfa22826c7c4d720a52ffe04083d903e20784116924e8fd700b43638d8f0a8a2ffc38b81190d3e43243f58e191c5b1514044908d213a2f0270cc52b1b4b38b48594bc7961e230c3cd897b18a51fae2eb87eb11f62f4c5f3921921662fc40238bc69b1f157c7994bff805a13743a3808917fe243c6a7c0690a1e2f02608c34d068d2ffe26e802d0e8e1b825e7c407247e02022f6ca0313e20ec42f64ba98a0617525cad0a3162f1b8c711867692370ec458788611c6a0e0c3748d4e922b10246a2456d89ee15b493b48f3802a005c450487ba2e617322f6c2df0709167e71a8a008b03187c79c438d880a334c041435f84be1b8a11ec4df047904ae1b8812a85a31594479412b82560c6212cc0f3007d04ae11d812a837f187c92540d5956e2354397898f05461d8a04ec0c9123500b61c68051147e291c31d8a51130226d43e786c709321a7c0168a4d0dd61c8c06a89e523923dec5de8e710d4637c447688e503ce13c446a8ab7151e1d8c5f882cd0856027206ad27d21ad027628b8045112220d443d87fb041a396423a402d80a20e3451f8a470c7629444c089b50f9e1b1c34f809d0dd22a2c0ab80d513ca3dec47388b308660b7401640d58f9e0e34363805114a2167c90d409d8bd20464941923313ca472406a89cf013a032c50583ab2261035652385e902324a0c91989e51ef623bc3f488e5151e239c42688b3239228fc4c08949136a1a7c08680d514160b641d58d0f1f0644c406484330dfe1fc44128597145236ec4fc8b931e1202c60c381b680a31f3c1c686c700a228ec51b872b12da268434f85a90162421451c8259138a06fc4ed835f0f1630bc47388ed11ca2adc57a8bb71536252c2908197055e20142c08bcf1c1d06fe1b0878b11da239455b8af515362e5410289ef06ca06fa12cc72b12da268434f85a904b2276c7bd835d11ce23b44728c2f156e2bd45db8a9b12962e54290819707e23a6c2c0880484b31a7c1b88f77153608140df8907166a3f1a0dfc94b172a0f848b889ef05da0d0a058c69f0162276c0df89c506be1e2c4728af50bd228dc3958c19140202745458711154e051c85f85f70f6502762f48119250602747cd87ad17521dcc87b8915092d06fe51b80b113b617a439580471ef6239457a8c19140203543878a8b0e222a9c0a381bd217e17dc305860d0c223d54168836b13dd03562f4811925063e6c3d68ba90ee61dd47c290f7122a471464c84151b76125a058d28519762f92028c05104b202c406a89e10f9e1a7c4e580cb14861cac1ad81bf140e0b641d59133183106fe2f48a4914861cac859855f0c1606fc0a385ce837f1bac2af912d0c1612f42e78e11029a230c0df88d124e618e2219c63b15ae246c32b425980a2290c06a80b10f9e2c5c38890b30d9227842af860b0bda281c1d5843280a30144058927080a31a7c1c686c701aa02c424c82591b1e45f478586e91ef618ec47388ed11ca2ffc45988d5156e2a3c025805100ae2b5c7be87630ec2488c4708b5503ce0a8c28b80450856224441a887b0fa61fec106847505ba0d5c1f68c109b1f0e3436387cf01aa) (q (ReplayFast.packedGroup 6 0x1a42f384cf178100b616f863b0a9a20043b88d9b156e114c22586830d0a3234239820b157202bc53b40218d3e0084097802d140e292440886c3142e05445248a4f0dda290c39186430abe281c71a88fd118e1b3c25e837da2ea2d020a8ca4f0dda290c3918643144a2fbc23788bb161e230c3688a4f0a9a32741be8ef2805b00b43e4812f02a200843618a170abe45da0a8c02d004204bc0a887470e923514217812f005a45a45a081a10baa1b0c04c41518042293c503802d02a22f4454485cf0b9a245409684d713ea304c3748ae882a304bc0108151085f1b0c8a94151805a1604822870d0fd6469c6a2412f8042281c016869f0b5204bc4088021095200b43a487471a8a1b245218a3b0c761b1c503869f149e1bf471a83b111f623d45ca8aa910be2ca432b842f081605442af866917fe0b644f04151805a1d243a38d450816290c51d863b155205445e98721140e1a7c651836505d648ea651ca43147618ec4f0878705b21de45ff90b9203512a601084a9140e00b434f85a9025f1f24097409d819a0272097ca3b14921bac52187230c7626b44bc8941149e38d41d88ed511f623f490e87e3172a0b3c55488d5118e0944594876112f613c421685151c7a2234419805b0fc2002c0f583e7025e0b7480f4c2781c6032471f4ae9a3162ba46a244a9902200845218a3b0c761b1c0168a4f0dfa309c2a58a07149e38d425488fb193f24547e28806987b16fc6c7890e984f008451d8a4f0dfa281c016869f184e28ec52786fd140e1b24521863b0bae363c3cc9127094a23ec47e88f5122a2aa442f8b2901aa0ec42174c279512173c096891513ea304e16f83b11c6a0f8c80e4915a04624543e3442f92f225044fa82df07c60e141c18807038a36f421780ad1a112ffe6888a24972b0b343978ed496cf14bc2714abd83fe452a548c3e31521296e1ab89f292c71c8c5104845811243ea2c0c58118fd008601088118f9200b236fcd570b9e0a5c0b9806c8cd3157c1b28f851f6d1986210842305420614422433f807e163219ac4f724550a3e16c8d90845b0d9c08241bfa2b21de2010c1bf0d86482c34f802d045a06fc36180210ee619843348785066a1b7c14783d920de204452d917f0f16239c1f1833e90232c5c3ba8773102214bc77487531b8a0b0415d85cf053a4112408c7750ee63c0c2e685d50172175c0968eaf22120f8487788f48dbf21bc3a982c105760f6414e904510f50a3e14789d2866b1dcc3e383e1066a0a3c19f88e722390cfe16c8b0f10c244247ee8b66851f280c4fd8a050dda371c5bc4021837e1b0c010920a84db2ad45f84021845a09b458b81bf0d86436c016869f067e1ddc2b3802103fe0a3c4b590730ba214bc3a94021962e157c8f4855f0aca008455e81f5193d0cfe0df90db045a09b458b86c30d3e1de419f91e90dbe296c4b181ff05de0bc433b892b0ea61254041844509a61c740338c131022173a495c5330a5e111404246df845a06fc361802d21b647a45d082f505ee484483786df157a23ec60483e10dd2175c33b8eb70b9a173c1d18229069224ac2698cc70f550cfe016822d04da2c5c3bc81bf0d860cfa58bc089010e1d4a136c1bf0d8609b49054ab588d245a24b1d15711ce23b455b908b06a62ad2147c5d7208a30f46b38ca311f509b60df86c3045a436c01687c704da0a3c81181a312c61ddc2b2855f0ace47a404081f50cee1ba455e8b17214a14146224b17a08a17ac14d9076957b484447d8e3492c7068c01681bf21b61b0c116869f0b02173c4088a5a851f06fc016826d045a2d1c147877712c60afc8688a7583ea07824b1c565168e103477b801515fe0082147c1bf0d8600b413690db07c208b434f8779051e102419f849523d2296c36f81ff05de0bc433b8083088a134c38e806718263114408c5d7184e30f219fc87b0bd63fb2147cb4707c2103477b888f12c62bfc36f426d805a06fc86d86c3045a0224045840d067e1ddc86981f5042619dc0f0828f04d90cfe044808b081a0f843bc8ba121d20cfc80891e90dbf484483783b110c623ec3ce8fdd213515b66fe86d90bd62e52254c74709ba1fac8228e2c845b06fc361920b005a15b42548749037e19843fe87850eea1dcc36190db1022199453a849505a22c5c36f822d0b9e052c5ff422d8ada12a40168773037e198434f86c30eea1e143fe87491022199486d8a75092a0b4458b86df0cd2175c55e863507b2170c14e81ad045a46b404080ef21652c5e2ea918f23452af619a840b22fe2af253ac77322d202648e785d49023258c72b44a9805a06fc33087fd0f0a1dd43b9869f0f8e1b8437190a3066a135c26f824b1022282477284a905b2462c33281a71dda45fc6898abb14ea0202408c02d0f8e0f8440890230b02462c78785cf0bae45748f14811911e3b4c89d88111ef51ff63a38cc28ccb41147a685cc8adb00b40df90db0ffa1b0c8228bd10cca12448b48b170ace15b43a48e57010207d433b8dfd0db22e560a085d08adb00b40df90db0ffa1b0c82286650f8e2e542b6870b198f152480281bd0c712c5e01681bf21b61ff436190450cca17342e784d70a9242740364665a1b60224045874720f2137458b8cc70eee157c2e887c70dd2199409683e112d643248f191211e2921be2998f5e8a0702e443785d50a06173a7f6cc130baa) (ReplayFast.packedGroup 6 0x2ec0df9188817705440b7877d00421e4c2af858d01760ce43bc40bb82a2157c2c680df02de1df401087930f96162c6c791890ef202ec17e81d90cea19c424f870d208a3ce26c7c34d06ee363c5048a4513c6294c89c89cd13ee3bcc8f54d8f9e1e363c74589d313ce28143768c309d1745f460c90b91e5a241c7f691649b1f279450589cf220e3bf2651c5050cdd309e0ff8c0a969b07e47454b0981960d44584415180422bf40a88a45144e28240b7877d0042278c16c83ab169a3afc4e68b8710962bd43e591eb14a52d3650489e307560b642a68a4512fa27dc3e583e3069e309c52991eb120e242c42788070fd230dc61c87d082a305bc3be802102a22d340b781510f9600846518a0313fa425c50589e71b1e0fbc39587b5120a2c3c03088c3120e2f4c4ae8991124a441450285e30dda32746c886430da20f0417182e10fee1fbc42387d31bda11c459d4ca3804205bc0a887cb1946363e3be8373165e363a651d09d201e34a48888ca2a01f4274807917d1e5a407e3748de8a01f27e452691cd05be414a797c59913790546010816f1e5e05427ddc59913713cbe3be8fba82a31f2c0b78f0f02a23cbc49289911406257484b8a0b13a6279c1f7901e9e5f0ec43be8021201e3cbc496899912ca27ac4eb8a290e560f8c1a78f2d02ca1ba442790938ce2078c5f6500f87623c3c3be893912e226944ee8a4713e241648af834f138e403c0b2837701be213c5f6830903c603143388125037a37f2797cf0f0efa00842a69093123a25544c489e50e56306479691ed120e1ba438187050bae1794403867117a21fbc322864703ea3cbc45550938a9a3c3c3be80210b32315662a83e91c2e26ec48c8951130a407e1a7816517ae201c0158e6a98ab385c4e741519e1e1f2c0a889251322280c4ae90971416274c4f38a0507de0d3c62a41518f96427480f8a2902a2424c511501f82de1df40108e17203d42e64f28e672126277a84eca47148245f4849c6ed1e59407e80f893912e226944ee8a4720b2271a80fd01f20de24844c6895913ce27e44e89075937641661f49058a0df0d3c1aa89b8a03f3c3c80f8a0b20bf274c4f38cbd1379407e1d8905f124226344ac89f913a2407c4dd505f87c6153482f8ba710aa21346c88b8713bd417e4dc89cf123225444c289c918ab31540b250538c8638027e6c1f915a5363e0ff8e891bd22b4c3bb870d1f9934de88c8d23a36e388c3724c558c86201a57dc369199d2ae642287c6870f0ddc667416f82de0e1c3e5855f0b1611a451e8a45141217b65298e57231a23821c3c16f144e15345228a3d0c76282401087cb14a647ac4828ce103262bec4f1416f98aa1f2c2af8d2302de24d451b89a1076228fc71f917123da3cb460c85d70bca178c374894d0dda1c144828bd120f22ae43fb8861235622842e78847053e04b41c3416f98aa462462a855f0b1a162c2bc85a908fa05bc37e8e3511ea2bd442f87cb148e457c2f68d3701fe271c45189a512e224e482c89dd0326254a2f6ca4722be26944b890690bda365c595924882df31542af858b08fa12042c680df00421f2c8298d3706da03fc0808d8f1c4a41548c2821d05720afc12391ad094e411431c816f0b9d414e22786fd13f238d457e82df11f63fb44f2500f85be0d3c8074c5598aa287c2a68a3714020ec44d08935004216a43e58a3f1c7e45c43da8f2d23da241c48287030e0a175c2f288610fbe1fdc40e8847204627bc1b687930ee648340c9502397ae0b7c63388070706351c13d820b1e7d315662a8d2394061f2c4794c5598aa414c7748a2098ab008462a90530dfa0ec471a88f510be417c1b787930f961dcc0c98a4705b2457c02383852046348a82fc6fd13e2304c0968377008e408c2e787730f25408e319902309753156829893912e2269451089c70dfa0ec43cd88fb17ae2e9c4f887cb148e457c82c89dd03260da462a84a8a0b30ec416c8fdc974f0b7c1aa8ba6a0a7008431d90530f960db43c99059089e34a282cc19305b240a2829d05324ca1f2c51450538c76008457e854d1e1e40a640388fb1ea5408e25c843915a9407e1f48fdca03b38045425011900e0592807c1651fdb2f5c7844fdd86b6032c6c0cd8102c93ede16f887110aa2f8a7c2c34f16093d7e2a68f4592fe39a6670890498ab0bac2b385651cd2160462a40b3816605c406c4ef9803a080a574c9db0dd6277a010c0210f9a2ba2779c3ab021d2ba657480210d8a3bcc8c48a209de72ba401086c51dd316545094ed59dee004c0bb4d398b2a27ea5b4cd3916d129ee1f18a7a9d93113c6638f11143521ee2af887a9d6f28442ca8a1e97df2fbc51f4e578e56294a71fc72b147d38b631a81249b8f02248d44d8f85ea0bdc9004d679df2276a689c50f0e3d34465148d098b32273a663d17d0e462932574c0210d822ba2661c5a31399328e3958f2c98e30bbc7644ae995d2008436291889877114450d4ae995d2289c01085950d8a28625f7ca1b08a2437a574cae9143e0084362859514212ba601087cb15d12f061678ed495d3008436288f30d8f1bf422786c714352ae6034806b09ae179c3328bc0951331c43cc48f3a3fe282a408c01311e51b1e86588528cd3078c06290f28b03075402044a98efe30ea239c8fb0f3510be00d810282a328a439a8a22825f3d144f240af8112)))) (q (q (ReplayFast.packedGroup 6 0x1f3452246c7946e02ec3078a470bee1bf466f40f19706064c3e680bb0c1e03c451484a9a4ca287a078c0bb0c1e17dc2d4854d01e21db431d9085147a28fc4d089350762202c66f83e912fe178c2f286e9120e241458788611a9a0e0c3f7824b102e20fc37290230b8a12a44f740f18a9a02ec307860d0c2217dc66e86c70b2a03c45978a1895bf1d9c37f804481e325fc4828b0f06d241541d8880b19be43342eb86e91ab608f416182c715be464490080f1165e308a363c0bb0c1e294c51f8b2f0d8d33766c18cdd1d6f466c4fb4d8394a628fc4fc83b10dfa0b7c700879a970702ec307860d0c2217dc48e898913ba352c4f2829f07d23adc3b686430c8e1f344f18d350762202c66f8b830e0a178c2f289050fde218441f8d829d6f02ec30789e513ae17dc75b854d19ba27442ca89d51d9e3eea75bc0bb0c1e27944ee89db089e1f344f14cdd85be33726f7c78503fe1b0c33a8b4d1d1211646f742b783fe2d341248245056e08926adc2eb1ab643443bc4b5986e6235a04fce110dea131a028c157013e183c5288051140e28942a68a430bee3adc31d86430c8a191c51d8a491e8a1e542f487091f1608f45ac862f0972011c8584f4594a20fa41d582d912f226b44a08a4f19be202c4bf84fb0bca241c482884f161e21846a690e69d6f3d14528493f86d640520abc09f0bee183c0ab876d127e280c31d86450c8e1f345048a0b132224944ae872b0f66241c482884f161e37d61df8a8300c22e246c38d0989f6439a62ac63b1d6d24fe3e6876d0c1e183430885f7127e24e44d28ed3148e291414f915f1016337c3db85e30bca241458788611a9a44ec3fb884704f524fe2fb860f0eda18ec49f91131d6e1b043be8da912fe24145878907109e0ed46048e350dd219c40f18575061924fe31d85f70c1e0bfc1ec876d0ed618343088c5512fe241c48286c5109e2c3c43086310c5a18bc49f877d1a120eac5c389cd1d9e0ddc7a04d09876a38d4374866f0ce211746fa845903c607f40fa84b9061a01b401e80c5028a060249fc6470c8a18ec3b682ff147a45c44d0896d126a24fc1da805f1a9a178c8734c559452294c51f877d0d7e34242cc8ecf18a9154e0158e1e82af027c30785f702ae28845018f5f148d055e04f860f0bee055c4fe909714161f3469c8a0905fe47fc395877d0d7e1ecc48388071e1e3afc79741578f9a027c30785f705b2055c4cc8a29125a2594513880b07d20eac2f185e512fe241c482884f100e2c3c43085530aa215bc6a68383061a1fcc0e287d8a1272e1c4e741578a9a0b640ab83b5100621c447a884b120a165471a86e921be3d1437e8b87147e273c3be8ecf0d7e424c4fc50df92fe286a766cb8713893ac6075895e9043004c00b8015115d1b7e75886568cf70d6c4dd4157944e3d7c529409f8176290c01082ff013e17a40ab863b0c8628ec524895b1aae2f4462c86df03ea43b20abc09f0176281c512854d14861f245288ce10e56241460c409f8176290c4108643149218ec51d86470c8a281c5278a250a9a00842ca90b3142e19ec04f8157019a17940308dfd11f630fc42785771d9a0eca33dc63b147609cc38282cf1b12411447e88d5008e19ec29c8639097606f422e806c8cf71da433d8764813f293c1d582d912f226b44a0809f14a21cac7968c190e06241c42790e6813f292451d8a4f07560b644bc89410b52027c2f18b8911f623d44278bd710be437c42190ef23863c2409689f51e7243cc26e87fd0ba243d62f58dfca1e724543a48d44a1bf20bc86f87d8a1df206c4218d472385027e5248a4f07560b644bc89ad128216a487387df0fde212c427881d107e1f4c547885f11f6470c04f879b163204b46a386e90bae3c243fe8bd113ea236c48a8f3923ed439e3f787f30fa620bc86fc0c903da0c32410c0bb140e293c1d582d9144a15344d689410b52200c3b888f5109620843cd8b1900c213ec2ba830d050a1f7c3f9881d105e498437e81eca1b70f9c88050d98e0207a456b4f8b949e28ec7c5871aa0470fd48114fdd877e3f721dccd8907712c2616b8b08983b158460e50d58c42446a804c1ab2011017617c805c9f87153c7e14b7785ba2dda7d5c77f1f553c6617b8f18a0af0cc407280e320ad0ab629182ac9bcf02546f347f9829e1fe2015c03900550a9e04982a6a1970b648ae48eb9ce623aa5cac6a11729035635080d49adb0bb46b650b9810e436285ad0d321cd42763bf91f2a0ab005c82a4f9584ce3e52804c08720113c6e36e8f1a80bb099c02e4deb85da37aa103c647040d228600b88a08adb18442b64a7fa1a629fa835c1ab2269410e17c90b4a06700748194f5d8c3e3d72742c2d91d093c2616b8f0896ef154c5bb500f8eee45627f6c78512a50e363a4838c998f19e46634fb585b2464a3e2c7c517a13eae1778faa9e73186c7da4efd8efe41aa4b9c37b12e513ae275910a9d17185482144db8116136a71ec4eb1c7939b61c991c68b0f161c7364e51887639422aec29b0ab9363e0488093084d256e384895a9a6f26dc10984091fb5081e39782070d09341e39780310d0932ce3968a7692b71e0433847398e72082c84a471b8e1219bc69b867081771f3405d433987d23064683910085fb159456941d98502256a0dfc7a7196637e20b7c5050e35054679789fc817705bc3be81510abe) (q (ReplayFast.packedGroup 6 0x1ed41cc8905161e1e6c292c3a91f550e765238a2914363c4c51f43998f6a241c4828aa9161e2a0c6b343598ace48040be8c89028e172c8dc911504260d620fbc2f31d723b04900814f247e175426e911c80f703641ce90450a4a01ec20a839921a207dc85b4399873a14948228779073217543609119187901ee03d852507c20e7482285e705e62ecc2b285670b82232c12d81f7074a15746be4b69920e24145e98b0f210d14961ce90450bae01ec3e6866b17661de416a82ed0d8207f433886e9222645f44568a712376190c2928799154b23ec8d18bd313d637844f44525944e28642a686a916d10e7603d80d9156244ac1ce83e11196149420a81f5216d149655883e11196159424987770e9e3e8429281470b9645ec2a1845f235201b2456d17d0f6a241c4828bd3161e452438eca832115149655887cd0ba2446429284cf0e3a019c12d81f7074a35f445691148e3b01b438e86770c72075c0bc83a4919715942a58fbf119622bc00f88d9198e43fc23786a915490e76895856509261ddc558807b0e9e03643e6839d220639fc0a385cb21e60e7c12d826100da00542a1917aa1e7159487983df113644540358d7ca1e71ddc8794e7f8ba237cc1d3911904c2075c00a8e7f099e1c721cec56509261ddc55891c1028e172c1ce909122f6150c036845f04b607dc1cf829b1cfd42463bb918521220dbc701439d8aca434c1ce51c18eee2ac42e88df3074e485c13081db002a2d2c82b8525020a047431c512b976644aa8d5c6a9176d44ae03d8ec122562ac4881907123531b0461e5103919622bc451801f11b2237c555c46f0d52440a03dc07b0bd641146fe924322de097c8b38ec109ba137c371923f01061d5a03dcab117a201ec55581470b9637f48dc4aab80f61ddc2dd8bd108be2ac406c85d109ba152487e8aab082a428c8ac8dfd02f218e245cc8b908452aae1d386dd155543f63bb91a91f420db487e51a982fa0e7601f909080f72f4455890790b9e35547608779073a1c3403d51a7a2ce097c2ae83a4987b19d414c866e81b31f348bf814d01b2466c6d48c3d129a42145f7917d234643343cc83a90bae2ac48e985cf1942134c2a5877700d202041d083a503ae0f8484e87b5120e2aa440382d71acd468e47a8af523252fbe5238bef0d4228fa8c9d17d1019362e0a6919323a530f606c8089010e1d5c3e6835f194e362c8528c3d0bce17ac8228ec104be480475687f91d1a0372852c35f029a2ac485285cf20d61b1c3bb8f950749362e3e68ca706be03646d4917f2336022404387571b16175c61e90451d82097c9008ead0ff2034c1d480c52345362e0cf8089214a362c31c51a38f3a23ec55491811acd466e4fc8eb713e1460616b834f1c99356e2cc89ba994f0d7c0a6923f02fa02021afc0870112356a06cc7cd23160534044835f20fe45f465383e1033e1ed4483890517a62c3c8a480d92326429206cc5d70bce17ac8228b890f3a2b1406c908b07520bb41008320994f1f348bf814d247e041c0d681b923021ddc2b283a71be60204822806d03ae474c2828ca6a30318d42e7435f8112021c3ab85bb230206e46fe835f00d9464e31c84ff1941462e1bb88d6a303022404387570b76152431c85eb208a37f41af517f829a0bcc2008b4b074e37cc91f83a101ea4114838920301021b1c0ed8ca106b201a41ef51778dfa28fa8b9c9dd13ca420c4f1435186a22f6a54ec93512da268454e450f8a1e1c727bacf75073d45764f189f705ae278c4fb89cd06a22f7a885c0f906de442c67a5159a4ba0e9289cc5a3143143561b690d522723bc4773915782023bda550cbc902062a8289cd0d50abe163286ac36d1de24352891c55f0b16163489184812271454e1f78330a2971b041b982b6a28b342c7ed51399ba63c362ea8f0d0b9d440e1f78bb6a1ab1874310801521a93bc617983ff1de12ede8818bb6a26b1eb42888f9a97330d3c5cc513393de1bac4f9513182f60372645c7bb14e21eec64591baa24f07f433851238abe162c2c6843f1ba6175288ec3ff0802415288dcbf920d1445e15d8246a22b0a6c1ef4ac185362b02888c0f91645442e5a38346a1fb00fc020834697fb2ff488485d297b72f6c3da45bba1fa16ea884c1471bf916ee38584d70b76434c08f50fd8e16418a87dc403136d42ae17187d88f7745f43dd40ef81a603bc0614625871a005485586249a270dcc3628fda95831c7c6898ac0a1ef01a4033871c9d2f0bb40fc926c8b771c2c26b91b7023e2ff42dd8e970baa053c8dc50f38d820dcc74450ef85da3a34747831d0402035c0364b0d85da07e413390e50e1a1c2c58650ed8e12448c741c677023219c25e2cd0b002e3bdc73a8e831789437e6f9826aa1630fac1668424a0af0bcc1a1502388e2476a80ac36d11ad40460a383a68aa70b5c1a7855315f53e2e16b88069ebf1fa42124bbf85e62efa7a2c2d707de0d3c82b4f41859a1d8a5e7c4070c490e361c682fb029e38da312c14d02fa021c3128d5b179d360e3628e169ab7137c230438d8e9209941c684df0dcd337620287491ddd2e0e3db87b307c21c846694afb85ae0fbc1a7901090170b5c78346c789be099c04040f18176184407889fd13a61b1c2ca89fb15f627f42ca89fb0b3226f41ba86311e811b1e05d860f0f9a280c4798a0881e32e0c5ac80f10d8e) (ReplayFast.packedGroup 6 0x46a200fc789003e01ea555c46f139919962f384d723a6397c20a82bf0dcd1676752823d237103c632186d0803f03c4597801e8943344465e84a888c710540448611029a1d5c85291a70cc904268519167082a41143088d5481e3007c0788b4b155604245a580f107c21f348408c0f1ade42ec1df8e6e82131f3400f86bf169603c41f08aab2102167460786c70bae356c20a8109057e128423182fb029e3ab489880c29ab718440cf8d8a981f28a44fc89e5139e0efc58446c79f32458c482459d81e20f845a587cd003e2aac840859d058e0afc85186e70dd21c346fe84df208a051c25085cf0bee16ec1d48afb1a2116ee8ac8ead05f2020a250c087011643440fa84a08b3b16ec07883e116961f3400f8aab210210540448611029a0d7c3ab86c70dd21c34822866523a641ac85f87770dba07d41d481e1040a16743cd88fb11ea2f5c57a87b51a6a39ac5eccd5b13d51b1e3089167208a1b1a555c04706ee3ddc20a808b0c6d03c65a580f117b21f348cd8d11095215345559085181e32f62cc846e981f278c8c98aad85ae336a555c0f116962f6400f87cd1a2235bc1d484a90d8a2aac1328aad0bee322475690692402241454b8b0f0dd2166465e89cc955b2f643e6923f155609945a580f11ade0ea4644839f24020b545e88c0f0f26175c374834d155a42026b7c4a92336232c23783ef1612420c4ee4bd99556021c0458b4b003e18de362804706ee3a7431b8e9e9557007c362801f1ade1f345a580f115561d3c5ec90550c1a151491f8ca124020be46be83a1073e374412d90450c7135f6823908523360ea47f286390bae35f46948a53101627926bed19b22fa232c1f7899691970fbc4654ca18a8a11ec7c8917a97b30224308814d247e041c0d686350c6e17446508c4117b12aae6b787cd01e22efc82a860d09ba48fc6be9201191205f45558e909afb137430687cd169603c45e880d90bae179c822922f22de0b543748793069a42046888aada33612a423783ef0f3235fc5564d6f9b06007a5a5cfbd003d0d66308917e81e32d2c3e6801f0d7e3ef4078808702120d64231856705f6053c061913122b1118e043808b08c6020c10881f52085118e22c866f187a1ba482290710bee344483484631acf24145878cbd950631567dd89d697fb27745bc8a4086b309941ac90d117fa2cc40414bfd89be116487590f517f90d6617c8efb19a503c600f8fbd16961f3435f835918aa03c4306923f14fe359c0fa90f7197a19d4649845d197e01b26b3cc4b14fd32f687b911494ff29fc22c808498ab1afc308814d247e041c0d686350c6e32848e9845d17b33c5c2584359977e03c43068358977f18446534b4b9696007a598c2fb16610d6626e83590bd600cc8224b69a022226a5a5cecf0d7e011c1bb8b4b010e3a7c318923f021605da5a5cfdb044a07d46498e3b04912c36746838f0aba14142e84afb8f6e03ac3cd4aab828e4452363c14d1562474c65086c70dc52a966618a1893170a6410148dda08a41c246cc08701160b0476c83a7073e4184121459d945227e42ce89e49197289c4f188ab96122732231c9f707de2f6215acab104c2095c838808281e33b947f18ff91cea229c65e8d4a803f1e2400f807b82ae03c200fc01f0c5a01ea019c25f1bfa1b9200fc07b0c1a18442fb801f1156118c88987cd20aa411c01984a90e3a0ad417683a922b216640a3814f08de42741ba87930c6208ec74f446380f617dc00f88ab0f9a36a488988bd09521664237837505da184475c84630c5e18c43c98e9f04763bf474783a923321ba415a48bda33641a42548907120a15345548b0f1ace0b5c4038c55150a28da455c01f00f6184430685f71156444c3e69055223a411c6d48fd90e3922be179836d177e2d1c1a2459d9612273a15ad069120a2c3c3cd8da8803f1f3403d86110bee462c01a9015003e452c83f8da7120a2c3c2ce82b50e3a1e5c64e90dc8e3b369c483890517a62c3c38e401f8b76007c1768b0d24721de48688414803f22bc3bc8ec117fa0bec26f801e915f15942b385c70b8a007c5678e5f02f922ae03d86110c1a0bcc5d98d6f1d72171c87e48a3987a19bc282806c873b0f848b384a50dd21c84194839c90cf41143028c890cd61492254c4a91441170616b8dd488df271c22789c486b32f4455891b92212174202ecab10b9a41e46aa8525002a017464c829721c90ad60198b691f3229c48dd8aa5181900ce5138a4514a628645258aab13ed00ae8228d54803f22ac46e88df115e0ad401988a3003e219c46c86a90e5611bc2a683ef15f600ac45e40d989be2f44822855d22dd01ee06c87cd00f636a41ac919b0b82411c5f791a3219a1e641d485d715620fbc45689011f56232a2e0d19b1b5217043bb85650ace4804133898b1cbe10543738f950b9645624c5c5670aca05f46698c890b961c841d491b90dd20e743cd892ba30623d22e0cec124ae149690084df17a2179c233890f05a224ac24a43598f9a01ec6d480d906b21d3c8238bef22fa2ecc2b28567240217041f088ad0f6a24145878525219917062b3898b0b9617046be498b85e60e9c0ed8b4b1316415a6bec5650926159c17985d1028e42448bd854300da096c1cf8297042632fa1acc2f30f9a01ec6d48eb903ee159c900826706b20f8488e84dd23721b9c3748721073a))) (q (q (ReplayFast.packedGroup 6 0x95c2f585d710f619ec24a839f053a0b5417981e3209a16fc01a8247069a181484090bb0f3223ec55483bf13be2e2c4ea46059a2218143ce899711f6213c1838d848c0b232c4fb45bf86ee38b224ac01f0d2e021c33d8e6d11360d7e15d88d904820ddc01a43118efa30f20abcd1b147d02ee00f86bb003e1f34188849504ce0be41af87730abe219c200814d074a0ea4302872102ae02ec58690631d1902ee00f8867033e069c1f0801d003202ec3c9834d0b7d1fe65878c948b7f085459281e12102078c60787b5120e24144278b0f0f3624cc18386fd0b7902ee05d801e82af007c24a8867033e157c3b9801d0032055c2b68e910ce219bc2df81d50c72127c34c460584ce0be424a8867029a0e940cf855f0ee6007456786950d2e3e542df848f03aa19d4250c49f0c71125665384a086bf0c4413382f9003e00ac1af8867029a0e9414b821503c10d7e653849505323342188c01f0d761f3400f887b062200ac3028bbf034e2d041af460590ce48fc24a80410e1a137c00b8745121d0d7e00f87cd10f60c4433d802b00ce2a5c12f808706be2efc040906b0ff20f840d3819f05f618142eb80dd0ef20ea4551872115621a64592848e95631df40c98205164a36a44cb89f9147e1bf47358d7f0f3d2a5e1798a9710ce125488a922e952f10045df48ad829e22b45584a7d80d233224a7c4dd0e862b3a45ec52f0a562eea457c25b074922b65d48ac490f715942b3804090cf0e645a38ac30d2d1e3616387548f131c94375863d0e3b1b3c90f87b48083010402186988d8f17342e7814d073210fc021468b891229f233dc2ed15910cfe00b8015067d1996246858a8c6f226c6684607a016162a249d06f092516f64ed82d713dd167650d85258b46273a24ad23f194e381c00b80150086125226cc6990d2a0b143aa44cd8d76086434c44a199a61d1400a44959ffe3a4a249c3ef17b50e7634b821f03b6423c7bf439b86da33321ccc6991db21a5205dc6bb091e2b2c05d4157891e055c56943598a5e14ac34a42d18d2e14cc34c41f788ba3e6a0abc5810d3103662e88c450a02328a05dc48f00821a6200fc7cb003d0176837867a803f1e2400f819300ba055c30580ba80bb017400f860b05a23b9c3b9858d06b23bdc86a858b08fa1df43bf877b0eea03648278e5f057207dc89186c506ee3b6a0fbc3110056459c4878067222a0e7206cc60b0ee616341ac8ef7247e036419f874f04c208440fb4359829a069c00642d180ba007c3b9860b0b1611a43be877f0ef621ec04c85d70bce0b443b985d5029a0e6493480d885a3007c02e860b0ee6162c04c887b208a181c2c6877d0ef61dd4168911d068246b485a42d18ef6182c3b9858b013217540a6877d06da01ec243927480f7042477b88ae80bb007c3be81930ef60174168860d0c22415403d8109233618dc16b839b1a210a6e4828b0f150504261b68ef080f71df4308877b0c1a41543bf87750ee601ec13283590cca042472f829a86b30e7c1d381470b7a172488a859c85a3007c3bd877d03260b44842835923360b5c1cd8d29147e4074529446391f62a121cdd19b210a12a42a6880707de241c7cc435985a21d3c02e801f0ef61df41ac846307fe4474650801f0ef61df488e85450eea1dcc3628495029e0e6c24992010a56084c2e691ad208912563b985cf0baa2b5429584b088c7007c3bd83590efa0b443a7805d0eea003491f8462892715143be917b07b61e34258446386da371485c89b719424802168c01f0efa1dfc3bd87750ee60b4418880d908c60424163829b8e3e0a6c487839d9e36456206cc77306221dd4006923f028e48bc06c911511364394900431180d6179c6aa4177808e0ddc0bb42d180ba007c3bd877d0ee60d6418882d1223a151483c84dd0bce243c56186c50972011c2504311803e1dec1ac805d0efa1dcc168911d0a8a41e426e85e7121e2b0c36284b9008e4202168c01f0ef60d6402e877f001a325c3ba877306da37141a290790c6a0cb4701405d803e1dec3be877f1b5201742fb860d0c22444c82a88bd00f6411c38e407b87fe1dd477782651db22cc41a5834306de253a02ec01f0ef61df46d4877f032601743a78bef210a411c254917d115a0f841f78a83001a48fc8cd88fb029a2f4c1b6807b20ae11a4102868b1dd10a4e2278a1280f7007c3be877b0eea1dcc1b68dc5136e480426c84cd08ce111202ec01f0ef61df46d4877f0eea1dcc149805d0926125403d8bd080bb017433284630212119c132871f05320a6c1688ead2365017691f8bbf0a4a01741338cd3208a01ec76c91ac8527007c3bd877d1b521dfc3ba877306b201742f5904504be01ec88e8867247e445444d80d9228501ee822825f0bd6179c2eb839d09ba219c88a86e4803f007c30580bb0abe240400f860b0176157c2c5807b08fa495c760804283ef0be4894839f074e0a4c7c9407b803e182c05d87cd0abe162c234807b10f6175c0fb83110733411c8cd83990d8e291c7648a3e8d8f0fbc363439994a642245a541f7803e182c05d855f0b1602642ea814f10f6411430387cd00f611a476081f72402466c54b86e70dd21c845a58399148e286c7888a3e87330fbc1cc4b4b943229147888a3c80f7157c305858b1d8201ec23e9257008501ee2af8ec10c16162c43d8099208a17540a78e250872) (ReplayFast.packedGroup 6 0x165c496899913fa289c4f58a210d4e35aa6a7ccc10f92165c5118a2713d62884353913d11ce2c3c15a8b7905da275a6a5c4050c1e1f1a15ac60f181a32742eb83a9056933063e480870116183c335874d13262c341618d4b1f4e411c6608a49144a27d45038a4f1476153416f8e350c7a3802660d0c90b2e24b44cc89fd143e27ac3558d6a921f40ec622840b09ba33046a7890e9eeb325c0924f5d887e123a19bc0df066d3b467f789568c3f02242af848d0c3e133c7ae486f90de211463f4d018abe3f2c299858a994f157c0d381a31cda2bb219fc013067d0ee66c49209077125ae4b5908c988b40ec3a0840b1da12f1619284031222329c5e24ba994961a9c84a422583aa08921c4cba916e9046609e838881b300342e780d90ba231143bb81190a0a0d7c68083a683f31e1433a81f906853db616c89f5217a496c62683e30c7a192c33f4f478816328a78dc785174219d40fcc1f921a52af63c28abc9e2f053420383a09e271e0c0ff81bf18150a2e145826a9e2307fc1b8831a90eb21d44184f0d859e1bc43b14ca385d6328a77ecbb104363ba480685409dd3086c8134ca381ea328a76fc21b20253b3e14083829847165c4b24ba98d7a2ea4615887a958f308c5638a169d9b285c2288a3a915b157c6418721011622b4041858b05f211a477d8a550d0536162ea8d850b151eae78087ab087e162a764cb0f10c20ec47ef47ab81161eac7068082976b23b44728ab7151e2fc419884691769308e3558c2286871e14480422d85d608b41a585670a0508b61758343045a0d2a75cd2371bb61fc41d684209d4b0eb43f84d4b80361a742b2843f1e012bfe57f8d4a9d271aec4994e7f8432031a34dc6bd0d3539de043808b10ce40ea650cca1140d39be10d8f809cdb36142ea4e3b84d61b2a717c04704853836204821d05ea0d2a2aec55d1ed9380e51e8b57148937ce85e8f469bab1b0c7d94dc58812405a6c2c52b087e3c326bfcb1703461f1a6bec1f90ced0ad615a8e2e9af7101c0a68df29adf1ad44514d67a46637e47b64d5b949618f451e4d5593be32744f14d1b979e3512664ca451406304c4f84cbd9b1202347924ca386ce0d12650c9f5174e494a59cc6a7167131a658a806d0f5a0a5c3384c5386e23a22628c409127d2ce63588a128c3f187c045848d15723fd459c4c4182963c3261ec7ab0b19228e1ac8c410cde43dc4514c238d6228425d4c08917512b1e3568a3a8cc71aac51e41198cc604622cfd047161e230c61190cd18a62b1c2cf4c239496384451e4c0f961e21845418bf9a20228225f7c3bf15752efe10c90268f5745d42718f0d00d21eaa34dc2190d352ea63e381a31e1a17545b4c43f0d292d2e247869495731d2c55c4ac985ae0efc5644b399e023e4445e92509663380c1a54b0d88121f1a56ac40b08124512565c3bf23011e7e1df879f05ae0d3c6bd4ac99af61e7a562d1451db2445a560c845081a2d1c76f4ab186622ce48014a9784e60d642ea494f85e22b22499c7451ced243e3a184a491f3086c1b688d99dba31aa230c2d10906151423048cb86b210fc1cc46f38d76086c1b680c70d322b0c6348c6a8d8f1d14373467b86ea23e2335c4051325181e3a584890d2917263e580da8b8f2f5c5cc45bb810e020417d835e8a632fe43d944678a16119a1cec3ef13ed09ce29885350d29036e3e680da84af28fc3568a1a81b7095c05d801f01b61ddc2b2855f0b8e09cc1ce808703560e9c0be81db0eaa38321cec01504c20e9c43382c70d72123c628427381b6007c35d887a81b7095c05d801f0cf609cc17c87790efa1aec17c80db010e05340d5817d0eaa0e7206dc2f910ce005466882610b762da406d4273803e1aec13945bb9c0e1d1413286e70b92137c56085ba8c0b1e7437e90ba86bf437c1d34273803e19ec12b80bb0c1618441cc88670c0a181c24a827316621df45d98043087219bc374835f0c6f462c840435f8bee462c1af46078e8a09943738b3109be010a302c6111b3e004c0204273803e02ec3088257223e042413945bf949a28fc2decb8b1435125615e82c10d2d09ce05d9047003e184412b911f10ce0e6433d8219018e0b04598804308fe09cc3ba860b0bee1e4c1bb908106bf34446b3831284e70b047ba835e84af183405d410b8cd6411205dc01f0d76007c05d810b046f0854168410b82161aec00f410b8f9a007c05d90d30cf608dc289808906f616a416883590b9a17542f39045029e325c04286070852122422286950a521a5439082730bae081410d810b04ae1de42df82d508c2308c514849313d5118625c822f0f25095e22381930efa119c25c817704ae0efc840431195521974182880684af411c10d804721021e7447d88fd1552213c46390dd04ae2b1c31e86f30cba079c68889970556094c4238881098e013c1f783f312b201e212bc5bd1d9908de4a784dd0e861fac869905a8177007c35d80ba81b70be40ea81d70d2e1e341cf40bb84ae1dcc00f80db01761e4c3e6837305f208540638755057632443c6823711b1095e06d82f90176007c636801d1e1a053400a826105f219ec3e68867073e007453e84e30b9a17542f5814d0c6d036e00f86bb0176007c43d84d90cf622b480580430d8e10e421f847f0bd6411423085d501b6021c433821906221f3438b9047003e1a5c15d8721208a)) (q (ReplayFast.packedGroup 6 0x285c391897912821a7c36190231476336404f4471801a25044d68a4901b21f245278a2505fa290c25782d713c20b7c50382e105c60b540448979045a303464e810b00c2175c1d483c10a5a1fbc1d1883f0fa607cc23886070d3e29543c285728c0f1c8c3768bf111762f4c46188d301e209d48ee44af8e46190c2a686ed0a2636444038f071176234446288fb0bca178c6f080f1193a38d42578de70782434c3b287ef038220fc13a42fd801a29243e48a4f0dda0364307874b0f8e0bf42018a071c6a23ec554874b1dbe3ba44b14159830a05646af42fd81b20bf411b80d90c0e183c3a587c7108a003486988db029e2a5a17ec00d0297289435e915081b308b40068d451492183c3e48a4f0dda03643d58ca7025a35fc0d0814b029a2bb4503900b182631944fa40d9801a29243e48a4f0dda08b43078a250a9a03645038e3511f60bf452187530c86327a17ec00d0f92293c52486ed01b2281c71a88fb109e0ec41168d4511ba0bf255cc9e1194642ca46ec40b043640347f589cb13c2228e16c8b8685fb19e400687c9149e29243768e3511fe1fa447a88fb17ae213c512854d0c1e27d47b682df174e304c4f08807139604b41b8863d14763e1c55c8def03fe228c17e85d481b30034512854d01b208b40068d45080e183c6ce40d9801a1f24527822d1a8a292446e88fd118e23ec3078407029a1f1c3908ab901b228ec31e8acd100e092c16a83a6957323ec55486b70d7a258e51d8b8b142d21be4de85c113a5187e3078ec8895f183c25743898b2e299c510400d90de08b4307800d0abe1eac1c4861f1572157c3078a81218d187e3d5855f0c1e053c0a6833f115a258c520916913e6296c29984870902010c5338c7f142a239c47283e111662a3c2c6885301be28e49378fed13bd0e26006822d07121eac2af860f0c3e2ae66bf833f1327183c7a591888c3f1eac2af860f0c3e473c19f4389801a183c116855f0f56053419f88ad071221ba4b1c60f1a010e268b484690a56120489685d7181a23ec5e985a114261a9c5f8400d97ce00344378795045a183c2cb89fd07621bb464e88fb11fa2f5c5e98b3511aa16942d089c1141a0e240108f7f1f2628844b183670d4e2a6c8ee820505963b6a1c4c5a1141a16944e08389069a0d741ab89d713d63fac76f80470d7a2b521c4c5a1141a16944e089fd0c1e298c3c58a1f0d3e3bf41c48ab913d61f047f182df182606ec4c94ab5808a1d824c9cba5025a037c0d6400d801a2f9a085c7031c810036085800d0a2621bc2cb892d1442258c2d086a70dda2ad41a6835713d6100c75d8205242a264a55acdf114ce2c446f349938c1e48fc6068c9d0bae0ea464983a28ae741dc87b8de882170034437822d0c1e1d2c7e58be70e9602242cb89eb0b420d5c5068f9f143e39c42b98c06801b08b4307800d0ea6438420387c6801b21bc116860f21c2101c0a6800d22823ce40dd8d8b0bae41140858d7b0baa0bb452b87950b2e16846038a0d1ade287a46ec14d0c1e327460683a90bae3c5c3bb85ce90df08b430787c911ba43243d58d7f1dca264c914886e9327183c6808ab5198123763e4860f056a157c5fe48ad891a45a215ac7c921910366307800d0f920364451810b0ba909b6376860f161e230c606906512f508b6043860f0f9208b42af826d1492293c37687ab025a0ad45038e35182623f44fa88c708122c344c982c514863c644bd84bd1e011eae2af860f1b090ad613687c9149e2924116860f080a19ac63f8a4322d2190c23482b511f62f4c5f886a9115a285a15ac2b5193a0bb477a426d845a157c043860f04da102458682c51e321eac3e4822d04da183c2048993161a0b1475d834d05e648a478c8dbb11ba39f25dac2db03da0c3a46ec2b511f6401459a916908fa1e2c0218efb14a909b611687c911ba2ed460e826d127a26a450289f314b629047b18a66978f037c5a0426d8dda30f432186a7178e22ec1364bc7961e2f1c88284bd22d930f62af860f199204b47369168983b157c045860f183a30f2621c3b113a52ed65258a0913ee0b7c1f18357188629143538bb514cd310e2af860f17fb2a0490548dd845a157c3e4860f080a19ac63f872122d211a466088dd127a25d44d489f314b6290453386a711ce23b45788b0f109a23543b690851886191432380611d7a0d0c4ef83bf171234245414af18d062bc489e48dd8f92183c335822d22d211a466088dd0d4e2fc445d8ab7161e23b415a8a6705da295a46ec7c90c1e19ac1168405247e45a42348cc118fe0b1415d855f13e22ff41768f59056a0f2447d88dd166a020c89e8fed14a92ff64ee8bfd077e169447d89c7109e2cd42d08bed227a284c0f1869f1c5d330652589f7148a1a9c89e8af117e108b63e48cc11a96353c1168f9100a227827c8cf9117ce3e4e37692191902239c5878e35228e32727c8ca271496282452289e30a9a3e92116c60f161a0b142048087011608b26a7c60f1a962c34160840905e642e41d34d4b99821f246a78a49144a27d45218a4f0a9a190c3768d4b140e0b7c7008e349a9733046a78a4314921c8c3e48a4f0dda190c4fa860f080a48fc6a58f91056a3d6447d88fd17fe231c16b86cf13c212f474683c90bce23742e6808303e641ca7c8ca430c860b541768bff13c23e0647d8b789a9f33043e48d4f1eff) (ReplayFast.packedGroup 6 0xed4693834f197a2a1437e8e8511f623d447f8c13018a032c06480cd1552213c42f87e9139e2fb489d8b9303ce19840d78b8b065a286a0a5c36d030e036c693837313ca27e41bb89cf14160eac584814b1451061e1b989e506da27e41bb89cf019628d43e68a53077e176c8c0414b93ca27e416b89cf01b6282c1d58b8710962a3c5e38f08822b1acc1688fa681b32f5c0b240b983ba1ddc16886970e8a1b646b08014815f281c74289e0813f06240c3833080a318bc74e402d808a07ac4198894805730ec51f40218c7a1bac83d8bc2801b1f2c307800d013e00b4044808b0e8e137401587c90f8e02bc136840d0172008402889e10482129205cc00d005a00ac3a387c90c1e022c3e38089017100b604f82b5001a183c016891501b203cc08a87c11a8a014455c402d813e1f2452782b5140e27d41f182df05fa3514016855f1682187c06f80f710aa2e94077c355139500b604f87c9056a293c077860f00420bf46a28a0713ea0b7c1f1800d144a01444f0802d0f8e246c0cf8855174e32844e58a2506563e0a016c18307621c840a58a3b14aa2f04016414b8ada37a2016ca43135a25e44a08a3b14aa1bf401640ef85fa0ad4006860f20763c145a0809f0f920ad45038a4f13ea003416f83e30e82246c42a82fd0c1e40ec6ff87c51a8a28945d389cb02961a5c10282151cd621ec48989e105e203ba0a5c09f02950bf604f87c9056a281c4fa82df07c6293c006860f010e1d243e3891b10aa0bf4010833f1682037c5d2834d06aa2b044e5804723110cfe4fa8a07144a01445d389e113963284560832b808e454217ec09f0f920ad45038a4f001a0b7c1f187490c1e1f1c3e28087168e0a7c1d8897912821b2473b919f204e428c34f86bd14763b34374848f18261e6c2af812d11f623d42e78aa9187e217c2eb865f0cae0e0c0e4876b0c7e36f42bb884701461f7215ac09f001a0e3468d4231840219c204fc00d013e1374015823104db183c2af837c846300343e4809f046209b415a82fd0656239c5878e350dd21ff2195c02b0c1e00840458089122210343e280af190245041208465214e151464742fd801a027c01591e2856b003404f87c9243209b6045802b0112183c3a38911017302e42064231811600ac0448911081a1f24118899305690906015860f0e8e24443e290e909ba02245d087850ffa1fac78d85670cda41144b5423180561d1c045860f01733ba4487402b89ba1d1c3078acf21a600ac2ea924d0461027e006809f0172045630780f30abe2d04080833e8173183c006809f01e602e406c802123c60ad4120826d05aa0b6408a834d05fa102c1a280f521650bf677b8d0b15fd045653388e7161e38d437486fd0b2e3f8c4eb8115143d09b630780f304da0d741b085971fc6275c7a389c084db1a9c1d8860f01e61b242d48a6711ce23bc587884d10c21fa471a8d8900c2363c37486fd21c2060c2cb892d143e0ee440b883f022a275c55d83070192498409e91c28483183c06c9218845b0b3c1428762822b2e843c285650ace263c33840f38e922c3206cd03b0812311205cc60f071a2f1204fc00d01b21f2404f860f004216a408a855f168245d426f822d13ee279c4f886a704823bdc3a48c7f168e0ae40798b0f163238d42eb86e90b9e464405c88de81e7239c0798a668483157c30780f7034242bc2e788e70bae3eb2079c34d14ae3ee4123824101e607cc01e422d8b521f2404f81151682037c2af8357045a09b416f83e3174a187c42a426d8f92027c2d481151682037c11683570abe24944c88a030d4e299c47388ed11ca23bc4598b0f156e2a3c3f4826d05aa0b5c1708f0f0216018417e8f251b1a2ca445f849685fb1db41f0832b175a31fa136c35701be0cc41f08c7f0e92223c07b90a8845b0d5c5228a0914ce0b7c54841158d92432481f811506ae0e2447787e911ca2a3c473886123c60ec41f18cbd189a2e9404b8383070a072c053866081b3003430780d90abe2a045ae809f0c1e157c540822d05be4672116c357045a183c81d83e10e8209b448d885511ce313489e82050d3e1a5a136c60f0abe2a048ce422d8c1e157c54087c92415036681f800d0f92027c06c90c883f31adc6f440d981b2045616f91e281b30d5c307903b07c21d042cb892d133227f448d8d6b10aa1a7c08a8cd6813f0e343128bcf002e3bdc009804315da4382006c09f0abe003452487c9149e03648b488ad08d212045218a1704da1aa445d8bf0813f003404f89f5128226b452480d90f92293c51282fd148612bc39186ed0a2625e42d481f911f623f45548bd3118e37844bd80f1142e07441168a0700a20b9c4f0857306ca37bc51d422d801a25044d68a4901b21f245278a2505fa290c25786ed0e46027c4fa81f911fa231c07881d1049623ec5e98de1142e25ec55482d50a26183c2d4837b080648fc1168a3b14fe084c53a422d91aa1a8442b80d51d7a38f4861825283f300343e48a4f14921bb406c8089045a2de46068e3513c2175c50383650a5a43ec1d1409f801a25044d68a4901b21f245278a2505fa290c25782d713c20b7c50382e105c60b5439186ed0a2625e42d4847111f623f45548bd3118e37844bd80f1142e092c04f857314763e1c0ff87ab1d1a11740fc47ab9d5a499a303c84704a515ce35088572046336471e409f9bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34a668387788a570e7c1d284150346374c00986270e8e164429586e69a4f1df43bc4aad955a2dca683c5630ac202025f0c3bf17c103861ff80e0980302240458412911318ec225845300522f4c2a78b550e56238440392230f660734482890910ca230c46a8dbf0b663664055851d0fb2210c44484c90dd630045668b8504e90c0e0e686a10c7617642ee827d0fe6382441c865b1b1a0c0c683427d8d424364380827c9a0f07346c682d70602341c1064a999c3a153c35684510c9a1f2c3e68a53048225144d8897d139a2914395863b1a52241c5548bd3100e195c32d8e03038e1c0437f846b1a4e177404d8a991b19349e40382d508a2193468d8d2722e534a63d987b50bee0f841f78b211d6d349e5548c3f0cb615dc0f180c518650a4e50c82931421346e5548c3f100e2b6468ac3050aed10561d2839f03461052689c72b1ca9101620384050025342e2ca89d69523365c5958e53070a0e0c0c88277152229da684c01f148e28d44e78a3f0c760efc2ed8e210d423a8c47d852d00552c062b28b009a03099c92f4cf78c8a33da562c00d1386176c3e489cc85133f6c0438ac483e307c414491ac99cf293c8f78a5099b3004c10f8fa90e8a0b22664c21f19221a5a65ec48b1229246e2c7891b0b15329e0ce863898ff42cc63f8c79197a329a660c9cf0e4a272265ec5630ac2020435e8a6a994f31e435e8c7f2166245648a858a99431ad464fc2730731323e35b8e8899031dcc3bb8e6498ff42cc2428c79a00a272c2d18a16989b1e645294c479ce624d2622c743187b1d140094c3b8bb628725e7d00b0d3a2f3c5a34c1d8d2e0b443aa4bfd8ace15940404bcf8356311a5e4c20f065d2f1e3cc85fb1d6113fe27f86e0978b176c51a4bc19b42164a5d6c5fb14652e961b68e1c973f165c3558a1e96bb27f416f89ea969b0d9c67a4b4b8e421a64589c20517b52c4630b8012961b153c78343dd81ae0f7257fc409081639bc00942b7909223d2020c371008e1b0c3c281ff18a62d3415b867505e211640204aed9dd2244410d8bb11586069c1a3848b20352b560068ad50dc61b847a8806b1e9d2b56006870b0e1a3d3c7a886e6958318a431380129573089c33a4a95806e00e44d38958952321043ea8139238529fe30b810294af27e472a89ea935f102c009408581161052041c451137d020604280830102004a4cfcf770829264e02389ae914f27cc5c589ee914328443758a149043042c3f8479196c61cec2908688852b0a54169440d86ba0592144c2890485010e54587ac807b2a2463c8ea2802f0fbc1a782d70819004e0bb8015002e004c01e8d0b00863f8c2ca85991042229c3c88d131da91e460bb80431fc616643c848118bf62f72021c1771022010c41085a30f230ddc4534043802e004c00a81771c4a010c01e87910c5e12e2408c017002600540bb8bc90abe267c3bb8e25007a3bdc68583471cea3a2c3e686311c0a3b9409483ef0bb6229c19485a31142333c410417782ee005c00a80131dee342c6a289930eee204471285f71d1638143d98c2f120e0d3459a83471f8d264e00a8013002e2f24408d0e11a8905de4c98ed302ee1a9c6a2417793263b4c34f8015002e004c021803d1dee1a84354881110421df425c8fbd229605dc45385991fc618bc71249938026342c00a801700861a7c34c464980ce097c7b045578aae1924438498f81be17dc3364225844a09224bbc08f12e7012411f496b8a5212e24b1c2eb1d110c8e1918a0905be27da48dc58903520e6248ac273073206a42c7491387523882488cbb10916086c35b82d11dd23c6402082f518ca3bec8ab473789861cdc367490f96261e2a003c00701463f0c6df88df8a3e1322239cde508e50f2e0ed82ed082a324c1d383cb02a5237647a8af512dd236e1d78ea4917f172451a48af96d20d645a548ad8aca159c020821519cd223e5eb80e890f734a4006826c90a70e941cf81a31cbd21161f0839f106b349c4b99194906728642288a3c8ffb176c19447eb87de27b21bec37d144d1f16131890717ae2e7a312c9d51d0a27ea154c2d70c49044e4f180c5149e0d7450482d907560c244258a8f13ee3c24191884d10d62bd44be89450f8a28cc1ae82d907560c24425885f07c60e0c15481cb220204d409b8a8f1e12029c426886b10a22e4c08981b71046209c41a87d30ab6083c32287708f8b0f8c4be89b10b520034529897f00623914595857d10091eae1df8e488cdb2dcc1f785c7120d18961d58d151725187e50088e11405183e17c88ae835f06bc2d08a5081371bfc04d41af89322aa43e6825714a6168c4e78499005628fc4298a470d76061c0d74573840201b22b6c21b15c514b6427810d0b822e1c4fc82d914163ef408487731a223a2c2c6858b0902455a257c46b08da29e2215c42b08e909f656b8763134609f46c644a58eee15842c0831a88e31dcc3ba8cfb068e0d1430b8613168d11963258870881b0efc6c043a38eea0e3635d88f886fb27ac60989fc867f0d64271433188fe116425a432b8f0201b458a8c6e85fb189c2c542b594862a6c524426d8a9e153450e4241895228a20b3c6b50cdd02960528167152907762a78a34835f28d41bb87cd1c3a294c3b985db0b2a25dc5148e931d1640aa0c3c14b0b52007c06d8e1d1aea282c3ba877b032628fc47c8a5313f2) (q (ReplayFast.packedGroup 6 0x29a415d894704e10aee534848d19f606ac8858ac305ea0bdc5e74271a016162463242578356219a11bcd430cbd080e35d836d0405061e83789bb06b6274206dc3ef13c902362a284b880bb007c02e81870e4239fc35d8b750d2e1a5410a847f01021844046405d803e09c473f825700ba007c00680db00261aec11b90d306ee18341ac8a970b9a45d484f8e2c84af01741bb801f0d7600340448257115a06ec3088e8109b239b40d08f7484e31c840c342578abe03dc64d418780ba007c35d818707463afa0c3c05d06ee007c35d800d01b6061c70e800d106a1f3482387730326098c482859f181e12f409685d50c5a174a115c8811691080e4918b810522080a02ec4d3003e1aec00680db0f9a017412b8d81030e411c138822b1ab628248ad8a271f6e27da115cf0f0456032c1ad87aa84e309c44e6425780ba1f3482384d3001a036c840822b04ae09c64e78cc11e5a26f212bc0cb0b460d6c312422b9a66279479689d280bb01742b3801f0c162d043328502811b159c00d80891881017600680db003e0aec47186f30d76118434a847f04ae031c10284d31e1e1f3402e8a4b139a27dc8bc89e30e4a0d4202ec00d01b60aec00f846111c61bcc35d869508fe095c3e6904709a6017441a8d4b16cd017626987cd208e1c5c00f86bb05760c5c00688e3003a1bcc23080c701b61a5423f82570432367c138822b006a34cc1be8249059620d4541805d011a39721becd331e1e078c14eca83077e0174601422b801a036c3e6822704560f6441a829d208a1744096837d20be352c8908d3288c3003400f82bb11c61bcc06d84d30f9a411c3908461099a11fc12b883504c6241c4828bd7161e45ac8668a831885118600f86bb062e159400680db1b3e1d54044868b1e06118423390c50ba11bce00f86bb001a1bcc5a88089010e1d52471c01d0d76402c1eb84cd0d32086c4714b6986da0e8c70e42bb803e1f3482384d30d7600340408237042a1a5c3aa82bb0f1a021c00f8081042a1aec5b48ae3168200d4081836d048d2da600f86bb0102085434b8721001a036c0828c65030e20d43da8907120a2f5c587916b1c6a2d9e82f89fc89a73a0400f4317801a134c18b48cb803e1aec19fc00d030d095e5268a0b10f627e416f8257147e00ac8254317862e2da419f43d789161a5218bc52f0eaa2d9c04388ca852f05ec14b831707ad37d600980f70b2107c60f88d070eee0dbc888488f911e19e40f88df50ac2341c3bb87731a120ddc88887cd0f96466a6fac7cd111e1dcc2a58d070ac23b2433c81c11a121f2c8b98df508c7294c50d81af08c628fa6fac2d70e560d3c1f787b517b6241c48289090072213c4038b0f11aa46f431d86451b3237d451e488f83e204342af85611a0e1ddc3b985791a12362c1bb8a3713ba28b45098939134a25c43e591110f9a2a6452389f120920efc88d8a8507de005c16b834f132e17fc30088fb0192223a76ac7cb148d3a763b98e1c9a131b0481842b7856e16d2664c3a71ee20e7a0f8c1f10b0a185c68487cd193e1584683877320623322684c6bb1a11226e2af85631a0e3ac47fb817d1ee232220f8c89b03e2342636087cd19931f2c684489b8f9607c42b08d070ee61f343c990311136052a53ecd070eee3e643da82670e421414042871891373b94555452ba3d629120f8cef70f96157c2b18d070eee1dcc74e86bb0f9a1e4c1a69033042a031c0a5872103e21e343aa84951992078c44d839f14f907c66838ef70ee61aec3c98215018e1c843e5814b0eee00d40f89033069a1f342b18e9d0abe3a4c169824303c6075c44d852b14fb211476a89cd13c628244fb8ef3150d226e53e8fd511353b567878ed51df6176c76f4efb926225a44ce8fdd13b13b7e8e888fb11ea3b54554884f15ea3b7c8da89d50d5a1bf468e4e9d81123a7277bcef7071b1ddc1c64ef78f961f3480a8d09955644e48b98aab1a123b962d1829295572aac4e74e158e0a0f0470a4edf877e2e1c16c8edb8b4627ea76ac9c3137226f42ed8b5a9da718ec6ef4ec98d3e1aa4350903114213ade29985909c9f0efc7274eb19a0e3ea42824ead8e8e1d240094ea5a14212345dd4e9d891a040c2c84aa18ac2007400d8e0b08fa0db42c5858f03522a82709c21515c5238e70987550112238a709d0251c253a2e2618f969cfb0afc6ae8f5d0d8d39de4dd85a313d139d650785a31385398e1f489fe8187030c040486f90de279a0efc1751cc60e840ef826a81f7282c16c89e4807f03ec01f4e6f944217ec5164dc19b8228aa440c6b9090a2a0429a891a8a3f147c1298847110201e430084ea9ccb28548f08e529c831a7c0ff86729c5f334c6834e25803a3f32702c1ff03f22c543d391fa9bff341c5d94de785de0bc617880809b3b035c1b3831c84631c54118449f893e417230dc6190c3515ce2b9831a9b171aec70b461b8c36004a17dc2fb01013626133866f1a8a39447484d8582e605f2347c01d0032160434786709aa71e046a94d818d7a0db41d187929af71a8439692350ec135be31d8641041d208643688fb1e4a01844104c958f6a265c48285db161e32545154085811202126b0c9d913ca27444eb85fb0bb63cf2224c7d508921fc26afc2ed0749353e0d78a1a9a973cac3da4d458dc614bc3724cc58e863312282c5610abe1b8c373850509c1) (ReplayFast.packedGroup 6 0x26444ae831713fa1f2c3e683dd141628242ed89ff1682037c3b589e7106a0d3c2e381648ed7043c0a188f8862f34e408787cd1412176c4ff87fd13fa0c5c3b58f2e90cf180c59347fd890a157c305858a8ed70c943188ebe862f176c4ff800d1416274c492899112ba279c41a8f0f069e036418b8fdd040a078c4de837714c1043e3fe88670d7e2bf43fe88670ed6333c1b6810e90df2dbc4e948678ed62112087c9bd1406274c3e687cb021e465c50448459db626f2406ca0b13ce24944c8895d106a0362087c9e7141620d4395810e8ffb280c3e588f30e191f166918e828ed7280c38687cb231623ca2b8c1e70ae2126a3aac72b10191cde10d815506951c5e6838ea719f6085c6d0470d8f9a2822379c1fd18b51b7630b80f716791b1e38083bb03d2378c546468b87e6318a332c733237d18c63e589e70ef628243be88f30746280a314c2dd01920c2a2b8c76b0ede15c2312c83b041d112669786590cae079c22445d38d5627ba2e5c84f170d16ee0d48ff2855b343c156427d80b209f206cc34f01b1167e19287c48b130b5c55845818c7635ea052c0250149159e6838bc085530d3c15445658c762d4a2b1c1a51afd140e00e8d0889a7007481844cd86b62f8225fc6430e6d12862b08c82892b0bd48884493829216ea238c6a121b111861758d9c87bb158465e40e185e6038217bc2eb16990556532814385ea0552040c143010105260a4808081ff03fc04040d181a20202069c0d30101053e0a78080817f02fc04040b5816a0202060c0c1010102de05b808082ab0bdc04040bd817a020200dc01b02a9054e00d8152803300640aa43558032054a081c0190205041600c810483e32e840bbc7771a0e2c8c68385630eee0034080817708063aec0ed8f73192505de0bb8d0701f231c4854810101f2341c4db8d0708123f9c2d289b9138e0eac1ae87c9158a2734353890e82ef341c07c8c7103e2161c08085610ac61ddc4e589e106aa032c50382d906b60eac184884b109e217c47d817707c20d041c1824b14e905de3e387c902ee40621aac00d064a100c4818cc883e3333c0f842a78b22163c31486271d610a761aa80cb15910a6e3c28e8e822706043868dfd0e161c245278a450d4e0a6c153878b0b4a168447289cd14322bd454781bd1976011c4f18bcd13ee044c0bd81770c2a0a720bbc7490e8e05da14ec7c707c22e6406f8b1f1d6216320bdca531cae0e743da4113837a011c5e68cbb0c2e03dc2c8812308fa03440bd8751053a044a153c36106ae0d744e689f713c6035c55e429d9a02020214dc7090302249a112c04714d9060600a8dfd0e1a1c243748b5905361f2c0c089e31466289c52985fb0b2a286480a89f70cda420406f81bd16490606360877d053a0ddc75f81bd1ac20894023911303021cac54188f515ea1ed41f78a570fd5089674f808705a608947ed429da02a358468881810e562a0c47a8af50f6a0fbc5ec410f821e1ed214dc77d0d82385c5ac80151bfa1c24374864d0f96321c80a834d029611c43bb8d07038207d42498461053a099c1ee829b14f90a762308f0f106a465c3cd829d11f623d447f884f17ae2bd43f48c39152a108c21081ed105a0a9a249c9e3148a27dc72b89cd073a0b5c24987b5040a043c0f083ab04ce2822238c77d0d821f2c80a8709190e052c70b8b5908e22a842528835092a282429589e313ee3bcc4e6449596b240543be86c11c2e11c455084a51e1e1f2c643814b069a00543748495004e1282252c2fb0ef112862308835232e1e6c47d88ff161e213c5eb87e9160a21bc54a923720e91256374801516b21df436087cb202a321c0a584611c2e1252238c6c10efa1f2c3848c8702960d3480a80151c2e2d6438586e908e219d40f184a108c2125624a8d268943278c4fb839d22ba0b5c6bc4495a02a0b5414e446181b61182238c45f003610e42c58a7f0b1d119e3d9897f221d11864ec8d350ff90e761ce8a5281b7036c4e843dd87c2361442242f193b23a144ff4107916e041a10fc2fb074d06e62fd83ef13d5060652289f1209239bc79e41458f0a31ec7f682f0822b24cc1e540bb828a020200ac015001a1c243e740b983ea46c200ac70d208a02ec6fe87090efa00542b381450b9e253c3bc80b50c620f640c040158e1a411400a808117a2137c6cf801f0d6612543634015802a1df43869045017637f40a0801f0d6602e43bc85cb07ba1d0c7e082d0802b1df438690451bfa087c2af801f0d6611842e884dd0db222bc6128ce5022a075400a867503721282230c6110c1a17141eec0131f521b1a10fc70d208a174c2e790791e9a1b643058013003e045600e821f022902ee2e480bb001a182c86b80bb0c2218346fe81470e1a411400984610c161c242fb83dd124d118623090d10ba511860be8ff7159d0f7637484df0dba0bec1d383a507c20ea457d40bb801a1c2405d87ce85f70be417d43cb80261d0c5ba437d81f211c218fc7770ac2341c18f84910b2203dc0098eb103e6324218fcd0706ea0df43bb83cb04ba075c133831f07ba0c6a1e5c77703e607821bec08b0112158c68385610eee007c2c081db0796129468490c1075232547438d4522f90d4625f8e4281b30364735430796c20c1a18bc165077e32da15dc6b9090a2d2c5a4427186de03e4138877715ce341a138c36f19f6))) (q (ReplayFast.packedGroup 6 0x3ed2561c2d910e20134426882f172219463288db8957f381c0094ab195de1da254cc64115230b944014a7b906207b2111c0f90696319411180131453341c45b48dd91ba3a6a4b5c3ef126d06e63d981b90f6922fe1208dc11cde17ec2278a3280430084444890681d703ac75441b983721faa405c5db145d1f5e2a3845d097516f6299896a867f256c3848d230cde394422e84590116388c19f452581ee2c2a19fc6e30dca14bc27041dd873e10041ff8012835f0fbc5bc80eb0f6900f63e687d711f62f4c52681dd145200f40d78de1148e052c6ba403d94361f5c47d85bd13ca294c1df852d139e077443d8a4d0dda2f4c2ce86c5067e011c51a85db1b061df451f863d117e0e8c52386a117e211a401e41dd949a294c2de89e50fae23ec53d8a3503ba176c2928a1b1522202c8c58a3e9017294c376863d1b06052c1be880b13f12a4652989e5139e0efc2964525835e462c2924a7b93ca213c00f85c90ffa043c07d8a1b076a06bc8c59092917f3e2c4fc45bd96b20dcc3bf87d711f62aa45268a3f1c1616f23ebca91149a1bb43ca88bf189916763e5862314f6167452687290e4e2a6455887d71d0227923ebc7cb14521bb44da898116f20efc16b834f11f639245eb8e5914ee25244c0887b0fae201a558c6230b3a2ac453d48bfa39a176c45f4ab18f9627e46c087cb22252a6631187cb15231f345294a7f95fe3faa2ceca7b0b3a35d453f8a7b0b3a188c3908d730f261dec0c987cb149a286c52981af1f0116763e58a7f14f61c845a4862306ee167249ec1e31c61188e49e917d14fe1c841bb862307ae3a744378e7f091a1a5c00982150e7703f45854623927a1c943e68a4b22fa288c5b4918b208e017439d8a9111ea17ec311493da2fa3a043d78d330f5e330439287cd149645f406589a9127a25d400b8b6913e52a5e1f981b320052a463928a2e94ff1aec53d4a7d998e291a53dca7b22fa3b5253dc7cb198d29d65228723149529b672b8a4494d727cc5f889f0885f15842c5858f0c2e10ba532c6b30cdd298604582112085253e3928e10928f1af45c049398d5230346028bf08bf317e42fe87fe921b344c5ea8b5492071af45a848598e6217fc617467b8efe19ea3ddcd2501ee32842c545ed8b92043a18fc5a3137108de7238a4a8467462c1198b6f0d7608dc2e4823305da2dbc34f87cd06ea04343e58717233614ac14983ef0bda0c7c51b8e3f192a0ea47d58d0718d90c7e1f785c9089e1bf482483291e7a45f42fb831f120114ae5298a3f148e00ac51a863b09d3176c751423784662dbc34f87cd06ea1f2c08784e9003e1c5c8cd82df046e294c51f8a1b148e28d437e8ed2846f043c3e584e904661f341ba8b6f0e2e466c16f801f0d3e043414983e90bda0ec42958c950e5628dc4b88939134a28b4481904908a21bf4320863f11ea446c11b8af510be2a4238bc4950e2d17b63e68579147a2a64519452b87d20ec464a872b146e412479a44e984661aec5b742338f9a385c8c587cb0d7645cc231918b0f96385c35d9173111e08cc2f6919b05ae0d3c1f78b052316385c35d87cb111e08cc2f6919b07de45cc1a7869f161e13a42c5858d08d2026406f80f7173221645eb8ab7120e394c55f8ec104b2121c0098265236e1b9c37487211506380a274c7cb23360d3c42682d715ca2c3c1f785f720d2241c4858bdd17ae13a43f48039150a48dc2958a368bdb22dc67d861300f514ae5c485530ade005a274cbd317ae28f452288e108d2163c53480df23360e745cc4233a3161f2c70b86bb22e6223c087823314a628f44a289b11432291429585ed120e2414234846d08d62f5c5e9886114d22d5453d919a8467043c8c587cb1c2e1aec8b98377111e465c4a3919b116e03e45348cfb121a02642fb86130466004c1a483e115860afc77086e71c6a13a447d89050f76353a4a3c10f064a20d44a7834f128e1bf451b8e3f003e32524a7ca3f14363d4c0d788fa928f0b5c1f78d7715052436486858c924b1cbc659492381821de2481cf31145923e61d58b0891e7032c4e148e384960e9223bc4770b0522e64ec87fd1e7522de30b8ed6915f0fcc45c44938802124a456c613162111961708464910321142c7486f908a163c2c580f7193d21165358d06901b20340d08354901b47540d081528e773aa4517406596c61cec032479f86a60b5c722440d87de10323b5c60107e61eda386c36113791a3e4de810f0b4a281a318c3bf1c41171e0878357140d0c5e2428773122905462ed8e9a821f0544318815113ce3ef408742f58aee33c4266427186da2bb2087c9fb0ed605444f3810f04e2453214ec6bb074623e46c08ebf05ea0bac01a820282a3043c35d85c7064a0c5c08787cd141205443e58a0b106a0a743be870d090a356411586990e42341c19486e90d1d1c362e38844853b26f418b8eff053a274c5978eda82a305442e3c86f0e1a0b5c17f8325062e043c33c8925132225748c58a011dfe465c1a78a850f3e0c1c47d88fd161e032404e81e717ae23542e390970622193c69787cb056220dc107880c8b8f0ddc1a782d7064a043c74e87cb141620d45824317821e0c5c3bf85c70cf61f344de8a090bb627fc3fe859913f91dae2d189bc8b8f043c18b914f0efe1f3450485db13fe157c305858b0916379c63d4317821e1aec4e9810f124a) (q (ReplayFast.packedGroup 6 0xf40508091120a2c3c0c7815f008e12e477186330c5e2f42038c77b0f960e8c3bf81930efa1aec038808f0143061c01e80a10e421a5c10281b90b92057c47d8bd717e62f620dcc10f106a31240dc89f7139a23e451341b9809629ec42a8ecb152a24847ee89ba814342040488905161e29ec2f68094811f01c43b98e930d76122c246822b002600d458580fd042a1e3c7ed407187461f2c74986bb00e2028434b8205042a064c01e808f031e23ec5eb8bf313d616544f4418f8ef61dfc0c9877d02be172408788351b5229ec8d088551cd627ba0afc095146627dc51382d7069e2042047c08f1fd102863bd877f03261df401e87210e86004c047848f01222414587886101421724087883514f62fe46cf812d160102866d4809581262a1456240938c0a1e62048c1b90b92098a047c7730a4901c61bb86bb008e11fc241807100e71a4c14440718d763a4c1e58697042a3d0c3dc406f811e262c371404f8cea10e4569404d958240aa025c093135a0a1404989ad00960dcc4c4836d131a0b5c1bb8985069a0efc19f85cb10d9012e04989ad00de01c402680730096013c0488cfd0f961f344da89b111ae113c54e4091812626b435d809115fa2622048c093135a02445b4898c812302540508999031e26c404989ad01220fbc1a7900310d621a40af8af5132224dc19640a1812a024c4d68b69131a1aec57e8989031e26c43d780910142176c4ce8b410b92037c41a834f0b11028604989ad0d762bf44c48b69131a063c4d8807300e201bc027804b009a0aa43be8a9d0dfa0efc1a780a08553024c4d686bb15fa26245b4898d031e26c46c58e4f1309063e04982a8812b26d404987cb1359024e026804f00de01c4039804b031e2a743558463009a013c037807100e6012c0c78a9d0f1623bc3f488ed11aa024c04a87690dfa26c43e4891f1369063e1a986a508c601cc038806f009e012c0268995031e33f435383791352299c47688d51b321c8427c86e286f301bc038804d00e6012c027818f19fa1a9c1a982050126025439183791535063e0c783b906a60854564499595621ac44ca83531452269410a85a5130a2b2691887bb9a0e12143dd4ab18dd2118c049809515621e2a514c6e908c6024c04a86a71562299a4d0c6a70e4637c24c9c7731a0e0754338435386a6063a48fc6a5131a118c049809107de10921a9c353134a2b8c91843f78d561bac6f8435388c6024c04a86a706a626c453388ed11de23543f48769067e1ba437e891f13110d4e35386a5131a0fdc1f78352923f2c744d043f78d4a263423183f72279232e040806c8d4b48c41dc846306d603e424a8d07145233ec2fb86150c2626d4009893f07c233bc91b45ef83d6196a2ddceb30b1614b60f98d068a570d9438b44fb8d86258a231c34d06c20d5c1ae8985131a262438b923087ef02440498f5f11dd0ee62d2898486a71f244da433f877e363a196c5c9133902860508d8e861b256c18687810e1219bc691833f22310c363c090ed0bdd0aa63e689ac850b1f344d8427b82023fca11ec48b0d3a162c2dd858e831f16844ca416992d239544b2414b86e2486a08cd0d7007b04643e68a5302d20efc4658a351c4223ec29689cf008e23f446a8aa90d8a052c6678a3f0dfa00f452386a110ae2ca422381e3132638e4124403d82321f345298169077e232c51a8e2111f614b44e786c50296333c2ed803d1d260a741e589f903762b2c062832c82d3046459789e482330464360814b190d04663e6811908c6279208cce81147e286c52386a5003e1f3429540ad81fe030a02fcb0f055229ec0b48941050a0ee441f881700be294456483b50f3a3084430884d05b202b4186856f0192063c4388119070905a65648168815b009c5878c210dfa0ed43ce84fb1b0e3274154886105b21f7c3fb8651103a20c4423887103da2b9c056823c82d305a40138b0f18421bf41da879d09f6361c64e82a910c20b6402f83b90fee205c41f883115ce07b4002823d838a461a0c7cb0f00be0ed43ce8c2110c20b642b780c910e204f40c7835282d32c3c1da82850f2a1e742eb8c2109f61ba46c382a910c2213416c82ff06f630dc186834d004a05a43ef87f70fe62074423856f019221c41a983e10232260484c8a3521e208f40a18c6b123e291a08cc3f707f209ec08c4353a276426c1a9827a95932c3c1da8e20850b0aa4430884d161e0ed416c8c210f3a13ec564835d15ca2b741848ca5050a1f7c3fb881d108e327457380a315da388409e4aed80ea0f9c6de913a95cf0ed416c83851f6a0aac6de4ac9961e0ed453d879d001a36c2562c5db14552b0e31d8a1e94f325e44a08a788ca30a147f8865094f729ec0af8b0f076a1f2c7108a3494f7057c465425784e6095a1a9c0750279057e5878b8910c20fa484d815f150613ec89d82d91a9a0aa442683b506a6009405187f70fde211c40b8f310ade04f403a827b10e10d4e1868027038a1fdc5428a7a85532c3c604884d0bb626741a989ad0552032c4c28ac323162682561cb0f1ea50aa600f8091076a0b64184834d1aea0a74154898c86a7176c4ce884d076a0b642d28985158615342b78999061236ec1a9898c95870b641da85db0b4a26144ce884d158603241848353131a36ec9184ac385b221c45878c2100e201bc02588611586206c421813d04f6) (ReplayFast.packedGroup 6 0x28cc196844f145526367ab87b48d2310fc348432d865a262e8c58e750f9a28cc3be89311b062d644ec898b13da23cc00b498b86da333a348c487023d0f662d08a0e8683167c41c820c849b093c12688da833b06741ec817907be0d5465f83410d2126266e38412930b0dc4816495d88062cc45a749178e423ba2276c2590245131e20489ae883b16246d1427996ca19ba001c6a7064e190c3958279083a2f0c00188c511862f4c4688916883b1a9c483890917a6235448b43278c861cac8eb87b3120e24145e988c30d0614744bd42798d4e1cac4c289891786000c46388c311fa23443cc8dd90ec1000e353895d083a065c2cf88390a4a22342e5872b12f603c400188fb17a62cd44c1878b064e072c10640038f361e640b5827909da16ac2418003098d2626353890512122c3c46188d50f3225ec3b084ed0089261620e86a712ba22441f98588883b1a9c39587b5167e24144848b0f11aa1e6c20e876292bb190c39589851212394c15282ab12ba47724c2c72b11aa2adc3b182a31305260639588ed11ca235457a82a50ec525b62ce896c92fb0d942cb85a514461c5c4e44979929a1e624bac125045e048a4b8ca51147e1a8c523496d8e4a29224b4c0f918a23daa4b2c72f1e8125861dc880292bb44dc4684959a32e3bb24aac6050b3d25464eb855513b124ee5618a20925f241c0bd49258bda118a142c58908c500de01b82848097012c53c465180961942206c037009610322fcc037009617e248fc037009624ba47cc0370096249246dc04b006e3a2a224c04b006e112206cc0370096036228fc0370096147a13ec04b04f9227e02588da860700dc02583028137012c04d482180962082257c037009612ba052c0370096029243cc04b006e266a402c0370096382200bc0370096005a0acc037009605623ffc04b1b191fee01b8eb88fef00dc02590e68feb00dc43c47f380963d122a9c0370096154a3f8c0370096376a3f7c037009641623f0c037207902760258037013910ce025803708651f7e025803710091f7601b804b12751f6601b804b19c50596025803702c91f5601b8e1a8fa7012c6b5455b806e156a3e8c0371b9d1ee601b804b1a751e3e0258dfa8ef700dc6964735806e33fa366c0371a5d0ab60258037055903a601b804b01d11a9601b87dc801700dc005468d806e1f52319c037009633ca302c0370fb117b601b87d28b9700dc0258a768b3f00dc02587fe8b13012c01b87fa8a4b00dc02587e08a4700dc02587f480f300dc02580788973012c3ef44b180961fda02dc04b00b5125602587f28907012c3f8446380961fba1ebc0370fa10f2e01b804b17090ba601b82e887733f1450343a39c5e240208ac6bd022905766628c3c8153012c01b886105be2a1c4af83f519da389c722852301d201e405480a7108e21c4633838b04f21b3201dc383071605746a340398f0a43ba01bc03712f20e8c01b8979007200ec4b8803712f209c461143a38b4a25421ccc4851ab21ad43a586991fde0e621a9c61515022cf47e88d0702023f9a19fc4850d7a211454042718d7a0516242886e807316844b04037806e25943e58981007625c40a2896104e22a3c01c859912a219ec4aa8bf316d22562138c27112b205144b087cd12fa0cfc5978954867f212c47a8b8905130b5c1a783bf1b6509c601d8b6912e1051601b859512c900de0a2896d0f961f344c0897d0dfa00ec4b8803716d23a044ac8c3112a9051601d897104e20a240a28969067e0d341a98955152a21541bccb0f0c610d4e1b9833e828b256419f834d007625c401c8037001a26041a981450b92167a1a9c7cd12fa0cfc1a68955152a215453d85ec828b1acc39083d70abe051219fc03b1aea25c2154c36114cd05a61b5849480770aa44bc86a7055225e401d895906ae0ee201dc03b12da0cfc4aa835312fa1e0c154897903fe302c1e6895d0f922604395918d074500ee0b48965067e25541548979007200ec62b834d06c21c5c4a84353867e2554154897902d2259401c803b06a60de462b4353867e2554154897902d225941bc896d055225e419f895502d2259401c803b07962564231800d06a625a43c585db11da243c55b83b124461a244ae86430e423f2c559834312ea189c44d446385521e543e743cb86a60ee61548979007200dc3c588ed11ca2adc5478f6724450d4e154835286f30d341b0835712a21c5c4ac433f855225e4353833f130200344b482a912f20d743c588e7161e18c41bc43a3807200ec35391fc867f0aa44bc835d055225e401c803b0d4e1cac6a88a6685531f2c4c0833f055225b219fc33f16b2255219fc7cd12fa1f2c4c08679003e25a42ed87cd12fa00dc346901512b105a60b489810f960cfc1a9c6a712f105a601d835312d2155401b85fb0b06227448385790e5605a219fc35312d2155401c80370076165c4bc833f0b06227c55b86890f961cac4c043798f9225f21a9cdaf0cf2007a19fc5fb065b1f2c01e42a9889e0a263e6897c83ab1ad42428b49062e1a64258867503aa14a4683891a850b0b84855422b9802104c1638e7c83730bac10d8feb06ca3b720c7c735176e10c438e415f84ce097c0a4813f09aa01b2050c0870112077420a408f975a289a038c7730d7601c434a874312361aec03886950e421a6410283a30f961dec3bf81930efa)))) (q (q (ReplayFast.packedGroup 6 0x24600a89d50466342a037c0150f9600f403782f10bb6405414a888f0466061c048815d0c46458447a8af519163e642fb8a712376036c2c5815908d224e44df415d8122405400a82950466061c360888f00de0bc42ed87cb007a060414e8671021e4744787883503c62d6c5878b0513a1024614a87cb202a235c00a85030d8208cc447806f05e200f41ee891501221c8434982f50e76057217ac1870bb6458449589d102b226ea14ec7cb03021294348842e852b1b0480a806f05e21f2c01e879306ee01ea0acc5db0a9e032c1df86311c9a265c29888fb11fa1db416e82db07e20fcc2ff8c3f118e172c33d85770d1a168c21690371429042600a8d9481231acc8138ce5044e013a037c5c9232e043c00a836f0f9600f42ce806f120a4054131406f8f2a2c3c53d8d54802b1f2c01e806f0efa333c7de8d83165e0424178801f0b921ff408780150122241c4828bd714f6275c4dc8ba713a100563be87210c46409c00a82271d0504263e5806f165e1df47de803d1b061afc2d485db00f62a8408491d10f3230343748e330b5e1292084c7cb007a01bc3be86bf1f7a2cbc2d485db1b0601ec550810902b20fbc3e5806f0efa360c01e8fbd165e01ec55086bf0b52176c08488fb109e30fc2a789bb01960bd20acc8f515ea23ec42787b70f6a17dc395833f13e2271c1df85c08213036c08488f515ea1edc3da85f7067e34d2084d1d10f32455425286e90b5d01ee62a807b138226ec1f78d4880f7176c0658acb0b3227aa02ec01f00e20172037c06f021e042416c807b0ffa0bc43ca87cb165e465c01e8e2111ea2bd447d884f161e05644148b870ee611bc443837706fa466a0acc10f05b21f2c01e833f04e22da42fb8b87175d042603d87fd05e21e543e58b2f00de465c01e8e21161e043c0c991731b161b145d2848507d2061c78789d1108a2c1203dc7950f962cbc037810f007a01ec0c9917313b6275c35c86fd1ea61e4c7968cdf11f60d3439085fb17ae0bc434b8895040a3b2c4e8407b8f2a1f2c597806f007a043c53d890500f6360c455801f117e25fa03dca7b120a21ac3e5803d00f611bc4e28b690dfa0fa40c389bb1b2e304c5958159200501ee3e5803d0fde1664496406f8f2a1f2c03d8b2f0b920bc42ed854f007a1b1404988fb11ea213c57a88490f9a0a741bb8d83008e22ac45f9069071a2e0c2d98109097a2fa403786e1052a0922455c03d16d201c42ce8090853b0a7417847cd8f961e540c9917313b62e9437e8d60853b1f2c3ca83bf053a09044e08b690b8227aa14ec7cb007a17ec2cc8b7308de0a744dd407b8f2a2cbc2e482f10bb61f2c01e87cd22e62e241df88fb161e213c41487730c6e221c8cd88b700f5221e16b83ef1f0920a67de8d832336170455547cd8d8a121418b83dd108a12923e2c0c5110d19ee01480250aed16be6c48d068a7f0a9c3df859089fb275406589be86df007c2e4877d06dd1136051815b02750e362ce8bf712f10dbe00a87c522322992101c38d0405023e3e6808e86db0b6460c89070a9e201a15dc5d9089a14fc26084fc82f7230440185af129d023e1b7808f0f9605ec51e8a530ffa0bc42a78b2f13c60aec1928b691f7a0db4522877306fa22dc4e680cb06b6004416c8a0900f618de3098ee680231a8431d8871100622ec482884b00ca2d54332876b00220d0215dc36f011e2cbc4f187cb0ffa0bc42a7817b147a294c4fb839d05ae0d3c31b82bb148918de31d8636811f023c513817b112a17243e58a5322f227dc1b7810f003e05ec02e8071165e360c4f183ab1155023e3e58a53011e0bc4513836f02f628f4497890717a616644e6867b148a2434470820508d21b14597804706ee09141488ef91dc519ee3e58a53011e289c2cc89cd22b60dbc0bd867b13c62da441489f71ab62ab2497c7cb05e2294c1b78b731caa27dc6c08a6c912f05241d0482986de01c46c1908086df20a4552836f14321654513837d0465225614e801e905327dc0bd8a19147a2a9441483771d0238744f1807105ae292c02e8d5b05e2153c40188b1171512b625681b6905328642ca8a270f96007c178854f02f628f4522863b154a27dc119819305ae18de403892e895b148c414405b808a016c44a437399f629a42fb8469095a1eca159c1ab168d05ee31b817b14321df41198cc282f71f2c4d586bf0efa1e4c1a6864d14a625141c3836d06e627dc1ce89e305ae1ff44c588970a9e17742ec817b10d2212c61c915d092a20bc0f681c10392341c15947fd8ffa007a44bc6bf0efa26ac3c987cb06da0dcc4f18a53070e2734065898b0a9e05ec44b884b0aee33c48ae417b94a60e7457a817b0f6a29143908b4893570e1c84049a98806334a4d2ca4f1492290c32187230fc52676043840706bd10ee21d866e85df1e1417789aa8f8b00543e2499b9082172a4ccc1731019265606480cd124918963528624890f121c63b4991947e39c452648f386d648141a346bb833606840944291848a0a44123439b8b2e2872196c7310b95080e6b2820285e31f344c88a2d05e23a044ec42f18f96264451686bb007a28cc19683bf05e20ddc3c98b6900e21fac2ce8c9485e30cb45158a330f962a1447f87e911ea2bd447d884f077e0bfc37e8991145a00f44e188f306b6170454b82f113da0e6c2cc866507c2247a4c8c7cb007a) (q (ReplayFast.packedGroup 6 0xf8420b81e7146a2e8c4ec8a2f05da1d0417c903a82130bc451886ab227a239454788ed11aa239c58788b306ae1bf4150851b0ed205ac18f83e1082e042472542f98e32099430d416b85e228c41ab8c070bc603ae49882f114621aac89e88e7161e1bf4541879b07820d5c603816b11da23544728a8f05f20ac44598483106e1ffc56b820f065e105c1f6876301d61da217cc2f114621aac89e88e7161e22cc1ab86fd0eda301c3cd865902d60be2150c2f114621aac89e88e5151e2bd447388c3161e22cc49887d306ae0c9437e82a107860f0418b83110cca1fac18f83350eda0be432c433586ae0cbc72283239cc2167a18fc9a305c20cba18bc6fd181a3aac4b3863d0e5213dc231883f110a38f436a81c504a50c461ab8c070d560d5c89e82a107820f0c1df88e5151e23b446a88e711661bf4188876d05c2196419a87fe86231bf4158873f10f223341f6883d065e268c10742f985e228c453188e711660a0c37e86ab12621db40e382e3100a195a150c7f911cd06164cc839e81470dec17c88e700be28cc0518e6302c31f2451a40a387560bc4518835d05f223bc3f4842305b2239c426830902c2108461c8b9110c224c41c19101038a061405182a10cc204f440d881d105e12e429181ed0a761c9c1fb42f985e228c41ae8f7b0f1628b43588a0f0b2e169450e827113850bd62d289c2853b0bc4518834d06ae1c5c4f64295867e283a136c44b0ca600dc401425785e228c43c5913d069a0d741b089ed13b2270c38b839a847728ac0068a3e844f0be493640c38f82030a0d1c397144904a64fa85a513750486683859281871ad45a490270d2a2efc7cf821508fe069c0cf80c3016e25d411d40c38d6a1a5423f9039177e3e7c0cf81a70d6a1a5423f9027042a2d2412b800d047609b4061845d093e25d406885f50c71030e81386b50d2a2efc7cf81a7033e2d2411d826d070e37cc02381a308fe081406180c50242089c0944121880e3c3c33a86730d5e1ba44ac83091c92212c54783228187085406181210eea2ae2136c47f042a1e043bc80b512e908ee3e590b284671b943718dc70a5e3b62101cef5134907be0d48ca6835f153c6c841898f0a297a0c0c5e30905031e06382f1146223dc533409f91de1fa44728a8f07da027c21140c785e228c42f285e312621e5437487970e0a1bf40638495209220bc0c08a66818f06242f289310bc61c1424a882f0906209437e86e905e228c4063878b0303239c4268180818f1bf451586e90d6e37a44ec82f114621ac43af8a0f032627b416b8ec70b4a2d1442683ed10d6031a0c9c2f1146215b41cd41898bca24c42f18705092a20bc37e8a2b0dd20bc4518879503c607bc32881ed05b6165c61d81870d3e1ac43538671141e0c5c824418797de15bc714418194560bc451885a10aea283c3618de913b22ed4184417b88420624213415d85e2169451841598c2a3f2a084c7950e5a1cc43939049178a165c405903b0c2a2872075c7590a361e6c2c483c108c5031e0db8426812b0b5c6e640939f36355c379895a812313042ec85b280f705a4683407187de036202ec76b1b86162200fc2cf1c29005602e877f002a007c1198071002a01743e5803d1d0201ea00fc07100ba1dfc00a801f06d2024c50f8a0d01221bf4356845105e209b475485db11f62aa461f8d1d0cd215da049c01f00e21f2c01e805d0efe00543ca8595174a0a4a048c01f00e22252041c0eb126d007e038805d0efe04241ba80831c3a007a041c05d0efe0dd43e5879501063874120408385e2176c02e877f06ea1e4c3e58015007a17ec46e8083120a24dc2ca83ef13d1020e17685db161e21947108dbf075204b418d915917f608ec4cf407196b20172037c1bb01ea04a202ec08300de064c3be8773002a1e543e5803d00ba0ddc178854f0bb6024422786fd1d5223ec58780710526114435685951a3624ec1be888713e101c63e5803d00de1df402e82f101221bf475488f515ea23ec5548b0f03261dcc00a807116d2188c4558093142a06bc4f44093910e229a048c08300de1df402e82f106ee064c3e5803d0122024c51b807116d2188c51c81af13dd024e75488f515ea23ec5eb89350a9e344c50f837d0aa627ba048c08300de1df402e82f106ee1dcc00a87cb007a1ba44a68071146e38fc04888f515ea344c3d98a1f0bee0df46c9858d236a02643488e9104b10246037877d00ba0bc42ed8092810701bc3be8015183601bc3be805d05e2176c0c980150f2a1f2c01e80830dfa3aa447a85a3052601c45b48623142a27a4791863d05ae05ea041c09500de1df402e82f10bb6153c00a80830aee30fc048409580de1df402e82f10a9e064c00a84fd0196114437e8ea911f60c4431e863b139201c44e3409191f61bf4754407b8f2a0252037c015012200d403d806f0f9600f43ca8203012b3b94237409180f601bc00a87950f9600f41198ba505261654254407b812201bc00a87950f9600f403d8233018e172404a88f506ee2bd470e88bf20d1031e00a806f012201ec11987950f9600f40878a7b06ee241470e896f003e22fa03dc7cb007a061c03d801f0b92043c787883514f621544828159065e031c543415993de26ec37e80cb0f5501ee00a87cb007a0bc404a807b161e223c4438e76812300544ea8091063d031e3908205018d) (ReplayFast.packedGroup 6 0x4747f28e8d089e142c2878676823b2d3c05982ee820b186c7e5825b05e60034201842f1d76041407a811d03be004a082c24b0c3601247e581d704b6069408282f3001a100c217801d1f9e1d2c7688ffd0d6e2574247824302fe129c0f74105802a2c5c3a98203020a14cc8028d930d8632e46ea44ad8c363f2a0d2c1a51f9600542568a4e834b069420182f309ee13f427f835f05820e9a27fc00d101a019c0b98c5f0d9513f600a8721149e100c179834b068a081476c834d0e9629147158ba889ef069420182f3001a028c0ed84f70695028e1cf80a3074d13de179800d080610bc75d81a504b60b0400984f7020a0d9c08e81df889e05fc0ef8355169d13de07c8015139a169452741a5834a03d40809080834b100c179834b09ee3f2c80481a503b60e9a27bc2f3162e3b4422844db85f6225a25cc0150e42293c1a2834b069a498a0afc6e302be1b82257c2f308060dde1bb84a0895b185486444a9859e01143b444a18c361f1a237c61b2075114600a8926886b086c0aa88d8869f00543e7430985be37da145c00d00990936368824d0d9d023e436890702c61094595876b0959005600a808e843b0874456418d83ae0a2a053c99b04a5000616b834f16e619b45568bdd120e241400081cf109e21942da85b3014e063421a860510361134184813a889f14d4294863887bf019c0b98e3a82ff05fc1ef41a9962e06a47e5442f83b60dbc649430f804a009c187410f821e281a01ec03d14a110b626284c11249109e0f18d52882f326437286e3082a14bc0ee43d98e523d02184c3bd06110cd63c782dd0669072e10681cb00122e5a1c3c0f919f6341c632900117750da617587831bf2118493c831a81530d9c17587831bf211842b9400596560b7c054800501d10bd62a5877885e33acc75742a185ee131c07c862716350a563c28f1084af0bb41b3840308c22d3c40683448443037c4d941ab8f021de20c9c2dd0c0900ee69f803a830f1a14344864508e9057629188a881d7128412c40c79a0e099c6a240a382e60d5203fc1a513390136075819300fe33540c9836901d601fc0ae89c303260bc451880c713b2028c4ff81ab0cd6013468389ed05ae0a541ae878b11ca2a3c473884d161e2de47638a2f03c640ec3ed822680ff0bc451880c713b2028c4ff819301d60a541ae878b11ce213458781ab044227b40ae89c30f9228cc5bc807f1d8e28bc06281e3030e1f1c75680f7037616344ba82271a0d061e06389d9044227b41788a3106ba0a543c588e7109a064c3e48a3300fe032476383bf05ae28b447787e9161e0f8479283d7030e1e72110c0eb035601ec150419383260bd451641938442095c0c989ec85eb0bc451881ab01d60a5406389d9014627fc1ae878b11da2adc12b89ed044228d439582f505e633ec07c8d07163e16447d0846916d60d2a1bec72b0eda0b6c16e8665095e1a0a12bca35064a0f641be8a2c84430e1c507416185d62404683822104ce33140ee40c781d606ac063878302c207fc12b82eb06ca01ec7598c810b19095e1ec8a2d018e1f241be8a3482c3031c1ec8a2d052a0bc45188a2b04ae27fc20b816113d9105e07582f1146206ac03d87c9138628d41b08e63167d058689e88e515ea34140b0425787b228b431d80c70f060a541788a3105da0f3412b88e7116605ac18d837105e905ae0f181fb151a316c3748bea818f0f64516829505e228c40d58a3302d61e2c4738b0f082e28ac0638f53089e27b44ff8a3506ca3f2c75d872124c5105e1788a3101d606ac1c38a0f0d86403c62982f487db14f4396876087b303ac1788a3103560cfc1ec439ba05e162a14ac0eb03560bc451886a70d620a545164397818a26121c6c3f30fbd0e1e17885a1146101ee03d8cfa827b0f8c1d582d711ce23944268861151e34347848c4f0612018c1c280c9031a04f4438881b0aa218121bec2f1146227b41ab87eb167d0dde132871886d31f2451942c586ce2b4414ec0b3111506ae1788a31073606ac16285f7115a185c30a8613146a0a744728af512fe2f0c3db89ff145e1fac179889b1dde1de214ec16b05e228c43c58a67053a0da21bac2f303ba0dbe4cc83a6835717dc1788a3107c206ac1b7808b05861f0c51a862b06d20dd44f6835705e230b4518437585e228c416183ff13fe028c4bf89d9120e3a9c59a8d1f13850dbe45680ea858b14d41b782c481b30efc06c82d722490b161788a3107361c841788a310f7e28d42fb87b3120e2cd445682c506d244f461789ed069a0d841a480f913850dbe16381ab00250da61788a310d621a9c5078ae314590cd62ac8870862f0f847294311858e06ac29a8012855f0abc3ef415f84ca097c0af801309a2136c46542f98a1213fa150c15d13850a7610c8a2c84132eec810856683cb0b943f0416b82d60bc4518836113860a741cd416b93b20bc41ae8a3080831b0c4b1804081d70bc41cd8a30818f0bc4518835712621aac37e82a101d605ac5318aaf11aa2adc10482e111ce23947be8ad7191a2c3c54781e5065e0fb447c82f9018e392a17cc3c3082e120c278876885430bc451886ab11da095a084c3ed0b9503ae1788a310d561bf449887d313fe28b489e88ed11aa04243b182a11b6a0d5c60384f301d50a861788a31227a239454788e7161e22cc1ab864113460b8418f86591c3e))) (q (ReplayFast.packedGroup 6 0xaa43c589b900f614c2315c5db0a9e2c3c43289868c4f165c11746238d8619ba310c54f1c02388227ac76309ea1d9a2ddc8ad0026120431b85ba85873a9c16182f68bab06f42f58638896722b403d41dd808e12cc6e485470a8a25dc7cd81dc86fb1aa41be405380aa014a0cec76f0339173628b85d48b9301ac2e4415f9796057a019c067006516a62d4862a803316a400c43558b520d520a9c5a902a515a62d4856889c316a427044e78b52139a026c5cd0099173e2e7804c829f053c02640bb817601322e1c5c3009905060a0804c828f051c026414d829a01322e2c5c500991876310804c8c231844026460d8c1a0132305c60b009917ae2f5804c8bd317a402645e78bce013226ec4dd009917f630e804c899f133c02644df89be013226bc4d7009917d65fe804c8abf157c026427d8d422222029c05304f911267398448800f176c00345d59ab6433a2e9c35d0d8d17465d482ee8b931e0c6b344978f0231a212bc4970349003600682568123153c04843ed8d520fb215dc6ef0575170616389888b7b00944ca4561828623ca11ec561047916be3c0871a8b5b0dc47024029805220122cec0270ffd161e01487f48ac7189c799436986ce0da2061c563018515fe35e8a7e89f70d9427d4573804e19420eec2f303b915be0438a608ac71af457f45598f0a3892118c78304610cc635a833082e30dac0b8404186e201022a9d03f062915462e983148a7b250c0f745178cc60bba24fca5b06bd107e2cb836e8833431c1af4381a39200f2188ca5d045d0afe21c849e856705a46838a6885471a9474c417181f205a46838170825f011c09742179ede0acc29e41998ba20132097c6bd025d05c610d8fc90692050c2458ffb0622164a0aac5d5009904be10d8155128e0a4442d8c6a824b14c41b089b90006047478a401b80060d844dc8531069a0034756840b01ea06ec79c834505e6050c00d81710249047607c81691a0e33ec53488ad042e24fc29e82bf058e050c21f86e6800715441b089b9128614c41a689df0aa6013400180f902d2341c67d85f70c2a22b48e4812f042e24fc77887b30a7a0f844e99197120a0b548f68861023a43fa001c5531cce275c2a889430a6201344a8800313ca028c8cb819911762c3c71041998006279405189d3064a277c3218a5d1aaa3d246398683212a31d43f188fb11fe145c1518419083e09444038341070217f42bf81988007277c7a480028aa70d844dc85311b763c522a8c9e306ba0bba29ec0f906d60d1a299c6a70d09005600a8d40834700540d14129802a04a2298c0151be514be00a89708a5300544b0451b802a2692287c01512d10ee600a83b8809700540254503802a35a227fc01519cd13f600a8ac689ef005463c44e5802a31fa15ac015056902be00a80ae896b005476644ad802a37ba253c0151b49123e00a8f1e888b00545ff443d802a3b0a217c0151de90f7e00a90bc872b00548974375802a40621b7c01512810d7e00a8a48862b00544fa42fd802a1e1a177c015149d0af600a8a1684d70054512422f802a2782101c015139507be00a8a42834b005451d41a1802a29520cec5b30b6e064479b41858aaa3c1a0acc64f1bc503be00a8fb901de27d208ec5ad0709028e00a807f023a1e1c179800d0806028c0ac8185085e3aec08e877306ce0c542508b4f12ba0684009853305f905d600a8a4f149628f44198e7082b3028c08e840305e600340458375057a3aec0ac817506ce0c544ae4175802a01fc3c3811c82b30034051840301160dd4160815881470bcc201834b04360bcc201834b001a028c00a817500fe42141798403068a0d341a5820506be0d9482385630942295439084fd02fe231447d90cd07523bd485d86cb0d46092c3688a4082ff00545e98b350f160ad20bac01500fe0bcc20183450696047415e839f062a1e1a08ec40305e6003408e808702ea0d2c70682bd073e0e9c491817302a505d608e82f30ef20034045840306ea0b047e582bd1d760dac2c3411d85e6003420181ef030a1de4006811d169e05d4406411d880626dc1b585871f960d94179800d085e04740eb825b033a05fc0d281010ad105d620189b706d6161c7e582f3001a10bc08e81d7034237440ba81a5889e410a0c2c35f034a06120f7c40305e600341a5821b04260d7c2b1892307be054a051c1db0146158c1d341058a8e12d203fc40305e604141a581ef19261b2c5a782bd1952063403f87790cee10f4060407f83de1b2c1798403020a0d2c64982bd04d6019c035818d19522d3c1a2800d00fe158c0a980131d5e08bc33984a10b7a117a03fc1ef05e6100c082834b0d960af403f80130e9612b203fc2f3080604141a581ef0d96324c15e826b00d6003403385f50ee62d3c04484db00fe066c2728fcb0d26111422c8fd283df0bcc2018105069607bc0ed82bd072a0d7a0f7c2f308060e9c0b98105068a0d2c0068dc504360dac10985630942054c00985350a6603042c981de820b100c179800d020a0dbc1cf4105802a0bcc0068403020a069416082bd1d763f2c30a836b2165077e00a90b283531dcc21e8676834b0d7c13580671019041620182f3001a04741308104823b41440514105802a0bcc0068403085e3aec0828367023a31fc0d4411d85e60034201842f1d7604141b387850c363f2c0eb825b0026) (q (ReplayFast.packedGroup 6 0x4b47cd83a080eb088c13586e900e211541ec82ef1f1200fc33d87c90d6a059c01e867108ba11644b6807503c61f24087803d1832241c42781df015208bc1038b8e80eb050c5d9848f1f361eb41d084f30bd217cc1aa80c0807f11541ec8f8900e21ba4045803f04de00f44b6835f044608e422a83d91f120bbc03881ef0e9e0b242a2826b0a9a01d42eb85e90c5a18d42fd8e55120e241444e88650b6612f429b84690b06077c06f822480eb043c321854d0de20dbc37487ad17d63e6c117845d226a12f426785fb1caa33ac48282db05ba219446185b30b721b5c2ee8607102e20fc09d807504a50b261af81ef0c8609bc01e896d044608e42a2826b0a9a1bc41ec82ef08aa0dbc37482c91832241c4828bd3088a219467082e5045e48cc22e8e410a22408c25e84cf0bf61ee2164c35f03de190c137803d12da088c13586f107b20bbc1b782798bae17a42fd84b084df0f643e482ee8473088c35042358b2a09aa114c5e90cc500fe01f86b70cc1088e22a83d91f120bbc03886e90446184c1148bb10d5e162c3098d0703ea19dc88c8ec50a0e1f2483e42298902022c25984f6844711541ec8f8905de01c437487c90ace163c356827904461d3c2488b65003a110433b8239046a08a40fe8bb3069209bc08082c9002509e613c82238916050c11146ad88fa1b0c0a187791896341a2c7c6e900e211541ec8f890d5e1ab210ec58f0696164410e8d068d5b159c03883d905de1f2401e896d08aa3e24356835e8447088c27b46ad8f9200f415982bd176207bc35486ad120e306408782f31766341c05c84d30026040475746ad8406213c5e98983040a1a7411782ab021e0bcc1a58101002602e45d942ab8556228a2b3c07107b20bbc3e4803d06be11547c483e1091e1e3408786ad0d660af42b381ef1296241c4278bd30d52260c15982ab040a080c34e88a3045d1a760ff83652219159e34e9021177635742b346b388aa0f647c480710dd21abe3618c4b1a0e163c64280fe8d5b1f24247810f07c200f437484690d5a121423e81ef02862edc4a5869f0ebe241c4858bd30fd2312c1558b3b01fe10841028c108d5b11a43e483e1007a0af48d58ee903dd1a8633d826a84c3053c2e740b98eee341c13080b88d27185c31c466990d61082258c54f07d21ef44828865012212c22f5c5990405150654887e083cb23ec47a81e5100d12be2f385eb00d908061d087770b9d01c622a8315095e08bc16b853104020a2c21e835f007a0dbc374864d00e20bbc7c485e90c5625b472986f10dde2f6c483884f1a2e34343344071845e0b5c1b786fb0df210bc0b28071002e213c68b8063019a1fda257c2010a821ba42de84ae8d2320fc14f82528b7b17a45f542018a820c541af86e90a9e0f6417784551f121f2401e843d1ca6241c61f8573045e2fac2eb8c5b0be2080489f80c50aee111c33b45739ca6153c4828465120e213c37786f105ae0f7c4388cf91a1a16f42b9830a8cf7165415e443f887e35c22a0c3b9021e0c541af836f07c615041178531075611541ec864d05de1bc437787c9007a25b47298bdb120e213c68b8d0f0cd3018c3fb454188aa1e1418a810f07c60ee41af86e907b20bbc3e4803d1ca6241c482886103f207bc32181af10e211142f4854b0c161eb469085ce864307fc190403f8d6e312c774821b176219bc3a584390a82131c0a1803f0695198e2fa804c8cc3086c60e42ab87520eac613822e814f0aac05346518d6e449a315c3a9077e1eb417740eb9a0e03ac2c6462785ae043c05183148c0f1bc437784628bfb1e146be418d9abe45640c644f3810e0634050431d8f060f3456880b306ca0c7226dc61d0bfa004a03ec22f062a14c403e44b190ca12c426285b2896321944388dbf05ca1f62257c3d905dd121e51186ed144d0486263874b200e12347529021024111561af86eb034910a651186eb143d0f66376835e8787253471a4333926611ba103c6b7069a10d4298418b845e000c0c58615067e3cea0c5cf15045d04960b88f2080ff037c07b83331f9e2c1a00dc47510fa220c34682070a49000e3e486270006276c4f1822f0516176c603400393ba08bc48e831103161f244f1812513a6006c4ef800300fe3d24321862b14ce26844e88bf507860f0447388ed09e6230c46a8ab709621b441ec8c8d0c0d006e09289d30f92278c0c5822f062219344ee891d05161b2400d853113a2299c47388ed11322c3c43288d5156e3af4646854f0b2e176c71080610216275c5fa83a908c6125430a86e9110a21dc0a484af090e1f1c75684db085217b400385770b421152243c6af080a12943a38a6f090d12be64486af1d81052668380c7080a322200dc12513a61f244f1818b045e0c444ee891d095e3ab400d8a6711ce23b4587886511aa3af420186c90516153c2ed8e2100c2042c1d48463169e3224442812d029216d42db842911bd04963e489e3045e0c4414585db024a30a2315c9e3045e27743648c9d00062cda0c5c7c9045e27743138a6711ce2c3c0c54627824a08ba0c5c8ef0fd2278c31385f71cce2774397872d0e4208bc3e383e1031612bc4e99197024a3bac71a418b8e4217dc3e383e111de1fa459a89e3123a0a2c29885db10421e642e5875b0315189e733872106222774145862713ae18543e489e3055218ac47342a9845e) (ReplayFast.packedGroup 6 0xb5c01b89d5089616fa115cfeb1fc2069c11545f38c6a0d5c2f946358d1627aa2f9c59716ba39121a4ca8b069104ce44f87fb02660e122dfc7830dbd11561978d6f10e1110630582298bd208a426b84df1f3601b413081471a0102e60638d0701721d5c5e54229959e08a215dc7090f0211042f481ab08aa135c7cd423983061dac30585e90abe134c2e7851f09ae051c0098a8b234a01b2015c4190056476401e41ab8bd21eb2015c635005606ac39282bb057a043c60c83e9120e24144278bd717a616fc35481ef091608e22dfc10f007e1e0411c848b03de0ad45f88393040a11a416c82b30d3a08ba245c6b71dd2244416386608473043c01f878107720c541c981ef0472078c0ff822f0a622e3a1c9c8c3035e25ec1bec4bd09a508e635b8239009e136215dc78105761a7c59c86b113f63994483884f07ba2b4c0f181ff1722275215dc7250b423994474890713d22cd43c584f706ba0aea18bc5f7045106ae01584fd035600fc01e810f096a06941f48f8f12cd06ae0d591d9214e13dc27e878b0e4a1684474835d13d20aee29589d48357239c45985bf11ca2bd447388b31cca394c5c59170805718d401582bd007a25b418b8781035617cc15d86a903de1ab416a82f305f614c421e831509160e4a15dc22f06be00f44b682bd007e0dbc15d86b911a623444678bd315ea1ed43b583e1122207bc1be81ae8d730bcc4b6803f0ec21ab40f782bd06be25b435c8907093b2f4c24e8bf08d731ed41f08f6f09ed0aee117854f007a0dbc298843d062a394c16b8907120a24244858af5035e2f6c4278bd708ca23543f482bb1a1a30e41588e61092917ce17683cd052a13da18bc02b007a25b41af803f0c6a0dec27e84b5034a140c4b388b111662304468894f1e1a12f418b822f09a6153c4b388b311a222c44608af51b360b6c05344d38c1617a41c7c55f00990c5e015835f034a00f44b6803f09fa12d44b388b111822b341258af5062e3a52015c4190056476211fc7ad18b617cc05041ab8f02182c2f4855f0356173c1c781471f4500ae0158781047e18d439286b90d3e2ce435884d313aa341c6948bb306ba0b5417d89e909160fbc1c9cb131ff906ae3c085e90abe08043d685cf072606aa015c23f0d7e0e0401546bf89fa1ae611f86350e4a16844ea835d11d230bc4f485f700f6401214ec35d0f162ef447388ed11ca07a40f388c311aa2bd4053423f847e0a748ec83cd0e4a1684474850913d108fe8ec84fd0c6a1c942d08a11114223a44f482c50a5608fa359c2f706390b1631e82ed079a1e0c3c58bbd11ca078c57a831b062e0b12356d0331a51080658a87a7028e08022acc781176617d417985e9162a1e9c0a383a11f42183445e8198853b0f3434f8b390ab216b40ff81f9053a37aa331c4210b7918d685386a0814f2f0c7298725183e065c053402b80562642307d259016637aa130c5f504c118264308fae8c0f27f44f583ab17220f8c7678cd68b73050c0d545b783c6256a0c9c2db032516c609b90da87cb0f946d5459d8846080a2c9c63f0c4905760ae86088b1f0ef404d45838dfe2eaa26ac4d50dc1159e34f8c4a8ab70d84935442386d604ba210c14716290f2e1f489fc86ab24dc59f8a2084b7351427040a7814e2b32119c57f0341076e0ed82328367108421181b30795028612d860f01420d52189c3130571104e3b785b6868f0d1c5118eb513f90d1e49b8dcb21f1021e00e8deb02a6021c65480a0862717ec18942b9944627ac1f78e5284270bac0f98212847f0d844df4213842626dc1a3823f034e0ae420943f98d4a20ea1f5c63b0e5a2baa1e5c1b50fe104261f58108849b153c364803f06de20044038f27118e22941fc86d1049a17741e5451f89ba0132284c785184d141e26b86e489e7176c58643fb89be1b82105c3fb0e7a082c4c644e784ca1d2437144cf8ab636dc30244bb9796381c68382d0896307d410a8226892322b468383dd249511568db8e91002617d4308804c888313740198e9101810cb6399832c84471d0c11143498dc2135c03643378322172c48f81390b621b3440342d1915a3862141c6570cbe1904141859c830b061413542c98c261234662858b042a341a072c0e501c6012a152c2d710e2200c4008d9b11a2241445888c70ec62f0c54386590dee1b444a782a503ce147a13cc63b0e5633a2139c74d177d09be02386c30975093e2848548847312341688273108a081419b8592844b1adc246886e84471374370420780da051c2e740c1895e17d426e860d009902a626b804c80eb17b404d407193ee028c504403f8dd201c422a83d905de3e241af86f1044609ac01f80750f9200f40f787230c860c941b780a9091e043c13c80c10f5902a6374807108aa0f641778f8906be088c13580750f9200f419280a90bd21eb4060810f1f3619ec09dc45d0c4503060f787230c8609ac2a6836f1832241c4828bd3088a230c6708de105ce0b9411782bd1bf211742a38e410a22260c81184bd0d4a1b5c41d824f041902a6374845507b20bbc7c4835f0de2088c135854d007e01d43e4803d03de1c8c321836f0bf639546758907120a0b545e988650b2a0af405487ad0182043c67084b105ce0b9411785dd1bf2181c22e85ed1c82408a060cf9b08ba151c28884e70d8610ea054c36f0bae17c42588dbf021e))))) (q (q (q (ReplayFast.packedGroup 6 0xd8418d89c102d60da445885470a1a129c56d8d02805700ac5f58c5b079a0bb43c181fb06360dc40ef402b80320f343c1802b03bd02061e682ed0f06316c2f4855d0142021c069860e80672244296402b8d7a0bb41b8906d008e0c6c78e818d0532034c3a8847f08ae041200cc02b047200f400c8709010207bc395867b04d600cc08783e91832241c482884f10c2026411782d907562e1c1c182030496047437283152232109c5f64099810208e401e81ef0e5600cc0878c19120a21844838c3f07d2006401585af0cf609ac38486ad03fe153c6a9844722321b842e080991aae175c62d8577072e13da04cc7090dca092c087878107520f4c1c18269077205a41784033847200ac01e8019010219ec13581ef0e561c243c080ad045e00cc05d89070f6a10f405c8bb280671c2462d87a90c5a097c019841701321ddc2c540bb909e1c243c08d570c563e6c05d825909ed02ee3c08d5303c62fb40fa8dff062902b617683cd017502060158019027e020435b85ae810302b488c8080815b1c243c086e500663a4462d8d290722355a040c7090f02305200cc239007a0af401584fd096a069409f801907c210f41f983e907e2043c1798cad18b618d418e822f010207bc39580ad0dd213dc07c83730696076c68340ad8c762dc46ef846d08d60b6c16e804a803304fc11c81a5096a13f401e82bd06de00ac00c81ef0e5602fc11780dd0bd2157c30585cf025a0ce408780ad01ad037631d872b0a9e1ed4483890912162aa461f8bd3100e23543f48ad90aca0b7418283030aed035e2f4855f09a618d430585cf0a3e137c1e7825f029a004c0a782fb073e0b1c8c840bf8472069400c81ef0c7600f4395813f096a13f415e836f00561e0c05f810f0f6a241c4858aa917a61fa442b8ad90b06159447083eb0dd21c040f181c3040a11ac356854f100e0ee41738ea7221a1814101834d092a0ebc0d940bf85da0f3405680bb97d6316c12f8416815b1cac37487e710ad006609f8239007a00ac33c80ad021e006411783ab017602fc27b82c9023a0c5429880dd0ee61ddc68381c1042a09944258bed03c6078412e8c5b01ae1eb206ec3ab05b20b4444387450c11035e1d582d918b2152406b824b051a0e0c036886310c206f45eb8905110e18e42c28c1681af1b9437184e10e8a110c16840bf87560b642f4855f0c16173c096910110c621844278b87040604744438314817708e4056810f003208bc1d582d9007a19e409f81a509fa0af41b7802b0dd21c445458c5b017613dc16481bd023a093c18a85310c72377c2fb88ad0c8218fc5ee829f04ca189442580c900f902ee0158239045e043c3d0871118b62a2c1d5855f09a602fc30585cf0a3e137c2078531025a050405d910119b221841658668803302b409f802b0f06037427b80d701ee37e41ea85f10256057c00c87450966103a095c6130e8613442a18caa81ef03743c187ad18b617c431680f70ef2341c00e918f04ba096a07bc7770735035e3c18a8b07aa035c0de906d02560f746f3401982be1d14456801305a206ec07b8d07003206b20afc4d505f2379c3bc8eb103761a4a06ec7830bd2157c269860b0d5a254c2e784df01762a2a056c02b027e08e40d284b509fa00f40b0822f010214c427b80ad1c0e16fc16484bb05a21c843b987771a0e1ed4133823f042a241c0f083a903c639e2056ca8b037a1c4462d82c9049e18e430b88ad11361e8410c823d0949020617982090102159c7038bcb02be22b468383a1070e3e6c1e880dd09aa02b2104c3ff091e1d0c24682091989099657a8a8f165619943b5832317e505863c182ed079a058448083a31a0e099c429413f84721a82040c2f315162a9c64483a1073e04fc04086db04ca004c24487a31999198631f8641021e2bd4547868b0cca167c07288391ade3cfa282c5e90cc21414308860d0c920d2400983d1028e09948ac86e709be0bea11cc23923b1096688c845b0dc246dc08f8e9104b222b475b46ad8bd2134c26b92328d3b0d5c62745bf8c1619820b0c783079a0582178c2eb06ca07fc17845b98abe134c26f85b8847308e401590a707de13dc2d085be8c6b316c305855f09a6173c26b814700d9159e3a28743002604045c640bf8c1617a42af84d30b9e35943bc84df017d0c761798783079a0c7423080428a0b1d143a185050c22004a11cc02b04721e0438486350f6a241c59a84f7214e168434e869f1672159c2488e070b5d1a7689e85be8c6b1c243c087210e561b8488c8c150b42284a1fdc70907f60d242fa80bb0b9d08e60158239214e2be431a405b80b61d9a330c5e90a0a192411445058e8a1d0c009814d0332173c26b86d90ee63e72220c36106ae271408e89ee847300ac853823924890e8e3c189010746341c04282670a0908e631a88e515ea11043b5860b0abe08e467d84f68473239457a872104721dac26984df09ae17a4547896f032a19842d089fb19da27a2330c0ef0a6237e46f392808c6b13f42d0913d09ee16fe08e89e88883110408e84f68a5b026c02287f10ed1110639887330b3e20e422091af0af2298c2d088e711ca27ec4f48a8f05be247c2a78454888311041a685310f060f3417687790a5a0c6a220c7310e66167c41c872109fa298c47388e511de22cc54787e90b4224a44f4864918b611042a784550eda) (q (ReplayFast.packedGroup 6 0xd7c01e896d034a140c087802d045e0fa43c4836d06f900b600c8011004200ac01e810f07d2140c0d2896d06be00fc24c82ff0f1200b425e81a1067e02e426985f70772093205dc55f150102e67f580f718021e32016c3e918321e24483890512122aa446188d50dea00b432c402b8056293451f8a0b0dd618f435580bf017203ec4f28381075626445de809d157502e617f80bb147e29342bc8499132202e41fb84470a72037205fc72101ee29f2015c02b017e45c44ed835d0b4a2cfc4e28271146d02fe35581410256277c05f8a048257050424c86eb0256241c59a8a63025a09c42ad412b8dd619949078e5306ba0fcc09541418e4245f407bc4850d3622b419f40bf86ba3e32015c02b02ae16944e280bf0d3e05140d040bf91d214ac4f7402b8d5612640158a0521f203dc4728af512fe3e642fb833e80570bfc39286eb0056241c48289091552230c46a86f5017e253c016cacd0ec23c3428a81c5005900ae37587250cca30641318e5307c20fcc17b870d02550086008801900560464010896d0a0609ac117810f183215347344021973e438c5f384990dd60084082c35d1e2900ae08c8011003200ac84281a122fa04141b7803f06be06940f7810f07d230640c7890712122f4c22280d5056a0b7c09fc2e505ce0a8a082d0e322fa06840828a05153e03da082c1a122fa42143758105120e24245548bd311aa2e742cb8761088e288429c8ae1094d04168be91e48057004400c802b12da140c135810f0a9a30644838807010e0ee2015c02b0b2e10a2015c01100322e7c5f390e30e4a126401088e906c2165c4f5842313810086392878b185e39c46f888e711ca1464278804511862bd4448894f068e22142754011803212640108579002200f45268a3f0d561bac31e802b07021e2c4c888ed08a6046c46a8ab714fa291c3b086830b020412015c011007a00842bc801909320bfc01580b901770d841ab89cf0a5627e205cca4714fa293451f863d0dd600f4355878b177a264429788e711da070c45988d5156e014c341858103d621d42154011803200842bc80bb023642140d0917d002200fc574835d0f1623b44728ab715ea02e451c8a4111c21d5423489f305e616944e48a6901f2341c58f8fa1043902e63c588e711662db44728af511da2adc37588e9185e1ed43328a3707e61a1403287df0b3e0d042a78d910012064a008c019004202ec08d81a1210a0dec24c813f034a08bc008834d06b60f7c1018ef1096500461af81ef06de0044483890512122aa40bf83930ae2035432b82d705ba083422583f880230d7c0f7832706de45f42bc87b51786199421e83f307de17dc3ef859f00f6153c10180b9019622ec00882b505b60d0209fd17d034242142bc813f147229044ef835d1ef62ef435188e711da23940f388b311aa2adc06a8af50cae23842c08755089611d4106883d110504fe8be81a1210a04b451b89db06ba3dec6f88c2f167e239c47689810fa2230c46a8ab710821b447868ded0d0904b68be812d120e2cd43c5835d0ab614f429882a9056616141b9412da2fa1ed46d3866507c20fcc2fb812b069a156c5908530825737c47388b4308a61072053c571014d046e242833f1c261af430b88ad07ba220434d82fb23aa03fc1608e5f074d02ee00c80210f060bb41e6802b034245f405d86e9007e16f411f8dff11d244ca05dc019004200ac8be874f034242142bc837b093202ec1af81ef064e046c7298bb7031e241c482890908ea2f4c46188d510fa0ad43688f0d108237b208dc3e1010210f205dd0850af2126405d8a39148203dc47388ed1166235455b86570ec223842c08453020b10ac022887f112503de3c5897d093d02ee07b8a3711d202ec4f740f7879a0bb43c180f71ca6241c5548b35151a1e2c0f190ac81ef0f34176878307c23a54040824b14e203c44628aa9166a2b5c53381e314b100ae1e682ed0f0600ac20880f711160c6c307811b0dba2c7c6928cd11a0d03de0158411053201b42a3850d01bb1af465a40bf8c7a2a3205dc08107c20ffc200871d176e22b400984bd08d2151429b408185da1aca015c3cd05da1e0c5f585bd0c5a08fc6838a8080430064010802b0852008400c802b0b2e00fa015c37b093200ac84281a101020dbc1af803d12da069413581ef045e0c9c2a680bb120e24144848aa90172235437a8893156902ee1af854d12da0a940f7832706de395454986650b9601e42cf8873107602e445d82b50682072c6eb88c4817322cc43889670896064a040cf69034245f42cb8a23143e28844eb832706ba3dec0408b3f185e26042a7838c80570dec015835f007a140c135822f0142241c7298087087902862a6880705ae026618a84230bd5021e21181de8103239c47688e51166230c24d88d515ea1bdc053402b9ed2165c5118a1f1a32275c355829c804300ac0d08087007e0d7c01e896d034a09ac0f7808117d616f42eb85fb00423952040c411010210440d0809902de02840f181f315ae22c457a8da71caa0c5a050c3cd05da1e0c0504099879a0bb43c1829901321722043c02b010e2fac62d8f69034245f41e682ed0f06165c5118429143e23a44f582c5069a199a043c0871ed10286445809986360dc43074087805600648be86e9034242141e682ed0f06165c5118a1f144223a44f582c5069a) (ReplayFast.packedGroup 6 0x4cc31d812d16a9010e3c588e711662db442c88e515ea19943b585cb10e60dec47688d510ca226424c872b0a9e04cc02180570bba16d42d9815b099204fe2258576826717dc03d927081030bcc040840107fe004c58f80f9067a16ea08cc78b11ca2bd408c89ef0eaa28da08cc78b11ca2bd483488e70cca21643b5859f107223b455b81190f6a0fbc538863b16aa153c096c06310e1046639589f10f621cac42c878b11ca2bd4332876b0b3e20e42e5882d151e239c4598b350b4a023c3ad82cf063e23ac5e440d7890a2eec6ae8d07115a2a0204dc0190236008203bc69f034212141648845123501ce31a871101ad0086010811880d7162404d8059006500c60fd8c5a80570b3401883bd00b500860088019004201ac135810f0a9a00ac60c890700ee0d3403983251832242446a890717a62aa448281a506de126405f81a103de18ec5aa902300a648f44388ce105ca0b9c2f686a51056224441d81eb041a2b5c1668ade817f1af421a4073869a06941dc853101de201c06e80470c762a2c0f786bd017e1b8c37283db096e351403940bf8092091c12481fb1a5501de0358021021e00ac60c890b0fd2242446a826b0a9a06941b78019093202fc096807707ca05041d5869f034206e4117412d864a30644838bd3120a09ac2a681a506de021c0d081ef0c762d54811813f10e102fe0878c1912161fa44838bd707d20dbc1dc831517b6201c8a98be3039e18ec31f80e30d9a20943128099859a42c40b180b0805701ac13581a50042004400c87210e561cc439981ef0056241c04c8903025a08bc1a68bd70a9a043c1dc831501de037440380470d7a3d84320863f0092039412382051e7d0266135854d034a240c5eb83b9062a201c8a98641017d00ae008872b03de1c8408783e9003224dc2f48099025a08bc015890301bb32ec07740998e661cc434585891046043c1f4872b0e4215340d2814501ba0264434875d084a058c099414583de240c00c40998e661cc43458589021e0cb404c897e826716640db40dd862a0ee40878a8f1532200c8a980bf8c7e039204cc3150772208c416810f07d215341b78099116221a42cc857d19da0c2442a86410d9a2184099805900ae114c37f81b70cbe2e4c0f54099862a0ee4330880280d70084008801900d6438c04c81a10b2e27f451083e918322cfc483834d06ba0d841ab8bd313ae27044f58b5716aa011c1b48469040a151c38784a707b6348c4b986e48133165c4fe86ab1832241c59a8a630b4a44f41a689c1025e27aa035d0e300d6165c7d8406b8e42008400c85970132298c57b806a81330d5c04c406b93fa0fa43908a6311ce2394547806b0b4a001404cc90313d501ae48185f280572a2c1a4806b246500860088019093200841b781a504d6153401580bf045e037448389051212242c5548bd717a623543f48099034207bc31d8b5716aa408c91e8469040a1fcc18a81450282126c22282dd0545051611781a5069a0d6c101804703ba25dc22383db0cae1ba43724099804209ac01580bf01ba241c427822f0a9a06941bd8011003214142fd812b03be026405084230eda193c18a830b0aea000204cc26b0a9a241424d812b03be17ec33c890717ae026403b84230a9a0dbc21e8315173239ac55680e30b2504ae1ad859d07bd02664838bd704d604ac72c8098825712641b7890911aa242c3f4814104d6241c5eb89050a9a04ac0ef414187e20b340b187630e02016a095c49b0cf201e441d820f08462fcc18a40dd845e06940088e550a0a068472a850503de0dbc36480dc80b713d402d409b8b961624241809b08a6215a06eca931caa1ecc332886701ba22ec2bd8b5681bb172c439859f0c761534459849b10e20cd40c9844b086e195c27784ca817f00441e682ed015a1e9405f402b804209ac2a681a506de0dec00880190e421cac39981ef0a0a17ec0158907109e03741178dd7025a04ac05089030eda18fc327831517ba18a4312412d92060f7a095c26b120e08bc5eb872b03de1c840958e5912060c52095c22f121223544828865120e213c61f826b0bf61cac0f7854d06de126402183bd019a077c211807c81bb0044010826b0e42192462d82ed079a16649408202817f4a040ef40438e661cc41968589103200cc22985d91ac611342bb402b83de24dc481843c8043438c010802b0022006424c804311ce23b44728ab715ea165c4eb835d125a1aac3d987b50cca15c41f983ef017e288449d86a300ca0d0205fc8b3109a174c44c86ab0cf214142a788590b9614942cf888308f202fc3b686cd1a1a18a406484830ca617642bb40bf8a9e226445988710326112c21b865b0b56345205cc4d70a21018e0e6820c804300ac00880190042241c5548b3521c616941e682ed0f061aac2cb8a63227a0d344e089eb063604bc49d816a8043008417687b507c20fbc6568a5718b60c72016ca6311ce213445985890682268c2c780628057004400c802b21c6010c4728af50059010e2cb8a6306ba275a016c72b24321ccc398872b0e4214142a7876b00f220ec2cb89d706ba298c47388e509362a3c481820f17e627aa015c011015a0f3417687a50b2e169494089c080430f343c185e90b7a008402186db028e357a010c3cd05da1e0c2f485bd00861c440a3822922b232bc30680128023006400880210056))) (q (ReplayFast.packedGroup 6 0x21843f482031366038c020822f075630e461b838307ae0a02036c0050e1200f43c080190bd206ac1d4805b1bf208bc58486c31896080c4ad84970bea011c14b817902e6048c4c785ce80b7151c22e80b880370dbc729801b120e08bc5eb8ba700b500062a68315087a00f41b7800506f601b438482bb004202b449b85fb03de08bc483890b0cda000455686470c8a0b5c42787e901c617742ec8c39124901b618a843d007a0dbc002801906be006c117859900b70104101401b9ca6242c3f4854d120a11944838bd705ae2e645f988b50aae201c07185ed0d4a190c411883b0132083a008cf6900b620d4002801900222cfc00d401180b6103c41a800500221c243c0801904c625bc39085f70dc21b8c03683550d6a256c7b2843b1c46022c270406d8e121b8c37087810bd206ac26b84dd051a01b41fd862302f205cc8c881d7035a256c08384ab0ba9016e02d8f6880d71c243c0864918b6188c0fb8d5680b70044010859713d628841f78b3e80430014384878100321ad40b3845d01250046002801900223da441a8b3f00360084131401b8c9a241c482884f17ae21842cb81df16ba181c02089d680233da4002801b2432016c0088b330625016e8be92190d4e299c47688e5156e2bd415c8a931916107c2a690230c06015e53388e515ea2cfc33291bb01b6167c0c98e0e802317a417683cd0cc616f41d09159002237aa00dc00500321ad400d8313120e24244278bd711aa077c2a980470b5a0fbc3eb80211f36165c51189d70ae62fcc937820501be015c01585270c5e16a419882fb195d015e3c087ad0ca2316a015cb150f4a06f40918639018a14e45af893d0ec9006e00c80050d6a006c010802b207d014e3c081ab03ee059a015c5e90d6a1e041f787b5120e213c5eb85a50b2e27044eb804717e649bc3eb820501be125c0338147037a048c0628b5f03c619d412184590092216c10f40218e4a2f9a00dc5e905da0f3411886630b7a2b446b6915900231c4c5968085003a138c0cc40058032126400880210af201dc002836f007a069400d802b064a035c0f7872b0c76014c11781410102153c08781451831014e1ad8031823a080a015c01b069a00140d2803d0042004400c853101de03741388a8b03de1ab4018872b0c76153c1dc8cdb04c5006e00281a5007a0dbc00c8011004201dc2bc849900360c9406b81ef0e5618ec015810f1832241c4848aa917a623544708b5508d2014c021854f100e0b9c2a7872b1832241c5e98b5511c2242c3f4890911aa24144328aa90606016a015c1a501ae07bc31d836f00ee1264039854f010208bc015880704f2200c46989070bfe1804458884b0cca3434035402b85ba0b6c2a7832506de047410180cb00562d5445d8ab717a622cc44c890911a61dac6e1866500d6012c2ee813e80570b7416d854f0e56015c48389051212242c5548c3f17a6219446a87e908e22384181812d0aee00ac1a0860104f9015e3b58dc30cca0d0200dc005034a00f400c8021002210f418a801b021e0ee402b81ef0c7634144838bd717a6201c4d988e10a9e037c234860b0b21015e1dc810f007a0c5402b87b517b6241c1028bd70442053a00dc005062a10f40d2803d06de0064008802100ee15e424c80730a9e04643da8907120a24244858aa917a6219446a87e9013607bc31d820b11c22d546468807005e0c0c02982d7025a006c30085b31b7e09f4218813100ea195a00dc63b0b12006c415844b0bdd046601e872b023607ba002c00500320084008844106c20d5c0a58157028204642a780d7026618ec03b857909321cac040815b1832241c482890912162aa45e9880710ca23543f48b6d0269056e08e89bc8283134c0a086d90d59055e08e855a829700141ab8011004211041a6801900ee15e424c89f90a6203bc49080dd04e22a2c4f886ad0e5618ec2a7803104c6279c0a2c907120a24244858aa917a6201c43288d50fd204d64708b5505ce0c0c029805b825a016c30081371b7d04b62ff851d0b65016e17382e50682006c166843100b604d420940318f060bb41e68beb00620c6a021c55f0c16162a002c005002200840968042828317a42af860b09a622dc28f858d09be03fc6b287a12321035e06b814b0289010e0218005141628fc00c8011004201dc3c588e5151e23b455b88e713f20b7c4d98c4f01be08140a0814f148e18ec5ab84690b2239ec305414f967a34c40a5c7451159050600c8011004201dc3c588e5151e010c0028a0b13f2313c10289b3147e1c846988a470c76037c50582df11ce21c42a5854f0c161632002c04300320044010800500ee1e2c4728af511da2adc0a08c190f6617dc0a2861f08d2164407c90a8828b035c13d8b3c82831c8439580d70b4a04ce08e89c6800b01dc3c588e515ea20d41318b3f00ee1e2c4728af5151e239c2bc8057140627c416f8e450b4a001202bc72101ed010e00880210086015c096c5a5023304744e74057808628fc00c8011004201dc04d8a4713f201cc3c5863b0a9e239c43882d505ae27941e6878311ce22cc0b5814b0635010e008802100e6006403b878b11ca2bd44768ab70af21b2424c88590ed619942cf887f013604641798043146e38fc59f818707c208141a580f917c9010e192878b11ce239457a866510b21dac2cf883911da2adc02187b30a9e) (q (ReplayFast.packedGroup 6 0x10c729871d05b60b7448584c309821fa40d983bd077610b2008c009007a00040028019087a0c5401581ef0e560044117853105ae1b0c02187090f6a256c034890703c60ea465b4043807e0d7c729839312090046002801900221c2405680768023002401581ef087a00f400c8001000a00fc1af8e53120a0e4c00883b88057000400280190092010c02d40218d6a0f740a1802a801301b40108001000a1e0400c86c30036002438485b900eb256c35780691a4611f42408c5909c10026040848b0012293452380fb1c1e16942a789cf0c1601ea004c0810932002403a4081869a156c07c8169008e0acc03d8127163e11f405a821680131a9c8be8579167e299c61790f9032e23b447285f70c862adc57a807b0a66019400482ae80eb45f48af8a0313ba14f460c807507560b6448380f906d6011c3f2812680db0204298802100320014000806d00861c243c086c3189601a44ad866f075231643d4829703c6116424b8179010a1a3c094927114ce1a9c4728c5d15ea34144f24085808e13b2040c019000a008403680778d860c32021c7091ab21ad424281d50e86256c1ee804308ba1384691406d804220d400080050c9a006402d806d1e1e14c403b894913f229345238a0b13ca190c7078a670a9e04f203bc5311e1e45f43da8907120a213c59a88610f160c4459f89f114062f6c5c883ab03b101b600c80050002016c0108835008203bc036807513f229345238a0b0a9e0b7c70740758b4a2cfc4e3406d83fe010436187810bd2157c30585cf201e02cc0df832080b7356435a84850d32245426c8d071326022458f81030e2a2c5462d81bd089d0086002801900e600143c080010032008402982f30056126403680570013156c90d83250af245f49388a670d4e2cfc476885907e60fc455b85251106061c1a08009039e11d4341405785e63dbc1ff84b280a7157c5d9402b8d6a12145dc8d28804300640008005009200840088530804300840248001005627e45268a4714fa27943218a670d4e0b5c57888e708d206bc021402b809245f40108019000215e4002802b14ce1a9c47688e5156e2bd46458755124227cc5358a9b1ca6148433283f30fbe0d042a7800900ad00ae3618a4113e2277453882d70f6a2f6c4838909040a213c5eb88d51732169406f89c7008e1f5c7cd80530ae601a4015805b0c5e0bec22c826e80d31e043d686f30ce1016e58a802b037a22b40918c9722b1014e30584d3087e1642024c01902360002010c0190002001408d801185da0f343c086c3008207fc19080b315a2357c8ac8085165a012427c80130486069c2c884a31baa37ac3394001800a1e0400c800100420d34008805b0e1201a4029803d021e07bc1f4872b0f6a241c427801b045e1b0c1558c4b12b619bc10181fd08b2011c195920501a2049a029c019000a0004029802080b71e04029803d04d60d7c4b6810f0a9a30644838905109e006c040822f051e07ba029c10500371b0c7894011800a0064039837b0042000400280190932014c1b7803d04d600fc1af896d0a9a00440f7806d045e0d6c10180470d861f5c7cd801b1a2617ec482890919d6219446188d505b602444bd80f1097e131403a401b85e61e0400d81ab120a2c54461814711c603c2029c021000200140368104804300040028019004200f4135854d00a6043c1f4808700d207bc3958c19120e2414485884f0fd2016c27d822f07560b6461b8ce1067230e409c83d680b71c2408787810bd206ac02d83a91bf201dc1174087807a043c1f4826b0a9a0d7c7298905010e07bc3218ce1045e01040ef4087807a043c1f4835f1ca6241c42787810d6a0204118832b07aa11840ef4081821e08bc155859c80a7001400c807306f60084135854d007a0dbc00080050032126401f835f12da00440f780530bf6395467589051212219446188d500da02444bd80f1097e08bc26281d100eb0b742f686a51122211c035c04504ea1d92029c35f12da00440f7803f05e61e0400d8905118603c412586c303be011c3eb8f9b035610841d240118f021ad40088bb30ad201ac029402180423da2034c07500d101ce38487810d8631bc049406b9762318403940539e521a545ba847f09250086002801900a6008403580750712239457a835508ce17ec1e540758e121e0435a816712b6117422c8d2306b21382035c021000a014c38480010f0200642f481ab00b60ea46fc80690712239c472884d10c22bd4233806b00e901de61b86c30b6d01d68f3838880d71cac3d88d35055a280a034c5e90e12016c3c081ab0d6a059c4ad849708b2348c0bc81430ef217d42e28bb9057e18e2010c00500a6000400c82f3004201ac390838911ca2bd43da83e1195a1b0c19580690125014e00080530032165c4fe83e9167e288421181a280a7000400287810032014c2cb8a2300ea241c59a8087071101d6392854f0b2e0c943b586650f6a1ecc1f085ff0b3e20e403983891442239c47686430d4e364455b80630d0901ce5d98bb10e6e15a423f80bc80db0f3428440538032001400080110712239457a801b802217a43c08da71f3217dc1f08201035604ec7cd40118ab2014a000c00500320004298804101dd0006002864d0032004401e826b087a0c54000810f0772006c1af806d126e20447508907120a242c2cc884f17ae) (ReplayFast.packedGroup 6 0x3dec145854f00e2169408e80cc80e323b455b80bd01d2000c0a08131025a1a04038406580ca05b490c406581d205b4032927082db03a400183bf06ba0a2c35385db121d040675689570202081434484690a7d019630a807a802f103400b85a5109e2f5c06480571732019443440a98abe182c25780a9040d05ae16c83b51c9905a619f84850c2e32820b3c2250d6e09c416884910ee640ca0b1c6b50f7635642428b7f0e962b046fa40699c0e01a203fc85900fe0a120b0c7050ec609fc3cd4027804a009c5af892082bf239c02f91e28153157c054415b8bb60adc3cc41598802003a0abc5a70199055609c8954829f166c05b414d832216ca000c001090d052e00081748147000405141458002146a0a1c001046d05060008a74827f0004555413d80020e7209dc00109fd04d600082928267000412041318002419a096c0010ba104ae0008d5a8253000428b41278002466a08cc0011ea9045e0008394820f00042e641058002411a081c00106e903f6000917881f700047eb40ed80022512074c001069d038e0008a4a81bb00044fb40d980020bba068c00113c5033600089cc817b000452240bb8002294a05cc001143102de0008a26816b000438f40ad800228f2053c0011411028620190b91c6d0276140820f0da620ec261807881331af408a8407066501c600088e711ca21c492d82d700e101fe38185df17e901f60028223157d019657a83ef16e61ed459581950afa03a202bc3ef01b1007e26f86e68037000400d81a5045e007c1ca81a100ae14c400082ef0516176c0d281ef0c761bf43cc88fb15522ca4180844506b6080c287807a80af0004177828b0bb607bc31d86fd045e3a8c3cc844b11f623f447f8aa917a6235459481e7013a10bc4b28e4905ba1604219804b036204c40b6401f803e14c400d822f02560d6c15e820302e208d200fc0010036069417786fd045e007c14585db0f3223ec61f884f00ae13f404c8203084609c418a826b1d8e193c05040578002006c17781a5045e1bf400f828b0bb61e6447d805711ea212447e88d517ae213c61f8aa90a9e19e41b78dd700ca20dc03f8741085e026c18a807d05ae0ac406680c909e6083c3ea863f189e39ac23186050212206c1a8409b92063354350407f8a060244401401f8002006c00f84fd045e0694177807f11f623d4427842f013601d413581590141026e000884f187e00f433c82ef0a9e375c04c820308460c5421e82648133176c2a780cb099a19542bb407f80022a14177401f8002006c01e81a505de1bf4117836f003e21ac4688905085e2a1423988fb03ce07a45548c3f00ca1994457802c80cb1dec03285e5019a022c2bb82dd08961a32032c1810906112422980c90aed015e1e281e91bc900b62e5832d168636d200fc00100360694177822f161e2a1200dc00105fa006c49a8a3d13b642ec1ae802d034228dc487878b0bc6176c2f288e711da239459a823b161e2adc57a8165081a484c00f87dd090601943c888370c8e0832016c001147a00b411d85db00ae243a016c02d00af1ac42d2859700ad00b60008a3d126a243c3c585e30bb6239c4728b35161e017c57a8165081a361c50087dd13de2ecc433855f143d006e00d81a1005a0a2c0c5835d0f16239c587863100021e2c472828b0a9e291431d8f791006282416a82d70b4a11444fb89cd0c2a100c07c84b91f9500b60009173208200040d0917306ba1e2c47388b316da239457a88ed156e29b45298a450d461ed431d921300ca0fbc1f9802c8037006c0c5835d2082000428b878b11ca2a3c2d285a108a2273450c8615090a0d4c59e89f705ae01fa00dc0992082000404c835d0cf2145c529878b11ce23942b88af5151e199400d89f7073a2fcc3cf8b2b0645006e000835d0a2e1e2c00d8a4b010a035c905401b91ca2bd475a801a813302641a685310ab604bc0b890a6813300044f18c070bb6165c45c89d680af015c50f409380024322048c00105b2189a045c3c70bca033472640878002482a042c00108a1020602684df04c101de000922680eb182c05d405b8ee6016a036c06d0d7a121430e8c9e80d3157c26d8068807734147658ced05be0fd401d40738b8e279a00dc8e711661bac37b801a80db157c7098b3d022a374c07e84df02a901a628f85cf029a004a02ec6cd0cad016e45b86370025015e4e282711421014e28084e080931d04242807f054d011658b8ab28087186430d84c71fb100ce55e81ff035202da015c36503e100a61758365191d008e22580290bda0b3c1d6817b006500063e48000804310f43da401b91ca2bd447688d511ce230c0534019889600a430287d90bba17e46df40119e1e14c442a8905065e2c0c1314009869a3a242984005829a18442e74001803200140008009007a00440108709003616e43c086c300e601d2010c781004207bc24c801b045e00ac011810e80570fa416c804280470d7c01f872b064a0dbc2bc878106f6014c02b820300560fcc1f8804905b60b740118905118625ec25f84c50095008e1f883f30e56370c02e85230b3e1fb4448881d1026008c022404986b6153c32188070ee2231442880f112f634345ef827711b50116065835b05ba064c07684c512f6231446488c3102a207c4688117083606d43b2819d0bb20112015c35b06be190c01f872b06de)))) (q (q (ReplayFast.packedGroup 6 0x2d1a008c55f17420002001c2ff0003000c000822f002203a4298835b04063bf400d401180020364032803d051610bc1178011062a0b5c022826b1c4223ec013800300ae345c1af80990cf5015e000822f00220c5416b80d9085e019401e828b0bb60c1c02286210392388447d8bd704d6396456580c9019623fc3f4808b003619341b7868d0bda209441581b7173607b2022c001045e004418a80d900ca00f414585db1596032c10180270036000c30a866b02cd009e00d864d0002004418a800300ca00f4145822f01b219e4087805f07c621542ed8b5b21960a0473540118002019401e80030036335413585991dfa080a000c00300020044298855b08460492008c0011e2a000400180110d6227541388f0a802300040c589e50f16239457a866511da23544738b0f166a006c068891d0022275c34588670b96009c06d8820804f00040c589e510ce034448e80031dd21c843da816102161f72008c0030002062c00d86b713ca1e2c4728af50cca23bc3f480d1123a15e400880db0f6a025c7928b2b0f6e1c845df903518563fa40c1807f0fbd0046000818b13ca000c774807b0e42483a000c001010a00040438001002202ec001801b02c601da008c0010036000c00886b102d202e2008c001002203741f7800306ba006c3c588e515ea1ed43908d59010d004600080030036009c00880bb0732021a013c6b10ada02e2008c00106ba006c001878b11ca2bd403d8003014e245c60c400186ba006c32680030cf20efc0228011000221ec013869f1ed20a2c02b885503be154c85382730186011c16b833317ce1bb464e8e4911f623f4062884f100e231c763864b09421c843a58013030606ec09180df134e025404e405786f20a2a013c3bf06ba243c012c05701d10006008804506ba0004012886b120a154c1f787b50eba3972012c011008a2c3c4268b890512154a000c01100e20002008c01b0006004401280270d62286c13985a502ce26fa013c025002201141df835d0f16243c4738b0f1506009c02bc5db0515009e37485d70006023488385db00d1005e242884512290046022835d003619340018679004a004435889e912520b5c1f780168023004402283bf06ba006c32680030cf21e2c487807111ce23bc2eb855f161e21343f48a83004e015c374807d22c900960018169003500463d780450036000c01288350d3e1ac40b489e913f6017c008408d9292286c4fc8a0b0d621f4a012c0451e1e1ebc41a83bf06ba1e2c55d8b35004a059203dcee9176231844884071877e0d743c5890f11ce239447785e1161e213457a87e91b0e0c3c457866500fd01963d780e8808b011400181df0846429a000c06506ba1e2c4738b0f077e243c54186e90bae006c0018597000201f425885f480cb0d740af878a808b000c0b8856d200900c614580e8800703a41458003006214c402280d906de10bc0f7831505ae006c32686310bb6188404588fb11fa23fc56583070c8a191c5eb88d50fd2032406584cf0bda1a34413882b00ca19f41eb89a701622e6a032c64703da3c9475e872d02110116022808501d200c4298801b008a02f4353828b0a9e000c7bd80710226037416b88e719ee21c403283ab014e139c1d481490b4202e42d280cd0ac60b42032c6471ef623b446a82d70d4e03b462e809f1576032434683d711f208b2022c0310a6203a4001828b077e05b44f892710c62176c16b88fb121e2b2c1838bd7166a1a7c59c80c503c60e24023861501d60194501856f00f601140098481011901ee00e82fb01d2000c16b80310a62089c102832f134e0f8406f837702fa048c0cd8eac80cb00c429880e9000605b44f882d7077e0a2c2ed83070c42072431888ff0fd223ec5eb884f003619348fa867f0d39014639186ed01e21ce46468252806303a4001828b00ca03640f7803104d6155404880af069a0d6c10180e7021e0b6402d807b034a1a7c35482bd008e34dc03780f50c32014207acead01e61f1c0098ad5011901ee074800300ca00c404880af069a0d6c10180e7021e0b64364826b03de0364217828b0c4218c42ed86450c8e23ec47a88ff109e217c42485b100f603d409c8b770afa36fa07ac0d900be234475e86470c8a0dbc2f683d70766118c3818965151214ec025407b85b21cbc396807b1a7a012a073c40305e602841a284a101ea3ab2057c09100ca00c413580e90b32080c057810f08060bcc1bb8ead01ea0dac1a240af81d20a2c03280d90bb600c413580030c6223ec2cc88ff0fd223d442f889d0aaa07bc217836f064a0b640b585b107ca188406486450c8e133c3c7868d0bf2203c073409181d20a2c032803104d615540f7800306be02440519053020501ee06c872d11f2012c42081391b7a3ed202dc63b205100c603281ef01b210bc07480030516006c31888fb187e213c30a805b00620d341ad817719f6080a02dc615051603642ed854f0d3e1aa415e807b040613340658b8703c615dc048844701e6016c33a403180ca03640748003051618c447e88c711aa07bc217836f00620f641af809101460514057872312f63c34045810f04a20324216403181d2185403280d900060a2c31888fb17a607bc018810f05e63f2c39081008063019406c80e900060a2c31888fb109e10bc16c8b8700610196032808501d2019405e86a70006) (q (ReplayFast.packedGroup 6 0x1ec01280750f1623945478af511ce22cc59a80ad01ba043405d813d0ed6199442c808f00f20b3c418883b11d6115203dc07b0036021203dc6e9020a009400d80750f1601a403d801b0086168404b80b880f7239457a8b35003601d408680bb027a19943da875b011d01a600d80850036009403a878b11ca2bd414580bb027a2cfc05e87b50e4203dc04340658082021a012c01b00d2021200dc043018601f434f811300ca009403e80310036029c2ed8a7300f501f62cb8065004a00c400d80df13d50196032807d003604bc853400d818601940518403068a047475689a90942481466e80e1001a05cc0a9407d8072009400d807f011a176c03e8bf4811b0254046407f8036010c061807f0146100c050811d1d5a128203fc095003601fa01cc03903410096012809580360104853408d80360a2c03fc5970265009600d86fd21c5006e02180c30036009434f81128073010459c402580d20094021801b0186050c02083a90f36396c47d40258086006c374805f0186018c0588041007203fc33b845b2232034c74880948037023403f801b04e213f401291af17e9023603f80430dd20414703809d115a1b7454080c7002501fe03f81a1003600c42ed879911f62cd42d0808d227a27a2046c031003601fc2ed81a117ea03e430a8579008e03ac1ab80af0382153c0d0879911f62aa404688f5109223f446a8bd317ea018c3d7804306f627bc4f8863b01aa3df42c08f07089604b40558fc302b612f40ae8183024e127c391909518fa4772093cead159d03e60d0812701bf176c09f407f813a0414374804300fe025e30a8096813b1bf4922409780c6011c0758bcb0e8e3ab420286bb02f901fe8bb80310bb6006c09381a107de44f41ab809711ce239448788b315ea0a1c046876b186a01fa00dc0430186019400d80df19ea03e40a2815908062d1c4568591091a027209fc35717e902fe031813e8067001c05f400180660002015c02b000100a601480008007000c1414157846600020a8c5fd0001053e613800082930c840004145858600020a1c2950001003600680008083010400041418312000209fcc8f000104e64c28000826b15fc000413189f6000201cc039000104b600182e882570d0c000412585360002069c0d30001048e6f380008243357c000411d99460002089cc530001042e2568000820f3a5c000410399760002080cddd000103fe619800081fb44fc00040f59fb20002079cf1d000103c67f0800081cf3fac00040e398e2000206fcea70001036e746800081af2fec00040d196f60002067c2eb0001033600181ea8197000c1b140c986320002061c2ed000102fe00180ce816f0f2400040b183fe0002057c1f3000101ce1b2800080cb0d9c000406386e2000202fc7850001006e000836705da3a9c67a80f902b2006a024c60b071d010e000804901d2010c077805f0056077a02fc00300e6012402180e90516019435586fd1d5213dc27288fb11fa23d424c836100be2aa45e988d5123226f431d87071652215c2c0854f08962a640f2806280e7010c02483610199010e0008043008201cc8d7804880e70004021804101d200ac85340438092010c8d78049008601d4074828b0932029c12b86fd1d5223ec47e88f515522f4c46a8c4700fa09c430a80eb0a9e070403980af06ae27c2057c0030dfa2ca431d88570b021c1c225854100c720ac44884a903d5010e000852b214e00042958085000203a42bf81a10a560a2c8f18f3111f623f447a8aa917a6231c5b690e3000214ac8f183b101d215fc90c828b0a9e0c94024834d1532016c37e863b1652215c5ca82e703c6111c0218be7153625ec03184c507f1010e000804700de14ac02182eb01e6004c2a284a708d211ec34382050ac225cc0f040a786ae154204fc74309ba23c204ec5a1026a286a049c5a5027d01f61ab855280eb0d5c06e406586c2271202fc361138d015e00085bb163d012602b808500ae021c032804900fa017a024c057010e015c0428057015a298c4728a8f11ce029c032805f00ea037416f88b309ca012409581070ad621c203ac0750172053c00080b902420bdc0ab407586a6021202fc05700be021a01ac00106ca086c7f081711ff600d410980fe80bf015c05d80a700ca017c35a807501ba03f416f8093090a2d2c6ac407580020194014805f80ae02ec0538065015a298c4728af5151e017c03a80dd01fa2a1c76589370e42081469880b680eb017c02b80ad14c6239457a88e70176029c032854f00ea035c0424075918602b4071812b0286394c1bf887080bf015c03280750109015e02f805700ca03a4145809d11ce2c3c75486e90121027600087850f161a7c27b90a710de07fc02740958dda1062048c1f90001017e02b803109fa017a046caf3188d022e115800080af000403280570082139203ec16309c9015e03280e90516005c02b807b94c6438a036c27100d901c60008365017d005e35e801680cb019403b8065010a0194043800101d2019405e80a70516009c06e82df14ce153c473804110e218ec056406580ca2ce4074828b0f16239c58785db248d01a6295800080cb03a4145806900ca1b0c2ed807111f62cd4533927080e3000480f879880d30004020806581d20a2c0d0805f8f16015e4738b0f02a1011658e8000804f0a84000401b963e) (ReplayFast.packedGroup 6 0x5600d8001001600f400180111d5223d457a800500260c544b5811b04d5004e005801b00020044073821b003a0f84662808304d5001600080390036000c0d2803d00221b24087854f0bb63aa447d88f515ea217c002831507720fd45e38c35150e257c54c802516560cb419b884118ce0e2c1db8254800b00040058071057a1654135817109c9000e00580010036069401e8011000a0af427e801300ca12d400a801d087a008419480030f690086005800100ca17d4390859504d6182c0548069010100760058001091e039a00ac00b013e0302009c0010036001427e803d0022043c0098315096a00743998731002a337c60981910fbd0076000801b07ea06940088329150e000e2f185e5120e24145548b0f00061e6a00ac0010cf5004e005800501e2039c0d38c45006a022a002c00b000201c401e843d002601b40ef800b000201c403285f5062a1af401e804700c6001447a8af516e617dc04085e7095e014c1488f77209d001600d800b00ca17d400887990bae001408a401380360004005807100da09ac18a86bd034a004408783b91ea60ec479688fb11ea1c845eb885f17c60e0c101824b008e018c08186e7003e2a8c37180f309ae034c09c80b48023006c00580010dd21bf404881a4801b19e4005c00b0002006c00881ef00420af4354835f002a1c8c14585db0f322a2424e88fa8017006c00580b10022017c009828b0a9e176c3cc88fb187e0034061801d00c603fc3e28100803b008427b400d8002006c01c81ef00420af435480110bb61e6447e88d512ca0fb447a885f0a9e003418a810f0772009c2948c1300ae074c32281548027006c0008011001600340f7803d087a004c39583291e5a00742ed810f0bea04aa008c01b0002002c1ec86e900420af402f80b10cee4464011828b0bb61b9412580271d22004411a40278002006c0068315021e0ee41d883e31b5a2c62011c0010072006c005805f0dd202c433b84470e061c1437681ef00420af4354800d062a00f421e872b0f6a241c4828c3f17a62c3c4328c8d00c2118c24a88850e6a202401185db0b4600cc2bb40238002006c010800b00be1ba41ec80b10cee4464370811f1b8e14d427b80212232002c058805f001a018c011804d03321ddc03a909f01fd008e00081ef007a1cac00585d70a16049409d40218002006c01c800b0c9a003418a81ef0932008c1ec835f0c86010410180ef002a0a2c2a785db09e61e6417182e111f623f447f8c3f118e1fa425f897b098a13043468587021215dc79280a50365005600d800103de0d7c391864307b2003401e843d002a0084194871d021e241c2eb85db097a0124021876f0889008e00d80010016017c00683150162042c361804500820d340a08ccb0dd2080c22384590246004c14582f50bb61e6447d8c3f17ae15dc062811101fa26cc087401380360004005805f001a07bc01e843d0e560ca479685db021e01d4252400b8072000400d800d062a07bc0d2811703421bf431d828b00260dec2ed84f31d461e6417182e10896114c47d88fd11ea1a940058bd311aa231c06a8849108e22342c0804b003213243918f0d00a1006600d85db0a9e05347e140138002006c01c81170516069437e81a1001a0c540f7810f07723d4c1d883e31826016c47d88fd11ea2e545548bd311aa217c56b858107060714319400d8002004c15e823501d200ac00640138262003600081ef034a045c0d0863b05160034007c0010036069425a84e8801b000408b800f03be006c0008039022e0a2c007826b0aaa01ec039849903de069431d86fd03420c94086800d008e043c754806f076200fc02d88fd11ea23fc0098b950896114c17382e511aa21242a087e90a26006442e80550196008a007c07b00e6033c013802f0816003a03dc40901e901de000801b0a06043c1dc8e010785015e00d83b107ce04dc1c240438002006c01c864301860dec01e8315087a008419490ff120a178c2f282e1161e230c3cd86d107520f0412584630d22105201fc01b23f238d200ac001003600f401f80151e5900e6000836e80370364000c00100361392000c0010d4e00e2017c0570025000600d8077008603a4145802f00be006c0618001014642bc4738b0f1c420ea40a480b301ae101c2028f5b03be2c7c27b4001808600bc02f801b018600040a480b31a02077c008cd0702550006074801b000242bc4738b0f12260a2a000c0e9051600bc02f8043176600442b480010e16036c0a7400180be00045d94075818617d40838267042201d406d841480eb1c2c283405381b6030c06b839f028e4892008c05f0036010c06180110ef21c2c68380db01c6041c19d8c888023017c0088bb31a0e031c00e815100a63a42017c01b005e01da034c0b704be23c42e18120805f006c272802e80cb030c057821524d900e600d9270805f00e4145801b0bb6077c00d802f0b4a03bc60389c48073006c049402f808601cc77880c302b2004c00d805709ed009630083fd0f6d006e02180c30036009409480bf00710096012801b00c9009600d808500f601a400d802500ea1e2c47787e911da2adc46a88e511ce02b406e80ed0086153c03e802f017a09c40a5807f8e82185416484050f8d00be459863b0b022b5c42b8803005e112c17086a50d1a20c40848b7d019901f6034801b0a9e))) (q (q (ReplayFast.packedGroup 4 0x40188039001a069428185db1d46112c4bc88fb15523aac5c582bd11ea212444e854f0e521c9c27981c7000e09ac00480a3062a09b417180e50b3e004e2fc847700310026074800b000204d41dc40078062006c002800301d2002c00085db12f223ec55481a517160af430a833e800b000c000835e8007002c0018741000a017c35b80d104e632c481a8c2b08de10e456a809908bd0016000800b0006001400382bd0b2a01fc13540078016000c04c80058036000400581a500061d041458011021e153c2ed879911f62aa461f8bd7000a0af427e84b50b2a34742bb84e504d6078c06282c900c61854064811900ce03ea002c00b0002000c3a0809b062a1af407b81150d2e09ac044820506662e9c627819f04060d340238f828007002c0018005018602fc2724005803600040058003005210f405886b700be00f4008810f000a3cb4041872104d61a5400b804e800b002c000801b0006043c1d88029077210f418a86b7007a00443cd8f2d1826337c47d88f50e421ccc398819117ae2bd442f852300f20e0c40e883b049600ec00f81230011000e0008039003600f400886c9034a000c0028013062a153c2ed8ea911f623f447a8aa9187e235457a8849186a009400a82bd09fa12d468e800f005a15dc320882d10e601740668059000d) (ReplayFast.packedGroup 3 0x224c03540078062006c002800301d2000401c800704d615540048503034a176c4bc8ea311f623f447a8aa911aa231c75591dd159a0714007837b014609d418a826d1085003e018800101d2002c001800704d6155409a8076801b13f40074009800600140748011003600040188039001a140c0d287210e4e1ca42a785db12f223ec47a8aa9187e22744248b8b057a002434f8157062a0054135818507720b8417180170896039401b80130095005e001801b000a00040088031001606945c582bd0bb6153c281865d0aee078c27280c500c6011c0648245049202dc10c82d2802b03dc0054009800a004400d800301d2)) (q (ReplayFast.packedGroup 2 0xc13580050cf5000e074800b0002001415e80030b4609cc0b38202800b000c005804109c9000e000803100060014281800c800b03a4001801b0002001401c80110062002428181a50932001c34f8157062a176c279897907720b7c17088fb11fa2aa461f88d5118e005c5668e110896114c26180371086) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477269 : (runProg 6 (evenMask 217) (s2477269,get4 s2477269 0) p2477269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h42 h44 h56 h58 h59 h61 h84 h106 h112 h113 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477269 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3386,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z889,Z4083,Z889,Z889⟩,Z1572,Z2398⟩,⟨⟨(R u71 Z308 71),Z3649,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1073 6),Z1777,Z2610⟩,⟨⟨Z519,Z3880,Z519,Z519⟩,Z1271,(R u70 Z1938 70),(R u56 Z2766 56)⟩,⟨⟨Z682,Z3977,Z682,Z682⟩,Z1445,Z2181,(R u121 Z2977 121)⟩⟩,⟨⟨⟨Z35,Z3467,Z35,Z35⟩,⟨Z939,Z4126,Z939,Z939⟩,(R (R u32 Z1609 32) u64 64),Z2421⟩,⟨⟨(R u1 Z370 1),Z3733,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1113 7),Z1828,(R u56 Z2648 56)⟩,⟨⟨Z574,Z3909,Z574,Z574⟩,Z1320,(R u7 Z1976 7),Z2806⟩,⟨⟨(R u71 Z723 71),Z4001,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1477 u125 125),(R u44 (R u42 Z2237 42) 44),(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3519,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),Z4153,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u65 Z1681 65),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z412 65),Z3801,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1152 71),Z1860,(R u84 Z2688 84)⟩,⟨⟨Z610,Z3933,Z610,Z610⟩,Z1365,(R Z2033 u48 48),Z2843⟩,⟨⟨Z792,Z4022,Z792,Z792⟩,(R u32 Z1496 32),Z2309,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3591,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1041,Z1742,Z2578⟩,⟨⟨Z484,Z3841,Z484,Z484⟩,(R u57 Z1231 57),(R Z1900 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z644 6),Z3955,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1394 32),(R u121 Z2104 121),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z840 u113 113),Z4060,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1534,Z2339,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3415,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z913,Z4088,Z913,Z913⟩,Z1578,(R Z2407 u48 48)⟩,⟨⟨(R u71 Z312 71),Z3665,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1086 70),Z1784,(R Z2619 u59 59)⟩,⟨⟨Z525,Z3884,Z525,Z525⟩,(R Z1292 u58 58),(R u70 Z1947 70),Z2784⟩,⟨⟨(R u7 Z694 7),Z3983,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1453 u61 61),Z2214,Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3472,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z981 84),Z4131,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1640,Z2427⟩,⟨⟨(R u1 Z383 1),Z3754,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1122 7),Z1835,(R u56 Z2653 56)⟩,⟨⟨(R Z578 u108 108),Z3915,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1330,(R u71 Z1994 71),(R u56 Z2810 56)⟩,⟨⟨(R u71 Z730 71),Z4005,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,Z2276,(R u128 Z3200 128)⟩⟩,⟨⟨⟨Z189,Z3559,Z189,Z189⟩,⟨(R u84 Z1003 84),Z4159,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1699,(R u57 Z2505 57)⟩,⟨⟨(R u42 Z431 42),Z3808,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1158,(R Z1875 u5 5),Z2700⟩,⟨⟨Z618,Z3937,Z618,Z618⟩,(R Z1373 u123 123),(R Z2060 u120 120),Z2847⟩,⟨⟨(R u1 Z802 1),Z4027,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1512,Z2317,(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3614,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1051 u69 69),Z1746,Z2582⟩,⟨⟨Z496,Z3860,Z496,Z496⟩,Z1237,Z1905,Z2753⟩,⟨⟨(R u6 Z651 6),Z3961,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1405,(R Z2112 u106 106),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z863,Z4065,Z863,Z863⟩,(R u32 Z1538 32),(R u112 Z2358 112),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3425,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z925 84),Z4106,(R u84 Z925 84),(R u84 Z925 84)⟩,(R Z1583 u96 96),(R u112 Z2412 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3689,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1095 70),Z1795,Z2630⟩,⟨⟨(R u44 Z531 44),Z3897,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1297,Z1952,Z2788⟩,⟨⟨(R u7 Z701 7),Z3987,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1459,(R (R Z2221 u108 108) u123 123),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3495,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z986 84),Z4137,(R u84 Z986 84),(R u84 Z986 84)⟩,(R u1 Z1653 1),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R u65 Z396 65),Z3775,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),(R Z1846 u108 108),(R u56 Z2664 56)⟩,⟨⟨Z584,Z3921,Z584,Z584⟩,(R Z1345 u59 59),(R u71 Z2002 71),(R u56 Z2814 56)⟩,⟨⟨(R u32 Z742 32),Z4011,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1485 32),Z2289,Z3231⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3570,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1022,Z4166,Z1022,Z1022⟩,(R u42 Z1707 42),Z2548⟩,⟨⟨Z448,Z3827,Z448,Z448⟩,(R u84 Z1190 84),Z1881,(R Z2722 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3943,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1378,(R u57 (R u42 Z2072 42) 57),(R Z2854 u120 120)⟩,⟨⟨(R u1 Z809 1),Z4048,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1517,(R Z2326 u125 125),Z3317⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3620,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1056 u69 69),Z1760,(R Z2589 u113 113)⟩,⟨⟨Z503,Z3866,Z503,Z503⟩,(R u121 Z1252 121),(R u6 Z1918 6),(R u56 Z2757 56)⟩,⟨⟨(R u70 Z664 70),Z3967,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u84 Z1415 84),(R u42 Z2126 42),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u84 Z872 84),Z4071,(R u84 Z872 84),(R u84 Z872 84)⟩,(R u32 Z1543 32),(R u112 Z2369 112),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z931 84),Z4111,(R u84 Z931 84),(R u84 Z931 84)⟩,(R u32 Z1592 32),(R u112 Z2416 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3708,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1102 70),Z1799,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z554,Z3903,Z554,Z554⟩,Z1316,(R u7 Z1967 7),(R Z2801 u120 120)⟩,⟨⟨Z709,Z3995,Z709,Z709⟩,Z1466,(R u44 (R u42 Z2227 42) 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3501,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z992 84),Z4148,(R u84 Z992 84),(R u84 Z992 84)⟩,(R u65 Z1670 65),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u65 Z405 65),Z3784,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),(R Z1850 u108 108),Z2681⟩,⟨⟨Z599,Z3927,Z599,Z599⟩,Z1351,Z2011,Z2819⟩,⟨⟨(R u112 Z769 112),Z4016,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1491,(R Z2302 u61 61),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3577,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1034,Z1722,(R Z2563 u58 58)⟩,⟨⟨(R Z469 u106 106),Z3833,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u57 Z1223 57),Z1889,Z2729⟩,⟨⟨(R u6 Z635 6),Z3949,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1385,(R u57 Z2080 57),(R u56 Z2862 56)⟩,⟨⟨(R u65 Z826 65),Z4054,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1529 u96 96),(R u42 Z2334 42),Z3321⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3641,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1065 6),Z1771,Z2594⟩,⟨⟨Z510,Z3875,Z510,Z510⟩,(R u121 Z1260 121),(R u6 Z1924 6),Z2761⟩,⟨⟨(R u70 Z673 70),Z3973,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1424 u96 96),Z2170,(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125)⟩,⟨⟨Z880,Z4076,Z880,Z880⟩,Z1550,Z2393,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3388,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z896,Z4084,Z896,Z896⟩,Z1573,Z2399⟩,⟨⟨(R u71 Z309 71),Z3651,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1074 6),Z1778,(R Z2615 u59 59)⟩,⟨⟨Z521,Z3881,Z521,Z521⟩,Z1274,(R u70 Z1940 70),(R u56 Z2767 56)⟩,⟨⟨Z686,Z3978,Z686,Z686⟩,(R Z1450 u61 61),(R Z2196 u59 59),(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3469,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z942,Z4127,Z942,Z942⟩,(R (R u32 Z1610 32) u64 64),Z2422⟩,⟨⟨(R u1 Z373 1),Z3735,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1116 7),Z1829,Z2649⟩,⟨⟨(R Z575 u108 108),Z3910,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1321,(R u7 Z1978 7),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z726 71),Z4002,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),(R u44 (R u42 Z2238 42) 44),(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3521,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1000 84),Z4155,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u65 Z1684 65),(R u57 Z2499 57)⟩,⟨⟨Z417,Z3803,Z417,Z417⟩,(R u71 Z1153 71),Z1866,(R u84 Z2689 84)⟩,⟨⟨Z612,Z3934,Z612,Z612⟩,(R Z1370 u123 123),(R u112 Z2039 112),Z2844⟩,⟨⟨(R u1 Z795 1),Z4023,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1497 32),Z2311,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3593,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1043,(R Z1743 u106 106),Z2579⟩,⟨⟨Z490,Z3854,Z490,Z490⟩,(R u57 Z1232 57),(R Z1901 u69 69),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z647 6),Z3956,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1399 u20 20),(R u121 Z2106 121),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z845,Z4061,Z845,Z845⟩,(R u32 Z1535 32),(R u42 Z2346 42),Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3417,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z916,Z4089,Z916,Z916⟩,Z1579,(R u112 Z2409 112)⟩,⟨⟨(R u71 Z313 71),Z3668,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1089 70),Z1786,(R Z2620 u59 59)⟩,⟨⟨Z526,Z3886,Z526,Z526⟩,(R Z1293 u58 58),(R u70 Z1949 70),Z2785⟩,⟨⟨(R u7 Z695 7),Z3984,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1454 u61 61),(R (R Z2217 u108 108) u123 123),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3488,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z982 84),Z4133,(R u84 Z982 84),(R u84 Z982 84)⟩,(R u1 Z1644 1),Z2434⟩,⟨⟨(R u1 Z385 1),Z3756,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1124 7),Z1837,(R u56 Z2658 56)⟩,⟨⟨(R Z579 u108 108),Z3916,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1333,(R u71 Z1997 71),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z732 71),Z4006,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1482 32),Z2278,Z3201⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3563,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,Z4160,Z1004,Z1004⟩,(R u42 Z1701 42),(R u57 Z2506 57)⟩,⟨⟨(R u42 Z437 42),Z3823,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1163,(R Z1876 u5 5),Z2707⟩,⟨⟨Z619,Z3938,Z619,Z619⟩,(R Z1374 u123 123),Z2064,Z2849⟩,⟨⟨(R u1 Z804 1),Z4029,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,Z2320,(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3615,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1053 u69 69),Z1749,Z2583⟩,⟨⟨Z498,Z3861,Z498,Z498⟩,(R u121 Z1246 121),(R u6 Z1912 6),(R u56 Z2754 56)⟩,⟨⟨(R u6 Z653 6),Z3962,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u84 Z1409 84),(R u44 (R u42 Z2119 42) 44),(R u57 Z2926 57)⟩,⟨⟨(R Z866 u20 20),Z4067,(R Z866 u20 20),(R Z866 u20 20)⟩,(R u32 Z1539 32),(R u112 Z2359 112),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z926 84),Z4107,(R u84 Z926 84),(R u84 Z926 84)⟩,(R Z1584 u96 96),(R u112 Z2413 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3691,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1097 70),Z1796,Z2639⟩,⟨⟨(R u44 Z534 44),Z3898,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1306,Z1958,Z2796⟩,⟨⟨(R u7 Z703 7),Z3988,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1460,(R Z2222 u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨⟨Z88,Z3496,Z88,Z88⟩,⟨(R u84 Z987 84),Z4138,(R u84 Z987 84),(R u84 Z987 84)⟩,(R u1 Z1655 1),(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u65 Z399 65),Z3776,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),(R Z1847 u108 108),Z2675⟩,⟨⟨Z586,Z3922,Z586,Z586⟩,(R Z1346 u59 59),(R u71 Z2003 71),(R u56 Z2815 56)⟩,⟨⟨(R u32 Z745 32),Z4012,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1487,(R Z2297 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3572,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1025 u5 5),Z4167,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u42 Z1710 42),Z2551⟩,⟨⟨Z450,Z3828,Z450,Z450⟩,(R (R Z1213 u96 96) u120 120),Z1883,(R Z2724 u61 61)⟩,⟨⟨(R Z628 u69 69),Z3944,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1379,(R u57 (R u42 Z2074 42) 57),(R Z2855 u120 120)⟩,⟨⟨(R u1 Z811 1),Z4049,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,(R Z2327 u125 125),Z3318⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3623,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1057,Z1763,(R Z2590 u113 113)⟩,⟨⟨Z504,Z3868,Z504,Z504⟩,(R u121 Z1255 121),(R u6 Z1920 6),Z2758⟩,⟨⟨(R u70 Z667 70),Z3968,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u84 Z1416 84),(R u44 (R u42 Z2128 42) 44),(R u121 Z2933 121)⟩,⟨⟨(R u84 Z873 84),Z4072,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u32 Z1544 32),(R u112 Z2371 112),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3445,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z933 84),Z4112,(R u84 Z933 84),(R u84 Z933 84)⟩,(R u32 Z1595 32),(R u112 Z2418 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3710,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1103 70),Z1800,(R Z2645 u123 123)⟩,⟨⟨Z556,Z3904,Z556,Z556⟩,Z1317,(R u7 Z1968 7),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z714 71),Z3996,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R u44 Z2231 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3505,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z993 84),Z4150,(R u84 Z993 84),(R u84 Z993 84)⟩,(R u65 Z1673 65),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z408 65),Z3786,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1146 71),(R Z1851 u108 108),(R u84 Z2682 84)⟩,⟨⟨(R Z601 u5 5),Z3928,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1353,(R u56 Z2014 56),Z2823⟩,⟨⟨(R u112 Z772 112),Z4017,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1492 32),Z2304,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3579,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1035,Z1725,(R Z2565 u58 58)⟩,⟨⟨(R Z472 u106 106),Z3835,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u57 Z1225 57),Z1890,Z2730⟩,⟨⟨(R u6 Z638 6),Z3950,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1387 32),(R u57 Z2081 57),(R u56 Z2863 56)⟩,⟨⟨(R u65 Z830 65),Z4056,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1530 u96 96),(R u42 Z2335 42),Z3323⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3642,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1067 6),Z1773,Z2595⟩,⟨⟨Z512,Z3876,Z512,Z512⟩,(R u121 Z1261 121),(R u6 Z1925 6),Z2762⟩,⟨⟨(R u70 Z676 70),Z3974,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,(R u44 Z2175 44),(R u121 Z2973 121)⟩,⟨⟨(R u84 Z882 84),Z4078,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1552,Z2394,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z4085,Z898,Z898⟩,Z1575,Z2401⟩,⟨⟨(R u71 Z310 71),Z3661,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1076 6),Z1780,(R Z2616 u59 59)⟩,⟨⟨Z522,Z3882,Z522,Z522⟩,Z1277,(R u70 Z1941 70),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z688 7),Z3979,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1451 u61 61),Z2207,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3470,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z950,Z4129,Z950,Z950⟩,(R (R u32 Z1612 32) u64 64),Z2424⟩,⟨⟨(R u1 Z376 1),Z3737,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1118 7),Z1831,Z2650⟩,⟨⟨(R Z576 u108 108),Z3911,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1322,(R u71 Z1988 71),(R u56 Z2808 56)⟩,⟨⟨(R u71 Z727 71),Z4003,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1479 u125 125),(R u44 (R u42 Z2239 42) 44),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3522,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1001 84),Z4156,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R Z1687 u113 113),(R u57 Z2502 57)⟩,⟨⟨Z421,Z3805,Z421,Z421⟩,(R u71 Z1155 71),Z1869,(R u84 Z2693 84)⟩,⟨⟨Z613,Z3935,Z613,Z613⟩,(R Z1371 u123 123),(R u112 Z2042 112),Z2845⟩,⟨⟨(R u1 Z798 1),Z4025,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2313,Z3257⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3596,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1045,(R Z1744 u106 106),Z2580⟩,⟨⟨Z493,Z3858,Z493,Z493⟩,(R u57 Z1234 57),(R Z1902 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z648 6),Z3959,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u84 Z1403 84),(R u121 Z2107 121),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z852,Z4062,Z852,Z852⟩,(R u32 Z1536 32),(R u42 Z2348 42),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z919 u20 20),Z4103,(R Z919 u20 20),(R Z919 u20 20)⟩,(R Z1581 u96 96),(R u112 Z2410 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3670,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1091 70),Z1789,Z2626⟩,⟨⟨Z527,Z3895,Z527,Z527⟩,(R Z1294 u58 58),(R u70 Z1950 70),Z2786⟩,⟨⟨(R u7 Z697 7),Z3985,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1455,(R (R Z2219 u108 108) u123 123),(R u128 Z3089 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3489,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z984 84),Z4134,(R u84 Z984 84),(R u84 Z984 84)⟩,(R u1 Z1647 1),(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u1 Z386 1),Z3757,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1126 7),Z1841,(R u56 Z2659 56)⟩,⟨⟨Z580,Z3919,Z580,Z580⟩,Z1339,(R u71 Z1999 71),(R u56 Z2812 56)⟩,⟨⟨Z735,Z4009,Z735,Z735⟩,(R u32 Z1483 32),Z2283,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3564,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1013,Z4161,Z1013,Z1013⟩,(R u42 Z1704 42),Z2541⟩,⟨⟨(R u42 Z440 42),Z3825,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u56 (R u32 Z1172 32) 56),Z1879,Z2713⟩,⟨⟨Z622,Z3941,Z622,Z622⟩,Z1375,(R u57 (R u42 Z2067 42) 57),Z2850⟩,⟨⟨(R u1 Z806 1),Z4030,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,(R Z2323 u125 125),(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3616,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1054 u69 69),Z1752,Z2586⟩,⟨⟨Z500,Z3862,Z500,Z500⟩,(R u121 Z1249 121),(R u6 Z1914 6),(R u56 Z2755 56)⟩,⟨⟨Z656,Z3965,Z656,Z656⟩,(R u84 Z1410 84),(R u42 Z2122 42),(R u57 Z2927 57)⟩,⟨⟨(R Z868 u20 20),Z4068,(R Z868 u20 20),(R Z868 u20 20)⟩,(R u32 Z1540 32),Z2363,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z928 84),Z4108,(R u84 Z928 84),(R u84 Z928 84)⟩,(R Z1585 u96 96),(R u112 Z2414 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3696,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1099 70),Z1797,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u44 Z537 44),Z3901,(R u44 Z537 44),(R u44 Z537 44)⟩,Z1308,(R u7 Z1962 7),Z2797⟩,⟨⟨(R u7 Z704 7),Z3991,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,(R u44 (R u42 Z2225 42) 44),Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3498,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z990 84),Z4139,(R u84 Z990 84),(R u84 Z990 84)⟩,(R u1 Z1659 1),(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R u65 Z402 65),Z3778,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1139 71),Z1848,Z2676⟩,⟨⟨Z590,Z3925,Z590,Z590⟩,(R Z1347 u59 59),(R u71 Z2004 71),Z2817⟩,⟨⟨(R u32 Z751 32),Z4013,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1488,(R Z2299 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3574,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1027 u5 5),Z1716,Z2557⟩,⟨⟨Z453,Z3829,Z453,Z453⟩,Z1216,Z1884,(R Z2725 u61 61)⟩,⟨⟨(R Z631 u69 69),Z3947,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1381 32),(R u57 Z2076 57),(R Z2856 u120 120)⟩,⟨⟨(R u65 Z821 65),Z4051,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,(R Z2328 u125 125),Z3319⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3625,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1060 6),Z1768,(R Z2591 u113 113)⟩,⟨⟨Z506,Z3873,Z506,Z506⟩,(R u121 Z1257 121),(R u6 Z1921 6),Z2759⟩,⟨⟨(R u70 Z668 70),Z3969,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1417,(R u44 (R u42 Z2130 42) 44),(R u121 Z2934 121)⟩,⟨⟨(R u84 Z875 84),Z4074,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1547,(R Z2380 u106 106),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3446,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z4123,Z935,Z935⟩,(R u32 Z1598 32),Z2419⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3719,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1105,(R u44 Z1804 44),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z559,Z3907,Z559,Z559⟩,Z1318,(R u7 Z1971 7),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z717 71),Z3997,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1471,(R u44 Z2232 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3506,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z995 84),Z4151,(R u84 Z995 84),(R u84 Z995 84)⟩,(R u65 Z1675 65),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z409 65),Z3787,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1148 71),Z1852,(R u84 Z2683 84)⟩,⟨⟨(R Z602 u5 5),Z3929,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1354,(R u56 Z2017 56),Z2824⟩,⟨⟨(R u112 Z778 112),Z4018,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 Z1493 32),Z2306,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3581,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1037,Z1731,(R Z2566 u58 58)⟩,⟨⟨(R Z473 u106 106),Z3837,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u57 Z1226 57),Z1892,Z2736⟩,⟨⟨(R u6 Z641 6),Z3951,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1388 32),(R u57 Z2083 57),(R u56 Z2866 56)⟩,⟨⟨(R u65 Z832 65),Z4057,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1531 u96 96),(R u42 Z2336 42),Z3325⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3644,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1069 6),Z1774,Z2598⟩,⟨⟨Z513,Z3877,Z513,Z513⟩,Z1263,Z1926,(R u56 Z2764 56)⟩,⟨⟨(R u70 Z677 70),Z3975,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1433,(R u44 Z2177 44),(R u121 Z2974 121)⟩,⟨⟨(R u84 Z884 84),Z4080,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1553,Z2395,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3410,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z911,Z4087,Z911,Z911⟩,Z1576,(R Z2404 u48 48)⟩,⟨⟨(R u71 Z311 71),Z3663,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1077 6),Z1783,(R Z2618 u59 59)⟩,⟨⟨Z524,Z3883,Z524,Z524⟩,(R Z1291 u58 58),(R u70 Z1944 70),Z2770⟩,⟨⟨(R u7 Z691 7),Z3980,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1452 u61 61),Z2209,(R Z2998 u106 106)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3471,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z979 84),Z4130,(R u84 Z979 84),(R u84 Z979 84)⟩,(R (R u32 Z1613 32) u64 64),Z2425⟩,⟨⟨(R u1 Z379 1),Z3739,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),Z1832,(R u56 Z2652 56)⟩,⟨⟨(R Z577 u108 108),Z3912,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1327,(R u71 Z1993 71),(R u56 Z2809 56)⟩,⟨⟨(R u71 Z729 71),Z4004,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1480 u125 125),(R u44 Z2243 44),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3524,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1002 84),Z4157,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1693,(R u57 Z2503 57)⟩,⟨⟨(R u42 Z428 42),Z3806,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u71 Z1156 71),(R Z1874 u5 5),(R Z2694 u120 120)⟩,⟨⟨Z616,Z3936,Z616,Z616⟩,(R Z1372 u123 123),(R u112 Z2048 112),Z2846⟩,⟨⟨(R u1 Z800 1),Z4026,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1500,Z2315,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3613,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1048,(R Z1745 u106 106),Z2581⟩,⟨⟨Z495,Z3859,Z495,Z495⟩,(R u57 Z1235 57),(R Z1904 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3960,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1404,(R u121 Z2109 121),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z854,Z4063,Z854,Z854⟩,(R u32 Z1537 32),(R u112 Z2357 112),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z921 u20 20),Z4104,(R Z921 u20 20),(R Z921 u20 20)⟩,(R Z1582 u96 96),(R u112 Z2411 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3671,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1093 70),Z1794,Z2627⟩,⟨⟨Z528,Z3896,Z528,Z528⟩,(R Z1295 u58 58),(R u70 Z1951 70),Z2787⟩,⟨⟨(R u7 Z700 7),Z3986,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R (R Z2220 u108 108) u123 123),(R u128 Z3091 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3491,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z985 84),Z4135,(R u84 Z985 84),(R u84 Z985 84)⟩,(R u1 Z1649 1),(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z391,Z3763,Z391,Z391⟩,(R u7 Z1127 7),Z1844,Z2661⟩,⟨⟨Z583,Z3920,Z583,Z583⟩,(R Z1344 u59 59),(R u71 Z2000 71),(R u56 Z2813 56)⟩,⟨⟨Z739,Z4010,Z739,Z739⟩,(R u32 Z1484 32),Z2287,Z3211⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3566,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1019,Z4165,Z1019,Z1019⟩,Z1705,Z2545⟩,⟨⟨Z442,Z3826,Z442,Z442⟩,(R u56 (R u32 Z1178 32) 56),Z1880,(R Z2721 u61 61)⟩,⟨⟨Z625,Z3942,Z625,Z625⟩,(R u32 Z1376 32),(R u57 (R u42 Z2070 42) 57),(R Z2853 u120 120)⟩,⟨⟨(R u1 Z808 1),Z4031,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1516,(R Z2325 u125 125),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3619,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1055 u69 69),Z1754,(R Z2588 u113 113)⟩,⟨⟨Z501,Z3864,Z501,Z501⟩,(R u121 Z1251 121),(R u6 Z1915 6),(R u56 Z2756 56)⟩,⟨⟨(R u70 Z661 70),Z3966,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1411,(R u42 Z2124 42),(R u57 Z2928 57)⟩,⟨⟨(R Z871 u20 20),Z4070,(R Z871 u20 20),(R Z871 u20 20)⟩,(R u32 Z1541 32),Z2365,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3441,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z929 84),Z4110,(R u84 Z929 84),(R u84 Z929 84)⟩,(R u32 Z1589 32),(R u112 Z2415 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3707,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1100 70),Z1798,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z548,Z3902,Z548,Z548⟩,Z1312,(R u7 Z1965 7),(R Z2800 u120 120)⟩,⟨⟨(R u7 Z706 7),Z3992,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1465,(R u44 (R u42 Z2226 42) 44),Z3178⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3500,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z991 84),Z4147,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1661,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨(R u65 Z403 65),Z3780,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1142 71),(R Z1849 u108 108),(R u84 Z2677 84)⟩,⟨⟨Z596,Z3926,Z596,Z596⟩,(R Z1348 u59 59),Z2005,Z2818⟩,⟨⟨(R Z761 u48 48),Z4014,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1490,(R Z2301 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3575,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1032,Z1720,(R Z2562 u58 58)⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,(R u57 Z1220 57),Z1886,(R Z2726 u61 61)⟩,⟨⟨Z633,Z3948,Z633,Z633⟩,(R u32 Z1382 32),(R u57 Z2078 57),(R Z2857 u120 120)⟩,⟨⟨(R u65 Z824 65),Z4053,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1528 u96 96),Z2329,Z3320⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3635,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1063 6),Z1769,(R Z2592 u113 113)⟩,⟨⟨Z507,Z3874,Z507,Z507⟩,(R u121 Z1258 121),(R u6 Z1923 6),Z2760⟩,⟨⟨(R u70 Z670 70),Z3970,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u84 Z1421 84),(R (R u42 Z2142 42) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z878,Z4075,Z878,Z878⟩,Z1549,Z2382,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3458,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z937,Z4125,Z937,Z937⟩,(R u32 Z1604 32),Z2420⟩,⟨⟨Z368,Z3721,Z368,Z368⟩,Z1110,Z1826,Z2647⟩,⟨⟨Z564,Z3908,Z564,Z564⟩,Z1319,(R u7 Z1973 7),(R Z2805 u120 120)⟩,⟨⟨(R u71 Z720 71),Z3998,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1476 u125 125),(R u44 Z2233 44),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3517,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),Z4152,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u65 Z1679 65),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z411 65),Z3789,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1150 71),Z1854,Z2687⟩,⟨⟨Z609,Z3930,Z609,Z609⟩,Z1360,(R u56 Z2023 56),Z2832⟩,⟨⟨(R Z786 u96 96),Z4020,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1494 32),Z2307,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3589,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1039,(R Z1741 u106 106),(R Z2567 u58 58)⟩,⟨⟨Z474,Z3839,Z474,Z474⟩,(R u57 Z1229 57),Z1895,Z2742⟩,⟨⟨(R u6 Z642 6),Z3952,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1391,(R u121 Z2102 121),(R u56 Z2872 56)⟩,⟨⟨(R u65 Z835 65),Z4058,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1533 u96 96),Z2337,Z3327⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3645,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1071 6),Z1775,Z2607⟩,⟨⟨Z516,Z3879,Z516,Z516⟩,Z1269,(R u70 Z1935 70),(R u56 Z2765 56)⟩,⟨⟨(R u70 Z679 70),Z3976,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1439,(R u44 Z2179 44),(R u121 Z2976 121)⟩,⟨⟨(R u84 Z886 84),Z4081,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1571,Z2396,Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477269 ok2477269)
