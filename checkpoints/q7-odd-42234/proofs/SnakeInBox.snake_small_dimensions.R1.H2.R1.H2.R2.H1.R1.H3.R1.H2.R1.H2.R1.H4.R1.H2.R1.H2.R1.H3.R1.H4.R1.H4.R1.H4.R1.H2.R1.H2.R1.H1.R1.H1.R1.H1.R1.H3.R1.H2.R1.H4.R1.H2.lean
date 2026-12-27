import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2434713 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102264782405656) (lf 155653) (lf 155653)) (lf 128105521160357) (lf 128107668906183) (lf 69826438324303)) (node (node (lf 1302673) (lf 139652607492186) (lf 1302673) (lf 1302673)) (lf 11879702701) (lf 62127843418185) (lf 3187075)) (node (lf 6715326495144419672198) (lf 101717107875993) (lf 122060556427466) (lf 3309887)) (node (lf 6375596055) (lf 17114325179) (lf 1941669) (lf 16107044869))) (node (node (node (lf 1122437) (lf 11275157544) (lf 1122437) (lf 1122437)) (lf 12483674283) (lf 1679437) (lf 508967238012370992)) (node (lf 1319057) (lf 3959840787) (lf 51132995625029) (lf 3293453)) (node (lf 6789122479188201341064) (lf 103916399583387) (lf 6241820701) (lf 3195219)) (node (lf 2214830105) (lf 17248542905) (lf 57731273269289) (lf 12214919222))) (node (node (node (lf 79791760533807327459983364) (lf 116560447045686) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906250925) (lf 14832771277) (lf 8389492828)) (node (lf 29138736029715) (lf 1499191) (lf 14899937430) (lf 3195163)) (node (lf 120409073901723) (lf 12685107381) (lf 1826911) (lf 3342703)) (node (lf 11611218085) (lf 5033730115) (lf 60480320782378) (lf 16912539772))) (node (node (node (lf 1679505) (lf 119860189937736) (lf 1679505) (lf 1679505)) (lf 11879702699) (lf 4058707078566841499718) (lf 8523595838)) (node (lf 117110136316053) (lf 104465886920854) (lf 14564270233) (lf 3162411)) (node (lf 12684861595) (lf 9298010295745849426076) (lf 6376104025) (lf 12080021509)) (node (lf 88859811120685952352403462) (lf 56629748359235) (lf 16980484301) (lf 14228267092)))) (node (node (node (node (lf 286739) (lf 10201382936) (lf 286739) (lf 286739)) (lf 8560118005452542083208) (lf 8560226109437932765320) (lf 110620845065368920025317422)) (node (node (lf 1433735) (lf 17046683750) (lf 1433735) (lf 1433735)) (lf 11879686313) (lf 132505178595533) (lf 3252619)) (node (lf 18143619768329) (lf 12416524441) (lf 122060489179290) (lf 3227973)) (node (lf 12819112095) (lf 17114325167) (lf 129757942939812) (lf 17046683653))) (node (node (node (lf 1105927) (lf 100067638165556) (lf 1105927) (lf 1105927)) (lf 7315234859) (lf 7315497035) (lf 141303419347121)) (node (lf 1543675923) (lf 2213861519564692815892) (lf 396363501956268052) (lf 3244303)) (node (lf 7969822190145161576584) (lf 103366643761306) (lf 68725718556701) (lf 3178845)) (node (lf 725166411895472272) (lf 17248526521) (lf 7047028777) (lf 13422878792))) (node (node (node (lf 7379382255801213173892) (lf 131953610063926) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488486564) (lf 15906611405) (lf 141304224653533)) (node (lf 46731190542357) (lf 30239992635415) (lf 5973385289) (lf 3211553)) (node (lf 981886983952629915) (lf 103916399665325) (lf 8523604047) (lf 57349)) (node (lf 1368103) (lf 1613893) (lf 62129722712109) (lf 10201735192))) (node (node (node (lf 1417373) (lf 138551887888456) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 16040730831) (lf 140203773386943)) (node (lf 7822230220957683957892) (lf 3825655861) (lf 52233044189267) (lf 3309867)) (node (lf 14832378013) (lf 69823216705591) (lf 6376005665) (lf 12482723845)) (node (lf 1384489) (lf 13893181639) (lf 62129856929895) (lf 1187942)))) (node (node (node (node (lf 1204357) (lf 139648178307096) (lf 1204357) (lf 1204357)) (lf 58827831877675) (lf 1663051) (lf 131957436039342)) (node (node (lf 1695919) (lf 138554572243056) (lf 1695919) (lf 1695919)) (lf 3691421747) (lf 1080978823360118928) (lf 3350935)) (node (lf 3246879176145877778452) (lf 34638710399003) (lf 8389369947) (lf 3227975)) (node (lf 14966579355) (lf 140200551866551) (lf 57181517430822) (lf 1187975))) (node (node (node (lf 581639) (lf 119858847760436) (lf 581639) (lf 581639)) (lf 4094009381) (lf 6241755205) (lf 8892402629997261095088)) (node (lf 1812127763) (lf 270245118056103956) (lf 120960776315076) (lf 3195157)) (node (lf 50031738740763) (lf 33539064504349) (lf 121510733455517) (lf 3318163)) (node (lf 225203073663139875) (lf 17248428193) (lf 15638012073) (lf 14630838362))) (node (node (node (lf 630801) (lf 116560715481146) (lf 630801) (lf 630801)) (lf 7449485359) (lf 6376005711) (lf 140754468831420)) (node (lf 83418980732527781374738436) (lf 252231819058266134) (lf 48933972287513) (lf 3178789)) (node (lf 2214830101) (lf 139100906021021) (lf 14967070927) (lf 139269)) (node (lf 56628003282983) (lf 11953832472922519257092) (lf 68727060930605) (lf 12080783412))) (node (node (node (lf 385041) (lf 14227947604) (lf 385041) (lf 385041)) (lf 16040452263) (lf 14966972615) (lf 1153061708313116862)) (node (lf 10256524826167014998022) (lf 3825639465) (lf 51133398212635) (lf 3309873)) (node (lf 8117414157133615939732) (lf 69823216672799) (lf 51683221241888) (lf 14227767301)) (node (lf 26940786647049) (lf 40136939708425) (lf 69826572574823) (lf 16107315312)))) (node (node (node (node (lf 73733) (lf 109962437656616) (lf 73733) (lf 73733)) (lf 10994520702001000833058) (lf 12175256455500821782594) (lf 62129856946257)) (node (lf 270353) (lf 3959873587) (lf 6107586627) (lf 3178765)) (node (lf 88520954929289) (lf 279256166205636634) (lf 68725718605901) (lf 3342667)) (node (lf 8191210140627843104918) (lf 140200551833759) (lf 7584161895) (lf 11275395112))) (node (node (node (lf 1630343) (lf 138550545711156) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 13758980293) (lf 679987)) (node (lf 10403094675) (lf 103366442524820) (lf 14967054487) (lf 3211543)) (node (lf 102814874558611) (lf 68723570810925) (lf 139103053717661) (lf 3309933)) (node (lf 29140078370853) (lf 1153025970829394080) (lf 60480388161610) (lf 1106026))) (node (node (node (lf 630829) (lf 131953878499386) (lf 630829) (lf 630829)) (lf 4228243495) (lf 7449731147) (lf 2089087)) (node (lf 117108257235091) (lf 104465954168998) (lf 729113) (lf 3162407)) (node (lf 6241361941) (lf 16980091053) (lf 140202699612319) (lf 10200743941)) (node (lf 56628540203047) (lf 14295834821) (lf 16175177933) (lf 12483436602))) (node (node (node (lf 385055) (lf 14630568026) (lf 385055) (lf 385055)) (lf 62125695672361) (lf 5436465229) (lf 17249067249)) (node (lf 10671562903) (lf 101717107974313) (lf 423388948615217178) (lf 3162431)) (node (lf 2080595991) (lf 11732696719070564040734) (lf 1941737) (lf 835589)) (node (lf 3837174995301750325256) (lf 3837319124235667931144) (lf 69826572574767) (lf 17046839422))))) (node (node (node (node (node (lf 286725) (lf 109961363914776) (lf 286725) (lf 286725)) (lf 6789194545579406164104) (lf 114912455598217) (lf 69826438324271)) (node (node (lf 1433745) (lf 868454) (lf 1433745) (lf 1433745)) (lf 11879702697) (lf 7583965261) (lf 3195139)) (node (lf 1253401) (lf 12416622761) (lf 122060556427418) (lf 3350935)) (node (lf 6375858207) (lf 12819292335) (lf 1613989) (lf 16107217008))) (node (node (node (lf 1220741) (lf 131952670539816) (lf 1220741) (lf 1220741)) (lf 1417261) (lf 5436448843) (lf 508966138500743216)) (node (lf 1450129) (lf 1482805) (lf 51132995624981) (lf 3326221)) (node (lf 7969714099905612644488) (lf 104466222637226) (lf 8389369933) (lf 3227987)) (node (lf 10625473221738958618640) (lf 12819243169) (lf 7584161865) (lf 12482723847))) (node (node (node (lf 79791760605864921497911300) (lf 119858981978166) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12684992677) (lf 15906513101) (lf 8389492796)) (node (lf 46730922074131) (lf 34638441930791) (lf 14497136790) (lf 3244315)) (node (lf 120409073868947) (lf 12685107373) (lf 6376087631) (lf 3252619)) (node (lf 12148088997) (lf 5570601027) (lf 1941613) (lf 17046683655))) (node (node (node (lf 1286277) (lf 13422608456) (lf 1286277) (lf 1286277)) (lf 11879702695) (lf 14027448523) (lf 69826371108926)) (node (lf 117110136348821) (lf 1515577) (lf 119311307448473) (lf 3195179)) (node (lf 14832345243) (lf 1564735) (lf 6376104017) (lf 12080685108)) (node (lf 100617059377319) (lf 56630151028807) (lf 16980484269) (lf 14630469649)))) (node (node (node (node (lf 548883) (lf 10201415704) (lf 548883) (lf 548883)) (lf 8560118009301034123400) (lf 8560262138234951729288) (lf 110621361578709332567638062)) (node (node (lf 1695879) (lf 16107044970) (lf 1695879) (lf 1695879)) (lf 16174686381) (lf 132505178595529) (lf 3260675)) (node (lf 31338296188951) (lf 833265998702641304) (lf 1810525) (lf 3342661)) (node (lf 14966595743) (lf 17114325151) (lf 61029808136231) (lf 17046741118))) (node (node (node (lf 73735) (lf 102266661453876) (lf 73735) (lf 73735)) (lf 3288703013) (lf 5436448837) (lf 141303419314353)) (node (lf 1812111379) (lf 270246767524986916) (lf 414379549934518292) (lf 3260687)) (node (lf 7969822190145161560200) (lf 104466155389082) (lf 105181121517887267174711324) (lf 3342685)) (node (lf 2617548835) (lf 17248526513) (lf 13282160193960348811304) (lf 14227767303))) (node (node (node (lf 7379454313395251101828) (lf 138550679928886) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433647) (lf 1695823) (lf 141304224522429)) (node (lf 46732801155093) (lf 34638307581975) (lf 729173) (lf 3244321)) (node (lf 1286173) (lf 103916399665309) (lf 8523603999) (lf 1105925)) (node (lf 30239321546787) (lf 46734143692867) (lf 68726792478797) (lf 11274616849))) (node (node (node (lf 1679533) (lf 139651399532616) (lf 1679533) (lf 1679533)) (lf 12819226795) (lf 13893198023) (lf 140754603065566)) (node (lf 1237015) (lf 3825655849) (lf 52233044189259) (lf 3178801)) (node (lf 12684861589) (lf 69823216705583) (lf 6241787937) (lf 12483338298)) (node (lf 26940786663461) (lf 113263121064070) (lf 69826572574827) (lf 868369)))) (node (node (node (node (lf 1204359) (lf 98967321215016) (lf 1204359) (lf 1204359)) (lf 58827026554915) (lf 58829040083011) (lf 139654017433774)) (node (node (lf 927837191354318982) (lf 139654083887216) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959857203) (lf 6107603027) (lf 3178761)) (node (lf 3246879172297385738248) (lf 33539064422427) (lf 6241869853) (lf 3342663)) (node (lf 12819095703) (lf 140200551866543) (lf 495453140528185382) (lf 10200743943))) (node (node (node (lf 1122439) (lf 12080431156) (lf 1122439) (lf 1122439)) (lf 7315234853) (lf 7315497029) (lf 9445818464107209818288)) (node (lf 5570224147) (lf 270246767524872212) (lf 120960776315028) (lf 3227925)) (node (lf 10404224882845128286226) (lf 68723570860085) (lf 139103053766861) (lf 3178857)) (node (lf 1351717) (lf 855787295642878112) (lf 132506789159081) (lf 835591))) (node (node (node (lf 237573) (lf 119859250413626) (lf 237573) (lf 237573)) (lf 3154468903) (lf 7449747535) (lf 140754468700348)) (node (lf 83418980840616371454885892) (lf 279253966913847318) (lf 5973385241) (lf 3195173)) (node (lf 4093911069) (lf 12685058221) (lf 17114587355) (lf 1187845)) (node (lf 56628540153895) (lf 11953868503918561476612) (lf 13429734148749316948012) (lf 12214255633))) (node (node (node (lf 647185) (lf 131955623329876) (lf 647185) (lf 647185)) (lf 16040583343) (lf 16040714439) (lf 140203706269886)) (node (lf 10256632915856606773254) (lf 3825639449) (lf 50033349713947) (lf 3178813)) (node (lf 2214846487) (lf 11732412989545260630046) (lf 51683221176352) (lf 14228168788)) (node (lf 2066251531580122365960) (lf 44535120437257) (lf 62129856897103) (lf 16912449553)))) (node (node (node (node (lf 172037) (lf 116559507521576) (lf 172037) (lf 172037)) (lf 10994736874783114616866) (lf 12175328513094859710530) (lf 508967238281003088)) (node (lf 401425) (lf 3691405347) (lf 6107586579) (lf 3195149)) (node (lf 119307817394327) (lf 279256166205571098) (lf 68725718605853) (lf 3178833)) (node (lf 1318945) (lf 9371806279240076607646) (lf 62129454243913) (lf 12080021511))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (lf 12684992683) (lf 14832738507) (lf 671794)) (node (lf 10403111059) (lf 101167217803412) (lf 14966907031) (lf 3227927)) (node (lf 120407060603027) (lf 68723570810909) (lf 995415378645057692) (lf 3342701)) (node (lf 10773096719422698307588) (lf 1153025970560958624) (lf 60480388161578) (lf 16107044871))) (node (node (node (lf 9887797121271134814212) (lf 138550948364346) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468967) (lf 6375989319) (lf 69826438225983)) (node (lf 117110136283283) (lf 104465954168982) (lf 5973286937) (lf 3227943)) (node (lf 6241624093) (lf 16980091037) (lf 17114587343) (lf 10201636888)) (node (lf 88858040197222780681601030) (lf 14295867589) (lf 16175177901) (lf 13422362641))) (node (node (node (lf 647199) (lf 14630600794) (lf 647199) (lf 647199)) (lf 11215841098488869093392) (lf 5436465225) (lf 17249050865)) (node (lf 12282175639) (lf 101717107974297) (lf 414381199000682522) (lf 3211583)) (node (lf 4228112411) (lf 12819325111) (lf 1908933) (lf 1089638)) (node (lf 3837174995301750308872) (lf 3837319128084159971336) (lf 69826438324327) (lf 92369177608216))))) (node (node (node (node (node (lf 548869) (lf 116558433779736) (lf 548869) (lf 548869)) (lf 8560118009301034123428) (lf 8560262142083443769540) (lf 69826438291535)) (node (node (lf 1695889) (lf 16107044966) (lf 1695889) (lf 1695889)) (lf 132503030849705) (lf 7583965257) (lf 3219847)) (node (lf 18143619768341) (lf 12416622745) (lf 999920078253801626) (lf 3178821)) (node (lf 10805829787) (lf 12819292319) (lf 15906709669) (lf 16912449541))) (node (node (node (lf 1351813) (lf 138549740404776) (lf 1351813) (lf 1351813)) (lf 3020251173) (lf 5167996997) (lf 141303419363565)) (node (lf 1712273) (lf 33538661834773) (lf 414379549934633028) (lf 3162383)) (node (lf 7969822190145161576596) (lf 104466222637210) (lf 8389369885) (lf 3277139)) (node (lf 10805829785) (lf 17248542897) (lf 7584161833) (lf 12483354682))) (node (node (node (lf 110512261243017) (lf 12214648886) (lf 110512261243017) (lf 110512261243017)) (lf 15906218149) (lf 14832738501) (lf 8389361724)) (node (lf 46732801122323) (lf 34638307680295) (lf 14899789974) (lf 3277083)) (node (lf 837756402579759250) (lf 12685107357) (lf 8523604059) (lf 3187075)) (node (lf 12148121765) (lf 5033746499) (lf 68727060930667) (lf 17046757502))) (node (node (node (lf 1417349) (lf 13422641224) (lf 1417349) (lf 1417349)) (lf 12819243183) (lf 14027448519) (lf 69826371108926)) (node (lf 6641530511650192507012) (lf 31339772813353) (lf 119311240331416) (lf 3244331)) (node (lf 10805813397) (lf 34638576148527) (lf 6376103969) (lf 12214255621)) (node (lf 95668787273862) (lf 12027628456416746422278) (lf 1135039063399170220) (lf 14630920282)))) (node (node (node (node (lf 548899) (lf 131951596797976) (lf 548899) (lf 548899)) (lf 8560118009301034107016) (lf 8560262142083443769480) (lf 140203907735759)) (node (node (lf 1433759) (lf 16912449642) (lf 1433759) (lf 1433759)) (lf 16174686377) (lf 132505178579145) (lf 3285391)) (node (lf 48930482233367) (lf 1531963) (lf 6241869909) (lf 3162439)) (node (lf 10671579287) (lf 105015911309487) (lf 60480119693382) (lf 1187847))) (node (node (node (lf 188423) (lf 109963242962996) (lf 188423) (lf 188423)) (lf 4094042157) (lf 6241787981) (lf 9445818464107210014928)) (node (lf 3422724115) (lf 270246767524986900) (lf 121510599237781) (lf 3293455)) (node (lf 1269787) (lf 1548349) (lf 121510733455565) (lf 3162463)) (node (lf 2885984291) (lf 17248526497) (lf 16175145161) (lf 14228185172))) (node (node (node (lf 237585) (lf 139650191573046) (lf 237585) (lf 237585)) (lf 3288719399) (lf 5436465227) (lf 139104127525053)) (node (lf 46732801187861) (lf 279253966913945638) (lf 5973385241) (lf 3277089)) (node (lf 2214830107) (lf 139100906021045) (lf 69825364451407) (lf 1089543)) (node (lf 56627600613411) (lf 46734412128323) (lf 68726792478765) (lf 11275477032))) (node (node (node (lf 918828892453732484) (lf 119860995244116) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452267) (lf 14966972619) (lf 140754603065534)) (node (lf 30238247673875) (lf 3825655833) (lf 51133398278219) (lf 3211569)) (node (lf 14832345237) (lf 69823216705567) (lf 51683221241936) (lf 13422362629)) (node (lf 22542605918217) (lf 1646665) (lf 62129856929871) (lf 1187946)))) (node (node (node (node (lf 9798992004) (lf 100066832859176) (lf 9798992004) (lf 9798992004)) (lf 58827831894059) (lf 58829979623499) (lf 1974385)) (node (node (lf 1187857) (lf 139654889193596) (lf 1187857) (lf 1187857)) (lf 3557187619) (lf 5704933443) (lf 3211529)) (node (lf 3246879176145877778440) (lf 34638576115739) (lf 51133398294605) (lf 3162443)) (node (lf 14966579351) (lf 140200551866527) (lf 60480052314150) (lf 10201653272))) (node (node (node (lf 1237127) (lf 12080463924) (lf 1237127) (lf 1237127)) (lf 7315365933) (lf 7315628109) (lf 9445818464106941382832)) (node (lf 5570256915) (lf 101716973625493) (lf 118761551593620) (lf 3277077)) (node (lf 10404368998033204142098) (lf 68723570860077) (lf 139103053766813) (lf 3178861)) (node (lf 24741763391523) (lf 1153025970829459632) (lf 131957033337000) (lf 1106022))) (node (node (node (lf 368645) (lf 12483084346) (lf 368645) (lf 368645)) (lf 4228243499) (lf 5302214727) (lf 1153060608667254972)) (node (lf 86321931657363) (lf 279253416822489110) (lf 729161) (lf 3227941)) (node (lf 6241394717) (lf 12685058205) (lf 14967070879) (lf 1089553)) (node (lf 56628003266595) (lf 117111747322053) (lf 13429788193594314162220) (lf 12215001142))) (node (node (node (lf 385031) (lf 138552693194836) (lf 385031) (lf 385031)) (lf 1450033) (lf 16040845519) (lf 141304359002353)) (node (lf 100615582834835) (lf 3825541145) (lf 423388948615282762) (lf 3244349)) (node (lf 4228128799) (lf 11732696719070832541726) (lf 51682952740896) (lf 14630469637)) (node (lf 3837174995301750325284) (lf 3837319128084159971396) (lf 62129856897071) (lf 16912621692)))) (node (node (node (node (lf 303109) (lf 119858042454056) (lf 303109) (lf 303109)) (lf 102816082665643) (lf 120410416455883) (lf 508967238281003056)) (node (lf 663569) (lf 3691405331) (lf 12470404363979179180050) (lf 3244301)) (node (lf 119307817394325) (lf 270248416591036442) (lf 6241820749) (lf 3211601)) (node (lf 2214846493) (lf 12819341497) (lf 7047274569) (lf 12080701492))) (node (node (node (lf 40134926082057) (lf 102266795671606) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 15906480331) (lf 2072701)) (node (lf 84672462880915) (lf 103366241058964) (lf 14899937478) (lf 3277079)) (node (lf 120409073885339) (lf 11658617006051033448476) (lf 1135028616763637916) (lf 3285391)) (node (lf 10773132750418740527108) (lf 1153024871049330848) (lf 495455339819909162) (lf 16107233392))) (node (node (node (lf 1286289) (lf 139650460008506) (lf 1286289) (lf 1286289)) (lf 7449600047) (lf 7449731143) (lf 8523726942)) (node (lf 99516339658901) (lf 101167352037526) (lf 14564368585) (lf 3260711)) (node (lf 10805813403) (lf 139100905971885) (lf 17114587295) (lf 11274616837)) (node (lf 88859811084653856798556166) (lf 954875284611965060) (lf 139104396091597) (lf 13422960712))) (node (node (node (lf 647215) (lf 131956025983066) (lf 647215) (lf 647215)) (lf 11216124826914795126800) (lf 7583965263) (lf 141304291885296)) (node (lf 12282159251) (lf 12416639145) (lf 423388398255423514) (lf 3244351)) (node (lf 6375596059) (lf 12819325103) (lf 1908901) (lf 868357)) (node (lf 128105521160359) (lf 3837319128084159954952) (lf 61030076833871) (lf 98966247473176))))) (node (node (node (node (node (lf 286727) (lf 119856968712216) (lf 286727) (lf 286727)) (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 69826438291503)) (node (node (lf 1302663) (lf 16912449638) (lf 1302663) (lf 1302663)) (lf 16174686383) (lf 101553901283135817486237712) (lf 3227907)) (node (lf 13745439023113) (lf 101716973658265) (lf 120960977551514) (lf 3195205)) (node (lf 10805829783) (lf 17114325175) (lf 15906414757) (lf 16912523388))) (node (node (node (lf 1613957) (lf 139649252048936) (lf 1613957) (lf 1613957)) (lf 4094009387) (lf 6241755211) (lf 141303419363561)) (node (lf 1204243) (lf 33538661720085) (lf 414379549934632980) (lf 3211535)) (node (lf 7969822186296669536392) (lf 855787295844155546) (lf 68725718556749) (lf 3342675)) (node (lf 10805813401) (lf 17248542881) (lf 62129453998121) (lf 13422362631))) (node (node (node (lf 6198790635083801870468) (lf 12214681654) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906349229) (lf 15906480325) (lf 68726725247036)) (node (lf 29139004497941) (lf 34638307680279) (lf 1777753) (lf 3178785)) (node (lf 981871590655615122) (lf 16980091067) (lf 6376087583) (lf 3219847)) (node (lf 810742502202318980) (lf 5570617411) (lf 62129722712141) (lf 10200743953))) (node (node (node (lf 1679493) (lf 131954818023496) (lf 1679493) (lf 1679493)) (lf 16040468655) (lf 14966989007) (lf 141304358756543)) (node (lf 7822122132367603810436) (lf 31339772813337) (lf 1794139) (lf 3260715)) (node (lf 12684894365) (lf 34638576148511) (lf 6376071249) (lf 12214902838)) (node (lf 100067236438150) (lf 12027736546106338197510) (lf 1957999) (lf 835601)))) (node (node (node (node (lf 9518817198302440767492) (lf 138548666662936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 8560262142083443753096) (lf 140203907735727)) (node (node (lf 1695903) (lf 17046683754) (lf 1695903) (lf 1695903)) (lf 8855234388183685070992) (lf 941365585509941392) (lf 3326211)) (node (lf 18143619751945) (lf 34638710399019) (lf 6241869901) (lf 3211591)) (node (lf 12819095707) (lf 105015911309471) (lf 60480119693350) (lf 1105937))) (node (node (node (lf 319495) (lf 116560312827956) (lf 319495) (lf 319495)) (lf 7315267629) (lf 7315529805) (lf 9445818464107210014896)) (node (lf 5570207763) (lf 252230719546621972) (lf 121510330671253) (lf 3326223)) (node (lf 32437673631771) (lf 33539064504365) (lf 139103053766869) (lf 3277151)) (node (lf 2886000675) (lf 17248493745) (lf 16175145129) (lf 14630469639))) (node (node (node (lf 368657) (lf 109963645616186) (lf 368657) (lf 368657)) (lf 4228259887) (lf 5436465223) (lf 140754468831452)) (node (lf 83417800140907063963435012) (lf 279253966913945622) (lf 5973385289) (lf 3293473)) (node (lf 6241361947) (lf 139100906021037) (lf 12913288357382577569822) (lf 1106053)) (node (lf 30239724216359) (lf 46734412161093) (lf 68727060930637) (lf 12080021521))) (node (node (node (lf 253969) (lf 14227914836) (lf 253969) (lf 253969)) (lf 12819226791) (lf 16040714443) (lf 140754602934462)) (node (lf 30238650343447) (lf 31339638497305) (lf 51133398278171) (lf 3244337)) (node (lf 14832607389) (lf 69823216672815) (lf 423388948413939744) (lf 13422862408)) (node (lf 26940786663433) (lf 44535120453701) (lf 62129856929839) (lf 16107044881)))) (node (node (node (node (lf 1089541) (lf 102265856147496) (lf 1089541) (lf 1089541)) (lf 58827831861283) (lf 58829979607107) (lf 62129856946281)) (node (lf 139273) (lf 3557187603) (lf 5704933395) (lf 3227913)) (node (lf 3246879176145877762056) (lf 279256166205636650) (lf 68725718605909) (lf 3195211)) (node (lf 14966841503) (lf 140200551833775) (lf 1908841) (lf 11274616839))) (node (node (node (lf 1368199) (lf 131953475846196) (lf 1368199) (lf 1368199)) (lf 11879686315) (lf 14027432139) (lf 9445818463007429755056)) (node (lf 10134659219) (lf 103366442524836) (lf 120960574849172) (lf 3162391)) (node (lf 120407194837147) (lf 68723570860061) (lf 139103053717709) (lf 3195245)) (node (lf 29139809902627) (lf 1153025970829459616) (lf 61030211084331) (lf 868359))) (node (node (node (lf 630813) (lf 12483117114) (lf 630813) (lf 630813)) (lf 7449468971) (lf 6375989323) (lf 139104060407996)) (node (lf 99516071190675) (lf 105015642742935) (lf 5973286937) (lf 3309861)) (node (lf 4093878293) (lf 16980091061) (lf 140202699612367) (lf 1187973)) (node (lf 56628540137507) (lf 13758963909) (lf 16980517101) (lf 12482723857))) (node (node (node (lf 647175) (lf 139652204838996) (lf 647175) (lf 647175)) (lf 62125695688745) (lf 1712209) (lf 17249067261)) (node (lf 10268893331) (lf 12416639157) (lf 423388948615282714) (lf 3277117)) (node (lf 6375612447) (lf 11732696719070832476190) (lf 50583441113120) (lf 14630821978)) (node (lf 3837174991453258285064) (lf 3246987285079943315464) (lf 69826572574799) (lf 17046683665)))) (node (node (node (node (lf 565253) (lf 11275124776) (lf 565253) (lf 565253)) (lf 11678351531) (lf 13826097355) (lf 508967238280806448)) (node (lf 1187977) (lf 3959840803) (lf 1744981) (lf 3260685)) (node (lf 119309428007061) (lf 279255615845777434) (lf 8389369941) (lf 3162451)) (node (lf 2214846489) (lf 17248542909) (lf 7047274537) (lf 12214255623))) (node (node (node (lf 79790579942186610048679940) (lf 109963377180726) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12685025453) (lf 14027432133) (lf 68726792364093)) (node (lf 1220629) (lf 846777897163456660) (lf 122060287819926) (lf 3162395)) (node (lf 102815008776339) (lf 11658900734477227884572) (lf 1135028616360984732) (lf 3309935)) (node (lf 99517413531813) (lf 4765294659) (lf 59380809154602) (lf 16912449543))) (node (node (node (lf 1417361) (lf 116561655005256) (lf 1417361) (lf 1417361)) (lf 4058562945784431853606) (lf 7449862223) (lf 8523726910)) (node (lf 117108525703317) (lf 855785096552431766) (lf 14564368537) (lf 3309863)) (node (lf 10537361557) (lf 139100905971869) (lf 1144036915530023070) (lf 11275378728)) (node (lf 88859811120682653817520134) (lf 1630279) (lf 139104396091565) (lf 14227767313))) (node (node (node (lf 9961593105864873607174) (lf 138553095848026) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11216124826914660876304) (lf 5436448841) (lf 3162371)) (node (lf 12282224791) (lf 12416639129) (lf 122610379350171) (lf 3277119)) (node (lf 4228112407) (lf 12819325087) (lf 1941701) (lf 1089642)) (node (lf 101716168319113) (lf 119311039013063) (lf 61030076833839) (lf 100065759117336))))))
set_option maxRecDepth 524288 in
private def p2434713 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x243626f84c2920705a4224892291f70a341da48eb85d2240a396c27104151bfe0e482dc8dcf01fc1b986678d561cf437f44618392164a1fbc8f30ed1000e075800307ee1d9417988f30ed21a241bd82fd05c21d740e4846087ef0bcc481400380061d94075876111da0e1c3c483630ef2197c2fd877c821b1144492400389b21d84333800307ee04343c4468d8606243a086c01900360bb408b819b0ef21a34086875d06c60c0c1db832d11d623ec3ba43f78ec2199c1fb4055860601521fbc01900360bb426c80eb022e066c37383f70cc11b9e00e801906c60b2c1b4876906820ee41db827506062432357c7450e59199e26c80eb0cce1e1433b867b0f121e04176801b0032045c1fb865d0be21de2333c2ed0ec2136407587530e96006c00c811703361abc3c486790f0224cc3b881dd0eda137446e83e90982199c2a9855d0ef21dd4049868d0dce1d74196830312770a0c1d941dd803e00642d181dc9267007c00d8932821b0bb4346875d0606070c08686dd0ed20c6419682b68dbb0d0415b410d85da1a343ae829902191a360e9868c8d5f1d8432c801900360bb426c8117033618f4075867d07ee19841b182cb06d21da41a086dd06060a341d943f7803e006c00c85410ad2159425587710982131426e83df07ed1a4603f86910d5d24e61998318926f12142ba493582861422499c51f095524c61a38652925f176403649218c0a197248dc357056d23be2ee86368ea317744914749870e23b2344c37b05b50fde1fb876c800713640bc80010e92248416080f30d761a24354800301d61d441b1891b05c60b6a3a8c7530e961d443a4891905ea0bcc3ae876111de078c4768779070e0e143c48093089601fc496c6070cbd24ae137809292530f7c2c6492192421d92493c5490aea2496229865c9247177c0364921800613641768918923f17ec2ca491d85320b3235fc7450d7d246e00189198036006408b49178cc2117c32f49158ab6024a360c7470d81244e1a3832492230d5c329490f851a0eea486c1f30eb9242e1a68324920f16642c742c787b601b2029c5e300d9000e02980030ef1042e2a0865c80070d8c001810b01d61a343ae82c70eca23de17e82da858f042c001868d0eba03ac16388f68d1b167c34648f7803a006c48388f6921314dc327490786c604b4483878906d22422483c363025a241c3ba88eb062224264578768920f154c2818509098a10ec482c46b083d23ae181819b0dce0edc1ab88ea9207007400d890185220aba0efc381115d014e001810b02f203ac000874903be1d9407986bb0d121aa4029877891ff151433048fd8a821302476c2f705b5014e00e801900a623b43ae405385fa014c3c4838705b523e6478876091db167c0fb41df83be1b763ae846188c21a3600e801903ed014e3a887490cc2197c22f805283bf0b3414882990ec2043636c876880ab0a341de40538c0e01fa001c10d0eba0724085817901d6014c00180010e92015447c876501e61ae435e88ef0d0a1a343b086c10dba04cc0ef829311d923e602a810d02160b2447c48fb8aa619ba47cc75d0ef223b62cb81c9003a006c2cc8781051a23b247bc2af0ec123d61ac806c80ab04343ae81c9021605e4075805300021d2402a876501e61ae434286c1026623bc3b088f3852623c600e801b055d23be17c82dc80ab0434085817901d60b24165810300a923b615787610e230c0c0e182048db717c432f40558eba007400d80550ed20abc3b086d9860619961a082a880ab1d7400e801b00aa0c5c157832d0ec20c4e18182a983860ada0eec48507f901563ae81c90ea61d2c02a8751002e0014001874904a60c4c154876106061b64332807f0d4e1aa434286890dc61b6c388821b03ba070c476820504120a34024878107da17a41f2858c91db16c42d7876d0f0212142f4862091c7154c26246e78cee23aa332c25300aa014c00180010ef2238c3ba81350d8a1a34373821b0bfa16341ef845b098a19942a9878891c7238c3be48eb8f0a23a6288864491cb0f8c2c646d984a601540298751000600043a4827b0dd61a0435286bf0db21b8403f813503ba086c471c5fd0b1a0f7c1f1876d11ba234c3b844f18e861b6a086c10d08c3167c3bc444f8cee193a086c10d021605e4075805300021d2447180f30d6e1ae435d86bd0d021a14344868d0d821aa436e81350ea2007400c874911ca074403f81fb0dd6113c3b680550ea209f42a185f308fa15b4278850d08c21dc41ef88dc91cf0f6420748e5803a0064001874903c209340fd48e383a61de2470c7430e21237e2fd865e91bb1374261444f803e006422748db86ae0ef246cc67706ae1942154c01d00360aa2227c3f9089e0ff246bc29306660aaa46ac5cf0ba2016a469c4930c75233e21d88ce91a311cc1398092919f10f43274395872a0e4c04948cd8bd2186a465c0bf094d23260d982aa918f0e542ae8672918b02fc15748c38286140a460c1d3059922fe06284a6917b14cc03648bb8d4e22e602d88b78d0a1a6a45ac5e90b1d22ce33f800e9163003c02d867f0e8a1a62457c341064922b61b4865e9157075c0ec88a9801e229e03f86830e8e1a9a452c68511471a9c03f48a1881a102c21f8490913f0c04094489d81f6130a44dc8330b3220da44cc86f0b3221ca44bc0230172057c0a2808100d9) (q (ReplayFast.packedGroup 6 0x239e0118027096d236e14982aa8cff0e4417044ff8392164202ec8db0fea142c33f87f90c8a0cb402e87e909fe1f444ae87d906f626ca27fc0a301420bdc1d98363134101763ea867f0ff21fd427f805d00c2142c3f489e706c60da43ec853f11ce191419689c9014602841d987d50b1e16340e983df0f9a131418489da93d717ec4d349e78fd219fc3fc89a19392197a4b0c29105d20b3a46dc67f13421fc404180850c26175c05280a30cf618ca33fc9a10fe213fc33f867512c21fa433585e70cde0e1c3ea858d11b60f7c4efc0eb098919fe33f84ff00ba0214030853f13ce277c2f387e90b1a0f7c262879113d302ec4c949df89fe26844ef87f093cf1fa4473c59d0fba137447349df8cf219aa4d0c67f0a16268429789cd0fe926864ef87d51342185427f8083010a279c4f487f90cee184433547918eae1e4400a49e98cbe17c43f449e78106017c1b189e70ff20da43ec83471361279e1b184ff13cb19dc33749df934213fc4ef49e3819612aa4efc7e90b321d5c3c889df098a278607e801493bf1fa41ef858d0be227443fc49dd86c6197a4edc0810f22275608089af81760c9246dc6770cde236c4d749d38fd227262fd87ec8cff0174030867f0a79267e01e81f691cf165c2ce88e70fb919fe4cf87dd0cfe13fc02e87570f22018429d83d9098212d405b8014933f267c33b899f0fca142c3fc854513a9267e4cf87e509fe1a044e487f091cf029404f88e68d030294051868093931fa433587f90be2271a4cfc99f1395271e2a2865c933f175c2f3867f09fe02940518083010a1fa430986750c6e165c4cec58d12a70f7c25e48db85c6254c46d87d08d531aa403f4315862a18ea453c00f039e229a33fc7e500ba018429d853d09be271c33f4961814a028c2cb899e8cff26743fc87c909fe142c4b087f1098e13743ee84c51392274c24283df0cee15dc1fd866f02120d8c4e883810cfe1f524b0c99d0ff213fc33a84dd0fba131433589d307be179c4b0499d8a8a13743ee80a50146028428589bd0cba19843f885e706c619ec4ce49c7938e1fe42a2850b09ba1f744ed89d58cf627524edc7f9014a028c050850b137a1fc432e86610bce0d8c4cec99d0c6527662fd865c93af0da433049c789fe271c3ec89c90cee19bc1b189d101d6262c3ea49c9939227443ea49d5937a1fc24e9c59d0fd1274633b8922938f13fc1c089c70cdd273e0a18992938f271c4d949cd929e1fb24e5c085010618424e3c64b0fea0cb42858644935f0d8c1c0867f93161f6227fc4ff0cfe26bc3fa87f90a82142c05180a10cc20d8c4e1c95f077113fe33f80850102157c27f89c70faa1fe42a089cb07420ea433083691385272e33f89af0fea1fe42a0850b01460284330864506c60cb41d949c98142027c17182e905da1f443e484df01c204aa4e3c67f135e1fd43fc85410a16028c0508085010219843228363065a157c1d984ff05ee1f4419989c3864a1f624dfc37b0fb126be4d78085010214bc2af467f935e142c2a0867f0fe226f43ee84dd014a027c4e189bf0b2e1fc41ef87e90fda27162f4858c938726bc052809f09ba239a4e0c6190ad926fe1ec8406937b121426a856c93770a4415549b9859a163c1b189b78bce19b24dac0db057926ce041805f1363087c191496981f624323a9c2970d0b126c31d467f80c2154c02e853d0cea0294051867f0d03175c319467f8aa61f9402e80610a7a19d42a0850b0f1a1d4c05280a3014202542f3866907760ee43f482e3065a19341a383570c6e1f643e88597052625a43e685ad0fba13542c7858d0c760aac15681d103a607341f083e3093606e43ea800f05fe19fc34187c90d021a1406386990d4e016c03f847f033e15ba4b4c2930b2e0b8c3c68753012a16cc17e83090fba1f543e4858f0b1a18ec1f083e3093625a44558367059d26be030805d135a154c29d49ad8a821fb43fc865d0bf61fa24d5c5f10cb926a606582ae934f074c2c749a5899212142b649a381f60bfc094495589a6255246dc0a301420b8c46d49a180c2017429f499f8bae18da4cec64d0771266e2f38630933317ac32e4997865a195a4cac50d094d264e20f8508932319d4328498f8cea193a4c6c5fb0b19262e14c82ce9313121430d4987890a188a4c2c5fb0b1d260e28584b693030a8431d497f8a16195a4bec5c30cad25ee1ab82bc92f3074c2c846478a3e191a4bbc495092e22c24bac78d0ea6025406180c9116125ce3a38682917722ec03f497185220b3a4b7c5c10b7610a420c495381460284174895292db031c156496b870e19b24b4c78d0ea6025407680ef1155259e0e4858e92cb150428149638d32016a4b0c58d0fd125662a0854512b1257e196864492bb0ccc322495b8a3e1902452c8a50d35256628087e492af197c1b1832291671a04459495392a61f524aac0cb094d254e1c383ba92a3032c156494f8b8a19024a6c07f0c121ab4398873e8e2b1d1438a49098cf6252c47a85dd1211252e32986510a721d4247ac35b11e9251e335866f071623421eec44507b9250e4a185e10bc6251a4a4c9430bbe17744a3c8bd00da25161ad86529287193c328835911792506177803d022d24fe2848501098a02ec29a814487ff13041ff84c4927b061c0c983b8917b14d445e49258c1a122c31a4923870e19ba487c3570571) (ReplayFast.packedGroup 6 0x21dc33d88750756217c26a8a31051a1f7c3b887ab0e0e197c32e836f0a9201fc35387470d361994417829105d228ec51b8a410c8a0ce402d832d085e0ecc0cd85769483148c31f805b147f08cc155470793c221044bf88730cf221dc33d88750756217c26a8a31051a1f7c3b887ab0cca20bc14882e9146a28ec083819b07660cb43218645055a0aac291856b0466016c34c869f0e8a1cf435286cd00fe068c22e810f07f5041e26a829105d228d42f38a3103d21f7c3b887ab124e01fc35386a50e8e1d1434d87070d2628dc2e185af0c6211dc2ba85770cb6148c31f8a3d059e0ab4083803e947b0fec1fe83bf07a528ee2928a398676191251bc6430c820cec19c852300b528d612e825b059928c61b88a1d8a961982452c8a511a925fe50e83ab10be25fc184880513c221041d48a309467031c19d82ac9463196426d86150fbe1dc43d5867d090a288c310861b045e170c32b850b137a15dc0bb8549034221c432f85c7145f0dbc45d4a1d943a21da516c33b143e1912512c8c90b11287e0ac82ac92ff0eac42f8a1d10ee287c43a834709aa1214511861b0c42170c13a83b3033625fc2bb46a180b61cc43504a1f943a18f450f4a1d8cee27564ea8874942b171432149d58756217c24289d50ce6179c50a861a9433139426049d58a82154c4de89c18a2221b24dcc62f088618d2333c665105d0ec62a28998875721bc1d583090762199c439828d0b6625cc3f08773143925ce3f086ee8d070cb41a3864310e9199e4b981e913c221041f683ab05c60c24181882f07620a4434185b10ccd1a0e402868310ee271c43687df0ee21eac3f08773128621d44ea82750ddd25ce0f489e110820fb41d582e3060620bc1d88683144d1d4e4b9800e8ddf28641dc4683852226dc3d687df0ee21eac3f0866d0cde156c2a9839510da092c307887310de26e40eb863b0ea6163424c800f0d0e1a0c3a187470dde1c3c1f2847d0c361884117827a87630eac184880513c22104181882f05c6270414883ed03d21f7c3b887ab10de289443b84d90cba197c2a5854906de01fc1d886a505961d14349804302260304455858d14570f1c31d43b185a2164c07583df0761289633c867710e621d42c781d9142a1f7c3b88a24945314444a749c19382289e50188769383179c33c86770ce621cc43a85410aa61364436851113821902512c61d0c36190c241833b067222de13d805b116e1bb2384c7430e11288e2f8886e9443093c12682cc943702fc156471d8e3a283e3a38706940f21d44ffc3470ca127f605c815f01d122862f386728e5b09a419543ab875621ba1d8c10b09890eae4f0884103d21eb43ef87710f561f843b988a10b621994417829105d20eac1d888770cce0ed41db8275051a0a2443985f10c3a18842e184770e5a20144ea865110e9275617485f1118e0a4432f837106de286a463c1d70b1d1cb62d884e1008a069c503840e8ccf1f843b9832d068e0d141a182ab10ea01b40d983d70c86170c2c443b18cda19bc509855b008a0e54141872c87571f843b983b104ea0a3414483ab10e6199c43b85f10c3a170c4ea867c8ccf0a3443987ad0fc219dc4638a1510e90ec62d88665105e2784420829105d20ec43f08667144221cc46283ad141e27f40e489fe94431f8450f83471189287e30a867c8ccf20142d889e11082199441782e905220c343ef87ab0fc2196433c8873118a283c0e482d1059a03bc2c785f30bea01fc3338376876313840228127025202fc1d882af0366083250ec32d068e0d141a1887500da123432185c30c6d28665048324942719b433784750aba0e5414183b514260eea508c54513b1231e13a82830c3a179c46389150ce5275632b88bd138e21b2462c32514120eca450c9e1108207a43d687df0ee21eac3b980eb0b6219944178291114221dc46282e9059e0b441b8836f0392075c4ea8805142221d450c827514360a344394a1b8be2187431085d1021a01fc35387470d361b4c46a81bb018e0aba50cc3b5040a0cb446449d581ee0052462c5b113c22104332882f052203ac462880505ce0b440e48a0f0f5a26bc080818d06492316332882f0b62138402282e905220b440e4820b04120ec40d988c5025522862d887ad0fc22284336866f0aba156c1ca828304e20ed41dd820b068a04640d448a193c22104332882f052216c407587ad0cf219dc43a82e905a2072445089d5141e26bc1d981010506023c30888c6941f0cb41d58a0e942f17a443848a190e61f8427080451142082c33982750bce187450ac5c510e122862ad84bb1141284e1a281a894230d1c1db89af030e0402507c2ab036608124eac187075a2752506c5530ce5282e2c782750392080a504c18502ba06a2503c3d700d927863d682fd0d121dcc4f04a058a221902501c86f140317ec43849ff8bce163a4fec7e10ee60eec1d9867b065a0d141a188750c8601b42e1848d0c6127ee31b892f8bb624ba386c7450e1927e614c8369063127de2978653119f140c280824702c2233c03649f58a4a19140a9857093e711cc31842018a7214dc03641ff840207fc20749f187520e7c16c49ef890a17a42cd85c50c3527b615d82b702d6039a495c0371255279e30783930cd9276e142860f0c692726149829110790e5604983950aba19ba4d9c7450d492686011816b0ea1))) (q (q (ReplayFast.packedGroup 6 0x1cda398c75f0e611c9e3b587268e4b1ddc392474f86f6244a049c75701251c8e3aa87228067008401940298e9a00a2381c0170e05012e010804a808f0084023404980420122020c097008100fe04b803e8087025c02140418056010201fc02b007d010e015804281271d3c04940138026024a00ac7bd00291e663d680148f2b1e8400a478f8f8200523a5c7c500291d1e3dc80148e8b1ea400a47438f3a005239ec79500291cde3da80148e631e6400a47278f4a0052392c7b100291c8e3c780148113022400a4087810e005201cc039002900de01b8014806700cc00a402980520052381c74b0029022e0458014806b00d400a405b8e06016a007c703001d01fe398807e8d9f1cc4367469f8e7a1a7a347c73d0d1d1a2e39e868a8d471d0c35146878e861a1a36ac7430da91aee3a186ba8d671d0c35946978e861a5a38fc7470e3d1c863a387368e2f1d1c38b46e38e8e1b8a369c7470da51ac63a386b08d5b1d1435646f98e8a1be2370c7450dc11ade3a286b6893b1c9424e471f8e421272356c71f09391aae393849c8d471c8c24e407f8d5a01fa34fc6ab00fd016e351805a8d3b1a7402d468f8d3e016a007c68f001d1a2e345800e8d0f1a1c00748ab805e22aa462c0a112051cce01c89468e0f19ec4a441dd89aa0772078c02d01e109f604d827c84ff026c13f41a38132068a068c01b01a1034e00d80d284f7026c13d41bd803a06f20ddc01d037503ce01680f283b700bc0ed41e1805e07821f2c03107c90f9e01883e687a3007c1e843d3803e0f4a020c019008100fe00c803e890f027424340438032010a067c01b019d0f7601383dc87d700e41f5404b8066012a247c0a5091d1246052849081cb008c07240e78046039a074c02301d10a3e051828e808f00cc0234049806601220d4c0a103511bbe01c88d0820300d408041e7806e079a0f2c03703c9071e01281c68d4f028450446a5804627f234dc439083d199633d86648d07011409446678bd6197a332c34712060ef2312c0f709c911a623a84670c690eae31784690c6d041e083886f070221dc1b18a010cbd041e08383aa8c2f0dbc32f45ab827a140a1cac0450255041e08385970fc21dcc1ca85ab068a0d0c0368899051a12344fd45ab872a041c3f08899051a0ed418486ee872b27844208395020e165c3f087731132189430b85ab065a0d041a28343105e01b414883d7144916ae08388990cf20e543d687730646005413689af0c2611d423984c48807070410643ab90be21bc2ce8106872b16ac1d583430fc21dcc1a2806d0806041c2cb89b907290eae2d584030756041c1dc8597113218bc33288708807100c2d5c28d0729100e08384030b56217a30bc2e305d2199a201c1070fc21dcc2018345068601b42cb87e10ee62264246892f0c61100e30b887713c221041d581070fbe1dc43d588990cf621d420182e3060620bc1488a3b0cbe1974518836f0a9201fc35387470d3628dc52086450672016c2e588708807041c1d988990756165c3f0877310e21994318848d0806070403681a7118919963f087730b8624bc0ae8327041e16ea201c20d0806162230bc67907290eae08383ab051a22621d5c1070756179c2cb8665068a1f843b9834300da26e443986170d0519961d583b5061225ca1d5c107075616ae2ce886e8b1728ec300807f0d4e1d1c34d8a370b9a172c02d43ab875621cc33c8877020e278442088710bf6180c30081e90fbe1eac518807f0d4a1d1439985aa875718541cac899020f19943f087730e0e21cc14689150e0e21cc14683ab10be041c1848805060620bc4f0884105c6162c1ca497f8182044248ac875068e0ee4481c6511206194a383c3ab10be041c1848303105e278442082e30cca07a448a8706914b08b411582aa820f0e5433289e110820eac42f87df0ee21eac3f0877309aa2294439828d076a0eec1968341068e0d141a1819b105e21d4036829105d2041c1558643084208cc5188a3b0cbe249c51748d5936601fa452c9e110820eac42f84d5072a19943ef87710f56121446a882f05220ba448a861b0c4209d451083b507760d1c0cd88750aea1524452491594460e52452ca311476229246ac3950cca0d041da82751446188234cc23d043d0e561d5885f10ee1a641848303105e278442082e30cca26dc3d687e103d21c1c439866f13ce156c1ca4707852220143ef8771090a186c31085c3045e288413d86ed0e8e1a6c5038a3311a91a6633287ad0fc21a64439828d0776284c0d2866f13ce245234cc3ab10be199434c834713a91a661da83b704ea0a340cd887309aa121431085750bce1504338466593c221041d5885f12fe21cc14686790cf621dc43a866505c60c241818805105e162e34c84d514760a4451881e90fbe1dc43d5858b0cbe19741b7854900fe1a9c3a3869b0da62904322833900b610bc219857707fa042408782d1055e06ac0dd458b852213545188873020e162c2a4845308ba15b41fd863f021e0ab22c5c291146a179c2e18a3b10e61f7c3b887ab00fe1a9c35687470e621a6c39f8a410c8a16bc19c863100b611dc21985cb0ada0fd4304865b0b160b3234cca310fbe1dc43d58a370d321d1435287070cbe19741b7854900fd1c1e3b887df146e1a643a286a5052228c43d58a3500fe1814437466593c221044bf88730cf2) (ReplayFast.packedGroup 6 0x1e143f987bf124e236c3c287f30f7e040c3c68927949e27dc0db868b153e0db41b5865b04a11e3652789f702061e143f987bf052607cc1b1836d06d20dac18782511096152417f80fb153a289416f40958e3e025431644ff819a03144b1869d11661a5c0e6804103ed025604a8a7484b703ec27088890986167c1ef84ff05c1025655182f10526139c5518aa511e227dc52788db055e0cb406580950f1a07cc1b6836b061e09442a4865b11aa258c214877f12860174329425189962a6c0d1892683e70a4c26582af0196031452789f711e2197c330854b0a92094454e88d511461a4c36386eb12c61b0454281a3026a15dc18f847f090606bc020827d03e50946128825704b607cc18f81f5026a16a4361869700812ab604b809b03f52aae09685029553094412d81f4954f095c45d4aa58526139c00e81b70372132c4fb80950f1a2a7c345865b06da0dac54e810d154a15b254ec4cb15391e363a6878d12851a2e26586610a92152c32f89f7036e0074149868b003a0a4c552c51d154325dc31d40958eaa02544a1468b917e1a2c24a863a8d171a2c34386c50d5204d45504aa38f9a1d7c4a14aa184ae0c7a54fc4cb13ee197432f854b0a920dac54ec8d50d52228c4b18a85079a1a1c45fc497117d0f3624a83cd094927861678a3513c203c254dc6c70d9223545428a99821a15b254ac53512892a4e30e861b04ee25ca4fbc29306620334156471f8c5a27dc38f88948317062c1dc4a8b802600da38fc82514ba031e54585490a96150454680c68dbf003438f863a8827074c44341e1807a07e2063c82510ea0bc454184e70f0a1fcc3df82930cbe22b41b5884b1146235403f8a6b0dd61b7c40784d9152a0aac15681b70182031c54987531172104c31d85b9078e10d42e3842f0b1a09f42bb81e1152f043c0fc4a958fe61efc32f836b11462094541878506620c3c45c888d085316ec21485c095271b04371821b063a02ac09a4a919242221a547c03d07f92a3644685fb110d2a2e2cf888693ef27dc53ac78b0ff2250a4fbc9f714e92a26241861a94ff068c2b949f78a5e194c327824711ce0c3453f854113ee140c2808061010a225c543c69b096d29fe297864f11ce250c2eb87ed13321fc2395c05b0e5614aa467c653119e193a53ac7730fc2250a340c46d0d3518b6340862d107620bc418850d0926151427b8315862a1982501c5eb115918b614986810c5a21dc46988808c5b1a0453a8a030a8a152c2a4886d0eea1ebc3f1887f099629fc45186a911aa1b1c375862d15062a144aa84a5094e033445c842b14c52a16290851d11712a0e1788a4f8526293a316c69710da132c3f187af0eea0bc41498495092e1a1c0db82af11b6033406584a3065e068c45c857708ee11fc211848310c2010443e827d0b5a07cc31681af10f6179c2e04a0394061974541887b0bf621e2541c29311a5280e501865c950317c44564a7f86d6197c301887a92ef06dc0dc897694fb1434249895494f7125424b88b294f3147452b4a77890a135c2b64a758526206c469881c94e7299431d8a7189361a1a537c217036129b63f387b3117529ae26f8a6981f61302340c6810a8229a42a2854b0a922074418887b14d6137443c859f0bf62672535c87b05e2218426a85a910f20a4c3f187af0eea17ec4c2858d0c7607440e683df07c21aa434380b3015e12f415784df03da044c4034a698d021e243e187f7104e220441d85430a8e223c444859f14c1299e530888894cb126431d4a63834615da530c2930c76126c24c8a5b0b1e17fc3548687042e06dc0d84a5b83a2073445446818d021e2c3fc8827112a220441d8293111e222431d849b0932298452d886a94c320ec3fc87f70f162984484889294c30bc42cf89bd090a17a428786210b1e09e45254a5f833e235438246818d022976443865d0bf6223251bca371069296e1ec84dd096214dc10088f514b3178c3284a538a1e295a340c68114a5295e23f856c8d03197452085e70bf61a043bf890894ab066c1dc462d8bae18b2529c77b0fd224245204a5181f60b6a527c32f03720aaa526c1fb03f206ac0f041318936126409888a8949700bc14988f1039a07ac34388db06621a72524c88b090a2192520c65d148226642fd8884946f28dc32e4a4790e22664439414d92aa0532522c3691181290e1b482ce9483220c2f8888a946f17ec4194a2f87b221aa512c1c90361284e13b862094130db41b588ba940f1bb413e4a01890a0fea4fec09d013215d23f2c7e500261c924fdc3d1001e1c2a4f0c6bb0d5127560d189b78d1e1b324d9c6c703450536249850d0ada15c4086869f0d9a068c0a684f6924f15c4493851d117526be4d782eb05e220a24d7c81305d22052233c46708e210324b9c48308fa22ea4a4c0e306aa0ae24a3c947102a0bd43ff494785da0bac3fd491589aa2062489c191028d240e17a803d03f5234641f89d7109d1f1628888808f83062c0d447bd807200d426147b9901a20244f788028f6b275c4248999108d1ec6447889311121eb62f485b88f53009401182ba8f4b135426c88028097027c02547a1896a05b4258479d81fa0b6a3ccc5110e491e5611c81c6802b1e0c00a478f8ee61e623c3c7670f291dde3c3878e8e971e2c3a547478efe1d1a3a2c76f0e891d0e3b187428e7b1d6c39e47378ef6)) (q (ReplayFast.packedGroup 6 0x209440d8af315eb19ec411899910412bce3fd87970f9615042a5854901f6130426284e107be2064573865f15e619ec4114af3899612142d185f911aa1a4c01f83fa8f8b02543e2865d15da2bc643a867b1447288c4394aed899627f4482c66106d60db41788a8315d623cc12885710ada1efc0d1867b0d921eec24188b88f8b02542a087c510ea201407d84c1098a131c270804b10be0bfc33d8873090a15dc0cd81210d4a140c284853312091f1604a84cb0f8a2bbc57647c589961f14577c09d013215da576c4e715da1d643c981f295db150427380fb0982131427083df124f0bc447981f300561efc3d3867b0b5228043dd41f385e2249c0f947c58f8a2bae17889f68f8b2a0c3e24adf92e6298a3e2c4cb0f8a007c00d84aa8f8b0dac2a4854b0f8a0bfc3c9831b11aa25cc3638a628f8b0d8c3e28a510f251f161b583630a92152c46a86c7034615dc4b98a510637203c33d880c812b02543e2883b06362b7a574c471152d2b7e41885450cc20d8c4eb88290a221f3c3cd87610c8a0cdc56f84d915312b7e55d87fc95af0cd43218229062d284e2fc8a1294870db41b588a2821b043422e83fa8e7f0a64521431b8f8a025441d87cf0f361d8439f84d9063619844fa836d06d62a642918ad7107624844194a998cc20dac1b686450c8215b43168335085e22ea18dc4e70f9e1e6c3b0854b0a922a64291852515d2197c56f88a30d8222e419a864304520c5c18d82a102692ba63e7879b0ec20dac56bc8a311720cd432185cd10692a662a4854b0f9e1e6c3b086450c820cd419b8ad70cbe2b7c54c4ad78a92152c3e7879b0ec22b5a39fc7fd0e7e20bc56e89d70cc220a4573c36315752b961678ae381d61302570c59f10652b76409854114d620a44d7829906d223044194adb866a191239fc73f10260bd456e473f8e7e204a54bc7d100261d0a39fc51f0f9e1e6c3b084cb0c8a19043168335066e2b6c32f86610a962b7456f84cb0a3e228c46a807f0f1a22e4375873f001200342e785cb085e10cc13e86090aee12ac2cf8a5b152d2b7628f8641099618b43228335066e2b6c330854b0cbe1f3c3cd876115ba2b7e303883295bb18b446a80190d8e10bc5314adb8f9e1e6c3b0836d15af0dac54cc8a31172172c41a47c5812a2a6456b87c512b92b5e54c809515b20bc456b49c18a3e270256bca99012a2b5c56ccab510392b5e54c809515aa2ad4564c7750fc62b224d9c9fd0c5a15c446a815113652b5655a8ac491a3131c25a83d90f4a2aec4684ac58fc61ebc3ba8ac495a729d44368ab58a22257254ccab5104e0bc454c4ad182f202c409a4a9995322ad44138abd01292b360bf817502292af64ae8a3b0a16148c199887705261fdc3e18789149e0ab434e80bf0d6612cc25b84c707920f6443585a9157a034455f803d14560fe255ec0af0c752ad654c8095157a2ad440d8acd0cc22b3e4d782f312fe1fea566c6610a92152c51d87970eba1f2c553c33312ba190c291829311b60c5c32f8233154d2ad61788acb12332464273895d0a162ad456488eb91d61d9248cc4e712ba142c55a866112ba15042b0856515922464535875895971f7c3b884e705e22b26149833312ba28ec18c86610a46152c55c4abd953202545648abc94af148c52b4abd89ce1ce4179836906d60db440d88150ff625fc32e87970eba1f2c2c5882092ff1504535473986d220543cb875d0f960dac1b6836306662b2c26c895d1476190c46d8523046625fc45c86a10cba228c39c858b15792b2e55d87fa803322e400c88a29593025454c82f1000d2a4623d857480331524316810d0a4627542ba400380360064001811292ff0dac1b4836d052615242b2869f1146246436286bd117208a418e8135152225fa563c3d90b11001e4ae850b000e2ad614983330fbe2ad426384d515861f6a55ac097013a0ab405f84b707920f643ed85a907f9001e14988f1156a257429183330c8628ec1b5836d09ce0a4c563802d000e00ac26c8a4f15720454350831d0aca1ba432e85b704352b1e2738ac592ba148c51d836b06da0a4c19988db149e2ae40db88b90d420c7445186e90a92086c2c5865c956b2574291850b14762ad440287930eb22acc2638ac30f492ace1b5836d15652b0e1ec84b0957f236c52788b1836e22c2559ca4f1172228c2a48ab2956b0da41b18abf156a2b0655d879e957f1d9455dc2ff14a12ad64ae85230666190c51d836b06da139c1498ab50ac219742c58abb063a08a445c86a111461ce455ec5f70ba52aee1b6833315730a4c52782ad0d1e02ac3628134956b0db41b58a3b12ba148c55a8ab3156f293c45c449d8012003424e4ab38d922acc4514ab586d60db42a488a3150622e2559c10d034615d2558c1750ae12abe06682b09533025453ac51f12b918b62a48a98879b23541e688a2812b18b404a8a74954b25cc2b64aa38be220ca54fc8350bd620da54ec6530ca2178c45e4a7594ea20e24c5c4e1098203ac07d898b105129d63e8876312851e3626588d511462a143c68a9b094d1e3606480c3079b258c1e687528e3f060416740958c5a1c7c04a8825112a1e3453a880e9537125424b8752952302c40794a7581960bbc3c287f30f7e0a4c27389f7149e0abc0db868b153e0db41b5865b15222a723c6c82505e22094273878c944b03ac47e478d8206) (ReplayFast.packedGroup 6 0x1aa403f867b11722384378847f082609f41fd83fd109207e41df81d307cd14ae54182f312da23cc2a4854b0a8a127c04a83690cb614ac35b87af148619ec45c887d0b4a2a4c2e3887a8d6f0bcc4b688f30a820c3448282508a571364179809900a2025c5778117022a14ac06087290d6e03ca482c65b06d60da426c85490a96137448285a50f4e290c4b98a93136622e42198a8f107d1e9e018802b14021e9a4d9c5a50a8214bc28188e70cb615242a58a43152622e42e184210826195c3ee88f4920b1504297850306d60da42a4861f0b5200f444b841311721bb4521827d005e07e244bc67b1091187e33d88668827136408185a9007a11fc1fd83fd07be0f2426284b701fa057c07240778a8201d403b8413098e15142a0830d0c3e094440e461f85e21504149830d04a2201c5358843148a21e2128c52f096212cc2818501029b057c05c81450872094203bc5490a96150403a829300ee1efc3f98825101e0bc45358afd109501de0a685490a9615142a08293012a01dc3d787e3136501de2858541061a140c280812d0c3e01dc3e38a6b09be1f4c25884b313f210e444b832d0bc6195a30fc5410a06140418687fb09be12c4259843901be03640a28251811e107a03bc54105260bc430f82f1143e23cc54185410a16140c09685630a92152c24f829300ee197c18f825711461ac4371867b04a217ac10d8009036e034415740778a8201dc2d2890480ef0da433d8076943f0a4c50f414d8a92152c2a2854105260254577814d0f5e26ce40e880714d60bc457e8842829b15040a68413904a203c1788a6b10960da4209891c829b2bbc2a0852f0a06140409688e70a92152c2a08293029a1f343ae8797159e1fec53584df102a12cc25888ad146a27e406f84390d3e0cb4198832f00da1b3432b85df15be208a0a6c54105260bc40a6861f805a00bc3c982d114d61e7a0a6c2f111e62a0c2a4854b0a820a4c0a6865f06320c7c19882570d3e1b3456f867b04a301dc48e81f383a622120a6c5490a9615041b4836b0cb6290c34f86cd0dc6104447382930cf601dc56f833111b60ab418e81b7017e086c25b84390d3602142dc88f512f901de18d8a6b109101d604a825100ea19841b6836b00ee1f2c3cb881d1036124c28684cb029901de330836b06da19740f982ef00ee21d43b887df0f5621b426c867b150621cc2fb896d148622e44b9850f0ad901de03b8af683e707cc52342d58cc20dac1b6865d0bee1a7c36682930ac226cc19882ac83e71984576850d0a4214743ba87af0fc60bc42658ab280eb15142a585490eea1ebc3f1881d10fe21b4265807515062bac0f9836b14861a7c54286cd0cf6068c43e89730aed094604a861f05aa094457a882484a3094403b8a4790ea19ec52340778a42147406584cd05de19841b5836d052623cc15789fd15e601dc55042518cba09445784a1f8662287a2b0c1a312e615d2128c5210cc20dac1b6865d05e2132c54188f313fa09443df867b0f7617c43d942d58a160a4c2a0854b0a920b543e5875d0f2e206c281812d0ac21fec17980cb055a0cbc5428a43154915863cb875d0f9615242a58561154b197c493c31f0632089c12b8a85114515861b48ae710290b562b1854905aa0bbc2b088750ee21f7c3d58a8312da19ec43985a515f2241632d8a430c3610d445c456185de15842b280cb120a025c08b490589ce01d216ac5490a961504285829305aa21d43ef87ab100a0bc454185010a0604b433d88730f8a21041b488ad123a28d418f85eb0396228c371821a8f8b03ec26084c509c21a2e23583ea85ab139c34582d50fa60bc41b4891d03a61f9a16ac54905260bc454188f3150a0b541b4879f14851a2e2b085630a821a2c04b87c701f6130426284e107be1f6c2d483fa8d1715842a4854109ce0bc454188f3150a1a2c0f980310f2603ec26084e1124d1a2e1b18a4315761e4a30fc0950c3e1a2c4eb881510821f4c2658aa512091a2e149854b0a921a2c3e5875d0f2e206c40a84cb135e0da445688bf13c2247451a80cb12aa228c15781ab15351a2e2a4854b09ce0a4c3e282ef0d1621d43ef87ab10822a0c1b488ad12da0b3c48e8a350cf603b40e588a310e61b0437185eb026a086c18f47c58a92152c14987c50fbe1eac42082f115fb0da445689e1059e298e059863a8f8b1f1404e8099099615da3e2c4e70526132c57587c505ab07cc016802f05aa1e7a0f9c2f111e607ca3e2c2f111e615242a5836906d6212c3cf867b11aa2acc42486c70906298a30fc293012a1f1430f866106da0dac55288250f961d743cb881b05e6132c065867b104627dc156856d065e25ca552c66106d60db41778af710ea1dc43ef87ab09b22a0c33d887312da2a9257bc66106d60db457b4afb836e0aba57bc4cd15de18b4579461f85262bdc41287cb0eba1e5c40d82f30996032c25589f7055a0cbc33d88230c3e1b6c40f461f8a92152c1b5865b148623544b988b90dd610cc13d861e95ef0bbc3458875150619ec439896d15ee2be636d886e95ef1eac3ef85490a960dac32d88d515ed25b6149833112d92bde2d287ab0fbe1dc44b18a930b8e21c2345c4e7099a2bbc03acaf701960bbc2a4854b05262bcc03a868b055d2bde1b585490a962bce06584cd05de0a4c54188f3055e06dc3c6802d0056044a3e2c0950f8a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d60038895012a19ec0038895021e07b42a08007104e0bc414980751022137c5358ae5109901d6003889300ea14bc44085430a8e1e9a03ac007104e169426c80750206150425b8257111e140c44085430a8e1caa0f6c10f03e2001c40888930f1607b428589bd10d6138c1ec8413096907b6003882711260bc42d281ed09aa24620f6c0071022224c4138293012a137c25984b1158602fc1e4804b10d60abc295848507fa21340f682cc83e3001c26c882705e2224c2d288950526025403a81f1065a192c1bcc2ad017e12da0f8c007104e224c2d282f109b201d44b68a83093e1fdc3c481f106f221ac2de819f0ae2142c1fa45bd8f121fdc4b687c30b7a142c2b6847d12e516f63c487f7093e0de4435807507eb13742584379890a294c01e869d0e1228f20f8c8270b4a136403a8103112a220429784b70cae095c2f085030a0e11b420f410f800e209c17888930b4a025444a87f70f860a4c08781830b7a0aac15681b3017e26cc1e483d910d6135424283fd07ea01d40f881ed08b6188412e807f0d3e1c0435e837905a202a407849b3896e12d4324858909ba16d203ac3c907b201d443545bd800e224c0878183112a0cb418785bc92e72224530888e8b7b001c44985bd1102150c3d3c88f0e57209c2d287f70f861e2453345bd8a8214bc28086570822223c2e185be8637137c259410f800e209c17887c30f120a4c2de82ad017e0c6c4de886b07b2043c40884e30969043e54185a505e213644b685710ada067c08788f304b21a1612781f88637001c41382f1052616f41568a83093e1fdc3c48a1f0f4e0c6c287869d0d661a14068431b904e169424f88950ff21fdc3c4878b06361cac210842d11ea26cc30d47a7904e0bc450f8293055a02fc54185a50fee1f0c3c484d901821e9c2878a65157d1e9e285849f0fee1e243958431085a12dc5478a2e8b7b0d8c003882705e22a0c44a87f70f861e241498331062225cc40885bd137a21ac27183d9136e220427b849b093212d405f825b055e21340db836506ce1a1c36587a6940314bc25949b78a5e2b0a2dec007104e2a0c24f87f70f122804447830f06620a4c4db831b0e56109c2de4a01800e25cc198832d104e2a0c4d9c25d10220d8c41385a50fee1f0c3c4888f0bda26cc28788b911460d9c55d884c9367142c4088363112a127c3fc87f70f861e243c5831b0e56108421686570c46178c13a806d01be069c25983b3098e0bfc4688367109925ce19888270b4a2a0c3e1878909b225cc2b8856d033e23cc12e82590b1e22224b9c30f104e0a4c4b9888f136626de2e084ed0c7526ce2f4888892e7142c26c83310b4a2a0c24f87f70f121cac218842d151e246636f886a920b0f6425a48f3813a25ca468c9fd08fe15d23d7c8a30d3e2a1436687a685df0bbc4b68ab68e73067c45d4075890a2a3a003c075000e0bc439c8a7510351ce600382f1159e0bcc4d782e30cc20d8c52887fa800f01d40038ad90f2e1d743e584e70e72198448b854b14762a9a003c07514ea1ebc0038ab5159621b2003cad314ea001a3d7c0750f5e15144688ac51591234624f800712311ebe24f8661000e2b52394c9770942120c2b6461f895612a428e89768a57137c17f80fb14a20e9c09444818ae215b40b981a3090626da18dc4350e550b5629784df0966036447380fb0072130a128c4810b8e186a03bc32d12f901d603a807714b901d603b807515ea025203ac07500ee19841b1865d13ae025417882d5063617dc4798a830e52187c12884d50f5e0cc429587c715761f4a295c36b06da0d8c521869f0d9a14ac4218abb100d1ebe178866106c60a4c18682ad017e23423d3c97314fd1ca61788a8311e62664330836313ae14bc30f8251098e1354561886484a327f4128461f95821e4a18dc09500ea01dc16a866106c6275c18d8abb112d11fe0d1869f0d99104e06c87bc87cf15d4216857085ab0bc4330836b09b22a0c479896d13fa0b54209847f07ce187c52188b90a1e15b421184f509f20c4409881b711b5187e490867b110904362d4803d021911fe33084d913fa0bc44b688f3150619743948a4311721e9c30f85a908fe2a3c218856c8f4f14bc36f47298c0219ec44542d585e213644b688f31506197433085a5133217dc39487b705a91ca629787290dbe1e9a394c52f13fa25b41b5836d148625cc45c856d08622a3c43286df89ba2b0a2b0c0eb022514ae4b988b90346143c2b943e78cf621f216ac9fd06d60db44b98a430ada22e4287887a84af057c05c80e484a319742fb866106d60db416a869f143e1b342b040c789ba130203bc54500ea127c03b8825018e21fa03bc07705e625b447985490a9615142a080750526025418683e70f961e5c40e852f04a2140c26e812d103214ac32f831f0632089c12b832d114601fc32b88b90de2170c33d847f04f6208c2d186228a571e5c3e585490a960dac32d807f0de219ec41184850b46186c310822f04f50f9e03b854500ea0254541852b0cbe0f9c33d86b790fa17c443c43e785e625b447984d90a820a4c186852f04a2140c096831f06320f9c04c8097022e137415387db0b522ab21f3c5410a5e140c12b84d90a92152c2a2849f09ba0f9c2d285eb0f4e228c371821b00121b7a1f3c61f07ce104e33d87ba87cf00f42d484d905e615242a585411146) (ReplayFast.packedGroup 6 0x19bc33c861080cf179c3b380930122183c136826704e226dc0088737002a1d9c2cc8067083e1d7c49487568ebf1664013802300420044012854115821e3c25b850b137a269c3a2858f0ebe2acc1034ac18022124c56040938ece0194049860d08ea11cc237821f0eae26de4db863a95bb0e0456dc347064525ee011802512f52b5617182e90f531ea43b149b780220a6456a83810e4d1d5e3bf8011002a1d5c33b8777136e253a3abc06300221d5c0a28ad9870219ba56ac01105320a44393876315a70d0419149b78022142c28087988eaf1d5c00885090e4a124c3c789b7098a137c0804a1d86da2872567c2f312a12b2e33b8732959328843104ac589c213022fbc5f70a921972560c5530e492afe552895c957b0ccc321446d88da140a55bc1e307060b7a559c0110b62294c39b4aaf89ba1d12556c36f146a197a553c0270046131c26584b50f1d2a96008850b0a3e239c3c74aa38a5e12da550c0270046131c25a84cb0ee52a160d0857694ff16bc0108025051a0832533c60f071219b2530c66d14bb15742ad83890125294e0e9873088db11b42834a4d8b421642523c35d06be01b211dc32504760caa51bc253035e0862517c325065209ac34c4a1f87220c8a4fcc3bf07c926de39984bc93670c1436e4997831a04024c5c183114525ce167825905a10b1e25984b502de0b1a4a9c5b1008a102a493c3d507e915362a689209233027404b83fd0fb5234624984f68f8b02dc07247af84fa07d2112c1ad044a086a3d3c0cb022516de18b85b70cbd1e3632e89990be2220a39cc09d01361882395c36b0e5317e432f40538bc2014a0fdc1fb03ee093413e471f85260cc45574515879e145425246cd821a187c4b186c78a46173c320461f8a4a13fe19b864489af121426b8a7714ae15d4292873883e327d452b8962821b0cd404ac5d10c8501d6086863d00ea20ec04a867d03e2159432f41f18c2a1f3c3cd881306da0da41b58a370a82152432d8a4311aa1aa436986eb09e207c427f87fd05ea187c416803d0d8e240c5268481037a0cd411986428d8f09f411786af866a190a30fc81303e21f3c3cd87611066120430f882f0a3e2b6c3c6461f89ba26722dec1f903ee08ac13e4565906617ec41a42d58b9a190a084c10903f107c65708812821b01d441c883b012a04340f882d487a7132c2b241f1905e204c2d487cf0f361d8433d883703e215041e987fd09fe197c33d8a9e8acb0a6416789e1092e02a40588927094d13fe2a0836306d2196c41482ff01f6131416f883307be11821e9c4850b520fb441784cb020600f4272895307f507c624285a9099629e44d286610cba14840f885f7141209e448182330c450b5603a8839102620ec04a882d07a626bc17a867b05aa1ff21e9c075105a20e441d809507a61ff427f8369105219ec16ac83705aa14ae2a084e114d113fe330854113150f4e03a8839021a20bc41d8095107219ec41b82d50a92152c40985a50f9e1e6c3b08aa30cbe0dac419848107a61e32240c1cd0b1d0f4e13c861d0b9220d216ac9991069043603a8813021a0b8c4d782f50ffa294453580fb070a0e0c574890c821b01d441d87cf0f36204c04a810d07a620b426a862d09021ff433d8837090a26f42bb85410a8a152c41882d50a5e140c414812d053222b451a89f902a611fa240c4d50b5220ec081867b106e12144de8a8f0a8215141e488310a5e104e2818257096d0f4e36f852f1062151433d8a9f0cb9043603a883b0f36204c04a850b021a1ff436f882d09aa0f4c33d8837090a07c21e9c07515ba20ea0f8c6610cba15d41b6836b0bee0554468410d8a16127c41d87cf0f36136436f882d0b5200f433d8837090a0fec54783bf079210c41e98a0f096e02fc08b85650cc219740868a4280eb001c413807505e229d455e410f8ada05dc2bb4075800e225404a867b000e225403a810f104e21dc5758a830526104c28584cb104e224c2d282f103e2120431d41f189960bc43fb87c30f120abc0f884a7095610cc4bb44a1890610cc30d448181961fdc3e187890926125424084a1090a120c27f8888894315dc0bb81a30d8e1abc2a7845b08be16344444481836e25dc53d84830d8e1202209c895104e224c2658aeb15060bc414984a1111e14ac06580c51022096c31d88270fee1f0c3c48293092a195c209832d0b8e2afa295c9970559128641382930b86223c0f880cb018a204412d84130c7512062bb81770345104e2a087f70f861e2424988810a0210443e285bf0b72213410a821708be0f340c1871e83e31fdc3e18789055e187c0f884a712ee10943d841f1894218ea087c007012a19ec08741ed89261292087c82710ee07b42658aeb15060bc43fb87c30f120a4c44981f10a161474087832d15420aaa0f8c8110fee1f0c3c489a5090215c42b6886b0336120c270868f0d9a068c0ba82cf109a0bfc07d8125017e0abc4bb84a6821f223c40884cb15d62a0c3fc87f70f861e243c582930cae170c2f085e300da069c08780bf02e204b420982170c760c7c25181f1134a21aa209c25b0ada120c4b18a7b0c75096e251863a83e3169440887f70f861e241b1825b109a0d941b38a930bda1eba087c4cb15d60bc43fb87c30f120a4c157810f0c3d07b62658aeb05e21fdc3e187890526032c157861f0cf6224c087c7290c75)) (q (ReplayFast.packedGroup 6 0x1c9419182391179073e3aa85eb0e8d051e00880c30cee1d2c3ad801506ae022418282f707421e1c18a8727028e0c8c34c8656828f004448580870f22073c0b18147064622f411c82bc862b0da436d8736839f0044043816d01ce14bc39281470a8a242c4eb8726818700443ad83570112030c0e78303051e090432841cf8022030c3ad835701121e44488865104821124147806d02da070c15f40c380220d5c3c880c300a61942061c0110ef60d8c1ab879100521c8c3818069152a1c943bf83bd05c60c0c18282f70e621cf43c389110ca2142c10083150f1e1d2c26c84930702129c39380c3053224741678a65039e072c07781050d0e15c42bb84510d511dfe1ab877e8ef70d5c1da83b9060a1dec3bfc1690ca51dee008808703511dbe0b481a88eb719ec1ab85d70ca11d5e17489ba8a7311444c5431580221e44029864d0a1614e429a81630f1e1c9451784930a8a1c9c18a88d08eab0044044869912ad1d360e88aa90b1d1d0e0088037006a0a4414987870cfe1c9a37fc3870c570bf416f462787d61312031c03d00c5170632c807488ab0edc1d9862b0cf90fe64c1864483df194433b807483d703ac37f406387c20fe2013c17502ee1982012c6730c4e19ba011c2ff004303ec344401784de0792008c77b00221d5c39887a90eb6018c013802500461d0c0108783154207ac240858d0b1e1dfc0f785890b5a1dbc1f083e3002e0d8c1c3865f0f15005e0e4801100461d0c03187550e9a005c16c82e105fe03ac39e803d02260454060819f14b507be00885c30bae1ddc3208643066616e419c833b08aa0f1421385c083d700843c185e700c61dfc2fd878b0cf225aa010c011154e004401085e90e8d00860318a55070e00443ab87310f52008c3a186150eb61d540138021004a07ac23b8a5d15060a4c2c6858f0c761dfc1ef81c9078e0b6417082ff01d61cf40f785c312a216243bb85b513a212e420341ef8c3a16e40f78423022602bc5254a5d94aa00443ab87310eb61ea4011874300c60e1c3938a5d0c3a09e424080630e9a005c008858d0b1e1dfc0e481ef0b7616e416c82e1146e0f1417f80eb0dca1a1c39e80c10225297600885c312a21ddc3b5c67713fd07ae00887570e621ea401187430eb6186c31085c312a21ddc33b858f0ca207ac196834711b61daa52ac0110eae1cc4011875b00c60b043aa874d0f1617c403a86db0cba060c52a83730e0205e403f4a5580221d5c398875b141709642c7402380c6008c01282f705751ea617182f10f511d5e031801105fa297400a875714aa16c43b780110e6e121401080250efe17a4505862094bb018c17e8a7e94ab004439b8027004200942c4820d0b8609d43bf85e90c3917063aa874d002e1a744b186e10e2a28dc2e084190d0e0a5c539429d853a125c31d4a538aee1144243497b8a3e19124a8c0110b8a1d1a489c5170c8922c62498517094d1dce24286208ecf137c25a47638daa06ea0bcc45b0b1901960dc88b080c705e4011802500c61d8c1a082bc80c71d9c031878b002201943b9873091f7180446a47738ef61d6c008875f83a626143a3475b8b3e1dea12fc371059e06043304133815604ca032c065154a097a04ac3390129097e032875b0c82170c12f475b802200544a7874684bf009c01285af0b1101960f4876705d20a440bc830d00c61e2c0088777068e019439e875b0f0619ec146875f0ee6134c06586530a16254425384ab055e28c4316823104be1bcc38d833f00ae054c2bb811707e6121a3afc01111f6194c392850b09b21514330857106c629523adc0110eee0c343ad875f0f1d23ee01380231545239e2a2866109ee0d8c09683248ebf009c011801111ce12d4285852f0e4a151453b8aae8eb7136417482910eaa005c0658951055e08c43ad875f0a4214741ce475f946208c4316825f0d261bcc3af81a1067d1d7e2bb8117090a010a12fc7550e9a005c53d88d5035606b41b78a21146a097a3adc0cb09a61d5400b89550952056c218839d867e1a3c37b4065861205e41a3876705d20a44032802300420e74090875b07460a0c4d8475b82f20d1c3b380650042009410181c9059a0d8c1918269043d0f4e33d88fa873b0c240bc83470ece0ba414880650042009407582cf05a20d8c0e483230406098410f41798ece018c3b58179073a1d6c3c580110eee25ec3a182e90ebe0da43aa874d002e287432f891707a51d7e008897b0e860ba43c583690532008c010878f000e0c2416780eb09be049a1cec78b00221ddc17683690532009c01282cd073a175c2c487370b5e294a1cec0110f160da400a86db0ef5094e293864082f31dac0088179157e1d0a0bcc0630f161dac3b3836905321d543a68023002e009415d82bd05c60cb4322861f15ae0c5c5188917059a148c4b1825311a9018e0bc8a5d00c5019e1e0841880c700441ce877702f2018c033875f0e862afc3938a6112261e644af832494c3154c0bc406780ce19b21cec06702f219dc530417980ce1d9c3358011073a1d0c56a8673002219dc3bb82910eaa008400b802506c60e041d083a5059a0b3c3b581c90666257430f82030632148c288873102f22ae21cec023004a0aec15e875f073a19c2559c29905a126de34786f706791d7e011802505760ea415e47578b321dea033c0670aba0e2c046808f0127) (ReplayFast.packedGroup 6 0x113c329835b00a52cae07d82ff05bd2ca613482e095c313745704b2783c60b82592c1e305bd2c8e2e28abc96430dec1924b1f84ca18ca58ec16503512c6e009874a96330e1449582f70706118c16e4b17865a23a258ac5c50c392c4e1aa81a89557142c5554b11938219124cfc2f5133d26562658994961f098c14748fb8c0623ea585c9e70cda1834231464d8c9a2c2a586c0dd05712c2e15c80dd0ea12c2628b84fa86a70d541a9806c960f0d8c47f4b0580a6195a581c345068601b21a8c351069e01b24ddc37b05b1017602e89ba869701741a54acb80ba2b2a008c05d0021014e02e8052858f017416348cf80ba233a47ac05d11e9004e02e80128ccb0174332420180ba08023d4c05d0f51268602e89a08f0701743c1475180ba1d423bfc05d0efd1dee02e877a8e670174399472580ba1c92383c05d0e0d0c5602e8314808f0174023404980ba0122036c05d00d92c0611a89b695ff125424b88aa95fb0174298852d00d92bee1808a5095f319b455382e095ef017410085e4888f111c22484b6869301741a44101897a1314270810095eb11bc579c50911c61404578c16312112bb62608aeb816e0402574c393064609b43394a5f947a297c2ba447b87c611ec1fd4ae580ba004c3934a4d83a62932484c18d12112b861f484bc955316cc5544adf85da20a20bec045081104ce27d84f502fa04ca56ec60d0cd5090e1218322929b198432e84f504ba11644a64ad590560a644144ac18876107a55fc0690a7d242605d81448ddf017433786ef0cd5118e02e8013006904ae41b8909106503a607b80e9025510de231843709212ae61398610956f017400987768ddf064c3774aaf808a0832554c04504152a9e13888c580ba2312552c2a3154117060f485c0800f0a8c0034aa380ba057c03649838676260a550c1e900e929e62cf89a692ef00744bb40078cb2001a52dc02f14b511fe04c847e94db1de453644c9899229e2481c5a9120514e604e853895230bf455b49978176265a4e6c40b08ca103a4e5c05d00261cda495c05d1255270e29084a6937f0bdc1c382d8931f0da448e49758c8a15c411a8959804e255a3fcc5450a2215b23fac0c1055d029639480a48fe303ec17d82dc8fdb138420747e9852618ea3f0c54912411f76118822d03e91f661a686568fab03ec3a447d185260de23c8c3570f211f3614882d08f931bac13d47918cee194a3c5c3470cad19a621a842f0aed13ce2a586a888a3152454841fd8a1a15c2052c5f90c41028e29486448143149c1e784a4813f17e430b40858ba2190c116861c8107114422f861a81030aec05b878a80c302ec281405f85c207f416d405d8fd2020c02f821f0fda02843fa8081010a027c05187f1139617a402e80610ff219dc4888add0cd6193c329866d152e1f642a985c3065a0d8c4df87e50b7218ec279831880c30184042841f0fda25644cc40a3814a028c04180850bae18c431b86750c25027e2bc809f0fe201740308085083e02843fa898f0ff225644e1409f80ba165c3f487ed0bd2163c0e4857d0af202843fa80a3013e193c32b86690f9a0ea4101466981421fd42bc86570c9e165c3f487ed0bd2163c0e489a713e21f52091c0fd05c1028602e89750142132c3ee8ac30fc102864ba866901421f840428ac307d612f2050c0a1017e19a40418081010a018420f8501139902863348975098202843e484b30fc2132c0418081010a1e4405d85030fa21f92050c0a112ea027c09180f70f2125d60408083010a19a4030841f0a021f943c8805f043e131c55087c90fa21f8426e83eb0a22131432280b701760cb425b83290b061f6415e895d152d1f4624985170fda1fa405280a3094e02fc06587d1094a244c320894f08660cb411a85c30fe20af42be81c30c621f342f3859f090216341df89749543138407b862693a7146432049cd91621f924d6c0fd098919a633489ac9387274c32e47dd8fba133c26d87e10f9212cc06c87908cd319a42e18aa10c8119a64e687f1154219e405280a3014218cc33489c2939b2734550c083010202142a985110fc92a7628f894e952b166c4c44a8b8286141a53fc0bf022d26fe1488293137e1f52539c29515f529c617a803d0225298607084b294bb0bdc15c4a55851a18ba525c34d0645291e41e885d13d6215a517c2dd002e0b6a1a5c2b706930d241a5806c8e53093c39449ed8c8219142e7833712c526ee224816f00d9262e24c8a7093070ccc19c83730df2258a4abca570ada15c423d8153117525461c5866e92971f540098786928719ec1468636925f038415c490b853a0a6c343473b80b61cec2e9473d8f92004c39e40e582d60392484c5e9106900460088a4680a7004402942c780220b1a467c011119d23d60088a9c918b0044545408980220222043c011010d00d60088034811700440454037802200da01cc01100711ef600887bc917b0044462466580221992100c01104011ea6008892e8f1700444f647838022252a3a8c0110ea11dfe00889088ef700444a14725802223d2383c0110e0d0c5600888bc80db004403641cf82de058c193414789c60392061c011006e00d40a382dd018619dc3a5875b002a1e1c0e783150e4d073e0a380c30cee1d2c3ad801506ae1b740e786570e4a1d1a3aac4cb094d1c9600887910bd6266432f854506c6))) (q (q (ReplayFast.packedGroup 6 0x230c06d8c370a5a07145c4430b987a14b457e8349038a0af42568b86839716b405083f30b5e18542cb81cb10c613543af850311861c84185475f908a28c45c088331476220c2858afd0c8218b411185cb18722eaa390c4df170d0c2e2cb8b810af60c2c12b86a7096e142c57e864504460cb45d5836308a9072e1f981cb122a30b426a89eb107d0fce49a83ef935a305a0e5c3ef11be072c1b18143184e230a1f7c9af1042211c41a8b470522074c518836f05a203ac1f784df09810fbe41088650f6e1fac4058c1f007a06e423d81f903ef2354375827c839726341ef8c16814316b42d78615061a165c5aa82a30396028442687f70f12222443b888f104e21ac44a81d30a3e306c32286410b22172c580815702a612ac1f7857683970bdc2be86dc8143306c151830d170202843f387b30ef2207c431888310de2114602895b05d628c4322862d0b962c040ab8153094e12ac2bb8495092e0fcc08b8809136606cc0fb81cb114d028605088c30f0e1d7c39840a198362e0428586450c8218b411a89b106c6197c5cb866111be181c2a587eb0f6e2194410884711460bac0e982cd0e4218e405085d293632afc1a089b1115d2d562d685af061a165c61d87f70f121f0c4448877111e209c43588951076306c28f88bf147619143208b37065a08d42e588b90d3a258c37d8c3f06f60c8c1078c410d0e29ec1e58b54988306dc14a81cd036130fe41d882705e222245b3884d06ee0a440e9817f05a130ee2d685af0b2e30ec4618c3d8a021a2c60b4c3b8a162afc61e837b187e19141968c3a9363050c4d84c3f98361e143f98875110e22344128869107218b42fd898d130a22fc32e83e10a96296a61ecabf0a162e043228641065a08d45d58363187726c40a18324957f01ac55f4c1b8996306a61cc36f14d926c604489b0986f142421d8349186b0c94194826b043d30ce14889a8926b1a2c49a8038986321ac3b9889290bf121442f4c2f9036074c4204281971208e41404c2d89aa21925c3c039170d30ae41081d3108d30a66148a41137a21aa614ca4111252eb648a82eb1759309e11d8afc984b147c4204c23864609841da4c21851a0bf41d94c1f90ca20844cf880a983b0bac4204c1b89aa217a140c349064508761a1821d0501306601c8c17806a131260ac81f0bf62082609c291159d30461a0892e981f0f6c5c44c0d8a3e21c2605cbd5145d11b640989a7105105365e1814d08d930260478b62980f0da45a545058a0a1302602c51f110d300e1ef898c98032e9c506847307d52ffe42b882117fb29144234bfb918a118c16f4bd997622edc32f8b4b06d2215c5ec884e97f328544244bf78a822f425fac893111e22244138b5d10992fce40685c510152fc642c8007106d2fbe42b800710692fb605d803497d7215c4c2885497d3216c28f885097cf2a7442c4be58d461aa25f1c333115a20a2140c2810491291614c82eb14892f465e8865c8c5700d401b862a85f30be415b423f847e0d825f0c31717bf05ec09a4bdd87c222aa117c621045e186a5edc31d0632095410d4bd990aa27bc42c4bd7876a0ee418486a6895312a40ac84a497ab02dc01a4bd385d20bcc3ff4bd1979e17c442489d710b12f3e42a89d710892dbe4248b6f106d2f3642c895d106d2f2e0df82b697930ee41da83050edd2f1e199831c978b130c05b87bc978714045de850695ab272456a4bc1806a0b6a5dfc36910812ef60c88b6297770bac4104bb990b60da44254bb790b6221c446884b176b17ec4564145802605125d9c6a707712ec65d885f10bd6220a5d8c8850bf6222a5d7c26b04ca09225d6c4d5107d2eae4d78b810cbe198448b86410c8a159419d8b470a962eaa5a3c88310422d1c4234bab91be172c3018a6c96cf213441d829116cd2ea64cb84be974f154c25e4ba58326118a5d1c8470b8a21225d0c2eb11812dde5ce8b770c812e7e4288877000e20ba5cbc871172e21da5cec95d173720dc4a78834973320a42b288ac972f237c4374b9582da05bc15e439b811e0e6a5c9c2f905752e4633b877a971f0bec15d4b8d90aa230440b4b8b86a60ae258fc273163d0e6e048839a97130d2415e4b87806a12fa5b8c8c316e214025c2c35313692e0e46f885505260ccc2db8abc97032234425888713d62092591c85d16462252523c855148e205a5bfca9f10751416484850496fb197c42e8b23911e224c591883a96f70d4c15e4b7980061d625bbc8570b8a21625bac88f0b8a224a5b9c07510b92dc6045869a96df0ba41564b6d909a0ba441d4b6b81fa00e25b4c013002925c64b8884c96c702e45b14b67904e20ec1788827111223044264b65899621da5b1c15f02892d8603a885a96bf224444688251096221c5aec5e914f12d6e1a98b5985ee0ada5abc895111a2614443492f860a24ba5aac895169e21da5a9c89316a322144c2888a8f731ee44054b4f8a3e12925a6c28904912d2e41f8849108e27bc4224b49907220dc41a8a9d105d2d1e14888c0968b2c6c2aa89ce96870d941b388a29683070c18182be967f16642c64b3d8986130459dc47107d52ce60cf85710302045259bc1d10bfe163a3d7c1cd0f5d2cd61418383077511b6236869b0a0d2a1e2368a870a0d2c36036835316192cce22283529663137c5304b2f837e0afa3b3c0e10ecd2ca6594832a965b) (ReplayFast.packedGroup 6 0xd3e10b81b10142017c1a785c300a614d45d88a5717622f444568541108e0ebe4d68500869f0d3c1ab8656869f14cc18a8011038a23d45bd82b701860ebc05c82490442024420f8bf70a11085e0d880a100be15ec2cb82170b6224242e180530bc2178c29a872517622f443a5854106c624fc4ee84b702be0d3a4eecbb10a0614040ae868b0c3a09d41d9830909ca2ea249fc859115a2122484c05f0362028410b85b1127e195c1ad8bf70a0624242d8830b0a0124fe2858533062a30a40e085410e4a0a241248221012202341f5841f127d085e5d8821714ad26b620885b88143017c05080530a6a04f40d882be92cb208442389a711050afe5d889650cb906c6383805f857e017c2bc81b1112a224c444888f16ea2c8c2f482f7142a253c196850b057216e42088bc2857f06c402f8579135a22544498889111e2dd42f48b2303860c0c2dc8411142a253c196850b17860afa4d6c05f03622fd24c1c8d50d992566294852712c5017e4c181b100be25644d6898281eb03d401a49838af206c42cb89830b622ec45c089dd14ad297e5d182eb1046171441049dd976229043a588ad108e1e7c3b287d310922e8c50a808313b9295e42a881714f220f24c1c57903622f62200c4c5080213024acc579036225642cb85b100be260a030c06111ed017e5d8865f06c619742a08c1901fa017a4c1c98317622edc5f188ad17f2211a503c82d05d220fa4d8c82f05d221024c1cbb110b6213c42c88570b8a26224acc59716c22564160807517de2fc42e28bb10ed21f5c42a88171056186c32e8b7d030628544a78b37085a260a4b8c08701120bdc5fd493581c624d218bc33305260c5a342c07510a9155e17882f50ff909f60e88684842f22b440a8aa5105106c64b885790b5a16bc30a85970aae21744d88889111e21ac41387c30f121fdc426829905d6074c460836706ca18ec2c78a4d05a217f41f080b3168601fc35487530de21aec10b81b1036a03c413e81e08aaf25c42d785970aae26b45c0455792e215e42d685af0af6165c4d8855693bb0cd419b830f085228224d8c5af135b0bdc2be8c0b057516de40b82eb1079155e52389b113ba220c422829906d2155c2db86428aaf220c42288ad0f661f9c14c89b105d6097c47d836915ae1de419b89ad12c6148c2ab49dd97fe27ac4c6898511be1d943e9883f07c60f841b68a5b054218ec26a8497015e02cc6178a710ece1ffa4d8c81f10422ed440a49ad8fce1ecc3bc8883108a172c14c825f115a23ec4b149718b2e15e42d785ad16e62d844b8897580ea20aa4b8c95900ea1da43eb884f10aa205c42b8beb0bf62e0c4c6865d07be116c1f08541030612f452d84c7052e131431d80eb01f602bc538880092b3291c4ac8835106620a44f5881292b32564552881e92b32ffc2fd88ad154a20522bcc57901411ec65818b2086870d0c11ec23d06451d2e5d8865e8aaf19045c0444b8c8622521a7cafd0a0506062ab8adc814302842cb87b112b215f43a589750b621e2c4358143014e223c44488930bd21e243fb850b0a660c541a7823b06c62ebc5a289bd08961b643a7883b109a2db44b888b50b1a06045ee497592b21d2c0a187b101421d3c5fa49598f622ec4050878b062a0d3c4ee832502861d7e3af854118311ec638380a08ebf1d1c4ec8736814302843af88950e96223c5ba8893129e1ec42858411151524d657e84b68ebf028422a8bb1183227740b7462787be2712264c88d138a22420b7c143118608ec192850915fa05bc21d853e806f00d439b80370e620b8453c878688ab150452043f3976227720a3c4b7028e12c2121c3051619071e12181c686171a2c26241cb88c6189a050c1cb0b5a21ac2d7888f014215ec2cb83f3093e222444a88270f121fdc2a0861509ce15442aa8b1b09aa092c4fa8a5708aa213417581d3149a163c22e83e106161d9c408803d133e07e411588b9140d11561c6874b02861cb409143f39112165c413887716ca2cdc44a87c30f121fdc2a0830d0aa2155458d89f514ae147c32286410ae20cb42e6819b12ae05d40cf8b0110220df4151845505fe2d9a16ac33905a9072e05085410b5a16bc2bd85970aa215541f981cb0ece1e943b3849f0a82197433089fd04ba132430085fb0f661de4443881f10c620244fa8a5705ea00f43af8acd14be12dc53680bf0b9a045c2b58640899315044fe87b70efa2234432875f096e036c3a341cb8b2e15ec2d785ad014215042a8855507e60a8c1868c1b0cba27f40e585fb0ef2221c431886f13ea30144ad84c9160219121f9c3f3126a1f9c3d98779110e207c43188831066272c26a824b0cba162c330875f02fe12c425b84df017e29c4404493587e624d44ec8c2c926b127c32e8661124227f412e85650bf61edc3be888d10ca20844fa8a570ebe12c425b84df017e202c538803d128205fc52f88a30ad622e4453c3390c891d7e330865d04ba142c57e86450ae2088c4ac43f39836197433089fd04ba15940e585fb0f661de4443886f0b16301455841cb8cc2197412e89fd0f6e1df4446886510e2147c4ba895a814316b42d785970142072c4448827111e2cdc435849f09ce0fcc4268a4d07be0f8c1f0830b0e42305a185c889104e21340e982eb0f861fdc41d8b6705221f3431d817f01662f920e5c0a10b5a072c18587218286)) (q (ReplayFast.packedGroup 6 0x11be4f885530a021a2c2818bc7098a137c0c68463132e11bc5e149f18aa6140434585030122023434d8389178e131426f8a0d0cde265c553826d170e27c450f423f876e08fc1dd41618cea05825d5c08d047708ec19549cf8286230c5d589ce96e3230c2808b71007200cc21b840897c711bc284814301152f762dd888a97b7039c15e4bc1850e0e0c5e045e588921792173c83910960a4441c884b101e0a1617389a883c70a140f1820a84d709ac1944bd98a6a1d42560c5091582140a5e3c4bd0d1614025e0c3bb076a2efe0b381a8975f04bc48f4ba991861d1a3b9c48d0c6d0d2e5ae87fa86930d241a582b9038a0374036459b8b361dca33fc8c508c619fc4a5423b8476087a2d0c8650b422082544c5cf15112e9e2908b9d834215c25c9c1c301012c961808b248e8b004c3a24aaf8512070455749c387ae01b2477c48d11dd180e06689c28b17180c2c549ed821a27b2538c4db14e1267e2d4899e9613124c58449ef8c2a27ba54cc9fd1531255e4fe895695271ce45494491806612424f4c2f713d107de04d81f6971b0df461140638b42018a2e0c2a30b8125c60458970850301ac140414d895e0532579c55315e52e0e1498bc6966b0bf459a4af788922bda539c2f114e5277633d89dc82bb19e40ae442585ee243a033c42500cd0176123805c955f0c2455741d58bea07542c74b5f8be6228a5a3c5ff03b2163a055c0ab17b52c6631b83ab091d2bd60e1820d04120a0c0f34af183860be2073c0b902be039a555c8270e7e2052465c63911960ae2008c533062a0044122865084df09bc0f34a5f912217c444a4a57810e022c0448992892300e4045849093df2ec42f4888e93d32c645e047c98f92130249ccbbf10a11f2625e868b080118962b2883a8afb14bc467443b8cd619bc0ce8ab8880314045788508806f100401b441f83862e4a200cb9100bd0926420882912aa1ffa110c29316ee2aac49c40b7811e02343084037804a02dc1108ab9049216d42f38401006e02ee05d89e90a1210ec2814249816e009402f85b104422ae41248c1907d6300431284c4849302dc01282210c22023402f857b170e14b42d883eb083e2bca110c0b700be06762398af4816f009402f8bc3016e06742d88b5e833b009405b8891110e22342f4885b00be2f0c42582990f7e1e142cb85b510d207a4242819d10ea18ec24a822f0c4222d44638783049a1f220cec025016e224443484850b6a223444385e90af6017c2cb866b141a0e941cf8b8307122bf40e0819d044102de52f805f004a2f0c12485b1016d0c2e52b885510b217a442b40b7811e19ac506840107d20e7c1d08363174e040427080bb016e251c28182b90a162e6c5e6894f168d092652f805f17860244124866b141a0d8c1d2839f074200942da857d1832079c15b820316922b5402480f706161424280812d0a1624e45e68855109e27bc42b42498492297e02f8a0d175e2ea41c484010395092602f866b00be15ec0478b8715fa142c0488025178609242d880910ce60d8c1d2839f0c82170c52f8ba3044207145ce8ad517192f0e1c38672849316d40e082890c8a190419685c30443088412441898312064c0944bb787120e2c55b4bb585120eca5d7c3891752118a0aec60f071219c20a2c18502ba05125d5c43b0a112e964288c2f123a2102572ca9706662b925c1c503096e063c5b1402580be19e42a9802517550b262c882c90c7500965c18401030200943078ba4932705144c94bab8aa62e0c0c080250c1e2ea40e54397872e19b25d4c5530326063c284830b88020c2a5cbc30907752e1e2818b63096d24d603489349707154c335455987161564338461981ee00d2087c5f50c32043c4514b7d865e08ac46d4b67899620125b0c4d90ff92d5641582f310012d1613481e69667138c2584b238c72129a586c4e1072912462488406959b13644074ab19356221a552c76713422ccc4974a8b8a4619020b2c16502ce0ae2543c67b0caa0ef40d387509343138c530498189ba12d23c1ca7b130222ca0c5c197031509ae135832482c314bc3c1864f0ea226840b08a8693bb177c1ac8654935b06cc159491b946e25ba315c2fd0f3a18aa484c2310c851d7e045841e8e63147c3c7458589b21f1a2bcc2c50c7513fe00987308953004432b434f8a5213fa10bc09d0132132c28f8576836300c4017859081470cec051412f88b60f1c1f2406190aa17ec42b405f80be04bc1ab831300c106762e1861a80c3018402f812f03621c1c5fa412f80c2017c38388931112223c2f487c30f121fdc2cb883b0af221745b9829303d216c443584d5090a0944618822f138a22d41f1824d04f61bac37688d511720cc4097819d0632060c2ba4061842e017c03081b185ee0d5c15b85850143071418a865680c3085c0d880a100be0d3c3bd85b11762165c3a58a4106c6150403085c30c92140420885b9075f222c524861a80c30ebc030862a875f1dec29983150c960704144824911ee1d7c110809113d10d3e10b81b10142017c2cb834f0b86014c29a8a410a822ec41d78bee869f1dec3a58363069e195c1d48bb10f3a00da1a7ca410e96060c5d8850b062a14bc1118bf1173e2fbc03a87690f461f5c42a882b102e17dc26588bf17d616342408b3714b60f3424a83bf0951085e02f8217069e23d60e183031235) (ReplayFast.packedGroup 6 0x29e43c38397870e2be216fc2e305d60b7c3c34033872e00cc58d865d0a821a0a1cbc033163604842fd89ca840f298c4f041018c5a11fc2b840e58a22229a019c013007200cc46280370fca03942cb87d916d20a3410589cb06060c242ce8a970e7a1d1453e878f07b2102a072c9cb020203943a28463006e1f943e48013007200cc103873d11ba1e3c2868a7d09262a5c2538303017e0e5a103c46303fb1384202410181ca1d1423188c50dfe066c01b87e50f92004c01c8463020223742a081fd0f1d039601b87e5002600e423180e50e7a24343c7850d0d0615044de8b69051a16bc103444780a61942072c3ed0026040c07284e50f790396081803700261a0c2a087f5002a29dc28587990eee030c33b844f0ca61c9407284468feb00dc3f286830a82118c46286ff12961f240098703005204845a3877f156e144450286450ae208d40cf89568fb316644e54207802600cc462820b040e0b8c18182fd061206cc54b894b18661cf216fc38705bd1f2626380130f79102e26e840a8ebf21dc28f8894819303242534747865a244a1e5c63905e60ab214ac7e3006e1fda067c49312261904252823502ae10cc4b1868f00b61ad438582950796033c152863a8797002c1e84295892612941e58295019e02b431d4295917e0a544594737909a00dc42145e5984a212a2a9c45d045d12ee5e5806c88df213444481d30f9911ae0e2806c887f0f841f188a8883b144c5ce4401938221fc2868874852b0a5431d43a7955e270a07bc4e101ed049e184804503ce082a07bc045061203dc09380d70f7903de2d880f6873f1944224853a852f069c1ca405f806e017a07bcbd509c20a5c07b84bb1831015633c8054872f107c2d88af485cf02440468283041624ac1d94297861201141ca840d0816069c21f8353165e01b2129c2f3052e1fd211fc0cd02a60ab2110c9ef111108660ba8173059d067637482188327172c2e6869c8243004c3a3411f8b9e094a05dc3c90b2e1622049c1a5172d012e3078396806f08fc2a98093033a28341c38553012608fc0ce866b0cf228341cf83a1023e2e44047804b11c612f42638037017613844cb8aeb0a06142c55f85e50e6e0ae45bb82e68177154c049823f00962bcc20e88e3032603dc3af404b847e2e442a98093033a19ac33c8a0d074a0e9c1d08363023e023c05d83df07d211ac01b83610326140428484010a162d8c0f387370242012c3888b490442101c23784c8847f2e4411f473790ea21c44a788728e431c5c4b742e7901e0b9c41c81b3019616241e484aa892313645b34193823e13943e4418f81f22b12049c55301761a0c0c780931419063e0c9818f0922238a341c01318311566086895913d911360e981f88877241c44843c590920ba441b439381ae107a11cc239043d091e2e482790c3905be2d185a5103105861e788ba8247132c42840bb8aa605742a98091011a058455c8aa70176048c04440bb823e05bc123855306c205841338091011a2a9c2f38037017621cc4488885109229d441b871114f2208a05dc11f02de091c2a9836102c202442f384e70726101c2cc8089017624a447143938ee21f7c437887510e222642e286cd0c821eb430d89c50e2a148c1e2844d08310d86428885b17ce215a123c553048e05bc2a98677087505be1b08553072605ba1b0c55306c1101e4428887153a220a1b0c39313c9091e30780250cea091c132862f17b2233a123c60f0cea19c20b3c3b507762c0c1a9824702ce0d82145c85f10e5060623788630b4622120a0c95d107904de08a87c6823f06041ec813715fa14c408f8141004a1ea434141378302154c28089f1080d047e0c083d90aa605040128721026e19e4145860d023e14c429689511325047e0a08503023e063c5c3428b828219e40c08559170e14c457e852d051624944c944918922142209bc553026e0502390c1410aa60572341c1c50b110c06180804503c505861c48672828f2f4c56f87fc828306041ec81470282154c01b89350d062bf429681c50b1201740b046838a06104c5c3414783020f642a98181028e14b40a0853114ae1a0c5708ac08d0702e44c0420583820812248c46b1581104e05b818f0ce510161848682828f2ccc20941418aa6051c390814103020f6457e852d038a2e2425684908283154c0a3818107b224d43ec84050e42140428184b7028201ac3af414182822a8c20e8ba90f0e022439b801516e217a42d88a7909fd1f6629780530fb1101e1fa8180880b2f0c1c88be30c2205be0b78088828f154c0c083d9118612d40a3808b02860364284843708d6101420385b1008d051e0c083d91186154c0a3852d139e1242461c4dd0301051e28188c3027a051a4f8cae10d35259e2f48966936b067c4794431886210ac2b6499b92ba213a3dfcbdf063911be2cc859d10cd06062a9846f15fa14b40c081c5170a30620c0c46f15fa088c297850b0aa6266c3e484c709be1efc5bb815d0cf219bc0c0838b0395100e14484028f7f221c3c287f30f7e21a4446883910b6203c179896d136a224433c866f03022eda4dac59d090a17a44de82510b36271445a8577117209341f181771145266e237852f047f154c1c0816f183105864da8a56828b11dc4cd4137870219e4337411f8cf2058428186710c1a05145c384b7096204dc12b811f047d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x245e07082c6921726244494699870a06a2254c887112217a4446435f94be221a1aec96914d611c445d8a50864f1a6419342c78576071416382b88157034400480aa81c7038c100835d1215038e254805301c60d7c25b8587057912a604384a883d729c40f5899e895312dc1ed84a8921708040e28087057911e62a1850f08f215b22edc5890f52176c1a281391869241e2fa8b5e91c7032c40448d1900e032c43648cf8a2e033a0c7c6fd15c2063c01448c987d21032377c5250c89119e37784bc86031384022830113460694534846700511bf62ad86fc918b146c51c48c38aaa154401446138c5e0eac309429b853618ea45dc383070a00a2302c54513ad05e6490860502f122a6174829104bd229e30288e4913f021c20f471d8b66276a243c3d10e3a121a346c28d0cf20e1c3a4885f0d1a061c589485f870e0bf41da45298a5203223fac02703451f662a580270ae1033e06788b08f3b03642594515890a22420b0c4d102c1104e0c88412899b133c28a43998b3e27aa0a1c4d5126d04fe09f8baa81b713345d3408781b6021a09cc139010d04fe09f808681fb03f404340d581aa021a06cc0d9010d035e06b80868173050c04340a78172021a045c0a7010d00d6045855d0ab624ac01a408b81160e6401ac2db0f3a00d21ccc3991255022e04583e907dd022e3ec80fd01151f663ea8a1887270e4c0434515892614523e4c045113d1ef6440887d10f221842f88a948f33225452f865e862b147c4aa42bf935615243958682827704ec043416982d20ee2107c32d1359057e1078837062a1e444498357121e02fc3cc8873046e143443e865700a6057c15f4799841e20dc1ab890f01c62c1418ac20f106e0d5c15b8315038a080218ac873041e20dc487850b017e08de31c8754841f0a4c148885910920d1c1bd874f15b604b43cc86771126083c18a82370766294435343158a160c54100887d10e61514468420f8526216414888490f3219dc449837b15b60d1c32b85c3041e2ec45ee479986f60d1c49887990ca1004615b8357122219440b68011048a112457b853a8f3311241db83b502d20904036478f8f221124328466386de28d4331478781ba10923bbc339147e190a13bc0e1171d058613b8161151d1d162ad8adc832b06545854743839a29ba39ec06b00d214ec4ee4731927221da05ec0bd010d058e0b183248e4f2174149883a84c709c4131862e8e4702345e04343870e2aea02ec44900ba0d0a1eec81305e61fec4d782e310260f74528470389c222721eec38706f6209c0038816873f16241ee8656851f15c44da856c84cb0e7c32940d3876e0ef4132828e8153045408b80a901a51bfe17e86888dfb15740144343864a0d0c0b1806c850b0a4414246838a96260a33fcb0f077506a60b281a88c0f181c1b5865e80270e2c1c4801286ff0dfc014408990920bb44064087810e022225dc30312920d4c25d40898116022401444ff8c822252279c32d05222322231c237051d115e17d8a50873b289439f434d8aba156c00942c9805a00bc3e6879e84bb197412e8660853b285c43941b5869a194432980530bc6058c61a41218a4e030e2e5864080730abc1558157046a0e72014c0131395005621884a48027004c0148727006613fc2cf8015163604844f584f2805300cc00980290eee030c54b8015000e2c6a014c015163600cc27f801300521c9c33f8a4513d21e1a014c457002600e43c787c9006613fc2cf801516361c0c01481b50cc213cc17581d317420b4c16f890b05920efc5a741b58026118c4628683002a2c6c01984ff0b3e1bf4490865d0c0e004c391802906e2228c0e982eb1356115c47086bb00721e3c3818591053a1bfc31c8a9b092a0b441f280f1007a267c0fc81b503ed1bfe3e4803309fe167c009878f03a6164438180290c76242c1df873109491bf601984ff0b3e005458d865b134e13ce0098463118a1a0a22bc013006613fc2cf801516361c8c01484f30cfe0c3422b86ff0cba060c37e81d10b1d1bf637e86a906e6074c20546ff802a2c6c00984f30cfe115c391802908c6231430286070d520dc4341c3110f0d19fe54b803309fe004c2e0872689e7115c00a8b1b006613fc2cf80130e4600a41b189711296074c1b7837108161aa222bc0151636004c39180290cbe198448b860709e5102e490860508b6164a188c37b05c10b7e31c859f134e196c5d041cb91da01d201cc121002a2c6c009803908c627642a088dd0395005600982df0eee030c00980150f1e00dc3f28493152e1d0c31d42df8f9200cc27f8013002a1e3c01b87e509261c8c381802908c6231428b88b1122619042528157046a10cc45c840b0e4e1d1416f894b03a624741888b431612115c27b440b802600543c780370fca1f2448988b102ae145c32082350e061c8c24984a50866258c35f869d00520c3433f81330782242c31d40158026102c55b86ff0d0619e400a46ff80261bfc39e87868e8b004c393846312ba1d2454b473d806e1f9423188e90e922b9237fc0130e4e1f2401b87e5006613fc01c87030052118c17581d3123a0d9c1b288dd03961e643a2854111d20cd44ab4015802a00dc009803908c623740e5890d0f321d142a08a770e791a0e01984ff0cfe074c2cf858f0bce0e04336440b802600cc27f84630cee1dfc00a81210bd2) (ReplayFast.packedGroup 6 0x26c04e86230b8a1faa008c03305c606fc3e783570022243a0dfc1bf026a1f2c17982e90f8e1f4c12189fd098e13543ed80fb15f60e8c3e441bf85c606fc3e982e90f9e0d5c15b813503861f2a0dfc2e3037e1f1c17987cf06ae0ed434c83bc832b065439c41bf848600cc3f78099037e29a427081430fb506fe09a87cb037e1fdc1718a51026a1f2c07d8a9111862c1c3f141bf870e2744336809308ea2a9c595403380661f3c17987c705d21f4c11987f30cf606fc121c54113a21fdc2a2877b0fc508ce01987cf05d21f4c17987c705c608cc4bf87df0042147c4ae87d6846700cc3e782f30f8e0ba43e981bf93fa015609a87cb09aa01542d987da80ab04d43e584d506021f6a019c1350f96044c0198659052a01540df87f280ab19e41ab88bd00a906fe2888aee806704d43e582e300661f1c17687d3037e1fcc0898aef0a3e227c3ef41bf851a10941ab867b07a60ef41c28b1c80671fdc09a87cb051a0b8c01987d304b61fcc0a783570f0e19ec1e981bf0ea222ec12184890465096e09a87cb01ee1f6c08982b08067096c09a87cb01ee1f6c08982e305820c5c1a980330fe60ac617282b080670a3433d83d3077a0e6c0d381a5091e00cc3a88b1e862f096c16081350f9603dc3ed8113051a0b8c17282b10fe60d5c33d85dd076a0ef4543839b034a110458f803285cb16743f342b18132027448c85770792147c3b387de84b704d436c87ca846718cc31b85e700be271c3f141958bd61faa0bdc5990fcd04d609a82f50f8e0bac3e982f10f9e0b8c0f48016826b04d40378071009e01cc026805114da05ec2fd87ea82e705cc3e7417b826a01bc038804f00e601340288a6d0b3e197c1b1809b012e07e40e987d3039205ec3ef8b2b0f8e134c0378071009e01cc026805114da026c04b859f03f2074c3e981c9013206520bdc06f00e2013c039804d00a229b404d80970b3e04d40fc81d30fa619742a0865f06c6072404c8a6b0f8e05ec0cac11501d60b820bdc06f00e2013c039804d00a229b42cf81350cba1504263899c829f0d5c5ac41358fee04d43f7814f0fe619d40bd82e305e20bd43e787c712220d5c326865082f7053c3f981350fde1fdc3bf87df052a1434265806f00e2013c039804d00a229b42cf809b012e026404e81f90ade074c2a089d10fa5053e3fb817b0f9e065417582f5029d06560bd87cf0fee01bc038804f00e601340288a6d0b3e026c04b81f90392074c4df87d282f704d43f787f700de01c40278073009a0144536859f0136025c178801d02f607e43eb87d303920e441708679032a2b6209ac2330fe604d43f542338fee01bc038804f00e601340288a6d0b3e026c04e867704661f3c310817b0bce25ac3e942338f22044c2858aee845315145204225819613444a0417b80de01c40278073009a0144536809b012e0b942264173829a1f5a0acc7e30a8a1fda0a7c7d30faa1f1a09ac09b013a16942e286228227132c26a84d90fbe1f6c55287c681a31ca413d40b594a615c2031c11302e6045a00ec2a300c601d430f81e9016a00740a68333052623a455e8645046610d434786c5026a034400481ad0f7d04d605a8317035a034605a8abd04660ccc3228435029a00743b1869c816b0a4c31d829306660ac43228159157a236c0a684a3015e03441148ad7063a05ec27781350d861acc05a40d1815e128c0ac843500361a3c35a80b585e60342055c14d06660a4c55e8645142a025421a814f093e02ac28d80b511b60ac400d868f0d421ad437486ac816b02ac1998a15012a191455e8435029a146c00e86a10dd2089427787e88157018c1518aa101560ccc3228095142a02d20a7c31900c602541998a150c8a02ac12d88770b8202d605a814f170608940d687630dc902d600e8abd0666191421a8095142a0534149868f0d421b1436b86e90c7606ec11280b50da9096e055801d157a0ccc3228435012a28540a682930146156435086bf0dc21b5c112825b055a0bc40dd80090dab06b45f0425b86661914149825a81570ccc3228abd086a025450a814d0526236c15882f30036056434786a10d6a1ba412d80aa86330ccc3228abd086a025450a814d0526244c28d87710f561a3c350869d0d6a1ba418c88db05621ab617980aa86330ccc3228293130218ea112c33305260c645c1825504490de62d78a54832716bc14682fd0419018e01b814d066618f41498abd0c8a170c21a850b0802256455a87751476260c2e281930b9a21f435986d512c61f9446b82ad10f218ec05f849f06f202bc1e483d90966034443084c70d5a003403181ba8fcb00dc15182f105d20bcc1ee8843100e16bc146838714aa0eac049860f0fc9260e01b8ab510f52606277898b035a2e0a4acc33311d225624b8c4851479256601b83330cf221f450a887a829b29d43ef807300e201bc028804d009e0ccc149830d156a1f8c55e86450b86142c02f814d096e12cc1e484c707b21f6c48c859d14d9053605f82b1036605342c443c3878618ea00bc7f1002e29424a5c84d05d6209a152c2a5046d11f623e85430ad924e6270805f081d242e44a8b75121524de26e8935810e12d2485c4ff0ebe24dc28589351216224a49bc89309fe1d7c1ec886b1217168c110890a926b0fd443549298d1e1a743628687078204ca490c15302ae045a48ec0d90969)) (q (ReplayFast.packedGroup 6 0x196008802b00c910960158011087d00e6008803887a700442ac43cd805627ea1dec011116d0eee0158782821f00ac008810e876b00444db41f7805607da1d6c01100562d0a1d1c02b002223ea1cdc01116010e160088afe86b700ac008894c863b00ac4c543198056255a18bc02b0a7107c600881f085df004436642e58056004426b42d380562a6a164c02b14f50ac600882ee855300ac5494295805600445214277805600444bb4263802200ac50440198056004400c4261805611fa12fc02b00220f3212dc02b11e5090e0158a98801f00ac007421780561d4a098c02b002204c2103c02b0d0d06fe01588b2836300ac00888a2833700ac00886a8832b004401588d4831700ac008869082f700ac008869e80ff00ac008807e82e70044347415d80221a8202dc01100b50566008869c829b004445c41358022258a092c01114b5045e008802b0b15031e00888aa81332f3c4444025954a0264063802500aa0cb41a081168233167c44241178802191443f887510b6040624980dd853218ea018c6790e8a00c2012c02509c20c1406b86190249017e008802b053222b44eb83690e7e097c22f8206804b031c06e810101ae0c145c581a507d200a4143802500be069c2708305091a045c2a084c1023224e421c84450a09045e15c8037065a0eb431b89b90b86179c32e844a8203138430c84c280bf069408b8101118600a4245805e82030d04080411786820fa40148101817209aa02fc4e1097e017c08c840c81bb03742708619098103764618541006e031c33e830501ba00dc5e8890a81bb0d045c640c7860a035c48740a184c2118a04ec02b04ba27d408040998132027428589a10bc9027604c884b0c8a0cb402a409986ae0c1404c8843121e24bc05f88410137124c4ca409986ae0c1448782b701ba014c0504055860a013e06b82b880630574014402f8b462622015c02b0f6500b617987a68057015402787c3018e00ac3c98031009604d43cb83090f3e0154017802d05920b443cd829901361e8a025c92300961bf2018c0310f2e0bac178879f0faa1e6a018c05500621e7c1748098806303ec04e89228057015402787c3018e045c017802d026a1e5c015879f029a00c437e89e715661e8a018c04f0f86015401780310ce2179c2ca414d805e00b41b182d2826b00bc018859f0b2100ae02787c3070e136402a80c7022e00ac01682fd051a0eec0cd8114822f040c17682f305ea1e7c3cd868d0f2d031e3dd85990361027654886fc81370d0456c8b8d0df90266038879a80e70f6448e407186060aa418185af03860a3410683530bb2162415d83d701ae0122037c4dd1209015602787c30362166433c87ba809f00bc018804e80a32b1c0e08200809f247c3db404d8b662952008c7eb00221fbc0378071009e01cc026805114da16644b380548067166446640118132027404d86790cf61fdc3f982170fbe00443ed84dd07b22b0c25a850b17aa23f42b94011826a1f2c02a81c900661f4c008807300e201bc028804d009e13544fe898f0fae1b643e78291059a29b432d859d0b1d026e09a87cb051a16bc04d87f3018e045c2e187a9042e1f7c09b87db09aa27f4321832d140a19043f182950a1605342a086350bce197c1b18bd70a05053609a87cb051a16bc247846909761f3c00e85ab0fad04de26e83d90f41045e09a87cb051a026c3f980c70b5e01541d58a5504c618dc58c8aa7022e230c0c58b170fc5045e1ff893d06a62c0c0b940c7826a1f2c2d780550066176413181e6813704d43e580978b5e175c4a180970882193a04bc7250ca1015602a87db09aa025c04e809b07be0b941fd409b80aa1f6c26a89fd0a82027404c85770a1601cc038806f00a201340278a6d0b3a24641e4809b0fbe14343f1850317da131204dc011012e026425e84df096e29fc3e340558fce026c04c809d00aa1f5c06387ef0b3218842f385f10fee0a541c0866d0ce619dc2a087f30a2215ca063c011026a1f2c04b8099013a044c3e380c70fe619ec3bf87df09b2045c2bb80cb0a1624443e740c7826a1f2c08987c70022025c04c80c701d6053408a40c7813202740a685750aee150428f80c70fbd044e146813680ab04d43e580550fe605643f785b3026a1f2c146801d0e221f3a02ac11300aa1c941ad817a822719ec33b87ef02261fda0bdc1350f9605643f785b3051a1d443b941598b321ce42f487ea80ab04d43e5809b013a05643fb86770ca2170c02a86770b660a3445e892500260ee20acc0330fa60da436d87ef0efe1f7c01987d302261fbc14c863b0926132c57787e30a3e1c1c3f9414d826a1f2c14684d509b21f6c3e3813786122aa2089c09b013a044a02ec05d0ca1044e2f885990c4101563f785990c4500ce0ac81350f960bf401987cf0022025c04c80550fe605343eb8689004204da02ac05502261fba09bc0eb026d056609a87cb09aa132c3ed87df0b0a053e07d8afb11ba29ac23888ba8227026404e817b0aea1fdc2a089d080ab026404e867b02261f1c12180550ae9044e01987cf0022025c04c809d09b2045c2ba80cb0a821f7c4e8857d02b100ce09a87cb0066070c17c8277029e0cb43ef897b0fe500ce08981350f96004404b80990f8e29fc20f401180661fbc0df87f3002219dc3fb817b82f60652119c1c3029d06fe01987ef02f6) (ReplayFast.packedGroup 6 0x21e403889eb103900c633c803114ce1bf2018c67912a200c2046c3d301071a4443e808d01060d5c14384a28107020c25182c105461dd443f80210b8a0d3432088810a16100437e8b31142a12f4262880709ba03ac4cb886103be00bc4c388530bda17bc116829905de0b941678183032902361c5887d0946023450188530db220745ae8878811b0234440838904cd0e2e43e84a310fe2854196828790f22d74189881c8107128c151838b1102020c43f828710fa1a1c1a6ca0308590a1e1c5888107be0f4c143408381060d8c1c585951101020e1c58881069a0f7c25182a30106110c33d8687050f263443c408385060a1c050887d1406020a221c357011a2f24329438b869a02341c4838b04cf19dc34782670cd90e2e1a6838907be128c1c588790d2227142c8858d10fa074c2f382870cf2207402683030e3a110c0b3438b869a02441f5434d87be21e4348834d138a21f21a6c8790d220f7c4c68881069a19e41c5468f86ae1e4433b8bc888af0bdc22b88ed076603fc0d444a390f2210c34781c90d2222d443e82f70d2a26142c788810bce19e425187230df91a5607d84570e920d8c46f88808d2321e41e9859910f90f4e43c859f07a51a3e42189bf11021a341b1887b0b2b237c43c42979086199c1b1868d10621a3c403866706c61a3441882f31332152c2fb877503d20bf44dd8853052e1cac0ca86eb0b2a187431085c904b51a3e4cc854b0bee199c40e8007087e2cdc43c468d85ee0b6203dc07b061a21ec1498775143a22041c389d110f22cac2a089c50bd2201c14b863b09b2067c1e383e702860f943878717029a08444b74689892a081a2eec5b10bb91a1e43e859910f11a0e38083768ceb0a4455646738b3e2cdc0bc89eb11be27640c1843e86ff29cc164437d86fa0dfa338c22d120510b630a877510f61adc2e28a15129e2c5430d815b045a10b41da43f981ce2c821e9c07110390be626c89210ddd03861b182da809f1cac0ca83d280430be440e82f5100e0084027832d06a625ec43680e107b60fe2027c02105f2207417a880705c6013a17cc02105c6070c17c884305da193440342f98042070c338863d0802257c17c4671804219c442182ed09d6201a338c89f004118fe3538c20804320c4179880705d2210c17180210c730074429452782ae0ed2032c42f0299018e00e88530146127c15386390a4e019434a80630ac3008c403406381460a9c18a801d10a6127c13b8063103a010c2b086fe8c73007442980a3093e1dd432084a709561254219802302b2201c384806307a11566421801d10a6127c2ac863f0046234459182ae8ab3127c588425f90f20a44265877711020a4455688a90146127c3ba855903ae18e40d88065117e097a31cc7e1110115663ba888105222ab445480a30f9a1f8424f8195036205ec09a80650d7a190445f843313c603c2228c889006e21e2227c7d90c5a10fa1b9c373087e1c0422886cf0fe902763ec809c85bb137422742a18c760a8416e444f907e211c2ac8849006e210c514884b0cee21142f4802f0b86113a2acc4df107e2114263877f109619e401b88430a22211c50286450b8615641bc860f069a0e2a2acc59d0ffe1d9440a8947007a2cdc23d89210a332ce42e044e3845e053222cc51113790fc6502884a848727d42b686410c8a090c217839a8797138c0394001801600042ac406580ca146428b8771029901963ba886d0a4e0532031c77510da032c1798639092a125c1e58a33055e0ce4031887d0ce20f3c1f880650b5e20721f8c1b30eea0f241e7858902b2016c2e182070e3221ec0d685bb0b7e1164033406390da032c1798639055e0f2c19c8a33092e12543ba84cf0b46047c338814d02b2081c0d588790b22163c1f88063089519c643680cb099e18f420084aa83c30bd40f0464d81ae0aea31bc29112e518d613d863380fe1bc2314ca05110d0ede1d98629076d183640f89d9104117760e08ac68187148c06145d9906a032c40545598ab20f42238c33704c50b7631d85b90b760a7c20b8415042211fa0cbc47105ba065c495441f883e28ba2e0c195091d0e2e337866b0c1a004a049c38b012516ae43588891022209c42681d3133d16565be80d0852f201c42982f312d906361848296830b05743784129830a0634094458b87d200a20e3c795038d16160cd84f103b515f63928b4c8aeb283c0d8457391c2066a2b7c47115d9156602d870a8a7303f451744ef89de106a28dc24d077901462d880508a0b16c436f8051826e014c02844fd81ea28ba277c717036113ae070830703860aea0ffc3d9089211040ff8ac6858f038417d84df058d11ae2358b5a89af16d42c4444f889e194429b8724810720c45258852800b166400285f101061972002c9990b32135c36d818303161c640d885f10f5a16ec321864102b6089c21384eb029a001420c44d78be21874126898489a3024417e88bb12750e3e1c78028898706e419c8756871f0e3c11d44bf906a0ba442344a38cf20e1c338448f8b9a172c09a448b89fa13e418e851302b1122629b82010e4a296223fc1bf026911a60ca81348023004439d446380222752015c02b002224a2226c02b0022233a225c02b0022241a15fc02b00220afa0b0c0110056058221fc02b00221b9a067c02b0022033a147c02b051d10d601580110d05))) (q (q (ReplayFast.packedGroup 6 0x237c2a0836307a60c941e68b02883f0e9c20f444781ce105a221c3d9126d10d62e485c7026910c62a28242885b0bdc4a4846b07b610ae04384b6882310441344423879a02e43d8441f871601b220bc32904d608e220ac4c714d1104e1d1865e88030e0c015802883231944327838b0e49032629080c8829306440a443ff84d22ef401043fd8d021a6c60483d282df05bc41185a910cd07561f2870f0e26085c0ea818a852f1354242814309d215da0f2c5fd11c904b62d88588815b00c401b8837015a20e40f28b9a815b00dc031818707fe142c41789d10926132c2a084a50862129c4de883507fa13d427b80ad082e04b414b874f053e20aa1ffc3ff0cee018c1fe805d95aa0d1c02e43fd87fa00da1ffc03707022b541fec18711a620ba13fc2a305e62d5400e880e84f31874217862082c309e40b040d181a209fa0ffc5b103fd00162e2800484f719dc13d43eb89ce14f21f3c4e70abd0f8e273853a8293139c0a440218a0e00821e9c503004102e605c8020827704ec01043cd8a5a00821d4c53100410e9e29a8020827b04f401043918a5e00821c5c53300410e0e2aa802080571544010401b803600aa0b0c5a702c10d661748674869b0cd423841ff83fe2b0a195c4d30a510c86215848683c316a40f042fb80d615f200bc2fb002d0c062d9830085b316c41d34297803e0f32025c679009509ee1ab878e84e716c4557426d8a6e249a013c9bd02861494291809504ba009c00c42698a0200820d1c48503461b243658697007e11ec1fe8261086217d427142658a12008211ec4c508ca0ffc1f5423b81f62c9210acab1112108464258c250c81035630c80d483df0b6417b82fd00e9072e5488383039507962888838819f129400f80ce81230e4407e82e10122287c13481e503b703f437f4091872203f4170809104d20c8411d409181fa1bfc01880fd07220cac170841303b602440f241db87220b6c1d48af881ab035405e41cf8c1606be0c5874082fb183c01440df912a037c3bf889281bf204426f88950f12008c4268c1110760a441a380df00de0c6c500886b0a1600842d189bd0a86151c53288890442022c063858e81bf037c0298657095e24720bbc549086900de01b802082c7122c28784f8825f186459e40f5882e105423f40d783b606bc006896e816727d41f38134810719a4545407b810e160c607406581ae03d417d841e801f02cc00786aa8043008443c4051822e1972026c151055900e64ef89608043013401083630702220446f887a8043008443f803910da0134186808310621dd4028887d0b3221ec2f4858f00ca22044cc874b0fc2152c12c843f05220e1431d4065868e19dc3368ad90dfa09b432981cf04c90146010887f0072013433d834704ca058c4984039804221fc026877f10fa014444085f10b3221ec01c8843004622d40e482968073020c418802110fe01343bf887d00a221ec44085f10b320c343ba829105d229e432e86db103a152c2a4836f0a0a01fc46388610f7a1b5c12885c9037600e2028c3470cee0e044988651047a0802026c051004221fc02680630a160194430887b10da167432c84cb006221f424285e9138a22d44d2859b0aee0f8c12681770a9e05ec3974065809a0144429887b10da0194010887f00c619dc041883105261dd431d8495006221f42f488b5039204bc40e82f115062d7424089f710860eec03d8169826a171c154412f938a0f7c2f4802110fe020c41882930eea07a40978651088e170c0a587ad0c3616ec30e8423042a08441de412f8b62020c418832d0e4a2b3c1eb844102fa201a032c02110fe19dc2cb85990b3e21f440e85d7051a26444778724809b0144010887f010620c44298293110201d403288610b6221ec097859910fa19ec2eb828d0e7a013430988ef04e61c9403681690ca904be2fd863b0b1a27643038a1d0fc215cc097406581060194429419d845e09ea028c853004221fc041818700a22184032c06510f5061e33b848900c501962ce888100ea229c2fd8985131a237c3038a1d03d20a544568585035e0f84390405190a6008443f808300a21b7a031c67716590146100805106b2178c0f74021810620c431c80631102008443680650fc20c3436f88610b3a061c2a5819d10f6237c4c2825f84b210fa0cec0631102061c2a587e1010620c451d8775067a06c443d80c305aa05320c3c0631102276443d406580c6220428580650a92152c04188310eea28ec320818710860cf40ca848f10f5061e010886d00c6220428580650c8a0cb42a0819d10fa0c341bd8a6b10f619cc40e8c210dfe061c3b7406580c62204010886d061a020c41880651086198412f828784ba113a12fc4d90ac101964408a310eea019426a84d910c20f2c403406593ea190432287e104ba15b419c80650361018e0ce82868043020c41880210a3e132c0ce887d0c82191419c803104be0d340318842869b008426580831062097c2ac41d186721744323410f8be6043a0cec19d03d2020c41885990eea21ec45a85e901862c5404a8a3b0a35067604188310b320c343ba881d069a07340e8887b0bd2030c2e282470b7628ec0ae819c869b166445a887a867b0dbc49642cf846a1bcc39a833d00ae174a143c03110f9020e041887a84cf1734484408d8b9a1aba041c08300622204251808d0106) (ReplayFast.packedGroup 6 0xa86265884084e30cb413540158a3a0052137ca27138d09b6265887084bf03f405c825f091210041c68b2884bf0744325838e84230e142bc41ff8a96152432f811d058a0964149843e83fb23ac3b041d192620d441d38052835f21540038832834b21cc41b8acf1019060e0c1825e834706bc304419d827a2c12026c29306620132088c6e10269030606080ed022106662898a84831f063c259402180421a041e9418f87fe0ff4258418989da0a820bac467098105ae3bf85c31762271c1c886570f160cb4392885707b61f420b3c5470361023e047856e82930f4c09e80528127069404940e982da138402280e903f90516290851d067e05cc37b41278a3a128425540f9918e163c2c681d90849036646384250b25003604f865d062e197a000c00105d202b441d800d153e226c0b38832801b0004174883301b20cb407c8147135e0b8c14681450b2e16745038045001a09cc09382e70c62069c246806c828b000417480ad107620cc31281668227098433440d9828a26bc00082e9015a20ec06c85af153d03660a2800105d202b45bf8147022603e44d780d9028a179c00082e9051a18bc33d88390c8a142c18d41458226000417480ad107603e4456882b028a20e41a38657138e0e420a2c00105d202b441d87610c86191432f865d146214941b78549032a123c25f411380020ba40a480ad16fe05ac00082e9028a20e4056883b02920f14456882b01f2271c0be8113027a0e9c1e98541133212fa089c06d00020ba44d780ad107622b4415834705c6044a0b5c00105d202b441d89c7028e03e400082e9028a20e4056883b115a20ac0d3816b02ea01b40bec38b0f1505d61a380f9028e26bc13981c1073d05ae0a4800105d202b441d859710662a7c0b3c65f0586163a0aac485033a166a0a4c9b1135e000417480f905c605244bd883882930a34056883b0cf619940c88605105505164bd89b0828319740a2856c82530dbc1b880188237280c41541138cbe0d8c5da40f980020ba4056862501f226bc08d8a070b62044a08dc00105d202b441d82e3028e0d8c1b4882b02361ea40d38345076d046e2e1802f0789044e00082e9135e02b441d83691056051c1718129078a044c0d281a7023620ca094c045051a1ea409381a7068a0b9a07cc00105d203e2089c61903f903e6056865f1075024e07c81fc804f01142d887ec800326bc0a3802710920a342d78001109a00dc33c80930226170c2eb83f0822719e41468a55075605f2000c845000217ec25f40018cbe21140008a0709aa044c425882905e6167400e8a3b0cba060c5058372822726bc01388490b5e0a3444b85d70c5e06442f389c6804f009c0898b6d0cce12fa089c001140e20a424284d505e61d9401b81131096144422c8a3b012a28142bb85470b9e118a089c0370002281c414848509aa168c179876500c6061c33b850b136226f42bb84cd092615042a386030cd6118c2f3822e804f009c0008a070b4620a41798765135e07a426a8485022626f40a1815502ea068c422411386c6150406889e51099009e0008a070b4620a41798765135e07a44258485003a28ec04a8027030603444268375006e1bec50285cf0299009e26a876508b2009c39b40d18a96152432d8621045e1ca431980d080371514288809c80032114089801b078a00045b685f1138e051c4d7804505c61384094811b02d60632094c0f9034a06240948383033104762f885990b1a18ec4d58495092e116c2a581d48227006c1e2814700022db408981a5034e21142f8811b8b32051c27089af008a0b8c2d882d912a627341ef8029050611841054113828e26bc00d83c500022db402282e30b620b9c42281270b3217c413a862108ee1384202840d01f2162a00dc147135e0f2c41482e30036175c2e1821080370f2c139800d0b66044c14683790c6219ec246884b0bca01b413781a707660d140a0400d822616cc1468271024d00060a389af05c6000414685b3022619e40498925154e26e44958a550bae059a000c8290002132c0ff88408003051c01b811b1096063c0d383c5135e0fb43b2882904e607fc03689b10842124c28881d10146129402d80010e1600741e884a7001a006a08dc147031e26bc05ec677034e00dc02282730b62018c16c805300da110420784090ed6047408d8733029202f20c7c03705ba02fc0c7809b1361063e17889af05c6063c136828307121c941d942f185ba20a40ff80371096144405f89b109261d5216ec9af05c62c32110c2a305e20f72055c88b0156215a0ffc3d905ba24745e9412b8a0a01bc04384dd178a0f7c5ea84c10a82290421a84510256083c01b80131106122c442401389ba01bc5ea84c10dfa2f141f483d9123a004c0ff8b2717a5083e110889283ff137403785b117aa13045e283e90a0a0f6448e83f5017e04dc01b80130dfa0fac3e08283089207fc2c4820f0765114628285b100de021c26e83d9123a2f141ef83f507d22f542608541148204dc2288885106e203444982f3006e004c37e83eb164e1f04141844903fe21242c484f30765114621a8b3f08a2220c245c5c50c5110d644384a9167e22420dfc1bf0869122605c83d2890f0dbc0ca447f92d22cec53543ef81720c921c7c0b904d60e3c20083ef04ca0fa43454351926219441c58350838f0df40e344718cba)) (q (ReplayFast.packedGroup 6 0x1aec029882301e207cc3e640538f0209cc31d888503020e145a9403b909228c4081878b0076014c316814b04c215c42a0819c807720dc42482910f02000431e830d068e1e2c02981a7027a05c405f8b6f071e0aba017c02f00ea0c2c08d802f00ea08a402b81450a16107c01d82a10996097201dc223000207f40a4824f019a00ec0b4c5a50b32207a066c82910262d74419403b8fb217dc333810302d222fc01d80cd089e2cdc42240cd8bee027c14e825b019a180c53982d282d3199c4cc88151036034404f825b0c06207c1c288b4829320842d28bb112c905161a3811b005e01d4000822900ae18f43c580530292052c0d3813d0efa211c41a882110e209b40b88291017e0ab41578a730372051419f88bf094e1a2437a403b942615dc2278261052208fa017c11b0452015c0178273083e00ec5e8854109c20f4c13486a5086e063416c8026807708a402b802f04e6107c02285b1061200041a381d10f16014c0d3813d05ce05c405f8149108e20d448081b3041a0e94193402f83d200bc5e88181043a0f043a5402f8002046c60d81fd00ae0c24114834703a2041c017850b083e19240e0828905f62d14101803b02d620d445f816882d7199c1b183ee82d306045d8884710ca29244418291137a18841fd88c70a962884212402f8236041c1a3830d0002306c0fe81e90452015c31e878b0b86014c0a4814b034e04f4423883510ca29240b882910b4600bc31180bf055a17e411683bd028a0f3c255414983a226642a0814882c3216402f8848823708a402b80c98722137c3ce40bb85fe13f202bc0570236032402b82290176057e12f8bf08177032405d88730452203441b82f30f02015c17e815f11162ec40d289a90cbe1974118854904be21644b6830f0852098a064c0570192046e11980db85ee14e2064c0c900ae036c03a811b02c20fb412f8bef105617ac0b441618236032424880db06b62de403a805702de05ac5f78b9f1056200440b884f0bd626642fb8225090a152c0d081610c4105ae1a3874f07ea04f43ca8053073e15ec26b411b81b6046c1d88bee823703241a389c7076e288a06dc0c900ae0b040f48bb10452046c1f680db02d61d8444d882f106620ac4d5811d0a96152414f858f0e5616120b5c169052605ac0d682f3159e1d2c1978331061e0fdc2fb8263023a10a444141ad8eb20474404416b852621bc44c874b0c7626ac1b6836b0a9205ec2c7849d0b0905a63b4885110aa16640ff858e823708a402b8bb103d203240c0838b0e961e34085c0d1090a0a2c3b6882d109e218c149811c81b70bf41a3837b0e9e0fd435384d1176a087a064c0e3017708a45d8810b00cf0e441e98257096e15fc2064057817621244068383019221cc02b883700ce036c1ba406786ae0edc1bc4057911628c4439878118260a141ac83730462032c53e863d028a255445f862d095612540ca819b03161bcc39a82070e320cfc0d6806700ae17542df40c981760dd4114839108aa067205dc11b128e05ac2488b79017608a406d8bd105e217dc2a58bb106161d2c3958317052a22b40ca85a50ffe21144238481048e0b4c064816881b70d5c0da838d07420c94073813d0502014c20f878a817705ac248811b00ea036c2a4854b0a82079c5d8830b03a20674285864904ca0fb412780bb024b0eac41440bb8922251c5bc88bf017609244228815092a1664092858e81770d2c065828506a212ac0d980ba8697202c1a5880886a3032c4aa84ab024e12541e8809f0ae9093e12e884081b7266406d887083cf05ac24883fc82d7038c08d8947176208a41c886df02de05ac4cc8541033a291c0038350823723d408d41498c92052208dcbb1075e124411484050a82079c08d824f0b322114456885483cf06740f381c1083d093e1d78491080a150400082291762093c0d981c1083e067456a82f113521ffc4568800849f0ebc24884050a82000411481fd176207a40f38ad505e21d2c0688483090a158c10e85b1049e16241e4811d11c612aa206c2690cae10e4392424f8b86014c30e814b049e22941de421d90c620fc540884e83cf0d1c0e882650b620674324841f051208740f383ef040b0e84102419d868e06741e9426589ca09921d7cbb1000207a428287a5030207f43a5816b133217dc2a580d1090a15a4431882d107e200c06089c5052228ac0ea416b906a05ac1d7440597a21ed406d810687fb15144e387b501b6288a1fac37b15b50fc64e38401180613121eec52b0cb90ece07d870301262a442c541ff8be207fc32e438b85fa0d1c1bd874f0d4e04f41d98bb500da09d41c5897d0c390f162a5843e8783121406843ab8756204a1dbc4930a1a239a1d5ca9f14f220ca06dc1fd000218f44cc8847101620d41488663159e26a406d8231028a0a3a1d3c87310822144540886e871f08c40a2438d86ae1b74223890e84cb12f4260868b132e09921c1c4d910190de62a28bd086eb212442c837386d21d2a1adc55707b90d4650188288237046c41b43459092222c44283991045046e41a811b10510c5e4108a0310290bc643887310ccd0ba614888d285bb085c14e42c5853a0b0e2a382190ae10a7635c81b101e218da01cc0391081059e2a1816684bb21bc40d829d14f10056286854509261f641ad8015094a13d412e854d078213ba0e7c45f039d) (ReplayFast.packedGroup 6 0x170210bc3db160604f405c832500da0e8420142058f4a0f6c030828d0b5e08143d480b7027b04f410b420596060a342d78b19016e02e4194826b064a2d14102821e842f0ea4010412f89be04ba0e0c20300c204dc2d7813f0f4a23ac10c8889111e21ac4268a3b0b3a0a445a381e50186176c0d981c10eae085c19c8511058611a210cc1370b5e04fc3d2820300c20a342ed81b3038202dc10bc0b9042e0ea41e6806c842f12dc24480bf080209c415942158bf611c209fc4df123904de1018061011f0f2c26e86df026e01bc3d487c5178a1774260808f00da0df41e6813f07cd018600e89c90ed2215442e883d10ae018432e87e1145a030c2a581f5041b0b5409a420383b6080a104c4b50f421f1447b4203803a0bf442a885d10ae237c070c0fd01c1060e46f89d903062612100c37b064507fe1bd802316420c8c35380a1077107d61d186170329045e51881170cba197c2a48486800f001c1f541f3800e09fa0f3c007042907460038acc837f001c31441b9800e242a0dac00706bd06b600384a88357001c3cc41a7800e14520d2c00709fd0676003875e832f001c2f24191800e13220c7c007087506360038406830f001c1b0417d800e2d5a0bcc007151905d60038b8082e3001c5f4416f800e2ee20b5c0070f09058e003888c82c3001c33e415f800e212a0a4c00710710516003880e8283001c43a4131800e2242093c007110d046e00388948217001c43440f5800e14fa078c007104903a6003885a816f151405b40e389aa010206bc007110e05e40cd84f103161c644468a8d1422035c4c240df91121d34426846f0522074c46089a702fe0aac0fa87dd0bfa07da066c17f06ed003600686208193173c4e940c586d20e7433040bd803a216205bca050a22170c0a040a78136032c22640978c7e2c8203bc1fd0899018e00e8850805f21dc420839910dd001e017875b000d00ce24880251835001e019877f000d014e1d688c0800f00cc33d85d713fe014c03180330062001c01940678a92180432e4063815a25d201cc4990936085c09880f502ce058a003c67b0bae27fc01c8053000e1c9c03b4007800e01844e3405d898e124420a889d01f60bfc0cb8aba80a700bc33d8096807319ec0c885df0ea2107c4a2402f806600bc3c8827b006e00e41f1805311b1015e0f6824e80a716045ca4039806600bc46c879104020914120827b06ae19dc01c8175095a2dea01cc6fd0aba0e245e44033805e19dc01989d10ab6157407e8396806700bc0198063030e00dc01c88d3049d00e633b8ad507020172019c02f0066061c056803700a600e442482e910e5014e0318187098e124460d8309017a03a41ca4039805e19dc0198187015a00dc0298acb0cde2b641b18ad50c76124c01c4053805e19dc01980630dfa0e2402e85410002142c0c3803711f218ec249849b09322104438886f113226f416189c508fa0752019c9d10cee0e1c3368475016e184411d8283166a2efc42f402f8066014c06d802f17ea014e47a803380a600cc0178b731126209c3a7837b0b4a223c44488b503922fb41704053806600bc41d889311121664029805716ca019c1d9802f0066014c41d88931112166402b8b6510ee097c393885d0f12204417980cb13522b3c447820f13ee18ec0938231116a04d40d582c880cf21dc44481e911261e244358485111e083c12f822f0c4222d4128885d049a03141de81ab0e3d015e17e839104be0d740c7885d00ce12e40e5840080a700bc41d803300a621ac0958877092614344aa83b31021014e0178893006622242cc84d500a62044011872700ae01de469887680af25a4313888e80a7224c242888903d21e240cc888f041e22d4117862104a2146a019c02f11262134447805700a600cc017888f109a20ec449878903d20c24053887716ca22241078599168e22d446381c9018a21ac13985b1008a107c104820b036609d43ab80770c390316242859b04a2055411786eb077a0b2430140a780660324029c033020600bc41d884d0002224c31e80a700a6037c5b940a785221e2443b8b650926026c28680c514ca0a6c10b847d0589014e017888f10762134148800111261e24095886b0b462224107863b168e27144638297093608642124033805e223c426889300ae00bc41d881109b22134449878903d200cc43b8c1301960a141188889041e1664463812703761b4436b82c90c060572019c1e900a600bc41d8811111e000442688930f120e44095886b0b461214444820f168e00cc2cd822f04a2170c1de878b12da2172029c02f1022223c426889300a6015e4138b5d1111014e017883b14fa21dc4268291111e299426c88930f1204ac43585a3090a0664444820f0c7600cc463849b037d00ee0758972805f015c017806500ae00bc012803b02de0d1402980a701c60d5c2da8bb1043a26242e18657073e071420f40a7860a0d242f0817c80a70c141ab83791366105c053890e807723d4017c057045200bc01d815f0766222c5d8865f06c608ec07d888503020fc201dc02f0076015c5d883dc807700bc1608229007601d412f816f109e205c2428a1310ae266433385f7078900ee08d802f045207a45d8825f0cba197c0c0810a805f046c114805702060004017883710e62124265829114620d640b0803b0a16107c45f862d0336)))) (q (q (q (ReplayFast.packedGroup 6 0x1912022c103013a07c4285833914360c6a014c0a3147607f408180090b620114270812b0126041c28f86450fb20ce4057811f0032118c1258577005211dc46440af8a3e191419c862d0fb2256c51d81fd00122214424800f067a044c00840a383d2002426584d5020e04ac0c0886310ce17c436d865d0ace034204bc009037203e404b816f024e1b6c098409795aa00240dc8001012e01f400e81fd10aa21642cc85f10db628b454480950251025e00484d5012e04ac00e884e812f00740914015802a01261c3862a802b00240dc8049002a20cc00488370ec2008c15f882a809307a401583b3021500ae0938009026216640dc81a7035603440f34015801206e401182c103d2002400a812701d204c436d859906d60db406b401583d200241d98181003a216442a884f0db60f044d54009802a00240258000802b002400a835b0b5e0a3401580af107605245b080b6805700241718001002a0d6c2d780af107620cc0158097009213940f18401097a2dac2604097801200041ad81db014603f404b8401098900ae004835b051a16bc00082e300560124416820b0b3a07244c28834815f0024000801506b6076c0f9800881470fa445d862a802b002400080fb0046028c04b8015107605244178975099616bc14680b7015d00560048001004603ec04b80a304420c040578c1b0c2a031c08d81270282271c2fd8014818f306c00480010582007409b885c815f0a342d780fb0802131431588bb08e6119431887a902760352051c00900020b8c1ae409780022a440e58221105501be0638590800f16b426e806f07b21b7c0b6840f091a001a046c03d03810026018800880c7018c417407d907a007441440518c8216e428584108017167c2ce881880130024005861500a2222443b811b0f12067441d88270b3e028c3208645046a0a9444780c30c762cdc247814d059209dc37687ae80a3002403a813f0016002403a802d0c2a256c03e80511066204c339883480a3132c499861514760144441881f029e008c247880901960dfc18a40518a3e1914152808d11a60142046ca3b0a3e19141968235099618b449982c104021e5404b84ab0046023204bc5c3079210cc2c480110b2e060a046c0cb0bb2022e33987fa80fb132c28f864512b608d431687d9126601d440b86851056167c3398a3b002210cc33484ab01960a9c3a68260805b21bc40d867310e100260058009111221dc08d8789033a20ec53a885d01460694322832d054a223c247863b0df21c5416488d3092a00b442681d7059a1f340bf837700fa17fc109896e80c7018c0a040098012002c08385af011605ac0a481270fc2058c4ec88df0a960d8c315815f05222ab4108863b0316261448f84950e2616741f2408b89960c341468615016e256c28f89330fb21914316832d046a00b40288835105220cc46f80c3067a08441da818b130a247c0ab87130b3a27e4255405192b6147c3228235099618b43ec893301460a940a780510bf6237c31d800f011610fc24a871504aa25ba028c4cb1266147c0088847086619a419e84ab01960982016c37b0046025a004c00b00121d844178149106620ac41a851f0996256c121808d0b96152430f826311bd00260f4802d003a049c0b181790282132c3f08a1d0c0e237c45680d700fe05ec0cd816f0b3a1b5c35e86970012042a016c85102e203a4091876910aa215c3ec800f00a21524045864511be060c3868195054a167412c8baf0c7500260f483ed00860a4c0f482c106020514567802d13520cbc07980090375022e51d80c30419003e51d81168017002c03a800f1076052441988131056167c0578565027a11b2007c00b093e1854045888902361e244138b730b3e02bc43584d51476223c0f28b37038e11bc42680df052229340db82190c760f8400741c78f12046c0118811007a04bc0e0c5110a322812045c00b00ea022c09fc12701e2167c3f0816313d6060a045c08f015e04f430a813f11d6053c3f0819314620cf40ca87350116281407287f9142210bc2e9408b829e1f840c9833d1462066c14880af093e18ec05c808b0d460f1c10a85a112f220820c9c8470ce620520a7ca3b1106211408bc2d50186045c09a413f985a135448a867310c504f616080230f4a04bc09bc5450a220a1c47f412f86f6108c07e848901720c443968400815f0f642d684dd00de2f141f481c70bb5023e42a88170ce6215a005c00b1066052441d828d0b5e02bc414808f105a167426a80b70fc20cf4518807f03161ba438c80f9061a20d42b28985131a030c1f0841912de16e42e68a3681f32e6441540c583ae086a047c8291076023c26e80c5105502be0a4876103b620ac30f87e1143a181c0d8883500c30234061814c80570f640a784dd00de08245e283e91175002e0308127023605ac015815f052204bc1b4816f06e20dbc047810b0b3a058c0bc8067138e163c31d80f900fe062c00580af0dd21c644b782ad044e28da097c8df02c500ae14685af05fa076c074812f07b218ac23f804906c622ec0c9820b11fe00ac2c382d7098a08f44f9412f8582049c0f4813f02c6287430388df01ae0d8c2ce820909ba042a030c1370406018414685af03820f6c09780490f4a23ac1028889111e21ac4268a3b0b3a0a445a381e5043204f43d482171631086650285110586) (ReplayFast.packedGroup 6 0xdc41b787e101a2066c2b486970086003c2c7400d800a052400081450012049c09881d1001a03c400e838705e602440748a4f006e29f40a082f30b3205ac4b68019004e120c287856d0a82228415485c702c5009e179896d052616640b582b102b2112c240831d0c75007600682c10012001409381310b3206e403a87e10306058a006c049001900660b580790a8e067c14781430a161b7c085400d800a00240938019035500160068005001200740568829075620ea00ec00d0002001400e8027006e01cc0008005001a009c01b8511003a051c2cc80c90c8219142e885c506760ccc01481fd08fa016c0ac814d0e32043c4238291118e2994161831d0082081a014c59909b200fa013c01d028e00240dc8075007601342cc85f113561b6c0fe82910a9615241b78a2d03620254544814c803b051c00488850f022124411880d0706167c14881d3174200742618a2d05a203bc01381b9006e281401480c3111500a6008815d168e1a0a013c1d305a203bc5d0859f08160dbc31d819503ee0b7c08480b2802706ec1298206801b009c006803700e6001401481fd004e003401b8511015a07a400081470b32032432086450ba2171419d833308fa053409a86ed021e1afc38a80c7008a041c00980af0b360554126858e808b009c0008005028e003401b85110b32190401480ad0c8a0cec2e880c903fa0534087815908fa0ccc56a8063107a299416188c70362081c07689728053009c00680a30089009e0068037015a00040028147001222143c08849012e0a440538a3b0052167400ac88b168e079410c400d83d200040028147001206e40068a9f113620cc4148b610ffa20dc32e86db06e20dbc2a481950d260f0406880430b1e15a4007c2cb0229003600481b903d2001400a830d03fa28ec00780950bee0034422809f1462009a006c5990be21b6c0498a8906de0032007c009000a07f4424800f1115005600481b903d207f403e801d10aa21642cc85f1067a28ec04a8a89001900160028015015901ce03981be802b00540488009006e144432085c50155005600480910179001600481b9002a20cc41b80051069005600a80a5000201d4004816103720b0402681af1012136409b81ff065a191428f812f10dd01362cc85f10db619742a585490099029603a80090372221441186731115024e2fb85990be226ac2a5804d941610fa00ac00903720054026801d03b62152026c6db00330d8c3154015801200740ed88588003006400a815f000203c400481270262008e5ae81628033040c0008015003202b401b85110046013432080738b8a220a026c001002a26bc0818019015a00dc28880230b321914199833b0c8217442e280c9007e07f423e805b02b2053438c810f108e0a444638a6505860c7416e8041883606c427d80b112e500fe32c84d5108e0a44478815d02b21c0434b80411042074c5d0827d019a0b42011c103003226bc00488851092208c2cf829103a62e8451682d101d605fc3c080370a22040c011844d10e6137c48684c107be150437e85930ae215b4125845304c1008e26384cb09aa21cc03988668033002403a81b9001204944d78023003200ee422881f0522027c51684c3146217dc013c6c714d900662cc85f10db619742a58a3b012a2a2401381fd14160062013c5490a9617c42b380a501a2269c21f4023935e002444287811092208c2cf829103a62e842618a2d06e20dbc205819b04c206c40fb8697029a07e40718082802b0d0c0118009037200045f8868515ce1b6a000c009002a00040138037015a00fc093815f052200ec02688d3020d0136098859909be04ac3ce810b0a1626f42a084bd07be064201dc037052203a401d88d3028100ee0048093052204c401b810309be04ac08581a7016e26f423e85770586150402684c10076098205bc4df0a161e72049c4cb09aa050403bc12b021500fe049830d004e02b401b8015000207a408180090a2201dc05181fd118a28140728645145211f42e7805b02e605640a681350e161c643628697007e031c05b8106818f124c04d82a5094a04cc1e1841a816f11f424f812b030225c4431810f015f20fc2c78291058607640ca40a3806e144400484cb020e04ac32085c5185901de01380370a22024c05680150002040c004878110920a4404b8077020e137c4628a0501ca1914161812b10ce028c12589730dfa2b8a051c5110632150c0b382610cd2053204bc4cb09aa00a2049c027002a040c031cad5015a00dc00080090a2201140fe8a05003a23140728bcd145220f4161847d0b9e299402d814d0e3206c414e841b12e6126c05884fa808b00dc28880ad0012132c26a899b0256018a014c88510ce004c4394027802a07a408180090372025c013816b0292049c098802b02be042c14883cb023a041a013c103002a025c1868009037207a40148761153e226c41988370cba028c36d8a8901a20f0423b8563105a009c320864502560f241cd8157095620ba006c14d077a0032014c103002a025c00481b9014607f40f48103001200a40c08093015e01140834093947602542fb8093108a027c5188261010629b2049c5f10db626ac54483c1025220fa022c001093e00240c08a3b03fa040c442886710921f841488a31067a066c0ca82610d2e1c2401f80450106006451e83390ac6)) (q (ReplayFast.packedGroup 6 0x4e00480610302001401b8013140a00ac27287a50a2223a40248235009e187c02c8a2908fa032400a805f00a629dc2428541097a0f7c1fd803d104100560008005006e23a419683128027127c01580610f4a00240c08b79000a00dc474832d00d2005403b8a050b9e28a428887a510ae2d2c410886514921ee430f8299007a003c161801307f501de0008087168100560048061000a00dc0c088e9065a01a401587a516f2221442c88671092187c14c801480d300040438a5c80c300ac0048005006e00ec2488a0516f200041f680370a2223a419682350626013c30f804900b20bbc2e7870d029a056438480690b320182034c84510de0a6424984a507860f42030c47d021e163c6178493094a27e42c6405990e60404424404980020bdc01ac035137d00ae000802b024e0024098859901d2040c002803700860504265850d013611f41a1815f004a0a6408582c3034e15dc007815104c100ae01581030012001401b80490086306c502834300b203242e8804f00bf144430f847d00a6077424284590aee151c231405390c620fc3b688190532053402940598f021134439404f8ed22164428811f00510126000800506860092015c001060e009e0e1864c8047000402c80248023079459b808c801300c4002c0090236049c0088131000a1b6c1b1816f02c201a2002c009002204c408d812700ea0012008c00901d20004093807101e2167c08d8a4502be046c093817902c6197c0118984801300240dc800100122174444861500e2209c013802b00222132015c0010012009c4448071104e1854015885c804f0024027885d009200044448071104e21340e982990c2a010c408804709b2001c5d0836506ce009c559404f809e00240dc404f8002002442e88890c2a01c4413804f109a017c008402790d62224413884d03a6167c3c488110b560784076803d045607dc06c845d08a60fea008c1d30532167c3c48b65033a2e84322864106ca0d9c19b8335004e0044217856d039e269a013c0610b22009c2c7405f800201c430a8889104e213414c8ba106ca0d9c44488270b3e21340e980430076204443587a50b56078401e822b08f607da027c001001201c4413861510ba2224022802b800221dc17b878916ca06743228641065a0cdc19a8a5d056e232c05f81b3095610cc1e1813500221d0c1dd40178002070c0964009802e002401581810076017c00088990066147c32287d9065a24cc3168313009e017608c88228057000400b80090c2a01c40058049004a00ec019805d16f20d3c0158a1d12b6147c322862d009a0484219808310160414255404d866a04d4008834d082500ae39f8aab0b3e2112005c00b10c616a440f40178056013400b816111fe0d8c1bc806980020bdc034846b00d61a3455d88ed01fe02040d481c30cfd005e026802b002d017643787311749005e00080170066006c001801c802f0004038826f12260cb452e80bf002e1244458404d800200ac004804d00ba00cc1d3807716f22ec40c682bf127d01de000802500c50176000805d00b22de43a58a4106c60dac34681c902ee2d42034c00105ee01a41aa816515e2034a02fc00105ee03843a5404d8056002430a8049009a1de44378099108a187c50e895b0a920a644568aad032a123c0d1404d800200ac0048049006601c402f8b790c0e187c026405f8012012408186070c3e28743f081b100be1d940308846809b28743f081b10d821b8c0308bfd009901962d683d7091a10241ef898d18561642010c0010f520d4c03680f5038a16245ed802080b30194000402b805601641bc807580020bdc29c8073913e000202cc001008601c402380070f4a2de400ec01900390126000807101b500ae021800900761e940158b791012218c0248885021a1cac2fb817705c90126004802b143a187c30a8045013221142a4829906d222b45568ad70346030c536402b8076010c24f80090f4a2de402d806f0056012415f805880df036c0004063980e1d2a02dc0010606070c04382ba80b30064303861f143a1f840d881950d821ac436986e3141e0184375804d007a16f405481cd00b6016419a8a3d0ad6191202dc019037a07ea026caab102a2b4414c8369131e0c7c56b80c480932064522883e808b000417b894908d60f3421640098012000442a859f0b32205c03888588013002400c88510ed22154091817112b6191411a803f10b2047c1da815702a608dc2bb84850239002642a803b109e002446f88568083074c2de4009808620043b48855007e216424289ab07820104509854b007a0be4004404380020c1426f8916808317c4042403f800201c4047403b88860002015c05f0ffd00a600c89130a4e22c2013c45d0759008e0e4836303dd0076288843080330a8c000401392e21c1438581950aa6016a007ca35159100364998770801317dc0d886c7029900160b786da800300240028127026200340af8001004603c2000c005029200340af82910012049c098800103a205142cc81e9001e00dc53e8a650282004c0d6822f090a01da009c03705e604c4093859902d6004c20e81990342151c2a18485018207540374013806e07a414882f30262049c2cc816b003206b4463801308f209e45108634802705740ac86d70025003e0048127026205241798599037206d40d5802b1356) (ReplayFast.packedGroup 5 0x2024045880a805b0014186802d10ed015600e8826805310cc014405382d20172000c07b0001006600c82ce809f2b4c000404d94ba0002025cb590001012604380008087077c000403f80320ed201cc281000100d600c839a80671b64000402f8dba0002015c2f70001009e4578000804b0af400040238572000200dc3410001005e15a8000801f206c2cf886e801b0004002834100a90026002830d10d62064431867310c90016000800d001200140078947137e0e1c015803705c6012c00b894908d601ac58788e9065a115a00bc001000a0b8c0068009001e00d44a3400f80120034002800f0686014a007c001000a00240218017001e009401984cf001a040c01b85170926033a004c00d000a006c0048023009a00e400080370e8e0c4a011c001000a0b8c01340098002006c2758071025600140268089005e0124006803700120bb43dc401b8002003400282e30e92005c0398b92802f00043ea800d800a0b8c00b800d0a72251a006c01b002e008c0028103007e16dc006805880672064175883e801f307440d400d8002014c4a58033009e0034007405990920bac411403f802e02ea00dc005002e010c01f800105c6251c4a4846b07b600ac01d87a500360f34215402f805e001200bc0230372001402c806105c6013400b805b00bd005e00081c306260d4c15d83d7002e170c21e8449140a0ffa030c00100b2008c0dc800505c6227c0e1808107e60b6a02cc00100b2008c07b81b909d6017c093816f0355017e031818680b30e4c000405381e20bac0af404d82be0bb40a2402b81e20bd40a24023800200ac0028023028a0bd40264023800200ac002802302be0bac026c07101e1008e000802b024e008c085859d02361fc40e4898502c5012640482ed108900fe41382f5102100e642082ed100900be40082ed1079006e00d801d05ea1d72015c005009200fc4a58039007e0124002894700860034015861f0206185450e804f0a9200bc320804d0b962eec423402f981a147c017881a809b19040268644809f02744eb8196809300fc00282e30a7100fe0388000807300040028039007e251c0128bac807f000401984c7007e1e945308767088a12ea01fc00109760f5449a40398072008c01d8490807300043d282c7183500ae01f885c802b173c2e5888a8027006432285270955003e395817680131d944238ba30bd228544a787ad066e0622002c009000a00ac00980e9028a074401b800f0282124c00a80dd02bd003e09381310b3200dc01d810b034e066400a815f0532003c14c8127026216640b581ad02c608bc463863b03ca00e200ac001024e26fc0e481ad031d))) (q (q (ReplayFast.packedGroup 4 0x6c0248022800f00440038005061a1e244448b75111e224c10786410c8622d42dd87ad010a056c51b842702210046003874b06c60014006801b0066013c01380a102c22eca004c005003600341fc804c800f00340028033000e185402c84d3001201bc5bc830d0a3e0104320864507da08d40088889104e223c42681d30186163c2c88035002617f41df81a1064215da008c3ed0a3e0014019806f09a6185418687d90c5a00444418845024207d401a871b034202d2008c51f0c5a1f642d6800d000a00cc24f806f008e1854186819300ca0cf401081950296123c00c4009801a2de4002830d0a2e124c489844d0c8207b419584330069001e002803300b200b4006805b16f2011c30a802b008a01540038009007a00345bc801d05f22224008888e808b00ec020c0050066002402c800d16f201044448827111e16ac426803d03a62cdc061826705f206142de4041801a2de400280330082207c4418845007a030c0338a3105f207d424781350c86099c3384041800a00cc18681930fc20cf4518819500fe062c37586e90e32011401e8040808b20843068c15130a26342a0805107c2173448d402b800a00cc02c800d008e006c022804b0056013402a8007036602fc0f5800880b70014019802d00b2136c01d800880b30034002830d1022) (ReplayFast.packedGroup 3 0x1400d8009004a02e420b4009800a006c00680e70012105c01740098002165c00280bf002e12ac1e485da800f000400280330076002a000c001024e00140038033002203c404881ad134e057a000c005000e00040048011006600dc006830d09222814288824f17e60054322805709260cac00f8034800300340028033000e0e040278091128e010c00d830d0002012401d8139096e009401c87a500da142c11c84210c82191457482350a822de44fa803e802300c4003c0070022046c002803302e900460048007000a00cc078812700ea057c0e9817c800f00440038013801a00140198009128d0046003800505c6)) (q (ReplayFast.packedGroup 1 0x160198004800700040028003024e167c01980f08007001c00080050066003c0298013001a0c34248851f00b2000c3228641046a002401481ec8013) (ReplayFast.packedGroup 0 0xa000c000803100a5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434713 : (runProg 6 (evenMask 217) (s2434713,get4 s2434713 0) p2434713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h48 h58 h59 h60 h61 h64 h96 h105 h107 h113 h114 h122 h125 h188
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u49 := (R u113 Z2488 113)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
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
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2434713 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4018,(R u1 Z5 1),(R u1 Z5 1)⟩,Z992,Z1833,Z2820⟩,⟨⟨(R u71 Z301 71),Z4139,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u96 Z1191 96),Z2023,Z3318⟩,⟨Z521,Z1409,(R (R Z2323 u105 105) u125 125),Z3611⟩,⟨(R u7 Z704 7),(R u96 Z1564 96),(R u114 (R u113 Z2574 113) 114),Z3931⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4043 u117 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R (R Z1056 u69 69) u81 81) u117 117),Z1905,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u71 (R u70 Z343 70) 71),(R u57 Z1235 57),Z2122,Z3378⟩,⟨Z574,Z1462,(R u48 Z2342 48),Z3699⟩,⟨(R u48 Z752 48),(R u96 Z1620 96),Z2657,Z3950⟩⟩,⟨⟨⟨Z163,Z4066,Z163,Z163⟩,(R u70 Z1099 70),(R u70 Z1946 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z424,Z1322,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3443⟩,⟨Z622,(R u96 Z1508 96),Z2382,Z3825⟩,⟨(R u114 Z884 114),(R u1 Z1647 1),(R (R (R Z2726 u49 49) u61 61) u181 181),Z3976⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4104,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1139 71),(R Z1979 u167 167),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z463,(R (R Z1374 u89 89) u123 123),(R u107 Z2258 107),Z3517⟩,⟨(R u70 Z667 70),Z1532,(R u48 Z2436 48),Z3907⟩,⟨Z924,Z1749,(R u114 Z2796 114),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4026 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1001,Z1848,Z2829⟩,⟨⟨(R u71 Z309 71),(R Z4157 u115 115),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u96 Z1200 96),Z2040,Z3322⟩,⟨Z532,(R u96 Z1418 96),(R (R Z2328 u105 105) u125 125),Z3635⟩,⟨(R u71 Z720 71),(R u96 Z1569 96),(R (R u114 Z2593 114) u122 122),Z3937⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,(R u6 Z1067 6),(R u6 Z1915 6),Z2900⟩,⟨(R u1 Z370 1),(R Z1290 u154 154),(R (R Z2141 u58 58) u170 170),Z3385⟩,⟨Z578,(R (R Z1479 u89 89) u125 125),Z2348,Z3742⟩,⟨(R Z787 u112 112),(R u96 Z1626 96),(R u60 Z2667 60),Z3956⟩⟩,⟨⟨⟨Z189,Z4073,Z189,Z189⟩,Z1105,(R u70 Z1951 70),Z3198⟩,⟨Z434,Z1336,(R u48 Z2234 48),Z3470⟩,⟨(R Z630 u69 69),Z1512,(R u48 Z2390 48),Z3895⟩,⟨Z898,Z1693,Z2757,Z3980⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4111,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R u71 Z1994 71),Z3257⟩,⟨Z472,(R u60 Z1379 60),Z2277,Z3524⟩,⟨(R u70 Z674 70),Z1547,(R u48 Z2444 48),Z3911⟩,⟨Z951,(R u107 Z1777 107),Z2807,(R Z4004 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4031,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1013,Z1852,(R (R Z2855 u115 115) u117 117)⟩,⟨⟨(R u71 Z313 71),Z4163,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1220 57),(R Z2061 u112 112),Z3328⟩,⟨(R Z550 u140 140),Z1431,(R u48 Z2332 48),Z3645⟩,⟨(R u71 Z727 71),Z1573,(R (R (R Z2618 u49 49) u59 59) u179 179),Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4054,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1074 6),(R u6 Z1923 6),Z2908⟩,⟨(R u1 Z379 1),(R (R Z1294 u58 58) u154 154),(R (R Z2164 u105 105) u122 122),Z3413⟩,⟨Z596,Z1487,Z2362,Z3756⟩,⟨(R (R Z814 u49 49) u145 145),(R u96 Z1633 96),(R u114 Z2689 114),Z3962⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4079,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1120 7),(R u7 Z1967 7),(R (R Z3206 u122 122) u125 125)⟩,⟨Z443,(R (R Z1346 u59 59) u155 155),Z2238,Z3488⟩,⟨(R u6 Z644 6),Z1517,(R u107 Z2419 107),Z3899⟩,⟨Z905,(R Z1716 u50 50),Z2768,Z3984⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4118 u117 117),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1155 71),(R u71 Z2002 71),(R Z3261 u125 125)⟩,⟨(R Z496 u43 43),(R u60 Z1390 60),Z2285,Z3550⟩,⟨Z682,Z1553,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3917⟩,⟨Z963,Z1803,Z2811,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4036,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1025 u5 5),(R Z1874 u5 5),Z2862⟩,⟨(R u7 (R u6 Z317 6) 7),(R u57 Z1229 57),(R u57 Z2081 57),Z3372⟩,⟨Z558,(R (R Z1451 u61 61) u157 157),Z2337,Z3670⟩,⟨Z735,Z1579,(R u60 Z2652 60),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4061,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1089 70),(R u70 Z1938 70),(R u57 Z2928 57)⟩,⟨(R u65 Z399 65),(R (R Z1318 u89 89) u122 122),(R u107 Z2203 107),Z3424⟩,⟨Z612,Z1499,Z2374,Z3816⟩,⟨Z856,(R u96 Z1637 96),(R (R (R Z2721 u49 49) u61 61) u181 181),(R Z3970 u117 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4086,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1127 7),(R u7 Z1974 7),Z3211⟩,⟨Z451,(R (R Z1370 u89 89) u123 123),(R u60 (R u48 Z2242 48) 60),Z3498⟩,⟨(R u6 Z651 6),(R u96 Z1522 96),Z2424,Z3903⟩,⟨Z916,(R u114 Z1733 114),(R u114 Z2791 114),Z3988⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4134 u115 115),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1176,(R u48 Z2013 48),(R u96 Z3299 96)⟩,⟨(R u107 Z507 107),Z1403,(R (R Z2300 u61 61) u173 173),Z3606⟩,⟨(R u7 Z697 7),(R Z1559 u32 32),(R u114 (R u113 Z2568 113) 114),(R Z3927 u115 115)⟩,⟨(R Z976 u148 148),(R Z1823 u164 164),Z2815,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4020,(R u1 Z6 1),(R u1 Z6 1)⟩,Z998,Z1838,Z2821⟩,⟨⟨(R u71 Z302 71),(R (R Z4153 u115 115) u117 117),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u96 Z1194 96),(R u48 Z2025 48),Z3319⟩,⟨Z527,(R u96 Z1412 96),(R (R Z2325 u105 105) u125 125),Z3613⟩,⟨(R u7 Z706 7),(R u96 Z1565 96),(R u114 (R u113 Z2577 113) 114),Z3932⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4044,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1057,(R u6 Z1909 6),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u71 (R u70 Z344 70) 71),Z1269,Z2124,Z3380⟩,⟨Z575,(R (R Z1476 u89 89) u125 125),(R u48 Z2343 48),Z3701⟩,⟨(R Z760 u32 32),(R u96 Z1621 96),(R u60 Z2664 60),Z3951⟩⟩,⟨⟨⟨Z164,Z4068,Z164,Z164⟩,(R u70 Z1100 70),(R u70 Z1947 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z425,Z1327,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3445⟩,⟨Z625,(R u96 Z1509 96),(R u48 Z2384 48),Z3854⟩,⟨(R u114 Z886 114),(R u1 Z1649 1),Z2753,Z3977⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4107 u115 115),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1142 71),(R u71 Z1988 71),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z466,Z1375,Z2264,Z3519⟩,⟨(R u70 Z668 70),Z1534,(R u48 Z2437 48),Z3908⟩,⟨Z929,Z1752,(R u114 Z2797 114),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4027 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1002,Z1849,Z2830⟩,⟨⟨(R u71 Z310 71),(R Z4158 u117 117),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u96 Z1204 96),Z2043,Z3323⟩,⟨Z533,(R Z1425 u124 124),Z2329,Z3641⟩,⟨(R u71 Z721 71),(R u96 Z1570 96),Z2613,Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4049,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1069 6),(R u6 Z1918 6),Z2903⟩,⟨(R u1 Z373 1),(R (R Z1291 u58 58) u154 154),(R (R Z2143 u58 58) u170 170),Z3386⟩,⟨Z579,(R (R Z1480 u89 89) u125 125),Z2354,Z3749⟩,⟨(R u1 Z795 1),(R u96 Z1628 96),(R Z2670 u50 50),Z3957⟩⟩,⟨⟨⟨Z190,Z4075,Z190,Z190⟩,Z1110,Z1958,Z3200⟩,⟨Z437,Z1339,(R u60 (R u48 Z2235 48) 60),Z3471⟩,⟨Z633,Z1513,(R u48 Z2392 48),Z3896⟩,⟨Z900,Z1695,Z2761,Z3981⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4112,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1150 71),(R u71 Z1997 71),(R (R Z3258 u123 123) u125 125)⟩,⟨Z474,(R u60 Z1384 60),Z2278,Z3545⟩,⟨(R u70 Z676 70),Z1549,(R u48 Z2450 48),Z3912⟩,⟨Z952,(R (R Z1795 u97 97) u115 115),Z2808,(R Z4005 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1017,Z1858,(R (R Z2858 u115 115) u117 117)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4164,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1223 57),(R u57 Z2070 57),Z3351⟩,⟨(R Z551 u140 140),Z1436,(R u48 Z2333 48),Z3651⟩,⟨(R u71 Z729 71),Z1575,(R (R Z2619 u59 59) u179 179),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4057 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1076 6),(R u6 Z1924 6),Z2909⟩,⟨(R u1 Z383 1),(R (R Z1295 u58 58) u154 154),(R (R Z2166 u105 105) u122 122),Z3415⟩,⟨(R Z601 u5 5),Z1488,Z2363,Z3793⟩,⟨Z845,(R u96 Z1634 96),Z2692,(R Z3967 u115 115)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4081,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u7 Z1122 7),(R u7 Z1968 7),(R (R Z3207 u122 122) u125 125)⟩,⟨Z446,(R (R Z1347 u59 59) u155 155),(R u60 Z2239 60),Z3489⟩,⟨(R u6 Z647 6),(R u96 Z1518 96),(R u107 Z2420 107),Z3900⟩,⟨Z907,(R Z1718 u50 50),(R Z2776 u50 50),Z3985⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4119,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1156 71),(R u71 Z2003 71),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z500 u43 43),(R u60 Z1391 60),Z2294,Z3598⟩,⟨(R u7 Z691 7),(R Z1555 u32 32),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3918⟩,⟨(R Z972 u148 148),Z1812,Z2812,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4037,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1027 u5 5),(R Z1875 u5 5),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u7 (R u6 Z318 6) 7),(R u57 Z1231 57),(R u57 Z2083 57),Z3373⟩,⟨Z560,(R (R Z1452 u61 61) u157 157),Z2339,Z3689⟩,⟨Z739,Z1586,Z2653,Z3947⟩⟩,⟨⟨⟨Z141,Z4062,Z141,Z141⟩,(R u70 Z1091 70),(R u70 Z1940 70),(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u65 Z405 65),(R (R Z1319 u89 89) u122 122),(R u107 Z2214 107),Z3425⟩,⟨Z613,Z1500,(R Z2377 u112 112),Z3817⟩,⟨(R Z868 u50 50),(R u96 Z1638 96),(R (R (R Z2722 u49 49) u61 61) u181 181),Z3971⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4088,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1129 7),(R u7 Z1976 7),Z3231⟩,⟨Z457,(R (R Z1371 u89 89) u123 123),(R u60 Z2243 60),Z3501⟩,⟨(R u6 Z653 6),(R u96 Z1523 96),(R u107 Z2425 107),Z3904⟩,⟨Z919,(R u114 Z1736 114),(R u114 Z2792 114),Z3991⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4135 u117 117),(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1184 u32 32),(R u48 Z2016 48),(R u96 Z3305 96)⟩,⟨(R u107 Z510 107),Z1404,(R (R Z2301 u61 61) u173 173),Z3608⟩,⟨(R u7 Z700 7),(R u96 Z1561 96),(R u114 (R u113 Z2570 113) 114),(R Z3928 u115 115)⟩,⟨(R Z977 u148 148),(R Z1824 u164 164),Z2817,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4021,(R u1 Z7 1),(R u1 Z7 1)⟩,Z999,Z1846,Z2823⟩,⟨⟨(R u71 Z303 71),(R Z4154 u115 115),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1196,(R u48 Z2028 48),Z3320⟩,⟨Z528,(R u96 Z1413 96),(R Z2326 u125 125),Z3632⟩,⟨(R u71 Z714 71),(R u96 Z1566 96),(R u114 Z2580 114),Z3935⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4046,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1063 6),(R u6 Z1912 6),Z2887⟩,⟨(R u71 (R u70 Z345 70) 71),Z1275,(R (R Z2138 u58 58) u170 170),Z3382⟩,⟨Z576,(R (R Z1477 u89 89) u125 125),(R u48 Z2345 48),Z3703⟩,⟨(R u96 Z771 96),(R u96 Z1622 96),(R u60 Z2665 60),Z3952⟩⟩,⟨⟨⟨Z187,(R Z4071 u115 115),Z187,Z187⟩,(R u70 Z1102 70),(R u70 Z1949 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z431,Z1333,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3446⟩,⟨(R Z627 u69 69),(R u96 Z1510 96),(R u48 Z2385 48),Z3866⟩,⟨(R u114 Z889 114),(R u1 Z1653 1),Z2755,Z3978⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4108 u117 117),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1144 71),(R u71 Z1991 71),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨Z468,Z1377,(R (R Z2275 u112 112) u124 124),Z3521⟩,⟨(R u70 Z670 70),Z1545,(R u48 Z2439 48),Z3909⟩,⟨(R (R Z947 u81 81) u115 115),(R Z1768 u43 43),(R Z2803 u117 117),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4028,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1003,Z1850,Z2840⟩,⟨⟨(R u71 Z311 71),(R Z4160 u117 117),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u96 Z1207 96),Z2049,Z3324⟩,⟨Z534,Z1428,(R u48 Z2330 48),Z3642⟩,⟨(R u71 Z723 71),Z1571,(R (R (R Z2615 u49 49) u59 59) u179 179),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4051,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1071 6),(R u6 Z1920 6),Z2906⟩,⟨(R u1 Z376 1),(R (R Z1292 u58 58) u154 154),Z2156,Z3388⟩,⟨Z580,Z1481,Z2360,Z3750⟩,⟨(R u1 Z798 1),(R u96 Z1629 96),(R u114 Z2685 114),Z3958⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4076,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1116 7),(R u7 Z1962 7),Z3204⟩,⟨Z440,(R (R Z1344 u59 59) u155 155),(R u48 Z2236 48),Z3472⟩,⟨(R u6 Z635 6),Z1514,Z2396,Z3897⟩,⟨Z902,Z1698,Z2762,Z3982⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4114,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1152 71),(R u71 Z1999 71),(R (R Z3259 u123 123) u125 125)⟩,⟨Z477,(R u60 Z1385 60),Z2281,Z3546⟩,⟨(R u70 Z677 70),Z1550,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3915⟩,⟨Z954,Z1799,Z2809,(R Z4006 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4033,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1019,Z1860,Z2859⟩,⟨⟨Z315,Z4167,Z315,Z315⟩,(R u57 Z1225 57),(R u57 Z2072 57),Z3352⟩,⟨(R Z552 u140 140),Z1440,Z2334,Z3661⟩,⟨(R u71 Z730 71),Z1576,(R (R (R Z2620 u49 49) u59 59) u179 179),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4058 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1077 6),(R u6 Z1925 6),Z2910⟩,⟨(R u1 Z386 1),Z1309,(R (R Z2167 u105 105) u122 122),Z3417⟩,⟨(R Z602 u5 5),Z1490,Z2365,Z3810⟩,⟨Z846,(R u96 Z1635 96),(R (R Z2698 u115 115) u124 124),(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z4084 u115 115),(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1124 7),(R u7 Z1971 7),(R Z3208 u125 125)⟩,⟨Z448,(R (R Z1348 u59 59) u155 155),(R u60 (R u48 Z2240 48) 60),Z3491⟩,⟨(R u6 Z648 6),(R u96 Z1519 96),(R u107 Z2421 107),Z3901⟩,⟨Z911,Z1730,(R Z2779 u50 50),Z3986⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4121,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1163,(R u71 Z2004 71),Z3292⟩,⟨Z503,(R u60 Z1395 60),(R (R Z2297 u61 61) u173 173),Z3601⟩,⟨(R u7 Z694 7),(R Z1557 u32 32),(R (R (R u48 Z2460 48) u64 64) u176 176),Z3921⟩,⟨(R Z973 u148 148),(R Z1820 u164 164),Z2813,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4039,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1032,Z1880,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u7 (R u6 Z319 6) 7),(R u57 Z1232 57),(R Z2086 u43 43),Z3375⟩,⟨Z566,(R (R Z1453 u61 61) u157 157),(R u48 Z2340 48),Z3690⟩,⟨(R u48 Z743 48),(R u96 Z1614 96),(R u60 Z2655 60),Z3948⟩⟩,⟨⟨⟨Z161,Z4063,Z161,Z161⟩,(R u70 Z1093 70),(R u70 Z1941 70),Z3158⟩,⟨(R (R Z417 u89 89) u105 105),(R (R Z1320 u89 89) u122 122),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3427⟩,⟨Z616,(R Z1502 u32 32),(R Z2379 u112 112),Z3823⟩,⟨(R Z870 u50 50),(R u96 Z1639 96),(R (R Z2724 u61 61) u181 181),Z3972⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4089,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1130 7),(R u7 Z1977 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z459,(R (R Z1372 u89 89) u123 123),(R u107 Z2251 107),Z3503⟩,⟨(R u70 Z661 70),Z1525,(R u107 Z2427 107),Z3905⟩,⟨Z921,(R Z1741 u97 97),Z2793,Z3992⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4136,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1187 u32 32),(R u48 Z2019 48),(R (R Z3311 u112 112) u124 124)⟩,⟨(R u107 Z516 107),(R u96 Z1406 96),(R (R Z2302 u61 61) u173 173),Z3609⟩,⟨(R u7 Z701 7),(R u96 Z1562 96),(R u114 (R u113 Z2571 113) 114),(R Z3929 u117 117)⟩,⟨Z986,(R Z1825 u164 164),Z2818,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4023,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1000,Z1847,Z2824⟩,⟨⟨(R u71 Z308 71),(R Z4156 u115 115),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u96 Z1198 96),Z2034,Z3321⟩,⟨Z529,Z1415,(R (R Z2327 u105 105) u125 125),Z3633⟩,⟨(R u71 Z717 71),(R u96 Z1567 96),(R u114 Z2586 114),Z3936⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4047,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1065 6),(R u6 Z1914 6),Z2890⟩,⟨Z368,Z1286,(R (R Z2140 u58 58) u170 170),Z3384⟩,⟨Z577,(R Z1478 u125 125),Z2346,Z3706⟩,⟨(R u96 Z777 96),(R u96 Z1623 96),Z2666,Z3955⟩⟩,⟨⟨⟨Z188,(R Z4072 u117 117),Z188,Z188⟩,(R u70 Z1103 70),(R u70 Z1950 70),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z433,Z1334,Z2223,Z3469⟩,⟨(R Z628 u69 69),(R u96 Z1511 96),(R u48 Z2386 48),Z3868⟩,⟨(R Z892 u81 81),(R u1 Z1655 1),Z2756,Z3979⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4109,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1146 71),(R u71 Z1993 71),Z3247⟩,⟨Z469,Z1378,Z2276,Z3522⟩,⟨(R u70 Z673 70),Z1546,(R u48 Z2440 48),Z3910⟩,⟨(R (R Z950 u81 81) u115 115),(R Z1772 u43 43),Z2806,(R Z4003 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4030,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1004,Z1851,Z2841⟩,⟨⟨(R u71 Z312 71),(R Z4161 u117 117),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1212,(R Z2059 u112 112),Z3327⟩,⟨Z538,Z1430,(R u48 Z2331 48),Z3644⟩,⟨(R u71 Z726 71),Z1572,(R (R (R Z2616 u49 49) u59 59) u179 179),Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1073 6),(R u6 Z1921 6),Z2907⟩,⟨(R u1 Z377 1),(R (R Z1293 u58 58) u154 154),Z2161,Z3390⟩,⟨Z583,Z1486,Z2361,Z3754⟩,⟨(R u1 Z804 1),(R u96 Z1631 96),(R u114 Z2686 114),Z3961⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4078,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1118 7),(R u7 Z1965 7),(R (R Z3205 u122 122) u125 125)⟩,⟨Z442,(R (R Z1345 u59 59) u155 155),(R u60 Z2237 60),Z3473⟩,⟨(R u6 Z642 6),Z1516,(R Z2408 u43 43),Z3898⟩,⟨Z903,Z1704,Z2767,Z3983⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4117 u115 115),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1153 71),(R u71 Z2000 71),(R (R Z3260 u123 123) u125 125)⟩,⟨Z480,Z1389,Z2283,Z3547⟩,⟨(R u70 Z679 70),Z1552,(R (R u48 Z2457 48) u176 176),Z3916⟩,⟨Z957,Z1800,Z2810,Z4007⟩⟩⟩,⟨⟨⟨⟨Z35,Z4034,Z35,Z35⟩,Z1022,Z1869,Z2860⟩,⟨(R u7 (R u6 Z316 6) 7),(R u57 Z1226 57),(R u57 Z2074 57),Z3353⟩,⟨(R Z553 u140 140),(R (R Z1450 u61 61) u157 157),Z2335,Z3663⟩,⟨(R u71 Z732 71),Z1578,Z2647,Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4059,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1086 70),(R u70 Z1935 70),Z2911⟩,⟨(R u65 Z396 65),(R (R Z1317 u89 89) u122 122),(R (R Z2168 u105 105) u122 122),Z3422⟩,⟨Z610,Z1491,Z2372,Z3811⟩,⟨Z847,(R u96 Z1636 96),Z2704,(R Z3969 u117 117)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4085 u117 117),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1126 7),(R u7 Z1973 7),(R (R Z3209 u122 122) u125 125)⟩,⟨Z450,Z1365,(R u48 Z2241 48),Z3495⟩,⟨(R u6 Z650 6),(R u96 Z1520 96),Z2422,Z3902⟩,⟨Z913,(R u114 Z1731 114),(R u114 Z2790 114),Z3987⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4122,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1170,Z2011,(R u96 Z3294 96)⟩,⟨(R u107 Z504 107),(R u96 Z1402 96),(R (R Z2299 u61 61) u173 173),Z3602⟩,⟨(R u7 Z695 7),(R Z1558 u32 32),(R (R (R u48 Z2461 48) u64 64) u176 176),Z3922⟩,⟨(R Z975 u148 148),(R Z1821 u164 164),Z2814,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4042 u115 115),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R (R Z1053 u69 69) u81 81) u117 117),(R (R (R Z1901 u69 69) u97 97) u117 117),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u71 (R u70 Z342 70) 71),(R u57 Z1234 57),Z2117,Z3376⟩,⟨Z569,(R (R Z1454 u61 61) u157 157),(R u48 Z2341 48),Z3697⟩,⟨(R u48 Z746 48),(R u96 Z1617 96),(R u60 Z2656 60),Z3949⟩⟩,⟨⟨⟨Z162,Z4065,Z162,Z162⟩,(R u70 Z1097 70),(R u70 Z1944 70),Z3178⟩,⟨Z421,(R Z1321 u122 122),(R u107 (R Z2218 u105 105) 107),Z3441⟩,⟨Z618,(R Z1505 u32 32),(R Z2381 u112 112),Z3824⟩,⟨Z882,(R u1 Z1644 1),(R (R (R Z2725 u49 49) u61 61) u181 181),Z3975⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4102,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1132 u151 151),(R u7 Z1978 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z460,(R Z1373 u123 123),(R u107 Z2253 107),Z3505⟩,⟨(R u70 Z664 70),Z1526,(R Z2432 u112 112),Z3906⟩,⟨Z922,Z1746,Z2794,Z3993⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4138,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1189 u32 32),(R u48 Z2022 48),Z3317⟩,⟨(R u107 Z519 107),(R u96 Z1407 96),Z2306,Z3610⟩,⟨(R u7 Z703 7),(R u96 Z1563 96),(R u114 (R u113 Z2573 113) 114),(R Z3930 u117 117)⟩,⟨Z991,Z1830,Z2819,Z4017⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434713 ok2434713)
