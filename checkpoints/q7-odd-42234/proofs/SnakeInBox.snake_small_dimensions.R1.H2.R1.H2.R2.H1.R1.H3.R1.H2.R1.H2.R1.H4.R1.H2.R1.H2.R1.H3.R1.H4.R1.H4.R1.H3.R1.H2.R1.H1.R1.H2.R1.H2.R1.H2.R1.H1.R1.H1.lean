import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2458864 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 208915598770236) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 786439) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723839311917) (lf 66526963769369)) (node (node (lf 1433735) (lf 3277083) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 105564391079976) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12953575601) (lf 1135028616763637916)) (node (node (lf 6715326495144419672198) (lf 3342673) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550840499) (lf 138551887888456) (lf 12550840499) (lf 12550840499)) (lf 99135754527527676485861384) (lf 16712081641)) (node (node (lf 8117414157133615939732) (lf 3408255) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94300641436780481776877592) (lf 7449862223) (lf 139104396091597))) (node (node (node (lf 73733) (lf 1720444884026638398) (lf 73733) (lf 73733)) (node (lf 12282355879) (lf 11274616849) (lf 12282355879) (lf 12282355879)) (lf 139101174472885) (lf 52233044189211)) (node (node (lf 1543675923) (lf 3457325) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 119858847760436) (lf 15906218155) (lf 15906218155)) (lf 46734143692867) (lf 53332689952801)) (node (node (lf 7969714099905612644488) (lf 3375457) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101716973740197) (lf 14630764634) (lf 101716973740197) (lf 101716973740197)) (lf 1663051) (lf 61030211084331)) (node (node (lf 12819095703) (lf 12080685108) (lf 12819095703) (lf 12819095703)) (lf 101716973658265) (lf 62128917192783) (lf 69826438324303))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 786449) (lf 97318121824421) (lf 97318121824421)) (lf 35738356211759) (lf 1126021967399051466)) (node (node (lf 46731190542357) (lf 3506491) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 131953610063926) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 128108474179749)) (node (node (lf 120407194837147) (lf 3441003) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091751) (lf 136355548954736) (lf 105015777091751) (lf 105015777091751)) (lf 1053955576194228418) (lf 1941613)) (node (node (lf 725166411895472272) (lf 15301910628) (lf 725166411895472272) (lf 725166411895472272)) (lf 11584834534455803985946) (lf 1531274456747122708) (lf 13577312605488510992432))) (node (node (node (lf 1417349) (lf 3260687) (lf 1417349) (lf 1417349)) (node (lf 58827831877675) (lf 100065759117336) (lf 58827831877675) (lf 58827831877675)) (lf 864796144299327662) (lf 68725987057741)) (node (node (lf 7822230218758660702340) (lf 3342661) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446957) (lf 116561118134336) (lf 62126769446957) (lf 62126769446957)) (lf 13490512067) (lf 1908841)) (node (node (lf 4093911069) (lf 3424633) (lf 4093911069) (lf 4093911069)) (lf 35737953558569) (lf 14832738507) (lf 68726792429613)) (node (node (lf 55528894275619) (lf 11274616839) (lf 55528894275619) (lf 55528894275619)) (lf 9224227824150619963546) (lf 14564253847) (lf 1693419987324829752)))) (node (node (node (node (lf 9518817198302440767492) (lf 1711436585126035516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 15704342535) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 95509714816837451367415836) (lf 16711885013)) (node (node (lf 1695919) (lf 3309861) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 11275075624) (lf 3020251173) (lf 3020251173)) (lf 12953559201) (lf 69825498701915)) (node (node (lf 84628054144109948558278664) (lf 3473749) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12282388643) (lf 125358553464916) (lf 12282388643) (lf 12282388643)) (lf 119311039013063) (lf 16712016041)) (node (node (lf 6375612447) (lf 3539327) (lf 6375612447) (lf 6375612447)) (lf 101717107974313) (lf 14966989007) (lf 9298240007368016167116))) (node (node (node (lf 1122437) (lf 16712081601) (lf 1122437) (lf 1122437)) (node (lf 57727649128487) (lf 12214255633) (lf 57727649128487) (lf 57727649128487)) (lf 139100905971869) (lf 1558297154291458074)) (node (node (lf 10134659219) (lf 3375413) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 131953475846196) (lf 12684992677) (lf 12684992677)) (lf 55531042021443) (lf 12986944728738600517664)) (node (node (lf 7969822190145161560200) (lf 3490145) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101716973625493) (lf 16643981408) (lf 101716973625493) (lf 101716973625493)) (lf 12175256455500821782594) (lf 1630363545496281130)) (node (node (lf 1318945) (lf 12483338298) (lf 1318945) (lf 1318945)) (lf 136902151184553) (lf 62128917192777) (lf 132507192090831))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 15704342545) (lf 128104447402121) (lf 128104447402121)) (lf 69823350956063) (lf 1126021967331803290)) (node (node (lf 83418980840616371454885892) (lf 3350935) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819226795) (lf 105565599039546) (lf 12819226795) (lf 12819226795)) (lf 125908377215173) (lf 127558718357668)) (node (node (lf 102815008776339) (lf 3162479) (lf 102815008776339) (lf 102815008776339)) (node (lf 100617327796375) (lf 16644030584) (lf 100617327796375) (lf 100617327796375)) (lf 5436448843) (lf 62129722712109)) (node (node (lf 1335331) (lf 16107217008) (lf 1335331) (lf 1335331)) (lf 138001528627387) (lf 121510599237829) (lf 13577312604388730732592))) (node (node (node (lf 1679533) (lf 3277077) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 116558433779736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 860289795624386718) (lf 105180088500219139439820828)) (node (node (lf 10256632912558071889926) (lf 3375433) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 91882494649641645491191824) (lf 128655746220096) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 13893165251) (lf 66527500738633)) (node (node (lf 6241624093) (lf 3539321) (lf 6241624093) (lf 6241624093)) (lf 66524279136297) (lf 15906513101) (lf 132507057873125)) (node (node (lf 55528894341157) (lf 12214255623) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026805) (lf 14497136790) (lf 136904835801273)))) (node (node (node (node (lf 1204359) (lf 16980484317) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 16643981319) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472891) (lf 16711884953)) (node (node (lf 270353) (lf 3408169) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 136350717116456) (lf 7315267629) (lf 7315267629)) (lf 5033730115) (lf 69825364451359)) (node (node (lf 84628054252200188107194376) (lf 3359067) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 6863008549520194945170) (lf 138552693194836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 119311039013061) (lf 136904835899593)) (node (node (lf 6375858207) (lf 1187845) (lf 6375858207) (lf 6375858207)) (lf 106115288719513) (lf 16040714443) (lf 9298226494919463764140))) (node (node (node (lf 73735) (lf 16913400000) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 12885426193) (lf 57727649128485) (lf 57727649128485)) (lf 9298023808194401632412) (lf 122610379350219)) (node (node (lf 12013723795) (lf 3506485) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 102266795671606) (lf 1433647) (lf 1433647)) (lf 55531042086981) (lf 1876069)) (node (node (lf 50029725442067) (lf 3391845) (lf 50029725442067) (lf 50029725442067)) (node (lf 828761849185206420) (lf 131956697071716) (lf 828761849185206420) (lf 828761849185206420)) (lf 120410282221763) (lf 131407546245323)) (node (node (lf 53328528777241) (lf 13422862408) (lf 53328528777241) (lf 53328528777241)) (lf 9150449853405433495704) (lf 132505178579145) (lf 16040943823))) (node (node (node (lf 237585) (lf 3195149) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 16643981329) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 96111964126363120197550110) (lf 68725987057755)) (node (node (lf 117108525670547) (lf 3473729) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 12483035194) (lf 16040583343) (lf 16040583343)) (lf 8412670170696942895236) (lf 16040927399)) (node (node (lf 837756402579759250) (lf 3441009) (lf 837756402579759250) (lf 837756402579759250)) (lf 828762948696850582) (lf 6241787981) (lf 68726792478797)) (node (node (lf 11476967587) (lf 16912523388) (lf 11476967587) (lf 11476967587)) (lf 105015911276699) (lf 120960776315076) (lf 16175177937))) (node (node (node (lf 647185) (lf 3375385) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 128653061865496) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238779568176) (lf 121510733455517)) (node (node (lf 10268893331) (lf 3490121) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607919) (lf 12885934144) (lf 132504104607919) (lf 132504104607919)) (lf 1646665) (lf 66528037642281)) (node (node (lf 12684861595) (lf 3391869) (lf 12684861595) (lf 12684861595)) (lf 66524816023605) (lf 8707854109071898132676) (lf 139104127639781)) (node (node (lf 125905424130211) (lf 12885426183) (lf 125905424130211) (lf 125905424130211)) (lf 33539064504365) (lf 53332287332425) (lf 16980598971)))) (node (node (node (node (lf 1597587) (lf 8523735135) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 1032199) (lf 11745435815) (lf 11745435815)) (lf 139100906021037) (lf 136903761928345)) (node (node (lf 1319057) (lf 3522857) (lf 1319057) (lf 1319057)) (node (lf 90673421238059478307651620) (lf 102266661453876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13624713411) (lf 122610177917086)) (node (node (lf 101715631349909) (lf 3277149) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387141674337476628) (lf 128657491050586) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 8560226109437932765320) (lf 136904835670185)) (node (node (lf 14966595743) (lf 10201636888) (lf 14966595743) (lf 14966595743)) (lf 136901614297241) (lf 8781650092566125297862) (lf 62129856929871))) (node (node (node (lf 1122439) (lf 3195139) (lf 1122439) (lf 1122439)) (node (lf 89464347790445215167578120) (lf 14227767313) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356244535) (lf 121510733373595)) (node (node (lf 29138736029715) (lf 3277113) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 119858981978166) (lf 7449485359) (lf 7449485359)) (lf 112713432342723) (lf 1603338648727093284)) (node (node (lf 10404224882845128286226) (lf 3539301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825655831) (lf 131957099724906) (lf 3825655831) (lf 3825655831)) (lf 129206509461699) (lf 1126030764565946538)) (node (node (lf 87046201075363972919820304) (lf 14630821978) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 33539064422427) (lf 1080978823225868432) (lf 62129856946281))) (node (node (node (lf 1286289) (lf 3326221) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123400) (lf 1032209) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691372719) (lf 51133398294557)) (node (node (lf 117110136316053) (lf 3424579) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695688745) (lf 136351925076026) (lf 62125695688745) (lf 62125695688745)) (lf 43435608825923) (lf 15973810342)) (node (node (lf 1946378261) (lf 3539313) (lf 1946378261) (lf 1946378261)) (lf 35737953558581) (lf 7315628109) (lf 62129722662957)) (node (node (lf 801734203301724323) (lf 1105937) (lf 801734203301724323) (lf 801734203301724323)) (lf 102816351084699) (lf 120960574849172) (lf 1040505))) (node (node (node (lf 1302673) (lf 3490073) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 10201579544) (lf 129205167055019) (lf 129205167055019)) (lf 11806208974138999439392) (lf 139103053717661)) (node (node (lf 100615985488019) (lf 3293515) (lf 100615985488019) (lf 100615985488019)) (node (lf 7084346957107568115856) (lf 125357748158536) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 99135164195684672269221896) (lf 16175145189)) (node (node (lf 14832378013) (lf 3506557) (lf 14832378013) (lf 14832378013)) (lf 35737953443865) (lf 5302214727) (lf 139104127639725)) (node (node (lf 99517413531813) (lf 14227767303) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860061) (lf 48933972287513) (lf 1135045110511911098))))) (node (node (node (node (node (lf 286739) (lf 208915598639164) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 1106016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723839311901) (lf 66526426767385)) (node (node (lf 1695879) (lf 3490077) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 109962437656616) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12953575585) (lf 1135028616360984732)) (node (node (lf 1253401) (lf 3375445) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 13422805064) (lf 12148170915) (lf 12148170915)) (lf 114912455614661) (lf 16175145161)) (node (node (lf 1302559) (lf 3441023) (lf 1302559) (lf 1302559)) (lf 94300641405253634983526424) (lf 100949364644900102929465414) (lf 139104396091565))) (node (node (node (lf 172037) (lf 16980582641) (lf 172037) (lf 172037)) (node (lf 6715398561535624495238) (lf 11275477032) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139101174472877) (lf 51133398212635)) (node (node (lf 1812111379) (lf 3178801) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 12080382004) (lf 11879686309) (lf 11879686309)) (lf 55530236715075) (lf 53332555800609)) (node (node (lf 7969822190145161576596) (lf 3408225) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996995749) (lf 15301640288) (lf 103915996995749) (lf 103915996995749)) (lf 58829979623499) (lf 59930564976683)) (node (node (lf 14966579351) (lf 12214255621) (lf 14966579351) (lf 14966579351)) (lf 136901614280873) (lf 53331750395977) (lf 69826438324271))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 1187936) (lf 101716168335525) (lf 101716168335525)) (lf 35738356211743) (lf 999920078253801626)) (node (node (lf 46732801155093) (lf 3522875) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 136351656640566) (lf 12819243183) (lf 12819243183)) (lf 125908377182403) (lf 130307497435301)) (node (node (lf 102814874558611) (lf 3457387) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091735) (lf 138554572243056) (lf 105015777091735) (lf 105015777091735)) (lf 1053962173398221003) (lf 62129722712165)) (node (node (lf 864779649745649808) (lf 15704342533) (lf 864779649745649808) (lf 864779649745649808)) (lf 1414163272302936090) (lf 1531272257522401300) (lf 111225344864161882050265136))) (node (node (node (lf 1679493) (lf 3293455) (lf 1679493) (lf 1679493)) (node (lf 58827831894059) (lf 102264782405656) (lf 58827831894059) (lf 58827831894059)) (lf 864796144299327646) (lf 68725987057693)) (node (node (lf 7822230220957683957892) (lf 3211591) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446953) (lf 119859653066816) (lf 62126769446953) (lf 62126769446953)) (lf 13893181639) (lf 66528037642341)) (node (node (lf 6241394717) (lf 3449251) (lf 6241394717) (lf 6241394717)) (lf 35737953558553) (lf 15906480331) (lf 110016382146554406048989228)) (node (node (lf 29140078370853) (lf 11275395112) (lf 29140078370853) (lf 29140078370853)) (lf 9224218816401005428890) (lf 14966907031) (lf 16712016089)))) (node (node (node (node (lf 1204357) (lf 16980599021) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 15704580202) (lf 1368103) (lf 1368103)) (lf 106115557187765) (lf 14564368537)) (node (node (lf 927837191354318982) (lf 3162407) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 125355600674856) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 53332690034719)) (node (node (lf 84628054252200188107210772) (lf 3490133) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12282388627) (lf 128657088397396) (lf 12282388627) (lf 12282388627)) (lf 128107668906183) (lf 15638012073)) (node (node (lf 2080595991) (lf 57349) (lf 2080595991) (lf 2080595991)) (lf 101717107974297) (lf 16040730831) (lf 9298240007368016167084))) (node (node (node (lf 1220741) (lf 16913465584) (lf 1220741) (lf 1220741)) (node (lf 57728185999399) (lf 12215001142) (lf 57728185999399) (lf 57728185999399)) (lf 7084401006900703232156) (lf 12765570287955624935450)) (node (node (lf 10403094675) (lf 3391797) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 136351522422836) (lf 15906218149) (lf 15906218149)) (lf 46734412161093) (lf 12986944728738600452128)) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 16912449632) (lf 103915996881045) (lf 103915996881045)) (lf 12175328513094859710530) (lf 1630362445917274154)) (node (node (lf 53328528793625) (lf 12885426181) (lf 53328528793625) (lf 53328528793625)) (lf 136902151184537) (lf 101553310987325458780586000) (lf 132507192090799))) (node (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 15704662122) (lf 128104984289445) (lf 128104984289445)) (lf 69823216705591) (lf 1810525)) (node (node (lf 99516071190675) (lf 3375425) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 109963645616186) (lf 16040452267) (lf 16040452267)) (lf 125908377247941) (lf 129757741613220)) (node (node (lf 120407194820755) (lf 3285391) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642742935) (lf 16912466044) (lf 105015642742935) (lf 105015642742935)) (lf 5167996997) (lf 68726792478821)) (node (node (lf 2617548835) (lf 16643981317) (lf 2617548835) (lf 2617548835)) (lf 103916399648939) (lf 121510599237781) (lf 16175194349))) (node (node (node (lf 918828892453732484) (lf 3162391) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082665643) (lf 119856968712216) (lf 102816082665643) (lf 102816082665643)) (lf 1581121) (lf 105181121517887267174711324)) (node (node (lf 10256632915856606773254) (lf 3408201) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106114751783085) (lf 131954281152576) (lf 106114751783085) (lf 106114751783085)) (lf 13893165251) (lf 66527500738601)) (node (node (lf 85837127663781805736280084) (lf 3187075) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279136281) (lf 14832738501) (lf 139104396091627)) (node (node (lf 88255274378863047984037892) (lf 12214919222) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738222026797) (lf 122060287819926) (lf 136904768684216)))) (node (node (node (node (lf 1335431) (lf 16980484285) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 16644104312) (lf 100616656707747) (lf 100616656707747)) (lf 103916399665325) (lf 136903762026697)) (node (node (lf 401425) (lf 3424553) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 138549740404776) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 12913288357382577569822)) (node (node (lf 101715094462613) (lf 3391835) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482805) (lf 14228111444) (lf 1482805) (lf 1482805)) (lf 128107668906181) (lf 136904835899561)) (node (node (lf 10805829787) (lf 1089553) (lf 10805829787) (lf 10805829787)) (lf 136902151184567) (lf 14966972615) (lf 9298240007367613317292))) (node (node (node (lf 188423) (lf 16644964544) (lf 188423) (lf 188423)) (node (lf 31339370061833) (lf 12886089792) (lf 31339370061833) (lf 31339370061833)) (lf 9298010295745849426076) (lf 138003676373211)) (node (node (lf 12013756563) (lf 3522869) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 105565330604086) (lf 3288719403) (lf 3288719403)) (lf 97926090784102505085681668) (lf 59930162274341)) (node (node (lf 50031738724379) (lf 3424613) (lf 50031738724379) (lf 50031738724379)) (node (lf 846776247694688404) (lf 136354743648356) (lf 846776247694688404) (lf 846776247694688404)) (lf 129206375243971) (lf 131407546245291)) (node (node (lf 53330676293661) (lf 14227767301) (lf 53330676293661) (lf 53330676293661)) (lf 9150449853405299277976) (lf 941365585509941392) (lf 16040943791))) (node (node (node (lf 368657) (lf 3244301) (lf 368657) (lf 368657)) (node (lf 8560118009301034123428) (lf 16644186232) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405495) (lf 53332555816989)) (node (node (lf 117110136283283) (lf 3506497) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 125356808634426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412670172895966150788) (lf 15637995687)) (node (node (lf 981871590655615122) (lf 3457393) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 7315529805) (lf 68726792478765)) (node (node (lf 12013838499) (lf 1032197) (lf 12013838499) (lf 12013838499)) (lf 105015911211163) (lf 990910679573102740) (lf 8892402629997261095088))) (node (node (node (lf 385055) (lf 3408153) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 131951596797976) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568160) (lf 139103053766861)) (node (node (lf 100615985504407) (lf 3539273) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751766697) (lf 116561655005256) (lf 106114751766697) (lf 106114751766697)) (lf 44535120437257) (lf 62129453998121)) (node (node (lf 14832345243) (lf 3416479) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 1695823) (lf 130307900350669)) (node (node (lf 99517413499043) (lf 12886007872) (lf 99517413499043) (lf 99517413499043)) (lf 33539064504349) (lf 66526963769429) (lf 16846250203)))) (node (node (node (node (lf 1597603) (lf 8523735103) (lf 1597603) (lf 1597603)) (node (lf 12282306727) (lf 1106046) (lf 12282306727) (lf 12282306727)) (lf 139100906021021) (lf 1117012018828214424)) (node (node (lf 1450129) (lf 3162411) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 105565196386356) (lf 11879686315) (lf 11879686315)) (lf 13624729795) (lf 53332690051161)) (node (node (lf 101715094446217) (lf 3342685) (lf 101715094446217) (lf 101715094446217)) (node (lf 1387139475112755220) (lf 131956025983066) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 8560262138234951729288) (lf 9150666052578913616040)) (node (node (lf 10671579287) (lf 11274616837) (lf 10671579287) (lf 10671579287)) (lf 106115288703145) (lf 1712209) (lf 62129856929839))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 89464347826474012186542088) (lf 14228267092) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356244527) (lf 138003542139035)) (node (node (lf 46731190509587) (lf 3359035) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243499) (lf 12214599734) (lf 4228243499) (lf 4228243499)) (lf 117111478853827) (lf 1603340847750348836)) (node (node (lf 10404368998033204142098) (lf 3178857) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638307581975) (lf 136355146301546) (lf 34638307581975) (lf 34638307581975)) (lf 129207314800843) (lf 1071986469458493610)) (node (node (lf 106113677910173) (lf 786437) (lf 106113677910173) (lf 106113677910173)) (lf 34638576050203) (lf 1744981) (lf 62129856946257))) (node (node (node (lf 1417361) (lf 3162383) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034107016) (lf 1187966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691372703) (lf 53332555767885)) (node (node (lf 117110136348821) (lf 3490115) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446959) (lf 138550948364346) (lf 62126769446959) (lf 62126769446959)) (lf 1468213065706651654) (lf 15570878630)) (node (node (lf 4093878299) (lf 3252619) (lf 4093878299) (lf 4093878299)) (lf 31339772813353) (lf 100344827939109294114947140) (lf 68727060930637)) (node (node (lf 1351717) (lf 1187975) (lf 1351717) (lf 1351717)) (lf 7010609527555859234970) (lf 990910679573102740) (lf 991287))) (node (node (node (lf 1433745) (lf 3522841) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 98967321215016) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421881) (lf 1135028616763703500)) (node (node (lf 10671546515) (lf 3342667) (lf 10671546515) (lf 10671546515)) (node (lf 8855234388183685070992) (lf 128656283091016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 99135754491495030974873608) (lf 16712016101)) (node (node (lf 12684861589) (lf 3539325) (lf 12684861589) (lf 12684861589)) (lf 66524816023593) (lf 6375989323) (lf 139104396091621)) (node (node (lf 125905692598437) (lf 14228185172) (lf 125905692598437) (lf 125905692598437)) (lf 35738221977645) (lf 66526426865689) (lf 2072701))))) (node (node (node (node (node (lf 548883) (lf 1711436585126035516) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 15301640199) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570810925) (lf 12691900403601361141784)) (node (node (lf 1433759) (lf 3211553) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (lf 12953559225) (lf 1826911)) (node (node (lf 31338296188951) (lf 3391829) (lf 31338296188951) (lf 31338296188951)) (node (lf 12148170899) (lf 119860995244116) (lf 12148170899) (lf 12148170899)) (lf 119310502125765) (lf 16175145129)) (node (node (lf 2214846491) (lf 3473791) (lf 2214846491) (lf 2214846491)) (lf 94300641436780481776779288) (lf 14027448523) (lf 139104127590605))) (node (node (node (lf 303109) (lf 16980582593) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 12080021521) (lf 1384489) (lf 1384489)) (lf 139101174472861) (lf 52232909840411)) (node (node (lf 1812127763) (lf 3211569) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 125356405981236) (lf 12685025453) (lf 12685025453)) (lf 46734412128323) (lf 53332555735073)) (node (node (lf 7969822186296669536392) (lf 3440993) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103915996995733) (lf 15704342624) (lf 103915996995733) (lf 103915996995733)) (lf 58829979639883) (lf 61030076604459)) (node (node (lf 14966841503) (lf 12214902838) (lf 14966841503) (lf 14966841503)) (lf 136901614280857) (lf 62127843418185) (lf 13503521126143666798638))) (node (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 15301640209) (lf 128104984289447) (lf 128104984289447)) (lf 69823350956087) (lf 1126021967399051418)) (node (node (lf 46732801187861) (lf 3277117) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 138550679928886) (lf 16040468655) (lf 16040468655)) (lf 117111747322053) (lf 129757943210180)) (node (node (lf 120407060603027) (lf 3309933) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107859607) (lf 16107159664) (lf 101717107859607) (lf 101717107859607)) (lf 1053962173398212802) (lf 68727060930667)) (node (node (lf 864779649745617040) (lf 15704563818) (lf 864779649745617040) (lf 864779649745617040)) (lf 1414164371814563866) (lf 1531274456545656852) (lf 13577312605488510795824))) (node (node (node (lf 1417373) (lf 3391763) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 105563317338136) (lf 58827831861283) (lf 58827831861283)) (lf 864796144299262110) (lf 68725718556749)) (node (node (lf 7822230220957885309060) (lf 3227975) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 91880723694654925561987088) (lf 12885688384) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 13893181639) (lf 62129454227529)) (node (node (lf 4093878293) (lf 3473785) (lf 4093878293) (lf 4093878293)) (lf 66524816023607) (lf 14027432133) (lf 110016824868412175078228012)) (node (node (lf 55528357437477) (lf 12080021511) (lf 55528357437477) (lf 55528357437477)) (lf 9224227823600260169882) (lf 14899937478) (lf 16712016057)))) (node (node (node (node (lf 1335429) (lf 16980599005) (lf 1335429) (lf 1335429)) (node (lf 10846928735012546469894) (lf 16107044871) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 106115557187757) (lf 16711885001)) (node (node (lf 1187857) (lf 3211559) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 128654135607336) (lf 3288703013) (lf 3288703013)) (lf 1597507) (lf 69825498701903)) (node (node (lf 84628054252196339615170568) (lf 3539285) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12550824099) (lf 131955623329876) (lf 12550824099) (lf 12550824099)) (lf 119310502125705) (lf 136905372803301)) (node (node (lf 4228112411) (lf 1105925) (lf 4228112411) (lf 4228112411)) (lf 136901614297269) (lf 13893198023) (lf 8855504637150434525356))) (node (node (node (lf 1351813) (lf 138555110064320) (lf 1351813) (lf 1351813)) (node (lf 31339370061861) (lf 12482723857) (lf 31339370061861) (lf 31339370061861)) (lf 9298023808194401697964) (lf 1558296054712582170)) (node (node (lf 12013707411) (lf 3424565) (lf 12013707411) (lf 12013707411)) (node (lf 15906349229) (lf 138550545711156) (lf 15906349229) (lf 15906349229)) (lf 55530505183301) (lf 12986944728738332016672)) (node (node (lf 50029859676187) (lf 3539297) (lf 50029859676187) (lf 50029859676187)) (node (lf 846777897163571364) (lf 1032288) (lf 846777897163571364) (lf 846777897163571364)) (lf 12175328519691929477186) (lf 1630363545428901930)) (node (node (lf 53330676293663) (lf 12885991488) (lf 53330676293663) (lf 53330676293663)) (lf 136901614182553) (lf 114912858317001) (lf 16175194319))) (node (node (node (lf 7379382255801213173892) (lf 3211529) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 16107044881) (lf 128105521160357) (lf 128105521160357)) (lf 69823216705583) (lf 53332555817045)) (node (node (lf 117108257235091) (lf 3408193) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (lf 7822338331541218279556) (lf 1062977070777794724)) (node (node (lf 120409073901723) (lf 3375473) (lf 120409073901723) (lf 120409073901723)) (lf 855785096552530086) (lf 7315497035) (lf 59930565189709)) (node (node (lf 2885984291) (lf 16644087928) (lf 2885984291) (lf 2885984291)) (lf 103916399648923) (lf 119311307415701) (lf 16175194345))) (node (node (node (lf 253969) (lf 3211543) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 10201333784) (lf 129204361732267) (lf 129204361732267)) (lf 35738356260913) (lf 121510733455565)) (node (node (lf 87421443301523) (lf 3424585) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783081) (lf 136352327729216) (lf 106114751783081) (lf 106114751783081)) (lf 1630403) (lf 57731139051561)) (node (node (lf 10805813403) (lf 3219847) (lf 10805813403) (lf 10805813403)) (lf 35737953542185) (lf 15906480325) (lf 132507057873101)) (node (node (lf 95119098552483) (lf 12482723847) (lf 95119098552483) (lf 95119098552483)) (lf 35738222026781) (lf 14899789974) (lf 16980599019)))) (node (node (node (node (lf 1597575) (lf 16980353213) (lf 1597575) (lf 1597575)) (node (lf 11342766243) (lf 16912449543) (lf 11342766243) (lf 11342766243)) (lf 103916399665309) (lf 119311307448473)) (node (node (lf 663569) (lf 3457321) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 11275321384) (lf 7315234853) (lf 7315234853)) (lf 1450199766641705027) (lf 14967070927)) (node (node (lf 101715094462601) (lf 3440987) (lf 101715094462601) (lf 101715094462601)) (node (lf 33538661720085) (lf 14630518874) (lf 33538661720085) (lf 33538661720085)) (lf 8560262142083443769540) (lf 136905372803273)) (node (node (lf 10805829783) (lf 1187973) (lf 10805829783) (lf 10805829783)) (lf 101717107875993) (lf 16040714439) (lf 1957999))) (node (node (node (lf 319495) (lf 3162371) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 13422362641) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9298023808193998979228) (lf 122610379350171)) (node (node (lf 801725406134829203) (lf 3424567) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288719399) (lf 109963377180726) (lf 3288719399) (lf 3288719399)) (lf 97926681079912863791333380) (lf 1603340847951945796)) (node (node (lf 50031738740763) (lf 3457381) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 138553766936676) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314784459) (lf 138004616011947)) (node (node (lf 53330676293657) (lf 14228168788) (lf 53330676293657) (lf 53330676293657)) (lf 1531963) (lf 1080978823360118928) (lf 1080995317913600174))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 16912449553) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405487) (lf 51133398294605)) (node (node (lf 99516339658901) (lf 3522881) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 128655343566906) (lf 1450033) (lf 1450033)) (lf 8412670172896167501956) (lf 16040648871)) (node (node (lf 981886983952629915) (lf 3482023) (lf 981886983952629915) (lf 981886983952629915)) (lf 855784546461073558) (lf 6241755205) (lf 68727060930661)) (node (node (lf 11476983971) (lf 1089662) (lf 11476983971) (lf 11476983971)) (lf 138001528610987) (lf 120960776315028) (lf 2056371))) (node (node (node (lf 647199) (lf 3424537) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 136349643374616) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779502624) (lf 139103053766813)) (node (node (lf 10671562903) (lf 3162443) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833321) (lf 119860189937736) (lf 132503030833321) (lf 132503030833321)) (lf 57729796874249) (lf 66527500509225)) (node (node (lf 10805813397) (lf 3441021) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 5436465227) (lf 130307900350637)) (node (node (lf 125905692565667) (lf 13422362631) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860085) (lf 53332287332377) (lf 16846250171)))) (node (node (node (node (lf 873787397950718084) (lf 8523604031) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419427) (lf 10200743953) (lf 11745419427) (lf 11745419427)) (lf 106115557138605) (lf 1794139)) (node (node (lf 1712273) (lf 3195179) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 109963242962996) (lf 11611234469) (lf 11611234469)) (lf 111063963566275) (lf 53332690051153)) (node (node (lf 119309428007061) (lf 3277151) (lf 119309428007061) (lf 119309428007061)) (node (lf 1387141674136010772) (lf 136354072559706) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 12819095707) (lf 11275378728) (lf 12819095707) (lf 12819095707)) (lf 106115288703129) (lf 53331750412365) (lf 69826572574799))) (node (node (node (lf 1368199) (lf 3227907) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582280) (lf 14630469649) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356244511) (lf 122610245001371)) (node (node (lf 46732801122323) (lf 3391803) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 125356540198966) (lf 4228243495) (lf 4228243495)) (lf 125907571876035) (lf 13134568226422339960868)) (node (node (lf 87421711769747) (lf 3359083) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579666835849238) (lf 138554169589866) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129207314768067) (lf 1126029664986939562)) (node (node (lf 106113677910169) (lf 1089632) (lf 106113677910169) (lf 106113677910169)) (lf 1414164371881812010) (lf 51132995510293) (lf 62129856946225))) (node (node (node (lf 1679505) (lf 3211535) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 92369177608216) (lf 1400875) (lf 1400875)) (lf 105015911309487) (lf 68725987057749)) (node (node (lf 6641530511650192507012) (lf 3178821) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416605737) (lf 12483280954) (lf 35737416605737) (lf 35737416605737)) (lf 1468216364241534982) (lf 130857454583974)) (node (node (lf 6241361947) (lf 3375481) (lf 6241361947) (lf 6241361947)) (lf 31339772813337) (lf 14027432139) (lf 68727060930605)) (node (node (lf 29139809902627) (lf 10200743943) (lf 29139809902627) (lf 29139809902627)) (lf 9224227824150620029098) (lf 14967054535) (lf 1040439))) (node (node (node (lf 1695889) (lf 3162395) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 100066832859176) (lf 837765199746654370) (lf 837765199746654370)) (lf 12953575613) (lf 995415378645057692)) (node (node (lf 12282159251) (lf 3490125) (lf 12282159251) (lf 12282159251)) (node (lf 8855301943827497320592) (lf 131954818023496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 99135754527523827993837576) (lf 15638241481)) (node (node (lf 14832345237) (lf 3359103) (lf 14832345237) (lf 14832345237)) (lf 66524816023577) (lf 6375989319) (lf 132507057823949)) (node (node (lf 125906229469349) (lf 14630469639) (lf 125906229469349) (lf 125906229469349)) (lf 35738221977629) (lf 66526963769417) (lf 68726792364093))))) (node (node (node (node (node (lf 548899) (lf 1711436585126035516) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 15301927012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723570810909) (lf 14564368585)) (node (node (lf 1695903) (lf 3277089) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 119858042454056) (lf 3288703019) (lf 3288703019)) (lf 12953559217) (lf 53332690034767)) (node (node (lf 84626873552489231146975240) (lf 3424597) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12550856883) (lf 14227865684) (lf 12550856883) (lf 12550856883)) (lf 128106595147973) (lf 16712016073)) (node (node (lf 2214846487) (lf 3506559) (lf 2214846487) (lf 2214846487)) (lf 106115288719541) (lf 14027448519) (lf 139104127590573))) (node (node (node (lf 565253) (lf 16980517057) (lf 565253) (lf 565253)) (node (lf 26940786663461) (lf 12080783412) (lf 26940786663461) (lf 26940786663461)) (lf 139100905971885) (lf 1558297154291458122)) (node (node (lf 1234000593027235859) (lf 3309873) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 15906250925) (lf 128654940913716) (lf 15906250925) (lf 15906250925)) (lf 55530505150531) (lf 12986944728738600517712)) (node (node (lf 7969822190145161576584) (lf 3473761) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 99517816152213) (lf 16107044960) (lf 99517816152213) (lf 99517816152213)) (lf 58829979607107) (lf 1630363545496281162)) (node (node (lf 8191210140627843104918) (lf 12482723845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288604825) (lf 62128917192781) (lf 16175194347))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335497) (lf 15302008932) (lf 101716168335497) (lf 101716168335497)) (lf 69823350956079) (lf 1126020867820175514)) (node (node (lf 83418980732527781374738436) (lf 3277119) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 12214845494) (lf 11745452199) (lf 11745452199)) (lf 125907840344261) (lf 129757943210148)) (node (node (lf 120409073885339) (lf 3342701) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841239) (lf 138555109113976) (lf 105015642841239) (lf 105015642841239)) (lf 1679437) (lf 62129722712141)) (node (node (lf 864779649611399312) (lf 16107044869) (lf 864779649611399312) (lf 864779649611399312)) (lf 105016045559963) (lf 12544200349672429617172) (lf 13577312605488242360368))) (node (node (node (lf 1679517) (lf 3227925) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 109961363914776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 864796144030826654) (lf 68725718556701)) (node (node (lf 1237015) (lf 3342663) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 125357211287616) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1646791) (lf 62129454227497)) (node (node (lf 6241361941) (lf 3506553) (lf 6241361941) (lf 6241361941)) (lf 31339772715033) (lf 14832771277) (lf 110016824881924623227781164)) (node (node (lf 55528894308389) (lf 12080701492) (lf 55528894308389) (lf 55528894308389)) (lf 1548349) (lf 14899937430) (lf 16711884985)))) (node (node (node (node (lf 1597573) (lf 16980598973) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 16107233392) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 106115557187741) (lf 14564270233)) (node (node (lf 139273) (lf 3309863) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 131952670539816) (lf 4094042157) (lf 4094042157)) (lf 4765294659) (lf 69825498701855)) (node (node (lf 84628054252200188107210760) (lf 3178841) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12550824083) (lf 136353669906516) (lf 12550824083) (lf 12550824083)) (lf 128106595147913) (lf 132506789388457)) (node (node (lf 6375596055) (lf 1106053) (lf 6375596055) (lf 6375596055)) (lf 106115288719529) (lf 14966972619) (lf 9298240007368015970476))) (node (node (node (lf 1613957) (lf 16913465536) (lf 1613957) (lf 1613957)) (node (lf 26940786647049) (lf 12483436602) (lf 26940786647049) (lf 26940786647049)) (lf 9298023808194401697948) (lf 1558297154224209946)) (node (node (lf 10403111059) (lf 3473717) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 12080627764) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042054213) (lf 12986944727638820388896)) (node (node (lf 32437539397651) (lf 3375461) (lf 32437539397651) (lf 32437539397651)) (node (lf 846777897163571348) (lf 128658162139236) (lf 846777897163571348) (lf 846777897163571348)) (lf 129206509478091) (lf 138004750246123)) (node (node (lf 35736342732825) (lf 13422362629) (lf 35736342732825) (lf 35736342732825)) (lf 7084382990303170461848) (lf 132505178595529) (lf 16175194287))) (node (node (node (lf 7379454313395251101828) (lf 3178765) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521225897) (lf 16107315312) (lf 128105521225897) (lf 128105521225897)) (lf 69823216705567) (lf 53332555817037)) (node (node (lf 99516339626131) (lf 3440961) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 119859250413626) (lf 16040452263) (lf 16040452263)) (lf 8412634141899923931268) (lf 16040927431)) (node (node (lf 120409073868947) (lf 3408241) (lf 120409073868947) (lf 120409073868947)) (lf 855785096552530070) (lf 5436448837) (lf 59930565189677)) (node (node (lf 11208532131) (lf 16912449541) (lf 11208532131) (lf 11208532131)) (lf 105015911276715) (lf 121510330671253) (lf 16175194321))) (node (node (node (lf 385041) (lf 3326231) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 125354526933016) (lf 102815948431523) (lf 102815948431523)) (lf 96716463925156082222497824) (lf 139103053766869)) (node (node (lf 100615582834835) (lf 3457353) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849705) (lf 138551351017536) (lf 132503030849705) (lf 132503030849705)) (lf 1695943) (lf 66528037642313)) (node (node (lf 10537361557) (lf 3375485) (lf 10537361557) (lf 10537361557)) (lf 35737953542169) (lf 15906611405) (lf 132507057873069)) (node (node (lf 99517145063587) (lf 12483354682) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311931) (lf 1777753) (lf 16980599003)))) (node (node (node (node (lf 1335443) (lf 1139548160517701820) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 16912539772) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021045) (lf 136903762026649)) (node (node (lf 1187977) (lf 3506473) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 100067638165556) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 14967070879)) (node (node (lf 119309428007063) (lf 3490139) (lf 119309428007063) (lf 119309428007063)) (node (lf 1387141674337476644) (lf 125358956118106) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 7969930299079227113608) (lf 136905372803241)) (node (node (lf 12819112095) (lf 10200743941) (lf 12819112095) (lf 12819112095)) (lf 136901614297257) (lf 16040845519) (lf 69826572574827))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 13422960712) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1564735) (lf 138003542139083)) (node (node (lf 1220629) (lf 3178809) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 116560447045686) (lf 4228259887) (lf 4228259887)) (lf 97926681115943859833552900) (lf 1603340847951945764)) (node (node (lf 50031738707987) (lf 3506533) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499191) (lf 15301853284) (lf 1499191) (lf 1499191)) (lf 120410416439491) (lf 1126030764565946570)) (node (node (lf 87045020344130017658339344) (lf 14630469637) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638710399019) (lf 1080978823360086160) (lf 1974385))) (node (node (node (lf 9887797121271134814212) (lf 3293453) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118005452542083208) (lf 16912621692) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691405471) (lf 68725718605909)) (node (node (lf 117108525703317) (lf 3547567) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416622121) (lf 131953878499386) (lf 35737416622121) (lf 35737416622121)) (lf 1630279) (lf 15973810374)) (node (node (lf 1286173) (lf 3506545) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 7315497029) (lf 62129722662989)) (node (node (lf 12013854883) (lf 1187847) (lf 12013854883) (lf 12013854883)) (lf 138001528610971) (lf 118761551593620) (lf 2048178))) (node (node (node (lf 9961593105864873607174) (lf 3473689) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 138548666662936) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238511067168) (lf 139103053717709)) (node (node (lf 12282175639) (lf 3195211) (lf 12282175639) (lf 12282175639)) (node (lf 132504104607913) (lf 13422559304) (lf 132504104607913) (lf 132504104607913)) (lf 99135754527527676485877828) (lf 13282196226605859799080)) (node (node (lf 12684894365) (lf 3473789) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 6376005711) (lf 139104127639757)) (node (node (lf 125906229436579) (lf 13422878792) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860077) (lf 66526426865737) (lf 16846119099)))) (node (node (node (node (lf 1089541) (lf 69826438225983) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 10201735192) (lf 12282290339) (lf 12282290339)) (lf 106115557138589) (lf 52233044189259)) (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 116560312827956) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 53332690018385)) (node (node (lf 6789122479188201341064) (lf 3318163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608667668) (lf 138553095848026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560262142083443753096) (lf 61030211084363)) (node (node (lf 14966579355) (lf 12080021509) (lf 14966579355) (lf 14966579355)) (lf 136902151184565) (lf 53331750412361) (lf 69826572574767))) (node (node (node (lf 1630343) (lf 3293443) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678565896) (lf 14630920282) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823350956091) (lf 138003676356763)) (node (node (lf 29139004497941) (lf 3440955) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 128655075131446) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 130307766132933)) (node (node (lf 102815008792731) (lf 3391851) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107957911) (lf 15704506474) (lf 101717107957911) (lf 101717107957911)) (lf 981897982156300482) (lf 1126030764498567338)) (node (node (lf 106113677893785) (lf 15301640197) (lf 106113677893785) (lf 106113677893785)) (lf 1414164371881811994) (lf 1531274456747122756) (lf 13577312605488510992464))) (node (node (node (lf 1286277) (lf 3244303) (lf 1286277) (lf 1286277)) (node (lf 32438747504683) (lf 98966247473176) (lf 32438747504683) (lf 32438747504683)) (lf 105015911309471) (lf 53332555767837)) (node (node (lf 7822122132367603810436) (lf 3227973) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695672361) (lf 109964048269376) (lf 62125695672361) (lf 62125695672361)) (lf 13490512067) (lf 15973531814)) (node (node (lf 2214830101) (lf 3408249) (lf 2214830101) (lf 2214830101)) (lf 66524279136309) (lf 13758980293) (lf 68726792429645)) (node (node (lf 55528088969251) (lf 10201653272) (lf 55528088969251) (lf 55528088969251)) (lf 9224227824150620029082) (lf 14967054487) (lf 2039929))) (node (node (node (lf 1302663) (lf 3195163) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 102265856147496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12953575609) (lf 1135028616763703452)) (node (node (lf 12282224791) (lf 3539279) (lf 12282224791) (lf 12282224791)) (node (lf 12282405043) (lf 136352864600136) (lf 12282405043) (lf 12282405043)) (lf 99135754527527676485877768) (lf 15638241449)) (node (node (lf 14832607389) (lf 3383707) (lf 14832607389) (lf 14832607389)) (lf 66524279021593) (lf 7449731143) (lf 132507057823917)) (node (node (lf 125906229502117) (lf 14630838362) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311925) (lf 53332287234073) (lf 208915598770268))))))
set_option maxRecDepth 524288 in
private def p2458864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x314c4cf87eb183e039c4e58105132e18442f484d70dc2009c0108001131603a44358837121e18145e288ab115e210442288eb126a13ec61c8c2898d704144cb8399183e268a629cc5313a531a6171823e98a704144cb83a50c221fac07387dd1346314c5d84c398dc21c344634bab8c2226444c6801f01b22eac2ea48c7989a26fa228c07708a221844a588c6820b041461c89ca98cf210448285c2980b009c0118c0498c30c04205832c978f0e6c17b848a97870fd41df484b8b521ab2082cbc301ce212c0828bc6979b30942804bc7978e182430689bb136626bc6308bcd135531860138023104a20a46304bcd86c60de44d18bcd133531864e789c70cba16a4618cc310b8d309e482897312452f1e0138023178e26ac41288291376273c4e38c27136619742e389051082248c5fa86a8984f0d5c0138021175217a434287eb09ae1b8438389af0b5213f43568c11985e23b25e3c991131a0d8c1b783791346267c4cd8c0d1762085c2f485e70b260694045484b9786039c01380230042212c5e386090c1a1f9c4dd89b3135e30444d588251052273c63389c6982310dc4e9843f088a269c60889a2978f212c21b8bc301ce009c0128023004231844d58825105226ec4e789c7178e26cc32e85c7120a241c48588411086211c439889112ea22c408888030ffe06a41f38755137e309c3f5848b0dc21c4c16a823f1335309e0128023184d2f1e41489c7104a273c4dd8991131a009c0108ba90bd21a1426b859318c626bc2d484f911da210c49286a70ca226dc34b808b183e268c1108bc690972f0c07380270046008463489ab104a20a44dd89cf13a6271c42586090c1a26cc4d78c678cba16a42e38905108223ac49184f918ce1a9a425c0270046008463589af0b52212c4d9865d0b8e241442088eb124613e435384d70d0a17aa425c5a9004e00940118021175217a434284d709f223a447588ed10962104421897d1156249441086a70fba1e5c328831b1346270c4db899f18df0bfc636c7f30fad31ae013802500462f044d9865d0b8e241c4858843108e25d445887ff0eaa26fc38887eb184f0e7c6134c699786039c013802300423184304860d137626cc4d781b5022221cc43a88771082210c4228905124a23bc2e3865d139e208c4e385a90d5a13e4633c68509ae17b2630cc6113a531961c687ea98c7139c2f44c619786039c01180210bd2135c27389af18c204440da89ba98c3009c0128023004221cc43b8841108a22ac47784fd0fba1b8418d89a30fd60e344cf4c5f829e0f9262ec77d00d52266424889898b71da43e9489392c6224a62ccbd3125d315e0d282cd08c931565d8838d0fd6314e36985e89787039c5e14c519892200a627cbe51759313601380250d71312e26486c498431e046104c4996c222b2623cb61120d31162298c109887086c36c4c418d7230fe6118890987b139c36b4c3b84362fa261cc7d913a530de5e98920986b0c7c615887298670b340454c31920e1abc617c843124930b64668c2b92e622aa614c5a9138d309e18d899e984b23ac611c973126130863c1806a983f1f744e94c1d92ce21e64958878978726ec2ff85f51785306e421896090fb25ac43e4c1992c2258c4674c178e322f5a43fc96d10fd3056183841107bd304e5de850098230c1c1a74c0f899601aa606c2ff071a0d3a605c3ef10052256422889498131a5429d8648980f1e1c0354c058cba171a601c1d104fd30061c7835297ff13b42f64bfd92e625c25fdc6090fd52f361cb821b0e120d445e684ed16b12fe637d87ea97ef1fbc3224bf58d0a179a5f9c2ff070e0d3a5dccbb904752fc634b85ec97df14f432448b3909222ca5f6c42300d52fae4b988ab06352fa617f838906a12f9e423890a97cb170c5f1c93512aa24225f0c31b17bf242c5eec92b11612f6e4758bd992e624125ebc3a30fd52f565c088ae97a725fc4be4bd192c625425e7c65110052f364c6801f17970c2c184801c97932f144cf48bb909622ea5e3c991131a0e4c1a9845b08b2022a5e2c02500460c6a5e1c9b3135e2f062738bb297732ee444a4bbf8992147a5dec8971777211c4784bb9908a25943f04bb789ce1b6a5dac85f11cb256c4724bb38c0e17a25d8c2ff071a0d425d7c3f5062d2eb625786b8975703641d28825102a19e433b832f066a01ac182830303f2175c00e84bb009e0494094819503852ea630485e6974f0acc1334ba591ea25ac46e4ba38d921b1c2b6877f00d52e8636486c70ada13325c9c59517252e7e13d873e973b1d0c3944b9b842a1c2436d4b998f4e1cfa5cbc74b0e4d2e563a58b6f0e4e25bc49ec97f12792e4e168808a9723158c3234b8f879a19125c6c26b07c12e2e53680c315452e2618b81db0d952e1e05b831a970b05fc1ef4b83829e19125c0c84512692dfe2f785e496fb1b2c362871304012dee339806a96f3076c0ec485d90ba214602b883b9076214241ac83500112dde29e873c96eb002402b883512d6213a3bcc7790eee01aa5b9c30108160f7a5b8c75516df0ffc4004b6d89ce17925b5c4af15ed2da629b849c96cf002403b883912da21725b2c85d00ed2d8e09580b701692d86421897496bf126439b4b5d81ee17a25adc4e716b3086c36d4b5783de0cc25aac0d90bad2d4e1b88ab296a32acc5a7c37b14f92d361af83651535) (q (ReplayFast.packedGroup 6 0x2cc0a84bcb932a276c5e54d8780f20164183830b02a1361600c84ed020217b26c1c2ff0fad360625785c69aff26544ed8ccd0fad35f61d3848a9ae725cc6b94d3780b2017433e8d371ae1358e6b788d09a6f35f46b18841101a296c4ca89db175217943ee8a2b09da03f469b4d7d80b201743404d7b813a026c3a0874b0fa61e9c5254d798fea1f5a6bbc6fb0db135d630187e0977f1c445df4d7392e21ffa6b8cca314a52efe04e8097177d35be4aa89529adb16a427b4d6b86021f5a1c0c3810b7d35a618287d697bb07f437f86c89217242c5ee83189acf1bfc362485f90be01da6b2c6f90d89358e02c805d0cfa328c3048a5292c306d435489610fc124a649589289ac31d143ff4d5f919a11ca46ac019029e23526aec7430d6d32b61838cac9ab714f45bb83d90c91356604c8097074a185c4824d578666076c35b4d558e821b1a6a9c3e7100535461fa88029a9f01e44ed8113015204026a6c97b11660c5a4bec97d12fe25326a4c6e11a921faa6a5c30107bd352641483a9149e288c3798d399a4228da482c0d90251210669c8a5b120a1a1432587d90fba294c51586091a4228dc69e8a1f14ae290c2ff88410e021fac414838d1466289c0da8d4787fe351635488031a872ff4491484194ae290c52785a90d4e248c42089710ffe1d5452386fb1a831fac69fc393106134f604c809701ee34ee1cc81269a73241403e80790cde1a6269bc01d1a6b0c243eb4d338b5217f43534d31860e0f72686c0b71a19211e42389289a5f039c2f44d2d81a60cca695c0f711e1343624f85d699db079c35b49059a1a24146768a4e9a53184450f490580ba016433e86331486296c51d86850c96349c5158905146e348467449058be234544918841120a1f6452985bf093e12bc52386fb0fae33f436482ff1a15349e3ee8a5a9a4b1d0435a4bb5976a01da691c8251465348604e80971a3f139c383860d0a39347630687ea9a3717d468cc1b50d51345e061831a9a2b17c42d486a6916b258c45a4d1383ce0c5c5ea8bac9a2303dc1c881269a1f03dc0934d0d80ba0164341484799c2211c4ab4d0b80b626540e982009a13047408b80b4985f248c3544961985e2582683c04303ce31a2682c2e30479340e05b80c3065e289a680c2e30f8133fe25785be99fb026c04b8397191533ee337864098b3316435b4cf9879a0542421c843120e170267bc609147533d60d586ac99e7087c36f4cf1843e1b6a61bcc37192533be2a0864099db296c675c82319d31f6452948d58a821922424c84911a9339e0da804306f204425b0cb61126533961c682ff0659338e2d487be99c316a43e44cdf94b633763ee8a2a99b71f6c515835706f6288c04d809704360942113c22708e133665218cd78cba1ffa66ac65f0b81334e325849f0bb133463a58800999f0bfc6564ccd86060c1400e4ccb8e9a12c435a4bd197a221d2664c7f107b9331e3a186e30d6933160d780bf021520e64b688389987139c28c4cc1836a11e242ec85d00ed32fe149828d08f132f60d6844308ed32ee1d1825a997302fc18c4cb787d211ca65ac37107d20c5a659c64d0b7d32c638586d6909f213c02b4caf900625d442188ad063132b63ed8a2a9957086c6424ca981861702653c4af0d6932961ff831899471f6452d4ca1886e0f7241bcbe50d6920d641b8834993f0ffc4014c9d81860c6264dc6b517c616fa604c7f31811326613082650c52189c09981370a4e148c5ba4c9783ce324464acbd50d6d324e21f88209923030c0f38373063523d64b588f4885f12642af84d2885b10bc032842c991f02c40804c8d871e322e10d825897db10945f64c898ad215943624c878f5e087436c4c85871e0d32455c4ef1155320e0a08642990315ac2664c7f89da31f436b85ed0f5e1eb407f808a98fb006c27686d70db61ebc1114c7b8c1a2bda63cc56b09a52eae5d58c7715061b9c57c4c778de61b945454c7596061bb459b4bab97562cc2639c6e1005a00bc4d886ed0d922702638c37300860442635c60916252eae57e86ed151d2dee3f78b490d122c724c5c67516f524d6210832e9263139436b48f18c1617a2477c2f304b5231e3e586d6916f255447748ab8f5a1b5a435c7410d89211610586de8c0b087c1a8438197b2257a19cc20b0db103a61058350800318144e5800106ae039c01380250046008407486e10fc60e044d58825105226ec4e789c70672268c62289a707ea0c7445588af108221144758935118e26bc2d484fb0707135c2f4438186da1c244cd40e986ae31aa000c605020a00044c58383067203a41c0886b12d622da1c1c9cb0c0a0d5c4cf8c6b0dc204140738025004200044c5846b0672268c0748c0d176221ac1058837116e0e0c1128c71138e0b8c11c8891112e2104423893111e2231c4d789bb138e04144cb8027004220c45d589b30b5217c428048c78dc21c444634c718fc604144cb80e71322263400f8715009e049c0928175032e070a635c105132e314e30887ea989b1b1440885d098531c1c3f546059396314c4cf8105132e039c3088c6b0c0a009c0128023004217a43f584d70dc230a44d784fd18732fac4754605939631ac08289970c22314c4cf87eb0c0a30a44d785f1137530a6370802500461c444df8c4d183f24d4422890f915e0c6a302c9bb139604144cb861118d6) (ReplayFast.packedGroup 6 0x235200ec9c9003925ae4da896a92c726b44b1495b934a256a4aac9d112a9252e4de894a92572734495491f93aa247a48bc9c5122d244e4d889129223268448848ff933223fa47ec9c111f923e64ce88f891ef26a447b48db9372236a46cc4531829022e4ca808a91af265446c48c99326235a00fc01f119100e60148038809700a4025404d80520132022c08f0089011e0478046808b00c402240478062011a045c98f0115005600a808a8027004c04540118022022a00eca0f003925ae4fd801c92c727cc00e495b93d600724aaca170039252e501801c9257284c00e491f9436007248bca0b0039244e4fb801c9223279c00e48ff93be007247eca07003923e64f1801c91ef27bc00e48db93fe007246cc9db0039235e4ec801c8103020400e407f80fe007201fc03f003900f601e801c9193263400e40838106007201dc03b0039015e464805690df23244374077923e01da004c91f0011230e48f88f890ab252c42a483f929620fa41ec95b1079219e4ad8866917b25b447b489d92da227244dc96b1135222e4b5888a892b258c24a40a792e6029a450c9731225220e4b988bc90f725fc488486591ae230a431c8d710f5156e495855a90b324ac42c416b925605aa430c92b122d0a664aa82988b0723fc2c1455b91fa156a24ac8d90929216646d84948533228414c416b910605aa053c865014d01de431807690ab218403b405790b2015a429c85300ad20fe42a8056801320fc004483d907a00225cfc7f5173d344e3768d129b0f1d546c34c7f802a31fa63ec01518f9361600a8d849ab71fcc6ad4cc586de33126e6c03f1b9937561848dd49b7f0e446df4c158fe23052174c09305d10b9e04982e6836f02440db41b9812206e2063c023018d032601180c883d700940f540eb806603aa106c0350419083e01a820e89bb00dc26e44db806e136a25ac027096912ce01384b2896f009c25b45ab812a16aa022c0210089011e0108046971f1f545c74e2f8e2234726f8c39f18c134f61cd8df099fb184469e4c5b8df2316a640c02f1901323e3848cfc98f300bc63c45b78076323a268c09d0b6d013e01784d0807300e402745b9813a16e22d9c09d0b6516d604e85b481bb00ac06e40e18056038206fc02b01bd038e01580e285f7026c17d42f981360be20e2c0990389012e01c804a838f02640e3404d807201325d3c287174d070604c81c0972700fc5c9410180760402111c03d0445133601784cc81cb00ac07242fd81360bf2104c02d0411070e04c81c296ef1fcc5bb44d3805e134a267c02f099d135601784d4840f00b41034203805a080a102c02d0409080601682009bdf02646f74da78abe369a716cdbd164110be017842e9c571c4c3f54e29836a0dbc2394e2782fe1a0c712c0690869388e02481269c4314ec3204e1f89de1b7a70ec53b0f621cda70dc4970db5250e4aa89429c3301240944e178416135c36d4e1583f6096a709c317115b258c456493f92e624fa708c7dd156d383e3b987370abe1b12706c19f07bd382e3b6876f00d5382613983dc90b7216c03b4e07854209fa702c48b03521aba701c4ff0a02123c25b4e018cc6101c401485780ae247c42b4dff8e8a20026fec6511609254e4a98955124d377e6ef87be907320e40044dfb8ca23582172c2e51077015c41d88a491bf256c46f4df9816e0c626fbc4d70dad37d632887fe9be7137c2f44df183fa31826f7c19302da07026f6c49f0b36145a6f5c755100137a64148b0c9bcf0c1c6ec4de589d217926f1c539093937863e08ddf900237765fe894e98bb131c362478b8efe31723c4c78900d21e2a6edc7f30e71376610d834c9baf1b9c6804dd5843e0d526e9c06700ca1e32231c1a1034a2ea2230c463010a11826e8c975124a198c40181610d51373e086810b036a2a240218af69b9b117c5c94dcb87be0f6c3fa82cb04fd372633c867700d5371e242847d0699371603380690855370e0d284649b830cc4196817b01bd36fe22d80f3069d36f63fb8adc9b772b541f78ae897432e846dcc02f0d91326e2f88c9a9b6f07c43634db58b7e2f6e5ed84fc986700f46194db3805600bc2eb4db18be233fa6d7c2a5085536b630485d49b5706842f6485b92d6216a6d4cbd5062d369e24c85409b4b2c743098af49b4700ac01785d8929325ac4a44be38b7e2f8c35c4da197b616fa6cfc74b0ffd367617187c8999b26544ed8ccc98b7027404d87a718b52efe3098bbe9b371d542578d998ffe365e62385be920f258c4834d738f7e35cc4a74d95860e1f5a6c3c6e50ffe2d8435b493392c624ca4b8cd37108201e44ed8ca314a625c43f78d950c22361c2f687d7191e0d243f186da9b0f210469b89710fde1f5c6c38cde9b2b210469b8cdf12e21fbc2f28d870fad21d64b188749b0f361c5e5849b0c9136464148a3292e325c466f4d498fee1f5a4b8ca571946294c69b884100b201743258a430d0618245d485e501fa35244b88a5a9abf1c343f5497194ae182469e8a1f148628cc0da8a3300f601e44ca89db09da2f2c00e87d7043e1fdc517846518160fbc21f834d12e20d5c4b98d5e9a93182469e8a1f09ae0e4c3f588291a92293c6908d910bfe28da6c9c7f31495364669086fb0e1228dc5238a230b521d5402187ff1b1f13fc4ba88ed92c623b26c6c60716d9362e3ef882a9b13))) (q (ReplayFast.packedGroup 6 0x3f1642988df1c053f0e30585d49f8319bc2ea4f698fda3da24c6c61913193efe36386cb0e2213327decc491aa13eee1b98c9c9f7313242eb4fb785be1d743e04fb58de613fa7cdcba91b5a02a47cd4fb38bfe13da7d8cd511a861a9a737c0951cdd3ebe3048bf89e470dbc7914fa980863ea27d6c70718793eae30c8c289a7703dc3088d3a9f533bdc27f84a109b93e9e185830912c52db63068b6c9f4b21ec4904fa3887e3a5e1f48e969f4306ac42e4f9f8b0e16d27cec6131e7d3e6e3048dad0ba23dbc06e84970c8a190c03387f30b1a15027bccf790c813e664128ac49f2f1da43624f958d963e4e4b6873c9f2325b43634f8f86161f5a7c6c5a91f013e2e37c877b0d8d3e0e3298f829f1310fc7c3c3e91c513e162d287470f7d3e0e09986289f031bcc77b4f7f808613f27bec19f01693dee7b786469ef3067c3234887836e21544434f778d5a15443544f7584421b7a7b9c49f1ded3dc629087369edf05bc05580dc9edb220c4664ed1808613fc76885009d0300dc0188e8113e93dae37e8c3c9ed31dc440b4f6783ba0c6a7b2c7710d9532e61f98cb89ec709746ed43f7904e2bb2145c3f710020a2c1de4f618f3e3a2a7afc43f1eb13d762ae85b29eb712842df4f5987de3d5e0da84729eab289c0088015002624427a9cbfd1aa137f632e8dfc9ea31b8436346698cd220fc48c4f4f802624aa7a3cac31e8e29d27a6c97912521aa275cc6611d713d263058f489e97167c3564f4981ee0d3c478835306120c2c2e8849700793d1e3428ec89e8b02dc6d6410580460084082810c9e8703dc0924f41916221e40864f3f8992174279ec1dd16e93cee26185d09e73031418e4f378c223b1a79ac0bd0b813cce553879715513cc606081109e5f1c0c61e4f2d964e1e5c5924f2b9dd23b4a052c0a501d51a96458887917ce22bc45b80c30bea010c2578cff18e21a942804f29893e1b22793ce9309da2e82252c85b16ca217c41e884f1dd21292792c1d504f92fd60738bf49e470fa47834f2195e210e4563490b9216170278fc3090616247a78ec0f718c53c6e78c821f0bda1a5477e4c638c1e318a78cc21f09de3bf278bc08f012608fa78ac85b16ca213c77484b10b8d129625285be9e27127c3654f11945633f450f4f0f895e1af2786c9c10ee21dec4e2879713913c2e5988797165d3c26574879715d508c63df82310f893c1e0618e291e0b30b418c4f0384e2376a780c3f31dff031418c4efd802a004401e4efb8e5215343964ef98ed23bd277bc0430a013bd637c86c69de71d5c2d387be9de3079c35e491b80ae246c3354eef8b1e369a776c7a70dad3bae24f85c29dd3197c32d88509dcf22dc43b4ee597be171a771c4af120e16fa770c0c317c23b4a76fc6fb0d913b7632d8eb89db71bb45d64ed99a2a29ca76bc6fb15cd3b562d485ff0d4d3b4e2fa8ca89da3123c26e4ecf8b521e5c3df4ecd984630ac35c8d0d06353b2e05b85d69d93182c763c0f70bcd3b1605b8ec387d20c62760c1ab10b6237275fc60b0ba13af60ed8cb49d77193c75cc5a30d4d3ade6c68bc1187a165c0d186989d6b127c759c6c90d8a0aac1004eb1991216ca757c3911d5b03dc1a743f187e23aae0f18316839708fc11e81cb041d3aa617189729d2b3a9c2d48e9515813a9e56f839315693a9659c85a915f53a8e61385be9d4322fc48a8c9907793a7e24f81db0d913a7632685c09d3721244c44e998e1a1b1a74bc2e306da11c274ac39315d53a4e37d86d69d230b8c6704e8f89861272746c5870b653a2e16c87c69d13113c226885c9d0f20ec174429983ca0fac16e826105313a1609b8b749d07219c4294e818b5213fa73fc09501221ab251fca3f002a004400988da9cfb21ec49e8c990e510a663a782989cf706dc41f88869cf30fa44dc4b7b96f62ca273bc5d7092e17a273acb290ca22c72739c5890b261472738c43907de11c2737c5a70b422172288c5110a261f4a736c0db083e0cba735cabf0e962af2734c37f008608fa733cb2d0ca22c82732cb370dd62a52731c199038139863c5806b09961b2a72fc2cb059e076272ec21d0dbd396e13d8e0b0e71396670587369caf02242c78e558e7e25fc13e4e538e061b5a728c5930b1e1272727c03f007617a2726c7dd14c1392e0da86aa9c932c943288b18889710fc2258ab29c87390c723cb3f0e962cda722c19f02a1390e35a8b369c831d2c35a4e3f8fba2ac271ec6b511f9285e50b8b390e962cc26dcc02d1b7138ee2d4804309fd38e6016802b066138de71b8e390bfa180c5364e3995ee18045334e37965229d42ff8afe9c6b12ec28b4e338dce1bc45994e3186061f5a60ac32f066a0c0c1014039812e00e250dca1b14fa0d8c52e4a1b86f20d845304a178e8a1d545974a138bae05f42e849e3908219b44f14a0f81fa0d3a505c8db0ca2252a4f7c499097e27ba4efc017060a277a503cd510ffe1d54552450b8db21b7c285871a94070fd43aa89e713ff312440049fb862200ec01e835293ef019c0a849f3807e00f436f49ef8e6e25fc3c9496d83a225b24f5ca5f07322a5a4f3c1e7175d278e318867112fe01aa4efc0d313b70cc419782a90405276626785d093a3184c61449b986da26560f38316932714f424e498f8c26263638887ea92ff1cdc150873e92e706d41bc847892db0a7410048d58fee) (q (ReplayFast.packedGroup 6 0xb0c17e50b1872203dc62250af9f9e2734017802d1dbd42b617183ff1bc142ae3f2834ca1532004853cbfd11994296031802b005a428e20b8332a143195c401509f8cae170284ec2e30b521f1a755c3fb1d55426e1468470a13319746a848b584f20f9219ec85110d9089e1ac897512f622b445a8849062e089c19e5097919a2ff464f509585a2119a849c7ed0fad424613f83e29e7b078c79e4eff87fa3bfa847c1a9024132de1ac8439196d423638487eaa117095c4ce508987fe030c32e85f51215419683289bca10f25d464f4d818bf23602352c0c30d4942160f38d86a107079c76d50818f2e2e7283fc2230dbd41f63d0885aa0f71b843644fe1880a3f8283cc02f005619bc2ec48c5907e231283bc6650ffd11ee198847b066541d62488528a0e7030c80e5071890e0942837c40b07b941b6007800d0016192c3208a0aa0d70b1417d43cb879609f2834c2790e714196007800d0016192c32e8da312d5018e007800d0016018c830c92b1f9f1f644ea4fbf8f4e3cba786c1a5033e0f825facbbb11a5018e03189a105fe26964d287dd13a9018e007800d00163f3c4aa882500c626643088f0d0fca2fd2786c05f005600a482e4db981ea070a5fac063133218444ea87eb07321f744d24063a09226d483280630c1a1f8c4d88db9095e2702031c00b001a003c7e789551046018c7cf891280c74194005800d001e3f3c4aa89bd209226d42fa8825135a06d4061836f20c22754411801d00c600b425785a913822fd47df89570e823c343df5065801600340078fcf12aa26f482489b50bea20944d681b501860dbc83089d5104600740178063005a418c4d885a920ca27047df86c90e823c343f187bf17ea255a832d049136a002c006800f1f9e25544118825135a0dbc0619063136241844de90650fce1f8c83488f90d4b079c352831aa0d30184014802d20cf095c12d82c105f9419682489b5001600340078fcf12aa26f42fa80c3104a26b40da8823003a0dbc83189b10b5230c432590610faa2fd449b88b106320f9c692881697eb21e4494810b17ea1ab2831c60d1f3f1c1c7cf5061801e00340058fcf12aa208c00e86e11b72270437289130c1a3e7a7e7c00f001a002c8308fcf0e0e244a7e7d06320ce418482489b500be00ac014800f001a002c83489c10fca26f432e85f120ca030c4cc8129024a06a40ca81c3105200743aa85a91f9e1ffa834c6fb20c1419625785c7121a22cc18d81e720c9419e831835720c2419c4cc8f43134a0d6c8324f43805600a47a1506786e64196384899ca0c71f8c830d049136a0c4c007800d001636e44e0906106ae1fac2f7860d0c2226c447f89bd095e0d741b780c30cba256c4b185c7060e20a448389a9003a25d45035061805e00a4830860d09ce146a830cdb9138241244da89b1095e418445788b117022f9c8319065133a41a43f585ef20cd41a682489b5001e003400583ad11fe17e4833c5c70cba26f2832cdb9138241244da89b1095e079c63986b8a0c726c46dc89c1209226d4007800d0016030c4cc86110fd60eac1d689ad11f20ffc68950619b72270482489b5001e003400590610186266430887eb07560eb44d688f907fe2652830cdb9138241244da84af0052003c006800b005a0c6418d83ff03ce258c4ce83a904b626f416a82f70cba17c400e85c70eaa1b944848d6f19c127fe4ff8318a0bf25d4400505d8252049482dc19503853e7e017802900c6146c7cf851ea0b306d46549057984e1aa282ac1e717c5350e1ff86af1a862022829c4af17c541463aa801ca09f1c643f544b1896212a45ba504d8f623952825c58f0c8d41263048db2a08f047c0cc81c2a08b07a435b50438eea1dcc0355041874a40fe06c832e8f23019c0328790a07b1c5428f503b884e10a40355039828e191a81bc3df053e0f9281ac5d71625381e6a583e30592381a819c1fd0d8d40c617186f10f8d40be0f38ff4a05b1fd43eb80ad061a00fa815c6e70f2e1ad4814cdd7204f308c4a75025880606bc23c44b38a9612ca811c1fd0eea1dcc196833102f601aa4a5ca43002600444a55021880a1d84400501f871a0d322bec03710a215f280ec3f50cae242a80dc19b020115f62be901983222d9280bc21b072e095a80ac0b90631404e2518b74981f17542eb817f181d39563ea8e54a023004c00a803aa01f1e9c36c500d83b62eba805c4cb1ac9402604a808f0a0228d27a8c1cd051209a27a0c6e3151535560ed8f508043076c6aa4001804600840008bc51e82265a803c7550f9140163aa87bea00725bc43d862690cb21944bd500186de32727ffc5071ffb125c2674ffb8dce079c6ae4bdf97be170a7fcc09501261f1a603c785180d3fde78b81e714893fd649986b6920308fc11d82b505d116ae2d5805712013ce61f98f389fe71d0c35a4ff186ea0db45764fef8e021faa7f6c3791ebd3b462ff8ed09fd71f8c3624fe98cc60fe44014fa18b5217fc76a8eb90d5a198c7d04fe7896e237c4294fe585be1f227f1c9251ba23ae44274fe18eba20027efc6a71a861ffa7eec6fb0d8d3f6e1bc81b508ed3e463f687710dfa3e4439c4fd98ba23f5e24c8fd58abe133a7abc43f1ead3f4e37e8c4a9fa320a45a24fcf9a861aba7e6cf4d1aa13f2e424892c8b4f169c2ab87be9e27076c7894fc9816e17627e3c6070ba1) (ReplayFast.packedGroup 6 0x2c8114c0f8016303a683c00b205932860058f4898e7002c78c4c2180163bf25f6c00b1e352fae0058e6097c3002c72d4081801602025d1c00b1cb1278e00589e280ff002c03f403b801600ea4fdc00b13f5020e0058082807b002c01e403f801600fa4f9c00b13e52df60058dc88f17002c3c54b758016382a4eac00b1b8127260058c20938b002c5f6498b8016262a4e0c00b174526f60058b7c80d7002c035477980161de2023c0c3036a3f3c0888f2b109a011a420c7d50c8e210432449b582fe05cc1f049b18ada133a4d6c00b007600fc2f649a9880226660058998934b157c29f43cb853e0f2a4d0c00b1c9d26663048e4e92c705c40a849118f2a1b7a47bc29d04f920260ba848a89e715dc80c440192561f6448f42ef865e0ccc1d1820281170e24101406387fe2022030c1e503be2dd2016c38f08a6379a014c1e10635003e0618bea801b03fc1a7400b8052003c006800b005a018449585f3137901860168029137a26942fa8999073242f2016c00b001e00344b5802d0051017e7de8bae805b17bc6d94029934a003c006800b011600a44cc839920c100ae3fa87b320d100a604589a5005226841c389ad20c6022c4d2802913420e1c4d6802b214a26a46a990bf001e0034005838d125642bc4e0838911f21bac3f0896910924304239402b80522684031802b005a2754007800d0016255404589a5005226841c390bf071a24ac85789c1071223e437587e112be2ff4668891700c6018402f802b005a0ccc6bc8430805f1d8420088008053002c007800d005e25ac85789c1020642fc4b189c912aa00a44498c1b1222002c007800d12d642bc4e090b911f2208c00e86e71a0e244c3098f9e8053258c014800b001e0034017896b00c6040c4e4909312a900a6005800f001a00bc4b5896309e60f9c1f488f72092002c006800f020600bc4b589c912aa1fc4467846b0626022c1d989bd036a20cc4d2821b217e018c0308029001a00b4382825505aa0bbc23b827f194113ce85789c1138a233c005800f001a040c4b1846b0626022c85f8be1003a31cc49583b30dc6257c4b38c2310f2331c4de89a504362494467800b001e0034017896b217e018c014802d036a38a423c843705aa0d5412a80e70e16043c4d884f3136a1aba639c00f001a002c85c88f91d5226f25f0c00b001e0034017896b0206258c4e489551046233c081846b0626269404590bf005200b41d9821b0e0a095416a906308f127262358313011627245f0897516dd2f86045831308d6272485789c1217e003c006800b18362f84488c92b0fc21ba44884be1a15e2704007800d001642e447c902f18e6184c6d946e38dc61f824e4d0af13822694007800d00161d543a589c9122e1e9c5f090658e0a310a5f0d0490765258e007800d0016022c4d2896307264182017d0af1382022c85f89a5001e0034005802f12c60e4c1c7892b11f21bac4cec7e112be30ac648402f818642bc4e090bf133a079c5f080c3005e170a5f5c4af17ca420a017c99d08d6022c1898103044a0ecc3f380c3215e270485f899d03ce11ac0458313020608941d9800f0016003425789130e0e2fac4a78891005e00a428f859b20da27244de908920c941b685789c103ce42fc17186e70f8e08dc19cc795067141964118954933b2674007800d00162694045839720c1418e0da89bc9f9f0fec0f4831e9e8703fc71cc6970bcd368e4b28d6f1bad354e1f489a100c600ac01689d587ce0cca4e6c0ff06a9244648986071b65022e4ea891101161f6483189cc8117022c3ec8829139926d63258da2922326c40458fcf139a20a4005800d001e022c41289551c72244485789c1217223e400e81e720ca361a47fc4a30d7103a607380e8821706d408548db97fa354a045c00f001a002c83089bd001e00340058f4312aa208c00e8e391222269404589b5135a42fc03190bd11fe030c0da88db124a24b443a88490216039c1a7843708ee0b8c85d48db935a003c005800d217a23fc0da8f4312aa208c00e906d00c6002c006800f1e86255404589b50c9a236c83cc7ef0fad41b60178029001e003400586af0b3616a4489860d0e0e147a7a1c00d0016003c71c8911011626d44d690bf217a422447f408ba092022a505c44910b9022e007800b001a24ac7a188ff135a26f4045800d0016003c71c8911217e42bc4e089a500c60d3c1a88437141625541ff8e29119e306c3f086eb04362672045c9bd001e002c0068f4311fe38e448889ad217e42bc4e089a5005200b404584370696282c4aa83ff1c52233c60d87e10dc21bac8454a0ba17e42bc4e0800f001a002c83c8db31b46236c303864b13621ba4505896081172694005800f001a38e47a189bd01fe23fc4d681b520da259c494808b12aa41e46d188db0c961aa4505c68913a9022e4af8bfd001a002c0078911135a018402f87fb086a022c5058c9ea0db42fc85789c1134a018c3f086eb1bb22672045c3ff137a42bc4e08063001e0034005895f12d22ff44248cd11c52245c3f990c111ee0f7413c808b0a761a548368c9ea18310fc4ea4f438c163d0c4d250bf86ae003c006800b1f9e273471c8911217e23fc1b990baa17f3f3c4e68357217b26943088f42a17742e44ce4e3980c638e285cc9a5005200b480bc709202d42de32085970e6d42d61a585eca167)))) (q (q (ReplayFast.packedGroup 6 0x28ba899c07d00f601e465d8f5513b2291c3898bbf1476290c1ff8b6f12ea22b48998357075a422450f51338136026404b825b04b2076c18e831701860d6450f8a2b0692047a898ccbb075a44be30890f8a25b1c4c6c84cbb93b2291c389809b012e32ea895c0d907420cc26a6c3ff1a9933765e58cdc977f296c5df87d914a6323c66e4cbb83fa32ea894c3f5100143566d680a91751364630b8d59875a1faa5dfc9d9148e288c6ac86e1177e294c37a8a3709ce43525dfca231ab227645238bbf146e1bcc5278d27145618245fc83991b2135666ac8d70a1ff075c1114d598c123562873c0b710f204426acc9d9148e2fe41ab8a4313b2291c5df8a371446356450f85ff008602344c88d91149e16a48738a33036a0b8c6ce895112ae256444988ed1252212411e823f1dee13fc35786ad08f211dc81282bd052615542be50e78726337a7b9c8ed1ee640426c8cd9114b643fc8738a26a1ff287c52181b506ae27645238bbf146e17fc511804312e22dbc4ba88751e8a04426acc97100f601e403e8d590c2e3d548948a4f105228cc5b783ff06da25d445690ff0ba944a603e807b00f235647aa861713b2291c5df8a37148616a48948a3307562fe2894cd9d129e2ff45b749d993b2296a893c3ad2119449624d8e549b530d6c0f38da91de1448e0e88202918b105c40b4409918a1022890c27b0e71447e1ff902f20bd446e5ec85be8427084c1a64d7b88e611e415b82e69a9f1d543ff4d23895e197485f4d21948602344c886610cc6344641f8869019133de32e8cfe99d302dc1f3832e8dc7180437149d993b233a25adc469091527666908a371a4628ec5ad8a3319ee2094414911b14ae293c6bd86e500fa01ec03c8f5500ba1ac44b889d90132025c02c8dad202202dc06e849f020634447888d4f1446079c778911d86b6307a88dcd21146e2d6c5198829149e1b9452185a9104a295c6bd805d0d6225c46918a3b19ee0e7c6ac87eb143e1c242ff8a23008636b480880b7093e133c77b84ed11d623cc47685e91846218c4a880e70d7a3384116810c99ef348c67b49d98032276269cc01901b9348e5218d2314ae35ec32e87ff12ea241c69c8db11485348e5ad8d22a233209452b51178dda010c1bc81b505c616a43568925124e224c4768d6f047e3bdc3598ce0911b223410751158c2e3fba887c291052e11e2883c5590aa61aba7a5c68d1e952d6e66e910716b6294c6478d2114461bb451b4b5b8dc21bac3748a2316b628da883ccdd066e290c235807b00f21f6452989711e22323c69081b5144628dc1bc85ff2226443c2329115144e0e3488b8a3b00f601e403e87d7220e442c3fb83c912ea295c51f8d03120e427a88bc38d0c12442c7f78830a22b290c2ff804303ce1a9451d8dad0c123b3405b88730221444e67e8a4300f601e402c807d060e0c2c17f8a2f1eaa037421f8f231b5a28ea887ca4319ba0cdc7888d21146e17fc6478a2300860de40da86b100b6444c073810f10e621d45fe88cf220e28bc8878f891eae0d1410f8a2707ce080c19651138086290c03d807900fa30341aa8f550416079c352823b147622443048ecca2230dbc8445107a21636548838a56a21f290c235807b00f228bc2328f89144e443617f901ea2171fc46ca4d7b8eaa293c3808d7aa2131d2c66886b707ce076c1965107948601ec03c807d0fea1fdc5258a3f0ca2367a882c1cf0405440e3ac884e9a9f25c402e90110c1236b426784970bd2353c84651019a42294a87fc0b70632036451350fd9bf236b2877c85121dd27be26189eea1f7005c0a844038806199c40146658cca12ac2df50f98132025c02c8129024e02a407150f787321faa87ac7f51a950b8616d82e0a1e7053c878c7f70c8943be4eb808d088e11245b250ed83ee0cca875c6f300860de463450e9893e1b12873c38d19b943964c18981120e2ff42df87ff10d7127c43550e3993e4386623909ea1bf0fbc40045778aee16043df50dd8a7a190286dc6ff16b1436619880a913a9435e0d586a89a6f19bc69b50d5813a025c2648518a1a7053c1f150d18e961ada867c75f0ffd047608e80e4a17f1d5485f86b49b331d146cc50cd8cae1ffa865c0d30bb1432625785c2a18f429c23950c58cba3582653c6e5194d430e0a78646a18316a425787bf204e1ad285fcb8112ee1ffa85ec3ff13fd42ee1838d78980703642ea42bf88a60e1c03290b902de05d45b983db09161fd415f8c03065942e61c3832ea15f0fbc5584e5b8dfe396a212c4250ef1325637681e7192a39e2852c41706020f72845c7430e4d3f565af8fd4a10705f4640906d8032037a834cf6d0779418e3fa827b0e79410e198832d02f6410a830c301065a412e209841500d541261818331065a1b1c364817b0ada410e156806aa0771c245eb502d87460e94025502385a211a404387b4994f1d0c65350198d2e052c32250118c1217427dec56f02fe01aa7cfc9330d713d263828f2b84321b6278dceb90d4e1aa42cf816110b93c665158013002200544ad4efd9b1a2f040d1810093330c0c18289989cc30c1418189f305fe0c0472a85630932126c36b86df04462f7472dc7050f25396601380250d7921163ca88449c9f412c3224e0b984e17026e4c51319010b86170885c8017002c81d4dc180164042603c00b180d36ce00590429aa7) (q (ReplayFast.packedGroup 6 0x233443a88ad17fa04440878baf1006028432e8d2087971a2432886a9124a248c490889317fa2f4c11a880308da208204bc09900ba1f7c417405d94b633ac02ccca314a601644ec8a47057201742618097013201ec03c807d12e21bec36388310fda1fbc3da86990db2073c86a88d680b7203c418405993b2291c15c805d0986025c04c805b00b20f2c69b881710661bec36387d71afe074c215830f11ad10ce18687d687970264418405d94b6290c52785a9057228ec2f8805d093e290c03d807900fa210452b83cb14961fcc2194841948601ec03c807d0fde10ce5ad8a3e80bb0ae402e84f1099a126400c8a43147617c452d8097149e16a424f807b00f201f45ad8a3f177e292c1e58a5708661f5c03c805919f221025dfc07900f601f452182b9093e293c2d48a5b147617c404b805d09e2133424c8b5b147e006c02d873d04fa1f5c1ec884096b71a243268ea30d4d10ce4b88816812f35c404b805d057213c44ec8a4700f601f43da843300b6017404b878f14b6202c4ec8a470572130c66e87d68867133424b8e928133016c02e8d7101320d7c04b88250f1d02666b888291ae2293c04c8a4b22320f2e3a2806281330ae402e84f1079613344ec8a471ae21bec3638b5b0866209404c4b5b93b2291c37d897100b2235c0fb86091b5a1fac1d580dc88670ae402e84f1079613346b8897100f201f43eb87f30d32435204cc09b013201ec03c805b00b233345e581d30402235c1d4830f08662d6a1e5c9d9148e35c415c809b013201ec02d801b0932333c5df8829104a1f545278a5700c61d14525873d04fa0f2c37d8301079e1b1c10083a90915333e15c84971ae22764523807b00fa0d7c04b87b51d252efe52189d9148e0ae42618a3b0be2296c6b8849f00f601e403e8829104a293c52b85a900c619743a28a4b0fae1fcc51f8ea3143f1a2432886a6857335c415c8a1f177e323c66f4bbf93b2291c362835f012e1b2403d807d1d66073c3da86d8943f016c02e89d9148e0ae4362835f012e1e3c52787410d92076c5218bdd104a288c51986f305c633844a888931a16275e0218379047d025e4ec8a470e821dc404b457785fe03dc1c583508a2f005c06e435f93b2291c3a0877b012d0ae64ec8a4719461bec529409794ae018e28b835f14862efc51d865d13b2291c4eb8099012e02346518a5319760e7c5118e2f146e17c40318ccf12ea25dc4bc88ed1ade24a44148a4f0de616a46708d150d5e1efc16f82b90d0a15dc0c48b6519b2010c50f86110251336652185f1011a264427f850109ae12ac42885e5036234a2661c6f31d9d018e05b8bbf1476290c4ec8a471946294c1af8517073e38bc51b85f11976288c031807b00f201f43eb8829199e296c527897512ee1bcc2d489071ade1efc84f87971b2628fa28bc35f177e28ec521865d13b2291c04e80970a2e333c4ba89071836336452985f30fc21b842df849f17ba288c37a8cc3146d3366667897510ea145c1af8063177e28ec3fd8d2714560e3465d8a23146627645238a4300b601647178f110fae28dc2fa81b5008604440878d0301ce10c41e48c0c8a2f0d7c51989d9148e145c529837b144607f466d4517946632ec511837906c23c421afce1b00fa01ec03c8f5513b2291c04d80970a2e294c1ba835f06e2288c5158a330dfe323228bc07d00f601e47aa8bbf1476290c32e8517143e3364769451780fa01ec03c8f550a2e28cc1b683591446323c5154e1b80fa01ec03c8f55177e28ec521865d1946294c66c8ed3143e333c4ba88ad0a2e28cc1ff831703b6386c87c839919bd386e4ec8a470bde16fc24f8ede99b32efc51d8a430cba241c4ba87fe999f2efc66c8a3a995b076c83d406380c6294c656807d00f601e40318a53199e3d5470d8a1f177e28ec52185f30cba1fec4ec8a4700b601641da83f5225210cc4ba8907115a306c89783170fc2076c3708f290b7d44be03e807b00f23d5404d8099012e01641ab835f06e228ac519830b0916038c1a3811e9c37386c6678a269c372efc51d83770186201c656ccad145d201e1fa89fe80c72efc51d8a430cba01ec03c807d00c6005c00c80ad061e02c4182830b145e3d5451583f5100e25d44568e1b143e3b96061835d0631386e4ec8a470132025c02d811f02420eb43f4861904022e82031c06305fe337a685ca1f19fb0e946294063a262290c5df8a3b0cba2764523807b00f201f47aa8d0b00c6287c2fa80c319fa1b2424f8ee52262342c4ec8a471446018c50f8bbf147601f403d80791eaa33f43648fbb07ea28bc186830711ae088c70d4cfd93b21bec5234227920e3b4a031c07d00f601e47aa8bbf1476290c32e85171466018c4ba88ad044d145e1d5912e844f2efc02c80e3226201f403d80791eaa288c51d8a430cba01743fd86830132025c67e8a2b06b644bc1d58a3307fe018c7558eff062e0c640ee80bd044e1844090422792f224a451589d9148e290c4eb809d012e02344c880e7022e089c2208443087228bc18688d7091a20e441a8b65109e167489986a70be228dc25e84df0a2d44ce3ea8a4300f601e403e86850d0e179451f849b0c8144c65df8a3b1486197402c89d9148e026c04b807b00f201f43898cbb1eaa038c8998a330752096c0ed87ff12ea22b489a9131143d44d60618d17063a0d741fa8a2b060e) (ReplayFast.packedGroup 6 0x2c0c2f78685034a1bd4596809d17da165c7288b210dae127c32685bf120624245ec887b1702248c3148f831a6604dc5a286f9166e135435c854700c102661c582ff0fb23ab42bb80f70442086c10f845f013a2fb4639915d152a2c844788b13208e247c78e85e90bda2c0c2f78e510dea2cb424f864d0131411e2bb838b05fe3ab422f822118e6114c10d80f701963c742f680b50072050c823515d86ae2a54756837b08a62bc28adca95155e2f7459b515983ae074c12a5157860a0c0c48f507d8f4641f28aac3911889454e10d83508c5b195c3165151883e1074035514f9b5a40440bd856d00d54536238914b985a0c5a8a4c6090bc938263fa84191c11451e38c8613228b0e5c3f5436b86d629941b28a6086d70df41b58ab2a2872ff45e7514185c63f6a89fc1ef065944f63a08ce2a27707dc365513984ee004a89bc3e3033a054a89ac40f081a01aa899c6fd06bd44c640b841b88361064035512f8a46217288cc4530699426e149909aa22709bc1ee44259652193458e405980b210927dec0591f7940b602c902ca0870164821506180b24182824c0592091002e02c800a9b8301646e04c0780b2301a6d9c0591b65354e02c8d52981f01646074c7380b231ca5f6c05917d92fae02c8bea97c301645f04ba380b22e8a009c0590025004602c8010802b016400a4b7d80b22df23c5c0590f15373602c8dcc96eb01645ba4c7f80b231fa4e4c0591391271602c89c4931701644c549c180b22702025c0590095013602c804c972701645c9406b80b201aa3bcc0590ef1440618b831b0d7205942ab8852a1f31c0c3d684e50db9343e1ca8d0ea1df0164338866d00d5430630585d6a14b0364844c1790ba941ee3f78b20841f1f6c1075059815200ec2f2849d0b9a135403380dea09701641288bb7009941161b790149e9f016400a8f4ea057164c2cb8cf2a0371fcc39b500b8ada15bc2ec4fa980b207f481986c90ada410a7aec05920953d5615682ab06693d267af8f27a14e437a707c7ed1c1d305606a839d18293c9632e8d9e9e23016438385190a2a18640254edf80b21de439c4a4b80b20d4436d8a4b0db13b763a28d611bba1efa67cccf91eb13b3e05481009c1b06947064ec19c063b043564eab8db61b5c734c2cf0445395e185801717620e3405489da9c3b19b43234e1b8e7a1cdc165827c9bfb01642648f3f0d8a1b24509856f055601aa6c9c58d093614fa6bfc01b0a7209fa5dbc70b176d35c607e83549adb07c472f4ca38336328a69bc68f16c934a637c86d89a4f0fbc8504d238b4a12b427b4d2185aa0962685c0fb00fd340e0d080b499f3429c60545858b0a3d72675c7dd152d332e25785f11d4634525edc04317b522f637290be8d43085412b416b84421b6205dc65d1b3e25dc4a18b9d172e25bc43d8d6f12ea24cc4bc874b217e332c35b87bf0f8212a40e682890b420acc7378b65113a22f441c8ba70a5204dc05d8f8307f21a840b54cdf84420e4c1a64cdd8ac2150266dcad303ce29fa66cc35906da29f2667c0650d05333656b875515a532ee0618806994702bc0a84c8f95362a5c52f8a9918b70d8c21c8f5898671b9425785f11ad9308602c80111b812f2e6fe8b070cae2c525dfc5850aba16d25adc42f0c9219040b9856b0d05296e07a85e694af17d482c4217842e0d32085c0c306de042a0e2c1c3038a05d40248124886b05ec21a4a5380b2004c00a801112a9293e28d851d0aca134a525c1a11725291e024825a94870b3c04dc059013528fe6fe87fe8d4b0dcc3524a3b8e8640aa513c6fb144d25863008960946f1d3c8224a0f8616283a33fc05902de01aa33dc67b00ce19fa519c5f91f5128be37290c094571b9469146a58dda1a92030c02500c1221e0488886944f3dac793496186fa2582511c36d1d55278e3be900a93b317c476e49918b2e395a4b8c6f51cd124c631989e291ef1ebc7a444f3812a13ca46bc7f1214912ce3f98e1c8317124425940a583160292420c2c71e4911b60e888f6879702bc80d435f92620ae602c8011002a004c4f9422984362a42074c0cd0169027602c8c328137004c610409987021f8204bc2010d95016602c8a371946440203ec7f10fad01ee431890c80f319747704063874a38ba02ec01703ee275202cc9d9148e290c03d807900fa0264519805906be017452b809714a61c3436381db14b6018c6938a2b0136289c65d838d05fe288c3f585ef013a06d41bc804301d2233c4928f5f145e365430487f7147e37f434486a881d321d4449810f01d208ea04ec09714a6349c788409b812e294c69380991466026c1b78f1081370264519805d14ae0ffc6938a2b012e294c02c835f13b2291c38686c703b625c45218f110bfe06d418b9089116228ec64788791b5a288c05b8c70811b0d6418b406380ba295c04b8a5300b20d7c52d809b013a2764523870d0fa61e5436381db12e2290c04c8a3300c60ae424f808d00f601e44c8807d0fba28ac7888c8f0bfe06d48898c5b14461f5c525837900861d443a9846d145e1fdc51f86890ca20f2c354820b045224944918921125a1b6c47688a117a6212426b86271042409427c857521dd11b602e8a5700c627645238059012e294c1af8a5b18b6292c3a987dd1e2228ac6478a23008602645198379148606d42ff870d0d8e076c1f78f57119e))) (q (ReplayFast.packedGroup 6 0xb6476049df8df21c0c30d89df13b6247c2e68e5098d31f6405281f312370df436f488f960629e46ba8967125221e42f78a5913a61f7c596861b036a25842dd81111eee059c688450b95e217bc54a8b370dc21a1452c89d314f21f7c58180431aea25944b38969053221e44948849165a1a6430d81b51eb2258430e85bb02223ddc0b3891a86fb06942cb82d1067b004400a891e83e7029410f81f3187645ec2f1820f0dbd07ce3ec821f014a026453c82ff0fbe2a540f9833d1606180c021837d09ae13bc2ee85e306aa0d440d28013059207640ed81f706522cdc2858937177613f424f84af2069142e35c8bad093e40d21bec21f05fe33c436f8597041e37540d18c212306397c0fb871a867b1f640f9821f014a0bfc2738cf10dbe1bf438187950b2e2cdc5a2820f1baa0d340d18c21230e0e1c72f8b3f15e2076c172c74320521ada107c597034a0b4400941f38dc21bd467884e7160502963ec809918d20b9427784e71606142c8b48a950dea1f6417284e71606026453c8c6909de142c8b48a950086087c8c68af106fa180c26b843714b2274c17f87db0fc2257c4b289691106225445b8849216a13f427f8f3101ce153c1a881f30306117c56e820f03b209741e283bd014a056c19e420f8c061f844b28895008607243ec8a1914b2076c5dc823f056a083c44780770b3e2cb20f9c49f0fb2139c58184ef0fbe004c16481d903ee07cc1948b37095e2c4c2ec8b7d105d45a610f8389187607bc0d08c210586412a85ac37d0c06426e3f0896710f2010c8b44f31a1360b7411f450b8fb2026453c8c6905ca13bc8c68af106fa139c581860309da135c21b87df123e03f461d85e7152a1bd402187e112ca259c4b488b710f224a442484fd09fe127c2a7850b0c3530660d78f308a17010c50c8a5913a6034c59685d9036a3f6c2cf864b021e0444354847305ba0b5c0c7816510b90b9663484370fb2026453c8b7905ca2bc41be8c19123e17b42f280e703420d0c1a591810bde1b7c36d8b4505a2461c370850b18422cfc3f08b3720b316444af849d1846127c6634c198fb202641728af118d2087c67886df20b230ec3ec8a79086e30643e68b4498332a541be8c19165941663ec821f0dbe1e5467886e1013229e41728af106fa31a421b82ff01ce06841a19181230e2d1459f850b166e0fe43a1894f12be375c6ba8a95176e2c0a285c6ff0dfa2a54581860322dd0b963ec8b7918d2026453c82ff08a60e1c22d8459231a462c5a282e50de2416428586fd160642d448f821f03ee0d4436f81d9065a461c20e8280a16b180c17f90590bda039c1a58c1d0dbe02dc2c883310d82127282cd0b51495142e3ec8b3705fe31a41c3845b23162d1417286f1013229e41bf8225231a2de43ef871b1b1a2c4c2fd87e112be0fe404185ed0bca0d2c28585130b2212725bcc0fd0bd90fe649f8c23043e0d4436f8795230e2cfc3a18b9d0d6e09745bc42e58fb20bfc634838708b6462c5a2845315ba463422c843701322a5410d8c3b01fa2edc52586df0dc21bfc3ca91870b222cfc172808303de412c0ec82f305010b963ec8b370e862c0c2358a5913a6006c24e9059093e24d46638b4b125e2e04611893d117625dc4a78b9d051620047c287c104c60fe4172518d88b6027417f838708b230841a8518ba30217b28c2c21f123d46061a59133a3061b7a634c2ff18d21f5a6d1cb4b22f6399459b8a9505fe0d3436f83870f2a460c8c38af1168a285c6d187e098d31f6404c8a7922f62a541bf82ff230244cc8c284ef09da139c36a8b0306aa35c41a686f5008635d48c18c21123e0e1c4b28b451cbe2bc444a81db18d146163ca8a7922f62a541bf85ed0bca03f48c185ef168a1bc43f089651ade46141c3834515e21b6c17190310f82461c59f8743166e1bf458191898b522cb28c3c7b30f6230828c2ca7922f62a541bf9183168a1bc43f0895f18460bfc1a6820b1486087c04187b10b222cfc24e849f198e2cdc25e8e8f160643640ed8bb8a3071eb43d78c20a2671f6404c8a7922f62a5417f913306aa0d3436f86d901ce0e1c2738b030086180c57886e106fe1f844b3887922d3043c0da8b2ca26729e48c0917b152a0bfc1059177068a088410f80fd18e61b5c2f286e10bde44cc4ed83311ed6076c5dc8b02a26717bc0738a9514f202dc60e8b030c0e44cc8b490d8a30345ec54a82ff01fe2fcc1aa85e70bda082c26b84e70da61b5458180430dea17bc578837f0fbe35d44b28895116e08f427f82d505c6166c5a287d3101620ba8bfc78b0fa545f629e8e1aa2f70bfc1c48dd89bc30b8c6f0517989da13bc008803ea2ef088463985eca2eb02840755173979e19447a64c198c021bc460c9140a2870fbc7ac9143119945c60be80dea2df1bbc1be8d7512d221244b2889500860b8c60e823f08e202dc0ed83e7066945b612c825705460bf28b5cbcb100527564ea916981be0194101516797fa37d260ec37f00861f8460e810ca2cb218c4bd4bb986fe010c5dc51638db208841af42fb85460bea8b0c70b0db9457e0ed8330a2bb07dc198504797b23a7260ccc190fc1026604c838b05fe1f6456e8ead0aee03dc110821b043e018401e80cb1e3a02d401c819d023e2fb42328137837e0552030c7d904362a5411080f71432296424684ed11e23c742f485ed1626) (q (ReplayFast.packedGroup 6 0xddc5a28a1914b2274c07380ff0372247c24682930416088410d809b152a012c2b981f30de22c0c3018c1d1aea010c5dc80bf017225940ee81e3106a20e445b884f11c6169426e84fe852703fc07380a714f22d1436d86df230e0a4c02583f90c0e152625d8e35177e12721fcca950dc21f7c581871b0c0630742618e8f016e1f5c2ec85610c6e16442a1429381fe1b7c8c38b3f0db61b846558bb70dfe11645818b371b8241646ba41b98fb203fc0c38099155e01840538a7906ee2d1410f8cf10dc206e41c78bb70dfe2c0c59b8d7507f2257a0dcc7d90dbe461c59f87950dc2039c5578377168a29644e98a950372397c0ec8dc104ba15cc2cb85e51b1a17bc58187e1165a30744af89650b5202fc49f8d6f116e1f1c3948efb1da20a44146c8e510a506e63ec8a950dc22abc1bb8b4514b2274c0ed81b909e21bf459b82091ff61d0c142892f12722e04611893d116625944a7908b06361b8c3df8575017e15242d541b9952a1b845a287df16061c6c3018c1d1aea07d436080b712be17645fe864b16fa35845a5418781321f645578061014e29e41bb8b4509ae13bc27684e7123e2c0c10f86030dde1f844b288b7026e32141aa8a9501ce17840218c1d1a1a13f209bc45b08b22e4c15c40a781ee23c41c8860480c31f645a28099155e2c4c053813700c23c7c276818714f203dc78e83910bd217b458185ef0d0a3b043778b2d152a00e42d48375023e1f840d4896712521ab20c3c7d91e3e13b4246830715ba2c4c52c8099155e274c3ef810306ee030c2fd8187152a1bc43f0895f17b230ac2e085c31922345c78083f10aaa127c59b81db10a61b2446f86fd096a307430d8d2e830f17ec04c87d9155e030c1bb8f1f09da086c5db8b5916061b8437f8d75166e257c2578c6680c311ac04c87d9155e018407b80ff14f217ec0c38a9504360e3c6558bb708b2292c5818dc10dfe13bc59b828d0dbd061e378818680c311ac3ec8be5152a1bc40c38a79072245541a88ead00c22b720c3c0990fb22abc1ba8a5913a6030c2fd87e112be259c5ec8c2b10f217042e18fbb1922345c2aa81690526214c42888df110a16245818c1d18e2061c79881b88b132cdc27884e70dfa12d4678848d123d04de3ec8099155e03f41858be5152a0dd4378813714f2030c2fd87e112be2f647b38b2c826f03f41858be5188202d400c80171e3a0e448aa8dbf0072162408f8bed026d029e3ec8b13168a026455780b7165a17cc05380fd06162f9454a83750de21f844af8bd91ecf1704798c65d0c9a2d2c83c8b20814f02dc3ec8b130132038407180f71e3a0e440ab8b030dde16a405385ed0c0b13b478f8605123d029e3ec80f722aa2b7408185f308d6286452c8099155e274c3428ec1152a0dd43f0895f12ce2f6461589290b82170c7b383f113b21ab477484a1109e221441a81b7030e06140534ec1872203dc10d915318020c2478f837d1a2313b436f4c418616088422c8d7097cb0e3c8a949df88a60f7a447c6f91741174e1a8834d01fe11648c084ef184116f610d838f0e0a0ac22c4cf1f06a203f448f42b1949632aa146c4af01ee03fc8c38a79167e030c5f28ca683e7363430385891c69072e3a18c96835f127c2618b3703ce310411d406180c24612052c1db17422cda04cc7d9013229e4052868503e606bc26b84ef0bba178c2738c3b16062a5437a804306fe072c8c68af1165a180c0da89611aea192c4b28967116e21e427e8111093e02dc2de85d31625072e2f18c3b152a0dfc2738b0300861bd430184ed0bba268417f835517e608845788c73165a06d40cf8d75016a439c4b341af8fb207cc0528685013229e417f831313be45ec54a81af123e03f46b885e917e6082c11085ef15e22cb40da888f17822c4c0e58011033e1a5c05a8b21016e193482b85c083971a1434a859716423dac3268e6512c106be3ec81f313be45ec54a80a5013229e417f87db051a039c0d18d11160606bc610858f0b2e394436f86d7068a072c4ed86f514f2180c05b8c1c83973a3c36090d8835f45ec54a80430dea180c073837f14b2274c17f82b104420d3436f83870f2a460c8c38af1168a2cfc1718d7512ca259c6b7889510f23e143e081cb021e1d2444581af109d368e24f85210939344605287d9051a177c0d1809914f2277c8bd8a9506fe012c17f8b2d0c020e0400a869904421b6c37e90791b450e0630087d90b121a542cb8e511c6a2c847978f6b093e2c4c5a28b370c9a0e04371428d8fb2277c8bd8a95014a1a1404c8a7905fe0c4c1aa85e917e6082c11085ef15e22cb40da828d0dae165c00a86971642223c5e08b130c9a25843548e65124612f4450849d0a42189a447ca79165a06d42f7837f16061bd40218d751772259c4b48879109204440878cbf111d0a3653c8b2d036a17bc105837f0d0a1b8436889610fc225944b3889510f234445818043177208f4088810f051a223e050888e9a232f042898b131ca2193415c8c698d2e2c824efc7d9013202940d28c69013a0d2c1108bed1642086c1a081f306fa0bfc2f486d70fb229e45968601152a0dfc2b9820b0d0a1f7c37089df0fc2257c4b2896717b2228444a88b7125234445e0851316263944326891f0b822d8c3144d11968a1b845968a95143229644e98a7916061c6c30d80430b523aec35885bb047a) (ReplayFast.packedGroup 6 0xd441aa83b3086e04743058add1cf23a5c65a8b37168a076c44745898fb2029c2768f1f0bc20264557806115e2086c8a98355072a10dc53c811d15ba16247c38b2c8b130fa41b887d9119e23344568883196a0c641df83bd03b602dc095825d016a076448f411d89de373422e845f0571029e2f780990fb22abc0308af106e2029c07380f701fe177c53c811d152a086c5db90db0db61b7c5818b370dc21c143ca91870fc22d1459f89650e8635bc1fcd1890f7d04762f783710fb2047458186f5213504762f783710fb236345898b2d0186042c439887917b230ac4b385c31922345c3f0849f195a2cda053c5ef01321f64557806115e20dc40538b37023a2c0c3078bc114f22c4c1fc8a951cca26721fcc70b16b104763ec80a7166e17b42f78099155e01845788371143229644e986e90fc2257c4b28c2b1ade047454a821b16b21c145a283f906120c1c78f86df12362b74246879506a60fa465a8395063207840f48a79017e02e441a884f1de62cb21fcc7d90bde029c59b811d152a17b410d835506fb1b7c106c20f06f9047604c87d9155e018457883710dd21f844af8c2b18461f7c11281e71cf20fe45d68add04162c4c18388f107660d42053c7d90bda1a142f78099155e01845788371143229644e986b121b62a540538f1d11e22c0c5898b2d0dea1f844af896512ba259c5ec8bfd185622846b7892914463bfc4ec884f10ae251408e8b450df222ac77686d7167e1e54106829394861b6a106c9d314b2215c4a2884f10fa1a1450c81830d2e2c843268c9f1e6a18a43b38e7d027104764ec86f505c616a46998ce120621ab432e87650f321e6c0d6885a814f1f6486d8a950bda17bc04c8aaf00c22bc41b887df14f2029c5a286f10fc2257c4b28bd91856225408e8b0317821bf458980c30b863a7c68b411d94f22bc454a83b305c6010c11e820b06a21b7c1a9830906f9029e37c86db19e21b5c10d837d0766283c48f8eb3097a130c30d406181321f6455787df00c2029c106820b0442086c10f8a9506ea0a4c2c488ab1dda1b5c04d87d71b7e03fc22d8a790bd217b41a785ef033e1a5c59685a71d66047430d84c30b9a02d448f411d96422abc5e084bd1626247c32680b51dc204740ed806502f63bd46e5877b0ff1169e04c87d9155e2a541ba8b371cca0fe43f08b0312be2f046158c91162516263ec820d04362a541058061014e1b8438186f916062cdc1fc85ef0c0617a407b8a7887f302643ec8aaf03ce0dd43f08bb912be29e461180f711e22eb458942938fb2083410d8a95043e088403080a701322abc1838f1f06922b742f485ed0bde2cb414988ab07f231a404d429386ea1f6437086f90fc22cdc4af8c2b05250fe63ec8a9507f2399437a8eb3097a2c0a1fcc7d9155e2a541ba87e112be2f646158293166e3acc24f84c319662c4a149c9e7104e2d2a106c061014e1b6c3e686de83731b7c3d687af0025061e07f845b06a9029e3ec8a1914b2026455789d309de13b42738f1f160604dc6558a9506ea1bd405385d306aa35c41c880e701fe370448f8a7923060bc40e48c870c0635d416986f9183a257c13b8b370172308c6158b3f03ce23fc51b86b7107a440209bc4ef026d029e3ec84e716061bd404c8aaf06ea13b478f84d70416088463986d31b7e29e43018d7500862ee44b281db03ce22dc59b8f2909f9018604c87d9155e2d1403080a7002e03f41858c4117822f945818a950dde0dd40c384d722f236fc22d8a7906aa180c6ba804304161b4c4b28bb9116e079c27e8eb5166d061e04c87d9155e2a541ba8b4501fa2f0458186ef0b7629644e98b7911e217a43428a790bde35d40218b2d12be25944b385a9185622dc49485010d5a1a9c24f81b10c9615541498fc90635029e03085bb0fb22d1452c8099155e274c0538a7906ee061c1838f1f15ba13b4106833f178217a42f681b9160617bc342821b0dde35d45968a9512be25944b385a900862ee461588b71252140465c86a70aaa0a4a19fc7d91e3e13b4246830715ba02645578a7906ee16ec5a28a5913a603fc1a4833f0db61b7c1fc86e10f2a461c2f28d8d167e17bc58187e1165a257c4b285a9185635bc45b87bf19723e143a4874310a62cdc46f86ff096e3bdc54a420d8fb2061c78f84ed060e2b7404c8aaf00c2029c53c83770b762d1452c89d30fb6082c36d86df0dc21e540dc80ff067e461c59f83f90bca36342f78b030fc22cb44af89650b5230ac6b788b70f7e1f1c65c8f850e921d0c15a884f10a6222c46f820d0a93010c70143f981ce1f6427686db0dc21b7c53c83770bbe165c6e082c507f22edc37f904b16062cdc0ed8d751d9a257a1fcca790096152454a86e10fbe2c0c38d8603183a130c76541b98fb2061c78f84ed0dbe1e5436d86e1060e2b741848099155e01840538a7906ee16ec5a28a5913a61f7c5e085e90bda2c0c2f7837d1aea2cb4600895f12ca16a454a871b185635bc45b8ef700861ac465c83f10b4e3f120c3c0990fb22abc03080a714f20ddc2dd8b45143229644e9818703722f042f485ed17ca2c0c2f78685152a1bbc6ba8043165a257c4b289670b5230ac44a88b712523bdc27f86ad0d4e123c0d8855505262ee418b831b12e2082c14780b906aa213c48d81c910690a4e0f181e71f8906e60c380990fb22abc03080a714f2))))) (q (q (q (ReplayFast.packedGroup 6 0x141c24b804e9aeb32cc6ba8fc5216a004c16482d1013a37043608ddb1e523cc46d3864100260b442ee8e5ca1bb3f245a450b5834a067432286430fe6369a6e0cdc121471fcc80c503585c62b9a798c0171e523cc44f34dc185a237042838e5c9b8335d46d382cd05a202147e2801b002e127c37084cf00ce01a46e0815103b6279c32187ef1cba178c2ee85d5206a1c043848209176203645e6909b2053285c8148b34a137412c35e90598fba2af2825cc23129e1f7455a8abf15762b046618a7c979b2cdc59f8b0316962cb454a8a79168a43442d480430bfe2f3281ac7ef105e1164818c99d205701847e4c7dd15853f166ba801b1f8a3f24360902b002605340d286431b4e14d46e5502b861a0b3413ac27503b13f267e28d75003610bc02785071f9206941078e5d002540a659e87431685404e51d8aec9f93190c0a68fc89f8b35d47e286fd2025406616882c90e71404e6ba8fc50a0e10bc7cd8fc980260b4472e4fc58036013c26686c100ce157c6e0cdc11f3706940ce86429b83004c04e8dc11ecf0b24794c7d503b1370600b81510c8d35d66598dc11aea144c283808701123ca42344f319e3e1752794c087002e175478f8cf3205616443214f1f82de05426bac087196602242348d750d823c0278ccf9b22913c061848089010e005c259821f03b240ac140806502a2190c779c58d0b2233ca6bac08719660224234801b002e133c033855f02a235d2765c5130ba936a61fa8da89d8b0494093817501c5383656b8aeb15522c9c7918a729b8337046598089010e38342344ec1938a205a75ed1511d0b0e1c1964e658036005c321815100ce133471dc5130a0e1792706c3090d82022400d84b30dfa087c26681d900d20a026e5c6fd0999331e6638b089b8332cc0448087085e005c00d84d300ce05446ba84689b4711f440b4d75a056190a1cec39d207d35761d1913e9a670e8c1964d2f8e0e013a691c5130bc9342634a8640998f19745914cc596961f645a34cb59b322cea659c30d1a9132b65b787ff15c219745724c9d80c22aaa642c565099931a60308f4e983b0c047b745a58f821efc40087ff0b4a05a4334c28f0cd1306e3388dac97c31fd45f04be583ce0db411d4bbf8fe643725dcc1fd07360cd20d5c1ab0d52063c087433d80260cf25b1c2f70e0a0962511c3012145279e7278da70c8d26760308b488d4307bc35049718fae0c0c182803e92d303ec2f649678dfe07c45d04965893e2f72435cd6f116e1efc43584f692b713bc2768f19203238c44ad49618c16223c06c85d50ad62df4005895f83f20cd24aec60b1805246e37f86d891cb04cc742488f81b243023edc4e722c101863ec87db00c22b1a445c2cd044520f607880b48fc312bc6cb476586160c244d446ef8dfa37f2374cffb0e8640a2371c19f060e0f94706829f04fd18de8538e968c0b2a4c2feca77168638ec59545f7814a1b7a2e9c30b002208846b845ab86961b7a2c4c3f5225221941df4381861201fa1bec64d1da50dc607b839106a50cfe1fa8dfe84ef06d41ff8b711af5093e2eb8a1301b9083638584e116b107261768250835f193452b411d84362eda053c0f306a50296276803e813317ec2fb8a6680c302643ec8aaf00c22bc41b880a5014e03dc07f80fd14f2047410582210436087c639809b152a012c48f85e50b2e1a5436b8e510d0a2c8459686e112c20e043268b031626010c0d7411d814e1f6407e80f714f2029403080990fbe047458184e7176e179436d86df06fa0ecc381820d0bf60d3419f8b12823b029c3ec80fd01ee29e407f80e7014a0264557806115e20dc43ef8603023a0df427784ed18423c7c48f834d076623dc5a286ef0fc2257c4b28967184630ac45b8879198a072436c91871cbe35b459f81db1aba2cda0e4c6ef0392135c3018371143229644e986cf049e1bfc1698b3704ea09dc6918add167e0fa451b8cc7202a404a1bec7d901322abc0308af1014a029c08e80fd01ee29e407f83710db61b7c37091830fc2257c6118c2b127e0df4183833f15ba2c4c1f48c9c86fb1f6405380ff01fa1b7c8c18b45014a17942cb8c21230e2cfc3ca86db01ee018404c87df069a0ecc86d824d166e397c663908b1b46247a08ec0fd01fe0dc41a3834314961b843f0895f185604741be85e4823b13bc2768589123d029e05280990fb22abc0308af106e217a42f384ed09ce3c7c58180a706aa083408e8c2b12be16ac3f085fd165916ae37086d8823b1f6405285e70bd213b478f80a706aa069421b835109ce2c0c2778099155e018457883710fbe16248bc891f08ba0b0c08e8add117e220c1f48cb51836233418c81db08e602dc0d485a714f201341d98d750dc209522d3c395007204822c4c01308ba0b2456e8ebd03b1047621b801108ba2b741f4831916c60efa053c7d9014a17a42738b0309da3c7c2f38099155e018457883710fbe088410d821f18e62a5448f81a5033e2cb437a834f016a17f43f083b3016e257c0668bd91ece2c4a052c0990fb22abc0308af106e21f7c2f780a709da139c2f08f1f1606162454a86f50fc2257c61585a70442087c63986d3123e04741a783b30c1634240a48add1cf2029465a411d89da3c7c08e819d15ba3b1405a45a78bde2abc578837109ce2c0c54a86f50fc225a4424895f185613b478f85e10fbe) (q (ReplayFast.packedGroup 6 0x2c4c5578af114ae29e2161c2c3092e38841a342c397d21bec5f486f901d246dc33790ef068e069431986c10d2a02748cf82d105920b0c36f82af12e210b45a990309a13408c68487fe9fab0c0c18289a0868f2fa41a3801b092e12f426191bb0df63f528cdc2c304a1408e6a88aa91ac22a9a7eac5ed0342466c8118fd5013a1b7a8cdd19b0bd946f60be817f06650d1e5f480e9236e1bec1a34fd5810e3f527b3c38923290d1e81885c90d8217942f384ef0da606841a380fd007630847b387d6a3771be45f451b9a2a22ee28dbcbe901d246d637e8c809d7b0bfc75e51b3871646528d8c7f31a6a46ba8c9c2ff232546be0d0819d00fe0c2c05a51ad87ea354443283bca3530fd41f78a9aa1872b4c6058ae69a47348c2b590b509a92fa686181a501d22fa42e4856b1ffe1a5404e85e918420b448d451aba2a20cba8d4cfff0dbd393e0308e4ea2673ffc89985e8a18703a42b58fff17d242d62e485e49fe70b3436f4fd5811211a2765c3090616020a1e3d029078d0d0e1a186489c9f2ccc5a390bf16812fa60748c791b822fa4710c1a522de35d616682d10dbd2fa6074856b1b821f6669184d4878f308c5fe87ff1fe50d0e0b9819d02a103a66ba80e90fe60d0c1e390190fb2130c85a8be92186020c7104be98fe619141e88d788fb30f1c37e87d9034a03a43f983c72032467480d85971c411f6607483c706861f6437e919c88ff3d7419943c788fe42d41a18e4f17d203a46ba83c70a2612ec86189a0878f1fcc7eb83c70c8d393e1a180e90fe635d45df8b830c823f5c289803f007617aa3ecc7f30c860f1e1e9873c86870d0c1e384c31aea42d407487f320321f644c88e218df62d323ecc7f32032388448f87d90df624aa1e3c0e90fe60d0c80c8d751c9e06944c88015078e1c440d28b4c9c9f03a43f98343203235d45df83c70e22393c2008e218fe638840084e4f833a19121e3d19d078e13321a1cbe91aea03a41a190b50fe6428c8d480111c9e165c78f8ecb1fa946a65f48d7501d242d48d48513231546a63f98fd70c8e05440328e1a9fab3f5439b50a38c8219147eb8f1f1d952fa685180e886871fcc2178f9b06862fa44c8864097d310bc3f9801509a60f1e0348e1a86870b4439b40e981d21bec6ba80e90d820d0c1e38be908a640c2880c7f71706142c3204be997d2368c23343c78fee022416482c31b4e412c3238081078e051c2609100a18700442c7904b8fee430a6d1c7f71b290d0e82583430fde368a1a1c0e90df60d0a5bccdad0c1202a42f4434381d20d0c8258d7523522de4818433f95b22cec5a38b41067e2aaa5bccbe916a611642618be9233e020c8bc8b789a5b45441828d2ca3531be4074434381d21bec1a151a7900619745858dff161946962f685e50c220f2a1a1c3432061468e56e8b4b155e31a489451a18e8a330a1a1c0e90df6412c5f48b530685467e3da82b896a711645a94f339e662aba1a1c0e9209635d422c8342a33b157c24c84cca33703dc07e803b0c36125c2f245899946190a1a1cbe90d8210dc37c917916f217b4285834b068603dc321899702563314030858916761d145a05199a2a20cca825cbe908c211940448da720961fbc40b864702e23e3c0a85185877e2b62880c2af00d5412e07486fb105d3db606780b4932f0bfc86c8350820b04144cb46058c0a2c02684cad50e8a2b5a634cb3f0e8a2d125f4c0871b4e3e6a5e6c3e9077d03a607487f713ce0f443eb450b9b4e126404140e988fe42d421b80e90fde205c4f383e702563c7c0b8847d1f82054465185130fc600640598fd7099e19046e2846508c20224166860b17d20d441ab850b1767018456c8aed165229d41df8f6d1ead142e56e8b3f0a162d22074c47f216a35d4880918518d211a468490b518d211a44158dad1e3e279c3ea8bb308d20b34811849f1b5a3c7c30490290dc21c2436f918f0bc602940748bcd2096465e3ee86b515792f3659b8a95179a079c557518f9806175476780d3014a17a2634cc69216a463a8cac2ff0661336e66d8a98984b309477b518f88b2463a8c4d1950c8531a622c90b5086e46246c691790c121c6c7eb85ed071e190c1a38ca3025639b40308ad9168e31a455551959e3e17528c9c38713b546168809185232320a48184bb38a0e12ec5d980a901014616880847f216a35d422c9185231f462c22c86950c122d328c5c69522f230842f45185a16a11648c251898bce179461080fd09d200fa8c2d179231544068808830a3032b5c4038aa8a2031c0441750b5810e42d2684c0891b4e3424321458980c22b642c48aaa9a1311fc0428f1f0baa342422c87e32061342623f80851e3e17543f1882e98d3285c2c4447fa20211fc2178f9b18d234248b78d2ea0ff1c2483f4d098fee10bc3204c69885e3e6c5a987f70c812d4e34a8b4d802231a231fc63f15860d64576463f969a2d4a23fd10108fe18fa4fbc2ff126918fe2178f9b0c7e34244fb463f885e191a23fcdc108fe067479885130c7e17924fbc015002227dc269447fa20210bc23f8642a2df1a5400a5169966e2c4c5818b4b168a28ac596447f834a119423487d50d2a0274610847f06a145864b188169e3f02ac78f5101859a0b446e086de9fe72cd459e8ff31685439e50b88009f8b390c5a54f31809e135400c89f68863019c03484309b83) (ReplayFast.packedGroup 6 0x1f5a6f3c7071fad20b637d824c885f0c3491044018fee1904322855f028e01aa126c1b90fee03a412684b300561004186827b002605341f2440183721fdc2008275861e1f5a126d22d03721fdc126870323b23f5c7bc91f70e0a412c20084cf00d20824918424da45a06e43fb80e9085e279c0a6814f080220b438591d9042a0c349198275049a379c81852338b26165c36f482d861a1fdc4f381470e361314035826f07ba1064206882c885f48b40dc87f723ee134c027842f00d21c2c8258f790c82082420092318d2a48be186827584ea0874009522d83721fdc37c89e7029e1f5c915c30d245134be37d8d2ea3a7474c54952298102020c03f919ea44f2d0c3cb8b4a925724ac586522587fe37fa910c27b07c94846180840b0739481e573874b15d147de0dc91d1860235228e3c65d161513ee3cb8ac084eb09d400941b98372481c27d87ef23a2205c41291f71b8a471a8fbc1b909f61fbc90391d10fc6205c005855f242247947e044fba40e06e4074849f0dc2484438387010e123f5c26780670ad613ec3f186370baa47943f99029106248846c4cd890fba465c5628a9723ee2ac2911c373140548861c9834f069a087c28944fb8e0e3f5c26780670ad61c04384849f0dc21f8c31b85d51806034c8f287f3205236a434b86951342467c10e901f020217a426b921d1c9a465c3ee893714fa2ad45608abb177616a402184faa43f330c597521da0522cdc5a28a95165a2c0c53c85a90bfe309435a521b95122b9451d8b248c6f1f5431b521584420d326c4cb3715ba2d2c5a28a95155e36245635211a40e34bc0dc5105a20a10c419652078df606e28dacac114fa3a5c5595035a3ca279c6d38f47810e3c7a6d4c5890bcd36263aa8da89a5b2d8435a492b96861974593466986660cb41d280de8c6f191c7bc8d88837306e433486370cde46d231bc6691b9215ac32581b90d8203a424f86e10df21bf437f8c810b9e43bc0308ad9168e2d245a08aff15222ca42d486371a5a46dc555902b0fba25d4476892b1c6e0e4481a492b9f623bdc7a3463796822d2456c8a91168e192c576843f125646dc31b8aaa92573f541998331053e40c47ea8d830c66179c07e834503b224aa696cd2d23320c0c495503586e2283c9034f01900646a454c8c9f15913b2e8d49035153136ee0798c2097db200c3ff8dbb0e8a2b5c6058aea8cd306e45f691fb0df201845a4902b20f20e0433447658eca1f5a5f6c1b90df22fb2732cacb087e2b7a5f6cbed2061397e3a287c097db48448fd81b90cd31b04074866901fa00ec1848f011b4e467c72f826d0bc617848c48e648cd348545f6919f1d960d522a8c7451bfe35843cb87c10f7e05a42a88668a43302bc01d52179776255a90acdd5044202041858354a42306e437c92109e433c8456e521395b62b4432e8acca41f068c9075211a3f620b481880871b4e3de43ea81870d2e03fc36985eca41f066c321520d82da362285bc7f3216d482e06b85d4a16f14ec85b520985d60aba8fdd0310fe647ea903c21f0079481617f8389065947ee3eb8309061610028fac7c705221efa8f6ca69150a3aa457051cf87860efc15d8268a06b0ffc5644e5d9cfe2902283c507156d370681a8a8a84db0ae472e89f2837347d48e887ef037209b40438f791b4e14d440b89c51065144e054803a8a0f10e4570426d9b8206e48fd91cf0e36144c283826c9b8347d48e887ef037203a46e088172146279c0b885131066362438d8cab206137068fa91d10fde134c027842f1b82019c28991eca4071cdc165873ca4032b5c6a88aa8a3ff052c03f438186160e028fec7552251473e3f9870b096647ec7eb84cf23b2406c70e80670f66067c8e7426d896617945e086971842461c6ed86df04da21028fdc4b30fe631e4269842f00d21cf47bc91391c3547e635a91f796c244a28fac1b9105547ce0fc832ca147428c4f38e3b0ba947c678e9030a3df16446d351ed8c8e328c2f450139666404c54851eb9592111455851e98bd202a44d051e7a272376a8f1c1410296478c03551e58c8238ec32351e39e0601fa722cf1f066538ee0cf8f1e837338ec07481b90e063f5c267804f00ce38747228ca3033e02cc818835523c308845f641b99c7603a40dc51df965229d42fa8b0e837340c40dc87d50d2a1a5c2ef85d306aa375401e41b98d2a1a5c2e989a1043e37542f181b89c7738ec38191d89f8b2cdc59f8b4b1f8a2d846cf4e3b81d238ea8eec7dd158938ee71d9030a3b72b4c21f8ae6a3b33f5c267856b0c81475e56d843f15dd475656a843f15d138ee71d87d51fae133c033856b0c86328c2f686d306a9474e0f38aaca3a319bc63c51cf80220542851c6412146021c6d34c8fa186200c6cf8dba97d3323c55140e981d21bec5f451cd9a2a2b7a8e5c39f065d472638384d4a37f45248df85e8a38f1c1c267499186022642848c45d060e42428e2cd952061470e139873ca38319241e88d48a37f1a5461051bb8fae0c3c18689a081d303a48d8cda320612646186820488ff0c0423f434383423082161cabf0e8a2b02074c0e917d20b0c3f9901906861bec8d843438fe6006c1a18991034a00526e4c5c91b9146c61618be901d246d42e790310fe6406425991b1169946de56c8d5115552d4e3eb8e31060a01fa1a1c7f3003214f41a14347965a))) (q (ReplayFast.packedGroup 6 0x1aa851c5350ae1282e14e91228807100c505509b8af641d280fcc2317fa4422301c1e721a1026604c8a690c062bca809d18d069d3d3e7a781ff13163da27a7c2a90ee207dc00585351c353cc659c8b251d4a1efa731c7dd1581393e32481731b6537861f78de081df03bc01d4e4181aa0cd2617c0db185d063e0c78e409c8b0fd41de4e418312043a4efc30713bd20b64168b489c7b43bc3224de796023626579865d15ed34fe1e885370c91348e22f845d0025333e18790d2996b23140ff898a985f43bc2ec4b83829e2e0c81b83df0c9243bc0bf85610d052e360088f4e8fb314ec3d4901a8cd340dc87742e990b6228c17441b98a6e0052074c069199d007e00f856b01d206e437d826f1ffe4522269c015029a19220dcc01f0cd21f640dc84970cea1fbc074849909a619223ecc6690fde4712334c0e9003e19a43f987f70372125c69186f90986125c325849f0bca17bc0308b0f168232d45a344d3994600642694669803e15ac3348fff01d242d4334801f0ad63ffc07487d88cd3007c33485c9098646ec0dc46698dfa03a400f856b233a133400c84970c9205cc8e28ca309a72fc40a8444b95da0ffc55543c788963c82175cb070b522bca071c64901c640dc187850a84df1bec8e440e989a61c1c07484d3003e15ac37d84d481d3007c31a863301d2172487782eb097609bc0dc42eb803e19bc87785cf0ce2172426986690c6a18c4319856b0c9603a424f86e1171a3ffc2678c2f0bd2006400d87d71c8a1c2448b87e51062337c41882eb0072245c8148fc51a7e4544244831102523dd43ca8d89078e253c3df8dc9217e372e59585a9160137265458af9243e2c8a6c4ca8f16862cc456b8aa914e6079c1b9805e9a7f40a424582af1cc6076c07b909a99bf44d41f04c378fca122a5c6c6fb09a519a638084d38cd203a400f86330c6a36244c584d3195a106469f867519be125c00d80190d0a15ac325849f171a1354385891700c22cec5a08b49202627141759031055e3c7410280df23252e3624b801b00321b0425e87d7122e2e341888f750f2a0b141578061138a2ca45878b4115fe2d2456c8aed186e34525c6c00b241220ca20cc419171936264158d3f803e15ac66f86f90e06135266fc4d3003e192c24f86e1098619bc727801f0b92134c26184970c6615ac34b90310bd21f5c1a49132979340bc4ba466989a6007c3188e451959134e00f80e9037215ac3348dcb09a519a631a8dc90c6643bc137c0e3206e0c3c4d040e3861a09bc1f2401f81d2007c00c801b0932125c6f39113079a038c32191010cd21bec3838e411e6119a638084990c821f5400d9101092e19a24b1c1511e3e258c03282ee8cd319a40438085241e1ed483f8d3f069d19a63f1918884d709ac55644b98c2e300a1e6c7ef102e191c7bc87d7079a258a071c0e3216e1a1400f84992226379c24b801b003203a465684b90df61c1c24f84d500ce18dc384916916a201a403390290dc2080c5e484310cd236248d882210dbe1e5441091d51c7a24bc5c0893d12ee1ca478090e7076e484a5e4d16916a240a466f8d890cd20f9c5e44b51a0522d445a14bc9a1ce25d449991968aa30e7c19644b9995a1a1424b801b093e187426184bb09721f543848dad016e18242f490290b76021437090a301ee088490a921d0dbe407c1ab83930f2a46c441091d723aa39948c08e3d12722e0461188b312ee253c5e48ff90f7e16a42a850a3a31e36268148d88995b1a5434b8014985f1a5c4c8c609237d23262cb87b489731f8c851426b96022c445498b3516561a9453b40e381c6007c24c87f70c8e051c85b91131bce12e413586fb0fee1c1c24f86e122d240a46ca87d70602416435a87dd17022a5c5628977195912e63fb84991ef245ba071c01f09321fdc32381471ef242dc34291131bce47648b7870922c240a424b8019093e1b846ca87d70602264407188c9097245a401c87e30fca17a41e58129035230bc5a890590fba42fc8edcabb0cba2ada5a8cb3d16022c4459a8b511655471e8e38b24985f2bf4586892b164e17c41e38c2ea3b3007c24c87f70c8e051c7bc8de7092e006c1358d95002a165c83f51b1a052260c4c0893317fa1ad459a8b31165e2a949128ae684d7125c26184bf00d61c2413587d7079a264415782c505821b7a8b0c6c10982232689a88c900d5444e3f9824ca16f1c046f34e458fe6480a6f3c01f1bce391424c86410fde20aa722c01f1bce126432087ef0faa006c5df91010c86006424b86e10df21c14720849f02a201941018e4500c22b645a38b3b16662aac3a591f8a0971f541c4832e9c8b258c7224e41a41e2fc271ed1db1c82475a6f3c01f093200648d88de70fde191c7bc91609bcf20ac00f84970d2a1a5c00a87af0dbe08848184b8f8e862d463cb8a2e92ab09fc48bc2c705961b7a47cca9f03ce2a12464c26b241120b6561844515d916960f38a9088032d441b2836915010f663ee8abe849b3de485b92030029007e0dc87f7003e09345c787d6849b06e400f87f707b23bbc32383cd0fad007e1ec824d03721fdc0748817003e4404200830d2225007e3fb870108663bbc825849f0dc2187448b801f1192255400e891f0f2e1d1437d8e3d0e0e1c246978b811846244c47c85bb12ee253c66185a487b306e43fb824d105a379c323873d07b2) (q (ReplayFast.packedGroup 6 0x329c59252eba5d62ec2976cacb213a29fa975c09d18194ba604d916ca5cf0e5c8275269962649a45964cdd8c92337432240478bea011a2dccb25247e3a9435645998c82166433985b8a5cb2c9459c8afb14e2445c54651138d2a1a5c0099112842f0c1c22e8216a5c70d641b08a7aa5c32a5c55f8ab315821ba453e529595d64a54573526ba4d62aa296fcabd157e1d0c56043cd8fee0f3296ec1fb0d990f361e688170a62106a96dc6751316301c96cc1fb0d8d4b5e1558208a5ab1fec41852d3858a09625c8c2ad17214b462b684d4a32f02741a850398fee0c3418789a10a7a465c3bc88112071465e81a91971ab54b0e96191c2931b0eac4c652cf83fa34ca966d1dd16952e463c9924f17214b2e03380650f1d4b2603281ff13814b1e38983a31f5132d63fb8771196a4b16365801f0d8d4b0e31c83e0a58340dc13f5271a4e22d2a16dc44105b611da95fc5a905c21f1a95ec1b10d5106b60d686ac808f241c43a88ad008d4aee30c8d598e32356295cc53d09a54ade29e873ea56b03a492752b38c321c543f552b18fee02140a686450c92158471380e90d060f8c0be8b832562150400d827ea56314f413d807ea55f1c4c8194f4d836a3d32956cb370ee22cfa955cae7200229ba954c82915ad4a9e7a687fe92d7004400a896a9227004400a8013122525ae009896aa4570fa48008e7914b9488600c801b062115a62b485b4887b10f45e64cd5818a33528c5cb4725022cca5c1c7f71705445e2ff9116a29f0c3c91551138d2e462a371c1a50dc5305620f8c14a16b1fdc85a4e2189da38824b0c3a112c140d629e91129e373ef48a74d71861635c215fc415057d011e1b780469cff39fc78d427786de09da5c1c14f17053c1e1b78f0681c71fdc07142e981260ba2371c0850dc5072e37381ca982b019460a4e078602381a47ec01511f93d3e22d92208cd318cc33449678fe63d3a269c7f709a5169e2e79034801f17e400744e38036259a0f9c4e303e5048e2d38122821717d408552a580363aaa918c7f32461470e3fa91c288331fc420c4d5d860635728a7c2ad229d3b7e3f68ede857f0bfc15f4c73844231ca1e3c3b5078d4a1e2359286a41b19bc2e8509b8a96426a667c7f7199d10be3fa842e8c7f0c4c31f49f7870e27da8aec30322b935fe0448d7e918b1fc446250758a9641d2841c5cf2105064e0c9920c934b12644d24fbd855a3ef2523c3a7148d4a8e048809308f14a863b886c6a53f0b9c23a529d8146473a69bcee91a6d39967328af715be2a747918a66a5372bdc56f8a9d1f12299a940c7710d8a4a04363529987d2023294bc7ef0ee23d3c363529595ca2ba45178ade9c1b10fc706529394f22abc7918af0a5232cc45548a7315fa1a945475269a4d22cda517c743145d4a3e5978afb1a262a327afcc0b214e3d7a946d28d1625121e243825aa51b2bc45578b4b24e22cb2824c1f720914a2e0fe8fa90d9212f48ab52898ad61b12943d27b06c6297a942c89912b14a0e0fb8ba0a503467493fd20308da1cf293ece6f0d5d49ee1ac835d14c949e65848a9f161a280c542527792f6212462d526f95c2141c9378ab6a4eb2bc49388aaea47b49cc1978331086248f2939c0ab02de037a938d11114f149be1b18f58a4db3844589526b954a1d0c5534e0d9c1a2c32934caaf16062a543528a78a4cf2b9c5698aa5166e2c245918a6f24cb10fc79152638b52030c0da8c30a1471fbc85190d2a4af0aac7aa9257065949867318b44a4bf409c35b525d9c7e2b7292dcb2d24b31f7455d5257815a037a92ad21709fd494e56d8b1116962cac53b8aef155a49468eb8f22a49f15bc3c9524da0b22cda925c7e30ba10176181805ca493144c4ed5247895e2c0a627c4af065e0cb405b81db189d3c960da81109a5b34b4792524580320402921cae11536345c53252418b22150291fcb25036a29c20a8c087003214dc0a88648a47b0aa40b8806aa4772aec55b8a971da62982902c1f9240948e657583e9155148de2ca8591093a020a150c2a1050148d614e8b769c9f14f45df8e4f22f948c629d897e824f065c0d08126a0a3430c3ff8803199a1d541f78aea91fb0044009905111f948b61cd81ef066946ae1cd91aaa4430e3c1c0834ca43f0bcc24547d996ea1f627b1c3ef17fa220c86f83bd0e823d8a334c6350cd148768e38b3ca353323c9098cc7238e1d2c86f8ae11e4a2b926f3d1a91001093629e824c985f01946174d039602379c681520f8d5247e2904c0f1007547e65728c0b15a147de8f285d88c0317542e88f6f13cd17ee30085fb160d479e0a78082907b053c187883c84233d5487741c9842207220bbc17502ee0cba8ecca6314ca302c53b51c98c2a300a8e2c30d07c546fe35c8bd5011946c616483de929700544a551978fde262c31891c287ef10fc1fb518f812a024435742138612084a5b0ca3716c2408241ec0cd1079433e33090cea3130e245614413882607e4180832ca3031ffc8949212a2df1f648b78012a2fb1fcc00d917ca2df1eac8f3516195a2354455141ed83da09c415751338a7a25fa681cacb18162b7a5c1c30f1706340c008512386f23d5a85ac30f1705100e2238402971b117c22e8b8c9ebb0c047ae90b4a213024404984768b6316c42b850d38016205a85ac7f307be0f740a390b4a16f11ac41750b584e6) (ReplayFast.packedGroup 6 0x1f7455b8abb15822ad426aca2b157910be6898b36803b0f34414801c81c7321c009401d81c61a5c1e6842f104a038c27d86fb1722007426a8012803b038c1e6842f104a13ec37d8b910e0e1b8431a894b057225ac52980150022244c3ca865d11fa00742d48d728c6b209437d8b910e121fdc5b4923289f71fdc2b38ccf265510be1e688250fee10cc3fb88d50df61e2400f90290e0e0f34071916916a210bc8a79229029e1a548cf863d08aa46c462084d718be0f9c12e92ff12ea25dc47689430c6a1f7427d87288c7b35d45f7442f803210bc00a80a50c792fbe48b8c5e8c7b11543fb8917093a18f42988cde91ab1fdc21980e30ace26d48cf82cb18be356a1e6c0e3079a1c042b388d5190e1a5c00948d581c60f3434b87010ace26d446a89f300220b2c62f48d58e02159c00c8d5a8acf164c2cb86d6879b20c42b3883117de038c34b83cc8c6b23545854419968a2cdc3728b02879b01f42698d5b079a1f8c81c43cd8fee038c2698d5b2452467c0528e21122e0f3420c83e11316389420d43cd89a618d431e83cd093a09be2b6826e9c4b14c43234b918fee2e42667c5dd09da46ea5c8c02b0f6609e439f863d0a7a2e446674d7587a23fca6adc0a526550f9696083e49a7f00444f94cef858a0b0436c4cb3966e329c58142cb858e0b2c36c4bef8d2a038a5cfcb3114e62a3c0078afc97074cc45864b699b2a088a4d6d2ab161120de139876f0e710f4e57e879715f505f67858b3681c705f438080e3106e321c1e98087264a087c414846687a720dc071817d10460c3438089b508ae0f4a4aac0671c4920de0be87010fee20dc3d693270dae192427591e6906f05f441180e30e0226d422b81a1029a1fdc1e98649061e01fc24d8bf08bef0eac7d544d58a7613520beccb302f913563d88b9e84db12bc41b417d82fa022407185f708a609b42c893270b1a41fa136c0e302fa09b44aa87f70c8219240748147029e01ac04184d5098213ac24e49558fee14ec8e045f781c605f43fb8089010e3654233426d8fee134c03e8d3f010505f6071817d04da115c22a801284db09b42fb86fb0e1205f44aa830d00361fdc6b583d3245e082403480e919dd25562fb86fb0e1205f4136830d0fee35ac1e98013245e4b5c01545f781c609b44da845710610f4e3fb8d6b256105f607183d308ae11544da817d233d0f4e4aa817d01c60f441e9814d029e02742fb43d38fee35ac071895502fa0f4413686490c8a15840748e270a82424424d8ff3266505f637d826d01c605f40a783d3135a2efc95a8b7682fb1bec13680e30fee192432285610a7a4ad4341901902fa2e0c4d6495584da038c4da8955267605343fb8d6b2632192424d914e92ab05344aa49b5a65602745c986d892ab1fdc6b586450c92389c2b0853d0d0627cc0be830f23622e0a136c0e304da159e186907887a30b443da43cf89f64b82136c4d304da1fdc03e8d9507a22fdc3248675079e48a424d8d7526650f3e1e788251ab63b7c03f909489a70c3c03e426d8fee27cc03e89b507a219d43248d5b09364cea071c7f701c61c0445584331052208c85a87010fee09b44f989b512aa126c26986490f5e051c36c8683058215bc2b387d293e700f401f86da936b1fdc3208645029a4cac24d803e84db42d43fb826d0f4e2dd44f9814717dd255641180e90e021fdc36d86d70f5e290c13f814d1ad6389c1f048d5964a2ce49968b2e8b33139478844d5a4522d6c217c4eb16d106e68ed923a81c71fdc97e859901c642d495a8b5b037212cc21741b981c642d497e87f716b6166495a81b9085f10cc0749229014a12742b0868312aa26d20dcd0b5085e00ac00a80131359038e2cc92fd01c613bc2f2860d0371038e4c586730fee4b0c885907911aa0c348a784d5014a038c99a933a8b331fdc879864509ab1f5c6ca830d014a46920dcd33d0112021c3fb867309aa1f5c186830f229e48dc27581b90b314cf625992c3256909b685a842f00560054009803f04d94cee36d86d7059e1ed2149c70904321b6a136c29304d94ce627092a4a66f4a44593533593164b0c24e863908324cce3da907ea6631e5c5854f2d9e5a2cb2961c6730836262c33a87f70ef209cc961450d8fd6143412c532fa52a2b82996cc3315f5356e3bc8d5aa6571b6c52186d6a5fb1fdc37d8da308661f5c18789ad014a1b6c36b92fd254a08642c8853d0f694ca627084bd13254c9e2c8858d0dad4c9636c85950db5085e1cb821698bf1fdc62f4ccf8fee46c4667830d0101317e1878c5ea647013412d5321a63e1b142b1806a937b01a42b189bca63f1b2415586c4a63b0d64657442fa572053485a842f00fd4ae6042808725714c6e1d68e2aa633021c9585317940e480298ac0c306394c4e30885e4a623270c5048a4910b94c3e4df8a05148a2172986c56f0f1d4c2e1ae8d16a09f1834827519781ee0e648cb8eaca41f19748ec81b5241d4c2638b92f2a36346c41f153078fba2ad2982c82316954c0e3a58aa6a60303fc6104df3934204046f952ff9006200490e874b198d4bf68d28648a5f74bec57985f514cd4bee2f885ff14d14be628e851b0aca16d297bcadd1e422c4c9498b2ca0032b445838ae514da2a8c1f49000a5eb3d5c52f52f3875a314a978cae114d20d8c55b4e659cca2b2a2dcc5b915d14bbe5918b2715ee)))) (q (q (ReplayFast.packedGroup 6 0x1b0430487eb06ae132c0358e19155e132458187fb03b629e461a864b00be2b743fa8190986b13245818b2d0bfe2d2c2658e19155e1b040ed84c3093e17543f580b701a20d5c48f81f1152a010c61c882915e206d41ff8c3518e130e61ab8b2d168a16a43798c390a0138660bf81ff00d5320e18791e698bb079c37387551fe906461ab8b2d0ff6296450c89d30bfe31745788831036a0ffc64f87b712ea25e44bd8875115a24a442486af0d5238a423c85a30b3e064415b8b6510b6228c16e8a951af60e5c65f808d158d0b7663882dd017e214262ec5ff167e20a41d48b4518d22a542d48d6100861bcc4ba8d73126623b43ca8ffb09fe2cdc26b8e92949f194c95e4425884a2c3a523cbcb163e2cac3268b108d434bec57b85f914d906be5528b17035e2c8a287c50f007116b641a83fd109d159682080d9102a002c28cc4c50bb50e9e3848cce8573190c6418145057208744f941c9a64e15020dfcc4321b6116c5c941bd89c212f428c40ed80d6301c62e403f8c1e00fc0df80ed1c4606f402483a7024a0364385936326260054527403f81da01241d381250196388c0de81bf0392138401f41bf837e012438584e50a3a16b403581f905e6291a0e4c1ef0392004a0dfc3a701aa06fc70c40ed8c1e0e9c024870b262603b461084e50a3a162c61e40ed8e160e9c02486a10c1e03b40d081bd00fe386427080d50a3a146c2b29151243e01aa989c21905da09628abd15112be01aa7edc7d51bb2086c525443b85ae10ec7ed50a38dfa1b120bfc17f0c261324509417f81b6019458190a314f24c4c578915726f24dfc563836302fe0ccc96781f7152a010c2ea864b16fa05cc59685ff036a284c26186c10d86247c05a883101ce043c43a89250d521abc342859b0bca03ec8c1917919de1f4a0bfc0db02fe36b29bfc0db071a31948ca832f0d8205fc2ed53798b7631aa989c39f1cda455e8ab84c30c12284a852c39f1cd9428e89680391867036c1d28617214a04a2268cb13248e4de42689313164113465a28a9516262cdc20c924716064de425984d118664df43259035009e428a9bec90926f716fc5894c33896635bc45b909d18661e5426b8ddb20361b7c48b853d16a6026a989ca9508322c0c59b8b45165a19342d485bf00c224245ec8b49116e248c6198ef71a2a135c53c868526254de65819377962617c45965375a11a4bde1d683a9072e0e8c9ba801d25ed4dd61d18397158e0eb41d483571dff2c845968347955e2bc453c8b131432274c0da91110c9a0df42fa8b4b068e3b844868bd910461a2c459884912462d1477f82db197e49f2945c71907464a2a830c301065e418406d82ab00d54dce7168d6aa12f0ffc171909708e14dc623583131e014dbe3ea860920223f5c713536d959e44a4550536b956244a454b41d783ae1f5499286d90f661cc47bc8012a6d32b644038aaa8b4f1fbc2d35235a46a45f29b3c6950bba4cea395c2670e554d9634a84e726754d8e37f932aa48f2c4c9238b36a6c34d24587535f86c629d29aec1ff0d8d4d6e37f9032a6b307ec4e050778eb641da93cd279159942ae10f90ab19e14d5e5888b0d16124cc457986e51ae549de93b8c0a8bf71be436b45f38bf629a42f98a6ca6ab03a49a9d24f22f9141e2838f86a6a307541114f87960e2b8454f8f8714d14d3e5808a2f16690a7614e827ea0d30fa421d826320d23a5a745c79b1d154d3610d891aa68f4d1c56a534b836a299a7a0c21526492176255885c8dd738cc5a086eb166138ce7198f4115214d2657f84af16652dae5838b6b16454d1e5658ca715a52d3e4e081fb00d50d961b28b4e9f0b3e1495f534587d621429a1c6fb26554d063848d74a67f1974780533d80c22c3a813d02719c14cd67fd8ae6a6672c945918aa31ff62a22998c2eb16194bbe9778b06a5c34b84324532d944a3fdc51046eb8dd62a3a98cca930eaa2a3a660cad114c6330456452fd815a26a2974c305065d4b862c6849b19b9388e1d38e22a0eb2d0c55483f515ad19a60c58ba520e9155618086688a9f15542a786a6a5af138424e52d39b8a205a792cabb14c23c9455951e3977e1904322853502822dd48f152c39d621f4a960c17b256938561798e1483eb0bd40fc825a832707d4363411f8326047a95acc0700d6205c15486c6a56345e436b414b82963372955d3271b4e1b149659320a45f018457f8b410dca2cca35fc6bf003d41ae835848aa3cf0c344d451c1898610cc3eb830f13e535f60de8d7ca33f2cec599874b168d453e10c86dca1e706cc23950b589361b5a84ac21b22d942460f3908987d2453283fc36d14b940e61ff931c82eb070c0ba9088a0331b9c85f4ff3a5d2290c96942118c2e300c06c83a50422185c1d28b55003e1faa713d1e50ba914562da851497d325d44bd88ad1092389c5f44f2b9fae1cfa713c3ff062d38963c4801e9c4316a47fd90270f7d35d63d98f2a9ab72e84759820100d21332667c21b072e321e5258dd898bf2b2c56b86f314fd3106993849b265509be137801e97df13b49898d8493ab27544ed4b918e821b148144b698f661cfa529c6490c8205cc0a8496ba5ca2ba24a5caef15262c04595911714ed244e5708a8515e62c2488b8a6891fb0e947d5450d8746143246ac177038518f658391ed161918d65368a67171e29c227dd16916a2) (q (ReplayFast.packedGroup 6 0x4b347b88af1162629e42fa81b524de302c3ff8add1c8e4bfe3fa8d6aa4df2c4c4ba8979120e24a42df86af248e166c68f4f7190523dc465b4db589ae139c56f80430dda12bc6da4f718e0233f4726870119fa286c523807b1ebe06d43ee8ab710762ae455885f50d52248c5fe88a10ffe189c3a08f7121a93db692d8701105233f400e926f259a3db492e52c38fba2b7293bc7011dda1fcc4b84f6d9eda2bc4563927714f13db665b8a1b0fba3db295ecae114d22c4c9788f5f159949be3808829003a3c8492d807b19fa484c966865d23d62b8446683ef17fa4bfc3d38f62a3eb1f745a551eb8cba49bc53451bd960e2dac35085be9ee31e9c3fa8f70a2ff2c246cf8b0aa2472acc872c7dd15e142be55990af15893c8679083c723d543567358ac49c8f391c5a55037962e2c7c3a58b189fab427c2e18ec3960212bc59a4ea395721114571407b80f607dc77a870113820c0c8de87cb144e036c6d6407b80f63a8c2768e929d4701ec3e5903699f329dc5498aef22462b6a4b4cea30d510ae62fd87ad268501ee38089f3060a22ac6b4807b12d24cac00889b51486139c67782cb25861dec3c587690efa033c0e482b90fce1784197817101690ae638080cf148631cc67e830510523fbc1ab8ec30796178c20a87f90572192c7b687dd19f120161f7880499f32d2c5788dbd165a29e47908cf89edb2aec5598ac7158a29847af8ab0882b10541ed4ec3816a179c0a2869892d31c044558305258e4b24414808501f60be44b48f6d1ed63ac48bf407b8e0227cc41486d90db61e543d784e722f203ec5d88f6d0f1601ec7614f6d860a04f47b64ec38e021b142738cfd1052208c7ea8ec31fdd3f5607d83050c121f9c2ee84cd00ce071c0d38149247901ee07d8d6919fa0c14963843708c2118c0d2819d0fe20f342f380b50bde3f5403d87dd165901ee05b83b50fba2c0c5a58af126e62c4c54a8a79008606d450d909f00f604427eaca47156e2b1c562883b21ca20824b4c0fb0daa088c7ea8968a06f1c0436287af0f5a40cc24b80150db6088c63f80ff1fab06946064f7d8b9a46ba761cfd51dea22ac0fb832913e63ae4995801109ce1ebc67792c29d7303ec7be85e69cef1c5c5eb4ca591ba238442d80570afe47d221ad037086a0f7a41dcabb0d122ae217ec60905fa02dc2ea864b1e02176e95e897a84ef182413b85d50bae15ac2678019092e39dc08081a30bc909de30482770d0a45245d480a9049e037424b8067099d09de30487eb07520d5c11b8ec304ee2d2c5958a77158a2ab457781b5088a329423942778bb622b44ba88b1125208dc30487eb06ae0ea4761827713a6286452c8af1165a2cdc5818a79155e2b1c1ff85ff036a38a475c86ad0d52110c220859f0cc6216c017884e84ef18243f583a9044a33ac82c8cb720421f745b78c9f134628a45308abb0ebe198c41d82768bb708dc30487eb06ae0ea405b85db196e08dc30487eb06ae0ea405b85db19d6329418c4ec3816e233c45685db19d602dc46788ad0bb60c646528cb78fba2aca652c3ff23b9176e5788aaf194a2d2a17ece23119e1f744568a9715663b0c55842378c121c243f592f317ae0e5c11b82fd0bb619dc337880d0c121f5c65b85670d32068c2f484ed099e175c056824e996f18248a48ba909da02c4267824e8bb70bf438492f30c121fac1cb823717ae209441190111b5a127c2898497099e019c06e90d5015a1a143eb807d0fda4b745788b2d166e29e45578ac7167e2b740da8cb70bb6233a96ec91b13124af64248e238fba47ca48dc3d90fba2b045598ab10f2e324a289c5e90bca068c71142fd8e124bcc30487eb072e08dc0268bd7104a208c95e84cb0986246c6d68513175217a42c982fd03f607c403580d113410bf626192a10d8e3bbc603878710163dec06887d70d3226848ac808505f9246e5be881125b1144e2898ecf03e23d0410a808525421ed448d52bd8e1240445be881125b9487e1f48f05196d47ce55d8a9714c22acc7c48ab0a3cf192c8085103a3e601aa82dcad115963b5456b4f7b9f8219bc3f78f7a9c473b3c08085d5003219dc26745db968a1d0c0308b49072e1ac449986b50dc2106430982379dfa2f046c680a901f63f0434c8e730b2e091c3ed4179933a08dc0bc8237008a185c1ad908d152908de4568b37075a2a541d58af11cf22b740f38399158e02341ff8b4b0fe20d5c18d80b707ce13c463a80451126208c3f28b4505c608dc10586db0bb6127c86045db89e231d40228b3712663bc43a088170cee3ff48604179808a185c59b84f1115a44548468b4508322a5401c81e718ba2d2c4128f9f093e2e1c30b8129024a176c0bc905a808b01144ce484d8eae440a022c907162613c49239377008a2cb42df865d260901169bb84f1248e2cdc5a28419165a24cc5898ca7167e23b42d48501175a010449981db03ce07a454a9017158e1ad4456890714b2274c3a08755169616fc3f6864b1dd2205c42683e71dca011261ad31b0ff62bc4418870d1bfa1fac01c8399186a192c2ea85d1019a035c26584c3123e38663c58c39832601aa61acac707fe4c7464f80b712ea17542eb88ad098602340ed89c102f2048407880f51156038c48f41918996386455786c103b601ac30487eb03220e641d580d7158e2bc42ea83ff0c96200c624808c8323) (ReplayFast.packedGroup 6 0x34ec756819711a93b0e2d486e7222e3bdc47988ed109225448a0881f213939c66b693629cd72c14734cb1514562c7a6b6c709220934862d48ee29a0f139c68f8fad0b164cea681cf271ce133e67498e690db5339e6318f2f01ea460a647d0db09da086c37f9325269a35c44f983091baa35b49804b79872e38aa4b4c4c30bb23ef4365462d800a028c31686290af614aa0d9c1b302b611e2402c617186608444478c030ad61a022d7ce510d3115567fa905e89373a4c2768f6b0df6289c0e782431ab50fb61f68b2d0936155434283ed0ff6026c1d1838d06ae177c03d870110523db45788b37152a06d463e86091b1a17945d48b0318ea135c07385ff0086043c439887717fa22dc6058d9f09fa2b7459f849f1a0e175a2aac3ed013640b42ef807b1052126c5788b37036a15544918bfd1816367c56e92ff167d155635486ab0bfe166c68f8b028937026c1d283ed14f111d6032868087db126c04d83a3071a1fec7b683ed205a0e941ab87011052347c6c684e717823bf42d787cf0dba068c5bc809d0d32155423a449b81360e3492c43ed81360e3492c882900f6177c04d838d07da47441d28d6b0fea39343ee8ab310762ad473581b50bfe4a9a1f6c09b071a0e941ab882907da496423ac49b08ea38fa24dc5df00f61c0441487ff191e1d0477687a724ee126c80d447592f621247268f211eb232da1f6c09b071a20a41d283570bbe496472684750bfe0fb43448ae31ebe2b3a23acadf1ebe2b2a1f6c3ed12f224a435487dd036a2aca1f6c7fb10061f74857409b8bbe01ec38088291fde208c2f78999013625a468183ed1b6a33f4306804d08ea1a245358ae31fda2b3a23acaf114f22b740da926f18150fb6380882900f6177c7f78823133225a46818cfd0c1a01347a6915f07da391c5788b37169629e4581924715ba20144ba897b1266241c42486bb1b02316c0ed80b7232a2b1a1f6d15f0e0220a42ef8823133201ec4b48fef0136340c67e860d009a3d34342868f0d1a430c5778b3514ee2c047618b3d23ae06d440c91d907da339c4868475109233e2673c5ef19fd11d648688490fba11d46908ac487db48f456d8b01142a29542f783e707da2d94131832f016e171c481890d127a218c3ee872d19ce2b142908fdb0c91476641182ff23b90fb656d8aef07d60fb453b81b5139e29542f788510b463b8e77186aea2ff0fb49a250c3904625a48af87011052177c4cc807b1fde340c67e860d009a3d342f78c8f12ea241c8618ae719fe2b7a861c07b1046266438088290bbe25a48af8c8f12ea241c7f78d0319fa18340268f4d0bde430c5658cff15a5457e3809372a187208c4b48701105201ec2ef8fef1332340c67e860d009a3d342f78c0b12ea241c7f68a6f19fe299a7f6c07b1046266438085df181625ec4248975120e0fbc21f882912d23fbc6818cfd0c1a01347a685ef036a3fb462d847505aa430c55e8cff1569430e6458a8319fe2a2a7a6cae116262c4456692bd14d2302c21f83ef1ebe06d44bd837910922a1423a8d2184363482681cb2b23f225d44838cfd0c1a46f24b4c09b13321c044118fef0bbe01ec180801d19fa183497f8d0312d22caa681c5ef1a0636d43ff89751266241c7a6868918d6491c2df4f4d960a2bd458b8a6b1b0212bc05b915f0d7536d65a58689163d340e7238689206d026e03d882313321c047f785ef0bbe20a404d8b0715c22c4467e8a69036a1aa44918bfd181645fc97f8acc813701ec41187011fde17bc2ef882923d6026c5918c7b0c1a25a43f091f892d31c0467e807b164626642ef92ff164a367c62391bc81371c04414807b0bbe3fbc4cc85ef01362bc467e860d14f2491c46dc1b512d1100e56e801d1641026e380882900f6177c7f7882323d617bc46d8bd9120e248c4ba86a90d4e1ffc401859b0e82154c20190c3191e33f477687a7241e476427684ef0fa61b64677809b0fba2d4c8578fdb1b6a2a02201c701105201ec2ef8fef104626648f5890712ea200c14b85ef17b2248c72e890310f62f4c00e8cfd25fe40dc68186270a4a367c38f8a05137e2b9c20188209a0748fc57448db8e0220a403d85df1fde208c4cc91eb0bde33f430685bf1a060c0400e8f4d095e2b9c53788db162d3d3656f8a6715ea236e0da909f0d5202dc49188db065d340e9bb84af15be299c7a68d02a6ef2b9c5378f4d218547ae2f78b2b15de2cd467e860d14ee2c040da86a91dc73b8c49249998c123fba2efc7011332319430485de99cf29dc5498b2b15de339c58051e19cce2d2a882c2ff199d177e4cc870118ca18444cc838d1046291c17f870118ca44142ef869723c20d42882c7010c962664632838d05fe208c523801d105248f48f5807b0c8a190c3f9932726ee0d4410f89d5003207240349104a6ef0bfc1c6807b0e024c74071821f0342443298ec9db015227528f5cfdb22a6177c322499980f61c04414899917ae208c9798609148e36a400e9213263a47ac8d493739dda13b493b51eb92f621243ee91eb16594c764cc88230e022f5c30491f51b53476c562499990464b343258f71263a496c3288fef074a1c0403d8c7d133236b480880d301b6268477e87d71fae22ac0718da926c72ae43ee8b209b531fdc34b8da8a63b18247b8530591da3bda7b8c8231edb1c0467e804b00f620a492d8f6d148e))) (q (q (ReplayFast.packedGroup 6 0x1ffc5a54ba39cc643346e587c496a717bc5868b05162231ac9988b07143e254c3e247318e124d040b68059003a1fcc6b487d700fe020c29e8f790ade45c40dd4127807a05b402c8741083e45447de840b1b66158c09387f3049318dc3eb41278e1211f48bd83e707361fac2f78a470c1a013412081db024e1cc473889a9049231ac4dfc689160d26a657b868916051cc659b8b230d122c5a124c4af0b7e24244838b8112ea3c3c40086e51685049e0938b4514f22c845898b03165a476459b4127948e3934093880112ea25e448389290fba2af455a91bd0d4e33fc998412796862c0459a8b1f16224764595403d807a00fe38492f2807b00f41f38059007e05b44d48db3024d091672c89be824f33143a0922f100225d4499806116664d8435a403d87362e8c065803d00fe0c0c89f403d89da2e8c0658059007e05b44d48db325a2049c3d886df042a378c01e41279746032c02c803f02da26a46d992d107361cc436b86df0e12086410a8249007a091400a8127132617bc99e8d4b19891cc602c803f02da26a46d992d10e5e1cc43d98015093a2d4a6d5c21503b135f622b83dc97470e6c0b689a922ae158c6d98059007e4b441cd92e91745352e0308b41166630246cd8afe974748b412b49f388ae00524d4c06700ca107c06a8bb90f2523be05286d7246e4cea122c219048a35f400a48c7814a1b7c241809c8f231b6499287b48eef2ae43268aba890f17b42f384e70c3505b640587d7104a05b2241c1a51b55020e00a8c41209902061818305245101661cd8059010615b42b1856f21960204210832d03de095a234c7971681020602c80830ada15bc8658bdd07360204234821503de44ac0ec82530f121ccc36c870b009a41c2129c70505ee094a234c059010615b42b1825788d201fa120c39b0e12121a0fac7f323c9020602c839b065e0cb406981ef03ea01fe03f808083eb0e6c02c832d03de0cbc06980830ada158c2344083873639b48a8910280b30e6c181830504ae27cc02c808303ea130c2b6879122ae0364193824083eb020c12b8059060a0c0c4f9839b17ba1e2417b81f50ac615bc96b85d901b20c9c99141f58106095c02c8bdd0f121e44182830313e60e6c8ab806b01b207d402684e1118d020e12b8059060a0c0c4f9839b104e120c5ee8dd301061e348ab82ab01b21e34179825b04a6013410c84e125ae1b5c99387b489070e6c261856d1ba61e348ab82ab01b20902041c5630905020604180810029120e1828303135211a6052849c84af1c240b6c2ff2061016602c83270606036c3bc80d901a60e6c4f9824102da01ac179825b009a138496b824b8e621b5a120c56d097601ac02688ee82db35d403485631cc2127496b86d5009a095a02cc16d1aea016480581bb87363d548dc91ab0f261e9c730405982da0e6c7aa87ed0ee21de402c877716fa24d419a922d20c20c144d4846d0bb212ec24b8f2b0db61ec41208a43037606040ce848a82db0e6c7aa848302da493c3bc80590eee2df44fb833503024184125848b033a11a2241c6ff0e0a0e6c7aa87b304322e8c7aa877716fa1b7c7ff85d882db1c1437f9373073600543d8924f0fda1de402c8483126a05b49168d4b060a26a429c8e54a49f1bfc382839b1eaa2e8e9278ba30f254dce1cd8f5503761de48ab924f174715b42ec455d8f4e019c034876d0fa615745d151e38fe6478a5d1cba30e7621048074e5384361c148074c09961e195c58e47d98f5e1eb400a44b3981214ec3f986950c8205cc3d884b312fe1f643bc924e89cb13947294ba38fea2e8a9b1cb170dce2a1a9a2cb350dce2a4a95ec6511a8d30768f28c1d0c8d4ade1c58eac81e322ac2f285e701e203d407180a4a54f073c11144138712104c5be88c49a1f210439f41c580923b1c07b8d0f0332071293bd34d191e086c86d8b9303420d442768380a4df1c4c86d8ccf247b0c2c18480a4a3ef43bc8fb522b8986093a70bc5a90ca235ca4d6c6f3112a22dc6828e1709f923e618983e9062e26b491588f89a4306d4690520f895e299a8fcc38d065d35ae3f88d6aa3d742345fc8a0a91af0c0420b87f111ad44de37d86c4a1cb2acc41290e491af44dc46b4e738c12139c3838d8d1ce64be28ecc64d1daa460e6138db09e271d546fa49d793ae3c4c77b515f836a17fc357450f99fa184446a857701ee092428785eaa20b2be43a18afa9f2b153c2df4ded8ee23e5269fc779102d2d363268ee0802b00445a640139ae637b485f401180221f8c69f4011802a004400989a09a7f004c00a8d3ea18701941398edea15f1744318849ca0bf461c95b4f6d9eda34de1d1809a851f3d2c222847308ee0a3c16d85a90d5a34dc357501b875a3fb63f58717106130862f285e90d2e1a541e58c210b6e46c27f2c5d71eb315ac6d643e190520eba1edc3e10faa0f6a519d2f90b161472473cb130cba2d2a437c0f501e2038c01d412d8bc6068c99540eb96062a7456f85bb14ce399400e8af50c9a1a2452b40c1808616a43268ed50c4e18a449289270a46149443a88ed1ade28cc47188e710de3d3442881b102620304096811102120d9c0754f4d8e923f92793c2ff073e44345f98efd843e4c72771c6891a2936e604d838d1ee1309625786ed0bea16a46128ca69a7718241d28c3301b220140928129104a36e246ac3a505fe) (ReplayFast.packedGroup 6 0x33c03f4c858f0e4d72281c50319094276379909c9c371f5418083051c36126403f4e998ed23a628a7c7ed0e7a49fc4b6841b01d63da2896c7ed0df64a0495087711ad6106c3628817233a03ac7c950cba60a2492853c86111810c3e187807e9fa30eb488a4c8784361c146434e6189da1b6a053c395014d316e8538478832316ec38b839718d61faa0bfce6116062b74358871d0b7605fc54a81910e824ab43b48db316962d1450991290de6127c4ba88ed165a20c42d490cb14f2247e2ff8ef6832305fc18986c5099606445a587ed18ae19bc7e092c11ed1064636381db02fe2a5456e85bb032229e48658af106da017c32585d501ae033448f419195ba0fd43fd86c703b605fc54a8373062e017c456864b12ea1754400819100ca247c0568c6d23c1064636386c506260644100417f95ba16ec5bc8ac718b61b1436384cb0986076c0fd81f100d601fc06885d50c9619e45a5805f02fe3f4262dcadd0d621c743a092ad169644a44bd884918b53f461ae8a789cc3184c6fe4c5b969616ec8968c5b18d638aa62dca7915ba0e5c1d48ac715e2316c5964c578d8a1b1c93f896d0f5726942c887388f530c4c59b87a90fea0c4c59b85bb225a10cc6bc830f00fe31ac91547a98fea10cc6bc8eb3061e130c03f4715a3823aca33fc7eb0e2a20c2064c10f0222028406443778f521eac00a41918ffa1d0432587fb23c2007c1bb87f31c8e064c363819113390dde3a0801f165a02dc3fd867f06ee39840b7817b01ae315c53c8319185623340308b490fae34d40e98ac70d8e316c59b8af10eaa3f421bbc7fb0cfe1d0400f85cd06ae453c323916f01ae29e41bb87eb169145be29a8741003e005c2e6891f00d62cdc78187550f4e2d128a7c7fb0cfe1d0400f80170b9a05bc48f8b370eaa2d148b7819f0f4e478a33fc741003e391c4f384cb032619fa730c741003e005c2e6891f166e1d545a2916f1ef214d403587a71e05315e56e8dbd1cc2279a287c2ff07323ab42bb8c570a1d37b63f68dec832f065c0ca835490731f7455c44a79072129c428513986020f8a895c7390b221cf270fc7b11c3d440e39c873f0ac614fa45ac7f508ba22d2874c4ef0ace4522865cb131873185c61a417f9626185c0bf8c3587561faa0bfc61702fe30d4557491f8ba23cec2658db31872247a859c82520f742745784ff38c9a2c84557864b20f61edc38483a317ae3c1c6b6804d1fe62fdc8d2897189da25c27f9c6950d2e17747f9914f0029415e043808908c9134655787b709a22c0c783870711fa1834273804b146728cc36b44d1955e16ec3db8af109e216a42f8905719fa1b8438486fb152a2cdc923937d170235bc6538d9d167e1d043f684d0a0af17c42d484f10b762bc40268a79201624944918927112623b46b79057248e446a82bcaaf15e21edc37d89d7152a4d6c1d181fd0f0e419a4ebc2e30de636743a089d6a00719345904f079e0e08dc5894f078b7639ae97b904e99d320945784ccb8746413a286c09b11fa1c6417f8c3b22f6086c86c81a103f2119485982d10a1a1b7265bc9251246241c5fe8fd519d242821a3cd6b1061089e58d8e6b162d03ae00e867b1ad603ac55787dd152e085e18383a681d7007433d8823200603ac596803f0fba085c55d40eba0ae007433d8823200635ac325803f068e089c0758aeb14ae29ca075c01d0c9619ec6b590031046204482b803f068e089c0758ed314ca32dc97d81af0b7e1c4c8744cb78c1a4b9c66540eb97b2248c68a80eb0c1a4b9c65b8ccb8fba332a1a3caf116422d1453c836f06fa0d1c5ec8ac712460e5c805904f01d5089e3448b1b14d6030c3448ae306de06d42fa89fd136e1a3c1138af50c1a4b9c41d8ea31e0e0ff41fd85c1121a2f64424892305b649f2113d00b044e2492838cafd1b622cc282bc03f003a19ec589882320061f7455b8217872e085c827804d0e124252233c3e307ba067423345618ac2364a665ca9714ae29820d7c1af199603aa0d7ca6f035e2b9a665cccb20ae2aa48ec8aa0a0af12bc665905715c647645754ccb999629ca82bc0c3036a415c2e350619da62f644918a572399254e4a986a6a09b2aa452f8aa31536402c54e5043965a2bc45a2900b8b52457a801c01d104a19ea7dec9291da93326068807e8823104466444518c4a20840c682bb08a13d565898b07160a4cc450f4f2ba1c24332738c2ff03831b24363856d208505de0bb81c09cc31fd413d91c49cab19448018df49c9b376c6c9873a9b9745b40428ff285a7005410e91390f660b4a6aec5e9025a17926a9c6c70d8a07fc265806a974729e43cb8a708be717cc8ef4793802a088c91942578dfa05b2125c2ab040505b62b3932a824f1bfc7d440998bde02642f485e50346461c36b870b1c6d0266273809914ea2c3c2fc8afe807b00f438481271aba1cc40dd92ff02d906ee2b18d93049505b601e81271aba1cc41cd87090fd617bc0b68059037615b43c9830504ad2d4e276849c8f271dcc0348d5d0e121d041778ccf016e49b452385c1120e25d46a587ff23b906ee01e81271aba1cc49a0816d00b20e6c0dd8b53065a354c155879296a702dc52387090fd617bc9a0874105fe0c1472a832700fe037c3ca80650f262f7425e849f009a096c16a8b530b8e24244838d6f12ea352c7318ba30f8a2bd42d48b149a97)) (q (ReplayFast.packedGroup 6 0x20946c28dc48af71fbc3c6881707ce208c41283cf003a1c1c38486fb0af6372c933850724d649a4511928f0e862e7a6e5c7ef0f1a208c6e5457b8fde1e343f188230df61c2438386e1104a15ec6e5d0d30a62361604090788f1b208c1e787410ac6268437087070e121bec3c68dd3055a1f943f19257104a15ee41183cf003a1fbc933857b24d23cdc51186a11cca12bc35a8d35126e24e461180a5125222cc4a785e520021a143129291198616e24d0c9a1216a0722529c4ed0dad26862c887b52482021462043cf8cde0f3c80845a782f60aa4195842a879f0f3c33785a71b5918061ec8b3e879f19bc41289a115e22ba44118aeb1ad62a6c3f782370c1240446d68a810c0202dc06b8d8514a62b9c1e781e7223a3fea4d0c9a1167e294c1ec49a19342208c5a287ef1b95180633787ef0c01372e6ca8e62934318244d04a538fde36524d0c7ef0cde17444f381471b0a05346b5814f1b961e5c1da84332202268424b8d9502da1c245298a7b04ce2a92529ca530f2e1ba482c4dcb8fde35ac3378aaf165a18242e88fc113ce051c0a78f6f1b0a2cdc8938a9519ba2c0c25d843300fd36162658c072261337637982e30e86409c7fd4c89816e423a641c1e70be2414a26ac7dd156a2b0426a8ac498bb2d145a58b03166e17c46cd485d96e231744ba42d985b2217477b41af8c9a1a240d74c6b9796438a62bd27115e1311e6238ed297d32cb45898b21169a29e25dbd2fb1da616fc70d8a6e94a71f7453e49bd83b64532283c4e314ca41fc52f44e389c60dcc1b78a8089c72a6c1bc8a7a89bf2b845728ed314c9134e5a18aef14ee2cac8058b0081d703ac592408d87fe327c4ba8907115a023491d449981ca4a5424c8b43167a4d3c595449997d22fb2075c0eb16150c868018b12851f1bec121c7710fda02d4950824304ea18243f590930642074c97e8c831f82315a13ac7710d8a4a843f69281233a35ac7c942438ee21b1495087ed0986130424c92811ad6453a10cc01b0032413c30684df072e17942f481a31be50416943927b153503ae5388b1906fa2a9a05ac237016a134c075807f09c608545db40eb816a35ac3f882370e2603ac9798823003613b436b816f1b2a0a4c07d912d0ee2130464489bd0ae103ee46487b5010e361205ac8250e264bcc11b8823016a3a4c14990db173605bc02691c5054e439446485e50bda03ec03f8ba10162076c83c8f211dfe2f64615900118d6499497880e481f73614043933a816b02d438984ef1aee4bcc273804d1046372c1cb925b104608dc38992f309ce13b45d081db03fa02d42778d77009a372c1ab839701ca03ec92181051a2e2a6454b84390fba4a4a082ca6114be4a6453140fba246139c97d88b110f2041461588cd1252208c07280fb15ae28b44f68acb1562298c0da828f15b903ee0728c2b119a3c84711929281cb2b8454f8acd07d2452c28340b589ce08dc38984ed174207f40ed84e300fe13bc979821b04321b541219179104a38ac07d85dd14a609d43ea87ef0fe2202c79091231fd63bfc2668bd91856220c033900101ca31ac92780b524ca04ac5e68a9e84eb208c3eb827501663c8466e91231dfe2f64615900118d649944df92dca4cb49945358aa126162ae2932c64d0fba48ea927cacf159a298c1be8a9898d731ac9498adc9dff233407c92870fba3bfa916c2ff060a029475552298fea46ea907caef15c24cfc572512f8a4a44ba8f9ca630bfe2b424dfc9bf1609144e2f285e90a26068c84dcecf0bad3cde54b8a7d156e29840078ab494770b745b24a23953e2b845838a85159a29a44cace79185a3e2246bca651536003c57048c395c610fc567489d95462a6497a8a9a8d2302d403f40f9a3e62b1a01dc0f9007518965408a7b14fe29749328a848c3f18345518a8915ee2c8c5728c9515a115ee3ee926885cb2a5c55e899514f905be306870709ce2db42cb8d5c81571d0c3738d0112a224cc35b81db129e24fc8458a3b0a961f744a68bd3104215ec5ce80611cb2220c5fe86e90c3a1a4430f86890c4a367c0558263077e0f9c172889d19ca28944f2816e913b2944508816e85cb28a44f4816fa2fe2d92055c7430dce34044a889330d6e076c4a7893f173a09741338b2b15a20c0420b87f114460f8c055816f11ad099e37387431a02253c49f8b9d04ba25440308959109224cc37486b115562a644618437088a099c79b8aa084cf1ba454c88c3088e11244f28a250dce1d0c680894f127e2e74845852516ca227417281e503be099a79bca97060e1c7417182250fee0f7499983e712e6297c4f58eac91871b9c3a18d0112a201843748aab129e24fc845852112ae24a44a68bd3126611ac3db822510421a143ee8a9711862a8400e87f71e6e19046c6864b2099230e38e86b10d124cca03bc57b04ce227c46180770d22426a833c12b07b516b6546874b151500a60148fcf0b5a0c7a70dd20f14d134fe3f68d3e908f211c8054e0f8606386a529ce0f22590a9e1d181fd26b6096c15390668e630e7c00e8cfd009a48a40fe935b17ba4b1c98987311742289c8ce87d51192294c3da506783fa419a915c60d0e22347c2738f6b0b164be2914c01b2505479626086caa3bf4d2c56f51cd898201aa720d27f264e2692409c1fd26b6301c4098e40a38b1fb494051b9860645be182807e819f) (ReplayFast.packedGroup 6 0x93c24f86b9127222cc18d80b71b5a1f5c31986988bc702942f18dd48c6f18240d2809d002a0b4416486df118e13b42f18d3506124bac79491970c6e093a2e9c06116821bec5988709151e1b8430487dd158203f41858ba90bd2164c3698e571ae20d445548137034a0d5c1cc81e71d9a2bac00a8a73119a117456b8f89164d083e5a28061168218243ee8ac1041e03f42f48ba90b260c2c3f58397151e145457e839914e6010c1c98aeb06ae319455487b50ba63ae45938831016e17fc0da807d0f1a04423dac1a51369083e5a28061168218243ee8ac121d23574052821f0db21ed45d4820f1ba91ed65a287dd158201845a0860921d2357405283090fd60e646328397151e145457e8a7300860e4c57583571552039c59388310bfe06d403e810f0f1b2b5c43a88cf1f1118de2678069041118d6328860187fe327c2edcc49137114560308b410a171c1c05444fb8c9a12bc3768c9a835f00fc0d744998c224c6c0a5825509664d0400a41af89320c4c5868b4514e6030c0d78825168624ac27d804d0a162c6c00e9075240225d465788ad06ba4c5456081db202d142e189837d120e25d490087dd005a2b0227dc499209d06be5868a730bea0c4c5a28aeb137a444400e8b43163602d482781ae89330e5c9304481846e0bba230c8dd11c2226c42d8057174e1a2c7c143cf81b241721e5c93f17fa1d2c80f8d9f0e4e0c0432585210c6d0c163048e7685df18243f58293875220c212ccc8b090245ea12ac0fb0c1205ba10cc7d90db9037e384839701bd04160828a61152e0dbc559420795e22abc7238b6e816702cc324850b049d05be38480a902dd07e623081a682df03ec846839720760544384827682a3185c893414b8c2203d471c40fb807e0202054c16f187902060548829003a020407280af251a494c2ed91a881cb1c241cb8fdb209e34d402680dfa02e322c1518206815302a4057883081530ea405480df209e02bc27d40df8e120c2c66740b38032021c0a540a98152006c38480a514a60a4c36d821b01f502a603f8b9b09ce02bc3848f41042a1b643da82c50f2a020400e9169009a2d448ac825904aa333c1ab83a903b6039424c89bd24ce2db48e340818e1234dc81d9367015202cc0578d370e1220c40a8864322e2020400d86490faa46ac2b588ee816734dc38489a10166019c06f808082a302a469b870924e6020405980a924e6020400d8d370e1202bc0a8863b16b623ba040cd3701021e3403f415181521c2469b801d003619043ea8963010e029499d40b38a622682054c0af1a6e0e8c054904f22d102a60598017060a054417780a918761f741d18d37209e2e3a0a8c0af1a6e20c41d1847d22f6413c27d40b3874634dc057806903f202cc1828d3322a220c2059c06500d2037c8ab8830815f0f3c057898b0c0202cc10c842702a207e41d18d33066a0c148b841518166086430087ef0a2a360c0a887e30bce17941e592e08c4b134459645158166086483c81c9860648b20a8cb57079e02bc0598219104a18043258823003a1fbc34286970d2a00540a8838d0442395c17f8d3513a905462bd891b1306261c499892925de4bec2dc86a9184a2bac0da8a728167180405786730cea262c41183cf003a1fbc37d87870d8a064c96d804b0fae02cc2b3933b2456125c64040b38166125c0a8933a8167072403f80b30c9108664128601015e192c1e786250432208c00e89bd26ea2c4c5788b2d14f23c1c5818aaf248e17bc93142198c4a2094057860110460f3c00e9267137a19cc28a8ad5159a08645b645158c6a189441280af0c02208c1e7801d24ce26f4339864b1966086428a8b6d15e64cc45348b071f0e3f2c8af4b6d8f2e39945178ca717aa400228acb2514e22c2c7918aa684331c2410c8b6d09ce183463c86950a2918d641183cf0c4a1c244128f090c6a4cba659c4371e42475421f83971bb21e5c7d3820d265d26f65758b451c1a2b5a312c8250c02208c1e7801d24ce2d5c2bd8a230c4a4cda300c82516ae0f3c6c289bd16ae208c1e7803f0c222fe43004b8f971e2afa4dec0af16ae040c1e7801d10460d5c1d583ad07320e9479088110fca32cc59f8af1168a2b7454a8aaf184a0b8c1f489bd0d8d32ce3ee8ac1157e2ac455d89eb156a29f45598797236a358c84e40af99660f3c0578b571b0b0e6400e87ef104a184401f80f70a1e00e47c78ec4996702bc5ab83cf003a1fbc01f8cb30df61f5c67e92211742074c6ad4cb3879e02bc4128823007e2d5c300c60124c230966128cb324d930965d58c23129e49343a18c251ad32bc45968a951d222c0a659ccb3184b1f745c7cabd156e2b0455d8b8f15692d5e41187070c6b4d945b642499fe61342057c7ef049235a4057457b96262cfc2bd8b44815f09243f780af0c8e02cc3eb4625944639943508635095e486c3128ec311ad158e1cb908c815f20941e7801d049200643f785630a82163c2c68bf7015e17b22b1c56325a515ee5968a7916062cdc6128a9484930f3c2bd801d0fde09245ab86fb0af61fbc6c285670c81361641183cf0af62d5c6c2801b016a012c03386fb0b6a41e468f81d31741361637d87ef00fe3de432084ed02d92d5e411857b0fde2d5c6e9881702e2191a5abc3cf003a15ec31b90788f1b0e8c5ab457b90460f3c2bd89a10a621fbc3c68817003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f41b9922b18da0e4c0d78baf1a6a4cc44fd82310f2a294a5adc65d1da506e69668b570fba06e49b54b5795ba2c4c53c8a95155e0dcc65d41418e821dc44d082d30eea1bec54787f31b664d04008814116ae31b434b8e4f0c8a2e841c0864b03b64b343ff8975115a2d6c5b68b1314f24c2c5574b6d8ffe06e64ba890703712d6e5588a9714c22adc1fa931483731f740dc4b578ed21dc43068b3185264232443cad115462cac5368b070186201c1ab837306ba2a2493b8aba85a727543b88769110e0b4c5968b29141f1f7402d8aba910f47c42fb883085a7221c4ea87710ed226843a082d3168e2d045a48ad915562c3c5488aff0cba1bcc2f88a0e85a7221c4d087f30eea1bec0a58a8f136a00441658cef16d20b4c29e8d5a951f1fcc29d87b11a1e4c92507c5a91ae620647d8488793aa1dc4507888709322d1a443c88709322d22443c88709322ca2443c88709322c3a443c7410ee226843b4918112f224a44b788bb12ee35bc4ba89070ee61dd472d8225020618746d9815709322d045088a5115b221fc57f932900921f745618395045235d41af8f4f22d921fe32e85f10b52345479a86af0d1e1a3443f879f089a1f141598e4490ff2d94443887f087e04ec5e64a0f89322aaa4eac7710ed2362a4e3d1f31595084e507821300fd05160a2807e937b4124067832e93731fcc29e84c323ed05fe0bf8aae934326e44d0801c93731dc43b4882a934336cc0a387f30eea43bc4cbc6470a7a0c3e6bc830d861a0c3a1afc0150f620d7a4c8c05926b5258e06b86710ba923be05b903891bb00e469d48c781b246ca41ecfd713de26c439b47e186c21f823d2c07300ea1e923f4c617015e19bc7e080d71a7d1f860f3828c8f1b18441d587eb17f2209402d814b107a1fdc21991bb014a2fbc2f48991215e245c00f905f0f1118ce62883168bc7090c05743cd879a1fdc87491bb0ba713b46ae4515803613b467c434783b60a366a68c9e849f0184027cb41168a1f74560804f00b70e643088ec716ba016c06eca0f0bc5016e3088b5d09de3b1c0d2919717260c2418588c6809f03745a287dd158201845a0804f00b60a3437d81af049e117c4de424f936a4c942b3824e835f04dc22d834680b72d143ee8ac1009e016c22d813700c22d0406e8b0d0a2a2bf453985f9035e1bec1a3c6db02da093e1a59176835f01845a08b450fba2b046b682ff071a0374586851515fa2cc45d58c4f07ce10845a1892b0fc2093a02dca730a2a2bf45a287dd158201845a08d6d151e010c1c6804f01ba2c342fc8aeb06f22c9c0d781b50112021411082d125d6265c07381db021e21cc6bb8c2300b5093e5a287dd15820bfc06e8b0d2142439c6368b1a835f2d143ee8ac100c22d046b68a8f14e62bac1bc851515fa010c17f804f01ba2c342fc8b27036a0d1c23280ff1762087c24184ed235e1f5c05b883102221fbc43990471635016e28a8afd16622eac5d6404f81ba2c3428a8afd14e617e45a287dd158201845a0804f164e06bc1c682ff1ada30348868a0f21b2485454780e701fe087c03f82fb008600540bb89d50fae3a4c0ff9237093e1304035820f15d6016c1bc81b5065e043c05b8c6710e5083e20f848a835f2d140308b41164e013c06e8b0d0a2a2bf453985f90fba2b04554828d018606bc74986fb151e33c436d804306e63acc110849f0b86243443188b3021a31c47dd80e7036a17b457588c9072631141219074809f2d143ee8ac100c22d04107804f18ca1b4c886404f841e29cc02780dd161a2d140308b411552030c14686fb049d0a360308b41168a145455480dd161a1f7456080e5173d093e55487dd158201845a08c8f17f23acc3628357072634d43a0880b15d642f45a1420f968a13b406e8b0d0fba2b0428a8061168217845938dd5181a02945548a0f035e1fa46ad8b9e809f2d1427680dd0fba2b0428a80611682127c0278d2f191e2e840ed820f0bc237546068d5a841f0374586851515fa17e45a287dd158201845a08bf918ca0d5c55480c317be345a06ecb450fba2b040308b410c12083c37d85d3051a3b248a486d30c6644341278fff00ce15ac06e85d48c672d140308b41051a45243ee8ac1041e174c0528d35026e18cc808880d106118ce1078b4500c22d0414691490da61f7456085d3014a34d42778ba901fe00541648f2903b604dc5758709151e3b2453983090c66039c37d8b310dc2182428a8afd093e3ffc35c856b126e175443c80b7164e17fc6e7463386ae0de41a6813715d50a365a2820f0ba601845a086fb16621c2454786e10c121f74560851515fa29344e386850c66021c04485730b2e48cc277858f0d2a33cc10585e91a562c9c58d807f01ce0d2c1a2834914e617fc246849d097e010c24f86371552276c0bb80b701b601ac142828d021a0de457591511d7a0bec61b428d8bfe21dc43a88b7124a13f45278ebb051a137231bc1e706e63b34448823a8c672d1410785d300c22d0437d87090c121f7456085150c6e178c2f480ff168a1f74560820f0ba601845a085150e121bec31b85e31a5629cc3048b31151e1b8400a8221221a2aa40f3824f06e6127c35c893911660c5c319830715ae41d441292388c6701845a08b45041e1bec5988709151e1f7456085150ba618dc00a8221221a2aa40f385e31a5629cc1b986e10c12) (q (ReplayFast.packedGroup 6 0x209456d442b8c2e1faa152c7130d8d012630b8963075a1fbc05787e90cde48347e08e270ef2169c215801f054a4a8412d80491fad1e3e5658a9915b62dbc0308ad907fe1c242e98ad70b521b946ef8795188649722e9cacb12ea018456c89070d621e3c56786510ba636c44e38fd115991e3e12a8add1ca638fa2e9c97500c22b644bc8929120e19446d88acd02a2298c0da85d30d5118b65678adb0c962b2c56986e5095e34949a387ed049a2b740dc8e3e8aaf46e4199418d8dca1d640f28f0e82cb183460b804b0e0e139c5194075934e19342e0880302ca16fc3ff8557145a0a5c42788f510fa18a431380a3092204e403a818d030a1c7c354892117a6208456e40758c52189c316813900ea14aa2e9c68915b9165610f803a8b1720a456444a78d1e435a241c6ff037e32aa0e2c3950c1e07121e8c6b70d6a078425343299b66354a144c0d7180e1b1426584c3026304c403542158d8e354c0ff80db0baa19e487787f8801300245a441f18faa07c46d541bda252219472240998c0e37f203bc56d0f1d016603f85d8802701648194009968200245ef922e801301dc3708b4100262a443798aff001240c42738c3d1e3a1b6c67882cf00960264464933b0bda162c0de80fc8133139c36d8c3d059e33c43ea835f0e5e03fc24186c70d8a17b41a78329097a067c3484009961e0024555903109ce30f478e86db19e20b3c53a8eb3018612f407e85ed02da23242f98bf10fda2d6c1fa8b468027004c86d902a802701dc3708009076a004c81587ed168e1fcc5878fdb05120e541c48ecb14ea026455580c316b5004e27380128263064c0664077968201dc57f922f001204c4009d02b16822bfc3798a91245e1b846218013191e16541e841318de62a4437087d50fda1fcc5a38b1d026217bc5948e750d1216a47d88aab1f521f748c441318dc21bcc54882151aea174c2f485e722f206940988fc88ba7174c8c392b08ba7021c2e98d0a842b1f540f882150d8e1cd40ec44518346461a15dc03b056704f43484289871e3f6a009c6e10de608a436d400980122b643fb8b1d0fea2cec5a487f1168e2d0486e82b30026181c14442b3968201dc57f922f0de60aca009cb4115b21fc45a38b490fea2cec3fb8b1d00260a2657f828916510ace3fa8a9104521bfc647845d0f210a263a287971c2d004e86e800916822b643f88b470fea2cec3a28b490f2e1fdc3778b3309ce047478e804b1cea004a03bc6070dc237f45f74009968201dc00441318de6323c548407795b21fdc58e8b4902622b643fb8b1d0fea2cec5a487970fe22d1c3a28c091ac225dc4a187270a4e14942918729206201dc358896f17a621ec4ba8907161e284452886291042063421b82bb191e217c54888df0de62bfc25a8f1d0be616fa03bcad90fe22d1c3fa8b3b16921e5c3a287f7181235cc03b8aff0b522ca203bcad90fee2c745a4807702631a24594407795b21fd459d87f7163a2d243f88b47181235844b78bd310f625dc4a18d6f0e8a1e5c5088a510c52189c3ee852520621ca408e84511a022a42004cad90fea2cec5a087f7163a2d243f88b47181235844b7887b12ee250c6b7897512662c3c3a28797139628445288b332102329c5cb8aff0a46149c5f786b70d6a1f040e68289174e0acc44f807710ae0024098862897df2d045a48bdf9c6604747e44bd5965616a45a142d98bf20b62286d1470a1923e623588f88107006c04140ab8f2e02aa5cfc36d212d2e6e1ac921e972734dc7b84b8f861242aa1fbc82307ed22d68dc9248807b34dc01e42d386060b4a20ac30108290c2e69b8db8841b0c1c45a415385fe4ada070c20d01a70c24070407f81a601fa0a1c14300fd04f609e807e8293052403f40fd81fa01fa066c0cd00fd032e065807e829f053c03f40ad815a01fa058c0b100fd0386185807e813f027c03f40198032054a00bc01701c12db600b81528203005c0804b6980b635b41c9927701c92d6e58e8b0f168e43848504b5794e6299452e8e9714c52a3e0618f2a8f532a3c53c417f8f5205fa547ca6714da075c76c46a1a5f61a845834a1b94fa3a4455a49fb85c627566ee8ce093732cac57781b514ed26866718d0115bd239e06b8617024121fe21c91428623286c5328a8106ce2aca169c1f703b1075e536868914d5029605289a10eea075a118c8e71659075e3f980d10a7a393c2768cad122e2da2068c7f318da38c48b740a5846202943ba89a1137206e487787f31b661bec3eb81d70622034460d4231814a1dd44d089b923f506e63f981419f1e34d403f40a58ee226843ba87730e82275416980a5168e2b645948aab161e29d41fa9111018627fc576837306ba2a445618e5b037e323a052c2d30ee226843f987750e821bec547814103723e3c118925318da06bc1c98d3513f602947278697268508c63a0877113420b4c443823124262b3454c8a63188e1ffa118c74113421dc416988870c7a08c44ba463da252335c54f4231920e1d044d087710ed20b4c0a08b57049e012c443861d1b66055c4bb896f12f235bc45d89290462297c50e89dd14d221fc9158a668463241c3a089a10ee20b4c0a086fb110e06e43f98231153e19742fa85bf1a6a3ad2118c97b109225dc6b788ad120e1da40a08771049e1fcc3a089a105a61bec44381b91f1e012c1fa8b5b150a) (ReplayFast.packedGroup 6 0x481c42687d10b5a0dfc8cf88292051217e9818aa4909b40a45498a7706f20dfc5778829233d1f46538874b14dd174e2058301057e0e1c2298c45069a066c1ed82c703aa0a74630419b8ba6066c5b645d3a432066c00c4185830a04e22d1ca4b069915b63428bbe80eb142c03a4163818631aa060c7071a8101d69618ab100b601d406081259ada0392060cacb00ea2b4c568856d14fd01d616b8ad715ba2b445658125159a4b0c558805b14c617e40b189a7145a49bc53f8c5f00ea2b6c6048ad5015e2b3c34480c11f4a345203ac2d725862ac49378c5f0df62b2c56b8ad10b522b740b18075159e162c56a87971db901d616b8ad715ba2b2c0928acd0d1201d22c5c0a5037248d4363456d85ae2b5c37392c3156204945668163095e16a42f885bf121222dc77b8c4a89ef18342738a33009613ce1d4908c88e738bc91583a900950b761d58c5285af20a456482d715ba298c3ee82dd0e0243dc55842dd8c22298c2c582d795a2208c56d8125159a0fb48888a98824b058c4d38a2d13da049454c847314c615b4564836f0ba629fc426882315b63b2c56881b526e225d44bc897b10ea24a44248cc11c520b5c27b85ef0c261abc3548acb0b460b7427944f78ada2b242e98a7f08e6298c0928a9906de2134568882315b63b2c0b1937112f6212466082d71c5225e4494897510ea06d402584f7134e28b44f68add08921f4456589c722be3d2c2d18a3a8fa313247e987d1207921365688ad708e6174c0258a7f09ee1bec2b68ac914c6058c28d8acb138e1e3e805862d8b0e249a2e9c4f7016a15b4564847314c6049454c816315b63b2c568937112f6212471486090ac63c8227bc56d024a18b456d8ecb09ee2a642398a631592058c568937112f6212471485d3228e3c822e9cadb15a61e3c2e98ccc8c5b08dc27bc12519b611cc0258a7f09ee25ec496862d10462b5c2b68ac908e6298c0b18ad1201639cc565462d8ada2b240928a9902c6327c56d44f7824a2a642398a630ada2b241b788b309ee2b6c765831689ef22642398a630ada2b244118ad721d613dc565456d904a15b437d862d0ffb0ea45fd462d905215b437d84730096146c316839317f51a8e24f85008a371bec30984c90a3518b6414856d15b62b745658ad715a216a423989c714c629fc0218c5f0df604940b186090a2a43a46ae84d709fe23ac45b8bfd124e34243ff8a1f1daa1d0456786850d8e31b45d481d3016115b6954856d07521824846456d95a629fc373812515322b6c3aa816317921ffa239c05b24b909360a8820391fa23720e1c6092075049692e8163071a026c56b824d093e04942e68d8320762fe453f8ad303863394407901915b5070e1c6824d024a17344e8809b2076317c53f8c6501e6127c56b816304060aac0e14203849a04942e6838d13a2026c81d8c5f14fe319406d80f3093e2b5c0b1806b0ada070e00f8acf15ba298c5658ad1138e16a43448ef718223b52092c24d0c120e348ca82ff065e0aa44e8903b17f2080c00d8f59099d03ce1c689d105fe054430b80d9208200e40928c33120a03cc24481c2849b093430b8b54849b1824531838d13a22b2c04d8ad702c640ec5fc8c5f2022360c4068adb199a1ffc4bb89791ade24a456e8ad120b6206467141ada30e1cea0b4ce3100fd058e92e8ad102c62b5c4118adb0ca22b3c2ef87010c5a2b34325860900b63c6434b91130fb205aa0b1cad10c5a2b343258add02c606b4330864f15b62b3c3f780af25862ac43b2853d0c12389a0b1c64b02ae198c329816302d2059c56d8acf104a1fbc0578ac90ef21f5c12680d323722ac47908a9906b23c1423944098de636720d6c1ad1592217c20481ad15921a8c53f87b70c5a2b34325861313a23e742ea85d106ae0e7c5698ccd016e127c54c8cdb0dce307c77846a3835a2b2471f862d159a2b443288acf0ff61edc32583930c1236b48088bf90fd63f5c00f81f50f1110263168c25159906b63168acd035a2b2c20484f714fe451c71f44f78f6e08940258e72881318b45668bef13a106b662381ac862b073c10041ad89ee18b45668c4915a213c43db8a63138e306c2d484f10f6e269c51689ed14fe317c9768d9d00861e7c18a892d11e606b427f884d194a380a18ac37900860b8c0da88631132212408890eb12e6443c18a87fd081113de3168acd15a216a427887b70c9625444ab895911da24a442486a3188e298c0da86ad0d0a1a24567860920223c648a4849f2076135c62f84f68d4713c42358ad10c5a2b344e386a302a229fc01c805b1a760b8c5588f2125c611da624c4f10f6e2b443ce8c251892317c9768ad312ae24a43ee8ab1189e17bc4e3839917f1313e3ee8ab11e9606d4625c05b14c5312653f868d222e298c623c7dd00b62ac2612c7b718371c24240462d934e28b44f685bb15a2193432d865f0cba484c5678823015e209456b8add1592142c56585f10b523024569862d126e308c494894f0dca06b44268f4b0f3a06d4976849914c506b634781ac909b1b942d482e1257e1f243cf885b1099302637d91c497df0e6471f4bdf81a60e9a4d6d1b90fad161e1bc8043112a26b474f90ea80eb17c43268d15124a248c4838bfd114201d228fc1db2615146e28f851b0b0e15a46254b5b872e3fb217ec609261239dc414810505f9219693f92c490bf))) (q (ReplayFast.packedGroup 6 0x2b345df81b884df18240cbc26f037213b44c941818fe61b6452986d7043e177463991ff0c89005e3048bcb0c961c0400b900f0f4e3bb450b85dd0bc2478c8bb40178c122f2c38085df0c1a1844068801d00ea362400b86d914a6285c33c821f160e29b45448aa31ab60dcc1fa8d13198d005e304860d0c22005c50b860917960b5c2ef861101a2007433c88290c3d005e0688bcb0e021ebc5668c7f0fb2177c00e864b0ff6356c5d08017039e074c3eb8a17032e2734414819d1f3610b48ce8181264103463fd8231024a281a040c709009a0e8c69b883126261cc45668081177e034250bc7fb0462281e3ee91da935731b48dc81c90a7a13b4137849c8cf319743fd860904622f2c3068d890c220494542867905fe2b4c1c68b0d0de626ac66387551b061fcc8e3901f129e330a4d5c65d0c1218445e58125150a18346c48ad3161a1bcc998864b0ff631bc37d9367238e4aac5c187450c86377c93989a787ce25a233cc65d150a29a43fd82311796007403a8d89153e19e41fa83730df6162c8e389a7049e4cc45c186f30e8a377a4d3c82915c23e247a488cf0e8222b43e7d00d1de919e632e8a8514d22a7c1b987fb148e007466392791052288a31bc7a70e7104969378124886b3dbc21a42e985d207fc60785d7065e130c8dc42e9866219e419a4003818e000c94e42b59dee039627f849f09ae284c4d385d680f30c4c3ee8ab301ca2a040f3805b0096141c53289f1135628c43db88230e022bbc572807915c218247f7851d15be1bb40218ecd0c6e21cc4488923041608fc80782b515d20ba45b086630cc23a1a174c5ff0c6610140d582e90d1a39fa28ecbc109ce14741a287cf0db9039602d926f01c927b675986c90d8a073c3e58d7692d30bfc8fc467992d246e22e7cb7d084e19e45be8c0703fe173c19991b90f0b130c36545cf96fa07fc33c8c070b9e1b2a12bca7d156a4274559409780d21e1404b40f598c6183c07a82570bc9239e37d89e311ce386406649c7803a01d244dcb4b15e22cdc44d8b44934f34e428b91e8933f079c18d493b9d9e491426785d69137217454a434385a20d0a395c75521bd18f624b8eb281832a945548755076a030464e863d0fba4daa060caa512ea241c06085ef00c22aac304860d153e2a7467b8aa281833274675805b14be25e449489771ade25d44998aa5155229ec3738755144a27944cf8aa301822a7435b8ce303ca1bde3cf879d10323e8231ec05b154a1d5403a8de7140e0e4c3258aa30ca218f455089d11e3218249b786952226235490a44478e12310a0b7c8290bb6111c0b789a689eb1a148a4444998462ff435a87ff056f127c8f3416f888e0d5c0b78ab30bb629844f489a314522afc55e87b705ae08941d18a9715760ffc0da8b6116de25d44bb897b126622b47fa894310921ad482281e11c5235ec23c88a3114a0adc44d883507a2124465c872a888f05bc55e82d7088e1c5c5fd4447956629f488f809b152d05be0b786e117f505be55985db14c20b5c1ab89a707462a5c0b78ab504aa2aec55c85ff036a19446fa8d4312ea25e427a88751252043c35480e70d0a2ea20b7c5db134e184c56382d707462a5c5598b6f12f6212427883ff14c21edc55d8e29088e112411289e914522afc55e87df0dee05bc49d8ab920fa216c2928b94934f0fb41d745db85ae040c4d38abd10522acc88a83ad074a29f44f583ff0bb62dba4d3c3992229241657c8a8315be447c54e485f871640fa3e8d0c7100509de38b8305261209da16bc7fb05ae2b3c86a45ad8fee05345b9458d8b26163432042d7938e13b406982d7120a03fc1a789a7142e1fec565805b15a60e4c3e8885f240e27b42d681b50bfe1f9c03a8da30bce40dc34292bc920b0b5c4e384ed01a6285c3fd8c7306aa241456442d7938e13bc5ac801508be0b5a5acc45d05af27b450b87fb00c2467c56982d70b5a217a5aac70504361b724e3ca17138e1fec36b89058e0224124e3c7fb120a285c3ec80ff00b62b4c3e8885f13da16b403a830708be0d3c1aa83930daa481c2f491110c12271a56bc14907b52b2e3fd8904934f269c50b870309ce33c456b80ff15952b5e3fd84e70bd218344824ad5809a2d8a4e6c7d513992b3634b8695002916b650b8b55142e1fec72387dd21aa2b3438085ac959b271c888805b0fa116b63fd8e47159a1f7486a85ad07ea18243f583990fa23e247af88cf0c9622b487e4acd942e1fec1da87171c8e2b349038ad5206e03ec304914505f92b5656b8ad506de1f425aac829240d2b5650b87170ff60ed456a89a715ae1f442ff9073138e18243f58e47072e0bf256bd309142d2b5632883f5076a18346578ad5138e030c6ac87d095ab285c3fd914705fa391a569c38d01352b464148ae6959f1f747234acd9052285a565c7d914a603f2564c4ed153313bc07f80e301f9298e1ca8a6294ff17a42f280f502d921be27684ef10dd298e07b8b59247a454a4f6c9ed164528ee3a9874b261d27b63a58b24938f2c2c3a58b08934f2bec3a58af88b5b16b48148829120b01848cf48d588b2116c00a484d85fe404a2d6c357205216b45498aef06f60db48cf809b155916b61ab90290b5a2134573837b06da467c04d885e909b16b4426835720521d2c574837b06c20db48cf90d510be4acc01c88d4909b21342d687d106f2) (q (ReplayFast.packedGroup 6 0xd8465e81b31cdd09be1d2861718660f3a120c26f0e0e02bc3c4801f20220902137cb450e0e2c0c0be8b3f04aa2a540578b4b0dc240a43c4864b048243bc7968d9f0b52361c4bb897903b6079c6b789291e6633846b48211083a0b541cf8c6114f20cb415785ff06060a0c1648e04848302bc8b441cb8df614520c0c0170c121834308804d0ff62c4c53c8b0318d245a456387ff0df625d44bc88ad1252410c0c083a903962abc7d481fd206609045dc91b9259641b20e5c3f51dc906063088a79002e17bc5a2860d160616a43048c690ffe25e449486af03623b540c489771ade25d447688930ff645a437d8ac7167e2c4c52c89d3143214540ad8a9517422c841b386f300863d340ed868705b208fa0adc1ad002e184437d93670bde142c05792ab02b644dc5c8931f261a1ffc321897512ee46944768d6f049e135c92d818114f22c0c54a85a900863ed20c0c7dd157e29f46618ab482b71bec0d68515002e18449b3850b015e4aac00e849f1902190c32092730faa093c0c0815b24b5060603a880317da0f9c8e5902282b7005c30885ef0a1625d44bb890711da35bc0ad8180835b005c30885ef0a1649bc0d6826f027225d44bb890711da35bc0e5815b049d09be00b80050c1204e44bc892912ee35bc4ba88ed120e24cc0d687fb0c2218342f7824f04de1bec9b386fb003a44dc955931f25964c3425586431d66328c6ea8f9b21f512ae2c4883084df463c3fd916917560b5c6e482451d02060470d84a704de2e0c9ab426f895e2bec3cb80ba8397127c12781818302072c2df8af28397072c2df8a84839716a43798cc31dee29e20c0ca8d1d4a2bec7c08a7082b71fec3a0874520522a347528afb14e21bec02186f30d461b1209cc609003a01d43fd86110c1a200c3ff83e70e8204e45f69023205216244b487e321061b1209cc609003a0602002c0170c1200145828b1b02b6358409c8b19124a072a0adc60d000a2bd45908b1b0c122c1454381ad12ee25e46b789290396468458c41398bde001458d860d15ea2a1c37981ad0b521844535804311da140424f87fb0c12089c00b815a800b06b400b86090c2218342f78005041e127c09c8a7903ae386c5398a691a2a29bc4918bfd02b71ffc3a091368273093c2f786090c1a184400b81ad000a083c24f815b1626491c25584af02721a1413789750ffe1d047f5426f952a1bcc0218609162616a430885ef120e224c476837d213e13fc55780b709ae0bfc1c6805d12d20cc40ed85ed21d603f4578849d0fc6107c99041399daa2494491890711da2ff445088030ffe358414b813882b716a43448a1f124a248c48388ed17fa228440187ff1ac23c4c14b875b02730f9c01386290c4e056c248813914723f9a09cc5a906fa427c05b8969144a29ec02b80430de623ec27f85790a5500163fd867b15fa26a45818a8315e6299c0028139124a248c4838bfd06fa427c4018a9d016e269a09cc3370d5204e40da8ea6800b2bcc57e8d99000904e635481b515be1a9c2cd8a35135e27d424f8139120e0df484f8a9d016e0bfc4b4833107ce102c8a881db214201d44b7887b0c4e14842b8874104de1e5c73e426f827224cc13786e70d6d04e648a89751ac23c4c1374005841e27d457e89a9135e28d45818af314ce16fc4818bd9120e2f4c43d892312ea374431486270d4e129c40187ff20ee15d43dd8297109e208443e88f51d1214ac0028138841f083c5349331161a2a147aa86f32195083e2df890917b222dc49187a9041e2a547c68b44841f1a2476a824e8397005c308860d0f5217bc0d68a8716362bd437985a90396368477b41cb8c1a2bd43fd8609044e127c00b87e30d8a1d043ff85ef0c1a182400b81ad12ea241c4bc89291eaa18443d481cb0ff617042df80b7093e25a41078830896b410c581420f8fc6083a137c6890c4e287c76a854f092215d425a8ba50a55072e1278ed3155e2a8454e85a9143d0606304818104de06e4074858b26a506b63048b2703961d543a28b23164a06b458a801d04de162a0d6cb2703961d145928a890c2229b43048b070bde06b45518b8b21760dcc80e8074835b182459381cb0e8a2c943aa8b230e821fec30690bb071a0bfc37d81c10d8a20c40ff919d035e4434606884101fe06b20e5c609002e1fec308860d0bde1ffc4ba88ad03963cb430f8b150bbe20c230fca8914da187c58341cb8c12005c3ff89771ade25d44568b2718f62a24379861114da2c1c30685ef1a022b940e585df162a187e00e807513562a8c5c583f506e60c622efc7ff12ea241c5838f2b0b7e46f405b8b8b093e25a437d820f8d8a107c6d941cb964e182400b87ff12ee35bc63d8a890de61f0416a8d0115ca25d44998611160e1fec30685ef25de072c58a8f2b17160bfc2e987f90fad072e1c986110c12007437d8887039241240d78e710b1230340ff930d01fe03f436281770982083c34140178ff61824308860d0c9636241188bcb003a01d406880171256177c8e387450f2e285c33c8b0714da2a243798de115ca162455188870396331a2c4c3930b12021c07f884c8b130bfc1c981770b12235490a80148b130bfc1c9801d01121a5427785ed21b20bec2c485ab0b22190c9398ca3083e25a22c4c393003a3c9c10786fb255616222efc7fb0c122f2c118864b140e060613781810f66) (ReplayFast.packedGroup 6 0x35844ba897712f2241c6b789291a2a1abc0c481b110b6215448e869306fa3664332849f109e056c8ad41a9849e03ac017879503522fec0d98f6b17f2314c2f78831015e02d45908af116262c0c7968a79152a19343c741b3805e06a43f587951f5a184412780eb005e2cfc5788a7902fa3cb416f8611005e06a45fd824f01d62c4c8b4857b04923cb20d4c831043a06cc1ab824f01d600bc3ca8c3d07a60e341d18af114f23cb4581828318ee05f40d4857a87a71e5401780eb043a30f40d98357049e2abc5788a791e5a0a0c0be82df8e862c0c20c85ff19ba2a542408b13018609b2141c0b51ed63a4c54a86d91606135c10585ff0de6010c2d484ff177a341210ec1b3005e1e54529824f01d6016c7d683ad074a20c40578f2d155e2bc45818a9519ba2cdc74986d909de126c10e808521fe4a9c12cc7d710161b1a10ec699002a2ea410e9208836703ac59f413994a646ea075c24f0f2e0a0c3cb8b2517461e5c0d98b3d02723ccc12c89251246241c4768bfd01d60b7c3ff91291c9201d43ee8da3157d0b7e3cb81b3167a1e543a082d70f761ee489b8e931fa6127c26b8fb307a503ae59e921d01d6007468442598f2e06cc59e81391e662e8c20e8f090f3a1e7c12c8b83243a17d406184a707b22da455f835d195e0b7c20384050eb64c421ecc02f0f2a1e5c0d98b3d174609645c185f502723ccc52980c3083a3c24546837305be0b5c2398a271aee073c6ad42df9e56201c4e38b1884b304e47998ba30f2e06cc59e8259151a012c16f902902fa1b9c0f38555080a0f647398afa87b31e5c52489c314121bda16fcf330f2e2a341b981b3167a29244e18a090f3a1e7c3ca8e930a36135c6bb83d31d4a082c2ff86f3008613fc47588f317fa22647008fe1047a3e843de868f0ffe19849884259805e120209cc797083a3c2401782df009a0e7c09c8a8d04b20f6216fc02f083a3c241cf8d1c827308940178ba3083a3c241cf87eb0bde1e5c0d98b3d07a63a943798043091e23ac45b8bfd124e287c58c8bfb0271056e37982df0eba338209cc3d30f2e06cc59e8b83243a28ac09c815b2499123e3cb8ea507a600bc20e8f09073e1fac2f787951bee13fa20ec1b3081311ac41841b38f2e1e541ec8447005e02bc41281b31e5a10742048689009639cc3cb8a8d17463cb478483d325ca17fc785862d0b71107601781b30f2e10ac1cc83d8836706cc3cb828380b60f620d9c0af08122e0c4128f090f2e2e8c796923f0d1219342fa86a914ae24b479988491ad60f648ea8d6d22822a32017c1b3005e10740d9828303661bec0be87070e121f7440c8abf00b64b9220ec8251e11102658d879716310f3e32690708483185c0ba80cd024106ce59f8b450df605f43a1870716061c2454a8039005e02bc59086e11e5a16a427d8b13036629e42ff882515e235a4171884712a2192c7b941b3904a2bc41378cdd155d06a65818743152a06a45578cdd19d106a63048b030b522a5401c8d3b14f2144c02185ff09ae13fc4768951104a35a2017c6fb005e09041418b25005e1bec0be8b3d0e121c1c57d8789003e40a437081a90c96492c8e341a996722cfc3ff8979125206a45d188191da906a659c8a2b16161ffc4ba8933151a08446768aa6805f1bec81487090e0e00bc0d98b3d079e29c41d58b2f16322a3457d8039167e3cb47248ea50ffe1a244ba8979120e22b44948db1143e1aac58585ef0352016c69d8129157e2a9c05b835b133d0f3e59c8b1915f62cfc59282eb8ca21ffc3448fbd12f106ce0d99226848b010c2d486511ac225d44bc88ed125213fc77b8e811daa463c247824509b906ce0d982838f2e093a0d9c6fb02fa40a438387090dc22d1450c8a59152a2c0c3cc879b1cce45a47968d9f1f8a361c2d4897512ee25e424f81e710ea23b46b789291e663384447822f045a29e42ff8ed103562ed2017c6fb20521c2438386e1005e2ce459e8b2f15f62a3458c8ae9164a27ec789402f8df640a438487070dc2093c01781b316562a245918ae510ba2a8a0d9c1b315262a1c5418a8b150229ec3288df5145642fc4bb8979150a127c6b789292016297402d90c111de286a0d9c1b3055e0a0c4828651162e337455042af95c6194457741b383662b9c5778adf210a2a6a0d9c2e303660a0e59a8b0119ba2ab20d9c905019327546b0402f8df61c1c38486e10f321e5c3cd8b2d007200bc5498a8715062a2c540865114563c4c542897904de24a48058a5c805f40a401c802f139e295458f8b3516022bbc27d85a908122c444a8895712b209bc44988ed125221244a58a7721d6134c8a0869b03ca194c327857d0c0900be189803903662f2c32886630cc219741378a3d136e2b8c57a8b1714d616a42048379036a010c2ff8951129e21d45fe802f1d0603220d9c03903662b9c5718adf146227c427d8f130b522b844ba897904de23b44948a651daa3b44122c68b176906ce17181b3048a0de442389f515ea26bc57c8f1312ea25dc4bd89331ade21248688d9d228225cc81281db03ca0f9c7378ce50886286a122ca6f14d6299c78985a91bba10220d9c2e300720e941378a3f12ea25dc4b7897b1266241c6b7887b109209146ce8ce105d62bd457c90d103b607940d98fd5016e46cc1988a1b06020d84681807483670b8c67089f51b3a1a7c02d86291436)))) (q (q (ReplayFast.packedGroup 6 0x13f46d688f3116e02dc4318927021a044407381b50bce2bc434288291daa2d120fac4d70c122cb45818a790bfe192c8088dad093e3f5c24b80b709fa23cc4318111036a2bc44148007245207d441291e0835707940d5864b1ffa40420f2c609229217a40d1893a83572a5463a8a79158e0d9c3048b0300862cb42ff84d703562d142d484ff11e622dc431892709da133c2eb80b7021a039c2f386851da906ae0d583e1133106ae41183ed1695062e8ce913682ff2abc59b86fb02fd060689b8b36822b1ce439e85910a7d018e1ee845f08ba0052003cb45167e001c4ba893300b22abc03180af03022c0c7838a951ff62cdc38881148303001c5a28181152a1bcc4bb8d6f005e062c83d8b2c8317209403141818302018c003897512662cfc5a28b37194e09220c0c063015e1c4c08a4063967e2d145a5874500b22abc00389771ade25d4483802f165a018c58183d30de62a54598818b162618440928a7903020df4201418b80c600bc00389771ade2cfc5a28b4b0e8a2c0c1e986f3152a1b84240406380c62a5438c848100c639ac54a406380b22abc59f8b45000e25d44998ffb166e20c44c6847280b3001c4bc892912de21ec4bb89431ade25d443a893314b2274c50c8b3f168a00bc02c8a9500c62cdc3a18b9d21161b9c1e58b4b05ba4344721839f03b6077c0f2854b1be201d41318b2d07a6397c3df8b03045e08b42d081ab0b7619a4230818a83572cb45a58a5913a628645898231017630a42f78619035629e21e5cb45015e2c841898b2d0492193441284d080c7016454a800712ee35bc59f8b45005e018c58186f3079642cc59643cb968a1bcc1e543d387f22d121e5cb4b0e8a0fe216ecb451a022bc2031c05900c6012c3888d0680b30b7402c83d3015e0f2a1e9c2dd0e26045416e8059079720c469e8075165a2d2c308812503010b761d1800712ea24cc59f8b45005e2cdc12a87431642413c5818419194e2c4c11b8b4b1c2e2cb208ac11504910876224894e80b30e8c7154007843a2c4c596824907a629e4003801f05ba0f2c5818b45152a1bcc2d480430bfe00bc59f8b4b0e8a338c4a888ed09fe135c280849f16261bec95586c9226e4c7c74781f7261a01621e5c713002620c216ec21d162609241e98007003e2c0c3588a79167e2d145a58745165a29644e9802f155e468c7f091291c021ffc6fa8e2d0c964784330805711c20b7454a8713255647043eb8c1d0bb10b762ff85a90de6010c67192171c05007e4c788310752012c28d400787a629e459f8b45043a09245a58745165a2c4c52c89d3005e2cdc3c48f131b3e2c8432586630cc2095454a86e705ba2c0c30985d1093e007c35a892f184624f44a78b97173a3edc72f87bf1bae215c02b85a115e2227c47d8529000e2e9c1da91a3073e1faa16ec6e70e8a0b746718951129e24cc7fd86b5155e127c1cf8c2f07950f4e59f8b45043a09245a58745165a2c4c01783d3152a0f6458186f319c625444998405166e367c7fd864b09722aba202c02f168a08741248b4b167e1d141e98a9507b22c0c379840507560e9457890ad155d101610e8b130c2e2fe21ecc21d04922c4c1ec8711187220c21ecc21d1626185c59f8b4504922d2c5968b370f123c4c6cf8b210c9612e42e88207003e30d21e9c21d02a22c4a08dc71109922fec08d90c084932c4c4128b2d168a09243838b030df62cdc3848039152a2cfc0178af119ba2abc13783d314f109260578b3f005e20942408248858b111c64582c52129092654a824902fa29e402583d285bb0b7457843d395e22cb45a28e7316060b76379907b050706a44ab4249952a2bc45968b4517f609246b58cfd205a3c8453c8e7322822c0c0d488d284932fec3048a9515e22abc1d786e90a162cdc01c81cb21d2092490481130baa20440c98b7c849318245d4869903320a24090421d967e092410e8283022b16ec5968321167e2d1401782dd166e045458185f1016a0f4c54a8a790f1e33a21e9cb030be216ec01f882519fa016c54a8af1039642746ad8ba112a2074c3eb890710160e662df849f226d04560178b45167e16ec596832105ba2cdc78382df0c323eac7b5922b09ce045499d85970bd50b7e025922a85bb2cb45178b031e0e2a5416e8aaf0dd233a216ec313104a1892141cb2d168a43145a5421d965a2cfc5a290c5043909262dd86fb049202bc383916884932cfc37d8b37168a1d0c5968b210e122a5427d8707160509161c98f110b32138446a80d3242a0d341a78595002908760578b4a8367184c37740c98e8a03220d4c37900861bcc0da85ff0b5221e45dd892902223bdc8058189816e334a0bec399085503ae36481cf1d6500be12780eb005e06a40c481b306ae0e4c1d5839f075213dc5d5821d0c1220942428b3f02fa2c0c7968b4b14f22abc54a90290f361e6422485ff140616a4021824511d601d47168b2109fe135c610421d835206cc1d5802f09ee06241d480eb0af506ce0178795187a00bc5fd81a9104a06240759168831306a401782dd0f2a00bc0d488251d26135c7b58a53049e03ac0c48bfb073e0ea459f8b031e5a2d2c53c8a950f361e642ff85a90de6010c12284ff164223ac5fe91a303630c346a441898f2a06a44128f6b0d62093c07586a1167e28644e98a5916063cb45a5823114f22c4c3cd87990b52) (q (ReplayFast.packedGroup 6 0x39840a040138c96004c00f8b4b03f626740508b790796001c05290330d8a17241f043cb814220a403d8aaf25e602841898191251907ee37d899c803f19d41e58c07226e2672009c01320622bc4050871325b62d2c00f8aaf07fe07ec3258b2d07a60fe4589937524ea18cc30c83e103b62e843e586c9092e1b5a1fcd0ef0ce24d621e9c0a10e264b6c418401f81421c4c96d807b1061004e00f899d01421c4c945882900261cc200fd19107a60fe433790ef1056007c05087130752013470a43f9955e0f4c53c81fb0c962c4c06183d9104a26721eccb4b105600740d543d387a6028481843d3933a1bfc97941fb87a62abc1ec81fb014a01845a4800710521f2c578844706b22b1a0fdc3d3155e0f6432592c503f6262c8778b4b133a0f8658992c503b62abc00e807507ea08b44ba88ad262a00fc53c43d981422a541ba8b4887a70d5c0308b4901421c4c04d935b25b6001c01e883087971afc96d80a113390d1e2d086870d4d0b7617f8e84857b22240f542b9a3c2200c5a542b7a42a36ec1a742b3819a175a116c22d15b909d600d8114848b0aa40bd806a83bf1fcc9628609106219bc7e085a7102d02b63eb81d3015a3f04418417991aa3c9a067c711073e41240bc8bf9019e33e4270850503be428a067c71102f20e7c0e081ff17f2033c85182450a1215a43d88e92819f1c441cf9049098e12f48a8806b019e25a2124c711015108be950877112da1b14107c7ab0e79063668582b281131fb4950877124fe1b144d284c7097a0224236811483031aec686831e82ff0c343eb40a18a1602820bcc2ff267246e20bac75503ce24dc35b41218df609d2078c0d905d10286050805b007202840c08b1301e22d2c54a882515e2208c5a282e3000e34ec5578ac706b618440bf81e701ae01d408ccf212111035e3f688250c2248a421984ed229223c475581a30fca05d43c981290056035c3bc40f1807202840c08b131a762abc54a8ac706b618445818b2d0ff603c457883ab187220a45fc86e1168a001c59b8755140601d43c687f524522c842768e17229223c43ca81a313de16ba078c039014206045898d3b155e2b1c54a835b07fe03c408c8b3718ea079c30082b7237d04662358f210ff618447d786fb039620c48748d5d10de04843258dad0232239a090c3ff035632243e840f188d61fec5638039014206045898d3b155e184458181790df620c487483cd1aba4784078886f20721a6405b8199024105e61ff846b0ff62b1c3088b37113605e4380897518fa33449148b3e830306042dd820f15e22a54050805b158e0d840c6823116961bec0e58cfd17420d1c557420f831a0284103c3ab031f18445fc418d952a31d42dd81810462491c59b8b2d160617c4050805b18ba3db482a8aae830316ec0508b03165a2a544118825000e2bc402d8ac706c20604190801d135601d46048aaf07d210ba0c0c823000e0a3c4118b45165a20945818b370b76491c54a86f30be2415426840a1814220940c0818d0626063c5639269162629e40618a9506ce08c45a58b2d035600741038b2117d20df40ed890712ea1ffc3a08ef4840f001c0c0818d0626063c93481cb061d0636050882903022abc0c68b2101420e7c0c7823116962c4c5968b0314f217fc003820f18ba127c02e86fb039644dc0e481df8ee636cc8a880cf2395063e0c08231169602845898a950726063c9238829000e077c557818d000a2fe20efcb4b14f20dcc06190bb035701d41fa8cae831f06041188b4b01422c4c54a8b0314f2010c59685ff223621cc0d5818f155d06ae1c98373018604342e380e7120e31144ba8d5100e9063e050818104622d2c5968b0314f217fc0c68b211052083a0c6c9ab06160162050c181152a02844118b4b165a2c4c1859274814329e45788379165a06d45898b03008617fc52c89d314322d1400386f30b5206ac1478b37248e445c77b88eb11e623b46118bd910c622644248951031a30640fa8111031e3414875914120f6028415e81df0b0212920d5c2e30de62cb42ff8b4b0462211c3aa8b370df61e3a0c0ca95160629e40218b2d0bfe18240d581810bd2452407380ff0d0a08bc57881b503ea21cc43a8bfd124a09244118b4b05722b4c3808eed040d0926596884b168908be8a486850c1217a407f8b2d160617fc1c98829104a2d140038b4b0b52461c5fc8cf31eea2cdc07e8cad0eaa47847ef422d9aa22aba0fac1b506f2043a0c0c1ab0302125c069849f09ae182454a8b0314f22cb42ff84ef03ea208c4148ad30e022bc45578ac9036a179c3428b4b165a1ed41aa8221222647846a341f581a62c0c0218b2d0bfe2d1400386f303721f5c27e8b210fda22dc5a591e1124e08bc25a8b3707262fe20c0c4d70356182454a8b0314f2010c59685ff2022284c27680d303ea2d1400381b90fae2c843f68b4b0de61a04117856f030107d630485d7016e404432581ab152a2c0c53c8043165a17fc411882915a62d2c5788507155e06d40889165193d06ae0d586b10c122fe40fa8007051e05fc1cf883083eb2fe403d83e0835718240d581f5229217a40d18ecf1fc907d60d58a9518ea2cdc53c8ac706ce2c0c0218b2d0bfe135c0fa822d202219dc3368b4b164208bc5a2882915e21f841f68aae845f16a46c78f12845b135c3048b2d160629e42ff849f0ad6) (ReplayFast.packedGroup 6 0x4dea02cc0450102249448380a1155e0e8c58985ef165a0c2c02c8831064216fc4099246808b18445788b0316262cb4050815d124a011405a92708103184404040598142004c00e830b0e12016441887ed1aea1f5c8dc853d1ef2020a040caaf16062c4c59680a114f207e4009808106162d147f984b483f32abc59683210616410a0aec0a102ba0494563415d94f22c4c0618313165a2bc40da927517362d2c56e8823003a0c8425a40738bde01cc56387fb04622c4c59683130e264bcc53c927501860d7441483d916422fa484f81db120e1b1c4ba87411a9501ce3fd8231162617bc59683130e260e5c6298a790186170462b8907105225d400390bb0459000e010899d00c20574010807316822ff4894874100061fec81887d9054a2a449a68e53233d05760018bfd00420abc89483f5100615644418aed087e0a5400f80251786057441f88811856060c0fc8a7506de405409d861d1ce907e6039800317fa00848948b410e8207e43ee82a51586298c54842af80e6093c0308bfd004244a4001874103b60a945488253a0620e3c10d8252854b076c0f38ef5166507e637c87050b4a2cca001c06100422d24815802117fa0fd48948c2b063a000c3a081f9062e0d5c1578aed054a29d40618373161e2a441148fd315a90abe01083f51856000c18b835706da49dc54842a580422ff41fa88031856000c32581f9062e0d5c57686f9165222ac84c88d519422c3a134c0fd0d21000e5fe912905ae1c7461583f5063a200c0b3855903f2008c18b8021003e220c611806120622ccc7298fbf20422a4457f883f10ae0dcc3768869113e2eb400141f9849e01ce0fc861d00e507e65fe83f500421fec3db88030c9644a43a08313076a01848188b1d01620cfa082ca1113962d9a039c02117fa0fd440180611ce90086010807317fa0fd40824021804201cc5fe80a104d24dd415281f9166d0a9605082550fe64d0438480130f4e3bb42c6833d0bba478a134c07301421c240098c2b07ea0a2c039937883f347f45a240218042005c7a941e18ace1ed2082c7fb057100866158bfd0df61fac1ab912900422eba039c0c7054a01cc4148ae480e70a945fe91290e8201cc0fd82a500e62ff41fa88030c9607e46158317063a02dc18985d50c2e20a4283926f020901ce15280c715a22ff41fa8bcf054a031c039882915c501ce5fe912905ae0fd4401864b054a07e461580731e8a0c72039c7f317fa44a43a083f51006192c81a90210e3a15647008bcf018e007c441802503c2215c41f889f1102473c3ee82af1a6a027c09d8073089e09a472242af90522aca152cbfd054a47f412742a597fa1fec894874107ea200c0fc80c7076a0a945728aeb15ce0abc6ff81df15d10a965fe83f51006192c894874103f20a945e782bd162e439c81a81b920b10af60fc83f518562ff489487410df61b1c0ed831706ae3eba152cbfd22521d0461583f516461bec36391371872076c2618a6d062e0dcc1ae8a8917be2aea0fccc2b17fa0fd418983b503f20a9415e82c121322c8c4148b271bfe44a459287410fe644dc96281db24fe0c748ce898d17150b061528bfd23fa20a43fd892b1aa10af61528bfd057a47f46f442bd97fa0fd440191290e8230ac58486fb0d8e076c18b8357002e2fe2152c0c717fa1fec18983b5241d07e65fe83f522d507364148b1a818f220c5fe8b6f087e327c3a08e4504ba031c0e686b103f20b5a145c7eb0baa0d5c6fc41f9887e11ac3fd83b50e021e9c8078eed1ec63934034855d05820be472982fd148d07ae3f98636839b031c3db8bfd193e220c21f8bc302ba2dbc2ac87410516007c61581cd178a2ebc42b81db128a1d8c38e8ef505ad07360638bfd193e11ac189835706da07340f58a850a0e2a2c30b8d5e83d72ff464f80c7039a0dbc1ac83570e2e314c5308a6914de18245bc41cd86b20d5c5fe87fb0b7642640e68b2324ee36a20e6c36d1511031e5fe8c9f110610fc5e1815d16de1564722828b003e30ac1fa81f90046028c42b8853109e222444f886710fa093c5b881cd062e0d5c1b6836f018e349c84c8a89002e38ac5378499162d07360e681eb193e057421f824f244a3a5c7a888cb00e61e7c5e9813b0c42324a0fcc319063a0db401281cd049e215c5b882bc803f30ac5fe83f5003e28e40308a5103f228c45b78c9f07961d043258a4d16e229146d680b706320c741b681db054a28821e5c1f91462007c51c806114a202446158bfd07ea1fec5b78c9f0e82192c1e58a211b5a02dc18c8b9b06de28a450e861716b50f2e73c836d0f9e29120fdc1db1de907e60fc80b7003e28e40308a5117fa0fd4401864b1b5907e600f8a3900c229446158bfd07ea0c644148a4d038e28a41ad835d1442054450e41c787ea29045e79129100637fc51e87410c962924058c7f3206a050200fcbfd1aa219745204013814202c460d80b1168a02840098b3716264dd400f882516962cb4515860d1605007e0e3801d15ba02c400f864b1e422bc453c8b13168a2cb479184d11061071e24c80a08163007c56380a10c9602c45c993750c222abc4118b4b003a2c4c53c80c306ba06aa058c0a10e2e007c00990ef0ce209543d3882902a21fcc3b78f0312fe48c44989133038e35d43eb88370c72004405881f8803f02843848013014209543f980a10436))) (q (q (ReplayFast.packedGroup 6 0x1fd43668737092e157c0a78d92846b075413e87750d8d08160e382051df22912102ca2503222954050900f041608241028a3107fe08d2102c061040908d644a88d106da4a8a104c1e70126023c11a836d06ea28c4102c82914a1071e51280a1044a01c4037806d00aa0144029896d038e4c3c1028209039e01a415582c1149a1e9c72686dc8583064452a80a1012602543aa86e70db21e543e182b9a05e25420e3c1db0322295451280930122071c51883ff06da452c23c42438ed208c47cb41c7844a25b451280a1038e090c7cb8a4c84872894112896d038e064452a80a1012602540308a511d6644dc07581d30e821b6499287950f661cbc00887c5129e2ff40108801145a0f9c6be41c783b61b0c0c88a55014208c40308a51044a090c0e3835706b62fe40028a288487004c5bb81b9041f1f7451441c7841e29343fa8007145a2ebc3ee88ad145225d40e342318f4e376c39d855f1b263bb20c8c19114622094040419188d60642044d2a1046232143b886c50fda49fc044855f233a2df48694231996a259a0c8c225014206445228081015b1dc495087ed1046090c117896d04622ddc05682490241090e3b886c525421fb46b592971c8108c63b892a10fda08bc4b6873916ee1ecc11881b9254d08c63b886c50db61414121419180c229444128a3103220d84160419180c229444128a31032229343738093012208c46b58a2d03da11dc21f8a5883db0284049808f119e23444498d6f03d90a9621c82b8846302840308a51104a28c40c88a4d0dce1ac43f6822501260254512932d112222544498c2b11a2254473c92a30f923fe451683e70e821e5486188170dae1cdc4c5856083db3fe419c823c8323208c040415d89ae2112050c0a1054a2942050c23103da0d5c050822506f60dfc1b48375146228745148a25084227dc60a82ff065a1de46df8a0b02ba06443678ede854b08c40f682a5058328a44128a3106f20af602d8a1c854b0d844128a30846307b4029805500da01bc038805101424c3c370822501262954520806114a21c043838a4d146a00e43aa8ce1129e255c5fe89291e2628f43f987ff0c961f5c1188a2506b600845148307145908c615791b90ada39720f6c22500c229443838a35007207b411882a5055d0ae66728a28855f29042f885ff1472201450e42a5904a29042f885ff147209bc50e423183da08940308a510e0e00e451a8701149a014c02a806d00de01c402880a1261e1b84512932d1122224c6158951055e29541128a410be217fc51c8a1d104a016c51880d71cf228b20f6c06114a21c04526805300aa01b4037807100a2028498786e1044a024c04881ed265a225c44a8893125223444a882af046229520f6c06114a21c04526805300aa01b4037807100a2028498786e10126023c04a81ed041608f444b8895112624a44688951054a401c52a42a581260244118c825146211dc7fc8e5d103e001a0f6c06114a21c1c51a8701149a1b8404780950462225c4498bbb12a213fc26b81ec8463018452887070e022934029805500da01bc038805101424c3c37082251e2e08c415c81db054a0cca15cd1b90fc607e2157c093012a401a118c6e10e0e28d40ed823114521c0452682af06020c9451682b92012127c2578a390fc6175a15cc3e711d623cc5fe8849057228c42108deb14a90ae60498091087211ba157c6e10e0e076c3808a4d054a1f9419842a5946a024c0478091012a02dc152900909fe12bc35984d714721b7c46e8795143a1f0c5e88110854b02dc047809111d623cc5ec88630222287406c90c9147108c6049808f0122025417f8ce5221a0e345d883e7086e06840c884d709fe23cc424846f1b8e28c2116c7dd14b1084625d85d683f313b436f85e508a217a20f6c9111ff1064636f918706a10576368821f0442032c00a85390e6e1cec3fa884108da01a475e40a18df602060308a5080e718f4952405985fe42e2009c99d000f02840098c1b000e4dd40504013800e2cb405088231052004c589805918ae39dc55740598026028438b92f718a5004e05081510142001c73b8b2d000e20a45788a79036a01645578073002617442ea80b71ede05746de89e680e7028453c8191158e208c5a5800710522bc41ff836f165a06d402c8b3f0f6e08944e98a1914b22c848f081f903da0ae43e88633017e25e44bd84410886212423c8cbf0bae0b9c897849f1146229442d88510b3a1d442ad40598142001c4148af110462d2c38b8b2d00e647840fc821114f202040da8aaf06de06441ff87d11e4201642eb421182a202820fcc0b703db208c8f080a110522bc45a58081155e064481c8ac681030c1405040738142001c4148af1165a004c3f985d5016e01cc56e8e270a6a14f40408a79036a057481d8aae82bb02840c88b9b158d020641488230422258c066842d16ea01ac17a81ec80e7001c0508829104601cc80d8a7880e7004c00385d50142001c08187f3002639dc7b7899680b33bb424b830e800f4de40034045861620c2003c60d008a2094050804516262d2c02c871300e620a45578007007a40ca02ccb4b16062cb459b882914562d12022cb130bde2cb40508af1008a2abc04083a3124a248c4838bfd00b205745a582311816200c56e83e7060200749678cb71641057658980a1016a208c9238b451fe6) (ReplayFast.packedGroup 6 0x233c0ed8e12803f02840308a51010228c40bc8a25003e1f54029807100aa01bc028806d26220894526802f0dd201cc52281d30df63acc100806900ca025452a80af256a19f452c84c301a6083a04ac0a1010228c40bc8a2500a601c402a806f00a201b49888745021101ce0308a51014200bc5268081146205e451280c9003e1f54029807100aa01bc028806d2622089437481bb148a256437d884925460fa451684331b2a01cc1864081810205e451280c900a601c402a806f00a201b40509311012602540c88a1d03aa20a4526802f019e1bec0548a41146a071c2ff8f1703b61b24363849f0e82402490b87c283ab20a40c88a4d0de61b9c51a8473148906461d585f7146a20a452686f302f22894064805300e20154037805100da0284988818f019d05e600f82ff045a28a2064c01f0322289417f8a2901920d9c50e40c9803e064451282ff14520d84518817914a20d5c04d8a4d0142014c038805500de01440369311044a3eac51a88dd14721bcc5208093104a295432e80c88323007c0bc819114a105e61ba8369144a0bfc514401f81020284029805500da01bc038805103aa4c3c00f81db262205e40f686e7149a208c52a8a3b1046295441483ed1462042451241ed80a601c402a806f00a201b49888093012a3c5c4488893184625448688a551046293401787430f8505e6029807100aa01bc028806d01424c440ea930f003e076c049809502f21b843808a4d005e1d0c92f87c282f30d5c029805500da01bc038805103aa4c3c00f81db01424c443f585ef148205e44488897184624a472e81ed21a229540578a3d0d1229620f6c357044a1b9c3768a4d146a026c41492b30a0d05e61ab805300aa01b4037807100a2075498781790dce08ac5268209013628920bcc01f03b6024c047823904160d5c3f585ef00a60154036806f00e201440ea930f003e076c0509311044a023c04a86db0db24c9426b879503da13fc51a89d11f5628741b9836706f228945148179146107b6049809511d623b4611895121a21f1c52a88231499075600f81db0142024c047809503aa28d40308a510df607b4526802f0de6071c78b823906ae082c3f586db0bde135c92a8ff883db01845288235003e076c0f6423580f628941b68829146107b603d8a25104629544148a3107fe452c95141d5849202020e3d2851ff107060738690803f007c04040cf80e201bc036805500a2014c9878ff7187e3fea00fc01f14aa208c52680a1019e2894029807100aa01bc028806d262206ec4a889331ff6291437d8258803f02840678a2500a601c402a806f00a201b49888107021228c452088290142014c038805500de0144036931101260254526802f0f8a253c5fe801f1bf628b46a48a3c83230d6c1b982bd145104261ff836d21524a8a083c07100de01b402a80510e823f7451d40cf81420184528810706620ccc1ab839f074a0f9c5188a1d2546033c4688a551ade0fb40dd8a4c820f01845288225016e064450e804b021217bc0678107073e1fac15787071469041e0508a5507da29340dd89591092254444988750126023c0488a3106f2041c951910907ce3394514833b038e08f2067c06114a202844118d6b038229345168a3103760de44ac88492212033c15241c188421542084c06114a2028408481bb149a208c1f68a548377014c038805500de014403693110f6e00bc0dd41098322287405b808f0122254443a811102120d5c1b3837901ce0cb45148a3108fa2fca0ddc093012a1f147fc87410e861b843638a44832302840308a5100a601c402a806f00a201b49888093012a0e947d580d9013628d451c8a4d005e1bcc3e389511266329c52286fb0381033e1f38421254628c2050c2250142064452a81bb03aa07b40408093012a0e7c1f687eb149a17bc1028925124e23b46b787c90e821d5452280cf226e127c80442058bde290400b918e83db07b41028a5083db1bc437a8a4d1f7e28d20eac081146206440dd8a55012601c4037806d00aa014404a805314820fb4526820503aa4c3c3aa87c9129e2ff43958f13145a474451e41d5840a064452a81bb01420fb45268a41146208940ea8a3500720abc11a8a39065209bc0338a1d06f21e3c0f692a3221219441f78437147a3d745164235844a02840c88a550376075401c8a35055e0fb45268a41146219743c78cfd143907561f681d4840b064452a81bb07da293411286e70de6291451a81d591fa0b7a0e3c7b70dce1bcc522922b146906ee0c88a55012601c4037806d00aa014404a8053040a29340dd930f0eaa1b9c3e4819114aa28941028a4d00a60154036806f00e201440dd930f0dce1d5415c41bb838e064452a8a250142024c04881d507ce018452881bb0d8e08d414f87411b661b64420840f146220041b68c5a83ab075404081bb840a29340e3819114aa0284049809503761b1c3ca8741014a28f43e2894f17fa37d452041bb840a29340e38a25032229540508093012a1b1c3a080a503761cfc3fa8a2d0006253c3e486f31f5a28d20eac205149a28940c88a550142024c04882350db2075451883ff06da11e40f686f10de629441248a34846b071c05087330d8d075605082cb038e08940ea8223046a1fd413989df04fa1ec43998a430d9a052409f91cc84fb1b5c13e8db3028604fc275801484fb)) (q (ReplayFast.packedGroup 6 0x27627784ed027a01fc06d82c903ee027436486cb010a1b4c6d982d307aa0a8209ec4ef09da1f540d0819d136a1bec37f813d01fa48242f082e90bae0ec426586c1233104f627681a1033a1f5434883d7027a17640b9863b02a904f60d084ef09da132c09e829e833b1f54685819d0d21068627787d503ee457404e8333021211ec04281a1034a118c1e484310bce0a7c305830503e20b4c10f83b0860b019414087351dea20ca164c07f0b9a02740d081a50bcd027600a809d05920b4a14fc06b03fe1f54199847f02120a7c1568d53258a1b3c72687f8827b1f543488171027a0ccc36089b485f30ff4879422d845a0752082c22303a9007e00f810485eb007c73d4031803e00c489742d9803e00c416c42e1803e00c41e842df803e45fa014c01f006200a2160c01f00623cf215ec031003e12c215cc031003e3e12023c01f008d0abe018801f05c10aae018801f11c90a96018801f20f902ee00f803101750a4e018801f1cf90a2e00f8fe284fb00c400f8fa084df007c7744259803e00c478a423d803e00c47444239806239ba11ac01f00623a82116c031106908ae018801f16c9088e00f803110b50846018801f10a9083e00f883e8413007c42b4057803e015a102c01f10a507b600f885083ab007c42741c78062007c64c41bb8f2a20820d5c8491139012603a8825078e208c54b80f9009246d20c8c191122e4d420c8c73f0b1e1a6488180850036088a0bcc40b21e904a62448128827311541ed40eb87b6066c2f440c7834a296a048d1b90c2a0364108408f950a3a74543408da37226f2040c38f24ed01c66df80378fb2458a018c03100e100d638584e70c1e29fa019c3a500f6204c41840319432020401a8823141a00dc502850b13ea1b9441289f1140200c401989dd0bfe06d474088f310c607d408789e106c604944f4408180b6020201aca01006e281401a86090c2218344ee89f5142a27e45158a0d10520fb44f8911113c900d650a808d141a286401a808f13c100d601b8a05006a1bb428589f4806b286441489f1006e28141f689e5012227f4380803500622f9488f889105ae031c3d387f3027201d2048ca01006e281401a80310ca21a2464f87dd12ea25e44f488931252016c2b189dd009627847258be50b361bb468f89f4811b1edc04689e10e1202444fa82931a39024650a8a010e1200dc50287b714560bbc4fc408d8f6e00dc50286e7012227c450c809301d6277402d808c81d727d450a8037140a1d543db8a0105d617fc4fe8e8111d623b45fe89510ffe335c671864b13f21e5401790110fe620f2049c7070bee13da048c7b70811023e2b18080806f280401b87e7011a0e4c4f8838d13ca016c4ee926f13c21bec05489f5006200cc2ff81f510e621dc5fe8587141a22ac4118d5d142a13b464f802101a6194403a8d4913f902364f487dd143100de50c803701031f744f440378102279403d86fb17f600dc4fe801d17f2162c0d680af1429020637d8bfb006e27f400e8a191402314c4ee89f901861f744f4926f0b1627840578373142a19740d5403797f2280437d8c5313ba2fec4fc85ef1c5e27d4018803301020234484890d116e218c01b89e5018604341ae837313d249bc4f04037806200dc03d8a0d0de616a44f0896509f10236326837d0b7e279424f807b17ba283437989e081031bec5fd89f917f228043268c5313ba17bc7178035006202044f4808d11d623cc5ec889906fa16fc4f2849f17ba1b244f081db06ce08ea046c9f9140219345fc85ef13ea1bec018803709fa3a0424f8a0d0d92208c414809b03b628544f8808d13c902065fc8a010bde38bc4fa86fb006200dc937808109fa3a0424f8a0d226e026c3e580eb1a51020693789e10df62fec4fc8bf91402193430e8c5313ba17bc018803311d623cc5ec886306fa17040fa89e5016e27c403d82ff126a001450a407180c22842037c2ff043645ec1c48a4a80db09ec1398149027e14cc0354063810a021c031846680ab2c6c4118b1c80a73c4c57c40518fba001a00fca4100a2295400f8a2100c22944384805314620ea45b48bfb145228e402a82050c2218344928923143a28d44568bfd19ae1d044148a4d1456291481986c70a3e289202ac06114a2007c510805309e628c2029ca5900a2295400f8a2100c22944384809100a6158c5eb8a29144a11141ac808107fe233c3e888ad0c9619741458a3880a711ac52a806114a218443048a1d147201148888a2480a3296400f8a2100c22944049807100de01b402a809100a2014c4118a4d02f220948468a310bde064451c808f144a35ac516843f016a413c6b6803f261e28d45148a1d095e1b941b1900917ea11da047c06114a2208c0bc801f144220940c88a39211a28c4047836f0c2228720c8ca59003e28840308a510e1205444e8804d0fba0b14514408f82f2007c510806114a242342f78823149a023c038806f00da0154048805100a602d4827803f261e28d450e84af0dca030c8048ee7022105e652c801f144201845288397041d03d627380f48213173c2ec84cb0986002c2ab4107828601aa067d12501a50326183911881430bfc2108e84812b00e4412826e81030ffc9514073871a39c200fc07100de01b402a805100a6028498880c902f228940408a3100c2294400f882314aa0ffc08492a3020e) (ReplayFast.packedGroup 6 0x1d5401f9363150e075c55080f317924db2079c7b7012600fc5438033162e075c5508091163e4d8c0e08b0515ea16a407987f50fae3654187821d14d605d402185ff177613fc77b84d7093e0d6c29981c2843b00fc0e08b050c2e30e427681f922920646368819083af0704582839f13a22bd401f8039000e024458f81c1160a00cc58b8755007e4d8c54389b71a7629ac224810e82b71e74115410f8bfe010c2d488eb1246253c27f8ce302b63d8426b857f09ea09f2079c033162e1d5401f93630f6e2a1c10e83668123209400381c1160a2b8c0288ab9012203cc1da8d6b21761edc01f8a8700662c5c58c802f04cd024601f8a8706f20db45358091154103ce0288ab9000e230c03a803f150e2b8c1718033162e03cc8488aa081e70704582803f150e03cc1c68a6b13a2043c8a041c1800e20e42dd81d703820e4c4148b1f007e00cc00282270fd61c1c57a41c18b76075c58f805b14d617d452381c115420e3404d883083af001c0eb8d6b04b62094287425b90461f7c02a825b104a2b8a12dca6b007e2a1c0198b17048e059457a42478bea12bc76141d79542075c2858af483af00fc5438033162e1a940d9c05b14d500fe01f81b315ea1c24411860d209e139c2f48a330bca068c12386990b2e1f6a0d9c4f10e1200cc979804d03660e5c6b68fdb1a6a037a01fc1d7148e00fa11cc709072e3f6c69a82c883af18242b181b380a22ae201fc1b3154200fc58281d710461c5c4148b1f15c6001c58a83ff193e25ec4248d9114d638a41bd8ea283af00fc58281d7046e2c7a0ebc03f160a1c240eb87fd15c5075e3fd8408838718248088a130d0106ce01f81c3160900fe0d9803f14d506ce58a81b3154208e458f8d6b0fbe01540eb83a300662c5c4128ae3000e348457a850d107108e60d98aa10472332c57a423983662a8411c8d37163508e60198b170ff639a20ebc5ef0bf2305c57a41b3836617d458a41c181862b8c42190868367030c0198b170fbe070457a8d8117b2248c0eb8ae303662c7c02a900b1629075e0198b170186070457a8d81104a06cc58f41c183822c7c41281c1163e030c0198b1715c60dbc654890d17b222cc42489231f9e2b8c1b787df00aa26dc783904f162a129c1cb81b515723a8c16d86af05f208e20e0c0c30b8206ce4838975036620a464f8ae2836700cc58b8d4f163500ce019800724de20e2019c03315c620a44128b1f000e1f7455c86fb072600143f54077873e38bc41488250e2607f4979804d04b60bcc5ee9033007a01da019c033000d043e46981a915e900ce01987dd00b62ae2019c033150e29ac1bc81d7163e11ac58a8831036a1c34153807b03662a844f68af51072130c02185ff01a605041b487410ed21e2c3e58b6f0ff21b644ba821f10ea33240a181c1021d0da6386814100f63bd44b682430ff20da410f90e902d6348c4e6436980f63bd44b6820105520da422f8ad686d31c340b542a794d62c5423581d710622c1458f911106162a82019c46b06d20dfc1ba8aa1006601341858713054d00ce1ba8aa108d600ca1bac71325e60dfc58281d7163e0dd4535437f8e2620e41bdc39717f50da641c836915424aec53581d7163e451c5828375a2222c521b4c713074634720ebc46b06d235ac461807510461f7c02a80b5150e092457a81d7051e00ba0ebcb15213a25344ac87dd17a6212455c8c932282016c0eb4369962a1f7c02a8aa1016a2a1c1b4824915ea42744ac88491f4601d43f880b506d22a1c5508b150fbe015457a909d0fae25644248fa300ea442c0e5830c86d3208c01787ed0df608ba1b3cb19162a2c6c01786f30e8a338a1aec6f30e8638821adc49d06190d66180906e84871be412143459f063e94527412d9e5e36345e087030f5a04b219fc1b506f207d48ba8110867b2c540558b2481e3015c47040958c2e0e940784091812a184c048856486773c3434c411b846e208c28d811b00950ce612b8ac0864b03645be881506490cc6034847483df07bc7b3432985fe217a192c3a112bd0c863d8873e860b2044905877885d316a44a98ce285a72a945548a9b14be29ec54e8aa10d12445a164c0df228e013215dc4c306190ae603a843f1f122d5a14dc29b1501046e08d851a855b19dc3c084c50b610a8659486850d122dec67d8b1c853f13b4747429b95be1bcc57541b195ee2a243798b26834f034c1a2869082d722ac3ec816b002906862628fc6822f152c25b4113805e0682059c1130362006c0a687f7016619bc05790f10dc640c2059c7f7010a053408980b3159a4b848a440b3816620ba089c1b10fee4ae429e8f7921de09cc8e182ad1e1902ce0a687f7053e1a5c97080b3032a17b2059c4570b5a1fdc0a6869721e219b466f8e3d05360a7c04386491b4e10340d8801b010a0f9418381a70916044c05987e72061044e08b81130bad0a7e22b81b1029a1fdc29e8f791c3a43bc1398cde83e30b5c3ff41a188d22cea0c6c7d5031906763ea82bb18e504f65a487f115b22dec58e87b70012272c441893f033a1ca477d872d15fe1d24292813d130a261c6b789290342194c311823d078906862d48ed50d56068409a813305720bd20d0c3c3078a058411e419d927e2e745998bd9033a1d04394419d9fa6428c5878425093e16fc07a85f2827b24fc4508821089e11343968f830061))))) (q (q (q (ReplayFast.packedGroup 6 0x2af2029c65d130626044c3890717fa24a41e78d1500a500f64d587f3003a00f43eb91b904b640d2052c0a50a16001400387fb10521352052c50b000e0344052905881a34c1c00340a5800a197428580d1038202944ba89071b610346003865d20b24c1c6d8890712ea001c2dd865d1e261f74560830b00ed02962dd8803003a3b2c185905080ef2a5c64f8ab2800b142c0024045814a062c13a4005965a283c002400f80ee0952002c5bb000a00cc0228b27001e2a8c3508af702c62c8c6cd81a301a226aa0d1c045164e058c591875515ee1b942dd800f15461a849778b8104da25dc05b925b134e20020b1c045164e068c92d4005808a0014593404590520112007c04510522c9c536804515ee001c3ee8abb16d22a2400781a3164501162dd8ae5008a2a8c0d686a11716078400e900111622f9c0b18b6b0b8507862dd8c6b0065058e0b181ad941e001a0b1c0450b761a845368aa315ca16ec0d6801d02c600ca0d6caa315ca29b41b78b8b0b7601d4800880711621d045f381299dd644da022c5bb0ff6011202ec7b725a9001659687fb0f6e20c432b85bb00ba00144ba8907025246f40d192588253081c02e800512ea241c499839f0cae2bdc2dd8b2316d61b946cd87550b8a17bc35e80b72076076c01c81290669017632b8af70b7601745918b6b117901761038aa30cae2bdc2dd8a6d0d422e2c6cd85c11e562c8c48689070e821d1437d88b312ea44dc59286c722c246740ed906323864c2c10082171575001632b87ff0eaa2c8c6b08b250e82200c1f3861d0f6e2bdc2dd92af073e2a240d881ad14da017437d8bf9226e4d74002849f1c1e33e48e584d7016e0c0a0d6c39f0cae1ffc3aa818f1645068e0d1926f1511068e2dd87b7044a03ee96a80df8df60e4c5fc8005035a00742c5409394ba299c23587b7173e2d5c01488d1051e35bc017909c8107024c41840298a1600a203dc14907bd00a6966805b00524b3403d804d010609ac1d3830901bd020e580802901064b3403d8b3515a607d2041c02900f64b34041824100b609aa041c01d01f606e410d87091ca60e9c9a08267010620c40d181e11801090696682ff00522b4c03d8b4b16a20e9c4d541f596862c445958a4723060d6a014c24103ea012c03d8b35152600a43768b0105461c0430992cd0a3a2742164c2a503a907d6151824100f634dc11c92cc80530a8c5958701048229dc03d8b35139e089402591f5158a20a45698aef13722ab427191d30c122fec28e8b010bfe07d447f86b9093e12b42eb8a13016e34e428b8c71013e21cc615802883eb090453b82a3165647d456286090e022fec112804b0a3a2c042ff804315a62ab403d8b35169620a4577899515b60c1c49b893910f222640fa82c901ce082c2f381e106a90a8e15182db8e120bba151c831259a0e4c5fd82a309da04dc36980d306990a8e03d8241259a04041c98bfb0c1229dc0258e7316022cac2ff8bd516864d1459a85e50bd2068c1518b8f01fa0b6c00a8699044242bc0fc8e2485b72a4c02192331ca2082c24f8c1305910a8e22c85ab05b62352080c3930c120bfc62a80ff02ee04042f282a308b216ac8c682db8f622322151c60901fe04042f282ff214a0e4c5fd9215171e005407e8e51097e3af48a8806b054630da080c13718e64432074c5e50bd2068c080407b81d220a4074807b048229dc556870d16560be416d8609259a3d0c0b542db95de2d2c16d8b1085f303a4577824114ee01ec5568b2b1b6a0be45888a4714ad0be6074870d11560be430492cd1aba05ac27680ff08c60e040a083691baa0d543c58cc9033909065a5805b23b9052e02d81cb0c2220a438688ab00f600e40a58d5d01c621bc1208d5a81d303a417cd26f259903a637d80e918a60eac41840e9968609245808a930de60be45888b2b0be22f5453b804301d235bc45b85fd0a02135c24f8e93226e1e5489e40e996860be45498a77061e1bec1248b01124e0d6c00e91f5158a06bc2c580e92556192c19d40e9924e09245808b4305f20d6c00e8909152629dc18786fb16222cac2f881af0b164aac19d80e9261a0e621adcb2b1622291c6da8d1486771bec1c987eb0b164d9c32086430faa37bc1a785e119463a4c032817120d50c3e37d824916022c4459585f116962bbc2c3878f11a2291c8a0801d23ad0c0e2fc8bdb0b850be641886fb17f60e4c96642db803a494403a42c7858e4d420fac04303e90406080924511690b265498aad23a60dcc11d42b1860643b2153c77d251109d605287f310c909c621986fb0e29099e9aa8bbe84b703a48be422d817a031411641df814a077a113c9a119c62a0a10ec5a919c6485c28041d7828240c20e6c8250fda182c81881b3028104563f68273238604546c98539067617920d9d03109da2d720c0c4e91bc505b66c684e70d2e05b2070c38f01c2086c15840f38cee2df433787ed04e209d2048c39501de0d4202ac03300c22c72019c033162900fe3aa8bc923f900ce003803f150e00cc58b805500ea03cc550818115c620e44ca81b280ab024458d882900a9060604881cc80ab001c3ef809100aa2c7c0198b1703822c1401f8a8715c603cc55081e706da0ffc41c90bb163240dc668911f12ea1bb449988ad1b4a0602079c7df0122015458f83ed163502463db8091106200cc58b8091163e) (q (ReplayFast.packedGroup 6 0x29842fa8047152e059455a8d210c961ddc3f780af26822b344ad91a517ed011e55d804114c206d423587090f6e120455b8005158a02d455e85f50186011c55a85a9095e30c43bb801d15623c847914047862611ac55b8005158a02d455e8abb044a010453089a309e2183427380470bca233c492868501f2346c00e8776808b2adc0028f988083011430b80410fca423404a8a9700922acc4148ac10082209456286e114fa1bec55e875501ae03445e4936a81af010437d8abd012a2a5c0248ab30bee2ad453e8abb10522b0455f802f06b9034604a8a9700922acc4148041008a1fd430b91bb0f1a13b40fc81910bc902560228203008a025455e80d900821b8430b87171582300c2eb864b064a127c85f8ac4809301043f280450c2e423402087e5008a185c5fc8a7d00822af40248ac510ba1c045604041808a185c02087ea809329f44118abd01520c4c66c846b15820b8c0f38049008a034401c80d681a31f947d540a995822afc01786e880ef192c5be828500621cb41dd862a808b2adc0028ac5158e01dc022882315822aec7d58ab50b5217c4054877710761a9c61380d08153011455b80051f562ad45628825156601dc55e801d015e2ac424c89ab14fa2a5c66c80a387d2344a03bc18f008b2adc0028ac5075a0eac1ab83a5008a2b1c41d8121014501265598a9702322ac2022c3ab15662adc0028ac510462b041d68a7d05c60e9454b8357003a02bc5588f210a1601140d64041875601045628049106204c43258077157a05640d54077874a2a5c30b8963075a0d5c3c5807700ea1fdc138407783f6017a024c3ab008201dc41840418092062c02040498cde0122020c8230fbe0e9454b83ab15660eb453e8ac7157a07840e080a9102a0f9c4118ac1075a29f437383a5152e079c56383ab15660d5c7e19011016e127c18f8f9f115e233c5c088951f46010403a40a9958e1f7c1d28a9707562acc1d68a7d10462af40f087ed102e03cc33b8b7d0c2e02a43eb81152442133c15941e195822afc08986e88383185c182418b8492185c563883b00ee2b041d58abb075a0e943ef818b101a08bc0898257129a2f4c138891a83170a242ea41318c2e0eac4b185d50ba20124562883103163cec3c584cb0261062e1d685db16ea062a024c6170baa0eb41d583a506ae208c3f780af0fd20c141f39035019a10cc02481df185a0b92090cab310462b0453e82e3152e13c42dd81210eee0074057804515623c840d6d091157904862dd84f110462b0455d8d15124a249c4838d6f067200bc09080d08147142c55a40419566208c56082e3044a1b9c7fd823f157e010406b407790462b140028ab71fa229f455c882908562acc1ab83a5158e2a5c55d883b0ca201dc4b7887b051a028c0f38abc8147076c4118ac515660ffc4d18e99157e3bd44e0874102ae27fc31486270146149c29182c08357208c5628005156e20a4559842b074a2a5c1ff8abb06ae3f4453e81e703562ae432886328357208c5628005156e10ac4148ab3074a2a5c1ff8ab51fa229f437681e70aaa1d04358816f0317403c16381ea82c716a40d489571b3905663fd8005156e17dc55986131ab229f40818abd0cfe0e9430089ea8297148c32a8626817710d42ea85d70ad61a040b98b84814b12bc37686b480a721ec314400582c602ec002865d000e029402988290b761c0402d8507015205640a586850d1231fc0e08ba1003a076c03a8f011d96017c0d5897a82b3029402d80bb000a197402988290b764bec0ac8975120e17045db81a319fe2a920accf01217607c20a5c0a500b6014c38081630176001432e88290b7605ac05492fb0296127c2df8903120e21ec4ba87ff10063c043a083e7003a117c77a803312da419c314414b8e0227b209dc05b024902ee0528ad300a5024e3768c8281072f4c4104053814a024c1c682ff000a001c3fd85bb0cba35b402d80830d4204ec05d803301f6014c65b88310d4e3c9c21b847d104225a412787bb016e3caa05dc0a500b616ec3fd80830d4235b400280070cba26ac01780fb03e22eac16b897712f2093c1748d6f125237244d78a6715f6129c05d413b814a016c2dd87fb01061a840498d6d000a001c32e8689038226ac07d81f112ea241c60285bb1ada26ac00e80750d1e1a34344865d0b8202dc4b483e7234e25bc45d881d077a0efc0ac80a30276220443e821104c6097c57d866503a9024e0528005000e19742dd87fb02c6062c4ba8979120e24a402d80830d42052c00e8075049e17040d18d15103a024c06080df2099024e052805b0b761fec04186a1000a19742e08bb70186024c06f8a6483472a740618a668297052c003418b82c6029400285bb0cba03ec0f890bb262e01d20b1c0a5024a016c052414b8066093c3d4868906fa345454e40a5800a001c2dd865d0a1602940b181c10df601143ee8ab5157e17c40a5824f005e0b0c2d490c51b3235cc4ba849f0de6241c3648a7d03fa4bcc91d414b800e1f742dd800502c6070400e8075014a142c32e830b152e42644ba890724764c240a54045803a01120b1c0050a16058c05286fb000a001c344850b0cba16ec3ee8ab50be216fc24f86c50e8237d44bc89291a2a2b04185923b261227b20b1c0070d1216ec32e8bd9120e248c4ba87dd156a3454560830b105201da068cab51b62) (ReplayFast.packedGroup 6 0x1e5452980d3033622b473c8319175e2c8c05b81db1a5217ec3eb89c1043e06720cdc701002201d421f88230052001458383ef117e25d41de8b6f193e097439087410c962c9411890108253208c1f680288137004403a8ae5000e10fc0c7819115120de4081809b1c5e2bdc7d786fb160e1a84002802910462c9c1718587121222bc468900108e2496c0e483e70fae25a440580b70251026e591801100ea2b94003843f031e0644544837901362a8c1f481e7229a0b8c59388230e0200a45fd8005160d026e003809b002d06563f68d828137026c5938b23002201d45728007087e06445448d8310621fbc3f6833c8323001c09d8016831f29b40c6c05b0091062e1c6801682f3074414e4177800a02ea0bad0e908c626d20b7ca81266a2ba2087c16f005103ae664818c803b182400e85d7099e125c0f240c98d4e1aa42d491de8177209401440b395c21934572405d858e222c1ed405195362a7484e8a7a80930144010401d8c123f92008c0070022005e3ee802080230c1c6a48011221600a2008c7fb002e02cc96a8307003a1bec6bc89e300923654667801102d60a7c4e68369043e1dfc78d814900b902ce00e83931f5d005e02a8007003a05d405980bb005a0e4c22980c9105227445d590bb005e2fec369810f164e2c8c5929333125e2e04611893d12ee253c84087ff21ce1f0412e864b002e0f9c16a80eb10121752087cbab000e37d44ba8977049e24cc6b78e171e62372454e8ffb150502ee1838d7901661fec96a801d0e0205f41838609002202ec0bb87d90f5a273436a8d5c80231c0400e8bfb08be11741a0810f002105de3808a53003a05f411c804b0c122fec28e816b0db2087c0a48179099e01a40bb4179803a40440e1833102ef255402e40b38ff62b4c059883082eb42ec16b401d860e35e400e416f87da20c200ed10b003a05bc0038029000a2c2c02a8a47160e26fc02d850b14d22bcc0ba8005160e016c3508a69036a35141ff83ed153d05be8858029000e001400e805515c242c4285800514d22c1c5858af302de05d6586874505d505be002882915c1059e03a8ad882c7001c5a441599eee1aa40ea816707fa0c62098c5d90212132c36190d28197087c4ed8bff019504863038fb8823346e419191e4822b086c70f88d51956300406980ff230e3442087c4ef0431041e1c382ff069903e607f85ec81e70e4418382b681d30b440d28597002901b613c827300da00542978d7f020d039622a89f281af050c02e40d18ebe07b2059c45317e60afc2e9819b02f102b61c382ff11aa122c0bb8195109902a63e387c1052a154c0f6409989ce17b204ac6fd0131017602383da80934c9c2a14047859609fa022c6fd09ce03fc07e84bd18821272020c7a70fa500ce15d8b888043011c53e804114c200845598033156a012456080450df62af402e8ab701a22aea02ec0450df600cc55a804714fa012456086f300422acc0208a610c122aec02e81a902c62b1446992df0a2645043f684ed23763c82022cabb008a2adc0548033156a011c53e804915821bcc0108ab3008229840d48163012a234c96f914125fe3c82022c0a900922b040238a7d008229840198ab50086008455980450306268c00285f9158a35ac55d8ab1015a21dc4688927067e3aa4805886d07d609ba056c033156a01245608abb0b52010453085f900422acc0238a7d05c61bcc0218d6f112a22dc2c38ce121d614043598abc81530124560804714fa01045308033156a010c010831115662a5c1d78bfb0fd62adc2f780c315763c9435288770b0e2af2019c021008e01043838d1d075e00cc41183ed158900ce0208021008e1c1c68e8165075d008602080210e0e20a427b4021808a2aec0238a7d0082298455a80430bfe20944148ac5158e2b0400286f30b522adc30480ad152e00840728500804323ac45b8021124e01d450f80b30065011605480450152012402080d70e0e13da06bcabb009202a455a80d71f32011c53e8041152e2b040748abd0de6298402185ff0b5205d45dd8ef709fe127c26b8609213617a2074c04901522ad406b8f99152e2b040238a7d0de6010453080430df62aec2ff85a90c12072c8748d5d09ae2b1c27f88eb116e000c4938075143e0c346a4803281af012456080a9015b2aec1cf804714fa1bcc0208a61134618247d7882501d22af45638ac509da1d54175810f237200cc80f8c6d157d02a602480470082012c0548ab71ce602a455b80491582011c53e80ad157a1b9c02e8ac515762acc0208a61156a445c304868502c6179c96f85b7212502a60568abd00922aec5598ac1008e29f40208a6101522ad4068c247158d02a6024870701520d7c3d98fac8153011c53e8abd008202a40b28a96815b012402e8ac515762acc5608041008e29f453086fb015a02bc04a8ab70bea1ddc3c782491569025637d804700ba2b14056802f15820104025851b156601045308abb008e29f455a828304ad017602e8ac08093011c02088230e022b140028ab707da20a41d78bfa808f2b1c55d8709008229840238ac1104634dc4148ac5152e2acc00283ff036a2adc30482fd00921bbc55a83cd0bfe2ae441d91728093208c5628005156e09dc7df816e808f1c243db8481156e00145628047104a2aca023c7090f6e120455b8005158a02d455e8abb0082))) (q (ReplayFast.packedGroup 6 0xf60008a74805f0004599402980021c6a010c001216d00762ea85d90c0e26c200bc04312010046000836b15864d7c576400f861a01ea003c73900da1cda002ccc50003001c0028001049a01cc0808048800f06340008177000220a43ef8163000202ec00e84f126622c345348b0713661a84002801100ea001c02a8f5505d6249449187550eba1d6c4768bfd16123fa4708820505fe4b1c46f8a850de61522003c7fb003a13c49988b0d160e0004002839f007a003c0178b0b150a1f743a286f30042330c6b982ff01f6253c80f8cc6800b00044128007000200145b48016800b01cc0288029000a2c3454f8007003a00040088075150a1f743798021007e037c58440739052000202dd25f19c5014600080bb00a21fec0008829002201d40038073049e03043ee802100b602245368b2324462a22044c00700a2004403a801d09e2000441487fb00e61f74010805b0182000c4758bab049e16a4044803f14de17fc304801d00860ad2044c01d0b52004403a8003129e248c2788bab0ff6266c52e8a8b200a4c643cf881910361e740de87c9050e09f2039c00110520b6a028c001000e3ebc1c98016803b000400e850b02ee2bca00ec50b0002001c00e88290fba008402d8100803b00040088075153a2094414802915fa00745fd87dd00421bec02d813b15f2299c9118a82803b000423587dd1d4d000602480510a1604ec02d8073003a026c3ef8001266e022454d8a9d14f62a9452f824702c502260088075003a014402d813b0a160004283808914ca29bc52e80a314cd02260088075003a01442dd850b00b604ec283809b25f6001401480c30112023c02a864d12160fa476b8adf11ae2a02047c197015d02260008051000a00a40448055015e06e425984ed265603fc5f84089803a01cc028805b0276142c000933701361f7c32690610d12058a000c05b027601442858005005201cc37d85e300aa093c04d864d00e6001401480110b76302401786fb25f600740008a9b153a29ec3c78a5e8003026c326801d0a0e16ec97d8073002201d43ef80010112299426f8adf15020a6c0618b4d20c224242d4890b03c61a1c3458d6f116e1f1c1f982d8811316ec97d83e9011e242c4a880c30346427452e405180e6007404d801100ea02a40288a9f15c20fa402d813b0a1629a497d850723da2a145799331119e234444988ad11da35bc4eb88f880a302a4039883100e6016c044804b1ce6001c3048337003a026c0088075016202cc01780b50df62fe48748c4d2676130c26b8765101a202c2ea86c7016e076c06480511535032604d800700aa1a2400e850700e603245328adf05363a542ff886b121d032600380730136004403a82b91d36324a05ac0550d120b4c08d8951129a24cc5e98c9302dd02ce30487ed0fae050427681f9069217a2058c073003a00440578f7b241a077c7eb40a980e6093a047c3e9120e22b42df88f91d3e0c5a044d14702a201341cb80730e120b1203cc2ab0c5d014653d8a9d14be2aa4141805080e7001c4118029000a007400880750fba00840398a9f15c2000c21f805b119a3e1a039c0070fba00840c88701104600a400e809b002201d40be804b0a0e18245fd851d011201cc54d8a5f087e450c7af8f4900aa192c16b936f18d901ce00e8191000e1f74010801100ea026c41180290e0205f4044860900962fec28e8003119a4a6c039807915cd01ce00188cd1f1201cc52e40898c121c04411801113da05ac0ba84c3010a03fc0a08ba91baa444c075836916ea1fe2039ca6f0c6a325430080550e820b5c32580b0803b0634087807301121e54411802f1f5a0a3c3f6801d0e12063c3f187e50316015404d92fb000e1a24489864d0192249449189071142170431387dd016e1484010919523d61cfa044c795104600bc3f68a53135901ce08788230136004403a8125016a1bec67e808903920594057805501524bec3eb80070d12093c3ee802100e6203c40581db12d244dc05b849f011e24944c180c9192602ca047d2fb120e224c04785c315c229a48758af281531bec00880890c1202a44058214803b182441181651c62360c00e851309da01fa092c125031f043c411824e831726ac0574125831a0492094c64d1dc50496094810f104605940c58125015e0154411809b002201d49978007087e1a24410897d0235062e0c58125824a01220c5c10f10460594094809b25f6004403a89ab00aa001c34489130c9a03244908bd31926299456f91d915cd04a60878823046e182412681650252066c3f68d830fae144c36981c88253004403a810f000e08dc411824d02ca2eac04d80af00aa1a2408d8951129a23b45e9891b1926360c5408adf101a16a4808849f123e299208dcbab044e44142d487c71b821d0c4b540a98df6173c3eb813123720c9c26186c88137026c0c8818f0206062c1d7833715462a245728129164e0b8c1bc89bb002201d4003843f1f46233c46688d1112622b444180031ade39e48008bcd00522c8c08d86fb0bc62bdc0d8828f00aa010c8758b25005e04cc68281dd015241a4446418b8fbe058c0c5809a833718240fc87ed135904a6008807515ca06444118029000a2c1c003843f0136063c544837902061c040948aa3075e000c4c0819b10421a1463f914915322ea20cdc701104600a4008807507de) (q (ReplayFast.packedGroup 6 0x22fc4a0801f077a0acc1f982c8803f00fc1da80b1013602bc1318265045609bc0f680c507e6046c095812f049206b400f8227091a150492084ef104e2dfc092890a85670f14396812b0a4206b2151c0c10107360c09d402781361d343a786b102ee09dc0cf83b50276009c01f8827010645ec61d87050436415c07f834301c6344407e4083815216ec0b182a105fe0ed405880af019600f40418287840a1f5a041c64d1a36248c49082870105099e10c82150029054e3268e0b1a35032e17f838b02a6099c2bb80f71b86032a150c2ff086e10fc8bd815301520e1c5f98efd020d009e09d8163004e0fdc15088a911760a8c1de42a1904e0a82157c2a1055a066c0d98f1d01663b6c03942ad8d6216ec01e818f0186170c648817d023a02ca155c35706e63ab401e402782c60fdc132872102761d3c3a6802705470fa441380a8843f06cc059809303d73c740394027866e0ed405781eb0256046c45f8933115a0a84235819b1e720c5c98a831d041e00f405e88b91e3a009c1c280730dda1ae20f5c16303d60a840cd8317262a0c741ab803d016e008c07b848d01a60d4410f8690854302c40548f231cf20a3e01e81b3016507ae04188a88337076c0f3819b0165067e358827702ee209c0cf41058f421c8408290a707860ef4099823c833f1ac40bb804904ee1d040f5828f02d3081411688170d62067c0bd829d0536174415082491946182c2f68f6f09da05a2150c1630b1e08643ec80150bba3dd40a0429d849a38ec02a429b9dde369c7a38248833f058c0548167087e0814116881707ce17642ea829b049a0154095819f0fb204ec30585dd007a043c5aa837901650a6e1028eef0abe3f5c8f7824921a614440b88dae851f081413e428d8fba023a0f5c6b102ee01240f582898506059a092c03f024a037c83280b285071fc413ecd95027507ae05881630d1202a404d874f0e9a02bc21f81eb130220843d087a30e421c7c144824f877a0f1416f828283d7058c054843f01621ac40bb809b04ee1d3c3a680af0e82220c143828f03d61c8c12783bd07ce0a32127c64b0c46205c1f383c083d7058c054843f01621a24057809b0e9a1d3c143882113060a3c49f88a111060ed4358817704ee1d04396862704c60994325865300f218bc40b81ed091a04d41dc822b03d609f42b9800b00e6093c156428791421a243d087a30e3e04143298286851f1ac40bb880d127e22844418163015210fc1da80b10d12026c13b874f0e9a1d0c057882113062624424828f0e5a189c13186530c5e08241dc88a703d609f403991c9007a3d5c0da8379253d0a3e3588177101e220c0b180a9087e026c13b8723051a188c1e2428d8162058c34480a9087e220c3ee808f1042261c49483bd07d204b401f8329007a032468c41058f421e8c38f862b026a04cc0824289918221847c182878c5e07b4141c135045509fe4508f8284fb1d343a781ed077a0efc391826304ca04d4155822b0946136424a41eb82c602a40b3843f0e9e1d343a180b1015e00fc13d865304120754453827d1856220c73c83bd179a02cc131872104ca0b9c41082ab1312123409d884903d60d5c238427d82c602a40b3843f016223344c08f890282208401e8ec9054a34ac0c184ef04b509ee21f827b13022084390871f077a429c313427b910622840e383bc84ef026c0278743005d09d604d8745009d09c63278653055d09b61b2808f06c202ca135c21f0b45099e2bb82cd02a5001e0e4800684bf18743fc425b8c3a1a6212bc61d0cf9095630e8b6c8033187400c42538c3a14fa127c61d0a89055630e815480ab191c02a424d8c820152124c64500a9091e8ff8054829f053c02a4145828a0152120c63100a908fe29b8054847319b402a42378ce20152117c67500a9051e0a38054829b053402a422d8cde0152114c53100a9089e339805484331a5c02a42178a76015210ac69500a9084629e8054840f14d402a42058fde0152101c7f700a907f63f9805483f7006c2768eaa827b1fbc09e41f99cb20b820fac36310fd05b60b68eb680e31c0c03841eb81a6321a0f2c74b1a59001e3fa800683c31c3c5a741318b9e04c2011c02304590246069809080c735f40314025804a0b02013c027057903ce46a80f281c31c2c07041df870e21320eec2cf1191075e3d684e4839719346d841bf8dfe06fa0d9c395036507263fa912080db09ec03641a18cee068208bc491022d070e03080ae8383125c28141bd80c202ca0dcc7d920c906ce07b80e88363190c02a40e98436454c1a980d309da344407485ec835b192402a41ab8fa60bc403d401d81b60072000c001036506a600086ea834700040eb419d80020a8209ec0010279066e0008252832f0004243401f8002007a004c00100110646000922e831f00042f9418d80024da20c5c00126c105f6000934882ef00048cf41758002462a0b7c00117190596000882c82a300042254141800240aa09dc00120610496000863e823700048c2410f80022eca080c001236d03ee000822881bf00047f840c9800238da060c00116f502ee00083b0816b00041d940b380022a42058c001165102be00089ca8153000457640a3800220ca04dc0011675023e0008ac281130004415407b800220ba03ac001168d01ce0008afe80a3000430d404980022c3a01fc0011555) (ReplayFast.packedGroup 6 0x23140bb82a702e6095a03ec031007e0c0413a807d00e900c60188167010209d4141807481031d0400f802f0062059c18980330166002402480b10df222ac09d830702de0aac77a910b0fae076c03a8203010219740a88632812f07ec63f821902d500c61898033003e00bc00480490162026c05787410276040c018864b0cba1564326865f00ea07b410288170f6e34d40d180a3138a130404b40318136007c0178009006604ec08183130166012405880af0e8200c407186e10df21bf413a804f022600140398747040a34d40d184ed020a127c365849d04020aa440b82410bca17b407b8050820b16a42f885bf12122f646b788b7124642743e38ef70a02345435782330d1e0bd40af81611215038e01980090062007c017809b0e82041413a8005040a1b1407187d6820b00bc09d81030166012405787b702d6042c07f821918fe179c2f6819701a6183c26b8dbf00e602a406f843f07d2242c06280bd020a07b464f8633235a25e4012872309422162082c02f0e82151c26686c48063026c00f802f001200cc09d8103009202c4344803102962454450890712460df44ec81eb0079040e189828505220a543a982970e9201d40278f8b0df205ac100831501fe074c1358dd5030e0d5c21b914d015100c605886890012012404d801f005e02bc01886f90dfa013c08980730be2345449289231242241c4508bd319aa189c06ec8210a4a08f2018c0af013602c434480dd015200cc004813b0166007c01780490e821b1c0ed8081020601d413a83f5000635440b58105130225d44b78183104222b443d844d1e7200c431341038d8a1f5c41380e38276034c24b8a5326761b6c0ee8087069245da040c7d5035e3abc1558b4d007900ce0198081014503761f4827a8103007c01780810275024610d87908067007c0178033010b1bfc09d81bf043605ac07f8c0080ef02a4058807702ce05bc6474077887e3c8c0d9803c806702a43a0801f005e00249ad803f0dfe012405880330fb236dc36281410436436c24b80d3007602441aa803d086e373479181668067419409d4009803e00bc3a08033001201d413a80771dea1be404281d3039e04ec992818701c5021637c80570d8a04ec0b580d3010a1f5c12f8246810b1be40b580fd01a6021434887d70b9a097c13385e680ef002403a82750066007c0178741012a278c37c8ef5226a015c45580e51d6201dc09b810301ba05aa09bcef50df2064c0e880e300d604fc1ed41039d56035c06ec085029205e41ed40d78fb206ac8bc40778df202340f08db701ad015e26186c480130a0c019809b003e00bc058874102ce01dc4138095009e044c03987490e8e16a406e86890206002402b849f026e067405980c711d60592063c7470e9204f439180c6833b007c0178741006601dc08187d5033d04de00f802f0e82026c0198077104e044c02787490e8e015c24f816701ba040c00487d5016204dc0ce80b3033f120c0a0419d8162025403985a902cb02ec01e819f1ded04de293868911d623a4450813d17a618bc1dd882080af00bc41380b101ba1a240b38103101e0024027809500e616a436286cb0bb2174437f81db016e17bc0598137007e00bc04a80730b7602bc05d803d06e6010c1a2831b00ae22bc47088b71c0504de01786c50dfe02cc2e885ef0bb2209c00487d5009e02c404a80730b5216ec057839d227600f403f8043091a0a7c29080c711d6248c7018a4f01e1031e05788a1018e04f2081c02f102e108421189c509961b1436586ff0402006c0d140dd840a205c4e284cb0bb20a741148765051901de0b38033003e00bc3a080bb007a02c4116868916fa173c01f864b013602bc4138095011a013c089807301663b542d483730de624944918927124222b4450893f1ade2f4c74588211972113c03b40bb82760e446958ec9026e0372046c6ff25b100ce019803d045601d400f802f01361d0404687f101461be48e086c4811b023401f80a9016202bc0b383e90176192c116868904f502ee04687410176205c0518dc51f1609147e140bb840a02ec0a040c784ca01e205dc60b1f8634ac76480f71e7603342778dd5018e096a046c0d90b9e3f0a019c22b00ea007c0178741020600cc01f85cf01464d6c7c589e30df207dc869800b0d8a354c261808d017603ac0b54033815202c41158075033a059c019821f02ca38a210fc22b033a059c04d801f043e02a405881b5015e0a241574033833a059c00f802f045601d410f80a9016206d408180af0e82233c46988ad125200cc15780950192441a0b2d10b02c900ce3f8836f00661f5a0cec09b003e00bc1158075043e013c05480b10e823e2421f83e9119a232c4418bd3077a278c37c87210d8a22ac41084c30a820672157c3fb07fa07b2144c7410a8e154c2ac854d0ea201d43f8841b102e08b434486ab04ef3e94313426381821f5a115c7fb00f5087e3db80a283db015c4a38766833f17bc0c78f3f0191014e029890282ef44e48d8817880c702140bc8062825f3c7409d401f8d6205dc00f8288816b0c1c47b845d044202d41a6411b843e04ea085c5bb0162063c2f88ce700e5009e2dd80b1007a065c073810a803f1ac40cf809b02c609dc0bb874f0e9a02c4013868501821a24347868d054600fc1fb801f1266241c45682af0275007e01f809b015e)))) (q (q (ReplayFast.packedGroup 6 0x177442086dc803302c401e81b5015e01cc0648067036a402c1388478802704d421e400180260a0c000800b00c202a401f802f02ce02c421f80190d1201a44c18989115a212473c8f89016600f40e2813a80d305044108795019900660008607050608b400c8069028103365e08d8d09ce3c7407f8cf31962096c07e804b03e501a684980d3042205ca000c0130506002c0348061015200fc0178001027602ae1b6836f051d0006039813b015617bc0648b5d01ee3b1c2c9825b0332069409180011baa0332055c00b016204ec0b3803f015202ac4c18989115a212473c8f89051d02ae00580a902ce02c409d8689087e00fc41087950156002406c8c950dc2310c05940ab82ce1fb40678109016608844ca80ab1a5600f206cc0b10d1202a40b3843f07d202bc004809b192a02cc0d9803d021e06d47c48135119e234c1528933115a24a451b8158819f1fb410d8108815734d406787d680d30a0c00585bb0ff6081411680690d0a03640648061007a02bc054803f005e059c058836f036a0fa47c488cf11a622b44948cb9062e07a405541099a221d9206cc22d040a3f0c75f8fd7053902ae3548f7702dd01a60348249049a182c7b78fd70bb1022e103805500f3053c0a6837680d33f64126401d82f605c400e85d880cf167c34386ac803300642ea40639de60c8200ec0551dde092200cc205053a0a6c2e8400b80c2019c0ca80a90016019c5be84270032013c2e79205016600bc116809b02c602ac21f801ba216059a00cc01900ce0bfc004800b0c9608b45be84270b9e00bc1949205016602c4054803d036a058c344812d007a02c403980c900861bb43548925126621d408880b71aad002e4ae80a3025a026c0b180b1015200f40da80af003201cc064801b07ce105c00581670a8e1e0421f8f57119a232c469888317a624a44f18f4b005e05a4344827f1042043c3d183bd026a088c13081d48037018c017806705fe01a43c189c901b60074199832f0036022a034c067019201cc04d8163016202a401e81b5001202bc00c88c5102e059c10280c1087e01a405b80d90166010c376811110e621dc43888751846220c450829917a6233c492882108763ddc7a5824f0d6a1c9413284a300f1036617f82250712065a034c0c900e6058c01e800905fe412c2ec83330166127c0ed80430dda1af4497893712722f4c5dd88991042031c0ae823a80c7019c3bd806301b61be46a9406380c61dec08485d905621b042618d5301d602f2033c14102c5018e3bd85cf21a604c440b806700d20cac5f5401980c202a40c2801900c602cc1bc803d118e036419486150552002c5be851880c70d5c0c28019033a2df417f806301b606840354063865e1764262800a8033061417f8287030a02a417f835702aa036c06c803d009a0de4059819d16fa064c3f88417082638c41968d3f02ca381c0318018833b109c9024193815206140aa80d9007a0de405982ff06ae064c0cbc165187603ec1a69057068634420c9c0a9030a055406c803d06f202cc1ab85a7187602cc17f80ff032603ec1a641938696466c232415585fe0d5c8ca832f0552105c005842916fa3f0c2ea85d9007a12fc1bc80b303de084c07e8f7d02aa1a420c2c01112c209b420080a8811b359c04684cb16fa3b020bcc3b702cd05de0358b7d0baa05ec40b417389764b5a0b7c66b041e24620b5c35908160f6c12a820282cb46e489f807e829f051c0b08be1029d05860fe82110e6d0106776855d1d1a01020afc02b03fa072439b82170422081c0728015226a003a0adc79f02b505263d8814882af365c66b4151842201520a4c2170e6d04fe103824c826f051c02a413387ce18ca029c6590266014c2df411983b203f2076d21526020d3a071c2470292097a063c6ed1efd02f637c816a80fb006490c40338162346c05440318c4e3e94354401f816217c4054815101be327c485863312ea031405e89071eb60092004c163003e00bc3a08031007e00cc00481f71dea09d403a81410142028a019c031007e0bfc0a04009803e026c0048049006200fc03e816701c61d0401780b1006601a40ff8ef50d961b1c13a804f02261bf403a8073099a098c68a848d12461f5c06382048067007c04d8009009200c401f807d02ce038c01780f5016202bc0198275009e044c03a87490e8e098c3eb82050206248c4c08d15068e2084039823d0dfa055c0764103840a02bc45081c7027900ce00f809b00120124018803f00fa059c3a0802f01ea00cc08186f90d8a22ac3eb8da704be025c03d810509ce070464080d70432091c0d841059d564cac07f81de820700bc3a086f90d8a127c3db80e3016202bc3fd826311561f5c10285bf1206241c43d8f83029607b414b813b02d603fc0ef80a9087e08d2071c02f01621d04325865d0c9a01d410290d3102e04643eb407d806200fc004804901621d0403e864b0cba231403a407d803e00c4017874100fa1be4362849f007e0c0400480f5009216fc48187d7003e00bc018803f0e8201f477a81f70df24b2436283b50012012404d80b10fe2080c03a86890ea6040c071806a81eb0124058818f0be203d4039410390f618a409d812b008e22ac0b7841481c7193424f80af0982131c04f80730be216fc4818bd9120e21ec4918dd1051618a4354887d0309020618087f1082e) (q (ReplayFast.packedGroup 6 0x409d8163009642c407b81670162004c004809b0226011403985f1198625444a78957120e24fc49487270e521484132826102520a1c069848d09da2d4c2f6849f0d0a170c041802280970184024803f007a030c00580b306e600e4013804f02c602c40c780130012026c022805100e61bcc2d48cc30086254443a88ed021a13fc0738382808b04ec0138f6b09ce1bf499d8cf10b2e011404c403980c200e401e802f007e009c027800b016604ec0b180b10026026c089835d03d500e60308039009200fc017800b01660dcc0b1813b03ce009c0d4804f0162004c089800901360d746768c5900e624bc49c8d8d127a22cc342910b0e520c5c0bc88208073018401f800b016600bc01381a9192e0024013801280531bb40968072802b2294480400b80520054000813b022a002a014c001003b0bdc09d8705023a007200ac061005e000402780b1002a04ec0b180a1022a047408981db0012064402d8072804f209c000401d871e06cc0268c8a802b004c0308163002a002c0a0401580c200bc009822502c6026c08980090162013c000814101f60e3c08e81b3005a03a40398191009a016c67181db12a2253c1288933127e0bcc17686b50e4e0a0424f852116a6034c08c401380c202c400087fb0fda015c00986b10276020400a80271e3a00740ba87b10da223541b84027802604ec03080570162005402487710fda058c01e8029034613b41088027240612f413380688053018401f804f0d121934046837d00e62f644918ed4802b01840b180810ee21fb40278001039a019c0318d35212600f4100927f0d12034c03284230a4234e469f81210c9601cc13b8ed48027015c030803f0276012c0308049016600bc0f381a90fda02c40008015072203dc8588f1d00e605f401480390be2024c76d864b0c9a24dc5f381af0b863abc05b811f00250056030804903ce1c740b180b1009e02bc01e818f192e030c1b986a5169a345c77087570eb2005445788a9116222cc32f826f03aa059c5c08d6f17a62f9c49488e311ea1ae425484db0a5a0244347868d0d3a3d8412c40918122208411e85a10b0502463dd8cf502b5012e09d80570fda018401f8001039a012c3eb876509da028c01480910db61a141a485ec814713b430381a103e616d471a4091816600f41b9802f03ce06a4058804f00e600a406485a900861b6c105823b1122225c6118c2b12521ae418d81890d4d015e02b813a806b0e1c17f80330069018e116800100c63da44e284cb040e37b2046c7710fda1bf47c890a325421ec426384bd12da094c39e40818fda3652036c8d501d9019e3b8878501a6424a031c7710fda02340004057822a0002019c03311aa0ada01ac38705fe00cc46a80ad242a0bea019ca0b2256018c12540318002114c20840158002114c46c83071c12104413c806d0fda05340a380150ef201ac39b859700ad009e1088b528037157c1294019807a00d405940018002028c00d80270276006403080a9009200c40178f8b1ca625b41214031807e058c05886890c9a00ca013c01b014600c409d9093004e1dac3f680d302c2084493f87cd254100c600d80a3000201840548049005e04ec00c803f00ce009c0b383e900623efc039406781be394c05940319ca6344c05940198032006a013c76b0fda01e401382270115009e10683070fda106c1ef83e308be09cc00a806b042e08bc09b401b8002009c03080f500c202c40008049006219340b186890152028c013877b0276020401f8a57007a3e2c37c8d6503b6127c2df8bd912461a9c2cd81b30166037c033801a8103058c02480b10c9a1a2404d80af0ef63e2c37c8d650102127c0b385bf087e240c5e988bb10f620840a581c70f461e8412740318146009c018813a8107196c7ca4031850e02f4069821901fe2ffa013c00100c202c40b18049004e063c2f880731e3a0502013c0610162000402480270c9a058c344802f015204ec018803f0067295c08d803c806302c40b186890146000417f8031007a06cc88580ca806302c4024864d015206d40a9803311b600c405b8923093e062c29088a116a61c0c273862919e204ac13440278002018402480a302160814030802f01460004004804902c602a40a08083007e024443988cd004e3c740d9827d00e602cc64a8166804f00fc05880a9007a009c7c48267016a059a048c02f0092308c5ec8c2b012200f40618c910b86033e059811d0315024667381b300e602940594083840a360a034c0510bc9015e3f68227027d00763b887ed0e721cdc4b6919d1ec900663f6808280270544069400b8dfe4d3464782d101210006000809500c2058c058800b0002004c051805702ce006434487710fda058c01f80a90f4e3e2c37c81250e6e076c2c280668033015c00e401380c2015c0b38163001600fc0548001003a004c1ab813b06da49dc059401381621a2421f803f07d201cc009801913c63e2c37c81db115616cc033c43f07d20c5c8a688a905aa2f4c0dd87d28033002402781131042260c4c288ad1ade0c5c6aa8ce2802702c4344843f07d21e1c3bd8b7d009e044c41089831302261c4c488ad110624a44248319002602dc7e18018803b000400e80a280af028c00086f90ef6015c3f8817e803b1be43bd8d651f16278c102822d102e4ad4154801d02e205dc11887a70492) (ReplayFast.packedGroup 6 0x13c22989df00ca0052007c05d0031003602786f9004a278c035805d010201a4028803f0fae007c0fd80470106050c03c400380a2013c034806300fe114c622800d14160f6c001807c800f013c00381c9001d00560278015141601fa032cdef00c9000e0b5800281070274001405980b2000a040c2b1000501fe16e800280f701fc0014079882a000a03bd31d000501d6908800280e3464c001406f9d7a000a036d151000501a615f800280cf39b40014065978e000a031c3870005017e20f800280bb036c001405b81aa000a02bc2ff0005015619a800280a30c04001404f8816000a011c7050045012e00182ff00d9010610a8de4807f000c1cd81268077139c10c80f8806f000c04286f912e20412018c003070e0bfc45581af01d900b600189e322a21be4012806b01b60ac44c882370bb2175426191b9028a1a4445585e1020900ae00187a703fa00ac4d68d1114a6084438282c7173100ae00181fd1b0500a6001838705fe01b40fe8148804b4b24001402380de000a010c0030e060bfc1c3826b1dda075c01b84e10076077a00fc0031156041200dc00305fe01c200cc0030f16354a00bcd830005003e00782790271000e01a80030276005c03080a9015600fa00bc061000604ec01381bd007e0dcc01e835700321be400b8167060e03cc8aa826b0f5a03bc27585fa802f018401f8019002e002404d8163016202bc0189129005225bc328868910f6071c8d6881b0525005e09d8027002d006603080030276009c0de803f06e600f405d8018801b117c006400380c2000c009c0210151000e03080b102c6007c344813b002602f40c1803f006211ac04280b3004a0124011810b0006006c8588009151e00f2001c0310ca200fc05781670202000c02f90731f9a25d449181e305ea241c04140258276004c05e80ff010e23546ea8061010a02cc0588163003e1a2437c803f0062025405d80171d6600f4064809b0012130c6fa91671caa034c04f81a312ea248c2918527030e03b402588ad149e00945c381a6803f04ec00980bd01fe021c03080b102c600fc01882190bda179c27384ed0bde01cc0698029015200ac024865d00ee327c0598975003e241c332402b80623b243eb803d03fa080c0048f4902cd00a609d80bd01fe08642f684ed01a6139c2f380851b7e00a4028401b8df21e9c12187690fea057c39b896d264e1b345af801a80531be405e81af012e03fc10c80d31baa179c75982470b9a1a4200bc24312da3be200ac4531a61004e01c803500c200bc00c8013003a00a4059401380c202c401f802f006202bc00c80130012026c5b080150276066c868855512722e04203889912ee433c10488a7025a01cc3db846b00c2009c85880b3002e00f200ac061007e00bc018816707ea0102009c061003200bc058803f00620054009802b1bea25d4499819b0d6d00ae05880310ca21e9c7df802f0e8200b40e4802b000e02cc0f38133001f1fd44ef805d0dbe387c688917901ca003a00ac061005e3efc01f803102ce0fd400a80418336155200ac061006200fc0b38003112201cc00c802f0f6e11ac0588761005a02cc0f380bb007a010400a402d85ee1c1401640018002035a025c00101c50116000825e8043000401040058002001201cc00100f500c60008074802707f401c801301ca08540184041800201d401f816707ea02bc0208043100206342aa8975017207a449981f880871d84068404187ea198c05f8cae80731fd401c8013226a337c1ef8273061a01ac108823700a900e610182390eda022a018c217035900560218014805b1d0402082d6804f03840134019800201840248075005e00c402780b1145601cc01f802d0152444442e8018805b0004030802f00ea00c40278049016228ac039802d0352047409d402d82760004030802f007e0124018804f005a25d449980750eaa00bc67680cf0d6900b6000816300ea1d54866813b000201d43aa91fd1002059c1f3820308a60c1c01690bb07ba24bc04d825d127a4202016c00100ea00b485d80b30c06026a01ac001011100c6018800100c202a40588075007e012432e8c9f12ea241c01a8073031617c42df4035800202a4058807500924444097803c806301840248031031600bc09d8001016201cc2f880750cba00fc01380b303ce1bb45f1403180c2012401f813b000201d4058865d005e3efc0f88975120e22b408d82ac804f002c026821b0372116c0534023880e199c0628cae8027051c5ba807880170bdc3828c8c8003002c03080af0166009c02780130276058c17f8001050e02c434487d72126442c004809b022601140b380731986253c4a688a1127e04f40818bd31f061c9c130864f01b900060098001004e04ec05081db05fe01840b1804f001600bc0d480230fae02c4849820501820024089803900b610dc039810702da1b44066402380c2009c009813b05fe002c00080a1141600c40b381630542108401180390fda00d201cc027001606a4030802f0026000409d80a103b6058c004811318b22082011c0610546004e0308027009e002c05980af000200fc01c86b1004616ec09d81630176025401e80c900e602c4009910b06e61bcc2d480430012026c08981670f7e08744a8894f115a24fc65c83f10e4e045c2a580f0804701840248039007e009c027800b0166))) (q (q (ReplayFast.packedGroup 3 0x79404d80290e82055a006c00500c20004001818b00e602c40318057005e01242de80b30dda079404d802903fa2dd4019805b00be0152001c06300ae1c0c135801b0002009c025803b21f2085403b9176800300e400180950df2003c4f1806d010201640168085004a01ac45581fb003e00dc75880eb00021da40068044800704ec0088039004e00540018202802300e409d801100c6015c033804b010e1eb4277801719e601c478f807b003201145ba81810a7212fc39d8a0b00dd006610a8041047e172c0d84011800a0184058816702c6006401e801d0152008c047801103ea3d240158008803302ec01c401580ea) (ReplayFast.packedGroup 2 0x2cc0b187a7005e1d7c3b0874b0e82018c23580490006195c3db804b000e02c42b9816703961a242f8890312122f64483805305162f4c43d88b71246010c11e88f51292208431386a9110a1e9429581b70926031a001c03902760184002802f00020124058865d000601cc0c585f1001a013400580b30dda)) (q (ReplayFast.packedGroup 1 0x12400186570ffe25d4005800900e5002e0308933000e00bc0008049014a008c059400980c6075c025400780c200140e18001001200840c580731ca6) (ReplayFast.packedGroup 0 0x350072000437c80310275000609d80610026001403080070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458864 : (runProg 6 (evenMask 217) (s2458864,get4 s2458864 0) p2458864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h58 h59 h105 h107 h112 h113 h115 h122 h127 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458864 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z892,(R Z3963 u112 112),Z892,Z892⟩,Z1496,Z2242⟩,⟨⟨(R u71 Z309 71),Z3446,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1054 u69 69),Z4035,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u128 Z1622 128),(R Z2379 u112 112)⟩,⟨⟨Z521,Z3696,Z521,Z521⟩,⟨(R u121 Z1249 121),Z4111,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1825,(R u115 Z2678 115)⟩,⟨⟨Z682,Z3882,Z682,Z682⟩,Z1398,(R u7 Z1978 7),Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3235 u61 61) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u115 Z942 115),Z3981,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1520,Z2280⟩,⟨⟨(R u1 Z370 1),Z3531,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z4054,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1695,Z2444⟩,⟨⟨Z575,Z3758,Z575,Z575⟩,⟨Z1297,(R Z4139 u127 127),Z1297,Z1297⟩,Z1852,Z2704⟩,⟨⟨(R u71 Z729 71),Z3908,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1415,Z2019,Z2820⟩⟩,⟨⟨⟨Z141,Z3331,Z141,Z141⟩,⟨Z978,(R Z3999 u112 112),Z978,Z978⟩,Z1539,(R Z2323 u105 105)⟩,⟨⟨Z434,Z3595,Z434,Z434⟩,⟨(R u71 Z1142 71),Z4073,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,Z2583⟩,⟨⟨Z610,Z3805,Z610,Z610⟩,⟨Z1353,Z4162,Z1353,Z1353⟩,(R Z1901 u69 69),Z2753⟩,⟨⟨(R Z787 u112 112),Z3926,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1452 u61 61),(R (R Z2140 u41 41) u58 58),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3386,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1013,Z4017,Z1013,Z1013⟩,(R Z1582 u127 127),Z2343⟩,⟨⟨Z471,Z3641,Z471,Z471⟩,⟨Z1178,Z4091,Z1178,Z1178⟩,(R u115 Z1775 115),Z2647⟩,⟨⟨(R u6 Z647 6),Z3860,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1380,(R u70 Z1940 70),Z2771⟩,⟨⟨Z854,Z3945,Z854,Z854⟩,Z1478,(R u107 Z2205 107),(R (R Z3078 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3184 u58 58) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,Z3969,Z897,Z897⟩,Z1506,(R u107 Z2252 107)⟩,⟨⟨(R u71 Z313 71),Z3495,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),(R Z4040 u112 112),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u128 Z1629 128),Z2385⟩,⟨⟨Z549,Z3712,Z549,Z549⟩,⟨(R u121 Z1257 121),Z4116,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1830,(R u115 Z2682 115)⟩,⟨⟨(R u7 Z695 7),Z3886,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1403,(R u71 Z1993 71),Z2800⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 Z3308 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z958,Z3985,Z958,Z958⟩,Z1526,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u65 Z396 65),Z3563,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z4059,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1701,(R Z2458 u64 64)⟩,⟨⟨Z579,Z3762,Z579,Z579⟩,⟨Z1309,(R Z4144 u112 112),Z1309,Z1309⟩,(R Z1874 u5 5),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z739,Z3912,Z739,Z739⟩,Z1419,Z2028,Z2835⟩⟩,⟨⟨⟨Z187,Z3339,Z187,Z187⟩,⟨Z987,Z4005,Z987,Z987⟩,Z1544,(R Z2328 u105 105)⟩,⟨⟨Z446,Z3613,Z446,Z446⟩,⟨(R u71 Z1150 71),Z4077,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1733,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z618,Z3818,Z618,Z618⟩,⟨Z1362,(R Z4166 u127 127),Z1362,Z1362⟩,(R u6 Z1909 6),Z2757⟩,⟨⟨Z792,Z3932,Z792,Z792⟩,Z1458,Z2154,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3417,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z4021,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1586 u127 127),Z2351⟩,⟨⟨(R Z498 u43 43),Z3652,(R Z498 u43 43),(R Z498 u43 43)⟩,⟨Z1187,Z4097,Z1187,Z1187⟩,(R u107 Z1783 107),Z2661⟩,⟨⟨(R u6 Z653 6),Z3864,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1384,(R u70 Z1947 70),Z2780⟩,⟨⟨Z863,Z3949,Z863,Z863⟩,Z1482,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3198 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,Z3973,Z925,Z925⟩,Z1511,(R u107 Z2259 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3509,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),Z4045,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1647 1),Z2398⟩,⟨⟨Z553,Z3733,Z553,Z553⟩,⟨Z1263,Z4121,Z1263,Z1263⟩,Z1836,Z2687⟩,⟨⟨(R u7 Z706 7),Z3900,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1407,(R u71 Z2000 71),Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 (R (R Z3314 u112 112) u127 127) 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,Z3989,Z964,Z964⟩,Z1531,Z2304⟩,⟨⟨(R u65 Z408 65),Z3569,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1110,Z4063,Z1110,Z1110⟩,Z1710,Z2541⟩,⟨⟨Z587,Z3776,Z587,Z587⟩,⟨(R Z1319 u122 122),Z4149,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1883,Z2729⟩,⟨⟨Z752,Z3916,Z752,Z752⟩,Z1426,Z2049,(R u115 Z2844 115)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3373,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z4009,Z998,Z998⟩,Z1555,Z2332⟩,⟨⟨Z454,Z3617,Z454,Z454⟩,⟨(R u71 Z1156 71),(R Z4082 u112 112),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1743,(R u115 Z2627 115)⟩,⟨⟨(R Z627 u69 69),Z3828,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1372 u123 123),(R u6 Z1920 6),Z2761⟩,⟨⟨(R u65 Z824 65),Z3936,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1466,(R (R Z2164 u105 105) u122 122),(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3432,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1037,Z4027,Z1037,Z1037⟩,(R Z1609 u64 64),Z2362⟩,⟨⟨(R u107 Z504 107),Z3658,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1198,(R Z4101 u127 127),Z1198,Z1198⟩,Z1799,Z2665⟩,⟨⟨(R u70 Z667 70),Z3874,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1388,Z1952,Z2784⟩,⟨⟨Z875,Z3953,Z875,Z875⟩,Z1486,Z2234,(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u59 Z3228 59),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u115 Z931 115),(R Z3977 u127 127),(R u115 Z931 115),(R u115 Z931 115)⟩,Z1516,Z2269⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3515,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1079,Z4049,Z1079,Z1079⟩,(R u65 Z1673 65),(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z565,Z3746,Z565,Z565⟩,⟨(R (R Z1292 u25 25) u58 58),Z4135,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1848,Z2693⟩,⟨⟨(R u71 Z721 71),Z3904,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1411,Z2005,Z2809⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3319,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,Z3993,Z974,Z974⟩,Z1535,Z2311⟩,⟨⟨Z424,Z3585,Z424,Z424⟩,⟨(R u7 Z1120 7),Z4068,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1720,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3783,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u59 Z1332 59),Z4158,(R u59 Z1332 59),(R u59 Z1332 59)⟩,Z1890,(R Z2748 u113 113)⟩,⟨⟨Z763,Z3922,Z763,Z763⟩,Z1436,(R Z2063 u112 112),Z2860⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3380,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1002,(R Z4013 u127 127),Z1002,Z1002⟩,Z1565,Z2336⟩,⟨⟨Z463,Z3625,Z463,Z463⟩,⟨Z1170,Z4087,Z1170,Z1170⟩,Z1747,(R (R u115 (R Z2642 u113 113) 115) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3832,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1376,(R u6 Z1925 6),Z2766⟩,⟨⟨(R Z840 u113 113),Z3941,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1471,(R (R Z2168 u105 105) u122 122),(R u59 (R u57 Z3000 57) 59)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3437,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,(R Z4031 u127 127),Z1045,Z1045⟩,(R Z1613 u64 64),Z2374⟩,⟨⟨Z512,Z3668,Z512,Z512⟩,⟨Z1210,Z4106,Z1210,Z1210⟩,Z1821,(R u115 Z2674 115)⟩,⟨⟨(R u70 Z674 70),Z3878,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1392,(R u7 Z1971 7),Z2788⟩,⟨⟨Z882,Z3957,Z882,Z882⟩,Z1491,Z2238,(R Z3155 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,(R Z3964 u112 112),Z894,Z894⟩,Z1497,Z2243⟩,⟨⟨(R u71 Z310 71),Z3456,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),Z4036,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u128 Z1623 128),(R Z2381 u112 112)⟩,⟨⟨Z527,Z3707,Z527,Z527⟩,⟨(R u121 Z1251 121),(R Z4112 u127 127),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1826,(R u115 Z2679 115)⟩,⟨⟨Z686,Z3883,Z686,Z686⟩,Z1399,Z1979,Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 Z3301 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z945,Z3982,Z945,Z945⟩,Z1522,Z2285⟩,⟨⟨(R u1 Z373 1),Z3545,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),(R Z4055 u112 112),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1696,Z2448⟩,⟨⟨Z576,Z3759,Z576,Z576⟩,⟨Z1300,(R Z4140 u112 112),Z1300,Z1300⟩,Z1860,Z2710⟩,⟨⟨(R u71 Z730 71),Z3909,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1416,Z2022,Z2821⟩⟩,⟨⟨⟨Z161,Z3333,Z161,Z161⟩,⟨Z979,(R Z4000 u112 112),Z979,Z979⟩,Z1540,(R Z2324 u105 105)⟩,⟨⟨Z437,Z3596,Z437,Z437⟩,⟨(R u71 Z1144 71),Z4074,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1727,Z2586⟩,⟨⟨Z612,Z3806,Z612,Z612⟩,⟨Z1354,Z4163,Z1354,Z1354⟩,(R Z1902 u69 69),Z2754⟩,⟨⟨(R Z789 u112 112),Z3929,(R Z789 u112 112),(R Z789 u112 112)⟩,(R (R Z1453 u25 25) u61 61),(R (R Z2141 u41 41) u58 58),Z2882⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3388,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1019,Z4018,Z1019,Z1019⟩,(R Z1583 u127 127),Z2345⟩,⟨⟨Z472,Z3644,Z472,Z472⟩,⟨Z1181,Z4093,Z1181,Z1181⟩,(R u107 Z1777 107),Z2658⟩,⟨⟨(R u6 Z648 6),Z3861,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1381,(R u70 Z1941 70),Z2776⟩,⟨⟨Z856,Z3946,Z856,Z856⟩,Z1479,(R u107 Z2214 107),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3186 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3970,Z898,Z898⟩,Z1508,(R u107 Z2253 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3498,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z4041,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,Z2386⟩,⟨⟨Z550,Z3713,Z550,Z550⟩,⟨(R u121 Z1258 121),Z4118,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1833,(R u115 Z2683 115)⟩,⟨⟨(R u7 Z697 7),Z3895,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1404,(R u71 Z1994 71),Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 (R (R Z3311 u112 112) u127 127) 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z960,Z3986,Z960,Z960⟩,Z1528,(R Z2300 u61 61)⟩,⟨⟨(R u65 Z399 65),Z3564,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4060,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1704,(R Z2459 u64 64)⟩,⟨⟨Z580,Z3763,Z580,Z580⟩,⟨Z1312,(R Z4145 u112 112),Z1312,Z1312⟩,(R Z1875 u5 5),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z746,Z3913,Z746,Z746⟩,Z1420,Z2033,Z2836⟩⟩,⟨⟨⟨Z188,Z3341,Z188,Z188⟩,⟨Z990,Z4006,Z990,Z990⟩,Z1547,Z2329⟩,⟨⟨Z450,Z3614,Z450,Z450⟩,⟨(R u71 Z1152 71),Z4078,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1736,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z619,Z3823,Z619,Z619⟩,⟨Z1365,(R Z4167 u127 127),Z1365,Z1365⟩,(R u6 Z1912 6),Z2758⟩,⟨⟨(R u1 Z795 1),Z3933,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1459,Z2156,(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3422,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1032,Z4023,Z1032,Z1032⟩,Z1587,Z2354⟩,⟨⟨(R Z500 u43 43),Z3653,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨Z1191,Z4098,Z1191,Z1191⟩,(R u115 Z1784 115),Z2662⟩,⟨⟨Z656,Z3866,Z656,Z656⟩,Z1385,(R u70 Z1949 70),Z2781⟩,⟨⟨Z868,Z3950,Z868,Z868⟩,Z1483,(R (R u107 Z2221 107) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3199 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z3974,Z926,Z926⟩,Z1512,Z2263⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3510,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z4046,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),(R Z2408 u43 43)⟩,⟨⟨Z556,Z3735,Z556,Z556⟩,⟨Z1269,(R Z4122 u127 127),Z1269,Z1269⟩,Z1839,Z2688⟩,⟨⟨(R u71 Z714 71),Z3901,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1408,(R u71 Z2002 71),Z2805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 (R (R Z3315 u112 112) u127 127) 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z968,Z3990,Z968,Z968⟩,Z1532,Z2305⟩,⟨⟨(R u65 Z411 65),Z3570,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1113 7),Z4064,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1715,Z2560⟩,⟨⟨Z590,Z3778,Z590,Z590⟩,⟨(R Z1320 u122 122),Z4150,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1884,Z2730⟩,⟨⟨Z755,Z3917,Z755,Z755⟩,Z1427,(R Z2059 u112 112),(R u115 Z2845 115)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3375,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z999,Z4010,Z999,Z999⟩,Z1561,Z2333⟩,⟨⟨Z457,Z3618,Z457,Z457⟩,⟨Z1158,Z4083,Z1158,Z1158⟩,Z1744,(R u115 Z2630 115)⟩,⟨⟨(R Z628 u69 69),Z3829,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1373 u123 123),(R u6 Z1921 6),Z2762⟩,⟨⟨(R u65 Z826 65),(R Z3937 u127 127),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1468,(R Z2165 u105 105),Z2908⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3433,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z4028,Z1039,Z1039⟩,(R Z1610 u64 64),Z2363⟩,⟨⟨Z506,Z3660,Z506,Z506⟩,⟨Z1200,Z4102,Z1200,Z1200⟩,Z1812,Z2666⟩,⟨⟨(R u70 Z668 70),Z3875,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,Z1958,Z2785⟩,⟨⟨Z876,Z3954,Z876,Z876⟩,Z1487,Z2235,(R u121 Z3148 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u59 Z3229 59),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u115 Z933 115),(R Z3978 u127 127),(R u115 Z933 115),(R u115 Z933 115)⟩,Z1517,(R Z2275 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3517,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4050,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1679 65),Z2436⟩,⟨⟨Z567,Z3749,Z567,Z567⟩,⟨(R (R Z1293 u25 25) u58 58),Z4136,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1849,Z2699⟩,⟨⟨(R u71 Z723 71),Z3905,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1412,Z2011,Z2810⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3320,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z975,Z3994,Z975,Z975⟩,Z1536,Z2312⟩,⟨⟨Z428,Z3589,Z428,Z428⟩,⟨(R u7 Z1124 7),(R Z4069 u112 112),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1721,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R Z602 u5 5),Z3793,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1339,Z4159,Z1339,Z1339⟩,Z1892,(R Z2749 u113 113)⟩,⟨⟨Z768,(R Z3923 u112 112),Z768,Z768⟩,Z1442,Z2117,Z2862⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3382,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1003,(R Z4014 u127 127),Z1003,Z1003⟩,Z1566,Z2340⟩,⟨⟨Z466,Z3629,Z466,Z466⟩,⟨Z1172,Z4088,Z1172,Z1172⟩,(R (R Z1770 u43 43) u51 51),(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩,⟨⟨(R u6 Z641 6),Z3854,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1377,Z1926,Z2767⟩,⟨⟨Z845,Z3942,Z845,Z845⟩,Z1475,(R Z2169 u122 122),(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3439,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1048,Z4032,Z1048,Z1048⟩,Z1614,(R Z2376 u112 112)⟩,⟨⟨(R u107 Z513 107),Z3670,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1212,Z4108,Z1212,Z1212⟩,Z1822,(R u115 Z2675 115)⟩,⟨⟨(R u70 Z676 70),Z3879,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1393,(R u7 Z1973 7),Z2790⟩,⟨⟨Z884,Z3958,Z884,Z884⟩,Z1492,Z2239,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3182 u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,Z3965,Z895,Z895⟩,Z1499,(R Z2247 u43 43)⟩,⟨⟨(R u71 Z311 71),Z3470,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4037,Z1057,Z1057⟩,(R u128 Z1626 128),Z2382⟩,⟨⟨Z533,Z3708,Z533,Z533⟩,⟨(R u121 Z1252 121),Z4114,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1827,(R u115 Z2680 115)⟩,⟨⟨(R u7 Z688 7),Z3884,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1400,(R u71 Z1988 71),Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z3303 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z3983,Z951,Z951⟩,Z1523,Z2291⟩,⟨⟨(R u1 Z379 1),Z3546,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),Z4056,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1698,Z2450⟩,⟨⟨Z577,Z3760,Z577,Z577⟩,⟨Z1301,(R Z4142 u112 112),Z1301,Z1301⟩,Z1866,Z2716⟩,⟨⟨(R u71 Z732 71),Z3910,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1417,Z2023,(R Z2829 u51 51)⟩⟩,⟨⟨⟨Z162,Z3335,Z162,Z162⟩,⟨Z984,Z4001,Z984,Z984⟩,Z1541,(R Z2325 u105 105)⟩,⟨⟨Z440,Z3602,Z440,Z440⟩,⟨(R u71 Z1146 71),Z4075,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1730,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z613,Z3816,Z613,Z613⟩,⟨Z1356,(R Z4164 u127 127),Z1356,Z1356⟩,(R Z1904 u69 69),Z2755⟩,⟨⟨(R Z790 u112 112),Z3930,(R Z790 u112 112),(R Z790 u112 112)⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2142 u41 41) u58 58),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3403,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z4019,Z1022,Z1022⟩,(R Z1584 u127 127),Z2346⟩,⟨⟨Z473,Z3645,Z473,Z473⟩,⟨Z1184,(R Z4094 u112 112),Z1184,Z1184⟩,(R u115 Z1778 115),Z2659⟩,⟨⟨(R u6 Z650 6),Z3862,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1382,(R u70 Z1944 70),Z2778⟩,⟨⟨Z858,Z3947,Z858,Z858⟩,Z1480,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3187 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z923 u51 51),Z3971,(R Z923 u51 51),(R Z923 u51 51)⟩,Z1509,(R u107 Z2257 107)⟩,⟨⟨Z315,Z3500,Z315,Z315⟩,⟨(R u6 Z1069 6),Z4043,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1640,Z2390⟩,⟨⟨Z551,Z3715,Z551,Z551⟩,⟨(R u121 Z1260 121),Z4119,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1834,Z2684⟩,⟨⟨(R u7 Z700 7),Z3896,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1405,(R u71 Z1997 71),Z2802⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 (R Z3312 u127 127) 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z962,Z3987,Z962,Z962⟩,Z1529,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u65 Z402 65),Z3566,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1103 70),Z4061,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1705,(R Z2460 u64 64)⟩,⟨⟨Z584,Z3764,Z584,Z584⟩,⟨(R Z1317 u122 122),(R (R Z4146 u112 112) u127 127),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1877 u5 5),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z749,Z3914,Z749,Z749⟩,Z1421,Z2038,(R u115 Z2838 115)⟩⟩,⟨⟨⟨Z189,Z3352,Z189,Z189⟩,⟨Z992,Z4007,Z992,Z992⟩,Z1549,Z2330⟩,⟨⟨Z451,Z3615,Z451,Z451⟩,⟨(R u71 Z1153 71),Z4079,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1741,(R Z2593 u122 122)⟩,⟨⟨Z622,Z3826,Z622,Z622⟩,(R Z1370 u123 123),(R u6 Z1915 6),Z2759⟩,⟨⟨(R u1 Z798 1),Z3934,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1460,Z2158,(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3424,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1034,(R Z4024 u112 112),Z1034,Z1034⟩,Z1589,Z2360⟩,⟨⟨Z501,Z3654,Z501,Z501⟩,⟨Z1194,Z4099,Z1194,Z1194⟩,(R u115 (R u107 Z1786 107) 115),Z2663⟩,⟨⟨(R u70 Z661 70),Z3868,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1386,(R u70 Z1950 70),Z2782⟩,⟨⟨Z872,Z3951,Z872,Z872⟩,Z1484,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3200 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u115 Z928 115),Z3975,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1513,Z2264⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3512,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),(R Z4047 u127 127),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1661 u41 41) u49 49),(R u107 Z2419 107)⟩,⟨⟨Z561,Z3737,Z561,Z561⟩,⟨Z1286,(R Z4132 u112 112),Z1286,Z1286⟩,Z1846,Z2690⟩,⟨⟨(R u71 Z717 71),Z3902,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1409,(R u71 Z2003 71),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3317,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z3991,Z972,Z972⟩,Z1533,Z2306⟩,⟨⟨(R Z417 u105 105),Z3575,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1116 7),Z4065,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1716,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z596,Z3780,Z596,Z596⟩,⟨(R Z1321 u122 122),Z4151,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1886,Z2735⟩,⟨⟨Z758,Z3918,Z758,Z758⟩,Z1428,(R Z2061 u112 112),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,Z4011,Z1000,Z1000⟩,Z1562,Z2334⟩,⟨⟨Z459,Z3619,Z459,Z459⟩,⟨Z1163,Z4085,Z1163,Z1163⟩,Z1745,(R u115 Z2639 115)⟩,⟨⟨(R Z630 u69 69),Z3830,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1374 u123 123),(R u6 Z1923 6),Z2764⟩,⟨⟨(R u65 Z830 65),(R Z3938 u127 127),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1469,(R (R Z2166 u105 105) u122 122),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3434,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1041,Z4029,Z1041,Z1041⟩,(R Z1611 u64 64),Z2365⟩,⟨⟨(R u107 Z507 107),Z3661,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1202,Z4104,Z1202,Z1202⟩,Z1818,Z2667⟩,⟨⟨(R u70 Z670 70),Z3876,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,(R u7 Z1962 7),Z2786⟩,⟨⟨Z878,Z3955,Z878,Z878⟩,Z1488,Z2236,(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u59 Z3230 59),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u115 Z937 115),Z3979,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1518,Z2276⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3519,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4051,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1687 u105 105) u113 113),Z2437⟩,⟨⟨Z569,Z3754,Z569,Z569⟩,⟨(R (R Z1294 u25 25) u58 58),Z4137,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1850,Z2700⟩,⟨⟨(R u71 Z726 71),Z3906,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1413,Z2013,Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3321,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z3997,Z976,Z976⟩,Z1537,Z2317⟩,⟨⟨Z431,Z3591,Z431,Z431⟩,⟨(R u7 Z1127 7),Z4070,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1722,(R Z2567 u58 58)⟩,⟨⟨Z607,Z3801,Z607,Z607⟩,⟨(R Z1343 u25 25),Z4160,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1895,(R Z2751 u113 113)⟩,⟨⟨Z771,(R Z3924 u112 112),Z771,Z771⟩,(R (R Z1450 u25 25) u61 61),Z2135,Z2863⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3384,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z4015,Z1004,Z1004⟩,Z1571,Z2341⟩,⟨⟨Z468,Z3632,Z468,Z468⟩,⟨Z1174,(R Z4089 u127 127),Z1174,Z1174⟩,(R (R Z1772 u43 43) u51 51),(R (R u115 Z2645 115) u123 123)⟩,⟨⟨(R u6 Z642 6),Z3858,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1378,(R u70 Z1935 70),Z2768⟩,⟨⟨Z847,Z3943,Z847,Z847⟩,Z1476,(R u107 Z2201 107),(R u59 (R u57 Z3012 57) 59)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3441,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z4033,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u128 Z1617 128),(R Z2377 u112 112)⟩,⟨⟨(R u107 Z516 107),Z3677,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1213,Z4109,Z1213,Z1213⟩,Z1823,(R u115 Z2676 115)⟩,⟨⟨(R u70 Z677 70),Z3880,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1394,(R u7 Z1976 7),Z2791⟩,⟨⟨Z886,Z3961,Z886,Z886⟩,Z1493,Z2240,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3183 u58 58) u61 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z3966,Z896,Z896⟩,Z1500,(R u107 Z2251 107)⟩,⟨⟨(R u71 Z312 71),Z3472,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),Z4039,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u128 Z1628 128),Z2384⟩,⟨⟨Z548,Z3710,Z548,Z548⟩,⟨(R u121 Z1255 121),(R Z4115 u112 112),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1828,(R u115 Z2681 115)⟩,⟨⟨(R u7 Z691 7),Z3885,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1402,(R u71 Z1991 71),Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 Z3305 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z952,Z3984,Z952,Z952⟩,Z1525,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3550,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1099 70),Z4058,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1699,(R Z2456 u64 64)⟩,⟨⟨Z578,Z3761,Z578,Z578⟩,⟨Z1303,(R Z4143 u112 112),Z1303,Z1303⟩,Z1869,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z735,Z3911,Z735,Z735⟩,Z1418,Z2025,(R u115 Z2833 115)⟩⟩,⟨⟨⟨Z164,Z3337,Z164,Z164⟩,⟨Z985,Z4002,Z985,Z985⟩,Z1543,(R Z2327 u105 105)⟩,⟨⟨Z443,Z3610,Z443,Z443⟩,⟨(R u71 Z1148 71),(R Z4076 u127 127),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1731,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z616,Z3817,Z616,Z616⟩,⟨Z1360,Z4165,Z1360,Z1360⟩,Z1905,Z2756⟩,⟨⟨(R Z791 u112 112),Z3931,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1457,(R Z2143 u58 58),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3415,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4020,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1585 u127 127),Z2348⟩,⟨⟨Z474,Z3651,Z474,Z474⟩,⟨Z1186,Z4095,Z1186,Z1186⟩,(R u115 (R u107 Z1780 107) 115),Z2660⟩,⟨⟨(R u6 Z651 6),Z3863,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1383,(R u70 Z1946 70),Z2779⟩,⟨⟨Z860,Z3948,Z860,Z860⟩,Z1481,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3188 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z924 u51 51),Z3972,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1510,(R u107 Z2258 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3505,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),Z4044,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1644 1),Z2392⟩,⟨⟨Z552,Z3725,Z552,Z552⟩,⟨(R u121 Z1261 121),Z4120,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1835,Z2686⟩,⟨⟨(R u7 Z704 7),Z3898,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1406,(R u71 Z1999 71),Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 (R (R Z3313 u112 112) u127 127) 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z963,Z3988,Z963,Z963⟩,Z1530,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u65 Z405 65),Z3568,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,(R Z4062 u127 127),Z1105,Z1105⟩,Z1707,(R Z2461 u64 64)⟩,⟨⟨Z586,Z3775,Z586,Z586⟩,⟨(R Z1318 u122 122),Z4148,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1881,Z2728⟩,⟨⟨Z751,Z3915,Z751,Z751⟩,Z1422,Z2043,(R u115 Z2839 115)⟩⟩,⟨⟨⟨Z190,Z3372,Z190,Z190⟩,⟨Z995,Z4008,Z995,Z995⟩,Z1550,Z2331⟩,⟨⟨Z453,Z3616,Z453,Z453⟩,⟨(R u71 Z1155 71),Z4081,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1742,(R u115 Z2626 115)⟩,⟨⟨Z625,Z3827,Z625,Z625⟩,(R Z1371 u123 123),(R u6 Z1918 6),Z2760⟩,⟨⟨(R u65 Z821 65),Z3935,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1465,Z2161,(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3430,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,Z4025,Z1035,Z1035⟩,Z1608,Z2361⟩,⟨⟨Z503,Z3656,Z503,Z503⟩,⟨Z1196,Z4100,Z1196,Z1196⟩,(R u115 (R u107 Z1789 107) 115),Z2664⟩,⟨⟨(R u70 Z664 70),Z3873,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1387,(R u70 Z1951 70),Z2783⟩,⟨⟨Z873,Z3952,Z873,Z873⟩,Z1485,Z2223,(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3209 u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z929,Z3976,Z929,Z929⟩,Z1514,Z2265⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3514,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z4048,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),(R u107 Z2421 107)⟩,⟨⟨Z563,Z3739,Z563,Z563⟩,⟨(R (R Z1291 u25 25) u58 58),Z4133,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1847,Z2691⟩,⟨⟨(R u71 Z720 71),Z3903,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1410,(R u71 Z2004 71),Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3318,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z3992,Z973,Z973⟩,Z1534,Z2310⟩,⟨⟨Z421,Z3581,Z421,Z421⟩,⟨(R u7 Z1118 7),Z4066,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1718,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z599,Z3782,Z599,Z599⟩,⟨Z1322,(R Z4152 u127 127),Z1322,Z1322⟩,Z1889,(R Z2747 u113 113)⟩,⟨⟨Z760,Z3921,Z760,Z760⟩,Z1430,(R Z2062 u112 112),Z2859⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3378,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1001,Z4012,Z1001,Z1001⟩,Z1563,Z2335⟩,⟨⟨Z460,Z3620,Z460,Z460⟩,⟨Z1168,Z4086,Z1168,Z1168⟩,Z1746,(R (R u115 (R Z2641 u113 113) 115) u123 123)⟩,⟨⟨Z633,Z3831,Z633,Z633⟩,Z1375,(R u6 Z1924 6),Z2765⟩,⟨⟨(R u65 Z832 65),Z3940,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1470,(R (R Z2167 u105 105) u122 122),(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3436,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,Z4030,Z1043,Z1043⟩,(R Z1612 u64 64),Z2372⟩,⟨⟨(R u107 Z510 107),Z3663,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1207,(R Z4105 u112 112),Z1207,Z1207⟩,Z1820,(R Z2672 u51 51)⟩,⟨⟨(R u70 Z673 70),Z3877,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,(R u7 Z1967 7),Z2787⟩,⟨⟨Z880,Z3956,Z880,Z880⟩,Z1490,Z2237,(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3231,Z35,Z35⟩,⟨(R u115 Z939 115),Z3980,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1519,Z2278⟩,⟨⟨Z368,Z3524,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4052,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2440⟩,⟨⟨Z574,Z3756,Z574,Z574⟩,⟨(R Z1295 u58 58),Z4138,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1851,Z2703⟩,⟨⟨(R u71 Z727 71),Z3907,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1414,Z2016,Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3325,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,Z3998,Z977,Z977⟩,Z1538,Z2318⟩,⟨⟨Z433,Z3593,Z433,Z433⟩,⟨(R u71 Z1139 71),Z4072,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,Z2579⟩,⟨⟨Z609,Z3803,Z609,Z609⟩,⟨Z1351,(R Z4161 u127 127),Z1351,Z1351⟩,(R Z1900 u69 69),(R Z2752 u113 113)⟩,⟨⟨Z777,Z3925,Z777,Z777⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2138 u41 41) u58 58),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3385,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1006,Z4016,Z1006,Z1006⟩,Z1572,Z2342⟩,⟨⟨Z469,Z3635,Z469,Z469⟩,⟨Z1176,Z4090,Z1176,Z1176⟩,(R u107 Z1774 107),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨(R u6 Z644 6),Z3859,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1379,(R u70 Z1938 70),Z2770⟩,⟨⟨Z849,Z3944,Z849,Z849⟩,Z1477,(R u107 Z2203 107),Z3052⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3443,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),Z4034,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u128 Z1620 128),(R Z2378 u112 112)⟩,⟨⟨(R u107 Z519 107),Z3688,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u121 Z1246 121),Z4110,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1824,(R u115 Z2677 115)⟩,⟨⟨(R u70 Z679 70),Z3881,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1395,(R u7 Z1977 7),Z2792⟩,⟨⟨Z889,Z3962,Z889,Z889⟩,Z1494,Z2241,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458864 ok2458864)
