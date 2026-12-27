import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2429399 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3219847) (lf 286727) (lf 286727)) (node (lf 56628003266595) (lf 15705227350) (lf 56628003266595) (lf 56628003266595)) (lf 105015911309471) (lf 423388948615282714)) (node (node (lf 1695889) (lf 3162443) (lf 1695889) (lf 1695889)) (lf 15906218155) (lf 8412670172896167501956) (lf 6913040483)) (node (node (lf 118209782145171) (lf 14362402902) (lf 118209782145171) (lf 118209782145171)) (lf 33538661834773) (lf 5436448843) (lf 7047028777)) (node (node (lf 10805829783) (lf 126455112319016) (lf 10805829783) (lf 10805829783)) (lf 105565532881064) (lf 102157552558725185994768402) (lf 1080995317913796782))) (node (node (node (lf 1122437) (lf 3244303) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 16913350780) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691389089) (lf 51133398294557)) (node (node (lf 1712273) (lf 3342701) (lf 1712273) (lf 1712273)) (lf 7449468967) (lf 127007486189767) (lf 486445941139456036)) (node (node (lf 32437539397651) (lf 11275477032) (lf 32437539397651) (lf 32437539397651)) (lf 103366241058964) (lf 14832738501) (lf 16040960235)) (node (node (lf 4362346525) (lf 102266795671606) (lf 4362346525) (lf 4362346525)) (lf 33539064504349) (lf 118761551593620) (lf 132507057856689))) (node (node (node (lf 9740205152083120300038) (lf 3211553) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 128105521160359) (lf 5033746499) (lf 1135028616763637916)) (node (node (lf 1220629) (lf 12214902838) (lf 1220629) (lf 1220629)) (lf 62126769446959) (lf 3837283095438648967176) (lf 495453140528414790)) (node (node (lf 1946378261) (lf 15301640209) (lf 1946378261) (lf 1946378261)) (lf 104465954168998) (lf 16040730831) (lf 132507057873101)) (node (node (lf 11476983971) (lf 125356808634426) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 122060287959238) (lf 2072795))) (node (node (node (lf 1417373) (lf 3178813) (lf 1417373) (lf 1417373)) (lf 1053937981860438178) (lf 11953940561512800755778) (lf 122610245099727)) (node (node (lf 810733704834072708) (lf 1105944) (lf 810733704834072708) (lf 810733704834072708)) (lf 7084346957107568115856) (lf 8560262142083443769480) (lf 7047274597)) (node (node (lf 14832378013) (lf 14362001432) (lf 14832378013) (lf 14832378013)) (lf 35737953542169) (lf 114912858317001) (lf 7584211047)) (node (node (lf 125905692565667) (lf 119860189937736) (lf 125905692565667) (lf 125905692565667)) (lf 4362592315) (lf 5973385241) (lf 16980353213)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 126458467762266) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 860289795624386718) (lf 14967087323)) (node (node (lf 1433759) (lf 3178833) (lf 1433759) (lf 1433759)) (lf 12684992677) (lf 47834058006599) (lf 6913024035)) (node (node (lf 963870385950048390) (lf 15301927012) (lf 963870385950048390) (lf 963870385950048390)) (lf 270246767524986916) (lf 5436448837) (lf 132506789404873)) (node (node (lf 12819095707) (lf 100067638165556) (lf 12819095707) (lf 12819095707)) (lf 34638576115739) (lf 51132995510293) (lf 62129856946257))) (node (node (node (lf 1105927) (lf 3178773) (lf 1105927) (lf 1105927)) (lf 26940786663433) (lf 141300197695665) (lf 8389369941)) (node (node (lf 3422724115) (lf 3309935) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 127008023044291) (lf 130307766132933)) (node (node (lf 10404224882845128286226) (lf 12482723857) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307680279) (lf 1695823) (lf 1941613)) (node (node (lf 88521290514576) (lf 117659958689846) (lf 88521290514576) (lf 88521290514576)) (lf 35738221977645) (lf 52232641470535) (lf 141303419314353))) (node (node (node (lf 368657) (lf 3227941) (lf 368657) (lf 368657)) (lf 128105521225897) (lf 13356277955) (lf 778331)) (node (node (lf 46732801122323) (lf 14228168788) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446953) (lf 114912455614661) (lf 131407277777095)) (node (node (lf 4093911069) (lf 1916945) (lf 4093911069) (lf 4093911069)) (lf 104465886920854) (lf 14966972615) (lf 130307900350637)) (node (node (lf 55528088969251) (lf 138550948364346) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472885) (lf 122060220711062) (lf 1794235))) (node (node (node (lf 253969) (lf 3211583) (lf 253969) (lf 253969)) (lf 3020251173) (lf 125907571876035) (lf 122610177917086)) (node (node (lf 30238247673875) (lf 12080701492) (lf 30238247673875) (lf 30238247673875)) (lf 3691421747) (lf 120410416455883) (lf 62129454243913)) (node (node (lf 8117414157133615939732) (lf 1916952) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825639449) (lf 941365585509941392) (lf 7584210991)) (node (node (lf 125906229469349) (lf 131954818023496) (lf 125906229469349) (lf 125906229469349)) (lf 4228341815) (lf 5973286937) (lf 901214)))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 126459138850916) (lf 127004935774371) (lf 127004935774371)) (lf 292768064666533936) (lf 14698504347)) (node (node (lf 1187857) (lf 3277139) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 56630687948871) (lf 57731139264549)) (node (node (lf 31337759301653) (lf 1917063) (lf 31337759301653) (lf 31337759301653)) (lf 270246767524872212) (lf 7315497029) (lf 132506789388457)) (node (node (lf 14966841503) (lf 116560312827956) (lf 14966841503) (lf 14966841503)) (lf 279255615845777434) (lf 414377900465750036) (lf 508967238281003056))) (node (node (node (lf 581639) (lf 3211543) (lf 581639) (lf 581639)) (lf 3837174991453258285064) (lf 9445602264933595480224) (lf 68725718556749)) (node (node (lf 5570224147) (lf 3219847) (lf 5570224147) (lf 5570224147)) (lf 16040452267) (lf 8486466157489704943750) (lf 129757943210180)) (node (node (lf 120407194837147) (lf 13422362641) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913945622) (lf 7449747535) (lf 68727060930637)) (node (node (lf 3422855203) (lf 15704965174) (lf 3422855203) (lf 3422855203)) (lf 68723839311901) (lf 423386749323591750) (lf 9445818464107209818288))) (node (node (node (lf 630829) (lf 3309863) (lf 630829) (lf 630829)) (lf 8560081976655523119240) (lf 1613893) (lf 778319)) (node (node (lf 46732801187861) (lf 15436128358) (lf 46732801187861) (lf 46732801187861)) (lf 91882494649641645356941328) (lf 119310502125705) (lf 130857454854342)) (node (node (lf 6241624093) (lf 16912621692) (lf 6241624093) (lf 6241624093)) (lf 31339772813337) (lf 1712209) (lf 139104396091597)) (node (node (lf 55528894308389) (lf 119859653066816) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 5973401685) (lf 8389492828))) (node (node (node (lf 385031) (lf 3178821) (lf 385031) (lf 385031)) (lf 4094042157) (lf 117111747322053) (lf 6376103969)) (node (node (lf 47832447000599) (lf 12483354682) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 120410416439491) (lf 7584161893)) (node (node (lf 6375612447) (lf 100066832859176) (lf 6375612447) (lf 6375612447)) (lf 3825541145) (lf 6107603027) (lf 132507192090855)) (node (node (lf 8412526040113556504708) (lf 125358553464916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228309023) (lf 14564376788) (lf 7382745150)))) (node (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 15705358438) (lf 100617059360931) (lf 100617059360931)) (lf 106115691421881) (lf 6241869901)) (node (node (lf 663569) (lf 3178861) (lf 663569) (lf 663569)) (lf 3154468903) (lf 113812943986883) (lf 59930430971973)) (node (node (lf 3246879172297385738248) (lf 16912539772) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 846777897163456660) (lf 15906480331) (lf 1080992019110461608)) (node (node (lf 2214846489) (lf 126455917625396) (lf 2214846489) (lf 2214846489)) (lf 35738222026797) (lf 121510330671253) (lf 141303419363565))) (node (node (node (lf 1630343) (lf 3195163) (lf 1630343) (lf 1630343)) (lf 101716168335525) (lf 4765294659) (lf 121510733455517)) (node (node (lf 10134659219) (lf 1187973) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 44535120453641) (lf 129757741613220)) (node (node (lf 120407194820755) (lf 14362001425) (lf 120407194820755) (lf 120407194820755)) (lf 105015777091751) (lf 7449862223) (lf 13429734148748914294828)) (node (node (lf 6644129827) (lf 109963645616186) (lf 6644129827) (lf 6644129827)) (lf 95509714830349899919622172) (lf 423386199232135190) (lf 811059))) (node (node (node (lf 1679505) (lf 3309867) (lf 1679505) (lf 1679505)) (lf 1342097980676988962) (lf 55530505183301) (lf 6376087631)) (node (node (lf 99516339626131) (lf 1187847) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766697) (lf 8560262142083443769540) (lf 1071984270166769830)) (node (node (lf 12684861595) (lf 12482723864) (lf 12684861595) (lf 12684861595)) (lf 31339772715033) (lf 62127843418185) (lf 9298240007368016167116)) (node (node (lf 10773348927599370608674) (lf 131954281152576) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 9298010295745849426076) (lf 5973401673) (lf 17249050861))) (node (node (node (lf 647215) (lf 3162439) (lf 647215) (lf 647215)) (lf 7315365933) (lf 7822338331541218279556) (lf 51683221241888)) (node (node (lf 84023517438318590189256710) (lf 13422878792) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840787) (lf 981897982156300482) (lf 57731139051561)) (node (node (lf 4228112407) (lf 116559507521576) (lf 4228112407) (lf 4228112407)) (lf 106115288703145) (lf 5839151171) (lf 132507192058031)) (node (node (lf 56627600613411) (lf 138552693194836) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405471) (lf 52233044189211) (lf 17248944320))))) (node (node (node (node (node (lf 548871) (lf 3227907) (lf 548871) (lf 548871)) (node (lf 56628540137507) (lf 131955757547606) (lf 56628540137507) (lf 56628540137507)) (lf 864796144299327662) (lf 423388948615217178)) (node (node (lf 1302663) (lf 3195211) (lf 1302663) (lf 1302663)) (lf 11879686309) (lf 1630279) (lf 6778806339)) (node (node (lf 118209782210711) (lf 14630469639) (lf 118209782210711) (lf 118209782210711)) (lf 29140480991253) (lf 5167996997) (lf 132506789404901)) (node (node (lf 12819112095) (lf 15704850472) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 1744981) (lf 1080995317913600174))) (node (node (node (lf 1220741) (lf 3260687) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 138554572243056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197744825) (lf 68725718605901)) (node (node (lf 1204243) (lf 3162479) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 127008023060679) (lf 468429893160960036)) (node (node (lf 50031738724379) (lf 12080021521) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163456660) (lf 15906480325) (lf 131407546245323)) (node (node (lf 4362346521) (lf 105565330604086) (lf 4362346521) (lf 4362346521)) (lf 68723570860085) (lf 120960574849172) (lf 141303419347153))) (node (node (node (lf 756683911430455428) (lf 3277089) (lf 756683911430455428) (lf 756683911430455428)) (lf 101716705222821) (lf 5570617411) (lf 1135028616360984732)) (node (node (lf 29138736029715) (lf 12483338298) (lf 29138736029715) (lf 29138736029715)) (lf 35737416605737) (lf 3837319124235667931144) (lf 495453140528414758)) (node (node (lf 4093878299) (lf 15302008932) (lf 4093878299) (lf 4093878299)) (lf 104465954168982) (lf 13893198023) (lf 132507057873069)) (node (node (lf 93469629776035) (lf 126456320278586) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021045) (lf 122060287959190) (lf 2072763))) (node (node (node (lf 1679517) (lf 3277117) (lf 1679517) (lf 1679517)) (lf 1053944579064430763) (lf 11953940565911115702338) (lf 122610245099679)) (node (node (lf 954848892909928580) (lf 11274616839) (lf 954848892909928580) (lf 954848892909928580)) (lf 8855234388183685070992) (lf 8560262142083443753096) (lf 57731273498697)) (node (node (lf 12684861589) (lf 14630469656) (lf 12684861589) (lf 12684861589)) (lf 4362543157) (lf 132505178595533) (lf 62129856897103)) (node (node (lf 125906229436579) (lf 125357748158536) (lf 125906229436579) (lf 125906229436579)) (lf 4362592311) (lf 5973385289) (lf 139104127525053)))) (node (node (node (node (lf 1161964990027153414) (lf 3178761) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 88859811120685952352403462) (lf 15705260122) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1581121) (lf 14832853195)) (node (node (lf 1695903) (lf 3211601) (lf 1695903) (lf 1695903)) (lf 15906218149) (lf 56630151028807) (lf 13060754226330580041762)) (node (node (lf 963870386419851398) (lf 15435874311) (lf 963870386419851398) (lf 963870386419851398)) (lf 270246767524986900) (lf 6241787981) (lf 132506789404841)) (node (node (lf 14966579355) (lf 102266661453876) (lf 14966579355) (lf 14966579355)) (lf 279256166205636650) (lf 414379549934633028) (lf 62129856946225))) (node (node (node (lf 73735) (lf 3195157) (lf 73735) (lf 73735)) (lf 26940786647049) (lf 7121298999747529801888) (lf 6241820701)) (node (node (lf 5570207763) (lf 3342703) (lf 5570207763) (lf 5570207763)) (lf 16040468655) (lf 127008023109831) (lf 130307766132901)) (node (node (lf 10404368998033204142098) (lf 12483436602) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 5436465227) (lf 68727060930661)) (node (node (lf 1335331) (lf 119858981978166) (lf 1335331) (lf 1335331)) (lf 35738221977629) (lf 52232641470487) (lf 9445818464107210014928))) (node (node (node (lf 630801) (lf 3309861) (lf 630801) (lf 630801)) (lf 128104984289417) (lf 13624713411) (lf 6376054863)) (node (node (lf 29139004497941) (lf 14362386518) (lf 29139004497941) (lf 29139004497941)) (lf 91880723694654925561987088) (lf 128106595147973) (lf 131407277777063)) (node (node (lf 6241394717) (lf 1917073) (lf 6241394717) (lf 6241394717)) (lf 1515577) (lf 16040714439) (lf 139104396091621)) (node (node (lf 55528894275619) (lf 109964048269376) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472877) (lf 1777753) (lf 138554170359994))) (node (node (node (lf 385041) (lf 3277119) (lf 385041) (lf 385041)) (lf 4094009387) (lf 117111747289283) (lf 122609909481630)) (node (node (lf 47830433718291) (lf 12214255623) (lf 47830433718291) (lf 47830433718291)) (lf 3959857203) (lf 129206509478091) (lf 7047274569)) (node (node (lf 1302559) (lf 16107044888) (lf 1302559) (lf 1302559)) (lf 35737953443865) (lf 1080978823360118928) (lf 7449927759)) (node (node (lf 125906229502117) (lf 138551887888456) (lf 125906229502117) (lf 125906229502117)) (lf 4228341807) (lf 729113) (lf 901182)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 15705342052) (lf 100617059377319) (lf 100617059377319)) (lf 292768064666533920) (lf 999920078253801626)) (node (node (lf 139273) (lf 3318163) (lf 139273) (lf 139273)) (lf 3288719399) (lf 98530627489893313900199942) (lf 59930162520133)) (node (node (lf 18143619768329) (lf 16107044871) (lf 18143619768329) (lf 18143619768329)) (lf 103916265447573) (lf 7315628109) (lf 128108474212521)) (node (node (lf 8191210140627843104918) (lf 117659824472116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 414379549934518292) (lf 508967238280806448))) (node (node (node (lf 1122439) (lf 3227927) (lf 1122439) (lf 1122439)) (lf 3837174995301750325256) (lf 9445602264933327044768) (lf 68725718556701)) (node (node (lf 3422773267) (lf 1089543) (lf 3422773267) (lf 3422773267)) (lf 12819226791) (lf 1646665) (lf 129757943210148)) (node (node (lf 102814874558611) (lf 13422960712) (lf 102814874558611) (lf 102814874558611)) (lf 252231819058266134) (lf 7449731147) (lf 68727060930605)) (node (node (lf 6644080675) (lf 131953610063926) (lf 6644080675) (lf 6644080675)) (lf 68723570810925) (lf 423386749323591702) (lf 9445818464106941382832))) (node (node (node (lf 1207006484530167824) (lf 3162411) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 8560118005452542083208) (lf 55530236715075) (lf 778271)) (node (node (lf 10182836931263069331474) (lf 1917061) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 106114751783081) (lf 119311039013061) (lf 130857454854310)) (node (node (lf 3394471143134332141588) (lf 11274616856) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 3825655861) (lf 5436465225) (lf 139104396091565)) (node (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697964) (lf 5973401673) (lf 8389492796))) (node (node (node (lf 647175) (lf 3195205) (lf 647175) (lf 647175)) (lf 7315267629) (lf 125907840344261) (lf 6376005665)) (node (node (lf 47832446984211) (lf 12885426183) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 129206509461699) (lf 62129454227497)) (node (node (lf 2080595991) (lf 102265856147496) (lf 2080595991) (lf 2080595991)) (lf 106115288719541) (lf 5704933443) (lf 132507192090831)) (node (node (lf 1368103) (lf 126458065109076) (lf 1368103) (lf 1368103)) (lf 96111964126363120197550110) (lf 14564376776) (lf 141304224686273)))) (node (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 131956831289446) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421857) (lf 8389369947)) (node (node (lf 1187977) (lf 3195245) (lf 1187977) (lf 1187977)) (lf 4228243499) (lf 118210990497987) (lf 59930430971941)) (node (node (lf 3246879176145877778440) (lf 196625) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 103366442524836) (lf 14027432133) (lf 1049465172316979368)) (node (node (lf 4362346527) (lf 15704948788) (lf 4362346527) (lf 4362346527)) (lf 35738222026781) (lf 120960776315076) (lf 132507192107217))) (node (node (node (lf 40134926082057) (lf 3244315) (lf 40134926082057) (lf 40134926082057)) (lf 92919941079177) (lf 5033730115) (lf 139103053717709)) (node (node (lf 10403094675) (lf 1089560) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 44535120437257) (lf 1892455)) (node (node (lf 837756402579759250) (lf 14362484822) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091735) (lf 14027448523) (lf 13429788193594314162220)) (node (node (lf 3615787041520735256611) (lf 116560715481146) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115557187765) (lf 122610110881943) (lf 679987))) (node (node (node (lf 1286277) (lf 3178801) (lf 1286277) (lf 1286277)) (lf 1342104577880981547) (lf 55531042054213) (lf 6376087583)) (node (node (lf 117108525670547) (lf 1105937) (lf 117108525670547) (lf 117108525670547)) (lf 132503030833321) (lf 7969930299079227113608) (lf 130857387475110)) (node (node (lf 14832345243) (lf 12885426200) (lf 14832345243) (lf 14832345243)) (lf 3825655849) (lf 7583965261) (lf 9298240007368016167084)) (node (node (lf 99517145063587) (lf 138551351017536) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808193998979228) (lf 5973401625) (lf 17249050845))) (node (node (node (lf 9961593105864873607174) (lf 3211591) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686315) (lf 8412634141899923931268) (lf 51683221176352)) (node (node (lf 84023517546408279781031942) (lf 14227767303) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1482805) (lf 1053955576194228418) (lf 7584161865)) (node (node (lf 6375596055) (lf 117659019165736) (lf 6375596055) (lf 6375596055)) (lf 105565532897460) (lf 5839151123) (lf 131407411994831)) (node (node (lf 30239724216359) (lf 119861129461846) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372719) (lf 51133398278171) (lf 3162371))))) (node (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 138552827412566) (lf 56628540203047) (lf 56628540203047)) (lf 864796144299327646) (lf 414381199000682522)) (node (node (lf 1433735) (lf 3260747) (lf 1433735) (lf 1433735)) (lf 12685025453) (lf 47833655337027) (lf 6778806307)) (node (node (lf 819742003734659206) (lf 14630838362) (lf 819742003734659206) (lf 819742003734659206)) (lf 33538930286629) (lf 6241755211) (lf 128108608659657)) (node (node (lf 14966595743) (lf 131952670539816) (lf 14966595743) (lf 14966595743)) (lf 34638710399003) (lf 51132995624981) (lf 1076488969238724782))) (node (node (node (lf 1351813) (lf 3293455) (lf 1351813) (lf 1351813)) (lf 8486322024707362447494) (lf 141300197744817) (lf 68725718605853)) (node (node (lf 1543675923) (lf 3211631) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 118211393151171) (lf 486444291670442020)) (node (node (lf 50031738740763) (lf 12080783412) (lf 50031738740763) (lf 50031738740763)) (lf 1499191) (lf 15906611405) (lf 15906726059)) (node (node (lf 87045020344130017658339344) (lf 109963377180726) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860077) (lf 990910679573102740) (lf 141303419347121))) (node (node (node (lf 900799099506311300) (lf 3178789) (lf 900799099506311300) (lf 900799099506311300)) (lf 128104984289445) (lf 6644359235) (lf 1826911)) (node (node (lf 46730922074131) (lf 12885991488) (lf 46730922074131) (lf 46730922074131)) (lf 62125695672361) (lf 3837319128084159971336) (lf 468430992672604198)) (node (node (lf 6241361947) (lf 15435874321) (lf 6241361947) (lf 6241361947)) (lf 101167352037526) (lf 14966972619) (lf 139104127639781)) (node (node (lf 1351717) (lf 15704997946) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 118761685827734) (lf 1925339))) (node (node (node (lf 1679533) (lf 3309885) (lf 1679533) (lf 1679533)) (lf 1053944579064422562) (lf 112713432342723) (lf 122610177982670)) (node (node (lf 954862087519248516) (lf 11275395112) (lf 954862087519248516) (lf 954862087519248516)) (lf 8855301943827497320592) (lf 1486230763086635074) (lf 57731273498665)) (node (node (lf 14832345237) (lf 15301640216) (lf 14832345237) (lf 14832345237)) (lf 31339638497305) (lf 132505178595529) (lf 62129856897071)) (node (node (lf 99517413531813) (lf 126457259802696) (lf 99517413531813) (lf 99517413531813)) (lf 4362592303) (lf 5973385241) (lf 1153060608667254972)))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 131956025983066) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260897) (lf 14832853147)) (node (node (lf 1695919) (lf 3342673) (lf 1695919) (lf 1695919)) (lf 15906349229) (lf 56630687899719) (lf 1876069)) (node (node (lf 18143619768341) (lf 15436144742) (lf 18143619768341) (lf 18143619768341)) (lf 252230719546621972) (lf 7315529805) (lf 128108608430249)) (node (node (lf 12819095703) (lf 105565196386356) (lf 12819095703) (lf 12819095703)) (lf 279256166205636634) (lf 414379549934632980) (lf 62129856716849))) (node (node (node (lf 188423) (lf 3227925) (lf 188423) (lf 188423)) (lf 2066251531580122365960) (lf 9445602264933595545776) (lf 8389369933)) (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 7896134315035445444742) (lf 128108474179749)) (node (node (lf 87421711769747) (lf 12885426193) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 5436465223) (lf 62129722662989)) (node (node (lf 2617548835) (lf 125356540198966) (lf 2617548835) (lf 2617548835)) (lf 68723839311925) (lf 47834326425623) (lf 9445818464107210014896))) (node (node (node (lf 368669) (lf 3211559) (lf 368669) (lf 368669)) (lf 6789194545579406164104) (lf 13624729795) (lf 778327)) (node (node (lf 46731190542357) (lf 14630821978) (lf 46731190542357) (lf 46731190542357)) (lf 91882494582086001678942224) (lf 119311039013063) (lf 128108608413863)) (node (node (lf 4093878293) (lf 16107315312) (lf 4093878293) (lf 4093878293)) (lf 35737953558581) (lf 16040845519) (lf 132507057823949)) (node (node (lf 29140078370853) (lf 116561118134336) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472861) (lf 5973401685) (lf 2072701))) (node (node (node (lf 647185) (lf 3309887) (lf 647185) (lf 647185)) (lf 7315234859) (lf 125907840311491) (lf 6376104025)) (node (node (lf 30238650343447) (lf 12214919222) (lf 30238650343447) (lf 30238650343447)) (lf 3557187619) (lf 120410282221763) (lf 7047274537)) (node (node (lf 2214846487) (lf 16912449560) (lf 2214846487) (lf 2214846487)) (lf 4362543145) (lf 1080978823225868432) (lf 7449927727)) (node (node (lf 6641602578041397330052) (lf 117661971955796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341791) (lf 5973286937) (lf 770110)))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 131956697071716) (lf 127005338443943) (lf 127005338443943)) (lf 292768064398032928) (lf 1810525)) (node (node (lf 270353) (lf 3228003) (lf 270353) (lf 270353)) (lf 4228259887) (lf 98531217785703672605851654) (lf 59930162520101)) (node (node (lf 18143619751945) (lf 16107233392) (lf 18143619751945) (lf 18143619751945)) (lf 101716973625493) (lf 14027432139) (lf 132506789159081)) (node (node (lf 1318945) (lf 119858847760436) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 121510599237829) (lf 508967238012370992))) (node (node (node (lf 1237127) (lf 3277079) (lf 1237127) (lf 1237127)) (lf 3837174995301750308872) (lf 9445602263833815416992) (lf 121510733455565)) (node (node (lf 5570256915) (lf 1106053) (lf 5570256915) (lf 5570256915)) (lf 16040452263) (lf 44535120453701) (lf 1062977070777794724)) (node (node (lf 120407060603027) (lf 14227767313) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913847318) (lf 6375989319) (lf 68726792429645)) (node (node (lf 2886000675) (lf 138550679928886) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 396364601467912214) (lf 9445818463007429755056))) (node (node (node (lf 1286289) (lf 3195179) (lf 1286289) (lf 1286289)) (lf 8560118009301034123400) (lf 46734412128323) (lf 6376087639)) (node (node (lf 10182981046451145187346) (lf 16107217008) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 132503030849705) (lf 128107132035269) (lf 1071984270166769830)) (node (node (lf 10805813403) (lf 12080021528) (lf 10805813403) (lf 10805813403)) (lf 35737953558569) (lf 7583965263) (lf 139104127590605)) (node (node (lf 10773132750418941878306) (lf 126456722931776) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 9298023808194401697948) (lf 729175) (lf 8389361724))) (node (node (node (lf 385055) (lf 3227973) (lf 385055) (lf 385055)) (lf 4094009381) (lf 125908377215173) (lf 6241787937)) (node (node (lf 47832447049751) (lf 12886007872) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 129207314800843) (lf 7047258185)) (node (node (lf 4228112411) (lf 105564391079976) (lf 4228112411) (lf 4228112411)) (lf 101717107974313) (lf 5704933395) (lf 132507192090799)) (node (node (lf 25841275035683) (lf 15705210964) (lf 25841275035683) (lf 25841275035683)) (lf 106115691405495) (lf 14564360392) (lf 17249042672)))) (node (node (node (node (lf 1597603) (lf 3162383) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 138553901154406) (lf 127005875298467) (lf 127005875298467)) (lf 141300197744829) (lf 6241869853)) (node (node (lf 1319057) (lf 3244397) (lf 1319057) (lf 1319057)) (lf 7449468971) (lf 127007083520195) (lf 59930162274341)) (node (node (lf 3246879176145877762056) (lf 1187864) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 103366442524820) (lf 14832771277) (lf 1080992019110232232)) (node (node (lf 35736342732825) (lf 131953475846196) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311931) (lf 990910679573102740) (lf 132507192107185))) (node (node (node (lf 9740061028098951421958) (lf 3277083) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 128104447402149) (lf 5570601027) (lf 139103053717661)) (node (node (lf 10403111059) (lf 11275378728) (lf 10403111059) (lf 10403111059)) (lf 35737416622121) (lf 3837319128084159971396) (lf 61029808365639)) (node (node (lf 981871590655615122) (lf 14630469649) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107859607) (lf 14027448519) (lf 132507057873125)) (node (node (lf 11208532131) (lf 117660227125306) (lf 11208532131) (lf 11208532131)) (lf 106115557187757) (lf 119311441649815) (lf 6577340466))) (node (node (node (lf 1417349) (lf 3211569) (lf 1417349) (lf 1417349)) (lf 129204361715875) (lf 55531042086981) (lf 6376054863)) (node (node (lf 117110136283283) (lf 1187975) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607917) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 10805813397) (lf 13422362648) (lf 10805813397) (lf 10805813397)) (lf 3825655833) (lf 7583965257) (lf 9298240007368015970476)) (node (node (lf 125905424130211) (lf 116561655005256) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 5973385289) (lf 16980484317))) (node (node (node (lf 1302673) (lf 3227975) (lf 1302673) (lf 1302673)) (lf 11611234469) (lf 8412670170696942895236) (lf 51682952740896)) (node (node (lf 100615985488019) (lf 14228185172) (lf 100615985488019) (lf 100615985488019)) (lf 31339638579221) (lf 1053962173398221003) (lf 7584161833)) (node (node (lf 6375858207) (lf 119858042454056) (lf 6375858207) (lf 6375858207)) (lf 101717040857256) (lf 6107586627) (lf 131407411994799)) (node (node (lf 56628003282983) (lf 125358687682646) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372703) (lf 52232909905947) (lf 3187075))))) (node (node (node (node (node (lf 548883) (lf 3293443) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 125358956118106) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 864796144299262110) (lf 423388398255423514)) (node (node (lf 1695879) (lf 3342667) (lf 1695879) (lf 1695879)) (lf 15906250925) (lf 56629748359235) (lf 6913024067)) (node (node (lf 963857191810515078) (lf 15301640199) (lf 963857191810515078) (lf 963857191810515078)) (lf 33538661720085) (lf 7315497035) (lf 128108608659625)) (node (node (lf 10671579287) (lf 138549740404776) (lf 10671579287) (lf 10671579287)) (lf 33539064487963) (lf 46734814781461) (lf 1974385))) (node (node (node (lf 1613957) (lf 3326223) (lf 1613957) (lf 1613957)) (lf 1384489) (lf 141300197728433) (lf 6241820749)) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 127007486173379) (lf 486445941139210276)) (node (node (lf 50031738707987) (lf 12215001142) (lf 50031738707987) (lf 50031738707987)) (lf 34638307680295) (lf 8707854109071898132676) (lf 1071986469458493610)) (node (node (lf 106113677910173) (lf 116560447045686) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860061) (lf 1761367) (lf 132507057660081))) (node (node (node (lf 237585) (lf 3195173) (lf 237585) (lf 237585)) (lf 128105521160357) (lf 6644392003) (lf 6376087639)) (node (node (lf 46731190509587) (lf 13422862408) (lf 46731190509587) (lf 46731190509587)) (lf 62126769446957) (lf 3837319128084159954952) (lf 495453140528185382)) (node (node (lf 2214830101) (lf 15436226662) (lf 2214830101) (lf 2214830101)) (lf 855785096552431766) (lf 16040714443) (lf 130307900350669)) (node (node (lf 29139809902627) (lf 131953878499386) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 999917878962077846) (lf 1925307))) (node (node (node (lf 918828892453732484) (lf 3162431) (lf 918828892453732484) (lf 918828892453732484)) (lf 1417261) (lf 117111478853827) (lf 122610177982622)) (node (node (lf 1237015) (lf 12080021511) (lf 1237015) (lf 1237015)) (lf 8855301943827497287824) (lf 113813212455107) (lf 7584161895)) (node (node (lf 14832607389) (lf 15435874328) (lf 14832607389) (lf 14832607389)) (lf 3825639465) (lf 132505178579145) (lf 7584211023)) (node (node (lf 125905692598437) (lf 15705112648) (lf 125905692598437) (lf 125905692598437)) (lf 4362592287) (lf 729161) (lf 7449862207)))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 138553095848026) (lf 100616656707747) (lf 100616656707747)) (lf 35738356162593) (lf 14967070875)) (node (node (lf 927837191354318982) (lf 3162451) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486564) (lf 56630687883331) (lf 59930430972003)) (node (node (lf 13745439023113) (lf 1916935) (lf 13745439023113) (lf 13745439023113)) (lf 270245118056103956) (lf 6241755205) (lf 132506789388489)) (node (node (lf 14966579351) (lf 109963242962996) (lf 14966579351) (lf 14966579351)) (lf 270248416591036442) (lf 396363501956268052) (lf 508967238281003088))) (node (node (node (lf 319495) (lf 3277077) (lf 319495) (lf 319495)) (lf 3837174995301750325284) (lf 9445602264933595545760) (lf 8389369885)) (node (node (lf 3422740499) (lf 3187075) (lf 3422740499) (lf 3422740499)) (lf 12819226795) (lf 8486430125394151096454) (lf 130307497435301)) (node (node (lf 102815008792731) (lf 12886089792) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913945638) (lf 6376005711) (lf 62129722662957)) (node (node (lf 2885984291) (lf 126456051843126) (lf 2885984291) (lf 2885984291)) (lf 68723839311917) (lf 52232641372183) (lf 8892402629997261095088))) (node (node (node (lf 630813) (lf 3227943) (lf 630813) (lf 630813)) (lf 8560118009301034123428) (lf 111063963566275) (lf 6376054815)) (node (node (lf 46732801155093) (lf 15301910628) (lf 46732801155093) (lf 46732801155093)) (lf 91882494649641645491191824) (lf 114912455614601) (lf 131407143297191)) (node (node (lf 6241361941) (lf 16912449553) (lf 6241361941) (lf 6241361941)) (lf 31339772813353) (lf 8781650092566125297862) (lf 132507057823917)) (node (node (lf 55528357437477) (lf 117660629778496) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 48934106603593) (lf 68726792364093))) (node (node (node (lf 253959) (lf 3350935) (lf 253959) (lf 253959)) (lf 3288703013) (lf 125908377182403) (lf 6376104017)) (node (node (lf 47830836387863) (lf 12482723847) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 129206375243971) (lf 57731273269289)) (node (node (lf 4228128799) (lf 98967321215016) (lf 4228128799) (lf 4228128799)) (lf 4362543129) (lf 5839167571) (lf 13503521126143398363182)) (node (node (lf 8412490009117514285188) (lf 119860995244116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228309039) (lf 119311441764553) (lf 7382745150)))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 138553766936676) (lf 127005875314855) (lf 127005875314855)) (lf 292766964886405152) (lf 6241869909)) (node (node (lf 401425) (lf 3309923) (lf 401425) (lf 401425)) (lf 7449485359) (lf 98531217821735768159698950) (lf 55531981545509)) (node (node (lf 3246879176145877778452) (lf 16912449543) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 103915996881045) (lf 13758980293) (lf 1080992019110461640)) (node (node (lf 35736342749209) (lf 125356405981236) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026805) (lf 119311307415701) (lf 508966138500743216))) (node (node (node (lf 1368199) (lf 3162395) (lf 1368199) (lf 1368199)) (lf 97318121824421) (lf 1597507) (lf 139103053766869)) (node (node (lf 3025491222364862709779) (lf 1089553) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040583343) (lf 40136939708425) (lf 127558718357668)) (node (node (lf 102815008776339) (lf 14228267092) (lf 102815008776339) (lf 102815008776339)) (lf 279253416822489110) (lf 7449731143) (lf 68726792429613)) (node (node (lf 3422871587) (lf 105565599039546) (lf 3422871587) (lf 3422871587)) (lf 95507501207548606221221916) (lf 423386749323493398) (lf 811091))) (node (node (node (lf 1417361) (lf 3244331) (lf 1417361) (lf 1417361)) (lf 8560118009301034107016) (lf 55531042021443) (lf 52232909938719)) (node (node (lf 10182981059645553156114) (lf 16912523388) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132504104607919) (lf 128107668906181) (lf 127558852591782)) (node (node (lf 10537361557) (lf 12214255640) (lf 10537361557) (lf 10537361557)) (lf 4362543159) (lf 5436448841) (lf 139104127590573)) (node (node (lf 10773348923201055662114) (lf 15705047104) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 9298023808194401632412) (lf 5973401625) (lf 68726725247036))) (node (node (node (lf 647199) (lf 3342661) (lf 647199) (lf 647199)) (lf 7315234853) (lf 125908377247941) (lf 51683221241936)) (node (node (lf 84022336846697872777953286) (lf 13422362631) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959840803) (lf 129207314768067) (lf 7047258153)) (node (node (lf 6375596059) (lf 109962437656616) (lf 6375596059) (lf 6375596059)) (lf 106115288719529) (lf 6107619411) (lf 132507192058063)) (node (node (lf 30239321546787) (lf 131955623329876) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405487) (lf 1794139) (lf 17249042624)))) (node (node (node (node (lf 873787397950718084) (lf 3211535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875364007) (lf 16108044400) (lf 127005875364007) (lf 127005875364007)) (lf 106115691389105) (lf 68725718605909)) (node (node (lf 1450129) (lf 3309933) (lf 1450129) (lf 1450129)) (lf 4228243495) (lf 118211393167559) (lf 486445941139456068)) (node (node (lf 1269787) (lf 11274616849) (lf 1269787) (lf 1269787)) (lf 101167217803412) (lf 15906513101) (lf 1080992018976014504)) (node (node (lf 2214830105) (lf 138550545711156) (lf 2214830105) (lf 2214830105)) (lf 33539064504365) (lf 120960776315028) (lf 141303419347177))) (node (node (node (lf 9740205143287027277830) (lf 3178785) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 128104984289447) (lf 6644342851) (lf 995415378645057692)) (node (node (lf 84672462880915) (lf 12080685108) (lf 84672462880915) (lf 84672462880915)) (lf 62125695688745) (lf 3246987285079943315464) (lf 61029808136231)) (node (node (lf 2214830107) (lf 14630920282) (lf 2214830107) (lf 2214830107)) (lf 105015642742935) (lf 14966989007) (lf 139104396091627)) (node (node (lf 11476967587) (lf 119859250413626) (lf 11476967587) (lf 11476967587)) (lf 106115557187741) (lf 122609976533143) (lf 2072811))) (node (node (node (lf 1679493) (lf 3309873) (lf 1679493) (lf 1679493)) (lf 837765199746654370) (lf 11953868503918762827842) (lf 6376054815)) (node (node (lf 117110136348821) (lf 196615) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607913) (lf 8560262138234951729288) (lf 62129454243941)) (node (node (lf 12684894365) (lf 14227767320) (lf 12684894365) (lf 12684894365)) (lf 35737953542185) (lf 101553901283135817486237712) (lf 1957999)) (node (node (lf 99517413499043) (lf 117661166649416) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244535) (lf 729173) (lf 16980484285))) (node (node (node (lf 1433745) (lf 3342663) (lf 1433745) (lf 1433745)) (lf 12684992683) (lf 8412670172895966150788) (lf 50583441113120)) (node (node (lf 118208171532435) (lf 14362001415) (lf 118208171532435) (lf 118208171532435)) (lf 33538661834789) (lf 1679437) (lf 62129453998121)) (node (node (lf 10805829787) (lf 125355600674856) (lf 10805829787) (lf 10805829787)) (lf 105565532897448) (lf 6107586579) (lf 1080995317913796814)) (node (node (lf 56628540153895) (lf 126458199326806) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309487) (lf 423388948615282762) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p2429399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21f42d885ff088212525fac1d106192fce050809b11ba020427084e308ce12c202acbf30fb601525f9c055127e028404f86490fd21d7c3d8873f12952e6e2e98b9a97e3028404f87290f5e2fbe3b8894a97db0844369405580aa01643204beb952e2ec25f4c03b04612f9e01d84c297cb11442614bb1976224aa5f1c3ad0fa92f862bb86470baa16c2535c0a1013629aa5e4c0a1013e2f225efc48d0aba12f25eec70f158d2f6e32487e897b307a45ebc7070d6d2f563df894a97a70f843f54bd1865a1b1a5e7c82100f5207e38186b08fc724fc02a80590c7e190448e85cb0c2a192440f85ef0fc624ca5e6c71112411f8e050809f013a18545d786790fd21fb44a681a30ebe0f7449787f30fc5207e48e85cb12762a9432487e9054615dc46c80910cf219dc0cc8aaf00f6207c45888830bfe16c4280844109c92f2e2bb85b28fc71f8c3d84bc98e961ec25e3c3e90fd92ca61b88b2912412f162bb86470b652f0e26d89329783248458d8946977f0e542154bbd8e521f425ddc72b0fa12ee63ea8bb1074624aa5dbcbb107c224aa5dac08100fa18243344bb387ea24aa5d8c7c712952ebe2ae85e70ced2eb61748308974f03045d34bab81ba0c825d4c40d0cf12e462f58b90974f11442d04ba583a22962532ca6500f52e8e3b087e8974317845c84b9f819e0c325cec1ff0d852e6e2ae8676973307441844b258bca2c925cbc36912392e563e1892a94bf027c04e807f00fa297c204843094bf027c04e8a5e97270dbc48e47e38fc610c25c8c1a30cf12e3e0e88310971b0b241194b8b8ba22e262b785b2970f03c42d94b8585921e425c1c45b0b152e063af87ae96ff15bc2c54b7d8dea296a5bdc56f0b192de60cc867c9653027c04d834b06ba2ca25bbc2f116eb15bc3de4b73843a1b6a5b8c21d0dad2dbe30b858c96db1f0c3e0892b127e2dae1f08a8e96d3027c04d86dd0dee095c4904b678c9a1fa25b2c55d0f1d2d8e2ae879696c3027c04d821704992d7e30a85a296bb0f842094b5b88b21a7a5acc5790ff52d5e3e1895096ab0be43de4b538c521f425a8c5710f8224fa5a7c61508a2168a5a6c5730aea29025a5c22b02392d26060831e96730d2c19a833307c60ba459c4b47833a032c08b4b4587ba0d223ffc8b10ffd2d0e0d18416968303c448e4b3f83422916522807a967b09d413784169677032c1854b39924a0de44974b3791b2024407480ed04092cd61b182eb072e0c22599c70d0da12cc610b8348902320440294b2f813e02741a5835308560fd44934b2d872a1f52595c3a30fa92ca612a8217124d2c861b889208ffb1bd459047fb8ffa1fea593c48d0b612c96067858c9647033c1854b2188b61a7a58fc07b0ede209444988a887ab112c28b847e87a70f5403083d2963b0e5421a4b1b86ee2c6610b825487970f341e54b178a3e146c3584b158ef2086c3694b1386ee0d0257bc4ab15ed2c460988612961f148423c4b0d89522c3436885c90ef21ddc081808e961b007425486d10dae1de41104b0b8a4211fa584c6b7119d2c1e01d811c960b170c26685c8960706040c6843096030f2418e4aff89421b4257ec2df08592bee10b834495f329fc36d4af78eee1b4257aca9f06912bce3af87e895e311242cd4aef83e61b6a576c21d06892bae0f9832e95d30fa45524ae7852e1052572c4830db307cc36c4ae388ea1682570c1f306892b7e1f187ec90d701ec1f98823114e21aa56ec65515b70f843f64ad983d21c4439e86b2955f14bc5574a8386f22a0a25fc551097d2b5e1dd831a904f0de416f842a901301ec404882695ab0e8c1c64ad38aba19f2568c74d00cd2b3e3b587e8959b1cf43d74acb86ba0472564c7290fa52b1e23a86b0958b1d443da47538ea21d4a561c76115831a043604abf8d021b1255ec3f506852aee10b86d29573128c3684ab78eda1faa55ac21714f92ace159808e9563194433e8aaf8a621fa23a9c75300cd2ab6178832e906f22bc41b4aab8fda14e43f54aa980f604ac40f8839916220e2553c3dd154b19343f64aa388de2a86273844e953f0f743f64a9d8ece1fa254dc6550fd92a6623b8066952f0e743ea4a9588d6166a3abc75700cd2a4e0df8260952319143f44a8f8c921fb2546c6450b852a2e1b983429513198c2e44a878b862a1632287ec95070b7c21a4a8185be09523f8c75f0b9219143f84a7f8ebe1faa1e5c3cb00cd29f61ba834494f711bc2cd4a798ec21faa53bc379077629d60f4831a94e7186c3ea4a7189161b02427c8ad109d29be2d885370fd129b62518a6094d711d42714a69890616c2533c4a30dad29964108a63915a21f252fc37314bd29862f785c494bf0f2421a4a5d85d60e8c1844a5b88b61a8a52cc6810d41295e23b859706420f1c52ac3c500cd294e35b86b30a461d3c0334a518d6e1acc2918478949f152c15b808e949b03041864a4b81e20cc2524c1ff065d291e064858c948b207c409c053100320044094a438ffa03243fdc7fb0015290600580530ff622bc4084a3f8de21a8251eca3d103922064408a3d915e222251dc3e90fd528e63958a37875a1f4a51ac4a30b81081610182051467002c03d87ff1162207a518c81f00f528be10b86d6945b2664373899c945727cc37389f6945317542f389de944f289c50886e71429289e37086f1143528962ef85d513d9) (ReplayFast.packedGroup 6 0x19c23b86b899530ac415a81c28437086c36d4ca78e121b42652c039006a171264fc61b141530d661a8c9e99470f841f489a2986b1fb45e38c3499432f1c4d84c9f936e2b7c4d04c919922287a60cc025183132762ae803b0989326e044866a8ccf0094011831e8ccb199c04586649933021c041866a992f063c0834c958bce17ac4ae4c9388ce136a648c72b14252e662f5896495872464320859a923316840b2859a922b04041a149118baa17ac4b0490d8c36224247ac01911e924262ea8992920b018c09d4901807200dc36d48fd8b5a0cca472c1bf11c923e60e88a5c91eb0374478c31f063a0a240f7435f85d60d7c5cc48ed87be0d5420848e983460dac20b48e584fa07b2470c1cf14b1237636f8ac2803f235400f48db919623a246bc8c911c9233646288e09173230446e48b591ae236a458c8d3116122be46388ae915b22fc45648a79176229a44dc8d11135225e4678896912b22f444a48939186224a448c8cd1121023e45c808e911f22e4447486f916e21ba019c021006500a645980288087008402140458042011201fc093007d00f6049803c8083024c020403f805600fa01ec02b007901060158040811f22d40474017802e023a00ac015011d004e009808e803f245400f48e99202007a472c8fd003d238647a801e91bb23b400f48db9232007a458c911003d22be47c801e915b23a400f48a791c2007a44dc90d003d225e484801e912b239400f489391e2007a448c905003d223e46e801e90df236c00f4085810a007a041c083003d00e601c801e806f00dc00f40338066007a014c029003d021e043801e806b00d400f405390de014a03dc89300f5002e449800a902f229c40b4807914e201a402c8a71009221645388848d1722b43454803915a200a424c8ad109120ce4568832905b22b4416480f915a203a441c8b11135219e458888290ab22c442a48479162211a415c8b11055206e457881a90a722bc4334825915e214a345c8950d15208e44b868a8b0322442c0481b911e160203dc82500f5205e411807a80a7206c0294815902a014a403c81700a5002e403800a900b201400548039006002a52bc02714ad30c62ec8c30961b005c5864205805e081260fc681183d297e1e48a5e968f0d845a34c3d8dbe30f2612c039184910163828404974b1b945d240f9805a03e2167c097059d0b3604b82cc85a3025c16841a5812a0692165c097059503ee01680fa81ef00b407b4209805e0822103c02f040d082e017820a892700c424944978062125a24ac0310929157e04c855e982f028460b4acd8e062b32587c027161d2c2e0138b0a896300e425844ad807212b2257c039095d11f6013847c8adb02842b64569814215a22b5c0a10ad5038601180e081c7008c07142e3813e0b8a170c09f05c10b9e04f82e6808700cc0214045806601120d4c09d0351293e01c8a4e820b00d40824107806a041a085c0350215042601a8108844b00dc1124221806e088223cc02708f1039601180e485cb027c1724223806e088a23fc02708fd11ee013847a8903009c24041f1804a07c20f7c02503dd07b601281ec98a302746284c0b8a2e302a1eac02707a9323e2ed8b86991b068c1b08412991712ac36d45418f5a15043da4aeb95d61b4a644c3dd0fd5321e2fa85c2990b08ec26e4c8387de1faa640c6550fd131fe234844e98fb11cc35a4c7b8aee27b263cc0c3022d1d0e3a0874300cd207640e807a85030a041304c45891a3112231c4c5098e10e42314c778c5e31d61da87d498e70a8c150832e98e30fc4637c6530fd931b606583b5061531ae1da87d518d3053c185481980a6224c40c4c678caa15dc2d84c658f6e1a7a631c7290d71318630d89ee86a30ba407883510665317e2518b328fff1ffc0054c5d85962006029880110b921d6456887498b71d845b34873916221ca62cc75f09061b4262bc55f147b28f403d4c558c8a1702629c61b1775313e2418c4e98a305fc0aa81a8988b31143604c4f8aa2136a626c3950fa5312e11f8432989312942e04c478c361f42279c4f3089d31163db85b498871f1c4fa4ad188e61ac23adc74f15a11d663ac80650eb53106165807b103a216a43cc8af10f130fe35086a70d06117a61ec6810ec21b0a61dc217068130e617883e9071930de51d87eb186b0f844d14c33843a0d22202c4a10dad100e2028089080530c624685b6985f03c42db4c2d8c5e1f540a4867898570fc4614c65f0fd9309e2a587ae984b10045274c2387261f1c15882608c7718f431d8066984319245c84c1f8dc21b1260ec31f0636058c0714c1b938a0e744eb4a5194a2306601386b6982f147c2b44c1583ba1aca559c0371565304e01180270b4117762ee85711705304617582e91341303e0c685c8981b1a0450c481d915e2072605c44b09f5302601180270b45301e3848bf0914722bc4514c0580f603dc41188a71069300e1758308980307cc3624bff85921e5a5e1c0a10136120c2468bc297fb1b7c34f4acd8142027c3b88acc946b17bc51a4b21964224725fdc7c50f092fe6050809f0e522fbc3d84bf78f9224aa5dac0cf0b2521f602a88218f8a252a3f1c7c100ab18545da893f0fc601544a6864910422e8c4a348218c922ebc49986bb146a24ec2ea85770c922ebc46c80910fd21da43b386790fda05bc03d8821115a)) (q (ReplayFast.packedGroup 6 0x347e38089e29a3b00ec68dc1a302352e9e3518ba7061924e649c8d098c92341e6738a0e99e315f43de4cd1834a19fa661c1fd03f228ca49cc4471272267c48b894f130e0d9c6618a1d0fda1fa456783ed07d61d7c3b0881d1462288c510873d17ba1cf450e86ed129e283c346858313d625b42f3887106ce00ec6684cc3941e160c66187e90ebe2ae436886d313d6120c25581f30bce1c04689896d00761314119855d05761ecc5114cc3929e245c34686dd0e061c1451189eb175e15742f3861d0cfa2f6c3f687690ece0fb41f0881d107e21c40d2803b1a1124e666f8cc319e224e25e4c6191a3124e635d87ed0fd224e41f0875f0e962f243d587ad1a220b7460c8d0699e333c46614d198aae19da678c6bb0fda1fa4567893907da0fac3af870f19f233942f3836719e134463df89d699e31b74665874b0d1a160c3df8cdb1416243c01d8bcf103a28c443a8cd19a1215442ab87b119ae0aec33c8235033e33c2661cadb1986334468887e90ebe179c55c8cf89a2b28d45368ab90a9a063c3344cd199861fb43f4875f1a222ae436886d3090612ac6898d1519ea33e466886fb0aba087425e84511a2f1adc358828b03d934563a587aa9a272c5c2b44d118fd21d7c468894713aa24e43a587ab0f5a0b74683c63b162e344a674c2c90821330e6838ce90e061c1467a8c1305d634442cd8cc308ee1aa45cb8cbf1a270f2c3f24d118c2a2ebc67c4cc39986167a683c5a70bde341a687c39f1a1b07341844cd79056187433a88130236073466b4d0b846a08cc0d6820a9a1319dc30c84629a0f172c36e868d0b0633a43818cf50f7e282c4c189e719ee25a45ed8baf00761d9c30c84c5098e118c21c849710f221c2682c2c911d104962bf857d024a28ca67bca1f0aba279a661c59b01821aa418583950fc924e667b87e8888f32dc223893913f2283c4cf8917129e28142b786170b9a330a49cca25196e34144f6893911fe27ec4c985710c2e330e2c686010fda033c0928cc29a0b1efc4cd8cb7144a341262ccc590fd129a653486d09a0b339c2bb87ed07da0fac1f087bf13ea243c4a486171a072c9409f4d0187d2292267fc3e9066133f62a584ac99f72e1c4d94cf98f7e279a67bcce90ec233d63df8a1e99d31efc50c44478b06111c3468cb719d2283c4cf8a05130e15dc1758ccf0f7933a66748cde99e307344084ce999da339465b8cf119d133ce237844e99e31a346738583199f1fb41f083eb07da1fa43db85d50b6216cc6658031088a1af429b8ccf179e071c3454cef8a7a15a2223c44719c3338450b4ce3857e1e52670c7bf1425111e1c184470b0632dc6718a0f133e28144c385770baa07441af8ce099c7338c676c7bf1401338e66f8ce319d333a46734ceb87da0fac5224ce985d615dc3de4ce3996e338c673c7bf1415338e6718ce58f7e260a671c5d506be07443db858319c31fb42d88ccf0b65200640082ce99bf1efc4cd4cdd87c22a9266dc7bf12d133664168814999f05e4665803107d61fa429b8817103a20bc4218cd70c0219e40918cce99af0bac30e861910220e7c1878c03014a0d9406a4cd58a262042669c55d098933461f487bf1361333e1c281a506ca300a666c0ad0c0d299601883eb0fd214dc53284949997026404a867c888f111c1ee8cca927f24fc00b8013002a2242665ccb70fd9331e17587bc998b33140944cc387d60f8409f4cbb90662f3a65cc1a5100e210a442c1a509ca22144214bcb8c4e14ae22e858a888f32dc5128447137623bc494898b137e26f430b857117b62dec30085ff0b661fb433b80d1019214aa223ccb7144a32e465d840b088e0d2c3f687e907da0fac5e582eb198625fc4bc891f11c625ec4be8577198d330e3f48ccb13e224d447d89ef13da257c0e885770b620c343de853701861a0c6614ccb9996033c18681d113fa281c30b8b7a9997237c48d813f12c5111e5128446999320fc0d2413f8ae2185c33b8679155e205c42181a5027e1802223c447137623bc49489bf137a185c2b88bdb0b1a18042ff85b30fda19dc33c8147014e14ae0b981290a560a8c662c8391461111e2238cc512fe25e44b7897b12fa0bac2bb88e3123e1fb41f683eb198f185c3de858d0c0217fc34186850cee029c2958a32998b0d9c4c889950c2e15c45ed86010fda04941f58bca888f32e43f687e907da0fac5e582eb088e25fc4bc891f11c625ec4be85770b62185c2ff85b30f7a14dc2c5858d08760294661c68514652f2e4c888e7124626544c986170ae216c42c686790c0216cc29b8147014e0434518882b01a5111e3f683eb07da1fa41758bcb13e2241c4a089fd140e15dc2d886170f7a17fc29b8677088e1404518886709c92f2e17587ed07d60fb437b81d106120e541d0839f085e10b40ca82bb045e08d40f9802f01260d1c0738cc113de2f2c4f64cc18cf22ac43138a44997332e465fccbf06da0d8c4b74cbf92ea0d9c4c64cb98fda0f844e68975131a274c4e789d10ade32e265eccbd06b60d9c4c44cbd92de0d4c4b84cbb978e1fb44d389a912e226244d689ab0ade0d9c65cc2eb03a2185c18483850c010d7e1cb835e996f192432689fa8aab156c2aa8a4489a7134c26b87ae996b037c1e3831c996732cc4b8837112ad32ce1ae835b12a532c62f38976995f0dc401d8234995b06140d44cab8eb6) (ReplayFast.packedGroup 6 0x177c46f83e107d61944329881d107e069433f85551b2725b44ad87f312d5000e0018d931ba62654324861b1246239c3ea83a712aa17ac6e84ddd874a1f4c136838a99c71da46714ddb87da0fac5184dd98aa612242624dd7955e14dc2624dd58e6e238267fc2f119fd37361f08dcc9ba7364c6e24dd18fda0fac1f687d50fa219dc6a983a50a1a29126e7c3a50fa937361ce8dcb8346104a6e4c9250026005c00a88ac822b177c3148a31103a01ec6be881310b622a400280090e62143428882cf0ede19fc2c986ed19860452668cd53103a35cc41f850d19a137163e2899a9b27364c0018dc706ce3712630c62918c137166c980031b8a371e6de897c8bf30e8c1758b2b071a17e43f64dc59b26000c6e18dbd1b3724f46cd4cc99996354c33c881d028e33226e1cdbd110937062e589650b4211d464a4885927a22126dfcd8b13de36f630d8b2a82e705cc056812a9b7705e40b7811a9b6f05f43258a309b6b1a0437286a29b5b0a6c12c4d939b26000c6d68db51b6236da6dcc015112936de3f686510ca631dc471891f10470e8c59587d30c5a0bac601838b0fd609dc4114db586ce36962fb8b2b0c2a36946cd4cd999b203526d9c9350bee0d9c6cdc2eb07462cac63b838d0fda18b43298d9a9b5b000c6d68db29a3318b468c4db38bee31e46d8c36912a503de2db85b1016203da63cc8e3123e0fac1f682eb0746254c2f58b2b18ee1f4c601830b0c5a09dc0618c791026201c40888190fd228c441e8825113e1d9c0958739071e072c12c4daf814a15ec2d94d73902635cc5184dad8006364c1b38da29b57154c33e4d738ca2354c557862d197219f263cc3eb07d20fb417586510c9a19c440b8a31107a20d4409826d071e04ac6b98c789b5311d435a4da7955e19ea6d1cb2b0c2a368c6d2c2eb074624d469f89411b4a172c2f38d9d126136960498099061603042d1845108ea24c438084c69b4717dc442cb2b0c5a31dc1f583ed05d60e8c60188851b36071c40c838f10b209626d0cd9d1929365e1f083eb07da365a6cfc031005a17542db4d9d88ea166a6cbc885102628c43288d969b370bac442830b100e029c41e812a9b33001400485809b2f21045188aaf034a19f26cac16f0cf1364e6c580029b230bac6a7830b019204aa537c65d14dd363e29b85b09b1b19745674d8b8c522caa6a9c6511aa536262aa86769b0f26743b089989b0b068c4aa4d83890612f26c0c45b098535fe3848ab89afb177c40e8a311a6a35f46ba858c9afb0334062881108aa1ffa6bdc4a30db535e634286830ffd35de69a8b251aeb15cc2ba87fe9ae702b407d4d71903a28c45e78803102234d422a4d6f8382097a546c0e715192cd66af8b349ab722146a781c71abe356c1f683eb0fce20ea6b6c0d10192204440a87fb101e07e401f82309ad70e5c6464d698c9a2e226b3cd55043a17243308d4a9aab08742558d4a9983116c2c7483b8bbe35540d28cc0845b0bac2ef830d019e03244428d4f0fd61fb432986511076356440e8a31101620fc42d8811107234d40d2812b0cfe0e442ab855b036a00fc167822c90770a5c14e82a1045a0e44117812b0e0220ec407803e9acb116c37c858b0f6e296a6b1c297054208ba411c29d148910fe3de858f087e208a6acc5df1ab1357e2ef87ed0ca2194c3f58d4f038e0bac6af81cd038e074417586271a6a2d3440c8a310f7a1db414e8823087e0e2c183858e9abf291c6af85730b16358621f87bc9abf2014401883d179e04ac14e83909553072c6a782eb148e357c1838aa89abf16342c98d2d08ba20426aec81d1462204469a845d0b25356e2ef8d4f0fd21fac329865107d6356640e8bcf1462204469a84551006291e2ba8a4688ab15cc22a858a99770cc46398cbb01f1355e48d88df15530e34554838a9aab20fc420881d1a6a354e55786769aa31d844ea4d4f85d60e846a6c0d10615000e00187c11a8513063af86f7195e00ec14b8231146207cc40986db08b2155c24184c0830b06142184d4b802e004c01b4115822a08ca6a4c73d1a89351e01d84c69a8b1c0c3594d438f8a28826a0c72d0ab61e3a67cc1d10d022e943b68cf89a7f07446014d3d83a21a9a554c29d1551000e0018cda9a771d7c5484d398d0e1a245194d3789461c24684c7710da1111e284867e8007111c68480029a6b18ac31388129a1f0d9c442c2eb1a1d000e69985df0006341a2c3c30d027f1edc2c386a280071fb41f083eb07da332c2b886171a5e04fc2ff858b0b1a19e400180730a0603444424d3393f21efc4fa4d318ec228ea5a6c1c7039a2d32697c6170ae22c92696c5730aea1fea695c55d0bd219da223c44719b7337c4cf4cd795b6263249cc57f1005111e49c84471a46338468481d106ce0bac37b830906be1fb45e383dd07da0fac1c28cdb141e276c66b8ba69a4f07443408ba5159e33e63518a310a22204a66bc94f122e0d9c1758309072a160c2e585ef12da27ac01d8caf057610c40ca8ab10cfa19e4518881d0aae335a5d3c30d0182167c5d386150f6e180266dc1d106ce0c241ca830d0dee169c69385cb0bde332c67c8d1119b600ec65780c304620aec0178431032a2ac408d8d29979e20cc07d4d27861a03042cf8ba70c2a1edc3008ce69a4b1cec02988a0892f10e424b4d2399ca261a690c3ed0fd925164a2890b1489))) (q (q (ReplayFast.packedGroup 6 0x17ac3af8ab10a6e2ae4369899303e616dc6e0c113046536fe57983e9131225bc37689990dee265c36e892311ce2ae43698909043a30b46e88629132211d468b4db386d636960d1841499bf049466f899e9b4707246be4d9f8d1207e43614d9b8896145c23d4cdf824a337a6cbc3e11b95364e40788149b23068c06a4d6b8cee05c433f4d278ae2162a672c485126933260d0814f0cf131e623a8b9a974f03042d14b9b8bde166a561c2950465299631b859e837306e412c4a478e621e3a49ac5790b61247e04c8554910b0e8c5958c770fa618b439b8810908715bc2d848419aea1ef241fc445092920ee0cc8a44904711d438786bd8e7a1ac2092c1250cdb0d9c6d84125824a19b46e388e3123e17dc63c87ed1556194c63b88228cdb04946c5866d0d7a36f46d989ee8d7b36fc6c58da28cdb049433686490d7a22146cd46bd8b06368c6d2466d8b061fb46d18dc2870b18741c2450587c235aa260c5d30aba2e6c0a5867c870b048c300422d8c0214143034125824a25b4092898706ce000c3fa894f122e356c11685831a1e2cec6a18a0f09821af41c28a04898317ac3f487ed0e0200ec5e4883e870b283c1b385eb1676343c4a789170fda0fac1f68385143a1bb45678d271bb6285c40984ff179227ac2f7847515850e1651083670bd62cec687894f122e1fa43af87ed07da0bac3368a1703a234fc37b8385174e17bc4f5803b1bae1302336c73d0e060d9435886d113d61144241843f8e022f9a092cce5045a356c3f687e900060d9c41d81250cda1d9c68787c111be10fc42083a112360f841f583ed1bb6205c421893512c521061b382eb1a7e0c2c0608dc0887f332c21f466d800608b46ad883b024a19b43f641a5834a205c42145018cfa142c33c412586ce1fb41f083eb0bd6343c59d8ccb148e33243e08a651082376c40986190cee14042ff8603070a04940e38c02908319943f48529159e19a40c78d5f108229b450d87f313a9357e380803b1bad33b610f86da948f0d9c2f58b3b1a1e1fa43af87ed0dfa1d9c3b087c10cca3644015802f1552242c11881d106ca241a41dcd5b0fda08b400187c1107619b41b388df1a1e246c21f8c950fd21d8421f85d519da28d44b349358aaa204c0d286190cf520ee1b387ed07c20fac3f480030bd6343c59d8ccb1076299449a88410e0200ec6eb8bc9148d24d65e387ed07c224d41ee858309661af46af85ef182617042e1849f0936040c0808ca519ea1fcc4978381002a333e10c834094cb27443f98a0c8d7b17ac66587ed07da1fa417585770f7a16c466786830d7a299241dc3670bd62cec68787e90fda1bf43b387611b222aa441d8a351215364666583eb07da15546ed8677102618646734d8982ae02ec0704d5f939e1fcc501483f9bae33aa41dcd9f11fd10fe3f487670fda0f841f583ed1076205c21f8843107d356e3248c691a07350c5074cd38076125e2628497098d332648987f311e531a63248b4d8f82339a554c0310056334c47b4a47902621746ed82cf005e08ca49ac9a30fe626ca420c9cb0fe627a23c9c1ff155919b61f08d92887f0bac63443658e0a2ae2116c0030cda08b43f683ed07d60f841b2891f11c625f44bc85710c2e177c68143658fda0f841f583ed0fd21e4c1b2843f13f224d447d89ef139a17ac3f98d0f13ee1d9c59d8ddb1026155430c8676887f10fc55447938f26257a41dc7ed07d60fb43f48767102e210c1f082eb107e33241d0830a8f271fb442086170c56189c481893d06ce177c6cb422d8c92194c3288903127a25f450789ef0bbe357c6878dd3045a0fac1f08ddb102e274469a88430fe6069450685550cfd19b600185f70f2619b43f687e907da0fac1f0883b130e247c471897912ea1fcc4c28767146220e469a895306d20e7c1758c031b2209a41c7483b9076291c21fc62b0c4e033c2f083650fda0fac1f682eb1a1e0c3466581d1038e356c40c8073159e2d3421f483b9076257a634c3a118d120fe0d285550cf920ee31587ed07c20fac1f685df1a1e332c46f883a8cdb19b43e089868cdb20fc3368a46966b144c409466d86ca19b433880cf166a024c08e4b358bee357a41fca47123619442fb8d0f1a6a20fc46f822c907f376c3e08916845b0d9c59a822c8f270bac001883f0f261fb41f683eb07c236244c3891f11c625e44ba83690bbe033c3f989851a9e0c2c33b839f0aa936263f683e107d60fb41b28aa913f224d447d89cd0bd6343c3f989f716763622554c7ed07d60fb45544ddf838e0c32554c5e11aae354c6ad47938bee0bac32986511bbe261c48f88e312f20da42ef80cf0b26353c185830d08a20e5c1cf81c512ea1fcc4c287930fd62aa44c1897f0e8a1ae23c9c6510ca60fac3f38ddb103a1554409885b0a220b2c3c94ddf9bbe291a59dc2eb07422cea6efc5f70bc2355c6afcddf019e0d94328865305d6356c0388d5f0619377e1f586510ca6356e06785e106ca0bac687830d038e35f4016802b023120fe4a98003107e21043e289f49083177c66587ed07c20fac1f68d0f1ba620ec33c8677122e23cc0d287f31082244c2ad8812907f20fc523c7c113f120fe00185df107e1fac6ab8a46907f177c41f8d578132025433f4a479ba6194432985f705d6237c523822d072e355a116c3671ab608b241fc83f1ba70d9c6a7483f9a1e) (ReplayFast.packedGroup 6 0x29c0944e9d8022003c0068e9b8f8e22c274cc7c9112104561d981149d2f0fc407683309d2b116428584bc9d1f0044007800d1cdf1f0c45a4e4f823a12ec2af4afd804e008c73748418fe62bf214cc8c111860a6442088ba99ab1f0444848418022003c00688b510823a3c46b4841801a003c00888b506ba3a1445683e905e2009c01285e5019e0cbc4208cd5119e1d2c6a286b511361c4472748418022003c00688ad07d2009c012801f14f2210400188d117ae233a66ac30d03e622dc45980210022003c0068025035a074c0e888bd05be094436e87150e16231c44d845b0d02163c2c9869f1a9e34b466a4841819e0d741f482f1116e22cc1868bc70fd62aac198832f035a05ec63980e9146235e44204e8f804e008c008800f001a2f1c3248e8e9d2718c43e84e8b83ee0962743ce8711910a664618011001e003474588c311820fa417888b71166008c012831f06420d2c1ca87d5107637741c58c7115560cbc31688110532207220cc31f08320c82748c577191d3a3e73788909d173a2c4564d958c9e3652746c0f50b653a2e008800f001a362c59588d71d1318546044863900e218c1db4b098dba009c01286f116113a1e2f288a69d0b008c01283c906413a0e33388be98df0fb46374e818ece19743f74e7f8a12142c5bf4e7d8f2a103c33f4e7b8cba2a7273cc3a30fa539de0e983a9061139d65188e7387de31cc3f54e718022003c00686150c52302446b4e6f8c6e168a736c3e3065d39ae73587d08b1334f40e88589061939ae3de86930b1539a6186869d0b25399e3e888b49ccb00840128e5e9cc7128c4684e618dee07443504e5f85be095a72ec73d0d71396e3688e598dae1de41104e578d061a143fd4e5580ba0084012825304ae0a9c1724e538ec21e42728ce51003d23b616488ec9ca338b444d4e4f83fe2252726c6c501de330a725c45d08ae29023a4c64d18691d1e3a4874700cd39260ff8687066603cc4014e47872a0c82722c48d0ddf1bbc3624e43891e124451944b1889212c2325c5d70c9630ba720c1e90d6538fe16486fd0f2938f63508e3b8f720c2271cc1e90e921d1c18d831f02c6019a71bc3b31c6b1cdc3e94e338d0a0bb43de4e2d8d021b7c3b08e2d0d8138c60188e329c5b1d843f485351c6200c43f58e2d02fa1b7c340872b1be2202443f869f0a6a10e432684929c67204c7144e318ec21b7c340872b0f1e12d434f4e2f82a209c44094e2d853e30f2715c7bd06620cbc34380e901da0812714c5351c4f05f45184e2586620a7c1994e2381860bbc1854a998b3e16840b38a9894ab32d452a4e218d561ab42934e1f88e22e6a70ec015002e00d270dc659159d38663b886d29c2f0d9c69f4e1588a2166a498c477103d024e04c8093098e24c2709c6590fd138462b886009c1f02e40704269835e09a412c4e0d8de225fa705c0cf022d38260d981d69c0f033c08c4e05850a0b8a701c72b0f1d227e40c889f0e713806311862519d537fe2e888429bfb18545954dfb8996112423d4df99bd228c26fbc7e90ec228626fac4510182163a6f9c02b005e241c0e882309be3026404b87949bdf0fac6f6c7690fd51d5e3aa87569bd71d1401280270d7137a66bc87bc9bcf00c401685b49bcb202c01f4de3846a37861188293059d374e029888c9487290c4084dcf99ea288a07bc5d901ed344668889da9b8b1b043db85b09afb0dac6e64cd38bd2334a586c25d10762044491c62d0e621f4241dc62f10470e9c3ea48018aba17a46958d190cfa18bc41d46bf985a3464408425d874a045639987d28007337c3e681251246239c4b780030fee1fd420587871002208c32286530ca219344c98115131e179c3f5825d131232f41788331155a31cc6ee80e703ee28c440e885b1b9e17242418955108e1c0401d8caf01d2130c0ec84530ffd097632886530816248c473825d0eda28c440e888310b6373c4aa87010bce0dc401d8caf04661afc26184c50a1219bc3ea87d1074a1a7439c425d864a102c49188e712aa1c041b8803b04ba0a5c150823284bb20745e7885b109e373c68541159246239c4b787eb022a262465e82f1155a31cc6ee81ff03ee25544cc8d7d146a264208ac75f0816248c473896f161a26643b6899b04ba264431487d50fa20e941d381150bbe334208ac371022909762f785c10b86126c24f8101020622b46e4821905ae0fec12e82b890471fb4400c7870816248c473896f07da0fa41f5898910021914328864d0fce376c40e8bcf1326211c42d884f1b8a25541b885eb1046263c01d8dcf195e342c1198d9f1ba61a040ec83a504ee1f4a6e9c03b0d82120c24385c91986039c17c811901561ef26e7c2cf04e60e943e9482392de371449188e7161a26646cf8823132218a46e78d7c904717bc2e084830d821a044cb882313352c36492870916193716492896f0dba1c04376898f13322c362518b0d16e2172408088ac9003248c47388010bce30b46e8861b1b7f37144ca480192de263c6df87e91002371e1b889549003263c205880112a9370e119823104de0b3a400c92311ce17ac6168dd10c5a18a44c888010ed633ac1d287d30e521cdc5ee89969003248c47385eb185a3744316875f07d61e1c4cc87091b8e2ac429b8dc315721b4c4c981f30b6e044c118826f1001371e1f583ed163d22ae455876e9b87)) (q (ReplayFast.packedGroup 6 0x243602f88cf03a20044007800d1a7a36d439488d111621dc468486d3090607cc25e822f11bb154415d87ae88ab017c4678011001e003400f84550e560f6a229c4530d061a8a1edc00d0022003c1ed487191660bbc17687fa88ab0044007800d00be233c37a8deb0cce22b445881d10d4e1a8422984590f721a14184830d05ca0534007800d0022199c456805f119e22dc4598e3710221fec06188ba811f008c012808f118e290c56443db91620b963df88b4811f2314008800f001a0b941ed801f1caa225402f88cf08aa120c04788dd1cc6236a22ac027004213742a88e3f0ebe1d8436888d0811f2434464856f0022003c00683db003e017c4678299090623742da88d101ce12841a1808f08a90f6e1ed88c3118a003c00680110cce22b41cb82eb121a23246f58ae10615115646188c5001e00340088667115a0e5c172805f119e37ac010802507ba385c45e8257057610421edc2e5004e008c0108011001e003401283db063222b443888db148622bc22a808f0aca127c26e4455921a23244628deb053211541a1408f853210041ff808e94870b94008800f001a243446488c51bd6017c46782990042009437a845b148622f4129821711361a043fe8a5b0396074c5848ae1819e22ea438c3db001e0034008802500460c6445682e500be233c48688c9118a37ac14c80210ade2b8446386f5148622f41298217113612344384ae1921a23242b782e505322b8424185b510e2039c4688343068a087c2508401011d2b862d38027004217c426f487180be233c14c85b5183e1f760738ae087b71f0c1ed44558022003c00680e70fba229a1edc023004a017402d831f07b50b960118025159237ac008800f001a1b7402f88cf121a232446288b305ca235443888bd0e2a1c2c463889b08b61a0434f8a5b04ee072c58480c9019e0344631850d0a26115426387fb101600f2631c8b71166204c408880d0ff600f424384c2961322dc459858f0b261eec69685131a9a2042438c6dd00be233c45b88b30022003c00681d1148622bc384889b174a36d422e845716120bbc17687fb100621c418883a907562052438c05f119e115c22e81d1116e22cc06788711ada09cc11a4b0980be233c0e888b711660c3468680cf1ad9290e02f88cf03a222dc459845b14b6359469e87b70f721a1434185130b1e35346868a4285cb37ac008800f001a1b7402f88cf121a232446282990f0e0b9444a871903a20b241af822f1162224c0f9834108020ffc047877b18c50b963c38011001e003414c8b0911360b941a0805f1da2233a172c011001a003c3c38b091136017c467805d00420094172824d1da307cc61e4b0985320174010802516113b3e3148eab164b1eec5924ec987ce2912763cb5f172124360068011001e199c45388c50346243445a8afd1812224430a86490cf12436007800d002222b44628ec3121a2f8a761c011001e00343e288b09d5318a45bf4e67872a382e31487d49bd70d2c0118011001e003401288a706d22b22631c299068a1b6c07384830956232c60cc56f0b692c2610b8c3b05ca0932564c31f117d05be0b781710fd90b9615482e48fbf0acc11147dd8346382a1e1c2b50445017e01380250786234435c86b70e061f74011805f11862b243ef832100052b26008800f001a22d45848027004a2b2435c405f80ba017c3e387c30eb92c260128011001e00340118395064222b44588deb116a0e8c3e388928787009c0128c630022003c0068ec707862314008800f001a008c0128ec287872c2446a83c311a52c263ee8c1908163aa401380250ec2000c7338b0918c61e3a733c011001e00343ee88951d52009c01282bf18c61e4260cc299004600941b9831e96130a6419288b711661fac55787e902fa21aa3eec7dd16112f5e30a87d08fbb0044006800f004e009460486150d721ca43ee8e6696130044006800f17ae226c76488cd1d0e3b3c4568ed3003e2c2460c87131192231c0138025114e033c7684ed385320ddc3888e649da31d84631829906ee00840128ed1049a07cc361878f0d8e1edc25a858e9da30aec7294e878022003c00685cb18263a1a767c29900460094766c375063d3b26008800d001e008c0128ec91d870e5419088ad075a3b0a764c027004a318c7644ecb836e06b41844ec9802200340078ec78fa63b0e45a8deb11a52f5e013802517ad397638186b69c8f22fc01180251c8d230633f852f0abd0f0e01380251cb90dee011802507860c8214cc37b11820a641f188c486f73b0c1bd4ec5895e171a761c299118a0d5c4604ec18c3e1f521bdc37b117e0a6446280230022003c006802506420e5420981a3114d3afe2b8861f0b193af62ae87949a1b0ea46864ebb87520c2413784109d73192456f4eb79092075a75ac5350d813ace3148be286f70dec45d4eb1875a10426a6c3ab1a993ab632e84890b610f7e341880286f70044007800d11820bec14c837b05d223141a68021004a17ac0d18ead116a0f7c197841503e60aec12688950452047406788d715fa3024448861518410f7e006800f00223ab445a88c1053223141ef87c311253abe3238c8e9d5b230414c88c5075a0f8c6464eab875a2c8a14cce9d05313aa601380250dba1ada438c871101600fc067845e9d4f0fc41988ea582f61fb2751c7351a7a3a8628787d09d3f) (q (ReplayFast.packedGroup 6 0x294e34a8e3a94870fa451d832f0ebe2bba453c91d002a005c00988a6869b0ba41a6832e8f2727fc3c989bc9483135c5874935858e2912480c439126900360068a5491ab003470e4757801a1d5a3a3c00d0e8d234e0068e3891a3003454c48cf801a3552465c00d1a9523260068d66918b00346554085801a0212461c00d1931020e0068082806b003401a4087801a021a01bc00d006d22fe0068ca48073003401c48bb801a240231dc00d0c751d6e006875a8e8700343a148b7801a30723a9c00d0ea50f2e00683ca916700345294067801a019a406c0cf03460044310811d1aee203402048ad86de372a44ac159027521c63958a588fc309f412f44218bbe1632172c3c908420b9237cc15d086112de0f7832088ab05840d4437b8c922f1a172c15d06390a661a98bac832f14bc713408f8722017e0da820880bb16d429a85b280b707f46b186c2804b1db43614023839e0724520402186ee0fd461d401183960bb4186400f86ee0d1a006ce871176023c14c805f117e0dcc4628025032e008c1bd88c3096e37ac008800f001a0dd444a8021116e22cc1f08aab0fd6104414b8809059222aa012c08f0532017c45f8373118a008c1bd88c3096e37ac5ae40238022003c006808f0532017c45f83731162017402d8023004a0c843e383d6833b1cdc1d787d280bf0674469800d0022003c172840b05f60084468808f146e017c46782990022003c006872b11aa22c43b8838107b71c2c55d419d8022003c00688cd033a0f6a18cc7bf116106766f58011001e0034047829906ee0c6444a41538df2290a010c00d0022003c14c808f00420dd44568455118a229c0a988c900be233c6f58227019e18840ce8b23072e224c7558e8e833b033c02f88cf116e1eec2c7845d08b6115c438880b102201040ce811c8c430ea40e9831082a70034008800f1d8622444538455118a3a24610402781ce0d22010c15311960044007800d112a1154462805f119e009c01087e10b0615bc45385f1034618844578ac90b62313c33e4ac982a6193446547e1801a004400788d702a6232c22a87e111222bf445a8011001e003446288a71ce224363268b908fc30044007800d118a009c01186471d8e229a379c2c3039e08ba310c6e5091a116c5f3415382a61f24008800f001a11544628deb1186229c25b8d9682a711544628e9d1186054c25bc3971c8d054e008800f001a22544488e9d11861bcc22a88c51bd61f8445f815304e60f8420841538022003c006889511223a740a98455096e23242b886170b1512de02e805b004e008c012862082a7230c379805f119e1a046f58011001e003434e87e1117e054c17b81f90f7a15c425b88d7159222ba3f0c05f1a7e233a0a9c8c308aa231402f88cf0d02017402d802700460044007800d004a229c0a988d70c43168c19087e107ad054e02f88cf116e22cc2b8845d08ae1ef417c8803102a1884091819d019a054a379c011001e003422a88c5116e22cc56d86590cb62f4c3b688b114621bcc17248e18762231e31287d48de7017c46786e508aa231434088b70fa6238434f87d10762143c4094455811e37ac14c837306ee11522c4c65b0fd91156008800f001a22b444a8319116a1efc469431980be233c008800f001a23e474d8892847f040c1a4408f80be233c11f8455011e0044007800d0632231c38a870d1ca10c66008800f001a225402f88cf121a007c379823f0e5611542598deb116e008c0128bbb0fa60e540a88319115a38dc7518e611a7a014c3dc868310ee162422f490d8022003c00688950f0e08fc047840b1bd60a64008800f001a243444983f5068207cc5848ae111592c26011802507760c62570c05f119e1bdc45b81d11d4638dc63b822f1032217c1678297052a1faa486c23f00be233c6f588f91d0508fe0478011001e003445a8e85047e1f0c4618003118f017c467829900420044007800d004a243211fc08f001e00340088e8508aa37ac14c88c7047e0f741fa88c300061c54386801f14f2226a11fc05b03520044006800f114e3a14456829906860d0408387c3118608fc46b8ac98bde304a11fc2eb00062c8c11f8bbe918f023c007800d00223a14456829907fa0d0c07381031196318c6b488c88ccf360c2e0445588aa017c46788c71192116c008800f001a023c33388b51d0a22b466a857115c2163a333c011001e003446987c5112215c430f858a88ab1154008800f001a023c14c8667115a2b2460483dd07ea230c3f6864916113026008800d001e229c33388c70532016c1a18341020606a468688b515fa302444886150c921f0c69588c311aa337c3f98c4a9a1b1f343d483951d121f523d4c42f08561ea43fa4c63801a003c0088bc51122318c3e4889295930044007800d11962b240738d0d178a3a62686c00f001a004433388ad1186318e008800f001a2f14584c89115fa30246fe88b495930a645538342948707445fa87b914b522f60c0843288ab023c02f88cf05320084008800f001a009422a88bd121b094c10b8e6503e6226c61e801e88ab008c0128ac9118e11546f5805f119e1bd4047890d00be233c0e882fb1486234a25bc6f5096d290e0068011001e017c46788c7044e1bd414c8a4311362c241a081f3096f307c25b823096130a641fa80031185290e46387710da607cc118803b1175) (ReplayFast.packedGroup 6 0x9c43c84af186ee30ea549c5391b1d29a646c809107ca0f9c5184a6583c60c82517c3e5156d24363e4893e91170e743e9487d8f8a24fa297c52f0a721e3a3f7c76914611a2e3838a2e8b5b1bf45c245a5957624822cec31f017222da2acc1990cf114c613984108a170d24120834280ab18dc02a44b18122205446c84b103f2200a258c8d9012220544088803104a0bb412d81ba890b374c2af42bf9116157a0fac5d9164d072630f87d083630ba41758bb3124d04462e88c18821f043c2ed891c821f0724499810f0c9a3392087c4b10dba2a4c0d88947021e1c1c4908af502221c0c4a681c912662364048807f00fa020428580c1014a2474077803b0c9a2a74242884f057e200c6e481f50196033c40e8d0b126e0b145f985a5102211442ac8d46890b1934242450b8c9a12c436e8a930362251c087870712422bd40888703129a1a340e4893311b201fc03e8081090a0afc6e4850b10061a2c2bd80af0f790afe427892701ce236448e80eb0076200c0fa8d0b059224bc54f8a8a83eb0afc0fa82328a170bb46ef44858362251c258810f0e0e248457a81c9126606c44a384b1021e1c0c4a68a9d0e0e248436e8a9311b2024448e80ef00762f3c3b482bf0fde0a7c119411196822a4a087ca9316822a4c24285ad0af215ec3dd87b70362251c25886dd128621f432681c91266043c49b87ed0fd20a8c0bc807f00fa020449381111b92142c2988767097a2534228870b0b3a248406087e28a1723640488a31179e1ffc41981cb01ee1a8c1b48451002203042ce44858362251c4a1864d039224cc54987ed0fd20a8c3af817911b2024403f807d01023ab42d88a31179e120c242850b124e044436d8dc9042e38cc490880306ce074405282ef0619142e46c840f81e60ca46f441118362251c25886dd128619340e489331526043c49b87ed07ba039c1a48343151607cc10b834b125e248448e890d007608cc060840f0239043e073856f08b63ab42c5858f1a56053c492891d022203c4077810f124e131c28588d901221fb43f483dd05460d245458a3103e6085c49788130de62482258c1c9126606c44a38a930962169c0408a65128621f437a864d14d224dc3f4875f0da22bc42564a6991b202442b7845b0b62162c2c78483090a053c6d7891d01e2043c49384c70a161b5c0f982171242008c1184a65839206c44a38a650c9a1fa43af8a6914f6169c04084ad0da129a649b856f14d129965328951039224cc050809f0c2a1f44394864d0fd21d7c3d78bf3129929965328745129529960e481b1128e12c403f807d01021ac43598451038a2fd46e48d2b126e2994060830d05d62e52695c56f0b1e033c48e4bf58d66071435884b11266016472081e312421c045fa84790892247401d823103e61b5a5fac46f111e0374532c59f14ca01525f9c6150c9a2eba5e6c37100760462549c07f00fa02045e28a6b904224fa3f1c36717e907260d8894711b2028404d84b30fc6250c3268a6b0dba1c343848921129a2a4c2db85b30fd2120c3db857b0af21d9c26d849508a221ec35181c90ffd2a4e0d887e3152629aa57ac37112392a4e48e80e7128e19344a180a1013603c407780eb124e2bd454984da95eb1b3457a4a938e1225344a586dd08a21fa446c80910ed21d9c5188d790d3e1cac3df895094d706c43f1864d1286251c46c80a1013e026c04884e109c6120c22885b10b6e1edc2bd857901ce1fa43f6875f07ba0a8c0bc891d185e249c1a4821712421bdc34f86a30e5207243d787ff129a1d9c51847e38362251c050809b0e0a29ac2708937090615bc32685b089632ca448e41b18b4e028404d84b10c9a17540d887e312662fcc49b856f0b62120c270870f174625323f1c8d90142027c048848d164e16dc6e287b70af615e43af87610ed61fb4362894d129605e439e8cc3179a1eba0d8c5d5128606c430a87e3152625425f9c6bb0b4e2fcc3878475129a2f0c3b08dc489631aec050809b01021b7437584b1126506c632685d5123a250c6958e150dc21a0446c809100fe01f4040869f0d4609dc0d8893f0f8225445b38e2d185a1cd46c68aa50eda014c409888d146205e40b78c311a7f157c33e41b18d022364048857715362f145ed87bd0b620a8c07780eb0362390a695c07f00fa020449b856f0b622f0c228858b0c52185c4a88d0d8f8224fa549c64d11b2024461687d116ce363455287370e6a1db46ca8a44921b24742cf8615121912c627084b109c50a961fa837300c2337c0ab815d072610ac3e382a515260c6a66fc3730639335616f87ac91fb1eec47e47df868a1f7c1a14cc582ca2c3c655c01b01c5326618f831b02c63262652c31f06361acc35b81630a463266146806698c719343f485b10a6e125262bc2951bd9313e3e887d50e620e9c4084c4b9b8a16c42db876b0f6e15e42bd8e4c983b0adc204808b0f05304e292816700cd24e62be893882ab184c3e4817f02aa04ea604c2f70f792efe32485df17b6162c22e845b1c221fb46a9867702ea0a8c62b4bad8c0e17fc0ba814519892d763f285a30d5e0c825adc70b042a1b4a584c73516b5214e1d183b307e6214c40845539a3219dc33c85530292291257ec927002a004c00b88b895df1fcc16f87b495c31f54564c67108252a663f58aab02de0a5c5184a558da61b4424e821d0071))))) (q (q (q (ReplayFast.packedGroup 6 0xa541664331988e24fa128c629177506c600c81bd116d032e632858a813b0ba4199408f8d0a359a03cc07f00fa02045738dc900f21b7437086f5167a251c4998927123a2ca4174808f173e24dc04e833107d22ec204ec0e701e229b449d408f80f2247459e89270de2253437a89330dc2251c37b89210dba027c04d81c516d209440f98b3901e224ec5f78ab880f3020403f807d15ce37242238091123a0da403c892103a2023c3db87bb1cc21a8c184830d173e09e4288843d0196014c40c8bd510ee217c4a8845f0e5600ec6f08cae811f023c4a3808100fe01f45738dc900f224840e888d9012202744a88c771c6e3a8c719881503621ee41778e6110061cac229894d180e24ca0d8c091010201fc03e8ae71b9224741b4809d12a238dc63b807912423a8c40a8e3303a2236418687bd01860f7a04ec08100fe01f45738dc900f204945ca408f810201fc03e8ae71b9201e4092892b16ae023c040807f00fa2b9c6e4807912422e940e88db50a221a0448e85eb11b2024463b8e371c5a38cc3de881100a60bbc3fd888d0872114c360876b19f2157c0cc86530cf9023e040807f00fa2b9c6e4807912422e940e88db50a2224741b4868100b604943dd843d06120c3413c80cb018612c203cc08100fe01f45738dc9088e24bc46c809100f231bc0d8808f0976249c04e8951110a332440e409d86ee027c04e886d0fda1fa41ee876108661fcc4a6486d80fe01f404086491a1912ee03c808100fe01f45738dc905d6023c34087bd088e24bc0d8891d06d22cec63788d901220fa45e38a3b06622ab43248c73166e28c421e883910aa1a8c0b982690721023e223892f00f206c448e808100fe01f45738dc906d22cec63782eb044e236404889470976249c1f48bc714760cc4556864918e628c45e78839109e05cc04744bb888e24bc03c81b118de020403f807d15ce3724175891d06d21a3446c809f0136024402b837716362d84386870b038a07c4499894d061a114c0d58def018628ca0d8c09f013619445678bc70fd2251c493876716361c2c4a64079810201fc03e8ae71b9224742f58447125e027c04e809112561f0c4a88c771c6e06c403b80790ca22aac5588d53159e1fa41ee862d128e1d7c29b876710322534436870b07e62fc461787d312760e5455c842b0da624cc0f98dd702262ce20d8c08100fe01f45738dc9123a17ac1b487c312a238dc63b8227088e24bc46c809103622f0439a80531032204c4468851176e249c1bb83f5172630ec1ca894714a6332451881990ca619f43f6855f1b7612ec25c86a30d8a072c1034cc98eda1fac14f8d8e976f0da446c8091176d2f0663b836911b202443e987d1072a18b45c98813124e2ede1748e971ce906c6040807f00fa2b9c6e4836912a238dc63b8447125e236404f809d01221e1c3958bbb0fea1f4c316839510262e4c218892703623a5c5a08a309727027c04e837707ea10aa5a5c3a51c692cf6223892f013e026c36e86f70dc22f02573c07d00fe02045ea895115ce186c5354ae7888e24bc2d28bd512a21f443ea87350e6e0e544a58d5315ce0d2c1b98927176231c446c8091107628ec178881118e62072573c447125e027c04e807f00fa020421583dd0fda29a6324887c947b1f0c3ec8a5e8aab006c07044478b4a15544a386e10d0224740d18ae70d3e28f42878446947b15544a386e1123a0dbc0d18ae714b22cf46e5876d0ed61d8446c8091147a194c3f3807b103a1054209885f10220b340a68b4a947b15544a386e1123a0dbc0d18ae714b22cf46e5876d0ed623640488a3d14d2204251ec555128e1a043708ae70d3e24741b78dcb0eda1dac3b088d9012234a451e81a30cfa33247274ae78aaa251c48e81a306de372c3b0894d0eda1dac3af840b11b2028404f80910e521bcc3d887f70f9a1e3439d889914d334a440e478d84e609e420b46f38a26143433f45559b962e4c2d2855507ca0a5c20a81a3123916962f5891c8aab155449d86f3172635dc6e5875f0b4a23640488bb70fda2aac322865300f6217c2e185c1123a039c25181a3023624cc20a841300761e3439fc27105991bce48e855512761bcc49985cb1aee372c3af85a5064a102c0d1836f0f1a253439f870b124200ec08e811b014a34a46d18a6907ca2b9a6d1c6511b5534a63298c8387ce1fb2534c8d9012234a23c6c1a31aee372c3af88d901221d9c3b4855d190619f433f86db0ca61f9c2418a31082a104c74a8e2e8de735dc6e5875f0b4a236404884a3157235fc2f786db0e1a253449b891d03e624843b3876906de0b246d986f3045e0f9c6d145559aee372c3af85a511b202442d3864d0baa043c6e9894d0ece1da46ef891d03460dbc5c885f10cfa160c2ad878d0f12105c20a815107ce29a42aa887304ea30fa6efc5a7096617ca6e9c10f0b4e372c3af840b0e7e1c242f9473f8e7e252a2d2c6dd0dee16926e5cbb70fd5363e34086c29ad30d8476745cd8b9a35a26c1c72f102135de4a5807d00fe02044938eb910f935b63fb87b08e7f028404f87b30f5e1cfc3fb4d67835a1a826aac7690f29352e0a584129a5718943118812990707cc10b892100762e3260cc7ed02f216ca5fac3b117e718cc3ea4bb3875e1f4c1398416926b0d5c19a42c1858224d25c2c6b10d72091c38e4b418ed2320a57ac7330fa6) (ReplayFast.packedGroup 6 0x2e5e37081d314b209e41844b958e121ddc25086d497272a6c5074b6d8d021b8434f4b69921e244c483873d0e4d2d8601386390c6a019a5adc5490a9a2dca5abc0270c761d725a8c02703d2390435b852319312cfe0908b3d8f720cca59dc027002e36e2474c027068a1b5c47486d2965f170c594c0b902092c9615a82208ddf19345b3862918e236343b68677185a1f543e88a311cfe09e440944f9804e11d46ce86b10d6e2464292828b00cd04860ff86ee818f150c22684f8816f204c3ff80c7024202da533c70d14cd2c8e0808348964307746544aff8036041a566cbdb0c2e15c43b08bbe9263061c4984ab98e061b4a559c7050da529ae370899894bf127c2e04a4386ba262251ec39d1d8125461d782c7082105de30285ff02ee3a7a4a6c0ff01050cde1f482f1066d252e716899c928f084c5894943843e1b4a49fc7ed0fd217fc1518533163d24ee4c582f1131124de4e081d112e524ce4e3872b138124c605e813a925f009c00988d4924f249c4f9491d8d022472495c68117f9249e4cc892193aa35a44b3491d8d821b9436f898491db084c1a048b5804e005400b8013116923a60c68a4e91970ad403cc02700f1226e1788a4290a70eb4429488f85f6223a3a4c40b0e9121c61b48b228f031b7c438477f8efe02343c04853876a214a447c22700051fe63768b9c8fe300c472147ef85f6000a0d2c02f1985025604a81a48fc31d3449845d38ba6376235ac701195d16963728dd4832f1de45ad40998132065a25dc0311c5106e613681b886630ab46b7410f837e1f8204fc4df0a7a138a04dc027002a004c00b889a8123009c00a8013002e2332040caff00ff009c0098017002a22ea03ec027156501e600a88ca80af27e42e68a04804f01e44a180911266015c01340558c561632013c05509760cc4394809f126e18a4040807f00fa009c5dc8dc880ab024449980791286026c490871300aa24dc3f7809e80ab020403f807d004e37245cb892f013624842d28951010201fc03e805500f2250c04889330e26177c040807f00fa009c6e4810f038a1adc2288bb51239043e087891c8b4b177c03c8943012224cc389808100fe01f40138dc9066218a439485a50fe2249c174891d010201fc03e80271b9201e44a180cf173e164c0e284510d691fc6040807f00fa009c6e48b2b12562cb45c945a58c52020403f807d004e3724595892b165a2cba087c08100fe01f40138dc9164a2e7a04fc091126601e456389428137009c11380031761016623a85a2804f009c59080270696024449980791286027c04d81e90e26095a013c02700f2250c048893300af1c14387807d00fe02044a3894d0ec22f6c5354027812224cc03c8943004e24ec087805708ea17c202bc07914be250a013c0791286009c49780570d66078c04889330d6211a44478e41124201fc02c8927044216944a381ff12961f1c49585b587d22ab22d2c09114ce24ca02cc027125e0244499807912860dcc08089150fbe0f7425187f106c9015e02b805916522ae451e875c804f009c25dcb6d12a1009e2d280791286024449983310e52009c358845108ea12ec49b4027804e249c03c8943012224cc389870f124225344768bb080ab185c68640278b4a01e44a180911266009c23a805512a20cc439486b10e261c3c490894d0592252c3e3892b073a23a202ac079128602444998475081601543f786b10e261c3c490894d123a0b240d18417072a1fe43f24027804e254449b862917d512ee314807f00fa02042c58a970ae212ea013c93700f2250c0488933159a1c4c38787051242253416487ef16a224fc0138b3d1bea1ae2013c079128602444998705128e1c4c490870f129a0b2403f86ad03c6088c49d891d0be236cc5e183dd004e16d249fcb511242102c03c8943012224cc03f807d010201643e0893f0c2e16342c580c108a22cf40f18b3b0936113c3df84fc967b0c841ca88e991d2247259dc07f00fa223c11187c30202101c1a44acd926e01e44a1807f00fa02045a887c1127e185c2c5845114bf1fbc358490d8032078c45b487d8182164a050c61b152d02460488a5f12a20cc44868b290142027c03f807d01021fdc3d88bf90ebe1e145ed887c94d31d7c5b34a5f81222db449749258e223902486c90d129904960cd8b3e81230494492890d129a02443f987c314bd02464a880911295236641d8cea812301e44a1890d129a2b344a385e706622364048807f00fa020453487e90eda1f1449f861b0faa19e413c816f0aa529a603f807d010229a254ec6490c3619da486c5e700fe01f4040855d17aa254454e8330824b04945ea89508fdf2ae44a541258662179c46c809118ee04944a6855d0e621ccc37d8a530fde2044329881d0963315c6aa412589620bec0928bb089630cc439480791286028404f807f00fa020438887af0ebe2f6c49f8bfb121a12c255cc07912861ca43a28ab8967319342db4b3780320382594c07912861ca43a58ab895cf22dc2ce80190fbd2ae61988950953b1cc4399894b14d21fbe52988d9012230b433e87e9102605bc3f74a538ca22a72486c0791286027c04d8707163523b61ce88ec910b1944567486d83d20de418d434d87c60d32410c27504e208ba25dc90d12550cc6410807f00fa020419844b1924e28ec5fb4447841e0d021efc413082e)) (q (ReplayFast.packedGroup 6 0x35b23bfc99b138a28846488e78896f135428d8568803f004c00f41898f921f0425b8eeb16b60f542a28e950312183c77784d7120a153c30785c10312101c2048edb195e1dfc365870d1dea3bcc1a24ef586e628840018c9116a626ea482c0170026241423f4caf880e102438a8edf06e632ba74ac3d51d293b6e05d8eda9de702f40834e8f99221f4a25bcb5b05660adc36d84b70e2e135c7474c5598aa1fb2747c2b3056e1b6c1ee8a851d13170477144b796b60acc15b86db01120f7425b86dd08a20f5474487151dde3a3a778c9e70bc627d2744ce8914250d7e1af89869ddf11f4240801b120912de21184b69dd7135428d8480896f12dc2018eeb16b60acc15b86db01120f543098eed0e2a0de423e831d00363b6a776c6dd08a23bac60682b70e36135420f831b142607143514eeb85520adc1e2841d0a361ec225bc2b3056e1f04154808907aa15141ee83fb1dd6018c0328ee91d1e04ec49880bb14fa12da775c7c1090213546b64ee980c601941eb4b5b8996112423e45458f92151474d8015055e01f45ad86ad03853b9e50e8ee594f2288a74dc19103123b943094b5b8f8a2d6c0448e9b09ae00642a28c0b0846184c76d859e9d3715146058089003a006474d847a9dc332445104b5b8a8a3b843568b5b1dcb1f146054ee38fda1fac73287611ce13b862a28ee1099611441ea8eb116b61f1400a82b7002a086c0e286dd1d093b8600e847d08f21ab428b8b5b96b63ac60c881890c252d6e00a807d055e070a2a2c7c90a8a3ac426b84cb08ea11c43e2808b011a1024203808b0032167c76d8b5b1dba3b8c3308ee11dad3b8e2cf8edd0b823b8476f87189dc300641078377020e0d1276fc7151dad3b7676980df03be019a5adcb7316b6151c3094edb82ae04ea758c08b0f92023420484070a8a3ac435684771da61f14045808d08123b542038dcb17df01145f74dcb8e223b5a5f7c71d17de0ddc0e18dcb04993b6600189c89daf000c4e24ed5811a022c00c87c5043a070c5ad826300c204ec30985430a8e2dca758c08b0f92007400c83dd08f6018c28b813b1d1d3a761758ad48a8b00741ee8e9d09d2150c27a854508f2135c2e08e629d5727dc2b78a029d3b1f2474e808b011a10241ee8eab1d6219843e28e629da70f14768c37306353b3e4de856f13753ab600e847917de3ab2758ceb10116007400c87c50c261dfc09d806308f2132c26a854e9d8f007400c86130276018c23c8ec389ae132c2e04eb18d5a023400e87c50e0a087423c8ead838601941314eab8f923a7400e870f08f2022c00c8e9a9d3f18a44f84e9d8f92022c1ea8019003a11fc74dc06302763a561ee8e8f950a184a744cc0d0d46266c0e889828847191454f441f8846107c3d84e879292243c4eb8a99133536964eb8da512d13a1660686a314253a0e1708d6c9cff19345024e758c9a27f2738c64d13fd39963268a02981b30345094e63954a280272ac6cd0385394651b8e2b8fa218a44e64d399c561ef41f78d389c9f1cd413c8a449c9b018c03283d89b1f1b846c74e4783d20de41914e4385be1c2c12a4e3988ca137428a844e9c6b08446f54e2f8da21b6c38382209c531c1c3694ce986da33a2713c2b30441388638284f8993b261c4b68c9d14453876261803b12d93856009821f1645384e19f86da9c0320dc0944a5f8bde297a6fec21714cd37d625480389bdb0e041a24deb8e0e1b5a6f4c6db0eee1de400a4de182060ff41a44dab89560ff41fd8daa9bbf12a436d4dd986ee2bea6ebc21706ee1c2c4748af0992728d42f7853f1925375615487b09ba733cc356859c9adf08745b886db0a9a374c619818f125e35bc65481e30e3d374e2a68191056e00526e5c2d904c536e61fe807d06e60fec49783449b5700546b34da3867e35bc36d4d9d8efa1dec4974d77838a2fa26b7c7770ef224ba143c7b30f560a1c1704849909220526b4c3751875359e25484ab002600e246dc0170026005446d4d55843e233c2e440fb814a03ea695c4e70a9e146c2274d0d86ea23b267ec8b701c601840f74be986e22fa2040c6d3043e020267cc28305c5330e2f9859e995f0c7c18e88f11c420f125dfc1eb177e1ae25b7c5df16dd2ea615382e2966b175432686290faa2ea455243c5878e0f140334a99875a3ac42098a3717c609cc54c814b166932961ba8bbe993332644ad835712ad32661b7835d134531964b4836f13ad309610780369827087c1a04c0783ba1ada5fec1db06352fe63698cfd0dad2fde6f78bf717f22fee3b38e1297f30fb412e8e01103a313a5fbcdef04ba1fb4555865b103a28c46958c4e97e3023465486db0da61c142564bef843a083c38e43bd877e0ef40334beb8e0a02025eac3f5068107d632a81f4963f1fac5558b1e8a6309e4298435586aa0bcc0fb8e6c97872f0c4bf86ed14212f0e37086f713012f0650b86f7130d009e0138c12977f009c64c4bb9804e3292006c0270019235601388d48eaf009c3ab4747804e1d1a469c02711a5234601388d0919f009c46748c9804e2322462c0271189005601380148027009c0094017804e005a31dc0270c751d6e013875a976f009c6124743804e1d0a3a9c0270ea50f2e01383ca94af009c52b48b3804e22ca021c027008501160138044949f009c5274067804e019a5dac27910c52ec62b985750409) (ReplayFast.packedGroup 6 0x267a743cc0d193230d474387e719461b044e14f239dae0dfc18e4f219d8611ec0318d9b0a42184c498850b1b3611ec38d80630a42184c49885c90d9a0d2278fc1d1133d3c7600c81ee9e33022c6054f1198363c120acc7c902b13b9e4fa854514013a264d68353132d3076388871508f52dfe0c6892e82b31f140ac4af98a8a2412520c595148122de5958f10915b2d9c4de42b386b629220acc2b30c1205622e7c9f90ade281219dc1670c850ace1598159115a006c224846908de3c6419d440393761fbc4c8433b8f821ab4228833b08061f0430a83dd1dcd100e30a84510e0e10642e4818d080630745bb807d0db5100e2288615080610662e789050fde26445bf898e88070f7457c433b8c2a059c19d841908050cee78d8e890b920cec45b4f1b81c60c8278cc8ad02b21f04159846f0d5a398e29087111cc53c56595899a8833038c20c45cf937626e478a85cf13793a2659689f913d628145bfc5cf16fd398e3218ed702cf05940b348ad856605647318f190c6e16542cc84750d5a18541ee88ad0e3a3c6c5bb84af1d112dde0458b769e373b3477348ad8b321ab438388ad0806106476b48ad8e0e166435685211dae00344564f1982b2398c2cc82b30d5a1c4476b8f190832100a78cced70a4200342cc8ed7115b18dc30a83dd06420e544564f17878a391a731c159161e29042658e629e2b26ec767858a9dcf3b9c3f5899b165639120b3c16706413c4e1ce89cc85671f141594f11940a2ba44da4f0f87460e744c64f0d93822a5c4e94f0b8b82135c29084810b2a1702780c3c506390ace1ee8a850565375615b8dd4856705642908dfb05661654731c5c11cc53bb67428ed69dd729fc3d88283050a0b6c1908ed69dbf19345004b77811a10225adc5d51409108e7708422915b1f544ed88ad12d90ace3e082b2896f2dfc4f842b387ba2a1422881590a420f545ad8eeb1616120426b82b30b8218546e584b707ba1c2453f854f002e303475883fd136227144fa8b7714013ac660d87d485670564290848109ae2d6c2e084510c2a0acc6e5c9f9140a15162b785d10b150ace0ac8615056612de77087d08567056429082b716b60acc36d82a909023bac38a87b10fee3bb476f44238fa228820acc7c502b1062635189c1178e26b20acc7c90f820f7454281890d5a056421184770a8a11bc25b8dcb1e0210240428bab011a302c1ee8613023e3bd43838eb09e030f747808f098fd63c1e50c8761143d3c063568477001a1c1c76b4dcb8312108c0ac86ad07ba372c5428f0097570f145d54f01896e10240468c0b07ba3a6c3098597023e10647804dcb87ba2a146e5400d86e6003418d42af93ce260c50c8a01055e25a2782c7d51e0718a44fa4c9d8fde2712211c18902b2327421184b70812023460586ad07ba184c76d84191816184c08f8f01933630444e28ad514413bfe3c1807e993b108c64e8e6387ba398a77cc5d90ba2277277aced913363a744e24c9d83121ab425b81590a8a368c1fd83dd193a372c7618eb1023e184c779c517089611e2758cee70fd6266c74e8e4593861d844e34ded820200d42fa84490b81372e0c486ad096e05646e58da39da60dcc28b831f1db6184a64ec4b707ba359c57cc5c914fb0cfc57c479393521e4c4bd43d3878a0c82147c0dd01b60f4c1478066920b26f43f7899282b3108c0ac42af891a2f9a0acc4b7080e0234605854505520abc15982b70806062435683dd0c261f0476d81590b3e11bc23a8477010a02f409a834500ce0d2c147839507a629f42f985cb0dba172448284831b4632744f54da3938a275c65fcae115b52da676789bd191e256225bc08b18163ac20acc403031215141ee8407011a0acc60586131db6056400d80bd068a398c35685c9099611e42578ee90e0e0c841c04159880e023460586131db60aa415782b3056e1ab422880850276112423481590db60c8425b83dd1dc6101c15984030e223bcc6f644b78db6100c34683dd0b8217242e5833b008a093436e871d0f0e12dc4e489f913b625b44cf82eb072e21c225bccbf0126266c5b48a9913ad06263e48188883b07fc72241898f82062425b854507ba3bd46d18ef908122a1420e4ef988463be277ec93713153be61fd84b707ba3bf47718ef909ae1c5a77ec3fb096e0f744e28efd0c263a6c26b871f042e376449780bd010e112457c4efd9816112c6cd80870e1a3bec47a80029df70dcc76b4e9b8c263b6c2cf4e8586e623c26d1c4b71b463a6c2044da39dea06242a283dd150a12dc6d18e850b3e135c2f94e859db6184c605844b1b36021c06e8ede9b470fec22886dd1b463be426b85970e36011416f8377181a0f7474281c5049a07cc03c833f0b920c7c24184a500721b1405f89c3143a266408f8e9c9df3170c2e0892f0202129401c4da39ace368c2e44ef7899635b277ac4b7080e3a6e211841c995f1c2477a44b781163a6a20ec1890a8a023404482b70566302c3098edb0b3e107425b8cae9deb35b436d44b79816184c76d859f09ae1c7c6a184b71d2b0de418e83951d1d32be26b8caf080535b622484ac995f1c5c38f86db089200e405e8ab50efd12de64889c5083f39e44cd441d8312022476d859f05520acc15b808d195e135c22886dd096e1ec420f841d063a3b5c3858e85038a01141264caf85520adc0468905896e))) (q (q (ReplayFast.packedGroup 6 0x20c72a85c8844b135c0458c0b01121ab43828473044a3ab43fa8e0b1e4e1914595cb2b0fd13c9e3098b11027205fc0338083086209ec0e14ead88a23c9c79b44d781121ab426b87131d5a020c07e850a89af022435684d71e7e11e47568063010604e407e80bf1516039279fc6ad08e63cf67698ed689af022c60580890d5a135c75680830272184c3318c1c89af114426b84cb0e0a3cdc33185c084931ea412484309a030bc41ad8d00801f00d401b800e9e7719344de4d519aa2276254cc36315313ce61ba831a9c170e5423a871308e60f142018e0b1db13cde5128ee31e6a0f844e489bb166a26f279ac9cd13b63aa44e74f33871605d40954bdf93722f7c4e14f31931e2f7c4cc4f2f8f2a09cc3c74dad871e36b41c64f2d944628745028bdf13d53cae1d689b68df3058c37c4f258c5227b2070c7c101c1075642481d4843701fc10d88ba96d32da44d04ef7817200d2070c7c501c13a561bc831e9c2b0d4c1b48956965718343b089b316532f1c4e3460d93862f1c4d743d5938e2cac4ce420d8272020a070c0e102b20f54306820c95e73c1c2d587ea91ab079418d424795e61b6a106c719048e135c265870d0b3e3a542e08a610cc6198470a80b911aa08345948645162611f274acee3138a0fa41f08e95184a26bc26a89ad1c5a26ca612c50b162602e46124e9593aa1d244ed8d9b9c5a2762123c2470c8a288438b8d439dc227146508af11ad23c3c3e9424788f6018c38b8d9b0e32184c4988ef70b2e350c3bf8e951dd20c7412383209def184c2cf8e9b0b8602ec04580891dee020c3c182110db52c2e32288f59e0e1fa238cc9f514423b845a9460d8c2a108a1eac0e102b23b5c1ea871f0996135c38c860d0c12167c06e8e8715221b2c2a6834906821e0c01a8315195118361ea871f0996135c38c8ec31616166430688f51e331d7c76f87e883bf077c0e1827f064123d636d8f1911ea02fc19e8efc9e332a4477ecedf0f252c2e2cf80df01ba3a1c54886cb069224c40838f190c252a465b988ba87ab1c6477e86cb0ebe11fc5858a9100c60f5438f84cb0e32184c49883491d0d3bf676b871f0996135c2288efd1e4a006470a8f2994423c0c7734f2588fe018c0714efd8e321c7c265847f1e4a006477e4f278cc63b0a792c0650e3e132c38c81ef06423ba47428e869dfb1b6c77088bb037a0c84626cc4d144103863e280e09ddb26dc1f189a09c9b11542184de9800637a270ec3a3071d38562e280b9117d37a64e089731dfa36d44e14c119db60c82593ca05143a2c9c4f5493b982224ea60eca011e462a9210cc343068200d410c892e81c31f040704a7f87d2269a120c92f06850626322879281c3062432281590dba038426b87090e2a1e4c3048645048211c42cf8ed714fe11f679187ec848319142288ed70fda303450986a3038a2b9c1b98f2281c31914228847b08fa018c27f82410e161e4c36e80e10a15292e5148a4a81c3191464a8a4b0b761824070859e9497303404987ed14261a8c34f82771442243c4e28a01143236346168cea81c3198433184af0b8a040446a8d0d01c10906322871b04821e4a461c5e713711e4e2d587ec89ab27241f489b4848311f412085f30cc2198c2dd8e15069230cc01b42418c12167c1208ed701ba325c61988c2848319843318e15117e087461985bf1bd1062626a84510dba09042908a41161616646fd847b183a17043848c0d1dae0f141e9831d038a0dcc3518e7503111bbe76b8eed03be0f4a120c4d502b209022d5c9b107d22712282c9c9136a28144b682f107d232cc52542418a0a090438487151d86303465989c513620bc41f48bc719fe1ef42d587928483141437784510dba366c23d861300c613fc4988e1d0e1609042e580931442047c62882df09fe32bc726842b06963c9a657ccaf104d090636e8c0d0c26047c032859f1d3602ec044817f0106098c50986a3038a070c12087a9195f0e5465789b09c3b366c309811f08a21b7479285f30b96024c2e4848319663c9c4f58e1d130d3c9e4d889c505e20fa461c8a3b19fe3a9c6ee8aab074e31cc0168a449e4b1c6c6cd8e9b0b863bae0458ef71d0f32cc4d8889b13891416377850509ae1c54238859f1dae29fe5458edd01ba00d2377c47f08fa0f5403187090e2a3b0c3098931144a3b5c5458a211292243c4d88a0113ea1bbc50c474993820f844e945059b3611ec30980630a3624c41a4834304821c6c61986cd0d96087c01b854f0272004a26ac50509aa1d243848715196627146518aa50f251d2626a85050dba11446cd847b08fa018c032851b0a423ba4309811f14fe1c2c5098e8313b61d245024e83981a1a7c4d88eb10f9e32be61c89c494ff366c3098ed70e363a0c2cb832103de06f400c813b011629fc6574e839d3602247418a7f9e4629fa26ac15909aa307403185170a42369630989310a1513563fb8e8709ae13543848da50c2a2c2c2cc8b611dd63ac4790c9c907c2276a6d2c7f71e4231947928c0b0a8e3692792ce9b011602243c28da58f620aec6d28f23938a0f844eb4f219e222882743c1591b3611ec38d806300ca146c290861312620d24365821f1d05141636e87f702b23b0c6cd847b08fa018c28d85211dd2184c49885c30b92165c2418f211e461c2c257854b0f620914124831b1d0e27244ed896d0a0a) (ReplayFast.packedGroup 6 0x1c0c3888ed7048e02240bf822315120d245484247912a30420c4c6dd0e3628842858e831425024e3e087c9096e05643e280930312091c23387c50e31091e32287170e3e350c51041898f8a191422486ad08da23d43838189183a19843318017048e132a0c4c6451dae3b4c3c940938f8a1f2432284b7012611f422887c511761c2438a8de908ca00740ac83c50d7e0624742815d1959024e25b87c90f8a22ec0ac809304c51b262f389dc81271f1432284490036024c38588c90cc2198c36448c98c8a3b5c3c98c971515024e36e87c50c8a1c6c04986610cc6232400b409388a219145148a851496288404987d50a261f4a464c9470f2522ee32286ad08da1c0c388847d1e7a23223d4cc1b0fa51b2600b877919da1e4a35fc6450f521afc38487151bd20dcc3c946bf8f521afc3858efb0f251afe38d82df08560ddc3c946678ede228c35f44cb93ae2b7c4d84093981a024c50987e90d3e0a8c39b87cf121e280426589e68c133c7c4c340ff81fe27da25bc7c90019100e3518a25142e27f474f84b6867705fc08342b9811a326a13fc7610d8d077e7928a0481ff18a451140e18c522872006c7c101c20cec381800d0e0a2c3c2cc87071482148430a86ad02b2114436e80ff07a6000c4dc89c7118615745d786450c9a199c4de40ff8e0e18545f78b610c2a100c190828504fe18242e185c10d9a1b2425582b903be22ec07f807e8807100c3e28eb08677003429080e10d5a0cec3878711161e16645b483d3184b000c3e289c496d318545b48bee97e32eac4e44b698c2a0c8418f839506961f544e489db1b2e25b2265cd950aa5100e4e48a0519ba276a19dc00d1482148430a80e10d5a056422886dd06762c3c38e86390b322d8411382670fea100c265840b05b22da41ca87d51392245c4a78a1d144627ac3b08baf0aba194432987951bde31025b4c249035232b40458b031d8922de5118f2114f1132e2658bab1392287451189db0ec22f4a265cecd0f8a2bca201c7f51452100c16c8f171e5a2cb43ea83d5085a2da41bb89bd116e264a201ca291e5a2cb41908baa8677290429086150d5a114426584750e26100c19d85c10c8a000c4e18ba3138d2fbe5d58ed88807372c2018bdf152e2be476983d3018228942c989f313ee34c44d34bdf937615144de4af9939a15144e7440395f2100a5d5c7d51e1e262c5f189b696d33cc41d18bde965f3c3c795898a9623271c54b89d8801b1f040064b0b95b635443f4413997a62632006c0e10f8a00343818711027215b62b68a18952315b411f490581e233fa464c60d0adb27144c182af9a0226c209cc0e1001a1c443e28ed70f8a0384006870f0e061c4415781590d5a04e42b684770d5a3b4c38888ad938a28844eb89831afa25a22b6c4790ada19842578ed700c62b9c1b985f51dd217140808f1a8adb11e40318ef31d8e184c49885c9069212bc0468222855f038400687c50e221c0c38784510dba0aba20bc14b082d14165148a2114023aa44fa42638c8a11f2006c1390f8a038400685050ada098c307c60f1dad098e13186ad08ee2eac08287930c8a295c2e142638d5a098c76b837f186a191418f8597165d15b6282856d08f2018c0c48ef30c2624c464342638e0e3c1c61b87eb04c626c2282c5050c1e30742b686ad0e3a3b5c0c48a571d36302c2a188ac8a0b183c2b68ef30d5a114458887930c8a184c76d85050641183e3838af28adb1c14579421b947626c2006c1390f8a03843568159001a15b410d871d0c1e0ddc48a800f199e2fba10dc6ad02b2232408080351daa302c77f8ca9043616fc2de8e9b1d8d232654888c9069115b63828b0b1d8500363e280e102b2241400687070ada183c6128cc28c230da44b4460f9e0e3c8c3f5456d9de611e40318f070fd209963228da4801b241409c87c501c21ab40ac8b6908ee003413242e7938e1fbc4ce428f8c8a184a132c0e102b21ab43e28139120a2da423b871d0ada09941478ed51dee330a147cc0b0cd63bfc309821f17e202f605e803484cb30cc54882e71dfe09940438349051e1b3436580bf0c22183c2a74b698e3a114460e8b1106e62a2c6d1831f0cd615246b78ef69623100c76c86290831091e10f82469523087c1a4490581c21ab422884750e0a1c4c2398f371da6100c76c89050c52151209cc7c501c2114436e808b181605fc09c870f0e061c442578a89055f28a4157423f9ce21832112c9c90c5226ea09cc7c50116302c0bf80e102b204e4383850b15e505fe0c7822482731f140458c0b02b203840bf847508ee1ab438e823f001a2a443318613162204e40c380670106172436687f51e4e09fc0e14a9188ea3bac38e48ad938a3284659889b09af19344d4400d801a3b5a11fc0e102b21f140bf84750e3a022c605847701121e0c35682e7047e307433186131622047c09c818700ce020c2e485c30d9a165c0ef80031dda3bd2131c3e3136d08fe0458263095a1b3411f426381122dcc5488265027203f414780be82ff022c60584d702fe1c1c38984af04c63c1c77189b107d222b2131c6630b9208960c3861282ff135c0458c0b0d5a089438e84791c1605fc322866319422da20bfc08900ca098c38e86130272061c04181c30d9a17243fa808900ca0b8c0bf84310a0b0e5478285049c1702240328263183a198c3098139030e)) (q (ReplayFast.packedGroup 6 0x2882201c0610805325e3b287891ad628c2646c7bb1a99321e2ef895e989b17ac4aa4c4593160da44ac428585120a141264c418bd625b2181c3030d45235646a8066984b18b43e84c119436284450e89f301c22eea5f9cba314452fbe0ae815f06392f7e4fb8e2d13f12f465018e2d14092efe05580d4830b06440c245878b0e1ef25c2c01901c502de3e080b696f30ddc2238915001d2da61cb836308212cee32689de950b144439d40b78f8a02dc50987c514421f1450c86dd016e2a143e287c9181a2b3c36485bb0fda2c4e4e2894911b12be60a583de95ab1cdc35082750fa52b0e66b898a95230c0c2c748d996962362411c63310452a1605b87c514261f1451087c50f9227145a586dd1292243c50c89c50d923324328865310762912525c9c3152e2752520c62911ad27760b7867a89770f9425d497980a6204c446897889231dac24886c092f328c42af8b78926317ac48d4327864e1ef2469c013167523362b38526919322242af48c5834617ac379867f0a122db214acd630fd60a5414f822e917b157c33f48bb86e6127c24d8db9122a086244ac6510ca628c4409878f8c5e0ec43ea477f8a261a7a38bc3b11a961f52364c7351d422db22ddc031005e1b122d5c5110fa116a61da8bf288cb18b4232456d82de19f225dcbf51d91107e22e87350d3d0cee29a85a90886124a147c3730681099617487bc847b1f244e2417f90ee117a0aac0e7151502de3e087c90f8a0554147817f016e08f41bc81e90e2e1ae418f831b0eba009c0b1851915e61f243e28f0911ea0f74132423d82fe02dc0aa87c10f921f14579828f138a3c241ee8b13047a1ae4394841f144102de0aa87c10f9205fc3e28ed7051e2bcc1b987170e3a02dc5b087f51736190c78483dd15160d040838ba9117902de14787c10f9205fc3e28ed70dba2bcc1b98f071e1223d41ee8a8b0682039c0f989c5143e28646f883eb0d861b1c4878a2113ea1edc3dc86870d1212ec12e85ab0e6202da0bfc711051e1f043e487c502aa1b242b683730e2e28840bf8cb516c2019c462859b0b46190c0f187df12623bdc27686130b760cea0bfc7c50dba055414787110e1e1b2450c87c50f921e1c0bf89c508161dac3b68949121e3bc44c189e713ea18a45a9883b18de1f54394807b074a1ae442f8cd1038a0b3c35a471b9b720d0a38cc37112d11c5e0328bbe82ff1f143e4856d06e61fa43f5864507ba2a2c1a0817f196a1d6c49886b903d6078c5b080670446190c30984ed010905fe3f583dd068207cc3f4817f130227945738d7712cd05fe1a081f30c8a1f14363817f0906280418ac5f50b810a3e14783148ddf32947748f3888fb0db41b78952862b1f144eb87c90f8a3c1c5e989c4851f1bbc3e487c502aa1c442b6828f0d721d3c3ad84030e2d0a3e0f581e30f921f1438b8b610806168c03383150fbe24c477b84ed051e11f238bc7c513ae1f043e487c5138a27d45108629152d1bbe3e087c90f8a1b243888af3138a1bbc3948f0717a6263473c89da8ddf1c4c38881550d722e1411e844b06811b263e48c248c8703742d141398272262a31bc9c7147626ca307c6330c622042305c1e911a61ae22d5c7d10cde1e3a285c5d9091a2f44622421b9e0e086a120c083119a02141b982408807037c201417182f605c2282c3a305d60e2a25bc6891c9112061b38dc683fb07f4561417182e2046a0aac6a902a9112e1ee8f08884718a44ee441993d61234502440396c2168a0e3c3b30fa906262f9859a82cf207442d82ce82b3071c17681f90375047e2ef86c8812729bc4a2400d8f820554049811f0a4218540ac87c50f92182c006801b0892059c78584030b322d84211870b183a3b5c0c486ef0211059e00d85210c2a114435687050e0e11bc240841902ce112c07183d2890311242e487071dae11bc38387050d5a11242908615198a374c1e9837f067a1b6c3af8eb11e421faa232c7350fa1100e2288ee682ab1f04232811f0c2a1f142118155023e148423284810e2a1f1460680931d861f2422886dd0c863b5c20181c502cd11963e087c9001a11a4224801d0d5a0554049811f0a42185422887c508ca12dc6e58bdf152e2be45798ed31e2912de2e48ded15e511963e281550f921ab4731811e8897372c5ef8a9715f1098e4bc81ff134d09264cd8be313ad05fe363848d13cd055608f8595012614840bf81551bf61702123c5e713cd05fe08f86370c2a114436e81550f8a1f24006846714421f4450987351dbe292a0aac46f096d04ee31489a6823f12dc0ac845101261f143e0811f0276119c7618f288277112c3e087c50f92006c0aa844902761c5c38f82470b9205fc0828d690efd091e38f8ee10fea307462682488277112c3e0801d0f8a1f24309801b08921144356846f0a0a17246f6817f048e183a08fc4b701261f043e287c902b2114436e811f0e1e11942338ec30e121c546068de9080630740e28ed31521047e225801d0f8a1f24309801b0892098c08f870b027605fc5448ed7183a06265458e86827704ec03081ef048e3b5a08fc4510f82184c08f81550e361c640bf850b144206242d58caf1276271456a899a8e33225476d8eef0b3e17cc2e481050d7e1c641ba831c8e3328844eb89691336306c7918c8c8d7f0b7c1bb842a84c7112c00e87c50f92184c224801b0d5a) (q (ReplayFast.packedGroup 6 0x2242007c017002a004c00783dd148130ce00b8015002600cc03c876b0ece026c721801e8f6722fc2058017002a004c01485f70c922a3c33487e907ba0a8c0078afd05d23a9c5e388930f6639bc324861b18ee2c966a980950cf11ece00a801700263abc3d941c78c36071a458c7c511612c8e3e388b0917f172c00a80170026229c2ed88bf11b52c8638286d49483005c00a80130fda2a9432287b39caa236a2dfc349117111860098015002e21bc01488d71482177c3f68c7107de30b45a987d51aa6393a1cdc7b307360a1a226c5bf031e151a066c0cd0b190c0659286d6806f1a2c25482170e0e3af479b8b23006e30cc5908e4881a715c476087d10b1609e40a685111022201c029882f10ee2284776846101a60c0422687bc88c3001c0548e6b08c13bb62b8858b0a22116c39c439b8ad20194170439987360e6267ec9db1dda26d205cc8f1017233f27b5c13b13693bb673f8ade9cb7112472d4ca399463bb27b4cebf0b1e3d9e4f5845b142d3966234849d17b239627b2c9db0c3e2732556cca31559396672c8f4687830f041c94d838fa21f542838143176930de61b8eed0fd51cb63968d829ec707ac0334dd3803a31860de8bf88917121c2458a32980b18746e944fb8872124a24acc61141e185c4fc444d9cae1ce216cc44d0a8613ea129c80910fe15bc5c485b1180a001c24a41f184aa094c16c81f09ec32aec34583fd149d3d7e24e846909b92b46033875715a13d763898b5085a708541698254846f08dc36b4f5b8942158426e4e39893a38e27accc3b042e23a27abc36905de030c1864f558e0a1ac27a9c9a11cf22622757c5771d5d3d461bc8b509e9f273c2e889cc9e9b1f04510401f802e007a7a5c7071c8122c600b8013002a22c27a4c97506e2256a749c7311d251d3e3a787ae9e8f1c0c3684f4588a2164a643c5eb190d3c3674f8f0c9d87271c4e089c9044a2eea627c0131d85183e12e860f189d3d0e0e0822080bb2054408880300ba03cc7124f4182560e3a79fc4390b1d09f613e82609e7b0ba45ba400d838a003279bc2171c51017640e87fb01e60172798c031005a044447f4f2d8df61bf44bb4f2b8346257270ace0d1c2a2852706c6fd1c193a367468a150dea27a277ac5df13753a363788ef49bcf22cc0f380668c9f193c74643998732204a5bdc02d180914b6314856f185a2dec4218b8b1bce19dc33c852d02da043404a4f279e02279437a8a109dcf1c3477342db85b6279437d8a1a9e3f15943d74f1b8eb62f7270ac6f713092d0e4ac8b43136d2b0650b8ac114390d46502896d133e0d444da4c078e26301a521ce1514862552743c7051d0d3c5e0f186b89e2b066448f45098a1e142433b4f0f893a113a785c81d16190b6e37386eb13d1079616d81e504ad2e062a88b8083c307843594f018dc21bac4f1441d943228044f3841d13053bfe50b899f1cc2261a77dc54318161ac46f68ea89deb1bec4f14ef194461bc450b4eef8dea1bdc4bb4eeb842a38a2773c2150da9337607881ff19b93b7e25685469dab150c226854699fb33f44784ecd843e1b52764cb1500293b1e4ed83e3136915262a4854d0da10aae15582a70da50ac615682b10da53b162a3807d149e1b4a01bc03700721b5a761c017002a3952465c6d70da20ad43c145478dae232c36845438a8e150c3684ebd8da6152c36b4ead9d4225b2716c9c11386271c71689c89d57057421a4ea99d0e1ac428c806697a32f444ff4ea192ce25ac7168964982f305c4ea4e9b82de104a743c6b705161ac24a5c999133e252c4cb4e83819e0c3a6fdc2d707f637ea731c90f129229124a0c9071282291272ac039006a1722109c2d504260952371ca1d142e1a0437147b58f6a1eac15582e09c93040c4974e1d99361f52371c6e314b5382e16a82548bc3033c08e40e582ca03921b0c5e106c123b61ff88ec9bf710cc216815f035135366a68b6682af055c4f94df18e9a2b426f6c06300c21d726f4c06103d622ca006c6b9001a1aca374c6e91d7908d62ae82c10f2900fe4058811007e073411a4dd3833e19e26cdc48f08bd2f465e889fc982f366c4e948af82e630e23d9c7b3182e1eb22b5c013002e0054457451f8a3e15aa562c5671589015606880549ba31cbc0e98a58999f1edc6674c4f84ba313a285c6eb0a152f362f68bcc9abf1c045f442a587820a92406cccb1ba10d861b0880c92f3332c4bc45539996154a631c5d518c508662f68d5e82cf0dcc10c4097812e059a59fc1ff167d324e3708cc884031a241004241810e09025abc49f19250566344815896030bac70e49478a4a2d5a467c21f119d1d961fd8946851b0dcc5804027851a009a100c76504021b0a6e5c0a71b5933ee5128eab140625ac7328cfa9b8f07a479c4b598af62d626dbc1e31771369629086b09b470a0c3da4d95838a0c8a5efc1e314a1055e5ef89f0817702ec0ab80e29aef33fc4b84d6f8006270a6b5c9f50b9a28026b1c761144535363b08a14803f005400f4d4b9dee23c25a4c1c51691350e0de8036843336e410c4a7f94fe26ea66ec3590665335e0f586b899a307a4766477f8a1e1dfa667c6870d121ffc3f88db70b6133161bc860a99873c343e887d512661cac1ce89d8995f0de47804ca98c5227ca131c9bb04c62ab44d34ca593f21744502432b8d8a0cac3de4c9b9e06) (ReplayFast.packedGroup 6 0x1faa72fcc53138d396e0d18ab09cb3194c0b786788ab3194c2ac4e558e0e3d8457840d381a63afa729c2ef01920c32727c7b70f76161a722c9ad0de226ca71ac7470c8538be2f784f89c5711a47874e218182321c75f47b38f6625326fdc12d017d37d61bb8f589ba315745114db18f9a36c225bc7b9096d2b4e00e8e588faf18a43eb46df803a396a09ec5e715a5037636f8dd08107037404141338266020a096c12d010504de09b80828203040404140a38146020a00dc01b0279006600c813c820b006408241078032041a084c019021137c64c38d5f13d537964af89631d8225b26e4c96d130e2f344f540f581ea2e2a585c7e916163912607cc0f131136e64ed81a312d936ce3248a08967f10d459f842e9b6308944458e2a9aab2e8c3288def1171245648a8447010504d609a80829a8736dc06c831c9a6b28146ff89f899e315bc2e88a6e88431eec210422d8c0e08b42724cd99c6a38ba59fc2a919f114b62ea80170a5904861ad8319167e048407a87b70f7212dc5498c73179d32be5538af0991705240a88014989f02147a5407780ea01dc3b747b389521eca619cdab07fa1b5c302833f1aa906460c88ec4925b068433e41f1925a07c260bc36d0da9303e1f1898c88ab10d4216818308a9301e25486d097f3305c4ed4bf38e66394a5efc0c119a1038e78e80e281fb022c0448784817f02fc041403581fa00d2494c92911de01ea5c9c0891bf52d163878df0884f1ebc21387aa964736c44b7430186021b4257ec6791e2a19da556cf4509b92a363268992950300745ef4a559e56272a3d0c3c90ea61e84755831c949f0f7454740d981b2020a171c42f086a0aa41714a41842e1c2c4748c3a925f0dd47ac492d803a2fe206bc11b023a029406b48db803a00646a186cb0d651dd63b98775001d152e00c8b7114aa152c3c148d78d021a1410448d58ef6322a469c377157922fe045808d080d004e2ae801281b7036c04148b98ca63c2a45acbf3143922c65d4843283532fbc0d448a78eda0fac3f548978f8a031c39348938d0e33c2448c475180d21be23384d88f67171422685c08e4b321c2e58e211929190e35986b103d611dc033428b851607ba302c5490a8d0d563838b50848b0d545034237848a08da2fcc77b0efa003a2e3c3790639170e1fc800e8b5f091421a45198da63af43c145158b92170c25185f486ab1bc450641c38322303a042c379010e148c28c85250c86070c1e4831b03b6020c7878085089d070e04385230a4a190c5ec837906aa08440ed81c3094e1c943ac44a78e160b7c12743558b5e0eec1ca80870a462f64292851906f2020c787844f0a2a166c2538df5062e172c02285bf06aa1c2c72f43558e521d643e283548b7f36e46b443558fa6253c48b8a23142e26d45078a0509aa3a041aa45af86f20c7418d80dd03b616fc04140858b5e166a041c083010916fe043852306f2146478785250b360c7406e831b03b6113c2d7cdf50be5021e1bc8cb5078a2352042c087010a003a2b5c7d11726281228ac379063a32bc01385230b45142e3b880650e821ebc28a87c70e4e0cc470c440f842e1c2c70c436d8ef21ddc0074355985615dc32a8a9b178a005c2078a308483128465342219dce003a0fdc9bd05e226a203fc12300fe276449688f313ae1efc3e289db17ee274203fcd110f0e32644d1892d11e61f344eb87c7136e328c178807f0d761dc455681f30da61c2c4ba81fb1d4e2c7a091c123136d059e5468cfe81371c3c27c4091837a088203fc9db13aa326404889d100fe274c3648c930136328c091c7c713ad026e4ea8e1b134624b447989d70fda1f1c32d89b7103a28c41788aad1696204442a8203074e048c6d640918f8a275a03fc9a313ae1f1c3df89b71946276c1788a7913b20acc2fc873d12ea24944c64011839600140088309029a336203cc7ff1aea3cfa014cf37006e085c3458a4f031a0d1200fc02d005e027447540178fd20a8c3f640158baa19e2009c1a30bd219fa007c01300f2005400b892f0052026c00f8b23001e234c00b80150026224c52083dd111e0fa46e482411171007e00f875f00fd007e00f87ea8053005c00a8013125e01e401488b9168a290201cc5090b1500a600788d302ce02441b686ed117e005400b8013007221bc014892f03fe0f8c1aa83351cda1ee43dd82f515be06943f586c50c8a16bc0bd876d11b628c440b85c70ffe20d4243843901f215ac2f788d70b1636cc1618d3482cf003c4698017002a004c59188930a1634040b388b88a17372400788d3002e0054009888f11250696567876b0a6a1b1a012c7b905da0bbc40181a5004a2f3a230c7bb0f6e1bb45ce87e705650c660ff835b0dda1b0c3dc8333065e05e434386c71b3e142c07880f30fe21fec6f281fc8067181428387d0803f0f741f185be801f003c00f8091002e0054009892f00f22b7c3f68b451171007e322864d189e236a007c017002a004c00f8893001e192474c400f802e005400987b3003e224c53b889707760c6445a800f15fa0de43f6846107ba32d40d4842f104e1fd200fc013002e00543d98319116a003c57e88a706ba31c41bc886f006600a403c82f114760fa43af8c7318662a3c40e889100fe2c3405b8a81003d1ece00b8015002637243d98353001e22e23d9cdc9002e005400987b31162)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30620cfc62f0fa905b636282a10d8105561f38e9a80fb25a403e8c0d0332055478089e70bce16ec509816d033e30b43f68abd162615643e48c9e833f06640aa8f0113ce179c5098c9302da252403e8c0d0b76102c64887290c92194c5058abd016e18bc0cf883b0faa19fc0a6855103e21d7c3d782df1306061c58341f18b761b043f584b9159621aa0b6c19900fa30345384155833205b40cc807d181a16ec5098199110a12cc0b88c910f0e1cdc4a4815503e205bc740862f02921f520f8cc93110a07c43298e81103a18bc44488bc83e330b4242867c82db1b8450940158c8e186c3ea82790baa15dc2d98c8b002a355c3de860102da02bc40883871c01070e3128c748333286403ec07d02ab17ac4b4407d82aa1d7c03e89b10332282c51d823c82ab070c50581f10f9205520f8c07d13620d744b441c3838601f44d881998c92186c6168d530331070e64885d50bce28046bf89e682ab01f44d889c505e20fa435d8e7302a906660b88c7105a9055655587ed02e232443c386531832011c4878b1e828f0f740aa8bc480fb051c500848900f905c639a8a12828f066415e814702060d2410b89830d9a120c0e1807d02060d240f983430696324439489690e0217b401d823311ba13120a3c171057a0664255848300fa3244467800f06920d0414880e71c3a0d2c36e870b12d2260c2f6803b179a131408d8dbb0a1a2abc0a34171857a0664255848300fa32440f888cf001e0d241a0829101ce38741a586dd0e1625a44c185ed00762f342628aab0fda046c2868171028f051c60c41f18fda07c43e48649141507c615e81030692085c4c1807d06860d2c55581f302d60e6c545896903e2266a1cdc9d71d621c5c3e785130bad0af60cc84ab19220f746d589d707fe003c200839b0e16260c0c383db057a3ac43e78410873706646d587cd09560ffc0e1807d0966324421282170fee0e6a212c1c30da50ffe0cc8dab07ba070c148821f07fe1b4c1edcc910e16061c4eb87171d622aac3e785131d3630620cccc9103860664120c70b042e1b520ccc07d0bce06644eb81c31306061c12085c919da19147958c2d002e34643f68a0b07ce186c6a98c188483039c68e89688333070c5b9807d192209040738103020225a460383db0db633b436e8983030e07cc19e833f001e00ec29485ed0466046408d82bb032a051c21583950faa0664289867105ab005c60c42418b9209041ee81c10cc22a3c50542419516266c03e8dd90692260c0f9896903e3357c0e88a12838732441b681f11402040c3af8bdb1416070c54441f19922169c1b6816b0ebe01f425986bb14261cdc37a890f12921fac64087e907ba282c32e87c9138a0fac5e7884f04823c8c38582171ad20ddc02281f084830fac0b5832519221e1c4c18187155a102c04b896902ff00ec685407d9922279c03e80bd8eee090203ec9e7017a324424e87090da201f478c40bd9922279c384817f017a0db4766800e817b02f44cd842505aa061c4c18a1311f22712212cc910e1201f450087c90da2282c3af8c80817b32443848b71017a10941b98afb026e1f2450580bf010638844fa4afb82d601f450082d5030e260c556ceb10a261f3c4eb89c515b60f8432e87170baf104415e8c18884b324405e834307ba1fac3af8ca682ff120c4f3807d14020b544c189690bae19346ff8c2d0b6e16c45098ccb005a02c43db85790e6e1cd437b802300a605fc35141c38d9e32241a440bd80fa280405e848312d2039c2ed8b38817b01f464887091e321b4203ecc910e12128c5b8807d02063c7203ec7cd0e52324403e82d50e12128c021896914da17242e289f50c8a172c3148b9113ae2a2c33b899b0aa2033c556407d8e12128c0e1836d0daa01f405e85650fee10943d742d585aa37f450042d599222bec3e6875f0e520b540b5821306ee275c1ba899b12d2176c5f185130fd61fa41ee83e50cba2cc460c80e7168d2bee1ed8c9085ab084c1bb8217172a1c24007836d05aa1fdc3d64213842e2e543848c3b15f60634007836d0552084c77384cf0f5d2c4e39a890f16253cfe043876506ee2a2c22381030202003c252846b15413cae3318661001d1e163d685410f09083609b820d0f953c761b68c070201387625484ab02063b2408044a783b6129a333c51d0ad112262ec864d199630b468c84891aa6199a244c7cd0c9a17643e78e1d0a26185466584b30b4e18bc3338aaf0912284c37a84bd08a20622333c5d90fd2005c3f68c910f0e30640bc8c3114261cdc3334c1994261cdc7314abd8e6e25247408a188e33197c60c41c187f60ff400741878e32260a05ec7090aca1eaa00dc3e911d500661dd82a506e60fd455e834100320e4c15681c104fa2b5a00cc01b030e006200dc0bd030e006a092c6770cf21434092447b8a4211ea75acacf0ed63ad2263c8e9068100f622d86f50bc61edc35187fd03a2074c0e58d2d10162044289850d0b26131c067803c9e2b072c3514c8386a60ba47534a718ed629c232dc65b19053c2e368848317c13bb60bc87ec820f06340834b9d837a07b2524ca490f722e7275fc0e70b713af60e58e4f1c653abe3bf852a9d5717444de4e998a720a5c40e46338c6603322d5c0c1017d151631885ab0a893a063648c93148939be39783a903a638ec51f4c2987ce30a2736c76907ca) (ReplayFast.packedGroup 6 0x241c05b88eb005a0cd404e83e30b0a239a05bc8df016e238c1b885eb00df1bb4037802f005600c4119827f157e1b1c15d8913121e241c3af873d0f5a1ec438788f70aa2131227cc5eb11bd02de46f802f006202dc4738c1f0a56241c2e585ed0bca23dc47d871309f114ae1b4802f005600b40188c1f120e09fc08c8913121e033c388873d11f62f7447b86bd0dd62f9205bc0b70a55161642288f28a5700bc018827f122614ac1b788f3108a1612295c02f005600b40188c1f02322f7c48340b7805e00c42f688f700da1612039c37111bd01be13f8825005e00c4295806f1226209442488e7005e00ac42288e3016e22f447b8073038a07ac2dd884b08d211cc0338d43069608c22ddc84911ce22f447b806f168a0f12039c8bd11ee01bc42488e70b7601ca05bc0470d1a01bc48987f3122e1c3c05b88f71206179c324861b185a1f443ea8bc904f2227a039c84911ce01bc41288bd11ee1adc2398ed3063623ac1a58072917b209401580310bce130c228884b8d7a243a422c37914ea1c440f483c711652096037884911ce1b7437386eb0dda1b8448988f711c6241c0f4837914ea16ee1e2874d18f901be037882f122d0b0e13f891280e700bc0168b3d0b7501be479802f005a22f403788eb07c624d2037c031005e307c483884911ce01cc038802b000201bc46888e30dda08cc11885bb05861ee40ec890f108a212c3e38825125209a41f0839d07152346015802d00da334447b88c18182237c2f68118917b23cc1b788de90af186c5f14849909223cc13f89130fe6245c00688ef0f8e243a424c40b0fee20be3df890e900b007c47346959b52079c31d45b98aee00b401886550b7117ee01680310baa2ce22c2cc1f120d09fe01780310dce09fa295cabf120d0ca60238b8b01e633c43f68017065237e228bc135017d141677c89df0bc627b2224c71519a9109651d84d70fd10e8e35b844914a10e3e318852a871b011c6c98040861f011c0158a4484db0dd410b8d690e1a23a2036c3751eb901ae0f4806987923b42025c64911e90126233859a808f0124036804b00d6011c034826d1cc50a6e0b887d084db1efc4a7893104d90a4639e86bd018f1dc43e287270a2e031c684426d9aae186c3e2893c83af1b6c6ce83448373315c16541af9b3e07e455f8537092504ae460867880eb0da41b1895a801b05141d1812b122625ac4478075001904ae1d1812b14e60e8c4b1800d86d2388c006412b8fde39e4394800b038a22f435988d0801b39e41d187d50a26002c13b8145001a0bac1b48c6d100e206444f883d10b2072c6d68c6f025501d60058e7904ee0e8c3ea8513001a0e34148400b85d60e8c1878145001a39e43ea8513029e002c346889f05d60e8c03a8e830b061f344b487c51bc901d617583a3061e39e4136838f014e37740ba87d5029e300c1b480d5105220dc539812a80170bac1d1830f0faa053c601800b0b0a02ac03a836901a901d61d187d51cf2144c00682eb105220bc41b880704da37741c783ed0bf604aa005c3a318060da417587bd1cf205c41d1830f0faa053c28981af1806051400682fb00ea241c44f83671d1209b46ee8b23081e0e3c50880a70d121a1c402800b107a20bc42c81b91d82035203ac3a30faa053c73c8513001a0bac71b8e33100e206441e882f10b210946d6861f00e906be0a283a318060da44b54145801a0e8c1758e790faa045428981af0b06051431281d718060c3c4038819105e216446e41d7828a0e8c08a87d51cf2144c00686251032216414d85fb10960bac3de888f0d2906be4a481459cf21cac08a83a30faa141444781d7028a2c0414d81af1d6e215a0ebce790e560e8c3ea8513022a003417588071032212441e884b10b21ef40eb829b016a06bc79940758b520e8c3ea8e7905d6161406487bd025605d403a450587461f5473c8513022a00341758c03061e0da40a78807103220f44178859084a161406487bd00ea06e61f583ed03723d0203ac5051d3a01d40dc494987461f5473c8513022a00341758ec10c4a23ec4038819102a20bc42c888f071a300c18788dd86d210921c6c3a30faa189473c8513001a0bac46e894885370e8c175838d16020a6c134494990921ef248dc71119a923e638882df06ee095a46ec5fb127206bc580484984ee212434a41918a92064203ac075025500361d1800d14e624f2006c00d11a339e43e28170801b36f449e8e790e5223440068a5c91a30da448d46958d2a3822467c7010985164621e8d6082ef05dc2c840b78e0602da45ec70b016d21be51a8a6d031e04122f4c5ef1736168448c80430106019c24d85e88fbb1f945ae80df0ead1cbe3428c088dff05240a6811c85130a240b180668d9b022467c465d8c92283232bc47309c5191e4a68dfa8bd3147426d45d783460dac08d40ef81de03ac519401386d600ec37f81a30bd2157408e8d47002603045a742c58dfe0b143998b628ab3358c50e448988ae1a8a242c31f03d6234418e442581aa00146e543cf8e1a2aea1cdc63b079e0e6a1ffcbcd0fba357a1cdc63b03d60e6c19043db88de1ae21cdc63b03d618f43ab85990d710b563978a3e857b36fc4c48eb913190a46312881483e30adc5bf41998aee195c07785b281a7187c0694171833201f44eb8a2f02e2221469481f0847b126c43741f18f1e)) (q (ReplayFast.packedGroup 6 0x3a0203cc00100f10e6602383988e5b011c3964011808e0042425c00115f9212600080471171122e000804709150c660008047063100960238001004920be02380011531094e000804704a5209600080471c9520860238d8283ab011c0ea405d8002011c02e481d8002011c6b8460f808e183a40cc04716f5205e0008b58846b00040238234902b011c62e4813808e349201fc047007d0b06000804705812046023800111b120360008047192d20260238862900f011c0008cce86c300040238360812f000404b4805800225e225dc001008e12ea401c04700022252400c04700022c7a3ffc0011cad1fee00080471a711fc6023800117ed1ec60238bb48ef3011c5d8469d8002011c49f45fb808e000456645d98002011c5d645c7800224e22ddc04710a516e602380011895154e00085528047000402380228133000404c44b7800212da2ccc0471619165602387f08b0b011c71845398002011c400452b800235d227cc0011a5913160008d78898700040238d58897f011c0008d5c890b00040238dda8853011c0008cea871700040238d72812b000404a43678002247a19bc00110190cd6000804719750c8600087fe85870004401427f80021fea137c001008e28c2136c001008e2f3a102c047000220720f6c001008e20220f3c001008e205a03dc001008e01ea0eec047100d05a6023881880a7011c029412d808e2052090c047102504660238810820f011c10240b78c9a273a056cdb10fa101f67778d1f12fd01ce1a28107068101c602380010bb21234090406f8e2a1362018c7c711e900be3768a1a805b011c00082f114762f1c1f48cff1ce63a9c29c8cbb00f602b442c8c39072209ac12c402b8002005c6168b24803f0e2c1c8814302e5006e2b88b6e80171ca4623400180160004475835d11bd000600d800b000201bc48588df06e209b4471401b8b72002e2fd801b09f2002a00dc001066e241c47f882f122e09fc479806f121601f43958d371225002e023811900de242c00085fb11fe28d43228337120e128c417891704fe23cc017802b188e240c79587d10fa61fa43f68c2d0c5a0e543af8ee711c60cd437b82311042239c0e288631da2006a000c06f1216002c13f88f30232007c473808511c601cc02388f700de242c005827f11e6046400f88e7010a238c38080b70e5220bc48b8071005e00ac000802d046208cc0e2826f059e217442381d9006223ac19987b91612204c3e881510fa500c600f88e711ee09fc479802b005a0dcc460831e803f20bc48b827f11e601bc485803111c6007c05b891304fe23cc01888e300de242c1a98dd711d500c646f88f70e0202dc489806f121600bc01885ed17d207140e8890706422f9a05bc0b711ed002e47b80b70015007e00688ef0042007a005c91311ee002c48385e7105e245c37a802b006213142a884c308a200bc0b4812d0a56238c0ee86150fa21a742c241dd823200b42d180c1179a237a0b4c06f12161dc4487412d84fe23cc017802b0f5e0aec16f88e300e608ca005c8f700de242c01580310e06351435884510bce04b41b68169097e0464037890b0e061ac42378d450fc209fc479800b0f561ebc2e382df0852019c6a181ec825b23dc161811900de242c38186b108de35143f0827f11e6002c0b481dd11ce04b432141dd838a09fc479811902d20d9c47181e700ce04b60d3812c801701bc48581191a8a07143f0882f122e09fc47983c5077a239c00588ee82d307140ee81e30b7504b606d812d02d10b0e08c806f12161c0c35885990b2a12146a281c511ee171c5b082c31205121608c834b090a16e6473836911bd0b0e324806f12160b0c3f685b911c60f7447f8e41006e20122e3c1c500de242c3818de903ce16ee47388e306cf0d9c16145859abe237a1d1c6fb16c90cde08c88ff00de242c3828e2e866b241c37b8df28643114472e42c3805e00ac3808230854b0f7453e427f84fe237a08cc8df023223cc13fc36f04fd046608c8321120d046647d88df0bca0a94471806f121600bc015802d1e620b0c47b8dfd11d60d7419b801f023223bc47380c10776171a190c2a511c623ec037890b06423cc4014c37700510b0e2f1802b00620b0a190c02d005e23ac19b88ef054a238c1908a7710090c8615288e3005e00b419b835311de29dc47342a5854a23cc039827f11bd0a9615286dd0e0223dc37b89070dfa244c039822711f6237c037890b168a1794015802d1e62046419084a306ca030447386d70ef20f141e9831d06e60242040c36d01010a9647d8f3100e623ec15288e711be0c86015802d0bca381a152c32111d600ac0178231038a23ec01682a511e60dcc0348917190e237c08c80c11cce0c8a152c2a511de00ac0178231038a01bc48588fb00622e341f089130fd61d7c6bf88f70bc6233c22d89071e8e1c0c1d142a5864223ac015802f04620714037890b005a321c46f82a50bae23ca152c3bb06e62f5415283f506460d0c10e8cab02010c86015802f046200b419b809d066a239c1f18c87038a23bc47983bb005600b419080c10232237a05bc6fb016d14ae037890b0dba1c2c3868913016e23da161c6f51b0109fe015802d0bd6346a05bc4b30bce2aa2037c2c3016e23ac46f835d005e00c460f890704fe238c03785cb0bbe179c47d809b11ed09fe018802f183e) (ReplayFast.packedGroup 6 0x12cc2c1878704c226fc122872b177618bc12e87d3025a0e5443a8f39038a30fa130c9630473064c1a5836f06ba27444d58a7715ae0fd461d8a07038a1e045044193932a0da44b141918d420c143e94161811e0bcc197415f835a24a20aec689058504262f2896280ff29bc2a2832880b327e45f189cc804f1c1456387291c5e0424448807f0e8a1d1c0b080db00b2009c1ee856a804f05840ae8705158e042403f8747004e1cf43a284751c5e1adc39487f502bd05863828ac700fe1cf423a8f0f0e4608e20afc89101b601640b0856b03261f1c651415d80fe04243828ac70e423cda03fc109112211d45ec87050d6e07147438ac70e52057c4a380590182362403f815d01b63bdc56881911662090c1ca87d313be267a121c26107250646382847502122f647438ac702be251c02c889102ba036c7548e2f1b12242c54f415d8e0a11d4084815f0d6e127428f823b1bd501fe0848705158e11d4743815f128e0164448815d00fe1c140c8847502122f645638e8702be251c02c8d891d522b4430987ca8473042438284750d6e127428f823b0da901fe0848705158e11d4743815f128e0164448807f02bb018c6f680db0f820574787407f8e0a11d40848bd9158e3a1c0af894700b2362471786b70e523aa45688e0f07b22cc403f4193885e090c218407f8f961fd430989c51e9a0ae4656888b0a3201fc11c842e82bf1c1456381090eb6009c23a874b0fc222447438261032e057c0c98289093a036c02c86390f950a26084870508ea1adc5638f471bd61e6c64241938f92057478780db026602fc0c6839282bf0db45f5415d8a8613f2013c163004e0162084c7051c5e11d435b8ac702ba1d6c39e82890556078c0df81bd02120df45ca8ed70f9210147648665025e0e4c0af819285570a240ae87051c5e11d468b8ac70eb6037c2d18027063a0dfc0ad84030e7a1d2c743826115a602fc3e5810b07f20f02144c705158e057439e875b0e9611d47438b470512345c06f84030b461f2c0ad826107820ce4200836d15710986158826085131c14563815d0eb611d435b81e3043a2c541c08ab9172a003c0e081a70f321e7437c88e708610576382804308ea3a1c35b8ac70a3e0cf43aa87450eae18ec2d180df01b60a240ae835b168e152c1c087d905560fec218435b8e0a2b1c19e875708ea3a1c31d85a301be32f43aa86b7038a0d6c15e87c3127629321adc0df05121f641ad433d8e0a010c28f84751d0e1adc563843503c61e0c71a87210fea037c2d1802702c2056c18e80bf0da60cf47138ba908620dfa28fc4750e0a2b1c7af8f0f0a76147a3c1c70508ea1adc0f18e87158e251c6f685a31d523c3c04144358e0a11d474386b7158e2e7468b8435128e37b448b44358e0a2b1c39086d2880b10143828ec503062acc15b83dd0dae127425184750d6e2b1c39487210f061d2c3f0875b0f321e7459e856b0b460a2421a807f19fa28dc15e456b8c2a18e42b54b3d9b6e020c59e4b478e0a131c23a8e870e0a1adc5638217043a2e740218b3d01be020c71c8066967b239c18e48e9867e23a259cc7050946040c08084691daa113a592ca9b13252c7e3b887ae962739646a98862805739640154b0d85be142c0434b0985be10b45418cd503060db2580c681157e05b449440338c4600ca19bcc2d0cee1f443ea83370a1a1ec257ec4a51a5511f623e8f4895f71f1c4df493583fe24d220bc3b1082d2b362f589669597082c427812c957b0ba47124aad80f6217a554ca090f92270a3d2c42b0f4a10ba54cc65b1c360812544c0b90e3529f64b2890513590b1e1638bf290fb19243f68017110a18040ba88628283114443e40a7814e05040944a75919219ea538ca7517b211cc1e24a5d9b5e1ffa528c65b002e09ba522c9f9092a1772519c4c504dd2326557820511910ab61568f42844706f41114a319c0a10ba3a6c74d1b4925e603383c502ca0c7244fc0c901a2227a32ec9790cb9277e521831092f31d846d9494f894a13ca302ca350946198c30242658d0209924a4c2cf127f05a442f4833906609b2250c4a10aca138249ec64912c524e63b3826e926307cc3af8ab887a305941e8831c925309b44278206923f318435942918e060a42365ccc508ee021a1e1c3310e4e1b2c1e14917966e168a2ebc86b023111366bf8a3514da1c243bb844c86d71c3c71740fb83460dac2eb80fb0239244e6778286921f0604215490b8c8a184c65b490794c609b2481c05310ed23de08087de8d2b23dc272463d8e2618f43ab869491ff020c2cf48fb811a022476f42dd8ea61f9431d82dd08a923de433826e91e712a467948b38ebe3cda3a7c0610e9e0a0c45948ef8e220dd45a848eb9ec63b4a142c20f0509239e01385a291c71f1c4e448df81be335c03348dd95ee0db44a1800e91b3066c16048d18a461abc76948cf931e39e44dc48c18ebe3cdc78341cd839a0ecc14c48bd92ce176c4ff460782e21f4a25bc6070c06171c30e812c86b705741be82e286331ee41ad8319096e31cc1364313858609b212bc3170626095a410c6010bfe2f1c410489f84fe0462194c205023100060008328808f011c44f48b9808e32e201ec001008e00f2069c001008e034a077c001008e03ba092c001008e049244ac001008e3552435c04700023a62431c001008e21aa429c0470002))) (q (q (ReplayFast.packedGroup 6 0x14ee3e280188a3f194442444b7834223621a7c4b70c32180a189c34f05d2027474b8abd03ee0c4a13ec1bf04f914262d78b3e81b7036c32344ff8cee19e42ae8a5489e7386c528449586c639da21fc1d11cc21f8c184814d0e5906c61a281b10fbd0afe09082be8033282c00c8afa886b30b428081188863200c19ac6f31849001655582f1005a001419a40198032341a0a0c3e115922b6a00cc01913a20f840a0839d15c21fb2217c5ef15c510ae3db86970b1d101612c801e8807142422f440185de0b0a1fdc65300ee1fa21fbc1d105290eee1ee8af080bf017c00f43b7842e23540e08af085971b0c36386870925006600c8d0685773cbc165401980320aea153c0950cfd09ce00b8b1284630ecc39987d6843f1d8c40642198ab6291a0ebc0e90ff506ae1f78ab6821309e4430888911320edc027814d029206ac39c40198212282400c89ab14161f1c4df8c71110a34c450681091412339c5078019135620ec68083f903ad06ae2c9845b0255042650586bb19ce283c00c83fb135500666738a0f003206ac50681090432085c6b4840307ba1002084cce7035628345078a53141627bc24a81091cb2064c57d41ab80320c946738a0f14160bec205840f0432321c1188645196e34dc0d585f5043e170200cc373064a339c50782fb0816282400c89fb122232dc2008d8d04622e8c19b801707ba0864506862d108a281c40889bf10c60eec0b581a9104d0066504801904e6283200ccce7141e2824442832503560dcc00c89bf107631bc1fc8a07108a0864573822313de02341538e67048909ce6738a0f112a09ca052c0a506410c1632787d10fa618bc13a805c843f0dcc25584a9043a087c6b380350e3508e61b98a8b0856040c0d441ab9356100c0d5828f1bc2283436e81c1047212ac60b423994121b8437681d78472281a0d5ca0b13560a3c1ee837317aa1fb432289bf18de100c50681c11bc20d140eb8a0903561efc50783f7140e08e41b982270432170448685f5020211a44a741ab8a52258c2f589ab0906129424f810113c206ac18289ef121a281c580845b087d100e1b9828f03820f746f087870fd61fb4505865d03af12ac0eb4401954a27ea1fbc7ed0ca6194441d83f8860b0fdc50487bf0f8e283c4df8141060a20ec6378885114e08142cc8a0d07f2281c0f1873d0d7211dc492897d1a0226ac76989631b9a27421fccb4b10a50fde35d83f907ba1efc50781410fd61fb43af8cb70f8e26fc1fb89ab127a2dcc6e68dab13a10fee1fb8afa87f31aec3df87c7141e26fc1fb89ab001a08744ca83411ad20dcc4be89d11afa258a1fbc2f107d205045e386530ca239cc424880087b313e43de830385de2094181858e878317b4583435b8076035a1abcef70fbe020c1c04049809223fa1a3c1ed11550aee50582bb13290cf63e38170820f33fc74b80e9020d0ce61748e72860b26543df8a0f0577003457d42b987ee170a158c2df06f210b2121c13304850a4e39a812084e700644df426186f229c211cc84512f908c63e68495066d00663e380188433258c4be826113c208640e28231078a337c0608238846305044be826113c21c0401d8219038a08c40cf86b505260dcc192840b09fe09cc15887d50c2a11dc2d180c107fd0ac615d82fb08160e541388245101204842948c6f04dd09ce27f80650526071450381ef035609cc3e98a5904e22b2a139c2730e5625220cfc5eb0dfe067a10cc03b0e0205042f5837306362b5c18f8ed3072a26fc06084ff0fa61f5408e87290cea19c46a384510fda1fa410c88110d72281a130c37304c20c6c18f8ed3072a11c43e987d50e5218545cd82b101061ae43948a0702e21cac27788cd14190ac64fd837315ae26fc41d8ed309fe01cc0d5872903e6087450486b9140e1cdc60f8681023204b4247881716aa0b0a130c26119be0e541e287d508e22d7a130c37304c206f41a083dd03822a943f689fb0c8a297a130c31706e632d4041846704c223ac0f58b450bd20aac0e0824519f22ea40448aff068d0aae24c8aa284c3119c0f782831416091424c84f2848b0dcc0e0842b0352060438d423986e60ffa109ca9511fd064e6f782050c1d05060a0897d06e2258a0a0c1930f9a084c4f784950bbe08e450381e9048a26ac1ab89d10faa1f441ca87291c8e050435c4245832608e450382130f9a12540f48b2d1e7108e60c9834b048a1b743708a09047226ac6b488e91569091610987cd092a1f443958a0d0e6a1cdc10989ef0bbe282c3e6849503260d2c3ea8395048a1a4c22d896306ba26ac2078a0919263ad472c88c910a6052433f42458b16164c0608d95027d084e10989ab04730d744b14213842627840c98227048a283437d896306de08e44e889bf010e20ec12e84ff02d2217c1308a070d96282a130c55d0e56380c5b18297059509160c9821313c223bc50386f514160aac57d421383260d2c4b1836f06ba27444d5806d010e281c0328245141a1c5416f856704c207140ed821314121a0437086a105561ca44df87af07760fd46118c510d7d084e0428212855720ec5a58a0b18de103c50482898d023ad442942618326258c1b789d106ba26ac0438245141a159c16f871508e20d2c74a831b049e0e54107808314161d0427787d50c2a149a122c19312c60dbc4e8835d1356021c27f806d140e) (ReplayFast.packedGroup 6 0x240442140018ade31c400048fb9b0e1fe44cc41998332218a02fcd310b6a33fc17883e900bd029e64386170c92396401c80a70fd220e43eb48dd978e191447d48c98bd625aa440c70d0c091a563df86949087131434f48199366399459446958f8631a43c9448189022c8a161c91502062bf40074265936626741328a1a8223280c32a89f711ba2a6c6ff8b8b054614dc0bc834681eb15c463d40f39cf60ba407a86f116ea2d0475e868304da298c161883f01e60442145c4c70515189e3df87c31dad15162a2824c82bb224c0ae87bc8857227c215830c86ab0dd41aa443b8c2e00e632485711cb21a7401c858b0bfe005c70d843b0d29157e440855e8b9b396434e458d8ee22ae2244c8e90d021b8475a8ebd09e609b424484c289e71a0437088851d7a1ef4295826e8913074c24484008073189c01c42f98c2e1924279865b1072029e2b880a685ef177c0678cc106c1029e2c680a71c2102be69487bd119202bc33e81a3103101e600b85df0ade1c642e688430f7a2f2c137886305f20bdc052881900f22324086867c864f1de419348fb99fe039c28a424d8f7e0932474cc8d00a9156e313855b1cf9239e0258b4c86c71bc41b18e6d1a52294c75e826f098614ac02a48918f7a266c17589c48e7f26ec56e89ec887f196c21f445d9d4e10fe7398800882b29ac4cb4413882a1cfc209422d84de0814090872d08ba24aa059c59504de02cc433822c836f06dc103408f840a10fc494808f11223b2a46ecc81140523663de8a9114b502962f1856f19ca2e24660872f014923562b7800085830b04396879081eb197c07a48cd865e1ef457588d7044e1c7a455cc73068d10061768400859b3aec166489187561cb2430ca6d146a128c0818b73166618fc080804316ad176669b8998800f001c22085d89093192461a48339b0a26320fac57703e920466078b24849b1f0c79187c483b7076c126459786863434081800f088e084c04185970b7a2a82203c5f3042601ce1078072855313b4041424d841e111c1a2824d031a0aa4203480d843a01ca300c7bb07121802233c4671e1d1f7638284a306011f6e126824f0e2a0112333cbfd0105106e5f7875a88131fcc20d8b7708121f943338dd481332d043f480990fd51f5e3b489388f9b2d0463889390fd11d9e5a08c710fd21d9c04a47cb83da2284102862916a609e408487391076025437947c9874e042215dc55d05761ba23e2cc690fd919de3f48b810ced075634f86a70d0a09d40ea47c187de0fc41c547a18aba0e8c3cb8769177618bc316881504e21f4a38dc6530ca21f9c3ca8f2f18ae2ab40dc402b8c92186c01546c18c361d02100c7610dce1b043de8ba30ae615bc2ba85350ca608022eac5770baa320400b871918c62a4c48347138e260da44b38c5b12d5051650f814513891c4e1b489608dbf1c4c71746d3982639241a143598e06368c6a2423380760d64119453d8e061b7c35845218602151c081866484fb085c28c41e188e611a41e28d4311d506fe29088f6826f09f409b88dc825f351438181e1037e3b24033812f072509f61808133026f022409b827d072504ce1b6863b1acd023601387e10e061e7c09987030d623514013808d1ada374c180408d811a1ddc04886d282670ef46a2870307ea23ec38d827d072604dc099836d1dbe019c7a3853d0e9d1e7e23786b08f3718a44018ba08bd317bc23a8b9b1e2e24641cd85e900ca17da3c1c649066d1e065c28a648caf159c32b476b8b9636846434521968a11b465584ed14f606243f0844f0b7a1f7a1e8c06903d607a40f1828d06e60f243ed839b07a225e422a8cab0a423bdc35881b1068a1c0c5d447638c8a14523abcaab04dd1c8e3318661001d038e3f983c900d20a345a687230fca059427e806501c5033631580cc8eab068c4b547459e5a261438089e8896f37c44b6419b8aba179c09e84b7125a066c3a24201892621ec43f8321040207b23a2c2050e5a2d8a25bc55d0cfa2f2425b464f8bbe179c32746e585f60da4622800d12d9131e10e84c685a3197c7768c30837306e416841af8dca06ba008c2ed00211c8e38587228a5b193429646898ae23da2320ceeb0d1117de2fb86408cd317dc3e5463f8bee19a227ec5f70c7d04d62fb84fc803304d400c44f189e2006231ac635003118e631c8018826304c400c44ed89da0062331c663003113d627a80188cc3198400c44e989d2006227bc4f700311d063e48018803b00742548300835f00240d743538f3e1e8219cc35306711c8e1bc8b088e37007448f46ff88ca204237cc71516191b562fb8a448c0b181468a436386c639ba319c5e50c651b0e5128f348d2f178c5c146938e22379a1e0c37107811a2679b8cd889431c2425046878e1a37d211ec5ef047919961b9871a8bbb185c2ee407580ea199233ccbaf027a18bc3168115002e05bc1c546138c26006228bc517003119964c6836f12a919765d1899c81ef1bac2468dc501ee1dac3b688328c9f26445ee898e895f172429e8b05095d191e37386c28c771ebc3d582d70fed183e08083488b870d041b98377000516c64e18c1f138116be0818aec8b33186c4cf447b810623fc23d85a086bf27241af8a168ad704a4301451b82e2311a269c51b09a615a22a5ca05122239fc2d8454587920e6c3ee4543946210ca22ac4550fc9)) (q (ReplayFast.packedGroup 6 0x40b6836903be000403a8a4302da19b434383690c520bb44b386e10d0239642d483450f7a072c09f8e371926221425f42ed8c520bf421041df80d225b20b6c06900ea102c4cf862907921f42000c001074503be30d853a800301a41e58001142e3a7c057cd8b1382015e3e3829a8003321c00083cb00ae02bc71b816d04a60c843708920815f01a450e89db145e34a4244405780d200041e580571ca238dc0b88d37015e094c5ba89cf03be2f8a057c0691a6e16a471b82ed05de209475986c280af01a400083cb0966276c02b803f044e0d844b6405780d212cc3c387b90f760ba45e580571a6e0f644b686f705ed015e0348e7f140a015c00b8cf1015d00061e584b30002321c070c78700d2102c0778e370b5205b412983210dc203845a984651cb2354c73482bf019e22e433f416d80d216a471b87b90f760bb41778303104a1b84070858a81df01a450e86e10d023af466480ef09e61ef45cb865302de396427c85010c560462077c069110a1b8420587bb05d20f342d3816d12d90006643806907960f440008e3704a603bc69b8c9b0535094e3db8685071d03be0348b750f7a077c2b8853b0535000603483d10d760f2c25980011a6e2882000c0691cfe173c50280571a6a005c71987bd000233c438c844501de094a1c7c683071e10aa01fc0691782261c3048ebd0fc60c242c38b9f1c9e394c068868317961ffc01f8271113d0f4620583cb0f760bac17482ed05de0f441fb8e370b522094314858a87ef01a44e4802113690f4603483cb0f0e0f4469b83d917820fae0b88b5287b301a43dd87b9060628821e8c069079a2f0437b852d12f50f3603482e90f761ee41818e7f140a1fb46788078879701a44cf899716a618a42ef8e5902e21cdc3ea8d5307920ec459a88530bb2264a1e4c069133e18a42ef8d530faa265c39b81711cb21e1c29689931a6e10544cc8cc910a608143e443039d7a1ef471b85a906050e8e034828c873715e42bd8053023221dc13f845f1e290d4e01e895c86433af41a2416d8bca0da43708ebd0d02033c3de8eaf0b1e0bbc22b840106422274426887b09f62afc0b681b71cc22e3c13c873a868b38dc2d4841f07b20462172cdbb0fd90a364fc828d13210b760348a1713d63d9c75e815380d2261c30481531a7a296c6b284531c76144c13c889e85a70ce41fb897085631d044e442ab801a26ea152c7c713810a36006828b93ea1f1c4dd424d905e26da111c0691441056e16f870b163503963a089c081c71d344bc406b8a7a2c3c40f40698d2a01ac0ad824d06e6038c1e487f300d21d2c1e887e481c709341e487f3196a0b72034c24d00d6056c3f9837300d22d3407280e31726088c527828e81c709341b9806901ca038c1a9828a82b71f0c07280fd0f7e039464e40fd8006262a072c2ab049a01ac146874b0e222bbc60a87f30f7e0b7c2a0891b169a0a941588ac5079604d43f280fd0c7a13f4072836d1c56056c58180be85570934035828d0e961c4457787f305be15041bb81c1085a2c5c1e5428d8f862d34155828d05a626a41bd89bc85a70aac5a687bf0caa1e4a161c64d18b237fa15bc8ff13590ac612687f307920de454182b105ca1f0c0c187530812093416f87f30e2a2b141e58454855701ac15b82ab049a0ddc16f87f3051a2d3407a82c3142227cc30b869713ca1c5456283cb149e2102161c2ab0f7e2d3450985fb13e90ade6eb824c8557093403587bf1bae2d341bb87c3051a0aac5008c0d0aee2242155c24d05be1fcc1e480870ea21152152c24d0fe61d2c2a08d12851b09340358b4d0d2a1d94126837705be1fcc3248bdb0fda1d7c1ee842d08660d0c1e583cd195a0b0a07ec24d05be1c543f98ac5079611243c287e501fa0adc72642018c22266a0c2cb03030a14520dec377008a2c62061c4c50242030c0e9830c8173157417486f107461e5c639881503a609c4184406b99ea2d3434a824d00d602e414680c10f7e006c4fa40b98c4e1efc0358695017209340de84b31caa1f0c4cd81b3938a0bac4fa896906d221c4784839f07420fb41f58b9f14a6130c0d98201143108e66cc8928837b02e434a87bf044e09342058045037a0b6c7848df719ee1c6a035c6950172093411c83c900d60a3403483730a8a0e6c65a81e3169a1f6432188eb0106084c13e87df0e3a17a41558aff0d9a091213ec0270be623cc27381c10da508e65a687bf017208e4013804a847308e432487bf0d2a0c94126840b0f8a294c4cd801713ce1fbc431816f027908e632487bf0d2a02e446087e8837b0ddc38382d304f9029667880a5090902e667a87bf14261efc05c8917049a1a5448380690f7e1f0c05c844b138a08e40de85c281731a54126890700d207143df88e70f86271470a828d01820dcc1e482a5122225a450089830c9a0ffc3f689e714a6005c63783dd090a081460985c3068615bc67c821d0172352c12284f108cd0a9634a8907049a239c1b98239043a131c2d7828f068a1c7c45d82a484731a54483824d079201a447381ef050608e41ee87c4922f286462d8a009217257c1b4899087770eec3f649078f861efc76b88e78f7e239c3e283dd0d2a2bc412648ff9cea2f1a132c99d136624445018bdb0aee09946158a6f0d760ce41a348fb8aba1c6a421c8fb12dd15be6028577178a1cb439780eb01de) (q (ReplayFast.packedGroup 6 0x285c00a885713a500560348015041628543858a170d76000416f8649043e18144f185e704a1082e1058015007e003412982650a36103c3e3884884cb271c4ec83ad0f8e3a3a129c20b007e38dc0e1800d002a000412989c70042186c32484651366099400b81211906220413789e90bce354a129c2df0e160004129844d188e09d63948171163e1dc42858cef0da1094e5ed8911151e1f9c128cc470c361ca433b4241938e08c63e38a1e845f15dc32a8c8114de1c6400b834684170054105806913b6288c1178a0500d21c2c75c8a8f17b626d41ee875f042e301c5f6860e845f01a42bb865519022a6c3af83dd1d8e085c120834909063afa105c069144600546eb8a8f01ba1352003c0070ba9005601f8015041608b60348c47142d087e03489fd0caa15dc50b89110c361732105c069142e05c40fbc00d0549005600a8c4700d2005401f8a231782261c3048eff0d4e1edc3dc8a210fc638f410f81f713b61f1c1af41f780d2261c205820b03ed087e034850f0a0611642ff89eb0caa34dc502420b80d20e7c47141f7829a05a4432888f0771005601f80010b060054105817103ee1bdc006821e83ef1aec42b87370e6a070c096887502d2217c428897500120ce40fb420b80d2005401f89db06be037603480dc802b00fc35d80010b06102c00a820b045a05c400682d3043e07de39b81c30e6a05a442f82cf025a21d4428812103a200241178299190607dc3e7826f0b8e196434e422d80d226d464183390d76288440087c709a900560348bc11c2a1bdc03e868f02e21cd469b801512f5082e192840b007e1aec000858302c2070c0b887370e6a00340b4812d10a2217c43a821f0013074414a82cf045e082c00480110d0a1ad422f86a2843f1f1c4b9416180d2000c079c9c901bb1f1c510403f80d21aec4cf8997007e2624079822701ba36fc01ecbbb0e561f4c0a88b410de22fec311821f0242058432d803c843f2eec3118b410e561bc413a8271147e1e443db87b90d063a9c01e826d10ce131442784e511ae0cbc19987e71999037606e8dbe82db14dc1a340dd933a05b44c686bb01b905b60b68069133e16643e841618242202442682f107d216d47398161041105b603480f305be102c385803f1312265c4cf872902e21cd458f85510b3219243ea8bc70cf605243d840f380d200fc4c48997133e00042c1896f0dee03cc3958bbb02da2ffc3378ade82db01a44cf8bbb12de1cac3e9815116821bdc3168a5318e2000c136880910ea09d41628c3e81e703cc6df415d87d21172079c03f057a01a44cf8c4700d2102c4cb803f1312267c39a80e10faa000c3d8864918e230b40a480170bce29d2070c0690b3100fe01f8997133601a44cf8c530a7500fe4ce803f081e266a01fc03f131a1aec07e874101bb01a4694899f0b3219245ed8a8f0faa005c1a3840d1b4d030e3e3899a807f26746eb8069133e03f401f80a7988e1d0201fc069067a267a01ec26f0fae2abc701400180d2000401e815700d2000401e8a27007e285c74f8997142a28442ef82310b523a4c05340af8ae20572053c069142a285c3e88121043e21ec6a68e5914f2294c4a0829f18ae015637482ca807f000401e822d007e0154034816c80ab08b451385df060500fe0348001045a00f405780690bbe288c1b180dc807b01a41468001007a265c0348a171d3e362c02b8ec2807b01a4000822d007a00fc03a8a430cda00840068ec2807f01a401e8001045a321c18186f101fe00341ea80a70e8100f60348001045a02bc03480010bbe288c116803d06c6276a01ec06900023bc41168ebd0bbe288c529803d136a0ba46388b4104de14ac5e580550f7a030c0ef403d80d200f4000822d0bbe3bc407984b31bfa00fc76c87c707b100f600085df045a00f417b80e0845b01a44cf8251133905b61b48eac81bb01a45138559144628746c787eb15821fa434080dd199205f429a822d064e353c43141538a7605c2079c0011d1a0c9407080f3023e0c0a079c06900023a3475e8a2113d63d9c1db85e302a5038603480011d1a141418189eb1ece288c16e85cf140a0fdc2c788d919e21c646f780c91465032e29d8a00807b000425986bb007a032c1818e371c8a1bc41298f3d1405032e0348a23140a03cc4da403d800200f4181800d1c2a1bc401089c6807b01a4510868700471f1c76c400180d20a34011816d004601d42058a430002047c01e80cb06d2047c2d4862905da0d4c73540cb80d2008c000811f148601d4205803d015f0da44b6403d80d2267c4c786290dea116c34b8e590f6e266c065841f0b261f5439b8d53029a20244298003081e2662011c0690046285c74f80af132d008e0348001023e008c19082fd01c23c9c22d8303143a1a0466488d90f7600f4279862b1cb10c8619083030dea18a45f189ca864301a44f58f6713b61bd44748ebd007a33045e588d90f721a0c24a889e85fb000408f878705fa18a401cc29b007214ea181ce370642094e3dc825285fb01a4000811f004627ac37a85dd05ba04fc4da82f711ba0ac217bc06918e239fc46a8a04827f0b7c38581bc804701a44cf898f0c522d4c22d86971cb205c439b87350faa1edc3dd85750ae62df42c98d53029a214c0908023133209bc4b78e73081e2622000c069051a000409f816d932e0da44b2413f990e) (ReplayFast.packedGroup 6 0x3455440118c92171c00885eb04a100262328e3718ee04b443a882d023220dc09088a510ba21340ee800d1386169c20587870012260403b80b1067226bc1bb83f5122a259c46984370bd6039c2c080ab1c46045c1ca81950d7d02c671b846518ee048445283fb1c6e119463b81dd001a04844528119106e01dc6cc884d10ba04b441688750012082443488310f761edc400894507e60ccc05880f90b0217ac2c88d5315621a7c08687cf061501de3248bdb0afe186c00b876f0a6601dc2b540098f761edc0e880091bc639843f18299052a0fec18787cf177e17ac6a940b5800e26643c3800d08ca31dc71b89c3024222943a086490c360fec34e40939ce224444ff8c2d08ca38dc00b812d023221d404987b70f7615e440b81cb00220c2405a86f5100a117c6a987cf0d4902d63dd8c2d1c6e119408c881703960c243db81691152005c1cd826507f61f3c2a940938e32024a00ac0690f0e001c000899f143a005412980f3016a1d0403486e10f762e5c1138cc90d023ad43248a8f033205bc6388179136a0ddc5ea896d188207cc08d8c050a0219f460f84b9071902d60348a1d0dc203cc3dd8b9719921a0475a89c918de079c03d883d10b202d44da84d50b6a33fc5478203080902d60348a1d0dc21a0475a8cc918de01ec42c81e701e61eec5cb85a7044e1e1c2c18325033236645808259088616044b68c41015602d40588e23022e0e441ca819507ba1afa0ccc57d033103ce0348a1d0d02331c079425380d21b846648a051442094c2bb853a84a71a043de8e3305de01a450289110a961c642ca41c38dc23324364868115aa070c0b783e70e2e24fc20941c38dc21a0475a8cc9051201ec1d8885f15f21f520cdc19b074e231a0cdcb4b0dc21a0475a86c910a610a42c441998d021b840f6826d114210043de8b970b8e072c52c8a850d4502e654c88e1023100960cc8a9a802b01a40038a1d0d0218244c3899f17863bfc6da8cc91d6a088c00a8a23111e156448e8a79187a1fe43f4843902fa00940478862802b01a450e89870c1236d4288899f0f0e238c00a8d0f102500561d08e16800f00fc00380b9054a000401f80150172066c1138a390de21cac5dd800d022a1f4c1da81c308ca1e840b481211372272c42f8021037226943cb866f0f99070e39587d3076a04543788a39044e160c259870d110224442328169025a048408c885f10ea06e461f87970f22072c337875f0fae1fb43e68abb02f226a440b85b28337066c003853a833701a401f80150172383408a87870002160c770829b18ee18b409688751426294c63b81151306074414a8c3f1cc615742f386530ad902e610f8007802a00fc00381c3022a028c090861b0c922f6c62387d70f122772003c069002a1e1c01f8a171de22f6c5fd86490ebe1da45108023044e001c4f58baf027a066c30e861902de276c102872d077602e44da400780d21aec25983cf18be26d45028ae9000d008e0348022800f2a3c3248577000e2f8204cc0990f29059e4de80211351028e39886230fa101761f481670fd9005602e8069144600fc05189d9075a005429d8e8e80bb0174051801504a61d0401f8b2f0c0e103c126cca3001a0932146cf3b186a103c60e40e58e8201f603489db13923c84175839717a62b6c5b48155052e21ac42d82cc80bb01a40518015007e017450b89d3146e01a40a98a1680bb005410580a30002005401f86bb0b060a8c0a9805d089a01f415887d10fa618b431783ad076625d408c81d1052a398445187ff07f63d5c1c5405d9222017451b87d1139e18b413240a380d2005401f8001051a028c50b8a150e160b7c15e844d04ea039215ec069142a375c4d68a1708161aec4fe8e7512222d9c0a987d3185630b41d987d1154a0ce41a3862d0f8214dc32540e59cf20392051c28d002a00fc12982ed00021c2c16f82fd089a09d4000844d0b4e375c38585831c6e119463b82bd05d231c419c8119040a19443f4875f180e2fb405187ff0f7a206c21e82d30d3d0bf66eb840b1222003471b81530fa60ed4232811905fa0bfc4d4826513490bf6488800d02a61f4c1da8dd70232089c20584b3071a0bf417fcc7106720e2c10286510fd214dc325874113790bf626b89570fda005c6dd85ba85ef01a450289b512da0d445728c2e85db003416ec741138d0b4e37a8741119d0af63a08f52851b005401f828d00d2285c152c00d01c90a3600a828d0a76287a146c003002a00fc14682a505450ac62c18e370fa6113423283b5196204b40e885e710ea30fa152c001089a01f400081530fa2185415286a70d4211443dc8ba706190a963a08936854701a4001801505610a362058015007e1aec00085831222094c71b81530fa21f4c0a8805d0dea119408c816904ca228c42f897b03a2378c14a83fb00760e2a132c6f50fa61f440a88e37023204b43268ce5080209943508a5d061909965b38aa50546072c40b83050e3216ea02ec9110fa61f440a88e3700ba1bdc4bd826508ca046443c828d0d4a1edc3418c62851b072c34882ff102e1ef202ec9110fa61f440a88e3700ba25ec0e88ea3120630fa02ec7d30fa2054471b82650d4e1a7c0e582ff0f6e1a0c2328aa516ce1c6402e82a30b7509960a8850f025a193443a89010805094e00a821f80d2340a105c74105cd0056034803f0416))))) (q (q (q (ReplayFast.packedGroup 6 0x2a406a407d844e0d4c123807d0c522eaa123c2ab1a65071e0e3802b1886000438880dd0bbe0b7c19c41fd9376015c29689bc838f071c4cd89c5001a088a0e3c2df00021c44015873d038e336c3278320838f1e1c0e3800d1a66177c07b41c78f0e26ec77a80f7887614ea015c2cd000600ac07b87c704461d0430d824881ef0d7c02b40718a762712015c1c708160b34001800100e203741668003038e00ac000840b00e21f1c4888a19110a260c07b8c71083a0c6450040f793061bb44f38a01091a0b4432685b901ed00ae00084750e1e1af44cd800108ea1c3c35e82cd0006102c0e3891100e207f43a0802b130628644d882e919ba28020fec40b064a09ca038cf3b138626f44b987ed002e2b3c4e2873d17ba26e4168807110c5071e166800300220b3400181610002102c0fe836b054e1f1c3468787048e286444289b118e206ac10288990e82311c0e38a9d0a1a1ce2153c40b064a3254139c7410467192430d8273151d07f63c389c312e61bb463b8885138a1cf45ee89b9118607f44d081ff18e206ac0e6826f0242025c2ab862d04660a9a0fec9c30dda271439e8bdd13720c944ac853b00762a3c0fe861b16262a3a166c2cd01860b341138787064e088c3e3807c864f0b34006835f0f8e0c9c4eb435f965e2714539853a8187030c1a9c98d19b6262c59781411755093612687c709960cee3248740864f1b045f140ef936e2f8c07789c4859b000438882df059a336c19d8911064d0cee166833a868b080c12c433b99b60b7c0008711068a263c2f38327802a36fa166c2df00021c4419380cb0676074448887e904461d7c39e86bd0f5e2f742288551016a0b3437584bc86770c9c000833b067e03740d0433f951e087a19dc2df0e220ddc19d846f08ea2de402283dd038223e412a8a8f0cc21abc19f85c9095e309a19dc7110d7a088a193c33b0002325419382df0e220ce21a8c61517790d2631c863500cd0cee0008327068a1c4416f833a868b1c44717433d801a271219dc91106710a061fa83770e22245447684470f8e1e7c140875b077e1afc6288392867300543a0432785be1c4400689c50e7a2b1c4618321802a14ea099c8d30eca3922034c06902650836034820c826f01a409b430f80d212da186c0690cd10c2e03485f6860b01a469a430380d21b9217fc06911690bf6034863a85df01a471642ed80d23102175c06917e10b4e03486d480b301a402c42cd80d21062160c0690ab10afe0348eac857b01a46e442bb80d23b92158c0691ba10a960348db8854701a4763429980d22fe214bc0691ec90a560348688852701a45e8427f80d23daa132c06916b5096e0348ac084a701a4761425180d21b8a11cc0691df508960348dec82af01a40ab420980d23292103c069193507de03488b683bb01a460841d380d21bba0e8c0691cfd03fe03480fe839701a459341b780d208920d0c06909a906660348f28832b01a4456417980d23c820bac0691dd105a60348ed882b301a43ae411780d21fd207cc0690fed03ce03489b4819701a450e40b580d227aa058c069140902ae03483d6811f01a43ac405780d22722027c737052500060008a1300d2000450b81f7132d005632482508013075c199400180d2001c004894b0002287450d800d18a61d04716400180d2001c0048a2712961a0475a8cc900022fe4694820504da213c00a8d63144635043f5864705820f8c04783ab036e341475640159c6e31dc429400180d200240038a2719921a0475a894b081600546b18a230fd21fac5608653040a07b442d887f00020e0c43182e90ff21ef415d833a800301a40038009144e1a0475a8cc90002160c4a580151ac61fa432981e70c9a2f6c51186470fd63b64716822701e60fa411c401580d2289c0068e3718ee38b41448653006100260038009002a26640348a1d13aa0eb423287d50c5e20bc71b8d2907ca2b344a28e5b12cd0056004800100d21b843408015133e263456a8d290f1e0a2200ac0690f0e00544ed80570dc233243408eb51a52081442d826f1106013402783ab03420f7c39d8ba480af1b8466486811d6a34a4137882b0b06015c1d481d3172e188471e82ef1b221e3202bc6e119921a0475a8d2904de04843bf88c503bd005663b86e10d022b54144800d1a52048a004c0150012015c370800d0d022b5400085830d923ad46498c77051204b40b4805303ba0464329816f18e220b44278a6310b2221c3f6825b07ba05e40ba80b10b4e02d405580cb01f236643e3820702e2307c5b68443092612d42f3867c81f315f430d84e50c05032e4e289a1019625ca055c7bb0fc602ac5df40cb86ee245421b84e50a76186c30140b58dc21a0456a800d0d923ad46498c770512194c0b78c710fda05e405885a7025a298c427840b0f7a100406580b5044e06dc60f848709f6054c5b640b58f0e1d0405a40cb8c3621f205ac12d080224dc22989590bd62012058c7ed08161e1c4888b130cfa186c15f8c31019502ae0e881591b6a3d5c21e827e812718bc324857d0c0630b433d84e50bce157a03bc6e10d023ad43648ad5151a24244c98c2d0512014c0b782d1111a34fa02bc009002a01dc41d862f00ae262a03bc6e10d022b541448c6f0023030c4c54009802a00042c180070f0e26640498e3708ca31dc05a812d00121b745e182df0022) (ReplayFast.packedGroup 6 0xda400080151b9e032c20582c1057601dc5d18bdb07ba02d40e88b790266038407e84f70365002601880111486005404b8999131225544ce896f1746210c0ff86530ca21edc3dc8008812f00c4008840b012e290c001819100a61b9c3b08ba314f20ba4329865107de31ac13781150432048204bca43002a286c4d9898512d6232417481cd03fe0ccc07480ed05661bb40d283ef0ff6081404b84611b8210d2018c2270022290c00a840b0062361c5168999131231344aa899d16ce1fa453c83f107de1944102826d1016298c47d871b00820b2c3398055865a046a018c2270022102c018838318ee039408a8a53013226bc5a08c7100a90266373876114f207d410c83ef0131039600a82308063005411380e5001a270c4e386e70ec206ac63b811504320262008c015006226644ce8895002100c60188003038e082c00a840b064a014c0b08d6e80a71d845b380528417169c01881c700060c9420580531ade259c0fec5eb04e5014e373876114f21fa43298651022a31dc10c805310c5071e0018015064a102c4648233032f00541054031802a00c4389836912d63a844b38761032e2254622419797b604ca018c227032e071c00a8ee3022a102c006832518ee07d47388031138507d652986e70ec22e8c10c8b670ca623ec090886310f60a7c16541c7832e0004192840b038e259c2f5800d046604cc4e141c78002089c00a840b0dce1d8453c8bdb0fd20f74006813311f62de40a289b909ee03f20cbc325002a102c464800d04660b72099c3f502662de433084f1094a03f46798314832326bc4c082e9168231ac0e68c7114a60156491894480a7014c62b829f10fe01520bbca8d0cba26620b0ce71006102660908815013104fe15d80ca826b397c4e040eb83a20bfa03bc0cb002a373c37382b105761c6c17f402b9dc61fa473288fb167500560158075005600545218dd70901005600a802b06961e1c03a8911026a2664546899300ee265c240895505be1c4409f8045131e095424686eb05a230c40f987ed01d61b1400b8806827f00ac00a813513321e1c03b899709021c4409f84750d7a080209fc99319b601d4205852d121501de03b8cda825f00340fe40e1826e17bc2e087650e450056015807501c2120438882df027e04bc66d8c4d002904be09f802b00ea120416f80e10e220da40ef812f190e005209fcdbf0e820c0c01541378936127c0e08b78825f00ac240807514860a0418140e1805601d4205812f026a336c0708c4d0f0504d6015836906061f1c4b4412f825e36fa098c83b18de0a22097c02b06d225940ef89670d021b840a9819082531c3c2f7842f08ea31e40b284e30ace0c2a07ec49b18fd03964d0800d1311036e30f85710faa1f441d783b1145e386c32d80b904de1444283883902ed035668080f281a3270c4de81f51371016e02d888a819f02c40bc8a9a81930854705409593ce2f344b4405b8a62011a02cc6ed0dd625da015c05900561e1c02d80cf0c92025466d8d111a66177c00d86171cb203440648e1116d6354c094883914a1025635d8094819f000401580270fc2016c02c80f90e0619240678d111d721fa4079875f1e6e250c4898f46819f000401580270fc2016c02c80f90e061aec3c380db15ee15a40678c470e520d643da40cf8c921c0c06a80ce81b7244405440d58e061f843498af70f8e065c09a800f11e6036c0058c14819f30d43f4875f1575016e02d812f00b6000c02c874101de03f202dc05900b6033c66d8787044e0392067c741011b2eac1a98629048d016e11380590f0e016c0728cda80b700ac02c805b0e820d4c006828c80b700043f086930c721c0c57b81970e46003c09886130a76302c16c876b0d6e08dc02d405980b2336c04680d51a66006c06781de81ab01640468649000200ac3818027016a179c54787e90ebe03546918701026e3c2c0584137804e348c05a870315ee2ae47a38d1309061d3c5ce86b708a22f9c0ef40d587ba009c3f08703027e06841de82f70fc21a4c0308703180e1f1c5f68242811b0164000802b011a04bc38180d51a6604dc16180b0826f237472a80f2811b0164015808d025f000c06a408d8002009c3f087030d2604fc29d863901e602340588ae901ab1d0402b408d95ee065c391800f0262184c3a082d91136015a02cc02b0d761e1c02c808d012b321c054408d8e82025203ec9f50a5a280202cc059000200ac38187e1004e01f404a83bd0e82311c394808d0f3e351457b82b91a2604bc09b40a98c3619243f480171cb2354c1a34095800200ac02c807d067a03f203ec29111ca352202cc02b00fa000464382df00b101f616f80010056009c64a805b8002016638180150a761d0419e899a80571e1c000868d005601f402d80590006177c04a81690196035468840958c5202a4175405b80fa0584015807d00060a2c2ef840b00021a343c3862916a6016c04a833b066d025631487d504f2177c3468c77038d016e2ef86290faa2d4c13c8d531cb2000c4b98d6f13161bb463b80470a221bcc2c585930f6e033c183805b0129071e3c380470a22162c2b8874080fb1e1c000802b038e01f43468c8700b202a40658d110706035617c8740815318a43e3824880b3264469989f3139a01647288c77110a0eb45178d290c5a08140238829176609dc0d183110612)) (q (ReplayFast.packedGroup 6 0x1de30d878280eb1fc40cd89670bd602a2029c233008317ac4ac403180e200a65e18036802b089c0148001002a3c9c1ba8325007e01045398395063a004c333805302e23034018822c80a70004043846b129e070479f4041918608ca01fc071006f14ec6068a130063286456a8130802b089c00a8013005300841ce8a730047054c445402185de270c4e087870385005600085ef06ea021c65a813701c211c453085c11736040c31f853f195a185403784db09b2045c1258b1d0fa9004e4ea89d3136e00363708007969604c2001c2fb0003001c03a8001000625bc00987c70019004e0008015133a001c4c68cdb158604e459787e719d10036000899a800700040038003007e00344c98013102236fa009c0070002000c79b875f19021d0409c400d8006000400a8007007e1c1c4ce898d1cda336c0068c0f0fd61c5c4a8875f1dd619045f68d6702d6046a006c0010006001c79b80130ebe04e2000c003001a0084079800700ea000468883e3069a1fac0f9875f044638a40114021800e01d4006800101ba001c688800300ae05a44598bd280273cdc3458bb7006d003603b8857000e00340914003800e000c009824d000e0054151813e8027001c00a8999181e29e44ce40038006004c00a81768027000c04b8029000e00545b3864d1e0e1f1c5854003800e01d400a8003190e004c0108cdb1a220a946e782c11a6634a47368e3f0b5a23a43c683668043089c0038015190e00841c189270dda00c44c6899d132220cc19a8885058e12ec53c4031800e0e0403a8325011a394408a876114f22e8c39883dd068207cc32386c70f7231ac2c28e6d00a5004e643800700ea00540098cdb1a22032c1528dcf058234cc0ef8d291cda221415d85e10dce23a4102855b101608d40204013800e00540108383124e004c516898d133a361c4c8895515ea0864736879a8027023453c8ba302fa045463b80991cda04ca001c007002a000c0658dcf058229e45ed874102f1000e003807500020054061800301d200c44c7898d133a25bc00989548063001c04e803101dd03a60038c79085e05942aa8b3706ad030e00380750186001c03a80010dbe089c192800d013a1fac3f4817d000e31dc0748115026639b40fa89d481d332540038075002a286c4ec8755145e2ecc218409d800e01d400a8f071aa21f1c1d68a37138e1e2c5a14097802a03aa046c007002a276475989f6805300545018007022a273c63b8e6d1a52046a010c007002a00840fb80ca8043001c03a808c80130fb42c44007801200a45218007004203cc00a8dcf19b6102c04b8911016207446158a5316821fa4136875f14c6027405a813d19ca13043b380f1191e0bdc2bd87070626348a04ec0b10d7612cc0138d33060a20fc79e4097802a008466d802901e60ba40048a43000e373c35d840b0b4e0bb40ef8a53168231c4136820514c6216c07480b505621bec66984971a46025c3af8e2903e60274197811311f604f2074c1df1486001c66d80f305d2009c0768d3302d234bc3a04029802a00840ef800905da0c946e7840b14a600a405881d1002e0eec0b48003004a1d02014c0150042373c66d81df14a600241b4800705da1aec2d380291a461bf402a80b5056200ec2588cd310fe07b432982e480ab0d9469d80cc8043002402a80e9148600844c98caf090100860748a43001219b4010830281d3015448880150012102c00380e9133a2a344c98c2d002e14b44c88027131e1bec09e816f02361ccc3e9827116c503a602a8009081603a448880070d7604bc0138161022a294c0cb814509ae269400b853882c3244400a89b312d6399450182e91ce6320c617816d0fd104be00a816119f503a6004801500aa001c488800d01d20c942058233025e1d140c88166832f25744b0864d0cf1059e4b589e9130a3994501803b0fda005c2e98dbb10c504be20580270e8204ba0b0c145020b26a429689a681d30c9479b8a6902cd015602a848100aa000c00a800901d226744c5896f0dfa294c4aa8105131e157401d82c519c6067c29c86530235041600383650ebe00c2074c055002a03a43a28105032e0514529811512ae25c40b089a4832f015400a823105cd04160748c95020a0c9400a80550e8a000c205823303231d04529811512b225cc4dc81618aba338c09986530a71041600480550d7602a40cb40e98012001c02a8015022e009c382836509461d7c36b87eb0fd20ad41ee8645019a0df43ee85430a2a060408240cd89461c145b88b390b910156004805514860edc100405580120054003802900aa26744c48c4d14a62d04066898f0aba2a746df40cd802a31c44aa8c4d133a009c07689910f760bcc17a8b53019a1ccc40e40558012001c02a80e9028b2d046418133822a31dc08dca5304de248c09040ed804e299c1b281f30ebe0ccc3f480e70ec503a600680090052102c4d081fd12ad03962ed81de812f3cbc0dc879480ef1d0400a853b0289015600680150481004632f8d20801300540048cdb0196077c6e7801101e6015469182e906d207fc04e80ed01d22e8c44284610ff50156004801101e60bb40ef840b044e00540658dcf19b60da437382c1057601dc5d183f107de221438d864d04da19cc4078a630082015416540118022005400482c102d200c65ed87408023089c0048cdb03be) (q (ReplayFast.packedGroup 6 0x18e00080eb06e6211404a8063121a23dc655853b19be03b61ca8f04812b00041b983c519be03040d880e70a7602544c140eb80020dcc422870f1b6e010c47b8469093603f45a286b109ba13c41e2809d8f4e0912003c09d000d03a63f88a1a813b001404e80d701bb192459540d780020dcc65a88eb01ae037438e8e35061903760008c790a4a17a206bc0e9061902760008005081621140218129192a01de0018076805b00044228373196a23ac3ad806508ee3c5c47b879f061a13bc4a783c303820a3a003c0050042001c016896713ca027450d825d1bde294c28f8538813b0084002802d18de1e1c038860d135e014632882f1115628ea016c005000e160c2d3802108161a3464a80d701ba1c74075802d013a225402840eb80020dcc65a8db711d623dc3ef863514f613b42de8cf281bb037410d80e98d96000206ec00106f207a418f8ed30d9618d4225859681af00040038c950b06169c205868d0f0e2114038802d013a014600188a7107631bc442826f040a20e4415884710aa21cc42d80b30076370c06b81f901ba01441d284630cea1f5206ec00303b2378a059cd7712e205cc17883e90b6a0e446ee8344813b25dc68089a480e300044228373196a1d6c47584770c6a168c78b81be8083020c1e9402180060104205807700e1001e000847518f210bc04c835111bd001600280070042033c10f4021800e008450889d313821d24049ca79011b2a5c03a888b0a62144c0234021800e008403fc9c301ba2752010c007000a1a043708ad51926008409889bd136e3b3c4dd8bf51852174403f40218dc21a0456a8131004101d61f087168043160c00386e10d023ad46498ad50d9200144de89b7004230a4136828910ea0ec43ea814f082e052c4ac85db023a0f0411582290d46366c2d84007800e338406586e10d02001475a800d8162015c00880cb114e3384340891103a2088c29d857718ce1ef4397848f0165001e0028007001a270453e89fc802b26f44d086551d222562006c0070816001403a800d047d001e0028007002a102c02dc00313fa1954488861b066d00560468007800a001c00a802513fe1fc445e822e804b14ec50c4015801a001e00289c3137a1a0437089c519261244192840b12b2176c012853a800b001c00a80050126328c04e8a1113a6016c4e0409d800e00140498ca3002a027407580e913a903ae00380050126003404ecca3138626dc4d086e10042169449a87171d4a0a22002c0070b4e0012016c957005a080c2da40938006102c0038015190e024c50889c1135a27c474f88a718e2225444282f10b6a33fc3ea87cb0ef2075a049c007002a02744e189af13e62d2c314883b18e211946a982f10125027600a86810dc22b54098809c80b727c453c8a970e2e18c402d40e993e60e7454b87170c622d2c56d8bd302aa175c208408d8a76284a003c015000e032c6708d330bf6087a01cc00106e6032c67086e10d0234cc2d3876505be1c8c01c80ed0b821ca42fa86a116da1ff438a81c509f630041274039844e33840658681064a120c09b86c5160202d40d68250800f005401c8bc3000e03ac7868681015a1cd439b8c931d6a04c405681b7136e3bd44018124800f000c00a840b000e27c474f85df066e0a6c324853a800f102c01c8bc3002a027400381dd13e61e1c0744039802a089c01c80eb1e1a1b840568f0d0e5603ac39b808c81d732a4525408d838604c44db4039802a102c3b28039144e3c9c16f8c87026e3c9c51386dd002a03bc4f88e9f011a2d4c14d87230e52172408180ea81df1b844e189f316962d4c314883b18de354c232812102321a6434d868f04de1bfc2c587eb0f7613e414e82a1037503b639185c10b9217d4081871501d71dd478f800e8073102c00a809d0072055c0ee8b53107631bc44288a7112a09bc027c04f142900e600a878701d627c474f85df007103ae3c380150816027400389f301d32d4c2ef80f702e1030e27a854e813b000c17789c3137606dc4e08ef50f0e324c5a988850faa042472c8204802b169c00a8005013a030c5e180e9142225fc68089ac81d32d2c00389af0c1a119441d8c6f05e239cc328832881870bbc4e189a112e627043c381ab0b4a1194638888510a6081431788890faa05240a689590bd60f0409540058196015c67080f303421b8434082f103562a3c3f58aab18de16d467f807b03ce00140838859107a164400f82690d450276113809d0186008206ec39d02822a5a061c39d002a102c6518cbe813b005403a8013013a030c1bd89ac8187066c324860c813b000401b8f27010e026631a8e1e812739cc4a2407580060bbc4e189a113821e1c34086e108ca2b5475a8c7110a618bc3ea829b0292050c29d86490126208200ac5a7002a032c02b8ce10d021b8475a8cc918de09bc03a81df0132365c1cc877f118902660008d23019633843708cc918de1a0475a807b10be09b45318d110132088c3b0853b0c922a3c1ee828f03e6370c60f803b09f606bc2498b6d0d46224c220827707120d3a04ccd8f0fd607cc1ee85c280eb015c11180750a76025e5b58d1080eb0004029c53b151e0f7479f4015802a2f0c0298075073a29cc02980151786008c03ac9c31382256466486c9033a221469481a30bd6200c102843480a70054192803100a601d4046c0031732) (ReplayFast.packedGroup 6 0x126781829a8077016c186805b000a009c0b8803b00e200042f7886f17ae012201dc00100b60014013801706e6018c40680db1d0a3a3c041839508ce3b44278803a81b700042df808709d211c42b086350a4d018e0008373196a28d404c8605022e32b41e285091da5016e29d805b00c501fe4dd89330391016e29d8107002e102c002802700b6001e70a8006802b1fc400a4007802e00140138007026a17bc02e80f680b714ec083840b000a009c00b8881000e2064378805a8023094c06d8074800f206408487d10fa6054400889591e7626844de89c108ca323c3db8006802301fc12e8def0022046a084c9330e560ada083c40b01de321c082c0770a7503ee38281e11ea903be002840b0a7603bc07cca6d020617e443040dd8fe227da05cc7f1126502de6f48000815b162c3ea8f13137501ce75589ba80470a5c30f873e802f0004002801700e602dc05c80ad0e52008c7a5881f01ba11440cc40b9816e02e2074c75f186d02de00b807301d20014013802381f2328c61a8a8f004602da07ccf3b186903a6226800480e7005c07c800500e602b43948f110e121dc42078d0912861eb43d582e10ace09ec44b40b9802e001469b8f1080e7005c07c8005004e01cc04ac1710f5101ce00087090ee2103c70c8d091286087424e82870106133426485a0802f000400287090816005c04a8c87017201cc03a80db04c203740688a0081bb1c243b882911a921cf435e82ad021e2c8426482fc81b701fc068c905020902e60008017000a025438484a31a6e02bc1b2826115ee2d1436b854706020f1446d87990f3a0612057c005053606dc46e813a812b01640578e55012902be00080590be21c241b984c70126010c2508a88812724bc000408d80021c241b984c71a1202f4040849d006b00d4332405980021c241b984c7094637f40008af70a41005e0028709004e0164226891100e601d403f8905000200140138059089a2444384807300fe01d4205878709661aec4d684d716961094232883b002e20140908ab10a6e213442e87930b6e0b3c37c811312e21bdc685407f93fa26a40fd8b4b18de119441d83e91ce604843ab407592ae2ba44b0407392b23cec4d089bd0fd22e1c617875f09061b6447e40598002009c3848047072a0f143e985670e5205c43b88426808f00043848373098e009c4978ed1017a00ee0f78283048900ce000837500e5009630d8cc2800f000c4e08ad5101100160128005000e00b66888b6b00ad009610f80058066009400280e9138500160198025000e0014346803b005a271c3738a7901460b1c1f280b8807726dc3f889d8806700940038033194600ec4e189d5135e0bc43c3843e8077001c0198ca3000a011c01d87870d1a0232023c005000e00cc6518059008e00ee01d800080b3001c0198ca3000a01d402c868d012501664e280010066268403a800719460094002873d15b22f744b9805913720acc49a8a490f721eec17982f506561db432d848a80eb000400380331946001401dc9b713460bc4159897515b2275a019c00700fe00cc012803b138a0f8403a888b152e386c00488a70a62144c731403b8066001c4eb40338f0e009400380050d1a00ec0198047011b0f840464047804a036c4dd4033936e273414b85710faa1f441d283a7008e00cc70d8009114e049c1c380af04d900ee002873d004a1a345ee8e1b01ba196c517802d0002079c41a873d17ba2b6419280d112e626e42d389590bda00ec07d40dd804a001c4e5895b0bda01da012c0250a76001c002868d138a00b44eb4071940227144d8890512d100b61f08092800f001c038802d05822f6a016c00700e21e1c0168d3301ab177c21d402d8002001c00288451a46015c06580d5000e01c43248005005a02c413280dd0aee072a038c007043d00be038802e813b064c4fa4007800e102c4888077000e0274010853b11ea39c444a8e64813b001c04e80fd881603be488807681bb00041b98cb51e3502ce000847708de1ab4020409d8002001c04e823f000a21140598020813f149c15485a2813b0014003840b00fb00bc29d807c812b1c3c2f880430cae0004021870f06e60f144758d4308d2138c04f809d0d6100be0008373196a1d6c47584770c6a2f740c44007800e025436e800505b638bc06e802e812b000401780070dba001442280591c5e018a017c0070dba0084002809505b638bc0008a2b190e18a43ea8e59072a354c4368193005e261204ac001000e1b7401080050d1a1e1c422805901d638bc64380ef104603f4073809516a618a43ea80f10a220cd44b4810d0b250256000873d0d7a2d143598469012a078c06c851681fb33fc6bb86ed135d016602c89e50e02260207bc7f1136503c61d2804681bb045c54783dd01ba0146000837300c223ac032828f1516040c2ce81a903d222c2003c051000e018a077c9f314fe098a031c40b190e01da028c00700420014028811700c614ec7838a19112a18da031c00106e6243403080630a7617d47848f0711ea0f74322828f0b8207cc24186c714310186000837300c20f1c5f78dc705c5018e000837311d614ec78483dd0686040427680fc80a3001c01080050f0e018c077860d135e31bc02840ef8002001c002802100c62114059c53b114e20ec637888504de20e442a82af016502560008de900cd)))) (q (q (ReplayFast.packedGroup 6 0x4419f801980020f740d08af106e60a3c545821d01ce23c406082bc802b001c10f40118002001400a8085000e1e1c02b80050d76006400880f2803300043848373089a011c4068043078a020405e8e39006900560038057000a00543248019178e03ca00cc08d0619005600a80f3178e191451a81d0802b00043848373089a036c023880d00863a141e28e390105001e0038c470045001e00a8007007a008c00c8a730f9e2c4432484fe802b00543928004807b016c011c0230a7600643d440238a76000400a80050e523d2c00c8194803b00043838f50803300f40038019023e102c00a811700ee007439487d30fa206dc21180ff074a1bec6f782070e8e018413f8bc7147616d467f83e905e214bc0bd826d0fae213c41c885500be3a2c00f401d88160064003811f00ee00743e8853b040d0076011803d0032005434680410f2600744e28f0518de20ec328809d01e101060038019023e102c0824023800e00f400a80050816006408f80770002045c03088eb00ca14ec1b98f4b121a3c141ca8cdf05c632ac0d481831dee2a2a00ec731143d006600c840b002a0014392807680330004003803d002a001462787450b0601743e887d30c2a0e540a88019003a1aa435585a30b363b4406f85cb0e8e1e4c316867100460e9413889c716c626e200ec001003200f40038015000a313c02e87d10fa605441ca86150b0600740f18a650d6e3b4406f85230e4a38d40ac807f0f250076000801d0a4611bc3578040803b000462780690b46062400e80828033000401e8007002a0014627805d0fa21f4c0a883950c2a160c29d801900d6078c78b8a651da211dc06f87250f26019c03fc62d0ce2099c011c12d105a008a035c0b30b4601ac0c4405d80021ca429d801900fe078c78b847707a6295c76e879313621934500805d138901fe000872901661ae40f580690f261934500806b0692168a035c0010106237c27688f280d3000408b837300c223ac31a82130b4609f404140198002045c62786b30f3e190c0f180830032018431c80bf0b3e17cc2de8300807b001400a8025061a00f403487d1002a001c00281b700d609fc2da8931147501ae00087d3072a1c0c1b9807f0112106c7928aa70f4901a601e8005000e005401287030e521ac422881990002022438186b11de62a040388af70a4200740358d1300d2083433186128113000438180b706e6038c00087030d623bcc540807f0112337c05d86130a9219ac0c786648113000438186b1078a2c5c23684270eee00d41b6407f80020dcc57b8c330da501c600087031ea100f60028007002a00f4012830c807b00043f083c50e0602dc03380df14ca313c31c85a30b3e11bc00c85f3017e2bdc2de8520804b1c0c05b829106621632011c00313ce25a41ad8982802b00540118e8f004a306a019c0870001009600a8023000e27147478395007a00940198ca11bde147a01ec023002a001c205822700773a340b88a13143e1e844f340238046005404a40238f0e008c003801502e21f4c4e28395004a00ce00a80050d7600444d8402580020dcc7688cdf038a03044f3896907fe260a011c001000e0114002837902b6390c0f98015138a16d44d84015802a01c4012853a802f186c610401580fe01c429d8023002a005a011c001000601c400380230e3e01fc002840b0a761aec1b984c7145200ec05180b90fa21f4c3128395063607bc13387f11011008e03f800700e2001429d86bb044e00cc01187f1022100ce002807f0066089c038853b002e1fc400180050d76270401e89a08067000404285bf0eca021c3bd806509d61c9c019825e80ff00140388007011e1c7c049853b0112024403f409380020dcc2638c3315161b4c0498100811300140478071000e1c7c29d808900020dcc2638c331d0a1b4c04180938ef6301a048c53b0fe2005a047c071000a0edc0474017800a1aec00b89c6811f14ec044c0050d7604d43f8801680eb1dc438582df0a161ebc6778d0880e700043858b0c80e314ec02dc007000a1e1c35d8c950151008e49980030fa21f4c0a88e8d138e26e44dd89c11d26116c0ea401793660046178815c800f00440038023183900460028011000e005c01187050946232c1b2854d019a03a2011c0050022009c00b80070a76016c07a802300e21f443948f5508a202b47a78a3d00e5016e000800500221c1400384a306ca1b5c3be805b00ea02441bf8bb880eb00041b287211e95016e00280550023005c0038025002100ee1178a028023005c003853b18363a3a003c005000e009c01d80110e52005c02d4007807600443948017000e016e3e8861f00e1001e000805b0076004400b840b000a0214003405b802e0044047803b0e521f4430f80ef00e100ee00080110e52005c2058005007614ec047822504c201d43e983950fa202243ee805a81131e0400040758002023c1308705044a1ca41b988d1098e23ac11c8e2b0fa60e5466f8ef700863d6c332405b836e3c9406880748077004400b8005004e14ec0474011802e001402d803b190e004403885710c3e0a6c2c584511ea901c606e89ba8023000401d805b0816005c002807100221c141308f550d6611cc23481eb03c6019c06c8019017e1f74085808901221462008c017015e0042038c001000a0dcc07d805b00760122031c70d0125) (ReplayFast.packedGroup 6 0x1c0068b2b0c920022006c007044e102c00782db192a003401582c1020a3c1a006c001001a371c1e28cd103d2003c0038117000a0d2c3b2801901163b6c00885f500a216741ee8a868023006400380d70c6a13a43918612801b003c00382ef0816325416d800d006e087a007c00100da001c20582bf0bd6003400782930c9a14ec47a400f800e102c15f85eb144e00341778c6f09660c9411385a70eca006429480e102ae077445381ed04de21fc0078ce11b9e0b0412d8681187a13ec0af86a2801f31bc41d8b530326013a006c64900ee0bfa004c53b15e5001e0068011001a0014659800700e200141a58015003e003400780210be6008c004862905361f44394807480470004038807302e2311c0198635042500860d08034801f001c038801f001a00141a58027004217c40118771001d008e002800d004e0fac004400f8e16003c011849d1a11008e00082df0e16142c1e28015194e3864267823b0f5e0c8c06c8742801f000416f870b0a160f140388e43019207942508331001e019c0d38a830046127444b847f0f46138a011c4df09c21e8c06340218002005403880850df205c404380010ace11c46238635013d007e0068005196600140068027000e01c41a5801505be1c2c010804504ea390c064801f0bea0024014800f0f66008a014c4ab0b82072439140238bea325428a85c50e4612a46b38295031616aa00fc02d000201cc04282df00e21c2c04380230052003c367894d08d60c3400f402d800201cc04282df00e21c2c04380290d9e17241868722805300040118c070f5e020c23d851d09a6168a011c7770ac61eba010c00d000e11340008005001234dc251802700e2008405e8023031a060407688268043008428a402781e60d740ef40219a6e128c0b8802100460724331402386da0882010cd3702e20724330401580020844253400d800e00141a5800d148211f2006c0071bae005400280131bae24440064015800e00140118013000e0014010840b0696321c01385f500ee00541ee8dab18a9005600086d3051e2a2c00a821d0201009e02c800680471c2c6fe82df037900862268c951bae0034009cd2306e2077a006c40b00ee006a003c005000e003464c401199320012006c007001a11f4002400d801a00140038d1106de077a006c001001a001c00288ef00260dbc0508958801b001c002853b18c9001e0008007002202d4065800503be0dc4691884519c21b841ae80f300ae22146648c6f03da088c43f800d1a660b4c01c8022801b0004003800503be0d7407983711a46032c4228223110a014c00640118002001c065800503be0dc4691884519c21a04370835d01e6015c20587871992221463781ed044621fc0088d330bf600e401040118002001c065800503be0d7407983711a462114442800d026e0042010c0b103a201e4552401b8a76061a004c9a706ba257a003c005000e32cc0008009000f001c07e8007081601f40188001108a001c002834b001600040438635080e0004043863505be1c5423885a30b36006c18b82570fb613441078083003f13b4227401b8002021c31a84710b46199c2768765089e126433281c1121e003a003c005000e32cc0008007001300840028845107631bc00d835d135e00244d6401b98de20ec4b38965001322141fc4007800e102c03b800100120084002834b005200bc29d890d01d623dc2fa801500320b5c0768244802b1984624400b8a760122004c007081601dc000884500123c9c01f400980021d9400c884505be1c54004861b0536002c00a40198002392433240158aca1dcc3d74011800217bc043856708e201ba004c001026e21143b280e10e461724081800f0aca01243b980c2800f00140038cb3190e172c0028c9500020d2c38a80870ace11c411e8b9b0b4218545968666800f008464a800700121c3c7178c86801300142f5834b192a004425985a71732259c4a986490c361a046498e1b00122a3c0f6826d0c0221fc3de81af0b8d00460008c87013232d41e28ed300ce0a0c122866114bd001e00085cb0e2a04dc64380870ace11c426c4005800e00140d0833e800b0044003801b000a0054016800106aa293c000837315160a3c07381f3057a2d241874011800e00446e7801b00ae00146708def003203cc0d082f1178e28ec2da8cff1d4e2aac3af81e700f609b441e885110b2007c46685fd0b8e06d41c8401f85e2007c0da825904d601344574019800e015c0088dcf003602d437d8def000a1aec192801517f6002403d8851003234440678bd30ebe009469181df059205fa00cc0070022006c00a8223000a009c05880191535009e04983b70e3d00960008375042e2ad46ef804503b6040200dc00700ae00140128015000a006c0038057012e000401380550079009607981df120a02c4251889a8037001c02b8005002a006c07981a1147616d454d875f03e635ec058401b802a001c0088dcf19c2015c002802500c6348c6998def17f6002400d826e807b02c410481471535006e2b8801b05da077c3248617070a031442584c5039e0b52012c001000a0054003822301f202c40678a9b07ba2a2c07380e5178900460038005002200941114011800e015c0088d111ab62b6a01ac1d10fd9008e67080b103a202945524011800e0044699878701aa087a008c007000a)) (q (ReplayFast.packedGroup 3 0x3423c860b18c90036000800500123264036800680170004002800919320d2c00381e919a201b46e381d307b6037c0228083050a02aa003c001000a002464c80070016085c6b48ab500c622fc0f8818d004a2bfc25686da80170a641b782be8013001c00280090016003400987f100350036002895906e225ca005c96b06e22612004c009003a001400680270016244420580770a763bf2005c00d044e102c002800b192a009c08280070075002e0068009081600140138881190e01dc005400d80020024002834b06aa35a46ec83dd07fa039c34387eb0ebe003440685f315fe2a3c23d853b1ad500366d58e128013) (q (ReplayFast.packedGroup 2 0x3400389690bca1d0400083830c3e15c476080d30fa2349c3198511000500362058009001a01dc002400d8b96001c4fa89690bda026c4f340098012002e00382228013001c0b880a70001000e00187b0800f1f1c00040058e820006002800908fa0004004800506963264005800719a2371c0ba81631956) (ReplayFast.packedGroup 1 0xb000a001c00480010e4a003403b40018002001c02580048003001c00087410006275c006c01712d1000e3c380010816)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2429399 : (runProg 6 (evenMask 217) (s2429399,get4 s2429399 0) p2429399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h2 h48 h53 h58 h59 h60 h63 h64 h76 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u112 := (R u48 Z2435 48)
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
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2429399 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3320,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z911,(R Z4127 u53 53),Z911,Z911⟩,Z1572,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 Z303 71),Z3661,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1093 70),Z1745,(R u57 Z2490 57)⟩,⟨⟨Z516,Z3960,Z516,Z516⟩,Z1275,(R u6 Z1909 6),(R u60 Z2667 60)⟩,⟨⟨(R u71 Z717 71),Z4042,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1427 u76 76) u124 124),Z2086,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3385,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,(R Z4160 u53 53),Z945,Z945⟩,Z1619,Z2336⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3817,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1129 7),Z1778,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z586,Z3982,Z586,Z586⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1949 70),(R u125 Z2728 125)⟩,⟨⟨(R u48 Z755 48),Z4063,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1487,(R (R Z2167 u105 105) u122 122),Z2898⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3470,(R Z164 u2 2),(R Z164 u2 2)⟩,Z986,(R u1 Z1653 1),(R Z2379 u112 112)⟩,⟨⟨Z421,Z3910,Z421,Z421⟩,Z1172,(R Z1822 u164 164),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u6 Z638 6),Z4001,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1994 71),Z2782⟩,⟨⟨(R u65 Z830 65),Z4083,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,(R (R Z2217 u105 105) u123 123),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3598,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1053 u69 69),(R Z1716 u2 2),Z2419⟩,⟨⟨(R Z468 u76 76),(R Z3944 u76 76),(R Z468 u76 76),(R Z468 u76 76)⟩,Z1210,Z1850,(R u60 Z2649 60)⟩,⟨⟨(R u70 Z674 70),(R Z4022 u76 76),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1387,Z2038,(R u63 Z2811 63)⟩,⟨⟨Z878,Z4104,Z878,Z878⟩,(R u63 Z1538 63),(R u48 Z2236 48),(R u125 Z3194 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3328,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,Z4134,Z921,Z921⟩,(R Z1586 u127 127),(R u125 Z2305 125)⟩,⟨⟨(R u71 Z311 71),Z3689,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1100 70),Z1751,(R u57 Z2503 57)⟩,⟨⟨(R Z524 u76 76),Z3966,(R Z524 u76 76),(R Z524 u76 76)⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1918 6),Z2679⟩,⟨⟨(R u71 Z726 71),Z4048,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1440,Z2135,Z2862⟩⟩,⟨⟨⟨Z88,Z3412,Z88,Z88⟩,Z957,Z1631,(R u48 Z2341 48)⟩,⟨⟨(R u1 Z376 1),Z3824,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1144 71),Z1786,Z2579⟩,⟨⟨(R Z601 u5 5),Z3987,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1334,Z1958,Z2753⟩,⟨⟨(R (R Z787 u76 76) u112 112),Z4067,(R (R Z787 u76 76) u112 112),(R (R Z787 u76 76) u112 112)⟩,Z1492,Z2181,Z2903⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3491,(R u6 Z256 6),(R u6 Z256 6)⟩,Z995,(R u65 Z1670 65),(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨Z431,Z3918,Z431,Z431⟩,Z1181,Z1826,Z2626⟩,⟨⟨(R u6 Z647 6),(R Z4005 u53 53),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z2002 71),Z2786⟩,⟨⟨Z849,Z4088,Z849,Z849⟩,Z1520,(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3608,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1063 6),Z1722,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z477,Z3948,Z477,Z477⟩,(R u57 Z1220 57),Z1880,Z2653⟩,⟨⟨Z682,(R (R Z4027 u53 53) u76 76),Z682,Z682⟩,(R u60 Z1391 60),(R Z2059 u112 112),(R u63 Z2815 63)⟩,⟨⟨Z886,Z4109,Z886,Z886⟩,(R u63 Z1547 63),(R u48 Z2241 48),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z4147,Z928,Z928⟩,(R (R Z1609 u64 64) u160 160),(R u125 Z2322 125)⟩,⟨⟨Z315,Z3703,Z315,Z315⟩,Z1110,Z1763,Z2545⟩,⟨⟨Z530,(R Z3970 u53 53),Z530,Z530⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1924 6),Z2686⟩,⟨⟨(R u71 Z732 71),Z4052,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2142 u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3424,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z975 u148 148),Z1637,Z2346⟩,⟨⟨(R u1 Z383 1),Z3868,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1152 71),Z1798,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z610,Z3991,Z610,Z610⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1968 7),Z2767⟩,⟨⟨(R u1 Z800 1),(R Z4072 u53 53),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1497,(R (R Z2191 u59 59) u171 171),Z2909⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3505,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1000,Z1693,(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z440,Z3928,Z440,Z440⟩,Z1189,Z1834,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z653 6),Z4012,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1378,Z2011,Z2793⟩,⟨⟨Z860,Z4093,Z860,Z860⟩,Z1526,(R u60 Z2226 60),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3632,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u6 Z1071 6),Z1730,(R u48 Z2439 48)⟩,⟨⟨Z484,Z3952,Z484,Z484⟩,(R u57 Z1229 57),Z1889,(R u60 Z2658 60)⟩,⟨⟨(R u7 Z695 7),Z4033,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u60 Z1395 60),(R u57 Z2070 57),Z2833⟩,⟨⟨Z896,Z4116,Z896,Z896⟩,(R u63 Z1553 63),(R (R (R Z2272 u76 76) u112 112) u124 124),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R Z4153 u53 53),Z935,Z935⟩,Z1614,(R u48 Z2331 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3810,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1122 7),Z1773,Z2553⟩,⟨⟨(R Z551 u140 140),Z3976,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1316 u89 89),(R u70 Z1941 70),(R Z2695 u124 124)⟩,⟨⟨(R u48 Z746 48),Z4057,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1483,Z2161,Z2887⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3443,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z979,(R u1 Z1644 1),Z2362⟩,⟨⟨(R u65 Z396 65),Z3902,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,Z1806,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z619,Z3995,Z619,Z619⟩,Z1353,(R u7 Z1978 7),(R Z2776 u53 53)⟩,⟨⟨(R u1 Z811 1),Z4078,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1505,(R (R Z2196 u59 59) u171 171),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3524,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1027 u5 5) u53 53),Z1705,(R u63 Z2396 63)⟩,⟨⟨Z453,Z3940,Z453,Z453⟩,Z1200,Z1846,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z667 70),(R Z4018 u76 76),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1383,Z2023,Z2800⟩,⟨⟨(R Z870 u2 2),Z4098,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1532,(R u60 Z2231 60),(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3642,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1077 6),Z1741,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z496,Z3956,Z496,Z496⟩,(R u57 Z1235 57),(R Z1900 u69 69),Z2663⟩,⟨⟨(R u7 Z703 7),Z4037,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1412,(R u57 Z2078 57),Z2839⟩,⟨⟨Z902,Z4121,Z902,Z902⟩,Z1563,Z2280,(R (R (R Z3315 u112 112) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3321,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z913,Z4128,Z913,Z913⟩,(R Z1582 u127 127),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 Z308 71),Z3663,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1095 70),Z1746,(R u57 Z2496 57)⟩,⟨⟨Z519,Z3961,Z519,Z519⟩,Z1277,(R u6 Z1912 6),Z2674⟩,⟨⟨(R u71 Z720 71),(R Z4043 u53 53),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,Z2117,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3386,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,Z4163,Z947,Z947⟩,Z1620,Z2337⟩,⟨⟨Z368,Z3818,Z368,Z368⟩,(R u7 Z1130 7),Z1780,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z590,Z3983,Z590,Z590⟩,(R Z1321 u122 122),(R u70 Z1950 70),Z2729⟩,⟨⟨(R u48 Z758 48),Z4064,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1488,(R (R Z2168 u105 105) u122 122),Z2899⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3472,(R Z188 u76 76),(R Z188 u76 76)⟩,Z988,(R u1 Z1655 1),(R Z2381 u112 112)⟩,⟨⟨Z424,Z3912,Z424,Z424⟩,Z1174,(R Z1823 u164 164),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u6 Z641 6),Z4002,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1997 71),Z2783⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4084,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1514,(R (R Z2219 u105 105) u123 123),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3602,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1054 u69 69),(R Z1718 u2 2),Z2421⟩,⟨⟨(R Z469 u76 76),Z3945,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1212,Z1851,Z2650⟩,⟨⟨(R u70 Z676 70),(R Z4023 u76 76),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 Z1388 60),Z2040,Z2812⟩,⟨⟨Z880,Z4106,Z880,Z880⟩,(R u63 Z1541 63),(R u60 Z2237 60),Z3204⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3351,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z924,(R Z4135 u53 53),Z924,Z924⟩,Z1587,(R u125 Z2310 125)⟩,⟨⟨(R u71 Z312 71),Z3690,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1102 70),Z1752,(R Z2511 u53 53)⟩,⟨⟨(R Z525 u76 76),Z3967,(R Z525 u76 76),(R Z525 u76 76)⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1920 6),Z2680⟩,⟨⟨(R u71 Z727 71),Z4049,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2138 u58 58) u170 170),Z2863⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3413,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z963,Z1634,(R u48 Z2342 48)⟩,⟨⟨(R u1 Z377 1),Z3825,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1146 71),Z1789,Z2580⟩,⟨⟨(R Z602 u5 5),Z3988,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1336,(R u7 Z1962 7),Z2764⟩,⟨⟨Z792,Z4068,Z792,Z792⟩,Z1493,Z2183,Z2906⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3495,(R u6 Z257 6),(R u6 Z257 6)⟩,Z996,(R u65 Z1673 65),(R u48 Z2387 48)⟩,⟨⟨Z433,Z3920,Z433,Z433⟩,Z1184,Z1828,Z2627⟩,⟨⟨(R u6 Z648 6),(R Z4006 u53 53),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1375,(R u71 Z2003 71),Z2790⟩,⟨⟨Z854,Z4090,Z854,Z854⟩,Z1522,Z2223,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3610,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1065 6),Z1724,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z478,Z3949,Z478,Z478⟩,(R u57 Z1223 57),Z1881,(R u60 Z2655 60)⟩,⟨⟨Z686,(R Z4028 u76 76),Z686,Z686⟩,Z1392,(R Z2061 u112 112),(R u63 Z2823 63)⟩,⟨⟨Z889,Z4111,Z889,Z889⟩,(R u63 Z1549 63),(R u60 (R u48 Z2242 48) 60),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,(R Z4148 u53 53),Z929,Z929⟩,(R (R Z1610 u64 64) u160 160),(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3756,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1116 7),Z1768,Z2547⟩,⟨⟨Z532,Z3971,Z532,Z532⟩,Z1307,(R u6 Z1925 6),Z2689⟩,⟨⟨Z735,Z4053,Z735,Z735⟩,(R Z1475 u89 89),(R (R Z2143 u58 58) u170 170),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3425,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z976 u148 148),Z1638,Z2348⟩,⟨⟨(R u1 Z385 1),Z3897,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1153 71),Z1799,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z612,Z3992,Z612,Z612⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1974 7),Z2768⟩,⟨⟨(R u1 Z802 1),Z4073,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1499,(R (R Z2193 u59 59) u171 171),Z2910⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3517,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,Z1001,Z1696,(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨(R Z442 u2 2),(R Z3930 u53 53),(R Z442 u2 2),(R Z442 u2 2)⟩,Z1194,Z1836,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z656 u142 142),(R Z4015 u76 76),(R Z656 u142 142),(R Z656 u142 142)⟩,(R u60 Z1379 60),(R u48 Z2016 48),Z2794⟩,⟨⟨Z863,Z4095,Z863,Z863⟩,Z1529,(R u48 Z2228 48),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3633,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u6 Z1073 6),Z1731,(R u48 Z2444 48)⟩,⟨⟨Z490,Z3953,Z490,Z490⟩,(R u57 Z1231 57),Z1890,Z2660⟩,⟨⟨(R u7 Z697 7),Z4034,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1402,(R u57 Z2072 57),Z2835⟩,⟨⟨Z898,Z4117,Z898,Z898⟩,Z1555,(R (R (R Z2274 u76 76) u112 112) u124 124),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z4154,Z937,Z937⟩,Z1616,(R u48 Z2332 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3811,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1124 7),Z1774,Z2554⟩,⟨⟨(R Z552 u140 140),(R Z3979 u76 76),(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1944 70),(R Z2697 u124 124)⟩,⟨⟨(R u48 Z749 48),(R Z4058 u53 53),(R u48 Z749 48),(R u48 Z749 48)⟩,Z1484,(R (R Z2164 u105 105) u122 122),Z2888⟩⟩,⟨⟨⟨Z161,Z3445,Z161,Z161⟩,Z980,(R u1 Z1647 1),Z2372⟩,⟨⟨(R u65 Z399 65),(R Z3904 u76 76),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,Z1812,Z2594⟩,⟨⟨(R Z627 u69 69),Z3996,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1354,(R u71 Z1988 71),(R Z2777 u53 53)⟩,⟨⟨(R Z814 u145 145),Z4079,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1508,Z2203,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3545,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R Z1028 u5 5) u53 53),Z1707,(R u63 Z2398 63)⟩,⟨⟨Z454,Z3941,Z454,Z454⟩,Z1202,Z1847,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z668 70),(R Z4019 u76 76),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u60 Z1384 60),(R u48 Z2025 48),Z2801⟩,⟨⟨Z873,Z4100,Z873,Z873⟩,Z1533,(R u60 Z2233 60),(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3644,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1086 70),Z1742,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z500,Z3957,Z500,Z500⟩,Z1269,(R Z1901 u69 69),(R u60 Z2664 60)⟩,⟨⟨(R u7 Z704 7),Z4038,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1424 u76 76) u124 124),(R u57 Z2080 57),Z2844⟩,⟨⟨Z903,Z4123,Z903,Z903⟩,Z1565,Z2283,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z4130,Z916,Z916⟩,(R Z1583 u127 127),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 Z309 71),Z3666,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1097 70),Z1748,(R u57 Z2497 57)⟩,⟨⟨(R Z521 u76 76),Z3962,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1280,(R u6 Z1914 6),Z2676⟩,⟨⟨(R u71 Z721 71),Z4044,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1431,Z2124,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3388,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z949,Z1622,Z2339⟩,⟨⟨(R u1 Z370 1),Z3820,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1139 71),Z1783,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z596,Z3984,Z596,Z596⟩,Z1322,(R u70 Z1951 70),(R u125 Z2735 125)⟩,⟨⟨Z760,Z4065,Z760,Z760⟩,Z1490,(R Z2169 u122 122),Z2900⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3488,(R Z189 u76 76),(R Z189 u76 76)⟩,Z990,(R u1 Z1656 1),Z2382⟩,⟨⟨Z425,Z3914,Z425,Z425⟩,Z1176,(R Z1824 u164 164),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u6 Z642 6),Z4003,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1999 71),Z2784⟩,⟨⟨Z845,(R Z4085 u53 53),Z845,Z845⟩,Z1518,(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3603,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1056 u69 69),Z1720,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨(R Z473 u76 76),Z3946,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1213,(R (R Z1875 u5 5) u53 53),Z2651⟩,⟨⟨(R u70 Z677 70),(R Z4025 u76 76),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1389,Z2043,Z2813⟩,⟨⟨Z882,Z4107,Z882,Z882⟩,(R u63 Z1543 63),(R u60 Z2239 60),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z4136,Z925,Z925⟩,Z1590,(R u125 Z2312 125)⟩,⟨⟨(R u71 Z313 71),Z3696,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1103 70),Z1754,Z2541⟩,⟨⟨Z528,Z3968,Z528,Z528⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1921 6),Z2683⟩,⟨⟨(R u71 Z729 71),Z4050,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2140 u58 58) u170 170),Z2869⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3415,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z972 u148 148),Z1635,(R u48 Z2343 48)⟩,⟨⟨(R u1 Z379 1),Z3854,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1148 71),Z1794,Z2583⟩,⟨⟨Z607,Z3989,Z607,Z607⟩,Z1339,(R u7 Z1965 7),Z2765⟩,⟨⟨(R u1 Z795 1),Z4070,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1494,Z2185,Z2907⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3500,(R u6 Z261 6),(R u6 Z261 6)⟩,Z998,(R u65 Z1679 65),(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨Z434,Z3922,Z434,Z434⟩,Z1186,Z1830,Z2630⟩,⟨⟨(R u6 Z650 6),Z4008,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1376,(R u71 Z2004 71),Z2791⟩,⟨⟨Z856,Z4091,Z856,Z856⟩,Z1523,(R u48 Z2224 48),Z3158⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3611,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1067 6),Z1725,(R u48 Z2436 48)⟩,⟨⟨Z480,Z3950,Z480,Z480⟩,(R u57 Z1225 57),Z1883,(R u60 Z2656 60)⟩,⟨⟨(R u7 Z691 7),(R Z4030 u76 76),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u60 Z1393 60),(R Z2063 u112 112),(R u63 Z2824 63)⟩,⟨⟨Z892,Z4113,Z892,Z892⟩,(R u63 Z1550 63),(R u60 Z2243 60),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z4149,Z931,Z931⟩,(R (R Z1612 u64 64) u160 160),Z2329⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3769,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1118 7),Z1769,Z2548⟩,⟨⟨Z538,Z3972,Z538,Z538⟩,Z1309,(R u70 Z1935 70),Z2692⟩,⟨⟨Z739,Z4054,Z739,Z739⟩,Z1481,Z2154,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3427,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z977 u148 148),Z1639,Z2360⟩,⟨⟨(R u1 Z386 1),Z3898,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1155 71),Z1800,(R Z2590 u113 113)⟩,⟨⟨Z613,Z3993,Z613,Z613⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1976 7),Z2770⟩,⟨⟨(R u1 Z804 1),Z4075,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,(R (R Z2194 u59 59) u171 171),Z2911⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3519,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1002,Z1698,(R u63 Z2394 63)⟩,⟨⟨(R Z443 u2 2),Z3932,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1196,Z1837,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z661 70),(R Z4016 u76 76),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1380,(R u48 Z2019 48),Z2796⟩,⟨⟨(R Z866 u2 2),Z4096,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1530,(R u60 (R u48 Z2229 48) 60),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3635,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1074 6),Z1733,(R u48 Z2450 48)⟩,⟨⟨Z493,Z3954,Z493,Z493⟩,(R u57 Z1232 57),Z1892,(R u60 Z2661 60)⟩,⟨⟨(R u7 Z700 7),Z4035,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1403,(R u57 Z2074 57),Z2836⟩,⟨⟨Z899,(R Z4118 u53 53),Z899,Z899⟩,Z1561,(R (R (R Z2275 u76 76) u112 112) u124 124),(R (R (R Z3311 u112 112) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3382,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z939,Z4156,Z939,Z939⟩,Z1617,(R u48 Z2333 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3813,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1126 7),Z1775,Z2560⟩,⟨⟨(R Z553 u140 140),(R Z3980 u76 76),(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1946 70),(R Z2698 u124 124)⟩,⟨⟨Z751,Z4059,Z751,Z751⟩,Z1485,(R Z2165 u105 105),Z2889⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3446,(R Z162 u2 2),(R Z162 u2 2)⟩,Z981,(R u1 Z1649 1),Z2374⟩,⟨⟨(R u65 Z405 65),Z3906,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1168,(R Z1820 u164 164),Z2606⟩,⟨⟨(R Z628 u69 69),Z3997,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1356,(R u71 Z1991 71),Z2780⟩,⟨⟨(R u65 Z821 65),Z4080,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1509,Z2205,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3546,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1043,Z1710,(R u63 Z2399 63)⟩,⟨⟨Z457,Z3942,Z457,Z457⟩,Z1204,Z1848,Z2647⟩,⟨⟨(R u70 Z670 70),(R Z4020 u76 76),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u60 Z1385 60),(R u48 Z2028 48),Z2803⟩,⟨⟨Z875,Z4102,Z875,Z875⟩,Z1534,(R u48 Z2234 48),(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3645,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1089 70),Z1743,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z512,Z3958,Z512,Z512⟩,Z1272,(R Z1902 u69 69),(R u60 Z2665 60)⟩,⟨⟨(R u7 Z706 7),Z4039,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1425 u76 76) u124 124),(R u57 Z2081 57),Z2845⟩,⟨⟨Z905,Z4125,Z905,Z905⟩,Z1566,Z2289,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3325,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,Z4133,Z919,Z919⟩,(R Z1584 u127 127),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z310 71),Z3670,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1099 70),Z1749,(R u57 Z2502 57)⟩,⟨⟨(R Z522 u76 76),Z3965,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1286,(R u6 Z1915 6),Z2677⟩,⟨⟨(R u71 Z723 71),Z4046,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1434,Z2126,Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3390,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z951,Z1628,(R u48 Z2340 48)⟩,⟨⟨(R u1 Z373 1),Z3823,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1142 71),Z1784,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z599,Z3986,Z599,Z599⟩,Z1333,Z1952,(R Z2749 u113 113)⟩,⟨⟨Z768,Z4066,Z768,Z768⟩,Z1491,Z2170,Z2901⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3489,(R u6 Z255 6),(R u6 Z255 6)⟩,Z992,(R u1 Z1659 1),(R u48 Z2383 48)⟩,⟨⟨Z428,Z3916,Z428,Z428⟩,Z1178,(R Z1825 u164 164),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),Z4004,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1373 u123 123),(R u71 Z2000 71),Z2785⟩,⟨⟨Z847,Z4086,Z847,Z847⟩,Z1519,(R Z2221 u123 123),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3606,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1057,Z1721,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z474,Z3947,Z474,Z474⟩,Z1214,Z1879,(R u60 Z2652 60)⟩,⟨⟨(R u70 Z679 70),(R Z4026 u76 76),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u60 Z1390 60),Z2049,(R u63 Z2814 63)⟩,⟨⟨Z884,(R Z4108 u53 53),Z884,Z884⟩,(R u63 Z1544 63),(R u60 (R u48 Z2240 48) 60),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z4138,Z926,Z926⟩,Z1595,(R u125 Z2318 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3697,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1105,Z1760,Z2542⟩,⟨⟨Z529,(R Z3969 u53 53),Z529,Z529⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1923 6),Z2685⟩,⟨⟨(R u71 Z730 71),Z4051,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2141 u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3417,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z973 u148 148),Z1636,(R u48 Z2345 48)⟩,⟨⟨(R u1 Z382 1),Z3866,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1150 71),Z1795,Z2586⟩,⟨⟨Z609,Z3990,Z609,Z609⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1967 7),Z2766⟩,⟨⟨(R u1 Z798 1),Z4071,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1496,Z2188,Z2908⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3501,(R u6 Z262 6),(R u6 Z262 6)⟩,Z999,(R (R Z1687 u105 105) u113 113),(R u48 Z2389 48)⟩,⟨⟨Z437,Z3926,Z437,Z437⟩,Z1187,Z1832,Z2639⟩,⟨⟨(R u6 Z651 6),Z4011,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1377,Z2005,Z2792⟩,⟨⟨Z858,Z4092,Z858,Z858⟩,Z1525,Z2225,Z3178⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3613,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u6 Z1069 6),Z1727,(R u48 Z2437 48)⟩,⟨⟨Z481,Z3951,Z481,Z481⟩,(R u57 Z1226 57),Z1884,Z2657⟩,⟨⟨(R u7 Z694 7),Z4032,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u60 Z1394 60),(R u57 Z2067 57),(R Z2829 u53 53)⟩,⟨⟨Z894,Z4114,Z894,Z894⟩,(R u63 Z1552 63),Z2251,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z4151,Z933,Z933⟩,(R (R Z1613 u64 64) u160 160),(R u48 Z2330 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3773,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1120 7),Z1772,Z2551⟩,⟨⟨(R Z550 u140 140),Z3975,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1312,(R u70 Z1938 70),(R Z2694 u124 124)⟩,⟨⟨Z745,Z4056,Z745,Z745⟩,Z1482,Z2158,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3441,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z978,Z1640,Z2361⟩,⟨⟨(R Z391 u137 137),Z3901,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1156 71),Z1803,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z618,Z3994,Z618,Z618⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1977 7),Z2771⟩,⟨⟨(R u1 Z806 1),Z4077,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1502,(R (R Z2195 u59 59) u171 171),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3521,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1003,Z1701,Z2395⟩,⟨⟨(R Z446 u2 2),Z3936,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1198,Z1839,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),(R Z4017 u76 76),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u60 Z1382 60),(R u48 Z2022 48),Z2797⟩,⟨⟨(R Z868 u2 2),(R Z4097 u53 53),(R Z868 u2 2),(R Z868 u2 2)⟩,Z1531,(R u48 Z2230 48),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3641,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1076 6),Z1736,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z495,Z3955,Z495,Z495⟩,(R u57 Z1234 57),Z1895,(R u60 Z2662 60)⟩,⟨⟨(R u7 Z701 7),Z4036,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1406,(R u57 Z2076 57),Z2838⟩,⟨⟨Z900,Z4119,Z900,Z900⟩,Z1562,Z2276,(R (R (R Z3313 u112 112) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3384,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z942,(R Z4158 u53 53),Z942,Z942⟩,Z1618,Z2335⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3816,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1127 7),Z1777,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z580,Z3981,Z580,Z580⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1947 70),(R Z2699 u124 124)⟩,⟨⟨(R u48 Z752 48),Z4061,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1486,(R (R Z2166 u105 105) u122 122),Z2896⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3469,(R Z163 u2 2),(R Z163 u2 2)⟩,Z984,(R u1 Z1650 1),(R Z2377 u112 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3908,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1170,(R Z1821 u164 164),Z2613⟩,⟨⟨(R u6 Z635 6),Z3998,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1365,(R u71 Z1993 71),Z2781⟩,⟨⟨(R u65 Z824 65),Z4081,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1510,Z2214,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3550,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1051 u69 69),(R Z1715 u2 2),(R u63 Z2401 63)⟩,⟨⟨Z466,(R Z3943 u76 76),Z466,Z466⟩,Z1207,Z1849,Z2648⟩,⟨⟨(R u70 Z673 70),(R Z4021 u76 76),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1386,Z2034,Z2806⟩,⟨⟨Z876,Z4103,Z876,Z876⟩,Z1535,(R u60 (R u48 Z2235 48) 60),(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3651,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1091 70),Z1744,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z513,Z3959,Z513,Z513⟩,Z1274,Z1905,Z2666⟩,⟨⟨(R u71 Z714 71),Z4041,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1426 u76 76) u124 124),(R u57 Z2083 57),(R Z2853 u127 127)⟩,⟨⟨Z907,Z4126,Z907,Z907⟩,Z1571,(R (R Z2297 u61 61) u173 173),Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2429399 ok2429399)
