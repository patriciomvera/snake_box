import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2437859 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (lf 11879686315) (lf 12027736546106405347394) (lf 1908841)) (node (node (lf 100066162565266) (lf 109963645616186) (lf 100066162565266) (lf 100066162565266)) (lf 12617973908) (lf 14027432139) (lf 68727060930661)) (node (lf 6375596055) (lf 104466222637210) (lf 118761350267028) (lf 140203773452495)) (node (lf 127005338443943) (lf 9371810785588751548590) (lf 122610177917086) (lf 141304358887647))) (node (node (node (lf 368669) (lf 3162463) (lf 368669) (lf 368669)) (lf 4228243499) (lf 3837319128084159954952) (lf 7584161865)) (node (node (lf 6789122479188201341064) (lf 1638472) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 135802102669479) (lf 7449731147) (lf 139104127639725)) (node (lf 106113677910169) (lf 12685107357) (lf 14564270233) (lf 132507192074449)) (node (lf 101716168335525) (lf 106115691323553) (lf 15772475619) (lf 141304291885296))) (node (node (node (lf 3422740499) (lf 105563317338136) (lf 3422740499) (lf 3422740499)) (lf 62126769446959) (lf 8560262142083443769540) (lf 1049465172316979368)) (node (node (lf 120409073901723) (lf 2080894) (lf 120409073901723) (lf 120409073901723)) (lf 35737953443865) (lf 62127843418185) (lf 69826572574827)) (node (lf 11476983971) (lf 69823350956091) (lf 121510733373595) (lf 811059)) (node (lf 8560118005452542083208) (lf 6644359235) (lf 125909316706469) (lf 3260685))) (node (node (node (lf 1253525) (lf 126455112319016) (lf 1253525) (lf 1253525)) (lf 864788446912544936) (lf 129207314784459) (lf 131407411962059)) (node (lf 10537361557) (lf 1531963) (lf 6107586579) (lf 110621361578709332567638062)) (node (lf 125905692598437) (lf 106115691405487) (lf 139103053766813) (lf 141304224653533)) (node (lf 129205167022243) (lf 13490495683) (lf 128108608643271) (lf 3211559)))) (node (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 127007486173379) (lf 57731273498665)) (node (node (lf 3246879176145877778440) (lf 128655343566906) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 1499191) (lf 14027432133) (lf 68727060930605)) (node (lf 12819112095) (lf 1548349) (lf 6376022039) (lf 8855513644349823500462)) (node (lf 127005875298467) (lf 9371806279240076607646) (lf 6913040483) (lf 140204310388927))) (node (node (node (lf 1679517) (lf 3342701) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 119311039013063) (lf 132506789404901)) (node (node (lf 7969822190145161560200) (lf 131954818023496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552431766) (lf 14027448523) (lf 139104396091597)) (node (lf 105563922088088) (lf 12953559213) (lf 52233044189259) (lf 141303419347177)) (node (lf 128104984289447) (lf 7121298999747529801888) (lf 15772442787) (lf 3162371))) (node (node (node (lf 10403111059) (lf 126454038577176) (lf 10403111059) (lf 10403111059)) (lf 11215908654132681343016) (lf 8560262142083443769480) (lf 61030211084331)) (node (node (lf 981886983952629915) (lf 138553766936676) (lf 981886983952629915) (lf 981886983952629915)) (lf 11511056563710617518104) (lf 132505178595533) (lf 62129856897103)) (node (lf 1351717) (lf 69823350956079) (lf 999920078253867162) (lf 2023635)) (node (lf 58827831894059) (lf 15235326147) (lf 130307497435301) (lf 3211535))) (node (node (node (lf 30238650343447) (lf 139649252048936) (lf 30238650343447) (lf 30238650343447)) (lf 1080969475564863656) (lf 129207314768067) (lf 1071986469458690218)) (node (lf 12684894365) (lf 33539064487979) (lf 14698569923) (lf 132507192090831)) (node (lf 1368103) (lf 106115691372703) (lf 1826911) (lf 140754468831420)) (node (lf 1053944578930204834) (lf 13758963909) (lf 135805324288167) (lf 3195179)))) (node (node (node (node (lf 40134926082057) (lf 3195211) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 126457663250626) (lf 7047274569)) (node (node (lf 119307817394327) (lf 109964048269376) (lf 119307817394327) (lf 119307817394327)) (lf 279253966913945638) (lf 15906480325) (lf 132507057873125)) (node (lf 14966579355) (lf 68723839311917) (lf 51682952757270) (lf 62129856946225)) (node (lf 1035927981128999074) (lf 292768064666533920) (lf 7181492323) (lf 1153061708850118846))) (node (node (node (lf 647199) (lf 3309935) (lf 647199) (lf 647199)) (lf 16040468655) (lf 119311039013061) (lf 132506789404841)) (node (node (lf 10404368998033204142098) (lf 125358956118106) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1107989974220062870) (lf 13893198023) (lf 9298240007368016167116)) (node (lf 2885984291) (lf 139101174472861) (lf 423388948615282762) (lf 132506789224625)) (node (lf 128104984289445) (lf 9445602264933327044768) (lf 486445941139456036) (lf 3227907))) (node (node (node (lf 1220629) (lf 139648178307096) (lf 1220629) (lf 1220629)) (lf 132503030849709) (lf 58829979607107) (lf 495455339819909162)) (node (node (lf 4093878299) (lf 138553901154406) (lf 4093878299) (lf 4093878299)) (lf 106115288719529) (lf 131955422773452) (lf 69826438324327)) (node (lf 1315106069726666786) (lf 69823216705591) (lf 1810525) (lf 17114783927)) (node (lf 102816082665643) (lf 14161633475) (lf 1062975421309026468) (lf 3326223))) (node (node (node (lf 3691241495) (lf 1490998) (lf 3691241495) (lf 3691241495)) (lf 3959840803) (lf 5167996997) (lf 1941613)) (node (lf 14832607389) (lf 279256166205571098) (lf 14832787605) (lf 132507192058031)) (node (lf 56628540137507) (lf 105015911309487) (lf 69825364451407) (lf 69826438225983)) (node (lf 4094009387) (lf 1026932878649893058) (lf 135805726941351) (lf 3309873)))) (node (node (node (node (lf 110512261243017) (lf 3342673) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 44535120437257) (lf 62129454227529)) (node (node (lf 88520954912905) (lf 128655746220096) (lf 88520954912905) (lf 88520954912905)) (lf 105015777091751) (lf 5436465223) (lf 139104127639781)) (node (lf 8191210140627843104918) (lf 106115557187757) (lf 1777753) (lf 508966138500743216)) (node (lf 3837174995301750325284) (lf 106115691421873) (lf 15504023779) (lf 141304359002353))) (node (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 119310502109321) (lf 128108474212521)) (node (node (lf 120407060603027) (lf 1884262) (lf 120407060603027) (lf 120407060603027)) (lf 4362543159) (lf 16040714439) (lf 9298226494919463764140)) (node (lf 6644129827) (lf 1564735) (lf 423388398255423514) (lf 9445818464107209818288)) (node (lf 128104984289417) (lf 5033730115) (lf 130307766132963) (lf 3293449))) (node (node (node (lf 10537312403) (lf 109962437656616) (lf 10537312403) (lf 10537312403)) (lf 106114751766697) (lf 120410416455883) (lf 131407546245291)) (node (node (lf 4093878293) (lf 139653681234026) (lf 4093878293) (lf 4093878293)) (lf 12953526425) (lf 745555) (lf 69826438324271)) (node (lf 11611185315) (lf 69823216672799) (lf 14832853197) (lf 8389492828)) (node (lf 129205167038635) (lf 55530236715075) (lf 495453140528414790) (lf 3178789))) (node (node (node (lf 100615985488019) (lf 131953610063926) (lf 100615985488019) (lf 100615985488019)) (lf 12685090965) (lf 6241787981) (lf 59930565189709)) (node (lf 4228128799) (lf 105016045559963) (lf 14564237461) (lf 131407411994831)) (node (lf 96218610196643) (lf 140200551866527) (lf 12913288357382577569822) (lf 69826371108926)) (node (lf 7315267629) (lf 5302198343) (lf 8781695141208057757862) (lf 3195197))))) (node (node (node (node (node (lf 548899) (lf 3178821) (lf 548899) (lf 548899)) (lf 11611234469) (lf 113812943986883) (lf 62129454243941)) (node (node (lf 1253401) (lf 1523770) (lf 1253401) (lf 1253401)) (lf 12349374612) (lf 13758980293) (lf 62129722662989)) (node (lf 6375858207) (lf 855787295844155546) (lf 120960373522580) (lf 140203773452463)) (node (lf 127005875314855) (lf 9371810785588751548574) (lf 139652943790238) (lf 141304358887615))) (node (node (node (lf 630829) (lf 3211615) (lf 630829) (lf 630829)) (lf 7449468971) (lf 114912455614661) (lf 7584161833)) (node (node (lf 7969714099905612644488) (lf 125357748158536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 135802102669463) (lf 6375989319) (lf 139104396091621)) (node (lf 106113677893785) (lf 16980091067) (lf 14564262040) (lf 132507192074417)) (node (lf 92919941079177) (lf 141300197744817) (lf 15504007363) (lf 141304291885248))) (node (node (node (lf 5570224147) (lf 109961363914776) (lf 5570224147) (lf 5570224147)) (lf 62125695672361) (lf 7969930299079227113608) (lf 1080992019110232232)) (node (node (lf 120409073868947) (lf 126459138850916) (lf 120409073868947) (lf 120409073868947)) (lf 4362543145) (lf 1513254010252525640) (lf 62129856929871)) (node (lf 15235080355) (lf 35738356211759) (lf 122610245001371) (lf 679987)) (node (lf 8560118009301034123400) (lf 13356277955) (lf 130307766132933) (lf 3293453))) (node (node (node (lf 1286293) (lf 128654135607336) (lf 1286293) (lf 1286293)) (lf 1080961229026328744) (lf 120410416439491) (lf 131407411765419)) (node (lf 12684861595) (lf 34638710399027) (lf 1794259) (lf 110621361574202983892762670)) (node (lf 15369314469) (lf 106115691405471) (lf 16980353229) (lf 141304224653501)) (node (lf 837765199746654370) (lf 125907571876035) (lf 128108608643239) (lf 3227943)))) (node (node (node (node (lf 1597603) (lf 3342661) (lf 1597603) (lf 1597603)) (lf 12685025453) (lf 113263121064130) (lf 7584161895)) (node (node (lf 3246879176145877762056) (lf 131953878499386) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 34638307680279) (lf 14832771277) (lf 68726792429645)) (node (lf 14966595743) (lf 68723839311931) (lf 5570617367) (lf 9372026984762365821102)) (node (lf 127005875364007) (lf 1581121) (lf 7181475939) (lf 140204310257855))) (node (node (node (lf 1679533) (lf 3162479) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 114912455614601) (lf 128108608659657)) (node (node (lf 1269787) (lf 138551887888456) (lf 1269787) (lf 1269787)) (lf 1107989974287311014) (lf 14027448519) (lf 139104396091565)) (node (lf 105563922071704) (lf 12953559197) (lf 52233044189211) (lf 141303419347153)) (node (lf 101716168335497) (lf 9445602264933595545776) (lf 8634112179769926238370) (lf 3187075))) (node (node (node (lf 14161207443) (lf 128653061865496) (lf 14161207443) (lf 14161207443)) (lf 11216124826914795126824) (lf 8560262142083443753096) (lf 59930565173291)) (node (node (lf 981886983818403986) (lf 139653278580836) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953526455) (lf 132505178595529) (lf 62129856897071)) (node (lf 55528088969251) (lf 69823350956063) (lf 999920078253801626) (lf 1859795)) (node (lf 58827831861283) (lf 13624729795) (lf 1062977070778040516) (lf 3244303))) (node (node (node (lf 2080579607) (lf 102266795671606) (lf 2080579607) (lf 2080579607)) (lf 3959873587) (lf 981897982156300482) (lf 1071986469458493610)) (node (lf 14832378013) (lf 34638576115755) (lf 14698569875) (lf 132507192090799)) (node (lf 56627600613411) (lf 140200686117047) (lf 6376087631) (lf 140754468700348)) (node (lf 1053944579064422562) (lf 125907840344261) (lf 128108608413863) (lf 3244331)))) (node (node (node (node (lf 145138219417609) (lf 3342667) (lf 145138219417609) (lf 145138219417609)) (lf 15906349229) (lf 1646665) (lf 7047274537)) (node (node (lf 101715094462601) (lf 1572928) (lf 101715094462601) (lf 101715094462601)) (lf 279253966913945622) (lf 15906611405) (lf 139104396091627)) (node (lf 12819095703) (lf 68723839311901) (lf 48384015122454) (lf 508967238281003088)) (node (lf 1035927981531660455) (lf 292768064398032928) (lf 6913024067) (lf 1153061708849987774))) (node (node (node (lf 148439304618014) (lf 3342703) (lf 148439304618014) (lf 148439304618014)) (lf 11745452199) (lf 128107132035269) (lf 128108608430249)) (node (node (lf 102815008792731) (lf 128657491050586) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 14966972619) (lf 9298240007368016167084)) (node (lf 3422855203) (lf 16980091053) (lf 423388948615282714) (lf 9445818464107210014928)) (node (lf 128105521160357) (lf 9445602263833815416992) (lf 468429893160960036) (lf 3350935))) (node (node (node (lf 10268876947) (lf 100066832859176) (lf 10268876947) (lf 10268876947)) (lf 106114751783081) (lf 12175256455500821782594) (lf 486447590205374506)) (node (node (lf 6241361947) (lf 139653412798566) (lf 6241361947) (lf 6241361947)) (lf 106115288719513) (lf 131955422773448) (lf 61030076833871)) (node (lf 95119098552483) (lf 69823216705583) (lf 68725718605901) (lf 16577781943)) (node (lf 129204361732267) (lf 15235375299) (lf 1062977070777794724) (lf 3162395))) (node (node (node (lf 87421443301523) (lf 125356540198966) (lf 87421443301523) (lf 87421443301523)) (lf 3959840787) (lf 6241755211) (lf 62129722712165)) (node (lf 8117414157133615939732) (lf 270248416591036442) (lf 14161584277) (lf 140203907735759)) (node (lf 56628540203047) (lf 105015911309471) (lf 69825364451359) (lf 8523726942)) (node (lf 7315234859) (lf 1630279) (lf 135805189808295) (lf 3195187)))) (node (node (node (node (lf 11275534473) (lf 3195229) (lf 11275534473) (lf 11275534473)) (lf 4228259887) (lf 3837319128084159971396) (lf 7047258185)) (node (node (lf 101715631349909) (lf 131954281152576) (lf 101715631349909) (lf 101715631349909)) (lf 105015777091735) (lf 6376005711) (lf 130307900350669)) (node (lf 35736342749209) (lf 106115557187741) (lf 729161) (lf 132507192107241)) (node (lf 3837174991453258285064) (lf 141300197744829) (lf 15772459235) (lf 141304359002305))) (node (node (node (lf 13825851550) (lf 92369177608216) (lf 13825851550) (lf 13825851550)) (lf 16040452263) (lf 128106595131529) (lf 132506789159081)) (node (node (lf 120409073885339) (lf 1917034) (lf 120409073885339) (lf 120409073885339)) (lf 31339772715033) (lf 16040845519) (lf 9298240007367613317292)) (node (lf 11208532131) (lf 35738356244535) (lf 122610379350227) (lf 9445818464106941382832)) (node (lf 6789194545579406164104) (lf 5570601027) (lf 128108474425541) (lf 3178765))) (node (node (node (lf 1220755) (lf 119858042454056) (lf 1220755) (lf 1220755)) (lf 132503030833321) (lf 129206509478091) (lf 130307900334283)) (node (node (lf 6241361941) (lf 138554572243056) (lf 6241361941) (lf 6241361941)) (lf 12416524441) (lf 680003) (lf 69826438291535)) (node (lf 125905692565667) (lf 96111964126363120197550110) (lf 16980353243) (lf 8389492796)) (node (lf 102816082649251) (lf 55530505183301) (lf 495453140528414758) (lf 3227941))) (node (node (node (lf 86871620378770) (lf 138550679928886) (lf 86871620378770) (lf 86871620378770)) (lf 12416491669) (lf 7315529805) (lf 59930565189677)) (node (lf 6375612447) (lf 103916399583387) (lf 14832672917) (lf 131407411994799)) (node (lf 100616656707747) (lf 140200551833775) (lf 140202699612367) (lf 141304358953199)) (node (lf 4094009381) (lf 6912811079) (lf 9076843046387410583718) (lf 3277117))))) (node (node (node (node (node (lf 141841429446674) (lf 3195205) (lf 141841429446674) (lf 141841429446674)) (lf 12684992683) (lf 127007083520195) (lf 7047274597)) (node (node (lf 3246879176145877778452) (lf 125356808634426) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 12617810068) (lf 14832738507) (lf 62129722662957)) (node (lf 10805829787) (lf 103366643761306) (lf 120960776175764) (lf 9372026984762366017742)) (node (lf 100617059360931) (lf 9371810785588751483038) (lf 139652943691934) (lf 141304358756543))) (node (node (node (lf 147339658756124) (lf 3318163) (lf 147339658756124) (lf 147339658756124)) (lf 4228243495) (lf 119310502125765) (lf 62129453998121)) (node (node (lf 7969822186296669536392) (lf 126457259802696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642742935) (lf 7449731143) (lf 132507057823949)) (node (lf 88521290514584) (lf 139100906021037) (lf 1794139) (lf 141303419363537)) (node (lf 128104447402149) (lf 141300197728441) (lf 15504007331) (lf 141304291786944))) (node (node (node (lf 10134659219) (lf 1245208) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 8560226109437932765320) (lf 1080992018976014504)) (node (node (lf 837756402579759250) (lf 128658162139236) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543129) (lf 1513271052884099148) (lf 62129856929839)) (node (lf 15235113123) (lf 35738356211743) (lf 120410684874907) (lf 6577340466)) (node (lf 8560118009301034107016) (lf 13624713411) (lf 130307766132901) (lf 3326221))) (node (node (node (lf 1237015) (lf 131952670539816) (lf 1237015) (lf 1237015)) (lf 1080969475564880044) (lf 129206509461699) (lf 129207851638955)) (node (lf 14832345243) (lf 34638710399019) (lf 1728707) (lf 132507192090855)) (node (lf 15369347237) (lf 140200686117051) (lf 16980353181) (lf 141304224522429)) (node (lf 1053937981860438178) (lf 13758931139) (lf 135805726957799) (lf 3309863)))) (node (node (node (node (lf 13020446866) (lf 3162439) (lf 13020446866) (lf 13020446866)) (lf 15906250925) (lf 126457260597442) (lf 62129454243913)) (node (node (lf 88520954929301) (lf 138550948364346) (lf 88520954929301) (lf 88520954929301)) (lf 30239992635415) (lf 15906513101) (lf 68726792429613)) (node (lf 10671579287) (lf 68723570860077) (lf 6375923735) (lf 9372026984762097385646)) (node (lf 819750800968704162) (lf 35738356162593) (lf 6778806339) (lf 140203773386943))) (node (node (node (lf 13691617436) (lf 3211631) (lf 13691617436) (lf 13691617436)) (lf 11879702695) (lf 128107668906183) (lf 128108608659625)) (node (node (lf 50031738724379) (lf 139651399532616) (lf 50031738724379) (lf 50031738724379)) (lf 1107989974287310998) (lf 14966989007) (lf 139104127590605)) (node (lf 1335331) (lf 16980123837) (lf 51133398278219) (lf 141303419314385)) (node (lf 128105521160359) (lf 9445602264933595545760) (lf 1876069) (lf 3195139))) (node (node (node (lf 14161240211) (lf 131951596797976) (lf 14161240211) (lf 14161240211)) (lf 11216124835161333678124) (lf 1663051) (lf 495455339820105802)) (node (node (lf 981886983952621714) (lf 128658296356966) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416639145) (lf 132505178579145) (lf 69826572574799)) (node (lf 55528357437477) (lf 34638576148527) (lf 990912328639266970) (lf 16510632146)) (node (lf 10994520702001000833058) (lf 14161600707) (lf 1062977070778040484) (lf 3260687))) (node (node (node (lf 3691192343) (lf 105565330604086) (lf 3691192343) (lf 3691192343)) (lf 3691405347) (lf 1053955576194228418) (lf 1062978719843958954)) (node (lf 12684861589) (lf 279256166205636650) (lf 14564352149) (lf 140203907735783)) (node (lf 56628003282983) (lf 140200686117039) (lf 8523604059) (lf 139104060407996)) (node (lf 1417261) (lf 15369576645) (lf 131407143526567) (lf 3309867)))) (node (node (node (node (lf 145140366901257) (lf 3178833) (lf 145140366901257) (lf 145140366901257)) (lf 8707709976289488486564) (lf 44535120453701) (lf 57731273269289)) (node (node (lf 119307280507017) (lf 125357211287616) (lf 119307280507017) (lf 119307280507017)) (lf 252231819058266134) (lf 8707854109071898132676) (lf 132507057873101)) (node (lf 14966579351) (lf 11658630518499585654812) (lf 51682952658966) (lf 508967238281003056)) (node (lf 1035927981531652258) (lf 292766964886405152) (lf 6913024035) (lf 1153061708313116862))) (node (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 114912455598217) (lf 132506789388489)) (node (node (lf 120407194837147) (lf 138553095848026) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558569) (lf 16040714443) (lf 8855504637150434525356)) (node (lf 2886000675) (lf 16980091037) (lf 423388948615217178) (lf 9445818464107210014896)) (node (lf 101716705222793) (lf 1597507) (lf 486444291670442020) (lf 3178761))) (node (node (node (lf 10268876947) (lf 102265856147496) (lf 10268876947) (lf 10268876947)) (lf 132503030849705) (lf 12175328513094859710530) (lf 495454789460115498)) (node (node (lf 4093911069) (lf 131957099724906) (lf 4093911069) (lf 4093911069)) (lf 101717107875993) (lf 131955422757064) (lf 61030076833839)) (node (lf 11342749859) (lf 69823216705567) (lf 68725718605853) (lf 139654554501302)) (node (lf 102815948431523) (lf 8338874188302428700867) (lf 1892455) (lf 3195163))) (node (node (node (lf 100615582834835) (lf 126456051843126) (lf 100615582834835) (lf 100615582834835)) (lf 11289668611578869858322) (lf 7315497035) (lf 68727060930667)) (node (lf 1302559) (lf 279255615845777434) (lf 14832836805) (lf 140203907735727)) (node (lf 10846928735012546469922) (lf 140200551866551) (lf 8523604047) (lf 8523726910)) (node (lf 3288703013) (lf 4899528771) (lf 9076870068535266394310) (lf 3309875)))) (node (node (node (node (lf 13423018121) (lf 3277149) (lf 13423018121) (lf 13423018121)) (lf 7449485359) (lf 3837319124235667931144) (lf 7047258153)) (node (node (lf 119307817394325) (lf 138551351017536) (lf 119307817394325) (lf 119307817394325)) (lf 135802505339063) (lf 7449747535) (lf 130307900350637)) (node (lf 35736342732825) (lf 139101174472891) (lf 729113) (lf 141303419363565)) (node (lf 3837174995301750325256) (lf 106115691389105) (lf 15369789635) (lf 141304358904001))) (node (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 128107668971721) (lf 1080992019110461640)) (node (node (lf 102815008776339) (lf 1966192) (lf 102815008776339) (lf 102815008776339)) (lf 3825655849) (lf 8781650092566125297862) (lf 1957999)) (node (lf 11476967587) (lf 35738356244527) (lf 122610379350219) (lf 9445818463007429755056)) (node (lf 8560118009301034123428) (lf 6644342851) (lf 128108474425509) (lf 3195149))) (node (node (node (lf 10537345173) (lf 1376296) (lf 10537345173) (lf 10537345173)) (lf 132504104607917) (lf 120410282221763) (lf 130307900334251)) (node (node (lf 6241624093) (lf 139654083887216) (lf 6241624093) (lf 6241624093)) (lf 106115288604825) (lf 679955) (lf 69826438291503)) (node (lf 15369281699) (lf 96114251522628260181950494) (lf 14832853149) (lf 8389361724)) (node (lf 129204361715875) (lf 1459208065542299714) (lf 468430992672604198) (lf 3309861))) (node (node (node (lf 100065759912082) (lf 139650191573046) (lf 100065759912082) (lf 100065759912082)) (lf 12684927125) (lf 6241755205) (lf 68726792478797)) (node (lf 2080595991) (lf 105015911211163) (lf 120960776290500) (lf 140203773485263)) (node (lf 127004935774371) (lf 140200551833759) (lf 140202699612319) (lf 141304358953183)) (node (lf 7315234853) (lf 6912794691) (lf 9076870068535266164902) (lf 3277119))))) (node (node (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 127007486189767) (lf 57731273498697)) (node (node (lf 3246879172297385738248) (lf 126456320278586) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 103366442385556) (lf 15906480331) (lf 68727060930637)) (node (lf 10805829783) (lf 104466155389082) (lf 6376022087) (lf 9372026984762366017710)) (node (lf 127005338427555) (lf 9371810785588483047582) (lf 1859683) (lf 140204310388959))) (node (node (node (lf 1417373) (lf 3342687) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 128106595147973) (lf 7047028777)) (node (node (lf 7969822190145161576584) (lf 128656283091016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 135802505322663) (lf 7449862223) (lf 132507057823917)) (node (lf 105563922088092) (lf 139100906021021) (lf 52233044189267) (lf 132507191877809)) (node (lf 101716705222823) (lf 141300197728433) (lf 15772442819) (lf 141304157569216))) (node (node (node (lf 10403094675) (lf 125354526933016) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 981871590655615122) (lf 131956697071716) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825541145) (lf 114912858317001) (lf 69826572574823)) (node (lf 1017906985415508131) (lf 69823350956087) (lf 999920078253867210) (lf 2023651)) (node (lf 1400875) (lf 14161584323) (lf 128108474179749) (lf 3162383))) (node (node (node (lf 1677910035) (lf 138549740404776) (lf 1677910035) (lf 1677910035)) (lf 1080969475564880040) (lf 129207314800843) (lf 1071986469458690250)) (node (lf 10805813397) (lf 34638710399003) (lf 1728659) (lf 140203907735787)) (node (lf 1026915284316102818) (lf 106115691372719) (lf 1135028616763637916) (lf 140754468831452)) (node (lf 1053944579064430763) (lf 15369543875) (lf 131407277777063) (lf 3162411)))) (node (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 126457663258823) (lf 62129454243881)) (node (node (lf 119307280507029) (lf 139650460008506) (lf 119307280507029) (lf 119307280507029)) (lf 34638307581975) (lf 14832738501) (lf 110016382146554406048989228)) (node (lf 12819095707) (lf 68723570860061) (lf 51682952757318) (lf 1974385)) (node (lf 1035923583082487970) (lf 292768064666533936) (lf 6778806307) (lf 1153061708850118878))) (node (node (node (lf 385055) (lf 3285391) (lf 385055) (lf 385055)) (lf 12819243183) (lf 119310502125705) (lf 132506789404873)) (node (node (lf 10404224882845128286226) (lf 1785946) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1107986675685179542) (lf 16040730831) (lf 139104127590573)) (node (lf 2617548835) (lf 139101174472877) (lf 51133398278171) (lf 141303419314353)) (node (lf 101716705222821) (lf 9445602264933595480224) (lf 486445941139456068) (lf 3219847))) (node (node (node (lf 945840594210685075) (lf 138548666662936) (lf 945840594210685075) (lf 945840594210685075)) (lf 97318524526761) (lf 58829979623499) (lf 495455339820105770)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 12416639129) (lf 114912791199944) (lf 69826572574767)) (node (lf 1315075283132653602) (lf 34638576148511) (lf 999919527894007962) (lf 17114783975)) (node (lf 10994736874783114616866) (lf 15235342531) (lf 1044961022799544484) (lf 3293455))) (node (node (node (lf 3691175955) (lf 109963377180726) (lf 3691175955) (lf 3691175955)) (lf 3691405331) (lf 1679437) (lf 1071985919098699946)) (node (lf 14832345237) (lf 279256166205636634) (lf 14832787653) (lf 132507192058063)) (node (lf 56628540153895) (lf 140200686117023) (lf 6376087583) (lf 2089087)) (node (lf 3020251173) (lf 15369609413) (lf 135805726941383) (lf 3211569)))) (node (node (node (node (lf 145140367032329) (lf 3211601) (lf 145140367032329) (lf 145140367032329)) (lf 3288719403) (lf 40136939708425) (lf 7584161893)) (node (node (lf 119309428007063) (lf 126456722931776) (lf 119309428007063) (lf 119309428007063)) (lf 279253966913847318) (lf 1695823) (lf 132507057873069)) (node (lf 14966841503) (lf 12953559227) (lf 51682550005782) (lf 508967238012370992)) (node (lf 1384489) (lf 106115691421881) (lf 7181459523) (lf 1148553160883421374))) (node (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 128107668906181) (lf 132506789388457)) (node (node (lf 102814874558611) (lf 1867876) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558553) (lf 14966972615) (lf 9298240007368015970476)) (node (lf 3422871587) (lf 9298023808194401632412) (lf 414381199000682522) (lf 8892402629997261095088)) (node (lf 128105521225897) (lf 4765294659) (lf 486445941139210276) (lf 3227913))) (node (node (node (lf 10537312403) (lf 105564391079976) (lf 10537312403) (lf 10537312403)) (lf 132504104607919) (lf 113813212455107) (lf 131407546245323)) (node (node (lf 6241394717) (lf 138554169589866) (lf 6241394717) (lf 6241394717)) (lf 12953526441) (lf 1728595) (lf 69826438324303)) (node (lf 125905424130211) (lf 69823216672815) (lf 1567303803656044572) (lf 68726792364093)) (node (lf 129204227498147) (lf 1613893) (lf 56631493189671) (lf 3277089))) (node (node (node (lf 100615985504407) (lf 128655075131446) (lf 100615985504407) (lf 100615985504407)) (lf 12685090981) (lf 5436448837) (lf 68726792478821)) (node (lf 2214846487) (lf 105016045559979) (lf 14832836757) (lf 140203773485287)) (node (lf 10847144907794660253730) (lf 140200551866543) (lf 8523603999) (lf 8523595838)) (node (lf 4094042157) (lf 56629748359235) (lf 9076870068535266394278) (lf 3309881)))) (node (node (node (node (lf 13423149193) (lf 3342685) (lf 13423149193) (lf 13423149193)) (lf 3154468903) (lf 3837319128084159971336) (lf 57731139051561)) (node (node (lf 119309428007061) (lf 139650862661696) (lf 119309428007061) (lf 119309428007061)) (lf 101717107859607) (lf 6375989323) (lf 139104127639757)) (node (lf 1297071879269629980) (lf 12685107373) (lf 5973286937) (lf 141303419363561)) (node (lf 3837174995301750308872) (lf 141300197744825) (lf 15369789603) (lf 141304224686273))) (node (node (node (lf 1812127763) (lf 102264782405656) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 128107668906121) (lf 1080992019110461608)) (node (node (lf 120407194820755) (lf 2064508) (lf 120407194820755) (lf 120407194820755)) (lf 3825655833) (lf 1712209) (lf 62129856929895)) (node (lf 15235063971) (lf 35738356244511) (lf 122610379350171) (lf 811091)) (node (lf 8560081976655523119240) (lf 5033746499) (lf 130307497681093) (lf 3244301))) (node (node (node (lf 10537345173) (lf 125355600674856) (lf 10537345173) (lf 10537345173)) (lf 132504104607913) (lf 129206375243971) (lf 130307900137643)) (node (node (lf 10805813403) (lf 139654889193596) (lf 10805813403) (lf 10805813403)) (lf 864792845495894168) (lf 6107586627) (lf 110620845065368920025317422)) (node (lf 11611218085) (lf 106115691405495) (lf 139103053766861) (lf 68726725247036)) (node (lf 129205167055019) (lf 112713432342723) (lf 495453140528185382) (lf 3326245))) (node (node (node (lf 100066162573463) (lf 105565599039546) (lf 100066162573463) (lf 100066162573463)) (lf 12617973924) (lf 7315628109) (lf 68726792478765)) (node (lf 4228112407) (lf 104466222637226) (lf 120960776290452) (lf 140203773485231)) (node (lf 100617059377319) (lf 7084410014100092207262) (lf 139652943790286) (lf 141304358953151)) (node (lf 7315365933) (lf 6912860231) (lf 9076870067985174806694) (lf 3309887))))))
set_option maxRecDepth 524288 in
private def p2437859 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf5c2d94ad5820a037c0924ad195a21762569c3090eb52b4639f8512959f0fac2e54acd82d2019415449b3860e0bfc07189108d671a9c4d946b18d6200ac3594a4d809a2932406c83710192b2e2d885b70b1a0f72564c5890d8e176a563c18305552b16135835105dd2b0e47e877515830d044364abf83120ac255ec029004e1ad21c1c5470426038c496802c87030e0c01a8380933f1d4c4cf4abb87f6145255cc06d0a292ade1ac8ab58aee1dda559c40b095612e439b4ab186e624d2557c23703c92ab62b2856300592aae24c850e9553045c1c24aa78c0a1772552c36900ee0ab2551c88906162262550c48d099d2a7e135833b05212a7637a8a9b86ee1e4254cc2550dea1cea54bc5890b1623323e3c8370f8d2a561e2846c952703b44c94a918f2e1e3c547c3650f4d20ae41b882a951b091c38c4a8b8dee1e3a544c5910da22912543c05b05012a160b185d095070ce41d746658cca0c1a540c6bd0cd129fe19c877494e31e643768a70833700440cd4a7d8b7a1d3253dc59902c618b42e74a7986821dd2528ca510ba10a3e14785de94ef0a4c49282908f971f2c0194a7587f6144a539c6290b9529c63a7878e94df13642884a6d8da21dca535c3510eed29a63388a678aa21d62532c281050a058c16f4a638d0216ba530c5510eb9297e0a485b094bb1e1c3334a5b80c202a252cc6810eb1295e35f8a558b22176249ec5a91279294e02d828494a3058c3214a4f80c20b7a526ca3f0e99292e4e48738949319c42d74a478d8e1dca522c16f0bb5290e2d086669483027c04b804e947f001c00485aa947b16643a64a3b80ca144251cc06d0a2128de1238714946b1b043b94a338ab6151a518c58b0ce616c2517c1890bfd28b63cc876894571e643b34a298b561d32513c6d10bb12896135829294471b442ed4a218aa2140a50fc061050928761ed85ae9437136c3d44a1580da285250cc2730e89285e33b875a942b0cec1494a13861209fa508c58b0ce6185c2d74417882e021a3d6c8390f591f263e48032941f1954327847508a5283636889c694170fec2ee4a0989ee0a12503c1490ce2252a3ddc7bb00491eae184875c8f531eac3d44a0587f6143a501c6770eb12806338875893ff19d43ac46df80661b7c3e788251061203e41b880e93fb04ec14f828293f7138c2a4496d8f3e27e44b086a912d927e63b5876913ef15944c949f585a227ce0c181c292c30cc44b049f1891a12242e549ef830e17ea4f6c6f1030e17da4f5c2d105552796378873a865f0cbc35686af13c927a62cc85ce93cf0cbc35586a913cb244c01683310ed50cbe3b38769065e244a4f1c0110115187e4f188a50c3e21824f1c6070c1221624f0c10702260eba489c5611225277e25a84a90e75277637984cb0e75276e1b5879293b30cb414049d7880e17d24eac62f0bed274e0b1828293a31af43ba49cf82be0a0a4e6c06113970e6c14049c98d7a1dca4e3c3470ee927160b482ae93870d1c3bb47fd848e067a3e6c03306b61f3441787fc9383058c31b85cc8ff320e43fc49bf86821dda4dec5910c1624124ddc4e30e9926e62cd874c936f058c31b859b0d2217324cac49b1329260616b898092cf0b5c4b34821906e20824dac31704fd1f4616b825f07511ece01987b30fa126ce352802c93631b6c3b949af865a09fa4d6c5d1135719c43ad49a987da172a4c9c6a91325269e3a8836b12d126962c485d8934716242ee49a186be0ab24cfc1830bed26761ba830093371c043c749998dba1dd24cbc2390075265624e877293271aac016499184d60a423e9c8370fa5263e2b48776931b045c1c3498b8eee129c3ba47d590721f524c4c32d0ed5261e28784a50ee526163668772930715b43bb498184be0ec24bfc323060125f613e85d092f716442ed497987de00b24bbc30b0eb925d61f284fc92e71abc01649718ad21dca4b7c6ed0f2125b62b1876692d70d9447f496985960ab24b3c25f07652596234854e92c70b341544961865e00b24afc2cd055d2576363877492b7058c13f49598b1216ca3f1c8350fc5255e1ff850f094e17624aac3f30a1d254e2c8874492a31b443ba494f89b215ac1ff850e929b1e6c1968768929716242d8494980b613fa4a3c3ef09f22516142894386562506194802c925b1214496493f8b9e173424886a7005924d625c8934927b0784337493b8b1619cc32749398dca19ba49bc58b0cee193249ac23d007524ce2c586549263121c103802c925f1afc45c492d890e1d9a495c59f0e9924a637987990f1d249e33985ae924b01c403788f892471afc389492181660c0248fc301022e152248ec0c30a91246e0368292923305bc14849178e9e16843a649158e8e199a489c55f00592446334866f0426243e243802c8f931f243dec0250f5f1ebc3de490d8d7e176a3d4c7a90009242e2d384690cd9242600280250f5220dc3dd49078c2e16c2482c3fb0bb1240e350869f00592406233857b0a8d23fe18b830091fb0d443ba4403880623ee23183d491f305c40b988f7800a00cc3d688390f9123d63e4803291e709ac3a248f187920f1433348ef80c21402475c1630b9d239647288eb02c623b643682c310a523ae47282bd0572058c42b48e98a3213f41f688e78a362282472c2b304fd238e47188c30c16231a471c6050c2e233a470c0e10059) (ReplayFast.packedGroup 6 0x1a0438987c7102a16bc25184770985315e3de8c4e98ab1b1c30185890d021c4c20a85ae959308945644c538b4631462d2800c989f128c08188f4989b0a4c112829487eb136c1fa8512989713fc28080f112f125065c0894098930064223490d8b222432623c5c50b8e12522b8c5711361192e32582f2988b1b942fb4c4387ae13f2539c3ef14e531062b88772987f09741d74c3d8a3e108261dc25d0e7130e630b885e986f1a043894c358aa615545ca4c3384820e3a618c42707860fc2617c3cb0962102a616c35318571b3c3ba49738d5a25ca08fc0f7023d30a65e88744944f164451340158f6a0052613c4c3004a2062612c3fb1847176439f850e98430c3460fc6890eb530762ca816b0bb5306e27e8c19878a305e24183f0900b20143de8c15829a2b2a609c3fb0835165e2cb8004980b0fd46024c118b32190a607c58911a5303610d819c9817138c2ad84fe97bf163440383dc827304e45ef4c0989c62e32603c3ed0a01301626d850e9807090c344871487830f042004c01895613425facbf50a8d2ffe1f6863517fb1a442e54bfb840a19a25fcc4eb0e992fde3e281ce97eb04442a64bf3831617fa5f8c35117df05bc4c84bed8d321db25f5c30d0eb607cc1764be98d1a20025cdc26b17352f9e02c80f297cb12042674be387da27a2058c0eb015100fe07e803f0161022607f80f901112f862c486090b6520762ab87b110392f7e32581ce97bb11842674bdb87da174a5ecc3ed09f9261e2ba898697af15d44d843318ab61d9c3b584e306620e0a5eac76b0ed21abc4894bd3894a143a5e8c58f0b1a1eb25e7c6d111752f3645e86c111752f2e2cd85cc979305040f14bc7913e0cec43e421d843a089c0cc43bd877a1d125e2c6c7112d2f0e2d481d70cd12f0608583ae977f00440ce4bbd8c9e11d432a4bb78b361a742e84421802210824b0c5990c52173233cc58b0cf2193a198c33112c224b4248854d176e140a1c1c76b0ece0e0c2a44bbb92061da25dcc4b315292ede0238b56976b165447b4bb38dca17d25d8c8b90d8e22f25d7c6c711f92eb6270800497570d543bb4ba98c4e228a5d3c4df0e892e960b6816b11ed2e8e53688b8974327c42674b9f848e0e3a5cec80d100524661a8891897370d441494b998972102a5cbc4e507ce0f525cac35506a61f225c9c4d90e892e462c587448a7300fc29c4b8f971e15942b1890312c21da25c7c7670ed60cc44814b8d918215b44574b8b83a619aa5c4c1e113652e1e4448899170b0cec1774b83886210dc39b4b8180c60cac1404b7f96fe214c163883c96ff0afc15e883a96fb21dc33b887296f70b1c008819e96f3232c30e886896ef042c0924b758d6600b45b9c3ef0ba12dc60c385fe96df0784580866896db2c043334b6b807212cc337881103c52da631785f496cf12dc25983d496cb045403f4b63895a134a5a7c4b70821288e2c88a2295832b045a74b6186820d444364ac18eee29ac5604b5596aa2d7e46c867711952d765358879146a21da5adc8d911ba234c5acc6bf0c992d5e08880c496ab23645a688ca96a72a5c5a8c6770b5d2d3e43f89c310d52d362c585ae967b2cf446a8677118d2d2e25d870d006a16122c1c5a90e9915fe2c180370afd2d2638f87290ccd2d1e27285a70e992d1608a807a9687228428f884488870fa42214b418b4617d2497c92f11752cfe3a6813f04fd2cf633a868111892cee119803a967314744224b37966a159c27e4b358a0203bc27e4b3389ce1d3241cc55910712cc6131820d165f08043344b2d878a0f9455d4837800e20da595c5f70bfe10b43224b238b1205bc55fc7450bba142e28582949577199c40886ba907314f42ae8811005920de02d883585060a041078166905f138c23484610a7a0fc427e48258b36138c1f3881b88d20f52408c667040e19ba15ac26b06760ad448c4801829a252a3fac753157d1fce1158b22804b200401247df90021f7a019c82500651ee641287b88f6320bc3d84005906a00123edc8350fb51ede41a87b684eb20e413a47e99072206a3f3c83910211f3e41c87e88f8b20dc3f342758fe609d23e0c7f504e900ce3e78032804b1f1401247bf8f7e00923d8c7c1004900163d8800493cf146c55d479f8f3e279a553c589154d2c162cd8b04937b1afc4de4ac98c062b224b7c74f12dd2b1e3a98ac6954b0b4c5524b298ea628f24f6c5a513d927be2d289ee9273168449c4a9589062a52593c51d14712c963a0826d029e16c2591c20104c92c863608774963f119c2a34b1d88ce19b2579c3fb15e52c6e2338666963312ec256873a962f1cd4257873c962b119c2d086f90ccd2c4e23384bc95b30b5c56c4b1186ae1dd2587c01901512c361f985fa961715b43b94b098cbe1532583c74f0f212c1634d86670906172a581c11106012c0634a869700592bfe338871495fb076417f47c78f8e00ca57dc45b0ccd2be610381e495a30fec5684a5587f6295257bc229044e0a4257ac13d05fd1f0e01288250f852bce2b68af189b2143a577c6750eb52bb61eb841a8f5b1eb40024809904a20223f7c2490f5f00943d787ee900f20d44034aeb843608641484ae983be0bfa402c83910092b9e24e871895cb050417f4ae38b36167c0f282fe95c3080c17f4adf8dee1e5a56ec1710b2a176a56dc1e105fd2b660b189b495af)) (q (ReplayFast.packedGroup 6 0x10426f0c88b0d0222126efc04901893776254848109a1376e0bf82aa9a6b0dec37f879099f7044c49a4ca5847600ea591c60916452d4e15b8ca48e0f191c5a945fd8c0633ea2fcc5fd0bf11c1638280390e0d34be3098a44965b0f245964ce98b1634d2539c6a514e52006304880096d712ec5b54b7b8c4e2dea5f4c60917d12dc62d28b7098b716a469743b98dee33a20f9c3b918b504e60f98138972f16745cb4bc984662f226a2c5bf1a8933e609e8cf89bb3111c255844a93af275c01d4cbb809232ea6ebc59307fa17626eac26b12a5374e1a889909ba31e943b34dcf89c6245a6e6c75106ea0aaa6e5c52309fd37260308dc785b60a0a6e2c2d704fd370e3a7874c833307ec0fb81989b8304f40b34dbf86461db26dec52109fd36ee03085029b7307843344db786123442587c17b0555092e16d852100c22c3a10dc391072a086c1254db58dce1e741b287909b6719dc5334db18c0a252a6d7c36b1ae936b61e5840a9b1f163c6c7483390661b8a6d5c36b1b530b2c1554da786d627aa518c617146127563a786ed13a9369636e8775044a366a62ac30d18a9368e16c8d10901320243f84da189f20a126cfc1f7049536761a587769b3716242ed4d998cee162c50b8d978b620c240a4827e9b2b04ec0b346858d0a1eea6c9c7a30e71364634987669b1f04bc2d84d8d81ae0e426c5c5290c9936262aa85530f792cb61f38b2c9b0f1c343344d858ce22b4a6c1c7771b0303fc2884d7f8aee23d26bec2b9052d34261208d089af719c454241b38b9617440d9864296231b3c5884d79859a0dd41564c1f8622307a6bbc6890eb607dc38a4d7585a22b1a5e9c4a717a52476275891c9ae705741424999869226623fec6250583004416087fc9ae304dc3a24d6f86161d6a6b6c49b094e1c4a6b5c4690a8d35a612383949acf1b044e34d658c5a31926b1c3cf082107e60fc838e9ac30ac40d682ac9abf10442224d5d8f3626226adc11b0721356616c85229aaf030c1824d558aa61d626a9c6770b6135463a382d10559353e02a85229a9b01842914d4b818615326a4c195037d351e1e483f09a8b0f246824c298b3226ea145c06f051630a22fec7470bf9350e1638011010d35063a9874c9a7f018427f4d3d86be34ec07088fe9a770b2c1404d3984be1cd269bc32305fd33763a78cdc9a6b19cc326450b8e86142a60bc8f1182d34ce435888f15122222698c2af197a0ab2697c1e10cd9349e141827f01da349a696c27f1a570c7c190802c9a53167c141827f0b9a173c07684911a4f084c0164d258c02166c62c85cc90671ecc4194d238f2e1d1c3344c2b843630aa690c7590eba1a1c18787ba9a3f0c0418380f1040a00b268ec59f0ba1346e27584e900192eb624980f10059137e26f8bac84e309c43a24d1992060cd43b54d178a0617241424a1d8d16287268ac79b0e060db43c84d138b3a167c0064d1180c20a02687c02510521a3a641c4e3190627ea686c04b1689342e3a482ab055e044c03d4c73889631cc2234d09848a1f22683c7510b05341624883f09a07018c27f4d018a42028a67fc48308d50996105826499fb038c0624cfb8d02252a67cc20303c533de1438061024933d6355876899e7039c1d74cf181d60492677c5a10ea617fa676c063050933a62d0874f0bfd339e2d086e50bf133962c48ce519c6339c6744ceb8a26128c2884ce3929620046714ce9974a23d40cc81f90f79339e0b6821d0bb533960a68ce382962422670c2d10551337e2d086fb1915337637b879099b70c443ad4cd98ada28d24cfc631133d335e03282b099ab0c4c669c5550eb933462b987769957063c11d8caa999f0eb41d4872f0f411ed626c87b487b30f642c685b2938b01944e247b58ada1442009c7b5002533361ba879093b71d444ed4ccb8dd2199a664c547198f12ec3334cc58dfa15ec3cb40fb81f203ec3bb4cc3845e0992660c7970e3e1e4a65fc3750f2d32f611c818e9977043403d4cb982d20ac265bc79d06d61e4265ac2cd050532ce1128219071d32c61918284995f0ddc17f4cad8c6217da655c2330cd132a61a389d08aeb08f41c3450f83be0ddc18343f98aea0fe42874ca7820e0202652c3471235328e0c685fe8a1b14342ef44c38dae1f1a1acc995098504061ac829302021dda650c47d0eb1327e2ad8c9d89c6140a1cbc283072e0a1264dc4a119330ee42294b2789b22c9a64bc16f192b01b4135829499271ec43fd8314992315f42a34c8f862e0bfa3bcc6cd0aea1de2646c24115ee1c524c2c57513090d5e1ab8af70ee9322e0ef866895032a043ba4c8984be0712479c4d911e5321e05480a5020e049a600c4471802112a642c10f0a9d320e259854c9903042c0934c7f8d3a1a6c0164c7d82de164c14a806f000931ee01480270d7131e6184828498ef0fec63ac6150bb931ce1e684ab082131c61fe83ff11ed31be1998335005931b61928327155a00b4248876698d70f0c2084c6986020814183421f843e04d40e64c6786020c1411a8af898cb058c2e64c438b0e1d2c40bcc430b5d20162618805102d318e189811d072931863ad875906260c4423c8c2698bf0b3c59c4c5d86ea0bfa62dc47107b931660b1869d0d3609fc14180ed00592ece2d08bb298ab1a343ad4ac98b12180c36385d90d8e1dcc2518c550eea2b2408186030b12) (ReplayFast.packedGroup 6 0xe7c1ce87389e6b2a3c64182f91e52138c00586010a8e116423383f10c5e0f5c3b683391e623cce45d895111713cc65aa88de9e5f3cac3ba4f2d952e1dd42d98f2b918a1b444614f29990602ec271800b1e4e11641f884370c760dd4016836509fe293c0ac8d2c9e4f15ec7864f258b66232a791c2611b253c863a68147054e1d52780c5df07f6229a732c06d10892a5e54b88c50b22230a547ca8f006e3c842cf85c71906138c1f683ef05fa0be405d874d028e00b42f48e651e02085412c86429e43138c64182fd05f23c84005845907e202ec016843708ce1db41eb86011e3a18fc0a982150352051c7858b3d188622da790cc8305f21db42718a8f07ae316c2a38f0b0ad20ce43008f1f8eee2d5278ec5a502b21d342f481469e371db43b3831d0f49398673088bc9e33236c46b8a3111913c5e3aa874c9e2b162c2d94e61916e284445d4a8f8af62a3c78a84591cc13c562a582f90ed93c4e31e874f0b4a26ea547ca8f0b3e171c64184e307da0fbc17e82f90176370c3218147005a06a410a4f1191b622ac46889bd11ad3c3e44d8891112e26f444c4a8f951e0be46414a8f8af62a3c4cd863f0c7a15ec64184e307d20bf405d8547005a12d40a9878f042a1d1c0d4814693371d3c4cd4f0d89c6151a785c8db11ae28444644f09864e00b2783c47910393c16016846116d937ee6958dfa9e07044c08683069e0308e41c34eff821a01240404efd8c0a366a724c169031205ec4698e491b353bee31a89a89ad713a46b54ef9869a0d3c47a4ef782c60b5c1434ef58d7e164430585d89de705b4778c6d50bb53bbe12f8631038533d61998cf49ddb138c6418a950a993bae2ad84e317aa1d9c34c897301c603b4641854d152a140a774c7390e6608ac100863704c13a6601689431d313b9e31b8e2e9dcb057c143435d8ffe0d72771c5ff0bf216643224ee18d0235ba5cfc2c3173d3b7e07180c89dbb08e40c64e818f323a0276dc5990c56383276cc111060e2c0c10281e49daf217431188bc9dab0dec71a4ed385a60aa2768c37b1d9f0df401d408f8a06023c27e4e6d9cda0bb2766c37d00f20ac2722c7011c8932b63768cac9d970b4474b4ec986be0c026baccfb1ae93b1e11787389d8b147c0288d429d870da41b3803a9d831bec37c803a9d7f1cec399820d04c13af63ed87be9d771bb43ce87949d730b345634eb7859a3a5a75ac32b02493ace31188609d371bd474d4ddb859a376a0cdc2c70335275e2fb818b13ad3ac610482629d5f12ac2054ead82ba0a0a755c70300753aa63d3878e9d4f059469385d09d4b1bac12a87369d4708b41314ea18cd6199c0a281e289871b642614e9f86de1e4274eca9d0f223a6e379803a9d3301741404e9783061d4c1574e958e5e1ca410a4e9389c63a464fd8547017611840164e8f8e9619bc746c81117913a2e275800c9d130c9457e4e87859a349a742ce8510820ae441e4e85858a0afc4364e8390960b1444c4d0b9a1605ec0064e8193f239dc73fc7690ece158c6374e7d840a079a73dc75306f638024c4c32d04fe1da44c4821109261ad20abc1570b9d39e60aa827e9cef1aa46374b998bee2e642fd4d8982ba174261acc2d1b1230d473ac6cd188130d61aa8c21186a1f1c6904d89985a30843bb898b0ae61f1c47a8d891a4139ce2e88e7189e60a125fbc33b17ed39be1858aee83bb077401d4e6d838e051a735c15906660a12734c5ff0bee18ac2054e678e061e42732c18902f6190a5b9ce6506660cd45b94e65850a33b427889730ed9398e182810f018d0c6e18d8319005939863b68e5f864e0c940164b738e9600b44b98b729cbb09fc52782849cb71d243a587010f2e12dc2ff41ff8eea262c36f41f983fe07e272cc0c7005a043c1928e5783aa0bfa72ac7910f2608dc729c4bb007539463748e4f8dd600ea726c0551b79392e724885f0c26230a724c6050c3a2182723c62f0dde391620385f89c87162430285ae9c831a4c3354e3f8aba15640164e3d89ca139c1418e3b82aa003253ac51b14e938e6167894180c225026a9c58b1aa538de10882849c6b1e4465282b09c672ab435b4e318e96124424985029c5f058c63285cf0922349a716c8dd068e226a715cc750e820a52714c87102de22e25fbc2b917ed250668882831282389e10780f1066d38961098211050d388e02e82d90501388619d8bf69c3f240c3344e1d89d200b4489845d0a8d33ee3a982af0bf633ec2fb4e1b81ca377a581c117160538662ac854c9c2f19b4333823703c538463338e110cd538563a387890ccd29de19d82b914ed384e3738b6d0cd61e44708c5a9046a078a707c55f0ac231bc5dd4d199a321d9a706c3ed17b2172c2e78b350926382e108802c98eb05bc63a4e0989620f2c2354e07801611940f24e058816380e004807a9c031c0c3cb4ddf821a377a6ffc149042937f631485f6931f0ce44c74dfb81760c126fcc16f02e2053a1edc4c107b6106a6fbc7bb0f7e1f1c3ed8b25191937d610f87c50f752fde185826b12ee35bc610899105de0bb423f80d30cea1eec659813517ed37ce379878e9be3044c02741b5836a006a5f2c4a917c937be10082609bdb05fc4f54deb831617da298c7770ee614c411484a10dbd2d462c58b508c0f0fec30389a49bd312142364de782260dfa6f2c54f0a8e03940624de38796))) (q (q (ReplayFast.packedGroup 6 0x3f741bf8de70212028c16f8fdf906e00327eec63b0c5e0ce43008f590b0e16a4006883705663f745f7c88d10f623445f788669fbb1d741848285029216cc7edc88512ee22527e2c48f1f893db64a18280951f3d7c3ac8f0a924f18041eb8339124e0a9c2ad8a8f1ed93f661c287a31d8f08f47634f6d9eda0a9c24784e3124e13ec7ed89431a763f627edcfc707093f667e383889f8b138c60c8fc507e13f5e4e88fd18e723dce104820b05093db615384e300722a547e282a700723df42478c31124e38fc2ad855107ae0fc411a823d0c023dcc1c08f6d152e18bc7304f6d8c023cc419c8c170c5e30ec797839b1eda3a527b9c22f047208f419c83670f461ce460b8f730ea63f42771c0390711249e153855b0aa20f5c3008927022e1e343c5857b1f12265c7be8fd10af61e343c28117007608bc7714fd18b0e17fc54b492789c60a9c4938009078a3f0a493c4e31f8e0a9c71f855b091e0f5c1f88433124e3f242a886011fa23f4c60b8fd58b0e370c54b4fd38f3a1bcc61d4fd18aa20dfc3a88f971fa23aa438084b5147e3f0a7e8c62f0de616ac3c78145027e1cbc7e7c2151f9b0c247e5c75d117d3f2601d8fc7806e043c54a854e924f0a9c2198e3f0ab6157427183d7007200d411e8235045e0db454a854f018a249c3c78a4d0c5e1e9a493c6010efe1d3c39c8a970c7e057c10a83091ebe1d6c4934fc580123f0e5b5854e9f773d7c3ac4ee38e72305e7af8759124d2dae072810f01890a9e1538ee316d6305c2dd8f5907ce3dc47dd8fc19f5a00327dec5e50e193ede6958284982f3dc45b58fb7182e3eb477182a71f7a3dc460c8e5319053efe2bd803a982f2dac77182a7047a08d460b8c830186118469583049f7724740064fb7854e3b8c5b5891d1ad60032641c6670cd61d2c17e854c982f08f4478800c96d73dc47718c170b763d6415383e719062dac01d40fd81fa1f22641cf59001a2c7e2758b1f0075305e7db8ee31ee2138c7dc8fbb001200ec64184bb1eee3d3c60b4fbb854e3b8c7b884e31f763ef61f0800c9f7730642a680c50052009c6a38e169f67240401d4c17982e3ecc1f84fb989c6151c2a48c191eee3d3a7dbc2a71dc608f47a688f1182e003421b84e312913ed643982bf108d3ece0158e109e9b08f45c58e109dc70a9c7718f4d07ce3bb47d8c0c300193ebe48e8f8d0a8d3eb601d84b31a9713ac6a54fab91b222b446e89bd11a53ea64a18a529f4f235c4688f2911553e9646b887b11a22a244334f938b2231da04ac095037534ce4438d3310a93d367c98f4d1dc63e8e2e383ef1dda3ddc4a24fa18b761d327cfc8bd117222ec4388f7b10b93e4e7a68f93070a00e454a82a71a360e0477185c71f3e0a742a68f7705053e7e1538ee30b76346c3a64f9d911219d44454f9b91b219d446e4f939dc616ec2718f931f331e2c3a64f939f263e5e3a8874c9e9b00dc54a8f4c9f2715242a3810f152a3e3e01c837e9ea315a47c74ee389c63b8c1538eed01863e342a382f90eda3dc419c83d71f263d4263bc16f18ed3e563d187390c793e4e1bb8f7900753e461ba856906723e3e1eb898e9f1b0f140064ee39ee2138c771876d1dda1d9c7bb839b181610dc60c85470f0a0e147c5c0390b093da616588349dc73b8c19c83d71ea23da27c4c4271f0f0f0c2054f8591ae1b444684d939efa364a771c4e3054e3bb40878f690af61e343c2878b132e3df401d810f1eee08bc1b687391dc60f0c1f083c90bfe18f2771c00d166613fc52685e1086e148c77183f11f073d9c7bf4f8191122214508888a9eff0b6c1404f7d886612242674f699dda043c7bb84e30a8e120c1e28f689ef705bc4864f518ad23d427bcc57b1a36151a7bbc0471ea9249e46488d7124e236a59ecb3d0eb53dce7ad8f309edb05242d94f6b89121ce27b3c02900560cda153c2a71ee200ec7b58f671eda3dca7b3c59f0b8e3d9a7bac15904293dce7b58eed05f21db427182a7152a151c2b48f7100760ddc19c83d71ea13dae1538f7100763dac2e38997007608d42cf81469ee3045c08789fa9edf091c44a4f5f967a3d7c4644f6b9ed63db62d48f589ed700d4271800b000e3bb40628f5500523da67a783f09ecf08e47b2c1db028d3d8e1bb8f6186f200ea7afc8d70ce6236a7aec8cb11b2284446e4f5b97621dd27acc23d046a19a27a6c117021e152a153c2a71e9a10dc01b84e3000e320c7aa84fe9eaf3cfc031815900593d5607080c49e9b00dc15380391e9a0e2427180071eaa167c2e38d411eb212cc25d86671ead3d662718b1f09c600dc01c83890b3e35040038f579906031401381e71e413d5601b82a70016001c1f88029018a320a7a9c8d3141622b27a8c601131d3d3627182a7007200dc003857b1202151c6418459018a009c07080e301be079c7a68f4f886e13fa7a6c4e300160fc42cf85c71e9a370c321874d028e1d443bf81ad03520ecc1bf4f4d8b3e18dc3148f4b8e9a051c3a881929e9331bc3b64f4791b6235c433887b11a23d1635f8f438b2234ba7a0ce2910b93aa63a8836b1d513cfe4a18f3d859609fa79dc0c501c23ce60718284951f15a44c7c7771e610a9e01c8a8f1906138c17e898f0b3e171c31b8629028e1d3415381929e6b231446188a31e530fec513498f99060be43b68f350966316c30083d7151e3ca44c78f309e6f) (ReplayFast.packedGroup 6 0xaa2796c7530e9a178c15849c9a002263a054c9c9047d029605285691f220a9c1eb86011e5a10dc317863b015215a41eb83e91fae3fec7ff8e391a7d3ffe41b800d168a0aa409d828309f6018c5ab8eec9ff7263c3b98f2b05963ffc7df4fd787ae3cc2796c56907ae180460c83f11e6200a470c8b571bbe3cb43188ffa9e5b18047eb86410ea63cb415840a981523cc2800c7731f7e3fdc7ffc6d10e0e2342054cfff01521dda7fdc7731e563e1438388ba9faf3cc4653c98f01521426446835110f502a67fc83511ff502967c88fd71fea18bc31d8ff5087610dc1eb860120023f7c27d8f310a120b640548837194e0292284ca970a1140067fa83e912860b2c7ef84fb050114265bf8d331f4a3fe41358a6b173614243a24fff911a234446b887b1ffb1b4447e4ffb9ff622127fccff910e53fee5a888889ff321dc5be8b4c9fef22141a088949faf3fd42198f910f460f5c3008f311fbe15447eb4ff598320fc424785469faf13ec71f8fd71d8e3fbe446834111393f763688a789f7f22241a088989f23138c7c84d0d859e34327c8cf910ab628aa7c8cfbf086e10cc7ee863b054e3e443ce8fef1fe21bd47f9c2570e713fc62bd857d00753fbe3ce879507d21bcc3918a950a9e3fb64a18da315aa0eba7c8cf911fde15f45f78fed1dda3ddc27f4fef97de3f7c7f6c5511d8d2fbe446886710f6227415e833b17dd3f7e2a38fb9006e2a527eec2a71f221d44660857d0af63e5c7e7c5ab028a00ec0a186f50f221cbc11f4fbf854e3e4460c83f10c8200a4244848f1c323c9c6488547018a00ec51f86f504aa1ce43be8b329f2318bc3a786ed18320fc43c88797005200ac70c872f0afa15ec0628007007607a411f8f2d8bc62cca763cfdb0eba280c5514e539ca61b1c36088cc9ca7233c36888d4854f3f3c1f382a6884308d411782148713226433a889a854f0e247e78e53054e15441eb84210ab62a3a729c3c9078a13a43368f5911e20bf42a781171ca537fe1bb8fbe88433f3c1e483c507120a9c71f8fdf1f9e0f841538e3f07920f0c1e284e907123f1c7ee84211bfe0d7c78b4dff854e38fc7e783e10842190412d83d707120f141e1855b09d23f1c7ee83390c023b1c7c88f310a9e3cb417e82f91bfd1086153855b07ae0e247e783c5078638fc1f084e91f8e3f741e483390c0218c46a08ec706c20c6412e803b0dde239c7a8854f097a0bf425f82150292368c2108feb9e2a22da210c863114e10844254ec78f463b1c1c34fdd89d20ddc7ee803b0e621cb4256899b0a9e190417e82f91fc7057c10a4fdf83b219b27eec37706f200ec2bd86f30979298e46588dd14c6237a7ecc6370c760fc27e3c1171f8d3b1e01c8f7d1d8d3f3e153848f09f63f3c1c44fd38b523f927e7ce3f1f9334ac7db820302b23ec41824b138af61bf45894fc58dce19a27dec11300753c8643b867510f13bde35f8a368713138c1c44b1d8a7a199c25d870c87132c741c485bb0b8e0a9c27d8f211f79379e3aa8fe8963b2c741c485bb054e379c29e878d0ccd379e1538b1d1f3238fc2ad84fb07120fb427185bb091e3e5c6e18fc50c863bdc3d38fe90f12379a7e2c3890b762c742e386e70cd23f0e10282849f3313a400484691f853b8e3bb88c0963b3e641538389163a045c2e3848f0b0a00e47718f3f07093e661538389163a14ec2dd8f989e9b03bc07882849dc700dc7714b1d963a0a9c27d83890b8e16ec7a68fbd872e0e027a6c4fb09c63c86141829d0e992c761c484e30b763e5c58e8f21054e38fc2ad84fb07120fb427185c7091e15443218f4d1def250c77b4f4d9f8e0dfc11a822f1f9d3c8627183890b76370a58ec2a7071216ec2718f971f8e13ec2e38b1d1efa00e41cb837e9827228460988b8963b38fc2ae84e3163a0db47e98fc8963b138c7e3837f007208f41178a950e72153c3bf8b3301890cbe3cd832e924f08d411787ab04291ba6167828287130a9c4938389022e14f47a686e91ca623c2374c927054e0e2429e8f4d022e38fc58e848f0dd216141c2800d097619ac677ccf91f511ba608b8fbe8713249c153848f18620f5c7e28437087610cc271855d09f6156c71f83e11fba1ba46778e3f09c63ef41c08e3f09c60ce43008389047a08e41178f591786161c2d08f210c7e0b747ec4cef99de3ef601b80351fc216a45e18fbd0e9933be3d083390c0233bc35e823d070a00ec58a84670c7e153c12c82d11bbe029456a83b3041e08140dd866d02d2161c2ed877511a52c760eb803b0b522c72677c3390c022c4c5e18fed132e08bc7ac8f4d001a33bc2c385410c7e013c14d8fd9837605247ad8f248dd338fc2ad84e30c5e18ec37487551fb21bac7f583889fb30e0471f8bc31e6e3f7a790cfef07111ba67f186eb0dd23c841b4803a9e433f647f081d70b5205647904fe397863f847ec8c3b1e6e272a7f0c113021e3f927eec2a7124e3f141f084fb0866123c6188fdd1fc60dbc1b68fe11fdb2c4c01d4fe38ab63f8c7f64fef9e9a003403f8541009d3fb671f855b09c61e9c6f3823d0f120dfc7f5c10f0a9e19847f4cb331fcf160c0064de797861e3c3a38e151eb215046f38fe5809e00327f1c37b06fa3aa47f0c6fd00753f7615389271f8a10cc21d8437091e30c42a883d70dce23c427d855b1c7e2c4c5e18fdd0f3a30ea7eec63b1da2)) (q (ReplayFast.packedGroup 6 0x138c7768f770b8e16ec15381cb0af63df43a6877d0f0e1ce479c8b7504a200ea0e5c3ed0c6e18a42718eed0156171c2dd86010a8e406454a8f6f0ea200e424b879d03263f445ba80c5000e00f40f58e950612072c446889d170a21ea0e5c75b0c961cfc3a184db20662e1c0e5888110aa31dc44341cb85de0bcc1a6834f039623da819c86f10a621ac43a886d05de0fec2ee833f1749192e441887104d62e1c3258744a01f0614158500b9176243445c4cf381da33ca803d0230075401605c800c9fb322f444188931c4221c252eca5d0a8d3f4654a8039004e02e40f381471f193dd61d583af05ba2b527b7ca9513c215ec3ca40a589c6029275ecebd029d3c4e44d833b10f110ce7b7885e814b10cc2ad80a517ea00dc54a84611e91109e2308c6e814b10cc2ad80a5084e3dd431e4b4b808a0032213cb4b0866156c05282a7162a402c3228fb9084e401c2c24d0385be20d25a5c4330ab63f7c0528b4b0c7a10dc7eb4c0f90e621dc508887896972d2c219855b014a1d9c3b6832d0f492d2e219855b1fbe0294153857b152a40246058767086e148c3c0803b07e219147898181005607a416d823f03620a0a219c4e308652c7653184611c9219a40e9900e94c7199c11b866c9293221447e887288673f6405282a707ae18047e8900b0c7a10dc802856908662d2c01b8035022a1c34607800d12921d1c6b08a6292932c744a44c0f87d216a45e18b1d1a0600b25a5c0a51fb23f44805900508662d2c2c2803908ce199c33585a919f2078c102828509f64022531cc0f14c640be81786c710f229ac445502f910e29ac43a4c0f8ee6298e4658c0f14c540760e9902f001910ce0528fd91fa2402c31e8437200a109c2198b1307d215f480e50318dfe2e2a817c179028d40b637f90279c92003280ed02709fe016c031802d00761bfc8015005814a3f647e8900b203a18f41f48437204e4012815c153028d40a6284895ca00b151c23384ff1f72401401a870ca03b3f4480e90278aa213ec71f902582be3f3414250238dfe074c33450218076407e05f800ca03b3f642a485471fa2402c052863d086e0fa415384ff1f7240144708047020a1af43318661001a054c7f487510ef6051c0b481ad03520ec410a8309203a232477e88d0a03b1d6c6f0901d10e6231c5fb8894a03b3bf434088cea01718cc58a85a118320fc47fa86671c321bec088803a9fa33f64052900b09f63f4471f5007a03a2b7a7e8c63f0b423f440068b330bca401a56fc74f15bd402e7ec80a50c8a18fc21b83e90b4213fc7f4805b00c61794805501d8b422c5466e857d0f020ee459d8668a0371c0c0c085fea0331e5c4f08546a02f4034798501582be09fa809cac91135403672987729fb302947e9c3d71cc13f4678e81591f853e0e7ef8eed1f2213fa4f0c4b51529029605289e10ab628ac2718f831fb218ec014802b09063fd42a68bf520253e0e052900113c2156c7bac76d07d231ba792c87f1b270d1c43549e189c627825f8c8fd10e1278605282a707ae18047c18d931eea123c27d8e3f07e23f6412e862f12863f445f8871f075e27841d581051fa60b2c6f34bf19786003441b8fa91ed20acc0a482030cd2161c79288b90b6622142d9887317e2217a7e8c48f128638fc12e8fd9014a0a9c7e8871f075e0eac16c8cf09fa3123c4a18e3f09f62f0c7e885411ed2368c03f8fe49fa32e2c3358cf912893dd66c980a51fa22fd42308c19086e4034391866309fe018c02d8943005a3dd4006500d814a3f445fa8c19086e11848064fd19f0602947e88fd90c7600a401584831fea1534809cb57000e39443358f8b03c53f460529001086e3e0c7dc84ff2012119c2c24e498b5207743344d939f0602946c9848f09f638fc1f88fd9086618bc72480351fa2404c2a086610cc63fa4150800d009e20d403c807305bd0a860ac814705060a840c95013a026003405f854f022a013a809c5a903ae19b27e8c7a31fa139263d18e511fa1364e7c180a51c923f6431d80290056120c7fa854d17ea2d5c0038e510cd6078c01c82551b25404605a80bf201539267c180a5200218bc724901120262fd43308de6a0270294800843707d2403680684fe9c933e0c05290010c5e10dc30083e909fe402480686bd0cc6198402d800d00c600b40ac814702d2224c72488851b36221a724ca791c92232a808c0a5200210dc27f900908ce0fa4727900ca01f00b402cc05900194036031805b2017400c01650098a8e3e442a65001983219043728a429f0702947c186e71c7e13ec804853d200219aa804c0a5054e1b9c71f84fb19821d1c803c6692003080c7e14f83814a1b9c15389011f0610cc800879d0f2a1ce42be8257007540067c1863b086610dc05286e720021d1c333866908c213fc802877d0e7208ac6f750058a922384023900397860032800c0a51f0610dc3a685a91fff13fc7fdc05b00193e0e15380a51ff61b9c60c83f10c82199c2a68c91005200ac3a38f771c2613fc3ce8f830a453fee31785a119ba30645a440a589c60292686c749056234341554f2d855600340c2803a814b02942ad8fdf1e5a10dc2ad8fd79dda302c7c8c1111eed3cb6052855b1fbe15a47c882a718320fc42a680290eda25b40558b571bbe0c240238f2d1582223c43e889f170b09ac5c24f2d9e5a19041668cb5034a) (ReplayFast.packedGroup 6 0x25415381a9091e316e27d8e3f15c334ac5708fb68c9721cc44a83471e5d06a604a84e3035210dc27c8c5b18320fc47fa8d4b00561224325800d09c62fd46df85a50e9a370c29185e50b0a00e471d8f2302aa371a791cf230c8938ee18b8da28c97190471d864b0c81393e7fc875b068e225433b889898b7171c508c3ef1f6d06a604a8dbf09c60a9c1eb84ff1a7e0144031805b0352393c8358a110c6240046288631168618046a08c0f981e219c455887b20c6213a607cff9181e2d4442388a320c6217a607c8a71096418c4314a1189c613fc0318d3f054e02546df81a91c9e016c8358ff516ee15a460c83f11c320f5c00686451d7218042d2815502fa316c6e181471e621e8417d8c0f203a263c1a38e2d112a284444c4e4f80c616ec2e383ef0c5218b45948dc31a5a34ac0168a4f0f420bfc18082011fd906a627184ff00b6003404a84e30c020f5c1538dbf1a7e13fc031805b20ca419c24185470ad2386456a83e9003a19045fa848920d205548308c5b1e4e12ec7988e4f03521f4413f81b71f2906a6300905f0c820c2418b82791f2a06a415487730eb63cac33b8b7d13862262832d0690b76171c1f78b751a564192834d0690c7a41ae1f49066a0d30fbc833cd2b005a419617f81d50019418e0368d42a0c3055401d81db02f2095417f82790375027e142809f04fd417e7d388dea0bb00ec0bc8f64a0b705242db4f659eca00ea82cc6e71e091c363338a630e19415e7fb8f2e9c9f393c03d505583160aaa829cb4b1a61414627190091dda2a54827c0371eed413644c8877119a0ad443140a5911e234c434889f056a21f204ac0950ab60292825c74f1375412645088b914aa22ea052c095014a13ec2e382850aa23f32823d03d1e21411603b803aa07b1d743ac8aa30cea222c4bb889a9e8322244408f29110d0256052809516bb0fbc7a44a81838e2a024f5cba50bb9025604a80a50c0227ac5ae86350c5218dc81e8f9311723d04820504380da2e6a7c9c8d911a621a44568f9310f941064448863123221da81fc89d0586219a7eecfdd112540f604a80a516ba18a44f585c707de3cfc81ac8c11f4722ec58e86d11171379e3b987771f7e1b4481b4b5da06a27ac04a8b5d014937164a18dc496bb3e8c6f34ac196ba2b044444f0d911e237478688de9e8b237446c88d310d23d1443e503b809200327a0cf4114452f1e5e3888e9ea7236446985911ea540e63a48bf4a06f221c1a08896a06b27ac01b8a9509c62fd2816ce53039623f45c3cb871111393e08a8e4e9bcf22f46f38f17911e237c44f8f9b1add393e086854a9bcf22ec3608b1c958328d444549eb958202942dd84e3012a27ac3148de6958302942dd84e319920fbc04a89eb0b8e2b047be8f3f1c9e1e8c58a4b3b83a600ea560c0a50b76138c66483ef012a27ac2e38f7d1e7e18a431a86010f462b0458acee90cd12b062718bf50d7a198c58a89fb0ad2239c5604b15817e00340a38169162a2c764498a7911052c564698b3b115927ae05285c70b7627ac58e8f170c5a0fbc8168b151cba138c3a685e51c9240ce7d4800ca05b02942dd85c7012a27ac58e8f170c5a0a9c1f78e5d09c61e84816803520222cc45e089faa05b17947f44d939b261dd278bc095163a3c5a80ecccf036e0eba664c4671991246613582bd123135a68178772963b2c746b480a4998f119c6634fd18682220a5e2cbc511352c7658e89eb014a171c3218c25859a09fa4f5c9eb014a0fbc4a14ac18ee6234c61288ac93d702544f580a50b763d9c7e884e30e9a17943348205005a038c4fd8569117e2b047ecc88f1e1a23727e8c9eb012a3c5e05285bb1b0d3c3644f8bf710f9361e2718f16963b0fb405249eb814a16ec1538b1d13d61d4c4a182cb09060aac2f3866693d72c7405285c70b760a9c6c3864312860ca465a8483201219b470b8749028227aa6c3cb1d014a0fac4a14b1d814a2c746b4c4e316512c7604a80a50b8e16ec1f6864309c632d480480ed00b6119c19b8205203a361a04ac0a50b7602543b3876d09c61d343be8b1c970f220444389bd11152e162a4854d0af62a5258ec547090631ba51cca391091297642e88bd1ad2224a04ac4e301290bce17982ef0442073a520c0b50059025615380950afa02945208a5d15be00d42e385bb192215242418105017e40440068663163a1d443bd81471e9606b40d483b10506018445f8e851fb12cee1fd85de963b02540528a5d0b763fa252ec57d006e2a547864a418afa00dc1538cc10e9232442a48483152a1b9c80848f7807602e43f9d0230059072e437887910ea26f443b41b98dce1e5204ac0a507da0fbc27185c70b760a9c0e58901170a23dc3a78a5d0c861fcc0dc803b0dfe408c58e82530cd200b427f8b3b017202520dcc2a7014a16ec2e383ed03962e1447b875109c629743a786430fe6240404081b913f61e1c81341b99eee031427f80e301be06e429147f389c624043d38b8700761bfc8118b1d0cd21e545e484ff0fe6150c04ac523148202540274b87a05a00ea5c2c4e3039624047be80a50b8e16ec3738e490cd223dc5c289fb0efa1ce4774825d04ae078a5c2c6e71c9240148038b7491ef02942dd89ba839702941f684e30b8e3bb47bb84ff03963e843a786430c97371c29141b985ba02840dc83a8869f1e041d741cb814a)))) (q (q (q (ReplayFast.packedGroup 6 0x3c166898a7f16a136de27485490a8e02ec22e802c9a3f1544226854696a3030c5a8891c991715a4806440388060032390c8391a9914ee68f8db70b36322c31b80950ba205940ae818f2036045c08a8b03064234ac13b8f0508c20aa439084950eaa14ec3a6502585b23a6268fcdb70b3602542e8816502ba406c68d80c113723a442a7875508c20dcc68f501b8b36322c665803a99171bac6454ed39eb22ba2665c467199536de8128635115a18dc43488d911a6406c2b486011f263d4c47383fb13ce05a40328c23180a281436984dd174a03dc03580ff10a23b4c44f82c307220b3c6db4ed386be3b4a812d01b0c6a18dc300902493930d844e450258ad2239c45c89eb8ee61ddc4d886d1114e218c60283fb13ce27ac502501d90ce0b1c427501b89c618d404a82a72036353627e8d4d0a05406e71f81651a2617424f5c0ff0e7e13744f542a789c6001c061891d00b60a9c2ac81651f6d3c0611982a8955f118c0064a4b88c600ea1a7caaf1dd10a9e2a784851a56042e1808305046a0792054c1650ba10256054855b054e06a4085834f15be1d3c3cb89e10e021e4c6608e010152123c525901b012a002c274803b03d6153c05a802d07c21e9c322825902be3c0280dc4e318b54006060803a9e1b13a462dc03b0182153a1a7c0a90ab606a408580a9091e0a9c5258c5b012a002427483c50a9e0394062802d020a0d3c478890b20021af4102820107c21e8432283af1d722c74786434f87ae18041a74c5b8152123c1538c5a96c32d845e34fef9112223c443887f141a21aa7c5cc6f013d30fe61f802c9e03250c10a497b92f63c020d4c0a91496156c71f84fb0aa206a41f090250c813df637388f09ed705e48154f5d82923eda7a8c67711753cc618d83029ccf220442c88a510de0ad44484ccf917e329e44189771125069605182de8217042c65380a90aa20f5c1f3855b151e042c054855b199e329c71f855d079214ec24782a7034a15ec7f88f7d0dea094439c877d0e99303e76388be834b0f9c2b483d70c0206944a18c0f1b462dda667c2a717ea02a2085cca7015214f41e48a63198e00ec2be88f102161c342f28b468217329c054853d0792298c663803b0afa156c4858e3f040208140ec810b11e21af42b48551054e2d241d78ccf0ee6223c4bb889e999f1dcc46f4ca781520a9c04a8bf58a7e2d466348e3e9393095c1d740a983520f1427480a90a8d0d3e45f88bb16a222da06fc25f05a20ea2054c1a9078a13a400480a901be15345fa8cfd0ed906961eb8f311ea23fdc7f78b511f7d037e05481a907920f1427482a717ea33244e4857b0076069406f87a7049e0f9c1f0863c849f1d3c73340df89d20f145fa857b0076002c004854d16ae009c0f480df19fa093c1f383e10c89093e1278253069d06964e4857b035213a41e28bf50076002c1e48cc9015200242a68b57004e07a467e9009054e329c1f086f5199e095411f81a5035a0a1a667cdc30c81329e2e38284939306a41e284e90a9a02a41e48cc920122fd42b482a707ae18041f389c9194e3c2c7af8f310eb61ddc5518b4d1fed329e0048b5701be009c67e856900160f5c65381671eba2b041658286994f1e8480e49c987ae0a9c0d480a909d20f145fa83c9199215340048cfd16ae037c1f38ca7004e272431887a31f163daa5f9c75317e527262b483d70c0227248324ca78ad2303e66786011e620b2c653424f84a60ea40d6823e815336fc0d483c5079213a45fa83c3015215ec01d83e7049e0f8431e8645131f1d3c80d424f835213a41e2854d01760f240548bf50af600ec1538dc307ce1bd41f083e50c8200b41278d2b131d0f7e1848214815306a41e283c9199213a42a68bf507be02a4607506d83a234ac17f40a987ce0f5c7858f5f15a602ec1f2802d07ce0f8432283d707920a9c8368f5d0ad241bc01d818103a2093c054506f8ad2405c3a981831fd941b612c87a11ee9405e3bb9069146a38b2607c3df03520f141e48cc90ad20f5c300901714970f9c0d443df83520f141e48cc909d215341ef8a4b062e1e8a525ca4b0c6218bc31480bb054e180417f83e5181d3e5644a89c310e5303e1e484e907ae00b41018d411f6e014403088e7181d292e05d8a4b07ca34aa525c2a705fe0f9c1f2802d04061e8c1f08dc50c81263e0e88f9504290f7e0d483c507923324274854d01762fd42b483c3054e0f5c30083e707be18c452583091a560c7c18b84891ed61bc439c822d0bfe1d4c4c78f3091db23b4727c2b9057a215a4c7c98f1c9e22744e1887a9ed700ec130906a94970bfc525822b1ed5292e00581e5007641ac10082fe87bf06a41e284e90a9a2fd41e48cc907ce02ec1538a4b07be00b469582ff03a20804835803a949715a415383d70c021904836803b04aa3dac17f8d2b14964192836d06b07ca096c016506b895a12ec39c50699132270c43b4f6b83a208dc7b5802c949712245254cc989d22fd46648a63007519962a186648e471c8c10a4d238dce348a833c179047d419646588d90e0e237a7f9c6f50f3a3fca831c5470a92120c05d802ca0c321dc1a38898a0bb030418350018c5e18c48004fed896e12ec2ff4f658b4a3d940c3803a9f2b069411f45978b2e1f2a716ce2d10f13cbe44b834710e93c9e006874b20b9395e01683191cad3c8e0f083068353) (ReplayFast.packedGroup 6 0x594489876c8ac30fd472984eb0042379c83b8569206e3efc2c889af0ce225cc2e28561066a0a1407087050a9526be1fa8829804223bc637855f1ba114361fa84eb004214340b1882905ae26ba477c7a517a914361fa84eb1ca614347298bf09053394c40a481f911623f443c481595863fba382c44d0c9913ae010853b12e60c9c05d83f50d3241dc19c830087eb008479386a30a760fd42cd84278ba205940ae89131c2e109c5f64477858622621fac0210d4614ec3cf86350c023d0445c8fdd11750a8e16b84ea8043008446040578a421a3a010c3f500ae008479382a3059a11dc275c1630b3631642e8447782c630941848cb50c723c9c729907714f20ce47888f0f0eb619c42e8859d0b3e2d2c6a842a387ea015c38280210546190a20fc07500190d6628c868f16710d4e2e882830e8e16742cf90528547104c20f88bf1762166c79386010eea1dcc1a983550ad222f41ac867116b617440b2815d1c2e1184016800d017213ac151441f8c02394c83b900d06a60d5423b88d110ce107c46b46498a0e28646384477a01a0d541a98e530826180423b864906b31d643898d6d08f20d643e388148c9319d445d44779ca6180443288cf11aa107e60e8a270a0e31c4139895287eb1c1444140578e0a00847938601083e18e423b864900ae234446d8baf10f5015e40f902f0ee2015c43c86c710e9015e35e805718fe1a7420e405784d6166c5ad85d10cd2199c1fa816502ba071c230830905ea346c006802d0156015c027828100ca0acc5cd481f91fa1dd43b9885310f221d41a98c03183a207c3ad87590e2635b418784791729207e43a88790b3619c43438b5b0ba205940ae8e17001a118401e802d019e1efc62b80050b26176223bc887111621544358e290d8e34bc3a084768c93394c7d286490a191a3e27188ee8c93394c806907711fa21dc43c88751e4216445778d6d0d1d1436443885511123d0c435441f8e0a008479386010c8640b420f850d11a240a446d450d82c6166c2e886711ade316416b8bc5158511de443885510d61b1c0b787730a1a0a5220fc881110e222c43586c70eea0a3e28d83fb051e2b42010cf2700421a442cd85d102ca1c140ae8e1708c2107401642a38a921d3402b80f1009e0a8c140441d89c6018c83740458f66206402243f595020bb2126c59518f903f60b68c0c808b107420f84770989008638286350c6e1c3c300802111a6223c46f88d910d222b47c98f5302da29543698045049a1d743ad847f0cfe192417682f10e86034c07e8a74849b0c24186830b061e227c165827f050205240b28051049a0fd4688885087eb146c0358d42849b227c47a80330f7a1fc4237824d1d322dec42840458a3605b40b4888f067201143ae875b08fe19fc1fa806501fe0aa447a82b3059e1ef442880db01ae278a1fac51b07f6144c1fa89e709ba040c5d24045867205a4184830b05c6227c4a982cb09b6137415482811a222e9402280f500f5008631a86011f4e1c1431a86370c020084699468f861a0c3c1728bbd1729008631a86370c02008443088631e522162010c6010c6a18dc38788b91e8216b42928f05114e2f5c28d89eb0aee3ff43ae875b08fe2b3436e87b3103e20a434780210aad2b364538a79159a0b2c44c4ffd914e0c24186830b061e2a8c165827f0292059456686dd006623d43f887bd049a11bc5bd8e9910952b3628d877512f62b4419c8acc9e0b1b445138a2312a21dcc25183550a0e0ff44a98273174938a642a82bd10d534ce6998f051ffa21d413582bd06a20a447148f049ffb410454486d114aa21ba793c5c303513c1643088631ffa214a382c53b0b8a1c1434d8c7f017634ac7a68d87860a197c6a5854d09d20c140f0800c99171ddc3b98e2d0d8e3cba382d0750a7617142dc86011b0e1c1431c8c8b090e124c17084e30a8e15a48068f0499171adc6958d2d040e0bfc14e89ba8e0b1c143218fab1d0e121c249848d19163c9a6c3c53b0b72361a83dc31920f3081c17f4f279a96152c2a380c109d2103425e8f26a0ef394c3ba4f059e0a237a83ac53b0b8a1a94839c6b320e3018c7db4fc181763eb671f89fa9ef318d42cf859d0e9600340618c690e6338fc6a6434fa0e214ec04a85d102ba0d3c1bb83790e623eb448e4731955e00ea1a7c0950ba205740b290710c6a14ec7bc8d2b062e0d3c39684950e62346c3a6877d0a911cc6695845902ba030c06082fb0a8a3e5c398434f8a763f04183834f1a3612042a64fc18186030417d8aaf0e621d44623ca9d00751cc631b819100761bd4006823f08ba1cc46234f798216030c05d8aaf005a346c006845d1f812abe5578f789be715ec6f95071812a17440b28e3ea0cb132439c453b8a76156c6df4fc1881e0f52748c11700752d6e2748b5a94ff34ac180453b94fe166c29d80950ba205940ae8d1b16b63a44663870d08c214f46958ed316063f02748ce3f1d212d6e23483d50cce12e43864a7f8a7629fc46f90650b3a167c00688d311b216447cd88dd13fe2d6c2a8844d1a95419617080950c0217440b18f0590d2236446988dd0d7e16447cd89ff15de2d6c3278c030bb637d606e84731be929fe29d8a7f1916394c7824a7f8a76322c04a85d10a76394c53f9064a0df38fc281506582ba346c0ae8b5102ca38fc2a48547017600b480dc45d0019)) (q (ReplayFast.packedGroup 6 0x297e3388a5e961302ec5848afe902b347c01081350c7e1e946bf88150ed60c8c7d14d8788b2117420848159afe394c2af891318de057c3b48c25040e41dc40a83391a6d35fe7078d189ae320440b64a138292284c3ad4d1f9a3e23026a8c7db029d34ce0f081469a3f04d401088b7117222fc670cac91179333e2d481469943291c46340e781ce03a41404c99907e21044bb884e989f1b4c4924bc1865240525a4c5211a7d2c8e1358b229527297c13f4a278ed61ca43b64a1d83aa056474a4135826a2302507c22b0e7126c608b8bc092c708d418047ff812a12523fdc1d105fd1bae2ad89f91b221d9c4c98a9301c63bb464e449f96021bac5c5416b85ae057c0dd4135826a05ac31d80210c023cd445c81350c0200840b58a97032e14943ff849f0da23264536449f826a22ea1fbc4e309f9087e10f8a0e826b04d42ad8693012a1fec23084950e5a1d9a09ac601004205ac31d813507ee417c79a8a9712c622944668a1d159a280c24f8a1692c72d244d8851b07f6279c0328a2713461ddc602892502d20ce44b188768437035c10d4b4994da229a566c68d0b6207ec3ad43f780420fdc09a860102d618ec45188c30a360fec4f380650eee26c45028c0506721cfc2ee8169124a258c43943f787ee1ffc09a816b0c76180456688b909c6162433c8d4c959b22e43bb83391362262c566850907f6279c4d1806502d23382566ce3f03da15443cf8acd0eb9262e2a88cce8fff05ac31d88a087ef05ac271863b04ea38fc1fb8695094702546a643f79c7e292457f802d05fa10743ff81a884eb1a5c4c54135804205ac31d81970c0214945a48a9704ea230c79588a3118a23245118a2712a208942518c4f07ee040c3e587cf0fce1f8c507813502ea0d4410f867f03e21d6a13acb4900422a5c0b5863b032e1804292827511a2235c4558f851933288c5138951044a128c62783f702061f2c3e787e70fc6283c09a817506a2087c33d81ef0b6109d65a4827498fb0c7c80a42758c0222e413a88ba96932d2458086970ad200840b5863b09c638fc7d6854701c2306464e4b49969202542b484e318b338fc7d6854708c2238464e4bc58b52332c5e24c0d801a2f1601d86eb1c912d2601088b7117e02540b5863b16922ebe2718d4c969315a45d7816b0aa2057c3d58a530aa2138c12d8027012a18043d58c0d0b4e11a47cc83d51692153c5b683f31eea1af44d28bc4981b1eac0068c0382a6075c10a4bd58b4e11a44084bc5910e25dc44b4baf8ad22ebc34b816c975f15a40b5898b02d92e265a88df100752d6e57f84610cd92bfe6fd802c93170c7c12d81d91fc5206e637876a8fff34ac6c346db818231a47d644538b522e221ffc6db07fe17620b6ce3f1d2505ae22980210c8205ac1ad816d0ab61fee3498f4882db0084320816b02da1a5c58086499c7e138c20e80631e9d05b645c885d004219040b5835b02da192445f877713621e7c5f483391036220c5358b9510e2033c1658f3f005a20dc10181590ff519263bb83391492224c4df888282db0084320816b06b605b445c435b8d2a118426683e90ab212520b6c16b0ad205b434b8e3f1f5a23842c48679193905b642e80950b1205ac300816d16b60e2c57f898b0ee230742ec8a450946040c01987ff0c920d6a4c5c7750d7a05b42b48bbd0aa238fc0f688bf13161e7c3ae8883061e1ef46bf4aff86362bfc35e8775067228625adc893012a05ac5ad8baf0ee22c725d7c7750d7a15a45de8551175d2ef64fd8d6b0ac232748088f54975f22fc5d2c97711052d6e0b58b5b067229225adc16b0eea1af457fc5691a562bfc6b5891d20063a4a57fce3f03b22bfc33544998932176257fc54106092b4650c8e891e112b364418a81861e2e5253cc22b0cd5206e4a1881b11fd29266958a198602206e17f80bb135d1b762d3881a82db05b436e8d9a941b11fc2d749eb92860d7c69e82ff135f0764016493383b22f0c3fdc90b00191f961898d8d0eb91e7e3458ca11c851b5e23084948cf318041eb8a490351141e1018dc082d722ec0b588b8893f03743d887fb0f761dcc3bb86d709862e541a58314877f127c64c416b80422a5c30086d108a605ac3b983bf0f3e215c3688efd144e254450684a30692040c01987e502ea141c6b843bf90ce09d66a987071406285c5138da512a207ec23e80dd18ad05ae5368a970a4a288c5138951094605ac0b7816d0da2313c1df87cf14f2141c13a8744877f040c251816f02da00cc3ff835b0a0e0efc3a2427584ea008c0e68678877f09cc1758ba5077e24ca13ac7e70f9e09d2229c021116d09d613a800108a6193432a867b043d23be42f8a4510e520a65018d1f126d1c1676182ac8a7700ac75344eb9d0e3d9c61243f585860b1441d402180423c9c29d802109d60cb41fa82d712b50fd61fa802109d61c143cf8f4489d7008479384eb0a77166c34c853b084d158602d8c9c89d70fd42b0863909d63eaa2b0c3f509d6237446988d90d7e227c3008869048e2bfc41484eb87ea0084351853b09d514362b089ae89d7234c31b8869113e223c15a887d0d463c9c2ad876d09d60d4c13e8c9c89d709e464e43f59e4e008428686990b3617441fa84eb11de0cb44d7c16512262fb2477c8ef0ac3083c34c859b02ba31bc2308e168a1b143401085610e0b0b2c196827f0b8a) (ReplayFast.packedGroup 6 0x18d4793802103d61a8c3cc8649065e28ac5168e291226157c105820f099e174439c87470e96167437a8cc1007611b464241eb813218d4793802103d633043a38749124e1e5438d873092bf041401d4927804207ac66080991e4e18d43a487470e521cc62e8872382ca1cc20f5c021124e026431a86371e4e28742ae8e3f0d66257c0f588d111ae219c45583fb0b2237c463a887a83d7008404c8f270d66257c2a8875d061205942e884210e8e167c3c781eb0e45257e373895e924f22fc04c8f27143a38fc2a88729141605944934a0b81323c9c50e87290e3e257c5054a1d93f632740878f7694171ca42a88e3f0eba059418485d11d2a259e2cf81ea92bf166c7ac866912a733e42e8493388ce35c2375c31f143919263cc86e70d2624cc3c741a98a46140204cc099116d048e15e816f04d62afa04dc751196d02660d4802102460d9404c8ed50f3a1bac3248a970c0219e44a988d110ce257c2bd857d00762fd418b809a92bf276c3ca887b0d7a29124a9c2e1071618046a987071406285c23e80dd02d707ec64941238c9200840d4879d0dd602643208a970cf2048c468888d10ce015c42782c7164605ac43d4123804206a43ce8649152e19e476a8a03142e254c2a883090af615f401d809b80421e741b6825702460eac1d78b770136327204cced5004206a43ce86eb0c922a5c300863b0cf2138c6a680990aa205a450188d1141622aa4a9ca030aa2138c41486bd1a3e2f720b5c75113b632dc2be8e9a8133097c27182d71a9a38fc194815f02d6259c1438099003906a60108e870dd633dc3248a970c023b5470985690afa257c31d81a91d3a3ca443988c310be393c0b78ef30bba142c4a9851104da09bc7a04e9d86ea1d4474e495f8042180432088e71e0a230c4518a5507f6279c60286d30bba0194492816910e61d444af4e139daa008474386eb19ee192454b86011e1218ec7098f291186217c44a887305863bcc0b78a450bba1af4285879512a60ce4136826f052e3d060388c708353138c59c8359169201840d484911c7e08447db4f298c0219e402b82df1b3222fa784c8b71e0b138c33c8d4d0aa2280c45f4ed58c9222ea709c3751c253a1e67b86491daa3a1a64dca030e0e285c33b8d5308fa0c2406e81fb05fe1eec0e3880f0c9e326c3294ed580421df43c2857d0af61ca404a872d09c61d347e783d300762fd46a6849520da2fea766c8f90bb93a1e0108cf70c923a1c31d871f197e1ca404a87990c02015c16f88bb117e366445b4ea7993a20d414181591c7d3a1e39480951d0e2eba749c5dd051a1d1265fc751197d3a1e2a880210f32192445d88bf1a47280c45b4cf78042348c67b8e871d2538a649487511c513a4e5158e77144d3a1e67a89129c5300dc01c86f306fe1e526f9ca4b08d937c63a88df31c5133de6918649152e00842718df1119219e467b863b17de1d446f980570e9a28fc714857d168a3b5401d4e298ea21e3c66086f51d9d33de3248a971be2232433c84e319ee353270ac8951ade2212709c7511981383e2a38dfb98323532691c0211a461df43c2857d0af619243cc8729012a138c60785510e9a140c7e783d3201137c63248de7916e220c45d86771a6b35bc4494d239a4600843cc8729012a192430084e3083a27ec2b08c9d09fa0314030810f0a46330431d875105be2fbc69a88bb1b32230c42f8895056a21ca69ac8851b322222691c64900421e6467bc551181d048e2718cf3193a13fc21b85230c82048c664c2dd0761320e1bb8453001930363a88d3497bb138c2a48f770a05297e52f857b099d2056014802b1029297e373878f0f2a1d1c70a8ccb17b924ce4998913145528962d38469199124ce01386e70e8e387c1028a2c8c93138c4998b010d2e1574031841d0c9213fc60c86410a9a038c6e8852292670084373809512661074512879d1a3e297c71f8c831029297e16b841d02be0ca467b8966883b009c20e4a258c7602542718021144a00ac2308559190636f2512c4e3005a35340af82750dce2f0c2718a5f0aa230341848205121619ac006853d0a82016c0278d231b8e32d403283391d0a1d7443d8a25111930360af8bc3181a364e1428cc580b632f65a3800c981b1d1c333828508d23fea499c09500421b9c320835b00ae2fec01389330f3a347c4a1825d1876049426583af06da00ea5fdc649005924ce0108641012a0d6c373893317f6303465e878f1be6379a606c35b09c61b9c28189010ac22ef4804857d08d230325fdc74717f6364a65ec72d00421b9c5e18095197a33146608de78afa14f4818803a997b190402b84e300421e1465e8f99001a20dc02d82df0a023b341bd842d162600ea6c9c7470ea219a41018e5c926734ac6c989329ba301747bf4815a0b220540164d1f86de15f43ca46dd89d21b72641c0950dce4164016874708c21b5c641872d0f21297e3cc8d7e902b1d1c2308e12826b1b2c6cd82190e2900866e888150042232c46985891a3e04d431f8601065a0b5c52f4dd1826a347c3d28dc18ab6138c3b58767064631bc24884871b7b402464e48158042205445b4d9383b2355a6c8c4e31b793636107820b03752b0e5618d9310fd205668f8021026a18fc3008815065a0b5c6c68a9714bf156c3b68a5f04fd363668f8815065a008409a863d0ab61db448186a10c91))) (q (q (ReplayFast.packedGroup 6 0x3f7c54b860113960fdc64e8b49006e00d421f8e851176220c589876d04fa09e413281bb02d222f44868875153e225a589c44d0ce2121c326846d076a24bc467889b10f21b4c53b49898f360b5c4c44a858ea2249c5268cfd018a29a655e876c941b00dc7c749fb8ea20dec3cb49278ea20df43cb442d806e002423180c50a9d109e0a98099085a18fc34c859b1e4e109a384cbed0a92083c071802c885b054c2168f270d32166c542442d89c610b40a986790a8e118432b8f488cf3156c0a944d588fa2832216c42d02a5134e0af8c24885b138c2ad8549139635ac2a380b508c2240c80842498b2219d412443df806e00d438441c98dfa2c6a0a9c42d0132134c26a8709006a072435e81531e4e00842718bdd0ab20f7c236859d0cf2234443388d70b2234bc7cb887a89ab0264269842d02a600dc25a83df9e4e138c5ee854f0aba031445f85590aa240f433c85bd1f510726216809909a607243848231046e00d40a986391e4e2f742a88e3f1e2205843c4875d0b720f7a0e4c039006e054c31c84d31e4e02645ee8551208e072478844d3917e00840a98f270b3610b437f84d3124e13542e88cf90cda11840b28bfa924f2f7471f855f82ca2eda269c1531e4e0264269864289ab19c463f86570eb202d42a8854a89a7138c62c8161176d10b60a98099004209642af842d09a618e47a344d38132157c788842d82a63c9c04c84d30c86166c4b3842d17b9134e010809902a63c9c31c84d509a6103c2cd896713f6249c5ee4a5f8b7a09fa3c4cd7b0eb1192672488f7001913562cd803908ce198c337866703c61a6c005840d89aa1034589455f804202640a98f270abe1e9c3ca878f143a1d1c2a889672079157e2af81530042026412c8f270f1219243cb874714be19e45ee4a5f8c723c9c300842d1f3d28062c88b588cf3154433c8e3e885b138c4b38bd913f610f4216892692cf157471f8c7f176e080c33447898042054c04c8f270c861e243cb8747175e154471f816114021742493c0b518fe209436b901083933c9c04c81c88f13054c7938099004228741b681c98aa2072471f455f82a60084793803717ba154471f855f0f121e3a2afc02102a63c9c01b8bdd1c7e154404c87a70072157c3cb87898e8e19e63ac86710151198e23388108abf0e8c1cd87590ce205940d642598ea23aa43cb41c98c86058412c875d0eb20c2433881ad976e17444b3821482a722fc0108b150e8e02645a8855f0392008404c8b150e8e1d445a8855f0dfe00ec3c4874902a618fc33c89270aa235ac4fd8547017e02d408284610cc600340168259205606b41d849278eba0c2416b8927075519e635e80990c7a18fc3008b230cf215446b589fb0a8e02fc05a84610cae198c006802d012a40ac27e81690a42366c74288cf112e221c71088748cf3297c591455f8042026458a87470ea22d440a987950c922c8c5348a971f7619e42af4a69964629a408789fb0aa2297a534c03b139629a47ac4b51806e272c2a885591f761bf42338aba962b008404c81530f261e3c11e8b5100760dbc0878b1513f52d4627186fd096a3d7c533854694ef09ac53b4b35910a0c2c44a42059222081419b4b23918e221444a8bf710e52c562a88abf9fb6297e3ac875d1bc21a04185889a94170b5c7b6480991c20b5c5e0415382a622fa0e4c709006a07220a9c0990f4e054c7af863f004220241b78b3d0eb20c242a889fb020a0b5c1d48927836209fa404c09902a607267af8a671395054e45f8021013218fc0e487a71012138c49386ff0ef600ec5058d6b13f6324405f80b508c2195c331800d005a054c12c83290429282e49386ff0076154450085510eba0c2471f825909c6300c50584690cc22916599800c94171d74184854f020a0b5c1d449278f2e1d1c4938a0b1ad627ec81c8105017e02d4230800d005a40440eb902b04b2084c0d683a89417154471f8559102211a4500875d0612096401a8c030cd233bc00649278f2e1d1c49389cb9f722f72493c5591c7e401c1088dc490131e9c324c36d069f0dbc01d42498eb62a8c32686bf03e7222c6b7889a839302641a786b1012a18f431f8601006e2a5c5ee85510392233c4618a5911a107263d3838b1ebe104c0cb85511c7e305c0f6875911b6232444688d70d7e193c38a8ce90392092440481f28abf154450e434f8132119c01086fd006e138c480854f1c7e3ddc3d388110e8e1e5c1cf89ca83d71bd41b68794813302640f5855f004215f42bd86351e4e138c324892714160d3c35386b31c7e2cd464e805f0a45282e0108747188d249e0108f270e521e147bc834e8abf02642af81ea8e630de45a8800c8abf008440a855f0e620d3a40ac6a71f821aca398c0210abe16742cf82a70019157e2cd86e70d2219a40ec816c8a2b166c66541eb813218d4010860103d615ec2be85150d461e645158a2d0e62244c2af820b099e249c39c4515804207ac04c86350c6e3c9c30085148e63166c3738691102a297c3348e49162a30ec7f981e28a2b15f42bd85690c921cc446888ab07f6235c2c8803b10ce31d443d875106f61452493c6bd20911cc6271857b081e353420e87230aa214f435985d10eba2e5c2cf872186121c6e529800c8c93138c2cd86e70e41145647388d111ae219c455859107f6177463a851502d2335c43d41eb8132) (ReplayFast.packedGroup 6 0x74412884cf1ea60c0a7f7c5990b9f1c8c2e74eab9d563fbc3a7857b0afa061c7fec4e30e9e327427e852300aa00342d1874c9fdf0d945fa4eab89c63aac7f1c55b1a993aae3a7857b0afa1e9c7558a9a9fbf0aec2368de90052377a7eec57b0afa3e0a7ebc5590ab6351c35880951e093f3e0c085f895372a6c01d4fc19f6e0c7c10183049f771e5c0878de90a9e0f2c5a04b138e022c4a635cde514963d0400646d798d61b5a7dcccbb056136ce2718fb8988736cc6214fb98af61bf423389330a9e169c7d84fab8b362ccc271892b141a103c412800c9f4f138c80484fe84d301b40b782689f3330647cc866a9f4b1b747d1c56100193e6660c8d450cdd3e4e4238873142a22127c7cd4501292e162718b8519393e161b6824e9f07102c78246fb8df619ba7bcc54f0a8e03942164b71801600ec205870316e1061e2d2803b1ec61c0c0c34f758e0600342028b409edb0ddc5b74f558e0210242fa4f53975a1cda7a7c035190527b64f6803a9e8f12dc25d85f49907320c1834f45846208b42fb4f4383b21a5c3344f41896a12c45174f2983aa0c1249acf05132e24d42fb470b847a1c2a47dc40911f53c2601c803709d2292c2a34bcd979a23020c3c5f7030e050482e803a9e0b17ec65285f49def12d425885f49de712c42204ed99ca22c043354e9d9d3a213a6abc2071aad273e69590790d6d193e2c8864e8c3f187c4e788a29dab228c461887318ee217a4e7c9cf11853aa6130820104160bfa6dbc91d03b607446db490f9d36243c2e54e9d909221345648846924f249c44b4e9b8b9e08442e54e9582ca0a1270ece1d118d3a1e46e86811195388e12b83671c4539de01480270d75396624986b69c9f09540bf81c2856b220c4498871056a21724b1c9630609393639e87330462098236bc449088e122426846258b12252c2d9867107ae1b5a306c60d119e218431288a49bd3153c6f485489c6b050c1584e338eda125472f4e2b90e621dc33988789c53117472f4e2387620eac07481249c43119c68d854c9c3b230c44a885f118a183e3078ef69c3724746dbcdb7001901ce137800480a7014c039804e9c3328ac01d47318afa1cc2567c6a5159d384e01480270d6d34ce2cd815d1a65381e0138165127d042e695802d0176042a700cd2b1a5a0a040b2805d00592bfe34d8afe990731a40f24bf98afa0de43c94a3f947e2fe2120c2410e2928ae1bc8c828a1f28ac061850e9907030479180350afa1cc42348f0c94571bfc0ef8c830b4e11a43374927a0262252489c79919ea244c4938a2a97fb166c5fe4dff817203ca6f8c73b15432a8439a4da7891a1342690c4e31be12d466108d20851f184414741c9817e07222ddc0071b4d0d4e2dd8352835b06b45a843f78ab60fda6a1c51f1a85066e313819a9a5f045c6974d3d8656388a2dcc70f0b7128be3a98a2e99cb0c8469e46098c1233926f8cf8309f9048e309812296132c24016472389c61c8a5c4c76f202d23de0618b8885431d1c150409d85b202720e4c1c911ed369e72c80ca9af71d4471a4d2582c634921a9c59906a504d6301813487ef3f5c1fb4d718b4a370a697c0351db134a60b78e2a9a2b18146d249678b36259a0d6c1ad1dd533fe3cc8e288807346c2014ae180562b8267bc4fb20a118662c88ef287b718641ed449f804e127a641c6ff190516e62ea85b899df1d4c82a4ce19f3235aa66bc1171bfd32b63a78cac9997139c7264a2f8b4a28ba65bc7511b4d32462498e32990b138c70c4b6f8e9e38025b0c5a916dd11c61708b6083d71e740f5423f8b3e08fa1fbc55b07ed0efe23883be98b30b2c4ec4c478072381a612c74f1a2929ce2cc8a72878b0f1467f4bad84262eb25e5c6991795305e3658cb30bb5300e36488f48a2b1a4428a450d8b361a6428685cc97f72a5c3a24a39947221d258bc4870d69185639e8b17099d18365fd86150c1a21925fdc8a90c1e21625e0c1631849286e26e8a1a96b305746944a6394c62c5667c866c962728343cb4a8581e604240944a1584d60adc50a4a5f917e22dc45c8ce111810276140809d1eee043c1d649cf8c2a217a4a4cb1311151b5e36b8f48924f39dc3b546af8ac2016c4e78e3e8b7b252446545b99ca61afc46c43538b7a16e41a94679a09a2222213cb4b10690e0e79588ca865f138c33c42bb8a8e386c2a7426985760a52132cd6b203e152211fc6af02b617420a9c4e302a506b648987610151054e0a98099084e099479381ad07be26220f4c4b508d906b60a980210132109c132832f1e4e06b41c185490a8e297c4938b150e8e1dfc542876301c60ccc63785d104d2387422c815d032207a411f9020950b1db44b985c515092d4664e841d12e62c6e4be876c962b3c9c50e87969627233c44d8879056a2192493c153035a008413285470ea2249c4fd874d0b721db401d845918dd297e0d68a5f04c92a16070828494bf18e47938d4c9397058c65a41ad8132054c0108265065e3c9c48986af139606b419981650ba216742cf8a5f050a0b7c53ec053001906b648986af065e1d444fd878f04ce1d9453e81ac9397244c3578f2702c217443a3878f0f2e1d9421081ad036e297a4c4c55b17b9099627182648cf3156c1c142658132109c13283df0cf2272a21fc33309a5099604c863f084e18f40a98021131219e42a48a850a8e)) (q (ReplayFast.packedGroup 6 0xf5c02a81870132244c473857d0af615a427185250e9a3fc46a38d45079216ac0a186f506ee122439b82550c3e3cb415882cf1689187e30f8a971daa108464d809d1ff11c1e30d8706929302ec076878992c63fc2210ca9711a222ac46b88c910f60fec30889e7120a301462789a2813b23344538c7710c5017e01d81db1ec60bfa02ac1870af6103c4dd80550aa238fc2ac855b0a7a2e5c02f88bf013a1d1c823842119ee250c74a44219d361e24321409d89c640f4495894302ca1c6a02fc57b00aa15f461440559376061c271805500be2ebc67b8f2707de3bb427f852308421d1c3be87511292250c04e494993da252445f8f0f0cf239bc5c349ed85b638ba4dec89717ee2342210c9bb09c601545d78cf707de1d342e0894509c6061c4dd805500be2ebc1f38eed0b7e33dc27f852307de15f42bd87a7084116fe495800c884302e4024803b0e9a00b42e085bf13da10841bd89bc93db00ec3c88e551af608c410a89bd8612371c5f789490eb619d433c405f93762ebc77683ef07ce3bac3be84e312563d2400680b912e501564dd857b030e01545d78f2717720f9c1f78eed1a9602ec016800d02b63d8c2cf89cf0b9901564dd8b6309c63bac3be892b00aa2ee41f38bf880ab138c64e84fd0a46017c02a89ed001926ee5b889bb0afa061c5d783d71dda26f4534877d1b8126f64718a97137929a65268cfd14d22d5a198c79b066126ee5b8818711c62a5c4dd877d175e0f5c62889bc9377061c66b89bb1fe22ebc1e485ab03b60bfc1848c6b167a22fa635c18719ae26ec7f88baf079216ac0ed8d3698a331b43b54a3d86ee00ea4decf5f0b5e230c46388a3137a2312396c0bf1bd1061e6e781868cc71bdc3a7878f15be168471f855b0cc633a41a787a6830f1d3c2718a3d030d1b6e2cc8ef7152a172c709890e830f1d3c271872d0ab2061c6a3874c830f1cb42ad8551030e1bb436d44a38c42228a0c3c72d0ab6156471f8c510946061c3a784e30f1e1e5c714879d1c66353c71c837b18d600ea71cc74f0f2e2c4c71c85a31269353e0048d4f1c731d3c3cb837f162608e420585f89c671d3c01b8fba9c531d3c3cb878f09c633a43d3836f07360e7c47d803b202a20dc6f2800d0b4a3bda628c74f09c628f46284e0fa07a32646abc89d142a21ea690c5c30129328e2718547007200d454a8bdc98a3128c0c3874f09c634843768913198218c43c7879d0e5202545d785510ab23144651803b06fe31ac6a7ce3900b606a2651c74f006e043c1be8de90a9e002c2d183cb194534865b8872c99d31d3c3818b6f190b1e3c1b687a6926f3d7c54f8b3d154624dc70a4c819ade225254fc8db11ae33a4464498f917619342c588b68e5b138c70784a389461cb43148a9e8e5b128c489857d0af6061c01d872d0aa23142396c4a30afa15ec376898f00761d3c396840b0bf208b45d783f11a0a122439b472d89c61cb45a0498f8946244c2bd857d030e263c2a8803b18a3303c3ce8f84931f263c5d78d050129263e25189130afa061c0048baf012a3bb463d80c48947128c54f898f16e315442ad86da953f1d3c2cc8fef07ce3f724c7c4a30e9e15ec2be8b71030e138c4c785a308163fc4381800d153e17e44cb81810f221e9c7fe8cf709fe148c16c8836953f061c1fb85230af6263c2d1840b09461d3c2be8b710e06003461285f900aa05a40c0818b193e2e1400f8eff07ae02e464080a105663e0454dc871153e224a4c7c4a30afa15ec3a784e31fba3c14396c3c31a99128e25185510ab628cc36dcf5f0bc31d6445f44a38e9e15ec2be8b71030e412c2d185991f1e34840068d4f1939061e0c385a10dee143c7f889331ec22b7a0c3c74f09c6061c4c786ed09463db4660878f06f21ca404a8a9b1c7e156447d86db0b4a17842a0800d0dd7016c7e045e18bc21cb425e803a8db7263c376874f09461e3c0c38cc106f23db454d8e3f0db618c401d8c51096217fc375818c98a31d3c4c786ed09463db40c38cc106f2138c3c78729012a23ec54d8e3f0a9e030c17e8f1d001923ee2d188fb0075128e2bd857d094630a601d8bf586ee2fd2251c74f0afa15ec0c3898f0076138c54e872909452a6e3948095175d263e4c78a338b32412a4c7c98f030e138c54d8095183228cc3584a9b931e3db43a784e3153630a42ad8a910e0240046f44c29931e138c48e8c511b852a6e4c78f6d09c6002c2d188fb00760de40608c82931f1d3c614898e93db25cc3b68e291c65263e2bd81870c8a27b47c48f8f131e3fc24f6c57d0af600ec2718377049e353471f85590ab614fc0e88f310f4d061e3a784e3153628f460c8d570af615f40c389ed1f0e1bb47828b411a8e00340618c849aaf3db47fa8c191d563c320c3ca9b0e9e15ec2be8bb9030e3e1c78285a30b323f5c5fccd4b00192a6e3a784e315363db436d8bf90dda1e5c1bc803b1d56355c557c547123a2aba6abc03b09c638fc6ab8f558b4a1d326abc00d0186153c25484b10bf2063412d87370426355a755c74f0b463d5236dcf6d197e0dd438086db00752abe3a78aae97f3138c7f18bf8955f3bdc2d28aae97f32a6c7b6874f15221c045fc8365200223fa5fcc74f15221c047b687a717f200ea54dc74f09c615ec2be8eab0dda2a6c01d87851ea63532803c4cf0e6d400e30d861d10b13d4e71f85590a7e) (q (ReplayFast.packedGroup 6 0x220a30fc18700aa00d417c850f02a622fc2dfc4e30ab626246b58ff507de1c245e5453b8f362e3a17cc57d0af600ec17c88a0897f12446828c7f0b92018c4a242f98ad2239c17c872300aa143c19888bf0dfe138c25f8d4d0aa238fc29e875903a619c433544bf87ae279c0218065134e21c220dc3d71a990be62bd857d00761c8c17c861108350be627180550ad215ec2be818711ce0be448985bf07ae1c8c3b386650dce026429d8625112222046b78671178a003402d84ff0a46187c3908e668837239c2b487230b7e0f5c20d83fb13ce010c502806510da1cfc3a8837b1972177220dc8e70ad2138c02a857b0afa061c17c89130b7e0f5c39187670cca1b9c04c8625102a19c45e2800d00b615a41fd89e70836019425f804f0e6e150c53c48159ade390c44280430b363e5c4354767915600ec30883fb13ce010c032887b0ea226e41bd88c9056205a44d14723830e22e2390c75106f601d41e44665830e015417c89130af61b9c04c853b0b7e0f5c312840f144a209433886651c8638544644665912e23446b788868c4b15f42bd849c8b7f01542bd82f90dce061c04c8baf0a77157471f85590a7a2c04267832f8cd6080439b42f985f214ec4c584e31a9a061c02a857b0afa0be43d3853b065e16fc3a387510f0e2cb415a861f0a463e9c27f882f00c6348463f8c648c3f01847bf8dc71ece058c1f845bf8af615f43d3803b00aa061c37f8c0d165a1e447d5823518323414335453b8afa15ec02a849d8a1e00ea197c8cf110e00ec4de8c0d10e90be602a84e30ab60be477587670ed6240c07180ed0a9a306464f42f98ab62d8c47381870ad2015427187850efa0be46a683d7065e238c60c88b920123e9c291849d114618940a486e91b8e399a24ec9e70086019443883c9859e0ab2197cd210a19010e30883fb13ce3014502841b1846010c038873f093a3b3217cc77d0f021e142ad84e30e9a2b44332869f0cd6153417d876c83970ca41d741a58c161844454409d89c6156c2a38549017616fc1ba8d3680ab0be42ac81a50ab602740c3805502a638fc2ae855109c6072c3ce825d0c2a19c435982111f520f2435e8759065d0f263ce873b1be2347c2548de483973c443ac86711ebe05947d48d130b9906960c38055013a054c17c855b034a072c1cece3f0aa23b1c3ae8e0702ca167c2ce872083970be42ad88be834b1544823409d85f2156c2ac8e3f00aa061c29281a506ca0c640d989cf1c7623fc57082ff197613ec10189a71b8a190c30685d3152e3b5478881cb193602720d9c36501321e7412e87950de6133c83d873c834b0be42ac8e3f0aba06cc27a84fb1a562b847e08fb705020de41ba8eff02be049c00f81a483670be42ad85591c7e154402a8187036602641ce83751a560f2440a87230ba50f2654b853b0c3e348c54b88a7118a21dc1fd809d07922a9a30fc8cd1406230a29dc8d1115621ec46483fb18ea2a9c43383c982d2096c80a815f037e0b6c00e439d830e026402a839d1a562b8417f806103a2080c10081d5003a352472e439d997e31a437a86f320010cbe46888ab11ae0bf452a41b385f238fc2ad855100aa061c271839d03660a9c3a383c8836714ec0d98671065d0f263a68d13073b3d7c197c7591e210be60c382f90132138c02a85490a8e0cbc1e4879d13b63bfc5d78cf7152a3dbc4ef84ff073a097c1d08523003e02821e4c32f030e0be404c83c909c601542a48547175e33dc60c89e1152a120c01b84a909fe148c30f9019141a3e5c2e086e88c3f1d1c70389ed005a098405c87370b923cea197c18705f2026427180550a92151c05d8baf09c630647d790630d66167c0ad85cc85fb181430888a285f30f2427180550a92151c17c82fd175e33dc24184ff0a46250c6d142fd86ca247405d80c11496003401d84591cad0be61e484e300aa151c19787a705f22ebc4f08f6f1f8e09641bf42f9830e0cbc3d383c909c601542a38549123a02ec0608a4b001a00ec25a8459152209643ca802d0e8e0ce417c82fd1a9a3064690815b11ca051c7a5816913da072c7328296865f138c02a85490a8e061c19781531bf62ebc67b84831816187c3a68d451e91187e29184830e8e187c05c8f8d02ba3e2a30fc973005a1db410785cc865f015419783c909c615242a380bb018216fc30f877f05f21d343b687079a8a353230fc2ff1cbe116401d45bf85f624c43b644218f360cba1e4c4e300aa151c01c8a951a99015602a8187013215ec2be842100aa061c04c857b079215642678e3f0aba15444898ff10dea09442df87370d66303a2dfc57b0dea0ddc7a943c980aa061c04c857d0af60f24210c5bf00750f2602a818701320f242718421175e33dc77683ef0afa15ec01d857b099e187c35985c91e71187e37a87330e6e1df4128802d0172344c3a64421879201544898569030e239c2718d4d07ae33dc27f8523084222dc54b861f119a229c44488990c0a0fec2d98c230292106c602849d0dd229dc7fc461f8cee390c38388a488432a5c46888c90c0a16cc0a486e9084116fe37a879d04ae37c21e4c055030e02641e485bf0f0e1df43a380550af62e8439986b3017625245c245bf80aa15ec0c3809907921df43c38df10f161d4448988e70afa15a42928baf07ae187c12a803a8793138c5d78bb91a960f241f385be8793) (ReplayFast.packedGroup 6 0x40aa04ecdb7195d017e27185490182151c6ee8c9d0086015c47084591b0e042c70d8f630076017c0bc81551b6e0c5c0a387a70e8e1e4a043c0490936238c021805709c63f5417084130ab6152421083231b7e327c04e854701823a143388b17040e08441ac8051089a07b417f8e5d06ee065c52588b9116e22ec19885b1025a053c3ec87dd0f8a1ee400b8871026a021c42641358d7e04d40e686508937138c3a78f6d1b8616942d1833115221cc4380803a8663156c7d1415b8072010c1f684e31a26100c74d815b03aa18e47a5424986f203046344049808601241f684e30492154471f85590ab60594198849b1a263ea481e88be893705947cb8e9b0ba218e431586710eb215e446b43318a7e38fc18f87888493010c02483ed0ad2138c5ec8c9d11d2148420e8561168a126c2869009089a0fdc12489a706621456689890e8663180431c8b7f06622224466884b10ee325c431433196fe15e419888cf111621e428a886486630cc433a8aef1402221c51c88750e7e1d0c48d82e50ca515e6468887b10ce223428ac5910245092668983f7089a0fb44878f970c72187c45e88bf049219e2286c04909c615f40218bd90a420fb420e81250ac215ec2868365062e0bfc01d8d1304561d343be83ae8a1b138c02484bf11d2126c0218bd90a420fb42b08b45083a32742be857b0ad21e9c01d83771a2614342a18301060e09f449885d08a1b0ddc6bd88bb117e22f4577830900be00345cb83f31dea212455c8874897f16646e1449b80860fb42b08d13035910de172891a87ef1d3c31586da8663212441e8f7b1075021e036808684633d240a2c1850d6901262be857b0076010c02487811b821e1c2be857b09c61c0c0a283d707c20fa45dc82310a9a094e2a88a8e84632934006874d027e3cec0c3cd2b00bd051602487811b823d7c0a2804300921e046e087030afa107402b812504621e3435e84e30a4a32740c39009089a3774192893702160b5c1d8424f8ea20dec6ed820b8f223da43d3404996e201220a2c5510bc1015662981b2809315f42bd803b00aa15f42bd804309c62d240a2856100b63f541eb83e91dda13fc05c8049084a10dc016818504163d7c12788e31e1616bc46288c71646230c50586bf11dd093e7af85f902d2265c0c0824f16fe1e9c7c08945029216d44398c95108d06167a48c6f1c6d05162718043169215f42bd8b45030a0514105c37b134e1e9c6bd414580aa06147af84e3008615f40a283d707c233dc776800d19fa0a147ea8d710292055447185b11f02230c439812310bd05160c28f5f09c6010c5a480550afa327420e9009024a11346ee820b07ee0db4192810b05ae094c0a2877d076105161b684e30662094c0069067028a1d321fbc8bd0c3e280445d433189c60f4c3a6420b89c605b20c2c0550afa010c6e083f70efa06141f08eed086e109400689ef14d1061627180431b821df43c28b4900aa0cc45a28c9d2012082c158874d030a10361e9800c84172d2422688b71176220c0fa82f904150c961e58b4e85f338ac339884d142a226a105c8b9140222f20facc530e99074646b858b119106ce20283d4821718fc00d844480ab15f42bd803b0afa15ec1bb80551a56017c17f81d102150156271804300aa0ddc29283e90ac205b40c3c8e3152e22fc45b8c9b117505b66298dc280ab36fc1bb80430826138c33886b1157a2d2469b897f1b8232ec0e881db0466030c3be802d056200343a6846f076a161c2d188e3117622dc45c8b4d0b620f7440587df10e222f435f890d0e2a07d46fc404385f201540c380430dce02640d9816d0b361a4428a8bfd1c0e2c147be86491f5906ce2718037016a157471f855916022f0c26787370402082c104890b0e3505b6021816d00aa1b9c17c83250aba38fc58081b307b72f0c271803908ce3de4006866b00b60d3667c8fc2836706cc02140b59ad6151c2a48461016a2c0480841b382da061c04c805505f20c942ae8e3f160200ec02a86e705f206cc3cb874720450c962718d6b1fea2f720d9c4e319c208bc7fa8a1d0aba1564580900682db061c04c805505f21b9c0b68721197e00ac34b81b3099e1cdc105820904b63972021c18705f20c940a984bf00aa1034286803b0cc2010c30688e3034a349416b861e8087015417c8325030e054c28684bf081a16fc01d866101ea1dbc39188a111ce14941ed859b00860f5c2e7404390e222f4441826b1842304c021849b098215e4411882710421ef43d98b51061e034c1a682ee8cc30be402a84e30ea209642c18b471fd2003433080bf0a9d0f6e45e88e71106308445b83fb0d0229641ed875b061e20723b3c59b1d3516fe02a82f9064a061c0a988bf0a1b138c2ad850d1ad63fd46a64325897e0be402a816d00560c7c1928a1906ca1e9c2df47218dfa119c49e8db28e13181c45b440d85f201540c384e31202119c7bc85590819187e4678887137a21d22dfc0550b7e1bf470c45bf80aa0be40b6832515221e543a38379126600ea192c55b0d420c943b644bf85f201540c3850f0dfe187c1b687970e8e12fc2a88e3f204619c401a81530b7e1782332c75911a112fe17c80550dfe0db43cb87470a1e00d401c84e31ad6151c2a48bdd08c212fc324461f80aa1bfc17c80350a1e061c0a985bf0f4e1e3c3ca87471eb219c430f86259a6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c2a884f50dae094c00d41c980762c7c37e83db1c7d06b6021805507da0fa40ad804900be04c40d586ff03921d1c0d641ab85f21aea098c00709c6156c132813082b7010c02a83ed00be07d41f483e10092138c0f78359072e06ac35e839b145600340f485a91a0e075c0ac81471e9605a46e2815b164623221cdc05500be0e5c02481ef007506ae02a805f072e012402183e107d207bc0fa84e3007628ac00681e902a616a401381d702b2244413f8285028e3d2c27c81ab0dad0e5e024804307c20fa41ac81ef07da138c01a850f0dfe003472486bb0426084479d828509f615221acc04309c6156c2108f4918de2d24481800d00c6341c127c28502af0a040aa82de80bf010c02a83e907da0124271857b0afa017c003805b00761bfc098824f02ae332c5b2804f0a8602e40168b8b05f3084c1088a5282af38fc29e8223171504c602d80430ab614ec7a48c6f199604a46ff890280bf15f42bd803b0092010c02a83e107d20be42be857b07da138c37f800d1c9216a42c18d0700be1aec1068213042204c43be878b1a4e2d240ab8285024a0ebc52742f989c635fc006877d0b0507260e490231f59074e28781d283eb010c1f483ed0092138c3a7866315be168437b89011ee207d2153c61d10c907d64cb8935186217fa0f7c4e30e4207ba0f4ca411f59017e2be857b0b5200ec37f883880ab0124021805500be154471f85590ab6198c02b81e90012016c0fa81530ece088c12982a70dfa0f6a153c4d10822042a129c15f1f9a294a118cd571119088e5d68e3683eb138c287872111ed07a602180570092015402f86630ab6156471f855109c607a40a981ef0ece13440fa86bd0446110427b82308447238c1f9822284631d9c36e8445021600340af85a903ae0a0c0d581468447088c11885d90b1222da118c8c3119e1a0433242239192269446841f59c7e15745ea800d082216a40ac81d70882244450441e98092143c0f441ef806e119c6f241e98092074e3908e18835b32143cb405f80aa012402184e3120235ac2a3854908c237745a4841d0ac200b402f9001143a003456f85a90b0605640eb815308221d445db8f4b028e371422281690356349c7a48bbd0d7a099c0adcefd0c3d017e01a850f018901562bd857d00be01542ac84d10076010c02b80490a7a06b471f857b0dfe40c441c8bad042216842d38d6314a6056a0d6ce3f0aba166c4b38c7f176e1bfc58a405580be012402184e300aa2d2420e8561193a402423484611bba0c94016855f02b715f42bd80490086042c01d8157801a074c2d48f6a826300a40138abb0d7611a481340f58c72055a02ac0490086138c3a780550ac23f9a02ac00908d2015202fc57d0af61274024c04301ea0fb4024805f02b60fa409883d704a6238c54b8f5f09c6151c22685af118a231c50088c282b7010c1f683e90262138c3a7815b03de1d320adc04307da0fa40988ce90e9e1ac404a8cf709c6053c27a815b1bba15044f08a951ae206d43cb8b131c8a11241cb81a30319056e3a784e30a9e06b4271874f0086379401d800716263914505818c829f1d3c2a3901913c23f1c1bf878f12860e7c140413199ee156c11840f580be012427180f502b604c43a882590e9a07bc0a78a3f07be15646f283d303d107be12c875109c633a438085a30bda37a47ef82b1021e00ea0adc41d0086138c0ad815303de1d1c4878e9b1c7e151a0f7c15309c624ac0f78e3f02ca3a6c2e9859d175a1c6a0f7c4e30a9204d45ee415b8e9e0fdc2cc892b03662912098c05f01ea010c02b8f5f0262053c2a885590eb2235c4468f190af2383c0a48dc4829f03d47af805f0086015c02484e30a8e15242b08bdd143a32742268ddd006e0f7c3ca87a7029e2cf4184815b1bc6042a0adc2d7101209fc0aa901a829f235c46d8a0111a104c607a804909c61d3c67481310aa2053c35e8701007607bc226815a83df153c0d6c0bf03e9053e674874f09c61e3c3cb87a706de0e7c1cd88fb167e0034357883682631d3c271856103e903d6021805700be0124271855b0a9210844c485470ac2328c07a844d054e04d43a38751035a3f5447188b7110622ec17c898f0b62194c0a481c70262065c7a58e5d203631ba098c653044604c40f788b9029e1b4c3e387d8854f138c2ad856102d9099e7c98894836f18ac2cc8e9a836b12c41e58de882b73d7c3ac8a9e826b0f7c087879680bf012402f82a7146604d471f831f04920cc40ad803a826b012402f804307da28cc15384e30a8e152464e80c1026a00ac18f833102b637ca09ac8e1090e386c061c15d1a39017e024804300be0f841f480c30d6204d471f84fb1f9104d602183e91a560f8427185471f5e418c04e846d096a07540ac8a9105fe0854696874706ca04d413340c380be0f5c02484e30ab636fc7d786711ae2021e45c8e43116d017e0218057010e1ac402f8e3f0ab209240da835901861baa0dac31f066207540ac803b05fe08546968fb706ca099c0da84f7036e37621acc05f1c7e0c7c19882490ab2021c7af80490936238c02180570076100c0068747079e2a44257810b02be3edc27b88bf1176310c45b433186ee1fea02fc0870d62012424d804300ae138c2a385490ac23774060805f00560c7c04e8a4b001a07a423681d502b22a442588d2d042a1d1c0858135834e) (ReplayFast.packedGroup 6 0xec024879d00860d6c37384e304ae0db4062873b0aba33cc64e843109fd02762be857b0076017c024814f00be143c021804901320d6c373891309c62d2404e8c0d018a018c20e84ff08621094399873b153219c411682df07720a045698bee813b15f42718043169204a402f850f009202641ad86e7122614943be858302b60f5c1f683e1001a016c5998dcf09fe161c2188187019e027405c83090a9a196c7528e4b110622e40d588bf0eba22dc2d981fd036b1a2c40e41ab9c8632044644187960200b41288b8282b7138c2c1850f0086140c2b08fa520123dd4192414f9c7e14f424f40c5960200b41288734817f2c043f9409d81722f9a02fc0491226010c271809900be02740f5879d017e0fb41f083e903d2250c0f785470a9e38fc12e89dd0392257c5b583ae817f017c024809d0f3a276c0f580430132138c02b80bf1c7e097419489dd018a072c01d86ed06de1e4c1d5874705ae3a6c7ea88b910e221740918882818b0ca41b2824919e20eba05fc05f009202743ce804300ae10740f5809909c6151c2a48ad5017e072c50e86ed018a250c61f40c5899a121c6c3873d088a097c00d40bf8086015c024879d03d60d9418b80c10fa23aec3ca83af1496006c37987271abd027602f804300920264271809d1c7e156406283ed07c213ec7e480bf0ea23e5c1118f73029e1bb44f086f30b560aec7688e34829f1d44024804309c627ec3cb87371f8e04c6265803a817f027471f8559008603141f084fb1f92012448983ed0aa2061c02f809d1c7e156402180c507c213ec7e480491226026427180bf0dda278437a86f30a9e257c125839d17dd02fe04e8e3f0086031427d8049013202fc26582231ee61cda05fc05f013a38fc2ac8043018a0f8427d8fc9009202642718de9026200d47e38e33017e04140068797049605641508e7d050904c627183e11fbe13ec71f855d024e00ec680822304a210d439b40c5813a38fc2ae80430092026406286b302b50316098804300ae027471f805f00920264271814f0ea23e5c06286ed0dea1bcc01d837d0f261c946b18441088a13dc00d815f196903163a88049008627ec3cb837d0076031451f805b1c8a06b414c8ea6818b1574271842d0996015c71f8de5018a00340da81ab02b2111427b8cb50035053e02489130262010c02b809d0aa2061a098c04300ae02742ac8e3f009202644898d2b04920cc401d86f31a560cc401d84cb02623edc11182090e6d04c62a884f70896006c12d87370ce2178204ec05f0086012404c84e30a8e15245a4809d07da2a5401b8039026233dc27f8439029e075480c8a4d06fe3e3467e8f97027e0a120eaccf7152a00dc02183e907da01243a881d505be0a0441b8cfc83ab2a5401c803703aa02e47c681551e75075601680c502be096c0038d48829f33dc271854900862d242a38a95197612c401c89e107d20fb43a7814f145e3adc7229019053220d2098c4e30086017c2a3809d152a0124265891307da27841f4844d01320b847d79063197e34ac5578fd5025a05640f68e5d032e096c0fa8736813b138c0218b4900be15242a380490132244c2b0841d1976027437686f50de6400450e8515089a04c43a88f9705620f4c0a185aa813b138c021841d00be151c2268b4900920264489809d143a1e5c3a38751121e04c204ec043083a1584271805f0a8e012404c851500be0b842718043083a15845a48547089a012404c89131faa02742658f0908b22abc258800d088a00b4695812d02b2075400d81ed04b608540cb81f58ce222fc45d88b7117220a432986050daa07346a98d510fd502762718549018228f427185490182010c2b08b490a8e01243cb874f007602740fa8d2b003613346c3844483eb36dc04e825520ce406c69541ef8f3a278454a84cb13ba1ccc12e86b883d301243ce81eb09c60d943ca8f6f0de6316a0e5c0490f3a010c68f8bdd1c7e09744ee803a83931cb401d41ad830639120d5c4cb1de5061e64c8ec7046105b62908c4880bf010c02480990af615f402f803b0dea05b45dc805b030e38fc0d5825104461e7439a41ab8086012402f857b0afa00ec0b686f51772061c5fa855107da244c607418787d23bb46a58fa7017200b412882f917050266317809882db017c024804302da18d42b0805b1c7e088c0ad416d809215ec2be805f00761bd402184e30ac2016c02b8e3f0a7e1404027822304a22d943a88a3f0c5e062c0a984290e6d017e2be857b0076010c02f83e907c20fb42be857b0092244c006818719ee05b42a88e3f02b22514607416d8af615f402183e907c200340c38cf717720fb4024891309c63bb45a48b4500a62d5c67e8fa71e7631ec140843102aa3fcc16f405f8afa15ec02f803a82b705942e941538dda18bc2fc405f883a0124021805f1a261acc77d405f883a15f40218057024a0124489805f0aa238fc1288bf5181e1e741b681ca80bf10742be804300ae04940248c9d00be1e7412b836d076209e41d7405f993a010c02b8b450092244c271852500be402422681311f2e014c206413184ce3a1445d88bf110619dc2c58a171ade194c436884105d210da02fc3771faa05b445b88bb117e326c02ac6051171014e3a8837b201d0126024804309c601541f683e900be07d40ad813103a6054c0d581ad039200dc05f81e90a92)) (q (ReplayFast.packedGroup 6 0x1cfc3a0824d17a62bdc3e5407580ee01d43934787851635923c0c0610dd11df660c8b2d1a0a199a3bcca07028d1d9e3b5856517751cf60308c868e6322e45e788c08e5b2a1c62943b38a8217e2084c3b307560424678472791f6003211cc23903251c96493889c8e473a7442846ff8dfa1bfc01d4721916e22ec33988bc8e37168411a8bf31b5a1bea1c1c38311dd1c0e15682ab168a001c0c746f586de0eba03cc07900191bc61918cb1060a011c07080fe869f0d3c3c946eb806a388a36ec635159d0e9e39b83a70e651b6e431867710bd19e62498bad0cf104de2ca8745026e177236bc5a11a8102c602e80b08dab098439b46d393e2393225dc4bb05b9098e1d683b3045e098a364c00b0b4a2e6224cc6030d92126438946bf8b12163c0bb428f806e0a3a35dc74b0d5f19a425a866c890f19a4337848708d51a9e3c78791153a3a42342c48f0a011a0e01b803907090e1e18282ff021e0e1a33cc30120f60394016412581ce0492274c4e912c919960f083048cc721c453588828b27164c5d340f589ce1394006874b07da03d2330c51d1099195e32b862b1685195e28c86571db62d0a32dc5cd0b9605944bc465789ce13940068b4302ba2f8a324c03b031a3fb2310c21102cd16d631685b48a1b168437b850d0771187e40f88dc8b0b16842438e090b0917861b182fe8b9f0d8c01d45bf90f20afc42645b58b3238ba145c2d706da124424384930b7e0a2c196827f02aa00342d184e5036635322c0c4d903490a2e1b68491092616fc53d848705ae19c42da8309062e1604005817d02aa16941418dc9028e173c35886590bc21d242718d0b0bee18cc00e81bb074e0e645a18cdd0515178627e8519122e40243a68753051510be21785f88b9f18c412f81bc8b7f016c27385028b0316d418b830906da124453d8493090e0b5c00685a309ca06cc1ea858109fa1024030827d0a32007428485bf0c6232222dfc6710d62245c804828a8a133b0c75c428b8eb6236c464887b116a237c2848779051516d616b828104fe016c0aa800d09ca0db424882d71a22121c2d181b30926148c27e45ab89b2144a1b6c2d71702250c1b645858cae17d22c0c2d70502282c5d684910a0515f629185048af713644aa4579805231bc6e845758dca168434a873709031204333456780c6140a2b0c03503c60c6c1b183ae8a871d4c0c186310a79150637886ef00750a2e55b84d90ada260c3da84af051623d212bc5a10dde1e743a782571b6a12cc7f68e8d127114fe2038b688a7b168462245158402098a287c13b031906b61bd837d035a00ea286cbc90cdd13c671f8dbc895f1dcc114877689472ab42788e6a893f124427e428f80720e1a07fc3231cc634da07ecb99079a17ea037c3330ed100560b782bd0c26176c3a08295052203fc2c985df183a0a3c036806f18e21ea400a80fc88eb154c29b84750eb112764e885f88937240c3b64437929e182c26c8a0507f629d42b7843688e318c467344418056393221cc02703b2387a21bc06f124a177c2ee86cb17690e6e1cd8f450de22a8221ac2d71c5d10b63a480631a2d108630e8d52883b0b5c63e440d804e159a201ce4700750fde4498871108a285444142f989660be21f1c30505fe043c2ba43db86720bfc1e9cbc708e23c921e4cb7d10f50ec65af88de873b22c445a867711650e6e7a289e4872f00e4130417f82fe32da1bfc0e9020a049a1b6d01500590d6e341868486b30594016432f82762e62192cbad1cfd0be608a82dc85d310141f1844485bb160402185848577148416e80611c7a14045a4848f141500860218020856b0fa401642a782aa05ec0e042a18292298c2c385b285330a0469680631c150a364fc871d0ed903de07c80f70525099e34b8b2f0e6909960b285cc84af1d3c54542558dfe27ea0f5cadf06f607aa129c75106ea1e4a125c857058e2102124cd6d15561c4a118cc61151904860908cc8845b1a9c39b42158b3218a42fa420582fa32b20fac2b51171072e36581ca83731e740dc41ef828206320f5cecf15bd06ae3df87bb000a06ac0378c4c83d31d3c376879d0f1d07562d2883483a7080c0f241cb82e6366a0e4c077079106ae3e387a900de33aa0d2c26b1721061e310862310b1056e0e68652829f053c15388c6829f188c61c40b98172231c30d88a8818b16646fe40bf910621c419d88928173185c25140b59172182c45e409d8a260a342ee40998b3239a202fc2fd114a186c46140579536220a027c6331f9d01260d288a50c42233a021c04900be1b9c0218099016a157471f8b01009e1e740a7404f816a38fc024805f0dce15745808bc317aa015c04e804306b6244c27180bf01720034808805b009e044c3cb8747040a19a467c8a528173010c024805f0dce026405a8e3f0aba2c0405c8057007502fe0e9805e8173132c233832e816b138c02f809d00921b9c05a8fb300af027402180490132017c1ad86e71226138c01a850f03d627ec06280b90aa2157471f8b01024e02fc5ea849f178a161c2cd8541001a016c027807f00ae092c1eb8bef1c963f6c2d981490f56294a05cc09d0092017c37389fb03d6143c01a804306b6138c6b585491eee2d245ee84ff030e02e4071824f0019031601a80390e9e2b7c2d08934813b017c2bd857d018a02720a7c25d0e69031602480430132) (ReplayFast.packedGroup 6 0x20724ddc08d0eb50e0e1c188c2934b01b46a1499f91963bf4469499783c2333a4c7c79d06d61e524c5c67f0cfa1eea3b3c4e30ecd262656e8c71134925e674985129283075c01646858e9234fc71d80610d0a25024b3c55102ba1d64338810f011923be8018ba910bd043e09f813d11de22c2066c10f019922362d888731186217c00a88a280f70abc03d82aa802b146c1fd80148a2b2e6c44642f58c26233a068c0d110e10746115851481a3018416c852113b2368c4a183e90a0202dc7568505175a1d2c1418e3b090a298c2a884d70612074413580d083a31d143ae81d081a30c2418b875d111900fe17682f501a200fa4b2c31706c22ba24adc32d1b451c6e1a8898287d71d4c552854113ad0e1616b895b05ae18dc0b1825f038a2d644a1832b0d4a24fc2e9859d05060fac53e801c82c32f6c0b08aac80e709b4039423d8d060e1411e871a92bf060c75c82cd1d6e33ec361828081670de417f81d906022ab405989031b7d25560f081d9017a02cc22f802c929300d401b882f070d24e60158bc8926b1a0445b49238c16248a07ec74b01f924ce11f850307de31bc14249318a22140a24ec633080e1272493c00d005924965928744923f0b3431c87aa923b1bbc28449139b92055405b4911865a3cf2485c7511b5524061f084fc91fb02343ac48fb8b421a443da48f780c23162477c4850cd923a62d08ec10bfd09962cd826481df0b5c4da40218b3603bc01089a891cb23942aa85530f8523963ae875906261a2c3e148db9c86234a46bc59b1f8923462d087b4877b18c469c43bb87760ef2464ccdf007500863158020916b1e4c11f8dba9167018c4b9440188022e741ee42718b1e09c206cc75319de411415640d581aa036404548b1801616a441b483d99f200e41e2483b80c2177241cc4f103c2244433248378cd219b425a846a905f0bfc1b98371007520a601c803505ba3db20d6c1ad1d71209e2cc8c64904b3fec14048238b4a168c7fd81d49043168c2d28ffa902b268465d8ec882132ab45d6820d021116e62dc88d28fff21c44608bcd11f91ed637286688ecf1d9c4b185490a9a12cc01d47678182247a39ec98311b91b6e31989f28cef15cc3e384c318811776141816518960a0223bc477047f2ab4199823e88ef1e4c23b897300c60cd468b447788ee2d742888b1a8bb3350c4e2819a8a23167c3b344778f262d74281423f955a059411f828488af0f9c2e8423f955a05942b2897309f6174411f8766885705840df44098d96300a1e4c04d14510ec611e8fbc80d713642b7806b0a210eb616d873c844f177411385d8873b0b3c68843998c62267c12f82870b462aca143c631030617e2117c541132e17e204ac1831c8e18bc5638e97022600ec2a0822f1c9e013c2158736811b3d4445b40759ebe19c4159881508ee22fc36d82bd079220843a98aa50a820a1c4b48cef0556019401d8189083e168c2048b410a7e19dc28d808d0f3a0ec43da839d012a01d2046c8bf0db60af41e48815050e3d7c23b88210ea62a941598cef007615044b482ab0312107c2d1853f0cee10245a08065011a0c244a184c908ae0e644b783b08733146c338875d0f6a15443ff839c850f19c47af84771042205445f86db057a0f243a98aa50a823b0c1438399056634421ccc94307324192143c477102a0acc4e6408d875a0eac046825d050d2086159881508ee22fc36d82bd0792392c41087811a220ca46ca82ab06720dac1d887310ee920863a4875107621e0468881490612018454b875d0aa22d242818ad71e69207e2bb8d828cef229c33b88a2850f36541434477a07e1b6c23b82c3112911de36d867708ed205680e86db058e212c33b884690231e743768365160d202e405810d0a19202e81d810d018d20263a382ac891f123c1f847fb99f60aaa3f9c63104be1f7e5f287368ae715cc6ce407b822601ea3dcc5831ff51eae71789cb16b21d9e2ce8ffa864b1d9c1928d188baf1d042eb829484932f4c12447a984be1e741b589a70f5226040838eb48f530dac16883aa8f272dcc0ae80b68f1b162c483478b8f3e34543e4478986962ad21a4c6cf06921dd2393c61b1aa51b0e2d185a51695197e63f865a8b2f194432986c50d86165a32cc0b70e9910de28d84368c1b1dbc64542c18c1a0b0224cc589093101d668d8074826b044409a424d8dee0932301c6131511139e05e8f4e8397180c0e540cb8dee290a05bc4e50195003605b800c817b02f4006404d809a0032065c4e70019011e023800c8097012c006403d807a0032004c0090195031e00480c680fb002403e4007800e032a286c007018d033600380cc80f7001c03d4081800e0202160c8611092229446782c1112d095601c803505ba0952278cb33197903be07784f081ff17244a384fe81df03bc34e8c7f0ce2166c3ad830909c638fc07f842d1fd113c634c88be89d305740a340ff89c611a41f384f081df31fc05d869d0d3634ac07f86650cbe03bc2a784e91d1503be34e80ff0cb231fc05d869b1a5619944b18043160600ec68d80ef1c4212dc4dc8ad913d63d3428785c50bf21d5207fc59b15fe2d6a077c59b0086346c66389b90d3631fc6958a49161203bc140829d051d016e0778aad0ab6016c10180fe849b1684408850c80ef01846ae82d91cfe38945564015857a00546948c7500e2))) (q (q (ReplayFast.packedGroup 6 0x28423dac74b047e0fbc49846238b3e16643a389d1083e0b3c3da419f8c46067a3cac0611efd08162d2820488af167422b43278f2224b448a42f78dce1e643498a2d05ee1e4472f83270e8e24b45b645d78e8a175c28944cf8dce1e643c887950e721d1c8358481099d0d3e3cd8c250e9e266c1a7490f862e0a1414082d702cd043e2b2810e920b038c286476392061d8c67645df855e135c6048a3a8b2b1e644b7411b816e370c594882280d3046c034808482eb34ac1f785d102ba09f450640458d8e26141fd89050bbe16540ba401387f61f1c00980448a3f147c4f147c18eb626f43ac43bb8f820eea480c1890cb1237e05b89011449209e05b84be8de320bc32fc6f1060d18ae0ef81d912aa00ec22d8c47124d120624684808b9f0d842e745ef8d161ef2092c1fb09aa2072083c2cb1d860ea40928107006a1c1415487530ef1159e141856109fe04ec3a4807a8ac302dc4ba8a248a2b055413e80b709fd0ba6030875b06123dfa06fc30115aa037a15ac58907fe1e2a14fc2bb036f148415a89f08367363c136829081d71bc417f402180420fb453d40218c560fb44f4815d01d618ac2cc89a900421a4435986a314563834290867107da018c2818551175a039414082b305be209c633875910f6213c036887b0a2a237a075c7530b3228ac3a640218c56166451589a9004225cc1f681b7155a159a010c62b0b3228ac7068521003606cc1f681b713d226a40ae8487122e197c34d85ef0f42018c2818bad01d603941408fe5053e17dc010875303a20b7c2b0807e853f0a7c76e8ea3075e0b7a0d9ca2b07da18ac2cc89a905d206cc2548da6890f18ac1f689e902ba28ac0db8599135232447098503121e06cc7fd40218c56166451583ed135200842f785f9080e121a2f7c6f90e9a369c2f78444945718ac5154a2f89ae399428942a5854a33ea515c3ed016e05744f44a25816e3ffa2bac25f0aea0db21aec03306b928765e986c511e901de3cd8076934716245c949298eb6018c63c48b58b12268c113817490b71d3c06248278e9e1bb40628edd031a152c75d43f587de22d21bbd06b19fd0bde1bc837700761bcc34983f5125212cc17b866a87eb1a4c3a3866905ef0bdc3b4428794e21bb44b78287096e3b42125c3f504950d1642d804310d105ce0b98343052103de1a280f707210e56316882681f31c44204838f01f20e5250cccbb0605047e08f8d4286df0dbc0dc4a17858e2efa50ac9d10505259e423904310e508e677b8dac83ab16942d18a7d03a9064e3348def0e7106460c88193047208ec22948b1868e21c241bc17b132d1ed64e58d3083df08cc0f747798276063a3b3c7cf11e91c2633a8a010a521d62378c0e310151ba67018b4a82430dbc09046078e96181c1fd86bd134619a40b487788d33226c15c88788d1f228438488b8873f0cb429d8b8f12da1a3c34c8f1b155a076474486f1073e016c4ec4699971e1a64481869f1702018c1b6839f1962141c69b468f8ab6126c05d87668b770cb4145876c875b22f430b88b685a30b440c18d74821f158c556855b1cbe16ec79440f18ac62ab42ad81d7116102c616a841f055d015e59c88e70a32015c42e801905b60aec05889f080af2ce4030851911ce065c02b8c5f073a1ba4078883b106a0c2427183ad0a0a15445d684a3021e22fc046875e875b239c59c819700ae03c4271851918be20ec45b861d09ca1d2c03086e90a0e05241ce83d707d231bc34788be80af2ce4030851911ce03441d68b491b2214143a580b709ca0f5c1f683e9116e187402b88bf18de1db4142867120b5015e45b861d032e23b402b81490a0e1a3e2db8671106e023202bc871050a3edc1848057017e220c0b4826b1cd90eb659c80610a320eb43478501094602dc45f85510eba0c244b38284875b154459c88e700c214641eb83ed07d20f8445b861d075a22fc6378c0b155a0a141118203029216cc2c3858b106e22ea1d6c8b70c3a065c52c875d0eb222f41848671011a0a140a485070b662f842c387b511710ad600c82db016302c41d641c3880e132c22440f18a3234fc62f883b00c2344437488350a0203c40ac82b48383070410481c28d9b1b3447a478594361eea3a1caeb0fdd152e01c803505b905d63e587e302e902763a1809c865f166419785cc85470a8c1f7836c889715a42a58b8c888f0fb4223844b0956358c6398e0c897b3b443c187850979058631c856512e60582506c0b70a05128e25180b68dab00e437986d4881b00ac2064a0b8b36197a504c2db1dc9280e1ba8fb9133927ee2d089fa90770184501883a940f018459482cf14073ab405b49fb8df219ba4fcc039006a3e0a4f9c9d31a8127c603082db1c7a2d224f7c5a30365274e3a980b7031203f230ac06105b6274a1cbce4d0c2a0e5c26749cf87de273a215c20d085524fe0be86c8845b009c1168209127d27b63a985f693d718dc3d5c2cd0f55279e1ac8f3e93cb05ec6c649e18ba230442e940a980c61444054802c93bf1d2c6c480b693bb058c31c8bda93af14842824473858a0b0c423891310bd08662d4866c83e3182c0f886c71ada1dca0f8ca350c1608644ae810311ea1b1c500864f0eb61d6406e81f108e61ef210cc6c70e2a086451149d18b3a167c53e49cf8d4a174a4e6c15501dd271628e884891b7236c46549bd81ba) (ReplayFast.packedGroup 6 0x10c4578b2714de21c40328751059a0abc156817b06ea0df405b8ffb1fca3b7c140403d917e191c45b88450c0a162426c875d12ee1d64189831111061a2c3dd895700d6249c3e9880f105600f405780cd08aa14da0d5cb39053e239a017c043115e22e43b7864700ae392c0d584d9129e22fc2aa8553116e21742c482c317d21d1447287bf106203340178273007a249c44140cd87fa03346eb402f800a182460e802f0dc106ae45f838b00861d7418481ab174a249c7fd8d0312de0a120b9c0b71ff605ca0d5c061073a278c28386690cd61d2c2d4897502ce116c206818b8a062d241f84173944a123c28041438c0a1d140b984df02e22b7455384a50dc1050611c85f48253016437385a10cd21d3c094814109e104a602c80cb0b42275408bcc2f0771016607980e10ce2016445f810d9ade220a02cc695160201642d48d2b0cb9016658086950ce2014c02c88b700c622e42c486051eba16c202cc6e7008622bc3a78829021a17d41f980591ec61e5c2b4805715e1016637380430e9e20a40868585127a17d41f98057160222bc755800d016e01647f280650b5504363a786e70c621ca4506878f0d4e1e4408b84b3127a1922079c6930f320bdc3738cf50ed234646378327090a3842070c0f311261b9c6da87471e860d94229805312d6243c51580e1160103ce02986e7008622bc449809b01d622e443888b70102220a075c79d0dce1d3c0f482571d3e0b72066c2270dc1029e2c6858f0355024e28d83fb12f1020613589a280a70204049805303be1b9c34889270b36199c0538379007612a4774877f0cb1029e04080530dce1a44493859b0cce18ac1808d2b090a24c2049c0530dce1a44493859b0cce18ac4b5408181d6166c37386910cce014c02180930c6a2f940538cf90ba2120c04081b90f3a30ec79b8b81005902062cd86e70d22199c0218053014e33e42e883c5006e024c31a84830c6e18a404080eb038e22bc67f812903ea1d443cb8fa1067202dc27984ef117e075c066802d028603cc65383090a560bc444140a78b361b9c34886670086014c04986350102148c0758039046a08ac1e28797099e1d244cd40938d22166c04940818b361b9c348866700a6010c04086350127173441e8bfc8103166c37386910cce014c5f280810e6e08ac67c85cc8103166c37386910cce2f9407580530c6e007c04981b90f3a026c7f9836f18763cdc39c8cf903c60e842e88081014e13e405040938c6e1b9c2cd86910cce024c08680528287015c09ac043115e136445c8a05114104360fa825519f21e02075c59b0dce1a443338053008612cc2a583c512a5024e3a782150c5208e2029c69111ad013602683750ea2010c049803501d60ac4029823303160bfc18383c901c6031a075c093008600e41ba82370de1024e1ba809306020c2402689bb117d024e0218375012603ac086813d101600a40708fb681d7320c0ed80ea81270b4c1ba87510562013402181350d62024c0a08905060e044465f871d04a5024e3a8813506ea0ab4158818f15f2024c17f874d04f238c469541358ea20dd4158804d026a1d340a18c83031e178c2d185ed09ce011c65f803b095a082c4088ea90e6d04d63a88375056205a402680430126063c0a08905060e044465f86bd152e392c2ed88b881270dd43fa80b6809b0dd43a88093056204d45728c5d133a08cc57c81d30476063c2cc8dc30ba20f1c026423b81260b4a09ac3750ea2024c1588135028208cc17d8c82826b1d441ba8093055a08ec22382130d6e124409a83a504ee27a209ac04306ea1d4411d8307026a241407180c7008e013422382130d6e124472c8502888f08ec04984470a320e963a88375055a0ac42f38a0d074a284228cc09304760dd43a884471ac20c1c15682b1008604d4482818f007235ec1d287a6888f0dd43a88093055a0b3411d8375060e1d4404982b1088e146409a8ca505ba32fa28cc3750ea2024c156859904ee1732223c3750ea2010c01b8039120a063c38085991e8e32fa11dc375060e038c04986b305a61d441ba82b10a32111c11d89888a331d441ba83070562010c2cf813b120a044466085cc888f1d440c786ed042a32fc25b8d2f00750b4e3a88d7881270dd402180930cbe0bfa049c04306ea024c0ed8237846e26220edcc8303ca009c405409386ea010c08681db0125043678189048127071c1ba804312e6373445f8a2d197e094c04986bd00ca010c4578a6f1176043429486550ca2164433a88b90dda22f2086c75d13fe0c2445e899d0de6043401d40938a322ce447382d301260084223871f0f4d28b60328569008622bc02b8a6e9313152c65f490585fe241418341cb83962622515c6690c56199a508c7a70f2128363a88ccc93e30b1442849e38f2a39724e8c1830ea616643fd49bd8612052479e49b3847e1daa09bc13711691d9e02188ae83a704f40e941cd8ece073224fc493093d266e27e8b3709261214333497588d60f14242850292e7050432f8ae4853334ac14c490995f600b232ec5a70cba003418246c58a2224ca227c451089e242225aced30cda19a41c384b5105d0906362824092df141c62e4955843a20ca499c50312660fbc2e48f489263114c4d9869102ea199c3158300925b1a442cd86691df6199c5f28ee8924f16a46dc491586460e722e0c5110b82)) (q (ReplayFast.packedGroup 6 0x191420084730a063e5c1eb848311821e942738325000e2a5c22585b31942230a239c4e90a320fd403082b3106a1914200814f0f0200ac6ca8507029200a43a482d305560ce44c188c11da211cc48186ba88e72a5c39085b108e63c3a28cc4e9056631bc1ce828104fe018c016815f04951436031899283631ccc39c81b10c8113ce3a484f289f31d447cb84f3816e244c03dc17b00f513be1998a0889d3224c15c887089cf0b4c1978b490f4a353473f8491103513960818d8089c7062403d44cf87c227ba25cc30700e512ce0058b61127a00a41db442b80c60e543168a7b07de0f9c0168ffb02fa10aa0dec1bb037a18ec00e44ab9cf23fea254c5a90b4e2092252ce79016d123e17b866c854b0a9447f4487862e117466f85cf00760304180447b817611a45b0839a88d71fcc333446985f6169c333446785ee1c32079c45d05ee385c1d28073022203ca231c3070b9d118636786cc88bb168437c845c83bb16bc2db858f03f63af2079c03b03ba03ca22ec3070ccd088e290883a82c32c2c19740f58c720fb4475822302c203d436242238c7203d41f689dd11d6144428182231cb1109e2dc88dc8747173c1804363859e3802168c4af0ced09461008251070d096631b8426845b143c2fc42158dba381c74c40bd872a16643a7862912c2038437685cb02ba3b740c6821504b23d1439b8423174100360108a730c52116405e831b12c200341b183610a82143c1d98eaf15660e8c399400d8c52258457a84590b320c04006865a817b0c6c4b086290b320d7c3a989f905a2074c18180bd001a15047c1802d042a12ac1164221838e323a0e6c221039911662ce83e70b95111e1698d40884f058c4e085c10ba510461cd8fe4881b0e6c1d2435393be27ac00d82cb0b3a14441a98d3b0bba0e9c291844509721042201c44d00e50f46182896303a50dee01a81d304150be60398f9107490abe5dc8a95209e0e82153c4831e910a1e1918a1e84b31c0412c8214830f061c43286271151096625b84ab1d761032037c671055e0f441b58ed106f60dd403788bd04b222ec33982f9116d01be1438799054e01bc13043d1855e096417c85950e410be6157879316510abe12c82f908060dec02683d1055e2ca2206c3950c52381c36a42af8ce2103405b809d02ba39f4739404b80f6012c157440d831202da0eac5a50b460b3c20f8e9703a90be612c82f9080716641e8c08d117d0be612c875112023ae402686710ea21d3468680b70f2e2dbc3768f5f090e02740ae89e11cfa39c212cc67101961bdc2d0802f03d628341ba82a512fe09620f5c5a10dee19a406587510ece1d341e882f91da207ac1db89391a190be62d080cb0ea23d0427842598f4e096417c89a6879716446598ef081271844049437186d61e74379879083ab16640ea40958c5e10043a982af0556391c14d81130b32168c361803b084e0a041b8809507961aa47b344018ea616940c487fa87d71c5423d871687970b342a189d1012a389401686b9066a257a053c73f014d0f263a88a02830b00ac0c242a5924e28aa12ac79304a90a1e3cc828685370a6c15241f18cea07c21e2c59d0c4500262928008800f149400343b98a4a1432063c525018d0ede292846a8193149406443b58a4a15fa1d2c54d115d0e862a488ae87373ec4457437da00a22ba1bbc463115d0dbe2ac88ae86cf157445740bb817622ba060c0c1115d0d0e2a288ae865f156c457432788ba22ba183c467115d0bf622c88ae85f711a445742f788c222ba178cd1b115d0b4e27188ae814f1d0405342d180160cba15bc03907350ac676b8f9e854f1e641bb42978c7615d213cc30d150104263b0810884cb1d4c47442578c5e0faa12ac23f126508ee3138a1684730b1c28f4069856e01a211bc2d90d0908d61db8400842f189c61e420b8bc225220f4c02b1f81077e1b38dec838718bc0e141db8b321e1a0d6c6330359070631982d083731e744ed40fd8e9203f20d5c2cb0e0905b62cc882282870b3415341378ea637aa09ac6ef0a7d04a61668e2e81e7168437d40e18dda216a057c69d04c902762cf84e8808700bc4604019803218cc02140738a8e22ba02cc6330086393c20140538a9e22ba021c1830db607046618ac6807b182c2ed402f825203cc0708053008622bc387802f00160ed42d384e5007a136445f85550aa622dc45c85890e8a016442e8be90f7e01cc09b40598dce014c07980e100b204a401780570e1e0ed42d384e51efa199c01e8043079622fc45b88af1172181426c85890e8a117c232800b032e02740578845058a04d4593813790e21d442784135808622bc422806b032e253c1c585690a5606e41fb8a2b1ec629fa04ec043115e22e44a7858909b204d4450856f07f6027409b40af8c7605b201ec8bf116e22e402188af0ede191c2c4875d06260c443ac88e50d163e5c41887bf10e20ae40398142805f014c07980e1025222e402c86e70e1e00bc01e806112260a7c3ca8dc905fa0c240a48fcb0aa2140c45b83d712b100f602188af0dce03cc02980e100b204a445c870f005e06ac0cb876f007a136445f88b7108a18142c482c50e8a255c03580af0ad214ac0dc887100da09bc4bc826d03af0ff463888f906860a5a0dcc043115e13641448751197e1e5c4418339061609c413982f1071e22d410b8c70815f) (q (ReplayFast.packedGroup 6 0xb3421f84ab09f21ad458b83cf07be123425e404b8ea220847cb80b700160624025827b028e081c0f3854b1cf5027e014867108ee3a0407e82df029e22dc04f8a971525027e41080fd003600a423b8e8100b639746e1821109da027c35a83f3091a110a07ec02900b611dc4388e8101fa01443b38069952e238c45b8b391126211445c88bd172601a4497826f039503f63a788210c66370c05b809f02fa2c3204fcb39145e21c2014c05b013e01841ce85210f2a287c01485070292065419784a30a020f5c0dd898301f906ee19c8d3707a5065604f805b143e052403080290f2a141c290839d1692141416983d701fa0f6c4c1409f813e055e1978551118206ec09540fd91b2232c5bc8f14813f016c0ca8b39055e03f4014876b0eda027c1468a270ce21cac3558157050a0a0416686211b2a04fc19883d713da021a198c01b0a061114604857a82af055c27f850307c21094142828105be05540d085f90eaa28a20abc0b702ae33b2157c05b032a00a4169876b0eda027c27f85030f4a19c4394871d07ae0f84212828502920a3c05d837d02aa04ec2fc8a971c96236c2d89056851f0e945dc83a084a318fc6004195832a0cbc460812b032a1544197820b918206ee26c89830ada0ce429980ab06010656031809f813e03f2095c9831fa2224a07ec7a50ed5027e4c9876c80fb0b4c17c82af09f9016e04f807d01fa2ab402d806109de0e74251891703ea027c556805b143e080c03e80fd0d4201841978551016607a437f80ab0cd6113426c853680b701f407e809f155a1a84078823f00b61d445a3852302e5016e02d8194823304f4556405b813e01f407e8aad0d4203c42518ffb0b4e3e5c02d407d813e2ab407e83250ac6159419787a500fa01841ce8251021f3a240ec81e904160a3c06383b7037501f607e809f064a1e943878647065e15440874009865e0ed45568565064a1e94198812b047e146403e838100120462198c5a71ca22db470f84651675043e5a188c11142224c26c856d0f122bcc29840fd813e08fc07e8e81021e02e445d88b70e42162c2d88149143d043e04f823f01fa3a0405c84a3021e1c847ea8285040305240dfc5b1116d065604f854d07ed043e04f823f01fa3a04251805b0e423e5c410841480b7027c00e83f71d0208fc2518565155a0cbc087833100b63fec2418e5d0c7a06540df8201060a34dc2a4c379018d03f604f823f155a0cbc07e8061073a15241e98579930615d646c88cb10fa1604447454995c20a1e19c824c81fb027c556823f01fa134c477828707ae13ec14281490a910a1e04f84a30352027c11f80fd09460a1c3a988210e9904f614281590279153611f8563155a043c2a6455d9182224c39889c710e103f604f823f0ac62ab407e84fb07e2002c09ec13d050915367db813d82be340a07ec09f065e08fc14380fd0a4600742518501027a0942143c7310d1d09461e9824d9306230209ec82109461d344fb8aad021e094402d8ffb1cba18c40df85f30be21f7c1ea40fd8a9a230204fc09f09362fb43b68063078e027c5f6876d0d2602e4192824d1a9a02dc3b18913027a04ec32280fd114222dc30388b8849b027c5f6876d0ce215741eb808717da1db468283c318320a1c126455d813e105e3b686930f4a0c9204fc09f0eda105c1ce8e8108ee1d44338855d082a02dc005874b13e6062432282cd009515763838f968ab706cc26f4415882a398220bc09f0eda19c474084770172001c20b80610aba35343a480b7122639ac50f86451b2a0524364855a8abb12440a2441791ce0f1c0288e6107ae105c6a64415817222ec45088bd1172295c20a89228ab72a5c4464417914221c44228e61145e01b420b414d829a16c22a4cfeb117514362ad855c813f1db42a4876b013e0e741e3850d0f49157644c8cd91135156e2b68983137e3efc66c888a8ab3394c585454f8ea63d522a6c56d171115264598254813f00a43b5876d0ce2027c46588ad11b2162c30d85b10292152204fc0290eda1dac3d2899300c60f1c3948671013e1d2405b8ced1226052409d88ef0d922a5c2d8864a813f00a43b6876b0f4a264c03183c70d56027a1e3c523078d00a64d980290f4915263d28ced1325151e3dc85028a8b0184225453f8cde3d041db43c998de1e4c35683ef0f6a25f42814233879231741ba8ae504662be21e3c57d09fe0f1c682452b85ee0be2292c0cb0dee050228fcb470f720a1228cc69301e20c943b28aad04ea397402d8d02890732c41fac8211b850a1e3a780611d020a1c3ca81851b2a19143648166813f018469f85031a0a002c2bc8167013d00a6351823f0f263d2412a86c50eda00a4015827d16e90f7e3a882ad1c060f7c08a87968543210c1628890837739447204007800e03220a1cac71d2e2084319829a819321141628892816313cc2b1801d0a4635342b0849f07de05ec0aa807b028606ec3a9863d0e5e39fa003c5190ac600a427482b30f02018448a839d000e13cc0aa850309060f9420f8fe506fe02840d180b105521d447f0868301920b7403940078a32158c030844b00ae13a43c0814907ea245401582b31b2a23bc0038e810d5211cc28183d70906147c44a8f150542226228fc2c310b911ce3a485de88970fa44eb40078a320fd40a784e90f0201841598835027e158c0a489150052) (ReplayFast.packedGroup 6 0x8ce004800718b224440aa8225065a052445c8db1148e19c42b6832f0ed9089675c8eb706d21ba207cc2d30dad0026004895b000d002643880f916fe002442290431105002645e8009116d088659086c10672088449d400981f20894170814f10ba22ec390878d010e052c0044225873e001a103c06b0f99080e4388b27108907ae17d805283cf12e41d080c1007503e607c81d903ce0cbc0f541ff96ca3f920f3c0f903cd07ae003832d05ae12a425285bb0eaa160c27841e7800e2c2c4c187711ad216ec2b1836c81f3001c18e82d7073e107407789cd094a276455680f907a20dec7fd8b810b76031c729897100e507663ff8882839b089411d41cb8ada2b020dfc8bb10e222e46ea8882810f162c04341bb974622ea0d1c06d1af9042e272835d0452042a0cac1d909690616193849482fb0d5c0ff415790de186c439414d8726367c1c841478b421d4c31981830ff504f61f5813c828b0bdc24a413f8ada0b4209ecc270e2d04a675c8eb7022608f2081c5990c5a04a2004ca3516421b046b68103001104ce44a88c51196231c6b38872825718b449f4127867a30ca08ec4b1076d043e60c82f8821708944cf40fd916e186c45040f9962e3c6a04fc09f112503de44989c310e103c62d3845f0ccd03b617b83a501c711ec0608e50817f18c4059c17d0bf1006616a8018815b03b407180a58a0630641d2405b85a6306c039400f851e140a004c1cd1275001e003800906120c8c63785630792003c2a2805b1d0202943c0814911261d9c26c80b9116e220c45088bd07b228c413888bb0d3e07ac45c868f0b1236c407c8b9304e61eb2052c89300120c8c05f800700120c2463785630792003c2a2805b1d02239c191876708de13641c788b7110622f4438824504d603dc3a282ef015a029a034c8b7110621c40d288ba80b7224c0048c6f06660c8c02d83250f4a0294034405b80120c8c02d80a5813e093202dc00f00b60b3c3c0800918de158c2a28061066a0c8c16984e70a061aa4153828f00e60dfc6ef854b1552028415481a3003d016e0048c6f06660c8c1e9805b064a1e9412680698d3e158c16982f700e60e942a581111ca23a8202dc00906460f4c6378563079215e40048c6f0ac6003c030832305a6139c28186a9054e01cc2b483d31dc5003e449800900b6003c59c87511d021d9c6378563079211bc1918309000e01a420983e901660294078869f168e151c0f5874b09ae02c427288b71172253c2c48845117a217452e811d182e1f1c40187bb06b63052078c00900b6003c637856307923a0403480b3014a1d9c19187211672211445b88bd110622ec03582410b1628c426c87450266092413982eb0f96001422885968167053c0d688e2814b00241848c6f0ac60f240078e8100b622f403483e90ea21d9c2378007173e02945a385470e962174058c2cd09f102961c78245173e0e4445d8845116e162c518811d014713643a2807d82663af2034c00900b6003c59c87511d021d9c3b7828918de158c1e4846f0612001c05c85230ac204b403e8645116e028c05286470d3e160c2d4852509ae22e4272894f0b12211445e88a114ba305c03440a58e4239841eb8d4d13a61052051c8bd173e217203ec2cd0161003e0078009064601f2007c00918de003c1f4805b0ac60c8c169850305f20bdc1938ffb0a9e40d204fcfd11181021e33d814c801f002463783230a46003c03ec12b1181003e2b182d3001e14ac27f40698f8e0e3408e87bb06b61c5441983fb100222d202dc00906460fda014c8ad0c36232a007c2d300fa13fa004c00700b600a40048061073a148412a82850f2a052428380691d02021c55685650946140448b83d703ea053c0598305013e049c77f8587014616cc00788c710be10cc0cf40878012018412a805b0f2a01a4740814f050a0524290876d0a0a19c41eb85b7116d01a600487950052018412a82850a0e0e7419281bb00d20cbc55685650ac61d843d2810f11a2260c052400980520c9402d8087155a158c251823f0ec2002426986d7003603c474087511f2e18fc28f8203027a03f408584f5089103f66b184b101f904f62688ddd01fb1bf433540f182ae021a004c087047e2ab409e8029010e0c943b080f1155a3fec2d3800907ee027e05986ff087100260148087064a1d8407880091ff5021e014876d09362fb4338869f00c601a40438751050a0a045a38149059a141c310809f117236c445b409f8b521d9c37b853e810f01a4014849b00c61db43388bed013e140c1eb8917010d01a620b802880973d044fd402980b600a4740847700960184290806909463f4c280406980c215140a2876c809700a423b8e81009601a4390828505020524166814f01fa128c7ea81be81fb00a423b8e8100d2012c14082cd029e0a140a4872100b6104c3b5876d030a188459c86b51b2a04fc23784911f2e141426b80fd152e04662d88e1c81fb1d442ea8b2b0f061fd4032851319d608d47304069809600a423b8e8100b6046404f876d00d2140a04fc24f016d01a61f4813d0d69012e014847700b6012c5568563094613ec27b80691d02134c7cb801b10420942034c0290096128c02884771d021d9c43883f500d1012e014876d08ee027c07e80291d0219c404f8233009622ec44988b910ba183c45e40fd8eda08cc025876b1d02))))) (q (q (q (ReplayFast.packedGroup 6 0x22e38d808a82e3294432d41098212220c7ad835110e205c45d88b0a82e304241538883000a02144f3846f05a60fbc1b78d4d02e219c43ad830f061a20743ac417187de0b4c1b785030a2213f44d480c3087a06147fd410991060014084898306a221c458589830ee20b2c5c086b313ce11bc1f789df024635342a8875d05ce14d4250827882470b2c5c089e707de1acc0918efb099a0d4a096c3ef07ce171c8194109825a1d54002838511062fc445c86d102120d742cd814d85a61d32084c12d000a0e14084859b17fd04b606d800482470b2c31a83c50429036e16582d317021acc4f383ef06de140c6a685111df5035e17a886481a70cf4452862710c1022e61a8878810b0b2c013832b01ce2f041314067869e218a00bc6c71aed001613988c1000a005c4618895110a3fdc4ae897700ce35bc4a881f908fe343a00bc005002e221c44b903712ee019c62a8d6f130606d200bc0050c0a1624566888306fa005c15a406786821f9200bc893013e1f92002c273116e005c03388d3111e21f42c4860504d6048c3a28869159a137426c84db029a05c450d80050fb21fac6fc894b1aa619c4046868b073e1eec184875d01a60bca033c01700ce2c2c4c187710cc5019e00b83a305ae220c45c8bf105a61d5436883931175005e45b88b9002e2302032c6810bfa26f43ad401791061814122879f0b122b341da808d0ce2091416985890c0a0ffc68a879f15920b2c02b837d0f161f2c3d9830f0f6e20643ae84c50aa2036c06b83b7002e22846a683fb15d9005e2098b49108a0214045806500ce005c1548809032e04b21dbc3391d861ddc2b484b8825b05a46558aa7025a31c21dac6050b122b343e043a39106230445c885d123221c21c9c8b707460c241c943a398aa1d743ad847f10e220740698ac4873f0b5c254827f06da0bdc531439389521d321c8ce4b05960e3c1bfc37f116d0e3e2c18b471ff63da21bfcd9911750d261a4837e871b091c0448c6302790d5645d867511790c6618c8afc842f15a41ab40d586aa3342044c51d0486004404480d50eba035c06d8238839b213439e84d90ada01ac0fe8987071902264c28011042e02243de846111ea1dd461581cc811315dc044438d895e1f321c1c84d03fa21e2121c68904861d6c0fd8b7a842f1a1c260875908fa085a1c0c599088d0dfe73a822b0f9101c62c9843680631364018856f00e229bc28b851b07810df62bb8baa86f70dbc1f782f709021252090c25f0f3a06e4090906b05b90d764668877114e0054431422d804218a422c8961081608b21adc51b11010d5e3ac864d0aa2100a1a7c8a71a86212a19ec6130c2221620e7c6e5039d04060808307931635543dd405381c6014c18383a2866f0d9c01643358d7a24b2199c36706de00b2198cf43121101361af82fe800f001c026432f800e2842196c0071ced08de003823680eb001c03a4325800e389a191c0070ef90c7600387228637001c3924315800e24da189c0071c250bee0038a5e85d7001c27542d5800e3c5a168c0071ecd0abe0038aba854f001c3d04295800e1e8a148c00710f50a3e003889c851b001c3d3427b800e213a139c007117d09c600388aa84cf001c19b4261800e1ac212ac00710cd094634685ee849f1dcc6c5875884370b4c071821b049b118c1d2421b81da038c18d830081db0dbc34a80ec829b142c55340fb8c0a36943cf8589159a086c07d834b0fca1ebc0a6421b8c0a16241ff8da5056a00cc18987f104361d72122c23f04830c3c669423f98aa18142c483ff0f3e1e2c5ca8cd0840f081c4c1423d8f76113c3e2815a84771bb43ce83bc846b08d43a18714846b1f0c4188af70fde2b9c371422b8d0e3552114c87303fb15b459341f788ba23220c9c671011a168437286690cce073c3178be5141e064a0e7c66904ce1cd4115826081ef2c2c4c1877101ed05de26c856d1616261c40f84af0dbd040628d84d9045213944c14023807e2964340875b1622185c011403f94b21a043ad80dd1622185c73a855302021ef401f857303f9040652c855316221a0430b81fb03ee354c48387150e7e1d042c6810103fa1f2c3f38bd10fc6115435f8291052a1dc429c403f8f7a324c3f0826b06a2374c1ab81b302ed008e06e8681024a1d042c5858f020207f43ea87cf0ff21fa42ab8023039e0c541a8803f173505f61a8810102f9067e52c86810eb6037473a8c350aa6067c64987bb069215cc3e3419f8c2e07ec12185b70e32067c20c880484530834108c4c31615049606e81250b61083628d84d913062c2c40f83f904521b7a0fec8f508c2265461b40e381762c04071408981121dda03ec5b31c8607f403e413184be18c44fa410990ba21c445d88c10c0622e203bca970705002657988a0800f001c4b68008809f1cec02781308013042400380090a7601dc16582b1000e01dc165894d1aba2ab4108820d09460cb43cd8c25069e1d3c7aa89b10c9220841424109800e002416b8077800e25346ae80770211002600488c084670084291400988ee002445e416182da3502004c8b70012001c4888161029228c445d41618466058445b4233801223dc00340d99d8603620b0c009000e24441968233046a001c4888149065a22e45d88589120e19c40b0876c846b0b2c11a8ec3020e33bc75842358b42141c357804b0c41) (ReplayFast.packedGroup 6 0x5240b381ed192630d408a4071800a03ac05f80710382026c489891683830014038819701d602fc323817d1182022e04580050baa221401f886a80e30a2c3a9850903be0db437c802b08b619ac67c81e30f0201c20bec0050baa23740be888a837f1c3c05f8647010206fc00240eb81020014075870f017e191c0dfc5d50357228410688c0822b22b443485d910a102fe0408005017e045455f85510ece168416986d71fb22b0c35e83231a99060644f88dd1dc2232a08ac767022a19c43ad8309000a0b4c6d186d7035505f60a18878822b001408a838b0ece02fc04080b9030205f435e85bd0c3e29643408c371aee1d6c23c80dd19262fc44604181800a049e079836c817f06fc05f8767024d02fe00280810dca0b4c05f8b010d2e018c1b385031a0a3e641e18bc908e102fe37285a10cce19a42348c2f017e11c47fd8181069a2f220dfc081000a1b940a3817d1602018c1b38d3d078d05f62d080f30cd211a4283894500c625047fd41478dca1684145846a828709ac0be41158596045422e80d8810300140108080812319c46f087570d0219a47898879038e09ac176408181020244172413782ee237208dc9350cc10166166863302862b1c65a8eb70306051c4af86830e16044c02c8325085e1452048c09100420012048c0050102024408d80d10ece026e44188bd184208ac17187590aaa21c410188450f7a09ac04d411b835a242c0c482cb0235024600280210122034409b808104ad02460408091037e098209bc0910102001401082d304c21b5c06881aa8123070409b8081000a0084046809104c6072c11142638ea60b2c10480b70e9a2b4c3964091826e06ac16981c1000a008409b8081059608241318f69167a3fec18484cf1e7a0ddc04842638a120db417e83e9098e0dbc24a425784460e0c0f5cc3503d5088e44788cb11ba214443e84d914b208ac28e806d04d62c9c2898555189a0a4c6108c5683d720fc0fe886a838306fc09b81ab9182220c422904310e103ce16985a100560dbc079411585961d4c22e8ec3035636a46778cbb031200ec1788079022a07aa0dfc0050b4207043a98081004207d40df42098ea6138a0fac8c1110630d445e41bf85a60e3a09bc081000a04dc06841859bc21a0461a88ca826f0b6406c84070ea62a9415d80211b461e0418483291b2a099459e41358b32381a083c183059a025204dc56b1df2246a040c09b010200bc00280211bcd026e040802f000a0084046809b01a21d9c43888b70eb2220c13588bb0406149c5c8409b800a020403786250dda026a040c081020e00140108127036e0fda093c883052a001444981931add041e0408295000a00846f380b58ea618bc2d086e50a8614f45d981370312101475f80b71ff610a421185008103001404080d11106211405a9043118102d600288710103008431780810612250c3ad84cd0ce2023437283a68103020431782cb08021d4c010895f0e5a3cf409a809182ce0824083408183aa095a038c2cd00f50016139809100e207d40028767117222f44498883108a08ac4bb830b0aaa2ce46108127030a098c3dd4071816a02440248081000a1d9c45c88bd110622840df887104d601c20dfc2cb04462e041f789e6816b02040fa8091000a1d9c1f688b9117a220c42280b5044621c413581bf054609a442e422385961d444858b8102d2402c63f89df1371020600287670122220c03288b9116e02044384065917222f403288b683eb09cc002827905e6088c12281f4861f0fb40308521180e141405b89df175a35ca111c091044609e432182f3000a1d9c44182f510e209ac45c88bd00e2228217ac2d916b202dc3a883c50e99088e16c822305e7001404882790ece0b9417982e701250bce06882e79216269c03089fd1ed109e604882790c2a0b9644188bd11263b8445b42798c2a0a7c002876704f2024a171c9351179024e45b88a111721624049887084f30b6c3a8836b134e2c3c20f891306da0e741f2830914c2023a122c751042902461398005005e0244002810d837e1d9a048c10d0c02024412287ab01a509160868091123e06e645c861310b904360dc8005005e0914002876700ae22e44228883112604344bb830b0aaa061445d898b0796098e4a787c6848b06e40488005005e1d9c0df8751078a0b3c7738215859e1e041ce806102ba0c9469880b703f3140c1f3841e837306e40fc8613117107e6048838510b906e645c81b901220014017876703f206fe26c81be83f31e741c2802f05961d441b5890b0dd605a4381818f131e2d6435e863512f506e60488385000a00bc3b381b901a221c41ae859111e607e20dcc385121606e42a587790f010246002802f0122379a0fcc86b1102024e26c80928123024445c41b5861e1d7a048c38b000a00bc54b808d0ece02440fc8e4b0eb2154c2aa875b02420c343df81b505c60b943a2859309c214b432988c519c6218a0fcc1f90c0a22da0fcc25f05ae0014048879d071600bc54b808d0ece1d642a985550eb60c241d5833902420c343df81b5916e06fc2ad887082432214084cacd1925024601782cb0122392c1bf4091934e0dac165879d0f522604090836d09e6024424f4005918222e40848005117a1b1c58e4185867e356a002c8c1117200140848295163a1af4368892d1175042613981091181)) (q (ReplayFast.packedGroup 6 0xb4c1c8839d0f021d1c18489430a0e1d6c338848f00e9032e00282b3070a230406584f306da0dbc07985231a9a043c2b340f386da0dbc279825f07d2140c07f827d037a05ec0798ffa81ff13cc1b6836f07d2140c25580f3864e0be2065c00505660aec279839d0f020db4184832902aa0dbc3ad8d4d0ce2023460c83e51c2e0edc20f874712d1030e42e82bd10e102f643882bf1089027e42e82c71089020645c823f118100de1ca828b019500c60188209016d00c61658160800b09cc07980bd000a027c3b3803700621664040867100de0e540578f2101863e741c4833b04d60c2c4bb87e517d60bb417789910a5e32cc3a287bb0f8a04e205ec0050062027c05e80f3806e189205ec67100de02f2072c2950da60e5a065c103072a29ec30a831309220074016842b0426299204fc037013e1892054c62d02c624a4505409f815200c40028671072a00dc42e809f0eae329a04fc8bd013e2e7c44940a9806e1894002803114e618a409a8081006e19c41ca8295072d026e1c188dc8123140c27f85c7128d00de0408031000a076c1c58091006e19c43ac875b0aa215542a9885d11062284184830d0f621f5c0548d73016e03fc281403781220204018800503b60e2c04d80370eb21d6c2a885550aa6217444188a106120c343d887d7015235cc05b812d0a0502a60288061108a047c11c40378152020401b8031000a076c2cc806f015e0d52061c6870cfa2352057c0cb0dee19a40f781168153024401b81f48137024401b8031000a16642e6815d03ea00c441380048123020401b8031000a1d9c16980a90eb21d6c2a883090122026c2e185c50a063cf40318c7f03b1026e0488037010200c400280a90eb21d6c18485510ece026c0ae8d731e7a018c50581d88137026c24883e70b9240ca04dc2d31a99024601b80810062001405487590eb60c242a8876701360244057815d1e7a0762057c2d3025a3532054c7670ce2026c04880a902ba030c1f789451eae0762054c767025a076404ec767054e0b4c04289e706de158428180610465024616985990b9a172c22c865b02ca05741f7809081370b4c0798943013602a4096892b1ae617a40318941013902a6169855f01520cdc281409b85a616642e684590cb602bc0ae80919ff60d9c8128dca811721a431388ac80ff18a42cc8434806f00c40028a73128618a409a802d00c635cc69d81db0b32020401b874f0f3a038415b818c806f0014040803114e6250c3148135005a018c6b980b70b3200dc33887590aa210b43a6403780d229cc4a18629026a00b40318d731a76076c812862908b202dc09a8a73005a018c29184ff01ca3f9403f8037006a08b4038c6bd16162302034ca73128618a409a802d00c635cc05b83670502356427f403180d200c46f340698116020404880710ece00c40468005167a1d6418480dd0aa622f4441885d117622dc04d8c210f1a1efc0a584df00d1022e040809100620b5c0468b3d0eb20c242a884a5011504862aa81b4812302040028071020223bc1c5876700620234048875b0612026c45b88bb0b0221c2080c28b047501c6018808d010201c405c8b3d0eb2037408082d5154607cc3608a35062a35dc38985291e0d0406040807100622cf418480050202368c09087530596026c03d82251a750486038825682030b4c0388081006202343ac855101173f4c6a64071811601c43878031011a020400285d50eb215543ad8aa3024235bc18688910202227a090c88f10fe03ae09f8311060d022e0388031011a02043ad8aa311fa022c59a80d58aa20b4c20d8b4c8117022c18580bf9122186c44a4071810201c447780eb07161c3c018808d000a17543ac85550aa602443ad8309061a026c3dd857501aa084405f40eb8e1e01c404088ef006202341c580050eb61d64048830901ba0c3404d8da301d6232c46c887d068a2d546a981a508fa052c3c240eb806202343ac80050baa02fc075896681371d4c1ce809a822b24741cc4071806202343ad83091b4601c2075c58b024902fe0a18876813723bc1658f3d1a760524028809b1aa6228c42f85d9108d026e453884b0bb2218a048c08d11fa1d6c06e8889110a162c26a812080e3020400e8031000a0b5c318825f02623bbc0e28169029201c446588ad0e4e2362038c031010201c40458dd302ad022e440861b110901c60388dd310ee354c43940719112354c44240318116001437b874f0136168404080310c8a17dc0a08e8f122d00c6040809b01720014038808b01d61bdc3b780bf157e154c2aa85a10c8e17540cb80b100622c8c0488d6f184221b413582348063020404d80b9000a01c404580eb017e2afc2a985550baa21fc6f0835b110a307c26c88e50f7609243ee880d10d637dc5928031172503ae37b8abf0b42231c0f9806f0121022e04d807101160604447408b8102026c05f80050c8e17540758c350116045442a408b800a026c04085d50c8e02fc03880eb032e04a404540eb841a22a204dc02f037d01c6075808100e2191400285a101361d3c37b85250bee05041918e8f055e124c6a6409b81d602fc323809b02fa06143ad830902ce368c1114167830a1d6c1848da303d504560cf8884813703ac04080710c8a00141c580bf0c8e17543a982cb08023da40288061168604dc11581850eb21d6c2aa830904fe) (ReplayFast.packedGroup 6 0x1401c83630d4a0d8c1e2839d06de05d203dc2db02c62854773406f861e00e6139807b007201bc02b807f00b2230203fc061059e1e041ce88350a0e0c2409d875d0eb611cc2a88671011a140c60c821880f7001401c806f11de006414a806105a601ec0428d4d00fe0f5c60c819300e60e943ac856901c62d547ca80d520d102162a8836706de23f401680e303d101fe32082d300c20a546a6875518321d3403983a51a8e38c408882dd095a110203dc061000a0b3c1ce88350612007c4dd406f918201bc02c8005073a0c24695807594c21512037c065000900962c5875901ba00141708b4d09aa2b3401287c31926204c3f683471386271c1df81b30db2056a032c06105a614845a4850106ce0dbc1f0802d1f6e05641cd81e8807300e4139403b827e0c1a01cc8c1007600e402cc01901ed00ee14f8019052a001401d89130f020e741848d2b0eb6045433881b10d7a1a3a01cc03904e500ee16d8631158e3adc0ea829a803f038c00f403985b600144898d11061234ac07689ba804f055441b401f83c219942d48d2b0d2a123a00cce3b0009004e26a80dd0211001600282b30032007c1258e8500f60064013801305c9009e00f8019000a0a3c162827a8027004c017808d000a006400f81251d06162c15980270542186c0184027800a007c00c8013005e3a0c2c58e8504960acc0d681170c0a00c200fc0050032009c08f88ed003e004c122839d00de2b4a013c615003f007c01380050032047c00c82e4804f001400f8013005e01d400c8625023d007e00f8005003204a401c869916461a040134039802600bc00f8005003204a40468027800a00643128128803f0a7c00c801312261e041ce82d1064a35346a380b08033001400c809f003e006400980050566018475680c3016e0c3c03089a712160f1401382f5083e0fbc048848507aa17ac0c78039081d007e00c801305ce01fa00cc019003e1854079401f803203cc009801f0202065c15d891304e602e40098767110622f445b868114b21d6c09085510aa635341eb81dc803f0064002801f11c600ec06580950b7e3ed42c48681000a025415980308077006400987670576024a018cd970eb5007e009802f021a006600980190f5200141598daf17020db400f891f0261007e1398013003236bc3d480648033004c00c8daf0c2a0194139401982fe1d4455283710075004e0028031003223b412582b300c21e041ce820f064a099c0748013061e3ab400f80b70141004e00280310032092c4768061023e004c1598835010a191402c4085800a00c400c88ed04960e743c0820f04ce03a41928061023e0acc2908a5b0a0a10ec02cc40101cd0066002803100323a14159805900f7058c4e5891f17820bac22b8063003a3fec4f2826680b3001401880191d0a0acc2798123002602040c18eb91d6e016419c86830ea6044c03d8e031ff6102c3bb8cb5050209942b482d1064a11b428680728103048c18d82c506390066002803109d200c4009808103aa1d4c00c81831d723adc34183b10bfe102c7c383cd0f020e74192808e810300c430a8273010202b2041c60b1d65009e4f38027204900c60418005013e09cc00282b30106004c01880610506059475681f5010a030c04e83ef204902160098083000a0acc05e8031054e23043218f5b11060d4443883c5073a02146c2865a8063004c0418005056602f432280610062030c2008f68817b0184068830f0a42368c3c0823712860ca46ca844b05560a1c1b74083810609cc0098103017a07d406c41038026076206cc28b024d020e05e88c1000a0acc0818eb91d960da406c80830412148c70181728107004c05e88c10a12125c14481970716001404182c90fee220c45e8c2d06fa00ca06cceb9067214240c1849c817b001406c80bd01b2004c1538005056604b40188bc1010a250c098c523139613cc28883ef093e05c2096c91f0061036630a803185f6004e002803109d2004c018807f81860012009c005006202f4009807f01b209cc0a3808d15a6368a08ac48b0912353206cc031000a034405e40c98dde132439b409585220afc13d40318026001401882b30192092c5038057000a00c415980130192092c030839d0f0220d416883250016062404a847307e23532064c631020e060c75c8eb70d0633ec089822f03aa3812018c013000a0acc5c0803114e6279a018c013000a09cc06482b3006203241598b810ea603645528061073a1e047b483090a0e3d0476c80750eb503260c185091c8e0a2c08a401380260324274800482530a3c15c8290824b211c1628894824727c444f411790920b1444b40c9802600140648117023f0a3c1618254822f004c06480e7800a092c1598061073a1e04107832504ce039c08b830f042a3ab400f8749014307e40504117800a092c1ce8781064a0b4403082b3010220d4169800b0315032613980c913d60202064c013000a27ac05680c8821f0b1442240ad800a0acc27981b7073a1e04168832502be02b40164013802609ca07fc85f058e211a065c849057e21d202fc869058e2142009c0cb0746032c3878197070a03cc460805701a2017c04188b9116e21c433188a10d1e369455b84a7002503ce05e80048197032c04080098246230402b80091171020645b888304820202065c0db000a032c04f80cb000a))) (q (q (ReplayFast.packedGroup 6 0x1040468a97000e2cf418480131cba052408c401380820e2c0094041803e00140008767004e005402080770eb21d6c2a985550612020c0a4850718ba0bfc04088730672211c42f88c3112a05bc0d14081802a0014170808106221efc403894b1596104c16040839cba0dd43a88adb1b25020642b889717d2324a03bc01f05c5010600f800500021d9c170838b062e25ac1b28adb0632243c470846f05c61d643ad808f0aaa05aa009c08d004e00540028001000e2dfc3ad87670eb215542a982e10026324c42f88c310e605bc0cc401f800200bc0468027000a001c3ad83090ece1d642aa8553152e007c1008e5c803f00bc046875b000a0b841c58c93159a22da000c095003e2a5c0468027002a00141708077010202143ac875b0b62154c2aa8309062205243dd87bf050a16bc4038051010621a4469885111b2052c30c84df047a2fec00080411a860f72041c083027e233204ac005003e2a5c0468027002a0b8416980770eb21d6c2a880dd010a0c4404a85af0b6200c426a83d705be1efc3e18d4d0512201c001841302960f7400083ba812b2a5c04688c311962314795821714d90216009889480ef001400f80270716017403b8013952e023400282e10eb2004c3ad407d81ba324a00fc2fb0e1e00143238027003e019403e808481271a5414c40838ae60ad203ec083004e001403e875d0612082a03ec555116e2174460878917d20ad2032c2d301da038c69583050602141c72e827f053a147a00fc027000a01743aa801f00a70054101856d1181007e0028b47062e005416980e3003e014c3dc81fe80bb0c5c02685071e79009e02e876700ca065c0138a970eb201e445b402780ba024c0328197000a00bc01388b7002a1d9c74287590aaa154c03e85891092233c4e2889710ea01ac60f80a680fb1d9c3ac80798aaa154c2d88acd0145009e01782cd004e02c41ba87510b4e0ab419780790dfd0176049805d012a1572001c7590eb6037400a8acd03ba16c403e87bf1d7a148c403800308260f7204ac05d00ca0b3454b8031116d017617d8647012601940cb80150e1e018404180951d0a1d642a98555010a1d6c02e8311119621f43df858909b21f6c492409580ca0b34509808e81270014077814900ca023e45b894b1171020654b88cb118a3cac127407d8eb2154440b4065926a0234032802f117901960cb8015000a0b84032807d109a233c4638e870cc2073416280fa80fb019400a807d0102043c041407d80ca02343238197002a0204042807d0106017443e8851164e01b428e84d90ad615bc2eb851304da09bc0eb405d81f60172041c015113e21040fe8082810b00544e2817711a501f603280810512020c04680050c8e065c00a82e1010a232c428851d09b21a34345858911ca253c03587451062042c06687e504a21efc03e88f5100e0f741fd8226810b065c07d88b68107005400282e1113e210444a88970ae2369428e82068103023400282750ce2005418b82d7139a0db448784a5095212ac66283e508be03c41ea87551562037a03dcad50fa101960468671032e00540028061119e231c7438065010203ec44d406585a60c5c16b89cd06da107448784a906de12ac2338ed303ce0f945b3406185a6001400a827501da038c695836d005a0c0403183671509005600a827280bb15b47ca40598e9e168437b892709e100e604180d6803315cc1a4401580ba005403080650032166401c875b061201646b988c1016e370a037c0f7118100e6338801500321664187806500ba01bc01c805906aa02bc460401980ca017400c806f11da00542ea8039029e015c03d88b70eb61d6442e8893117a0c242a980dd00b228dc18884d90492287c3de8149105a1e3410e86e280f700e4171406580c2005400282d300ca166403f850300f60fbc2e48fb680ff0dbc1b383591f6d01ee169806109fe140c0ba83e71a2235cc04b841080cb006401c805d00de0014032876705a6018400a807b018201d43ad87590612154450f85030a0e30641c3854b00e501ee0f4833305a60292037c01500720b6c2da806e80eb19c40fb872080bb00545038005002a01ec00c8039051a0e7402e80571a560c2403a807e80f707544898d4080bb0dd43a88253141a072425d401580f60174042830f10ba21c400a88b8810b001400c803900f6017404288e30126104c45b885d112622f417188b9093208c2042c76711821d54047809105f5017603d806100720064002861505d23dfc0db89131b92055433887211a56024c08a82f706de01740a2407b800a0b3c3c0839d063e01ec04a8d951b9a021204ac005073a0c841848039061e0f1432189ab0cb5021601c82fa80f71e0401c816300df0b8c174405d87ca103201cc00500ba01ec01c802f000e018403780e1105229cc2878fb680df22e402e830f000a01ec01c802f000e21c442e8015802a228202ec273007200bc04682e90eb60c2450f8149116e217421088ba807309cc4608039010a16643148e0700ba01bc002807b00320394352836300b102462cd81911a6613c2042c05d0072006414a8085011e0cd45854085800a0f141b186a5073a0c24530817480bb01bc002803900f6006404285990c52381c07286910d660c8405d805d1ae6319a042c039003200140428755011e007c17889b8811f224c4588f32810b) (ReplayFast.packedGroup 6 0x17941bd4013815219c41ca400f8006004c0078052802700140008013090e19c434d8c7f0eb2005c05d8551049900260ed859911f618a434886e503de2ff424386670bf22c14478811c8007000400280030012009401e907700662b64158403d804a000c00282e111a63e6c46c88dd084e1d643ad890d0c9e28046bb8df480673cbc83081f11c590096004800300020054002802511a6214443e88dd0eaa26e428e806d09ae00cc2eb851319d601ac3a0826d04de0ff463888f90d9600f2012c009000600040028755137200cc012856d0c1900ce1788d3303c206440bc803315b234ac1c340338b361a6c24740179a5600ca004c8c10006005c0008005201a394c2b48b0b00120b4c18b8ce51a763cf44f38ec902ba011c1b7832700e5005e00b88c080670c0417f80bb135d005e45c8003000200cc449899900023d6c1a588bd002e1b1c01f898500820e3442e40418512065c48f8045114100ce0028ad90045002644980411172302401940038006230400480418e622c2a004c2d30006002444988b9006700141708999037622ec398878917ae15a42c88a231bae0d5c01987b30cfe1fb4409821e807f0054422402b80560594696403b82c618dc12c89cf20e5000e0008005136e000c0008009000a00ec14a8071125900ee16980e301da0a544968a7f06e63942013c295125a32a44384009800200140138053000a0004004802785a6036c3aa814d0b82144403f8502804b00040028ad90006008e0028965062e005479e82cb06be3b243bc8cbb0551000e3aa8090800309cc00280030002008c01380070ece005401d8b3d061200fc0cb82df1cba05b4140850707a2370c03182ff004a02da01fc8b7000a00040018023004e0234003801500763a143ac87670aa62cf406e80790e7e1d042c588d51096226443b8b270a3a09241888c8d0ade1f2201dc005000600040118027000e02343b3801506ca323c0e38759117622dc101858b0a52194a013c74f0ece168402c86f709e20cb42298839004b0de41dc402380061d9c0008015000a00bc408808d000e1d6445b88bb1b32162c16f819700f1004e18b82f103c2199456d834313f6173a007c005062e00543a982cb1029000e0098001000a0b84001808d001e008c013838b004a00fc3ac8b3d119623642aa85530b160422012c7530049009e011800f0006023400980010baa005400282e10eb22cf42aa8553004e0c443de87bb007621a442888d911ba28dc26c851d00d6287201dc015003204fc3308176804b0054002831705963cf41af89a10a0e2862011c023001f000c0468013002a00ec0078b3d0612009416f8e5d026636640a488d51096236444c88630ffa261411840258006004c00a803b001e2dfc4608b3d011a22dc00288bb0442009443c400f800a02340008a67001d00ee001819705a60172018c2d3059a003c6a0872d06de34aa001c0130002175400a800505c2191c001803b0082012c5bf803f0eb221a4465885111ba21f42aa85530a3a13643ad824900d6018464980a707160b7c018406183f625546bb404b800a168400a875309e207840c482090096265c13b882e807f004c00085d5002a026c01f8229108d00fe00a8b7f033e00fc4294041802600042ea8015000a0b84743811b026e1a1c340868901fe211c73a81fd161601ac36787110f92318c103403b8006008e00088c113060ce475c80528007001400085a1002603e4169803b00061d642a8875b06120104153802311810106002801505be397428383e3096a19bc17b829880471684002801512ca121c0f3832d0ad22c0c25d8b770eee2cc45414003800203e400a80050082065c009803b05a616842ea88c10eb21d6c2a88309004622dc00184131a9a148c191805b16063b02001c75b06221d6406e80150006135442288710e822d4a001c7bf03ba2f7c0014023802a3a1444a886d0046226a020c28b090d00ee2d082d301f219c403a848719be030401d836f06ce34ac0ca802c8077079c1d2898d05ee29fa013c857112a009c44c40138082023400980610eb202043ad80dd116e217445d88931182021c01d4081800a0004020808d0026005403087590aa2003c16f837e801f0b4c3a98d411eaa20842d1839b001d01ee09f817680cb005444f884103fa21b2030c06100820234009875b11fa155445d889301d62302030c2d3032e010402ec08d117622dc3ac8b4d0b1611f400140418002004c020801b0c8e1c3c2ea82950356168400280150c5e02d40e782df01250106009801b0002150c029401b800a018403240138002004c00f808d07160014170875b11fa037402080130002007c00a88fd0aa2006c002831705a6017403d83390b9e0d8404085231a9a016c1eb85691e3d02063178e470386132c203850f1b42111203dc0050002007c02e82d3002a23f42a8808d062e23fc647850703de0a1402880771a9a0f5c0338ff901aa211c42f89a51145019e00a884b10ee01b40334077818218bc72383b31eca10141cd40418aa6217445b88bb004f021c649401f800a0c5c00a863106da097c14580c90b9e01ec1804013800a0c5c38780010baa191c2d086e512ca3d0c009805d003e19c4580875900c61544142890f0436143c2598e470355007e7a182a5124e173c48780630661004e14b8146800300040138005003e)) (q (ReplayFast.packedGroup 5 0x1554649400f897e02dc0ae80590d3641c463f400d84e60014001800f000e00340098767117a004445c87091175004e00280010076005c00080051a560fbc18480130eba1d2c2888a20802f00140008003000e005416f802b0ece299472e806302ba005c1e88549008d005e3b382ff060207940238035018d004e0008005061234ac3ae83ef0d4a1b742a889df1a99003e0068003005e0014000859b0ece0a3402b800f117a224c60f822b19aa1ef401f84d900d60044438856b00da22e46848a75081204f2008c0030ece0054101400f86ea1d441298a0d09e21bfc0888f22801b00040028ad900060d94647800d03a2003c00382b0801f0d944b583170b362b6c278800f054a1bfc3bd81050de9003e2cd831715b613c463f867908590036001879d005e00141b28c8f12d6000400a8ad5062e0ebc4e4825d15c6074c142806316e900260028ad9062e008400a862914e6002409a802d00c600346b982850b9202dc0d4400384e6000c1598001002a00140078011002616d45bf824b009600ca009c0030566000400a80050026000c008800f000200540028ad900be2dfc01185588023000400a8005002e2b64008838116fd005e1598001002a0014009c24b1d0a058c4e58bc11a5a144418483ef1359004600282b3002a0c5c56c89b516fe0d7c764804d004632ec78081d2801f000c0008015000a00ec04f40038032005c00780150002000c2d68021004a00dc01e8cd50026214443488dd115a091c3fe822b183e00440ce812f0f7e1f6c0a8401399aa004c01388d4807b005400282e11132210442b8891007a226a012c0210b3200540028629007629cc01281351a5600b43a98063050a0524020885110d222b40cd8169018a17ec2a08ab112410106314813514e600b4067870f002a195c2ea889302ee009e09f83071316336a00cc003000a00040ed838b002e003c00a82e10042006442888d910d222b401388dd007b08ac57789ff048601f200cc0010006008400281db0716005c00780150cae0b8401381cd19b2005400c884a8067076c18b875305960d7c6728d3b1e7a00ac4d08cef02ba3ac45a581e507520c0c08280c6804f00143148a73026a00b46728052802f230400b80030002003c1c08025112622f44388d671175009600a80050c5200ec539813505be34ac01680630501005e46080030002076c0108069002d00664318089114d005e00a88a1117a2114044885c801f003c460401399aa0062007c0010006003c00980150096019466a80170136006660f8018802f012c0134013800a166400a804b029a004c16f802b002e0c840318a64802f166463f8a0b005a) (q (ReplayFast.packedGroup 4 0x1eec03d8028802700545a1870f000617543238177008500460038003020e01ba007c0070006041c07b80428017001c00d88fd000e0014001801b006202342a8800f0eb60c240018005000e0b4c00d8031001603042a080010c02005414a852300b6152c16e84b716320e1c059825b03c9003e00382d3000600043008005052a1d6c184800b0182150400784ff05020a142818431035e1cea007c2d3000600144108063029a003c0af8155005a0e6c19384ce801f000c00280c10a820004300827f00ee17cc0d3804e8017258c180898d0741001e00f800380060004003800b001e012407a8038801f000c0008005007606e2006c0630a221acc32d400b800600043008015000a166c505832100c629943d5803917fe034a003c0030002001456c81b88007000402a88b680030054005827b00060004002800d097e1d3c01080b7001e09c4095815d000e0954148806d00220b7c76282828023000c0008005001a12fc00a800b04f6003c003829100da02dc3a780210256095413883171d8a35ca005c0030002001400684bf0e9e008405b812b001e002c00b801306120d543ad400b80020034002800300421d3c25f80b70256003c003800b09ae1d9c170838b062e25ac1b288111ae602ac5728e5b117a014423a809900ce1af44ff8aef1aee) (ReplayFast.packedGroup 3 0x4e6002c00380030002180400a80050042061c539800d1a560a04007800905bd003e0028003001600040038021030e29cc6958601001a35cc14080b7097e022c1c082cb0081002e0038001116e187442e4007800e00140b18003072a29ec2488fb7002a008400e842a800f001c1d68000800f001401d800101fa000c003802f011a1d3c10280b70e9a208447e875b0aa20c2446f850305020a1421281a102a5001e0058007001e004c47e400f800e002c00788fc800f002c003870f0006175400080150aaa154c00880bf1686004c046875b0622)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437859 : (runProg 6 (evenMask 217) (s2437859,get4 s2437859 0) p2437859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h43 h48 h58 h59 h60 h61 h64 h89 h90 h106 h107 h112 h122 h125 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437859 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1086 70),(R Z1769 u3 3),Z2647⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4078,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u70 Z1935 70),Z2764⟩,⟨(R u7 Z704 7),(R (R Z1477 u89 89) u125 125),(R (R u106 Z2167 106) u122 122),Z2849⟩,⟨Z931,Z1582,(R (R Z2430 u107 107) u112 112),Z3245⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3750,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1124 7),(R Z1825 u164 164),(R u60 Z2664 60)⟩,⟨⟨Z574,(R (R Z4105 u48 48) u112 112),Z574,Z574⟩,Z1357,(R u7 Z1974 7),Z2788⟩,⟨Z771,(R u90 Z1513 90),(R u106 Z2264 106),Z2891⟩,⟨Z979,Z1621,(R u121 Z2525 121),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4019,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1172,Z1846,(R Z2697 u124 124)⟩,⟨⟨Z622,(R (R Z4146 u48 48) u112 112),Z622,Z622⟩,Z1392,Z2023,Z2808⟩,⟨(R u65 Z830 65),Z1538,Z2311,(R u57 Z2927 57)⟩,⟨Z1001,(R u1 Z1656 1),Z2577,Z3376⟩⟩,⟨⟨⟨(R u106 (R u90 Z463 90) 106),Z4042,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,(R Z1210 u72 72),Z1886,Z2738⟩,⟨(R u70 Z664 70),Z1428,(R u57 Z2083 57),Z2830⟩,⟨Z884,Z1562,Z2365,Z3198⟩,⟨Z1048,(R u106 Z1721 106),Z2623,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1095 70),Z1784,Z2651⟩,⟨⟨(R Z552 u140 140),Z4085,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1322,(R u70 Z1944 70),Z2768⟩,⟨(R u71 Z720 71),Z1481,(R u43 Z2183 43),Z2855⟩,⟨Z939,Z1586,(R u57 Z2490 57),Z3255⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3817,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),Z1830,Z2674⟩,⟨⟨Z579,Z4109,Z579,Z579⟩,(R Z1369 u89 89),(R u71 Z1988 71),Z2793⟩,⟨(R (R Z790 u72 72) u112 112),(R u90 Z1518 90),Z2278,Z2896⟩,⟨Z984,Z1634,(R u121 Z2532 121),Z3317⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4026,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1184 u8 8),Z1850,Z2704⟩,⟨⟨(R Z630 u69 69),Z4151,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1396 u26 26),Z2040,Z2812⟩,⟨Z845,Z1543,(R Z2325 u125 125),(R u121 Z2937 121)⟩,⟨Z1019,(R u65 Z1676 65),Z2586,Z3384⟩⟩,⟨⟨⟨Z480,Z4047,Z480,Z480⟩,(R Z1215 u72 72),Z1895,(R Z2748 u125 125)⟩,⟨(R u70 Z673 70),Z1433,(R u121 Z2107 121),Z2835⟩,⟨Z898,Z1566,Z2382,(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z1055 u69 69),(R u106 Z1730 106),Z2629,Z3519⟩⟩⟩,⟨⟨⟨⟨Z161,Z3663,Z161,Z161⟩,(R u70 Z1102 70),(R (R Z1798 u67 67) u107 107),(R u60 Z2655 60)⟩,⟨⟨Z560,Z4090,Z560,Z560⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1950 70),Z2780⟩,⟨(R u71 Z727 71),Z1496,(R (R (R u43 Z2193 43) u59 59) u171 171),Z2863⟩,⟨(R Z948 u67 67),(R (R Z1610 u64 64) u160 160),(R u57 Z2499 57),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3824,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1146 71),Z1836,Z2680⟩,⟨⟨(R Z602 u5 5),Z4133,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1374 u89 89),(R u71 Z1997 71),Z2800⟩,⟨(R u1 Z798 1),Z1523,(R (R Z2297 u61 61) u173 173),Z2904⟩,⟨Z990,Z1638,(R (R Z2563 u58 58) u178 178),Z3321⟩⟩,⟨⟨⟨Z421,Z4031,Z421,Z421⟩,Z1193,Z1869,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u6 Z641 6),Z4156,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1406,(R (R Z2061 u72 72) u112 112),Z2817⟩,⟨(R (R Z870 u2 2) u26 26),Z1547,Z2329,(R u121 Z3038 121)⟩,⟨Z1032,(R u65 Z1684 65),(R Z2592 u122 122),Z3390⟩⟩,⟨⟨⟨(R u43 Z493 43),(R (R Z4069 u48 48) u112 112),(R u43 Z493 43),(R u43 Z493 43)⟩,(R u57 Z1234 57),(R u6 Z1912 6),Z2753⟩,⟨(R u70 Z679 70),(R (R Z1452 u61 61) u157 157),(R u106 Z2150 106),Z2839⟩,⟨Z913,Z1571,Z2396,Z3231⟩,⟨(R u6 Z1065 6),(R Z1742 u66 66),Z2638,Z3550⟩⟩⟩,⟨⟨⟨⟨Z187,Z3696,Z187,Z187⟩,(R u7 Z1116 7),Z1812,Z2659⟩,⟨⟨Z564,Z4097,Z564,Z564⟩,Z1353,(R u7 Z1965 7),Z2784⟩,⟨Z735,Z1509,Z2223,(R (R Z2885 u64 64) u184 184)⟩,⟨(R Z973 u148 148),Z1615,(R u121 Z2516 121),Z3292⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3868,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),Z1840,Z2689⟩,⟨⟨Z613,(R (R Z4141 u48 48) u112 112),Z613,Z613⟩,(R u60 Z1382 60),(R u71 Z2003 71),Z2804⟩,⟨(R u1 Z811 1),Z1534,(R (R Z2302 u61 61) u173 173),Z2909⟩,⟨Z996,(R u1 Z1647 1),Z2568,Z3357⟩⟩,⟨⟨⟨(R u106 Z454 106),Z4036,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1200,Z1880,Z2730⟩,⟨⟨(R u6 Z650 6),Z4161,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u90 Z1413 90),(R u57 (R u43 Z2076 43) 57),Z2821⟩,⟨(R u90 Z876 90),Z1553,(R u106 Z2360 106),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z1039,Z1696,(R (R Z2615 u59 59) u179 179),Z3488⟩⟩,⟨⟨⟨Z512,Z4073,Z512,Z512⟩,(R u90 Z1307 90),(R u6 Z1920 6),Z2759⟩,⟨(R u7 Z694 7),Z1457,(R u106 Z2158 106),Z2844⟩,⟨Z925,Z1576,(R Z2406 u48 48),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u6 Z1073 6),(R u43 Z1751 43),Z2643,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3632,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1089 70),Z1773,Z2648⟩,⟨⟨Z527,(R (R Z4082 u48 48) u112 112),Z527,Z527⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u70 Z1938 70),Z2765⟩,⟨(R u7 Z706 7),(R Z1478 u125 125),(R (R u106 Z2168 106) u122 122),Z2850⟩,⟨Z933,Z1583,(R (R Z2431 u107 107) u112 112),Z3246⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3752,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1126 7),Z1826,(R u60 Z2665 60)⟩,⟨⟨Z575,Z4106,Z575,Z575⟩,Z1358,(R u7 Z1976 7),Z2790⟩,⟨Z777,(R u90 Z1514 90),(R (R (R Z2274 u107 107) u112 112) u124 124),Z2892⟩,⟨Z980,Z1622,(R u121 Z2528 121),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4020,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1176,Z1847,(R Z2698 u124 124)⟩,⟨⟨Z625,Z4147,Z625,Z625⟩,(R u60 Z1393 60),(R (R Z2033 u8 8) u48 48),Z2809⟩,⟨(R u65 Z834 65),Z1539,Z2317,(R u57 Z2928 57)⟩,⟨Z1002,(R u65 Z1670 65),Z2579,Z3378⟩⟩,⟨⟨⟨(R u106 (R u90 Z466 90) 106),Z4043,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,(R Z1212 u72 72),Z1889,Z2742⟩,⟨(R u70 Z667 70),Z1429,(R u121 (R u106 Z2096 106) 121),Z2832⟩,⟨(R u90 Z886 90),Z1563,(R u106 Z2372 106),Z3199⟩,⟨(R Z1051 u69 69),Z1722,Z2624,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3641,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1097 70),(R (R Z1794 u67 67) u107 107),(R u60 Z2652 60)⟩,⟨⟨(R Z553 u140 140),Z4086,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1334,(R u70 Z1946 70),Z2770⟩,⟨(R u71 Z721 71),Z1485,(R u43 Z2185 43),Z2856⟩,⟨Z942,Z1587,(R u57 Z2493 57),Z3256⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3818,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),Z1832,Z2676⟩,⟨⟨Z580,Z4111,Z580,Z580⟩,(R Z1370 u89 89),(R u71 Z1991 71),Z2794⟩,⟨(R (R Z791 u72 72) u112 112),(R u90 Z1519 90),Z2280,Z2899⟩,⟨Z985,Z1635,Z2537,Z3318⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4027,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1186 u8 8),Z1851,Z2707⟩,⟨⟨(R Z631 u69 69),Z4152,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u90 Z1402 90),Z2043,Z2813⟩,⟨Z849,Z1544,(R Z2326 u125 125),(R u121 Z2942 121)⟩,⟨Z1022,(R u65 Z1679 65),(R Z2588 u122 122),Z3385⟩⟩,⟨⟨⟨(R u43 Z481 43),Z4063,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 Z1229 57),(R Z1900 u69 69),(R Z2750 u125 125)⟩,⟨(R u70 Z674 70),Z1439,(R u121 Z2109 121),Z2836⟩,⟨Z902,Z1567,(R u43 Z2393 43),(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z1056 u69 69),Z1731,Z2630,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3670,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1103 70),Z1799,(R u60 Z2656 60)⟩,⟨⟨Z561,(R (R Z4094 u48 48) u112 112),Z561,Z561⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1951 70),Z2781⟩,⟨(R u71 Z729 71),Z1497,(R (R (R u43 Z2194 43) u59 59) u171 171),(R (R Z2880 u64 64) u184 184)⟩,⟨(R Z949 u67 67),(R (R Z1612 u64 64) u160 160),(R u57 Z2502 57),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3825,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1148 71),Z1837,Z2683⟩,⟨⟨Z609,Z4135,Z609,Z609⟩,Z1375,(R u71 Z1999 71),Z2801⟩,⟨(R u1 Z800 1),(R u90 Z1525 90),(R (R Z2299 u61 61) u173 173),Z2906⟩,⟨Z992,Z1639,(R (R Z2565 u58 58) u178 178),Z3328⟩⟩,⟨⟨⟨(R u90 Z450 90),Z4033,(R u90 Z450 90),(R u90 Z450 90)⟩,Z1194,(R Z1874 u5 5),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u6 Z642 6),Z4157,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1407,(R (R Z2062 u72 72) u112 112),Z2818⟩,⟨Z872,Z1549,Z2337,(R u121 Z3040 121)⟩,⟨Z1034,(R u65 Z1685 65),(R Z2593 u122 122),Z3441⟩⟩,⟨⟨⟨Z501,Z4070,Z501,Z501⟩,(R u57 Z1235 57),(R u6 Z1914 6),Z2754⟩,⟨Z682,(R (R Z1453 u61 61) u157 157),(R u106 Z2152 106),Z2840⟩,⟨Z916,Z1572,Z2398,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u6 Z1067 6),Z1746,Z2640,Z3555⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3743,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1118 7),(R Z1820 u164 164),(R u60 Z2661 60)⟩,⟨⟨Z565,Z4098,Z565,Z565⟩,Z1354,(R u7 Z1967 7),Z2785⟩,⟨Z745,Z1510,(R u60 (R u43 Z2231 43) 60),Z2886⟩,⟨(R Z975 u148 148),Z1617,(R u121 Z2519 121),Z3294⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4015,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1155 71),Z1841,Z2692⟩,⟨⟨Z616,(R (R Z4142 u48 48) u112 112),Z616,Z616⟩,Z1383,(R u71 Z2004 71),Z2805⟩,⟨(R u65 Z821 65),Z1535,Z2303,Z2910⟩,⟨Z998,(R u1 Z1649 1),Z2570,Z3372⟩⟩,⟨⟨⟨(R u106 (R u90 Z457 90) 106),Z4039,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,Z1202,Z1881,Z2732⟩,⟨⟨(R u6 Z651 6),Z4163,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u90 Z1415 90),(R u57 (R u43 Z2078 43) 57),Z2823⟩,⟨Z878,Z1555,(R u106 Z2361 106),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z1041,Z1705,(R (R Z2616 u59 59) u179 179),Z3491⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u107 107),Z4075,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u90 Z1309 90),(R u6 Z1921 6),Z2760⟩,⟨(R u7 Z695 7),Z1462,(R u106 Z2161 106),Z2845⟩,⟨Z926,Z1578,Z2422,Z3242⟩,⟨(R u6 Z1074 6),(R u43 Z1754 43),Z2644,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3633,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1091 70),Z1775,(R u60 Z2649 60)⟩,⟨⟨(R Z550 u140 140),Z4083,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u70 Z1940 70),Z2766⟩,⟨(R u71 Z714 71),(R (R Z1479 u89 89) u125 125),(R (R u106 Z2169 106) u122 122),Z2853⟩,⟨Z935,Z1584,(R (R Z2433 u107 107) u112 112),Z3247⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3756,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1127 7),Z1827,Z2666⟩,⟨⟨Z577,Z4107,Z577,Z577⟩,Z1365,(R u7 Z1977 7),Z2791⟩,⟨(R (R Z787 u72 72) u112 112),Z1516,Z2276,Z2893⟩,⟨Z981,Z1626,(R u121 Z2529 121),(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4024 u48 48) u112 112),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1178,Z1848,(R Z2699 u124 124)⟩,⟨⟨(R Z627 u69 69),Z4148,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u60 Z1394 60),(R (R Z2035 u8 8) u48 48),Z2810⟩,⟨(R u65 Z837 65),Z1540,Z2320,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z1003,(R u65 Z1673 65),Z2580,Z3380⟩⟩,⟨⟨⟨Z474,Z4044,Z474,Z474⟩,(R Z1213 u72 72),Z1890,Z2745⟩,⟨(R u70 Z668 70),Z1430,(R u121 (R u106 Z2098 106) 121),Z2833⟩,⟨(R u90 Z889 90),Z1564,(R u106 Z2374 106),Z3200⟩,⟨(R Z1053 u69 69),(R u106 Z1724 106),Z2625,Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3642,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1099 70),(R (R Z1796 u67 67) u107 107),Z2653⟩,⟨⟨Z554,Z4088,Z554,Z554⟩,Z1336,(R u70 Z1947 70),Z2771⟩,⟨(R u71 Z723 71),Z1490,(R u43 Z2188 43),Z2857⟩,⟨(R Z945 u67 67),Z1595,(R u57 Z2496 57),Z3257⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3820,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1142 71),Z1833,Z2677⟩,⟨⟨Z590,Z4112,Z590,Z590⟩,(R Z1371 u89 89),(R u71 Z1993 71),Z2796⟩,⟨Z792,(R u90 Z1520 90),Z2281,Z2902⟩,⟨Z986,Z1636,Z2541,Z3319⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4028,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1187 u8 8),Z1852,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z632 u69 69),Z4153,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u90 Z1403 90),Z2049,Z2814⟩,⟨Z858,Z1545,(R Z2327 u125 125),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨(R Z1025 u5 5),(R u65 Z1681 65),(R Z2589 u122 122),Z3386⟩⟩,⟨⟨⟨(R u43 Z484 43),Z4064,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u57 Z1231 57),(R Z1901 u69 69),(R Z2751 u125 125)⟩,⟨(R u70 Z676 70),(R (R Z1450 u61 61) u157 157),(R u106 Z2147 106),Z2837⟩,⟨Z905,Z1569,(R u43 Z2394 43),(R (R Z3209 u122 122) u125 125)⟩,⟨Z1057,(R u106 Z1733 106),Z2633,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3689,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1105,Z1800,Z2657⟩,⟨⟨Z562,Z4095,Z562,Z562⟩,(R (R Z1346 u59 59) u155 155),Z1952,Z2782⟩,⟨(R u71 Z730 71),(R Z1502 u26 26),(R (R (R u43 Z2195 43) u59 59) u171 171),(R (R Z2881 u64 64) u184 184)⟩,⟨(R Z950 u67 67),(R (R Z1613 u64 64) u160 160),(R u57 Z2503 57),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3854,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),Z1838,Z2685⟩,⟨⟨Z610,Z4138,Z610,Z610⟩,Z1380,(R u71 Z2000 71),Z2802⟩,⟨(R u1 Z804 1),(R u90 Z1526 90),(R (R Z2300 u61 61) u173 173),Z2907⟩,⟨Z994,Z1640,(R (R Z2566 u58 58) u178 178),Z3351⟩⟩,⟨⟨⟨(R u106 Z451 106),Z4034,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1196,(R Z1875 u5 5),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u6 Z647 6),Z4158,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1409,(R (R Z2063 u72 72) u112 112),Z2819⟩,⟨(R u90 Z873 90),Z1550,Z2339,(R (R Z3050 u107 107) u124 124)⟩,⟨Z1035,Z1687,Z2594,Z3443⟩⟩,⟨⟨⟨Z503,Z4071,Z503,Z503⟩,(R Z1237 u26 26),(R u6 Z1915 6),Z2755⟩,⟨Z686,(R (R Z1454 u61 61) u157 157),(R u106 Z2154 106),Z2841⟩,⟨(R Z919 u3 3),Z1573,(R u43 Z2399 43),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u6 Z1069 6),(R u43 Z1748 43),Z2641,Z3560⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3746,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1120 7),(R Z1823 u164 164),(R u60 Z2662 60)⟩,⟨⟨Z566,Z4100,Z566,Z566⟩,Z1355,(R u7 Z1968 7),Z2786⟩,⟨Z751,Z1511,(R u60 (R u43 Z2233 43) 60),Z2887⟩,⟨(R Z976 u148 148),Z1618,(R u121 Z2522 121),Z3299⟩⟩,⟨⟨⟨Z368,Z4017,Z368,Z368⟩,(R u71 Z1156 71),Z1842,(R Z2694 u124 124)⟩,⟨⟨Z618,(R (R Z4143 u48 48) u112 112),Z618,Z618⟩,(R u60 Z1384 60),Z2005,Z2806⟩,⟨(R u65 Z824 65),Z1536,Z2304,Z2911⟩,⟨Z999,(R u1 Z1650 1),Z2571,Z3373⟩⟩,⟨⟨⟨(R u90 Z459 90),(R (R Z4040 u48 48) u112 112),(R u90 Z459 90),(R u90 Z459 90)⟩,Z1204,Z1883,Z2733⟩,⟨⟨(R u6 Z653 6),Z4164,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1418,(R u57 (R u43 Z2080 43) 57),Z2824⟩,⟨(R u90 Z880 90),Z1560,(R u106 Z2362 106),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z1043,(R (R Z1715 u2 2) u42 42),(R (R Z2618 u59 59) u179 179),Z3495⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u107 107),Z4076,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R u90 Z1312 90),(R u6 Z1923 6),Z2761⟩,⟨(R u7 Z697 7),Z1468,(R (R u106 Z2164 106) u122 122),Z2846⟩,⟨Z928,Z1579,Z2424,Z3243⟩,⟨(R u6 Z1076 6),(R u43 Z1760 43),Z2645,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1093 70),Z1778,Z2650⟩,⟨⟨(R Z551 u140 140),Z4084,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R u90 Z1321 90) u122 122),(R u70 Z1941 70),Z2767⟩,⟨(R u71 Z717 71),(R (R Z1480 u89 89) u125 125),(R u43 Z2181 43),Z2854⟩,⟨Z937,Z1585,Z2488,Z3254⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3757,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),Z1828,(R u60 Z2667 60)⟩,⟨⟨Z578,Z4108,Z578,Z578⟩,Z1366,(R u7 Z1978 7),Z2792⟩,⟨(R (R Z789 u72 72) u112 112),Z1517,Z2277,Z2895⟩,⟨Z982,Z1628,(R u121 Z2531 121),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4025,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1181,Z1849,Z2700⟩,⟨⟨(R Z628 u69 69),Z4149,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u60 Z1395 60),Z2038,Z2811⟩,⟨(R Z840 u89 89),Z1541,(R Z2323 u125 125),(R u121 Z2936 121)⟩,⟨Z1004,(R u65 Z1675 65),Z2583,Z3382⟩⟩,⟨⟨⟨(R u43 Z478 43),Z4046,(R u43 Z478 43),(R u43 Z478 43)⟩,(R Z1214 u72 72),Z1892,(R Z2747 u125 125)⟩,⟨(R u70 Z670 70),Z1431,(R u121 (R u106 Z2100 106) 121),Z2834⟩,⟨(R Z894 u66 66),Z1565,(R Z2379 u112 112),(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z1054 u69 69),(R u106 Z1727 106),Z2627,Z3517⟩⟩⟩,⟨⟨⟨⟨Z141,Z3661,Z141,Z141⟩,(R u70 Z1100 70),(R (R Z1797 u67 67) u107 107),Z2654⟩,⟨⟨Z557,Z4089,Z557,Z557⟩,Z1339,(R u70 Z1949 70),Z2776⟩,⟨(R u71 Z726 71),Z1491,(R (R (R u43 Z2191 43) u59 59) u171 171),Z2859⟩,⟨(R Z947 u67 67),(R (R Z1609 u64 64) u160 160),(R u57 Z2497 57),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3823,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1144 71),Z1834,Z2679⟩,⟨⟨(R Z601 u5 5),(R (R Z4132 u48 48) u112 112),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1372 u89 89),(R u71 Z1994 71),Z2797⟩,⟨(R u1 Z795 1),Z1522,Z2283,Z2903⟩,⟨Z988,Z1637,(R (R Z2562 u58 58) u178 178),Z3320⟩⟩,⟨⟨⟨(R Z417 u89 89),Z4030,(R Z417 u89 89),(R Z417 u89 89)⟩,Z1190,Z1860,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z633,Z4154,Z633,Z633⟩,(R u90 Z1404 90),(R (R Z2059 u72 72) u112 112),Z2815⟩,⟨(R (R Z866 u2 2) u26 26),Z1546,(R Z2328 u125 125),(R u121 Z3036 121)⟩,⟨(R Z1027 u5 5),(R u65 Z1682 65),(R Z2591 u122 122),Z3388⟩⟩,⟨⟨⟨(R u43 Z490 43),Z4065,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u57 Z1232 57),Z1905,(R Z2752 u125 125)⟩,⟨(R u70 Z677 70),(R (R Z1451 u61 61) u157 157),(R u106 Z2148 106),Z2838⟩,⟨Z907,Z1570,(R u43 Z2395 43),Z3211⟩,⟨(R u6 Z1063 6),(R u106 Z1736 106),Z2637,Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3690,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1113 7),Z1803,(R u60 Z2658 60)⟩,⟨⟨Z563,Z4096,Z563,Z563⟩,(R (R Z1347 u59 59) u155 155),Z1958,Z2783⟩,⟨(R u71 Z732 71),(R u90 Z1508 90),(R (R (R u43 Z2196 43) u59 59) u171 171),(R (R Z2884 u64 64) u184 184)⟩,⟨Z951,Z1614,(R u57 Z2505 57),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3866,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),Z1839,Z2686⟩,⟨⟨Z612,(R (R Z4140 u48 48) u112 112),Z612,Z612⟩,Z1381,(R u71 Z2002 71),Z2803⟩,⟨(R u1 Z806 1),Z1531,(R (R Z2301 u61 61) u173 173),Z2908⟩,⟨Z995,(R u1 Z1644 1),(R (R Z2567 u58 58) u178 178),Z3353⟩⟩,⟨⟨⟨(R u90 Z453 90),Z4035,(R u90 Z453 90),(R u90 Z453 90)⟩,Z1198,Z1879,Z2729⟩,⟨⟨(R u6 Z648 6),Z4160,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u90 Z1412 90),Z2064,Z2820⟩,⟨Z875,Z1552,(R (R Z2351 u42 42) u48 48),Z3178⟩,⟨Z1037,Z1693,Z2610,Z3472⟩⟩,⟨⟨⟨Z506,Z4072,Z506,Z506⟩,(R u90 Z1306 90),(R u6 Z1918 6),Z2758⟩,⟨(R u7 Z691 7),Z1456,(R u106 Z2156 106),Z2843⟩,⟨(R Z921 u3 3),Z1575,(R u43 Z2401 43),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u6 Z1071 6),Z1749,Z2642,Z3586⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3749,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1122 7),(R Z1824 u164 164),Z2663⟩,⟨⟨Z569,Z4101,Z569,Z569⟩,Z1356,(R u7 Z1973 7),Z2787⟩,⟨(R (R Z763 u8 8) u48 48),(R u90 Z1512 90),(R u60 Z2243 60),Z2890⟩,⟨(R Z977 u148 148),Z1620,(R u121 Z2523 121),Z3305⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4018,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1158,Z1845,(R Z2695 u124 124)⟩,⟨⟨Z619,(R (R Z4145 u48 48) u112 112),Z619,Z619⟩,(R u60 Z1385 60),Z2011,Z2807⟩,⟨(R u65 Z828 65),Z1537,Z2306,(R u57 Z2926 57)⟩,⟨Z1000,(R u1 Z1653 1),Z2573,Z3375⟩⟩,⟨⟨⟨(R u106 Z460 106),Z4041,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1207,Z1884,Z2736⟩,⟨⟨(R u70 Z661 70),Z4167,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1426 u124 124),(R u57 Z2081 57),Z2829⟩,⟨(R u90 Z882 90),Z1561,Z2363,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z1045,Z1720,(R (R Z2619 u59 59) u179 179),Z3496⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u107 107),Z4077,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u6 Z1925 6),Z2762⟩,⟨(R u7 Z703 7),(R (R Z1476 u89 89) u125 125),(R (R u106 Z2166 106) u122 122),Z2847⟩,⟨Z929,Z1581,(R (R Z2429 u107 107) u112 112),Z3244⟩,⟨(R u6 Z1077 6),(R u43 Z1763 43),Z2646,Z3611⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437859 ok2437859)
