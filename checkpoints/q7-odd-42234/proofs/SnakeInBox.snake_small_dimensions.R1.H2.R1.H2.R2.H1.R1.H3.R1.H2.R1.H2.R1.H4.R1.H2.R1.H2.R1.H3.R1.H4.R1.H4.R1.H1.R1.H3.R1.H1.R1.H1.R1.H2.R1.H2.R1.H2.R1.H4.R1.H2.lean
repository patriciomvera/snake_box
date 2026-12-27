import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139654889193596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 1794139) (lf 17249050873)) (node (lf 1450129) (lf 3825655833) (lf 15369789603) (lf 3457383)) (node (lf 981886983952629915) (lf 4228341815) (lf 129207851638955) (lf 15033171975)) (node (lf 56628540137507) (lf 114362498449544) (lf 1859763) (lf 139649252048936))) (node (node (lf 1351813) (lf 797232803100295312) (lf 121510733455565) (lf 3195149)) (node (lf 99516071190675) (lf 136901614297269) (lf 1062977070778040484) (lf 3187075)) (node (lf 14966595743) (lf 1144019321196298414) (lf 16980484325) (lf 11274616849)) (node (lf 26940786663461) (lf 1679437) (lf 1153058410315186360) (lf 128655075131446))) (node (node (lf 9887797121271134814212) (lf 103916265447603) (lf 1826911) (lf 3457321)) (node (lf 10671562903) (lf 103916399648939) (lf 9076870067985174806694) (lf 12214902838)) (node (lf 1008894837821472912) (lf 1017924579749298371) (lf 17114718439) (lf 15435874321)) (node (lf 129204361732267) (lf 13893198023) (lf 141304224653533) (lf 126458065109076))) (node (node (lf 1433745) (lf 101717107957927) (lf 140202699612319) (lf 3375425)) (node (lf 720660063086346376) (lf 4094074925) (lf 15638241449) (lf 1105937)) (node (lf 125905424130211) (lf 1630403) (lf 16040927409) (lf 123155503644696)) (node (lf 11879686315) (lf 120960574849172) (lf 141304358756543) (lf 138553498501216)))) (node (node (node (lf 1204359) (lf 16040452267) (lf 122610245001371) (lf 1157564759124410592)) (node (lf 10134659219) (lf 66524279136281) (lf 15772442819) (lf 3342701)) (node (lf 10805813403) (lf 4228309023) (lf 1062978719843958954) (lf 15435874311)) (node (lf 100617059377319) (lf 120410416455883) (lf 2040055) (lf 119858847760436))) (node (node (lf 319495) (lf 12148170899) (lf 139103053766813) (lf 3162383)) (node (lf 99516339658901) (lf 101716973658265) (lf 1892455) (lf 3539325)) (node (lf 12819095703) (lf 9371806279240076607646) (lf 16980484269) (lf 12214255633)) (node (lf 89464347826474012186542088) (lf 13758980293) (lf 1040509) (lf 116560715481146))) (node (node (lf 1286277) (lf 846777897163571364) (lf 123710025195727) (lf 3375413)) (node (lf 12282159251) (lf 105015911276699) (lf 66527500754985) (lf 14630821978)) (node (lf 15235063971) (lf 13758931139) (lf 17114718383) (lf 16643981329)) (node (lf 102816082649251) (lf 16040714439) (lf 140754468831452) (lf 139652204838996))) (node (node (lf 1695879) (lf 105015642841255) (lf 1843297) (lf 3547567)) (node (lf 828750302635262088) (lf 103916399665309) (lf 2040041) (lf 11274616839)) (node (lf 99517413531813) (lf 1892551) (lf 17248919729) (lf 139648178307096)) (node (lf 11879686309) (lf 120960574849172) (lf 140203773386943) (lf 136354743648356)))) (node (node (node (lf 1597587) (lf 8781505959783715651750) (lf 120960977551514) (lf 3350935)) (node (lf 12013723795) (lf 66524279119913) (lf 1603340847951945796) (lf 3252619)) (node (lf 10805813397) (lf 105015911309487) (lf 13429788191944845393964) (lf 16643981319)) (node (lf 127005875298467) (lf 129207314784459) (lf 17114783927) (lf 136351522422836))) (node (node (lf 1368199) (lf 12550824099) (lf 139103322218701) (lf 3293455)) (node (lf 6641530511650192507012) (lf 833265998702641304) (lf 1612349146650951718) (lf 1089543)) (node (lf 2214846489) (lf 1441185969377509408) (lf 1957999) (lf 14227767313)) (node (lf 101716168335497) (lf 14832771277) (lf 1040491) (lf 126456320278586))) (node (node (lf 1679517) (lf 846777897163456660) (lf 17114603743) (lf 3506485)) (node (lf 2214797335) (lf 855787295844221082) (lf 128108608659625) (lf 15435874309)) (node (lf 12013887651) (lf 125907840311491) (lf 140203773485263) (lf 17046683665)) (node (lf 837765199746654370) (lf 15101206735) (lf 1153060608667254972) (lf 128657491050586))) (node (node (lf 927837191354318982) (lf 9076653869361651925142) (lf 123710025113761) (lf 3490145)) (node (lf 120407060603027) (lf 139100905971885) (lf 1925227) (lf 12214255623)) (node (lf 6641602578041397330052) (lf 15503843527) (lf 1153052362330144976) (lf 116559507521576)) (node (lf 15906349229) (lf 16510599318) (lf 1153061708313116862) (lf 136354877866086)))) (node (node (node (lf 303109) (lf 11215841098488869093392) (lf 123709890978005) (lf 3514795)) (node (lf 46732801122323) (lf 8120639513) (lf 130307766132933) (lf 3449251)) (node (lf 14832607389) (lf 140200551866527) (lf 15906726061) (lf 17046683655)) (node (lf 8486322021408760414342) (lf 129207314768067) (lf 2039929) (lf 116560447045686))) (node (node (lf 6198790635083801870468) (lf 1387141674337476644) (lf 8265136760400524181660) (lf 3424537)) (node (lf 10256524826167014998022) (lf 1116994424494424216) (lf 9076870068535266394278) (lf 1187973)) (node (lf 6509830169) (lf 15235326147) (lf 16040943847) (lf 15033171985)) (node (lf 8560118005452542083208) (lf 8707854109071898132676) (lf 876603) (lf 139650460008506))) (node (node (lf 385041) (lf 1396149973103861782) (lf 14967070927) (lf 3424567)) (node (lf 101715094462613) (lf 1548349) (lf 16712016103) (lf 16644087928)) (node (lf 29140078370853) (lf 15369674949) (lf 9372022478413690945710) (lf 100065759117336)) (node (lf 4094042157) (lf 5704818709) (lf 141304358953183) (lf 125359358771296))) (node (node (lf 401425) (lf 3825655861) (lf 1153045214430625952) (lf 3424613)) (node (lf 120409073901723) (lf 1135011022429913244) (lf 130307900137643) (lf 14227767303)) (node (lf 1368103) (lf 14027382921) (lf 1153052362061512880) (lf 126455112319016)) (node (lf 4228243495) (lf 8120967253) (lf 141304359002337) (lf 138554169589866))))) (node (node (node (node (lf 1204357) (lf 16040468655) (lf 122610379350219) (lf 141304224751841)) (node (lf 1712273) (lf 8120639543) (lf 15772475619) (lf 3539303)) (node (lf 981886983818403986) (lf 4228341791) (lf 1071986469458690250) (lf 15033491552)) (node (lf 56628540203047) (lf 127556637982856) (lf 16510632114) (lf 100067638165556))) (node (node (lf 1613957) (lf 12282405043) (lf 139103053766869) (lf 3244301)) (node (lf 117108257235091) (lf 101717107875993) (lf 1044961022799544484) (lf 3391869)) (node (lf 10671579287) (lf 1144019321196298398) (lf 15906676941) (lf 11275477032)) (node (lf 57727649128487) (lf 7315497029) (lf 140754200477880) (lf 136351656640566))) (node (node (lf 1286289) (lf 103916265447589) (lf 69825498701903) (lf 3522857)) (node (lf 12282175639) (lf 103916399648923) (lf 1908841) (lf 12483338298)) (node (lf 11208532131) (lf 1613893) (lf 16040911055) (lf 15436226662)) (node (lf 102815948431523) (lf 14966972619) (lf 141304224653501) (lf 128657088397396))) (node (node (lf 1695889) (lf 105015777091751) (lf 17114587343) (lf 3408193)) (node (lf 828750302635278484) (lf 4094074909) (lf 16712016101) (lf 1187975)) (node (lf 99517413499043) (lf 15503777987) (lf 17248936145) (lf 128653061865496)) (node (lf 11611234469) (lf 14765695124) (lf 140204310388959) (lf 139653010145376)))) (node (node (node (lf 1335431) (lf 12819226791) (lf 122060556427466) (lf 3162371)) (node (lf 10403094675) (lf 3825639465) (lf 15772442787) (lf 3285391)) (node (lf 10537361557) (lf 8523341879) (lf 1071985919098699946) (lf 15436144742)) (node (lf 127005338443943) (lf 129206509478091) (lf 16712130743) (lf 123157382692916))) (node (node (lf 581639) (lf 12550856883) (lf 123709890928845) (lf 3211535)) (node (lf 117108525703317) (lf 136901614280873) (lf 1612349146718330950) (lf 3359103)) (node (lf 14966579351) (lf 4228358193) (lf 139104127590605) (lf 12215001142)) (node (lf 89464347826477860678582280) (lf 14832738507) (lf 1024107) (lf 119859250413626))) (node (node (lf 1417349) (lf 846777897163571348) (lf 140202833862875) (lf 3391797)) (node (lf 12282224791) (lf 105015911211163) (lf 66527500738601) (lf 15033475168)) (node (lf 11476983971) (lf 14295802051) (lf 140203773485287) (lf 16644186232)) (node (lf 129204361715875) (lf 16040845519) (lf 140754468831420) (lf 123159932829786))) (node (node (lf 1433759) (lf 105015642841239) (lf 12986944728738600452128) (lf 3391829)) (node (lf 102815008792731) (lf 139100906021045) (lf 16712016041) (lf 11275395112)) (node (lf 125905692598437) (lf 13893165251) (lf 17248886993) (lf 98967321215016)) (node (lf 12685025453) (lf 14966907031) (lf 1153061708850118878) (lf 138553766936676)))) (node (node (node (lf 1597603) (lf 1450033) (lf 122060489179290) (lf 3416479)) (node (lf 12013756563) (lf 66524279119897) (lf 1603340847951945764) (lf 3375481)) (node (lf 14832378013) (lf 105015911309471) (lf 15906726117) (lf 16644104312)) (node (lf 127005875364007) (lf 120410416439491) (lf 2023655) (lf 138550545711156))) (node (node (lf 1630343) (lf 12550824083) (lf 139103322218653) (lf 3326223)) (node (lf 7822230220957683957892) (lf 1116994424628740264) (lf 128108608643271) (lf 1106053)) (node (lf 6509830175) (lf 1441184869865881632) (lf 69826438324327) (lf 14228267092)) (node (lf 101716168319113) (lf 14832738501) (lf 1040475) (lf 128655343566906))) (node (node (lf 1679533) (lf 1499191) (lf 15101321375) (lf 3522869)) (node (lf 2214797333) (lf 855787295844155546) (lf 16712016103) (lf 15436128358)) (node (lf 15235113123) (lf 125908377182403) (lf 140203773485231) (lf 17046839422)) (node (lf 1053937981860438178) (lf 1712333) (lf 2089087) (lf 136354072559706))) (node (node (lf 1187857) (lf 9076626847213796245654) (lf 1153045214564942032) (lf 3514795)) (node (lf 120409073885339) (lf 139100905971869) (lf 131407546245323) (lf 12214919222)) (node (lf 8412490009117514285188) (lf 14027382981) (lf 1153052362330144944) (lf 119858042454056)) (node (lf 8707709976289488486564) (lf 16510402710) (lf 1148553160883421374) (lf 138553901154406)))) (node (node (node (lf 565253) (lf 11879702701) (lf 123709890977997) (lf 3547567)) (node (lf 46732801155093) (lf 66524279021593) (lf 128108474179749) (lf 3473785)) (node (lf 10805829787) (lf 140200551833775) (lf 139104127639781) (lf 17046757502)) (node (lf 8486322024707362447494) (lf 981897982156300482) (lf 206716307046456) (lf 119858981978166))) (node (node (lf 237585) (lf 1387141674337476628) (lf 9298167940976811278492) (lf 3490073)) (node (lf 87421443301523) (lf 1531963) (lf 8781695141208057757862) (lf 10201636888)) (node (lf 123705863954585) (lf 13624729795) (lf 17114718443) (lf 15033573472)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 745531) (lf 119860995244116))) (node (node (lf 647185) (lf 1396146674501730326) (lf 17114587355) (lf 3473719)) (node (lf 101715631349911) (lf 4094124085) (lf 15638257833) (lf 16912449541)) (node (lf 55528894308389) (lf 125908377247941) (lf 16040960233) (lf 102264782405656)) (node (lf 7315267629) (lf 1531274456545656852) (lf 141304358953151) (lf 126458870415456))) (node (node (lf 663569) (lf 31339772813353) (lf 15504023779) (lf 3457381)) (node (lf 120409073868947) (lf 1135011022429847708) (lf 131407411962059) (lf 14228185172)) (node (lf 56627600613411) (lf 15638077637) (lf 1153051262549885104) (lf 128654135607336)) (node (lf 7449468967) (lf 6510256153) (lf 17249067257) (lf 139653681234026))))) (node (node (node (node (lf 1335429) (lf 11745452199) (lf 122610379350171) (lf 17249050849)) (node (lf 1204243) (lf 31339772715033) (lf 15504007363) (lf 3178861)) (node (lf 1286173) (lf 8523341883) (lf 1071986469458690218) (lf 15301640199)) (node (lf 96218610196643) (lf 127557309087880) (lf 17114800375) (lf 102266661453876))) (node (node (lf 73735) (lf 12550840499) (lf 121510733455517) (lf 3293453)) (node (lf 117108525670547) (lf 136901614297257) (lf 1062975421309026468) (lf 3416479)) (node (lf 12819095707) (lf 1144019321196232862) (lf 15906676909) (lf 12080021521)) (node (lf 89462576903014139050622984) (lf 7315628109) (lf 136905708339384) (lf 138550679928886))) (node (node (lf 1417361) (lf 103916265447573) (lf 69825498701855) (lf 3260721)) (node (lf 100615985488019) (lf 103916399583387) (lf 66527500755045) (lf 14227767301)) (node (lf 11476967587) (lf 55531042021443) (lf 16040911023) (lf 15704342545)) (node (lf 129204227498147) (lf 16040714443) (lf 141304224522429) (lf 136353669906516))) (node (node (lf 1302663) (lf 105015777091735) (lf 17114587295) (lf 3440961)) (node (lf 828746454143238280) (lf 8389107765) (lf 136904835899561) (lf 10200743943)) (node (lf 125905692565667) (lf 1695943) (lf 17248919785) (lf 136349643374616)) (node (lf 12684992683) (lf 14295793812) (lf 140204310388927) (lf 126459138850916)))) (node (node (node (lf 1597575) (lf 16040452263) (lf 122060556427418) (lf 3219847)) (node (lf 12013707411) (lf 3825639449) (lf 8634112179769926238370) (lf 3342703)) (node (lf 12684861595) (lf 8523341855) (lf 1941613) (lf 15704342535)) (node (lf 127005875314855) (lf 120410282221763) (lf 17114783975) (lf 126455917625396))) (node (node (lf 1122439) (lf 12282388643) (lf 139103322218709) (lf 3244303)) (node (lf 117110136316053) (lf 136901614280857) (lf 1612349146718330918) (lf 3383707)) (node (lf 14966841503) (lf 1441185969646010416) (lf 139104127590573) (lf 12482723857)) (node (lf 89464347826477860678565896) (lf 15906480331) (lf 1024091) (lf 123157785346106))) (node (node (lf 1679493) (lf 828761849185206420) (lf 123710025195679) (lf 3424565)) (node (lf 6715326495144419672198) (lf 102816351084699) (lf 15638257893) (lf 15301640197)) (node (lf 12013854883) (lf 15369543875) (lf 131407411994831) (lf 16912449553)) (node (lf 129205167055019) (lf 8781650092566125297862) (lf 140754468700348) (lf 125358956118106))) (node (node (lf 1695903) (lf 105015642742935) (lf 123710025212113) (lf 3490133)) (node (lf 120407194837147) (lf 139100906021037) (lf 1908905) (lf 12080021511)) (node (lf 125906229469349) (lf 127007486173379) (lf 17248886961) (lf 100066832859176)) (node (lf 12684992677) (lf 16510599366) (lf 1153061708850118846) (lf 139653278580836)))) (node (node (node (lf 873787397950718084) (lf 3288719401) (lf 1810525) (lf 3449251)) (node (lf 801725406134829203) (lf 3825541145) (lf 1603338648727093284) (lf 3408249)) (node (lf 12684861589) (lf 140200551866551) (lf 16980484331) (lf 16912449543)) (node (lf 6715398561535624495238) (lf 129206509461699) (lf 16577781943) (lf 139650057355316))) (node (node (lf 1122313) (lf 6863008549520194945170) (lf 139103053717709) (lf 3227927)) (node (lf 7822230220957885309060) (lf 1116994424628740248) (lf 135805726941351) (lf 1187845)) (node (lf 2214830105) (lf 13356277955) (lf 69826438291535) (lf 14630469649)) (node (lf 8560118009301034123428) (lf 15906480325) (lf 1040443) (lf 136351925076026))) (node (node (lf 918828892453732484) (lf 11437260579666835849238) (lf 140202833862863) (lf 3359031)) (node (lf 84626873552489231146975240) (lf 846779546229620890) (lf 1908967) (lf 15704342533)) (node (lf 8338730055520019054755) (lf 14295867589) (lf 140203773452495) (lf 92369177608216)) (node (lf 1053944579064430763) (lf 1843409) (lf 1720444884026638398) (lf 138553095848026))) (node (node (lf 139273) (lf 9076653868811560468630) (lf 1013431976714698912) (lf 3375461)) (node (lf 102815008776339) (lf 851282596235411612) (lf 131407546245291) (lf 12482723847)) (node (lf 8412526037914533249156) (lf 15637995717) (lf 1071986469257216176) (lf 123156577386536)) (node (lf 3288719399) (lf 135254830006422) (lf 141304359002361) (lf 139653412798566)))) (node (node (node (lf 1122437) (lf 11879702697) (lf 139103322218715) (lf 3383707)) (node (lf 46732801187861) (lf 101717107974313) (lf 130307497435301) (lf 3506553)) (node (lf 10805829783) (lf 140200551833759) (lf 139104127639757) (lf 10200743953)) (node (lf 8486322024707295297670) (lf 1053955576194228418) (lf 141303956300009) (lf 123157516910646))) (node (node (lf 368657) (lf 1387139475112755220) (lf 9298154428528259072156) (lf 3408169)) (node (lf 100615582834835) (lf 105016045559979) (lf 9076843046387410583718) (lf 11275378728)) (node (lf 725166411895472272) (lf 15235342531) (lf 16040943823) (lf 15301640209)) (node (lf 8560118009301034107016) (lf 14966989007) (lf 2072701) (lf 123159530176596))) (node (node (lf 9961593105864873607174) (lf 11437260579666835849238) (lf 14967070879) (lf 3522871)) (node (lf 101715094462601) (lf 8389107771) (lf 16712016101) (lf 16912523388)) (node (lf 55528894341157) (lf 8412670172895966150788) (lf 16040960209) (lf 116558433779736)) (node (lf 4094009381) (lf 121510330671253) (lf 141304358887647) (lf 128657893703776))) (node (node (lf 1187977) (lf 66524279136309) (lf 15772459235) (lf 3539301)) (node (lf 837756402579759250) (lf 1135011022027194524) (lf 131407411962027) (lf 14630469639)) (node (lf 56628003282983) (lf 14027366537) (lf 2023651) (lf 136350717116456)) (node (lf 7449600047) (lf 8120868889) (lf 141304358969569) (lf 138555109113976))))) (node (node (node (node (lf 1597573) (lf 12819226795) (lf 121510733373595) (lf 17249018081)) (node (lf 1543675923) (lf 66524279136297) (lf 15504007331) (lf 3309933)) (node (lf 4093878293) (lf 4228309039) (lf 1071986469458493610) (lf 15301927012)) (node (lf 100616656707747) (lf 127557309071496) (lf 16712130791) (lf 116560312827956))) (node (node (lf 188423) (lf 12148170915) (lf 139103053766861) (lf 3326221)) (node (lf 117110136283283) (lf 136901614297241) (lf 1062977070777794724) (lf 3441021)) (node (lf 14966579355) (lf 1144019320927797406) (lf 16980484301) (lf 12080783412)) (node (lf 89464347826477860678582308) (lf 14027432139) (lf 1153058410315186360) (lf 139650191573046))) (node (node (lf 1679505) (lf 103915996881045) (lf 15101321435) (lf 3309873)) (node (lf 10671546515) (lf 105015911276715) (lf 57731273498665) (lf 14228168788)) (node (lf 12013838499) (lf 55531042086981) (lf 17114718415) (lf 15704662122)) (node (lf 129205167038635) (lf 14966972615) (lf 139104127525053) (lf 138552693194836))) (node (node (lf 1433735) (lf 135802102669479) (lf 9371954918371161129118) (lf 3522881)) (node (lf 828750302635278472) (lf 103916399665325) (lf 15638241449) (lf 10201653272)) (node (lf 125906229436579) (lf 15503843527) (lf 15906709713) (lf 138548666662936)) (node (lf 15906218155) (lf 120960574849172) (lf 140204310257855) (lf 128658162139236)))) (node (node (node (lf 1335443) (lf 16040583343) (lf 999920078253801626) (lf 3227907)) (node (lf 10403111059) (lf 8120639541) (lf 1876069) (lf 3482023)) (node (lf 14832345243) (lf 69823216705591) (lf 68726792478821) (lf 15704580202)) (node (lf 127005338427555) (lf 129206375243971) (lf 2089207) (lf 128654940913716))) (node (node (lf 1237127) (lf 12282388627) (lf 123709890928797) (lf 3260687)) (node (lf 117110136348821) (lf 136901614182553) (lf 1612345848116068390) (lf 3441023)) (node (lf 1318945) (lf 1441185969646010400) (lf 9298226494919463764140) (lf 12483436602)) (node (lf 92919941079177) (lf 14027432133) (lf 1024059) (lf 125356808634426))) (node (node (lf 1417373) (lf 846776247694688404) (lf 15101321423) (lf 3473717)) (node (lf 1253401) (lf 855787295844221098) (lf 15638257893) (lf 15301910628)) (node (lf 15235080355) (lf 117111747289283) (lf 131407411994799) (lf 16912621692)) (node (lf 129205167022243) (lf 1712335) (lf 139104060407996) (lf 126458467762266))) (node (node (lf 1695919) (lf 9076653869361651925158) (lf 141302345490653) (lf 3318163)) (node (lf 102814874558611) (lf 139100906021021) (lf 16712016041) (lf 12080701492)) (node (lf 125906229502117) (lf 15503777987) (lf 15638077617) (lf 102265856147496)) (node (lf 15906218149) (lf 14899789974) (lf 1153061708849987774) (lf 128658296356966)))) (node (node (node (lf 1089541) (lf 3288703017) (lf 68725987057749) (lf 3482023)) (node (lf 1220629) (lf 8120639529) (lf 128108474425541) (lf 3424633)) (node (lf 14832345237) (lf 140200551866543) (lf 15906726093) (lf 16912539772)) (node (lf 8486285992611741450374) (lf 129207314800843) (lf 2023607) (lf 102266795671606))) (node (node (lf 11342651529) (lf 1482805) (lf 139103053717661) (lf 3277079)) (node (lf 1237015) (lf 1116994424628641944) (lf 9076870068535266394310) (lf 1089553)) (node (lf 6509830173) (lf 13624713411) (lf 13503584176538449985582) (lf 14630920282)) (node (lf 8560081976655523119240) (lf 15906611405) (lf 876635) (lf 138550948364346))) (node (node (lf 253969) (lf 1396149973103861798) (lf 140202833862815) (lf 3408183)) (node (lf 88520954929301) (lf 855786745484361882) (lf 15638257833) (lf 15704563818)) (node (lf 1351717) (lf 15369609413) (lf 140203773452463) (lf 98966247473176)) (node (lf 3288703013) (lf 1744981) (lf 141304358953199) (lf 139652607492186))) (node (node (lf 270353) (lf 1515577) (lf 1153045214564843680) (lf 3391845)) (node (lf 120407194820755) (lf 1135011022429913260) (lf 130307900334251) (lf 12483354682)) (node (lf 8412526040113556504708) (lf 13356277897) (lf 1153052362329948336) (lf 125355600674856)) (node (lf 7449485359) (lf 135254830006422) (lf 17249067261) (lf 136355146301546)))) (node (node (node (lf 1220741) (lf 11879686313) (lf 123709890977949) (lf 3178765)) (node (lf 86321931657363) (lf 101717107974297) (lf 1062977070778040516) (lf 3539321)) (node (lf 12819112095) (lf 860289795624386718) (lf 139104127639725) (lf 10201735192)) (node (lf 1384489) (lf 1053962173398221003) (lf 140754200477928) (lf 125356540198966))) (node (node (lf 630801) (lf 11363464596172608667668) (lf 9298167940976408625308) (lf 3424553)) (node (lf 10268893331) (lf 105016045559963) (lf 9076870068535266164902) (lf 12080685108)) (node (lf 1008894837821505680) (lf 15235375299) (lf 16040943791) (lf 15302008932)) (node (lf 102816082665643) (lf 16040730831) (lf 1711436585126035516) (lf 125358553464916))) (node (node (lf 1302673) (lf 105015777091763) (lf 140202699612367) (lf 3350935)) (node (lf 6789122479188201341064) (lf 68723570860085) (lf 1908965) (lf 17046741118)) (node (lf 95119098552483) (lf 1630279) (lf 17248936169) (lf 119856968712216)) (node (lf 7315365933) (lf 14765695172) (lf 141304358887615) (lf 136354475212896))) (node (node (lf 1319057) (lf 3825655849) (lf 15369789635) (lf 3359079)) (node (lf 981871590655615122) (lf 1564735) (lf 131407411765419) (lf 14630838362)) (node (lf 56628540153895) (lf 127557309087940) (lf 2023603) (lf 138549740404776)) (node (lf 11879702695) (lf 8120967193) (lf 17249067233) (lf 139654620758136))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xda425e48698a8215e2414c8290c95219e111858b054209ca432c4d310c7181c2cf485f8b260da41f942df85be08e242dc27b02fe08f4257864910b31ab433f48578756218a428c4a309420ed42928054902f0f2440b4845839e142a40cc5870b05205e10780708baf16142fd85ea89ef13dc3ee85ab0b621f843f18851102e206442884f70fba16dc3e5840d09ee1f742d587e11032175c2d887e3057e210e2fb85f0903313dc3ee85b70f96210c079873b10a216ac3f086cb10320bb402a88590a4e1722421c4f70fba16ac3f085b10fc61b2c39d85b70f9621442eb8703108a0c5c2fb88430b920bbc1768055075a10422ebc4f70fba16c43f185d70e061cec2db87cb0a9221122ebc85109ee1f742d887e30b561f842db87cb0e761c0c2eb85df10b60f1420782bf0b99175e42884f70fba16c43f185ab0fc216dc3e5873b0d96215c40c82ef00aa217c2eb840b10c70eb42e448618586103242fc4f70fba16c43f185ab10aa1f8242bc4f70fba16ac3f082ed1033214427b87dd0b5620643f0485189ee1f742d887e30b561f842db87cb0e761c0c36584270852015417688510afe215c42d885f10b217ba42fc845080a21760df82d290b70c6418b807090b313dc3ee85ab0fc216c42fb87e290af214411987030d9608c400a857f09ee1f742db87cb0b561f842d887e308be0e4c20982c910ab17dc2f7485189ee1f742d587e10b6e1f2c213873b0d9610a402a82ed0b621f8c42882cf03ce20c2428c4f70fba16ac3f085b70f96109c39d86cb0852015417685b10fc61c0c18c831700e2211442885db0a52172a429c4810b0521462d587e10b621f8c427c5f7109b151c2f5484b8cee20a63528694904b1a3c34044f790521f8c41284f709fe14040e681cf0e761c0c365858f106601c41e0839507860fdc00a80910b0520ce2c7831908ca17ca414c8330fc213dc41281cd039e071c39d87030d9616cc41487cb07320e5c1c8801500e2015407d82330852211a419c4f7104a07340e781c70e761c0c36585a90b5a1f8c3e58399072e0e4400a807100aa20cc07d82330632212608c82d0908f0b44420c12d081920ce27b8825039a073c39d87030d9616a42d687e30f960e6442280150cf703ec206462b8c2e19ea2eec17f04ad13de41281cd038e1cec38186cb09ee17743f185a90b661f843e580f901f603cc03888210a3a015428184270796102a2eec4f7104a07340e3873b0e061b2c2ee87e10b5a1f2c07c80fb01e62114315882100aa102c413c3b70a051776419883b09ee209439d86cb021e0b2c28e884089ef13dc20987cb0b5a1f8428a883309ee104c3e585b30fc616b441887e089ef20cc41281cd038e209c3e585b30b5a1f8c3f084f70bba145428145dd89ea17742e544f78b0213dc2e585e105a1210e168857f0bd9209e39d87030d96104442287e30b521f84413842900a920ce41281cd0e761c0c16288330fc6210c3f085ad0f96104c422c46108be01c2421c8330fc6209415e873b0d9620f4420c5f70a7620fe2f688358afa140a419c825058a071c39d86cb0b5216cc3f087cb05de20fa413c4270821209639d86cb104a209c2c082d5106620d43f185a90b661f843e582ef05da20fe2088837884e015241ac833104a209c2c082d505ae1cec38186cb06320c5c31580710a0e20f43f085ad0f96117c2094833904a209c2c082d505ae1cec38186cb10521f8c18c831700e20e2c1cb8832904f209439d87030d96209c3f1883f0c56142c41a82d505a608c41198837002920d6381873b104e1f8c41f862b0a16141441286cb107a20d43f085ad0f960e5c038831710560b5a41fc8270fc6209439d87030d960c6416982d7046208cc00a88350a1220f43f085ad0f961184209483d85de147241ac73b0d960e641c788338f9616b43f082ef05da0152413c8250e761c0c36585a90b661f843e58827073220a416a882b846208cc00a48298b521f84177882a904f142428e84290821209639d87030d96209c086882501f203ec410882f0c561f8c2d4882b0fc21474414482f8a0a142c0f883ad00a92096413810d0e761b2c3e5882f0b5a2092413c73b0d96209c07d80ef0f9616cc2d687e30fc21474418c5f70b95209e39d87030d96208441880f901e6209c00a8231059e20cc282850b0a3a0e5c3f080710b5220d2418c83101fe043c3e585ad0fc220ee28a85ce90631f2c2d687e10b661f8c365870310421cec075851d1061209e39d87030d9603e407988230732147428587e10b52209a41cc20b02a920de39d870307320e543e580710b6620d618b87e29067049439d87030d96083c0388551078a1f8c41485a90b661f843e580f30a3920be3e585ad0fc220a439d86cb021a0bb402a83ab105d20c629d8504905f1f2c2d687e10b661f8c416c5f70b9120ae39d86cb0b5216cc3f087cb05da0e4402a48298e761c0c36585090a0e1224245801501f603d43e585b3104f1f8c315c5530aa201c2310c62b0c1b01043068620904b14743f0482389120e6428448218912122c00a460b8002010430586a10c3d207e12b881d8d26206e3568654903316c43f188178bee173228ec51f0a3a015240ac3971027117c205481186d20fb2407c62b00b9203619c83370a05202e06183f29013029c1f24807815a0f92402c2970ed9200e141828f0f05) (q (ReplayFast.packedGroup 6 0x1cdc25985b30ea617ac298843c8cff08d42c1443d8cfe1d2c21e873f098a12cc4b1869b0d1e1a0448f49638c2a166a48fc4ab06be0fb2484c083010214c429985770a2a1d1a356c4ed056519fe339843d0e7e12cc022804312c6247c3a985850bde168c2cf85eb04ee130c2a084eb0ab61d0c39185cb05b2242417a8727062a056c395817f04721ab433f49638c0219ca466c4c5119a1d0a339c74f0b5a1cda21ec6730086011c4b1843c92cb130c437496389be21ba4b0c5931021257e041807f12bb181c23b495b844a2342498c4e310dd19ce33984df126125662c783ec92af08a42c146738966020c03f8043008e1484339847d129e10e44aac4df117d253e3028476921b148404180810c0213742bd46738a42020c0408043008e19cc23d84cd093e15ec3028359087119ce29080830102018403185590bee19ca485c58f0bd519ce26f857a8c5b18b402e46718a4220c232ac0830102130c486461d8ce619c22efc0470086177c2ff843a8bbf17fc3a789490bb612cc37186b90bbe160c41582c908260e644a345df8086011c21f8949062a1cac2ef85db05fe12cc041807d0bae1d2c141861d0b36130c1f68369070e1d0c1ac890a8c3b1d3c1418043008e10fc4a386930c3a19542c084b30dc6011402186b9104203ec209850105aa0bf4053894f0129254e00880fb10e9252625985f712921d3a4a8c58f0b05253e05b8258929b163c1f849499292252e2c785f2929314ec4a3c5ab0e8d24f603f807d055a24f22f1c5e30a0521be041807d10dd25163a3853b0aed250e11282d09283020c03e84c309960e1c1ac873e927f01fc03e827704fa0a24393871f127b02b4074493b87fe1c7a49ac74f125b16a43a948a989d21692259c4b30ea622a448bc5a90e9d244e03f807d01860a9c07348a99226018c02f8423085a119a34bc097125919fe32a867f04ae12b417f85310bd919de053824e8c2b01fc03e827705060a6448b872a8967010c023845108b610ec39d858f010602042fb84b30af615dc29885410e8624d426183ff0e3e13b439182970b361a4c30e867f095a12ac0bf835f10161caa309c0ad0e3d12ce489845111521d2c39d808300fe01f425983ff0e3e039c07483eb07ba0e02259c2770086011c228845b0876148439f88a90e9617dc489873b010601f4259893110d214c43a184c50b361a4c30e867f09560d7c1c244b384ee1d2c286858f0986156c2cd85ed0d261a5434b861d0c26185433f86770cca124c248834307ca12cc2768939856602b415b44b385fe130c13b826504be0fcc2c1835f09661d0c25784ed0e46056c0d0872706620a7c09c871e9153010c023845108b610ec2fb88a8925b0d0c1f2491d82b6124a489c0470086244c228845b0871244e4898733123a24b439d493782b6125227ec4fd05ad24d6274874a92670fe43a54931810602042bc85c10ae924be04180810c02134c2bc492d87f21d2c495c601003524a62c4859e924f14342484925810601f41b484d90709248e0bf84ac9243006c3a546598d32196248fc5b30e6d2476223891b8e6e24662d98752922f1c7c48ac0c301cd244e0238043087e111c21e4911801e0044246490f82fe1c8a486c5790af6150429087431217131439f48b38b1622ca484c06100be0bac459831e8d5b1ab4324490785b2173a482c2ab0b41240e4258492832306442604901883a173243ac39d0825199e2c788748c37186c33348ff8a6612aa47ec2a10446092247dc1a1065923e6180825891ef14342e748f582fe12ba479c22704520052478c30b04b91886310805c8a5f020c0408047008a1504434852f0ae923be16d832e91db05e425648eb851e0b6c11c4869810602042fb88688c3f187c020409b813608ea17cc33707520d7217bc2f9009e0bda474c5cd0b9610dc456409181220332473c545031e12e2472c8570735236e1b888da91c7004c1b784b7097a15140ca48e187660d7241bc045008e020c297857a8ca711ec2514641885220da30bc6410c2e1a6c2cd46338ca618cc2cd48df87aa11ca46ec18704e5236e2a184b691b307b402a48d7855a168a46ac57d02da138425048d38a520bc42e548d188fa160a467c4230b9d23361b483848c67186c34f461180ba184431948cb8b021412464c0fb0825231e15085a4918b0bac2e748c381f60b5a460c52300a9190e30d8642916b162445a463f8d3218fa00dc5891149006600d8019092922fe1ac849e915b149c45648bd84560c54168463d915e18f245dc369096d22e61058070916f13742cf48b589a6167a459c2a10b451a96331864b8d4a192a458c44707e122be3528676915b14a402a463b8ce618ea455c58907e122a62c788a4914f226c2cd48a589d2167a451c36907e9228629984b0913f0d541ef46618caa1ab4330489d8c2a1a5a44dc6970d32199244cc12d064d225e30b8640912b1164449c3970825224629680549113163c444488f8a8217b2351c6a50d4522362fd859e90fb13ac43e488b87aa11da444c45107e121ce4398640910f11741fb48858732104a441c61b0ca5220634a887f8d4a192c11e466d84460a7413946198c3219b2335c6a50cd521f615585a490f718ac3274879876e10ea355c6ad0d5521de42c869290eb116c1fb48738d1e1a6a438c22f045a0052437c359070d21b628d85ca90d7) (ReplayFast.packedGroup 6 0x143c2484979804225e24f0c7810fea23d43d349df8042007c12649dd8916276e113858293b3157c2b2850293af16bc2d487b893ab12242c149d386aa0e024e8c485096d273e1258251044e05ca4e6c9cd0eda0a043aa49cd852a09fc3ac49cb87c60f7c05789210f3f03f420842358006001411a42df8f3e0b7c3c149c987ca045c1ef471b8966108438d49c78b5a16bc3d549a383c2141249ec05101f9238e019803109811bfe0a286fe85bf056c16f471b8806109438180548e2f093412581ed02e51c4e26c85a48e1f0a2c385c15b04711c1e23e835307320d02381c50303ce142a37fc1e302e11bee263893c8def121447140158d8e0052379c6c10de51b7636e86fe8ddf1b2c37b46eb8db21bba373c6df0dd51b8e36b86e68dc31afc37146c98d761b82348c6d30d211a2e367868a8cdf1af4337465f8d86197a322c6c90c8901c635c80708c6b1ae431a46318d6e18c2016c01d00591ace01089a28073007401c40718d6601c2006c00d00e1002e00580708013002403840158df60052379c6f300291bfe38b80148def1c0c00a46ef8e260052375c71b00291b9e38780148dc71bbc00a46e18dce0052348c70b00291a2e38380148cdf1bac00a465f8dee0052322c6ff002918d637180148c631b8400a406780ce0052032c065002900ce0198014806300c400a402d805a0052034c069002900be01780148083197c020405d8cde0172311c68b0c4518be345864480031a4400046278d2218d202ec63100b9188e317805c8083189c020460f8c460102000c60f00012116245884491c700344714837810220da447c58d111d2476263891c8cab17dc32a48e7890e239a05cc0270171086603c8218938b138c4c649a383c6268a4bfc58912fd238601188e0812300bc04840b1803e02c2059c01f016508860408220827b01fc09e414180fe050201cc02d0071205e0198816819b00bc066419b8062066a0cac031032902d600f80b4827f01fc09f4199806206620cec0310339065e018819686bb008c1ae4177804205da0b9c02102e505d6010817482e300840b849218752248217cc02305f1270e27285a4938304e4146832e937f046421f89bd80a60bf24ddc397081526e622c840a936f14542e549b587960ef42bc48a38b26228a46dc03701d122ee2c988da8d33164c45d464d8d3219324d9c5930b0526c62c285ec935f06fc10849ad824e0b424d5c5170a3201524d4c1c7059d18a6314805c934f079c0e949a58b1e11442f741fd83fa07ec12b4625808219bc31248cb91960b3a4d1c14502ed26860a6814b059d267e0f182ce933b164c26d85a49337073c167499986c20fca2d3c5890b4d265e11282ce932b16244c9c4ef0b49264616c898f82ae08e24c6c5890b49262e1b083ec9313116c2f945a789de169a4c3c357093d261616b82cf021a20ba460c5251181260e21185cd1303103420581f1021a215c02a497f82520c8e09683f086430c8c035832092fb10dc21a8054886310c4219805492f713142cd8877095d25e601184a292ef17ec00d497584fe25ce1808256920b13ac482496f8bf622d245cc031117125ae2a483170bd9257e10e85490af123a6474895d803e008c1f2494982520fc24a3c4dd094d24f60ad892312391a8609483f68c531a84314492390f608e2490c337073923ce00f81151159223600f802307cd21c608a83e290570c5413a48218b0a223233cc6b90dc623ca334c22b0b0518e634c8678887b0fec38f430f8d3218e2134c2690e960c3c300826912410c3e3a7830f087a177e2d7872e887b10f4134874b096616241f686b90dc620ac19d841305922524496430f887a09a43a5874f0cd212cc2c483f110e20c3c35c86e30bbe02fc41045df8b120fc4040807d00c2017c02286b90dc6018c02380cd01120f942c483f1001e0fb42c1897108fa120c0bb819d06ea06dc15885a4861f10f443884190e7609a43a584b30b120fc4334806100be1b8c0318047127a1c7c0668091011e0c3c3a9858312e2104c27d85f31216177c18f430f8b120fc4047872b00c6011c4a382ff061e248c39749478b120fc404780b70e9e1cac2e9806100be018c023832702720a04491872f05ba24d6197866104b1248e4a982d70b06247e280841290e312cc134874b010601fc021804712ba10fa334c2690e9612cc4af874f04d21d2c2c484b300861ae43718047087e0fc41f689130192245c3a9866901620f9419a88711043160c41089468cd310f425982690e9616241f6805f00861ae43718063008e22cc11185df0b0603f4410833d10e909a633482688d1f14cc491426984d224d2334c68f08791976334865c84d310f4134868f883a108c39d868187f21cca134c2690966020c03f85ff08ed09a62c784b30086011c39d843f04d225ac34d868f0d0225bc2988541123e1d0a4b8c011011e21d24b7c4b30e9e242c2d785df0e5d09a62c784c312da1d0c2a08269090622ea134c52f08f609a24b6c4c512ca1cfa134c2690a5d25ae2c7859b07fe24fc1f8871f01861caa134c58f0b0612cc030805f0a8213342f9890b0972177c134831e92d3140416b4949896625242f7496780be010c48dc09301f921c635c86e310e124661118582887b12cc4b0843c8ce717dc2a0858d0bd510f639b8673087a163c48c46738ce617dc48d443d8e86))) (q (ReplayFast.packedGroup 6 0xff415186ba84c3001c002800304c21bcc1158abc84c3001c00180050afe156c2c083d70aba1a4c40d826109721a4434f861b04ee0074010830b04b2095c0bf86bd036e084c198812f016e094c559801f003a038415a8ab1844a2af24bcc12f016e007c00e80d101c21aea130c27702f2098436086a18616095a2aec55b07ae09dc003800500062acc37585810b36130c4bc86cf098a2b222adc3d704ee001c002800315661bac011801f0ab6166c261893507ca1b1c1fc83d50d95156e00380050006156c36f853107ae09dc34d8693104a16d432f822b0d8215742d486dd0d421b5e2d886d68d4314c4003800500062acc37585810046008429c8691095614542628ab08abb0d7c40d86ab0afe0c2c12c85d5016e11041fb455b8a620f5c13b8007000a000c55986eb0afe160401180210a8215242a3869100e2156c25286cf098a166c34d882509560d7c23286a10bdd156e2ad855d126b008c00e838687af001c0028003157e0f5c003800500062adc370893505b20b9416d86dd0cbe172c28a86d7158616c436f4ac994861b4a563c4cb1207056c481859a958b04b45624ac38b9614542e6857f009600144b581d3158601c418c85ef158b049c1694ac3809201344278ac308be10e2561c455109d2b0600f801d027604a406f4935800a000c0038ab70dc224d436f8007000a000c55986eb0afe1ae4011801f003a0ff41fc86bb0d960f5407489a508a20e0409d88170bd524d6003800500062acc375828f07fa1aec49a8a270de524d6185801f003a24d255bc225156e2af436f493581d2039409780b712692afe4ae8014957b16d43614ab7957a11443658abf156e1aea55fc007000a000c55983ff0dd52af62bf85ef0bd615242a3894900e12aee2a4854700e12ae64eb86dc956f012400f801d02392ace003800500062acc36e86010afe2292559c4e91565289e00f801d144d2ace2bf8ab30b3d047607480e5023a04fa55ac95d0871182e1a383450c152ace2d485fb0dbd2ac625286ce955f0f0c2084aad8afe168a555c0ad04952aa617882f300a923662e585c90942046446c4aa787f61f22552c0f308212a8e16881e505ad2a860b684a095172a2c2484a9f862a0b3a27bc4f70b761eb254ec4f70f592a6e39d800b00121bba512c48314492a66150826e952f048c0664a95806e0e0a549c4cb0b352a46005800d005d28ce1488a32951f14e425c4a8d8b2a160a545c34307bd29ee1a18a7a905318142e64099905208ea000c0990001026e146809a951310641f14a8788a6113c51b4a85804a00a4382889182b606a2295c52b11212a0e0d6815b0e7929fe23e851b0042008c25244b394fe01fc04184b308f12a0621683e294ff01fc041847694c311ec5304a7d885a285252ec4191429282e14a8a5c82f705ec25646278c4e16d43ca46278c4e0aec4eb46278b6a189c40086010b6a1f8c3ff8a0b149b0fe43e44a0b8b6a1e043ff829110020b6c51987ed0a42282c34a864b1499282e2cd84c30992282c3fa4a4d8f021ffc14882db149929ee04b83e694f3162c45447138b0e1c4a534ca69081529de289849e94eb07942824a73899a11ec29084a094e30b6c4e04a6f816e217a536c22d14d7122c2c14853845a214a47bc2d911ed29a6093841094cf042c04580b094cb13240bf8a63903e166a530c4cf0d31297e28d85ce8c4f0aec4eb862694bb0c1452c4a5b87fe1d5a52cc2dd02720cba52bc7270012003400586e094ab044c0744a538186165c1384a51854e2712526ca33149a1fb2527c4c70929293611d80971489292e005866e9493002c3754a4786b2129a522c35907c9289e06180e4942b0d641ef49838b162852313c2bb0c5a189c3938793144e260c3c34a4389aa1a62313c6270b6a1f8a516c3fb0ecd285e23e84a08c4f28b42da8a210b6a1e041fc87ff051628240fd8589116e28242cf87ed0f4e1c3c324881b04ae05fc50b41fb86021e9a0d6c07500f206b20fbc1f703f6069a0fec25903fa189c05c4a418b2e285251fc72b12261c7a486c90d0e7d28f6352823a9477122c0e2850494730b6c099832e813b027411d4a2d8c5a0aec2da8753145a200251bc00d001200c251ac3ff0ecd28ce0ad84cb0c6718cc11c4a318c9a08ec517c09707c528b64c187c8930317344c085c8945714742e549e7878624824c1c4230b9a17240f8888d130628a408a805510ae104404589e69453108c1f14a278f16006c1fc8790944b14e425b4a2387f21ffa510c3fb0ed1287e1fc87ba8d1308bc2c140418a2201043444a1d8186217a50dc7410e12188250cc15b0d2d285e26987f48d2f22bc32584950d2e08f250ac0c307e1284e2cb83ec9017165c4054a118946127c0f78170941f14842b8415982b208e245bc589116d283626e84a0941711ec45f4a098b160a9c2d147378e6e0034004800b0c8918b62da85bb0fad189e313862c940f0a5c147876a940b281414382910f0528163b5827d0ed91c3e16d870e940716d42d987aa9403070428349ff88c6119400649fd93d60cf41f949fb839e26124fcc7ed09961e024fbc209041a05520c7c18f098127d60e789ab0a0927ce4d5850293e301bc1e1850b0e0607424f7c4d5096d27b62d785ab0f6527ae019802f07e527a62d685ab0fa127964f287fb0a1e1fb24f3c12701f9279624887ec93c7) (q (ReplayFast.packedGroup 6 0x1bca407c96110be04ac066471b844e08a400e46fb955e1032364c71f0016003400486c88dbf09e412b400380062aa236cc003150d1b4e0018a908a57000c29546cf800628aa365c00311b11b1e00189808d87000c51b46c1800627d235fc00313f5019e00180668d77000c4f946b780061c6a032c00300c900be001802e80d3000c0344031800600c2358c00313d500ce00180328d5b000c47146a9800627f2335c00312f9191600188c08863000c218464180062612319c0031355183600188ac8a3b000c32044718006214202ac00300a90fd6001882e87af000c28e428d800620f2130c119021e0b4a10ac3a9073507e60f28260803b000c00e41f783c607420bec27d0c65008e00a802187f21bba00fc24b049e0aac0b9401d8afe27aa00bc5f90b91001e17285be800b05f40fb84ac8007005c00380050006007435f801f05420a7c47d86ea803f07e400ec01d04ee001c0028003042a0a34364401d802e008c00f801d000e00140018ab50c1a1bac1fe83f90d761b2c061859701c20084369836907ea11c41c0402180421b3c0038005000618343758ab507fa1aec00b8a27054619bc265815b0b361a5445783d707b2293a306cab5157a005c1fd86bb054e0852301c4830a9e156a2d0c5f70bd91576301859e85c30b840ae823e87af0084367815b10fd0e9616d86fa846b032c13a41f983f21afa10aca27002d07e611a89de83eb102c1e58502826b154422f85f2826317cc2af85ee80e3030c458404b8416065a010c02102621b7a010c01703ea1b642c5804b004600842fd84dd0b42128c32982a5026a0c6c18e822100e22aec4da85d683eb257436383f90d96137c2ae41358afa005c11a80050bda17bc55d85490256065c13a4131800e001400185b10b521b8c53f86dc81b707e40fa832c809b03e4206404985d6093a00bc0db0d7e1b0411a8049003e001c002804d0006008400b82ff06020c2c32f86df026a093c17586dd12ba10fc1eb8215026a036c35f8003000e001411a801f0042257436386cb049a04c4353889d111a1b64156821787f61b2210ac2d9046a001c00280030b7e16ac2d6850d0dc6191429d821508c2117c0388acd039a102428342158be615f449a82c5081904d6360801706161b7c2ff80170d820c2c36f82ff1349005e00b813181b61afc11a827713bd005e06d86bf046a007c00380050006008435486570cb6196432e88af0cd62094332869f111a1b64126824f05560ab416c866f0d920cbc1968215042e04c409c81350d961b0c30386ad116a1a444bc86cf157e1adc3588017095e12b41dd880f0c1a0d1c24883a501a60f6a4bcc0230042137455b48fb92f21b22354c007000a000c3548665113a23ec375888d81b61afc11a801f000e00140018021049a28e435d82a90cde166c265888d0d9d25e61fe8abe91f71b0412b8259016e036c35f8235003e001c002800300420934155866f02fe217c36946d78c0222d2354c6c104b2036c35f8235003e008412782d90d511b0e06d86bf0d8208d400f8007000a000c010824d055619bc0bf86d30d7b181c45a415985c20562120c2e10472075e0eb832c81b7001c0028003157e001c002800304821b7449580db0d96001c00280030d79090612086c28d7b0fe437546b9839a0b5a120c0db0d96001c002800312ee0902354c979065d095613c86a70d52193432c861b047223ec12a40db8006001c00286bd0dbe11442c780db0dba2acc35d86b90b5a19144588959018217fc485881713491af60018005000e036c23bc5a90db9036e0018007000a036c36f8477088e16cc32244778c0a1b0406d86df06162acc35d8003000e001413c801f003a11dc2be85890b261bac34886d70b361a4c34f881b0c3616c412c86e3016e0384097832f05b226da23bc6c101b61b7c1858ab30d76000c003800504f20fc405b82590cb61974412869f07da0d7c1b486910d7a001c00280030b460abc2cf866f098623d21dfc1cd0a1504ee107832681b72acc35d858f08a217e42f585ef041e2b0409d80db01820efc23b413b8d72007c00e80e107ea04ec40b4ac195661aec5608aba959b073418b82d69597074c16a409d85c60272477c279060223ba559c007000a000c55986eb1473257451c43bf877e01c2559c007000a000c5648ab30d952b262c4860711492b0e2d1859f09de0ac255ec6cb09d2157255bc4a30afa167a446c0230042130c264888c87af0f5c3654ab5800a000c0038abe95670fec55f4ab187fe1b2251cc3fd0d8d24d6167850505b214342df488d8ca61b4a36bc0230042130c26284a30d9d0c0e1818a38858317e42f542618582074212fc44b0bdd08d60038005000608d413086dd0c0a097c365426184c21b0e2d486de8d7b1bac2cd86ad898615761ea893484bf001c002800304bd156e0e6850487af001c0028003082a105c446801484c308d40018005000e17fc365825f9566090637583f9157d08d613086df000e001400182350dba156c2bf85ed0bd604b400380050006118c03885af12d6197a11ac3d70ab615fc13086df0bda097c2f5812d00920134228845b08c601c44b5823504822ad42e642618b02008c01082610d9e129428986d684c30f5c2ae86950c96098435e8ab107ae2acc35646bd800e00140018ab30dd6088c11586e10d86257438786c70d7a) (ReplayFast.packedGroup 6 0x295c17286af0d4e09a451846af80c6018402f867914ae1abc1f148378a5e01cc39f808100fa1c1e27081bc8cf3195429780730e7e05b433c8707015a0aa41264707896624ec39d465580e6195439f46af882a001a32ac353146d184e157898c8a5f1c8c309852f12821d2a30ac30b0dbd184e309858f1259184e297874b0c261d0c39186150e560a1c2cd869b104a01cc39f804500c2017c03185ab0b5a16bc47a85830e8e1cdc397835f046608c438386348c2b165c30a46138a5e184c47f874a8c2b01cc39f85ab0b5e1d1c397822b11a1184e2d487530a8201842d487530b1a0114039873f0b06184c26684b88c2705340ca452f80e624c439f4073925e1abc3a986550bee01ca247c14502e501ce3a586130e3e25b43a7852f0c2a143c030805f00c6295c17286550e960a3c2af848f0c261c7c02284ed14861c8c3a1815b02fa01cc39546158a5e123c3a586130e3e018402f806312da295c30a84ed12061c8a351c1cf0a0914be297848f0e96020c03e89630d2a22bc1c38343092114be357875301060204286850f13be15d2247c74b0d5e1d4c24784c3098a1d0c2c6852f06d2289232ac74b0d5e1d4c35184c30caa20da351c74b0c261c7c43486a312db12cc39d83f904d226143994945815a093a351c4b30e761d3c4a2806100be018c52b828f05ca258c34a88af0d46192c0038415082e124411d8a7b0e6521a6434874a9213003c05948db855202b446d486992121d0c357875309aa21a2484c6af0ea609a4259873b008a018402f806309520fe4399858f12121734340858307c619f416c8679012e220c52b828f0475251635789450ea5184e259873b0c2624be35789b4922f08942ef490992121abc3a985f704d217242868743010601f441083870e960d0c4b68490921309a435787530bee172428684c3151520de3578753091e020c04085790a7620da35ac4b307f61cea340c34b07bd0b863a584b30d0108fe00880b080e7030c26289630d2a192c457807f00fa01cc030805f0d6a018c07080e7132e025c1518a5705c21c8c0ad8ac7149e08fc1d182e305ca010247fc4b30e760ffc50e871e83b3076410c48f78b16231a476c22315311abe35780450b6a26ac397481f8b2e160a36bc29715251abe39586af0e4609fc40f88cd0e861b5c3a58a930d261aac47648cd84fe131c0bf84ad0d06197435046d78dae245a40fc81f0e86245c298892f0e961cac357872304fe132c48b826900c2017c03188cd14ae056c56388f702f923362da85b10e5e1d1c175883a903f1cac48b85310d5e1c8c13f830b02fe2424300874b103e2332357c08301021abc29888ff0e9613ac4fa857891ff1cac357853105062334349881b0b32174c47f87430a661d1c27684b3010602042bc85750a2a182247fc0450b26135c25c81790d412336022859b098a290c3a146af8e56020c03e8a390e960a0c47686af113a166c26188cc91db1cac141830b00c2174c02f8327008a018c2d485d50b6216d42d9874f08821d1c397873704d21454205840d073203ec47f8635039e260428282cf14ae14e416c8743098a166c0be869b02ae20944768154947309a42d887470b521d3c30089fd8a2a1722393c097047602b439349cb85ca08ea4d5c5970cd112ce4d587530966245a4b3c2a70b49243e141825c91ff024c4b382310c6922961cc840a808b243c3a780450e7612ce30284b28d030fe439d461387fe1d2a022c8a50e96011434041db83b60cb2255c5f90b990116134857d146e0ce41f184ab091618d404483f313fa1cfc031806100be09a41f18a37067212ac2458635014e295c452874b09061d0c262834301461c7c149859b0d2a22bc24a815b0e4601140bb808100fa0d7c1ba897b02f206da255c7470c2627f439f88a50e96020c03e838506d21d0c262835f0956209434d8962895727f439f88a50e961314487874f0106020447f84ab0ea614c42fb85788c2709a41f18a37114a1d2c2be84c306ea0fcc1f6808909da1c8c4e5862b0d36166c148829b0c261c9a4e5ca37068627f439f890f0e9e09a402f806309221254286815b0b92173c41687270c0a119c17589ca946f09a41ef4a2b85fe27024fec47b08fa243c3a784df0106020403080630a4215d42bd85f70ab1243e134890e927f03ec16a490f914a1d2c2be8083010201fc03e89fd08ea1cec51583f907fe1ccc38f8a1512c20fb41f883df1482028c39f874306be0cf41ba80d90e5618d449f814912f606f44874a2b93fa01fc04184750e7622943a583e30d01289e287849281bf01fc03e827701be02f4141872a93fb24b402f806100c6116c2d6873693f70b6411f48a5914a17ec3a989f58c02245a4f9c33906b927ae07d8410914b15f4452494581060204286850f1289277e29d8746936b25dc3a949ab8bfe12ca4cbc07f00fa0a7c07344bf8afa12fa4c2c0ad07c52606175899692fb09cc025827092f3073c28448fb849a092408a88fa92bb0b9c1748054926b089c240824d049212842518115076a23ee0f880549073122c27981ef10721902471c23104661bca46cc57f05a20b5c08c81e500a9230615582ad007122b61db811900a922362c9836910be290c25f89d1017e121c018443390a210cc218860d10ff0bb42e548518b9a1724177860c907b0f5c17985cc905f1cac0058009001a)))) (q (q (ReplayFast.packedGroup 6 0x23cc1fb4aa986ca0fba54fc3150be52a664b585ed0a8e1aa22b6c56d0aca07ca54bc3e307be04541da80549523103420580f307220152352c6a504712a2e15382a500712a1e2c483ec93530bb44d444ab885a12aa53fc4ef054a16923acc29905061d6253dc5b90b6e1eaa525c817147229262e585c9086a000a0eac1e503a928fe2e685c91473149c0014a378396002a518c2d5024a03fa50dc2ef13ff0bb402a49f58b9a1724177852a93e317dc219881712730bb433544338bee21420efc2491272093a0eec6050865076e0ef81da83af07740eb49df81fe015409282ed03860b3a4e2c2cb107926de29e853f001126d64da8489091619ba4dac5030a12082429e8916935b10044e348ad8afa20423f2c0a307c51dde456877709921f92456c4c509961de2003c0071159230600388c091b3001c46c4433800e10ca428c00710a124d600389348007001c00146d9800e1b62295c0070a551b3e00386ce8d97001c36546c7800e1b1a360c0070d811afe00386be8d77001c35d400b800e002a004c00700110036003800c91e7001c4ff466b800e19aa322c0070c8910c600384308c83001c3204633800e18ca474c00711e5205e00388e88c1b001c306451d800e1472238c00708e100e600380388c1f001c40b4055800e01521fac00707e90f5e00383d6851b001c1464107847208f424a81070746183a0aec4c502ba124c0ef823886cf0d9c1d24997800e0114004800d001600cc1d24915854624524c6c5150a0d25e6003842508420152089c11307c505de0f681768cfb08ac2c7888908a2032406585f307da0f24354867d04120b5c08680fe92db17fc4d2496583de093a4b1c007001a29224aec00712ba1194231800892bb001c2328463001627fc37549418bda12fc13a493b876a0edc1f348fb800e05b455084a3076a23ea499c57d0ed924c6003895c925f07b408c82fa925b07c40f78250924b001c1eb8504922f001c0068a4a92270f14486c4130cce102c47fc10f0d5d23d61f888838112033233ec317059e08242f9432b825a26b20d3c27b02fe131c0ad84950cea19f440d86431106095c0d3832b047110be2bf8581097a274410681948857001c215842f00a923362108410917320fc40085ad0fad20fe2d485b30fa9171e28a80070b8e20dc41c85cb05e20bac335843114061ea43d6883f0f7121be28485030412074241fc3f907f61ed42c788d70eb51796003800b0012003432f45c7800e20dc41c82bb0c5a26dc17880030232171c1d5883f0bca21aa434c50310d2141a2f2c57d0bca140a41fc62d107e14ec316486b800e14ec35d85070bda21a6245883d840e074241cc007084e10a400186ce906f001c41e85c88edb001c1ac8a15093e128c4e483b703de01523a9c3c106760e6a3a7c013072a074a3a5c4db10d51d1e06482748d5f048c3574743825a1cfe092840c8e7703cc16a4733889e1cbe1b283ec837713b40dd40e781ca039a395c21b0aed1c9e06380648e4704a404a471f800e0e641c880f301f6015441c80668a6714cc466470787560e7237bc27911f11b4e3d7815b0edd0b7e16f876c8da304a418f46c38826102c08780fc8d6b013c21f46af811e03f2297c0070bde14bc2f546a9800e0024369467985f2104c205810f076610fa32ac0c107e105060c4826e81cb04fc0a08111006e0392328c11505f918d615282d70296065a30cc0070016003400486dc8bbf0e0c1c283af06b914be0948816837700dc0dd44bf841a011225dc0cb07e1011600380448967001c23289ff001600244178031005e09d221ec57d0d510f6e003810b00a90e9625f84ba87030a4456342e18da2286a134c28b07490566145815884ab0f2c4f841f98b261bda0c7c487031d07de245897880e3165c038416184562a7a06fc15103f101f60a281f680e7023c54b4063800e002c004800d0d2101860038009001a002c356405f81460252023c0071171011600586c2800f01cc39f84df000e01cc39f886f00f9001e0b0806300c2017c06f8a5700e61cfc259873b008a001c172850d04aa128424f873302ae0d0c20b86b504d21cac13c80b10c92194440d861907f21d2c1ed8097008d09a6003850d04aa1ccc35a871f09661cec489893284ab01cc39f8045117d05863a780731219037e039873f09661cec06f874b12621ccc1fd871f055a271206fc4b30e760ffc4b6871e81670b94058c2790471020e11885828103088c2cb80c3053e09ca03fc00f0161001e06f873309661cec49980070b1201142c1407d85c21cca023c71f00fe01f407080e9147e02dc157892504b61c8c0bf8742800f037c39984b30e7624cc00382330bbd001e48b800680870ab44c6400789661cec06f8733087a037c02180b3008e018c030805f14ae1c8c39984b30e76105c03f807d12260b9400380e10e5601cc39f808300fa02dc12a83010e5e08c431a834d06c20e02023c0df0966011c02185bd087e01cc39f84e5010218d4031806100be16a42d585ad0ea61d1c39b8399029b116c20540df80e61cfc06f89310e950206039873f010201f40b0814d036d037e259873b1276195429780730e7e19e40b086350146037c134467980c6018402f867914ae14bc039873f010201f4357870700e61cfc13b89650b360b9434a864b0e4d1abe41b827704d3018c030805f0cf2) (q (ReplayFast.packedGroup 6 0xca63d287f30ffa29943bf426b86ea09ac192c58f08b60fb2135c26b01260dd4192812d080611640a683290d52207e2cb83f2864b09ac1ba83ed14260fbc2be8129165e0ca2135c4e9103e04b4049826b08320dec2118555064a182451cc20f1471207e049826b06ea10942aa87e514260fbc490812900de0ca23f2c3ef0d5e104a2aac45b06ea2562207c22d045e01a2190c06d024a2484209426b81260ecc17c837511c227cc008840f0fca104c2aa83210b2e207c13583f28aab004c00885e10bce117c2aa85cb000619fa3f2c09311c20dec17c87e516aa04b45ab845900192d5e2748b298402083c5944b5581260be44708011127b103c20947e58022103c22d8412881f043c09280fc875f15840f9409389be024a12ac931049d024e12a874316aa024c1d78b3d064d095622d8b548127103c3a1825501260ebc1888b2f127a15f41ba87e507c6220c1f94b5584aa024c1d78b53914a19ec5a8c02f00660fba5a4c2830b35103e12a8093075e0be420789eb081624f44dd83cb001a005403484e912c6111c1fc8a9a9377141c1658410927b083c406806684ab137c12a43519376002212ac3af012609543a1893d06a20ebc3a18b49167a0ca25a4c3af01261d0c1a88815001a2d060048b0b80662d0249ec9b908190d461d7809304aa083c597880d0afa019c1ba8b0b07c5095617c840f029a0d442058255079627cc029886886a30be449e8410829b083c5008868812705341ac814d09ba0ebc0a6849b01260d445a48b4b088e11640068009169f008c3754b4b8cf62d1c205435180de081c100892113d6104403382bf01e60d445a54b4380120f0c4f54b0b81120fca347c7ff1686166a33bc2290ced125e3fc87a50fe61a3c3bf40939692053424b809306420c9403789211616173c208810d01fa08bc40f4b4d940e166a5a5c1f300a92c2e0a684dd01262d2c5a483250402083c223837b16152d2e5a48093064a01bc490840a8127116c0494b4980da248420740e981c2099407448138c4e1ee2049c093081a102c09289210b3b01bc18f4093829a125c1d785910b0610342058093168d053640983af15e203ec5a3840b057e173c164874316920534193813b040216740334b49862a2c5a5a3c921066e01a25a2c22304991b4e369878496871e9c13e8794967b11642cb800d00121ac259cc2a90495204e4098af1024a26e659183e2902726e417c8b39102519a62c5866890272cf458b82f9081e0dd44098b418d52199a59ec9b905f20ebc10783170402104420580fb057e0b2403385cf0b392c9e14782790f45167619c837b0aee2c9c2ce858293732cf417c840f168226e449e4b4185f2104249ec00d001224f41ae4b3d85f2104459e840b16820c841ba8b428b7316e42da85b10f6516e63dc85b90ff52d0e2cb83f30d5e04342e74b418bc2172259ec2f9167a102a591c08b16452cfe4f687b70b721fe259ec201041e0dec2bb84e90bc22ca258fc7c707f21f8258ac7b70f261c3c3bf479f87f21f621d7cb150e86002c3cf83af15e20afc2e78b150e86002c18b8b16875f2c543a183af00152afe1ff8768875f0ebc3cfc48b165d0ebe03583af001e2c7c57843af89be0eba0e4c231041607240aa43af8f3e2c54009835d05f20ebc20584e9025a002c100831716722afa59dc7590b352ce62e782bf08212afe55f8b2893cb20043f689e516692cde2d887e6962f2c1458b4b358dae1e023cfc4df0f3d2cce4eb8b318b6a1eda597c20f040e1412596c7a907f21eb23cfc01306ba0be420780510f3d2c5e58b880095eb2bd43e44b2b96321ffa594c577164f111c304440f825a0494207479f801e1e7a592c31d0636002a591c10b01f92c8631387b6963f03f408583e293c712544f1878f02b61dea58ac45916292c76502859a962f16a458d4b15962a2c5a58dc5b10ff12c662d887f693cb212c4f24b1780de01b43978597064d2c5622f881316270f044ac4b118bfe11ca587c7ff15ef2bdc3e44b0d84422c2e304857696131fac3f9877f0f4a069c3c94b07890e2062582c5a90b561fea581c28f14c92c06177805495ff164c1f94afd80aa0e4435d473b92621cea57dc12902460b5a57cc42507c521de0ad828b035112b626284ad10ee166a57bc3f90fc52bd61fc84470fc52bce229844f1583002c5604049844a0122578c6fb12421042577c6fb082224841f34aed8a7a14fc354454b8a9617ca575c58104992ba6241854b0d312b9e40380ad07c60ecc335800302d20942572c95907e20dc4571c0c10d512ace1b48ab295bb119456e488d89aa2232570c5f714952b7e05f809495bb118c0224adb88a219ca56cc22f045a007256bc47b099e1db211ac12704560b5c19581e503a5064e23284630e8e064c11a8581045a2b1c2604235832609d411a83eb031d1d1e117800903261d1a56ac22d00c92b4e06183ef134a242c18e860e8b4315242d048f3831209d22aac31b063a00321b5c00d06d623ca1b3c55506cd2b1e1b78032955f032c5574235846a09d43a38aaf156a2b1c0174235863a08d2568c2e5065d2b3e25f84bc958f0dbc2604a39840215da414c5c9147220a2560c009001a1b9a55fc3cb025a083c005486f873221ba55ec5510be52aee111829d02812ade02a835b07bd2ad62438485005d2ace26d83a4955f15542ab86a891e7) (ReplayFast.packedGroup 6 0x137c24d84c30b9e0d0c176805506aa2dd458c8b4d0d2a22bc2d887e70f1e24dc3bd413d89aa155405d8b4f0462137c24d80930686130c205840d16de0dec276849701f203cc0e182cf05b20bb40f585770c1211d409e8a410f432c242d587a096df102c20683a901e601525a7c0bb1696279c4f586e308b616c43734b478466160a3d0c7f70fce1e3c3bd87a102b605f2594c1c302a92c463f687810f2a069c3d34ab196521dfa4cfc1cf05ad126e05d8093044a126c55883b307ba25e4498899f04a92ac627480bb0936024c4c283e3015e029c5888355044a24c402a82cf03861bac55886ee9623126c05d88c501260f8c057822506f60d54588893100aa0b3c0e38b1689372dbc27480bb118a024c24d89eb168e2d3c0fb8b978aaa2c5a5cac7f70dae1dea5abc30b0f452d1e05d809309362d5a588c44b16212bf629d8afc893708941d482f91262126c167894304aa03ec1ed81c703862d1a05dc4e9017528ce5198af112422d160368b228bfb088c1508b450b06052438b425f8b0a17f412f497582fe25d25bcc22916f12e4e1fc87da9723023c01741fb83f61ee205dc4df01752e2e05583e283eb0e5c0fa4b87851e1e525c1c223053a09225bdc76f00a92de613b82b3044e2dea5b1c04f01e2019c0e845e38bc6102a0c7c3010f310186030818f0d59026604c859a96af111c2054ad5811200ba565c2b70e2d28de28182090a1126de2a98a0091c304fc070476f8aa60704282422f845e2b522a5c58d0a951b4e3cc83f90f39125e1e2892081772d5c1ba80bb159627f42e7855f0da60d545148003022a0bd451d81e5092e2492369cacb1721125e2be82df87e6022435840c5891628dc28240bb8aaa2d5c1a184c3136e0ecc47083dd12f2125c276837b09aa2de403582df1706101c27d84ff0da62d8c133857f00ca025438b80c501760ada133c22704cd1b4e31387b50f5e1dbc36987b1140e2e342cd426782c60554126826703352e0e5c1806501ee104c0958b8f045202525c1c48b038a142216fcb790c12273451d857700ca07840f481eb0a0a16045aa824f016e0314313832905be1ed25bcc60916f214f45c54b79947615dc0f081e9043607ac28285070b020e5c1278b88936f13b44db4b0d94660f8a55cca69072201ac4e6840d0256113404a8b831619273607680f7170601524dbc375136e29a417c83e308ba103408586af07dd26de5bc8b5709aa2734298853f136e14f4005891700c6258c417868b052e05fc25649cd96ae13542aa8b7906520dd40498b9106aa0f8c519839715722e1c2458501139a28140cc8055043608425c8c35d05f2014420885030d5e15f41f94b7996ae0dd45bc8b84971f189c4eb87b6971b212c5274b8b8a7e2ccc5604b878a0a2ae451b8b8703822e265028618970f01540e880a500cd2ae605780a700aa28ec55c4b858b2e207c2c180c9091600ba519c40b16e21042502c009122e17944b18a570d160b7451942df940a2c7434a8693115e192c40d82df0f5e1dbc3698a4f0f610b7e47c82de970728ec03249cd80a20d741f180ab014a27345bdc6910cde197c37586f3060229925bcc223045a08bc37086dd0cde1a2c32f82dd14661baa5bacaf50ffd2dc60938b2293cb27943ff48f38b2e23ca3efc7df0eca0fec3e24b5f8ff616ac4004b578aaa16e2595c3050f6d2ca60ad87929597108c4704561801203f224bc41911c10ca63db87fd0efe1e941438301065111b63e1844987f21f7219ac4490799024e274809284d708945bc409396e209ac5948321092e126c049846d0a3a0bb442c800d066a0cdc22c856090b3081c10081f288db125c24d826b16e22ca41908335066e024c1d98859083e0154236856188260b2c15f81f30ade158242cc49701260ecc1358b71066e0cd4594832106a62cac009843f009e03cc08c8859062208ac5654b2b862e2e0c00683bd07a2104c087843e96530ce419b8509165e20341658413025a2d5a51cc59307d9125e5b8834b092d21663048b7b064d14ce1158a8c892f2dc419c833704d6024c24b851d0a6618ae0e385088a67125c13580930a3a107427684d506f62dc419a833706860bb45c184c316ea081c100831103e6055c31587e90ffe1fdc3be87f10a661e8a315caf7166e1254315869b16be1b5c3bac3f90ee9125e04983b309aa09ac5b88337066a0dec5c184ed06720d0c2618b290cf2104c20f82cb00aa208c24b45618ada07cc51c85610ceb0f340064497857e0b2c59589e513562dd459b820103e6055c24a86750c56216434d84970dae16ac3bd4b2984d62dc419b833506f62e0c0968459165200325c1c3170632003422f854707990c8609683209703164c5bfc58316fb08cc11886b096f70dec51c49e38d2a22bc4f14b7181260dec1ba855516e2108c20c826b0c1228e45ba4b79846205d25aac58109162d525bbc6a915da0e5c2834b7596ea0c9c094812d07dd2dd61898a1308b22cf60058b3c96e7116c192860f12150956112825496e3024c5b7c4df11c12db6165841296d704a43544b69880617a42814b678b5e1ed25b2c28714c92d8e2c189dd0452019248cc591123124f60088399127911b6224846f08da28e40064b61883e01525afc7c30b621f225aec1170232093a5adc29d168909ae26f826a96b30a7c5a24b57879600325aac09500c9))) (q (ReplayFast.packedGroup 6 0x1d6c3d642e389e216a43f386db0e9a1dfc414879315620b8a414c80714690ee628b839107a60d5421083b88f3f0ffc38e475b87fe1d6a3bac07700f20cc21d1c931044a0f7c4bc81c71052141a000c00500021f043c784491725000626f800500020e8c3df84490f3d171e50d883a8813189c3d743a388921dd4224851501761dec2de84f10b6a1fbc39886c50f52171c3c3840905c70e0414b86d70d2a22bc325823902b2293c17183a30081171e28a80030c4a08942e3851d0abe071c4c68829880e0b523bdc51507220f4c21383b88ec70e441e983b88d0b11cc4d48b008c4b000c2e7400189be076c000877a860b022c12740018ec60a5c22384df0986166c34f861b0d36225c002830500011446498822508e70b4416780f30c610c1626183050a21000600085a90f8d006641180148003130c2cd869b104a12bc34a88af00320f5431284f10b5200043c9868514ca11cc3d247758eea1dc23f7c3f90fcf16d454e478f8b521fca312c517017618923bdc5a90efd11ce1ea85971162032c576877b0a321594239477b8b2e284c1f8836506c203240628b508ec716a458f46878e620fe439c468585fe2cac1128931059e266c16881c702e60f6c127430580f201d426181ab02fe1ca4111807900ee0c141984631838e0152312c5170722106c1dc430580f201dc17f830506661cb416c82cf13360b440e380fb0cea229431844af805600a425745118e4a0a445414449883a18144fe434587220ee20edc5a90fd5001626f80050b621f9c0ed8b950d2a22bc04988070ec60dd41ff87dc8127130c1a189270125076e3e18b17020e11220bdc1e3091d041e20e86051051001626f84c3162e16f42d887450e1a1b543f387ef0f1e1dec1c0815b052214342cd80bb0d2a192c4fd87c30003056c148859b0d2a22bc24a838107461a6c4128897000a1a7c30d864b000214d4083830d03b61444343809d0c49041e14886290d0a0574288400182b60a442cd8695115e12541a2869b104a192c1c0817b02b2041c000823c93f7108c1f385cf012e27ea59bc0bb07bd237e20c88de88e719d42394a2782b6289a58ec0c906c200ca3aac29705321d52226c44d081902f605e802e9607043c2094ab996ae1ffa20bc4170fc527ce4bc840c922f0c6418a83170012245a4f5c39d13d5258e5a1867a922f0bfc18b8319105e018c4b189171606295a4f2c6590dbd213622f884c93c70b442028130935f163c098496986260c44005493f846624fa471c3610681222e56a83e48fcb03ec33d8aa305a2104c4bc867502320eac21f472b8176129209ec6ff027a05c2379c00912c51ad633a8a908d2308ac471455b8a7e156a33ac41b16c115be1cb853d0a05126e5518978872707b44bc437b81760dd620c83de86bb0e4c006433580a61ad217cc7f30efe1ff43d28b030f2509ae0f682fc83331b8437986910dd62c0c337413d83da0b4a06bc00d01f2104a05dc37501261cac51c40938176137c17c813d0e56035c214809306ea1f92049c0bb09be0be409e83b306ba1cac06b841301f21474176837b06ea024c27681990b95069e3f8877d034e1fa20ccc55f093609aa06bc4e906ea0c9409e80bb09be1cac33c841f05f20dd43f2813d076602ec26f89f305f20d743958679083e0154315837501260d0c4d583ef082601cc00984c309da27940cc8b19166e0cd42af888b01ae1e8458489e316390f463b8817f0f310cd620980f90ade0cd44d7800c866b0f4419a456f8ade086c33a40bb81761cac1ba8a868f43095411281e312d102ee1a580ba893706fc33a40bb8e5604f41d9835906ea0fb42bf857d1426108c4bc80930686130c05d849b09da236407d840716a218ac0e182cf05b21e8242ec1e50a111cae5a7872b012604f42028b6f0a3a2ae44ff85b905da2172395c13d16de147455c845f08c217dc1bd800d0a921caa0d3c1a70f452dbe5a7845b162d2d3e55c8339027a100c51b89fe957304f404980bb07662ae426f835c95730ecc20288d912f22ae455182330d612ae611881c305ad27fe22c845d001923b62c588ec93ef08942c1499f8f8e0d2651687e0827b04f419b840b08b604f41a4833706720ebc2dc44098f0e056c3b84349827a0d2409e8337082203cc20489ff0b9d102622d840884d709ac2b6496992620b3a135c26b059d24de0c48210900b0a0c4024409827a0cdc19c83af162d0ef61de83cb0aed0ebe53481f5146e0032166c5850bf625aa162c2cd0a1104f627484ed133e024c05d813d075e102426f84d50936130c1bd82c4881307dc2048860858b0b64162857d0b0211d44f586eb0dc200c4017866f0d1609d40ad817d0de511d62c0840912d10b161a182c50752286c4fb82c5081224dc16b81c7039a13fc02a811508ea2ae45a1499f827a02ec049899b09da267a4cdc2311335267e26a84df06ea0ebc09e80bb0936024c26185cf0686267c4fbc55508e9267e4cf840905f20b441f1857f05bd267e4f58476926f08cc23bc4770dcd0b1620882c50a112186118899e8aab118411980fb159a2d0a1d7c4ed09be126c09e80bb1522071c20680f908160e5c26a80930686130c2aa82cf119609ac1d745558cf621840f6847509161afc4fb800a88eb1bac370868b0d2219bc5a6815b171908861108576827b13b45cb80bb027a279c20880f30aaa) (q (ReplayFast.packedGroup 6 0x112c2ff83d50bd615dc2be89a28333000429d8a3b038e208c2828507072e088417f8317062a0c640048198844315f423a8130800b00141108633084a1e3a110c4ed04410e8e349881b0b5e09643cb4221800a0ee411087e700a908860008221000a02ec1dc853b14760e8c24783df0ad617b42f5884d16d211842f3448f8afa29d4247456b800214ec51d80bb044215ac09a813108c21adc2f3c403091226dc2e3c00904a115ae00085e1127a2024128448f8afa15fc2c8850503c6077a002c0010a7600141a2c565020f116c485401988c217c2002c019009e000429d83450a0a00144148051020e123c288c0c508c22734206448f96c60c121a2c0050032013c41488c90afa122c3b0892d0001006646480190ec10c1622d840c8033000429d80bb020e1d8c02a8a3b000a088400c856f0a0a140c3b781e503c60e64182825184a21b72182c3050012118420642518b5e197a011c5e70b2220e42064019800215f4244892c800b041c46480010a76089400c8051009e03cc2888005159a0c644dd81cf12c60e640114021817614ec57e80550afa0e441a289bb0ad617b200cc1070176000429d876300aa24c451d81c70dce006400088c90a7628ec0e382e70dce208c01041078002041c110c5f70b8d074605f802e820f232419a80010a7613b40e88107034e045c08c899b0ade1414281848f0806094415b859102622c9441e41a7866a000457e843f11d215f41c8886a820f13b419a8001020e08844748051021e04640d388bd056d23a619a80010a762bf421f857d09160e44283898b1311074627688c9000223a419a88290a76074408b8119139e0a7c4cd8505091e2de4127499b8b02122c0b98b5c83a30cd4414853b15fa10fc17d858109160e440b98507049e07440508066844308945ae83350a762bf421f857d07a625ac11048e989da232419a8107044a00045ae8afd0afa122c24488e8931717844e28412925b116c480cb51017e0fc2474c2250d62028407d8ade9193000443dc5ff0a76112c4854839939a0b2c18f47618e161d741fc87608e170ffc1fe87bc8e07296c3c546e7838e24fa0a5c2050296067235fc0fb00d11ad61c88a1a8d4f0f5c2e745c7907220da2dfc70308f1149e4968978882f09f412c4149839e0552026c57f13161c6a000c4ed0002137c3ff81490f021fb426182970b361a5445780930d7e01321ecc8e90b9105262768148809b01340008b748293137c0008781100201343f687ff166a0a5c34a88af0c96024c0a487e315ea0ffc3b488070f2a0dd6172870a82930dd45ba410782e605240a285c6809b000426f87ed082e0b643ff8a9b0002013420b83d90006149c05d83df009a00040838b0e882f01342df80010fc6105c35388170aca173a353ca4d0ffd16fe3028900882f00041ecc7ff0846107457b404d8002137c3f6880114ca1a9c43d89d710020b642d587fb0ffe013423c82e70f2a2e1c3ff84c3133507de1188b28809b200416c85ab0ff61ffc3e481f7009a14340f885bf0d6a105a026c8010b561fec452867b0dce013406241f790020b642d587fb023218cc1ec8a9b12620eac0fb88c90dcd2a6e2618795170e266e2cd86950c9608e40ad84ed0f0121ee000880113ae000443d8801160a19ec45286e7039e08c44cd82d5024a03cc31980c490f720043ff8b5f0b5e21ec3dc4a6589be00043f68a650ffd21ee43d87e31536146423c8a4c953721ec1ec8a9d018a2a6c373839711912a7607c8af713e6071c49f82d504621b9a54dc0c515821b9c0e6893e90f7107c33a863310f6071c1ec853d0a7e24fc56086e701f22a2611882d494cb22742768b3490f7071c1ec8a3b127e1b9a058c49510f602c251ac20705a106fe0df82ce9427108c40b89fd0b921834474810d15dd27ee0068a9a924f18cc29f8a00920715f41f648e392222d1a437c51d0806101442545d194361742425c2ed038e18ac2c082d4800313b4000483b80d20e72062c48b0ade031400548298026122443740c58a7e03120afc15f038a07ca3f2c48907321c0a3bcc5af0f610c1611483048e770e440fb47238722045c02a468584661f9439180088b8f00141c8850887b312241cc856f0ab6035a0d3c0551262045c1284005844a1cec02a40018002069c002851516310b8e3da81db8b5e1ff20d3c0011632001405d80010ef6069c21185cf07ce04542da805505da1ed20d3c00105c6137c000800501761dec0ed879107b2069c1158685025a0c4437983970a7a26344dd81c70a390f66000800509be02ec3bd81db0f22069c11585c70d09069e3be828b0fd2056c3e287f10f462ae40d3817f0dbe195c32583d90479076e00186250b9614742af81c71476208c0ed46bf88460f7a2e3c31306221bcc1cb853d16da141a2b3c0fb04661f9444a82d708ba07340044449891608c435f440984661f92002c00100090b8e2da87b483b724fc37540058b521ff2000c4df000a0b8c000851503b5000617184df000a00041dc85670846112431285c70811159e26f82e303b511e64bc8a9086f712241cc88e285c7001400082e30846145459b42e3800a0004261837b0a1a14642b285670c6625e423c87e705c61de43c6829112050b8e3f384c305c62d3442580928fcf25e43c7c0af07c511e623c811115110dee3c7800500020dec05d82e28eb7) (ReplayFast.packedGroup 6 0xfc419d80730825258e0f882fc91bb030c46e4941845616244c180c3054e294c22c896912f924f60238272924f0e5c208402181f600844938412926b05ec0b981ed127d24b62888054924f0e4449845238a46261a48fc04f02de11c21abc52306ae251a420c841064d20ae25280bb09411a46022800d0d5220bc348882a92272a8c0e949118b160a944e1490d89ba232247fc46111d30c642f7468992221a22239c31908e5006600c823301f62b32239c0f910c201ac23088e108e51d76277875c91c30e6406b40198aa6073400c848910a30e6428540058c02001442846358b1608ac138863504e91a1603580f9081a104c1d589bf066a10fc16a81170d0a23841ce801303a523861cc81cf00c906e60b681b8919311f453b48bd8b0a0c6c2fd85490bd9224e23e8513165d21d601b88e090970aec4d64103801e040a0c9c31b032508d609682348967163c259451f8a3e212a435c48916a9216e1548ae69013001c40441918b2a0642218c60511a610c451f468581f61a12133c57d04cd040e4ef81028327155c0c9471f8b262b9211ac06b046913e627c871e8967118c259432988be0ca20e0c5f703811e8602987a0907b0f7451947478b2a1d1a217c013085d20e622d890c8cfb0c5433e4829884a2e2a413c04f124d00662a9801886d7163c1b5480983e22a5a0c8c48703211f9e2288ad28e97164c3a546c189161b022e8c4810ba11e5e2288af28ef7162c53f474f80de1d3a3bcc5d31665085619b8214800f07c4003433380ee01e419947718a36285a1f0c51307c11dbe2c583f1163a0fb235bcb311001063e0c787bc83f71f8c3b481fb0f4e1e0435b8a588ec71f2451087e282cf059c49a41b9926a06f40dc821d03391bbe51b807d0a11085e10b86ee8af7131c42d45798af615e428c8558831f063c3d442038af6080c2ac475d855e169239fcb3313ae20021d7c7790fe5063e3e387c9031e1dc43ae83af0cc2282a39dc60111a6147451f470f84160672373c48113b51b86032806900ce04c20f4c1e903d6093a35bc66112e917f615089dd044617f42c1897d09122b5233fc0110199179e1e085d88bc7213c37945d9881623fc20945d18a5a059425245c782da2d6a2b7c2f10add1676036859c8b7f164418d85f2821b043402a4577805e0fc22b7c1691705023e047897108260eac20643c98792244a2b6c365064915ae5a4882e85f70fd40f282fa8aab2b8c1f845118722209a24dc58f0e5d123e2fb8a1288e70c64204806487c311f42b7400189be0002084c11b021215821e8c3ab08250ebe1e882570f31001628e852910fd0006000845b000200144d74329872e0ebc581881485c70e5c2df400580020014171831706321bcc2a3832885c70b8c00085f701e1008e2fb853b0a2a008c2f543af8c6615ba1d1c58f13110b8e00282e286eb08ac1ba4005800200140784375862a164454c894081e3116c07840058002116c0024345880a126a002c0010abe0014194c8330b1e26241f883170e5e1aa2182c3e70e2e09340b1897884a3164454f422184b202dc1f841c1909e1644036806f0a8e0c7c2f841a78022004c19f867e826315840068874800b0014098800083330c6c2f64131864a116c2c781078a5e0fc2078c58f02622dcc22d81291299001600280010bee2cfa00cc3170892019a002c0010a760d14000853b020e00042fb800501e20bdc00c80bb0a7613b40cc845f08c203140ba81a7029a2e241dc80670382015405283e0838307042b641a788c2117c4bc84030d6e26dc2448b88833300641dc80f10176000429d8199114a10344e68b2307cd066600089af003225e400085f7000a03c417b84ed0a7628ec0ba856d0382176c49e825103322524004419981760e5c209808b07c903c600085f709da0064002800109862d3450381990d2a25e4548864b0aaa053423080c50dc21a2c33783750db9008e01180f0829b12241cc83ae803313b400c402181f6247c49f4019800a00042618b4d0d2a192c00c802101e314744164021898600040028021029a2d3434a864b003202ec3b18055105214ec078851104a103c60788304829b000429d858f029a122c28281510b0505362618001000a00845a686950c9600642c7853b029a043c08b898910522d341288a070a760bfc41e85050b02025405b812916ee0c6c1d18328829b00142618b4d0d2a192c00c80210cea069a010c00509862d3434a864b003202ec00080210bee1dec28e85d0804300142618b4d0d2a192c00c8001029a0084079858f0002116c110414d800214ec33a89bf029a11cc42689170bd911ce000814d0a7611cc02883910e762bf428385811316278a239c001029a015407982210bc2100c239858113b1088600081311126245a0a6c53b0afa15fc2b78503122e0eac2394019800214ec51d8199003217dc011884d0bd617b4230814d080620b20a6c14d14ae003400485e5136a1c3c3454023809e14ec2be892503ca20c200cc0010442066429d8a3b02ea0bdc19a848f003221342f585ed08c2216400685c6803314ec51d80530afa16442f1856f0a0a1dbc194839900460064502448f8002088419a819905ee14ec51d817500a615b40e0848f0ad6117c2308619001a28122b5c8a50262094439f8350891f14ec2be85910bb215bc19488a5081a273450242218a76))))) (q (q (q (ReplayFast.packedGroup 6 0x143c2df80fd0022023c3838b230c1f0cfc1a6c58f12190cfe09f883a81fb143c1ef8421084a01ac037845b01e22134361839d067e0d34078884d0a9201bc1ef842100d6116c28786c3073a109407e86bf110e16fc2478269152a033433342698c1e09a2443c58d13a1143e2a48317074509a6287826890cb00dc0db484d89aa0002134c7910f6a1fa43f882690ef91dde0b784a68c1f1ddc5a6860f0d2920ee43a82b301c520463928a830e41200e10e89368e8f001c4b2473b85c611cc00446558b1e1952373c2b503691b5659388030f211a46348840a8d7f0f0419d87068d7b15f42f746af863203e455146ad88b6102c1ef869189362482346c4730de511e61c484788d0b2294205840d072203b431989cc8cf311f41a442e38aa20e5c42282e28cc3141c0f085748c2b0c5412985910456094455185490a8e03e434845378d1a14da0b2c48102ca12821c0c7eb0f260e043bf454f81ee1c1a24cc58d00da153a05dc4990175183e32589ed162a1faa00ec2310039143e3fb87e90a1e1ff2301c2e5013117d657883de80a317641ce870700a21aba2f4c22504aa0b9c0f182d48a9f17cc092870708260cec4e845278a82175a28cc6c306ba183c41d40f18bf603c223bc22b0689117e2c0834085c7117c2a8839705c6104c24486be82270024006802c822304fc088811288c311f43b643a781460f9219ac985015a0ab429382ad100e02ec2d240f181e224a212fc2590cc22b420d3c31f0bd2049420981a70e0d05662c38810816b153c2854031877e161c002803108c20c6447f854b04be17d433c806181f20c64230806b07a208942068685066a268a018c005077e161c26985fb059a21342a08996800b0efc0308031090a121c241800501f204b425f40058c0600141df80310b02018422c80b502b20024188874682b3121c2428158800b180c00283bf09a600c42418487090a1604030858708ee03ec28c806f0a8a027430a86ad074a011c1d346ad87d6025412285a48c2b15ec4df89ea88ef121c24284768c071af41df4519864e0f421d3c205074d12fe035806504660f42018c061077e161c26984b90062239c22e800a887f0c2c3d24031877e018422e8030841318543c940318b0e134c25c8409087e00c40048209074d10fe2c384d30972004421f44b9878e0f2c25b443f958e18021e8c91305ad08261028209097101861df858710ca01821c4c1c70a321412030c3bf0b0e001403084870906180c07d867b06da104c19a806f071210fa1b6c0fb07a219ea030c3bf09a622ec1df858709a60db4118800500c212fc2044685937e10322bdc05113790db61df84d30b0e1a142a1857b096e104c1b686be8d0b001403083bf0b0e134c204812901f212fc209823300ca0cec443443f887e074c08c893e8c1f0f141e081908387070c16a43d187a2254a25fc3bf0d9a1a12204c601008e183c25c4061877e161c26980050812180c45d8679000a10241df84d30b0e018401886ad097e0cec06b84130a8a03cc25c843f03fe0edc1d88574806300c401984bc8d5b102c20680f90c020cec01940618812018429c86330d5a03cc44244bf800a0cd41df84d30b0e12f425b8545097e074c07c86cd137e0b4a366c225103119e61188b068c43003400585768c270dc451c4603890a121c2bb406188120d1c301800d001600cc5678060885f0d8c2174601897a12fc25b457b878a0f0425b44a387820dfa1dfcac900810ebe04e893f0462019a1d3c23311850dee46c840c86af144c23e855a869b0d2424f83ad00a90d2625181ef093d0d1e19c80f908122184032433980d601b447040418b1201042fd80f10b3d085e36a870d0e8a18820c7c6cd0e0a1cf43104159842e005205ac58901860a9c49e8a528083010405a873b0672056427485890086063c2d241fb83f61ee20c7c3af04ee063c4eb834882b3056405a4339816a090e2c482a1115105662c4887c816b010449580b5171e054e2758612816b1de43b1404189d2162400285a5016a010411288c10b06054c19c836506c22c5c010c2250b0625c401980fb004211741f58009012a091404e4153855a08942c4847d0dce11fc48686b108b2117407d8009013a24c41218356808300140208b1681071204041409d946a0b52020c58909d2169405a86010562001413b834d12e202740a986b1046603ec05f83f3012a0d7c04b80410fea1e043ca87a70fda056c2bd404189e216a4020415389120e644ff853f077d027633c83f106f60742020c7c70fe61b6c3c9877f0e9a1e9458487eb02fe0d1c3508657115e192c48e809d02b2010205ac58909d216940028601045626ac1508a8b130602d419c88e306ca0d84019896902a60b3c4c589bf07d6102c33c839d074e0e1a05ac22b0b1211fc24080b4930708ac2c4897113aa02d63b786b1016a260a4cdc4290c1918064d687c90fc613ac4cd401b8036180458b49ad89d6184c00d8601135a16a44d749998d6203344cc49af945a1f1a4cdc613144125c61188a6a921b0fb41f8897106ca266a1a6c589121a23441a68b7c935b16a43f049a383a60b4a4cdc0730e0f104c383840c931710f44c4c14f04e90ce61c183390bbd260e22c845d1679050611583110281250613c8258816b03ec4a080c9062202541688115016925f6214851d0a5605ac250497187da) (q (ReplayFast.packedGroup 6 0x70a00ec2330039076e2278aa883ab001c52441a7800606661aa83e882130154295898681e30d9404dc46312b10016002899d077d0016152809b05560abc002409b8b120abc07887e30aba22e2002c7950f4e1da43e48589000a1ee416d809b0c92206c37b80b711621d8a078caa70ed1018623d89b2805f0a043b24019805e21ec00c405182de1282017c019089600bc03080510792242a028c02f00a20064225858f134a0424078413f883e19d409ac16b08e10186017801900c22dcc4d241318b220c542f7407d801a002400586e280c30064225831901f223fc1bd841b0819014600c844b005e2694107890a805f17fc00c40238a9200ba00cc45b0046006429383be804704c403087b503b6116c011845b00a2163c42740518262116c2c780510de6042442a406180fa04c42c7805100c21a342a88397112a04d442280f301f60b2c09f86ea80c301f42c7845b0e5e04c4028845b00320184379407d8262163c028845b0bee01f20c3c0f90e0d04fe3198822826315b422d80510b1e03c400c86550ec1042609481250d7e199a078c0090c41018607c806100261c1a063c53b0be503160bf81aa80fb23fc2f1405188b6006402883bf0aae175a028c05100fa1ff422d858f018a0c5c5b340c58a9217ca028c45b003201442a985bf0746242c0628893018e03f41fc87db0f3a03c43ec40fd8f821e643df80f1898a2d22063c0190a1e2cb4028807d08b616bc349881b0aa60e8c17f858f0b7e1e941418220818b120c07e8565165d01f622d807c811f2d24349881b044101f6339807c80a3143c037845b0b1e0c941f8836100a101f62a480010bee01f4100857313361b1a03ec5491085017e28d872b0ee100be2c881988033006422585ff11bd0066047897900be14ec212863314761f9400c845b0772123c062802f018e01944e68229014e025409485f30afa0bec282807d0ced031e02f853b01e221340478979084a18cc0988a3b0fca00645a0402f818a017c29d80f1109a023c4bc84250c6604c451d87e50032116c1dc848f08e61cec017811300660f741c140c5811e25e402f853b084a18cc51d87e508b60314032858f018e0fc2062c05f01e2213422d8019011e031429d8979084a18cc0988a3b0fca0424004857682630f3c1cb86608213123c2be83290bca16bc30c40c592f214ec21286331476123c07882e308f211cc0e389970afa160402281130a0e17cc203891705aa087c13581b6811f017c40a801908b614ec3428351114a002c585401988b603c4426805f077214ec0358019084a25e4319808f0fca086c062857d0aea25641f883731115006622d840d00be006403589b881fb01ac037858d0a96120c20440f78806209a047c63316f5017e02f845b01e22134356842512f21084047835906960f7401780f70b22088c48c874703d203f42a084970a8e12342ec8b25131103f62c885bf0be615d419083cf026103de22d834d08b6017c356842512f21084047834b07ba00bc07b84970a92151c20985d9021203841bb883881ef116c02f86ad084a25e4210808f06960f7401780f1109a03dc1e7859d0be615fc3a381e90ae903de22d805f0d5a10944bc8421011e0d2c1ee802f01e2213438380fd00d60c8424c80f7023601942f988db044e058c13381d5049d03f61a580510e0e0f742108979084a04fc48d813101c21d1c10d837d0ae900be07882251262185412a85e90d5e092c0b4816301f604fc15b802d005e0382047c6ad12f2109402f80f1109a023c3228776811f023c02f86ad0842109422d80f1109a061c2c880fd0a9222ea07ec2230b22108421285bf0be60c7409880fd0d12029c1b3856304c60c1207ec0fd0d85061e02f8807074d023e02f88070d5a25e422d867a80bf023c1aa834b06b2116c24780f106da20f402f8541092e15242a3840b0826176408484250ac209a40d383210dc203a41d38591045e061c13a40e9806e038202fc36d011e0d5422d835d084a017c1d385910b7e17cc190883a80bf023c1ae842506da20f41aa834b06b2116c078884d091e0f4c2f98321027e0cfc18d80e902620ddc1be8037081e0f34134840706ce1464136805e867f1674028833e87a7023c212836d107a0d2c1ac845b01e22134247858d0b2209a401b83d300da0f3c19f85e707090f4e3838051067e046c070436d811e116c1e984970a92151c209836d01f2128a1e9c08f06aa03c422d825106ba10941ee83d30c1e0e8c18b849b0d510d7622d8691011d069e2a78130811f069c1ef8421084a0d74047845b074e164444385f31177151c25d8130910f0d741ef81a7074e1084212808f08b60c7441dc49b0261158e0c68366874f116c1a641a787be10844bc842506ba116c078884d034e19140b28349074e11fc37041a788b629041ae808f08b603c4426848f107615042a38269006e0e1c2b1858f034e17ba41dc3df084210941ae808f08b603c4426848f107612641348a950746049435fc6bf082520ee09880fd074e1b0a33dc61506990d76047845b01e221341ae8421107619ec07c831907a6104c46c85ef0d7e158c1bf483b86da03ec07e84128cf7116c047849b094700340058b5087a703e418c88d90be50d76205840d0cf603e41ae80fd00160e74019811307a6274a07ec3cf0945023e078845b00de01ac2a483df084a) (ReplayFast.packedGroup 6 0x12e608f894e83ff12e40ff450f8f6e1cfc00c89c680bf11f402f899114bd137638d824e89a7020452081890db112fe22980c1114512e600c85b885470a8c072427995b22e1210dc27904350dee1bd873e845b08b446e44b781ea12fa1fdc01915e9084e00c867c81ff08ac1fd40a78446084a016c0a7005903be077802c81eb03d401640c9819200b204fc09f0059028e051802c8143028401640fb81f600b2045c08b00590216042802c8023004407f400f801e03fa066c00f0199128e00e88d0893f1394230443f887e200222bc4570f0512660e68210892f1614247c07d091b23a40044015822e19ac21180a703c6005223cc0ad16b111ce13d84c7143111960bf827b098e224222dc39305da0a3433585c88727173421b86ce8217136442f810b017f02fc55a411d815a047219ac2ab066a02b44c2857f16720e4c126445786161e52085c10b0d31001600c8004848f04540f6824705e9006e22b80190035115e495844b93d2112c3fc445593ea19ac296887e83d307a43fd85b70fad066e105819a889f118c2a3890a889716dc3ea443d8aa2154c0044439802600442c4899506c20a941f683f3025626621ecc817085a0f64540436d80da01ac2ac4095812a00b2106c5a1046621520ffca7b0f6616ec3e8406580ca17220acc20d03fe15ca085c4d906d205641e5836c80930894175804905aa022c08580148857137c291442186a6129220dc4831519103e0548a5480a314b4028423388aa08ca1d7c47d0a262832119c457001105461d7809d02a208cc01643238a7a14fc004404580da01120f7c4ed04c505ee11282d480430894010817b09062062010c589044a073404e82cf0622083c0398323049e008412541738a0a142c1d6839a804301bc11289710b060fcc0b981ef09120084029839b14010c8e112809d0b12022c4ea89710d6105ee11283230492092c0bd82cf05aa049420780088647162411282a1084205ec0e7824f0b0612240168ad501160b4420d83230011106e2c4806d08360c9a210c589059e0b541f5812500e6002420dc46307e1103e2c4808b021603fc22c85fd11e9102653382d0848b24c412282b6880f0ecc1f243fb86221ae21f5c2d5059e049419343e989d624a21edc319062e00221e9c425077d0296052802c879b1fd43d3878112ea1ee21d2c1cf15110dfe1a5837e86df12141b78a39089e0db657f836d1471089e2158ab680c3164c23d806112ae089a044c59306d20fcc51c812b01122ad426a8228835f1d843ef408986d2164c51c83f30256004404483cd09aa0e8c11485df074a00e40d881af15d50f3623d84cf045107be0f78172845312e430042278452089a1e4c483075a1d4c1e442278b26089c56383f2876b0ed41db83de879313cc25b43b98a720e9e2418a4281db03b420843858d6606da0c6c595031a135c1c243a38a8a150c004438589062a3a131c8650dcd084e14f8a5284131504521419582860652090c3b3023210ea072c0371482030c48a812101c901f62328463001101a6013802904b61bc2033c47d0a36172424f806587661b2a031c31d00110116037832680670f7c1f183b507b500b6034806700ca002200ac22505d628c44c0400b8996289a004c00d0012002c00a85890d61005e255842d03e2005a00ac00b001a002401986a915fe0054006800b001200040168b510d62163c233402d8e6e002c006800916a216cc3cb40158de6002c0068009006600b4354804507060e141ea89fb07f20ffc5a88209002a1b24031835907e6202c2c7807c841310f42c984bc82270f5426a838481271484416407d9582119c379800d0016002434584c50ad61bcc006800b00121a2c26283430d2a1a7c457861b092212542d885b50a1a01f432f80930b521862049c157105e002c08986f3001a0114004886f118a295c13e815b0cde06dc109830b120e0cb2046c99f011a098c26983a2811b162443e808d162e1374230408d81261fcc4ce82af0119024e2c4875d0fc220043b381390d6e08240bc88b9162e25c43f584a90f4a1e4c13c830b07720e9c16c857b02ee0cbc33286390c9a196411d8941012e02dc1f28af907e6024c1bb805503d606da1dcc97f08ba0d1a1d3c3a706ca25c430c81cd127e2662104c7a50f261f8435b876710020c2c10486590cca27042d985b105b21f543fc8971074e0d8436e893f0ace07344bf8326874f0fb41f9845d08b201cc35480910139098e2c48263064b0ac445442638fe61e943bf817f0fc216243b381390502098a15bc32507c9098e400830b162e1de41318257044a196446889d50cca1b7419782d9056d0e8e2c48369144a2c5a046c4d3011a20841f1837b0d6d02361d185870b06023440743a3890a121c56a885e86f722e458b8979090614e41c44373844623ea1b6c59307d604ac30043678b12235a114c223044e0244563822886bb0ecc1278b5d07ba10e21a8c007023212241d9833710ba01521a6c73500321d4219fc5ad0f4e00643cd432988ba0fb2192c3b307c50b8e2d4896f0b5e16ac3dc82e30ff50ade112800f014e0adc1f283e3003e0ecc182c04f08750b8e24186cc856f24d433b426987f61f1a133c9c900a9098e3bc8971162d08be551865105a108a609583ec84431e544e5880084370b6c51e88ee8403027419341e98b6216cc3e841c38462))) (q (ReplayFast.packedGroup 6 0x2c157873c80170a440ad84cb001618f40d642af81521d24266865306b21cc41fc873907fa1c74155c4bf05550a06028872501521d2411fc291007a016c01f80590076015c539818f02b6132c0fa410992561d32054c3b90035018613b871280a301443a4892b05c61d32028c297007a016c01f80590076015c1dc821700ea01dc11f809705021d34028818f15261a7431d80610e3a29bc06a4061815a1cc41fc873906e616dc39a405188f6018426780a900a20422140c3b905010aae1d18a60850300f402d803f00b200ec02b85ab042d09562188738847f08fc26184cb0e7a11ec250842b0a4209543a682438b5e1cb211fc24f04430b64453833283eb07d42cd421b8b5a0d320fac8730359057e040871c827f0d2c1f2413992f20fea010c47d0a26113445f4005800a08fc0104005848624ac58b892b117200843f1800507c6025c0fa87b9161a0e441cc815f0ed204e410d813f0f29086e010877b04361e9a09fc2ab027d057e49583351052028c17b863300aa087c0af41f5800a0f8c01082210ed20abc41489930c6615f42bf814d03ea156c0518009039e03e43a182d68443001422983e30b121e9c0108281019e025c002892b10021f8c43e89710f2a299c5a982e5082208841cc864b16fe198c5158474877f0d6c1cc801c84bf144c12f435797220fda1a3c47d12a9097e23e882a847f181c1f4416f8a0a142429e821507bd04d61d780f78b62085a025c2230102012c5294005803200842758005003210643f184251256200409a87a7004204fc13b82af05561da43ca813902de1cfc00c8979003a078c17f897f064e097c05b801b01ee22aa0f1c979068a2a8c03988aa82df0d2c11f83e4827f00644ca8020826b00643bd80208083006409a804112220082020c04100321ffc400813513ae2c141ab83e115820c4c1a3847707f5010602084cd027d0106020851d0ba210a420e801909b2134c0b7816b03c607b42c0847f10260dee07d82d4826b00643d3837b0fea04fc09a8801083a108c28e84290082174426c84d3077e05bc0b5858108fe1ffc3c08b6510260bfc07d8aa2827f0064000852f004104d61bd8019026a00841e983bf0c8a25e40b58359128d04d600c8135090211fc2be87ff027e1f8c1fc83ff0f921da41ac8386827f006420c87c907fa1da40e888b0826b00641bd81350ffe04fc3ca891f09ad04d600c8021026a0efa09fc01906f60b9429c87c9077e1ffc1fc87e3083e00641bd87f50f4e04fc238878102ae13240be45398a7225e21bdc01908f615543ff83730fc6133426983f906f61f222aac019004211ec27281350009154600e82d4826b25e421281348a5f139400044d9808214ac25344d78cea25e457b40418032107421187e30f92135c23d80411445135e05d84d38032108c3e4841d0fc625f40108a2288cb2d2c4f3841088af135c00040cd92c2217c09580cc889b133c00040ed823204540768399012910be20c80f908990e1e05183e48707004c24583c486ef07b408a805486c703ec20886b506b50d7e45c80310e7d07ee1bb80e0804324ac400802108ae02ce27183591192006a010cac90f021fb4010879503f61fd4121892b09d2200401a858b12ce00e400d881309d2162c4b3879512562004172828b02b602c41a18923149d02c611583e5070e299c1e7822f01fe0c4c004403585ca1fb43fa8781098e056c3d380b30162193c1a18897104a11944f0803506be0e0a121c4d30b7a115a0fdc01b09b2161c512836309062b240108b7f10250086010892b05c62002021c223085e1c6a010c7f515921e0412187a704fe010c01081fb09a5008629780430b1222a400d8245004114be56480430ec5115e22b89d689bb028c1f144d3925620021e2c5050a120f141cd448d859e0c4c188800888af00c445c40a181420252229c58b045627542c5866914da2d4c07d80ff08221bec004874308e910862c48a8707e6114c33f4393898a0ee43fa435b86b602742068411078600221adc0f9108d0bce533822e85e30d6c52241f983f2044e33582f1022507e60fc852b015e0bcc1f3849d06a613720fcc1f907bd0d6e240839283f30d6c3124113886e19ac295816f0226093c2c084210e35044e335816f086e14ac1ee84a50ba20e4a060c1f90039005e3c1876b01821e44089878d002e115c5b24017891a1e4c06087910eae134c3c380170e0512ae2c7890b0bda0c5c03e4017885a005c25581dd10e20bd2269c3fd0f2112362d68789003216a43ca42b184661232089c0c10f2200e43ab83ff0f160da408940c18562030203fc23f00fe0b7a116c22d09a5079e0f382d28377083c5b541858b1e1144444852f07d9039e10e806b006e06ec0c281d101cd126e2c7807d0936155208ec2a902390dfe1b0837e8977165c22984ba820f11442c785ff020e256224bc29f15550b362fd82cd089e125a2a7c36106962a522a5c0010ae1150e07d8094898317fc136c96b046617aa0c8c1910b2a03241368485098108a622e8459001103062c488a8817f164c57f83ed018202fc1144123846617c2007c5430246003a2a1cb910246004229cc52512a9134626880008a5b27740164527866e0f7a1b9c369088e28e20b3c3730b8e059c1c9c47f005907561c981d5106d148e495850e8a33280c3dc404389d2010a0dcc4e70371) (q (ReplayFast.packedGroup 6 0x1de39280a90e99002e010800b0e42062c03d807900ee163406282ff066103160108add0be5014602d805900ae00fc01d803d018a144c2908051042d0316062800b0e421384010817900ea1ca403d807900ee03dc3a880e705fe0cc4332865912e61b7c396872511aa04d207bc00b0e42138402d805900ae00fc01d803d02be1c94550847d01ed039e2ff8159024608cc2a086bd01ce06720afc02102f201d439480d50616279433240c58e72031439c815f0ea2002c39084e100ea1ca42c7816706021cb4041800b0e420ffc38e83590a9e0e1a0b3c02102f201d4394807b00f201dc19886650cb2095a0afc02102f201d4394807b01aa199432c86a082870d644e440e78286128206ac0750e5201ec03c807706160cc2010c00b0e4200843a0874b1566121c24283a30e4e217a010c0d500161c84276815f0e72059c06a815f0e7200843a8800b0e4213b403a872900f601e403b869f0c360cc419982ff06020b6439683f90e6205c41ff871d006e153c24d80e7043a152410882a9070905c604183590eda0f942c0847f01160b420b3c07b00161c841fc859b0e620ffc262871d0e7a051e2a7876d06b212041c3402180ea1ca42cc805b00b2015c01f803b007a0c2c1fc85b30b621cc439a87450042051a0afc00b0e4213b403a872902be1d3430281670ea20c2c0a084c50e7a16c4033874482cf002c39084ed07aa057c3a6860500ea08344af8135063e08cc25c415f8b521d4412181358bfe13044b585470561035606a81350b6a1cb20a3c141098a063a0a0c0750e5201ec0a0413580f601e402d805900ae00fc03b803b007a04d42c982e1028e1994198414780161c8406a84ed00f622742cd84c50e7a24cc39883f90e72077403241419692226c3ba413580ea1ca418580d58b1e1d42060c0ef00a901d609a80c100f6002c390807500ee165c0a0871d07fa1cc439984bb001206240a3872d04560c4410982750ea202dc0af8665061e035404b8a8100c9057e392833301520b643a684091501051e09a80c10e4a01ec16d83330cca19342d7823b0e9a025c5404141826a01c439a8a4108a216cc3a8413580161c8439c83ff05461c72072c29d09ce059a060c22300161c8414e807b00ea01dc060871d07fe0ff439c87310976165c399800902822aec0c482ff0cda02dc3ba8665061e035404b83e315020934497824a8183002c390829d0086039203dc00b0e4209dc03d829905061c74072872880f709dc005872105320a0c147871d0e521c94021c5970459002e0218749052e030400580658b521d32005c0650e4a095402b8059007a016c01d803f00160b8402187490992185c021874900ca1c9402b8059007a016c01d803f00160b84264822100ae016401e805b007600fc00582e100f201d40218749099206ac0bf8729044606b40ab8249053e1e7a032c05700b200f402d803b007e002c17080430e9213240cf807700f608dc09a869b0d3a1a7c44b861d0c3606b4408806502ae148439481470c0a1ce419982d90b9e105423583ff0882290438e41478182010c3a481470b6a1cb422a8686828f010c3a481470e3a03042e9800b018614841ea84df03b6283c3b88202828f0ff453e8730826b010c3a4805700b200f402d803b007e002c17084c90b3503060218749052e015c02c803d00b600ec01f800b05c213242cd813500861d2414b875101821d3402b8059007a016c01d803f00160b84264819f0d361a7c44b861b1022148441882d9066504d602187490ea203043a685f70862292c34340c587f21cc2060c0430e92015c02c803d00b600ec01f800b05c2132406082970b3503060218749052e0304392869f0c361a6c44b875100ae016401e805b007600fc00582e100861d24264807900ea01dc0d5817902fe1ca4111859106620bfc137829f0e3a25b41ff873881831a7c30d80430e920a44054404380860422054c2e50665019602b8059007a016c01d803f00160b8403c807504f60312021c04304ee09fc53c872880c3050c040404380861c94005819f00c20ccc3ba82d905ba0bfc39680650e520c2c166875080cb089447e88ed0286065c037820509190186021872500ae016401e805b007600fc00582e100f201d4332863f00c2130c263873d10421d4403288f702ae1ca40bf81a480cb015c02c803d00b600ec01f813480c318fc187872500ae016401e805b007600fc00582e100f201d403b81ad0356055c0bc817f0e52088c1508867049a02dc04b80d502bd010e02b8059007a016c01d803f00160b840cf823705160b9419986650c7e010c0c784c71021010e2d5874505ca0a2c19986650c9a263c1d7400b8772002c00d87488017010c392803d00b600fc02c803b00ae0ee410b800b047e01462d5874c8017010c392806102ae002c3a682e50d4a0cca005c043033e01440a3817103da002c26685811422127403288310c0a189c39685330181002e021872500a200f402d803f00b200ec02b83b9042e067c0c7800b0e9a08fc0a38174808701440cf84d50085018602880a900c21d22054c291050e1c94111872880a30654054874900a2055c01e803f00ae016402d803b031e132c14b81f4832b164c0cf805106d2133c23d89ef097a0e8c2a281950196207a028c03d00b600fc02c803b00ae0ee410b80510e4a02a43a482810e9a) (ReplayFast.packedGroup 6 0x113403683490cf211fc0c3405f81f61042015c4730cad008602f802a80170084005860a80cf008400581fc80bf002c010862880bb0084005861080b30084005862280a30084005805c8057002c30f402980a2143a007c00f07e5009e2d4833e804b1c6c056813e8043016438880210de2009403387010052009c1ff86e5121e0c2c38c802b0e121504446402580b21c4402f8025005601a4384406780be009402c871100561c2403380698cba1a7c36b8ad70e09017e034865d0d3e017a034c0590e220084378828300d1017e01280750e2a016438880210dd2017c37283ff0e0210b401580710e1101d62d686fd0032052a038cb3b09860f8c2c980cd06d20dbc16f406780b21c4401086f1050600ac3848029004e243c47c830b0dea01d438c405f8056016c384402180be1c6402c871100ce1c0401083ff0dc9008601587090b2a29040c9802080cf017c38c802b0e1211444448613155e032c2df800880bf017c380802b0e120dcc091405f80b21c44015870907fe017a012c0590e221be4033802b0e12009402d86e8804b1be402c871100561c2401284cb0e0a01c41fc82ab0e0101c602c87110df2019e1fe86e4804b0164388802b0e120094143829b0de2017e50e86e4804b0164388859b00be1c6401587090052009434d88970352055c03386ed150a29cc03c406780be1c6406280670de2017c38c802b0e1201c4053808880e300ac384859306220c4c0048371074606441fb84590245019e01486931036017c38c802711e1017e015870900be1c0422888ad0411017e02c81410e21016e26d8369017d0166015870900f622d2015c02b00be0164261892880b300a401284af0d06190c02d870500ce016425786830cba00ac02f85a704ee0a9403440678056162402f86ed120a00ac37684af0d06017c374806711661bc2033c05f00560d9c372865d0052009c142825a80b700ac02f88b68057019c372871100b61c6402f802b05060a5c37886e90fce0a8a015c0670dca1c44038870100561a6c41280d50de20a8c0a340d58d26206c014802704b500ae015802912f61c141fc80d50b3501c603386e50e22016c38c858f00be00a4013802b08a21f9c09a86f10dea0c0448785af0cb61c54412807080cf1c441ff87010e22016c38c896d0e22016c38c80190dfa163c17f80670de20c7418a831b0dea01f4004884f10961c52033c71100ce009c388805b0e320a64014825d0cb620942c7802b08a204d437a85af0e2a01c616085310961019e1ff870080b7016c37880670dca0a2407b828901d61c1403885b10e1901c6270846107fa1be2033c05b0de2017c2548029004e00ac03884c3099213143748705006e0394185825d0cb62094450870d00ce01e2072c6f104ee09f40dc86ec80e3039c34d8b4880b703942cb805b00e21c041fc86f910160d641b08853070d01c60728071024716cc37e405b8e0a039407582771482202c1b0836515b2294c09680470102016a075c02b005225ea072c02900561b9407286e905360ffc1fe87010df203ac4bd870481d7297453e883e81cb1b94014802b01ca1bb4149897b0e0a0ffc1fe87010df2139c0a18359044e05ac29284a681cb00a401583fd0df20394382829912f5017e02f86ed00f61c44014802b02461c540af86f1050625ec38280eb0986132437485210c0a05b4523815881d701ec388815f0de20a0c075415f82461c542fb871902be1c1402f86ed0446165c2d888d10e19057e2cb81230e2a017c376807b0e2200a4015897b04ee0a6414b86e50dd208b442d81598e0205061fc86f88247048c37c8141029716a438c40eb80f603ac388414180f61c442ff83f90e01048e03d87110b7a017c3768029004e00ac0a0897b0e0a048c349881b02961bc448788f906161bd438c858f05e227da0a5c07b0e2200ac014897b0e0a048c34d882500be1bb407281478dd2132425741418e2209dc14c829705061b9437486f10086029c52085e10c11048e02f86ed00f61c442cd84c305e21db202fc05f0e32006437e85f70b5a1c52084c59711a1035626184c90df2051c374405f80be1c04302807880bf00ac014807b0e220a3c4bd87050ba611a430480d500d2195c32d864b104a22842d983f90e1a1bf437c842300bd035603d802b00521c44147897b0e0a165c06a86f9021213842d8870d11a223241a98ad8821301ec38880f78dd21324075c59b0d36039e41284ae81ab01ec1fc8710818b16d437a40a987ea073c17d407b8bf61c6449580798b521c5203bca4702d619aa032c0570ed9016e14786ec80b321dc3744057890211fc1c34051938e16ec3ea403f839e071c07a80eb071e015201ec06b00da12341f5403b92561f4a010c07d0e3d002e0058749021216a410d400b807a00fc02b805900b600ec028818f001613143a080210e720da426180bf0f3d0086010874d007a00fc02b805900b600ec028818f001613143a080650ea201d412140658042019203ac58d026900860ee803d007e015c02c805b007601440c7800b098a1d04010817900ea1ca403d872d15b625cc3a886590cca0352005c07b0b36002c34f861b01a9002e03d859b0d26206c03c869f0c361d440a082ff00ee15040054077804201ec19982d9134201d40a5819d059e15fc11285a100ed01e6010817900ea1ca403d89730e59)))) (q (q (ReplayFast.packedGroup 6 0x354245801300c61f2c01d87d307fe1d7c078849b0aa6072c0b940d591720354245851501da05ba06ac0d5039e047206ac5f708b607543d580230f11018e031878908620352031c0230f56036c01187ab0b52018a09acae10fa9041e340813481ab03543ea40c1841e04b41e58008807f07340e3803f00120e2c3a780c081b707743ea40878f9a13143e7404380761f4c26484cb0f9e2b5c3e64037806e021c01d87d30532010c3af403780761f4c01b82970ee500de01d87cb0fa6287c043803b0f961f4c01b83ff0ebd021e01d87d3051e1e22032c7d307f21f2a031c7d70bfe043a011c62d0576041c3e5803b0fa61eac147802307fe166c1fc875f09861eec2da87d70936152444687cf098a01943e6402380761f4c3d582db051e1a54349869f0c9616bc40d861b11d608ec3ea85b506061f5c011879b060225cc47c8241065a29c40d080db010e02e410c862f0c6d008e2fb802300fa164442a81c100c5035606a89c6808700ec3e98277052e0a0c3b980430f35050e3e680190fd905061188148827f299c1bb82d4826b0f7c1f18355014a0152091c45b0846048c00e83628247108c09185c3029904c6111841a805704c43da81030cd607ac09a802b0b22008c4ae8854827b0ef40e0402b8f460c0452586d5111e1fc43c8802b0a92163c03e8854805715cc26f84ed0fd200ac3be41358cd607ac0818a4b026204d42c88063077a213a09ac1030daa167409a80090da204b44a641358f460bfc3c885490ae613b426f84d50efa1fa401587f0826324e4219412186320c5c00485470a2a04c442783c30242141a098c5150afa1414090c2bd0b95043e2c7844f12d6123a085c77300321e02073c183060e095a06ac5bd117227a42ff853b01a901ce004846707e2220c03983e307ca048404e40c5887200742c48a7f093e25c4073870f008a25fc0048323043a073406284ef0b1205dc40481b70aea0de41be82df07c903161bd809d018a2e441f840e785e60f8c1f281e3076610ec087884880d701ac28340b38b12181c56140b18bf6223a03dc5fb01ce04c2030c5a9000900e609a803900c213a403d403980722b243f0403992ee2004030858908d229fc27488c7164200e458d406b872e002201cc22b0b1213a44638a7f007201ac05889d508a629b41ee80c90a8501860a9810b1412018409e822b016504f64bb8607164102ce08582a70b12290440580c314a60f1c139812d008d018608582a70166088c056847900c21c5a085c4e90f4a1dfc05987eb12ee16242d2843f04ee0ab43c9802b02161fca015c02b0bb902ce271858910c61f8409e8a510ece02cc134413d89c601ec09a806586b2019209ac97706bd035e18a8448816b006418b81cd04c2141c1d5843a811b120c5bf8399011a02d406b412388461a9c07983bf154904763168518820710dc30640f7886a19ac2118a1b0206070a02bc35900ae2552076c4350cd6108c0e2838281d70a440ad8881152503962628098806f00dc1548985081e047206ac8b901aa09b2054c48b015100ee4bb8599007622e2035c589045627541dc827914da0d943b780c908ce01ac18980e481cf0c544d883cb117a0dd409580e5824e18d206ac5bd0b1e22e202ec05d0a6d03362f9857d0c81032e22f801c818b2b14233407789ce01da05fc4e7142a01de0a1852b00ed02ee02983048123088c24b408d8a9a142a044c5c117160f5a041c859037d01ee2c4859f0c0e208404640638636018a03cc4df148d01d60958090802f01ac07c8017002601d403c822507a204b409486bf07dd01e603a8017002603e403d842314d21034232838d00f2286c29485ce80f701d407c806b00f608a435f8a8680f7006403a842f002e004c07c806b0c1208a44f986bf065215fc2c9836d000201ec16a89a703c215ca03dc075003210bc07c806b04521afc194859300020db44f9860903d607c42b94075802e0ce41cc848914d225e40e3862b03e22b12038c0d907c901b607c806b15460b441e880ed05f901a607180e103620aca00bc0f900ea1034211806913e6006400e8aa300e2071c01e81eb03da001c2178313025201ac036807b0c12020c2be85050a62005c0aa8179096a00040cd857907de0de40de8277006a16a43fe87f3095a1faa01ac7ff0fda12b43fa401780e203e403a89f3038e103400c801d154600f4041857d062601ec211806905ce07ac0f6812905fe01ac04a80a3170200040ce81ef002e0be42d48034810703e403a801d13e62524551407b81f201d44f9801d12fe2a8a03ac071003a04b40958345010629a2038c01d00da061c096834501f217d2034c0f900da01d40348071003a01ec55182d70afa25e44f98a690256020c1ce84b7075a0514415408381f20b44551839110c203b402a407180e2144c411814d038e25e2038c35308fe004c03a806901f201ac1e8822500e201e44f94071869213440384079802601ac4bc81d314d20f9c562838d1436194203ac0f900d61624041807512f227cc534812d00f20f9c03d838d073201540e98115158901ee04184a3096d01e61a984a315e101d62c480f900ea0d4c00e84a306422a8a03ac589010603e44bf8aa30b0208941a484e500e304f425281f103cd01a603483e501f204b44f9812901760c841a98513003a059404a406981f204b420689f307ba) (q (ReplayFast.packedGroup 6 0x16a402080350b260232032c00f0ffa1f1c1fe80690ecd016e20980190e7e007406082d7039a08a2027c0190e7e0e644428411009a003600687e4809b003c3fe867512f22c7a006c3cb0912071c31581f105a62b14107800c8073003c45c873f0456115c24480950c12045c3198570806f07341888802806726ac2cb822b0066025407a8009062209c413a88f3040a12340078245057100c6400876903ba00c43d3822b1482202c061859713560f1c19e80330146025451480f508cd00ce115814f12d209d2018c80103ba1da4002828300621fb4019879500761a543258039012e02ac075823d047618343c0815705b2233c2e7866b006e07a201dc7e3000a166c59a84c500761fd201cc3e500720d2c00e403987ca0d2c400876907c6036c1f28343086e00cc018825303ba074404a885f01ea1fd443a8b10806700c43f681dd000a08944c2880705d60584211834306ba27e459a81570d2a22bc24a40318a42015a00fc01900c9003e007892b12ee1cfa00dc71b009a0d8403a83f2801f006c4958039001e00c42d68022801f01ec00f858912e2003c05a80ef00e1003e019858912e201ec00f800f00aa0adc027805b00e3007427e8b7e80b71624007805513aa0d3c1c783610195013e04589d509120e3c162400f806616244b8801f038e003c1ef83e30112160400e83370c55003e2c4801f0066003c17681c700a6016c0278aa30b020074315882306a20cec21d83f307da1084038846f0b45013e2c4801f0066003c17681c700a625c4161808700e5003e0e382cf05a6160400e862b10460cec007403380f6007c27a880905a618cc0278261006501ee03d81c70162160400e80b3076a015405ac34b139102ce281880d071e099a058c01f089201ec0e38107003e02c4168807b038e046402a83b307ca01ec2c4801f038e19ac05889d50a5a08ba058c07b0b12007c22489d5038e03bc0458055080e162400f844913aa022c1f1407b803e11242c4807b010e1604428801c810f275407d82d680f7007c224858900f6021c044c9d501160b5a043c0870b020074293850a810f01ec00f8261010e18cc22488cb0a0a24c450d85810912022c117407b87c601ec043c3b70756141a03dc01f07c6098402a8389003e01542c089a907c601ce564843a803f016c00f82cb0b120b244ea807301f6022c0778125011218cc283807b00ff0e6c10a83ab07cd01ee02283c30bad01ce2c48970803f16244b8801f00f6016c2c4807313aa1224163897f0112142c19b833b072a0f7c4e483e5150e0fcc03f83db08ce11bc06c8aac80e700742c48b7f010e140416a807308b6286c2e283a907bd01ce00e858916fe021c28082d5003e01ec039857b062e01f43a98958810f021c18c831701e20022043c0870b122dfc00e805b008a01cc28f866b01620024094886b014a0f5c35382bd0a0d02c6103809d051a141a039c05b008a162400e801f00f62b24058897f00e502c600e805b0146137404a80bb0252018c100408780b625fc044401f8b1208944ea805b12e227dc4ad852d012a04a404380890162071c15e801e816305ec283893b1261022621e813a810f14040bd893107560ea41f3407b80b6006400b832700f6081c0bd89310722233203dc58912e2005c00c805b064e04ec043841107322dfc26e8483016616244b881230032016c03d4087803216244b8812300b610644bc87e516fe054424180071402100c45581d100f70314192406f912a0022031c11905f90186245814080b7016c18a80b100f5016e495806100710126099830d065d010e29187b4800b00143ff403b87fe016c3b4403785da071c037402380761f4c03187cb006e1f54024878900460a3c04387ab0d2a01940f483f907fe010c3dd875f08b6035404480570f9a1a5c0ad877309da153c00e80a303a203a404a811b022101be10f81f280cb00dc3ea804902be1e22024c03b0fa6018c3e58a1f006e1f54570806f006e1f54032866b023a07a400a81c7009101be01b87d500ca19ac21a8003086e01bc08e81e90f4217a40e383d7024a00441e283230afa26340a5839a80df00dc09a4065806e1f5403288c515c20472032c0370faa2b8428a81e8806f16f445c858f0b7a22e44f4853b138e16f445c8833138e031c3c482250b7a22e44f480630f9600ec3e980650f7600dc39b81cd062e03341ff80b5029100de4e380c70f1208944f489d501aa00b42de88b900de01f401d87d302aa1f3c063878913d2271c4ad87cd098a051c349881b044a16f445c803704a22af43cd82ff04b202dc1fb809507820afc165815282ab27a424185bd11721634063878913ee271a063c2e50b7a22e44f489c7006e018c3e5803b0fa60fe41ff87bb0ebe163c0aa849b0d2a0c5c2a9864b018e08ec05a8a2e82cb122c351404380c61f2c01d87d307fe1d7c1fc80430f75021e01d87d3051e018c3e583f907fe166c3dd875f0087010c3b9805b017e021a0b0c0ad1671057e01187ab0bee043a0acc5ed10ae20d2090c53b0bee145441881210bda286c177857d10ae1aea0aac03b0fa6051c2618ae908c2021a032c03b00c601920a9c17b0a0e03bc319414b8916122428083c307820d5c0bd4149930a1d7a0a3c03b0fa600dc2cd40b58956178403e81cd016a098443c414582c2094407bc1cd00f9036e21b80f681ab) (ReplayFast.packedGroup 6 0x19ac1118029015e013c02a4029834e092a005c00b10b600a203dc5c90b9a07c403f807d10ae0432039c07301521b0403d40a980be122428140a78b02122403d82d4814b1b04052857d09122402052c5030712017402a40a380ba01fa04cc073004500be04c802e8143173c12383e6801f17dc049800f0ce101ae2d8802e80c301ac0308008813f049c043409b87c6027c04d83de813f01fc5b880228137279c4908b4500f902662d88004804304dc0998020811f00bc2db801e80532014014827f00690206040820b014d0236200846680231004008408b88020e7a044c4010735021e200810080471044011407f8816008a03ec40d004501ee07d802280eb10a4011407381e6008a038c0f9004501be211802280db109c011406b88ba008a034c4470045019620e802280c70e5c011406188b2008a02fc399004501761c880228037009400d405b8c0a0f62013c0fd004d012e14f804a80a7014c2f4404f886a227a026c23101b5011e596804280832e1c002402b851e00aa01fc413004500ae14c8757140e0a8c01f400d83a20032007c00f005500fe00786d48073003c5654037801e077a01ac00f0ef900be00787f68053003c3d14027801e1f1200cc00f0ec9005e00782a3035d004e0008515106217dc4fe80130a2a048429d801902320bd40f581e5027a249424488e51319004e28a85f7024214ec46985cb106e000c0ac83ab10d1002e0078759005e1e8a003c00f035d0006000844b00322c5a000c001117214ec00088b90052004c0058007091203dc2824007800e004c000802911720074566807c800f003c0098001004616b400580070ffa00a445c80170912022c231807d08a20734283807f163d005e282803f0a05004e0078001004616b445c802904a21e9400b857d0be60bfc3fe828300261fac24187f3098a023a00bc0011172252c000800b0a0600a428281cd11720c6458980088027002c0008029117211f42828503039a20cc00483c10135003604f80948017144c28b8001004616b428680291172002c129822b062a094400680370965003600787fd070224c40a2400b874e000401185ad0f4a1fac3f9800b001e000401185ad0ffa20fc2788283060e0c24006897b095a0eec02e400d800200a445c82ff02f2005a005c00f0002008c2d687fd0fe613143d286330a1a001c01488b900260a0c5a4800d0d2a1a4c34f8181115e206c30d8493092209640eb80b7004e0c5c18c81050db60dac00e808501de025400580a50f8d009e00080291172005e2c7810f0be615a424c807c8027003c00080230b5a1e943fe8179001b0a0c53140078002008c2d680291172035c3d28449108a004c0e7848b02e60594289800f000222e401480230b5a1ff414182ff0a1a1fac00385db0aca0f243f984c516921a5434988af1036124c12b815702f20182003c001089e22e2000c0190e7e000407c8007003a03ec0e7848b001a142c320816509f20e5c4b48326801b006439f800101f20c8a003c0190e7e000407c80f30732001c205832309121f94496400780321cfc00080f3080a18cc0a6400180321cfc0008399110a013c20885a9000a04e444283990019000600c873f003a00040a882d105aa0e940e3835b00de04b409484130e460252000c00f002e006439f800105ce24c417483910152017c00386750762144430484830a95000600c873f002e00d42d4800505b21e5400080a902ca016c08c8513004e01a43f68157072605f2000c0190e7e005c01a857b007200740208b53124e000407f8009025a04ac0364001801e249c5a980190b521e5400282d9003a1004013800100aa045404a80b7025600240e682d705fe250432b865d0c961a7c11c868f02ae0e4c12f81428003003c0138927003216a43ca8005003a10040e38aa303d607b40f8850505fe1d0c023848308fa00043fa87ed16ca0e4c0858603036a06dc04b82b501ba0252020c019006a16a43ca873f002e00e400282d9003a018c003804100ca071c55187ed012e141c17f8393012a0e5c2cd80b715f61a4c004881b01fe105c0134039803200d42d48005170e006401a85a9000a005c39f840105ce24c4174839101520a5c14c828300be042c3b487a70cea0ec428880bd007100d6007801700321cfc00e87fd006a0a6414782830ece1e4c3d2805b00e2028201ac019002e1cfc01a82e712620ba41c880a9009a017a01ac01700321cfc00e803501fe016c0388095022a08bc4b182bd062601aa038c0190e7e005c064805b908a21841cb8968806b003c3c987fd05b2005c00c873f003a10fc3d2803500b6122c05481650232144c3f5806902ae05f42628a430fe501a600c873f10c2122c0e4884080b7016c00c873f003a025405b89410cb2199419780d303a21d9a02dc00f0ffa006439f801d013208ec324864b1036198c12b8417065a0cbc0bc80b7034604bc068877f0ece038c07081b300c2025201ac00f0af61e4c3fe82d9012e04541bb822f013201544b180a9057a130c0f5850509061c3c13182f8802f003c00c873f003a14c402d8391072e13ec27f84f305ae0b5459782ff0376030416c89310012005c08f83130daa103408c806304d607ac01a8095012e01942d483f10b2606740f782f880cb006400280410f2a1fb41c98098806b003c36a80190e7e24240fb817900ca))) (q (q (ReplayFast.packedGroup 5 0x22bc32586ab1036186c07382590bba057400585d50a6214d40548165003a02140068067014a012403082d90139002e34f861b0882110c222800b00b20e841ff8637143602e401f83a500be0212005c443088a002a012c515002a0bac462817b00ea01b43184023805e003c001802315ed008604080608017014401086470015008e01183f9000616c43e14023801e01aa00cc06d0145003e007801903ba16ec3dc40198b66003e302806500d201ea005c33103b20cba001c0030016003c00580190a360d1a00cc02f0007000c00580930ce2148433581ed00f1000e005805b0006148400c835900ae01e405080770c4e1d6a00cc00b0a42000c4aa805700f21604522804f017e1bfc09f400b8016004c0ff89f10017002c00c87ed000601043ca87b905b6016c01d86950c9608ec04b83e30b7601ba00cc00b00fe16cc001805b0056002c037809b07c6025c2da851507721e143d785cf0f620b64072400b8016001402d87e30b7a0ffc018400b8b66000c037802300320f7c00583e28033227c1f18a1b01560062011c06f0a2a173c50d801b80ba008c00ac07300e20c8a008c5f90309002e53380368007000c00581d5002a02b4008801f005219ac21a85c107ca0d2c078849b011226da008c015004a002c056824f012200a4037866b086e10d40b183e500220d2c0e88095013e021c1f7811b03f50056014800b002a07542e08032802b00a4089866b002a002c01481d50b8203b40168489006a163c00d8950806b00a4037842d006a13dc2d98abe80172b840054015807215fc00d400b801616f400a80cf015a02440128a8102c225140fc803d00de19ac0b183e50696074442f85b30fda00c41e6881d007500f64c28015802a2a040fc803d00de19ac1f2834b0e36093c01c81630b2e032440f83f1012a0d94093808c807b00541f140378046279c03e4015802a00f42cb82230b0602c40ff4015807a07fc08183dd00de02bc0278055044a013400a8083006e00b4276836106fe0f3c045800906820cac481403d815e006630685ce802308944d481c700a600f4022801101120062058c597044610dc037804d002a00b4124833d07da0fcc11a82650022250a01cc24f02c600e2035c7dd0b621f8a01cc24f02d200e2019c0ed00de10dc111859713aa14b413c80c906ca00cc04a809f07e1000e0278002806b2b84002806b0a2a00d4462807f8b6a010a035c06b15c2001201ac5b300dd00a62e7878f0c19002e027800a80330c8c4c6400b8032002c1118277000602441258249015e01540b487548033002c0148035052a006423c80ad012207b4001866b033100a613b800b0ade) (ReplayFast.packedGroup 3 0x1403f800b8046145400d80230a2a005450d83a50016003444c81cd014e2cba006ca1b05a6071c00685ce8017145400a8a1b003200fc0e3805f0aa1001e00e83f90046002c004800f00061eb400380170c4e0084520401d8046002c004800f00061ea400e8007002e165c31389dd009500760c681310c4d002628a80150012006e036801a801303fc1158a1b05a20b5418981c70012015403180750131006600c807d001b01d402a400b801e000c57b800b0b6a011a005c003001e1b4c57b830b001e000c57b87ef001e008c012802b0a2a005400183b915ee1c2c00386c50f7a1efc3cc87c1004e1e1c34a86930d3e)) (q (ReplayFast.packedGroup 2 0x140098005003e000c00385b708d9001e0088005800e00242d980048013003c0018af70b66001e011800700160424004847d0a2a2b64054805f0a7e142437780df0ee2157c436400b80160034001800b001e00542da8af6802b003c0018046801b010c2da8004800f001c011800d000a002403f400d800e) (ReplayFast.packedGroup 0 0x80050026000c04780048007))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h61 h64 h100 h105 h107 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4167,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1144 71),Z2276,(R u120 Z3301 120)⟩,⟨(R u71 (R u70 Z344 70) 71),(R u32 Z1381 32),(R u121 Z2523 121),Z3789⟩,⟨(R Z630 u69 69),(R u32 Z1535 32),Z2745,Z3963⟩,⟨Z913,(R (R u100 Z1847 100) u108 108),(R u121 Z2943 121),Z4047⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1210 u96 96),Z2360,Z3373⟩,⟨Z450,Z1405,(R Z2589 u122 122),Z3866⟩,⟨(R u71 Z721 71),(R Z1582 u96 96),(R u120 Z2790 120),Z3981⟩,⟨Z952,Z1905,(R Z3100 u122 122),Z4072⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1296,Z2382,Z3512⟩,⟨(R u107 Z507 107),Z1459,Z2646,Z3910⟩,⟨(R Z790 u96 96),(R Z1687 u105 105),(R u120 Z2837 120),Z4003⟩,⟨Z1034,(R u71 Z1997 71),Z3198,Z4117⟩⟩,⟨⟨(R u71 Z302 71),Z1350,Z2424,Z3614⟩,⟨(R Z575 u108 108),(R u32 Z1492 32),(R u120 Z2686 120),Z3941⟩,⟨Z875,(R u107 (R u100 Z1774 100) 107),(R u120 Z2892 120),Z4024⟩,⟨(R u70 Z1086 70),(R (R Z2165 u105 105) u108 108),Z3247,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1152 71),Z2317,(R Z3313 u96 96)⟩,⟨(R u65 Z396 65),Z1385,(R u121 Z2531 121),Z3817⟩,⟨(R u70 Z661 70),(R u32 Z1540 32),(R Z2751 u125 125),Z3967⟩,⟨Z929,Z1880,(R u121 (R u107 Z3028 107) 121),Z4054⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1252 121),Z2365,Z3382⟩,⟨Z459,Z1415,Z2594,Z3879⟩,⟨(R u71 Z729 71),Z1586,(R u120 Z2794 120),Z3985⟩,⟨Z975,(R u70 Z1938 70),(R u61 (R u57 Z3106 57) 61),Z4079⟩⟩,⟨⟨(R u70 Z274 70),(R Z1317 u122 122),Z2410,Z3563⟩,⟨(R u107 Z516 107),Z1466,Z2656,Z3922⟩,⟨(R u65 Z828 65),(R u100 Z1720 100),(R u120 Z2841 120),Z4009⟩,⟨Z1041,(R u71 Z2003 71),(R (R Z3205 u122 122) u125 125),Z4122⟩⟩,⟨⟨(R u71 Z310 71),Z1359,Z2435,Z3620⟩,⟨(R Z579 u108 108),Z1513,(R u120 (R u100 Z2690 100) 120),Z3945⟩,⟨Z882,(R u107 (R u100 Z1780 100) 107),(R u120 Z2900 120),Z4031⟩,⟨(R u70 Z1095 70),(R (R Z2169 u108 108) u122 122),Z3257,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1158,(R (R Z2327 u105 105) u125 125),Z3328⟩,⟨(R u65 Z408 65),Z1390,(R (R Z2562 u49 49) u58 58),Z3854⟩,⟨(R u70 Z670 70),Z1571,(R Z2777 u56 56),Z3973⟩,⟨Z939,Z1886,(R u121 Z3038 121),Z4060⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1260 121),Z2369,Z3388⟩,⟨Z468,(R Z1422 u96 96),(R (R Z2620 u49 49) u59 59),Z3897⟩,⟨(R u32 Z745 32),(R (R u32 Z1612 32) u64 64),Z2806,Z3993⟩,⟨Z985,(R u70 Z1946 70),(R u61 (R u57 Z3116 57) 61),Z4084⟩⟩,⟨⟨(R u70 Z278 70),(R Z1321 u122 122),(R u107 Z2414 107),Z3569⟩,⟨(R u44 Z534 44),(R Z1477 u125 125),Z2677,Z3927⟩,⟨(R u65 Z835 65),Z1725,Z2846,Z4013⟩,⟨(R Z1051 u69 69),(R u120 Z2045 120),(R Z3210 u122 122),Z4135⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1371,Z2470,Z3762⟩,⟨Z613,Z1525,Z2700,Z3949⟩,⟨Z892,(R u107 Z1789 107),(R u120 Z2906 120),Z4037⟩,⟨(R u70 Z1103 70),(R (R u107 (R Z2219 u105 105) 107) u108 108),(R Z3261 u125 125),Z4155⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1186 u56 56),Z2356,Z3337⟩,⟨Z431,(R u32 Z1394 32),Z2579,Z3861⟩,⟨(R u70 Z679 70),Z1576,(R u120 Z2783 120),Z3977⟩,⟨Z948,Z1895,Z3052,Z4066⟩⟩,⟨⟨Z188,(R (R Z1291 u25 25) u58 58),Z2377,Z3434⟩,⟨(R Z496 u43 43),(R Z1427 u96 96),Z2642,Z3902⟩,⟨(R u32 Z758 32),(R u65 Z1676 65),(R u120 Z2833 120),Z3999⟩,⟨Z1001,Z1952,(R u61 (R u57 Z3123 57) 61),Z4089⟩⟩,⟨⟨(R u7 Z286 7),(R (R Z1345 u25 25) u59 59),(R u107 Z2419 107),Z3575⟩,⟨Z556,Z1481,(R u100 Z2681 100),Z3934⟩,⟨Z856,(R u100 Z1733 100),Z2858,Z4017⟩,⟨(R u6 Z1071 6),(R u44 Z2132 44),Z3243,Z4140⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1376 32),(R Z2487 u108 108),Z3778⟩,⟨Z622,(R Z1530 u96 96),Z2736,Z3957⟩,⟨Z898,(R u100 Z1832 100),(R u120 Z2910 120),Z4042⟩,⟨(R u7 Z1127 7),(R u44 Z2235 44),Z3293,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1146 71),Z2304,Z3302⟩,⟨(R u71 (R u70 Z345 70) 71),(R u32 Z1382 32),(R u121 Z2525 121),Z3792⟩,⟨(R Z631 u69 69),(R u32 Z1537 32),(R Z2747 u125 125),Z3964⟩,⟨Z916,(R (R u100 Z1849 100) u108 108),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),Z4048⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z1246 121),Z2361,Z3375⟩,⟨Z451,Z1409,(R Z2591 u122 122),Z3874⟩,⟨(R u71 Z723 71),(R Z1583 u96 96),(R u120 Z2791 120),Z3982⟩,⟨Z958,(R u6 Z1924 6),(R (R Z3101 u108 108) u122 122),Z4074⟩⟩,⟨⟨(R u70 Z271 70),Z1306,Z2390,Z3515⟩,⟨(R u107 Z510 107),Z1460,Z2647,Z3912⟩,⟨(R u65 Z821 65),Z1693,(R u120 Z2838 120),Z4004⟩,⟨Z1035,(R u71 Z1999 71),Z3199,Z4118⟩⟩,⟨⟨(R u71 Z303 71),Z1353,(R u107 Z2425 107),Z3615⟩,⟨(R Z576 u108 108),(R u32 Z1493 32),(R u100 Z2687 100),Z3942⟩,⟨Z876,(R u100 Z1775 100),(R u120 Z2893 120),Z4027⟩,⟨(R u70 Z1089 70),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3254,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1153 71),(R (R Z2323 u105 105) u125 125),Z3317⟩,⟨(R u65 Z399 65),(R u32 Z1386 32),(R u121 Z2532 121),Z3823⟩,⟨(R u70 Z664 70),(R u32 Z1541 32),(R Z2752 u125 125),Z3968⟩,⟨Z931,Z1881,(R u121 Z3029 121),Z4055⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1255 121),Z2366,Z3384⟩,⟨Z460,Z1416,(R (R Z2615 u49 49) u59 59),Z3880⟩,⟨(R u71 Z730 71),(R u32 Z1589 32),Z2796,Z3986⟩,⟨Z976,(R u70 Z1940 70),(R u61 (R u57 Z3110 57) 61),Z4081⟩⟩,⟨⟨(R u70 Z275 70),(R Z1318 u122 122),Z2411,Z3564⟩,⟨(R u107 Z519 107),Z1468,Z2662,Z3924⟩,⟨(R u65 Z830 65),(R u100 Z1721 100),Z2843,Z4010⟩,⟨Z1043,(R u71 Z2004 71),(R (R Z3206 u122 122) u125 125),Z4132⟩⟩,⟨⟨(R u71 Z311 71),Z1360,(R Z2459 u64 64),Z3708⟩,⟨Z609,Z1514,(R u120 Z2691 120),Z3946⟩,⟨Z884,(R u107 Z1783 107),(R u120 Z2902 120),Z4032⟩,⟨(R u70 Z1097 70),(R u107 Z2214 107),(R Z3258 u125 125),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1163,(R (R Z2328 u105 105) u125 125),Z3331⟩,⟨(R u65 Z411 65),Z1391,(R (R Z2563 u49 49) u58 58),Z3858⟩,⟨(R u70 Z674 70),Z1572,(R u120 Z2780 120),Z3974⟩,⟨Z942,Z1889,(R u121 (R u107 Z3039 107) 121),Z4061⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1261 121),Z2371,Z3390⟩,⟨Z472,(R Z1423 u96 96),Z2623,Z3898⟩,⟨(R u32 Z749 32),(R (R u32 Z1613 32) u64 64),Z2817,Z3994⟩,⟨Z991,(R u70 Z1949 70),(R u61 (R u57 Z3117 57) 61),Z4085⟩⟩,⟨⟨(R u70 Z279 70),Z1322,(R u107 Z2415 107),Z3570⟩,⟨(R u44 Z540 44),(R Z1478 u125 125),(R u120 Z2678 120),Z3928⟩,⟨(R u65 Z837 65),Z1727,Z2847,Z4014⟩,⟨(R Z1053 u69 69),(R u120 (R u100 Z2049 100) 120),Z3211,Z4137⟩⟩,⟨⟨Z315,Z1372,(R Z2482 u108 108),Z3763⟩,⟨Z616,Z1526,Z2729,Z3950⟩,⟨Z894,(R u100 Z1826 100),(R u120 Z2907 120),Z4039⟩,⟨Z1105,(R (R u107 (R Z2220 u105 105) 107) u108 108),(R Z3263 u125 125),Z4156⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z1193 120),Z2357,Z3339⟩,⟨Z437,Z1395,Z2583,Z3862⟩,⟨(R u71 Z714 71),Z1578,Z2784,Z3978⟩,⟨Z949,(R Z1900 u69 69),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4068⟩⟩,⟨⟨(R u6 Z255 6),(R (R Z1292 u25 25) u58 58),Z2379,Z3437⟩,⟨Z501,Z1428,Z2643,Z3904⟩,⟨Z772,(R u65 Z1679 65),(R u120 Z2834 120),Z4000⟩,⟨Z1002,(R u7 Z1977 7),(R u61 (R u57 Z3124 57) 61),Z4114⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z1346 u25 25) u59 59),(R u107 Z2420 107),Z3577⟩,⟨Z559,(R u32 Z1482 32),(R u100 Z2683 100),Z3935⟩,⟨Z860,Z1736,(R u120 Z2886 120),Z4018⟩,⟨(R u6 Z1073 6),(R (R Z2142 u41 41) u58 58),Z3244,Z4141⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1377,(R u121 Z2516 121),Z3780⟩,⟨Z625,(R Z1531 u96 96),Z2738,Z3958⟩,⟨Z902,(R u100 Z1837 100),(R u120 Z2911 120),Z4043⟩,⟨(R u7 Z1129 7),(R u44 Z2236 44),(R u120 Z3295 120),Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1148 71),Z2306,(R u120 Z3304 120)⟩,⟨Z368,Z1383,(R u121 Z2528 121),Z3810⟩,⟨Z633,(R u32 Z1538 32),(R Z2748 u125 125),Z3965⟩,⟨Z925,(R (R u100 Z1850 100) u108 108),(R u121 Z3026 121),Z4049⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1249 121),Z2362,Z3378⟩,⟨Z454,Z1410,(R Z2592 u122 122),Z3875⟩,⟨(R u71 Z726 71),(R Z1584 u96 96),(R u120 Z2792 120),Z3983⟩,⟨Z972,(R u6 Z1925 6),(R (R Z3102 u108 108) u122 122),Z4075⟩⟩,⟨⟨(R u70 Z272 70),Z1307,Z2392,Z3548⟩,⟨Z512,Z1462,Z2649,Z3917⟩,⟨(R u65 Z824 65),Z1701,(R u120 Z2839 120),Z4005⟩,⟨Z1037,(R u71 Z2000 71),Z3200,Z4120⟩⟩,⟨⟨(R u71 Z308 71),Z1354,(R u107 Z2427 107),Z3616⟩,⟨(R Z577 u108 108),(R u32 Z1494 32),Z2688,Z3943⟩,⟨Z878,(R u107 (R u100 Z1777 100) 107),(R u120 Z2896 120),Z4029⟩,⟨(R u70 Z1091 70),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3255,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u71 Z1155 71),(R (R Z2325 u105 105) u125 125),Z3320⟩,⟨(R u65 Z402 65),(R u32 Z1387 32),Z2537,Z3825⟩,⟨(R u70 Z667 70),(R u32 Z1544 32),Z2753,Z3969⟩,⟨Z933,Z1883,(R u121 Z3036 121),Z4057⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1257 121),Z2367,Z3385⟩,⟨Z463,Z1417,(R (R Z2616 u49 49) u59 59),Z3881⟩,⟨(R u71 Z732 71),(R (R u32 Z1609 32) u64 64),Z2797,Z3987⟩,⟨Z977,(R u70 Z1941 70),(R u61 (R u57 Z3111 57) 61),Z4082⟩⟩,⟨⟨(R u70 Z276 70),(R Z1319 u122 122),Z2412,Z3566⟩,⟨Z521,Z1471,(R u120 Z2674 120),Z3925⟩,⟨(R u65 Z832 65),(R u100 Z1722 100),Z2844,Z4011⟩,⟨Z1045,Z2005,(R (R Z3207 u122 122) u125 125),Z4133⟩⟩,⟨⟨(R u71 Z312 71),Z1365,Z2463,Z3713⟩,⟨Z610,Z1516,(R u120 (R u100 Z2692 100) 120),Z3947⟩,⟨Z886,Z1784,(R u120 Z2903 120),Z4033⟩,⟨(R u70 Z1100 70),(R (R u107 (R Z2217 u105 105) 107) u108 108),(R Z3259 u125 125),Z4152⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1168 32),Z2329,Z3333⟩,⟨(R Z417 u105 105),(R u32 Z1392 32),(R (R Z2565 u49 49) u58 58),Z3859⟩,⟨(R u70 Z676 70),Z1573,(R u120 Z2781 120),Z3975⟩,⟨Z945,Z1890,(R u121 Z3040 121),Z4062⟩⟩,⟨⟨Z141,Z1263,Z2372,Z3425⟩,⟨Z473,(R Z1424 u96 96),Z2638,Z3900⟩,⟨(R u32 Z751 32),(R u65 Z1670 65),Z2823,Z3997⟩,⟨Z999,(R u70 Z1950 70),(R u61 (R u57 Z3118 57) 61),Z4087⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1343 u25 25),Z2416,Z3572⟩,⟨Z548,(R Z1479 u125 125),(R u120 (R u100 Z2679 100) 120),Z3929⟩,⟨Z840,(R u100 Z1730 100),Z2849,Z4015⟩,⟨(R Z1054 u69 69),(R u120 (R u100 Z2054 100) 120),(R (R Z3236 u59 59) u64 64),Z4138⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1374,(R Z2483 u108 108),Z3775⟩,⟨Z618,(R Z1528 u96 96),Z2730,Z3951⟩,⟨Z895,(R u100 Z1828 100),(R u120 Z2908 120),Z4040⟩,⟨(R u7 Z1116 7),(R (R u107 Z2221 107) u108 108),Z3291,Z4157⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z1196 120),Z2358,Z3341⟩,⟨Z440,Z1403,Z2586,Z3863⟩,⟨(R u71 Z717 71),Z1579,Z2787,Z3979⟩,⟨Z950,(R Z1901 u69 69),Z3083,Z4069⟩⟩,⟨⟨(R u6 Z256 6),(R (R Z1293 u25 25) u58 58),Z2380,Z3509⟩,⟨Z503,Z1456,Z2644,Z3906⟩,⟨(R Z786 u96 96),(R u65 Z1682 65),(R u120 Z2835 120),Z4001⟩,⟨Z1003,(R u71 Z1993 71),Z3158,Z4115⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1347 u59 59),(R u107 Z2421 107),Z3579⟩,⟨Z561,(R u32 Z1485 32),(R u120 Z2684 120),Z3936⟩,⟨Z863,Z1744,(R u120 Z2888 120),Z4021⟩,⟨(R u6 Z1074 6),Z2161,Z3245,Z4142⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1379,(R u121 Z2519 121),Z3783⟩,⟨(R Z627 u69 69),(R Z1533 u96 96),Z2739,Z3961⟩,⟨Z905,(R u100 Z1838 100),(R u121 Z2936 121),Z4045⟩,⟨(R u7 Z1130 7),(R u44 Z2239 44),Z3296,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u71 Z1150 71),Z2311,(R u120 Z3307 120)⟩,⟨(R u1 Z370 1),Z1384,(R u121 Z2529 121),Z3816⟩,⟨(R u6 Z650 6),(R u32 Z1539 32),(R Z2750 u125 125),Z3966⟩,⟨Z926,(R (R u100 Z1851 100) u108 108),(R u121 Z3027 121),Z4052⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z1251 121),Z2363,Z3380⟩,⟨Z457,Z1411,(R Z2593 u122 122),Z3876⟩,⟨(R u71 Z727 71),(R Z1585 u96 96),(R u120 Z2793 120),Z3984⟩,⟨Z973,(R u70 Z1935 70),(R Z3103 u108 108),Z4076⟩⟩,⟨⟨(R u70 Z273 70),Z1312,(R u107 Z2409 107),Z3550⟩,⟨(R u107 Z513 107),Z1465,Z2651,Z3918⟩,⟨(R u65 Z826 65),Z1710,(R u120 Z2840 120),Z4006⟩,⟨Z1039,(R u71 Z2002 71),Z3204,Z4121⟩⟩,⟨⟨(R u71 Z309 71),Z1357,Z2432,Z3619⟩,⟨(R Z578 u108 108),Z1512,(R u100 Z2689 100),Z3944⟩,⟨Z880,(R u100 Z1778 100),(R u120 Z2897 120),Z4030⟩,⟨(R u70 Z1093 70),(R (R Z2168 u105 105) u122 122),Z3256,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1156 71),(R Z2326 u125 125),Z3321⟩,⟨(R u65 Z405 65),(R u32 Z1388 32),Z2541,Z3830⟩,⟨(R u70 Z668 70),Z1547,Z2758,Z3970⟩,⟨Z937,Z1884,(R u121 (R u107 Z3037 107) 121),Z4058⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1258 121),Z2368,Z3386⟩,⟨Z466,Z1421,(R (R Z2618 u49 49) u59 59),Z3883⟩,⟨Z739,(R (R u32 Z1610 32) u64 64),Z2804,Z3988⟩,⟨Z980,(R u70 Z1944 70),(R u61 (R u57 Z3112 57) 61),Z4083⟩⟩,⟨⟨(R u70 Z277 70),(R Z1320 u122 122),(R u107 Z2413 107),Z3568⟩,⟨Z527,(R Z1476 u125 125),(R u100 Z2676 100),Z3926⟩,⟨(R u65 Z834 65),Z1724,Z2845,Z4012⟩,⟨Z1048,(R u120 (R u100 Z2043 100) 120),(R (R Z3209 u122 122) u125 125),Z4134⟩⟩,⟨⟨(R u71 Z313 71),Z1370,Z2464,Z3756⟩,⟨Z612,Z1517,(R u100 Z2693 100),Z3948⟩,⟨Z889,(R u107 Z1786 107),(R u120 Z2904 120),Z4034⟩,⟨(R u70 Z1102 70),(R (R u107 (R Z2218 u105 105) 107) u108 108),(R Z3260 u125 125),Z4153⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1174 32),Z2341,Z3335⟩,⟨Z421,(R u32 Z1393 32),Z2570,Z3860⟩,⟨(R u70 Z677 70),Z1575,(R u120 Z2782 120),Z3976⟩,⟨Z947,Z1892,(R u121 (R u107 Z3041 107) 121),Z4063⟩⟩,⟨⟨(R u100 Z187 100),Z1269,Z2374,Z3427⟩,⟨Z474,(R Z1426 u96 96),Z2641,Z3901⟩,⟨(R u32 Z755 32),(R u65 Z1673 65),(R Z2830 u56 56),Z3998⟩,⟨Z1000,(R u70 Z1951 70),(R u61 (R u57 Z3122 57) 61),Z4088⟩⟩,⟨⟨(R u7 Z285 7),(R (R Z1344 u25 25) u59 59),Z2418,Z3574⟩,⟨Z554,(R Z1480 u125 125),(R u120 Z2680 120),Z3930⟩,⟨Z845,(R u100 Z1731 100),Z2850,Z4016⟩,⟨(R u6 Z1069 6),Z2117,Z3242,Z4139⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1375,(R Z2486 u108 108),Z3776⟩,⟨Z619,(R Z1529 u96 96),Z2733,Z3952⟩,⟨Z896,(R u100 Z1829 100),(R u120 Z2909 120),Z4041⟩,⟨(R u7 Z1120 7),(R u107 (R Z2222 u105 105) 107),(R u120 Z3292 120),Z4159⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z1202 120),Z2359,Z3372⟩,⟨Z448,Z1404,(R Z2588 u122 122),Z3864⟩,⟨(R u71 Z720 71),(R Z1581 u96 96),Z2788,Z3980⟩,⟨Z951,(R Z1902 u69 69),(R (R Z3099 u108 108) u122 122),Z4070⟩⟩,⟨⟨(R u6 Z257 6),(R Z1295 u58 58),Z2381,Z3510⟩,⟨(R u107 Z504 107),Z1457,Z2645,Z3908⟩,⟨(R Z789 u96 96),(R u65 Z1685 65),(R u120 Z2836 120),Z4002⟩,⟨Z1032,(R u71 Z1994 71),(R (R Z3184 u58 58) u64 64),Z4116⟩⟩,⟨⟨(R u71 Z301 71),Z1349,Z2422,Z3613⟩,⟨Z574,Z1488,(R u120 (R u100 Z2685 100) 120),Z3938⟩,⟨Z872,Z1746,(R u120 Z2890 120),Z4023⟩,⟨(R u6 Z1077 6),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3246,Z4144⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u32 Z1380 32),(R u121 Z2522 121),Z3784⟩,⟨(R Z628 u69 69),Z1534,Z2742,Z3962⟩,⟨Z907,(R (R u100 Z1846 100) u108 108),(R u121 Z2938 121),Z4046⟩,⟨(R u71 Z1142 71),(R u44 Z2242 44),(R u120 Z3298 120),Z4166⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
