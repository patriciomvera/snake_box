import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2158521 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326217) (lf 155653) (lf 155653)) (node (lf 128104984289447) (lf 126458199326806) (lf 128104984289447) (lf 128104984289447)) (lf 105015911309471) (lf 122610245099727)) (node (node (lf 29138736029715) (lf 3211591) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 12027736546106405347334) (lf 9076870067985174806694)) (node (node (lf 7969822186296669536392) (lf 16643981319) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642742935) (lf 14027432133) (lf 16175177901)) (node (node (lf 106113677910173) (lf 102266661453876) (lf 106113677910173) (lf 106113677910173)) (lf 105015911276715) (lf 6308945990) (lf 16712130775))) (node (node (node (lf 79791760605864921497911300) (lf 3277077) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034107016) (lf 128658296356966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 292768064666533920) (lf 6308986960)) (node (node (lf 116558702772373) (lf 3318163) (lf 116558702772373) (lf 116558702772373)) (lf 91882494582086001678942224) (lf 44535120453641) (lf 128108474212521)) (node (node (lf 119859250954395) (lf 14227767313) (lf 119859250954395) (lf 119859250954395)) (lf 66524279136297) (lf 13893198023) (lf 61030076833839)) (node (node (lf 29140078370853) (lf 117659958689846) (lf 29140078370853) (lf 29140078370853)) (lf 35738221977629) (lf 136903762043093) (lf 1121531562716496056))) (node (node (node (lf 1417373) (lf 3195173) (lf 1417373) (lf 1417373)) (lf 3020251173) (lf 1859781) (lf 59380406452260)) (node (node (lf 100615985504407) (lf 1187845) (lf 100615985504407) (lf 100615985504407)) (lf 32989107363876) (lf 8560262142083443769540) (lf 131407546245291)) (node (node (lf 12684861589) (lf 17046683665) (lf 12684861589) (lf 12684861589)) (lf 106115288719529) (lf 101553901283135817486237712) (lf 140203773485231)) (node (node (lf 30239321546787) (lf 131953878499386) (lf 30239321546787) (lf 30239321546787)) (lf 12953559197) (lf 6376087579) (lf 17114783983))) (node (node (node (lf 1695919) (lf 3326257) (lf 1695919) (lf 1695919)) (lf 15906218149) (lf 14295834821) (lf 7382818854)) (node (node (lf 252219172996677640) (lf 17046683653) (lf 252219172996677640) (lf 252219172996677640)) (lf 846777897163571348) (lf 129207314800843) (lf 62129722662957)) (node (node (lf 12819095707) (lf 139648178307096) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433594024) (lf 6174711876) (lf 508967238280806448)) (node (node (lf 127005875364007) (lf 125357748158536) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705591) (lf 12839352759550854397980) (lf 1974465)))) (node (node (node (node (lf 73733) (lf 3260685) (lf 73733) (lf 73733)) (node (lf 101716705222821) (lf 139652339056726) (lf 101716705222821) (lf 101716705222821)) (lf 140200551833775) (lf 140202699612319)) (node (node (lf 29139004497941) (lf 3195211) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 15503794375) (lf 128108608659625)) (node (node (lf 17044376608787) (lf 11274616849) (lf 17044376608787) (lf 17044376608787)) (lf 9076626847213796245654) (lf 1695823) (lf 1957999)) (node (node (lf 864779649745649808) (lf 117659824472116) (lf 864779649745649808) (lf 864779649745649808)) (lf 855787295844221098) (lf 122610110881991) (lf 17114783927))) (node (node (node (lf 109962438246537) (lf 3227927) (lf 109962438246537) (lf 109962438246537)) (node (lf 10994520702001000833058) (lf 131957099724906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12953575613) (lf 6174670880)) (node (node (lf 30238247673875) (lf 3211631) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766697) (lf 43985364631560) (lf 136904835670185)) (node (node (lf 2214830101) (lf 14630469649) (lf 2214830101) (lf 2214830101)) (lf 66524816023605) (lf 16040714439) (lf 110621361578709332567638062)) (node (node (lf 88253503491431971867082756) (lf 128655075131446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187757) (lf 136903762043033) (lf 876635))) (node (node (node (lf 253969) (lf 3162407) (lf 253969) (lf 253969)) (lf 4094009381) (lf 1728715) (lf 130307766132933)) (node (node (lf 100066162573463) (lf 12214255621) (lf 100066162573463) (lf 100066162573463)) (lf 270246767524872212) (lf 8560262142083443769480) (lf 1071986469458690250)) (node (node (lf 2214846487) (lf 100065759117336) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 941365585509941392) (lf 9372026984762366017710)) (node (node (lf 56628540153895) (lf 116561118134336) (lf 56628540153895) (lf 56628540153895)) (lf 1564735) (lf 122060489244874) (lf 17114718399))) (node (node (node (lf 270353) (lf 3211583) (lf 270353) (lf 270353)) (lf 3288719403) (lf 15369674949) (lf 131407277777095)) (node (node (lf 119307817394327) (lf 12080021511) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 5436448843) (lf 16175177963)) (node (node (lf 14966841503) (lf 105564391079976) (lf 14966841503) (lf 14966841503)) (lf 9150449853405299277976) (lf 50583239688212) (lf 16175177961)) (node (node (lf 1384489) (lf 136352864600136) (lf 1384489) (lf 1384489)) (lf 96114251527134608856825886) (lf 8523604059) (lf 3195139)))) (node (node (node (node (lf 73735) (lf 3211535) (lf 73735) (lf 73735)) (node (lf 128104447385737) (lf 131956025983066) (lf 128104447385737) (lf 128104447385737)) (lf 9371810785588483047582) (lf 1004422578034032798)) (node (node (lf 83417800140907063963435012) (lf 3211601) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416622121) (lf 14430101703) (lf 136904835915977)) (node (node (lf 10404368998033204142098) (lf 12214255633) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558581) (lf 5302214727) (lf 62129856929839)) (node (node (lf 2886000675) (lf 128654940913716) (lf 2886000675) (lf 2886000675)) (lf 855786745484361882) (lf 122609976533143) (lf 9372063017957162926262))) (node (node (node (lf 368645) (lf 3195163) (lf 368645) (lf 368645)) (node (lf 129204361732267) (lf 139654083887216) (lf 129204361732267) (lf 129204361732267)) (lf 12953559225) (lf 15772475619)) (node (node (lf 47832447000599) (lf 3252619) (lf 47832447000599) (lf 47832447000599)) (lf 8855301943827497320592) (lf 128107668906183) (lf 9150634525732254580904)) (node (node (lf 6241361941) (lf 15435874321) (lf 6241361941) (lf 6241361941)) (lf 35737953443865) (lf 5436465229) (lf 132507192090799)) (node (node (lf 125906229469349) (lf 105565599039546) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665309) (lf 136903761928345) (lf 1941693))) (node (node (node (lf 647199) (lf 3162411) (lf 647199) (lf 647199)) (lf 11879686315) (lf 46734412161093) (lf 1062977070778040516)) (node (node (lf 18143619768341) (lf 14227767301) (lf 18143619768341) (lf 18143619768341)) (lf 103915996995749) (lf 1486237360290627659) (lf 1071985919098699946)) (node (node (lf 6375596055) (lf 116558433779736) (lf 6375596055) (lf 6375596055)) (lf 136902151184565) (lf 14430150867) (lf 1974385)) (node (node (lf 56628540203047) (lf 126456722931776) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956091) (lf 999919527894007962) (lf 2089209))) (node (node (node (lf 1319057) (lf 3326271) (lf 1319057) (lf 1319057)) (lf 3154468903) (lf 125908377247941) (lf 128108608413863)) (node (node (lf 88520954912905) (lf 13422362631) (lf 88520954912905) (lf 88520954912905)) (lf 30790016876566) (lf 7315529805) (lf 130307900350669)) (node (node (lf 35736342749209) (lf 119858042454056) (lf 35736342749209) (lf 35736342749209)) (lf 4094124075) (lf 118761551708356) (lf 2023635)) (node (node (lf 26940786647049) (lf 125358553464916) (lf 26940786647049) (lf 26940786647049)) (lf 106115691405487) (lf 6376054815) (lf 3260675)))) (node (node (node (node (lf 1122313) (lf 3326223) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 128658162139236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356260897) (lf 6376104017)) (node (node (lf 117108525703317) (lf 3277149) (lf 117108525703317) (lf 117108525703317)) (lf 62125695672361) (lf 1035945575865450695) (lf 132506789388489)) (node (node (lf 120409073885339) (lf 12885426193) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 7449862223) (lf 69826572574799)) (node (node (lf 55528088969251) (lf 102266795671606) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026781) (lf 9076770979996205891734) (lf 16712130745))) (node (node (node (lf 9887797121271134814212) (lf 3211553) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 128654538801323) (lf 7121298999747529801888) (lf 59930162274341)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 128107668906181) (lf 7449976939)) (node (node (lf 10537361557) (lf 16107044881) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 5436448841) (lf 140203773485287)) (node (node (lf 125356406538405) (lf 119859250413626) (lf 125356406538405) (lf 125356406538405)) (lf 106115557138605) (lf 1117012018962432152) (lf 8523735103))) (node (node (node (lf 1433745) (lf 3178801) (lf 1433745) (lf 1433745)) (lf 11879686309) (lf 11953868503918762827780) (lf 1062977070777794724)) (node (node (lf 144128933447761928) (lf 15435874309) (lf 144128933447761928) (lf 144128933447761928)) (lf 103916265447573) (lf 15772262603) (lf 62129722712109)) (node (node (lf 10805829783) (lf 126454038577176) (lf 10805829783) (lf 10805829783)) (lf 106115288604825) (lf 1761491) (lf 62129722499121)) (node (node (lf 88859811120685952352403462) (lf 139650862661696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823350956079) (lf 51133398294605) (lf 17114800321))) (node (node (node (lf 1812111379) (lf 3227973) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 56630151028807) (lf 9076870068535266394278)) (node (node (lf 119309428007061) (lf 15301640199) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091751) (lf 3984911095072614334532) (lf 16175177957)) (node (node (lf 2214830105) (lf 131952670539816) (lf 2214830105) (lf 2214830105)) (lf 105016045559963) (lf 117112082825364) (lf 1728691)) (node (node (lf 252227970163572744) (lf 136353669906516) (lf 252227970163572744) (lf 252227970163572744)) (lf 106115691372703) (lf 52232909938719) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 286725) (lf 286725)) (node (lf 101716168335497) (lf 128657222615126) (lf 101716168335497) (lf 101716168335497)) (lf 140200551866551) (lf 140202699612375)) (node (node (lf 46730922074131) (lf 3227975) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 12027736550504854511622) (lf 132506789404901)) (node (node (lf 7969822190145161576584) (lf 17046683655) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7010591510958326464662) (lf 15906513101) (lf 15906676941)) (node (node (lf 106113677910169) (lf 105565196386356) (lf 106113677910169) (lf 106113677910169)) (lf 105015911276699) (lf 6308945942) (lf 16712130743))) (node (node (node (lf 110512261243017) (lf 3326229) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 131956831289446) (lf 1400875) (lf 1400875)) (lf 292768064666468384) (lf 6308986912)) (node (node (lf 116560313385109) (lf 3178861) (lf 116560313385109) (lf 116560313385109)) (lf 97318524526761) (lf 44535120437257) (lf 136905372803273)) (node (node (lf 119859250970779) (lf 14228267092) (lf 119859250970779) (lf 119859250970779)) (lf 66524279136281) (lf 14966972619) (lf 69826438291535)) (node (node (lf 55528357437477) (lf 119858981978166) (lf 55528357437477) (lf 55528357437477)) (lf 11658630518499585654812) (lf 119311441764505) (lf 1040491))) (node (node (node (lf 1679517) (lf 3227941) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 1663175) (lf 59380406452260)) (node (node (lf 118208171548823) (lf 10200743941) (lf 118208171548823) (lf 118208171548823)) (lf 32989107363860) (lf 7969930299079227113608) (lf 130307900334251)) (node (node (lf 846764701413228692) (lf 17046839422) (lf 846764701413228692) (lf 846764701413228692)) (lf 106115288719513) (lf 114912858317001) (lf 140203773452495)) (node (node (lf 56627600613411) (lf 136351925076026) (lf 56627600613411) (lf 56627600613411)) (lf 12685058221) (lf 423388948615217178) (lf 17114783967))) (node (node (node (lf 113261375897744) (lf 3195197) (lf 113261375897744) (lf 113261375897744)) (lf 15906349229) (lf 15369576645) (lf 6912786470)) (node (node (lf 88520954929301) (lf 1187847) (lf 88520954929301) (lf 88520954929301)) (lf 828761849185206420) (lf 15772377291) (lf 13429734148749316948012)) (node (node (lf 14966579355) (lf 98967321215016) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433594008) (lf 6174711828) (lf 62129789599792)) (node (node (lf 100067236446375) (lf 126457259802696) (lf 100067236446375) (lf 100067236446375)) (lf 69823216672815) (lf 1826911) (lf 139654621692096)))) (node (node (node (node (lf 172037) (lf 3293453) (lf 172037) (lf 172037)) (node (lf 97318121808009) (lf 125358956118106) (lf 97318121808009) (lf 97318121808009)) (lf 140200551833759) (lf 140202699579599)) (node (node (lf 46731190542357) (lf 3293515) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 118211393167559) (lf 136905372803303)) (node (node (lf 32437539397651) (lf 11275477032) (lf 32437539397651) (lf 32437539397651)) (lf 9076653869361651826838) (lf 5436465223) (lf 62129856929895)) (node (node (lf 864779649745617040) (lf 119858847760436) (lf 864779649745617040) (lf 864779649745617040)) (lf 855787295844221082) (lf 122610110881943) (lf 16577781975))) (node (node (node (lf 237585) (lf 3277079) (lf 237585) (lf 237585)) (node (lf 10994736874783114616866) (lf 136355146301546) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12953575609) (lf 15504023779)) (node (node (lf 47830433718291) (lf 3285391) (lf 47830433718291) (lf 47830433718291)) (lf 132503030833321) (lf 43985364615176) (lf 9150666052579048063176)) (node (node (lf 4093911069) (lf 14630920282) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 16040845519) (lf 110621361574202983892762670)) (node (node (lf 88255274378863047984037892) (lf 131953610063926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557187741) (lf 136903762026697) (lf 876603))) (node (node (node (lf 385041) (lf 3211559) (lf 385041) (lf 385041)) (lf 7315234853) (lf 1859787) (lf 130307766132901)) (node (node (lf 117658348617879) (lf 12482723845) (lf 117658348617879) (lf 117658348617879)) (lf 103916265447603) (lf 8560262142083443753096) (lf 1071986469458690218)) (node (node (lf 4228128799) (lf 102264782405656) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 1080978823360118928) (lf 8855513644349823500462)) (node (node (lf 30239724199971) (lf 117660629778496) (lf 30239724199971) (lf 30239724199971)) (lf 35738356244535) (lf 122060489244826) (lf 17114587327))) (node (node (node (lf 401425) (lf 3244351) (lf 401425) (lf 401425)) (lf 3288719399) (lf 117111747322053) (lf 131407277777063)) (node (node (lf 101715094462601) (lf 12214255623) (lf 101715094462601) (lf 101715094462601)) (lf 34638307581975) (lf 5167996997) (lf 132507057873101)) (node (node (lf 8191210140627843104918) (lf 109962437656616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 119311307530389) (lf 16175145169)) (node (node (lf 26940786663461) (lf 139651399532616) (lf 26940786663461) (lf 26940786663461)) (lf 96114251527134608588390430) (lf 6376087583) (lf 3219847)))) (node (node (node (node (lf 188423) (lf 3244303) (lf 188423) (lf 188423)) (node (lf 128105521225897) (lf 136354072559706) (lf 128105521225897) (lf 128105521225897)) (lf 9371806279240076607646) (lf 1144036915530088606)) (node (node (lf 83418980732527781374738436) (lf 3260753) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695688745) (lf 15503843527) (lf 136904835915945)) (node (node (lf 10404369013426501156891) (lf 12215001142) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339772813353) (lf 6375989323) (lf 69826572574823)) (node (node (lf 23092294615075) (lf 131953475846196) (lf 23092294615075) (lf 23092294615075)) (lf 1548349) (lf 9076798002144061571270) (lf 2039929))) (node (node (node (lf 368669) (lf 3244315) (lf 368669) (lf 368669)) (node (lf 129205167038635) (lf 139654620758136) (lf 129205167038635) (lf 129205167038635)) (lf 12953559217) (lf 1892579)) (node (node (lf 30238650327059) (lf 3162491) (lf 30238650327059) (lf 30238650327059)) (lf 8855301943827363070096) (lf 119310502125705) (lf 9150666052579047833768)) (node (node (lf 6241624093) (lf 15436226662) (lf 6241624093) (lf 6241624093)) (lf 66524816023593) (lf 5436465225) (lf 140203907735783)) (node (node (lf 125906229502117) (lf 109963645616186) (lf 125906229502117) (lf 125906229502117)) (lf 12685107381) (lf 1117012018962530504) (lf 1933500))) (node (node (node (lf 647215) (lf 3195179) (lf 647215) (lf 647215)) (lf 11611234469) (lf 55530505183301) (lf 1062977070778040484)) (node (node (lf 13745439023113) (lf 14362001413) (lf 13745439023113) (lf 13745439023113)) (lf 103915996995733) (lf 1486246156383649867) (lf 1941613)) (node (node (lf 6375858207) (lf 117657945423896) (lf 6375858207) (lf 6375858207)) (lf 101716973658265) (lf 14698586323) (lf 62129856946257)) (node (node (lf 88858040197222780681601030) (lf 128655746220096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356211759) (lf 6241869909) (lf 2089201))) (node (node (node (lf 1450129) (lf 3350935) (lf 1450129) (lf 1450129)) (lf 4228243495) (lf 1026937276964864197) (lf 135805726941351)) (node (node (lf 119307817394325) (lf 14227767303) (lf 119307817394325) (lf 119307817394325)) (lf 279253966913847318) (lf 6241755205) (lf 130307900350637)) (node (node (lf 2214846489) (lf 125355600674856) (lf 2214846489) (lf 2214846489)) (lf 4228341803) (lf 972894631594852500) (lf 2023603)) (node (node (lf 252227970163589156) (lf 126458065109076) (lf 252227970163589156) (lf 252227970163589156)) (lf 106115691405471) (lf 8523604047) (lf 3285391)))) (node (node (node (node (lf 40134926082057) (lf 3178773) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 131956697071716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356162593) (lf 6376103969)) (node (node (lf 117110136316053) (lf 3342685) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446957) (lf 1646665) (lf 132506789388457)) (node (node (lf 120409073901723) (lf 12886089792) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558553) (lf 14027448523) (lf 69826572574767)) (node (node (lf 29140078338083) (lf 105565330604086) (lf 29140078338083) (lf 29140078338083)) (lf 33539064504365) (lf 9076798002144061472918) (lf 16712016089))) (node (node (node (lf 1286289) (lf 3244321) (lf 1286289) (lf 1286289)) (lf 128655344107691) (lf 1630405) (lf 7248584772)) (node (node (lf 84022336846697872777953286) (lf 3277179) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 102266796671155) (lf 128106595131529) (lf 7449960491)) (node (node (lf 12684861595) (lf 16107315312) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 62127843418185) (lf 131407411994831)) (node (node (lf 125356406571173) (lf 125356808634426) (lf 125356406571173) (lf 125356406571173)) (lf 106115557138589) (lf 1117012018828214424) (lf 8523604031))) (node (node (node (lf 1695889) (lf 3211569) (lf 1695889) (lf 1695889)) (lf 12685025453) (lf 11953940561512800755716) (lf 1892455)) (node (node (lf 252219172996694036) (lf 15704342533) (lf 252219172996694036) (lf 252219172996694036)) (lf 101716973625493) (lf 129207314784459) (lf 59930565189709)) (node (node (lf 12819112095) (lf 128653061865496) (lf 12819112095) (lf 12819112095)) (lf 136902151184553) (lf 1794259) (lf 62129789829200)) (node (node (lf 100617059377319) (lf 116561655005256) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956063) (lf 51133398294557) (lf 17114734785))) (node (node (node (lf 1812127763) (lf 3293509) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 56630687899719) (lf 8781695141208057757862)) (node (node (lf 6789122479188201341064) (lf 15435874311) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091735) (lf 14027432139) (lf 132507057823949)) (node (node (lf 4362346525) (lf 136350717116456) (lf 4362346525) (lf 4362346525)) (lf 103916399648939) (lf 118761551593620) (lf 135255098540210)) (node (node (lf 97318121824421) (lf 139652204838996) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117047) (lf 69825364418639) (lf 3178761))))) (node (node (node (node (node (lf 286739) (lf 3195149) (lf 286739) (lf 286739)) (node (lf 128105521160359) (lf 131955757547606) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866543) (lf 122610245099679)) (node (node (lf 46731190509587) (lf 3342663) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 13893181639) (lf 136904835916005)) (node (node (lf 7969822190145161560200) (lf 10200743953) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653869361651925158) (lf 15906480325) (lf 15906676909)) (node (node (lf 106113677893785) (lf 109963242962996) (lf 106113677893785) (lf 106113677893785)) (lf 105015911211163) (lf 5839044630) (lf 17114783975))) (node (node (node (lf 92369178460297) (lf 3162391) (lf 92369178460297) (lf 92369178460297)) (node (lf 58827831877675) (lf 136354877866086) (lf 58827831877675) (lf 58827831877675)) (lf 292768064398032928) (lf 51683221176352)) (node (node (lf 116560313417877) (lf 3309933) (lf 116560313417877) (lf 116560313417877)) (lf 106114751783081) (lf 43985364631620) (lf 136905372803241)) (node (node (lf 1286173) (lf 14362001425) (lf 1286173) (lf 1286173)) (lf 35737953542185) (lf 16040714443) (lf 69826438291503)) (node (node (lf 55528894308389) (lf 125356540198966) (lf 55528894308389) (lf 55528894308389)) (lf 11658617006051033448476) (lf 136903762043081) (lf 1040475))) (node (node (node (lf 1679533) (lf 3309861) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 1728711) (lf 130307766132963)) (node (node (lf 118209782161559) (lf 11274616837) (lf 118209782161559) (lf 118209782161559)) (lf 30789882642452) (lf 8560226109437932765320) (lf 130307900137643)) (node (node (lf 1302559) (lf 92369177608216) (lf 1302559) (lf 1302559)) (lf 136902151184567) (lf 132505178595529) (lf 140203773452463)) (node (node (lf 30239724216359) (lf 139650460008506) (lf 30239724216359) (lf 30239724216359)) (lf 12685058205) (lf 122610245066955) (lf 17114783935))) (node (node (node (lf 1187857) (lf 3277117) (lf 1187857) (lf 1187857)) (lf 8707709976289488486564) (lf 14295867589) (lf 131407277777123)) (node (node (lf 101715094462613) (lf 10200743943) (lf 101715094462613) (lf 101715094462613)) (lf 846776247694688404) (lf 1053962173398221003) (lf 13429720636300764741676)) (node (node (lf 12819095703) (lf 100066832859176) (lf 12819095703) (lf 12819095703)) (lf 9150418326558640242840) (lf 5704810516) (lf 62129655382064)) (node (node (lf 126455515512999) (lf 128656283091016) (lf 126455515512999) (lf 126455515512999)) (lf 69823216672799) (lf 6376087639) (lf 3162371)))) (node (node (node (node (lf 303109) (lf 3326221) (lf 303109) (lf 303109)) (node (lf 128104984289445) (lf 126458467762266) (lf 128104984289445) (lf 128104984289445)) (lf 7084410014100092207262) (lf 140202699579551)) (node (node (lf 46732801155093) (lf 3342667) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 127007486189767) (lf 132506789404873)) (node (node (lf 32437673615379) (lf 12080021521) (lf 32437673615379) (lf 32437673615379)) (lf 9076653868811560468630) (lf 6376005711) (lf 69826572574827)) (node (node (lf 2617548835) (lf 125356405981236) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 119311441649815) (lf 16577781943))) (node (node (node (lf 368657) (lf 3326231) (lf 368657) (lf 368657)) (node (lf 10994736881380318609451) (lf 139653681234026) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12953575601) (lf 15772459235)) (node (node (lf 30238650343447) (lf 3309935) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607913) (lf 128106595147973) (lf 9150666052579048063144)) (node (node (lf 6241394717) (lf 15301640209) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 8781650092566125297862) (lf 132507192090855)) (node (node (lf 99517413531813) (lf 136351656640566) (lf 99517413531813) (lf 99517413531813)) (lf 12953559227) (lf 119311307448473) (lf 745531))) (node (node (node (lf 647185) (lf 3227943) (lf 647185) (lf 647185)) (lf 7315365933) (lf 1017928978064261316) (lf 128108474179749)) (node (node (lf 117659959279767) (lf 12885426181) (lf 117659959279767) (lf 117659959279767)) (lf 101716973740197) (lf 1663051) (lf 1071986469458493610)) (node (node (lf 6375612447) (lf 105563317338136) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 1080978823360086160) (lf 9372026984762365821102)) (node (node (lf 56628003266595) (lf 119859653066816) (lf 56628003266595) (lf 56628003266595)) (lf 35738356244527) (lf 122060489179290) (lf 140203773386943))) (node (node (node (lf 663569) (lf 3277119) (lf 663569) (lf 663569)) (lf 4228259887) (lf 125907840344261) (lf 135805324288199)) (node (node (lf 119307280507017) (lf 12482723847) (lf 119307280507017) (lf 119307280507017)) (lf 34088619008038) (lf 5436448837) (lf 132507057873069)) (node (node (lf 1318945) (lf 116559507521576) (lf 1318945) (lf 1318945)) (lf 34638710399003) (lf 117112149942421) (lf 8892402629997261095088)) (node (node (lf 22542605918217) (lf 117661971955796) (lf 22542605918217) (lf 22542605918217)) (lf 96114251522628260181950494) (lf 6376054863) (lf 3227907)))) (node (node (node (node (lf 319495) (lf 3260687) (lf 319495) (lf 319495)) (node (lf 128104984289417) (lf 139652607492186) (lf 128104984289417) (lf 128104984289417)) (lf 1581121) (lf 1144036915530023070)) (node (node (lf 83418980840616371454885892) (lf 3342673) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 62126769446959) (lf 15503909063) (lf 128108608430249)) (node (node (lf 102815008792731) (lf 12482723857) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813337) (lf 6375989319) (lf 62129856897103)) (node (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (lf 35738222026805) (lf 8191327264458147414166) (lf 16712130793))) (node (node (node (lf 630813) (lf 3277083) (lf 630813) (lf 630813)) (lf 129205167055019) (lf 12953559201) (lf 1925347)) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (lf 12282405043) (lf 128106595147913) (lf 9150666052578913616040)) (node (node (lf 3394471143134332141588) (lf 15704342545) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 66524816023577) (lf 62127843434569) (lf 132507192058063)) (node (node (lf 98967590600869) (lf 116560715481146) (lf 98967590600869) (lf 98967590600869)) (lf 12685107373) (lf 977398781112287384) (lf 2089087))) (node (node (node (lf 9961593105864873607174) (lf 3244331) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992683) (lf 55531042054213) (lf 1044961022799544484)) (node (node (lf 18143619768329) (lf 14630469637) (lf 18143619768329) (lf 18143619768329)) (lf 99517816152213) (lf 13893214411) (lf 62129722712165)) (node (node (lf 3468267126628559306774) (lf 119856968712216) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 136901614280873) (lf 1745107) (lf 62129856946225)) (node (node (lf 88859811084653856798556166) (lf 131954281152576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356211743) (lf 6241869901) (lf 2089153))) (node (node (node (lf 1712273) (lf 3178821) (lf 1712273) (lf 1712273)) (lf 7449468967) (lf 1630279) (lf 131407143297191)) (node (node (lf 101715094446217) (lf 14362001415) (lf 101715094446217) (lf 101715094446217)) (lf 34088551759894) (lf 7315497029) (lf 15906726093)) (node (node (lf 4362346527) (lf 126455112319016) (lf 4362346527) (lf 4362346527)) (lf 279256166205571098) (lf 118761551708308) (lf 1859795)) (node (node (lf 252224121671548936) (lf 128657088397396) (lf 252224121671548936) (lf 252224121671548936)) (lf 140200686117051) (lf 8523603999) (lf 3318163)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3195157) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 136354743648356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738221944865) (lf 6376005665)) (node (node (lf 117110136348821) (lf 3211615) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446953) (lf 44535120453701) (lf 136904835899593)) (node (node (lf 102265185861787) (lf 13422362641) (lf 102265185861787) (lf 102265185861787)) (lf 66524816023607) (lf 14966989007) (lf 69826438324327)) (node (node (lf 55528357404707) (lf 109963377180726) (lf 55528357404707) (lf 55528357404707)) (lf 33539064504349) (lf 9076798001593970114710) (lf 16712016057))) (node (node (node (lf 1417361) (lf 3277089) (lf 1417361) (lf 1417361)) (lf 1417261) (lf 1663173) (lf 7248584740)) (node (node (lf 84023517438318590189256710) (lf 3309947) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482805) (lf 128107668971721) (lf 495455339819909162)) (node (node (lf 10805813397) (lf 16643981329) (lf 10805813397) (lf 10805813397)) (lf 101717107974297) (lf 7583965261) (lf 131407411994799)) (node (node (lf 1368103) (lf 126456320278586) (lf 1368103) (lf 1368103)) (lf 12953559221) (lf 1794139) (lf 69826438225983))) (node (node (node (lf 1433759) (lf 3244337) (lf 1433759) (lf 1433759)) (lf 15906250925) (lf 11953940565911115702276) (lf 61029808136231)) (node (node (lf 252215324504653832) (lf 16107044869) (lf 252215324504653832) (lf 252215324504653832)) (lf 103915996881045) (lf 14698537163) (lf 59930565189677)) (node (node (lf 14966595743) (lf 131951596797976) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 1744981) (lf 62129789829168)) (node (node (lf 127005338443943) (lf 117661166649416) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148527) (lf 6241820749) (lf 2040049))) (node (node (node (lf 14295127719955) (lf 3342661) (lf 14295127719955) (lf 14295127719955)) (lf 12819243183) (lf 56630687948871) (lf 9076843046387410583718)) (node (node (lf 7969714099905612644488) (lf 15704342535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642841255) (lf 13758980293) (lf 132507057823917)) (node (node (lf 4362346521) (lf 139649252048936) (lf 4362346521) (lf 4362346521)) (lf 103916399648923) (lf 1761367) (lf 17114800375)) (node (node (lf 92919941079177) (lf 119861129461846) (lf 92919941079177) (lf 92919941079177)) (lf 140200686117039) (lf 69825364418591) (lf 3211529))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3244301) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 128104447402121) (lf 136353804124246) (lf 128104447402121) (lf 128104447402121)) (lf 140200551866527) (lf 140202699612367)) (node (node (lf 46732801122323) (lf 3162443) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 14430052551) (lf 128108608659657)) (node (node (lf 1269787) (lf 10201735192) (lf 1269787) (lf 1269787)) (lf 9076653869361651925142) (lf 1062963875027697860) (lf 8855504637150434525356)) (node (node (lf 725166411895472272) (lf 116560312827956) (lf 725166411895472272) (lf 725166411895472272)) (lf 102816351084699) (lf 51682885550102) (lf 17114783959))) (node (node (node (lf 109961364504713) (lf 3211543) (lf 109961364504713) (lf 109961364504713)) (node (lf 32438747488291) (lf 139653412798566) (lf 32438747488291) (lf 32438747488291)) (lf 292766964886405152) (lf 6308888608)) (node (node (lf 1237015) (lf 3342701) (lf 1237015) (lf 1237015)) (lf 132503030849705) (lf 40136872591368) (lf 132506789159081)) (node (node (lf 1946378261) (lf 14362484822) (lf 1946378261) (lf 1946378261)) (lf 35737953542169) (lf 14966972615) (lf 110620845065368920025317422)) (node (node (lf 55528894341157) (lf 126456051843126) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187765) (lf 119311441666201) (lf 1040443))) (node (node (node (lf 112161730035856) (lf 3326245) (lf 112161730035856) (lf 112161730035856)) (lf 7315267629) (lf 1859783) (lf 125909316706469)) (node (node (lf 118209782210711) (lf 12080021509) (lf 118209782210711) (lf 118209782210711)) (lf 32988905898004) (lf 8560262138234951729288) (lf 131407411765419)) (node (node (lf 2214846491) (lf 98966247473176) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 132505178579145) (lf 9372026984762366017742)) (node (node (lf 56628003282983) (lf 109964048269376) (lf 56628003282983) (lf 56628003282983)) (lf 7084401006900703232156) (lf 122610245001371) (lf 17114718431))) (node (node (node (lf 139273) (lf 3309885) (lf 139273) (lf 139273)) (lf 1433647) (lf 15369609413) (lf 135805726957799)) (node (node (lf 119307280507029) (lf 11274616839) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163456660) (lf 1679437) (lf 132507057873125)) (node (node (lf 14966579351) (lf 102265856147496) (lf 14966579351) (lf 14966579351)) (lf 9150449853405433495704) (lf 50583239688212) (lf 16175194345)) (node (node (lf 126456052433063) (lf 131954818023496) (lf 126456052433063) (lf 126456052433063)) (lf 96111964126363120197550110) (lf 6376087631) (lf 3187075)))) (node (node (node (node (lf 565253) (lf 3162383) (lf 565253) (lf 565253)) (node (lf 128105521160357) (lf 128657491050586) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588751483038) (lf 1144036915530088654)) (node (node (lf 46732801187861) (lf 3178833) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 127008023060679) (lf 132506789404841)) (node (node (lf 10404224882845128286226) (lf 12080783412) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 7449747535) (lf 62129856929871)) (node (node (lf 2885984291) (lf 126455917625396) (lf 2885984291) (lf 2885984291)) (lf 846779546229620890) (lf 122609976631447) (lf 16577650871))) (node (node (node (lf 630801) (lf 3162395) (lf 630801) (lf 630801)) (node (lf 102816082665643) (lf 136355548954736) (lf 102816082665643) (lf 102816082665643)) (lf 12953575585) (lf 1876195)) (node (node (lf 47830836387863) (lf 3342703) (lf 47830836387863) (lf 47830836387863)) (lf 8855234388183685070992) (lf 128107132035271) (lf 8855486620552901755048)) (node (node (lf 4093878293) (lf 15302008932) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 1712209) (lf 132507192090831)) (node (node (lf 125905692598437) (lf 139650191573046) (lf 125905692598437) (lf 125905692598437)) (lf 103916399665325) (lf 136903762026649) (lf 1702429935492874298))) (node (node (node (lf 385055) (lf 3309863) (lf 385055) (lf 385055)) (lf 3984766962290204688420) (lf 1613893) (lf 130307497435301)) (node (node (lf 1253401) (lf 13422362629) (lf 1253401) (lf 1253401)) (lf 101716973740181) (lf 58829979623499) (lf 1062978719843958954)) (node (node (lf 4228112407) (lf 109961363914776) (lf 4228112407) (lf 4228112407)) (lf 106115288703129) (lf 1080978823225868432) (lf 9372026984762097385646)) (node (node (lf 56628540137507) (lf 125357211287616) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244511) (lf 120410617757850) (lf 1148553160883421374))) (node (node (node (lf 1187977) (lf 3309887) (lf 1187977) (lf 1187977)) (lf 7449485359) (lf 125908377215173) (lf 135805324288167)) (node (node (lf 119309428007063) (lf 12885426183) (lf 119309428007063) (lf 119309428007063)) (lf 34088619008022) (lf 6241787981) (lf 15906726117)) (node (node (lf 2214846493) (lf 117659019165736) (lf 2214846493) (lf 2214846493)) (lf 4228358203) (lf 119311307415701) (lf 2023651)) (node (node (lf 26940786663433) (lf 119860995244116) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405495) (lf 8523604055) (lf 3252619)))) (node (node (node (node (lf 581639) (lf 3293455) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 126459138850916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356260913) (lf 1144036915261587614)) (node (node (lf 99516339658901) (lf 3195229) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 127008023109831) (lf 136905372803301)) (node (node (lf 120407194837147) (lf 12483436602) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136309) (lf 7449731143) (lf 62129856897071)) (node (node (lf 29139809902627) (lf 139650057355316) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026797) (lf 9076798002144061571222) (lf 16712130777))) (node (node (node (lf 630829) (lf 3326235) (lf 630829) (lf 630829)) (lf 102266259734699) (lf 12953460897) (lf 1876069)) (node (node (lf 47832446984211) (lf 3195259) (lf 47832446984211) (lf 47832446984211)) (lf 12550840499) (lf 128107132035269) (lf 1925227)) (node (node (lf 10805813403) (lf 15704662122) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 7583965263) (lf 132507192058031)) (node (node (lf 125355869667493) (lf 117660227125306) (lf 125355869667493) (lf 125355869667493)) (lf 12685107357) (lf 1117012018962530456) (lf 8523735135))) (node (node (node (lf 1302673) (lf 3309867) (lf 1302673) (lf 1302673)) (lf 15906218155) (lf 55531042086981) (lf 1062975421309026468)) (node (node (lf 18143619751945) (lf 15301640197) (lf 18143619751945) (lf 18143619751945)) (lf 103916265447589) (lf 14698520779) (lf 62129722712141)) (node (node (lf 10805829787) (lf 125354526933016) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 14698602707) (lf 62129856716849)) (node (node (lf 88859811120685952419553286) (lf 136352327729216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 69823350956087) (lf 6241869853) (lf 17114800369))) (node (node (node (lf 1543675923) (lf 3195205) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 47834058006599) (lf 9076870068535266394310)) (node (node (lf 119307280490633) (lf 14630469639) (lf 119307280490633) (lf 119307280490633)) (lf 101717107957927) (lf 7315628109) (lf 15906726061)) (node (node (lf 35736342732825) (lf 128654135607336) (lf 35736342732825) (lf 35736342732825)) (lf 105016045559987) (lf 972894631594852500) (lf 1859763)) (node (node (lf 252227970163589128) (lf 131955623329876) (lf 252227970163589128) (lf 252227970163589128)) (lf 106115691372719) (lf 52232909938767) (lf 3326211)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3227925) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123400) (lf 139653278580836) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 292768064666533936) (lf 6241787937)) (node (node (lf 98966516727957) (lf 3277151) (lf 98966516727957) (lf 98966516727957)) (lf 91880723694654925561987088) (lf 40136939708425) (lf 136904835899561)) (node (node (lf 119857371906203) (lf 13422960712) (lf 119857371906203) (lf 119857371906203)) (lf 31339772715033) (lf 16040730831) (lf 61030076833871)) (node (node (lf 55528894275619) (lf 116560447045686) (lf 55528894275619) (lf 55528894275619)) (lf 35738221977645) (lf 119311441764553) (lf 16711884985))) (node (node (node (lf 1679505) (lf 3178789) (lf 1679505) (lf 1679505)) (lf 3288703019) (lf 1728709) (lf 6778552356)) (node (node (lf 84023517546408279781031942) (lf 3342715) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33538661720085) (lf 128107668906121) (lf 131407546245323)) (node (node (lf 12684894365) (lf 16644186232) (lf 12684894365) (lf 12684894365)) (lf 136901614297269) (lf 7583965257) (lf 140203773485263)) (node (node (lf 25841275035683) (lf 128655343566906) (lf 25841275035683) (lf 25841275035683)) (lf 12953559213) (lf 6376104027) (lf 69826371108926))) (node (node (node (lf 1695903) (lf 3309873) (lf 1695903) (lf 1695903)) (lf 12684992677) (lf 13758963909) (lf 7382818886)) (node (node (lf 252219172996694024) (lf 16643981317) (lf 252219172996694024) (lf 252219172996694024)) (lf 846777897163571364) (lf 15772278987) (lf 62129722662989)) (node (node (lf 10671579287) (lf 136349643374616) (lf 10671579287) (lf 10671579287)) (lf 7084382990303170461848) (lf 51132995510293) (lf 508967238280806448)) (node (node (lf 127005875314855) (lf 119860189937736) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148511) (lf 6241820701) (lf 2040001))) (node (node (node (lf 1220629) (lf 3162439) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 12027664488512367419398) (lf 9076870068535266164902)) (node (node (lf 7969822190145161576596) (lf 16107044871) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100617327796375) (lf 15906480331) (lf 16175177933)) (node (node (lf 87045020344130017658339344) (lf 100067638165556) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103916399583387) (lf 52232641372183) (lf 16712130791)) (node (node (lf 128104447402149) (lf 125358687682646) (lf 128104447402149) (lf 128104447402149)) (lf 105015911309487) (lf 105785658223678075989245982) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p2158521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e8e194839505812e860ca8b9f8da618f25cec7a3126d2e6e49d8b998fa62e1a5cbc7d312752e5636a8b7a972717bc2c04b918ba615825c7c6950ced2e3640180389717069455c4b898faa250a5c3c7a312852e1610d890a970701cc038830f062e2e0621c83ef12252dfe10f81df12252df6046856296f7115431d4a6f8fce29ba5bcc47b0b012dde04682c295fb155c57e4887916a221a5bac5530b952dce1a08b7183be087a574c3c115d12dbe28185010ca12db61a0830496d712545b4c6770cfa1cdc0f14b678c5619525b2c32b16c7006c0704b5f941216844fd4b598aae17225abc3bd05c12d56246867695e3168c5784b538d1a19e2595c4630ca92c3e1548220960317943114aeb837a0bb2566caeb061e237c32088c311821f7c4668acd0ee61e0c3be88c911c20c443d387a3118e232c46d83b305c2025c5a64acd91be1f7c4668aeb001e002456688c7064a231458086a90d4a233c57288dc9603237c575830f16c52b3646f87df119a2bac18786411186029c4608b650f362d5c56688d316b2232457f8abb16562d52566c00f00162c3c5664aeb91be1f7c4668aeb0f061e043bf877d1192234c46c88e107ae17bc3ee88dd0e261efa575c00d00162bac46f8b5f0f3a1e6c32088c3014e2304007800b16021594468809b02022d4c0144b0f91be190458788c296bf2d7c5b2c8df16c71904461800f00161e842d78acc96c318c433b4b5f91be1904461800d00160d5c5754b5d8502079a5adc5a90f412d6618c8b5311892d5e34e8adc96ab00a40818101027a056c0c447618da61d825a9c69f15b92c0658b86911602231446c81bd03922aec4644b13853a07e2587c5a9013615442ba4ae382da040a320c0a711822b8c46f8b0f01622324320832f066a231c4668b2f11c22c4c3d387a50f46232c46a88db076604645a6ca5f0f65190658780b11192029c32088e10f12002c0048b4d167a2332320c00d00161e9c3d188cb11b62bac007800d07661ecc36986ef0c82235a5a8c05507ce2d3e40a88ab10d92d361fd8aef167f2b4c46348639172218a588c62d0ef52c3e57188df014e234c587830f06460cd446488cd0f1e2c145884b0f91a62cfc4668b0f0f0e238456d87a70f46235c46588db0dde2d2e1d687b2961f234c59f88cd001e003400582c50aca231c4688551161e1e9c3d188cb11b60adc5404b49801e00245724819856e0e9c16f47f980aa1fe440c4ae395c602c4464800d00161f7c4668b49118e0c9c1624b498f060ad43e888e10f4a1e8c46a88db168f156c5404b45884a1d5c3134b438a7e189a5a0c7770d952b8e4698b4115c623243c087df119a0c9c46387d1056a23843d185591502236a5a0c7df119a2cfe0058009167b05f40704b3b8a7e2ce62f18626966f0cfc3d046fb8df6011a59ac28507112b8e18d8ae2966717cc3df4b3188de194258dc6ff16352cbe3c483fb15dd2cb6389865e965706f40ef86a911b2233c594c47b0cc52c9e57988d0964b1c4c3304b0587de2c12591c1df0cf12c8615c840307152c7e2478676963b0a1c0314b01801a00243548b0096371c040234b1988d615c2417c8b5105d2c5e3548ae0962b182c0314831917220c2589cb1307f60fbc47087a711952c4e5868b1191961e9c587c7d511c12c3615c83ad07152c2e26a844c9613138c2e74b0787660e2a582c2b9060d2c0e16e8656960307d44624aff8f060ad419f830695fb180427085d095f711942b84af98e0a011a57bc4950b392bd614381e495e7003c005856495e315442cc4aef856a0ce41834aed8c0a1672575c2c5118d2ba61df804695cf0ad419d830895cb14fc2554ae38fbe2332570c3550f412b7e1a681b104312b7646b8adb801e003431f4ad98c06167256bc4790cbd2b56458884c95a7003400582c495a3123c55f4acf88de132a566c56511a12b2e23e85810a32197a564c48f0cf92b1e40988839162220a562c5f7158711f42c04ac188ea197a55fc5510b3e166255ec6870cf92aee15a8783067e0c2255cc4550c7d2ade32a86530a0a1bf40234ab18a522ac255ac7450a52018a559c77f0ef52ac61458062955f046408d84d709ba011c1178062955b13fc12b8046955707243304aa98ab61722553c77906fa172a552c55b0b952a8e26b85c8954308bc1c64a9f889e158254ec0b9016e294a54dc70b0eb52a6603f8562952f065432b4a958f0e101c30687ce952701fc1624a91871605a42e54a8f81620bba546c4550ac12a2e0e482ec951318d43644a878c12181c0314a858f0a18c43bd4a838fd2001a540c6350ef529fe32b86510d3e06d2533c007034e299a53ec3b714bd29ee36586d104c613fc0234a79902229de01c8a758fd62012539c70b0cc129c63f3808714df1f940034a6d8c6a138c3674a6b810e023c534c00714cf00e43f28a65916a200a531c4750b01298623d865e94bf1bdc37a804694bb0adc1d3838a94b71ddc3b98a4694b3123c2c94a57890a295626e844c94a7073c0e88a51800e01543f488b91021293e4088054949b110421e86c894970d1c0814a49818a1662523c1df0cf9291604d8576948706c432a4a3b947628e251ec329133528ee51d8a3d036229064cd8a3f8666259251eca3b06420c740d8896894770c3c16f8a39946e266c194897e946f0c5c18e8982946b04e408e8057008d) (q (ReplayFast.packedGroup 6 0x200c18781a5121e01fc5e280b112260ce448d835116791fce229863a86a3042448581a5121e200c04a8351127e01fc5e280b112260ce448d81a30c6e03545e78937118201945eb86230c4e04cc277803910121fcc43287ab07492f5e01f803d0bde250c3d987d30e0d2f1618780dd01b607b40be891b06720bc448948038fce0d4449f80950afa042448581a5121e06545e28907066e200c16f82e7056a01fc48980b117ab0bc40f680dc979702c45ec4bc580e201bc02b809b05c603ec15a80cc8fcf0d4404a81091216069448787e7126d2f0e05082e4900724dc084890b0feb06943fa890e8fcf15f40ca85b7178a2f0c07c8bca812b042448581a5121e24dc493809517b61b4c3fa87b2812b0654084890b034a068c0cc8351124e2f5c04a803b014224dc1a8893f0212242c0ca81a5034606644938bd7012a248c5e98907061e243c31b88e3118201945f38393077a2f541d9891b06ce020c045891702fa0ba401c8421084e200c1e781f10fce037c41280be97cf00fc01e82e5056a1ecc1b387e10e0d2f7e064859c812b241c493890b121e15742cf891f012a0d9c2cf891f0036154449b83bd17ce15bc5ef87e50fc224ea5efc45317bd2f9e49b8be5978a0b925f1c44f0af11fbe36987b2812b006c187890f11c6230403282e906720ad448d817d01c2037c03f807705ca0e4c2108427029e0a4405f882510521f9c3f7881b1026025402a81310a6618a25f0c1c90cc52f7e18788e3118201942bc807f01c22f7c0bc8a6897bf0c3c07080dd02fa02a448d833912252f6e2d385a3123e2dec4914bd78212242c1a8893f034a243c0ca8bd7120e169c2d1891f124611545ed8bdd80fe15925edc07100de03ec17380a7018a0ef41d989131236245c1908bd987960bba5ebc10912160d4449f81a5121e065419b8bd707260ef41d98bd51236245c03f817d05c60ad448983cb08412f5e49b8bc505bd2f561c983bd179e246a5e9c6db17a3115c31d4bcf866e05f421381f101c12f3601d80a105cd0d461a889370c761b5459c43518212242c0d2890f032a24dc01d8351123e16ac2d880a1178a2f2e3fa82e496731f7449d43518212242c22a89230b5e241c00d8b39124e06944878195126e2f141a88bc385be1fd61d98bc286a30d443fa817d12352f1615b8bc38f56245a5ccc39305bd1fd6187833f122602c406f4109832a01cc03787f51266042449f86930f3e088259cc5a50b42247c22a89228213042449b8b9b0fcb1b5431d41098fea24cc0ca89370c6e238c460807300de019401f803d089e18e45cc893b0e0e042448981df0436085c34a830f06820cec1a3891f1236243c4838b7b08a6067c0d389231672249c5e181770072200c3f387e5000e02042c2849f01b905de0bb808901b52f0e47188c100ca02ac00387e50fce200c01c808917830e841614b39807615443f5c09f0af1042631c844f126607a447188c102121e2c3f58bc1061e2f0c48f8b7b0a7e248c3b2875b0b462ce43888907031a075405487e9800e212c45c87e8978701d40378695091e131259cc2430c72238c460806516f6114c29f89230eb6168c387870d0e22241c4a182ed015a0f2402a880f0fce200c01c817916712f06053878b0c72065447188c100e601bc0328217044219c434a85590b3a247c2f184530a7e189c31087650eb60524096824304de1c3c53c47eb8c7224cc0ca807300de1fac5e182210d2a247c5bd89230b462efc48347eb8c7224cc0f4819511c62304039806f00ca06f40c6821b042e1a54187891f16f6114c29f89230eca1d6c2d1824304de241c0ea88490fce200c41f8039035202240bc80da821318e43c9893303d2065447188c100e601bc0328927178206f40c6821b042e1a5448f85b908a614fc1ac87650eb6246c121826f0e1e0754424884b109a1f9c3f587ef10061fa44098039000e01540bd80b7021217c41ea81549783249c3c9819500e601c40378bc1014e02c44838bc5061e0c5c11080fb121e1a5404d85b2978b249c0ca8639178202c448380b70172029c3c988e31182019417683c9178a0d4c1ac890f1236067c0d383d707a6250c3c28bc71796106c59c875b0a6e2942541c7eb15052ce6384875716721f3a5e5c75d0eca109c38784ed179305ec53cca7900a92f1e1c987b2978b0f24039807100de088407d869500fe247c2d9853f01361d9448782c30726105c21c891a9783249c2c185e30bde250c5e08bc3861e0bc25e0c78500e601bc10b82210cd61f3c1e482f4977f0c8c1784a65807229944244ba78492090c213480581620bc23fac937173224ec36a870b03d2065447188c100e601bc032863b0cc2197c3ad875d037a0634276849d0a16090c10b8805061e243c0d48353067620fc4208845120e244c3f387eb0fea2e9c3f287fd10f6001c0108459010603725dec53f0eb52046039806f00b21aa410d82210692079a402c1e911c62304039806f00ca198432f875b0eba06f4276849d0a16085c18788110fd61fa44028877000e00e422c8085058604cc2b1481184d6238c03288111096216c440805503a60a7c23f8bbb87aa2ee605c82ee97332e6449b4bb782ea0f542124bb58fa6250a5d9c35504412ec604482c2975f241c5d6c08d0ac92eae0be862697530e542104ba791c6230403280a9015a294a5d2c1bd0cc1) (ReplayFast.packedGroup 6 0x1d8c36986d50a5e27d4261843d0ab216642ca876f02c61b2429580629abf1dcc6af4d638ee216526b0c38b1a6610e26afc7791aaf121c2cc4d4b93e2350c4f685a70046040c21b8d570d4e087c11081bd032a352a6aec2b70711352e33184751a95355e2d38023020610dc084899f082a248446889f70faa27ec389849b03d234e436f86e1164a2cb40de81d108ea085c0ca863f089e116426188790a5e22c43b1885d053d354635487a09a8727b46a186a10faa27ec084899f1a8e261c0538d5712a20c5417881bd1aa235744fb82ad043e10e400c816d01bd35763898d4d08720324147815f0eba0e2c3698d5b8eee354a6acc781185d355e6a389870d42169c0118d5513f20c5c17881bd043e087421b8195152604126aac7810f41354e23186509aa30e4c2198d509a8f06c440c4d438faa27b46a38d429aa30b046a7c195043135360ac80c89a8727ec08487a513de155c06486051a85351e4f889ed0b4e008c6a389f7055a1a9c1108195090e352e2638d49889e18fa6a3c02313e21f544fd83ad0fde35163898d389a871e8c3d289f51a8327bc69fc4e30b9134f624385929a7318f43ae8661032a34e269dc6030f9d34e61478d37837a085a69ac5570ef534ce0ab8137030d34c63898d1c9a5f2e941814109821234763f089f6821304243c489fb0f1a27cc38983410f1e27b42f78d1c9a571d740ca828f042d349630087a513dd04261a082b9060a077c4f98d2513da248c0ed8b05018e018c0de810913f634ac3304d2d89be1132695c34105720c142ac81df13e61c7454089f48213182c0844d259a4a27ec1a082b9060a077c4f981bd160a029c694cd27021304243e74d278bc6160a692c341160a348e0538d218bde160a68fc46d0ca134763308583037a029c1814d1b874e10e268cc055101e1fea68bc6d30ec91bf636986ca8df71bf437d4d15853e015440788589a271f544e44d1188fe343e42c887f916a21fa686c1df06090c2e02180410e0d0c0e185877306052c8e3c68b229a1711ec2c34d0982fa036a683c2b9071234161c78401023d340e2008ab09a030a1411c4cff8bda189c67ec50b0b0133ee2188429060933e60218045078d33de0b4840e99eb0b8c16f8141014133ce1fc80c1060d33c61e582ec99df100c6674ced8aa216842ba4ceb82ca1672674c77d0f0e281a407c8b5101d339e50985ab13bd33960d08ce3873e0b02670c05501762054455882a99bf0ad43c48b4699bb113c636858099b71f444a14cd9819a040a66bc455094933563698cd3853a1d92636c07500de11d423d8c6c99a3118c2654ccf85720c32666c463123d325e2d58c969997156c3bd4cc98f4e250a663c29d084931c62cf8c70998b0f246324c79863a31e2661c31d05dd330611b86ca997f029c2ce4cbd920e03144894cbb87c20f2c65ccc1b128532de02b803b023932d602b803b05720472659c91719631eac49b4caf8c5632aa656c78b092a2f7a655c2b50ef532a615c877a994f1c243ad4ca58f1612542c94ca386b210e2650c3c90849327e385893698e31e2c6384c9d834a0b1264dc07500de11842654c9985761dea612c7091849313e07e89069843313c610891298730d3461c4c978d3a2b3e03a806f159d325623d8c938a7e12923cac7950ef532461878105120d323e2f28c2a991b1e1c2c94c8b8f0e32262a88592990f18ac0d886890ca931a66348936990b1a243284c8385de2a741764c819026015263fc0b118fb11ec2c24c7b80fe029c07d4c798fc2246a63bc53f18eb05f43144b7f866e2dfc4854c07924e17946034c7380ae026c0644c718aa22962637c635126d31b6261891e98d7113c31d4c69812a319e36a863c98cb029c1774c638f0e165a630c4e30d91317e0ca863c8fb31f6449f4bd797ae0bba62ecbff060d316e0e482f098b3015c07280c898af1d3c3644c55856e0e2a629c3c918a30e4c21c4c4f80e201bc18783170646243c48385a3189b026c0824c4b80e201bc062834b0205312619a8c1a988f1c2c32f4c4587920bb261fc07f187d310e0628af098830d8404d8366987f113c2bb4c3d834a18f261dc44f098530e60d88220986f1e9c48b4c3580b200f431a86d10ef60ae411b4c338da618ea563cac700a930c603a806f091e1a442d284c8985f16943d04c2d811a0b12615c53f0c4130a6038806f184f03141a18102984301c4037830f065e3082612c7130e1a24cc49b8c238c621b22610c907183f03140814c1d807603140504c1b8faa246a60cc1cf0cc1305e01e81b4982b111c22084c4982701c4037830f066a30460818906981f05f43114c0d834a18fa605c29d03ed302623a84c2980f2ffc4934c05872a245a601c0570076047a600c0b10b052ffe053858297fb00ec0524bfb853a1d725fcc07300de0d245b84bf788ea13125fac37d02392fce49b8bf18fa22e1a5f7c91f17db11542b24beb82e6189a5bfc07300de0c3c1918b7e97372e6c5f4c0950c792f9e3e8893e97cb2e1c49b4bdb82fa2d0a5cdc9370daa2e6a56cc78715b12f5e0588906979f11545724bc58a7e1d92401c07300de077c10b47f58e3a1982084c7090cc1025649b810912161fd404a47e7972e250a1a8c2ed03d6107a04ac10912161f9c0d2890f032a24dc04a890701362f9204ac109121606944878195126e2f9404a81091216))) (q (q (ReplayFast.packedGroup 6 0x2f7c3ef8d8f085e10ac384870d1b1a27d431886809b1f11d424b8b9313d9363608483f513f60fbc4cf892307e20fcc03182071b1a27b42d985ef19b230044a84d8d8ab21c346c5c9f50f4a27bc30084e10b9136262468695162a1efc3d185ef13ea27b4318873b163d361e37787b297bf1f844f9810907de267c1fa89fb12460fc41f980630a120f2420a81e9124223cc4fb8bdf13b61c4c29f87630eb62c943df824703a217d468a4bdf93e604241fa89fb13ee1c4c1f7892307e20fcc03183c90f7e361c3d285e30bde27bc4f685570b4e122c5ef4d878f7e1e942f185ef13de27b424585570b25361601181049b0706f46c0c4750cf92c7e3c58b1e9aff1b142e74d7d8f161dea6bdc163071535ce37586ed008d350e369875c9a6308cc1c4480f901e015268ec2570471344629786268213042468e484d8cba0bb2409c45d095510de13b827505d90426084899f1a620d644a88d43086e359c4f644379a8610dc4ed8d3106b22544084899f069a261c218853f1ae614fc187892111e61c2438d87130e321c344f989f50f1615643188d1102e6015440988b1109a35ec33c8677037a11d417880d5095135ee4f9830f03d223cc10286890d0227c423a84a901aa035c17882c5033e07526a6c131058534c63ea89fb086e276c69889ed0a7e17bc1d68d4c9a631f544fd8d31086e276c1d6853f1ae61c24389870d13e627d43c586311af3125433b4d31886e276c3ea89fb075a14fc6988d738fde1d6a698c43713b614fc1d68d3113da17bc6a6c62702da10e41478d418fde1d92698c71313e61c344fa86310e1210dc4ed853f0f161564688816d08720804692c4950d01344631385e30bd23502405c0391142202a5b0c28f04412d0617580da955f06f443dc0a705e11656450887a886f10dc4f886a10faa27ec4f88d4b0c5a1bbc6a94437886e04244cf835912a235342ca84370212267c1a68987093607a44f6878b0f0e27cc5a08d1d13f627b420a892111e62abc6884b418b2a1e1c4fd878b1a6227ca2cac4370212267c1ac89511a9a165253ac29f007229d442d45958b2a347259acb41071121e645888788b2b27b46b98437061e04244cf834d130e10c41ac849b082a07a449088f30faa27ec5b087a513de155c5578b351a4a34444f9848f0b2a16740de867d0192112c0af85d09a232c940e88d10966b27b45b0849b03d2248447982671a2227cc24781dd0cfa19fc3bb8b349a2334445964aaf8f4a27bc2ab89230da61b544fa8a6d046a34942e48aaf0b952d8638487130e1a27cc4fa848f16c135de136826b05d935ce21b830f0212267c1ac89511ae602c417787d513f61eec2c14d738d4e27dc34a89f3086e04244cf834d130e10c424d841503d224844798d7313f62c94596871303a21fbc6884d75846a0e22688c63d0eba1d6c0d3829f0a6e34426b9c4151a2535961c983889abf0e4c617c07f058521de45c8876969b1b544fa44bf8272029221bcb4d086e04244cf84bf185e357c6b28d71804603ea6afcd5f0ee62d34219838907160aa41528109097e1f7c2be87710ede248c09c80470472117c26c844d09121f543c84d6182da10e25a6cd5f169a1dcc49183ad1ac12d363ea89fb12461e8c4fa83ad087206145a64d6f891219f26b4c239071135964a88d4d816235326afc4bf1abe35a415689f7054a248c3ea89fb0f4627d46b281bd164a27cc31884890cee1cec3d2806313de156c08d8b089adb1c2423a86769acb1f544fd85ef0f4627d46b289f30c62298c33e4d6b804616c40814d699abe0ab44fb84bf0d2a35944f94d67816234826b2c1091aca267a6afc3ad1ace04244cf84bf087205b43ef89f91abe087c3ea89fb1a3a06f459289f303ba35a44a880b1177d35a6491818300c612343d189f50c621cec33b4d678212267c25f86a713ee1a544f98d659242234447987d513f62cb4592847d153a34826afc01900462544058832301bd35366908d42985f30bc6a1c7d513f530be0538d21097d165649182f1014e165258ac7090e1a350a25fc9ed097e27cc24785590f16248c58a82a5185e16562ce85951a4a27ea6a1cb6113e916563e38594985f2c5421982a513da12fc4f9878b0d2a123c084899f014e30bc4fc8d4312a20c8c064815f07161ddc33e81bd05e1350e49185a70046030c26480630a3a15642c94b1593da12fc4f98695091e248c3ea89fb162a350c3c58923075a35843bb87790cfa16740ee8d249a87248c4f684bf13e62c5408483ad1a9a10e2617c78b0d2a30ba58ac78b0d2a123c2d38023043e13240ee85590b32164c061851d00c512fe4f68d43097e2c5414782ad086627dc6af89fb0e2634e26afc2a512461e1c2ac85950f8e121c2ce45958f0e165258ac6a11a8e261c084899f1ab227e418b8b150faa27ec49183ad1ac210e43bb87791a66118c243844d071a19443628d4b8f4627d25a7c7150e2e01545a783e8962b169c0118101020601fc21b82c5032a088225fcd4b1a8627b425f87d513f634743898b25037a2c5414784331a731fbc3ae4b1593e2248c10c81950c7a1b544fa83ad1ac210e415b8d33037608cc1c64595952a2c543e744bf93e21a9c4fb87d513f61c4c59684750b2a12fc69c83ad0fdd34964918d250f4a018c30289ee8b2b1a9c4fb89f112460eb46af8d6107160a3c15282150eba) (ReplayFast.packedGroup 6 0x5f44a34ea1901e293c72e85630ac2115c5c6808515053a7e22a84a69d3b293c72e856301062a0a74dc15105dd3a6672e8b7c9d2f18b43294e9583863a4e00f81f49d230e545ef4e8f93b20f2c4d74e8d8f1a03147454e898f1e155c744859d0c02018a745c5a7091e1662744c49700c53a1e033806b03f13a16137827503e53a0e4078a4f171a397422b85689d0332045278e5d0fda39fe04385629c030bbc21b8e010179392e3c78e4a9cfb021c2b24c4b9226241c62589269cf711543214e798e26274273bca1b0e1a286273ac75d0eb60a4c6f04e73872a39c60ba84209cdf0e74736c08f058539ae45687510e4d39a600d84aa9ccf1b7c29e875a9ccb06943214e638072226c2f04e618126207c6404df98bb237e272fc72d0ced39762ef85dd14ed396e196839a9cb316642cb84950922185402e81e49c7b177471e4e578dc600e44534a498f1e292272ac53f0e1a1d6a729c93111f629e2728c1a5187d393e45d8cad12c20d2c4d74c3f8c7e30fc1624e4d8aa2168c725c0c50b2d370e2be84831b8539260bf86289c8f071c0e18a509c8b0e541614e43901e21d26e1c9eb0a7e15442528dc3089e39062d185709c7f175471ec5390c4138ee0ca86529c73113c71bc6550ca209840da4e35853a107a719c0c5060d0e6e1cd81a1058107660fc81f7031a0762718c87f10e938be14e88ba9c5b28a429f89e49c57116c048882310f938a6227819516cd389e18c82ec9c4b0a74192841e9c4730044d54e218c561a143bf86769c3f11bc4f54e1d8ca6195436986f908de28c470dc9eb1c330a745e24e178c56194270ac2930ec5384e3bb83069c23024c3f888209c1f029c1834e0d903e201a705c53f0951382603680690c4d24ae49580629c0f116c003887c9c0b1e9c701c7ad142938064148c809bff05fc6fec7f7107937ee2ee8df988ae15826fbc98b0bca26226fac5d30ac537ce6f983330652258a6f9c969065a260a6f8cdf106420cb44bf4df192c60c5c4b24d9d872a36726f7c7a70f4a26e26f5cdeb1bdb17a42f789fc9bd728242f28a149bd308c43664de788761662306c60b0c1a018a6f2c51d0a4e13226f1c4470b31378629e853714f1377e04e83bb05c1377605885869bb7376c4b283371291376e19183211289376621e85ce9baf058c08f46fb8df6011c23886569ae735cc3644dd580c2148c6e9c6d1117a08da6e8c51d0a99373e1e883e1133537360b1811c9b9718ec50f4dc980b6015c30b4dc7973624ba6e2c05d0c29370e4b0897d13d6370629f801b095136fe4be8a2717c226ba6dec60f0a56185402e81670e9e19a42cc4dbb8a561d3c309c05d0c2d183e309805f0c1d36e63b387690d9136de2aa8a809b6b059c0654db382ce03326d8c6330ced36be0db82e69b5b01bc0144dab9b56259418d89449b570cc418c89489b53255405889a29b4f19e434084b10d69369636588b90cad368e17182e104be06da6d0c5ab1b3f1a443d04d9d864a363e0d282c0995b0f2c18c841e96d7138c2264b0d8b5622fe34e87a0917b1b2412b86d0917705f419884269173094c0da48b787960c6454548b5834618f2458c63316d522ae2ac8cac91430fbc586487384f2363a00fc067003d0076033801c8043019c010401f8022007a00ec011003900860088020807321cc01c400790e6001a438c87310e121864398860908f21cc423482d90e620b2400c8731001208e4398822906f21cc41b405591420152445c8a11115202645588088fef22ac3fb47f191561fc2449c8ab11251fb645887ec908722c44214829916220a240fc8b1103d1ffe45887fe916722e445948979172225a444c8b91111214e45c8852908322e4420481d9172207240bc8b5102d214645a8850909322d44244825916a20923d7c8bb0f5d22ce45b87ae902f22cc3d74815917e1eba406c8bd0f5d015640b80549013205402a4039901a00e2403c80700711fde4048038800f1fdc00347f18fe2001a3f6c7ed000d2d3e3898b4e953b004c54e4a53802a294a0bbc32702ed366e3858a609ad70d746b54d8b8f1a362a686c78d1a1933ce1a18cf2960f0adc5834caf8f1a32ba6ccc31715a502f600980bc854301ac150417f80d205fa049c00b01250a7e035829e835300340d441ab801a06aa05fc013017d02ee00980ba83ab00540ea41d3802a074a0ebc01503ad076600a81d888ff005c23f4483802e120a240c0170901116e007845a88b3003c22c445d801e117200fc009003d0076004801c8a8301b42a0402180120082048c00b0121365e34e8d589b1f01cc6c74d47869a351a625c5a918952fe63498bf895a31e2c568454d80ea15322a7c0750a9d152603a85488a9701d42a542af80e60aba159c0730565062e038818a830f01c40c342b180e60ac20c4c071031134ce0388d329b2b1a7c3d04d93835a08e26c7c2510561362e15c8d0c97bf05f41938420962b008c081410982120fd44fd892307e20fcc0318bdf02120fd43ef8b150ee20fbc4fd892307e20fcc0318d8b0f2136362a184c29b171e8c6c54d89892e1a025efc7a30f4a27d44f786310e76138436883850ab6173a58ac7e113ee04245ef83f513f6248c1f883f300c60f246c489db0a7e363c6c98d8d1629364e3d2875b0f4627bc36989f51b231384318873b0d913636084892307e20fcc03183f513f6)) (q (ReplayFast.packedGroup 6 0xcb406b89fb1cb63b541a88a1f034a363c6ce82c506e227640468087157218f431f87e109ea157c51888070fee1ffc3f6883d003e064c0fc81bf0eb239241b7c621029a18a21a8c7a714660dbc3d380d706a228cc4fd8a7b0fc53b9629e84f50eb529ee4be8a310bc618dc76a8e5b1286250448188e10f56381451686ef0c5a361c1c98ae909ce136c40586cf0d92173445282230e12041c372837502a639d21a8c7a714660d441b7c7e113b22e8c0ca86f90f5628b431686570ca61d9c526435192fa28cc4fd83511daa396c196894306d61f8c518836f14f6174c7a78a150f620efc57487ab145a18b470ec4db15c71b3c3648285046d29ee20a8961128223846158dfd0c4618844f5816d0a7a169c3fb883d02fe052c17789af0686031454c80fe86df1f8c518897d146627ec1a88961065a250c5048583014e1eac51686ef0c5a361c1c98ae908620b04571819513d611b432b43519ea23cca06bc7a712fa28cc19680d70fc227641ca8d8f143e2e8c1b785e31dca258453d8e4d135e0f2c1a84a7b9e62178c3f089d9072a0cb4161807f1746065437c89431bd617242e585790f6613f409d804704aa370c3f089d9128618b453d87671c393b964ec839512fa28cc19682c300fe2e8c0cb890311c2033c0be8bdf117602041e583cf03e2037c772857d017e2a0c4134ee59e62178c6f58ee50af211bc2dc436f8f4e25f451980d70fc227641b78e0512c20cb41ca8f210b4630bc79e4f21872a0cb42ae890311c228245d182c3032e3aec7088eff82f604c4311436f865a0e544a0890311c2303c0be8ba30586189c21088bb010213bc1e583cd079e07c479080df104e293c67f80be81af1e9c4be8a3301ae0dbc7988f3f1dfe287a79fcf310bc61e9c519897d065a1f8c79f89611e8e37ac2d18e4d135e0bbc17680a70392165c3c58a269e7f1e9c5198a310f4e25f41968f3f1e6215e403f82c31ea30e4c7a7cd871b871eac516436f8f4e28cc4be832d0fc60dbc6e187a712c225f47a38e049e9b11bc1f54f47865a250c7a3855307262ba47a5c2c308e23d2603f85789e8f154c4a187b30e061c140238f4381323c0e234857886df1e9c4be8a33065a0dbc6e1ca1f034a0b1403f8dc31c093bfe19681a5058a01fc77f4dc38aa63bfa1b7c7a7146625f41968a311e7e0dbc1c987b105820b0c0ca807f0cae1dd42bc436f8f4e25f45188a33065a2ec472d87ad06dd0fae2a8859f0ae10dbe4be8a331e7e033c2ae832d1282238450a85530ae215e46c387b300fe28b436982c5032a18bc32a836f02e63c0c311436f92fa250448188e11cea1c3c388870b0ff2289c44286871b8616e206bc7a7146625f41968a310fc610544a0890301ae054c1b78d8f05820b0c50f807f1e86113c23789eb0a7e12ac2528f3f03e207b428a876304ee0154404886f10560fac178857f1e8b01dc05e4f439e6215e27a0c62b0d653cfe227846f1e3e27aa77fcbe31dfd3c160ca8a929c3f168c2ba40d78f4e25f4196890311c20dbc6c782c3143e01fc70f8c2b13d611bc06b89611cb316b42bd40d79cb60cb45d886230c4205cc06b8f2d04e609b40fb4e1f8f4e25f4196836f1b1e287c72d839d1c3e1eb42ae8943128223847828e6309ce13bc5748e590eb5387e4be832d073a0b0c03f8e5b0f5a15744a088e1142a398c2a984f309de15e47348e1e9e7b154c2ba4f3b8aa63ac272cc27712c20f244a0890311c2361c516870f1e7616f42ea8a77149e0f7c0a789af068639642c18a089e7725841e484150aba250c4a0890311c23c1473184e709de1ecc3b28705051e011c0c2843906863ca41ef89ae9e7301fc08048bf8b6222fa79bc4f70eb53cd629f896a9e670cac5bb4f318aa2154c6f54f2f88de15da796c06d1bc13cae3bf8783134d3ca67048ef70c4d3c9e0808103027a0622792c691163d3c8e440847e9b3f16c46cf4a598b4a29626d0c77f1b413c861958bb1073629da712c3951c493c7e29f8e689e3b3be42e44f1b8dce194278cc81f01253c5e32b8f1591721b3a789c8b90ca53c462ef8f0f811e158a571c49b0a7e36b42d98ae30c4d3c3629e862098871e3c6214f0b8d0618ac37c86529bfb188c310814902fe14f46fe4f0987a23a42783c53f185604b43134f0589ee398a781c6270a7a398a780c53b0dae1d6a77fc32d1b1e399477ec3930fdd3bee77685ce9df3058c2e74e598b46396277bc17f101220f277ac62709de188a779c4f30c413bc60f086809ddf1f845084eed8272027a775c01b090612a2774c0170022382c4784ee78fc226aa772c5530ae23b8e21e85c89a9b1a1c58f439d873a3532770ce5d149d3b7e221859c9dbb11d42544edb832e0b1276cc6ef0cad2ec61ce8bb09daf165c2ce84870b753b561968e6e9c9337847244ed38a6611dc2544ed18b5a3ac22a4c4fb0a913b3e0be84209d9b243c0314ecb9c8e1982068c0d10c4539662a8878f018a39641814ec98c562cc2763c5510aed3b16062878f060d3b0e0a7814b01bd3b060a985ed149d3afe3fb88989b3336644644e0d9c1a024a75ec82501753aee03b85829d7320e4527817f1d6f14cc3134eb5907a05fa759c00b0012190406e4e4d8f1e3932758c46f0ae101ee03d85829d5f11a42b84ead82fe33fa755c5170b013aa63bf86809d4f264c389898e9d4b264438689929d47) (ReplayFast.packedGroup 6 0x21d443e887f1002120483a8020a163113c2be85711736015c02d90b10c2e34fa858c44f0ae215e45cd817d00fe036c0588913015615f43c980cf0b72126c2ae88e3118242c43c485e3181e13cc22c887514de41cc48790b3856a36da858c5c90ae2138c5cd50af80b2015c02d85530b02179449550ab889e1574855807f215b15542bc50ab82fa238c46080db01c215fc055849f181e13cc22c887510fa29bc4008199004142a622785510af201fc07083eb093e247a853c6d30eaa42963d990a38726109a7dcc30f03d2126c84f89070b4e0d1c4938fb91225428631b82bd00e601bc01e90a1214624cc33181bd0376086a851c30f0f0a1f4c49d8c690c621ce458f86791646249c0de891305da0f247d087cea14311d485089330f0a1f4c49d8c690c621ce433b50a180de01d423a84c5089e01cc31d863f0da6065404a821b037a1984811c70914993ee65dd88e300ca230434a86a7126624ec5658c690d6e428464183d30796293c42988b30ba641342b08e7f05d63ee48118fa6a1432b2c5dd88e300ca230432f85850cc61c5c17581cf204e3a8284fc06511824276046817d20d6038474c87fd0041426e0cd8a76a1331de42e74abd8ee61ddc55e4fb99f72158a84bc5ad013d42562d680fc9fc309547f0425b84b60ac2849c3351d9d424609d811ca11f1c24340508d84a608da845c3170581422631887390d01421e318878d0d01421631887850d01420e15b8412a10318c483fc78b0d0141f62fe83db0f7d41e62f7862094cf115c5335075a0ee41d47429078a0f7161428a8582a0eb18f445a9074a0f3391c52781f3048e29da742c1c71d0a198283bc1a320eb06645344b77865e2dda6c5c34107de362a839c19f058941c61a08302a0df02c406d4fd58c621cf47ea506d82be032a835c39f034e0b22834c47b20cf17942c050658c0a165a831c0a70619418668884c28bf302bc2fc8582a0bf0a5c0d181f2a0bb031c186505b84ce0792809c1e50512404a82cc3f90195415e1e487cea0ab14bc2625053837a0872828c2951e59413e1ec83db14f141362f28582a097138439786c89f0f1a4c7c350498b9214ac364504784fa0ac2822c34320870314582504188061f3a81ec273207940fe0c682c094cb29940e9503d84d6107a81dc33b06093b663168ed8a0731a0c5b3485d95aa217281bc6290a1a150281ac759084d40ce1d982e4a06313dc2b0502f853a40b629f8762a05710141c450298fd20752813c39f05824096121841ea0470b040c9839f04594086043807c9fbb00cc1d082c3084e04c47ee82a0a03f0e8480ec17b08413b1e2d18ec6a03708d41c850198b22130a80bc3710039405628a865ea0270a043654bbb86222eea736c3a11cd917ee2fd84770b012ea618883cb1751404634987a0a01f1794600500d811a3272805c1e30cf140260f18680a00f0f9405682eea00b114c27784a4a007154c2bc50018c52038429f80209fff0e8c7fec7f710c93fee44184809ff311f432f4ff78172160a7fac3ad07113fce1de82e49fe30e9c1c44fef8bc61f3a739c3cf1ce52cce38c8b329fdb1094095841e9fd70a5421b87629fd313b427785609fcf3f94210812d0252158a7f2c133025e158a7f1c763083618a27f0c37b046d3f7e14a84370eb93f7629f86289fb7076c1fb83029fb329dc0a88a4e9faf1b141c64ce3834e338a7eac2350d953f4e1eb82ec9fa3157c1624fcf858a18e42b44fcd82f218a27e5c16902c60e327e4c16d01f53f1e06181889f8b0874110827b05613f0e14e81f29f830a747dfc1c903e53ef614e8cac9f770414080815903110bf617e86809f7339fc0d3819f1f6f023c7dac45714d13ece0b686229f631cec6e94faf8a46173a7d6c15d03113eae0d3863c9f53026c1704fa788fa29427d2c3c3078a011a7d1c1190b9d3e862f185809bbb17b46ee4271871609541c8419184e206441144f9f98aa0e3c1418d1c9f3b06c43294f9b853a1d8a7cccf7b0c753e5e1778f8907aa203a55dc33f0f062aec182840101953e5620183888de706c437986f105be0b8c0a0804694cf067c5334e5f8c62397a7c9c01714ee3e2a7c8c34f10313e3e3c3860b0e861f3a7c6c15f01913e2e28a8153149d3e26177827305e13e1e0ef834904393e1604082c29f071a847c0c023098d3dfe325864d0a0d374e3bb8dd29b1f0cb46c74f7d8e5a19e27bdc44f0ae13de60368067095624727bbc7e113913dd60c7824104553dce04680dc9ee3021c3f64f6f864e2dda7b6c4430d913dae0d28c669ed3113c5ee4f678022005447c8f65834a07d27b1c06d00d61d8a57cc70315f13d8674381a512593d7e22884a49ebb005c00985849eb7115c36f8e649a9b18ac6a64f59865a0c944eb4f579b3a282a7aac77f0d161e8222ec45d10f2201a7a9c2990ec93d460148f4f8f4e265a7a3c33102fa109279fc5570b4e392a799c6e10eb93c860e186609e2718c437786871e261b2a76ac43d0ae13b261e88ece81af1a1c76440298f4e00a406b4e4f82be0472724c47b094900a64be87df13b200a46ce8a1e94f71b7c37083718ffe201a014c97d0fbe2764192839505820654161807f0fba28c414e87ab145a1bbc31686530f3625f44a18cad1176109c72789af12c205b43c18105117e00a21a8c9eb16f2289a06bc7a712fa250448188e11466)))) (q (q (q (ReplayFast.packedGroup 6 0x24bc3ba8571173718d45cd510b80ea01bc23784c4a213248c227807500de18bc223892f0986115448f51078fb6246a882c8910a81440e31a8c68a2031ea449550ff8bc6179487f4f7b8c6a2fca69bc3930591331e220807500de111c2614cad8eea1dbc2f185ef124e30462238592955f079c10d4a939526242c0df89430fa624ec14e87930afa0ba42b6841506c23044656891707662aba608ca930726242c557c1bf128601d403787d312761ecc14e86d3178a247c24484c8952706fc4a1805b00b2015c2be82e90ada0d4c766835912360c3c51a87d312760e841cf839317761e1401e803f155e1ecc36987070c622a4a557c7d312760e4c18787850c561fbc549c8e311823f7c796875b0eca1c2420b8aeb0cf128d6039807100de422c161819500fe086c55780fc8adb01c4037805719b10766039806f03be0d1c10f41bf89de3484053856d126628d4344890b18222a4c341893b16fe247c471807100de019402c80571182016c69b807f00ee03f448380af003617ec6638ad51ef61fb476681bf0112023440781d912460a642bd8b8d089e14ec73450fd857236da663cb7f123e15b449984ef146a1a0c49d8d21014e1a244858c111a6e17bc2fd806f00e201fc07e8907003602bc03b88e300ca32040df8cc69a6f17bc2778d21014e15b44998a350d12242c6088a930d0624ec5bf891f00b2015c02d87a3126e34dc7bd8ecd058643ee1c98d869ef72b5449989130f1a029c47188c11d96241c055801b0fda06fc0ec829d12362bbc1f78c369a6f2dfc48f856d126613bc51a8683127617ec69080a70d12242c6088a931226238c0328d37198e3b6c4878ecb120e02bc00d8c81037f0a4c0df81f69d9701c4037833d020534de05388e300e201bc03280ab016a241c64081030e360d0c3df83d91235331e69080a70ada24cc2778a350d12242c60888e311822a0c4138cc6982301c40378c10998f2dfc48f856d126613bc51a8683127617ec5498689121634844718065198e02bc00d8c810e360a4c3df827303ed331e48980a700e201bc48380bb0206053c0a48343198e246a549c56d126613bc51a868312761a244858d21014e2dfc48f88e300e201bc03288c1016202e405b8907020603f403f8a930bde17ec6278a5095270c845494c4f87c61c6c3df4a9380b2015c02d81c11fa6246c1a78edb1d9928d651a8d2116fe247c4978d37014e01c403784550aca313c03f890f01fa241c0588913056a1e9c55c8917032a40ca51ac56d146a24ca277c56d126613bc51ac631173913be5bf891f0ada24cc69080a7146a2a4c49785ef09de34de491892f00b2015c02d87a50f4e1e8c4958917126e154c2b8844f0c7610f436985cf0d9e0dfc3d944ef814e238c038806f00ca230422a85810ac2159423a807f02623aec07e89070162034c48984ab0f1a13bc33e81bd03be242c83b81f495272a4c3778b9c95272dfc2b689331a42029c51a805900ae016c3288653089e065469b8ecd189e248c54990fc989f01c4037856500fe02346274d378ca60654328844f014e28d448f807100de3e7448584691246159421d807f01fa241c058801b122607d43c681bd0cf928d6038806f146919fe3b7867e99bb17bc6154c9b8f1a1dea5bfc5ef0b0615b45bf8c9b1725304618783371821326e05389330d2a242c2f7892f00ea01c40378c9b120e03f466e844f14c6130a66ec07f00b2015c02d85651246026c6068ecc993724cc346893b0d2a242c2f7892f11c601d40378065118202ac53184c3089e118449185610aca04c431d863f0dbe41da5c9c07500de43da5bfc56d126601d40378687099211d45c94a35861e040c5bf89068adb238c03a806f00ca23042f7856d16f2247c51a89230b06160423a847d18da132422786a10d321594485893b1d761c4c3df814f1d9528d664d869908de24ec6368b2c8adb17bc497857d0f6a016c02b86170f2628d4483910119ba01c403790af16f2160c636891f014e15b484a4cdd9ef618fc87d81950f6a01cc03781a51216160423d891f19361a9c49d87e3164a0d6469b4a35925e1ed42be805700b6185c88090fd19ba033c02c805700b618ec36987a5125600f401f87b316ea28d41d98eeca203016402b805b12461604636844f087a158421f85d321ff172449550fd8aea016402b805b0aa61e9449550fb921e43e604d8574a1ef132421d84caa1eb198c23d891f164a1a9c49d4d1b80e601c468d50f38782297a6aec3b31ab93a4e17880b701620bb40a7866108f610dc7d3880f03321fec74950f186122bd418350ed85c60b7c0a090eca1df0adc16f83b1875e0ec402350ed84c6011a875c7f9115d43a63498ae0a1cf0d541ab8024a1cb0eac871c119028543862a885a10ae1437e15b8fa8a1bb04dc08f50db8af2193c17250d98d1e435e0ee867895a331c456890d582ce0322869c00f001a190a868c78d219f122433b50cd8ee61de43e7859d02ca0322865c09d023d3ebe2a98faf16e9432618882eca18f14f42ee9078a18b05ec2ef8622a187111426350c18282027a85fc70b132142f650289b71c4a272a85dca8b140142e619a817d216f2f1c21050b5853629e2858c44f0afa05f4067855d0f26238c032805900ae230402d85790ae201fc2dc80db01c2126c05780ab216224ac2f2858119fe303c27985d708b2) (ReplayFast.packedGroup 6 0x1e943d1892b1a7e24da89fc56d227e0f4448b914d228a249a8a0d141124d453602c805700b61e948a5c55b1255452604a805900ae016c3d2877b0aa624aa8a3d1410ad9451604a8ca8a287016402b805b0aae154449589230bd2174c3115141812a016402b805b0f4e1e9448b913d125544fe2b6809500b2015c02d87bf0f4e1e942f789171256249c89ec2b92277155c3c7877aa27300f489bc1b705bd316615c82b51ea2245a2b6c56d18b144d63708b8ca2670e4c69c51318e262ce2630c2490c7915b6630893300ae016402d87a512561c2404a91310efe1f7449d870d126e15b43d38917056e332a2b6c77f0ada242c02c8057012a016c76687a7034a245c5cf86cb0f660dec6655131882a1ed449f87e3122615b4485805900ae016c8988ecd034a30f477e908aa2631e9c3d18917126e44be1d9912d8dd21eca630c9130ada242c18c83d7151515b62b6893b18c21f7449f4cc783760882630cc590e1215b449d8913063a31842f787a30b023f4c49b865d224a1a3c4994c61922615b449d8c590e120c744938cc712661c7449b805700b2016c3d2892b012a1ba4630512580ea01cc374876c998f02543c5868f0cf206f47e94c5992260f5c02c805700b61efc3d187a50bc617bc49b892b198e249a2b6c91307ae15b462c9125127e1e0449385ef0f7d44963a884150f6a1e4c3f14c598ee21ed402c805700b61c34389893712661e2c30b87a51a7e24aa2b6c751082a1ed43f187510f6a18dc04a8059007a016c62c856d224a241c1ae85a9223e2b8458b8693123e24cc3a78713177a44ae36986d5126e44a636587b3076608da892c56d0c6e3164491891307ae238c03288c102fa0c6c89285f30bea10842128245052a293c72e86290a7e378448f83a122513196632859ca2531aa42d28ae1121d44961eb80950f7e1c2438989330d2635e22b6c913124e17bc2b68c01120d15b6493891307ae0d742b685b1224a247a893ce5d0ff944962f780950f7e2de42c08709126611d4349867698b3244c62c892718e6241c2d7835d0ad931ce1eb831b151d3166039806f00b200f487085510b4233b421d859918b231cc3d081bb0d26079c10b512380fe0b0c04d890e99531e3c65451218f0e249a68dc3ef1a35159e2278566a23f01c4037803b223b02940825119863a0bca88bc8e300ca230485ac2952169443614d875ca2130794181510380e201bc63685630b0a01fc05380fca0631b4c3644c258e1a24dc2718c249fb302bc2fe85829ef70d046864eab8a323aaa589c01b06622c4a764c44f0ca1331e2ab8d3e996f02542e5877b056e32da661c779178532f628685190eb532b61d98c36992308dc3684c7980420382523c689148d304e14e8426982310fc3bd4b9b8d0219dc10286b494d702344834a3588f62cb244ec31d18260cd465e4095812a18cc4994095812a18bc5cd892e81b340d4313409581b229ac317892f1ef624fc32d910d12461dd43b7807100de016402b803b00b6331c48f844715722dec2cc81950da6029c3d98393012a0314489889d1d9a029418b81a5020a242c1778431146a246c35583d7176922767bd893f07660ef448b891b0796330a04ac3931ef624fc8868923012a29ac3bb805900ae016c4838b77121e0ecc1de8cf5122e246c1878ec9181e250c2e986031255036653587750ede304204ac5e314d618bc497910d12461dd43b780d9123e2ae422380950b250366317892f01b2227431d8095221a442204ac62f012a24ba44ec0d90c5e24bc2f18a6b0eea1dbc44e865f08ea02542c9489d8c5e03644978639221a248c818851901b218bc49786390da6443449185e314d615f43ba876f11c60194648866308ea164c2d39103120e22746568a4f0e4a15842e985fe81b3126c317892f221a248c2f18a6b0afa1dd43b7863f0c7a115c06c86630cc211d428a847f0b26440c44040d98c5e24bc31e86d30f664434491863f08ae126c63c85e314d615f43bb87750ede238c03288c1037a324432f84750a2a11fc2c988851106169c4008907195a32040e881cd038e244c003802119f6020c48d817d01b132b63d983931ef624fc0a9814d0bea250c3ea891b066a1082648c2751922054c0a68cad0bea250a656c6d30f660e4c3e987d51276246c3aa84229923146438486d30f660e4c2f1857d221a248c3b788e300e201bc0328a4f1012227c8818cad128617fc3e987d50f9e174c49d891b0792158c3aa8fd9083e01fc64851038da61ecc1c98f7b127e169c4838fd912761f4c3f0894312361ef48494fd9a21a248c317892f00ca23043a986e11cba3f3453b4c798bc629ac3ba876f18df029c57ac4470b3929ae317892f221a248c47180651182249c5658a6b123e2ae45bd845508f62de412585610aca197c3318585200a04c413a8fd894d7111c317892f124e110403a806f098a130c53580a70b06440c3e985ef128529ae317892f0cb61ddc3b78a6b061e31bc1848307222e2bd2637cf7b127e18bc497891318f2440a535d11914d6243c88c86d30f660ecc48b87ab18dd29ae36987b3072629ac160511b848e107a535c62f125e443449188e300ca230431c824b033e15842b284f714d54466317892f0c7a025631a8094a22f1a9c881d10312754456369875522271ecc888c393083d4436220910ca21f06f410d510d8c5e)) (q (ReplayFast.packedGroup 6 0x242c0eb82b505723b3448b81bb042e0d0448d83951f0a40fc81e87e903a5075e48581bd0052250c3c281d712360fec5b641d780b6016402b890b18a63b34014894318a22d4c48f82e9037a1e1432d88e300ca23040be8cc5061a029c06f81771a3609cc0eb884b109e212456a885910d6128c0a983ed00aa0e545d185190a2a14342138ba7094a0a847728a768947019446086271dea128c40381a70c7d346e0148943198a05f4067805700763a44210891707260e2c08f80cb0aae4512662c3c908063a4448b4c538052250c62881bd0f0a2b9c19d80a7060a0f241fd891b02fa036c210807f07260b82628c30f066e0cd4197890b1236243c1fd82b51a192d4e0de8b3989120b3e04a802912860b3c49d878500ea01bc3408739126e31a461d87e49653113c26547d986360c8c3ec891a90071b543ae456d8052336a167c7850e662d4a014c05b00b2015c1678ecd0f6a200c0148917121615b448d83ad0fde30f2401c7a7122e07a402d805900ae0b3c7668803120e15b448d83ad1652244c3f0893b167201fc04689230fde2e0a613c1a7048a0b025c1c55518d615e259cc05b00b2015c1678ecd167224fc4018907065e401c2b688e300ca230416282c3034e1fbc5c08b830eba1d9421b8de1190204ac09987ff20012e0e47180651aee34525c0c5370e321d6a594c07300e20d041f78438900715b448d807300e21e9c48b83ad1006242c1ac8b291701200e02d805900ae0b3c7668b39127e1e9c48b856d12360eb45c188031246019446081a5187a0b04162863f049a023c610c4f51ffd2ca659c893f00b6016402b82cf1d9a0c5c2b6891b00e601c40378c53032a06944858217037a0bb417883c9014e10e46af80fa9007016c02c8057059e3b3459c893f0c6e01cc037803d1842168c2d68927123e309c1878317065a244c48581bb1006085c49981bd1651309e61085a3124e309c662891300b6016402b82cf1d9a15b448d87b50c6e01cc0388eb91a36242c01481a5122e0b041f78c509d7300f40dd4d1b80e601bc4018221042e24cc0de90f4998b309c02d805900ae0b3c7668b39127e15b448d807300e201bc6298195034a242c10b81bd05da0bc41e480a7087203ec1c9912298a701cc038806f21160b141c9807f0872331407d4c279842168c49385ef167224fc2d6891f0aba033c02d805900ae0b3c766856d1236238c03288c106b20d0c4858913034a422c162812f1d76024c40d881d14de070417683e307ca3ae2610c05b00b2015c1678ecd167224fc2b6891b00e201bc0df89270aa2309c610891318a60d64728890a98a701cc038806f02060414053912318a60bba62cc3391a350b3e2b6891b077a1ecc167856d12360ef462c803b17422f0c15b8c3698b315b448d83bd0f6a01cc038834f08723164841c2df032a332e3f7863c98b3016402b82b521050b3e2b6891b077a1ed4039807100b2015c167834f1f52437c21c82b508250b3e2b6891b077a1ecc483856d12360ef43f786370f6a00f401f87e112761c1c62c844f059e15b42ae9131199624ca898c7130c7a19843ae875b1cce09ac12181eb053e14fc868c4590b2b165442f4ccb8f161e344938d67122531662b6891b077a1fbc31d42cf80e601c402c80570aaa36dc2bc82b5056e0b3c209843897d315542ba4b398ada22763ef891a8adb22742b682e91672312c493914d0f06156404a877a967322742f78be9120e316448f8bdb167131662b6913f113a1c2404a913112661a448684bf98c46174c665892a97d31ed420a856d113a2fa44998bf918b20d2c8a185ef0c6e016402b914f0b06029c57f840f076644e28a7c07100de2ff45ff80faa2871e0c892c095229d3f662d78f5497d32274898913e913b24fc5f48933227e1c2438e89370e2624ec89287250e46238c032889d124e17bc0df914322b6189c8ac80cf0b72126c2a0888f1fb2203a8acc89d124e17bc49f8be9126644fc39187250e2624ec384871d126e44940df914322b6189c31180651182241c2c08b790cba247c2a085ad0d4e2244491890b22b239728adc8e300ca23040bd8175101e2e342c0865d08f6247c353890b22b30ccc82f51439dea05f4483858108f6247c2d68dfb1245227644e9143120d455e123824d084d452627b84f10c51227689f8be912661c74389893f0ada03148a4889d22ad45262b680c50b4e168c8a4891ea2af01c4037806500b2015c460805b01fa040c765807f068e3b34835890b034a30f431f82c9228f13d41d08e5697d32fa48a38926a2ab09141505149a292248a8a9c41b03e5452622a856508aa15b4038806f00b2015c02d807f01f60cf41a38ecd181a242a8a1c17d2286452275bc5f31d6d45262b687a7228a245a630c13314ed2fa649f856d227e1c2431b88e300ca23042f78be912761c6c8a4915302fa0cd460786270eae1d4c213842502660f6c6308de0a2a7247c0df85ef0ada44fc384878d012a019446089070b5a248c86290c70b0211d433b86810d2a06f44858333053a417c0fb915194ee1ff400f51498f1a025424d858108ea19dc34081df0d692fa649f81bf0afa15b489f87090f6a2fa4347868d18b216cc2b6878d2291453e2aa877a97d301d4039876d224a1b4c5f4514d80b2015c02d82b9056a245c7848ecca27f1ed402c805700b6453489f857d0c2e) (ReplayFast.packedGroup 6 0x3e45c147c5807a00a44a187d3007e18dc3d98707012a300c3e287c90aaa15c43bd8381087a1b42601c7b31f321de42a98c0307153e663698f989bbb16b42ba4cc380fe0b9a63cc09b05c9317e0538ad98aae2b62624c551019930d647180651182021c61a856114ce18f261ac55f0c752fbe736802900ca230483585630bba174c5e6c80b10192e161a985ad013636125a9c80f08fa377259cc421084e09b415041d783ae2d4c49d4861890e130a251c1d30cc5075e014894317ce00a44a18c4903ae24cc01489431672128c3ea891b02fa2184330865f037a2e1436987b307260ecc2138421122e0a741e483cb1216244c3c482b520752e1631e8bef0c75218659c81d712661e4c31b875100e601bc0be90a70c7a18ec0ca844f17de198c6af81bd0af215c4858807f124e03842cf81ed0d562e12251c0291286016402b805b1d9a218425187d5123605f485344a380b6016402b8ecd10c22ce40eb89330ea230f431e863b121606545e686630946246c5f7c17d215642a44934bcd889e075c49987930052250c31b807300de06f432e821b1abe1aac1f589272162306a430cb390aba075c49988e300ca23043308e67179a30f431e863b0eb61d7468d81a70a7e14dc135845910ea21f44248a6f101e218401c81d3016605dc14f4bcd83ae24cc733865f0cc200a44a188e300ca230436986e10f660e4c3ea8f85207e246c0be80d9207a2f7c28a81531f2632047d3817710520bac05f4b3980b2015c02d892316721c245e68ecd186a1b4c5f74c3583ae24cc3308b7b0eb61d7429b826b18692fbe5e38b76979b075c4998b390e12399c32f8661124600a44a1806511820af45e686d30dc21ecc3ea8393123605f406c903d2172109c7c987590bbe18a25e6c1d71266197c23a866112461e4c067807500de18f45bd863b0eb61d7468d891f089e14dc12181eb0352130c41f85b710fe15f423f4b399246075c3c98029128618dc3a880cf012a01d4037805900ae00ec02d8b3917de243c62f8c790c7a18ec0ca844f098a130c35685b718d21e1c6e387b119862f343ea877b0676246c15b8dd309c6433449585e31d33174c6074dc7812a016401e912898f3025402c803d2255317e04a8059007a247c5ca8b7b126e1b4c8944bef924602345f78923167200a44a1849b18f230f462f4c798936248c0eb87930052250c31b8751012a01d403786d30daa24dc364843d098a1ab40f48c5fa13e306a59cc92303ae24cc23a865f0e1624dc5948487167130d6046907311c601944608c3d0c7a069c74c8e9d0ffa05cc63c4b39812a247c221903116f52ca623a805900ae016c49382cf8b02111422190fe83af033c0eb891f18be371c487856d16521a5434682cf167224ec01489430f0a02543408c3520092ce60eb891f165219c459c50058052250c3c2809500ea01bc34084c30b6e31a4014894300b2078c15a90018ab22a1261ac93b00b2113c21e87e5087e24dc61a81e2859f19ac33482ce9653075c48f802912861e1403a806f20021ccc39c893b165224da6e3c02912862f9c01489431b8e1ce462f892303ae247c3c2832f20021a54806890aa00302548674dc783ae247c014894300ea01bc49b8dc712161a543e9893b16531b5431d8c691651371e0eb9001123d317e0eb891f1b8e317a800c1a50052250c03a80731ed618f449d86d30e661a343b64c5f8c6e15542308c5e9d730e4c5904dc78052250c39c81d7123e1e14067809500b200ec2aa8461091236dc2bc8677210a027c34a82b503c5317e6e3857098a71ce4628c6c910d7110c33b41d790d600a44a18c1b0052250c5a9893b0a7e1e140be83350c4e178c0eb86d30daa24dc39c87cf079242da0ebcb53127614fc0be83350c4e178c014894303ae1e143ad87090f9e0f2462882ed122531465a9893b0a7e05f419a86270bc600a44a187850eb61c243e783c90eca0a54669890b0c5218dc04a803d007e077c340847521724014629870696a700a45da47d9974e18f20ebc0291286075c48987d916a6247c0de8785012a3144340867908ea317c347890b0382071400d84a90a663ae406f817d220d3ae64718065118202b40548a509abf1544857892698bf06f404a802912861e14628868108ea19e40eb89130fb22d4c48f865b0c6e0194460893b0a7e15b435a81e9094a114c62f89370daa319c3ad87651a36090c13a81d5109621244208a7710b206a40bc8fdd053d317e0de80950052250c3c28c510d02317c3698f6c98bf00a44a186b716a6247c49d853f037a02543c28c510d0211d40eb89130cb61d6c13a8c5f02e633146ee8495124d346e0c6863c998b238c0328c6098bf00a45a9891f03ae244c49d853f0ada06f404a89430f0a314434084750fb21d6c13a84a508a6314c48d86370cf21ad4039806f0c4e178c3e7842b18be085a630d0eb0e55314e3b289430d6e1e1432d8065118205f414d86270c52178c65e87cf0e560f244548c6108413146014894316a6247c38487330e7224ec49b8b978a7e2db636a875a83af075c435c56d127d1fa621d868083af075c48d84a380522e220ebcb53123e075c00d8029128631440de878502fa037c05384a3061a0f24212829d172d128e02c805700b60ad415c8ecd1b3a245a0ebc0291286314417481bd0c6e238c039806f00b2015c01e88c100b6))) (q (q (ReplayFast.packedGroup 6 0x2ff6014892f012a016401e86ef0d96361c1d68236952700a44978709012a00f401d891b053a242c34489330e261c2c4a189370f0e1bbc3658d871b8e0f1c1bd8bee83b3016c02c80571d9a15743c98029125e15f45be8561120e113c602893b17fa250c3ea81d912362a4c37789370ab64402549ca9312160a745e2875d180e247a5fec44f0afa1574014892f012a00f43d189370dde195c54981b483b3016c02c80571d9a2df44838c051276158422787d512362ff448b81d9005224bc04a805912160a745e2875d123e1c2460386ef126e1c2c49987850ad61a1c33c82b903c5301e3848029125e025432886570d0e22e449986cb193d30162b0844f0afa15743c98029125e025437c86510d061a6449985b322052fde03288c1053a334c5e281f91fd245420ecc561089e016c02c80571d9a2df4483857d0aba1e4c014892f15261bbc37c893703b224ea549c029125e025432886570d42083c2d9911e83b31584227857d0aba1e4c03a806f180a2fdc49981d912262a4c2d9848909892fde2b0844f0afa15743c9807500de440c6238bf70b653016014892f0d421a2448f8c039b3624ca5fec44f005224bc04a8ba3032a195c3778cb097df15643bd4bcf811a0c54161458d805224bc34f807300de16325d9c4a50c322de25c1c35305c515b649f805b00b2015c014892f190e3b3404a86890caa06542b885790b7201fc0ec856d122516360d88bb28adb0c5c162456b8f0a1dea20bc249048a07ca0ebc6850efe1e82014c56d00510396669890a807f110c6e940298052250c07289130f1200fc3e9893b03ae241c04a807100de016402b805b082e03ec08280a7018a31a4493904d125615ac3bd8cb509c642622b5c05700b2016c0eb8907007e01c4037841701f6029c072858d1225105e01489430faa246c49f805b00b2015c20b8ecd065203944898789007e075c483809500e201bc03f8b830ef62ff42b585530aa2040c603892a97070ae460282c28ad715ac5fe44178052250c07289130f1200fc3e9893b03ae241c04a805900ae00f402d82b50ef6105c3d883b317060b8c03f809b124615942b1844f08aa174c48f892b0aae249c5c98ecb060e31a43e48cc0972701d403780a701ce30242c24b83882e00a44a180e512261e2404a82b50ef6075c483803f00e201bc02c805700b60b7407d80a70b1b0314493904d2295105e0728913056a00fc84140e5807e00a44a187d5123618dc01e80e5082e0f2c48b858d121e0ecc15b91368b1b00a44a187d512361f4c49d80e512160a7449f831d05d200fc0eb8907012a01c40378057034a3dac0f982c5126e06f40e4807f126603ec08287850e721a042c680cc882f0394485802912861f5448d893f063a00fc0eb890700e201bc02c805700b6105c76681a505de31ec16244178052250c3ea891b127e0c743e9893b01ca242c14e841f0726109401f863703ae241c01e8daf0f6601fc04d86d31246334c30f856281cb00a44a187d5123624fc18e8b83037a0bb40728917007e105c48783b3056e1f1416f44178052250c3ea891b07aa0f4c5c181bd127e0c7401f87d31276075c48388e300e201bc03288c105e2029c07d807f20d60b0c1c983a1082e37846a04b8381ca245c01f863700e601bc01e821703761f160ca87c494f70ecc3d947c58766332a072c02912861f5448d893f063a00fc0eb890700e601c40378cbb05da0bbc0de80a7042e03ec0ca8ba3121e0b74665403f927e00a44a187d512361f4c49d81d7120e01cc038806f00b2015c02d830f007e245c072891307960bb417781bd014e1f1448583531d9a2e8c1ca8ba9032a067c161903d02f6086c03f807701fa2e4c5c18a7b123d2e4e01489430fa6075c48386371246024c2d6881b0d56212432d81d48f8b244c187891b11c601944608fbd053a07141c9839707322edc3d98de119a903960eb890700b2015c02d833d068e3b346ce890a807f0c3c01489430faa246c3e9893b03ae241c471806500b2015c460805b007e244c3c4833d068e0ae42018ecd1216069414e8f6b03e624dc0de830d014e039406280ef124e41344958f3d1246160c64e85850bc617c404387cf0e7224cc74281c31f4d00fe1b5830f0052250c3ea891b0fa624ec31b81d7120e238c032803d007e1f1448783530766242c3d9829d0da61c1c3b2875d178a1adc287853d176e2e4c662880f03921fec00f81f6972700a44a187d512361f4c49d829d00ca23041e981c5083e3fb482f83a59ffa0e923e2c2e906d60c3c01489430faa246c3e9893b00ea01bc15e836103d21f144918e6d179e29ec48f8b930d2a24cc6018c350c762fbc227870b18932b042614c038052250c3ea891b1cda1f4c49d81d7120e238c038806f00ca230436a86df0dc22fbc403807f010e03f405382f1039e1fb253dc02912861f4c49d81d700ca230422a853f09562dec53d801c979f00a44a187d512360c3c73682e9057a0d840f487d31276075c03288c118d21adc5f78c350dbe1b8453b87fd003a2e0c5e7891e970700a44a187d512363ee485047c58052250c3ea82e9057a0d840f4830f127e246c3e9893b03ae241c47180650f8a0e4c84591231806168c2d68927123e2eec29f8feb170618e425284ab08ee346400e4c0380e201bc02b8575189203f23e2c7b30da61f145c1c1d7120e) (ReplayFast.packedGroup 6 0x15646554b7f92460ad4014892f01ca247c04a807500de016402b805b16fe249c3c78d351256174c2b0844f0ca213145498cc108ea123c49d8937188e24ca5bfcbb5127e248c072891f00ea01c4037857d170e1e244a18b7f0bde34842db8581014e0cf423a8bf4970f248c15a8bf3067a2e1a5f9c92301ca247c03a807100de2fcc16685810b0611d40538bf5898a3da407d4bf3970e248a5dac2b5005224bc072891f192e1e0c19f89231b2e22fc4938b87920e05f404a805900ae016c1668bf8837f0c4416040e581ca2ed40728a93037e15b665687b2837f00a449780e50f6a2e1c48d81bf012a016402b805b1d9a15b434d868312163d444998917121e249c21f8ca912260f5c5e4c1c9219115b6014892f01ca2a4c04a8653032a2e1c48d80e50fba24fc1948a93059f2f1c16042cb8726422a072c029125e06fc23481bf087a10fc49180e512860b3c49d853f012a016402b805b059624ac3d9856d0ef62f243c08dc90b912f260728b870fc515b602b803b17ea4262165c5e90ba61882072c93b059e039449b82cb126615b429f81bf089e025402c843f087a1b3c7f084a50ef611ec890456d859e1eca165c1bf0e722932072c2cf0f6624ec16787d1127e039436b86d9005224bc5c3891b0a7e06fc227809500b2015c02d8393059624cc3c2856d12161a243298f9d032a3b34845891303be3604252456d91c60194460829d06663e6c21387110e1e13be0ba8bc8859700a44978b87123614fc0df844f0e16366c49387871f3612ac33081bd08d2242c5c3891b072606fc04a807300de019402c80571182016c491843f0ef6301c10b830f05963b345bb8e6d202d039649d853f01ca2a6c49940e592762e1c48d853f037e00a4497843b09de249c0728bf289df2e1c48d853f005224bc60180e58d120392167c93b09de15b41678029125e11a40df4c038a7e02546cd89330f0a329c33b42cf998224dc014892f037e1924369853f09362fcc49382cf18052fce0df843b0a7e1e1c3ad87090e1636c4499456d8ada250a5ceccc117392fc63c385510ef52f5e6c38b9c970f1f544a1856d12861ecc1d68c368adb1b4c5498cc11276395449b431f81020b120dfc31f124e15b4499878b012a00a449781bf0ca22a4c49d853f0da61d6c3848d788adb0254014892f037e1944549893b0a7e330449b86d3153513be6608bf2863f06fc014892f012a1944660893717e20254014892f037e1944549893b0a7e330449b831f126615f424d82cf170e0254014892f0caa1e142aa85790ef60b542b68e36859f2a4c49d893f0da615f404a805900ae016c2d984ef12861e143ad87090cee11d4167431f837e00a449780950ca22a4c660893b1b3624da166c05900ae016c2f185e51256156c65b41bf837e24fc18f8927005224bc34b893b0d0a24cc51a8cda837f0c7c493849b005224bc3c98c090d121a0c49d8cb90c960b3449b8bd7128606fc2d985b9182e31ee04d90ac97af00a4497809500b200f43c287390d961b2445c8237056e112458842cd921600f40da8927012a01c4037805900ae016c65886d90dae1e8c4a18785198a17944958c7b0ab6244c3bd8321056e0b541668917019a03ec65d8bd6998b14fc471806511823c1c3138b8d0faa246c0ba8f9b0e221c3c4074cb9981200a4497868912161a0c49d80950cae1b4c6608937196314fc6698e551971302618f8927005224bc04a8933181224ec6588d9b126e195c660c0290dde24ba658c31f124e24cc604893b00b6016402b8029125e1e4c24d86b303623b346cd8937041e07fc0ca890f128632c44898cb5122e2e8c60d4cb58f120ae420183049963016c02c80571d9a422c1c980291b0e24ba604c31f124e24cc23d8029125e1a6c604891317c2242a604ca93005224bc34d809518120c7c4938933121e250c02c805700b631ec834892a98f71e2404a855b1955243e2f78b7890f70ef47d4431f805224bc18f893b0d2e1a6c341893f121621ec187832d066e0c844878907122630d615a878f183b0314878487b863e24ec5498029125e1a0c499869b1216016460e890f03ca30d46258913039221ec3c389430fea24dc014892f012a016401e86610e121b2c11b8c698766361a43dc87b005224bc04a8a930cae1564038806f0ef60b5416680fa98970ad43c780c5067a0c2261ac029125e025454986570ab20654483801b03ea0724489878f012a32aa60ec31f12762a4c014892f0d360af4014892f012a302601e8c05836a195a549c0290df224ba18fc029125e025401e853f152624fc34f868512160c7c3ef891b19a61b4c53f431fa1c224cc485878100b20c7c4898c05056a0cfc0f290f1060a30741e482e10726302471a891a98130ad467d431fa1c2248c29f8c09120e227418f88e300ca230414e817d19a61d8c5db862922ae1c5438b8ee098131e04014892f012a01c403783570b5204143ef891b19a61b4c32b82d517dd3016187890b0f0215f402c891318960ad4198891b03ca43c460e8cfb05c12a4e3c98751180a1f8c5498c050da600a449780950f0e1ecc32b8559180f06541c9809500b2015c01e803b00b61dec1688ecd078e422c6548912980b1d44014892f00b2016c3ea8be51b0e2ff41de83ad0e9e245c3448f5097cb1f545f24a938a7e1d6c3b2870915262ff449b870d1711)) (q (ReplayFast.packedGroup 6 0x1e2444e82cd0d3224ec35086871266242c038806f223e016c03f80fd014e0bec2c185851fde31b4384844f1f3618642b0405b81ca247c03a806f0aca113c59484c280b32274014892f01ca247c01d869912761a1c49986a112160a741668b93012a01c4037803d16fe03142d3892301fa01fc2b2844f1809015e44e8029125e039448f803b0d3a1a6420a87b50fc500ee44e805b00b2015c1668ecd00ca00ec1948327127e2e1c483403b80ca01cc4a1803b228101ce0398be6807715f444e8029125e01cc49f805b00b2015c1668ecd01ca247c64b892300ca2e1c4838783082a00f401d87d1128637243d18b7d126e174c6c3892b078e2a9c326c55b162107663c4877a80e70764014892f012a01cc49d8a9317ca1942039c05b00b2015c1668ecd00e60b043a8864d113a1e4c03284150f121f8a326c065113a016c02c8057059a3b341ca8917057202543bd8393005224bc01e803b0ab6341c6c3823883b3039448f8029125e02545954073812a00a4497819517e61952032c89d082a016c02c8057059a3b34072891f005224bc04a807300e201bc48983110c9a29ac5da89231cda2ebc06785a7124e2eec0ec844f0aca158403f85dd17ca194c3698a931276019415f88c10c36187c2c180a701f60d8410d81bd2192238e20d87649183227467f9117084d019602d805900ae0b34766889d06222eec73688e300e601bc03288c105820e7c5fb8e5d1216086c0de90c907a6106467f8a4e97cb016c02c8057059a3b34014892f032a193c16741d980b6016402b82cd1d9a244c44e83110c9a24fc53580e5123e2ed44918baf0b4e249c5dd8e6d005224bc04a88e300ea01bc03288c10caa194426281950da62a4c23a82c103b224ec2c0839f0bba39742f6861b222e293c1e98424976b227402d805900ae0b3476689130622039448f8029125e0254237910b0caa11d40ca8d5f1e920b125d7c89d059a241c02d805900ae3b344898311005224bc04a808d185a065432a8b9d889e1592535c029125e039448f807500de3342408c89d00b6016402b82cd1d9a248c20a83610aca447c535464d9226227416680e5123e00a44978095192e1f7449d8b9d032a194c32689070b62447c1ae890b053a20445c989329023193448382cd005224bc072891f192e16c488f835d012a244c5ce81950ca633043ee805b00b21dfc3e8874d2015193648988110c9a249a408c0cf005224bc4898b9d032a227416680e5123e10546cb8c3110220d7a5cec89d005224bc02d805900ae0b3476680e5123e325c4918311175e174c4958b9d185a241a5cec89d005224bc3ee893b01ca247c64b82cd0b62447c1ae890b173a24cc61889270fa2250c1eb85ef0f461efc49b8cc118492ebe014892f00b6016402b82cd1d9a039448f8c9712462ebc5be8906975f00a449780e5123e325c491807500de16c454f84ca973b1f7449d889d053a016c02c8057059a3b341888fbe970f039448f8029125e246e3c1834b117d227648d889d127d246e48d80e5123e00a44978b8712161a845d78923176a2e725d7c029125e039448f8b8712161a8448d805b00b2015c1668ecd00e601bc3f0893b175e0c3c18b87d5043e244c4a181bd03be2c944994baf923600a449780e5123e2e1c48586a100b6016402b82cd1d9a0254039806f17ca0654110865506b2113c5d74be580b6016402b82cd1d9a00a449782c10726361c5f24bd783ce087a5cec0e5123e00a4497809516612e1e16681e9123600a44978c1b12863d4448b83ad17ad16362378578859b0b342c6893f173a242c5c3833312352e263c48304970f2ff40538b9d12162e244938b870b052ff62c6893f059a2e7448583211226316448b8b2f19912ed66608be4973b0b3418780e5123e00a4497807300de06c435082209713163449f82cd01ca247c19083371226241c2d38c28970f17bc5c4458d913a163448582cd176a0c6448942cd859a246c5c387d517392fd619c83fb06092e76014892f01ca247c343869900b2016c4a1874f0f462ff449b4b8781ca247c014892f170e250c2318029125e02545ce8650970f0b3460d4b7f81ca247c0148f4d125d2b3e1f082ec8adb01fc17042cd805224bc072891f0ada244c5bf82cd124e039448f807500de2fd43f3c48709890b3616687730ada244c014892f012a2e1c56789231806113c2b2807f0fce194c1728cc1076632ca3f3c029125e06c4327890b0f660e4c1d989170f4e3ef43f34c03805224bc04a86510caa2a4c66081b1127624dc48587a3053a250c5c9878512652b3e5c382cd0ee215b44898029125e039448f846f159e15e42d6807f120e2fe60be906e859b2e1c072891f00ea01bc5fa84c508ea0b342c04bf5805224bc5f9c0e519992e1e2b68913005224bc072891f16ff1a8434c8687121624ec499829d17261ecc1c983b31f7a245a326cd6719b515b615a864d224a1e244a18b9d0ad919364918029125e039448f809516fe1a8434c8687121624ec499829d172615b45c3864d17e63da432b456d8f1215b44a14b938da6330464f875c8c9b249c5da8029125e039448f868712661a84485869912760a7415a80590c9a07945fc833d21e22e4c5fa4bf9924e241c2db8f4718da0f24831858497eb0ad4170830507260f2420f4bf3856a0b8c172833d072622ec4834b87812a) (ReplayFast.packedGroup 6 0x45fe52982ec9ae7011c26d8d72980f0ec4603517d82ca057c1c8517b82be03328bcc1051b2a36b28bbc699166134fe2ad8d3ea2eb0f741ef8a4ea2e706c41a682e6a2e3071c819c7210cc13a4e15b9032958f072433085171d260bc4176843708fe053c563516f8aa637628b6cc2f0af145ae397873100ad45a622f84c509f61132805c0470772402a8b3c7390f9d459631586770d021a240f151638c621ce458f51618aaa168c87c515f835a0b9a8aecc8d0b2e125c0618056a02f05ec0be9016a2b71ff400e515990b20a7a8a8c86f07d93b1e04d8ec697272e4c212514f8d0219ec31586b4a29b18ac34486789c6b0ccc71a506b891e41aa8a5c28703c5451621e84c49d9718ac765514382c60ae41c88cb304aa08e28a0d14121eb1f1c30681e121ea1ddc69250f583c243d28a0d1410f9e30c487f849520754506204840b0f921254319910b06021a0289fc3a1084d44e62e98b7ca26f0d0c18151318fa6288a895c85f167144a60ed830ca24b10242058056a2471f544e8512183b60c0a88fc57901ce15c288dc6950912296a88bc3472205442e02b84912075441e34a81df091e296c87a5103881644060608302a1ff031c83150f5a0ba418c879c6331a494176205905c948f18ac52350ef9106201a876c3411ac543ae1f7838aa1cf05a4295828b00ad43661fc83f700ad433631986808107020c48f50bf8e7a1cec02b50b99086201a33ac0c700ba19d481d50b78fa62812858c4e315c542be15a833b1a1942b615a833b1ac502fe03b80bea1570e6479650a9901e429e3fd8020a143087c10e82590561427e39f87cea1330ad419d8a66a10b01040db5083866e006c06e5077866e006c0fa506b8d2a19ea831c7430e8a015a81dc60d206315642ce50258b0227fa808c2370d993d7e7f48f5ea01b0d0c582500b812e0b82802c3b314f60b8404b8b1a9ac7077c3c683088b37358c2cd43b987760ee40234fdb9fb6172a7f5c55316ea3f6e2e4811909b6011a7dcc7750da222f402d4fa78f0216846444d31876a34c27d2c6a90b560d243d04f999f2a253418e89489f2b0cd4191899a9f17256c19a89d29ed31eac3d489b896ab174c5aa4f498f1a10246184f33853a3d1a77bc7ad136d3b8657c87b29d9b0e3c0b0811e87571de404e82e487530eac1d480469d971a1c02c4e8b8f663a261db8e53876a011a723c9fd0f4a2822719c7a9140537f60598f9698830b7c62082e49bc30fbc1824b85931e27cc4ba8959170a278a6eac24d223537261249024985330a44c84c6d870a31b2014c02921e5371e01490e69b5f00a48764d9f805243ba6cbc0291f492be60148af88de700a43794d8180523a2237dc0290df535ce0148d729a0700a46814b1b80522c6a574c02915d12ad60148ab4955b00a45564ab780522ada012c0290049009e0148026956300a455840478052011a52fc02914bd29f60148a7c9af70b04162863f025e13d44034d79834e18f412682c09abf1a3439a848d0cf5307e1a38c1e9a831ba43664d19813604fc7d487790ae9341e1a38e3299f709841724a8780522a1a672c89d14ed336e499830c99ab1dd4668c5050af1333601481b11f3a195428290ec999328c41eb89d4998b1dc475843b180520ec2131c26304c20b9a660c097069e36ba65dc02914be1b2a65cc5930b3a169c0644aa38052156c5518046927700a43c683090cfa24ec33c4cb7880a0e2414287ce996705a46bd4cb188f214cc2544cad8cfa36c414481e2994f0f5c3df4c9f85363cca64bcc6d0d99324e1e58c83863a320a636c283046d31663bf9010986f137c11c410b94ee2a0c042810b00f92b2634a8ac898631d143e74c298f46265a604c16918113096341867898371e944cb4c178d0e19e2604c1610b95301e08c838e980b0c8c4bf4c038f4626425fec5d3130d2fde011821697e71eac4c04be78392073c0d4453b8a76114c2524be58982131401185b68a93146c2a44bb58f4e260217ac3e105e92ebe7a88980972705d47964b8784be0e225bfc9970fae264a5aac5e50c412ca64dd81a512cd2c7622a8c9295770a0c3684a93932642fc4c74a6b8a3613ec2a54a6783b60c124a1c08d064e342249fc189031604f4011810084fb09f410f493b82ca2ac249bc023044124ce14480568c1b00a4306492f86564032493c315151d1d2636e8faa859b1dbc166467f805204e4023467b8cfe19ea3a3c74700c21d22491ce091bf9247e0069076922f00345334913802e3e9a485c0151c8d241e15c8aba918301a477b48b191b2394a44ec32519c920462958dd4859b1dd46f140e58f1622c204ac73721b101d600b8f8a80e71e2c74540718efe367a037c739210901961a08fda80c70ae47ca405b850208da02ccb5500af00a4031403d92f6077c512403b963a00a644e8415059a039448f8029125e025401d869d0d421a64343893f121637cc49d8933053a2e4c01e8913039207cc0ca8657089e11bc25c8810807b2274014892f01ca247c01d869912761a1c49986a112160a745c9803d120e2f1c45d403d913a00a449780e5123e00ec34c893b0d0e24cc350890b053a0b345c98095007a015c491846f1809015e014892f01ca247c01d889d0d3224ec34389330d42242c14e82cd1726025401e80570972301202bc059124e1574014892f01ca247c01d80571286))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb45d980570c2e46448d3878f24a6341c053930525e1469e2f18a37235a25044708903145a27ec50f899713b2469c8628749033e47ae4038f71058546b651b87a31322236c4e989a907ae46b48f54bb38bc618048f689eb1766289a982c7a326014c0e4a18958a60326444fa89d31286256a976c43d0ab6173c08c92eca5ff119c97652fd8d6a4bee3c2926aa5f30e4c13252f7935a0f5c4eb52e3845e4b8c1324a4194824bd618e832112d14bce2ad8f1d209249dc02b524786fe1b3a8eecc0d12ed46fe8bd918701fa47748df924716ee256c3f28956a5e3265c4fd8b7712c14bbe4d483d713a54bb69738046a5d728ac50c899112ee26a40d2908aa5d3149c2958680a5cf0ed43d952e59ed6259263fca2713d628244d78c7f12c14b8e0ff828c999333244d552e193a20f5c4d352dfa51e2682609ca2913a6304c4bb52dd856e0e9c8d752db85ca03e416f4bc3856e0e9c7c88bc2a5b31b2493b874ea5674acc065461380c2184a96bc55324c615d296ac71315554b4e0f08304a5a32714513897d13b222dc4d752cf92c64b36555897ea597154c21e926298af49dc8248c56a5930ad419f8da2a58f0b9416f835701414b163bc92c38b9e3c7408e52c18f5627d295fc967137a2aac4cc4bb393f628242b0847b17654af65188a2d144e25f48e089aea5771e9c4df4e8f9d1e2712576c55715d94ace0b392b2a573465451952b782be167295ac7a713694ace0af85cca56310f46dc52af826e0472956c0990ae941262709048a55717bc4db52a9932e0ca44ec4e799cf22752953c2b506760b7a952c6190ec54a8e4e092a18f5628a294fd0910b9d4a765008c0112b14a6e5018c0112b54a663d589b6848f1d8c123875aa52f27446098974a52b26744d589a71352366c4d05293840210e2948c47b17c142ee4db89a113960f2c85d528f933a2de44d3528d8f861dea8ead1d513014a2e31f863b0dc242e685c81a8a51327541e589aaa4fb49f44cf52878aca04c42b051dfa3be25ca942c0b712254a0e5049281935e49fe6008960a40b48144cc527d8796272293dcc011299491e92389f0a4f31e8c4d452778d920a143675275862e0cbc4a452738f4e26ea938c7a7138149be3d389bc84631d0411886caa2cf1e148b3526d80ae076c182830d068e032a935c74503ba1a02934c1ad05bd499e170820f05c949964d883d71331498e2e4925b0b9d49864d989b716f226f292fc7790ee20c34182833d1b6949768b78f3d24b7058c8e752598f4e270a92bc1e1061949563c78598a4a71e3c8944a37946e28f44bf525193760f444e7524f8796273a926d24d0e261c34510524d94461c74514524b85721e0c3bd52498ac227c44fb92478fca27d2922c78b0b25486e202921aa487269418b898ca4830ae464d523f84661b3a91ec5ef140548ee7c6859aa37b180c8de4c97856e325a91cd1d304661b2c36784e10e9d0e161c285d0a46f0c8454552358f1232aa919c9db185627da918c9fb245f265c916cb7d12c148ae0b4878b0c0200ec02b828b0d0148a63d189faa44f0b9416f833d0141485602f9214a44b0cec17151cba396264a8dcc2b52371488e4da92218f4e27ea90fc33d05bd487619e82e2a437181c02b4dab9be636ac4eb521987720b8290bc1df0d0148560308412992f0ec4172437986f2325a8f3c6c90d9a1dd41c285ce9bd3154c7714c97a3ce10f48e88c9700ae156c2e484411021325e1458de9192d484e3d983b5076e119c0235211945a27ac5188a271b362822907c59d0b2616a47c64ea59d4a265a906c9bd0e262702905c9c324131e9c51950bb934242ec4b752078f4e26da759ceb3118548164db8c011295480e4e589c713a2366c4ea52019ea227128ffc7a313a547f6030840ca3f7156c77142e3856a0b8a8fccb29130147de4d78317132d47d64dd87a7143d47ce4df89bb0fca27028f8c35305c1479e8f38379887a156c1bc51ed8f4646d64f291b51441476e349877f201146b67bc91ed23b61efc3d191ad13ea274c31d81a723df39b472b51ed8026287c4fd8a2d13b218fc3a490c5033e2e3453780770ac928f651e89ad0622275a51eca37147947ae8f587a305de26a28f5c2ef135d47a615a8b569553181c55451e7887a156c2e487cb23c347848f2c7a723c71e8c4df51e19b86271225bc4b70a0211ca8efc29d139d477650389ad1802257a8edc63f235a1efa1bcc7b306f2173a8ecca1f145a1f9451851d78f4628a28eac9c3136a2ddc4a551d385160a0c36551d182d205842e651cf827204728e6c63b1375472e4c789891322366c4c251c98aae1e3c2c951c793861eac51551c58202040c09e80a4a38727044ea89931d2225728e0c70b155546fe4fb8993175a25728dec557191946ee57487b2a3730ee48dbc33905bd46d65bc8a02a36710a43d951b1834a25da8d7c34f1f5146b650c871d142d46ae3d18a2aa3531e8c4e9899117be256a8d2d1a5132d469e31f8a1ea34b25f46068a1ea3470d5416f51a18bde27fa8cfc5ef1401467651885ef14090d461a88a08a3371e8c5105199944611ec4f351978f4628628cac5ef140d464e4bc8a1b187a264a8c8ca2b0f4628ca8c7c7b3075a1f8a8c6c7910ef5462e16f82e506a602828c4c9ff140a1f945015187932626443f2898ca30b0edc0235183856e3bb28c0c78b0b31) (ReplayFast.packedGroup 6 0x2f2415c9185070a0ffc2008775264d2f264bd89d7144a26b497b8bc8a713155c1bc88a2870b10041ff805709c21cbc1c286cc97d700e453b889517d54e1e3918ff897d7293c2a08beaa65b15043104d37949e15040ba8624914718d4271932c8dd736bc3588d3711461bac2a986e906f21ecc9b98571200616b486053698f1e41128a3c01f03f11bae37584db225b151c23585069e7f01a40358424914734dc35b8daf0d621d44451893111b225d450b89f30dd20de49c28dfb26d2263c0d2832d187a0b041268d7a91473cfc6d78d370d621ba41bc938511461e9c4dd8f779d1244b2451c6e906f24e14451896d1bf64da44b18f770fc225a27bbc90911ce231437486b70ea243141948d7910162294371863b0c7a245c0438bc70585228e3748379270a1adc3a888a3124223449b48987234e3ddc61e8333058222748a3863ea6d31ba49b948a38dd21adc3a88dfb1c12228c9b453818a16197a9b4c75126e61f8456d8df3130635e40d28d7b1879228e9bc93711bf62b6c3d386b70666228c862936907920f5c9c053858dd2136c9c1c5470a0d4e069b9898112fe0ae48c2d30f1a6246129b9cd970f65223e4478540a6d31e9c3df91ef0e464da2987c38b071204649b94f3f9b5e34dc35885e31e7e467c2ab930f24dd3cfe2f18f3f0bde25bc2ab930f26ef1e9c4b34f3fa6ee0ccc19083370fc23cfa9bfc17d229218a4276863aa6ef1ba49bb806926fb01ac3f090a512314dde9bc9371093617bc2f985f51902220c23f93769e7f178c4cd894d0bde3cfc4e5537b814e036a5b5c63516d54de60e387250cc14dde3db865ea6eb13dc31d53738466011a9b8c017002a198a987c6e9261e3f6a9b7c4db0a0d4db608990209a6f34dc3d187690f4e29ec4df536b889e30cc1bc536994ee0e947388a4ea6cf094c0db51ef9baa22d20e1c1c308fe198a7b8ce5d1d0b05ec31445138a26134269bcdaf0ea21e8c49a88fd11b62864510899112ee30f40d2832d0da60de469b89f511461f844e94d7b865a1b8c452880b011e0b12451c1a5065a18fc61e84f51d0a35ec39188a307b637548f748a3865a203c4518d790dc535ee0d2832d187a3c8444e8d7b1ee20b1269bd0030f6601fc69b5365811e0e841645335a00616b4776532f92e62aac4d252bd86660cd44a24dafa65e19246d792bd0c5a1bbc99a86571c3a48040d78ae309b646ea99ec6d30eb54af68f0932f1b5e1f845188a27145a1c2c99a86d315f2046445092bd0d421d6c29f89ea9b5f4cbc519864913b236bc31686ef266a195c4e281951c3a2e8c4cb4dafa65e4cf435089eb144e28b46d78a310e16478499a935d8da62ef299ed32f13b236bc518897d053a289c516870b0eba1b4c99e4e1d9c3a361a997c64926ba1bbc3168daf265d387612f86ef0c5a38746cb535da6ba47829b1c30f26ae376a7cfc2b71f3d4d7699a8daf0dde1b4c9ae86a1249a1e8c9b0ca2926bf2ef44f2535da66a2be408c8daf0dde1b4c926935d11421e8c8ff8a2917f625da9aed24d0f464d6e4bb89a926b32aac5104daf8c921be499a8daf26b218b432b81b315c6361c26d8d96a6b31be499ed33523c136be37c93350c92478437c862d267a195a522c5ad14891bce0d8862d0de6195a378c64b0de236ba9abc09705cd29162a98a44a6ab16742588596952f1b4c54b5353930a0c5c4ce5351930e0c5c4cf52ed8aae4bb29a7c553013a15e29a6c08112154d2e1968337128d4d263c7862f195519263248378a68f0ea487553459fb617343bc86c5071d43ae15c90eaa5ef4bdc51953439552015a9a0c405267f101c02b4aa989ba2aa299ec62d0d361d9c45c86caa66b4cd48c7533b8f46280a99cc3f307e2015a99ac62f26694cde2b189faa3db47b491ec7a324794cd634d83790cae29ec0da825f0f654cce316932f8ab64cba998c4e325b14cbe271844d0d9214a496c532d890e1132995c55b0b96172408c84d7008d4ca62a98579212e15c2805c34f20154c9e8258056970f2e1c0da513787de44da992c5710af2026c2dc532389ba015a990cc55071e0a0c11c531f8ab6015c08d85d0a63b27ac8168a30a637465c50f52279b2e489a6e7cdcf1d1d4c664b78a011556268298bc53f13b54c561d882b7258d4c4e08d8056a62325b40e4899ea61f08cc536530d8d0a1a44239530b87520e32984c96d13ea27c47b58986a60f26cc4b589e3133a22dc4e35305850a0a0483f52ff9b3627ca97cc175149d2a861da8aa0a5e30ad491352ed8f1e32aa1bcc55b087a11041bc87958f66173c78e879525c70df4848526b8c02181402b52538a561d32927c2b70ef5480e90189d2a37f27944bb8991171627d21bcc43d0ab6172421e855b06f2173c78e90910f6546b64cf880512a13bc692789ba976747948ec44bb8f1a3bc21bcc43d0ab6173c08c8a7b1ca6029497f844125e63c742f1843b06f2113c5d986070c06015c3e991ad0f0a1d143ea926b0d023eb435a81b9050209ec0f084b90976117c8df92f9008d46b63e986ab0d5a117c02383b505461f1c9714bb39766463a72ac6d51ca92ece21e855b0b9e046497f8a7b08824bcc2278bb30d1e1ecc1c991a50ab649043d192eaa34f261c0d2896c9ca71ecc2328e5297671d4421e855b0b9e046497f8a7b08824bcc78e8379089e4bb4273845f08ca1ac43d9839306fa)) (q (ReplayFast.packedGroup 6 0x34ae4c0832f1295312662491ab1892070c8f38995127a24046d786ab1fd634ac5038d450da61bd452f8125203216b44fc87a7138604649a389ad0c76418631e8917016e348280ccfeb189234ac6a28a5f030a1bdc01486d3140e36bc0e186ad0d5646541ac8023020a040c09c87a70b02270c31d8475268a113c261851d02ce185a6a2c1c30f4e463c4e14d2b9b5e070c35686ab1fd60d6401185570b4e34ac0e18daf27121aaa624cdaf03861ab43558feb23ce31244c7919b06b2351425e85ad0972169c4f9919f1402160c05393a90da61bd452f8125030a35c403f81390aca23ec49887a70c7a26f448b9347016e269a6a2c359004635148cf8a0126d6160c0538581020611d40b690609a8b0d640118557271234ae37a8a5f030a0414081813915fa4062624cdaf03861ab47f583590d56008c9d38c490da63512624cc491fd61ecc1d691e098934e9c6d781c30d5a1aac7f583590046312425e84b9164a06f469586d327531ecc9b78ae89a571c4c695863c989336bc0e186ab1fd631241d68ae9078200a426d83790a0e150c96c8775258531269d38daf03861ab435580230f661b4c62450198a96173c2e5843d20314e9e6d781c30d5a1aac7f591e723ae0d649d383ad15d200a426d83790a0e12f42a192d90eea498c21a8d84a74f237449c93a72752169c8ce8a050b06197c23e87a7014e270433081bd153a44dc4d553a9a74e0d6401187b30dea297c0c28105020604e4053936b0cbe348423a8a0509862bf42a553a7932623fc46e89390e461c949d385ad0b4e27dc5028dfb1a421ecc3698a5f0c7a18ec09281a7122e29dc05a8a4ea74f264c1ac80230f66297c0c28103014e34845028c1f0f7229c44d553a58b5a15c26eec5531bb94e8e2f78ca698931c4c3ad852f0e264dac62453a194be1eca9c7c9d10652263a9c2d19f0f7d479e6d781c30d5a3fac1de834d23ce2e863d98ba123df20648f051e79fd60ef46d781c30d5a47261a687b30da618f40ca82df0ef246961de82e7077a1ecc37a8a5f0dee1bac89dc4e324c51bae08c8d7f0dd541d63d991f1012e297a7f5c1c30fc53b1e89d8d7b888e472269bc8bd1fd52f262308ec694e30c5c17748a38ee634f2358c7a7129514562ab88a286f704648c541c38fc20dec51981c30aa634dc1c9876906f214544cb92a922d914560e1876906f2400c2a9851526e6135c93141c386f627640e186a713d641d42f18daf143e240c470894113f6115455c8b7b218a38f41258b8d0d62265c0cf8a710ac91ac66d7837b143e070c35389eb13f641d45bd87510bc638f455c824b11c225044ec90c51016229437186b70a2a47820e1c7e106f636bc51990750d62126c4be85e3143e289c481894113b20ccc9b581c30aba154c2bc8d370ae201fc1c985ad12c205f484988bb1dea189c07080db029e09b40f881ef0c7e19842878e4308b1070e1bd81c323ce48020e1c37b13b236bc51986b112fa0ccc4fd8a1f144e4dac24d88e112821d4428a8997234a069461e938f09ea0ae40e186b7270a35ec1e491ee838728cc4be83331792070a9c2d385230941d63f09074a71f287c4be8a27120623844a0938ea1f316b487c539f88ea198a9c7c9af158e36fa83ac37b1b5e287c69b939f072628cc9d089972552363c161897d00fe4dac80186a713d623844a0875113f6478435b90750bba4e3a9d0d39f23cf479c8f0539f9a6e4d961db83b5154541d64fd89c513b2265c1ca939e9fa32a344f54d378ed21eca5e4c997143e25f48d281a51fa1070e5168a1f17a6265c3a4890311c225043a881c28a2b1da453d41c39cfe2a344f586a712fa06948b8851526ca2e3453b907510fe29bc4488d370be2070a28ac71f0cbe14545e4539f932e4aa454682c113d60694353897ca73b0a0c1c5539b823a17329cbc22f07114bde727859c870b0d340d6821686f70dec8d58daf06f60e1497b919723c21a9c9cb85530fc21da41bc8a7b0f660e4c3d189d313224e66194916ca72f1d442f1876b0f462b6c49a89f515722dec1259396a5ef0dec6d7919706f64bdc8f053979c7a1b8c54688a50bbe202a9c8c5530ae14bde1c286a706f64bdc2a98b750b92046421e87690ae2400c53d809f0b4647b297bc6a70ea21dac3d18adb126a27d455c8b7b04964bdc2ef85dd1cad4bde3b587a3151a27d23b5c7a313c90dee1bd876b24b1479e374837925ee4dca1bdd393070a36bc1bd92730ed71ba41bc92f71eed0dee374837906f6154c3f087b320060e4c3b5814126de4dcc02383b5176a1e9c8b6832913610dee35b86a70ea20dec3d388cb27210dee8f387bf07921d9c374837b230a34c40219396a3cf1c248f38043008a4e5e31a8d72a3cf1ba41bd918509c6479a9c7ca8d16f62ae42ef938e86f71ddc365837b0f6548fe1da8233247e1ddc1c75395872a0ca420f53938bc634fa9c8c9b3136a245422a8ab9151a2dec94384f7271f092c72b50438f1e410a97bc4db25ed4e360368067124a11ec254538b83b6015a993c3af035a0adc16f52f78ed6141a661c195198542c631a90b0980f007425546eb856e301c02343858ed21bac1c291aa97934314397c62114ee142c4488d36870b1f8437592591b5e1ac43758379270a4dcc4ca838517920ae48c2816907fe015c270872f23cd0e163758daf0d620de49c29373132a) (ReplayFast.packedGroup 6 0x28dc15e87d50b9617246a293e7099a4fbc1208c830f563a864e9831d1351320e12087ab143228a4510893511b627d44e989a91d420f2c9438dfb05da073c9454241937626f44e089bf0daa1f94633870b1906090435e53ef9dc6400c9f6d0f900fe4d567cc90eb0f564d529f5d09312b94f7e500870b14094d564d88999136e2fe44a54ea1801e288449a88fd13a6280c9eb89a89907003c4dd88ed137a270448a89b5137e26644db86d50e1630648f38a7315963a8454e85f10b0528de96186ad03d234fc35581c31dc6172c3ea8107266a4f9c51b8d4527be0e4c3d986d3190626ec4c08999136e4d5431e82bf016e01f29efca37190626d44c091f327be4c2e2af82c299071eac98589d313520f2c64153e987964f763d589a8a6ab26ec47689c1122a26d44df898113621b549ee4d458b961e1c9aa8d3b1c9e35149f153e7a7b64f96848811d27c70c2c3d951fd80be47f29f0c78908121f3a985c7ab132134ee3c3930b1a754f7e4dd88ed138224544da89bf130226c436a8e7f27bb39b474e53db8f12102c3e74803931a2a4c4018992a66b4cd49c853d9933e25fc5be8948a75b4dcc26d86c8a6eb13cc9ba4c83872a4e54641826906e9320e59f8f3f190637249ec898d131e23a44c3898912fe37ec5658fe7275a0bba9eccdc91e7e4e541ca842105860dd4094818f0456215c42a88511016210c42c81ab05421b7c31d845713e623cc4f6899f27af2b2c6494c839e7e2e8c4c788e9131225fc5658c82a7ab0ad454053d3835a4a9a9e8c9d5072a264a9e7ca2912ee3e6c4e953cd867a032a9e5c62f0cae047402081b4a79314a4292844ca78f017c02e874aa78b26f44e089b3136e366c4df53c384a629b29e0ca530cc54afe95f89bd13821c2c4df415b82b6059408153bf811a3f3a90cc34d24314ef61548438a77737a47f553b1a7622892957c157255d4ee698882ed133d4ede1998ba31cb639cc0cb8e80a76b2dd48018161239d3fae7f58b74a76718b48e986cb211a195a69bc4e11a6d4ec645b89aca75f1e1c69d538d92624e3448e53ad817229e29d5c6dd11694dae9b589e0a7132a7433150418f1241029c2c9cf13fe26945fc8956a1d743ac501536b942e2de44ff53478f5649829a2c9f313da29844ed530b8c064bce0b281611dbe1742961c7d3038546562af863ea1d7274c4ad8bf913513b7e3c38ede9fd7473c8014faf8c6a138c9794daf8aa644ec2bc4d158ee60b8257ec35315fa04025d0c773012e47c25b5c353020a2bf610882e68fd7156c5b541c383862bf45188daf143e289c35681e90d563fac20a8d15145a3ebc4fd855317424d1c18590eb0fca113c3f550eb8aa616b42b8844f23b12e8657e8daf03861ab47f58d15143e0ef41a68ba09f5f28c4516870b143e1b5448188e11282319c8f3875d14e6090c14f818d10b2216c53788411cba39fc0d44d159fd6105457e8daf143e289c0e18a31120623844a086ab09361ab40f485bd0d6e43ac4cb91950da6297c09292c313f6154c985863d034e479c9b583eb0af23bb45ba8faf0c2e0514796875b0eca1c5468a530b81323772961c63d033e069c31d8e9d08ae29dc01c884b10b6220440a91e7053e1d743b287151e5a043481080b50166128e23f84a2a3cf1c5c330826b0eb9472616291ab8c7215928cfc1cd0cc1248e491858286df1c5c3a9836f149d43ae7f58afd1b5e287c0e186ad077a4722830c849101e2eec0e94fd7810e245a601d26320052bf66d78afd1806465a6bfc2450486422a601cafd1b5e070c50b8a1b0e261f8c6018a5f0dee1bd47eb87bf0f4e0f244dd918502321de46bf930a9faf178c8d085571fb649ca601cdaf03862bf43d3918f13752bf66018afd2355312626685ce95fb300c0e18c4912be465452f86f70fc600a457e4ef382322c2257ed25902324d1487585e3135a2bf46008a0695fb155c57e85cf26723f5a74ec63d122e18ea601cc032336479c601898f189225640e18a231b5e1aac9a386d314be04945c08e9d13e641843ae936b1de60fac1369384a0c3300c0e193471b5e1aac8f38c49131e256451186d317023a744f98a5f024a1c6c779c98f1702236447d863d26d618ec0d383eb2006467c7768b751f5e185c0a28f2d1de622c274ec6f714be0cbc51188d911f624c404690730f4e26f453e8119268a1f8c2f190eb134e313c8038b77185a092474e4c039b5e070c35686ab0936479c62493470da607a49c48c0323ae4b0c2ae9060a74f15d49d39390a0c341843d1803512b618ec19781790112038422c80212753200443e52c383d2418496185df1a954e9e776916ea71336bc0e186ad0d56126c8f393470da607a452f812527124e9c830c71315b618f431d8f630eba1d6c7729371165a2c940cf81a704d614dc01c880b10fa2214427845908fe41840e953a7838636bc35586ad03d2479c62493470da6297c092938926d618ec9d3855320060fac776814116ea3ebc2e786170d8a3f2c93853a78da6257431e81a7065e23fc46e893914be04944fb927108ae245c1b5880b1f0a219c3f1841507454e264c98ea7121a231c31e875d1cce2c941218d1b21714d1e0e19195231e4782961cc0325862df46a552c38f46256a8cac3791b5e070c35591950086136c9b7854325b21dd48c792c2a32b070c80cd1bb0fc535162ab90910b95))) (q (q (ReplayFast.packedGroup 6 0x196ca07521b8f1a4b4a885c169243540ee3c3903aa20f1e1c885505d8f12441a60bc62b182d3b6e3c3905c9a0f1e3c6834c318f0a30c2564c78b1591373e1968eda8a270dac6e744eb89d6144a51ec2bd147947a619c91e8948f1e345234fa58f063e9261bc061186d437627584d082af055c86e458f8b1e36d2a49ca77171a293c8cf8a6ea9230d6449b548f9dca116aa46c24304962e9c30e8764a9173a0c640819d0fd939c61e78e70a9132e8c0ca8329072a0b0c047808711ea2494469947913fe3a5c3d58a02a8f335e4a3c548780d201ac21354858c5e195274bc6ef1d2d520e2f8948182ea188a8cfc717233d51ee517839513f224f448088df143a51ec04382c2a8ff479c741547d8e2e40f4330547b872a0b040d39479833e29a436f8e9ca8ef1c545275475945e24f44808a1d0daa3a72167c195059d1c961ec87250f7d51ce6fd8d7915962e3440794718e4251be0e88660a8db1e8c4ec54539a7e514a9a2d34524e551ae31694698dde1944a228652a8cf18b43778651089e1e9c4da894b175a26028e1d1c31381519631686ef1c3a194aa31c9d9138a2f2c4d7543586ba50d2a30c43d0d9d517e50b8a2314422e5c4f154358b621e843b885c914d650d282ac47520a95176a0e85ca9c4728144ae919d1c454a7694e89a6a8b713fc383545993f651544e2545793a62e5c4e351c393aa0f448e1545592c2265ca2389d896b71e045ad54538fa24782a28c961132e3a444ec544fa84a27aa497c92f143d51364db89c51296359c4cc544b8c5a32aaa24c43d1e29502e317940aa88f0e547b75445887a510e93b908d0d9d51068fe87cea87f10f4328543d8c5e1942a1dc94d07962522a1cc35d117d2f2e18d8bcaa86b10f422184c0a85711d429784c0a0a70654829541d82720282a0ac35d0f41502654c82e0a80f244c2c0490f897e03ea115c22b121e154c3cd8575259615c2487c22b0fa2243a9ffc9ff131225bc7b58a02a7f7263436a8990a667258c5fd8982921f08ac48791d18d2e19248f086ef2665243e1159409121d24be4cb897d125e2582487c22b121e1aa4352942f27fe5052487d3fb121e08ac8e894350fbe50729fdc22b0f06501c9fd5403939e26ec4c68a1f1e12255a9fdd1f504564fec3549403285e50ac9a2c713268a50dc22a853f1c92481aa1bc7a713654feea018751121e08ac357904f0f06155c2d293faa09f47d482794359ea226f2827c75124461f7c5d78f512402232c48a89b711da259c4d887130bde160423e904f07261ecc36993f2a09f0a7419294350bbe17748275435853a0c942f78561218a115c827cc3d083e1b84827543388ae50c640387ff228d500e11591d10d4a50528e8c22b23a21a8ca0a51d184561f74357490f8456243ca0186a923a2507ca175403a80650ba487c90f285f26f4a16c7a7144d507ea0f93ffa3ea4ffca15ca0913d627eca12c47b16394ffe38987a7136e29844d951d1a82e08aa487d1e1280650948fa822b06aa1aa48e887a7136e243c4d951d1856a28244f589fb08f616149ff80a71b2e0f1457f84db23a150a69b79372a84f1c4c4e38a61139550961158783280d47468e8939a84c702841315403a8064782a11cd211405508636a8bfaa83f1f74a0a540384561f743ef941528065076a0d89c512ce4b544cc541b8f4e4b42a0cd10300ad505e3c085570b961724221920ea82b49c45185413850e079aa08ca1b0e26287aa07d24d0e1628b2a06c2b521e1502e2ad9234a8131e04a03c79b27f9501622a89eaa807156ca0042e3832a01fc17154018f064f529ffc2df032a2ae29fec55727f7164c9fcc4430b914fde1898994a7b706bc13253cb944a1c2c5308a06a5871b5c5c6422b84564a8669f91c6a37b1eac4e14fd78ac630260478fd695fb211c0d44241816e0bba115c55b03864b0c69f82410faa08ac9e38afd0b9646f48488c09056a4f6a8ded2c31a7e08ac9e381c30482172c57e86490e121f549e586d327e646f49508bfb27eb1eac4e953f39382259c5fd89b0a7e31eac76f53e593222e8c4e951bd8f5625da76fc9b5130226c44a1894a95fb4b0c69f82410c9208ac9e38feb0e121a842e585c90a4a1d2c499827f15fa42449e287b30da61eac9b04afd8d42070c2e484430b963b7c8de8e4f0b7603bc076813b042e192c3d9422b83864b0c69f822b15fa4f92604c7b315f2192c6044b03a0064d3c57c8b030f654f963ea93dba57e1eac8e753d3944627544d588b712f1473e51089d3135222dc4bb4d3b95f21ecc32b825f078d2bf60e185c927b64f4a115c1c30b96041c9618d3f048234ec3ea86490c6e07a435093e5045606c457e87cf0ede1dcc32b8af90f62302609c82e495fb1a8432492c30c6e070c3ea810703d208ac99285b322f60f2460491cf21222bf47cc93c50f5626a49f7ca03151e256a9f3c17d12b508ae90193c5252a0f2c11553e583d2041c3ea86370f124f6c3e791cf079208ac134c1b1244908ae9e291cb24060ca41ca8ba3272a37241ba87ab031e09a40d5822b10a220fa69dc1c30f0e34ec2e585c9239e3b7c9e98e4f1f1a04ec31787b30ef6110c32591bd057603bc17353d3a7c24c8a120c55b258634fc12093c727ca172a945c3c327a535164fb89d51326250c4ae4c83890e32e251bc9bb18ce2702120d2c30d5a07a469f86ab0386) (ReplayFast.packedGroup 6 0x24644ea8e790bde47444b490c70f7e30f43708f110bde160423e8a77284e4de45275427829e34828e8c8c3139627443ee89d50fa2276473c85ef284e1e4c12d87a30f7e274c1e49435129a30044cd878305720d248c2855b060e136c8e854678bbe3d6e0bc8622918752d43ee87d11186234c49288f51402282450287131eb6513e29f8bbd0dbe1b847b8c763052a4acc2fa85f3149e3dc485a52b3a89e189a7adc7dd1186281450087d114121c4ca5a879304b64acc9ff896f15563d6a959ca0913ba4acc5028a010e26519c0bd85df074218a429794b912a60c9c81a94baa9731aa401185b121ed519e50485f30bea281450087131cce23d449288d3216a1d8c3ae861d0dc23cb4a1a83d912a60c9c21252b3940a280450487130f26096c3d18ca714063d6ea3d89a0918752d43ee87d12566230c7ad8975034a289c2f790c511f6236486394670e361c6431e86e10ea622c4a56c1750c4d519e14e85ef20fa1efc3b18bfb07b21b847964f5b944e17bc8628f5b0a7e431c3138175289e1c6c38c88b105361b845e2544f8f7e106c3b14f5b944e1e4c12d89e30f462884a1a8959128602c44d38f2b28cd230e95994b50fa21e4c12d8f5d11862bcc7ad85ef0e264314852ce09193d3d6e7ae836b0b7a23844a0897d295a1adc7ad85ed0be2429438b92f99166293a742ce8514ed429614e8325187a1d8c369861d21493d6e7ae90c5289e1c5c38a8c3d1eb64a843a98a7725f2189aa27d0c5187a399c3708bcc918752d49598f5d0fa2230ca2785ef0e2643145bc8e09119e327a461d4b525663d743ee87d10f26096c1b585bd295a50d4a5c85ef0e2643147048c9f159a250c46154bb8eb618645be54b992c2250c058947b135d52b67ae92d31ec652b42f787a3218a236c64f54ada5a63d8c7338f5d11c228b436a94aca56752d43e887dd0f26096c9598979064a4674862893911ba28c43d18a29199230f46ea8e5709e213dc83c54b782fa3bd45f54cc9a8f63322959c7dd0fa252d48ce90c514621e8c51492b323321602959c7dd0fa246745118a310e4a23fc46e879304b6126c95987bf0e4650d44ae817d17be3bd41cf8beaa86b1aa4a509434a5671aa41e48cc90f060ae41a487a1230a0c1c2d884db256552d63ee87d10f26096c4f689f3296a27ea89fc17b227d52d64fb87130bde2724a59c7a313ea329ca3d899ea963022c2b154af852a1d72a56c75d0eb60a6c14a8537295a17c4862880b0072215c44684d10d7a064433054ad9e223cb2a0ac5b10d525052a55c05729531d0411a8635294f138c36850618cbe1984a51847d20c221d2a51ca611cce116264fc58108fa431c392907d101e327c5c6549589c63c72a3dc78328cf0ae45a35463a04e2e32904cc0905813c6e3b885ce84b7096c4e192090faa096c4e18f1b2411507e0d89220a7631bbc70e9465255f192432b52218442087413d81e69e37096c4e187ab14564e4c78d504f835a088410e82a303cd3c6e12d904f132a270c3d58a2b19be096c503904f132a270c5128b7913d21eac51589d7135a30044af93b112f634fc78d80971f5b297c7d74f1b80460d4c78d9075078a365c7d684db0ab635c48bd85ce9e371de46d980fb09c64abc2e74d27856a2d1a691c62d1e35096e3ef922128a6413c12d89b71302349c3e88613138a33dc6918afe9a4f26c4a2985e313321f744e087d1138a1c4c653425ba09e1f4412d8d27294d506e65d91e09a4f1f44a29861319ee3d3c57f80a71a4d474683685ce84b71f44a53825b0fa2506a12dd04f0fba1f447a7941f06aa514c30991d10362079c10c825b05620b7c12e87771f39507ea2987d1283e52843d3942da8c62582913ca9d14e5413e82789c3292a413c4e1922724122a1ca1687ab145608c631686ef046242c2a26c347224150b682789f9140e270c4eb9227144a0af490487d3288e257c2f190c5150e2de44f487ab145651ec3a0830f064a28f44bd87890812008c0ed83050eee138c45e86d1037609e410b5345943e1bbc5164f6f93b23dbc4b0504fa09e48864de87d12859413e3ef9227057a1f74910944d0fa2413c8e8946b23c1413e4e289c1268a528482754558e26329c4cc544d93820af43e88dbb138a5134a2a904f23a2519c8f154558f06271430983490ab6515402b840f0a46173c83683071ba6478aa2acf1d09c6478a910d2272442178c15e87d11ea25154a5094a3294f1e9c50454a5a07e0b1aa51c7a716f227aaa50c5b100461aa46f2861702ce05746b55455857a1e9ca2a4b978e162e5aa4fc44f0fd548863e892209c230c440df82c3033e3842a4ec3951ede36744a2549b9cfe3a72a4cc5030a95525e15481af29210b1e5c6880714de210c04382c3058e0c940d554958faa48229b1cdfb254229dc72e8f0ea5431b847d55227a8a64a828a0c78b2281450e15a9226a02f01a480b4cc182d2450a1ddc3bb198148fe37b923ea41f125490752d38ea24b4a8bfc2ef017202dc8bf509d864e42727eec17b1fb92fae7048bea9ceb3d8c73a46eb8dd6011a990c5532649497615b9320a2f349749c850178012405a8aec78b22b9450e02e9142a00b0adc80248bf917e45e2660c0411981295e2ad8a56a4574d8c6f8520f8c6648aa33ac781241d19ce3398674a81f0ca480f4d8183c23602451c77911450e161548384a5a7)) (q (ReplayFast.packedGroup 6 0xa0c14594a69a4f19346378cc928a61e042ab926b1af6349ca01945923863b1c6f192b49d8f1e9c4d84de38f4e232c4768915137a26cc389944e9af70314a26859905060a2c22184470da133263c08557289618b4377946b0c92195c53f825f1b0d31be7d1864d199235ec2d294bb18de52f498a4c6f9f4633243268d7b0b4a52ec92685a91bc65084326855719524934a2f8781282e3b1c637924d28ae509c4f3895d12f205f4198801b01bd515e51489e5205e25daa13c6d5172e2fec4b55417939e286c4b9902f13c14c56a0b864c9d8f515c4ea4de38f020d24533926b0aae32a422585c89af73e8c32687810aae378c6bd94b90bc61814064859908ea530c5138a3125a6197a6bdcde319923e8c326855719523b1c6bd82cd0b22509c98a5309a61227da98aca2713b24c5450f54278c9a49ac01285571952533ca13879d29a31104263542787fe509c0de87a3249a198451054cfa49a50862f194c70f4644f651489e517b6256a6bdc5571af632a2763c64d05721e041a48a6724d63b1a533c2b907fe299a6f1cfa3199219346f1931b227a289c4ec9315946225f451692d3284144f689e94d1299e0adc1d9931505bd53461ab94cfa636493497287a314422aac4bb54cd86220c644b152e592fe26a497289aaa99353244d44de39f463324326835d16b61aa46f194baa9971ecc2838e88a99326944d389ab172e2672a63c9d528ae273aa62d3fb1325530618882eea7fb26944d486d51355378e3268de30f024ff4a5ec5e3298552ee5138a1f146227ac5cb8a2c999318bc66450e38f464bba664c64d0aae32a466494bb297a16a405194c50c0a062c87194c0a98b155c3cd8e37087a174421d8674a97b52ec3268fa3297a178c2ab8ca90c6e5304a618a27146226bc4be91c12689530e9269279194e47faa60d2130f2b1e543d994bf89ae3a22a5ec78127f952ee32685571952332434f94bb0b52028ca0b86050316438c909d2130ca152ee34f85570f0232a46ca835d014652e4302818b0192166421d865121c72be43d890e2a973155c2c9859708863e342e854b584fe087aa50c3ff2141468e2828472a27b0ae43c080c5069643c27d1c64d0aae138c7d78fa314bd378e2d487810aae03146f1913ca337119c3284b479b264d9a561d29b0f464a02326c7df0fba1932375c4d109d62b0a326c7d10dd6466c3c9825b0c9a0adc1d98b470dd61e4c12d864d07660adc1aa91a305c206b492e932b283a178c30994a11b2648446ae924d07921efa5a3cb4702324b1c98ac1b704c229ea91cd24d0f7d2d1e15b925d071e0114020936726291bae3ee879304b6193415b86eb0efa2d1a375c63523361e4c12d864d056e0ecc37582df0f322d1a375c2b70dd606dc13092391a611bae0d68a7b0dea156c375547b8762011c08c925ca873151c2625411a38225128cdc64d0f26332412d4f2b856e0ec46cf82e10366025c0234cc998d20ecc461ca7b15f204647cf464d8fa2193450488c32676233e3778fae8c9b230c46787d113a21e4c12d8a270c9a1c243ee924d0c5a1bbc36484db1d15193651393a3134e3cac15c864d23351d8620f84250726187c3b087b2919f1e4c12d88c31992233a9b7c39f1e59332638487dd0fa24dbc518924d0c5a1bbc664536f8fa21c2431b870b0e264b4c9a2862d19931b24365843d046629fa467c8c3119e1f444ec87a30bde274c66491a196f2271a664c6ef0c5a1a746a94c9f84e208e2467c7d10f26096c46789970f464e8c4c8947b12fd233e53091a1193e230c3c9825b1992233c9d1897d13d62fec369869d287a41f62368e8a959b1b4c30f80d98f660e4c06c48cf8f2650444678acd0bde25f44b08bfb053a3bf445d4acd9ec6431483e832702fa250c3138ef500262b340578537216a1d7477e8426a0fb25144b0894917f61e8c3df92b305721b4c4ad83c90a5e4614236936e919f233c478896b13d6253c1928bfb053a17bc83e872502fa1d8c86291571e5950467b18637282250e45fd829d0bde1e8c83e8725218e1d8c29b8f5d00aa229444e86e4a3431f448d051d187a60a5421251a1a3a2230c3c9825b132e17bc3d187bf13220f5c31691a112fd33263ee8a31233a1e8c3df8cc91451474653091d0a96714fca5953a99282240c4708a31216a4c728e8c79304b6230c64f93a923a1509e3c182b906094ea63e88f5d019e07a49d494390bde348483e85811c121c9423e805510121984427882b03a6001405d53a98c6e0ba460c87dd2752159403f9427274627aa9d4cf5d1e222bcc9d485dd1c0e02dc690858320f6250451885f10c3252ce85a8762a7532bcc73f8e071fd23b9483c8a30a3a31f448e88b7d175a17740be8327011a07a431b93a901c147464b085ef194e4742a1cc9eb123626ba8e8d1d1129150d63fd8b8d003e06840fc542786ba50e401194a10b621dc42e5917b02014ea601093a908b5370623d8dc0a14f429c06f541192d6246c4b251d18ab618bc9254d238d2e348a64fc79304b627cc64f9411139247449bc54118e264de63e889faa3a317bca5951a18ab6492a64fc7dd13ed230e3ee87d11186243447488c7131e26244c38983131a264c4cb8ea70bde431464f48c38fba1f443c9825b1186287c50b89cf234250443d18ca7143251ec4d248c3a96a1f743e888c313a2272c4ec88cd11de) (ReplayFast.packedGroup 6 0x49042dc83870da6033c146828f05461c1c27392e3147253cca0c8a1b178a2782a79c9d5178a271aa0cce09167e1574a0c916d074253cc4f28bc5145153ce31d8749100e1ffc43c801d08b212a429f8794a833264c98fcbc513094b8e4f48bc5145d483e971941929de10f4907931ea8334b8c3c286070c1210eca96520f8f0a18cc90752e3a5c653bc990c5530b96172408d93229947060c65152e3a6421f4c97153218c12181c3c287d10c56513c32a94d9264206d45438ab503ba4532971c6090c0e1e14971950328314b8e1fa87d10aa618243c290030ae216e407c80f3150e18cca73877b29e6173c9718438a8331f442a993250c0e18243e885530b7a37442f187850f8e015c133863329ce19e4a6581dd0da623168c988c5139e274c4b48f6b1305231697a88c5283154c670c8976a5eb278470c8972918b1574a98897b12ca2314484897712c64bd48b687e5074213cc2f08899073e1fdaa98c29d178a30f44c25419aa6654d4a9894190346319aa9acc2b13c954ce61589e0aa632b6ca0c829d1c1218843118bfb178a143c29e817502f623c453c552f8c621ce4867543ba876252aa96c63329b154ae319877aaa53077433d55279aae2a1aa92c17d12ad548e3e781610ba2110c6d855218e865102a89d51319b1547e20492569e6b4d843ad875d2666477c7b58f34aa3b077c8505419985625aa7a4cf490e8619aca0c551b82fa252aa8cc43b175d545e836830caa2b288c6698974a5cb4b944d25513831204f42ba5511a9522a1aa5ac2bb1b6d47f602b8933296909f68fe840d007609f2a87c5ab162d543621e84410da1542e860838ca1af1cf486b4a598efe2962a84c1df069224ec68654e78a42539a986d41f261a0de2a83c73d0da1541617689aaaa07015c3a281e12a0318cc33c54ff92d606944c254fd86ae01c28c2c355230953ee0ee8e36a9f31d142448db0a9ef1f448ed54ef880a30c2a74c119097e062407e520f8e8653a28edd41f0c660e0e3ee8382993f16044d04b098a4e14ac33b43838ab6507ca77924b0706017408d8b090e9a483c64f91daa9eb515c4fd520fa9de0e0ca0f877f2612327e2218f1c8f2b16045024383a83e0e0c64f80570c2e125490794f50f2a0e34a7b8e888f2b507c2e38795089a4c36282930ca9ef135c2e74c9f8efe327aa7ac281050a3aa264fc617092a53621c8cc9f072153ce13f827b0cf153c614082850cf153be1c1941f0efe018497485270a5619dc349855b2496078a493c9ff134a249c4ab54ed9412265c4d7892712c12e2e5c58992a7ff4ffc5024b8b93ee286c4bc8b8b13cd46b68d689eca45b48b44fd46ed84661bb43654e7793ce1c344f2492f9cee287a1c1d41f0c6624bc1c1941ea9d70a2c3a643838ab61dfc3bd83830b9524be3ee892ea9d3124c33b54e788865362a70ca2929c2286252ac49314a924bea0f892f0aae172c319924b0ceb125433a492f925e537e030805f29bb156c99185c8a61319f433b82890e99484e3bf869303ba19f2553c73d00ad24bea0f8633283e1dfc497869129b924bea0f877f154e537c909855b1b5a507c3bf92410ef6172ca6d82b70f3604648bd879d014a040498491bf0f4624ba923d279135d46163d084b3043d2a9e5538779230a1bd426d87b3248e1732553c77b1fb62a9c37b87b2a9bf507c31994df283d53965be894ca9c72ef44ce54e1963a2792a6fc6930efe53762ad94db8b92172c221811b29b319f449986768a4314942908676a9af19e4294867ca0fb2a9408c8af920fa1942a24c6ef1d2e51243285213a83e1a14315932b0e0a484aa6ac62f0ef5534e02b94cf8692299aa5ec4d70a0d49ee4e5927b1335295e2318a569a4f1e0c69354b988c638daa2fc1e7214151664ff89e1142e26949488972a37f46fc50c54579fa2287aa2ac7710b95514e117932aa8a3513c32884ff008d29fe02284ff14fd513e32a82610ca1512e1ae8d94a8430324883541f8fa2505e3ef8b6aa807236c47e893514f14f4e46b88f9125a29e29d4c31518594e763c085a51aa14e2e1538de383b6087a5b5c7dd16d5355e9ce838e98df03246ab4baf8992131c280854a96d72dac5d78c6f1bc64b4298ad3d31381378e5d78c6f28a6178c6f14b6b975e31bca2985e30c9a1e045b585a5162e4c546f189c51d1e5142998c83f03554c563548b5b86ba2d6a8e1c63d0c7e1b4c2279428a27b1a7c1aa941e9af744f44e94b6b98de2daca298baf0bc6378c4ec8a3112c22f6c4f54b6b98de514c6e88baf0bc619343c085a906ba2d6c6ca91e11af6378c51889eb0a7e189c0b68fa314be1ec404b8b6a9f470de4a144de39d8e49bc93887a728a935ee6bd89c51d1e289c4fd89d911c2240c4a08a31135e27ac4cb8a1f0622378c38a83951ce6107c71e90c52169378e4f58a3106222ef436f8e73218a2b5c9d44d7b9d8e4ad493792710f4e1c4c46588ed122a26cca2789ba999326cc8178966975f31bc8f0864d0aae1e0466485a51a4e31bca2986011af64f546f194030c6a138c96c86d3175e3d4461e89669bc716943c08557018a355a6bdc62d0dde4cc2693c3491aa1332663794530bc619343c085571992349c9ea86af1af60d2c5ad4d7b9af624bc4fd4d7ba3863d444d889b317b6252a693c64d18de514c30286010f020d24693858b27160c241818777081e)))) (q (q (q (ReplayFast.packedGroup 6 0x144486e4f358aa615c480185ad1dda542a67dc63319a92e169b98d9719f508be07b84610aa603dc5c287c3045e1f54301900324c64fb415a844b0ef53ca627984ed0c4134de34a94f899ab12242264927934a3bc44934c0399f21eca5c2c22f0c1234dc5c24bf9a1224f8a5c2c0f720064ca40a093e2908f1ab401284c4845f08bc54348018c6615aa117c22f01ee29ec3d98e89076e11ac994422f880a180c07b849b0fa2154c2ae86d30616300c15e90f9056e1f546ae83b3160e34cc836822f05021f0c023830d0ef6139c7cc863319aa01fc87593850c7a20040ca81e9188120067cc8b851f3218ec31e845910fa20044238021167a2f9c5fc8a04967b252459e899a97f32f9c4ae8bf913a92f9e3858a730eba090c5f34b85970a2804730c9a717f22742601cc0301ed35962a9846b09fe4cd42e74c0388c24ca25a9c0b106463e245a94b838aa6172c77690028e5718b42b9c4690ca1047637b92e681ef047469f80f6873b3c1c794411d8faa1f4c3e88603023a181c24c80f7073a27a45128a07145e11ec29f949f09490e766e887d10c06047430486070bc603dc35b85530aba1ed42de87c72a220e74992844f0e5610f42b9926325ae16e460189e10c76470c36981950d9248743bb8b83260d300e9c68b7911a623d44e58057140a27fc61582670a7e18ec8e19375094a189c125847909dd231619e83068ae723ec49889d113c62804511805704ce15ca395c64928c915ce29f8c2b094a3c1c313847702ea1fe444d88af0bc21cac79b439d81ee1f4408e85e30c06181c304951109c64b5c2dc855d0aa6498c801844f019e15cc1ce89e711e224744e389dd130a26cc02b8329072a099c73882c31dfe3aec049881b101e1c547fc439d8aba154c9319003089e033c2b985bd271a2de447a89cb00ae28144db898904ce14fc6158329094a12ac1ce8e7308f21fe4640889b0ffe178400e84f71c3115ce47d893113a2278c5008a23131e26f49c780570a7e0e541338c2b1ce20b0c09884a51d7611dc7304387942e278453089fe81ef1f4c07b8553070e172422185cb0ae61e1c2ce815f268515ce3ea87d10aa60e1c2e4811d0ae623125b0caf9008e1ecc12f8652918b10f44624573870e03dc990437f86fe2ab43d940f78faa1f4c030854d0aa60e1c2e4843d00ba172c08e87d120064e447f5807f02721014a298d5d013e168c07c80f725c6101402e80610d56480c5b085730e1224cc8fe865f196a4b9479a93ff28b2300c36a91988ae71f3c82087731aca15ca5b0c9e31442288c50b86d518ce14fc5e29515032a2d82885d38d11b223ec4f18a211446285c29f86d518563c1c5b687650c4e4dd4387900982ea42d21c3c7d3070d3926220877a9b9b04640a095269807288450189e5252225da1c3c7d10c060e1c60187d522f216e46e6844f023a4f143d58a21140627947168e489b9b154c9929003013218bc69d4c03870e374430187d108d2154ca0c4387870e18246018d37a2de42449f18dcc98070e1c301811d0fa2154c3ea88c5a64a1f6c9e291cb240619961ca9398870f1f0c1c345738fb628e416191ca870f0e1c220811d070e2a1c13387d12216180c2f185530b7a400c2b8807f0b7203e407b85710b72447c3bb83070faa1f6c99286ab1472472c16182c5072606543d986d3244223121c3d10b0f8e15cc8b78119089e04742a9877b1ca60e1c54384650da61c1c12e828d037a19923edc9e9140e28ac5178d9b1449199631d8a17143629cc50c4573823a180c30384990fa2154c80193910b720264543844d0b8e135c55080468547168c455411d8f0a047430185530b960a8c2e4843d1fd6057c24a8aec8547047415186030aa615cc3a186330f0a536a2b9c60329de2a549a142a3823a180c3c285530b92172c21e82a30ae619a495b93ba8ae7180c60142a38aa6180c989411d8ae6199469f86650e7218c415187850fa218245438d370fb6025408e84e30c6236e269bc6070c1219943188a8705461f4469b878525fa5362332c6650ae718ac2b982a30fa2154c3ea85c9087a40229dac7852a45199615185730cca1f442a985c9087a4c942a985c9087a1e143e887d30faa400c7f5807f2a461c2431984430ef60aec52d8f350da653143d98393232628ac51786d51439464e6f982c29e6b3cd48c950098aa6172c9928feb022e34ea7a4c78502c2102c2e8863308864022601c785276a1f3a332c7d10aa615cc2e4843d264a0a8c3c2939120064ed42dc80f90f9e19947a48c988ae71f4c601411d9b5a154c31994e71b6219e493185cf087607842b9811d22f64c941b085b9026e03ea99fc7850e8a0774a804c038c664cfc304860705461e142a994d929ce10ec601533f8c0e182499f8056aa5b13fc3d9533f8c661d143c282a30fa2154c3bd8d3725f612ec35a8469264a0aea69bc5530876110c60142a3854618c439c94a9150e34dc99f916694ab18cc52a805685471f4c15155038c6611342e78671070e0a32989d4ef0b962aa498942a38546154c77182a329de154c3198a5529e7015c08d85ca85470a8c2a987d11ba211a4a0cd0030ae216e404c92e395f2483e3d994bf29950a8e90787d10d6a0a8c21d844125f62a1a151ca870fa2154c2029325241e1ad40ee874503d237442f187850c664bec23a84430b9e1f549c8877b2996) (ReplayFast.packedGroup 6 0x311c5b690c50a6e2e3443f847e8fb7319c0cf86d521a62f4c3a487e506d63d742c0858318123c4448b8b8d016a21444438e8304521c3c1be451191e627b44e489f113e61b5461e8c670fca1c2c0cf9060873714448e385110f0a084c07b86030fb60e6a6ecc7ab13750e6e1cd92a295431eac4e0439b8bc638243a28aa1073636ae5f9899087370e6c69bc8db11fa274c50c89bf27ca3c441948395033e069c6fd91ea8737099c1cd869503ba19ec23a858125310e6e6f98b8b11ae23e44dd89cf12e64314739839b276e3cb43878f9a9717319c3d58b288a23084c5c58511145628bc4ca8a1d1ed61e1469b897a97171e143edc68729f1144607b87450426126c30182670bc6382428889f711fe237451489d51326286c3ca8dfb1e220ca43a484750e5e20045fc89788a2303dc2f186031c121d1410987db1542144450189d3132228642c08475171625dc5fcc6952a512e2e1948801834a465464e45118f0a53e407b85e30c062a842ef85dd0f0a1d1424d86950a2237cc8c487e5164e160447c898d12e6477c2b28475175a50d404386330d0206f4537819703e51446202855b0f0a1d14227851110012a863c289f5130e27c47b58d3712d91f6e10987850e8a101407b9249089e1444375c55b100114462ad8777091233ec34085c709ae0a04744838c8427180c2f182130a224d1c8da4645a62e27da288c5110f961912288c7450f0a4cfc288862b0cee10ec71b45118f0a156c109952b0f0a18242ad87450dd61442322c7850ab61d1410986450c921a243158d3b0ef6010411d82b3051a1bae0f082ba8c8b1e14304855b0e8a084c35a81dd2a5614463bb86810886173c5fc92c484271f1c109437d8d7a144431d42138f861914109855b06fa180c3228dd101ee178c2de862f271a480c8e591b526d6442c10a90c50dd63a243d8844129791bae56d874917a62e34443885106d61ecc369863b0c7a2dec0cf89dd13ce1bac730437d86fa173c6ec877b099a1014550860304ce178c15c84d71d12011c7458707071a0494369865504461f6c901819514724a5459f91cb236a382416082c50d7a0e7c03f93df02862eec0b68ef519fe3d7453c437d8c06181c24c80f70b8e04643bd837d0f66113457c91a28c8b180c304855b04264cfc6d680f70b6637442f18633225219e4a73843b037a07842e780cd29d238dca6591bf17161b4c6d591ad24f64bd45ca94ff18cd084e3e18dd104260de49074215842a27b2239c9c912a24c5c5d54213880a1ec42ad80f70c8a2be410986ab008a2a8412e902b08e6171ca8146458da6101407b860304ce178c18581190c8a173c590838d099a110c11182810d021f6c901929514722cfc9c691cb236a1af49ef8bbb042a160c7558f5d149e3ecc05b8e5d15060e7c0cd903f03253ece2b1807f1f66050a10ac9f725fe276a109c6d30c0603dc2d984050c12178c57c80470d6a1aaca2d85050c664904400844d019a540c23a828f042608548e28c9f0f2a1d9429f89dd1802253a5d2cba504354a3606f8904a12b008c84a4f818b5a3e02894c7851b613fae011821a9bd30d1c011938a9b5f24347b0890881ef1f4c07b4927804643da117ca1b12ae25cc8ef88bb139d03de07b8461045d0ebe493898c845f0ebc69f822e947b28f451c8994875f08bc1d78dae980b10248944a45a4ea30144a343af8c12181ca55822f8fa20ebc11791c68ccb34cc21c422f9bd203dc3328a45075e08bc2a985cb0faa3fac1f5900300fe4a34875878926a94a362a9900300fe03dc1f587d5148a1e14319877b056a4d526f4c22f1bd145e6343862b289d43ae9e381610f9d2c561ac8b14a183154c9d28b82a0db2be453d502b880a4e5a1d7c22f0cca0adc2a985c90b96046c99583af26463cd6a29902a9cc31c2c8f382290d79373615c94d48ccb08bc07b85530b963b8c99a436384461af2117c7d106c628ac8de822f0aa639843324abd82fa45e2332c363045e154c07b8eb10b5a11bc8018eed0b9e13343e88a87080a3cd41408223145e28ac99490c11b9a110c55e8a250e161ecc36986bc86c708bc33283629cc30adc317928c8ad718ac2b5466581ee11bc3178b0286c7154c11780f708de180c30487d10faa1f2c3e387c306c641b4317877b21d64adc3328a871cc24b8e3858ba48ccb26444df866513a54ade4c989d50cca2702875c98f13a219944de4e618aa611bc75885ad0eee34ec6da8041057608ec181828d06d2082610982090ca90d8e54380f7045e1f2c2378f350f861f54801807f0aa63ac42d6860305024adc1b189d31f16256c9f380db1cc243aa95bca05132625744ea832f02fa41bc06d89ab1cc3029c66743638aa608bc30180f71d6216b423790031dda173c26686090f8e1f0c83687cb1e6a088c13c82810faa01fc3e890c10f662c84369836314724adc97186bd27be1c2c73052e392b250444a452b794721a8410c821f032a006459e82c51312251c05880dca0db1a1c3158c1729f63b2a117d06d045d3fe60b98f2c845f3fe411787d1145646f43e8900300fe180c07b8a451b6a257c15b87d1150e10143018a071aba1f5414087c313ae0c340be89ad22f30c6c8374ff99ff241b623080f69ff308bc7fc906ca1231024186506d8fa2471a7fcca87080a03dc2a9939120064cd42d685cf1542516c86087b28a23)) (q (ReplayFast.packedGroup 6 0x1a841a989369d7f160c05c8f5d0b023fec6404b979eba16042c19203252a02e407c8a65a18a278c71e84771cfa1b644584607800e082407b85e313e61c2c32f847d1242234453981bd0b06029c54e8a65133d03d6301800701ee178c70480f51402234c4f68a03140a4f7c4e589ff172e43146238b6d1cce1b5429b875d08fe0a6c87740f581ee178c00386031c12082415e82670c0e08542398af30b02160c7ae8475014e03d451489d3144228648628acb1bf618244d48789056a10241839099067a1ab42db8025175d2bf63c48405056e0c341408d5c8c1302e405b949312261b840cec19d0c7903d600380f70c06178c104858108ea099c10a86091542286c15b83b314f640ac369947b0c7a117c0ca80f48c13001c07b85e304120af42398583014e2bcc7048609142e2b2c5398a9d037a2694532c789056a4242304c00701ee180c2f18209057a11cc2c180a70b0211d45798267042a382463387e5032a113c30486eb0f120ad42048307180a0cf435685b7004a131a375c7ab0c9726f407c89988c1303d410440f99596489a07ac405056e181c07b83b3160e3a4c16f87b30232028407c80f52932130a239c9f5139227dc4f989f10daa319c3f2870b14e6528c5fd875d1a3621f414d8afc842b3824901936b221646d456d82150b02160c8628bd31596466436a870b14e62fec3ae8d1b153a0df614d8a64800f08241be91c704120df43a287850c06178c0038a0313a626fc2c0858308ea029c3758ea113520f2c17681bd2199001e104837d154208241be8603253208241be800707371eac4d8400784120df400385e30b06029c37587850e8a160423a855b1eba2bcc70486090c0e0e6c315847329b24bec3408649037a11342e384d726e6365c3698af90c9604949158fb30bba34ec73e8cf1133939f629f8477178a391680486269a7726cc70c89668737160c2c084751eba2bcc3a290c50f560e6a375c785056a547a1cdc267137628dc36a8b9517a626cc5fc8967123e334c0d180b51e59001e07b85e30c0638243c286090c0e16f44f689c9136a001c4f8847313b6156c1cd8caf1b6511ce3158687091253621cdc62b01ee26d44e487450f0a180c2f1849b0a7e16cc23986270ab605b4657899f24fa0c7417681bd0d0245342218dad24c603f2003c8f311a21e1436a87e51e520e6c22c887d0b06001c3758409133d1bae47988d1014e001c4cf82b524ad001e18e83cb016e0bb468d8006873730ac7838bc50bc20a6c75f437d856e1baa104c0f70c060e6c1048a2b132a275c12d855b06d628bc51280f713f2178c3018a07218a099c2de858104261f0c1be85829a6f11f41888f97039e2eec43a8913291e39f21bec58108fa24f446f8dcd244e26b2109ca2f143a1b54512870b127a237ca3a874917a6001401c880b111a215c114837c8413180c1cd8213093603dc2f185bd0a2208245028a2913aa264c51187ab0b02160c4e0855b0c06281423e80f711ba23fc49c89f704ce178c3e18dcd13562a743e386bb0cc11f1e23e90c5177602dc4898a4f0326066c72e8a7706c73fa431042098c060d8c10482b3a532280a11dcccf144108261b1839b01ee180c5f585bd0bc6084c24d851115e616047ae8e091b56178c2c182670412274c51089bf06520e5423e94471ce20b0c649808719c108262f18583014e333c539847d0f5606f454e89990f121024181830d0eee118c69d8041047608243e3828c841308241594ccf8f5626f25f5d2c113690d8e20286030736178c7048363118e2a4c4c789890cbe198423e8583037a2a740538ccf12fd0d8e07b85e30c0638241cd836313ea280c4e98a211e2216042c1832908fa180c50188fd11b603dc4fa836b04ce1ed42de8803902e203402a9483029e1774a31436381ee178c3018e090b7a084c24d839b0a2218dc133880306c6280446988f527be272c5398c47065243145f585370c4234dc3134beb88fe220444288770ff2523c0ba85610c4e3974566910c86c703dc301839b0b7a178c109849b0a22200c704840515e616042c18363179b029c4e88a7308fa06f454e8ccf13350d8e40185e30b0211d42028bcd0e161f0c2ad94d50ab61ddc231844d099a171c26b8e891d160e343698362979b0ca478885e30b063d745798e09080a18dc24d8bcd17d614dc3878cff0c4234de3b18247083a1774a524beb8652160c0538bcd0a6e1c3c67f8f9b0ec605f420d897512b20bb4a2689a6979b16047ae8af304ce120444088850ff2520c0a790271cb9200e07b85e31c12101430188d113da27cc5398c47100311f40de8583014e2a74667899e8a23099c39792a31b5638242888d3713e9144670485111bb21b5463387e51ed61d24869880111ea26dc4e58c0906523912400c19f1eba160c7eb8f110f56397448b89bd109602dc0e98a728e5f38241338405100627dc47f88dd140a28a44ea89931436288c3ca8f111bf6160c56583290e921cbc5f580a7171a20044ae880f12f251345dd89aa900738245e68987132223a44638a9327f6260c4c7898d1312200c3308e670cbe431423e8583053642d468d8b8d016a29ba5e6c36b1c121ed489489f511b6286478892a11bf62f32894ce090a22398446b89ff142e16042c18a7308fa029c54e81bd134a333e3c48cce9cc31b543a48bd321a61f6c50093df1396) (ReplayFast.packedGroup 6 0x42d453b8397083d3e8e4e089bb1bf629dca468e958dc218f2670c39714ed337e3198681150f156c9fc496f800e156c4b74a69853a451a4b7c74518620a1c3c2863327f21a02003c007150d182661585611e52158c2c1858118023aec31180b908fa04a44608609233e381a304c0b708fa02e45298dfb0c121c5c33048cf872638d23e1c01319c1001e3e880068f2b18c434990d6800f1f5400346038b022b2c2c186090c0d03e64f684bb1369001e3e980070c6a03e214bc47d19263fa207cc7c3000e52a430180f701f2096c13385e31c12233c174840919be0a5c3ca89cb11de23344e889830b02160c23e8475014e40ac7d1896f149e33844898b7d185a066c72e496f8b06029c7888b79119a23bc0a480af1dea2534a2689691cb629dc53487fd1007065c74a4795800e233c66f80f70bc652a4301825b1c121e5400b896f11a6200c502496f88ea005c20482e91c12099c5798583014e25bc23e8fa3205640244c993d11ce62ddc670502b861e44846f95009a18a0ba4133902b1ce64022815ca4f19c2303c0be85dd1cba42d41cb8426a013029c0ba83cf015e189c21289470eb21d5ca2693329f473aeca4f856492df160c053801705d2099c511938f131e0e54a238e730586256475d944d19c225d429b85171f351e5670487950b02234c47a880393124314194839517460b0c0ca808728f227fc37792af1d2d0a5e00380f70c0603e43e188cf19be178ca54825b1c121adc13387b50b7a232c47689b1137a26dc14b89810b06431423e83291005233e07b85e3000e52a4301825b1c121d0435b82670f6a16f440e88cf002e25bc4e588cd13aa266c4e88583180202dc05c847d12262a747d193b1139e4eb46fd8a5f024a18227d1ca4f1336233451c898322fe3c441b988c103263bd484d496f919e16f43da80f70bc6180c13380070d6e52a412d8e09103a25bc46e8a05144626ac944847d063a45fa4b7c0170b7a1ed407b85e30c06099c00386b72952096c704881d0e823e8c50088d31342431418e83cb116e0bb417790bb039e1974127900913124ec44ff93ad0da625ba804c9dd063a234c1ca81bf0586522403b94790d4227fa7d1c475002e16f43da80f70bc6180c13380070d6e52a412d8e09103a1d045798fa308fa324c7f493b1134a4eb4369949f0c753fa62c18a3912fe0e545bb82c31ce63aec6704fa38bc643142c18af3002e1d04a548267134e0c741e582ed016e389c4c793b1142e4eb46fd86d31cfa3afc29b8e458a2e1d6a713c017072a389481f9028919f16f43da80f70bc6180c13380070d6e52a412d8e09103a1e542c08c9f1402234c47a89cb063a0f2c45b82ed218a073c4678989276227fc32f911512df18f431d8dc91e5242e2467c3cb063a39cc8138e810e2a197a40ec8ed137a26dc4cc85810b0611f405c92f88f87001ca54860301ee03e412d89f301ee178c133860313da52a44da84bb1392337c3e1847b13b62484468898706520e545d182c31ce6065475d8913033e065c4f8896d0d423a5a25dc9c9124223444cf927d063a0bb417781cf016e02e4a0340f98fa603e43018a2f000e52a44e189d70c6212ec0f08409119e287440e897b1f4636744ca481d800e07843a0908708ea1e1407b881d13f112ee30194a91386178c25d481d8c62435c0ee914d0d2a287458e89e88977281c31889ad0b020f2c23a806f25f606f4713897a81f3207400386310c061d04a5485e301f227544e0879508ea01bc25d81bd251226ac18e950481f31f2c00386310f0a180c3a094a904ce178c72289cb136e43144b789a103c2421c33c88cf08ea27fc58e89dd0d2a03e47d1d25f246925be30188f511a618c43c2831d07960bb40de806f0cf2233c23a89ff163a277434a84af01f225bc7d1829d1c6a1b4c3b28bb71f670e5c7964e45800e18c43a085e30b0211d40378281294d363e6028cf1134a25fc6ce8964980b259c8fc8fc2903b03dc00394a9136a301423a881c980b2724318874100de12ec0de899f24fa2bf618e82ec903b03dc30187c39f4227b22cac70b13e21b5463387e50eba29cca51824303d6165414f40078faa1f4c00340f9940e262407c896e852f16044db4209936647e455c40f9872a363a003c7d1000d03d67b589ce800f180c003820901ee178c07a80f91402234c49288f513da280c50293df139629cc62381bd049e1f2c3e18297056a4264182896f061e0cf45fd8f9b12a62b34607429793ba280c98c81b10d420a5c2279484852f159403f8e932531093e862853f1c7a40b423c8e44844b0d4c011922081f3082407a8637000e0af407b82670bc603e44fa88fd126a274c51085830b022de4862847d0c0e502c4d440f981ea18dc0038209057a03dc13385e301f227dc49c88ff11ba27545118acb0b062de486280a70c0e26ac3c482b508120c1c57e830d180a0c3c19e89c1037a25e44ae817d296e089420b9157052e2e9c1274607980202e405b8a4f103a21dc04885651e52116a07cc0070412178c30380f9126f160c05382670f120ad42048307061a3014187833d037a29cc4e8895912ea4314607817d015e0a740f985dd19fe4a5c12488b081f3180c00386070bc6382457980f50412099c5cb80f90f5626643e182b70ab6535207cc58315e603e424d89d1253a3afc29b870f1f361d8c4ba828f0362))) (q (q (ReplayFast.packedGroup 6 0x32c1098231254603dc2be896f0196096c10980070456105411d82150f5608940ca93e50362473c4bb855b0f124f8415a8333053a07e43bd85c90e123b8c8168019088e29ac26289e4844b001c8fd9484842b15f44b780f91eba2bcc31b80070456099c48a93c5137e126c3858a73188e2b2c0de84751b9a160c053864b126e10243c480f7061a156c3bb85c9297229ac21e944d0b6e1302109c0f912de15f407b80cb04b6001c5798f5d04261d049f082151272288c4e093d71355085607b857d12de032c12d800704261d049f0821500da01ac7b18911122a1d9418e83cb222908562de826701ee15f44b780f90196001c115825b04261d049f087b50d6e085411f8f5d15e6105402e82250be217b402a880d052e26946fd9425133a14441e48241061e0ccc7cc896504fb008c13e451189c641f214bc5ed192508962de87b504ce03dc2be896f01f2096c003874127c21adc7ae8af30456160c2c090c5103a11d423e8c93134a4a3c6fd8225149e42d453b86e10c7622d43b2844f12ca14bc5f2422582ea02bc05a8627129214bc8e18195123e08944b2423f9eba24c44de8a17134e37ec18e83cb179633c41778959037a02e405b823f0b02090429b84770a2e3e6c3b189e312ea0a3c0118353043d09065798fa3149d0856579821504820a5c034890d12222ea448a42978bda17c420a8a391eba2bcc02a8a4f101a0a5c4c686eb12fd0a5e5278ba326c652344d28e81039e33c2120cf5d082a15f47048581052e207210ac415147226f44d3898f079633c4120823f1c4e1602109c0cb254625bc07b857d01f2032c12d8f5d082a099c02e8061000e16f411d8acb042624d44df8a191bf6509410a85110be2293c437878927c224cc20482b5060a4f34186486f95e6105475089a90dd70f2c7f44511857a24d47ae8af304ce01740308583218a180c05389a90f124f8420482b519b508562be8acb1eba2bcc13390ef0a21084e07c80f70afa25bc065825b0b7a105411d8acb1eba099c3858a731ec6084c15e82150be20154422884f0f5626ec51b86d51a362fec5f381d2842b1c2c7b18af3082a160c49b86ea842715f43858f631b362b2c7ae8af304ce14442f88a4f0f5626ec9b18980819703e44b78267000e16f4a5480cb145e28ac467899504260854142862f119e2894a548a2b127a24042be8267172e17c42f6805510de3cd44ca841512f63d6414e836b0f6a34da79aca2b10024f2c4f44b978c5e233c4ca94a9145624f4480836b082a099c3da858116f211f44f4880112f60a747ac8b9700aa21bc69bd1c1135a0fb48888062972f10547ac829d02ea2eec4d690a300c5084e517893d1202237c50e82130be217b469b421386d6084c2c048cf856e0ecc79a42139e22084a065c0cb080a001c10a82850c5e357438480f929520dac4b782670b7a2bcc7ae88cf172e424449c89930be217b43308a611e22202432f89e7106a15fc40081132042242c4bc50919ec63d74579863704ce29845658dcd8be21fe4527887d291e158430c82471cb92e5e13389311442288c4c785f10bda3c4453289e3100225d4566cbfb1f361b647964a659e0252ca467c96f01f23d7457980cb080a001c10a82850c5e35743e087092952099c2c185811c1229944678b970cc22b3481589aa972f26a44c88bbb18324a12566c57d01f225bca54840515e6160470490c5000e032c20a82150e121f041428d5d0c5e3d7453288cf1472099c3308b97205620044b28bfb1f361b6456694831e59233e7048a23131e269c5dd88ce94cb156c6e648cfa18a2884579826714ca20044ba8387913a3cb47cd4215880a4242065c0f9080a52a420a857d12de03dc133805d00c216f45798f5d21361c2449982851aba08542398acb0cbe11d487788cf0f120ae465a830d019649b407780eb0d5a2ebc8cc9427070d43be49a8a29143226442f88d37a6c6293a467c41514722bcc7ae84730cc2298432f8acb0be234dc49c88ce9a6f17c420a8a391eba2bcc7b18055149e211469b89a526c625fa69bcf630afe3d7457991c1183243bc69b898ca1df319c9b1948d035111ce4988a21142e2f4c239509b880a001c848c7cf0ee6344e9b28f34919f26ac50d89930e5f3c44a3944739442285c4c785f10bda1d247888a78842b15f4133821509361cba07cc0f71a261f4c07b88cf12de001c11589f901f211cc07b89b50e82519474b93e1130e06544cf8395211511ce07b8bea81f303dc4fc896f119e26d400380f90bda248413388f313e62344239874127c2324c4cf507d8f9e1dc42e4506194d64512467c26701ee23cc49080f90bda17c402a886f12de27cc4fc800729521f4c23980f7295227d43e989f70e160dac13387b51b36276c3309061050a18bc400896d2622470403183ed119d418620280f727c21f3c988876f10031a8483e447393e627d44fb870b082a23cc49089f108e6319c36a8f6b033e418431d40f981ee344c400896f01ee27cc4fc857d04ce001c20a80f927c21d045f5480192de03dc4f987d313ee52a44fa870b0cbe10143e989f7124223444008a72a05711f4804ca9d0b053fa66fd8fa39fce3fa211fc5ed0be20c745798f5d1fce3cfc4048a4f101e20d40888fa305da08fc5e59009171908fe1cb841f047e0dd2804c809104217742b18a51012206345d14fe99e7e) (ReplayFast.packedGroup 6 0x26fc4db88ed11960df411586eb1fce0bb40de8387076a259c0e2826d0e122b32136c55b04d90e1e1768145122a23b44658981081a409c4b381c503820e1c7558e808dd705144df88ed119618ac3c283c907a61f3c3848387076a259c5fd8f9b19921b4c36c86870ca23cb42279286876b18ac3448f9d076a2a921c3c14511da232c4c08f11081a0e1c4b3440d8c561a24552811715f2300c5b043b5822e2be21bec0f7049e2faa136c7850196001c3e7914d1e9108ae12787d32546093c8e380f7049e001c3c295210fa6032c1158beb00ae051413688fd126a280c4df89d31352286475083cb1bf60bb49f78fe7037a0df41da89e50736008c34a835321410e6e4e983cb11fa236c4bb93cf1c6a07147d9437d879610dc755824084db0e6c136831d06c31eac4cc426d8196001c3c2952100ae051411582bd0b7a09b43848dd90daa319c3f28b6d1ec60ebc3ae8bfb0a6e090c14a8c810ff2210c44681a921ba063c35e426d8196001c3c2952100ae1f3c6ec83c9028a0ebc94c8c671b921b548698bd31e7e3f9c1be8a770e223aac527422b81ee001c3c29521019628e459f8beb06c21c241158057028a36ac13689bf13a60e5497586950dd509b61cd8e6d04da409c20646eb842a28e459f8e6d04da409c20689bf13524fbc9f2939505da008c0ca828f221d10361d78dd906fb1b545b690510eb909b61be83af04da26fc1e589a8875f005c009858511e90df677889a484db1b545b687490eba09b4796422b97d61bac1158057028a0df41e58297852e26fa1b0c0f717d61e1406580070f9e0f24206814506fa1f6c7a48775042a36ac1b08a391b1e06f433c86811b4e12d40ad83af293a2e2c4df47db8d2a156c9da437d97d61bac1be8985230e11544c646eb8566274a1beca391dd23cfc1be8a03137e538450c89e5272a11dc6fd82950481192e22885608c13372431e4603a02e12aa288c455157215940ca840580fe3a4a127c0cb000e1014127447388a229e2202c40729b9093e2ad824e876b3d8c5a48455163a52cc23b9188849f1e1400387cf0e86001c06594f284574ff4a7140cb800e03dc065941f0e8a1df42398c308197001c69f822b238e08ac00380cb140e03dc4fc8ce900ba018420288cf0faa1f3c4ca89d71266093c15c830d014e03144a1895e849f001ca77822b135a032c67484050f9e09fc1428a25295228ac3ea8a070fa628bc12791c112f64cac1da870527b509f63158c248457001c3e98d3f045508fe4da89bb163a26ca115c007047e09f42ab86030b9210f453585110faa08ac30489bf0c96521431792ed032a4f92325ca2127c21c2420487870aae03dc32f847515b2164c05380c5260216ec84c88468c13001c11f827d0aae180c20493e10b9210f453587090a221f54115878701ee333c32f847515b2164c05380c50b761314012909927e1180e11f92a3047e09f400387d50c0626fc4e98ea113520f2c17780a7150e2b62301c23f04fa144400387d50c121eac4de89b113320c7430146098f0e0f243e787ab0e1208ac3c3855700ba01844de8999188e2aac23a896715b2164c06480ed01de47f2301cc4705de11d462f451184fa1e1c0038c310e8a11ce1438cde86fb1eac14b42b3938e2e544e7429793662e544dd427d847e032c159423f800e08fc15c8d12847f09f400387d30faa08fc127932b008a1c14745424f880a4ebc3848061000e52a42ab878729de017432f847515b2164c65c80c92992531c35580ed01de2aac8fe8977265e509c4bc423f800e233c3ea8a39047e032ca7787d304fa52a413385bd11a6249447a8a031312272c50289a127be197c98c8e6d052e27fc317880113ba14fc1278f0108f2091c7c98e9b14c90a5e36a8b9516da3a7473086191cfd09f611f8007119e53bc3e987d5080a52a4065805d00c228044e8898f271e1e1c9d7870912660a1413f827d05720c3405380c5260509f62ab8a211446099c02e89a71cda09f464189e30a7e1d6c369932b205e0ed413281af12e909f651188fb1262236450b8c670fca1d245b68e67122e2e3429b8dfd1e5908fe07b8007119e53bc3e987d5080a52a4065826700ba0184468892113da27cc4fa8987139227dc2ab8787275e0ca43858933050a197c330847515b2029c11f82e9018a32d4031895106d20e4c744817d02ee07a481f84e706fa109a11fc70b0cbe11d419488f312422344133805d133e32e455582ef13b60f5423c880f14ca21647ee423b8b0a19741784231915a1ca2112cab7035e011a109c5f11fed03e618e8a3e81971f4c065821301f21f541188215a7ea26c207cc7d3019603e43ea89d481f303dc2be896f01f2084c12d80070fa63d74579822b0196099c02e82150e821f549f089d1136224644e7899b284a37ec56589c7044a0af428883c9246e25a411d823f05de0c3c13e8f98847f17c42bf80b7278108ee7ae8af30c06177c304422593362464579898314724d8c52791751771085611d8af304ce08548914213800e25bc3e980cb01f2099c2de94a9080a233c3ea89d1123223bc46689d513a6084c3858d9b0c6e2b2c6238bcd1b9a160a109c213044a08ee3ea89d2844b2bcc10ac70b14e608543ea89ce842b3d8c63386d517a606343ae81eb04860a7c53a885b1e2221040d442139eba2bcc4988a21142e263c23987da8197)) (q (ReplayFast.packedGroup 6 0x2a1c3708a77280620e47564a8797023eaca014a3f920626bc5168a1f13f628248ec8c670b064a040ca80b7147e265c7c891e0947f3c4448b4897912e28e651480070f4628c244bc847147249e42f1884714722a1c1ce800723ca1e8c627918f14321b4c5c08007231e1b4c49a88fd0afa157432d84150b7a28fc4ad9007149e320402a88971106217c56889e51c5a54d431387651dd605e414f80370bc128fe2d18a3e873b49e420a839c950f0c8c18b91e50f46256c96e8990873b001c8f287a3231e286450186d31702084c3d1839d147f31ac9c8439d989e4a6c47e80cf0b5a1dac716839c9473178c0038a2d143e251451bc6050c02015c133896f8daa001c4a0890311c21f9431e844f07d64e444f585a30a7e114c4b0862716da1d940bc81730e1e090c53c4945800e26bc3f2844f2722400c4a291f70646026c4b04945941226bc20a8945132e026c93f49458fca3ca436a89af0aba1d247b5894516da1d7429f8d7721a20a7a4a2cf29135e25044708437128a27ac2d69280928b14fc7838a750ec924de0039190919f18043c5848f2611231600c84aa916b001c44691e5000e22b63d589c4911b4794516486f93f6501450f485ba3ae28c2423c0070fc5210e1c9916c90830c6c4af481d8366194a400c74127c11f6e3448f9c8f8f252c5e789808d7725a419b894c8ce732f467e875a8c930c5c6bc8f111bf62b2c1098a78800f1f4400340cb8ce63b6a003c00729be001c69f80ca81d7279c5468a1a8197001c07580cb00ae19242ab92f28c93032c07593af000e1e1c3e9874b00ae1254576815f1549181e90485608b2b1c5ca37437d83c601ba075c0eb000e34fa12dc1c903ed08ee4d08317131108564d58317132503de4038b8d0fda0df405b8f8881d71f5407540ef933e51c42ca40eb8d7642dc35d87d325461aec11d8007042a181c3e9913101ee032c82084030e1214a428f825b0572100c3c480f714c219844f381bd196a0c340538d45068e03ac07784c9098619243564607800e032c3e986068ec33fb45c946bb8476001c10a80cb15521d44303c7890e9644943e7425b87663574583811925e2093e1298238847708ec12787d3145d093e10a80f70476093c12d436183620d4c16f423b86c208ec3e98a2884770d8485b836104761f4c550423b86c208ec1bdc7d3135508ee1b0823b063a0dea11dc0cb042a0d848988761075e51c411d837b8fa6275211dcacb04262bcc07b823b0cc22aac3e9836b0b7a24e44bc8a4f153a294c41882ef0792181c4c982b7076635745838d9306f5181e788936c84771f4c49c87c71596084c579823b0d762a7405b80b1101e206c579866308f615fc48990c503260244a4586068f8f2b2c1098af304761aec3e381cf05d6409c74047c795e6198c2bf87c68ec303dc1cdc7d313ed0d8610a836111b623f449a8a0313a626a47508a2115960e6c64989be87370dac51089d30f6a16f41cd840d83a20f4c176439b842624d447e92f886c3085407b839b253210341d78ccf06c212ee3858f63159629cc6cd8af30426074454e8a4f0b0621046e686d518ce4d8c5f3440d91a2248447989f3136a27244cf8c9300a617b425d43b585361b643ae439b842a093e00380cb15521d443a580570236101ca2a87ce842b1f543e9824f2546093c10a91c684db3cb43b1422b856a200210ac24f04560852120c7111c2908ae115826d076a090419a83291be60e6c4a343b58456156c657424184da08ac12787d301ee09044fa88db11fa24d450189bf13224f9478894471ce6256c1cd89771c4a396c0cb83cd1d023cb475593ce87371e1452381df070e445c55a424181ee09b4315822b049e001c3e98785019609040a2840b081a1f3c38483b5103a0e6c4b1829d205e1d844c285610d0e38e21cdcf3f075e051417487db053a42f47cd86eb084a3fb4579861d0c3e05f41cd85831cfe3af240ecbf3075e1f6c7cd86eb103a2b4c73783cd1e5920765fd86d3053a18ac4658f1119923cb434382730ca606540f943b591a223cc4da898712da0ed41ca829d1cb63e6c1e69193084e3cb430e8efe84831e1402b85090e861f3c76583c91e7e0e1c1da83af103a26044c289631c3240bc14e86d70e2210940ba8240903b0ebc79f87db053a389471a84251fda2bcc1cf81751a76332436b871114f11f6e3d58966876b26d44c38e2512d90e1e0ef914c84db08ac065800704da0cd41948333070e102ca6e4387861e1e143e7874300ae0e1c15a90af060e03044a243879be60e1c4a3426d81ee08ac12780070fa61e140658aa900ae051420587cf0e1209b496087db0f5628641da8991215e0ad44bb8f3312b6200606088c48fb70ebc3c2840b0f9e1c240a283cd0f56236c50c83b5132242bc4bb93cf17f61b84796817b1fca304a1dacd9d288e25dc4ad838783be445a136c9b5119623b448a89bf13761b545e98b6d27e61d7429b90af216a3c444c0422b849e1f4c951822b1456093c8de422b800e032c12787852a4208ac02b826d14720ed4520426d870e09b49fa46eb8db20a643ae439ba58639d21bec80f14de02dc83d426d870e4f74127822b000e032c3e987852a42015c1be838727d233c40de826d0e121bac1da8cf1028a0e6a375c145081a33c41cdcfe70f560e6a1c3c24f1362032c12780070f0a548402b81451332) (ReplayFast.packedGroup 6 0x634135824303aa217414f47478c5a1bbca3587470a5219a43a7844324ed1d1e3168f6c8c871dcc3bb92168977001c4dc445d8ade04e47768a5f28510fa69e190b0873b18ac6be41f183e228e2146c6d3237507c6003924701e2154c2e4884703e20a3450c839d0bde280c1f483eb089e13f461991ba87d3154c2e48b75087a4e442d18b831f1a0ef43d986d326c249343c58af6873b2864423800723ca463c36983e9150e0e721f4cb750aa617244238007231e1b4c08d843d26c24e4492682a307390a363d181f181e2211c20a8007120625045168a1f0daa319c8ec844f2722400c03f828d197a0fa424d83eb0b5a28244b085f1064602c483780dd0c3a2db43b2871103e242a21f4c007145a1b5465e8b752722319c2a989eb0a7e2db43b292d30e22090c51383e90f16168c7c68af687d325044818a09264a17c44cb880f187a4562146c007143e47642278a2d108e0a344f583eb12890a360038a2d128223842ae85bd08ba1c444b7894484db0d646b840f1926e28e413680f1108e001c92385e30c860a341de84bb23ca1e8c6a389e512ee0fa4926935889770a342f18643000e240c51689fb13d61d1c44b81c3144e2aac33084bb12fa06f45048adf0c0a18041528056912f001c1de85e30c561a1c44b86131412494c2c0928108ea1ecc1a7867715f2025c68a4747800e27ac51689410e124b4c3878711144e353475f8a08851b0a342f18643000e47943d18c4f075a27d446d88fd132227941f4924d24720f94788918f0da61d6c3ae8d7f1e590fa62f180070c561a1c44b86131406494c2c084750cee1dcc461428d8bc6190c20a8007120628b44fd91f713d60fa44678747144e2aac33084bb12fa06f450485570c0a180402b82a5000e47841f8918f051a1b4c57c82230232312435e48cf800e28b42f1862b0d0e225c3098a0924a6160423a86770ee61eac4e283ad118732cc52b8616912f001c467486d842628221f4c9eb145a2504481870925a61c3c3888a270d0e353450482130b02202423a886d0cf606f417687ab07d1190e20a80070c860ef444b88c323c9225e1de849b1c1228b44fd8c2b0a7e38f42ef86270f661b4c57c875b0eca4b4c3878711144e28dc4b08897012e0c848b9897c946f0a3c48188e1019e05cc013880f171a0a644be86891871225e481841510b62302321c49b112e47943d18c4f13ea23f44c88e2d2a6a38f418b86270bbe216c321918f0e321b4c46094030eca09145bb4897893638244708903145a27ec8fb8997185614fc71e85df0c4e225c98e875b048e35dc3698a75231e07a4900489790b610dc38788c1101e2ddc61682491719216e0a5814905dd09b6078884704da216a22ec53f18561d6c313812d08b909b62f1826d24f2493400386431ec61e8c3b588db14423cec44b859f1405190e29f875b23ca1b4c8c7426d8bc618ac51b9279000e18ac2a986370f46236c47e893513220c5c32191e5189e27947169535231e189c3698af902da04b49b08b810eca0464872870922de02642b8826d0b71216e0788847082a178c42d8007144e28b44d79471000e26bc5168a2725a62aac4a088e1147e2aa44f5859f1e752aa6615853f205a3c043138247025a29d251fc007135e48445048f3b0b5a2b0a42dc007135e211c078862b146e265c8fb8a2d1282240c47085530aba18dc20a85e30b7a190c4f58c2b0a7e189c096885b0c0a180402b826708ba1d6c3b287090e1e09b62be86270cb609b42528475090641fc44281bd0ff2052c176485b800e28b42f1885b141128de2348b0290b7001c4d7890323ee265c32189eb0a7e3c1c31382130b02300423b88c10e2235dc98e46438c561a1c23786551e0a400a22ec6d70db2398a136c55d089e09b4122916c84db3ca422e40f1926e211c003864310b6001c98d8a37000e070c20a85e3147e49343d189f511b623f449a89a9111a28841d68aab112e25dc50186050c021654330923900ae06f41e483e5054a09b44c8834d056e2c1c21c821f16ae03c4699426d9cce4a847888a7504d928fe0038a27120626bc51694bb13f64b4c55586d50936197c25d8c6716da14dc8f3875d04860a7c687847e946f001c42d8a37232e28dc92680070e8e178c3d188db126a26a45108aab12ee225c50186050c02015c1528a3f077a1ecc3699361150f18ec22783ea947f001c33081bd23c20fc48c7828d0da6095c9b08d650e0d28de2f18007144e26bc5168a1f146e4b4c4a088e11412225e32f847d20121982321c847000e225c42d8a87232e2a1c003865b147e1e2c32187a3111a0adc3198d348c872a1c003865b147e180430284150bc61e8c4fa89a9111a015c4c883ad0c861ecc4c8831704ce24d447e88db0da652645c08ab712b631ac5544ab7985a023480381a728ce3a0a554c48f0b4e130434a8aa1987a25da321c267126a236c4f28e2d2a6a115471e85df0fde190c3b28e65048629d2543c0070cb628fc30086050bc628b450f89fb00ae319c0ca91d910de123c5438997077a1ecc50f8a2d18ce06541858bc323c12a1e5e982670daa250447084150e923dac4be8695054a2fe4a48870912c21d74a338a74947f10542f18e09147e47943d183ad13ea26a450c8a032846313c60080b925362a1c4c8834f056e32cc5ab861700fe14242b284551d7d2a1e86388db1e22)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x54b425b4121877a0d640798121054a10e4143828b05060fc41fe8217032a135431a8cba824303cc25783bd06b212140f384ad0faa183c3088819042e0484216816a8c231f5402f874f008a0654106843907e6135452f84d9202113564468ad123e912b60798045077a0d6402b811f09aa12dc96d820d095a10e225bc7770ef21132256c3bd05aa1f54209907524b91216978820d03fe10e457383f90ede1dc4585805688bf0ef428080e90b4e16c40718359004612b415482a5008e12dc281845f182a121426284450c224b6c0fd87d5231a0fe41814611856a0b5491044b781c60d640118d7103061212256c3bd0a02038c1ac8023043e12dc8f48b571ae234542568777056e060c30882890502506a25bc501292206b402383590046087c1de80e901e600ec25b848588be015c2428b488c2303a42d380e3165e12b40308289050e070c3e744b783f612dc0f3450181c60d6404b81851ae112de1fc8ca2895b0d640118bd684cb117c26240ef835a0aa4a4840e981c62c540c1802306b2040404d8b61077a03bc13280e9008e06b4154949122861a543548b73095e1f5430a4265890e12140e1c611000e185a077c02306b2038c080809b16c22c540c180ef0912121402b806504ca001ca0b8aa30386413a132c0e3162a10bc0718b1500460d640808183090a015c0328447088a121c24487d50fbe1e4413282d50ef50996011835901c62c540c1848500ae0a943ea8157160e111c221821705120a0436891e081df008c1ac80e30202026c5b083bd0b3603a402381ad070a462c7c887770ee60aa48dc94910d2a079c1448281050e1a9c13287cf0046079c144828100c232eca4c8c3b00fe1054a4886a1111a159407740e988be131c26186a70a8652643d940e386b2008c074850115861a8435484af095a2f2406280c316c20ef424385591716228c65c8b5705be1dbc07181ad041a011c21c845f15da12dc2614b8b81d2140456186a9095e12b45b084870faa030c06280230c2a2dce030851d03ce130c1c2845f008d2bb625680c30a022b0c35484af01d22d8408f80c500462dcc2ac8b8b050e0e14023845f09b2121c576844c9717015c209848b074e0adc1c78233008e117c6c64b7387fa015c24585590c1632325b0c359012e2c0e0c28d84896f12dc22684fb0a361392576c4ad0ab2121c06180c50a022b0c35484af01d2008c3b784411906130c28e805707fa1852256cac301d20d6401184ad15be2bb404b80e3077a4bc40d6820d008e10e422f90d9090a3632576d1e909592b7e2aa90f8895b12b406644af800e070a256cac301d20d6401181831b0a025c56f84ad095e110c0b282ad22f6141c3ea8b0714be4782077c9ed13e603bc4fb4adf82ca0ab422f84c30a07140c566c3bd0f652b0e07483591586060c6c280970a02030401190f7244206b416e80470a061eca561c0e915862bb456f80e915da14041ac8023054a087c0ed848715992b0e28080e906b2008c04b80e31586131c242848700ae03341528de29587117c1dc804705522c0a280c0e906b2008c34a8b810a02015c24684c90a3e53445918b1f0199140634a8359004603a40b281831b0a122404b84c9098e1404156c3b9277a011a074c2ad00be0ef407442ad80460d6415686951702039c56185a700ae12345b083b916e60b9c0fd867d0eee48625b9c69516e603325b0c2ad0d2a008c22f8b6097030774152821e81d3039c156869515860d6401180e905ce00ec02b81650c6610e424481fb0cf92d862468b498a861312156c7d505592c762e98aa98bca2aa2156c35901ce0ab41de82e6855b0d640738b49055a47a458e4b498eee2d5a156c5a701ce0d6401183bd16ae47a43bc80cd02ca328c10682ad22d12c762d3917b035a039c07483b90286011a581c03b043e10e418081e68077018402e82a5043e00ec21c4aed86b2008c6c284c9098e06142808ad98772457c02342ad890e2b0c1ac8023055a087c56c8acd19e6076c56fc48500ad2b6615a8acd83ce017406642ad88ea0d6415682a508660b9c8b98195159a1de415a82b71b66110c24285c90e9e37ac6e9888d204a2b4663392a2959b0d645ab4ac386b21dcc5ab429185220f347a3431f865e0c7a55bc62b0d0e1942554c56120ce18842279054950f065431f4a578b56331251fc09d06ae16bc68c8104947337ac6154a37a0d228224b7c94518b2507a4a2c35b12de0d541ae894492df0d541ae8937926e28524a2c99713b225844fd91db288e271249bc99712c2233e89c89fa90bb349c7d285a5283e27ec5048b55142919363f189d902fa26bc058857d063619342d5885d1e79225e4cb89c50fbe27641ca8f6f13f6225c5048b5f21c210f496b4897932e27144ec839512c20c9c61789d9132e27141ca8f6f13f6154c44b9003087a3c7494f4897932e27142be89d9072a225c3c18f6f13f6154c80187dd0f6611043bd8469087a4b1478e85c90616204430b4897935e27142be83cb29d90dfe4d789d912c20c6c058857d06fe225c5e589c4912f1f74518896102fa0ecc8ed87b3112e230c1aa8f3312f9230e15b82e11b3e02741308046912f476c1d987b30aa62584282885d0af10dfe3ee83c91d1e0adc6ae8b070766476c08c855320da0dfc3d985c914be095c3098707168e141416f879f0ae1217603f80da908f) (ReplayFast.packedGroup 6 0x28cc3f089d9063a1ba4318872d0d961a3c32d8d131c4e258401184fb055633dc129851315d63faa27dca090dd21b240238d7309fa13ec6f58a630989389e37486cb0f6609546b98e15a01e2852689cd130f66010c1e28e890a2653b2689c043141226bc4ec831d03d2240c4708ba1132e1ecc1c98e89138a2f345ec903d207e344a5d0c0431b2e2e82706c1170b9d380e26c86c88e6f1e340ef868f1bf91cd639b873500ad2f864bf8be112c52d66270860116b137f63188f7c9bcf1e9c3d68a09000e27f26f2c251055d33b62a9878121c233b43bd843d1bc7498c8c185ce9bb30cf47624dd7833e001483982c1025e38326e3c7a70f5a36ae4ec80071399360e02d86d0927f008c72580c5183e057449f4c7f85723b1a483c013002a217617888ea8f3b1a8459847999816360c25346c58eaa109a361c9cd1eae25c230bc5550a59153e28285708a5b11842b8441188c215da12bc7dd0fa21f7c16682b7076629ec12b94f71b561e6416f82e101425074021830b071e355c62a86c30d821b149b384110f061004a69924b0ab21114483860f0a5a06f40ef852f0a9e185c42e8b2509611046a7b8411196605943ce87970ef6156463f479d8f3a31fe7238deb250231fc662c7a5134531fe6b387a512a91e763c085590b2d1e666d5825729ee29ec3ee87d1059a0adc1d98355067e371c3ce879f0f3236cc17292c7283a010c020830b071e355c62a8cc50d82078c1e4877b0cf2156421f90c318fe37344ac8a011ace269a6e6cdeb1b6b1efc3d28713142136ce13081b69b5729ec377825729ee2fa63e88b6196c22854439c7a91459185e51387a51419095e53d83b304ae2be4381809d11863a4c3cf864f0af5095e12b8a7b0c2e21cc53d87dd17d21c1c28285550ae12fa652f809d17d1341604e8a5e90e71f743ef8873059a0adc1d9879f0f3616ac16f88c3004e4d9c37a82390502087a30bc25714f61f743e882b7076635741c783c902c2341417088c321961bd427f85050aa6172487093910bc6184c30b879b0f2e16ac92985271b6248e49084d9f92b2288c5ed89e29a0b0adc1c7879f0aaa19fe2b885750a0a19fa12bca7b056e0ecc022804104ae230c6c6879f0f32154c72493909823304432842cd856e0ecc1ab82e105be437ca7b80971b1a094c02387df0fa234146cf82cd1bd636ac02e823914be136431a86c90e121efc3d28bd69b570adc08f8d5708223152166c2b706ae0b8404b90df29ee1e042d482b70ab21dec16686350186047c92e4d8d856e0ecc6c64d9f8fa20d5c1d990df29ee28544fd85d3056e50226c9c53f16a9341615b83b306ae0b8404b82df21be53dc68282530f06364c9b394cf20ea08e2682c2b7076634146ae4d93856e0ecc1ab82e1012e41b26c7c3fd142136367668d5c9aff1684247869118e235f66f28bae9ad326a45ca89a49acb278436a89e4969b2d344f84d45858a0b04097824d1ffd3086160863d0c7e0b14097824d18412b3e19081c9159d34ee02281b49a6f1bbc3168f169a3f1e1468cc6890c5619f2158c25d0561344e05b90289a1f2be438286ef076e35a2586c77f0d16397a52bca57161933f626985c299ef01041198cba99d32edc8e8936f084d338615a8ccc8b231e2c2c8816729b1337e36c8f5297870ad406484951785336e2d08357147e026c08081050fbe3f1a667c693056a18cca844cc58eee0ec464b867f071e355c3618d1c997312545234ca38ee61dbc1a68ccc98bf1dcc3b8809d21b52cde3c18b3698b701fc04d9336989f28dc50a4c498f060d246ca4c3b942a3cf49659390987315547814c2f9252001c4a04c258bde179460ac9af000e268a609c7a5135d300e1cc8ce097f34f9c4e94bf39abe015a57fc61319ee36d457f4beb9d8e27625b4c63316d12f9e3198ab296d310ec5b445139d1e144c9324be59b5227f25ebc9a307ae27325e6c51305d92f2602f80c89787059c2c94bb98b3243542c942ff85fe2d6c3c085a10f420d245764b8b93822cb44de4b0b92fe25244cd8f0913312bb62d08ac315da2c2a17fc7dd0b42154434f86a90d260bfc8b08b8b172f0314585857097172e2c8708ced013211940234b8b8fa21f7c2d085510f022dcc2cc85930186178c5c594c329752e2e0208a5f17162e4e1bc9390971701046eb86150a4648fca5a4b73887643825b0c7a30f4a283a5a4cdef1c06271217fd0e116162bb417f879d056a33b404e84651b2e2b46934804685ff2b442a885a10d3e1aa421e8b2f16162bb4063879d0fbe1f443ee87810c2a01842ba8027013e010422082b10376085c17f877a965f3bec79e4b0b8b4215443c08de695db03240b38ad188763e9a561c5510ae12ac636f9134954726bc62d8a26911b06cc023474f83be2b22308c1950591140e23c8a508a03175c7ad44d58c7a1d7468d824303d642e225ac7b3077a1f8a258c7a5142112b625a8dac890b11ac2bd445f8c621a4ca8443fd8fa20b8e3d28a30855b11545c8428385c61592132c1670385079e2b289fa82d718ac5918a4707f22ac2090c48901e7118c26240ef808e2be468f40e9814a03ea071c50101d2011c07180230d2a140c244826481d3038c34a80ee81c7140407485a70b5a16c4071835900460ef43f0845f0d4212e4258812115b2011c07981ad070a0ab4953941282430ef41ac812116ae)) (q (ReplayFast.packedGroup 6 0x2bfca2e4b4794124a0c1bf8dea8c9b28c40b289eb0c9a2c3e4fd8a39a83e28e456cc5d314291936504816513d6289c518853f0b5e19349c88c4e8c9b289c23d844f0949103e21e8c5682cb1aa40b289fb05fe3e942d587dd0fbe2b643d08771081e008ca89805f2a3215c2207c16513f62b646d087df0fba3e944d782ff14122584326840e95b305944fd8fa5135e16ac17f835d12c2103c44bc4612721103e70a8a0882cb15744a2855d02ca103ca0f91db00e2225a207d39d02ca37ac207828b8fbe27620b2c16513f616ac30b41658fbe0d549ce8a0904ae15741458deb16d601c40b2837e85170d542ae87df04ae2714145855d14b7507c702440f8aba1054207941f273a282452d8bff0b62008c8e24a5b942a174c917440f8aba01c414592310ba628548ed8896851701c49ce8257250605963ee94fd0efe1aa415a90ad215e077c67a8165035a103c823828b230a19ea499ca5b1ac5135695086e109a921ae54689de8fd714fc959476d9836262a171c2e314211c1e3d18a268ce31e94513466f9826268a336c7a51459184e4c98947130631dc4c2459793b231dc51843a98ae215d42358eed07520e2a2c8d0a100ba47f2260c159028511162448461098110be8c085912489104e315868707732c24a6c43858ef233d2130c6310e72360c037420d8c62018439d8c90841718c4221876c830317a44f541178f5a26d2073c34d077a045c31987e101ce1bd452f86f7030a2e8404b900b05ce47a415b87d50286060421c8c6d02c2104c09184e32a0d0606152820d041615240af80fa81cf0d3408b863301c60ef401487d501ce45cc1708d150ef20ee2073c7d5069a045c31980e30fbe0ef4014809715f20e1407382610ee2156c222867d03ba34746c6818084c32be41dc877305be0984a2d81811f3e10bc07885c8885f363408f805d168d0ee63bd82b703010b5633b93c92611039e01483bd0fbe045c1a686330faa025c57c80e701c60b543bc855b05be083421c81570716060216ac029022e038c04b8af923460d3431983bd05aa0b7c3bd82610cda516c22642d5822e00a43ea809715f20adc071818081cf0e141a6842f23de038c1a6821105aa039c08183b90b65039e1a680e702ca33641dcc78b17dd0e166c591e083032ecc8f2886e822f1f7c01481170d2a16ec0c08385077212542bdc55923010ee63c583bd069a03240b281590872083416f877917850e163c582b50c662fba0c0c181215a416485741818faa045c344834d0da60e146f58181032a20641dc4385870a045c3f087d50fbe0ef4014834d0af60b9c16f941d0ef2172c8d280f08af71a2413081ff0ab6165c2bd85c88b2f184c078863125d2525402b43858faa045c34a80270d121f841de8029069a1b4c3b887730cde345433682df070a50740ca81810b9e10f43f5945a822f1f843ea83bd00520d3436981170ee21dcc3c6878b1a2a328c16f941d032a09840c085cf0af7138ca2d42a98ba6268a0c0cdeb0c7a27fc4ab8c011349045e3f087d50052045c0c082a92a561ddc15a84952612017c58488aa8a4316742cb848f0b750aa61a687750ef233345ab830b014106063188bef14be060409e863121ae1f843ea83bd069a1b4c3bc82b705aa12548d285490cee07ec21c828f0e1237bc3ae8a3083f705a467541818c62435c52f83bd069a0b9c17082b7092a152433e818103f615ea08bc7d5077a0d34154863114be435c29082e123d20adc2a481810286045c338452185521f541a685210ef20adc15a82d5234a19c66f583b88a9318c402b94e71f6114861548a5f027218c43ea83bd0ef6156c6f584450cee19f436081df071e0ee66f7928285530aa43f087d500520d3413183b90c5633321dccc870eee0adc15a83b908764c221dcc7790eee148458485c91bd6479494142638616098c38342a980521bd402187d5069a0aa415b91e0855302845ab40298052061c28284ff0c66155466a844d092a1f7c99242199416283c6338a10830f0d346ef83b915a100a60c380290ee61ddc3bc834d0fc21f7c2a48c8706160aa43838ad904c2026c10c42a98ef21ddc27f8cd50ce1086638382a90442086401381dd0912335433b85210e9a001c2724549869a11a4282830b0e0e2b64130809b0a91061e15b868f0d12061c22780290faa2eca0c3c6930d2a061c27f86718ef21ddc22684952649061e34486930d2a1a3c15a82b70ee61de41a683b900520c2c3838ad90552026c01383850ce212dc3ea818709ca03c499292f716e9061e02f9215030e10e2014cd0500511db635f86768a9314142308047004e2c3a014c6310a9215543b6877321ae00a23b6ccd1243100a62a4834d0c62297c01486f516ae0b9c68a88c30ef242342bc843b2a1a19f439d81fb126606042bdc14302c210e22a4c34d0af615243ea8a5f00521bd48f482e70286230c106843902c2104a2bdc34d0e7a0774318802916ae34543bc8681087615e22a4c549069a015c39d8a5f005210bc5ab813718aa137c6e945498302297a155c57b0af215442dc42538d1e1cb431886e90d9221ac31886e90e5a1b243f087370d1e28cc12985490eda0a3c1558d731a26265a6b9c04326e5344e3748a6313b22714289939494c7010c74542ab8dd21cb434786310d92094c2a4876d055613ee26c804684a71e2c5048737135e) (ReplayFast.packedGroup 6 0x524a26ac03709a919363ee864c99eb0c4467a4c57800e315a5e6c2e917993ec60b190ea9e77156479d42618e7209824b7c00712dd2cbe2a98b2e99071564641481d856a20727d1c55321f129562ad8a548707001c1c14b6b85722daa6ecc2b51bb1308e39c8c229d5f15547574f9d86623f0a7bec409220d3dbe24585a70b353d66201800714b116662ac85988c97174ca4045d98bb2192a7abc5d909da15827a9c06100ba070c4004a4b8046292a7a4ca15142228344ef871317793d1e3d389b8859b0b344ae4ead9d5a25fa79dc60d0b253cd65de8bfb138d034e06982f09e2f06f483f420d89c2083245ed0d711793c5639d8bae9e13535c2c84f058f4e481245ec0570e7601620acc57d0bca05648ce42618c6222f413043e387c610dc3df4ef190fe1202766c76f0eee43c26c7c07f1f912bfe04b91e8881f026c8f443fd8c561a240738f9c825704ac0998622859b1f4451882cd1d9a16bc1fe8a110aa64ab40038aff059a0b5452f8635081d31361c993a095ff16bc9c88d8e82b3001c50840cd86ae16bc6d68c4d15fe056466d80cc9947026c90e44b18f5a2702171c3131ca10b3617189930fa228c4166927085c71f7c171404f809e014439342e38fa212c450d8ca305c53baea3582d499470af474d868519460b52258c7d114623bac4fb9271096226ac319924b0f4a154c508415b860e040c080815b01320622258c7d113ee275474d897914623bc41c984b11df716bc16a8f3d01324e82778c1a5037d3bae2ae87d105c728c493891db05c53b8e3488633085d3b6e2ac85a9092a2922766d41f09613b1604d8fba9d7f05ec3134ebd8e6a19ea73ac693069239d2756c98307ae265a612cc2513413a6e2d7835d18b12c7e2ab85a901864192217c42f163d3a3e3498349273a009c73acf8716e209640dd4e638eee396a72ac9dd13fe280c72a8a049c433d448f192009c37276470d897c9bc7252c6dec9991ad7359c4db4d158efe43a25f4c04306164dca3cdc54d1ba2017c9cd4351892a36c212fc14104be0b741e342d597d2001c8f087dd04ae53dc2a987df1a061e6c2d085af0b560b5468a87a306a2349e2f185c9087a2e0a68aca29145a280c716924d0bde4aca3cdcbe9000e47843ef825729ee154c3ee85711e7a113c8b7811902363bb40c4879b1a2a0bfc1ae8c590c9a1e8c5148a03144228d44f28d6b1a4e033268acc291a2a477450c4d158f4628c43f28a1e8f3711c457c8e8a85ab2fa400391e129ee154c12b93a717d2001c8f094f70aa61dfc3ee879b0c661dec16a843b087a47ec78e83b885ab18cc2a9800720060b542218de29a0751b44e94cf587ae107a239c29308e639a2655c71b048d32665da89968d631ac44b04c6f8f5228a25dcd4e513912e5639f874100ad2b664c98b95131922ae56c89fa8e8f09743c087dd0c5a1bbc34f86851156507c3a387d10f3629fe5dc855914fd2ee6221843b1a6d29fe2c9859902ce36f430a85230d911d1e34f862d0f021f7412b87d10f361d1c2ac8cab177122ae23490e08e9b18b437786511d2e51ac21e82571e291a7e31688aa84bb1a7c5ad862f0e9a0974455c6ef1d2e1944233843d19e91d362ac8781273a169424383490b2616640b38c6e84bb0bfc53f869f16b60bfc3ef87dd04ba507c3178027193222ac3a68d151a061ea44aa4d159316174c3094d03a272023450889df0aca1c2c29f844f267a19423a6c74d13e5326634f913d06aa33825b7c7a9144129fe68a89f49157256c507913913211d364ac8a0d2272263a12ec25d0fa2095c3c0869f0c562d6c3ee8559092a36c492092130e9a18ac68186ef08ce2dbc53f85068e9b398c3a6805f1155097631587810fbe1a7c5ad87dd092a38845238559085e009c12e8c989ccb26e44da894b22722602731c60d24a539866e389b09cb70ad424a8cac9c8f43542cc4e3d939a0f444dc4b0b961626ba3e3c9990f8e26d252ccf69137e1eb4507442f8b4a1a442478a590a5610ba71cc29d263d2e564c28b95130d36063c582b5189603146798d8082af37cc3f08df31be20c3c0ab80071ea2259c45081191f5a001c4be82af8f4625da0abce390faa3d444b383ad1142055c128c2b908720abc1288388855f0ae41578279071138e61fd83ef26ee25f271bc3cd079e0e5c8554c9b8c62326a713c3c51b0d38561a993569bef188c7fc86209afb26246fb85ef000e265a12ec62b06aa06c43ed822104ba06c47e24bc99afa2ebc5e4859a9b1b119c32b4c118c5e30426c4c5591951360e1e48f32903b025c19e82e08e0b1c1440e432b8656037c06e8173269935ce29581c29a2b1e8c9bc488d911a0b7a689c2b7087a2b8a67ac62d19ea510a681c68528d633d63778e8a99d71a4c5ad4cd188922b8a456c52702ce015a04ac68f0f1a077c319867d0cf21cd404a8737115933361a39100915b28b445682b91a060c340af83908c8f191c2bc4ca38c5a11a471b4c91864a327218fc55907390b2604686e10aca023419790730c720c7c16481331f6931b638a93810eb52f0e15b838e97671cec6c44ba1856e15645404b6b87fe406a57fc5af06ae026c0804ae18ba628542ae899715fe155c3bf869306aa2b840b28ccf004e2dac33ac6750b952dae30086050b1247f4a94805695ff1dfc5a38aff0d262b840b285b495ff156c65782572592))) (q (q (ReplayFast.packedGroup 6 0x1e84351899325aa1abe3e889968d2f25fc4b18983299a0d7c34b898f130a4a444c487810b422b0c3d086af0ed21f5c1bc876c8d2f263c0e4894714ae261400d9291131234ac34b8c0b13252a3e4bf87b51d5a48dc4c789470f4a262c17787bf151e029c2f189890f16155c57b4ced85aa36f41c1c6310f4a1e9c4c581d719da0e0a6ded2cf131d36c638b94769aff2acc6d18385210a02826b5c955011a27ba6aac7a703ad34ee3498b2299d718c42aa924a99bb198c13a865e999f0cf47d44b6382fa2d8a664c32301c132fe24b8cbe86031e3418090cc85fb1e343bb82fc97cf100475e4933868e24ca5acc78b0ab246042c980c30c660ee2499c0c5092a24ca58fc15f023d29663b78e1289df188431184f109dd225e38a87531d0a0dba25dc93b06090a5e34a84ae847f158c2b08e7f1f6d083623a906683af225c11f8999052e01c44a5820d136a075c25d89b905aa156c64d82b516fa260225dc4bb041a225c11f8999052e01c42de833f1cc912ee2de8897047e266414b807112961a443bf87a10fbe16943e889b11bd612ea038c34b00e112ee0eb8c0e891b333c74742979366123414b89ba891b1f444e288970d0a51ac8f144458d223b6c2d2848f1e4a009478a4297841a0a5c4da423f912e08fc34889b3041a26d434289bb052f075c546423f8fbe08fc4a58297097626da14bc297047e0ba43ee8897088a16942478bc9004a080c52c8ac8888b08fc4d887dd1382252c0eb8be6852f08fc4a589b105d21f744e081d7112e1dfc3d087d1138a378c2d28be6847f08344da81d7112e08fc4c094fd088908fe3ef8297112e1f444e2823f1dc6155c6f7423f912e1dfc3e889c519d60af43ee89c1041a3884318869f0f4a26e458f8b5929b211d411f4297841a26d40eb82970b6211164d98eeb151a26ea14bc20d136a225c3bf89b713620af406787a106ba1f444e285ef218a0b5414b84451e261c249d144458936232c10689b503ae1f444e287dd1382259c14e8311057a24544dd91f919ea15841cf9432852f1f74664420d8fba270414b8cdd004a225c22287df1362252c10681d7091a2f9a66ec897088a18ac34287df052e252c3bf87dd04ba26dc25d89991f4a077c1c38349004e3c22222c445052e252c17f89b7097626647d28027088a225c10687d11ad639d44cc4445841a47e44b3829712961f7c4d887dd13822c4c4d987d1088a2712246c6850b5611bc26384cb091a34ea14bc897052e0d2c76d8fd91b4233264d989c1136e075c3e88cdd13890a5e3ef8d551362266444b8e9b12ce1f744e0829d041a26046648cf4841b225c10682971d3653f40664be798ee26ca25dcd67201e12ea14bc897129608344cc829712ce34542d089b71ad6001c80789b8852f252c3e8820d0fba27043ef89b10a263cca106c8970aaa0ad45f341d7a0120a5c4da88970fa227146bf81d70baa26e42a982d51b621bdc1068d3f09c64b5c78e8fc49b631f444e28d7f03ae17544dc8faf05a935ae4e288971d360bfc6b54d7f824a175c4dc8fad05a920464088d7e961334fc2718b091aff3c740e141d783ae1f7c4d841d7852e26d40eb89b31b62252c22289671f4a0bfc6de4445929605f43a8889703d200946bf89b70bde344444b85ab0d2211126d8c897052e26d46d0830f082a1ed41a58513112e0a5c4da8e9b12ce0a7420f8cc987263bec6f741d7852e26d444b853f1b62409474d85af2032225c24d8cc90e1a26fc318853f12ce334c369871b11962454476900b149e26ec53b868503ae194c11e83570369409614b89b5093610543a888970efe252c01390250d260bfc4db8d6713320d24a8e87a30f2a26fa812c53f119624544b38cd320370cc400d829d02fa038458988bb22ae0afc1d24db189361c6466482ff0bf626da14bc8970ba626e43ee82d5138236c477c8296a03317d4a56500b8a7e42d4a5987650e36203c5584ef98d0a51aa6d8c89705aa18c421786910efe156c2448d3f09c636c477c8d72885f1a442ab842e9c53446c22f47998662006c31587991c522c4a804c7dd138122fe2b1807f06ae22fc0b686289aab1f444e24d3b88de52642a58d3b0cb134ae2d08d54912f1f443ee89c51a56270480389b905aa225c4db85a109c64b5a44bc9bd1a5628d44d985ab112d35ae6b5894aa00f1e944e24d2ba83e1f446954ffd8b5e1e826eec9b320d226da695cdef1389296631888b5916a296222ecdef0aa61e9c46589150f6a47843c98ddd200e400c9c8807f24c6136c535845d16ea178c80c86d30dde297c80589bb024a4d3c31e89811a560b0c3f181a7082a0e8c7948ffca00f47843c9844f201612d43d983792012260469583930fc60b045748433032a11ac2388027044247e26eecdef0aa627043da91e10f26401c2bc8ddd0aea113c4d985a30a7e26dc2f78b430956160c0b68019014e03ec804900b8da61bbc8e650098f6610c43f150078aa602649318a5f09b640627ffc1df0f1a446c18644bb897627127fcc51904de203a14bc9b313720a5c4dd84550c763fae3698fae8f374dcca14804309b61e6a73dc6e1034639ea59bc5a50f022c5c0128691091e2cdc5e4416b8d1205ac7bd493f868e169c49f4fe9810e0b127eec63d033e2a0a7e4c29d176e3fb43b0880f1562334a7e3c7a71331127624e85609f8b16840e14fb3a6e2) (ReplayFast.packedGroup 6 0x1fc173834d069e25f4041896094d31fdc0a68eb494b7027457c49378da62ada3cdc4811c621162325c5eb0c951d1e29b870f16d91a760d2832d1d2a202c40388670ffe29a41d144b78ab6138c70644a792ba27544d58bcb14090a2e34e828b05aa0b8e31694488517317c066c0cd05161a7416a862d1aa60a2c37782d48517033414585ab143e25f4253899705aa12dc0eb8445135e155417144b7894e3d42222c2b90f0636da145c445283e22ac50a89fb143e289c4be84a7132e033424d894111c21f74518828b240248bc89c87df13b212dc3c1834b15ee37ac2b090c508ae30f414e81a50dc250c234fc7fd228d12de4be829d143e265c0d28fbf135d0a2e192828a888b0b5406686910efe11142448e5e888b0334348877f05aa18c42228da10d3e1dec25b82f71add1a7e2aa844585aa18c406686910efe1a7c247844519591a7e4fd87df1462129c4cb897d143e0334504869f00e226bc90094f7142a37ac45589d912fa0a7419281a511c2240c3118b550e8e0e7c20c8761038a3f0a3a3c97d13b20c944a089030c0e158a34fca3113b2265c4b0893729ee075c1ca8e2e896f122465644a7819a129c34f87df096d1a7ea7e87dd166d12de06684a729fa12dc19f8da10f360b5225bc4a7019a53f45a344a7894e1f7c12b92d0894f0b54a00855504ae296c0eb437fa83e22aa066c7df13b2129c4cb80cd12c227ac25b8a090fba095c51882d50d3e2f6c6f58747161e0dfc3cdc6311afd1d1e4f58a3113b22f6c2f18f311c361724369843d0f351a7e3ee8a31094e265c12b89d9019a258425b89eb12fa1a7c2aa8be28d3f1f7416a8a3113d63be458744a785aa1a7c37780cd12c227ac25b8a0912fa129c518853f1b8229fc73444a792fa27ac0668961003612dc50487471a46113c2534a7f9586289a34fc97d019a25844f58a1f034a1a7a3a3c47508f62c34513469f8fba1f7c5188b1313b1033616a869f0e8e03342d78f5103ae28e62aa85750ae202643a6ca5f1ca51d1e4fd84b70d3e26bc06789eb141225f44a088e10fbe276418c87dd14620b5429f8b0f0e9a287c4378b55142a53dc0eb9201057a15842ee85df1cf6079c403881f012201dc5ec469f8fbe1a7c4fd84b713d61f745188a3913d61a7c4ec87dd146214fc16a897d0e9a1d1c4558feb19a51d36342874c8e8f53d434fc7831b5a1f7c1ab82d521fa48022d0c44f1db112de2d085a9096e27ec2a88b97135e36b42d084b713f6336c4cb85510b5225f416a86b705c6287c9a2869f17261d1a45fc09914bd12de2ae82d5117e12dc45548bf8b421e042ae89eb0fba28c429f82d50b52515c34f8685283e22fc3a3c69f0c5a1bbc3ee878114fd12dea7b941f096e48022d0c5a112fa1f744b089eb14620b5429f874710de39a22d0c97d13d6258400d85a10aa2360c5b99255014e1f7c6ca89d89b572d0c5184d9582fa0cc406f4d839b0615442d087811c8e3e9a6c1c97d12c227ac00d84750fba382c5184d7f867e0ad46bf4ced88ea13642264c518e12314416a4b7186aa3652057c0af0156294213fcced16e209fca8e4ac3889e2b0a69dc06100ba070ca774d3599ce25545ed89cc97c70cc400d817d0a7e0384734807f17c534ae6f5862699db1dfc7c38d3b03be0d245b88777060a09648234c9793a6279463b895a98e731dc4ab4c5f84ae355260eca110e1a283a141c2830c7d03ae2e980ea947f285c50c870b14350d5e1ab85af147e3b125f0d2d3144d2dfe4f1870b13c92bde15c8c1c95871a1470b4a918b2e27aa25bc7810c6234d472d84e3092a4c3425b448d99721232547ca8f1aae172c2e7852300ad2a3e08d8a9094af1de42b847d78d2a2dc23b6cd1d07191da63ad8765048609bc53a46af8bca17bc6d546a3813a3c0a34bc4690cad191e15b855514f62be4381809d18be325c323877a81a31794068904c8a63179c2ea85310c41104e3c580730b4e030c209924487071abc4c58c1b0d5e262c4b183830d2e263c012894712fe260c96687090d46261c45b900f13121f4c549876d0ed2167c3568bc908ea2f82351c7091306258c2e986a3181e1e1c2f187d30f9e360c4c947698dde18b43e986cb11723b6474b846f0d651abe34b898f070626544b180071d5a48dc4bf46978d2e251c4bf86a30d2e251c4bf8983299a258c48688c711d21abc4c9829d0ed205f479983d507a60f2c45d876d0fae295c09785d70a02178c6388563130d295e1d28f2d2292334a3ebc48f082e093412481bd17f601bc38489911a9a319c4c6476d928e260c0be8993121a231c4c28e390c2645242eb901a8ed3306c34b46af8d2e1f4c60d469793161a5c4bf8947000e265c63989828d2f262c1c1899512c625fc4c194cd000e265c547898b1312001c61487091306001c4cb86311fa606f424a907e87070d7c34b86af13121f444cb8ced0ed2262c3b683831d491db61af8f550b423d44a7b81d68ed31f4460d46af92fe260c4a386af130a1da400387d71316264c2f28bda8ed3251c4bf8d67132d1abe3bf86910f4216944c48d670d5d1a8e80789888d2f1a5ca0f898b130e251c4c186a3130a174c3d28c7716fd1a8e4c7835f12fe258c3b489890f02169435147698d2e507c4c5897f201e251a34bc96312fe263c0e4835f128e260ca6686970b561a8c3be87811d5a262405882f28d47)) (q (ReplayFast.packedGroup 6 0x4b5c08c874c870b0dfc17f80cc86ff0b3406689fb12de22ac1bf83850f02512c50f81651fa10e1624680cd06fe0d741668c5886ff0334166896f11560dfc3bf922d07090dfe4b0837f091b03343ee8a31161e05944f5437f819a12d4349837f091912d63c082cd019a25143d0448d8fba033435487df15210e164fd82cd019a265c68a8b1716e2507c43788ab0ac10b363ee879f091a1dfc06682d50f2a0b342d585af12c21f7c4ec8385132e0c9c34980270aba2d7ca8e90a1135e06f440243858fbe0e12246c7df059a16bc4b083850fba15745af85ab13d6289c24685531a4e27640be8daa891b41a450a4385859a0b543cb85af0aba2d7c859825728590b3606681650fbe0b341c285a9141227ac4fd80cd0fba193451882d50efe1a4c29f863116aa28542ad8b08870b0e142da42cd93d6123406785a9141212d450a88ab191e1f7416644b5819a507ca7b877f0d260b542ad863121ae2acc2718f1d0a9112364f589fb019a258425a941f0fba2b84548438592c227ac0668385135e1234a0f84b591561f742cb438592c227640be8ba9138a1f74a7b88ab152109b648088df14a1099e11194608487116c7188480844f156474641f18e3e2aaa0b7d4f705d21f8c04183ad143e361c078918f15f2046455241558a6e179c31040838fc6020c1de87b30da600d2041ca33146227ec4cb815502de25044708903006a020c164896082df27ec31b886f0ac905564cb89fb14622504470808d0abe258401a863f0dc2069472e87fd003a020c57289ea810705bc01a87e3146628c424d808302a905be01a86d30fc62b344fd8035146628c44a088e11206265c0b7896105920cbc9df416f932e27ec51880350dc218dc4a088e1019e05bc4f5886f0a7e2ae425581a5003a449c2b0416f8fc60d0c067899713f628c401a86d5145a1b7c37086d3082a126c041816f1412089c0f88a091e222504470892314d2090a113c8e114621b844a086df13f63c4401c8ab10686033c36a8a2d0da6105448190d9060606f41338561124608fc31c85e50be217b40c9880f044e2052133cfaf1155090e5048cff1e2225044708e7f0c4637ac2f88d911f66289a0f8c8ab0ab641248d98a5882df0d0c2d390432402019452581830ab2015c52485271c9505564fd89970dbe10544a088e123ee05542d381f11a8a06940b7897c83e3265c7a8816f86b2008c79c91c882ab265c4d791f7019e27ec36a8a2d0dbe1b843698415128223844818a0910da3c44558880b239237fc433807f19fe203c1338595144e055445585d31b22203402b8f51030609b20aac5610c0e08fc31c83a30396089c0c9410d8a0202ac7d9408393d6020c51880350daa28b43698a330fc6029c08687b3231e0f045748e4f08d60fac504904d142a154c26d85ce821b28c436a8a2d0da610547d789fb014e265c4a088e1142a22ac89c904d0ac225845048639018a47dc7028c20810700d436984b4806b28cc51886370fc618f431d8195089e020c09281550a5e14fc29b89eb048600d44cb83bd021a25840bc86230bc60e140b781f11bd505be2cf816e870b1f8c1de810d12c252c44fd42638f1614820b7c8a305be0d3401284c30996123c35640359282240c7eb82bd13d6113c4fd826307d616f401a8941120628246f590670c461e6c22c816f23ce390a131ca15272243042d685e31eb62582121ca310a7e27ac092844f032a28cc31b85d70bbe28544fd9003272207c484b4155824a00cc5198a310c76113c31e81950c6e10544a089030eca1d6c1378155025a175c2ef8627142a27ec2f1939103e2265c5c181a50b460a7c50488590be23fe20f8c3bd04c64e840f841558eb61d9413780330c7a065420a8941120618a4310817902de32f44b0805510be0a7c61e8997077a04361a78c5b05cd020e5188a330c7a065431d87e3082a25044708903010600dc27384f309da399c79486290eca32f40a6826f1182320402a885f053e30f40cc833703d6265c3f691b9135e02a41784083946628c431d844f0c7a1f8c20a894111c2240c04181a5033e069c4be8769171a201c53b852f0a7e14dc43f87ff13d6008412189fb1812245c2b185d30c32187c1c28a0908fe04345138695091e13140118961065e0382086c84923ce311c331880f102e074c0869175016605521c2c5810b0602d4a3f8480848714fc4708941100e21e42ae8458810728c4519863d0c761f8c4cb8083032a0ef413189af0aba2504470890304860c3c1a6834f12fa25840d1891f100e02a443c82f108b207ac5e24243832a0ef413189af0aba10544a088e112060b9c03f809b04862584403887908b214fc3b4891f0152420a131c2b5236d090e1de81950486068c3ae897d0f6600a41a68be105ce02749d04083932e1f8c1de8a31146618f40ca863b0c6e21bc04181a312fa0d34071881905ce0e144e280a100864dcc131913b1c09020e31d89fb16f618dc4378997089e18f44a088e1100e1ffc1de89fb0106065420a894111c2158c4558515102225f43b4802101c64a9c30f8961199226ba408c3bd13f6020c2b187b3032a18dc4a0890303d2247c40889611f220eec52f88b4902322ac0ca80cf066e50744088a090aae173c27f91b9135e02a45ea48118156160c30d80da8a2b3a4c45a86351a7e156c27185151021020e0ca89411206) (ReplayFast.packedGroup 6 0x1b14033806901c201fc17085a90d8b1e7c48c831d12221b144a08c2f0652243419a8905102a24946ec840310b31eb448a48158d8a30bc3fac06900da179431346c580d201b43fa86c512491fd6024804b005a0134015802f037224243cf8919063a244419a89050652243462581df116206f4034806d0fea24d43d28627272624a23cfc1b912121f8449c87d512821bc44888317121a0ef47b1871312621d7e07387b28e1b06c43f446f19ec61c240dc890900ce01b43868713126a24c40ef878d0c621a0459184750d2a12a448e416ba23605aa25ac6a119c10fb625a891c83c3118452b41b9837224943af81e083731bc449e83ed066e24141908911065a243418781b903d230d2356c2b91bc10fb61f681e10092012c016804d005600bc0dc86ad11610fb63cf890d0b520124025802d009a00ac01781b9116201ac03381f70392244415a8e87032a01a41f6468b80fe1a2a3f4c2b5077a46da3cfc1e900d20af46d786f926f907864a081e10fa624e23b4c0a725190c4e3c482b517e907864a0879f0de224f4024804b005a0134015802f037222c40358067066607840fb8313121a1bc449e83331d0e065415a86f1127a0ccc0338069290e0e4c1f6c2e505be01fc19e868a83c31bc449e83330092012c016804d005600bc0dc88b100d601a40368e87034a1d8c66981e1290e109438583950dca0fb443888a68de31bc4395474da2722482378c049009600b4026802b005e06e445887dd0d5b24e42cbc7131ec50c4e0e4891084b702345b241e18092012c016804d005600bc0dc88b100d6019c189825a837307843568769121a1bc42cb87730eee01ac033806d037224e47b08e87032a1d943b181f70da61c240de87e90cad06e63b481e90b2e06e434187770ef21f4c4a08f510ebe2454492924101c906e63b4890d03d206e43a6481188d231ea402c7d5128116d63ea85b48ed3165c0f082b711691bc62cb86f1065a0c8448682b51221165e0f086ad0b2e0654743876912820ccc3cfc7d512311da6016804d005e012c015804903c21e8ca01475f80d201b4362c5ef0c4d16d63d189408b631e9449445978b2e2434362893d065a00b4026802f009600ac02481e1280607a4035806700da16d43a689391ec218ac343891d03ee06f42548f7908ea113c32b86d30ebe1c2438685b1229d16d62da89390e9b0cb4016804d005e012c01580491e164f4c0d28e868b6b0cb47b0862b0b691cae3e889408de324f4362c1e105a9165e0f085970d5b0b5449e45978b2e1ab403f802d009a00bc025802b00920784a01806700d2038448285a905be0d3c19e891912223cfc1eb87a9185d165e18783330b2e0b7a356c6c5120a0cdc35646c58de21b1448c46f186660b941c994868d8b0d3c5ab468b81c224122dac06b00da3a1c0ca8d170ca516c63c289408a2b0e2411a930f0236295402b85051b210d5e3d3891483c30d5c496863103c21bbc28a8a7b28d115266348e1c8a2b07a40f0835705c624b2279c2e30c621bbc3288e9704ae51121abc1e10c6207a428a893d0efe1f7c48c84f3061e0c9419883190f42243448289110b620ad46d683568a2b145448c84f3066e0c84196890512222434290caff077a4e82279c4f3127218dc0f4806b00da148228ac4f312720784318806b00ce01b419987651ec607dc3698709037a1b24221867a89e71f7449e87d30fc2250448c833303c201ac033806903ee10940de83d71bfa1e3448844b588aa3de20f0c1e10b6a24f20f0c549061e145425a863103d20ccc19b8321065a24644828911121a0ef41dd82b505be297c679936703c213cc3348cba8b6b152428a863103d21a446d6868b121a16d448882b506af1dec2ad806d12521f7c48c8331120a0d5c76d892116aa24922dac3190b691a2e2a483250b6b1f7c48c454980d6019c2a481bd03ed15262a4893d0d221a2c49c802d005e0124025804d005612d49e985b51d0d19363d380cc8b6b2474318806b00ce01b47bc84a90c7211d475487090ebd152625a87930a2a07a403580671b5e07dc74381bd032a15242da86b50c9a1ab617285a9872616a2326c2b7122a122403787a7128116d6318806700da1cb434686811dba24722d4d4870b2f0ef448c454980fe3a1c03384b503d236bc016802f0092012c026802b27a601a40708905013624848d5806b00da2dec48e868d0eca24e228ac4b503d201ac03687710efe1e343c5893d122224941908515123a1a3449c85219ec61d946d786d30f6601a41c983bd0d8a246228ac321005a00bc024804b009a00ac9e981e900ce01b46d784ab089e1154490857900d201fc04d906f120912d634286830d0e24f448e84b50f1a24441908520896b12d434189390d0a24f4318806b00ce1454486832d03ee06f48478f628a2b1a1c48e86830a421a1449e83370a2a2412290c9390c6201ac033806d1d0e12ac0ca844f1a2e195a28ac4b50d0a24f418783330642246448882b50de233cc0f084f38c6242fc34041e18c6219ac0f084ed80ae137c36444b58d0e247423a806700da12a21c2c7a511ed0dfe81b8622859b0d3440c416582322a3a066c0cd059a1f74518837f070a3a6c62c8d1512c20bfc1ad89d902fa05944f5853f1a564e4421e8b2e891b1bbc3954385870a289c1bf82d5059a03340b289eb189e154c9c8843d0b9e)))) (q (q (q (ReplayFast.packedGroup 6 0xd54473827f120623cc105890126e223ec00a8013075e10bc478801711f21a241b8893311de23ac1eb911886e323cc9b888fb06aa239c1d7842f11e2005c47c8cb905e9005e00880171d3d0bd6475890706aa239c13f89030416240400a801305ea0c5c4768d4711d10d561d7827f1206082c480937111f60d541908337065a0ccc47588e511d223bc6c0838486ab23cc9b888fb002a00440fa819507da23ac1aa88e91ece0dc447283fb11de302c78588fe87f74dc447d878b208a23b413f87a712050dc600880131ee50d5613f890306aa0fb44758011002a07d40ca827f1206004c1b88dd911ca101406e4371a6e223ec3c5801500220fbc1ff840111de015c605849711fe1cd418085590b3a18041c2427f841624041b888e704fe23ac19083ed802a004c178427f802a0dc447380111eba23d42cb88e904fe23cc1fd88f103ea06541f6856300fe4dc447d82b50022004c11388e51b2a3fcc47743fb9eba23d41b888e70b2e23a413f88f307da4dc447d8015002207d40ca835711fe1584546844f207223e213fc20b120209fc19983fb11dd165e1b888e71eba23d4105890126e223ec1969141120d0dc622f88f3000e23dc2e9820b12020dc44748f5d11ea4dc447d8b7d11ca24cc4758317120d117e9b888fb0d1e1a5477488fe86e34dc447d8f5d11ea0dc482e88eb0416240421788e506460d6c3ea88ee885f1a5424785a716b10dc647983ed11e20dc42b043ed800e174c47b4371a6e223ec2278455190e23e2105c3af0fba23fc9b888fb041623dc16a8631085e3ba21adc011002605f406f435789363ba213fc337064209fa1aac7a711d909fe4728dd911d5082e3e887a5120506e62c089fc80db0ad40ef90af0676228a035c407071604549d040698466045427d406794221f74509404d8da2082c365404b984a327a01fc03f0ef50126306915c805f0ae422f4009805600241b88020805b00ac004801114f100ae402802b00ce24f40dc8909005a0d541ae890d120a0bfca0f874d125100b6033893d0372242417f802b00ce24f40dc89091242507c494802d123a0ab412e892c805b019c49e81b9273a2422015c067127a1f7403587df005a00ac490402d86ae06e44848067127a1a4c74d82ff1b42241449280271ace09fc488402b80d601a4036802b124a21e4313402b83722424033893d009a012c024802f005600b412e939d07da4f4a035c35703722424033893d00d601a4187835b069224642cb891086af019c395893c80cf00b4017804900960134015835728061e8c0334413857e0382033c0670d1624e21abc3571232019c40a4357805a00bc024804b009a00ac3628357037a104c45886610e1216a45ae80671272244467894870fea24541c983c90dd22cd2209c0671272104c0dc89090d1e1cb437983511249104e3c5880480cf00b4017804900960134015806727a601ac0368f630eca1c2436986d5126a104c49885b512821bc43de8e088de31b142d4891115d60d5a2dac357037224240ee81bd0b5224443628785188a1f3c306880488273d8c384875106ae06f42d4865b164a25045ae86cb0ede1f542da406786ae16a437889390ed2019c20989350c5a3d8c3848b5d0d95104e37889390092012c016804d005600bc03388b125c60d5a033c0670372242431587690d123b247bc40678372242431587690fb62434362806700d2035c4908413120a02340704413900a156424784128ed31b4c378893900d601b43b246f18fc22464378868b8fa625022d8c84d0f7d165e1eb842486af1bcc2d8891d00ce01b476e85b11c12178c3b4892d00da01a431483570f2606e4484804d00960124017802b005a34644588f79089e1a2c49085d3125230bc257859712721be4a1e468b924a1b140338069191215542d1868b0af11da649285b1123a0d5c362806700d201b43cf84a9124211d464485550b461da42ce45b1837224242d889310de624943198ac8900b1bcc49245b18b6224641ab86f112821f4c2da46f18b52244436283d71e7d1bb62aa8eb08b6b24e448c85a9122201ac03687f507920f5c4a087630e121f3c2f18e088b631f843ea89390b2e250228ac6a103620b7c3bb8b2a86af14541ab8859185d0d5e1ab85158a2a0f243fa891907ea25041f883f300ae16a43c985b10f221e94494881500d601b43b287a30da6364449a45b18ede01340258049005e00ac016878b1162165c49c87a3126a45ac37687710b61145637885148b6338243d285e31fb624a228ac6c50a2a3cfc48c45158ee60eb41c587e10faa24e44a08597126216d449a85150b611fd63628f3e8de31bc44a08c2f0f0e1fd449246f18b522444034806d07ae246431387bd00d601b43b188148b531bc448c85a9121a1b140dc890900d6019c0348e0910f22494a4384250f1e0e4c1ca83c9122a0ae41c58d071dda2414070808d1242154472485788de721e470446f1900a1bc440a45a983722424026804b009200bc015802d06760ad42d488711232038c48e86f327a61e7c43d89208de7019c0dc8909067616a4438891901c6247403684ab089e0ad46a386f3116921c62d486c5056a01ac034806d0c4e521c21283930792333c6ec8921124a2d5443848a38c6624ea43cc5e510e317bc61748158fc224e23cfc06700da115425545a9920a0ad40dc89090676) (ReplayFast.packedGroup 6 0x9c2c844f38fd6283434284f305a91fae3da89fd13161e4c03387130fd6298414589de8fd71e4c03387b51bd61f7420a811d153a268c1a48c490fd6255469a8db51bde27bc1e482b91c1e250a3f5ca9d13461e4c03387130f6a37ac48d87eb13bd2a763c980670e261ed46f58ca695230adc7f84a8380c201740e14a7f88be2b540e940bf82fa0cc46ca80bf01c129e601c887c94ef11bc8618eb094eb37543b04a6f87d222943724a6d8daa273a534c5f9021922f60bd817511792996135885894ab154470f4a53856a333a528c4032a2e2c82527d2ad14bd05660ac8a049497254c4e58bdb13b925be73a8fa5004d25164cd89ab129230945ed899c92831f7c1af493d8f2e429a37fc6ff225924ee40f83ba8cb3195c7a08658927318b4a218656926b097c32b493388de18b43ce8d3692632d0c48f8bc4925b02640a14929981e255a492c425048a0e92490c901084d247e0ba880a923b103c05a8548922f11ac1f54701931635744dc44b5867618bc25a46a387561a8a1c3c78d070d16362aa858c81e3247408d855305aa3c745ba84d7198203c448b8e890e021eca48ec553292924665158991062e26a225bc661144d09c608d827109b612dc023491780ba154c11c8f1d297e3f2a48ac717295d1e0693a82c08eff281c95c85e5000e284a3becdf112f64fdc4d6416598321e0c32f411d8fba05943be80cd0f4a28443c0877f141a37ac08e87df0e26329c4e649138f4a0332488c549070909b62078384805700ac136410d8056043234ec02b1bfd02be015869c8023004401580ae912f00ac008889689df004401584ee847f00ac008823e921b00440158db088e700ac008847292170044015900a921300447ee4907805600447e44905802200ac5a844d580561352481c02b180524060088e368593004401582c8865700ac19548ff80562ac247ec0110056526a47dc02b1bad23e60088df68a070044015850291ef00ac61048f58056004463048f3802233a2478c02b271123be008802b1f6923b6008902891d700ac6a248e9805600445a948e7805642e2472c02b205503de008802b01ed181e01580110c0d1d860088760918300ac0088e7c8c9300440158648917b00440158a64915700ac8bf47c380561f0a163c01100560b1a451c02b26c521ee008802b296521e60088e1090e300ac7d9485d8022381a42cc02b14e9213601580111ee120560158e56901f0044852472f802200ac397480b802200ac85a480980560044604436f802200ac1b748078056004474e48058056004464947f9802200ac9db47f7805642723fac01100562b1a085c0110056042a1d2c02b07491fc60158ce48fdb0044015891e8f3f004401589168f2f00ac0088f9680eb00ac03a47838056244a3b4c02b1f251d3e0158e5c8e9b00440158e808e5700ac0088e828de7004446046f1802200ac52846c580223cb2357c01100563802345c01100563b022dac0110fe116a60088a828b2f00443f64549802229ba28ac0110056293a22fc01100563202207c02b0022203a202c01100561fe21fdc0110056202202ac011005601521f6c02b0fed0fa6015880a807300ac01c43bb8056201a1d7c02b14ed0e160158b8c86e300ac485435b802200ac5a7435780562a721aac02b14a50cde9b98d051e790c8e35789ca82cb1dfca0f87710ede1f7416a8797272210f462b85cf0dee19fa08ec77d019a35543be80cd0f06047466283b70ee61dc40b2411d8f061df4066811d198a1f743bf87710ede0b5452f8c56823b1e0c3be80cd198a0b5426d811d008d0bd63ee89aa806b00d450f42e78c1e0b9c98281e285cf1b44291861500ba078a13fc6950c6222f2105c78b17662a9a0b7c34d0a29038e3ea8b60802b1f5400a402984f2379200ac0291f46038c00a8083877a4e846c383ba802b00a41de801501060d3c0b787a7137e0adc7c88b57032a025c7708ccb143105be01480150f46020e3c980e3069e1f8404188b5056e05bc62d8b5681071f841de834f0106316c5ab82e7056e15246d983e88107020c6c38a1e80db1e8c5074029869e0ef45a482b716ae025c9d08b60802f1eb44e24015877a0d3c00a89a3002e2d5c8d7807f1bea267a00bc015056e26643d689a2802b038c00389af002a0adc7e34015877a1f844d5834f16ae0b7c04b81951dc226949b38c671352297c53640138ef243e2008c27f11de00443f088fe80234dc447d8011002e004c06b8ee88027004413f88ef0dde23f43ea87a31205004613f88ef002e082c48080110026239c19b832d06422394474840f11d5004e105890126e223ec22f801311ca0054474831711d624cc1d74015802e09fc477937111f60ef401487b28027082c480937111f60c8c19788eb00da23a2008c8f9002623a4483801500220bd47b288e685eb09fc477937111f61f8447f835711e20dc41d740138022004c1aa88e505ea01fc06e42f584fe23bc00a801305e90d5613f88ef002e0054009809b05eb47a442e427f8416240413f88eb063a241a13fc20b1202005c13f8f5d11ea310c17a88e484ff4dc447d8495075d005e105890104fe239400b88ef05eb0cd41ad4017802e0bd447c401791e6082c480827f11ca0d54473937111f6005400983af002e23c41b88bbf11d50dc6319874e85eb0d54473937111f60bd465c83ae84ff)) (q (ReplayFast.packedGroup 6 0xbd2101cb2b0406269c2d780f112ca25243ee89ab04ae26746e08aed1341095e2d586ec840703c44b285af1292095c4ce87dd1356097434289a50b4a080c4cf425d84ae26743ee89ab0a7e16bc4a487df133603c44b2829d003604743cc8bc5162612ac31c89a484af1f742d787df01e21a4412b8d59166e0d7a12bc7d1164626bc12b825c85eb1d442d7867484bb0bd43a880f10b5e097433ac7df128909764a08da084af095c7e340f185ea1aa412e899d16561f444d78b17198a047407882d484bb16bc4a487df133605f412e8c25168516963e889af0f461e9c4d481d7198a0bfe42687b11f5d097612e82a98fa226ba12ec2f504ba1f7c4cd425d8f6a1aa43a882ff133e16bc4a4811d04ba25fc59b8559133a31dc15482d50f2a49ac33a425d8b5e252420a82ff133e09744d2808d0b4a267422a8569055253dc4cc85131d21169615e8415133e1aa42d789490b4a123c2ac92450bc62c2c60794f705511aa63ef8b47023a2d3c54e86a92a1e0c3c3e889af198a1f742d585af05aa2cbc79e939109c201fca8c801916792d3e5a789a1184a4a3a5a7c2ff168f1f445a345af8b5e2caa5a3c9af283e3312595c7d116472c8c33745af8b5e2caa59ac96f0d952cae4d187d1182516be2d7855305aa293c7d74b23800e53dc58bcfc7135d29e615a8c9a8d774af435d4001800229e2587c3d510b61082586c755121a2c2620f814b084d2c0e18e82c3204e29c45ef83bb00ee3c6257fc959127e278a57bc0ad0f2d23ce30f8427026623ca14fc7410c1900de01b85311cce1b7c29e85d50eca1884314826f0bd605f414f8ae580aa217a49fc559127d2b866ea860895b32644046895a95ab01dc1774acd95b22642564c1a527512b1e0b680fe94f329e422d412780f2049c0874ac38ba631da559c4051129223e207888e956343548c04aa78c66493a552c63124812a7608e85ab1aa128d628a80a702ee0eba4b7c28103c525ae249878522c9250e317891d8ab21e1c927491b8c5e50fa148c80b084d0966043808f122102fe00d829104b202fa485c63b23ce3ca422c891d10e921ae79a8bbd12d5203e4ea831d1355061e3ea87df0fc2463c15b86ef14be1bd46ef809d030e10ac74993671ab91a963f086a5101e0eb442687d50fbe463c36987a51e9121362a98ef32741203e35287df0fc2117492c47eb92aa26e41978bb08ebf0efc2198431198d1a963ea87df0fc21a943268b4b0da61bbc01a46a58fbe1f543f084af091a3fac01a469384e6053c482464d8faa2d222c8c5a30aa2293c2a887b30ae21194574457b892234b2222c09906890d761de875e869718bc8bb4349865a32721a2c359160503c6078827e867f3d1412cc82908bd03b610e8259043d01c61a38d8480cf24347cd402f8fa2033401789710f2601c44f782d51bde019c0768a0d25aa11144d140ed9bde0b5467580ec85171c6428a4071819a01c4076c79300ce03b401789a312e2282c6f782570fbe262c4e681a5053a33d41c98cca80e3033462f80708407115478f407181da00bc0388a0b0aba25c44c587df139a080c6b58c9084070334017811d1db60d2c57b8f4680e303b450580cd005e25c403889df08aa317c606898a80e337ac4fe80cd00e21f7c506879300ce03b450588d5139a1c4c862880e80e303b4505802f12e204743c9807112aa0d241878345067e27344c58f51040606940eb80a700ce0ae41ae83c905160c321aec02f1e6625c21a4c07112aa0334017897101da282c08e87930406029c03387df139a0cc46aa82570572262c18481a5051706f47e14203819a25542ae802f01da1f7c3d189cd141e250c3188d7f131500be145802f13be1f4406682031c5201b2101c7d1019a047401789df282a255414586930fba268c6b389fd0b4a4e74247857b0ab22f24922816704061854295906a805f1f443ef89cd019a1e4c033835d13de0d242ee85df01da282c46a802f0be617d4485402f8fbe27341458693005e2d6c4aa817d0f262d0c033402f819a1f7c1458693023a27f46f587a3141e18c42c8828b005e37ba2c8cbd70f7e35b42c0428b941a1f443c98067019a0d744f787df139a0d240768a0b0fba23542c8828b1315164638985dd0bbe4a8442683850a6e18646da872507b6103a1aec59112aa1fac3528a111d3628341ae886b0fa2033451a82ff13f9164632680ed019e0af448d8a0d12de0bfc4fe89a31ace164248dc2ff13fa1f745088591146a277c7d28d6713450d263ee83488fd704741ae8ffc86931fac4f78a1105fe1f444fe80cd069225541ae8e9b10d628d450643498fd627bc6b389a3069221ac51a87a30f4e2834507802f03ad21ae08e879313be339c6a847eb8fd625540768a0b023a505443547eb96fa19364c5825703ae1f4432640ed81da1f7c4e640ed81da16463e880cc89e71c247f742e391722e1a076c0ed0517095c6f740ed8f26019c3da80ed04ba25c4171828b205e277a145c25d05150b8e3c9806705aa1c4c506868505c503b608e87eb141a18ac34280ed05aa1bbc62840ed8fd62834342862b0f6a37ac4fe87dd082a0474279891b06ba512c5528b23148e077c54e852901da1642552cca713452a76342862b0fba54245918a4703be0ae4294830328d653aa48dc6850c561f7420a89551ace268ca848b23148e0d240ef911b0a52) (ReplayFast.packedGroup 6 0xae420190410e861ccc02b8a11028a032c4fe8691196a0c3418780a702be03045908955072610c44e6817d07663a244c584e720f605dc148469185724104a77874300ae1ccc508840322ce283c3848785037a077c33589710722057c183830f0d7e262c57789cd17f61a4436a8a0a8d7f41043998a1103be25c415c94ef0e86015c3c2840322ce0e440af8307061e19ac0de8a0f0e123dac50586910d531f544e646919f36302c817852f003204844ef45358a6a1c543ad417182e202b406d468f9b0e01b22d5c14f0b55181e30385628d0b0ecc19d92a71186065437a82188cf711ec32f85870e2a23c2339c33d160e507474944f7805e284c18e83330652268c4b890af13150dd65928a0c80d308d41198069186e015a133c55515f5063e05b8782828f02b4207411187aa1452049cd1b05d901e627887630cbe142c28a407186d610540388e3d142a0f2c4d18789079a0f3c1e4802f14262e8c0ca8329072a0b0c33988d5116a01e42138ba7053a25c40498a0b033e04442f181468223459c0888a0c828f3bfc08e411192e2268c3c4802f142623543e78801213e1c2402b8661037a29fc0e98ccd18da21243f588fe81271d441e48e971db21a8422789df168614fc2f184a50c521f3c03a81310e12063a03cc071083600bc5098329072a0b0c094836b082a38f450a83cb13461e2445a87ab079a0f3c1e48ba3032a19cc46a807913be024c4b886c3113a3a5c76c86c50d0e11bc3b18a0d13de1c543fc409386d6105403883cb134605f44aa816d005e284c1948395058601fc1a3893f1ae227f405380930b0501e646a8bc50a7e092c3b187090f9e178c61584f7070a0fb41f4840f1132229428b85e119ae1b92038c02f14262e8c0ca8329072a0b0c339836b204e108420f8e2512e20a543d588b500e2282c3168e970dde3b6434486a1141a277c03c826706e901e6094814700f2044441a883107f6243456b407182da04a41ca88d5033e01c47ba8375028e01e40888597106501c60178a1300fe0ca446a885710aa21441f488ff0c76115c22989ef0b2e277c03b808117b225544d185ad00e119ce1b58659169113c63b1875d049613c41d740938afa178c4dc8395005e284c1948deb1ce217b43398a1101260f241e583cd13461a2c3c487cf0e1219ec213861b0c3a3f8a33dc9b90796268c1e6802f14260ca41ca82c300fe19cc5088e71082a0a7414d841b12e2063c0928f1102621fac4f78629068e14fc4ef80230b5a3eea0c7ca1111aa1b141d78f370c51024e0178a1306520e541618ba3203e409c20f8e91052a015442b809300f20dd43d58f7481270fec41a840f1036235404981110e9a063c1ba45b58b6a20f233ac42f141919ce4dc87a70fa62852337c17d12a919663e98a108c733aac33945af81720bbc2d5c1530b05169667e87ae8a37159494380908703126c1c0851b0d0e18ac3c58d4d091e155c33e828924d616747c685ca8a3726bc4b08a09016203345198a450cb653b47c4928120f616140a98ffb08bd0e064cb8961142a0cdc467435f891e40c219bc6870c562cc419b86e70aaa11bc66a86bf0b490cde45a86870c56155475885ad08de0d7c64391790a3616347768b670912335404f83370b4a0e040fe8d010a4a0e3468f94ea8b4b0d7c343846f16ce122419b81fd0cf5146e343862b0df22cc21c0c1410b190dee2f190c11bd50d7e343862b16621be41af4379a9e208e21afc5551d6216b401283378aaa11bc343862b1662048466a851b29310bd602a915085531c4428a425d8f5226a2026c04d01af035c4d44257848e0eba06bc0070f52268a026c04d12ca035c2d685a3184a03c64ce8007134638fc3ea899b1342232483392df08ea1e1439c863125f619dc34789ab0aaa3c1c4608a850da61ecc7f086ca81af252406b80f11339080e5f887870f9e1b2c1c08469276503c600389a301e21f4c4d5853f0faa266c2df8c7481e30dec5a1817d0405035e06b89a7009a25942cf8635184a001c4d08949134603c44d688c9209a17e4562850101561f544cd8f9502fa3bd412b89a504ba1ecc3e98393052226aa12ec8c90da61ba431e89ab174e21c212bc6ef0f39080e3ea899a81af01344b287850e7218c406b8695219d035e4a4804d12ca001c4d180f1135a23244ce85b90fa626ac29f80d70d12269401b87d513363e540be8c750c4e175c2f185e70bd6459c4058ca081af1ce43c28350809b1f4c02689a50dde001c4d1804d134a26ac06b899d01e226b431681e90a7e080c3c385a31292006c73484a9089e11d432886590d66065439c914f037a41da101c1e9184a001c4d089a301e2419c96f84750f0a1ce459a914e81af03c44d6862d03d223242d6846f0b3e25246ed89a1184a17e4826850101561bbc06b8657134e0654562837103e607d4149829901aa04763628626809b07a400389a301e223243e989ab0faa266c02685ad0b3e25241b389a1184a38bc0be8f330bf214041c9862712024e844cc87b300861b4c4618bfb12fe09dc95086c4809b03c43e989ab03d21f544cd8637000e268c4ce86b5009a269c834855513422f8c2d18948809b1e1439c86311b4e25bc02640f185521ed43378203134a2cac07889650b5e04743ef82d504ae16ac9c8846b066e25fc1af8c3d0f421b4c1bc42578fba26ac59585af15da))) (q (q (ReplayFast.packedGroup 6 0xc4e3428a7a85cf01b44e6807f013634244aa42c79e521162100c41b2191057642187b2820f1e1439c8c231faa110c8b240e3800a0ca47368bc7058d020e317869680f34314403406d80da1f5403c80611b8901e603c87d5142a3d1c1d6868e80f33bbc5058079141a01b418989fd0faa28543c580831316038c4b88f471ed6283c31881070c2a125c29592e91b120b9a083c079141a020c4c58a0b01c625c40178f6b141e18c4036831313fa1f5450a87511e8e0eb43c583f302c605740b38cb31f9622843bc81e30052125433e836500e61ad2071c75100f22834036831313fa1f5450a8357005e284c041898b020e1c2460e8631018e268c18b87a713720eb4071820102ba0812100c079141a18c43a8878b005e185424a827f07724ba44ef8b9b040235845a1410780f22834036831313fa1f5450a878b0f46283c1d4831313fa01e4506806d0faa00bc5098a150106262c3d18a0f018e268c18b8b49075a038c318875102ba3f2c0838205892a1e2c3408351040a4a4a1d4c6310c2a09fc295852313be4d74364431380da15f43ea860e836b3c44491406d80f228340178a130106262c3ea8a15062601b419683a912e101b6041898b00f22834189878d00da27f43ea8a1506ae105446a87a3141e18c46f7836b075a0fbc15c8d8b11420e246988971036a01a41f286c90b06029c186866b1d2e282c1fac1a511ed0f9603c8a0d06261f5450a8083131637bc6c589710f46283c36986ef187a282a189c9a30fc2020c4c5802f14260c5c1ab87d5142a0f8c03689fd04261e9c4dc83ad082a235450887a3141e361c50587b327421b4c0928fab0d8a189c3ad871918021bca105c6c50d3a189a036c7d5142a0c4c4d187a71372082c036431380f2283404187d5142a0f947a889b90f460c4c507402988721f8401443e580f228341d4cd8b1bdd0d5e3ea8b610faa28541ab8f46818f1e2c31881df1766436483880c7217e34921abc079141a37b43da85e30416268c189c2b90ab2326a105c3ad00f228340178a130106262c18b80e3092a156418b878b0c62167405382f1037a1a04105872d02be0e34083c6c1231d038e3c5863107924ce45758bb280f300bc50980831316235432683ad075227bc03c83c907ea0fbc99c8a151346142418b87a305da283c0e781d101c617d43a68d790c39038e1e487e11b6901e618983a913de19341d6865b0106262c03c876f0ee61e3c3c387e107160e244d18a151422041c38980e30f461efc50783e50cc201a4175902106ae142429b933d25b10d5e46a835481c7285438988d50bea17cc5b0866103a21454451861c80f3038c1d489ef005e284c3f08a11062619341d6836b0106262c20a88d50faa28542ac871306ae36d43308f1104e6361c50592a11cce0fa443383a316ee255482289a307ca2aac845885900f10d5e50a8a1106ae18766c38a0a86af178c38989ef005e284c46a86ad165a277c23a85930b3a169c05389551ad60cbc06d861b0c3a3f3c3ad43138fc2284418987d51b9a2852189c31313fa10542d5864d06d60d6c56588d51a421984139835712090ea632687e114221f5450a871306d6105446a86610cbe11d41d489fd1bd64e1c2c183570d2636d21d4c0e30aaa196c352864d0faa28543f08083131616442cf86c31b6a0f241d487730b262afc0b382b901911b0e0178a130bc61eec644859b0f1e029c53889a28d5b115429f8ab90c7606940d3856109560b243a7915a8c93165432445ff8bfe0fec44f44f78b5a185a1b7c71506dd0dd63c78db685ef0e9c15b82e505c20d340db408389ee283c3f08a110faa285404186ad05ee06f42ac8a7906e91ab604183390faa28543f08a1113fa37ac3548a0d0f1a160c0538b0516911aa63898db50b060f240538d2e81071aa41ae84f7141e1aa431887d5142a020c35689fd17ca3482356c78b17de0adc7a346a993461f5450a87e11422283438986a9155625c2354c7d5142a1aa45058d471bdd1aa61a687d5142a37bc3e2881889ef1e8c189c7d514290bde3c783390d5a0c4c17b44938a7e2f1420e86288863018c82082350c190bde6f78a1485231aa4148878521ea2a0c24982f7086226e415c830d02ce22b483190cc88630bdc24982910f0a43d44fe85e300e2262c15a8bff06190bde21882910bc623540ef897109ee0bdc19e895502fa1b0c3e98a11053a3ccc49086268d8713dc17b833d12aa05f415e81df12e206f421882910bc623543e98a11053a3e7477a8427174e04ac1d242f789ee0bdc0ef8971037a124c21882910f0a43d454188d5131601c44dc82e30d8627bc3e98a11053a07cc0cb81a50342282c3158d0f0cae113c2b085650bba0962361c5550ad62a1450581a50d7f1f4c10c44f789260a443c290f513fa178c27b898b00e226e415c8c5c89ef124c3c2829121ea27f42f182b518b9124e3e5829088630a44218897103be1f544e684f70f9a124a218c02f0862284a148c02f14261afc0ef8971052210c619986a885231afc0ef8971037a0a444dc8785005e284c3ea87d3139a2844038829d13160ad421887cf03e60f2417c8195173238d235fc6590d520a444dc878508621f3c249c7850c66449424986808d23065410c443180e2262c3c288d50e121d0c3a2912500ae42bc115897112aa3e6c79989011c5d0a463c288d529de) (ReplayFast.packedGroup 6 0xb9c4f7825f0f6a268c16c89b9038a282c22a89df116a1f4c508802f142601b44e6831d05de0bb40d188d505ca499c8f8819512aa2f9474a817d0152458c2108a0d0732073c47742d9805e284c17389ef00da273418e81a3057a23541b582b71d2647c40d88955141605f46fd8421084a09147f283a484bf00bc036825e834700bc03681a304bf2d245b0912f0fc5068e03f802f14260b9c4f7806d139a0c4c2ee85df096a268c18e8565089e1a8c505845504be1b4c169863d032a0b6415b81a305be07a41a9895502fa03845d3800885b3097c369806d00fe0c4c0178a1305ce27bc4e684b51346159422786a314160b4c31e831d0bbe23544dc88b519e22f641e593a11a36372404b88ef01522552169c3b31b2e1bd445a425f85ce27bc03f802f142601b44e684b51346159422786a3141611544ef831d14f61ecc4dc839305b20b4c12f8cf10796068c0de8421083e05f41478bf712a91a8e3518a7b0f6622d412f8ed88d472be437783c502723e7c45a46858a7e2a6a0d1c02f142601b44e684b513460c7403f897103461a4416f86850fa6065404b8a1112aa3ccc7ce817d16811a4603689cd07260ecc4dc8fbd0cb11a163d982df27422be458d8690834725c40178a1305ce27bc03689cd096a268c18e807f0626177c46a82d906ce1ecc04b86d30fa64e8457c8a110432282c14e8cd31fbe068c5db86c4896b01fc0178a1305ce01b44e682b50f120a4425a8955283a0cd40be80db014e1a8c3bd86c112e21a14a0646c18676112437246a380fe01b44e6802f142612d44aa833502fa036c0538789056a1b0419d86a28d8301fc03689cd005e284c25a8955066a05f417380db014e507414889711d9a1a1616c8b210fa626e42798a10896b01fc18984b505ce1f4c508806d139a25c414e802f14260ccc1488a0d13de0cf43c482b511aa1b044fe8acb21e2029c2c1861b09fa109c50583930d091b0619e8c34896b1e2415a86c10ef6156415a87890d821dec03689cd0522283417389ef0fa6284419e807f062623544fe8acb08921b940538c7d0b06277c27e84b514151b963c482b515ce0c1c2019125116a1cfc7dc46c180da27341488a0d05ce27bc3e98a1100fe159419e8789056a0c4c46a862f141611544ef893f13fa2b2c27e8583014e1a8e18384030c6a22d227ec5df0bba18642f8880b0eca1d8c370874f12190c4e173856313dd0b9e2aa802f142601b44e684fd13fa45844aa833502fa0b9c2bc85751e06113c2cf8a0b0d4610f40138a7b0f662d2445a83930c762a1c3e98c23084e284450686ab051e1d5414e8ba512e10b9e04e82e716922d841d993a085cf027427e89fd0f0e0b9c9d082d31b6d0b9e3e98a1100da27340178a1309fa27f48b08955066a0b9c03f88d5141e22d415b83b317e2191c3198a0b062628343a389a314e605c4054835489fb00bc509806d139a13f404d809d12aa0cd41738da90d820ecc9d08b610c8e0c4a360c2b5169222d43c48db689fb15542bc844f1e061a8c53d9373169222d423584fd0fa6277c6118a11192a2832351cc3314151a5e1d791048d1f1e2487e44ef8c42160428584ee8d030ca4839819f1a3635e477f863f09ea2052179c633195109d613a881b15aa0244097901c84eb20942078f4504ea0bca305c2b51b2e20745684467867a0ad46cb881d11190e5e2cf8f2e85a3365c381821b072600bc509806d139a18bc2338657032a06c416b897106661f4c508829d1f7a38d40f989a3079206f45c4421b8eee0b446c641c5942a1f4c508821b0eee1de43b982b5134607144aa84f312e206c41b086a315f2020a1b0c06d139a25540be802f1426268c1e5831d11aa2f6421291d10842029c5f280ad05360e6436286270bc63b5a0e2c7d3142220440e289710362385477041c5805e284c4f7806d139a0f2c18e88d5053a48dc5068cf11f7a2edc7f681bd038a07041cb86c51f361c2460b8d250d02277c4fe84751ebe03da10dc02f142628543e98a11043625541b0897100da273414e833311aa182c4fe868513460f2c5db8cf117b23ef47f681c5038202dc1cb86c51f363aac3784685903a3b82305ca15043625541b0897100da273434289df063e283445b89a31bb24494062860b1edd1a1650a87d3142201b44e687ef1c31086e3e98a11005e284c03689cd11aa0cd40be84f312e206c417292a71b0e01fc4d18a0f079633c45ec80e102e2474421281bd01520064147821b0d121a8450689df039e140c62344f380da27340be88d51e6638bc1e483cb1202268c3138f9b0f1213ca326c1bd1286294211cc47522ca01bc3e482390e01007e03689cd053a2edc46a819503e607e40e281c9141a0c7c4fe85ed0a2a103c3fd801f1c3214fc817864d11ea1d3c36b862902f600b2326c29b176e337c7cd948d0a3207cc0e488f48c2b14342ff460f856e1e2419e8403103a2c8458f83068a370eec477881f0a3509be6fd806d139a2354148833d141a183c4fe8c4b1bb206f41e491250cc2108420f8dd50a1205d40bd826f04d9183e1488a0d0f1237ec03689cd11aa2b2c1f9860f07920c1c18280a7037a34a2307c41f1baa3f9c1c2840f207a09bc33043f382ea16ac21043e58916015a1d4ca8d06fe007c20e81f886af026c8f8431385221e2415a87d30766018c590831326ce3a4c865806b1f61)) (q (ReplayFast.packedGroup 6 0x41c80f87091cce0e1207ec0e3141600bc50987b5003e262c03689cd065201c446a8817116603f4506818d11fe0e8480f817b058651f42138b0d02621d6432f80750c49063607e8a0d11aa00bc509806d139a007c4c5832901c6282c3da8071102e22cc50792a123ce31b428a814502ea2e54083812f9dea188c1c281311781041e00f898b00da273403889b90bc605440a990412982268a07ec8d5005e284c03689cd003e262c19480e314161ed40388817022a25c4406888b1166283c95082910f0a268c07e8107099a308c08586d309d618ea08ac1a5187a0d24160812f11fd041e14889a30f0a1ed403689cd005e284c00f898b00e222cc40b8a0f01c6282c19492a111aa03f408389df0216178c8b383c9203e0e1447f937508a613e2085c6211d7e4dd41c241078c621ce43c2801f131601b44e6807113721a5413f91630cee101c4fe84751f42459a07ec01f131600bc509806d139a0ca446a85370a7e14f44ef838504fe407c0a283d30a29038e3da806d139a007c4c580711372038c35b87d30dde205c4598a1101fa2834148810681fb1bbc31680fd12e20454085853f13be1e7435089ef153e194208ac6ef003e262c03689cd005e284c03889b9065223543d983931d120b0416184e7032a04c474b83850d42092c14d8bc513bd042e03689cd02161884314829502ea1454486901482171d941b7876281fb007c4c5806d139a00bc509807113720ca446a889d053a03f43d94067853a51f42138b0902f61b1403340fd87263a2421384e702f60e12071ca0f01fa2834085811501c625c432c802f1426007c4c5917100da273444e87b500e226e419488d523821c2c539829d13463e6c0de876105721e24201853705ea0c345848b1f1d71038e3e98a11141e03f4506810b003e262c0178a1300da273446a870b14e60ed40d189ef031a038c36b853d1535038e788863701c624420c6c1bd003e262c03689cd005e284c03889b9065206340e782c5134635ac1a38cb48347042c03689cd005e284c00f898b00e226e4194855503231ecc1c98f4b1d11045600f898b00da27340388a631371042e00f898b00da273403888d50da62be437c812514221c2c6368a9b14e60ed429e838510a2221c0c884d10d7903f60d18af9024a01b44e6802f1426007c4c5807113721c0c74486d3141e1f4c5088291134603f44b886890c560ca446a810b1aee0a6c0d981bd03ba0bc4864814f07921b143ad87091a3a0e3408a896b00ad06ce3c2867d0cf22ad438481450d8a1d6a0d1ca0f00da27340178a13003e262c3e98a110522268c07e89710d1218ac19481a28217283c03689cd005e284c00f898b0fa6284414889a301fa25c4344862b0652042c36981a3859e194a085ca0f0fa6284414889a301fa25c4344862b0f0a1d745e28709219e277a07ec01f131600bc509806d139a0ca446a889d053a2edc07e86b90e22334c89f86c481fb01b44e6829d005e284c00f898b065223547cd8bfb205e23cc36989df066e2adc54f89ee803f01b44e6802f14260af417389ef0346097c3da810b12e20ccc16c8a11053a09bc4d1869101fa0dac15b8e9305c206541b381f3019e06f40e48a0d0f0a07142b5801f036615640dc8d3b0471071613789a3021625c403689cd05b2284414e802f14260ccc0d180fd1d2606540f981c9141a097c5059367043218f431887390df903f612f810b12e209bc4d1869100da273416c8a11053a00bc50983330f6a068c4dc88b5038a33c45ec83cb09e622dc0de80a7084a2554506816d0f0a18c439c806f1b4e19e425680fc84df042c4b8806d139a0b64508829d005e284c199825f0f6a068c1378a0b062626e416881c486271e2415a83b31d26183c0ca864d03e50b663e9825e84df09bc4aa863700da2734085897104be068c2798e2f13720e4c749936700c509be0178a13021625c412f82b500da273417389ef0666068c19e921d05c206541c9826f0c79042e12f81a305ce27bc03689cd11aa0b6415a87890522489419d8269141a06541708a0b076618fc22b89b90fa6284474a831307920dcc1e78307060a029c0de86610326042c4864313805e284c03689cd04be0b641488a0d05ce27bc0d18269141648940ca82b506760b841d988b50fa6284474a863f089e2ae44ef845705a6365c1c9863d035a2354189833512aa24fc4fe8acb06c2108c3ac862709fa18a21b0c17502f60ebc486865f0c6a3344676431380da273412f82d905ce27bc0d1826914160ad419d82e1072648940ca863d04de19bc21042d984be00bc50982e713de0af403689cd11aa268c18e8361062615842b285dd0bbe2b5416c83930842107c3e9817d1422024414d893a85b3268c1b0831305b21ecc45a86d30dde18ec505436184be068c15e806d139a0f241e583d307aa1c044dc82b707663a4c0ca81b10d7e26e43da86b700d608d4459892b0a121452189c02f14260b9c4f7806d139a268c18e825f0346235417780a706260e4c1d98d97161e108420f8f6909ce05b40be817b12aa1f4c1a98d7101f628444ef80190536202c22a853f095229bc7224313805e284c4d182e713de01b44e6831d05de029c12f87b50346235416c89b9038a282c3e98dfb08aa28444ef83130ef21dcc1b08353004635c4080816d0b4e10848e889fd120633fc2d785148627) (ReplayFast.packedGroup 6 0x1e3c3ca830305721f4424881fb1efa3262248c77f05721ddc2488443224a4aa43d189911576374a3e8c30f0efe37cc4c18335128e03142ac87cd271e1e3c38490e7158216723e6c78f03be358c1818777092a3494873859c85fb15f46be8b79131e37cc3bf830f0b02160c23a80a70606358c15c82fd19321d0c89247af8afa35f46f9877f03be4e3c3d78b7913091ebe6f9877f03be4e3c0de8983066a251c27e87af25523a9c33047af800e038c3bf87891be6260c19a894700460c3c82680a70f420c1c2058f270b5a261c2e985631b1e2c023d0c00701c60ae43d689808ba31dfc1948335128e0304187910306060ca43bf84011931151e2e8801e84e31f4c3bf8329065e2534060805d061e4aa43d2801f0f4e26c43d1840113a6296413844fd9be61e843e992a919321e8c4c886e909fa151c74547a18f421f4c4cb47a18f6a30a42d389891afa1dfc6f986a71bd20c3c5da87a5003e160c053863504e30ae4374904b00ae100408d82711e360c1a3ccc1df22361f5c07690471a191e563c780c5068e0c223c9c7a30d811e463d3920d0f7d1e0e3d3802e8347068c48c477f834628f23bec1a30ef91d1e0d1877e8557068c155429783460a5a131c1a304c500ae0d1802a806b068c01a42538346094a257c1a3095d1cfe0d193248e67068c8ea47298346310238cc1a324151c060d1918e807b068c01e46fd83462e6a2d9c1a30b650d9e0d1836686d3068c1b446e7834625ea372c1a311bd1b1e0d189d68d87068c3f145b7834616da360c1a314550d960d183648d7f068c4d646bd834628ba35ac1a313d116e60d185b88d67068c50345bb834616ea355c1a313f11a8e0d189948d23068c4af467d83461e4233ac1a30d6519be0d18a248cb3068c355464d83462872323c1a30d6918966ea88148c3b0c44314456b8f0e42ca29cc60d0f9635d227ec6a7124d13ce0d18f99135a21044eb44b5952a08d425a420f8c5e10fc32b41ff83fe083c65a4407972a101c31a87410e12197c23a844d20761b1c0af838c89d7198432f8c1903a21e0a0b2c59502c9134636580690d9112d626f8056895b1ca4211c405115d0f6e19482c2879f16b453b43738aa225841b983b1135d0dce1b98a310fc227644b0802f063a45844cb83cf00fe02641618b1b178d0f3e52a8960876b0ecc3234373834625842d1802f0ea20ed41e791f706e6287c3f183ad0b2228b41ed8f3d0f52007a1edc0991dc10f3e0d192dd0fc50ed62a883b19886111c6544373932e18dc3a889610b46154452a857100fe026422782c3189a47621b7c1eb108d0d866b289e68627001c0714311aa4a273a17fc17b123d0b9e558924485b321ac6b2853f0ec6477c36a8d7a85ab189c31185d3262d0b46167802e83471e4c0d187d1005d068e0d18d54859f001c3d680e285231ea44e940f592d203d44e9426f9396403c4a641a383460b5212fc1e31a4908e62e989c8836725bc8a5838c8347068c0d9422993fe323c4f04219949a15c20ebc983130a40bc4b141a38fa20bfc0d141c58762230a0dcc23503c906ce3e894f70347244c00f41078f4a007a066c80b0622109c8e8839f04d901b60eb89c2805f0334519401f81c601b4017801f0fc501c60ca8ed8803f038c5b0806d139a00bc509801f131601c4505862d0652041c1c982c1032a3a5c9588ed8820f038c5b0861d00e301b401780e30fc600bc509806d139a007c4c5818d01c62d8403889b90dd2041c2738e8a831b0ca467141078ea2041c4ef806d139a00bc509801f13160ca40718a1502621e8c46a8815070a0fa401c8c3d10be225444d8971031a06e44aa81a303660f6c5eb8419081e24fc67f89fc837305f43fb85e106fd06ce03689cd005e284c00f898b0652038c50a813111aa0e143a889df034606cc34b9019081d06ce0718a150be61efc75587230cea27f20d1c0e316c2285403689cd0346268c39b893f141a37ac39241a381c6285400f898b005e284c03689cd06520f8c20686751bd506364b886a70ea2007c4c5802f142601b44e6832905822ce40ca817d12aa008c0c6841f051e0a841108d77068e268a0c6c06d139a05f44aa817501c62d8450a8bd707b21cdc49f840f141a4e1c4fe41318742407c16187bb1dfd041e0718a150f462d8400f898b00da27340178a130652235407e89ef0aaa1f8c3748107089e0572083c06d01c600bc46a8a13139a007c4c58a150f4603f44f787e30ea20ca431f863b034e041c9ba853918ea41e431084a512aa27f423a85a30d85041e40a86e3203e05ec45283db07b23adc02a40fd9e2237ec5bd845515722a341258bad034a1d3c40a87fd0a7e301a071c65901c6282c00f898b005e284c03689cd065201c446a92a101fa1f9436a863d033e054c083818d03460e143a38131081e1c2c0ba8a0d0c4e0a443ab8bb71345068e79487e4831b007c4c5802f142601b44e6832907423bfc161413190a2221c11490dd0d79041e03689cd003e262c0718a0b01fa1b540a9863d033e1f949508071031a041c098870910a2221c11484eb0d7906360718a0b00da273400f898b01fa1b5465e85e302a618f40cf8f6b0fca4a8403889b90a2a01544298889109e08a427586bd0e121c2c8208a0d03aa268c3c290572191054e38894ae8263038c505802f142601b44e6801f13160ca495088d502a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fec12584ef0ec2175c0a786c486e30a6435187d51306264c0558319004a258c00c80e3131e302c3c381c912fe031424385988633006418983190faa1a8c071898300461a844a3817d01be0384053807f06e20e5c4c385d3181e178c2ac8c6286e326246be90672856189a055c29900321a8c3ea898301c612cc0558023128e05f406f80e1014e01fc1b8858d0b6d0dc63ea898306261e1c2cf89870ba6303c2f1903085330c4c3ea898306320a6405586a106e2169c2cf8947130e05f42e986290a5e1f9a1b8c9891afa419c58e8475130e13142d6852f1756251a055c6a30faa260c4c980e3093618dc4c788c70626258c14e8473131235f48268ac50dda16b44a3817d1e6622ec2fc85010156189c77a890106e2105c1d246ed931235f44c385b70ba637d45aa8561218a3d5c06786a99d7638aa239c7d51306264c4b1829d06260c6446387b50b4e167c2658383128e0da44c3853705d23ccc45d864b1202260417a905b19690a661898319053211cc265852f10c1132e4b187d51306264c6698f9b0da61c24549862d1b4911ce18987d51306264c18c829912c626248338475098614bc5358cd31f362d543698a931266261a14cc7d513060c4c35084cb0a5e1bb44c385d3163a262431482991d450c66227846f1722261a14cc4871f0503e607c86bf06321b9a143cc4b050e3762019c29908e500c601980308c8313cc9c2425187de094218dc7890635039674680e48c1f01145c245898e8616222e7c7731cc516f63c590f2823f16f408f41238b7a048a272c5bd09c9007e2e7801e8b97172c00f44dd89ba007a2e3c5c7003d046608c801e8237046c00f45c58b8a007a26bc4d7003d1816302801e89c3138400f46018c02007a271c4e3003d136e26d801e8ab7156c00f45578aae007a2a9c553003d182e56d872e89ab0c6448340318062135210cc5550431000e00188fa8ba3169c69e42058c660812278c00d09e11736869890884a30d0c12845c989e62cf20c7c0b9031d0c6e15c8a5081cb10bc07242258d360892003c0070c1d05c618d81708b1301844b542598f0a54ba005c00b04b100463208010801f003c4774587862630ea2bdc00d11cd1596007885c8a8b0cf430545278c6a15ea222c5ad088913f63c38f3a895f1ddc68944998d42525a090c687024103ce1a380f2872f15441cb43519b321b9217ec80f0d790a5e3c5835084a71f4c12942718c561f6a11dc23b0d65095e75086c083c34d4c35a41bba48619320dad3510d5505a68fb802e82b74aa401741578f0a43d20a6cf8b0d81041e0ab86e681c737cc3bf830f03f60ca4197894d01c627440ef80f30646041c4ec8cb51cc1041e07989cb03be1e8c4e98107014e030485f858708ea421a083cc7f1ac503ce06285590f9903b601186950f31038e0fd83290efe03b407189cb09fa07ec194832f129a37cc3bf81070f29038e07981fb0652038c8d040ed83f60ca4071865b065e25346f9877f061e03b429384990f1e398415c8a6702d2341a076c0ed03f60ca43e992a90f46274c3d28d3f003d03ce2f181fb06520c8c3bf832f129a03143c785590b3a110c07687d3255217a409f40ed83f60ca407189c7065e25346f981e90efe275429f80ed0f1e03142ac80f30bc639342ce89c908ea110c254801d0ffe20ec0ad8629029a3c440bf415b847204fe2e4801e81e71dfc0fd8329065e253407189c713aa03b4062853f1be60c3c5a18c2b02da03cc23a84430952006460f80fb0b46162425f8239026f173400f40f383f60ca407189c713aa2d0c6f981e9065e2334615812d01e6052c076865b129a1dfc621810704721e5400f82b9000e06ea079c53f02fe20e441d87ff003a32c425586f31e521c5c12b40ed93960c8c6858a611e0e2d0c38b871502921bca071c65b03f60ca4197894d1be61dfc187893f0046272c19180e3095e1a9c350801f13aa273c35489d92542160c3c480a701da16b40f0815a81db23344e482390369038e6f9877f03f60ca4197894d127e0bf407681bd03f60ca46f9877f065e253449f89cb00460c3c079805f1e4e16b44e48137052e276400380e304722aa209bc0f303f637cc3bf854506520cbc4a6893f1396008c187805f1e4e16b44e483231b8e16044d884750572131422785610aca08e403f801f01f6156c0c48137027e2a3a079c0ed1be61dfc0ed8057037a07ec194832f129a24fc191865b061e03cc138829713b21e2418384fd8572398214bc65b1cf21982138c77f0792449420081bb8f224aa2079c27103f503b60fd83291be61dfc197894d061e0a5c6f480ed04e2015a076c30f0efe37cc0fd8329065e253414b8023127e0c8c4e5854501da160423a80f281db07ec194832f129a0c3c6f98023043a03b40dd42fd814e0c8c2c189ca852f008c076821f127e0c8c4e590a1208e2ffca2641fb9be61dfc1878983066a251c0fd89891afa1ebc2e882fd130a008c3d092a90fa24e3c27e89930b061aa43d380a7052e2604a5083028fa31a543cc938b17e51e860fd877f0f1226243d78d7d061e160c05387a1061112463d4899085fb07ec4c487af05f907ee0fd8df30efe06f41878983066a251c06285590f9a4e3c9cf810682d305a42938056820f37cc3bf81db018a15643c7859d0c1a49ac08392a883f70c3c3bf8df313060cd44a380c50ab2) (ReplayFast.packedGroup 6 0x141a16bc04526e503ae16a82d7082e2b74075849b0c2613a429d91570c2e28a44ae86db0ba618a46fa808b0d2d185e36a8a21010a197a309c7a9143103ae16a8361055a03ac2e98c728b1f1f246ec44978c1a0c1424b453b829a0cd436a895c89d32fe436a84d382fa257224bd0411169124636a895b1e6625da20bc9d514da274a182c5590f124f52095c48b0b3902ae0558f5902550c0689287430f12055c24b830120610b5e36086bd0daa1932095c073015604ac16b82b50f121554a9542d78fa60ad406590af0cb60b5418987d50ba60b5415a82e90ac601fc6d1833d05ae0c141c1ca030daa27fa182c5e501a2160c8338c8f16022d544a6817509950b5e50280d112b90b565a689f6825701cc15a86d30f1232bc3e9812b08ce0cf4115921b20c630443e78ecb0892083c6e88f7e825701cc3698caf025610fc55b412b80e61f543e982b5019632bc2aa831301561e2409587cf0bc6163c183830f1af60b5c4e389e7129e05f416a42d79d660b5c4ae89d51d3227da16bca4b18562d0c2c0823902ea11dc154412b80e61e243698caf0c560ad4095866b060a083c16b87b284b3323c35a412b887e1942065c78902ae3e3c3e78c310196015a055c0730da601ee3188c230f120ad4224877a80e702ac32d87d513061a8c463831301c6105c4c28259131a124434686951326258c27480731312419c23a87a9132201bc0de905f1f860664833807b1d7e334c7cd88ff1d563bc203dd067209a14dc29e8481110216a41d7807700f605ec2eb812b026901ce0558417130a12443ea86a301c61a54247914112fe0e0c31984d30ab201ca274c0ab082e261424887d50d46038c34a85e31afa123c8a0897f0706169c319859b09a7029c06182f120c63c5a248c313092202ac20b89850f0a0c4c318873922c619dc10689888997142c2408881110a222441680bb00f6170c3d484e909a5096618980ab082e26143438259092111ce29f8ebf08e5105e1898417092111ce498870f17790a662ea829885531b6436b817b117a0ebc15444178d461f5407189830156196c46383130f6a1adc3e989930a7e105c2f185eb0bce35f48b383c909661b4c6ea8473130e174c15685d90c5205ec5374473815618c439c847317e112ce5e28bbd052a23d2239c6cb0f66474c7f044178faa1f4c351898301c6264c05587390c621adc32d88c7062630ac5a185d302fa261c4a3833f131215545f885a3149e293452b433f968605d429f8ebf062638fc3da906708ee230443d88f504ee445210cc4810122208c44241fb8a7e2d0c10c8ebf02ea132a055c4170fa6264c055898d0faa260c0fd898f118e0c4c3d68981067e07dc15690690a7e1c2438a898713121e1c23980a721fa1bb44bf85e30f2e086475f84b288e71f4c4c980ab131a1f544c18313131e0cfc83489890f0e0ab44c38555118e07dc38b87150a7e126c23984750a7612a430b85e30b7e318c2d186128c2f14fc5a182191d7e05d45e286e100590cfe39780a70c2e1c2419f461786261eb44c0898f118e198432f81bd0c2e1794472897f0eb71e24677433f930a0c4c3d689810fa6264c0fd898f118e1c5438b833f0bc617ac6be85e52082117c243861712fe261c33182eb039e37d456a8596867f261418987d3132602ac4c687d5130607ec4c788c7067e06741638149029e2d12163c7170e2a24342078877058e18ec37087530215067638b8df516aa192c8628ebb0ea61b14486819d0b510cfe3e98993131e1c5c38a87d513060c4c4c48487130e37d42e9864b181e0cfa397c98506261eb420b87d3132602ac4c687d513061adc4c787b5209a262430b865f19ba1c2438a8487130e37d42e986ed0ac2115c32585e3121a0fec4188889024e1692376c31303f641344c487870f5a26043e7904107920bbc4bf461786261eb44c089850c2e1f4c4c980ab131a263c3ea8983118e26240428487130d02166fa864b08fe1664442887f010a101447f91e68c2f1f4c4c9898f062631b423e86d31312185c4c385d302a9185e48b8e8a8b3311fc44088850b52467c20244cb881e12ce47f8bc4890f167c30b44738b3a2afc57885e3130a2f6c4a3441789220c4a0fdc7d503f61a8a1cbd03d20650dc638f8ad681571f4c05541d78ca2195c35088b881571f544c18993131e231c18980ab130a14fc834898903ae07dc3848a930dde0dc42f18c2b0c4e174c0be89870b46251a1b8c62d0d961b243c387cf087a12d49d941f78a7e3e6c3ad8763052a07dc23c82190bd6117c3ff831905fe05f47728c06863318a48a482998bae202a0fbc53f0ec60a541238f9b0952129477290170631075e3ea8983132602ac4c2853f0626075c0f48299095212940fb82470ec63b9480b829506332d0c31485eb0bce175c01641f79326263c14c8c4713221bbc31687091eda07da14cc313015626144c787d51306264c83489890f0e11d423c829915261bbc0fb42998a7e231c1238763052a08642f185eb191214544c3874f0bb20bfc31442198a7e189c71f82fe83ef0c4c0558985131e264c83489890f0e1c2454985590b26178c615821917f9075e05589850faa260c4c9853f12c6132c0eb8e190e122a4c3698a4c81571f5435180e31306264c4c788c706260a6400c80ab0632258c14e8371131235f40fb81f920ce41340e3865d1f36)) (q (ReplayFast.packedGroup 6 0x4b49ba854f8bc20fb444c41bb87921e9426e83f1082a154c3da85e30f7e1e8c22e8701075a0fbc99c92dd0da606ec300852303862be49d0892f1cee28a446d8e2d1352280c33d863d0eca0dbc17644dd8f6a1b0a1f8c7b508ba07162a9870126720fc421584dd0b7215d42a781c51dda172c291801e89bb154c2c784dd027d17ee3158687091e32b22c6c63d13e1152e26d86ce874f0e9c10a8fd52672015c08d8c548a5f058409b44b589c62a22052c77f0fc202920dac6cb096a1b220b4c1830369029605281688a3b169c011911c8513136c5714169851205a40dd87010dd9140e2ef85dd07460fb443244c58bba3b942b444bd8c563212195c2350e821b2a18bcc190cc2197c0e8850285171c6c14542158c621cec25e41e18d92136c02340a5814a0c5c1958073132e1e9c4c081bb014a0c5c039870081734ce421c402b817202dc01541bb8efe1f540f081690f461e9c3d286c100da06ec52f41e1814a0c5c0398c29014a0c5c52f81e1042a06ec4c0421580e63d3a0f0c073183506ee08c855b09c6007a090c023293204820dac0c30b4e2c520d1c771027d02960528ee70efd02960528751051205a43d181a30dde1e9c38089988297361c09f84db15d103a61e4814a814b1afc05281e1065608544bf828902d203a40dd8a4511921dfc3d181a3098a30942c880fd036913163d187a511922d0c3d3816d01fa26644cf84c52741052e29f84150f7630ac5a1816d025a052c21c828f0eca1d8c37086df0e36082a262c1191259130e26d813e879f26643d687a718290a962a488fe84771c248084105878203ba052c0a501d30a240b4877f0f4e0eb44cc40a58d7e29143bf80a5030a0a240b487a32742068a052c6bf054a085414481690efe105407489a70e26029411d8c250b061e9c59293870d261efa052c4c30d7e29143be8023061e169c08280a50d7e0a240b48a450efe16441e740e98d7e29143be842f01d211d402540e98d7e29143be842f0d2a0a94011830f01d216b466c805f175d03a614486bf148a1df421782a502d208ec34a8023061e06d407484c51a41130e35f82a5148a0a240b4877d00461dfc1878445036a14742618695085e08ec02580e91a4211d4262c4c5014e113c5ee8d7089870a2435f8a450efe1df422282a5042a05a40dd8125004625fc19788c9082a0c3c4d38c130e264a845968b251cce11d4261823b184a160c3df814f04e6082a261c5a70aae041425f801f087a29ac261451d851205a43d18d87034512f627086c8879f1e8c0d1432b8fc21dfa152c77f0ea23b9a144c7d50efd07be23f865e8387046400f4167a18e17bc29f8f0716862c9c2fd858302921a7465586f281d31df452280e3061e14bc53581c300be060c2a5854d0086008c0f7816701d107be522857d0512029c8bd904d026d070e535852f036a0854522830f0afa07bc0e1851d054a16cc0f08b55062604dc0b484bf0bde2b1c5a142a5838614742978a6b03de1df45228023051306d41878b55062605a42f7862702da243c09b41c3836a14bc53581ef0efa2914071830f0afa152c2a680570386011401182a50512331c25e8101097e2d5409b428981c61df402b82a5148a1534011949914d60c3c350821f05120a0436687b3075a22d20f7c57d014e07bc18b8c250b0507be2be80a71afa160a008c2bd062a004436981ef0da61e8c149c701240104362f2810c83df28b438092ba80230c54248833703de28b45148a031442256c4bb924d0bde31b4790875d0b060a4c00841ef8e0e0cb419581ee865b0af4196810686571c743f341ef9d661e8c4be8a31141225846368f210cc21d748b8801103de0caa18ac3150b1a18bc23786a10caa0654521807f058a1faa18ac3cf0b1a1a84237862f14863bb418a8a450ff2038a18ac3cf0b1a1a84237862f14863bb43518691064e0c5436386bf0ff3228445a442988520c1a3f5c07318510f3e3508023079d1f9e5f08a308fc73a241c547df8f4a00ba3eeca7b0dd91f6e3d285528faf1564359415f82be0c323e8c633092a156422647cd83be41c23d7c66f0f3a2aac37347a186261e663d486c08f231b043c9802f0eef1ea418940cb8602032a3b9c62b0d12291c21d86508e9718ac3418b690ca11d0e3d9862f23363a22397c69b123604fa2b9c62f0ae51bb63d3806c8db7154472046d9876a0ecc17082df0677507419d46d78ab234f21cec557073919ae2a98eed1e050cee5e18d57049d0b961d98d5d160e507417082e506764d9a30bc5570f162a9a072c68d01c9163e302860100ad14ee2ef94b0892f04fc92d801e89231e4c017447d8b5a2c62204c7a3005d0e46136842087070e4454185ca84db05ec0ba826c850b0ecc15b8c7881d70cf415a85630b0601fc053921d061203ec0fe81e4815702ac0758073056a0c4c3ea8417045e0e0c2f28409050a0c3c19d904d1d6611f436a86e10dbe12442748a2112b6053c67f810c88fb419c82685e51432285c4ab86d90dae11f45344409856a0cf4142c789062641340538f59060d08be637831281d71f4c03980eb08120c1411782851aba22d2117c3050f12102484c87cf0faa178c14382b50ab21dec22584410da61ecc20b86d30726365c117850709d23442075c7d3015601cc2be86d306261f5418284970e121d2c284851f0a4a163c075937308ca) (ReplayFast.packedGroup 6 0x1e2417483130bc617ac2f38447094e02fc23a859d05f636cc16f44a793ca274ca988a28817f02fc4ea8c4713a102fe05f886b188e2dfc70c8974817f25744f389c1017e25e217dc789014e0bec3e7870910d62754684895c888f01fc2a88a53254e0654223863d0b3a255c188937a823f018c08f8d1c83b3155415a81d908821cfa158c2b111690b6e4f08a1b06222d0a158c1ad05a21f4c5f487b3056e129c8b08bf1004e18cc22086590556047c1588db30e510ac615882db28bd047e189805d023e355a158c2b1155d129e3d982d1050a1b4c16e807f0c821554635873e8897129c4e043ab94b630e20d6c1ad0f661b4c2258a1f0c7618f422781950755112e2aa844b0f661b0c58d873f087a12ba16ec5b905b9112e0d685510f661b0c369844b1636113c21e8dcb095f22d43d281c2835b06b436143ab88961b0c39f83ab1635112e2a88579013a112a17ec09b05f910fe6cb83b30aaa1c0c238862f126a15e2140c31b00c60a0468e4409876622d21abc7a10d861b043e9840885bb0aac21f857480830b743c882d10d8613cc04d8a550d6601046cb83c30f620bf435a85550af212bc1898a8520d219ba020cadf2742010404d8a550d661d1c35a828506ae1de42bc843d087609845bc866e86af0d5c0db8c7889e70b743c886c3076a135e18984c18f5a01b2242c5e30b3a03267c684c101910ed61d982b714f601ac9d086f7031602740a185550c6a19fc2bc8bf108c216e216ec7d3005e1e4437487dc850b026c15b828506ae183c0db42d3a5f6191a168cc390c5e0ed404e8af926e61ecc2388934835b1be49b98c390c5e1ecc021804505ba1bea078c0f1056a0b4c0d683130f1236dc3d4814c835b06b41684465a2d635020d6c1ad008629ec225cb1b0d850b4616882d30d620cd4730433193b20ccc4be42fd88d639620d6c2d101e20ad41878d9714a60b8416f809d008e06b435d42d185a20b4e04d80f114a6365c2aa82fc85a31b1c07882b5061e1a4419886e725160b446cb8047013a0b82168c30f01e2155415a82d109e615d423285b885a3010c16893a10f662c6c3d086c285a30b4c168856f04cd0b4607886c70d220cc4373830f0aaa0b4405382b5090a1dbc52c830903b636dc223844b0d82141c3d1802f224a40ec2a1873e890b0ecc03680f10f060ad42aa81d885a31b1c07882d109ae1b9c19886910136294c2d684851b2d135e18780f105a2171c017928b056a1554279809d008e1e9426b86ff0d85171e94582b50aaa13cc04e8047122e0c4c82686b289e70b842bc846b1b2d0b4607882d10f120c4c15a8db70f310b4616884f30d65141626b849689e703c43c7802f056a1e8c6db86c088cb154415a830f05c2365c17ec4650af10b4601787a50afa1b1c18782d101361a4419886e70136154c2dc873f087a125c00f93270cfe29ea168c5530afa00bc07882b5061e0b8430785790766365c21e8505003e04fc0b18d73150640443c940f181e213cc18785e100da184416840f18c2213cc18785e11cc213cc07c91610c022b7c2e3831d135e267446483130fa603c471f82fd04ae4ff4239461189e60c3c2f08611061e13cc2f086ec8c233b1c18e8fc68c031d1c191831d184917861d990de81f303e452086c68b8f204427944ff8e2a2b5a1c4c7e10f6a1b4c38088b4865312f423891ba85ab184432b40ab93a6236c3a88624801b0a5420a86d3001a26a412b83d32225003614a80ab001a0a5450c83c9079a09cc13b91f30cc21d8c15c8a211c5a032c50185e50b06029c31f8fff236100363c880ab06521e2450c838905aa10949ca93e723e60ae42aa877b0c66003226ec5eb0a2904461e9811088f30ca480f8b02801b18fc3f2838905aa1f540068417065202ac12b438997220c4a006ca2111b61b7c18987d5082e11e423a800d03ee19841b085ad0712178c2f28c8b14050e260de8a2111b60e2450188e50b0622d49fe80a70eb50e262d6838884971794472400d8496003428b87170ea6225c3aa826d0c4e175c3b4842488f30c4c833865f14061d4c2d184a507120d82214c31308f210a4117447993c20d8431d4429885228843f28a16885314fc25284ab1d6607dc23c870b147e1c5c0fd8bf9192e18fc31d85eb2292175ca46802c87131544296428b808a010c9d08a5f0c620eb4144413995d211f43bc8771068610a206ac4dd01aa0eb422e40d58f4a13743da855d0f661b4c09c87bf0f4613fc22e80d5093606ec91c8a290cb60cdc599830b125e0a2c99c86010ca90a2e3d985530516171c1b7c46119f50a2e00f8aad071906ee2a9812c81ab04e422e84ff0f4a1ecc26e85530aba06ec06a812da742138c0e140d58f461efc3698415247239dc51488db1c5a196c5998b4318561d940b6812d051e10e418780d513520ae417983891506347206ac71b10b60bbc176828b0de603541b78877095618f4794881282731e943d985530bc617bc09f85cb0bc204e499d86a30d262be2351c5530b9604fc26e830b087a2ab42b885790b460fc47768d5d08b904e62a993a1027210f42bc45e18aa6172c2f093a10d27046422e45e18f46121c50144ff8f4a154c09f87b309fe1b4c2e587b50aba1efc3d1845d02322be49d08047125e4934514823d0cb62ccc2f0849b18e21956501863b0b023ca43cd45e19452236c73b8b431856))) (q (q (ReplayFast.packedGroup 6 0x29c0c482c1058605b40be8b2900fe42544a540f18f4e4aaa04fc555013e121c070409f8026027c50f86c30ea22764470802f132e038424d8a0901e202fc3d48a2d035a2a945138ac5031a07f40bb896083fb05f412a85010d2e189a0d6c0bf14124a040bbc5ad03b103c6504802f13b2238400989970aba03c40d6896102fa05dc4d782b905fe0f24a07837517bd05de0be80b1031a05dc0c4409f813e1e940a0409f8f261e940708013035a07f42cf83eb013e15d20fec0e1035a050400980e30aba03c40fe8eb304be0ae417f83c90f4646a4681813117f20dd61cf8188835b16b423e85751d1202640d642ff8282004c17f8e8908d611f42bc8eed07050bfe0d681190715097e00980e31a061e8c50189a925de16045dd83e30f7e03542d8851700aa39aa0fec141002630a20a0c6c30dd21ecc1858e8881e3004c2f185cb023206b4744846b06f503862aa8013028203840fe8997005e27640ad89c5143e0e54161818d0f5a23844cb855d04be03c44b085e302fa02240c441fd8f4a07f212fca550db610f424b41fd81c21bb400980e1028203c445a860508ba45ac099c6e9096903860a08013026607f44cb815b06e61b0c17f8a2d0dd203843c790fc84a7178c2f5859d08ea197c66e84ac81c328b401789eb13b205f414a86c3143e23844d7818d04a6289c206825501c2051e09781470f2d038606785eb0a2a0ebc04485d701c1094e396878b0c62094c7ea825e85ff1ea409942ab84e612da12ac5d526fd07f63d281338282004c2ae80f10bc618142c7825503fa28b44cb88e113b2056c1b98a1f181e05f43a481891dfe04cc16141fd8282004c07886050b1e09540fe879284ab08d436184650dd2136c74541fd8026038c0a080f10bc615746818c290f46236c50c818d026206245fc8a55013201fc0d6839303f906263118ef50a9d03c607885cb027e168c776843d0555050617f8141002e1e940a0c2ff116a0bfc36180130dd21ecc0a083c704aa06242bc84e3092d0bfe36182ff0dd21ecc744830b06ea27ac5049069144e1cb41aa43758f4a0c2a1aac6351c050c2e26d801f061312d408d916a85ff12441848a2d0f520bfa184c7a505ff1b0c16e8b1b05fe394c2bc42ff85ba06b41c9801300fe07f217ec5b91dda09842b842dd823209842bc8571013216e2076c34701d90b46315924083fb340c1ed8c288283050409d82610af1076623e8a4f1d15062621e84410d9d03c62a98ed5027d027e776826081370c2c04f4041875e0442009c01307860f1421f8041013645840ec80f1056a328c19e81950312029c0fe855513fe35242bc41fda09a0c4a0c4c789060e0c2420581b7031207f407d40f18026076418983b301e20a163d689b084cf1bcc34e8437048d03c600983b3008207648b083131dee03c40098d9700820bf40ec87d3076622d435b82cf0626179446589c1133226cc33d833e83b3004c6cb804122c20f0c1d982850d86060437a855309b604fc00f8a8302c645ac8084041802607640208789056a0ecc6db88b483b3004c1d98e6105a2004c6cb8267122e126c27383b3072603c40ec86b10f4a1b0c4e28a090ea20f3473880bf02fa33fc447862685a3004c6cb826708d60ecc2a985050af10a5629985e70c4d099e00983b300820ad416e83751169076676786b0813b1e944f58a0908ee17dc2c040418026365c1d9839301e2076418987d30082245c137826728760b440be8eb3084e027461289a1181e17e467f829884cf10840be87ad1295010600983b31cc2004c1d981d90fa603c402083931b2e0a1414a82d128763acc189817d084e099c02683d5079626cc63b8b430bce0a6216ec0131b2e16e413342958626139c16e878704ce01341aa8e611d66107c2108e35052a0a6c0be817502f60bfc80b894f0d8a13fc25482ed12b211d40de908886ab4fac4ea42dd9d66112c1378e35083e108414d817d05fe405c4a78ed312a502761e5809c85a34a244e0426f84de266a0ecc0130766144c1c9804101e2076476387a72a361082142c409002507664ec909312c1062e2a9818b0ae902764a5900f136d017615b806b172a33da009c01327420274142401380ba076418982d105ba026c2d6801318f206542aa8577089e18fc30942dd85ba0a16142805c85f70bec18942dd80ba121c3d981d905ba0a0445a42fb89ca148c292944085bb076406b807f062609bc16cc7a912b62af450142b18b3e10420ecc05d03b20a162aa84610af1098621e801e83b302740d6c6c316361eca0c5c5531daa125a0c0c7a5002d048e4e389d313aa105c34289d081c33acc2f485eb0bce06044ec8961135e289c0be8c7501b6038405484a1023f0d5433140bf8bca17a4504405d817e4e8404e811f02460b742b5805c8247458409185550e7d048e05f8d870f661b4c08f91610626113c091863b13c227fc8348a168247361c21d843d050a098202ec313274202741da82dd055610ec064903b00ba062c0918142823f02fc3d986e90d8502fe07881ad0fa60b443d98be90da60ac415a8a530f1207642a880cb17e21104155857100fe047c05f8d7b05b618f40ca92a705be0bec3e5858b061a06f422389d513a21c2c16c44479b3e29cc4ae89e716c625e217dc2b50aa21f4c078807f17e21e2417d8af4817f01fc3698a53056a032c2a88bf10afa) (ReplayFast.packedGroup 6 0x3342eb83a10112170409a414795ba1e1c18987b5028e07f44d3894903ee13fc63b87170b7e07ea0fec53f254207f427f8595055207ec13685bf0c5107f66cf89590bd6179c0be8be318ee474401b85d71161051e4d584d312ba288c206829504aa35e40a385eb146a094a0f6c09f062603860858013013e01cc07187d30626036456e818d085200343c3845318de03842f185eb0bce2dbc0fb87090e161f3c1e4901f0e2e500a06cc01301c6027c3e9800d00e60c4c06580d9134a273c4f08a1b0a7e05dc2d18ca50bc62d0c71f85750ae201fc22782c5058612ac1248419202e07b4864417793c2286c29f89cf11ae0c4416d861d052a17ac2ea812f8bae033206cc09f001a032c00980e30fa60c4c06c899b05221ce424a82970b7a191c0de81dd05e2029c81d40cb8572032a06cc00d013e1f4c06c8739152a125414b85bd0c8e077430682a309f90366009809f00e61f4c006831301b2168c65285e3025e279c4f287e5089e1b6a097c18d18de14fc5a18e3f14aa1b6c03f844f0692180a08ac1dd0b79036618980d902171ea44f240d986260d4463782a901c2036412e40e19af61b5423940d98a7e1e1c18985e30bd6179c06c87cf0e122ef43b184e9063103663c383c9268232fc538400d813e038400686b30f421d1c06c868f0d7d036660081770d210036070849b013e1f4c00980730626038c085800d11a6272c4ff8a05254238cc08a8a0103fa13dc4a9817d0c4e04bc29b884910fe036461e863d122a067c25140d98da603620fec8d3081a05fc0bb895282ff07640be817f0c4e197c3ab88f283b3188c31081550a7a09b20bfc17d0a02189c09786c50a162bda08ac48902290036009809f01c2038c085836b06261ed482680a702fe1ea459f800d03b2273c50b8a19158a07f44d282b90f12100c1868f53060e06f40f28661068e1c5c4ab8929062217e414c82f5084907f6807817712ad076604f800d0026038c59f817f00e603840858313209a029c2c0849b0aba07f40ec82b90f12100c1868f53060e06f40f281e9068e080456292a10cc2081c4a685f9006e0432103c2c70b5605d45a2420193a225640c492a102fa17e401b8cff10161e6c0048427082618fa0ecc1fd013e003400980e3167e05fc189810b0b0201cc070904d06d608040ec88f71336067c2ca818e83b3004c071809f06262b1459f904d093601cc2ae818925420ac40268e51187e067c48586df11fe00242a48ebb03b21722100c177253907f604f800d0026038c59f83130f5205fc03980e102164134053849b0aba274c51082b104ba0ae43c48403061a0c1c0de86610e120b1c82085f91506256c1a381e4801b027c18987a902fe004c071810b0b0211d403980e1209a029c3e98785022a28644e9818d031200344d482b908063ffc183836912ee16b4728400d94320c4c5dd929b0b5a39444bb869500463e045d7844f0a1218ec00686df280505fe009809f0626042c2c0847500e6038424d87d311ba286c4ea87a9031a28a408a8a23158a07f40bb895c822b34ec3c28aa50e7218c40378b8f03c5042e00980e301c2027c3e980730626178c19181590bca17ac2f389ff0f5216fc501810b140204542ca947d13420e4c15c904100d62e5208ad2a111a6103c43a8115023a18ec24d855d08b200dc27b8952823b23fc36f8897203e05ec1d090351fc5042e8b3836f09be4d02070c09f0fa60c4c07086c70d6a1acc35e87470a7e41a43378d3b0c4e0c4c3d486c10c621ce467b8aa50d661f4c0b6817d0d2228e4085844308761b2445f8578821718c439c878500de1bf433b81e3040e160c05380fb0ade026427d844c807b01cc18780a5064a00f465a40e1813e1f4c1b5801300e60c4c07187a9167e0a9407089cf1396271c4ea89d311ee41345bc8b431e0e067c4e88aa502fd0386152801301c6027c3e98b3f06261ea407089e113fe286c5bc833e81c30a9400980e3013e1f4c59f83130f5201cc0c680e113ba28145258a031c7e30ac29f8b43019e175c085817507760ebc43f87ff04020474500890d03ed0476552811d1341080625284a9089e00742bc807f0691047632d8475090601bc28b81bd04021d8a070c18d0fa60c4c2ae9067209a062423a80a701c206b44f2811d13c60ac44ce82b90f12100c1868f53060e06f40f28661068e0b1c2fc894e85632eec05b82c702c904761898aa500de26740de900f177602dc864887907a6106408e40e193ce28a48cc8e3f08ee2a941d788151356044404980e0854b004c071809f0fa62cfc18987a900e6178c19181590b7e17942f585e704522774501818d0a7e18a40bd82a5140207dc48683af05531b7c3f942a58f6a196c542916709660ddc3f7417f8292272c466826f1336033c05b85b502fd097e56282a5121506b61898189209a419c5bc815a831305ec2eb8b0082b70c4c71f8b43067e11dc4608149055103865dd80f6813f038404f81ad138a287c0ad87ad0aa5056e009815b132e27144ec8395058601fc158801302b6265c4e289d9072a0b0c03f802f031a1b0c3a8920103d228243d68e73072a23842ae85750b5a25840be8e911762062459c83cd0bda2b920d6c09f0dda1e9407081ad0b3e027c0c541ad8f4a004c071809f01c2157445a80f119322b4c22e87a70dd226dc4d889bb0f66160c098818d0726)) (q (ReplayFast.packedGroup 6 0x98a104c2f304be03cc746820884bf098c0538ede83fb2f4c0fe42558c2e22d2129c6dd0c1108c69508b250be617d43d388f71e22067c0bb823f04d64a920e9cc3d03a504c632f85f31bf603f40988d79075e3c8a117c6ef0d961b2445c843d1db108961a888c6840743141c285dd1e1908062d582f504ee0aaa0fec749070907b62ed8f0e83c3155c3178ca883bb00246a541c788c62ada0d6c48f2101064621291550841063e285850d0b010606318878d0d2a077c88d84ba81b3297c16b80d882ef145420783af11fe2f420b9c96d234e3f0a0adc00907924bbc024c2b70091054e6ae90af05ca4d9c90f414189e20b0209dc31d19e104be21b88f48247481c085c5fd1fed036652f81e081af16bc21b80ad88461c9a026c1191dc101266ec82e48027156c168400d8c7a2ae41b0400980920c4c0068009002601343d086ef0c5a11bc0eb86cb172a1f043ce83370e8207943e4870901ae1afc05684c081af0cdc3d7404d801a004c00480490fa6013426b86ef0246035c2a884690a4e1534a658d8709b23a2206bc66f0d6a1acc3a38b78809b00343d08049801a00bc376800d005e01243d2855302810126248800d8026003403980e300920024026809f059e26c2026c04913a61ddc00640498026003403987b501c60024026804908de0cdc3e980d70dde18b476c879d03ae06543658709172a05145698ba3137a27044b3829d17f63e6c0f98537038e072417a8a7480930134009800d00e6038c00480d70216012409782cf0c5a154456986ef062626f44d981f70e121b2410184430bc62d0c0be815d01b2252a097c3130f5a37744de4049801a0b3c02441238c5a1ce4365878518a61a2445c80828093004c071800d009a035c08588cb136601242aa89b7150a048c15d410b801a1f4c02684b106250126024831281af22d4026c013001a01cc0718009013e0132056c2b922fa0c32026c555015a0134004846f0026003403980e302b902b6004800d009a1ec47a6855508de0c4c75885790b5a01fc14082d901ad01360048013001a01cc071804d013f1554097404d8aaa002400980e3001a01cc04f81910626042c2aa8af9024a1ec436987d3015a04ec234807322da15e403f85710db63bb4590804d058a092475987d30626054c206815b0a7e14d424985d50111056e3e9822e82a723645118a210a7e2ef40a98bc50e1e0a6c04484cf0baa13e4249844f22d904ee5008a050d0a280a056c3130bca41a4826906711b2056c511409f801a004c0718009013e1554056409f801a002457c87030aaa027a097c62d0dde1ecc1c98e8908e215e403f82d4815b01cc234815c813f0c4c16884690b123abc2bc84e501321f442dc400d801a2764763800d02ee2762006c0090d861be41a580ad030202b404f80090d86004c00689c524022e8c34d81951d2e22d2006c013001a02b400486c30df21ecc097813b0c0a22d48b584b4827733e41c985530b9604fc09d84431c9e16742cd876f0f1e168c11285131ea2424c4a5412f81e21e9c93040ad80121b0c37c834b025e027c3618751001a004c071800902e615440bb88e113d6289c1b9817d052a063c516862d195226bc20680a9035a0f5405694c0835b015411883168153020405480da831f1ea409741778f4a04ba0b9c6710f4a28dc4f5412f813e002436186f90026038c2a98190813f027c0098c98813f004c4cb87a50026154c0a08c28801b002436186830df215ca004c09f0012003426b4009801a027c18980090269019e2d4854900ce4cc2004c00d1cc2027c18987ad0026027c1898073001a038c09787d315ba15744de89c12542051c4d98487136e05cc2f28189158a081c002819f233e399c790863d0012022400188711d861d643b041738aba26dc0b985e5209a41a45628ebb12163bf4161414783ee1c5c0a34173936e1794826818920d2097a0a3c53f055213fc044412f801a027c189812f026b1eb44dd412f813e04bc00980e3001a04d473081470aa2048a0a3c0730626051c3d68172807f00fc32141738e720c4c4db90670aaa11d4542806f0c8606f460241478fa60c4c4e08a051b3a419c4bc847503be01ba09ac12f0026003404f8785296904be00688b482471e140ab83010f9e125487f859c801b155400641158b2a063c82640498bca06b2006c00d090e003408a812f009103662d18c8d053e2932044c26d0c52189c2eb80d88093027c3e9800d022a012404486bd0d6a1b1c009807306261a4409a86bf0c9a19bc15492a102fa14fc37280e1052a0ebc091811103a24322024c7d301961ce454a82970b7a191c0ee80492841045604487a1013d01262d180490e8a0452091c0e10c4e03661d784dc811300342438089013e1f4c00980d915ba00340398313139e278450b8a1b03ee28fc0978177026a2692044c09f0fa6004c06c8add001a01cc1898089138e27544e881230a7e13fc950812f0552253409a899b0b2a03841d785150bd605cc5a140e18bae3f32044c0d90026003404f87d300e60c4c044812f07620384085412f8b4628e2070cadd18de4a84154853f16de07dc27f87170e1607ec13689a90bd604bc3144089813e0034189808901c204d615c87871b6d022604f87d30026038c06c8add001a01cc18981ed0d6e051c4f3899d129e278c950817d04aa16540bf85eb0bce) (ReplayFast.packedGroup 6 0x1e451687a9001201e44fd8a1f145a276447086c30ea20124862804101c6265c00e8a2717a61d241f483af10be014c45a814d12fa01644b08075135e0ae449f879513d606f45bd86b9096d01d64be875128e20a845db85150e3e0dc432f8c1913d611d435385a70046002c5ce84c680b302345f687f680a727ec47090c503fa20945e987490ea228242c18b79159627ac34b862702ea05f4136814d0c162584390897d135e02ec01186610d4e0d1c8298fe8803b01e4020899701c600244fd89d900924314361805313f6287c6fd88e1031a0ebc3fe83e910be1d440a6897d012a26bc02c8961003a10bc4f5886f151a2ae45f684ab057e187c59c405982fa02a4616879f1759014e03c8041132e038c00489d900921b0c4fd8a1f1bf643144708a09031a0e1443f85810cb61d440a6897d012a26bc4368059033e41cc31f8ab90c7a157c240805309dd016650488e1031a03da020c049001201e44fd8a1f145a276447086c30ea202d445a87ab1bf614440208a2700b2282403a817d12c2056c045897d135e4eac8b88aab0e3e09b202cca1f144e37ec15e90c511c22b2c02c896102b625f49d59171070a0e941f9840e80b3289c5658a1f1bf643144708c010402035a020c00900f227ec50f8a2d009202d46fd88b5057a276486288e10d86185c504858300b226bc94080b710da30040ad804112fa33fc3f6825305d6454a05ac00913f6287c4ec86c3061e0cc419a831d12c226bc04a8545144e022c50482830b02113c43784750d4e008ca1c408b8aae0954143858e80eb0dac4fd8a1f17a60af486288e10c4e054c05a825f0d2e07c44d74049801201e44fd8a1f145a276447086c30ea203945138bd3116a1eac02480e318523c443a481fd07d20ebc0a6885f0ffa25f410489eb0fee258403a8a09127e26bca3882a1176e103c38f901480eb3c440fe882f0e922f4c1dd85f100ea044c3908cdd0cc215fc0e690210b2d01264ec86c300120124198833503b901264fd8a1f0a221eac5138bd30bc623843a8804912c2056c4be93ab22e201d4504855704aa26bc3fa8dbe80eb17c456584050a2a09b444a874f06fd012615e89fb143e289c5e988e102fa14ec0248153074a0ebc50483970d16424a024c36b057a155c2be89fb143e2f4c2f188e102fa01d43c78049016a10041ff85df0116015c2b480db10de029c0954075943e289c0be815317a623844d7947102e2097c1d781e9246e01d46df417182fa177c045862902e2185212fc3a507d244aa05ac2bd06d601241e480b482a71b743ec40e580f2287c516800913f6276447086c30ea222d40728095066225f49d5814d00b2265a0a6cdfb1e220d240d280390776023431f82c1112a1ffc12f40598f1a27ec50f81530a2210041ff89eb0e6a1a34319805881cb002403c89fb143e37ec45a89d911c21b0c3a889af063a05342ab861718523c440c68039077622543ff80e506920694046863f0582097e2af83a881cb238410489eb0fee03944b0420988aa2a345d68619180d053603c89d9135e0c7400489fb143e37ec45a88e1141221b42f680411afa3c440c68385075e103c0888d77219210940e5861b047d010603c89d9135e0c7400489fb143e37ec51688e10d861d4415e82b7076614440a6897d041201042ef817b1fce0dfc1e98ab280834eac0208253863a0bbc1768253016e070428d4209819e2af41b3856c829b07a40a681dd92c2056e1a99004829b05f4058893c81af05f4492909280f31e9403c40ab8ba60ab49964079a3fe465c00482090156352c86286c30ea2035c3d188db00f237ec0a6899101fa06344f28815187a0abc3fb893f12b5053600482090156352c361875101ae22d43d18a211bf601e42ab88db218a1e9c15e815b00920ffc2c78255029a2fe405acae1074a108203cc2090156002436187511a961e8c510872511b643145019423159637ec0ee8991031a2054a0180b500f1077600486c30ea2082405580d71a9622d43d18a210e4a508c5018dfb014e431415c87a703ba1efc33083c9037a0b9419e830283bb0af451086c30f72077418790050299077656588db15c2500c1d283f281af352c3d190c511b6286412b92ef135228846fd87bf15c20f8c391923707d2097a055cd03232e08240ee80d70f4e02ac2ab87a305e626fa055c209218a1b0c3a88af30f46280c45a94230b02029c6fd84750156264407e818d13ca20543468c3d12ee077c5f38ffe815708243d18dfb0012508c05388b50572431436190ad02a60ecc4bb83c907fe100419980ab00ae2dec31e89e5032a357c17c82de81af035c36187510f4e43143d188db04ae4bbc4d489bf0f7e185c38489911bf606347e980fd102a06f44f28c3d20d625da06bc65b0d861d443d18a0304ae4bbc4d485810f7e145c06b415385720ecc0a942098f4a340c8cb8009041209dc0718d4b0bde1edc3d188db132204c45104277a32e17cc2fa82090012178c91e85571a961edc13b87bb0f1e0af43d188db1442197c23a859d04aa1e9c053814d12b62fe46fd80db15c2108404583a484ef1b0c3a890e3232e1e8c46d8257135228845708aab081a37ec135c05504bf09b442f819084ab1e3c62580c5037a4e7c2ce4209a32e48f42ab85e30d86002412a80e303ba1e9c10482250f46264497789a905de03f405389e501ca)))) (q (q (q (ReplayFast.packedGroup 6 0x272418e89f711a20adc0358b95057a1e1c29c8cb70f9e015c1e48509012601d44f9858d0b2a2b8426a857a80eb0adc800405394f61b4c1d993a10012001418989ed0bca30044a880971d2606542c6404f856a001400483b30806001c17240458fa60012009c0050626184c0028313001222d43d489f51bea01fc3e28e92800b00143ef804f000a1b0c00986e9001201144fd85d30ac2113c03a862d00a6194203ac9fb132e174c2b08df503da276447086b70ea2287c6fc88090c7a063440a4059857213443f1404f809e001202acb1d1411014e34d8767045d013e3d68005200e1b0c8978012808b1e94002c6c300260014022804f0c5a1ba425a84e328861d9c74b4045808a1c643618013000a011402a805300b23d42029c0e30a26004c35b86c30ea227144cc89b11fa601e40de89b700a626f491b896700b31a6ca3540538e5a014a02ac62d0dd251ac0548db8800b001401786ed008b1b0c00986e9012a004c7bb86c2800b004c3618005009e2fac3618013000a013c35b87510012011447089fb143e271402a80e3132e063473680ba80ab011400480130d86001402789c501ae01d402c83c90dd24dcc02a84db02661c24398916b096e163c0b181bd011502ce28c84ac80ab1ba402a4075808a1b0c009800506620cd405a89610bc603dc2a24059943e013c4e280b315c2287c47086e90d6e1d449b984e709b6205431d844f270621ba02ac0c3096e06f4374937300b2036426d852f22d501163618013000a013c17486b70ea2002402283d124a20f6446589b501b6038c4c08075137a3c4407287b91bf6063433083af102a1a0402a40e58bde1ef409840db87a2013c07289bd07921ba43dc8661037a4dcc02c84db096a1cc48b5858f02c6022e92f801e80b30ad4374937301b2136c261916b026e1dc40af40458d86004c002804f0dd21adc3a880db008a038c3d389bb1302232c02c40458216036c3618013000a044c19983350f4e013c37489671296151402284db01ee178c04587bf150608ea089c04f0f4e0af44dd88cb15c237ec08987250f7e431439183a50721044e15a92ab0aae1e3c540410b8d86004c002804f00ea49ba07bc4db0dd20364261813722d61dc40b0822a81cb1ba4396863114f21b242e280d9a6e6010c261877501b1036e3618013000a013c00492b481af1ba439686310e6e1b247a880a989b64dca027c6e90612013c04ac55b0615013e5b582b91d120e2c1c7855b080208cc02b804709c2070a002c0130d6e1b0c3a88009000a23844ec89fb143e26bc18e8095144e013c28989c515c22f3445b81cf016602a405dc3951bf6181c98588150c7502a66fd80a8816705ec1cc8420815315ec40a863c809f0c7447086b706d644bc4cb8f111af220346fd83e8800b004c35b86c30ea200240548095000a144c95a8e6101c608943d38999137626044de807905da0bbc5458ae11bf63c4420681cf009e205411f87bf0c76201c2af872301661caa002c0090152038c11280130d6e1b0c3a8836b000a27244e789831af223dc6fd8f11033e205411f863b0a064c2a002c095001202a4071822500261adc3618751000a1ee43dd92e107b20f5c756899f134a3c446bc801d0cc20ebc40a8d1b00ab212c0e9400580261b0c3748309012a02a407182250d6e1d4405d800500aa26944bf80599bf62b8478888150c7623f45e3930a80ab004c36186e90d6e1d4403c8a8b05de103406b804f8be617d41fd80551056217c0c8817d0c363d142b14005844a285c4d3898f1bf601e417682ef1e22409c1d788151402209c42588a9187a155c02c80db0f7e0f8c027800503a9036e2f185ca8177004c36186e90612002405d80d78f7e030e38484b48177178c2f789ed0aae02b627185468153004c361912f1d8e1b0c009912f0a2600243a88095256a0af43d389991376232c4de831d246e2bf40e88dfb15c202a43df90c50e4609b412f40a98be617d413540958d86004c03ac6e90e5a12d2009c013092100762ee83628027004c33687a9002722d404a801d03c2025403a8a2d0d86007450180130bde28842c0847b01ca279204ac8b500ea1b0c3a88a2d25de26a412b80791406007404a8a2101b648dc4bb40958df21e2c06d874a80f317bc08587bf0b023aac21b85b1015901d603a801d0d8601e43d189d9012a07844e280a9132e480406183950d36163c5bb82a703b625845d183471a9d02a600e80790152025645a87a300ea01e406b8a2714122764361801d012a038c4cb80bb16f227ac072c6990df21d0a05dcacb1e2223842f185f1017625f48b8851508be1ffc44e874f075e1d342b08b7d08a2200a04ac0950d85035e00e80131169030e2ab86c3003a1be439740a98aae4d2203cc075003a1b0c3d189d900f202a44cb80c3116a15f451389af063a103447080d701b625f45519237113a2aac1ea871f0a2a117c3a6874f1052303c002c0050179036e37c869b0e85035e51389af0bc602ec4be8aa31556054428c85fe8187289c4d7831d0df2282433e80c316f227ac34c855b1ab65352061ca27135e178c05d897d03922a8c2bf866281771be42ad872e815322d4361801d012b1be453d407993b226bc361801d0df23c2c0ca8079132e2f1c0df407994f622d203ac0092451014e3c5827c8093224c2a040418b1e030c2ce401d8922) (ReplayFast.packedGroup 6 0xc4c00480750f52174c46d89d31432280c54685630ac239fc2f2808f08ae1e7c2c082c1073e2d541dd818f1ff500b60d3839f037d004e2278070800f004c00284d7005a001c0028013008a0c143d04045800a0c4c00984c1000a01ec3e980130d7a193418980090d56001c3c383b3056e01ac5ca85390f9e0f2402282ad0d6a013c2d386d6809f1b9c3638f330d210116002807b056e0ecc03580070f0e14e43e980130d7a0c4c00486ab0d8e022c3488ac319061ad2015c5e709b9001e00480130d56001418986b30056174c0278079008a01ec3e986ef1ea61af46c981e50d6a001c04a4045808a0014015801300121aac35983130ba6013c36386bd04b218ac3a386870e0a03bc0218467181e1a4203cca9904d1013e0028313002600ac02784c08057004c002831300561304016c3b31b0e01ea015c013000a0c4c00486ab0d7e1b1c3a3864d01261b9c3e986bd005a19bc2e986e50b2a00ac37081d8805719bc2ca86b317f61c542c1802b033218f2016c013000a01ec18984c1000a004c01686b507660adc035848900f1024e00986b3000a0c4c35f874718021a44260808b8026001418980090d56174c1d982b7153247c203dc01306ad00b600980050626002435586b316aa14fc3e986bc80270014009802d0f120ad404587d30dde18b4588830500f6024c809800728d619d404ac09508da365c6c34095856a1e2458884491271001e1d980070635024e0d8820e81232744500864b00b9022e009802d116a0ad4002878900120ecc201800700c61b64339824f196e250c54140858646272c2c186230292017203bc64b1c6601762e985630bca419c8268b5501a2127426540538ba626c44db89c10c961794833904d16aa323c06884ca805b00140098313005a1f4c377862d00a6017403b891d0ba615842278ed9032a06c498a87ad01f226c44cc89bd1f82259a03bc00506260174009802d0dde014c3e98637010a51ac2e98df50ac2113c49c8ed9099a06c407c86752176126c8268b550bca2c040a480771eae170c094845b0f5a043c41b887c810b0014009802d0dde18b41d982b7065601ac5ca84ec80bb00240028013005a1bbc02987d30c5a0c4c46889c9133e27dc4f9831d00ba2474a3589b524fa04ec9dc81b10d423b6432289db089e129432e81f680bb00240028013005a1bbc02989f31392267c468831313da2b144028c691369014e3168739184609c4365896f088601ba016c8b5010a014c024805d002600b400287870ac2113c18f87d105f61c0c10d87b280a722d402980858092004c002831307660adc3e98a3b1bea01fc749819503622dbc3d48a29135225dc0e481f3053a274a029c049002622d4002831300a601fc6fa40539a763a4c12780531ab901d63d489f480bb001418985d30091014e2c49340809300244fa8777000900b615b831e802700b40028013060a0124002831300ba004c016804f0f123d4c02987ad0ac626dc2f28b0101a205b4075894a80bb001418985d30091014e0028f53009e1ce43188a7900f61bdc11b84490da101260048005062600b40278116805b00141898049026a01240028013057a0c4c004807500a60a140028313005a1eb44cc402d800a0c4c3e9864b0ac62bcc6fc8a8d0d6e1ed4045857d0f0e00b4258815501221654042851507f6197c02e87ad1062222438483c9024e1f3c2f185a481231eb44de402d863a0014189864b1bf22a343e9873901220554318873906261eb44d99163035a1a540de896f12ce0bb465d8c0b20be0f4c092802c812327044f3813b037a06b2045c64b15e6022c25887ad136e179482680b7033a0592045c563151a12c40aa808b1bce26da045d00f20ce41340c480b7043101d60248005062600242e98053822e0c4a024c00500261f4c15e831300120ecc15b806b172a012446b89cf143627c44d285d3063a37d4325815500a615f43c3853900ea1f3c50b83c915aa01742cc8c7704ea0c5a02ec31d15aa047a029c5d30ac2273c6fa822913fe126c2f2900f031200743544049802600141d982b700d62e54189805301162a34024899b138e37d403f82e1061e01743c38539196e1f3c02b83c909161564632405d80a6012400280130fa60c4c4ea8df500fe022c0aa8e93151a271c4cd826f0646272c02e80cf0c46084c4e881290b2a1bca024c005002601243c38ba08093014c00280130fa60c4c0458a8d056e0ecc15e8df915e6158c325807f1d260b840ca8093009226ac61289a1134e05548628ebb1d2a21c2024c56315e637e4546863d012a012450281550dc2021444b865e80931794807906716aa06245658ebb0496024433088210ea6012204aca8d144628040aa86e10bca419c7788202812700141d982b700d62e543e983130f0a18c402e89dd041a1bf202ec3b3000a0adc03587850c6209fc02e81b68117014c00285d30625014e1d9800500260adc03580091392267c029808b0012001400987d313ee0c4c029815513920c7446883b3056e01ac5ca82bd0f0e14e43e783c900ea27cc2ca8ae103b213542f5840f107e024c36f88ff01121d647f640938b1a024c0d4408b8fa6267c18e89f711a20c4c4f685e5042630ac833904d246611d405b807913e6081c0b240798f0a34ec13f837c80a7004c0298a7b0da60ecc0098009000a0c4c2ea85d70fa6)) (q (ReplayFast.packedGroup 6 0x1454207804f04061b14a0185e50c523b9427a88e30d5d00ae0038009000a01cc07183130056012401682c1032a045c022c0030c5a1bbc00287890572083c3bd402da1f6000a015c00300120014189800700e6003c0718b3f13e61ea44fa86ef13ee00ac16081951db23a5c811866103ee4c4435089da8057000c004800506261ea487d89f4804307fc171400f800a1f4c32d8005000618dc189802b001e450401089d500f2272a010c00f004200148a082e9062600ac32d8076801f00240028313005600b411c8561089e003c148403d8bd6216c3114039904e145405e8f88805b0014189800700e6038c01580030f6a174c2b0844f001e09740f687a90059003e001862b000e00143778739001d00b62e985610c962bcc32d8a2902aa04bc2278ee5101621ec3ae893713c900ae004800500560086001862b000e00143778739184610f4007c4bd045d000e00287d30006001400380730d8e00b41938691061e0024189864d00421af400787890d56174c0f688fd0da61e443d6806d0572100c18380c1172a18d41aa8058805b00140048313000e01cc00186c70c9a008435e800f0d56174c0f68e7f0ac223f43cf86d30f220b041c9839500da0ae4590806300d601a45ca8a88801f19bc35585d30d7e02943558f0f0b2a1b943d4860711fa4a8473f8561072a23fc007879f10a2073c11681928043001418980030d8e001c32d8021007a1302010c0050006002400380730fa61aac35e83130ba6193436386e503da37e489c82ad1cfe158434886b50f3e008407686e7053a1fc434f40218c9a1e7c35f802d001e18f43c286d30f221ce431886cb0446064c0de81c10cf21a543734003800e038c0028073062600240108af303da000c11c89cf1bf639fc2b088fd0f3e00e2001c005000e038c0228021000601cc02587d3062644e44ab85d31cfe192c6fa8a1715e61e241748a1b0f5a26ec15c840300a227fc0628d07061a25cc8ef81bd113a07cc0cb82bf00cd01462e981550ac217948268b79003a1f0c8cf85648097008400380e3008a000c0028073062637e40f68af305d2174c89c864b055a39fc2b0879f17461ea40c686070c7a20540aa80af10e225d457f8090804300143e98009008a27cc4e4800701c6000c174800500e60c4c3da89f7004205ec2eb901f0742188c0aa947d0bd61eb417a402180120014003807301c6000c02289c913ee27c418988d113e64a840a3804b13da01d408b8051075e00840a28b95086229f41aa8e8880a3139c7338e890e1210c2010c403057227243c487fd121a19840de8cb5061a029c062895106d205f406f81e90041012e4f889f311a21e2418985e5209a081c0538661037a33bc08b404580060ba400283130cb6011402589cf0c9601748a089fe8097011400480050006001c3e9865b05d201cc189804b00a208e45dc82ad138e089c04240518e721adc039831303da37e4579865b05d21ed402892a1070a0fb441788870f5a174c6fa864b02aa049c2d285e32082459c180805280a3196c17483130c9601748a08a0480970c4c02589d30472275415980f501da2ee2025c3130cb60ba402585d3227237d4325856110120174633800d1406089c4ad404b8cb60ba418992a30c96032c02e8a04808b002400189f10012001c07189c9000a0e6c189802b008a01bc23a906713da0c040ab9166808b06f40ef8172805701d41894003800e001400480450fa61adc071807306260894025800303da00ac4e789a51436285c2e9864b02aa103473f8515009e4f4c3a681d90bb2073c2f285990cc5013e1cf82c1033616a2015c00303da37e401582391bea158447e88090073371c475402b9bf207b40c685d31bea192c01c8e7f0ac208fc40488a70c7a1b8c0aa88711162269c1e981cb15f9000e4e4899f13e227cc4fb802d028e000c206817b0bae062480f83a10c52109c0aa83d50eae117c32f888308fd000e206802d000605540ec85eb0056103c362811d0c521d942e6841b083a2b541614003805a051c20693750b7e0e140bf887f0006013c03d8051176e02243ab81ee80f70ebc362890d0ec6189c20d841d08f1013e08a90668097038c11280730626013c0f687ad0ba639fc2b0804b139e1e7c47b404b8626174c2b0807303da1ce432d82250fa6192c02589a51436055403c89ff0f6a1adc32d812f1dca01ec40580cd022210640a040798ba605542b085e520ce323c00e82428097192c2e985611cfe37d489c87ad03da18c432d82250d6e37e407e86070f3e06341c283af0072002c44888a7009601e44d593d9133a02bc217896480f301e431e404b90fe37e42e9808b02aa18f424080790095022e2e98159140a02ac0c7862080f31adc36986e30d960554111840f0396064a027c6310e721e1407187d3044a0c4c4e4899f13e227dc3d689b500f227b454a804f00f60f248b3860d052e1254169407b8e722bf40de85bc80f31f4c4fb86310e721e1418985e520ce11d40378677037a05cc57e869507a6276c23b81fa809f09fc0d681bd02e501160228007000a01cc189804915e607b43d485d30fa6274c4d48a19144239fc514864b005a37e40aa8870808b001c071800500e60c4c02280490f5a1ea42e987d311b628645148a8d0ac6279456c808f011a1584217860708ae02bc4bb40458cb6001c071800500e6) (ReplayFast.packedGroup 6 0xfbc4508d3308720a3c69c40519b1622d2023c11b0232156c02b8a5f008e18d4364852b098500b60098003082a2b7401687a70e66252c4c089b516fa4a84281401380a2004c8cb400d91423bb4006405180a2117201fc7790c621e3401f40518012000c4508eed1a6600340298051000d014e004800311423bb40068d3300a20dac025405180060fbc1d683411b1610e4926828f1a861c02006c0030aaa2a942bc84610d490026006927100120034939400980060024028834f002a0ef4006845d0f4e26d44d98ab919862fb2028c00d116a00341e7800d014a2b6c001841500a23d4402e4051801a029400480cf15b6014c35b8003082a0d643d38981136a03f447b8dfb1e2226cc0cf81a7004608fc281930b0c761b4c3d98051078210d434a851d00ce048c1f1820a80a71174006c00d005a475a006c02d232e00b40048003001a014c00a8f9125ba065463389e5157227d2029c36b014a012e56d8003082a1e8c61491b111ed003601680090006012c00a8f9125ba06540068108809700b400480a506d6000c56d87a50096042420a8c2911ee067c0d3823f0a064c2c31d86d30e01012e0018359075a033c2a980d50f4603a44f285ad0a59002602988b500a649c402983cf0012014c031804b0f4e259c3d2806d25aa50ba036c5570c621e2c3bd85cf09c6125432387d109720b9a031cddb000610547a889bb119601764c08b2911ed014e016927900a600b400487a312b601743d286171ace280a02ed24d26b5014e004802d00060eb461491970f661e8c3698aa080632f3c2818b7c8057078c13d86650365007600182b714ba34c4a0e82f68013002403691e4801301b4938806d009600ac036801d001217a402e80530be617d495a87a715ba26ec4cc894b137a1c4c2ca8661006214ec0bb401d80da49c4036804b00da0024015805d00060ef43d292b5057a07a43d3801d137626644a5946700a650bc3898c190cc200c43d9857b173d014e02980630e7a163a036c00300ba0d34004802d00b1017602e91e500ba0024001836b021201b42f791d726760024052805d06d6000c084806d0bc600ac3d282250f4630a43db806f0006105450c8231144101be2ab80a50d2a123c13180a71f1a151c83080190f46256c56c80dc80db475c035c225014a000c20a87a31352256c4c883e316ee30b4a3382490a0623e2033c003082a26ec4e08981137a1c4c11840638aae1e2c1af8f8d015901760168009014a089400184150f4e26ec4c089b512961f1c47b8b7d0492140a016c7a5004100ae0048003005a00ac1a691e500b3000c1de82b710320cec5ab402b805a22d400180090f4a00b411285bb082a04240318acd005601642f1805c80c7388c3b58e551ad217bc600816680bb0d848eb87a318562864164895a80b31e8c50c8b7b13c9014e00180e7096900b60298003005a0ef400487b30da61e9c4dd89b516f626ca029c003005a0d340048027056e2d5ca0e8a5d085a014c07387a5074d014e32c9413043d0146001875f0f65013e3d28021009703c478240459f1a151a016c0090f4a008411287a7137627044c089b50d5a26ca015c557027e172c221923a8043156c00183ad0259002622e8009001e121c3d180d513521eec94d40098012004e22e800f8f4a002e00183ad0375002600580090fb616e445a8701013615d2005d1e500060eb438086d30f4638b49b080d50f76189c384924d079205b4102400980124794001870106ba1b4c92687a326bd0026001834d077a26ac06a83c907c227041668a91160e093c13c8664800f4d2c083400587fa000e00287d3001600141898013001e1304001862d0dde00143c486bd00121aac18982b908062c44698802b076e001c07786b51b261f5a003c00508060ae40228007004100ae15c8b2100d62e542684013801e0014189800900161aac35f85d300560014004800b0d561b1c001800700e6158400981be8057000c87d800f86ae002e00287d3000e001400183130012002c4e482390ac2113c007899b0f52274c377862d1db219440168284801f0024003800500e6038c189800b139208e42b0844f13aa05545dc8e7f001e274400187a913a61bbc76c8195058200f40158284807316a401c402b86261ea44e9862d06560dac7889139119a00ac4e580390f0e156430688630ba20e8c4e3824d048a2f12015c8ab06b613aa005c007000a01cc0718003062600ac2e98561089e002c76c8195009343ec160402d8572100c010400b800a002c3c482e9000e01cc07183130056174c2b08df5010e192c89c8b3f000618dc6378155005a1ea40288ad9140622d406282b908060c3468381bd12ee198c605849f0b3100b60028313001e2dba005c007000a01cc07183130056174c2b0844f1bea021c32591391e222cfc00780030c6e1ed401686b70dde18b476c819517460b041c9839f001601240258051133226842ac84070369012e2e98155073e37d4043864b081a1b143a68b550c52306420c86ae8093174c0aa85611bea021c89c89a700f204bc01c8ee5075d002e002800700e6038c00183130056174c2b0844f001e2cfc0168ed9032a0b041cf86b71bea021c32587b51356288c206804918321bc4298800a809302cc00e86230c42143c136402d8ba615846fa80870c9644e47888c6f02aa2dbc3d489a9081a))) (q (q (ReplayFast.packedGroup 6 0x238401689fb009300d404682c91f9d00b600289971462287c0528961001200844e28bb103d226bc470802d00922824a7680b107be0f74178804f00c6289c01a88e911fd018e001865b051623b457487ef1a35013e0408f8506da01f2024c003122e0a3401a402d8042000c352818b0b721e2ca5a4009800a00d400b86d31696000a003c53f177a1d9421b8c2710b100160048005000e00b48f2804180060d3c79587030e0100b6001802d000f001c3d28009009e00ee00186ef004218b46c38ae9077e0a22003c04123ae01048f28003075a001c01d8f51008202943d28005001210543808af90f46061408c88db132225dc4fa814300fe0b0c16281a10a06158a01dc04123ca1e9400280030012012401186a106b2010405283ad0e022be40c281190076050c03f87a313220b140ca8221085a1db2024c0410092479202dc3590c561a242ad85cb027e12fc21e9451030a0aec18f85b322f603fa024c003000e04241d6836b014a08940f480410f4a001400484150e021b4c57c87a3024a061408c899113ca38b40a18bbd0eca01fc161871b048a216428184510ad101063d2802124e200243d28021014a001c00280491ea2488c4c0804100b3361c001839315d20b0423680708083008431680cf0006105411789b328d6059c33a89b70e7a19a433390bf0aae0102024c62d00060d6402484990d420192024c0210dde18b4a359437003314fc02c8019042216842554007800a00243d285531da21e940048007000a479400fc5530e023abc57c85a305b9001e00180451b0e2ba423884db1a6d0016003800500121e940139270800f001400480030092001c38691e9067250743d2855b195e4d2400f85cb0a46099454190d92211001e3d28007000a0024027c8b5004f000c02788a0800f012400280090dde18b43d28047004e001c7a892231302252c046805b1b0e000c1c98ae908da0b5202dc96713020234465862d0d6e18dc11789b30e12096c29f8bbd098a05e41238a6e804f011c31680030682009c3508e97035e0192013c6ef0c5a009c02ccd870097000c57483bf0866152c26d805b2886085a024c0090056001400487a508ba000c33588a0801f1bbc0414005800a475c00780051356257471189f7001200444c9804b12f21e94010804313822b3c5114011a1f62f3a007c00523ae003c93840058012004400280490f4a22d400183bd00b20adc215838b009f046457c87008087155c021404980060014016c3bd1b0e0022002c011000a3d44016804f247a00440028f51005a013c2f187a50012155c024804d257d013e3d1806b13e901263d285570022001400480438f1612542fd85bb05cd00b600280111ea200243d28d8700420e4c3e3401180120044015c003077a0eac3d94011801200b40158043002230a2021c02b0b721e942a982fd0ae900ae016800900564934024402b805a00141b2800900060cdc3d283f123ca000c1d6870100561b4c2de87a30e124d82016c00900061bbc316802d00861a9423781d70d9636ec3d285530295010e004848d0d0e16e43d2800b031500b6004800300c6002400187a51b0e0a2c57440058012000c01683bd000a06c48b98d4702de012c926804f0142010c9b9935d286d013e1d580828097000c1de9173008a389c050402d805a013c033923d0095019e027802d00120c548f291ed00120c5400183290aaa2be43d282dc809f00b40274065820a361a022c62d0dde000c3ce83290d4900b601680450096178c3d28009116a155c026c003075a01342e5404b8096000a022c02d008a493400480499e9a1e8c001838926c101160168003008a01242f4804ba3ca1e9c035810880930114052878b00121a2401680030aae01245da89870f4e0eb4380806b15f2028c24a84848093002402481950aae1e2c31582c1058a0e4c03f87b315f2032413186050772479422181c28093155c315865316ce2be4130811923c901163c580090d1218ac01680d5079201140d783790f4a1544001839d06522be432783c10af23bb41c682ba808b11a45b3402d801200b40258045032a02940248008808b0024032862d0dde3b6474b86a10b7610f496c86c90a5614a43d2859b0aae0112032c00300c73d34352402d8d123a5c0ca802d00971e9c3d28021130100b687d878080273d441fa40098026475c00980090f4e00b44e0401d8006031c24386a48027004c02591968027004c031804b00120074939406380121484001404b8012000c025801280a7000c1f78ff480971fa40ca83bd1995007600183ef030e0072009c053232e1e9c029801318520cb4025401380a6000c0048063116a014c009800900064da43d18a2128462c9405381bd226d018e6c591e280a7014c939802d0011014e3d3805280bb0314031816900ca0f92029c0530012004c016800306861054465898100ba0cb48fc88f680bb26d446582e900ba2e2c4de84750e261ab459289b3114621a403192ab136e1efc2d5827307cd018e2d38559149101764da80cf01e606044db81671365014e004802d08b901460018f7b03be1f343bc8ccd217e190c21d911e805b1e9402340138012004c0168957131a27c40468df50f4e26ec8cb804780060fbc45082b91a623fd411a8069008d00b60168051000e3d440254051805a00240018051249a22d40018341075a) (ReplayFast.packedGroup 6 0x19d40fa801501a62582007c00313f625f46fa85d302aa26bc190863711c2105432d8079141215643c585fb13d614fc2ec8c2b0c52178c2f58129001e033c133400f93d625842dd801b1dba164a006c005001627ec0048003000e0ef40b791731a8e0d3403f8df5001a22d2005c0090056001a004c0050006001c1de87b30da600d2003c005000e00240059201004e002c004800524020ae402988b9132e000c1d68007001e27ec2e991390ac22584227862f04a2195c0c28af8801f002c004800524020ae402988b9000e003c439400b8012001c002800b004e271401d8dc2801700140018997000e002400589eb0d4200444fd85d316fa2584011805d00a900460228314801700145188003132e001c004800b144e41a4504801112c24da400b4011946214fc51381e911c2000c20a913901c227ec0228a2d0fce29cc12387631e022992005c38702d61c244f58bbd0da61dca004c007000a265c51888e1135e02940048a2d00160044009897d1ea248048e08a27003227ec00e8687003e01fc0e38003075a2be40c281190285007e0018415058a0b0c0ca81a10a06159c5b3401d800a001c004800b0022004c9008a31145a25f44d780a5132e4704513801913f6000c1d688e113d61ecc29f8cdf0482000c1d686d315f22ef43b2818502321c3c0a1807f058a373c0f5874d05da053c1784019866e007a009c00b000a002451689af000e265c51888e1000610540f48359002627ec00c8a270fce51c453981bd003a27ac3508023043a087c0ca828f2266422a00ec53f205a3c041238f1110b10066001800b00220024003862b0d12006424c80ef020a1ecc2ad8121116a070c291804c8033001c344862b000a265c00989fb0022002c0048a2d135e28c447089eb003228244368f11003a00a4329819505961eca014c0cf000610543698bbd0c721c4402d86f3167500760028a3113d614fc00880070ab6000c00583590e02000c1d686d315f21d940c281c3009a0a3c29180b880331a24052839d057618ac001841506d60a5c3848bbd1e021b4c71d88ea8027000c00580110012001c0028553062a007c2c385a324220ca47a18af8801700140048a2d135e001c4cb8a3111c2000c20a89610022002c4be8f5124020d948e08a27070227ac29f8e6919be113c009803113f5004e00183ad0aa607143d9857915f23bb409e80290719002e002899712c200244d780070c6e28c447081e9001627ec5e7808d275206541248013144e1f9c60c84c50356211478883e8802725844cb89fb011a1a245b3844f03cd002e0f48011000a265c4b08009145a02944d78007146223840018415062a27ac29f800b144e1f9ca388a9b205a091c78086d310b21c045d889c48017001c18a8553000a000c1948af9001616e416e85868023001400488728017001c3448005062a27ac51886d3177a1c2414b4009800e001437782930012033c003862d0dde00144cb89af014a000c20a804506b227ec0058059001b1bbc01080050c5a28c44f5801928d5002e51888e103da37d42e98561010e055401e844f097a194451386a113d614fc64786290072467c3794009800e029400289af132e258400889fb008a027c9004007800a28c450f8009000a287c4cb88e100061054003897d1ea20cb41fa4007800a28c450f800b13f6000c003800d132e004c00e89eb004600d4369804700060d0c3d986350095007635b88e101f9004e06788e1082a0ab40f685d313d6017450480bf2542248a005c0051462287c004800d000e0014001800b0aa6011c9008013009e1a92009c00300a2326c1fc83f7217e00fa005c005000600342c88a09000e419c8268475014e002c90082b9201a014c89b878d0371002e001800b0d4a111409c93a0801b00144cb8961001a27ec1978a31143e2384024400d800a28c450f8009000a265c4b0832f000e287c5188003001a480400e80130aa600b401a86d30f6605742358ae8805b16e40c5400d801a000a009c99712c20cbc470800303d2007401b8a090bf2419c8268475014e002c5138d7915960432005d0ed0c861f341fc90be800f00145188a1f000e002651686d50069001e0028a1f132e02944708003082a001c009897c800f001450f8009000e27ec01680cf0d6e28c44cb89af014a2384001841506b200844e28e6f01fa27ac011800b141221b43248dfb144e1a545c0806300ca1b4c37088ff042a1a748e4805719fe01fc0c1840f1ae2029c7c440658c7204bc3ae406383d20a3c6bb8cc7047a2162005c9c51cde28c450f88e10aae169c2178a27006a35e42ca86df239201fc0118359019e10540808345014e393c53885cb07be178c1054007805a00145188997014a000c2c8800b0aa648040f48359000e013e222847d15d24e82003c9af11c2000c20a89eb0d4a14fc1458ae90f664e843698125030a02640a1800722f6114c46280fa805b00144cb802d12fa02940d28f5111c2000c20a88f6805b00144cb80a511c2000c20a802d13f607b46fa85d3010e15843cf87ad11ed00b60018359019e1adc00289af014a28c420a859114124134053802d088a16b40118103086a4e82016ca09042602fc47089eb013a14fc8348f07168638fc09782470d3900260028a1f132e26bc4b08009005a25f49008ac9001627ea016c00512c228c450f8997014a)) (q (ReplayFast.packedGroup 3 0x28c400383bd001218dc00589fb001a25f400791e900fe37d42ad93491b0e1ecc6578a0903ce28b43f38af9144e366c37584c51e4204940008564801f0014518800d12fa00240018007077a26bc0078a272382361c516400f8012001c0078041116a000c1de8d86801f0024315800f000a00344be89af0642002c51889fb11c225840128043141221b42db8c01016214ec2f185ed0b0a11d400889eb0d0e2ebc264805f00c229ac28f81a31d95004629f801b1cd200cc2278765152e07e2007c005001a25f44d78321001628c44fd80090c6e001c00185d31bea1584227800f144e07248e08a2d268a18b476c8651032a) (ReplayFast.packedGroup 1 0xc3f08001000600143ea8490800b000400187d5005e1e9401086ec8003000c3ea8003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2158521 : (runProg 6 (evenMask 217) (s2158521,get4 s2158521 0) p2158521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h48 h52 h58 h59 h61 h81 h97 h110 h122 h126 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2158521 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z984,Z4126,Z984,Z984⟩,Z1572,Z2419⟩,⟨⟨Z424,Z3644,Z424,Z424⟩,(R u71 Z1148 71),(R Z1769 u33 33),Z2646⟩,⟨⟨Z577,Z3973,Z577,Z577⟩,Z1365,(R u70 Z1944 70),(R u126 Z2794 126)⟩,⟨⟨Z768,Z4049,Z768,Z768⟩,Z1465,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z164,Z3417,Z164,Z164⟩,⟨Z1003,Z4153,Z1003,Z1003⟩,(R (R Z1610 u64 64) u160 160),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3756,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1186,Z1806,Z2689⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3993,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1384,(R u71 Z1997 71),Z2819⟩,⟨⟨Z856,Z4067,Z856,Z856⟩,Z1493,Z2252,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3489,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1063 6),(R u97 (R u65 Z1676 65) 97),(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨Z506,Z3900,Z506,Z506⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z1846,Z2730⟩,⟨⟨(R u70 Z676 70),Z4013,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1406,Z2034,Z2847⟩,⟨⟨Z900,Z4086,Z900,Z900⟩,(R u126 Z1523 126),(R u61 Z2292 61),(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3551,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1102 70),(R u97 Z1721 97),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3937,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1318 u122 122),Z1892,Z2766⟩,⟨⟨(R u71 Z726 71),Z4031,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1423,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z942,Z4106,Z942,Z942⟩,Z1547,(R Z2354 u62 62),(R u128 (R u126 Z3305 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3376,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z988,Z4131,Z988,Z988⟩,Z1578,Z2424⟩,⟨⟨Z433,Z3663,Z433,Z433⟩,(R u71 Z1155 71),(R u97 Z1775 97),Z2677⟩,⟨⟨Z581,Z3981,Z581,Z581⟩,Z1372,Z1958,Z2806⟩,⟨⟨(R Z789 u112 112),Z4053,(R Z789 u112 112),(R Z789 u112 112)⟩,(R Z1476 u125 125),Z2201,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3425,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1025 u5 5),Z4158,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u128 Z1617 128),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z477,Z3820,Z477,Z477⟩,Z1200,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2693⟩,⟨⟨(R u6 Z644 6),Z3997,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1388,(R u71 Z2003 71),Z2830⟩,⟨⟨Z866,Z4072,Z866,Z866⟩,Z1509,Z2259,(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3498,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1074 6),(R u97 (R u65 Z1684 65) 97),Z2579⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3909,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R (R Z1295 u58 58) u154 154),Z1850,(R Z2747 u125 125)⟩,⟨⟨(R u7 Z691 7),Z4017,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,(R Z2059 u112 112),Z2854⟩,⟨⟨Z907,Z4091,Z907,Z907⟩,Z1534,(R (R Z2323 u110 110) u125 125),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3608,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1113 7),(R u97 Z1727 97),Z2626⟩,⟨⟨Z560,Z3947,Z560,Z560⟩,Z1322,(R u6 Z1909 6),(R u126 Z2781 126)⟩,⟨⟨(R u71 Z732 71),Z4035,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1427,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 Z2896 128)⟩,⟨⟨Z951,Z4110,Z951,Z951⟩,Z1558,(R u48 Z2385 48),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3384,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z993,Z4136,Z993,Z993⟩,Z1585,(R Z2430 u112 112)⟩,⟨⟨Z442,Z3690,Z442,Z442⟩,Z1168,(R u97 Z1783 97),Z2681⟩,⟨⟨(R Z602 u5 5),Z3985,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1376,(R u7 Z1971 7),Z2810⟩,⟨⟨(R u1 Z804 1),Z4058,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1480 u125 125),Z2214,Z3050⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3443,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1034,Z4164,Z1034,Z1034⟩,(R u128 Z1626 128),(R u121 Z2525 121)⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,Z1213,Z1833,Z2697⟩,⟨⟨(R u6 Z651 6),Z4003,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1392,(R u48 Z2013 48),Z2836⟩,⟨⟨Z886,Z4077,Z886,Z886⟩,Z1513,Z2269,(R u128 (R u126 Z3199 126) 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3517,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1086 70),Z1704,(R Z2588 u122 122)⟩,⟨⟨Z528,Z3917,Z528,Z528⟩,Z1300,(R (R Z1874 u5 5) u33 33),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z704 7),Z4021,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1414,(R u121 Z2093 121),Z2859⟩,⟨⟨Z916,Z4096,Z916,Z916⟩,Z1538,(R Z2328 u125 125),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3612,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1122 7),Z1736,Z2630⟩,⟨⟨Z564,Z3955,Z564,Z564⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u6 Z1921 6),Z2785⟩,⟨⟨Z745,Z4039,Z745,Z745⟩,(R u61 Z1437 61),(R (R Z2164 u110 110) u122 122),(R u121 Z2937 121)⟩,⟨⟨Z963,Z4116,Z963,Z963⟩,Z1562,(R u48 Z2389 48),Z3323⟩⟩⟩,⟨⟨⟨⟨Z141,Z3390,Z141,Z141⟩,⟨Z999,Z4148,Z999,Z999⟩,Z1590,(R u48 Z2437 48)⟩,⟨⟨Z460,Z3746,Z460,Z460⟩,Z1176,(R Z1797 u67 67),Z2685⟩,⟨⟨Z616,Z3989,Z616,Z616⟩,Z1380,(R u7 Z1978 7),Z2814⟩,⟨⟨Z849,Z4063,Z849,Z849⟩,Z1484,Z2220,(R u128 Z3085 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3470,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1053 u69 69) u81 81),Z1634,Z2560⟩,⟨⟨Z493,Z3868,Z493,Z493⟩,(R u121 Z1255 121),Z1839,(R u61 Z2702 61)⟩,⟨⟨(R u70 Z664 70),Z4007,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,(R u48 Z2022 48),Z2843⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z4081,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,Z1518,(R Z2274 u112 112),(R u61 Z3226 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3545,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1095 70),(R Z1715 u33 33),(R Z2593 u122 122)⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3927,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,Z1307,(R u97 Z1884 97),Z2757⟩,⟨⟨(R u71 Z717 71),Z4026,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1418,(R u121 (R u97 Z2104 97) 121),Z2875⟩,⟨⟨Z924,Z4101,Z924,Z924⟩,Z1543,Z2334,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3635,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1139 71),Z1752,Z2642⟩,⟨⟨Z569,Z3965,Z569,Z569⟩,Z1353,(R Z1926 u166 166),(R u126 Z2790 126)⟩,⟨⟨(R u48 Z752 48),Z4044,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1457,(R (R Z2168 u110 110) u122 122),(R u121 Z2944 121)⟩,⟨⟨(R (R Z977 u52 52) u148 148),Z4120,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1566,Z2395,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z985,Z4127,Z985,Z985⟩,Z1573,Z2420⟩,⟨⟨Z425,Z3645,Z425,Z425⟩,(R u71 Z1150 71),(R Z1772 u33 33),Z2674⟩,⟨⟨Z578,Z3977,Z578,Z578⟩,Z1369,(R u70 Z1947 70),(R u126 Z2796 126)⟩,⟨⟨Z771,Z4050,Z771,Z771⟩,Z1466,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u121 Z3029 121)⟩⟩,⟨⟨⟨Z187,Z3420,Z187,Z187⟩,⟨Z1004,Z4154,Z1004,Z1004⟩,(R (R Z1611 u64 64) u160 160),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3810,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,Z1190,Z1812,Z2690⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3994,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1385,(R u71 Z1999 71),Z2823⟩,⟨⟨Z858,Z4068,Z858,Z858⟩,(R Z1505 u62 62),Z2253,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3491,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),(R u97 (R u65 Z1679 65) 97),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z507,Z3903,Z507,Z507⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z1847,Z2733⟩,⟨⟨(R Z682 u110 110),Z4014,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1407,Z2038,Z2849⟩,⟨⟨Z902,Z4087,Z902,Z902⟩,(R u126 Z1525 126),(R (R Z2298 u41 41) u173 173),(R u128 Z3243 128)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3599,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u70 Z1103 70),(R u97 Z1722 97),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z554,Z3940,Z554,Z554⟩,(R Z1319 u122 122),(R u97 Z1895 97),(R Z2777 u62 62)⟩,⟨⟨(R u71 Z727 71),Z4032,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1424,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z945 u67 67) u81 81),Z4107,(R (R Z945 u67 67) u81 81),(R (R Z945 u67 67) u81 81)⟩,Z1552,Z2382,(R u128 (R Z3315 u112 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3378,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z989,Z4133,Z989,Z989⟩,Z1579,Z2425⟩,⟨⟨Z434,Z3668,Z434,Z434⟩,(R u71 Z1156 71),Z1777,Z2678⟩,⟨⟨Z586,Z3982,Z586,Z586⟩,Z1373,(R u7 Z1965 7),Z2807⟩,⟨⟨(R Z790 u112 112),Z4054,(R Z790 u112 112),(R Z790 u112 112)⟩,(R Z1477 u125 125),Z2203,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3427,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1027 u5 5),Z4159,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u128 Z1620 128),(R u121 Z2516 121)⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,Z1202,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2694⟩,⟨⟨(R u6 Z647 6),Z3998,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,(R u71 Z2004 71),Z2832⟩,⟨⟨Z868,Z4073,Z868,Z868⟩,Z1510,Z2263,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3500,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1076 6),(R u97 (R u65 Z1685 65) 97),Z2580⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3911,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1296,Z1851,(R Z2748 u125 125)⟩,⟨⟨(R u7 Z694 7),Z4018,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,(R Z2061 u112 112),Z2855⟩,⟨⟨Z909,Z4092,Z909,Z909⟩,Z1535,(R (R Z2325 u110 110) u125 125),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3609,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1116 7),Z1730,Z2627⟩,⟨⟨Z561,Z3949,Z561,Z561⟩,Z1339,(R u6 Z1912 6),Z2782⟩,⟨⟨Z735,Z4036,Z735,Z735⟩,Z1428,Z2147,(R u128 Z2902 128)⟩,⟨⟨Z952,Z4112,Z952,Z952⟩,Z1559,(R u48 Z2386 48),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3385,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z995,Z4137,Z995,Z995⟩,Z1586,(R Z2431 u112 112)⟩,⟨⟨Z443,Z3692,Z443,Z443⟩,Z1170,(R u97 Z1784 97),Z2682⟩,⟨⟨(R Z604 u5 5),Z3986,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1377,(R u7 Z1973 7),Z2811⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4059,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1481,Z2217,Z3052⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3445,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1039,Z4166,Z1039,Z1039⟩,(R u128 Z1628 128),(R u121 (R u97 Z2528 97) 121)⟩,⟨⟨Z486,Z3865,Z486,Z486⟩,Z1215,Z1834,Z2698⟩,⟨⟨(R u6 Z653 6),Z4004,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1393,(R u48 Z2016 48),Z2837⟩,⟨⟨Z889,Z4078,Z889,Z889⟩,(R u126 Z1514 126),(R Z2270 u112 112),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3519,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1089 70),Z1705,(R Z2589 u122 122)⟩,⟨⟨Z529,Z3919,Z529,Z529⟩,Z1301,(R (R Z1875 u5 5) u33 33),Z2753⟩,⟨⟨(R u7 Z706 7),Z4022,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1415,(R u121 Z2096 121),Z2862⟩,⟨⟨Z919,Z4097,Z919,Z919⟩,Z1539,(R u48 Z2330 48),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3613,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1127 7),(R Z1745 u66 66),Z2638⟩,⟨⟨Z566,Z3957,Z566,Z566⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1923 6),Z2786⟩,⟨⟨(R u48 Z746 48),Z4041,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u61 Z1443 61),(R Z2165 u110 110),(R u121 Z2938 121)⟩,⟨⟨(R (R Z973 u52 52) u148 148),Z4117,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1563,(R u48 Z2390 48),Z3324⟩⟩⟩,⟨⟨⟨⟨Z161,Z3412,Z161,Z161⟩,⟨Z1000,Z4149,Z1000,Z1000⟩,Z1595,(R u48 Z2439 48)⟩,⟨⟨Z463,Z3749,Z463,Z463⟩,Z1178,Z1799,Z2686⟩,⟨⟨Z622,Z3990,Z622,Z622⟩,Z1381,(R u71 Z1988 71),Z2815⟩,⟨⟨Z850,Z4064,Z850,Z850⟩,Z1486,Z2221,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3471,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1055 u69 69) u81 81),(R u97 (R u65 Z1670 65) 97),(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z495,Z3870,Z495,Z495⟩,(R (R Z1263 u73 73) u81 81),Z1841,(R u61 Z2715 61)⟩,⟨⟨(R u70 Z667 70),Z4008,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,Z2023,Z2844⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z4083,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1519,(R Z2275 u112 112),(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3546,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1097 70),(R Z1716 u33 33),Z2594⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3929,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1309,Z1886,Z2759⟩,⟨⟨(R u71 Z720 71),Z4027,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1419,(R u121 (R u97 Z2107 97) 121),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z929,Z4102,Z929,Z929⟩,Z1544,Z2336,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3639,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1142 71),Z1754,Z2643⟩,⟨⟨Z574,Z3967,Z574,Z574⟩,Z1354,(R u70 Z1935 70),Z2791⟩,⟨⟨(R u48 Z755 48),Z4045,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1459,(R (R Z2169 u110 110) u122 122),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z978,Z4122,Z978,Z978⟩,Z1567,Z2399,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z986,Z4128,Z986,Z986⟩,Z1575,Z2421⟩,⟨⟨Z428,Z3651,Z428,Z428⟩,(R u71 Z1152 71),(R u97 Z1773 97),Z2675⟩,⟨⟨Z579,Z3979,Z579,Z579⟩,Z1370,(R u70 Z1950 70),(R u126 Z2797 126)⟩,⟨⟨Z777,Z4051,Z777,Z777⟩,Z1468,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3422,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1013,Z4155,Z1013,Z1013⟩,(R (R Z1612 u64 64) u160 160),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3816,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1194,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2691⟩,⟨⟨Z633,Z3995,Z633,Z633⟩,Z1386,(R u71 Z2000 71),Z2824⟩,⟨⟨Z860,Z4070,Z860,Z860⟩,(R Z1506 u62 62),Z2257,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3495,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),(R u97 (R u65 Z1681 65) 97),Z2568⟩,⟨⟨Z510,Z3905,Z510,Z510⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z1848,Z2736⟩,⟨⟨Z686,Z4015,Z686,Z686⟩,Z1408,Z2043,Z2850⟩,⟨⟨Z903,Z4089,Z903,Z903⟩,(R u126 Z1526 126),Z2313,(R u128 Z3244 128)⟩⟩,⟨⟨⟨Z315,Z3602,Z315,Z315⟩,Z1105,(R u97 Z1724 97),Z2621⟩,⟨⟨Z556,Z3943,Z556,Z556⟩,(R Z1320 u122 122),(R Z1902 u69 69),(R Z2778 u62 62)⟩,⟨⟨(R u71 Z729 71),Z4033,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1425,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z947 u67 67) u81 81),Z4108,(R (R Z947 u67 67) u81 81),(R (R Z947 u67 67) u81 81)⟩,Z1553,(R u48 Z2383 48),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3380,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z990,Z4134,Z990,Z990⟩,Z1581,Z2427⟩,⟨⟨Z437,Z3670,Z437,Z437⟩,Z1158,Z1778,Z2679⟩,⟨⟨Z592,Z3983,Z592,Z592⟩,Z1374,(R u7 Z1967 7),Z2808⟩,⟨⟨(R u1 Z795 1),Z4056,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),Z2205,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3430,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1028 u5 5),Z4161,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u128 Z1622 128),(R u121 Z2519 121)⟩,⟨⟨Z480,Z3824,Z480,Z480⟩,Z1207,Z1828,Z2695⟩,⟨⟨(R u6 Z648 6),Z4001,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,Z2005,Z2833⟩,⟨⟨Z882,Z4074,Z882,Z882⟩,(R u126 Z1511 126),Z2264,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3501,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1077 6),(R u97 Z1687 97),Z2583⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3913,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1297,Z1852,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z695 7),Z4019,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1412,(R Z2062 u112 112),Z2856⟩,⟨⟨Z911,Z4093,Z911,Z911⟩,Z1536,(R (R Z2326 u110 110) u125 125),Z3257⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3610,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1118 7),Z1731,Z2628⟩,⟨⟨Z562,Z3951,Z562,Z562⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u6 Z1918 6),Z2783⟩,⟨⟨Z739,Z4037,Z739,Z739⟩,Z1431,Z2152,Z2908⟩,⟨⟨Z954,Z4113,Z954,Z954⟩,Z1560,(R u48 Z2387 48),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3386,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z996,Z4139,Z996,Z996⟩,Z1587,(R Z2432 u112 112)⟩,⟨⟨Z446,Z3696,Z446,Z446⟩,Z1172,(R u97 Z1786 97),Z2683⟩,⟨⟨Z609,Z3987,Z609,Z609⟩,Z1378,(R u7 Z1976 7),Z2812⟩,⟨⟨Z845,Z4060,Z845,Z845⟩,Z1482,Z2218,(R u128 Z3083 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3446,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1045,(R u128 Z1629 128),(R u121 (R u97 Z2531 97) 121)⟩,⟨⟨Z487,Z3866,Z487,Z487⟩,(R u121 Z1246 121),Z1835,Z2699⟩,⟨⟨(R Z656 u142 142),Z4005,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1394,Z2017,Z2838⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z4079,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,(R u126 Z1516 126),(R Z2271 u112 112),Z3211⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3521,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1091 70),Z1707,(R Z2591 u122 122)⟩,⟨⟨Z532,Z3921,Z532,Z532⟩,Z1303,(R u97 Z1879 97),Z2754⟩,⟨⟨(R Z709 u143 143),Z4023,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1416,(R u121 (R u97 Z2098 97) 121),Z2863⟩,⟨⟨Z921,Z4098,Z921,Z921⟩,Z1540,(R u48 Z2331 48),(R u128 (R u126 Z3294 126) 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3632,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1129 7),Z1746,Z2639⟩,⟨⟨Z567,Z3959,Z567,Z567⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R u6 Z1924 6),(R u126 Z2787 126)⟩,⟨⟨(R u48 Z749 48),Z4042,(R u48 Z749 48),(R u48 Z749 48)⟩,(R (R Z1449 u25 25) u157 157),(R (R Z2166 u110 110) u122 122),(R u121 Z2942 121)⟩,⟨⟨(R (R Z975 u52 52) u148 148),Z4118,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1564,(R u48 Z2392 48),Z3326⟩⟩⟩,⟨⟨⟨⟨Z162,Z3413,Z162,Z162⟩,⟨Z1001,Z4150,Z1001,Z1001⟩,Z1601,(R u48 Z2444 48)⟩,⟨⟨Z466,Z3752,Z466,Z466⟩,Z1181,Z1800,Z2687⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3991,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1382,(R u71 Z1993 71),Z2817⟩,⟨⟨Z852,Z4065,Z852,Z852⟩,Z1487,Z2222,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3472,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1057,(R u97 (R u65 Z1673 65) 97),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z496,Z3871,Z496,Z496⟩,Z1269,Z1842,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨(R u70 Z670 70),Z4009,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1404,(R u48 Z2025 48),Z2845⟩,⟨⟨Z898,Z4084,Z898,Z898⟩,(R u126 Z1520 126),Z2276,Z3231⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3547,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1099 70),(R Z1718 u33 33),Z2613⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3931,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1312,(R u97 Z1889 97),Z2760⟩,⟨⟨(R u71 Z721 71),Z4028,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,Z2117,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z931,Z4103,Z931,Z931⟩,Z1545,(R u48 Z2340 48),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3641,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u71 Z1144 71),Z1763,Z2644⟩,⟨⟨Z575,Z3969,Z575,Z575⟩,Z1359,(R u70 Z1938 70),Z2792⟩,⟨⟨(R u48 Z758 48),Z4047,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1460,Z2170,(R u121 Z3026 121)⟩,⟨⟨Z980,Z4123,Z980,Z980⟩,Z1569,Z2401,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3375,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z987,Z4129,Z987,Z987⟩,Z1576,Z2422⟩,⟨⟨Z431,Z3661,Z431,Z431⟩,(R u71 Z1153 71),(R u97 Z1774 97),Z2676⟩,⟨⟨Z580,Z3980,Z580,Z580⟩,Z1371,(R Z1952 u110 110),Z2802⟩,⟨⟨(R Z787 u112 112),Z4052,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1471,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3424,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1015,Z4157,Z1015,Z1015⟩,(R (R Z1613 u64 64) u160 160),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z474,Z3817,Z474,Z474⟩,Z1196,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2692⟩,⟨⟨(R u6 Z638 6),Z3996,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1387,(R u71 Z2002 71),Z2829⟩,⟨⟨Z863,Z4071,Z863,Z863⟩,Z1508,Z2258,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3496,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u6 Z1073 6),(R u97 (R u65 Z1682 65) 97),Z2577⟩,⟨⟨Z519,Z3907,Z519,Z519⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),Z1849,Z2742⟩,⟨⟨(R u7 Z688 7),Z4016,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,Z2049,Z2853⟩,⟨⟨Z905,Z4090,Z905,Z905⟩,Z1528,Z2317,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3603,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1110,(R u97 Z1725 97),Z2625⟩,⟨⟨Z557,Z3945,Z557,Z557⟩,(R Z1321 u122 122),Z1905,Z2780⟩,⟨⟨(R u71 Z730 71),Z4034,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1426,(R (R (R Z2142 u41 41) u58 58) u170 170),(R u128 Z2890 128)⟩,⟨⟨(R (R Z950 u67 67) u81 81),Z4109,(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,Z1555,(R u48 Z2384 48),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3382,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z992,Z4135,Z992,Z992⟩,Z1584,(R Z2429 u112 112)⟩,⟨⟨Z440,Z3689,Z440,Z440⟩,Z1163,Z1780,Z2680⟩,⟨⟨(R Z601 u5 5),Z3984,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R u7 Z1968 7),Z2809⟩,⟨⟨(R u1 Z798 1),Z4057,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1479 u125 125),Z2209,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3441,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1032,Z4162,Z1032,Z1032⟩,(R u128 Z1623 128),(R u121 (R u97 Z2522 97) 121)⟩,⟨⟨Z481,Z3825,Z481,Z481⟩,Z1212,Z1831,Z2696⟩,⟨⟨(R u6 Z650 6),Z4002,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,Z2011,Z2835⟩,⟨⟨Z884,Z4076,Z884,Z884⟩,Z1512,Z2265,(R (R u61 Z3129 61) u62 62)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3505,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1079 u150 150),Z1693,Z2586⟩,⟨⟨Z527,Z3915,Z527,Z527⟩,Z1298,Z1860,(R Z2751 u125 125)⟩,⟨⟨(R u7 Z703 7),Z4020,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1413,(R Z2063 u112 112),Z2857⟩,⟨⟨Z913,Z4095,Z913,Z913⟩,Z1537,(R (R Z2327 u110 110) u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3611,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1120 7),Z1733,Z2629⟩,⟨⟨Z563,Z3953,Z563,Z563⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u6 Z1920 6),(R u126 Z2784 126)⟩,⟨⟨(R u48 Z743 48),Z4038,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u61 Z1432 61),Z2158,(R u121 Z2936 121)⟩,⟨⟨Z957,Z4114,Z957,Z957⟩,Z1561,(R u48 Z2388 48),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3388,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z4147,Z998,Z998⟩,Z1589,(R Z2433 u112 112)⟩,⟨⟨Z459,Z3743,Z459,Z459⟩,Z1174,Z1789,Z2684⟩,⟨⟨Z610,Z3988,Z610,Z610⟩,Z1379,(R u7 Z1977 7),Z2813⟩,⟨⟨Z847,Z4062,Z847,Z847⟩,Z1483,Z2219,(R u128 Z3084 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3449,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1051 u69 69) u81 81),(R u128 Z1633 128),Z2541⟩,⟨⟨Z490,Z3867,Z490,Z490⟩,(R u121 Z1249 121),Z1837,Z2700⟩,⟨⟨(R u70 Z661 70),Z4006,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R u48 Z2019 48),Z2839⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z4080,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,(R u126 Z1517 126),(R Z2272 u112 112),(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3524,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1093 70),Z1710,(R Z2592 u122 122)⟩,⟨⟨Z538,Z3925,Z538,Z538⟩,Z1306,(R u97 Z1883 97),Z2756⟩,⟨⟨(R u71 Z714 71),Z4025,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,(R u121 Z2102 121),Z2869⟩,⟨⟨Z923,Z4099,Z923,Z923⟩,Z1541,(R u48 Z2333 48),(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3633,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),Z1751,Z2641⟩,⟨⟨Z568,Z3961,Z568,Z568⟩,Z1350,(R u6 Z1925 6),(R u126 Z2788 126)⟩,⟨⟨Z751,Z4043,Z751,Z751⟩,Z1455,(R Z2167 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R (R Z976 u52 52) u148 148),Z4119,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1565,Z2393,Z3327⟩⟩⟩,⟨⟨⟨⟨Z163,Z3415,Z163,Z163⟩,⟨Z1002,Z4152,Z1002,Z1002⟩,(R (R Z1609 u64 64) u160 160),(R u48 Z2450 48)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3754,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1184,Z1803,Z2688⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3992,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1383,(R u71 Z1994 71),Z2818⟩,⟨⟨Z854,Z4066,Z854,Z854⟩,Z1492,Z2251,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3488,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1060 6),(R u97 (R u65 Z1675 65) 97),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z500,Z3872,Z500,Z500⟩,Z1286,Z1845,Z2729⟩,⟨⟨(R u70 Z673 70),Z4010,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1405,(R u48 Z2028 48),Z2846⟩,⟨⟨Z899,Z4085,Z899,Z899⟩,(R u126 Z1522 126),(R u61 Z2279 61),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3550,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1100 70),(R u97 Z1720 97),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3933,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R Z1317 u122 122),(R u97 Z1890 97),Z2765⟩,⟨⟨(R u71 Z723 71),Z4029,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1422,Z2135,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z933,Z4104,Z933,Z933⟩,Z1546,(R u48 Z2342 48),(R u128 (R u126 Z3303 126) 128)⟩⟩,⟨⟨⟨Z421,Z3642,Z421,Z421⟩,(R u71 Z1146 71),(R Z1768 u33 33),Z2645⟩,⟨⟨Z576,Z3971,Z576,Z576⟩,Z1362,(R u70 Z1941 70),(R u126 Z2793 126)⟩,⟨⟨Z760,Z4048,Z760,Z760⟩,Z1462,Z2188,(R u121 Z3027 121)⟩,⟨⟨Z981,Z4125,Z981,Z981⟩,Z1571,Z2408,Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2158521 ok2158521)
